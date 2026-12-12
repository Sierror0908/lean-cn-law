"""Offline checks against the registered official editions and their body pins."""
from __future__ import annotations

import hashlib
import re
from collections.abc import Iterable
from pathlib import Path

from corpus_checksums import read_verified_corpus
from fetch_corpus import CorpusSpec, SPECS, official_markdown_header, verify_pinned_entry
from pinned_mirror import catalog_matches
import pension_payment_schedule
import retirement_appendices


BODY_MARKER = b"<!-- INFO END -->"
BODY_SEPARATOR = BODY_MARKER + b"\n\n"


def verify_official_corpus(
    root: Path, manifest: dict, specs: Iterable[CorpusSpec] | None = None,
    *, verified_directories: dict[str, dict[str, bytes]] | None = None,
) -> int:
    """Verify independent official-body pins without fetching or rewriting text.

    Mirror-only entries have no independent official-body pin in ``SPECS`` and
    remain subject to the separate whole-file manifest checksum verification.
    """
    registered = list(SPECS if specs is None else specs)
    if len({spec.id for spec in registered}) != len(registered):
        raise ValueError("Duplicate corpus IDs in source specifications")

    by_id = {}
    for group in ("corpora", "historical_editions"):
        for entry in manifest.get(group, []):
            corpus_id = entry["id"]
            if corpus_id in by_id:
                raise ValueError(f"Duplicate corpus ID in manifest: {corpus_id}")
            by_id[corpus_id] = (group, entry)

    matches = catalog_matches() if any(spec.pinned_source for spec in registered) else {}
    checked = 0
    for spec in registered:
        source = spec.official_source
        if source is None and spec.pinned_source is None:
            continue
        if spec.id not in by_id:
            raise ValueError(f"{spec.id}: missing registered official edition from manifest")
        group, entry = by_id[spec.id]
        expected_group = "historical_editions" if spec.historical_edition_of else "corpora"
        if group != expected_group:
            raise ValueError(f"{spec.id}: official edition must be in {expected_group}")

        if spec.pinned_source:
            verified = (verified_directories or {}).get(spec.id)
            if verified is None:
                verified = read_verified_corpus(root, entry)
            verify_pinned_entry(spec, entry, verified, matches)
            checked += 1
            continue

        pin = source.expected_text_sha256
        if not isinstance(pin, str) or re.fullmatch(r"[0-9a-fA-F]{64}", pin) is None:
            raise ValueError(f"{spec.id}: official source requires a valid SHA-256 body pin")
        expected = {
            key: getattr(spec, key) for key in (
                "title_zh", "title_en", "norm_level", "enacted_date", "amended_date",
                "effective_date", "document_number", "expected_start_article",
                "parent_law_id", "historical_edition_of",
            )
        }
        expected.update(local_file=f"corpus/{spec.local_file}", source_url=source.url)
        for key, value in expected.items():
            if entry.get(key) != value:
                raise ValueError(f"{spec.id}: manifest does not match registered {key}")
        if entry.get("format", "single_md") != spec.corpus_format:
            raise ValueError(f"{spec.id}: manifest does not match registered format")

        raw = (root / entry["local_file"]).read_bytes()
        try:
            raw.decode("utf-8")
        except UnicodeDecodeError as error:
            raise ValueError(f"{spec.id}: official corpus is not valid UTF-8") from error
        if raw.startswith(b"\xef\xbb\xbf"):
            raise ValueError(f"{spec.id}: official corpus must be UTF-8 without BOM")
        metadata, separator, body = raw.partition(BODY_SEPARATOR)
        # The corpus parser recognizes the marker token on its first line.
        # Require that token to occur exactly once, on its own canonical line.
        if not separator or raw.count(BODY_MARKER) != 1 or (metadata and not metadata.endswith(b"\n")):
            raise ValueError(f"{spec.id}: expected exactly one official body separator")
        if metadata != official_markdown_header(spec).encode("utf-8"):
            raise ValueError(f"{spec.id}: official Markdown header does not match registered edition")
        if spec.id == retirement_appendices.CORPUS_ID:
            if entry.get("appendix_source_url") != retirement_appendices.SOURCE_URL:
                raise ValueError(f"{spec.id}: manifest does not match registered appendix_source_url")
            body, marker, tail = body.partition(("\n" + retirement_appendices.APPENDIX_START).encode("utf-8"))
            if not marker:
                raise ValueError(f"{spec.id}: missing pinned official appendices")
            retirement_appendices.verify_appendix_pin(marker[1:].decode("utf-8") + tail.decode("utf-8"))
        if spec.id == pension_payment_schedule.CORPUS_ID:
            if entry.get("appendix_source_url") != pension_payment_schedule.SOURCE_URL:
                raise ValueError(f"{spec.id}: manifest does not match registered appendix_source_url")
            main_text, appendix = pension_payment_schedule.split_appendix(body.decode("utf-8"))
            pension_payment_schedule.verify_appendix(appendix)
            body = main_text.encode("utf-8")
        if hashlib.sha256(body).hexdigest() != pin.lower():
            raise ValueError(f"{spec.id}: pinned official body does not match")
        checked += 1
    return checked
