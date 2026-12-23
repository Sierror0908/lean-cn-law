#!/usr/bin/env python3
"""Deterministically screen current PRC texts for citations of repealed laws.

The only repeal authority is Civil Code Article 1260
(`corpus/civil_code_supplementary.md`).  This script extracts the nine repealed
titles from that article, verifies every current corpus file against its
manifest SHA-256, and reports citation candidates in every other current text.

It is a screening tool, not a legal determination: every candidate is marked
`needs_legal_review` and must be assessed by a human before any claim about a
legislative defect is made.

Supports --check for synchronization verification.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import re
import sys
from typing import Any, Dict, Iterable, List, Optional, Tuple

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

from corpus_checksums import read_verified_corpus  # noqa: E402
from parsers import (  # noqa: E402
    Article,
    article_label,
    article_parts,
    parse_china_law_dir,
    parse_single_markdown,
    UNNUMBERED_PARSERS,
)
from topic_base import TopicBaseError, read_base_file  # noqa: E402

MANIFEST_REL = pathlib.Path("corpus") / "manifest.json"
DEFAULT_REPORT_REL = pathlib.Path("reports") / "outdated_references.json"

REPEAL_AUTHORITY_CORPUS = "civil_code_supplementary"
REPEAL_AUTHORITY_ARTICLE = 1260
REPEAL_AUTHORITY_PARAGRAPH = 1
REPEAL_COUNT = 9
PRC_PREFIX = "中华人民共和国"

REVIEW_STATUS = "needs_legal_review"

# A bare law name is only a candidate in a strict citation context, never in
# ordinary prose such as "合同法是一部重要法律".  Two contexts qualify:
#   1. a citation verb immediately precedes the name and a continuation follows;
#   2. the name is immediately followed by an operative continuation.
BARE_TRIGGERS = (
    "根据", "依照", "按照", "依据", "适用", "参照", "违反", "援引", "因",
)
BARE_FOLLOWERS = (
    "第", "规定", "有关", "施行", "生效", "实施", "适用",
)
BARE_SUFFIX_CONTINUATIONS = ("第", "规定", "施行", "生效", "实施")

BRACKET_RE = re.compile(r"[《〈]([^《〈》〉]+)[》〉]")

CITATION_FORM_BRACKETED = "bracketed_title"
CITATION_FORM_BARE = "bare_name_with_context"


def _read_text(path: pathlib.Path) -> str:
    return path.read_text(encoding="utf-8")


def _write_text(path: pathlib.Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", encoding="utf-8", newline="\n") as handle:
        handle.write(text)


def load_manifest(root: pathlib.Path) -> Tuple[List[Dict[str, Any]], List[Dict[str, Any]]]:
    """Load the corpus manifest, failing closed on missing or malformed fields."""
    path = root / MANIFEST_REL
    if not path.is_file():
        raise ValueError(f"Missing corpus manifest: {MANIFEST_REL.as_posix()}")
    try:
        from corpus_manifest import load_corpus_manifest

        data = load_corpus_manifest(root)
    except json.JSONDecodeError as exc:
        raise ValueError(f"Invalid JSON in {MANIFEST_REL.as_posix()}: {exc}") from exc
    if not isinstance(data, dict):
        raise ValueError(f"{MANIFEST_REL.as_posix()} must contain a JSON object")
    corpora = data.get("corpora")
    if not isinstance(corpora, list) or not corpora:
        raise ValueError(f"{MANIFEST_REL.as_posix()} must contain a non-empty 'corpora' list")
    historical = data.get("historical_editions", [])
    if not isinstance(historical, list):
        raise ValueError(f"{MANIFEST_REL.as_posix()} 'historical_editions' must be a list")

    seen_ids = set()
    seen_files = set()
    for entry in corpora:
        if not isinstance(entry, dict):
            raise ValueError("Every corpus entry must be a JSON object")
        for key in ("id", "local_file", "sha256"):
            if not isinstance(entry.get(key), str) or not entry[key]:
                raise ValueError(f"Corpus entry is missing a non-empty '{key}': {entry!r}")
        if entry["id"] in seen_ids:
            raise ValueError(f"Duplicate corpus id: {entry['id']}")
        if entry["local_file"] in seen_files:
            raise ValueError(f"Duplicate corpus local_file: {entry['local_file']}")
        seen_ids.add(entry["id"])
        seen_files.add(entry["local_file"])
    return corpora, historical


def verify_corpus_checksums(root: pathlib.Path, corpora: Iterable[Dict[str, Any]]) -> None:
    """Verify every current corpus against the repository's pinned-digest helper.

    `read_verified_corpus` supports both single files and `per_article_dir`
    directory digests and fails closed on missing, added or mismatched members.
    """
    checked = 0
    for entry in corpora:
        read_verified_corpus(root, entry)
        checked += 1
    if not checked:
        raise ValueError("No corpus files to verify")


def parse_corpus(entry: Dict[str, Any], root: pathlib.Path) -> List[Article]:
    """Parse one corpus entry with the repository's shared parser."""
    law_id = entry["id"]
    rel = entry["local_file"]
    path = root / rel
    fmt = entry.get("format", "single_md")
    if fmt == "per_article_dir":
        return parse_china_law_dir(law_id, path, rel_root=root)
    if fmt in UNNUMBERED_PARSERS:
        return UNNUMBERED_PARSERS[fmt](law_id, path, rel)
    if fmt == "enumerated_md":
        return parse_single_markdown(law_id, path, rel, enumerated=True)
    if fmt == "single_md":
        return parse_single_markdown(law_id, path, rel)
    raise ValueError(f"Unsupported corpus format for {law_id}: {fmt}")


def _segments(article: Article) -> Iterable[Tuple[str, int, int]]:
    """Yield (text, paragraph number, line number) for an article body."""
    for paragraph in article.paragraphs:
        yield paragraph.text, paragraph.para_no, paragraph.line_no
        for item in paragraph.items:
            yield item, paragraph.para_no, paragraph.line_no


def _article_key(article: Article) -> Tuple[int, int]:
    return article_parts(article.article_no)


def extract_repealed_titles(articles: List[Article]) -> List[str]:
    """Extract the nine repealed statute titles from Civil Code Article 1260."""
    matches = [a for a in articles if _article_key(a) == (REPEAL_AUTHORITY_ARTICLE, 0)]
    if len(matches) != 1:
        raise ValueError(
            f"Expected exactly one Article {REPEAL_AUTHORITY_ARTICLE} in "
            f"{REPEAL_AUTHORITY_CORPUS}, found {len(matches)}"
        )
    article = matches[0]
    if "同时废止" not in article.full_text:
        raise ValueError(
            f"Article {REPEAL_AUTHORITY_ARTICLE} does not contain the expected repeal wording"
        )
    titles: List[str] = []
    for text, _, _ in _segments(article):
        for match in BRACKET_RE.finditer(text):
            titles.append(match.group(1).strip())
    if len(titles) != REPEAL_COUNT:
        raise ValueError(
            f"Article {REPEAL_AUTHORITY_ARTICLE} must name exactly {REPEAL_COUNT} "
            f"repealed laws, found {len(titles)}: {titles}"
        )
    if len(set(titles)) != len(titles):
        raise ValueError(f"Duplicate repealed titles in Article {REPEAL_AUTHORITY_ARTICLE}: {titles}")
    for title in titles:
        if not title.startswith(PRC_PREFIX) or len(title) <= len(PRC_PREFIX):
            raise ValueError(f"Unexpected repealed title without PRC prefix: {title!r}")
    if len({short_title(t) for t in titles}) != len(titles):
        raise ValueError(f"Repealed titles are not distinct after dropping the PRC prefix: {titles}")
    return titles


def short_title(title: str) -> str:
    return title[len(PRC_PREFIX):] if title.startswith(PRC_PREFIX) else title


def _title_variants(repealed_titles: Iterable[str]) -> Dict[str, str]:
    variants: Dict[str, str] = {}
    for full in repealed_titles:
        for variant in (full, short_title(full)):
            if variant in variants and variants[variant] != full:
                raise ValueError(f"Ambiguous repealed-law variant: {variant}")
            variants[variant] = full
    return variants


def _context(text: str, start: int, end: int, radius: int = 30) -> str:
    left = max(0, start - radius)
    right = min(len(text), end + radius)
    snippet = re.sub(r"\s+", " ", text[left:right]).strip()
    if left > 0:
        snippet = "…" + snippet
    if right < len(text):
        snippet = snippet + "…"
    return snippet


def _candidate(
    entry: Dict[str, Any],
    article: Article,
    paragraph: int,
    line: int,
    cited_law: str,
    citation_form: str,
    offset: int,
    context: str,
) -> Dict[str, Any]:
    base, suffix = _article_key(article)
    label = article_label(article.article_no) if base else "正文（无条号）"
    return {
        "review_status": REVIEW_STATUS,
        "cited_law": cited_law,
        "cited_law_short": short_title(cited_law),
        "citation_form": citation_form,
        "source_corpus_id": entry["id"],
        "source_title_zh": entry.get("title_zh", ""),
        "source_local_file": entry["local_file"],
        "article_label": label,
        "article_base": base,
        "article_suffix": suffix,
        "paragraph": paragraph,
        "line": line,
        "offset": offset,
        "context": context,
    }


def _within_spans(start: int, end: int, spans: List[Tuple[int, int]]) -> bool:
    return any(start < span_end and span_start < end for span_start, span_end in spans)


def scan_article(
    entry: Dict[str, Any],
    article: Article,
    variants: Dict[str, str],
) -> List[Dict[str, Any]]:
    """Find bracketed and strictly contextual bare citations in one article."""
    rows: List[Dict[str, Any]] = []
    ordered_variants = sorted(variants, key=len, reverse=True)
    triggers = "|".join(map(re.escape, BARE_TRIGGERS))
    followers = "|".join(map(re.escape, BARE_FOLLOWERS))
    suffix_continuations = "|".join(map(re.escape, BARE_SUFFIX_CONTINUATIONS))
    bare_patterns = [
        (
            re.compile(
                rf"(?:(?:{triggers})\s*{re.escape(variant)}的?(?={followers})"
                rf"|(?<![\u3400-\u9fff]){re.escape(variant)}(?={suffix_continuations}))"
            ),
            variant,
        )
        for variant in ordered_variants
    ]

    for text, paragraph_no, line_no in _segments(article):
        bracket_spans: List[Tuple[int, int]] = []
        for match in BRACKET_RE.finditer(text):
            bracket_spans.append((match.start(), match.end()))
            inner = match.group(1).strip()
            cited = variants.get(inner)
            if cited is not None:
                rows.append(_candidate(
                    entry, article, paragraph_no, line_no, cited,
                    CITATION_FORM_BRACKETED, match.start(),
                    _context(text, match.start(), match.end()),
                ))

        raw: List[Tuple[int, int, str]] = []
        for pattern, variant in bare_patterns:
            for match in pattern.finditer(text):
                if _within_spans(match.start(), match.end(), bracket_spans):
                    continue
                raw.append((match.start(), match.end(), variant))
        raw.sort(key=lambda item: (item[0], -(item[1] - item[0])))
        chosen: List[Tuple[int, int, str]] = []
        for item in raw:
            if all(not (item[0] < other[1] and other[0] < item[1]) for other in chosen):
                chosen.append(item)
        chosen.sort(key=lambda item: item[0])
        for start, end, variant in chosen:
            rows.append(_candidate(
                entry, article, paragraph_no, line_no, variants[variant],
                CITATION_FORM_BARE, start, _context(text, start, end),
            ))
    return rows


def _sort_key(row: Dict[str, Any]) -> Tuple[Any, ...]:
    return (
        row["cited_law"],
        row["source_corpus_id"],
        row["article_base"],
        row["article_suffix"],
        row["paragraph"],
        row["line"],
        row["offset"],
        row["citation_form"],
    )


def build_report(root: pathlib.Path = ROOT) -> Dict[str, Any]:
    """Build the deterministic outdated-reference report for all current corpora."""
    corpora, historical = load_manifest(root)
    verify_corpus_checksums(root, corpora)

    authority = [c for c in corpora if c["id"] == REPEAL_AUTHORITY_CORPUS]
    if len(authority) != 1:
        raise ValueError(
            f"Expected exactly one {REPEAL_AUTHORITY_CORPUS} corpus, found {len(authority)}"
        )

    parsed = {entry["id"]: parse_corpus(entry, root) for entry in corpora}
    repealed = extract_repealed_titles(parsed[REPEAL_AUTHORITY_CORPUS])
    variants = _title_variants(repealed)

    candidates: List[Dict[str, Any]] = []
    for entry in corpora:
        for article in parsed[entry["id"]]:
            if (entry["id"] == REPEAL_AUTHORITY_CORPUS
                    and _article_key(article) == (REPEAL_AUTHORITY_ARTICLE, 0)):
                continue
            candidates.extend(scan_article(entry, article, variants))
    candidates.sort(key=_sort_key)

    by_cited_law: Dict[str, int] = {}
    by_citation_form: Dict[str, int] = {}
    for row in candidates:
        by_cited_law[row["cited_law"]] = by_cited_law.get(row["cited_law"], 0) + 1
        by_citation_form[row["citation_form"]] = by_citation_form.get(row["citation_form"], 0) + 1

    return {
        "schema_version": "0.1.0",
        "generator": "scripts/scan_outdated_references.py",
        "review_status": REVIEW_STATUS,
        "disclaimer": (
            "本报告是确定性筛查/索引，不构成法律定性、效力判断或漏洞认定；"
            "发现项仅为待人工复核线索（review_status=needs_legal_review），"
            "每一条均须经法学人工复核，方可判断其属于 legislativeDefect、"
            "interpretiveGap 或 constructiveLeave。"
        ),
        "repeal_authority": {
            "corpus_id": REPEAL_AUTHORITY_CORPUS,
            "article": REPEAL_AUTHORITY_ARTICLE,
            "paragraph": REPEAL_AUTHORITY_PARAGRAPH,
        },
        "repealed_laws": [
            {"order": index + 1, "title": title, "short_title": short_title(title)}
            for index, title in enumerate(repealed)
        ],
        "scanned_corpus_count": len(corpora),
        "scanned_corpora": sorted(entry["id"] for entry in corpora),
        "excluded_historical_editions": sorted(
            entry["id"] for entry in historical if isinstance(entry, dict) and "id" in entry
        ),
        "candidates": candidates,
        "summary": {
            "candidate_count": len(candidates),
            "by_cited_law": dict(sorted(by_cited_law.items())),
            "by_citation_form": dict(sorted(by_citation_form.items())),
        },
    }


def render_report(report: Dict[str, Any]) -> str:
    return json.dumps(report, ensure_ascii=False, indent=2) + "\n"


def check_topic_report(
    root: pathlib.Path = ROOT,
    *,
    base: Optional[str] = None,
    report_rel: pathlib.Path = DEFAULT_REPORT_REL,
) -> int:
    """Validate outdated-reference report deterministically in topic isolation.

    Topic PRs adding ``corpus/manifest.d/*.json`` shards do not need to edit the global
    ``reports/outdated_references.json`` hotspot (post-merge ``sync-status.yml`` refreshes
    it centrally and verifies strict ``--check``). Always verifies checksum integrity and
    deterministic report generation across all current corpora (including shards), plus
    UTF-8/LF JSON validity of the checked-in file; when ``base`` is given, rejects stale
    partial hand-edits to ``reports/outdated_references.json``.
    """
    out_path = root / report_rel
    if not out_path.is_file():
        print(f"Missing generated report: {report_rel.as_posix()}", file=sys.stderr)
        return 1
    raw = out_path.read_bytes()
    if raw.startswith(b"\xef\xbb\xbf") or b"\r\n" in raw:
        print(f"Non-UTF-8-LF report file: {report_rel.as_posix()}", file=sys.stderr)
        return 1
    try:
        committed_doc = json.loads(raw.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        print(f"Invalid JSON in {report_rel.as_posix()}: {exc}", file=sys.stderr)
        return 1
    if not isinstance(committed_doc, dict) or not isinstance(committed_doc.get("scanned_corpora"), list):
        print(f"Malformed report structure in {report_rel.as_posix()}", file=sys.stderr)
        return 1

    report = build_report(root)
    text = render_report(report)
    if render_report(build_report(root)) != text:
        print("Non-deterministic outdated-reference report generation", file=sys.stderr)
        return 1

    if base is not None:
        rel = report_rel.as_posix()
        try:
            prev = read_base_file(root, base, rel)
        except TopicBaseError as exc:
            print(exc, file=sys.stderr)
            return 1
        if prev is not None:
            cur = raw.decode("utf-8")
            prev_norm = prev.replace("\r\n", "\n")
            if cur != prev_norm and cur != text:
                print(
                    f"Restore base {rel} or regenerate the complete report with scripts/scan_outdated_references.py",
                    file=sys.stderr,
                )
                return 1

    print(
        f"Topic outdated-reference scan check passed in isolation "
        f"({len(report['candidates'])} candidates across {report['scanned_corpus_count']} current corpora)."
    )
    return 0


def run(root: pathlib.Path = ROOT, check: bool = False,
        report_rel: pathlib.Path = DEFAULT_REPORT_REL) -> int:
    report = build_report(root)
    text = render_report(report)
    out_path = root / report_rel
    if check:
        if not out_path.is_file():
            print(f"Missing generated report: {report_rel.as_posix()}", file=sys.stderr)
            return 1
        if _read_text(out_path) != text:
            print(f"Out-of-date generated report: {report_rel.as_posix()}", file=sys.stderr)
            return 1
        print(
            f"Outdated-reference scan report is up to date "
            f"({len(report['candidates'])} candidates)."
        )
        return 0
    _write_text(out_path, text)
    print(
        f"Wrote {report_rel.as_posix()} "
        f"({len(report['candidates'])} candidates across "
        f"{report['scanned_corpus_count']} current corpora)."
    )
    return 0


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Scan current PRC corpus texts for citations of laws repealed by Civil Code Article 1260."
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Verify reports/outdated_references.json is up to date without writing.",
    )
    parser.add_argument(
        "--check-topic",
        action="store_true",
        help="Verify deterministic generation in topic isolation without requiring hotspot edits.",
    )
    parser.add_argument(
        "--base",
        default=None,
        help="Base git ref for --check-topic partial-edit detection.",
    )
    args = parser.parse_args(argv)
    try:
        if args.check_topic:
            return check_topic_report(ROOT, base=args.base)
        return run(ROOT, args.check)
    except (ValueError, OSError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
