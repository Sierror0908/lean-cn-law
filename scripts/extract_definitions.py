#!/usr/bin/env python3
"""Index explicit statutory definition leads in the repository corpus."""

from __future__ import annotations

import argparse
import json
import re
import sys
from collections import defaultdict
from pathlib import Path
from typing import Any

from corpus_checksums import inspect_corpus_paths
from dated_references import repeal_path
from parsers import UNNUMBERED_PARSERS, parse_china_law_dir, parse_single_markdown


ROOT = Path(__file__).resolve().parent.parent
DEFINITION_LEAD = re.compile(
    r"^(?P<scope>本(?:实施条例|法|条例|规定|办法|司法解释|解释|编|章|节|决定))所称(?:的)?\s*"
    r"(?P<term>(?:“[^”\n]+”|[^“”，,。；;：:！!？?\n])+?)"
    r"(?:(?:[，,]\s*)?(?P<means>是指)|[，,]\s*(?P<includes>包括))"
    r"(?P<body>[^\n]+)"
)


def definition_report(root: Path = ROOT) -> dict[str, Any]:
    """Return a deterministic index of explicit leads and their corpus locations."""
    from corpus_manifest import load_corpus_manifest

    manifest = load_corpus_manifest(root)
    definitions = []
    by_term: dict[str, list[tuple[str, str]]] = defaultdict(list)
    skipped_unnumbered = []

    for entry in manifest["corpora"]:
        law_id = entry["id"]
        relative_path = entry["local_file"]
        corpus_format = entry.get("format", "single_md")
        if corpus_format in UNNUMBERED_PARSERS:
            skipped_unnumbered.append(law_id)
            continue
        path, _ = inspect_corpus_paths(root, entry)
        if corpus_format in ("single_md", "enumerated_md"):
            articles = parse_single_markdown(law_id, path, relative_path, enumerated=corpus_format == "enumerated_md")
        elif corpus_format == "per_article_dir":
            articles = parse_china_law_dir(law_id, path, rel_root=root)
        else:
            raise ValueError(f"Unsupported corpus format for {law_id}: {corpus_format}")

        repeals_by_article = defaultdict(list)
        repeals_by_paragraph = defaultdict(list)
        for rule in entry.get("repealed_paragraphs", []):
            # Empty paths cover the article; paragraph remains only the source anchor.
            # Keep the indexes disjoint so the anchor receives the record only once.
            if repeal_path(rule) == ():
                repeals_by_article[rule["article"]].append(rule)
            else:
                repeals_by_paragraph[rule["article"], rule["paragraph"]].append(rule)
        for article in articles:
            for paragraph in article.paragraphs:
                match = DEFINITION_LEAD.match(paragraph.text)
                if match is None or not match["body"].strip():
                    continue
                term = match["term"].strip()
                if not term:
                    continue

                provision = f"{law_id}#art{article.article_no}p{paragraph.para_no}"
                definition = {
                    "term": term,
                    "scope": match["scope"],
                    "operator": match["means"] or match["includes"],
                    "provision": provision,
                    "law_id": law_id,
                    "title_zh": entry["title_zh"],
                    "norm_level": entry["norm_level"],
                    "version_date": entry["amended_date"],
                    "effective_date": entry["effective_date"],
                    "source_url": entry["source_url"],
                    "source_file": article.source_file,
                    "line": paragraph.line_no,
                    "article_label": article.header_raw,
                    "paragraph": paragraph.para_no,
                    "quote": paragraph.text,
                    "items": paragraph.items,
                }
                rules = (
                    repeals_by_article.get(article.article_no, [])
                    + repeals_by_paragraph.get((article.article_no, paragraph.para_no), [])
                )
                if rules:
                    # Only a single whole-paragraph repeal fits the legacy field.
                    if len(rules) == 1 and repeal_path(rules[0]) == (paragraph.para_no,):
                        definition["repeal"] = rules[0]
                    else:
                        definition["repeals"] = sorted(
                            rules, key=lambda rule: (repeal_path(rule), json.dumps(rule, sort_keys=True))
                        )
                definitions.append(definition)
                by_term[term].append((law_id, provision))

    return {
        "schema_version": 1,
        "definitions": definitions,
        "same_term_candidates": [
            {"term": term, "provisions": [provision for _, provision in occurrences]}
            for term, occurrences in sorted(by_term.items())
            if len({law_id for law_id, _ in occurrences}) > 1
        ],
        "skipped_unnumbered": skipped_unnumbered,
    }


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__).parse_args()
    output = json.dumps(definition_report(), ensure_ascii=False, indent=2) + "\n"
    sys.stdout.buffer.write(output.encode("utf-8"))
