#!/usr/bin/env python3
"""Tests for scripts/scan_outdated_references.py (M3.2 outdated-reference screen)."""

from __future__ import annotations

import hashlib
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

import scan_outdated_references as scan  # noqa: E402
from parsers import parse_single_markdown  # noqa: E402

REPEALED = [
    "中华人民共和国婚姻法",
    "中华人民共和国继承法",
    "中华人民共和国民法通则",
    "中华人民共和国收养法",
    "中华人民共和国担保法",
    "中华人民共和国合同法",
    "中华人民共和国物权法",
    "中华人民共和国侵权责任法",
    "中华人民共和国民法总则",
]

SUPPLEMENTARY_BODY = (
    "# 中华人民共和国民法典（附则）\n\n来源：https://example.invalid\n\n"
    "文号：示例；版本日期：2020-05-28；生效日期：2021-01-01。\n\n<!-- INFO END -->\n\n"
    "## 附则\n\n"
    "第一千二百五十九条 民法所称的“以上”、“以下”，包括本数。\n\n"
    "第一千二百六十条 本法自2021年1月1日起施行。"
    + "、".join(f"《{title}》" for title in REPEALED)
    + "同时废止。\n"
)


def _write(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", encoding="utf-8", newline="\n") as handle:
        handle.write(text)


def _digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class SyntheticWorkspace:
    """A minimal manifest-backed workspace for fail-closed and matching tests."""

    def __init__(self, root: Path) -> None:
        self.root = root
        self.corpora = []

    def add(self, corpus_id: str, rel: str, text: str, **extra) -> None:
        path = self.root / rel
        _write(path, text)
        entry = {
            "id": corpus_id,
            "local_file": rel,
            "title_zh": extra.pop("title_zh", corpus_id),
            "sha256": _digest(path),
            **extra,
        }
        self.corpora.append(entry)

    def write_manifest(self, historical=None, corpora=None) -> None:
        data = {
            "schema_version": "0.1.0",
            "corpora": self.corpora if corpora is None else corpora,
            "historical_editions": historical or [],
        }
        _write(self.root / "corpus" / "manifest.json",
               json.dumps(data, ensure_ascii=False, indent=2) + "\n")

    def build(self) -> dict:
        return scan.build_report(self.root)


class OutdatedReferenceScanTests(unittest.TestCase):
    def setUp(self) -> None:
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.ws = SyntheticWorkspace(self.root)
        self.ws.add("civil_code_supplementary", "corpus/civil_code_supplementary.md",
                    SUPPLEMENTARY_BODY)

    def _add_current(self, corpus_id: str, body: str) -> None:
        text = (
            f"# {corpus_id}\n\n来源：https://example.invalid\n\n"
            "文号：示例；版本日期：2024-01-01；生效日期：2024-01-01。\n\n"
            "<!-- INFO END -->\n\n" + body
        )
        self.ws.add(corpus_id, f"corpus/{corpus_id}.md", text)

    def _scan(self, body: str) -> list[dict]:
        self._add_current("sample_law", body)
        self.ws.write_manifest()
        return self.ws.build()["candidates"]

    # --- matching behaviour -------------------------------------------------

    def test_bracketed_citation_of_repealed_law_is_a_candidate(self) -> None:
        rows = self._scan("第一条 依照《中华人民共和国合同法》第十条的规定处理。\n")
        self.assertEqual(len(rows), 1)
        row = rows[0]
        self.assertEqual(row["cited_law"], "中华人民共和国合同法")
        self.assertEqual(row["citation_form"], "bracketed_title")
        self.assertEqual(row["article_label"], "第1条")
        self.assertEqual(row["paragraph"], 1)
        self.assertEqual(row["source_corpus_id"], "sample_law")
        self.assertGreaterEqual(row["line"], 1)

    def test_article_1260_itself_is_never_a_candidate(self) -> None:
        rows = self._scan("第一条 无引用。\n")
        self.assertFalse(any(r["source_corpus_id"] == "civil_code_supplementary" for r in rows))
        # The nine titles only appear in Article 1260, so nothing may be reported for it.
        self.assertEqual(rows, [])

    def test_historical_edition_is_not_scanned(self) -> None:
        self._add_current("sample_law", "第一条 依照《中华人民共和国合同法》第十条。\n")
        hist_path = self.root / "corpus" / "sample_law_old.md"
        _write(hist_path, "# old\n\n<!-- INFO END -->\n\n第一条 依照《中华人民共和国合同法》。\n")
        self.ws.write_manifest(historical=[{
            "id": "sample_law_old",
            "local_file": "corpus/sample_law_old.md",
            "sha256": _digest(hist_path),
            "historical_edition_of": "sample_law",
        }])
        report = self.ws.build()
        self.assertEqual({r["source_corpus_id"] for r in report["candidates"]}, {"sample_law"})
        self.assertEqual(report["excluded_historical_editions"], ["sample_law_old"])

    def test_same_named_current_law_is_not_reported(self) -> None:
        # 《中华人民共和国劳动合同法》 contains 合同法 as a substring but is current.
        rows = self._scan(
            "第一条 依照《中华人民共和国劳动合同法》第十条处理。\n"
            "第二条 依照劳动合同法第十四条处理。\n"
        )
        self.assertEqual(rows, [])

    def test_bare_name_hits_only_in_strict_context(self) -> None:
        rows = self._scan(
            "第一条 根据合同法第十条的规定，适用本法。\n"
            "第二条 合同法是一部调整交易关系的重要法律。\n"
            "第三条 我们讨论了合同法的历史沿革。\n"
        )
        self.assertEqual(len(rows), 1)
        self.assertEqual(rows[0]["citation_form"], "bare_name_with_context")
        self.assertEqual(rows[0]["article_label"], "第1条")
        self.assertEqual(rows[0]["cited_law"], "中华人民共和国合同法")

    def test_bare_name_after_trigger_requires_a_continuation(self) -> None:
        rows = self._scan("第一条 根据合同法的基本原则处理。\n")
        self.assertEqual(rows, [])

    # --- fail-closed behaviour ---------------------------------------------

    def test_bad_manifest_is_rejected(self) -> None:
        _write(self.root / "corpus" / "manifest.json", "{not json")
        with self.assertRaisesRegex(ValueError, "Invalid JSON"):
            self.ws.build()
        self.ws.write_manifest(corpora=[])
        with self.assertRaisesRegex(ValueError, "non-empty 'corpora'"):
            self.ws.build()

    def test_bad_checksum_is_rejected(self) -> None:
        self.ws.corpora[0]["sha256"] = "0" * 64
        self.ws.write_manifest()
        with self.assertRaisesRegex(ValueError, "(?:SHA-256|Checksum) mismatch"):
            self.ws.build()

    def test_missing_repeal_authority_is_rejected(self) -> None:
        self.ws.corpora = []
        self._add_current("sample_law", "第一条 无引用。\n")
        self.ws.write_manifest()
        with self.assertRaisesRegex(ValueError, "civil_code_supplementary"):
            self.ws.build()

    def test_article_1260_with_too_few_titles_fails_closed(self) -> None:
        self.ws.corpora = []
        short = SUPPLEMENTARY_BODY.replace(f"《{REPEALED[-1]}》", "")
        self.ws.add("civil_code_supplementary", "corpus/civil_code_supplementary.md", short)
        self.ws.write_manifest()
        with self.assertRaisesRegex(ValueError, "exactly 9"):
            self.ws.build()

    def test_article_1260_without_repeal_wording_fails_closed(self) -> None:
        self.ws.corpora = []
        no_wording = SUPPLEMENTARY_BODY.replace("同时废止", "同时失效")
        self.ws.add("civil_code_supplementary", "corpus/civil_code_supplementary.md", no_wording)
        self.ws.write_manifest()
        with self.assertRaisesRegex(ValueError, "repeal wording"):
            self.ws.build()

    # --- --check behaviour -------------------------------------------------

    def test_check_requires_an_up_to_date_report(self) -> None:
        self._add_current("sample_law", "第一条 依照《中华人民共和国合同法》第十条。\n")
        self.ws.write_manifest()
        self.assertEqual(scan.run(self.root, check=True), 1)
        self.assertEqual(scan.run(self.root, check=False), 0)
        self.assertEqual(scan.run(self.root, check=True), 0)
        report_path = self.root / scan.DEFAULT_REPORT_REL
        report_path.write_text(report_path.read_text(encoding="utf-8").replace("合同法", "物权法"),
                               encoding="utf-8")
        self.assertEqual(scan.run(self.root, check=True), 1)

    def test_check_topic_accepts_unmodified_base_with_new_manifest_shard_and_rejects_partial_drift(self) -> None:
        self._add_current("sample_law", "第一条 依照《中华人民共和国合同法》第十条。\n")
        self.ws.write_manifest()
        self.assertEqual(scan.run(self.root, check=False), 0)
        report_path = self.root / scan.DEFAULT_REPORT_REL
        base_report = report_path.read_text(encoding="utf-8")

        # Topic PR adds a corpus/manifest.d/<id>.json shard without editing global reports/outdated_references.json.
        shard_corpus = self.root / "corpus" / "topic_shard_law.md"
        _write(
            shard_corpus,
            "# 专题分片法\n\n来源：https://example.invalid\n\n"
            "文号：示例；版本日期：2024-01-01；生效日期：2024-01-01。\n\n"
            "<!-- INFO END -->\n\n第一条 适用本法。\n",
        )
        shard_entry = {
            "id": "topic_shard_law",
            "local_file": "corpus/topic_shard_law.md",
            "title_zh": "专题分片法",
            "title_en": "Topic Shard Law",
            "norm_level": "nationalLaw",
            "enacted_date": "2024-01-01",
            "effective_date": "2024-01-01",
            "expected_start_article": 1,
            "sha256": _digest(shard_corpus),
        }
        _write(
            self.root / "corpus" / "manifest.d" / "topic_shard_law.json",
            json.dumps(shard_entry, ensure_ascii=False, indent=2) + "\n",
        )

        # Strict --check (used by sync-status.yml) must flag out-of-date global report.
        self.assertEqual(scan.run(self.root, check=True), 1)

        # Topic isolation accepts untouched base report while verifying the new shard deterministically.
        with patch.object(scan, "read_base_file", return_value=base_report):
            self.assertEqual(scan.check_topic_report(self.root, base="origin/main"), 0)

            # Partial hand-edit drift must fail closed.
            _write(report_path, base_report.replace("合同法", "物权法"))
            self.assertEqual(scan.check_topic_report(self.root, base="origin/main"), 1)

            # Full regeneration passes both strict --check and --check-topic.
            self.assertEqual(scan.run(self.root, check=False), 0)
            self.assertEqual(scan.run(self.root, check=True), 0)
            self.assertEqual(scan.check_topic_report(self.root, base="origin/main"), 0)


class RealCorpusOutdatedReferenceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.report = scan.build_report(ROOT)

    def test_nine_repealed_laws_are_registered(self) -> None:
        titles = [row["title"] for row in self.report["repealed_laws"]]
        self.assertEqual(titles, REPEALED)
        self.assertEqual(len(set(titles)), 9)
        self.assertEqual(self.report["repealed_laws"][0]["order"], 1)

    def test_article_1260_is_not_listed_as_a_candidate(self) -> None:
        for row in self.report["candidates"]:
            with self.subTest(row=row):
                self.assertFalse(
                    row["source_corpus_id"] == "civil_code_supplementary"
                    and row["article_base"] == 1260
                )

    def test_every_candidate_is_flagged_for_legal_review(self) -> None:
        self.assertEqual(self.report["review_status"], "needs_legal_review")
        self.assertTrue(self.report["candidates"])
        for row in self.report["candidates"]:
            with self.subTest(row=row):
                self.assertEqual(row["review_status"], "needs_legal_review")

    def test_disclaimer_states_the_tool_boundary(self) -> None:
        disclaimer = self.report["disclaimer"]
        self.assertIn("不构成法律定性", disclaimer)
        self.assertIn("待人工复核", disclaimer)

    def test_scans_only_current_corpora(self) -> None:
        corpora, historical_entries = scan.load_manifest(ROOT)
        current = {c["id"] for c in corpora}
        historical = {c["id"] for c in historical_entries}
        self.assertEqual(set(self.report["scanned_corpora"]), current)
        self.assertEqual(self.report["scanned_corpus_count"], len(current))
        self.assertEqual(set(self.report["excluded_historical_editions"]), historical)
        for row in self.report["candidates"]:
            self.assertIn(row["source_corpus_id"], current)
            self.assertNotIn(row["source_corpus_id"], historical)

    def test_report_is_stable(self) -> None:
        again = scan.build_report(ROOT)
        self.assertEqual(scan.render_report(self.report), scan.render_report(again))
        keys = [scan._sort_key(row) for row in self.report["candidates"]]
        self.assertEqual(keys, sorted(keys))

    def test_context_contains_the_cited_title(self) -> None:
        for row in self.report["candidates"]:
            needle = row["cited_law"] if row["citation_form"] == "bracketed_title" \
                else row["cited_law_short"]
            with self.subTest(row=row):
                self.assertIn(needle, row["context"])

    def test_generated_report_is_checked_in_and_up_to_date(self) -> None:
        # Topic PRs adding corpus/manifest.d/*.json shards leave global reports/outdated_references.json
        # untouched for post-merge sync-status.yml to refresh with strict --check.
        self.assertEqual(scan.check_topic_report(ROOT), 0)


if __name__ == "__main__":
    unittest.main()
