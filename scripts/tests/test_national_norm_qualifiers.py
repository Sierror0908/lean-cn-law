"""Offline regression tests for the shared extraction and compilation gate."""

from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import compile_national_norms as compiler  # noqa: E402
from national_norm_extract import validate_norm  # noqa: E402
from parsers import Article, Paragraph  # noqa: E402


class NationalQualifierTests(unittest.TestCase):
    def setUp(self):
        text = "甲应当在收到通知后办理手续。"
        self.article = Article(
            law_id="demo", article_no=1, header_raw="第一条",
            paragraphs=[Paragraph(para_no=i, text=text) for i in (1, 2, 3)],
            open_texture=[], source_file="demo.md", line_no=1,
        )
        self.row = dict(law_id="demo", article=1, para=1, kind="duty",
                        who="甲", what="办理手续", quote=text)

    def test_malformed_field_rejects_the_whole_rule(self):
        for key in ("cond", "exc"):
            for value in (None, True, 1, 1.5, {"text": "乙"}, ["甲", {"text": "乙"}],
                          [True, 3], ["甲", None], [["乙"]], ["甲"] * 6 + [False]):
                with self.subTest(key=key, value=value):
                    result = validate_norm({**self.row, key: value}, "demo", {"1": self.article})
                    self.assertEqual(result, (None, f"invalid_{key}"))

    def test_supported_forms_round_trip(self):
        for fields, expected in (
            ({}, []), ({"cond": [], "exc": []}, []),
            ({"cond": " 甲 ", "exc": "甲"}, ["甲"]),
            ({"cond": [" 甲", " ", "乙"], "exc": ["甲", "乙 "]}, ["甲", "乙"]),
        ):
            with self.subTest(fields=fields):
                clean, error = validate_norm({**self.row, **fields}, "demo", {"1": self.article})
                self.assertIsNone(error)
                self.assertEqual((clean["cond"], clean["exc"]), (expected, expected))
                self.assertEqual(validate_norm(clean, "demo", {"1": self.article}), (clean, None))

    def test_compiler_excludes_bad_rules_from_lean_and_coverage(self):
        rows = [
            dict(self.row, cond=["已通知"]),
            dict(self.row, para=2, exc=["例外", {"text": "乙"}]),
            dict(self.row, para=2, cond=[True, 3]),
            dict(self.row, para=3, exc="已办结"),
        ]
        meta = dict(law_id="demo", mirror_path="demo", title_zh="测试法", serial=1,
                    department="行政法", department_en="Administrative",
                    module="CnLawNational.S.Administrative.S001")
        totals = dict(live_statutes=1, articles_and_bodies=1, paragraphs=3)
        live = SimpleNamespace(mirror_path="demo", articles={1: self.article})
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            reports = root / "reports"
            reports.mkdir()
            (reports / "national_300_skeleton_index.json").write_text(
                json.dumps(dict(statutes=[meta], totals=totals)), encoding="utf-8")
            source = root / "norms.jsonl"
            source.write_text("".join(json.dumps(row) + "\n" for row in rows), encoding="utf-8")
            with (
                patch.object(compiler, "ROOT", root),
                patch.object(compiler, "load_live_300_complete", return_value=[live]),
                patch.object(sys, "argv", ["compile", "--input", str(source), "--mirror", tmp]),
                redirect_stdout(StringIO()),
            ):
                self.assertEqual(compiler.main(), 0)
            report = json.loads((reports / "national_300_norm_coverage.json").read_text(encoding="utf-8"))
            counts = report["totals"]
            self.assertEqual(counts["rejected_at_compile"], {"invalid_cond": 1, "invalid_exc": 1})
            self.assertEqual((counts["norms_compiled"], counts["paragraphs_covered"]), (2, 2))
            lean = (root / "CnLawNational/N/Administrative/S001.lean").read_text(encoding="utf-8")
            self.assertIn('["已通知"]', lean)
            self.assertIn('["已办结"]', lean)
            self.assertNotIn("例外", lean)
