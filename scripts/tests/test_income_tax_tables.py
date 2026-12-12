#!/usr/bin/env python3
"""Unit tests for the verbatim individual-income-tax rate tables (issue #27)."""

from __future__ import annotations

import shutil
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import income_tax_tables as tables  # noqa: E402


class IncomeTaxTableTests(unittest.TestCase):
    def _sandbox(self) -> Path:
        tmp = Path(tempfile.mkdtemp())
        shutil.copytree(ROOT / "corpus", tmp / "corpus")
        shutil.copytree(ROOT / "CnLaw", tmp / "CnLaw")
        return tmp

    def test_corpus_tables_match_lean(self) -> None:
        self.assertEqual(tables.verify_income_tax_tables(ROOT), 12)

    def test_official_bracket_values(self) -> None:
        parsed = tables.parse_corpus_tables(ROOT)
        self.assertEqual(
            parsed["comprehensive"],
            [(36000, 3), (144000, 10), (300000, 20), (420000, 25),
             (660000, 30), (960000, 35), (960000, 45)],
        )
        self.assertEqual(
            parsed["business"],
            [(30000, 5), (90000, 10), (300000, 20), (500000, 30), (500000, 35)],
        )

    def test_drift_in_lean_rate_is_detected(self) -> None:
        tmp = self._sandbox()
        try:
            p = tmp / "CnLaw" / "Semantics" / "Economic" / "Taxation" / "IncomeTax.lean"
            src = p.read_text(encoding="utf-8")
            p.write_text(
                src.replace("x ≤ 3_600_000 then (x * 3)", "x ≤ 3_600_000 then (x * 4)", 1),
                encoding="utf-8",
            )
            with self.assertRaises(ValueError):
                tables.verify_income_tax_tables(tmp)
        finally:
            shutil.rmtree(tmp)

    def test_drift_in_corpus_boundary_is_detected(self) -> None:
        tmp = self._sandbox()
        try:
            p = tmp / "corpus" / "income_tax_law.md"
            src = p.read_text(encoding="utf-8")
            p.write_text(src.replace("不超过36000元的", "不超过35000元的", 1), encoding="utf-8")
            with self.assertRaises(ValueError):
                tables.verify_income_tax_tables(tmp)
        finally:
            shutil.rmtree(tmp)

    def test_missing_table_body_is_detected(self) -> None:
        tmp = self._sandbox()
        try:
            p = tmp / "corpus" / "income_tax_law.md"
            src = p.read_text(encoding="utf-8")
            p.write_text(src.replace("| 1 | 不超过30000元的 | 5 |\n", "", 1), encoding="utf-8")
            with self.assertRaises(ValueError):
                tables.verify_income_tax_tables(tmp)
        finally:
            shutil.rmtree(tmp)


if __name__ == "__main__":
    unittest.main()
