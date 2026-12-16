"""Unit tests for scripts/check_time_period_hygiene.py."""
from __future__ import annotations

import contextlib
import io
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import check_time_period_hygiene as hygiene  # noqa: E402


class TimePeriodHygieneScanTests(unittest.TestCase):
    def test_flags_hardcoded_six_months_as_180_days(self) -> None:
        source = """import Init
/-! 自知道或者应当知道之日起六个月内提出。 -/
def sixMonthsDays : Nat := 180
def deadline (startDay : Nat) : Nat := startDay + 180
"""
        findings = hygiene.scan_source("CnLaw/Semantics/Demo/SixMonths.lean", source)
        self.assertEqual([(f.line, f.decl_name, f.days, f.approved_reason) for f in findings], [
            (3, "sixMonthsDays", 180, None),
            (4, "deadline", 180, None),
        ])

    def test_period_names_and_elapsed_comparisons_are_time_context(self) -> None:
        source = """/-- 六个月内提出。 -/
def sixMonths : Nat := 180
def halfYear : Nat := 180
def timely (elapsed : Nat) : Bool := elapsed ≤ 180
def monthlyFee : Nat := 180
def feeForSixMonths : Nat := 180
def measure (elapsedMonths : Nat) : Bool := elapsedMonths ≤ 180
def countdown (elapsedSeconds : Nat) : Bool := elapsedSeconds ≤ 180
def annualFee (months : Nat) : Bool := months ≤ 180
"""
        self.assertEqual(
            [(f.decl_name, f.advisory_only) for f in hygiene.scan_source("Demo.lean", source)],
            [("sixMonths", False), ("halfYear", False), ("timely", False)],
        )

    def test_day_products_respect_offsets_filters_and_literal_precedence(self) -> None:
        source = """/-- 一年、二年、六个月。 -/
def deadlineDays : Nat := 6 * 30
def twoYears : Nat := 365 * 2
def graceDays : Nat := 30 * 6 + 180
def duration : Nat := 2 * 365 + 365
def fee : Nat := 6 * 30
def days : Nat := 16 * 30
def cutoff : String := "6 * 30"
"""
        self.assertEqual(
            [(f.line, f.days, f.advisory_only) for f in hygiene.scan_source("Demo.lean", source)],
            [(2, 180, True), (3, 730, True), (4, 180, False), (5, 365, False), (5, 730, True)],
        )
        self.assertEqual(hygiene.scan_source("Demo.lean", source, {6, 7, 8}), [])
        unrelated = "/-- 一年。 -/\ndef twoYears : Nat := 365 * 2"
        self.assertEqual(hygiene.scan_source("Demo.lean", unrelated), [])
        self.assertEqual([f.days for f in hygiene.scan_source("Demo.lean", unrelated + " + 365")], [365])

    def test_flags_all_six_month_year_pairs(self) -> None:
        cases = [
            ("三个月内", "def threeMonthDays : Nat := 90", 90),
            ("六个月内", "def sixMonthDays : Nat := 180", 180),
            ("一年内", "def oneYearDays : Nat := 365", 365),
            ("二年内", "def twoYearDays : Nat := 730", 730),
            ("三年内", "def threeYearDays : Nat := 1095", 1095),
            ("五年内", "def fiveYearDays : Nat := 1825", 1825),
        ]
        for statutory, code, expected_days in cases:
            with self.subTest(statutory=statutory, days=expected_days):
                src = f"/-! {statutory}行使。 -/\n{code}\n"
                findings = hygiene.scan_source("CnLaw/Semantics/Demo/Case.lean", src)
                self.assertEqual([f.days for f in findings], [expected_days])

    def test_time_period_import_does_not_waive_unannotated_fixed_day_decls(self) -> None:
        source = """import CnLaw.Kernel.TimePeriod
/-! 六个月与五年精确公历桥接。 -/
def exactDeadline (start : Ymd) : Option Ymd := computePeriodEnd start (.months 6)
def deadline (d : Nat) : Nat := d + 180
-- time-period-approx-ok: legacy calibration baseline
def legacyComparisonDays : Nat := 180
"""
        findings = hygiene.scan_source("CnLaw/Semantics/Demo/Bridge.lean", source)
        self.assertEqual(
            [(f.line, f.decl_name, f.days, f.approved_reason) for f in findings],
            [
                (4, "deadline", 180, None),
                (6, "legacyComparisonDays", 180, "legacy calibration baseline"),
            ],
        )

    def test_standalone_attribute_lines_preserve_docstrings_and_opt_out_markers(self) -> None:
        inline_literal = """import Init
/-- 另一项规定六个月，保留自然月数。 -/
def prescribedMonths : Nat := 6

/-- 连续一百八十日以上持股。 -/
@[simp] def holdingDays : Nat := 180
"""
        multiline_literal = """import Init
/-- 另一项规定六个月，保留自然月数。 -/
def prescribedMonths : Nat := 6

/-- 连续一百八十日以上持股。 -/
@[simp]
@[inline]
def holdingDays : Nat := 180
"""
        self.assertEqual(hygiene.scan_source("CnLaw/Semantics/Demo/InlineLit.lean", inline_literal), [])
        self.assertEqual(hygiene.scan_source("CnLaw/Semantics/Demo/MultilineLit.lean", multiline_literal), [])

        inline_opt_out = """import Init
/-! 六个月内提出。 -/
-- time-period-approx-ok: legacy calibration witness
@[simp] def legacyDays : Nat := 180
"""
        multiline_opt_out = """import Init
/-! 六个月内提出。 -/
-- time-period-approx-ok: legacy calibration witness
@[simp]
@[inline]
def legacyDays : Nat := 180
"""
        inline_findings = hygiene.scan_source("CnLaw/Semantics/Demo/InlineOptOut.lean", inline_opt_out)
        multiline_findings = hygiene.scan_source("CnLaw/Semantics/Demo/MultilineOptOut.lean", multiline_opt_out)
        self.assertEqual(
            [(f.decl_name, f.days, f.approved_reason) for f in inline_findings],
            [("legacyDays", 180, "legacy calibration witness")],
        )
        self.assertEqual(
            [(f.decl_name, f.days, f.approved_reason) for f in multiline_findings],
            [(f.decl_name, f.days, f.approved_reason) for f in inline_findings],
        )

        # Blank lines and unrelated declarations must still isolate detached docs/markers.
        detached_blank = """import Init
/-! 六个月内提出。 -/
-- time-period-approx-ok: detached comment

@[simp]
def unapprovedDays : Nat := 180
"""
        detached_decl = """import Init
/-- 连续一百八十日以上持股。 -/
def unrelatedHelper : Nat := 1
@[simp]
def unapprovedSixMonthDays : Nat := 180
/-! 另一项规定六个月内行使。 -/
"""
        blank_findings = hygiene.scan_source("CnLaw/Semantics/Demo/DetachedBlank.lean", detached_blank)
        self.assertEqual([(f.decl_name, f.days, f.approved_reason) for f in blank_findings], [
            ("unapprovedDays", 180, None),
        ])
        decl_findings = hygiene.scan_source("CnLaw/Semantics/Demo/DetachedDecl.lean", detached_decl)
        self.assertEqual([(f.decl_name, f.days, f.approved_reason) for f in decl_findings], [
            ("unapprovedSixMonthDays", 180, None),
        ])

    def test_allows_literal_statutory_day_counts(self) -> None:
        source = """import Init
/-! 连续一百八十日以上单独或者合计持有公司百分之一以上股份的股东（另涉一年规定）。 -/
def meetsHoldingDays (days : Nat) : Bool := decide (180 ≤ days)
"""
        self.assertEqual(hygiene.scan_source("CnLaw/Semantics/Demo/Company.lean", source), [])

    def test_mixed_unit_file_still_flags_month_approximation_while_exempting_literal_day_decl(self) -> None:
        source = """import Init
/-! 第一条：连续一百八十日以上持股。 -/
def meetsHoldingDays (days : Nat) : Bool := decide (180 ≤ days)

/-! 第二条：自知道之日起六个月内行使。 -/
def sixMonthDeadline (startDay : Nat) : Nat := startDay + 180
"""
        findings = hygiene.scan_source("CnLaw/Semantics/Demo/MixedUnits.lean", source)
        self.assertEqual([(f.line, f.decl_name, f.days) for f in findings], [
            (6, "sixMonthDeadline", 180),
        ])

    def test_commented_import_does_not_bypass_guard(self) -> None:
        source = """import Init
/-!
六个月内提出。
import CnLaw.Kernel.TimePeriod
-/
def deadline (d : Nat) : Nat := d + 180
"""
        findings = hygiene.scan_source("CnLaw/Semantics/Demo/FakeImport.lean", source)
        self.assertEqual([(f.line, f.decl_name, f.days) for f in findings], [
            (6, "deadline", 180),
        ])

    def test_anonymous_and_parameterized_examples_immediately_after_def(self) -> None:
        source = """import Init
/-! 六个月内。 -/
def deadline (d : Nat) : Nat := d + 1
example : deadline 179 = 180 := by decide
example (d : Nat) : deadline (d + 180) = d + 181 := by omega
"""
        self.assertEqual(hygiene.scan_source("CnLaw/Semantics/Demo/AnonExample.lean", source), [])

    def test_ignores_month_unit_comparisons_monetary_constants_and_theorems(self) -> None:
        source = """import Init
/-! 有期徒刑六个月以上十五年以下（180 个月），罚金 180 元。 -/
def ordinaryFixedTerm (months : Nat) : Bool := decide (6 ≤ months ∧ months ≤ 180)
def minimumFineYuan : Nat := 180
theorem concrete_fixture : (180 : Nat) = 180 := by decide
example : 100 + 180 = 280 := by decide
"""
        self.assertEqual(hygiene.scan_source("CnLaw/Semantics/Demo/NonDay.lean", source), [])

    def test_month_comparison_exempts_only_its_own_number(self) -> None:
        for expr, expected in (
            ("months ≤ 180 ∧ days ≤ 365", [365]),
            ("months ≤ 180 ∧\n  days ≤ 365", [365]),
            ("180 ≥ months ∧ days ≤ 180", [180]),
            ("days ≤ 180 ∧ months ≤ 180", [180]),
            ("months ≤ 180 ∧ 90 ≤ months ∧ days > 0", []),
        ):
            with self.subTest(expr=expr):
                source = ("/-- 一年、六个月、三个月，另检查月龄。 -/\n"
                          f"def eligible (months days : Nat) : Prop := {expr}\n")
                self.assertEqual([f.days for f in hygiene.scan_source("Demo.lean", source)], expected)

    def test_opt_out_requires_a_real_line_comment(self) -> None:
        source = '''/-! 六个月内提出。 -/
def stringDays : String × Nat := ("-- time-period-approx-ok: placeholder", 180)
def rawDays : String × Nat := (r#"example " -- time-period-approx-ok: placeholder"#, 180)
/- nested /- -- time-period-approx-ok: ignored -/ -/
def blockDays : Nat := 180
def mixedDays : Nat := 180 /- -- time-period-approx-ok: ignored -/ -- time-period-approx-ok: 旧版对照
'''
        self.assertEqual([(f.decl_name, f.approved_reason) for f in hygiene.scan_source("Demo.lean", source)], [
            ("stringDays", None), ("rawDays", None), ("blockDays", None), ("mixedDays", "旧版对照"),
        ])

    def test_interpolated_strings_cannot_approve_approximations(self) -> None:
        source = '''/-! 期限六个月。 -/
def firstDays (d : Nat) : String × Nat := (s!"{"-- time-period-approx-ok: demo"}", d + 180)
def lastDays (d : Nat) : Nat × String := (d + 180, s!"{"-- time-period-approx-ok: demo"}")
def nestedDays : String × Nat := (s!"{s!"{"-- time-period-approx-ok: demo"}"}", 180)
def realDays : String × Nat := (s!"{"-- time-period-approx-ok: demo"}", 180) -- time-period-approx-ok: 旧版对照
'''
        self.assertEqual([(f.decl_name, f.approved_reason) for f in hygiene.scan_source("Demo.lean", source)], [
            ("firstDays", None), ("lastDays", None), ("nestedDays", None), ("realDays", "旧版对照"),
        ])

    def test_quoted_identifiers_keep_only_their_time_context(self) -> None:
        source = '''/-! 期限六个月。 -/
def «deadline» : Nat := 180
def «deadline 180» : Nat := 1
def «deadline -- time-period-approx-ok: demo» : Nat :=
  180
'''
        self.assertEqual([(f.decl_name, f.approved_reason) for f in hygiene.scan_source("Demo.lean", source)], [
            ("«deadline»", None), ("«deadline -- time-period-approx-ok: demo»", None),
        ])

    def test_literal_day_documentation_is_local_and_cannot_excuse_approximation(self) -> None:
        source = """/-- 另一项规定三个月。 -/
def termMonths : Nat := 3
/-- 第 22 条明文列举二孩、三孩（90 天）。 -/
@[inline]
def extendedDays : Nat := 90
/-- 第 22 条按 90 日近似。 -/
def approxDays : Nat := 90
/-- 规定三个月，明文另列 90 天。 -/
def mixedDays : Nat := 90
/-- 90 天。 -/
def unexplainedDays : Nat := 90
def quotedDays : String × Nat := ("明文列举 90 天", 90)
"""
        self.assertEqual([f.decl_name for f in hygiene.scan_source("Demo.lean", source)],
                         ["approxDays", "mixedDays", "unexplainedDays", "quotedDays"])

    def test_approximation_comment_with_arabic_digits_does_not_bypass_check(self) -> None:
        source = """import Init
/-! 法条规定六个月内；本模块按 180 日近似。 -/
def cutoffDay (startDay : Nat) : Nat := startDay + 180
"""
        findings = hygiene.scan_source("CnLaw/Semantics/Demo/ApproxComment.lean", source)
        self.assertEqual(len(findings), 1)
        self.assertIsNone(findings[0].approved_reason)

    def test_handles_nested_block_comments_and_strings(self) -> None:
        source = """import Init
/-! 六个月内。
/- nested comment with def fakeDays := 180 -/
still comment: startDay + 180
-/
def quotation : String := "180 days in a string literal"
"""
        self.assertEqual(hygiene.scan_source("CnLaw/Semantics/Demo/Comments.lean", source), [])

    def test_explicit_opt_out_marker_requires_non_empty_reason(self) -> None:
        annotated = """import Init
/-! 六个月内提出。 -/
-- time-period-approx-ok: legacy API compatibility witness
def legacySixMonthsDays : Nat := 180
def inlineDays : Nat := 180 -- time-period-approx-ok: explicit calibration baseline
"""
        findings = hygiene.scan_source("CnLaw/Semantics/Demo/Annotated.lean", annotated)
        self.assertEqual(len(findings), 2)
        self.assertEqual(findings[0].approved_reason, "legacy API compatibility witness")
        self.assertEqual(findings[1].approved_reason, "explicit calibration baseline")

        empty_reason = (
            "import Init\n"
            "/-! 六个月内提出。 -/\n"
            "-- time-period-approx-ok:" + "   \n"
            "def unapprovedDays : Nat := 180\n"
        )
        findings_bad = hygiene.scan_source("CnLaw/Semantics/Demo/EmptyReason.lean", empty_reason)
        self.assertEqual(len(findings_bad), 1)
        self.assertIsNone(findings_bad[0].approved_reason)


class TimePeriodHygieneIncrementalCliTests(unittest.TestCase):
    def run_git(self, cwd: Path, *args: str) -> str:
        return subprocess.check_output(
            ["git", *args], cwd=cwd, text=True, encoding="utf-8"
        ).strip()

    def test_check_topic_flags_only_newly_added_or_modified_lines(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            self.run_git(repo, "init")
            self.run_git(repo, "config", "user.email", "test@example.invalid")
            self.run_git(repo, "config", "user.name", "Test")

            legacy = repo / "CnLaw/Semantics/Demo/Legacy.lean"
            legacy.parent.mkdir(parents=True)
            legacy.write_text(
                "import Init\n/-! 六个月内提出。 -/\ndef legacyDays : Nat := 180\ndef helper : Nat := 1\n",
                encoding="utf-8", newline="\n",
            )
            self.run_git(repo, "add", ".")
            self.run_git(repo, "commit", "-m", "base")
            base_sha = self.run_git(repo, "rev-parse", "HEAD")

            # Editing an unrelated line in a legacy file must NOT fail.
            legacy.write_text(
                "import Init\n/-! 六个月内提出。 -/\ndef legacyDays : Nat := 180\ndef helper : Nat := 2\n",
                encoding="utf-8", newline="\n",
            )
            self.run_git(repo, "add", ".")
            self.run_git(repo, "commit", "-m", "touch unrelated line")
            with patch.object(hygiene, "ROOT", repo), contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(hygiene.main(["--check-topic", "--base", base_sha]), 0)

            # Adding a new fixed-day approximation file MUST fail.
            new_bad = repo / "CnLaw/Semantics/Demo/NewBad.lean"
            new_bad.write_text(
                "import Init\n/-! 一年内行使。 -/\ndef deadline (s : Nat) : Nat := s + 365\n",
                encoding="utf-8", newline="\n",
            )
            self.run_git(repo, "add", ".")
            self.run_git(repo, "commit", "-m", "add bad approx")
            buf = io.StringIO()
            with patch.object(hygiene, "ROOT", repo), contextlib.redirect_stdout(buf):
                self.assertEqual(hygiene.main(["--check-topic", "--base", base_sha]), 1)
            self.assertIn("NewBad.lean:3", buf.getvalue())
            self.assertIn("CnLaw.Kernel.TimePeriod", buf.getvalue())

            # Annotating the new approximation line explicitly passes with ADVISORY.
            new_bad.write_text(
                "import Init\n/-! 一年内行使。 -/\n"
                "def deadline (s : Nat) : Nat := s + 365 -- time-period-approx-ok: synthetic test\n",
                encoding="utf-8", newline="\n",
            )
            self.run_git(repo, "add", ".")
            self.run_git(repo, "commit", "-m", "annotate approx")
            buf2 = io.StringIO()
            with patch.object(hygiene, "ROOT", repo), contextlib.redirect_stdout(buf2):
                self.assertEqual(hygiene.main(["--check-topic", "--base", base_sha]), 0)
            self.assertIn("ADVISORY", buf2.getvalue())

    def test_incremental_check_isolates_months_literal_days_and_approval_comments(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            self.run_git(repo, "init")
            self.run_git(repo, "config", "user.email", "test@example.invalid")
            self.run_git(repo, "config", "user.name", "Test")
            path = repo / "CnLaw/Semantics/Demo/Mixed.lean"
            path.parent.mkdir(parents=True)
            before = """/-! 另增 1–3 个月，另有一年、六个月的期限。 -/

/-- 第 22 条明文列举二孩、三孩（90 天）。 -/
def extendedDays : Option Nat := some 90
"""
            path.write_text(before, encoding="utf-8")
            self.run_git(repo, "add", "--", str(path))
            self.run_git(repo, "commit", "-m", "base")
            base = self.run_git(repo, "rev-parse", "HEAD")
            after = before.replace("some 90", "some (90 : Nat)") + """
def eligible (months days : Nat) : Prop := months ≤ 180 ∧ days ≤ 365
def deadline (d : Nat) : String × Nat := ("-- time-period-approx-ok: placeholder", d + 180)
"""
            path.write_text(after, encoding="utf-8")
            self.run_git(repo, "add", "--", str(path))
            self.run_git(repo, "commit", "-m", "edit daily rule and add approximations")
            for args in (["--check-topic", "--base", base], ["--files", str(path)]):
                output = io.StringIO()
                with patch.object(hygiene, "ROOT", repo), contextlib.redirect_stdout(output):
                    self.assertEqual(hygiene.main(args), 1)
                self.assertNotIn("extendedDays", output.getvalue())
                self.assertNotIn("ADVISORY", output.getvalue())
                self.assertIn("(eligible): fixed-day 365", output.getvalue())
                self.assertIn("(deadline): fixed-day 180", output.getvalue())

    def test_product_is_advisory_without_weakening_literal_gate(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            path = root / "Demo.lean"
            for expr, rc in (("6 * 30", 0), ("6 * 30 + 180", 1)):
                path.write_text(f"/-- 六个月内。 -/\ndef deadlineDays : Nat := {expr}\n", encoding="utf-8")
                output = io.StringIO()
                with patch.object(hygiene, "ROOT", root), contextlib.redirect_stdout(output):
                    self.assertEqual(hygiene.main(["--files", str(path)]), rc)
                self.assertIn("ADVISORY" if rc == 0 else "ERROR", output.getvalue())

    def test_check_topic_without_base_is_noop(self) -> None:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            self.assertEqual(hygiene.main(["--check-topic"]), 0)
        self.assertIn("skipped", buf.getvalue())


if __name__ == "__main__":
    unittest.main()
