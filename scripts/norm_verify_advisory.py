"""Non-blocking diagnostic pilot: Python proposes spans; Lean checks witnesses."""

import pathlib
import re
import subprocess
import tempfile

from legal_numeric_parse import parse_at, Token

ROOT = pathlib.Path(__file__).resolve().parents[1]
LAW = ROOT / "corpus/civil_code_general.md"
SHARED = "CnLaw/Semantics/Shared/ComparisonConditions"
LEAN = ["lake", "env", "lean"]
NS = "CnLaw.Semantics.ComparisonConditions"


def parse_diagnostic_span(text: str, start: int, end: int) -> Token | None:
    """Do not propose a bound from a span that clips an adjacent negation."""
    if not 0 <= start < end <= len(text):
        return None
    # This is a conservative selection check, not a scope parser.
    if text[:start].rstrip().endswith(("不", "未", "不得", "不能", "无须", "无需")):
        return None
    return parse_at(text, start, end)


def anchor(text: str, quote: str) -> Token:
    assert text.count(quote) == 1, quote
    start = text.index(quote)
    t = parse_diagnostic_span(text, start, start + len(quote))
    assert t is not None and t.text == quote
    return t


def typed(t: Token, basis: str) -> str:
    assert t.op in {"lt", "le", "ge", "gt"}
    assert t.unit in {"calendarDay", "workingDay", "calendarMonth", "count", "yuan"}
    assert basis in {"syntheticBasis", "suspensionBasis"}
    return f"⟨.{t.op}, {t.amount}, .{t.unit}, {basis}⟩"


def main() -> None:
    subprocess.run(["lake", "build", "CnLawNormVerify",
                    "CnLaw.Semantics.Social.LaborContract.Basic"], cwd=ROOT, check=True)
    art = LAW.read_text().split("第一百九十四条 ", 1)[1].split("第一百九十五条 ", 1)[0]
    clause = next(p for p in art.splitlines() if p.startswith("自中止时效"))
    deadline = anchor(clause, "满六个月")
    synthetic = anchor("合成算例：办理期限不满十日。", "不满十日")
    residual = re.search(r"(?m)^（五）(?P<tail>其他[^。\n]+)。$", art)
    assert residual is not None and residual["tail"] == "其他导致权利人不能行使请求权的障碍"
    assert parse_diagnostic_span("平等", 0, 2) is None
    assert parse_diagnostic_span("不超过十日", 0, len("不超过十日")).op == "le"
    assert parse_diagnostic_span("十个工作日以内", 0, len("十个工作日以内")).unit == "workingDay"
    assert parse_diagnostic_span("不满十日", 0, 4).op == "lt"
    with tempfile.TemporaryDirectory(prefix="norm-verify-") as w:
        tmp = pathlib.Path(w)
        contents = f"""import {SHARED.replace('/', '.')}
import CnLawNormVerify.Pilot
import CnLawNormVerify.ExactTimePeriod
import CnLaw.Semantics.Social.LaborContract.Basic
open {NS}
open CnLaw.Semantics.PrescriptionSuspensionWindow (sixMonthsDays)
-- Registered hand-written witnesses for Art. 19 and Art. 194(1)(5).
open CnLaw.Semantics.LaborContract
example : sixMonthProbationThreshold.holds 35 = false ∧
    sixMonthProbationThreshold.holds 36 = true ∧
    maxProbationMonths (.fixedTerm 35) = 2 ∧ maxProbationMonths (.fixedTerm 36) = 6 :=
  ⟨by decide, (sixMonthProbationThreshold_iff 36).2 probation_cliff_at_36_months.2,
    probation_cliff_at_36_months⟩
open CnLaw.Semantics.PrescriptionSuspensionWindow (assessArt194Obstacle assessSuspension)
example : assessSuspension ⟨0, 230, 50⟩ .negated none = .undetermined := rfl
example : assessArt194Obstacle .negated none = .undetermined := rfl
example : assessArt194Obstacle .negated (some .negated) = .negated := rfl
example : assessArt194Obstacle .negated (some .established) = .established := rfl
def syntheticBasis : Basis := ⟨"days after receipt", "same calendar-day convention (fixture)"⟩
def suspensionBasis : Basis := ⟨"Art. 194(2), post-suspension deadline", "requires calendar comparison"⟩
example : Bound.disagreesAt {typed(synthetic, 'syntheticBasis')} ⟨.le, 10, .calendarDay, syntheticBasis⟩ 10 =
    some true := by decide
example : Bound.disagreesAt {typed(synthetic, 'syntheticBasis')}
    ⟨.le, 10, .calendarDay, ⟨"days after appeal", "same calendar-day convention (fixture)"⟩⟩
    10 = none := by decide
example : Bound.disagreesAt {typed(deadline, 'suspensionBasis')} ⟨.ge, sixMonthsDays, .calendarDay, suspensionBasis⟩ sixMonthsDays =
    none := by decide
example : Bound.disagreesAt {typed(deadline, 'suspensionBasis')} ⟨.ge, 6, .calendarMonth, suspensionBasis⟩ 6 =
    some false := by decide
example : Residual.assess (Facts := Nat) .unresolved .negated 0 =
    .undetermined := by decide
example : Residual.assess (Facts := Nat) .unresolved .established 0 =
    .established := by decide
example : Residual.assess (Facts := Nat) .closed .undetermined 0 =
    .undetermined := by decide
example : Residual.assess (.explicit (fun n : Nat => if n = 3 then .established else .negated))
    .negated 3 = .established := by decide
"""
        f = tmp / "Check.lean"
        f.write_text(contents)
        subprocess.run(LEAN + [str(f)], cwd=ROOT, check=True)
    print("WARNING [synthetic, Lean witness] <10 calendar days vs ≤10: day 10.")
    print("WARNING [Civil Code 194(2), legacy 180-day model] 6 calendar months vs 180 days: units differ; no automatic conversion.")
    print("ALIGNED [Civil Code 194(2), StatutoryTimePeriodBridge] exact 6 calendar months (181–184 days, e.g. 2024-03-11 → 2024-09-11 = 184 days) + Art. 194(1)(5) residual preserved.")
    print(f"REVIEW [Civil Code 194(1), item 5] explicit residual, not automatically adjudicated: {residual['tail']}")
    print("All checks are informational; no PR/CI gate was changed.")


if __name__ == "__main__":
    main()
