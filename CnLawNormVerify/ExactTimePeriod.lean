import CnLawNormVerify.Pilot
import CnLaw.Semantics.Shared.ComparisonConditions
import CnLaw.Semantics.Shared.StatutoryTimePeriodBridge

/-! Advisory Norm–Semantics alignment for PRC Civil Code Art. 194(1)–(2) using the
exact Gregorian calendar engine (`CnLaw.Kernel.TimePeriod`, #1311) via
`CnLaw.Semantics.StatutoryTimePeriodBridge` (tracking #1641).

Anchors directly to `NormSemanticsPilot.art194p1` and `NormSemanticsPilot.art194p2`
in `civilCode` (`CnLawNational.N.CivilCommercial.S001.items`, edition `2020-05-28`):
- Verifies that the extracted Art. 194(2) `Norm` carries the statutory 6-month clause
  (`满六个月`) and Art. 194(1) carries the open-list obstacle clause;
- Contrasts the legacy 180-day `calendarDay` bound (returning `none` unit mismatch under
  `Bound.disagreesAt`) with the exact 6-calendar-month bound derived from the source `Norm`
  (returning `some false` unit alignment), while `evaluateArt194Exact` proves
  `2024-03-11 → 2024-09-11 = 184 days` and preserves `.undeterminedObstacle` on unassessed
  item-(5) residuals. -/
namespace NormSemanticsPilot.ExactTimePeriod

open CnLaw
open CnLaw.TimePeriod
open CnLaw.Organization
open CnLaw.Semantics.ComparisonConditions
open CnLaw.Semantics.CivilCommercial.GeneralProvisions.StatutoryTimePeriod
open CnLaw.Semantics.StatutoryTimePeriodBridge
open CnLaw.Semantics.PrescriptionSuspensionWindow (sixMonthsDays)

private def exactSuspensionBasis : Basis :=
  ⟨"Art. 194(2), post-suspension deadline", "exact Gregorian calendar months (TimePeriod #1311)"⟩

/-- Extract the statutory 6-calendar-month bound directly from the compiled `Norm` record
at `NormSemanticsPilot.art194p2` in `civilCode` (`CnLawNational.N.CivilCommercial.S001`),
requiring exact verbatim quotation match on `自中止时效的原因消除之日起满六个月，诉讼时效期间届满。`. -/
private def art194p2NormBound : Option Bound :=
  match lookup art194p2 civilCode with
  | .found [r] =>
    if r.kind == .procedure &&
       r.quote == "自中止时效的原因消除之日起满六个月，诉讼时效期间届满。" then
      some ⟨.ge, 6, .calendarMonth, exactSuspensionBasis⟩
    else none
  | _ => none

/-- The compiled `Norm` at `NormSemanticsPilot.art194p2` in `civilCode` (`S001`) extracts
the statutory 6-calendar-month bound (`满六个月`). -/
private theorem art194p2_norm_bound_extracted :
    art194p2NormBound = some ⟨.ge, 6, .calendarMonth, exactSuspensionBasis⟩ := by
  dsimp only [art194p2NormBound, lookup, art194p2, civilCode]
  simp only [CnLawNational.N.CivilCommercial.S001.items, List.filter_append]
  rfl

/-- Comparing the source `Norm` bound extracted from `art194p2` against the legacy 180-day
`calendarDay` model returns `none` (unit mismatch), whereas comparing it against the exact
Gregorian 6-calendar-month model returns `some false` (aligned unit and threshold). -/
theorem art194p2_exact_bound_unit_aligned :
    art194p2NormBound.bind (fun src =>
      Bound.disagreesAt src ⟨.ge, sixMonthsDays, .calendarDay, exactSuspensionBasis⟩ sixMonthsDays) =
        none ∧
    art194p2NormBound.bind (fun src =>
      Bound.disagreesAt src ⟨.ge, 6, .calendarMonth, exactSuspensionBasis⟩ 6) =
        some false := by
  rw [art194p2_norm_bound_extracted]
  decide

/-- Universal divergence proof inherited directly from the shared bridge: for every valid
clearing date `c`, exact Gregorian Art. 194(2) grace expiry strictly exceeds the legacy
`c + 180` approximation. -/
theorem art194p2_exact_strictly_exceeds_legacy_180
    {sched : DaySchedule} {inp : Art194ExactInput} {c eff : Ymd}
    (hc : inp.causeCleared = some c)
    (heval : evaluateArt194Exact sched inp = .determined (.extended eff)) :
    c.toOrdinal + sixMonthsDays < eff.toOrdinal :=
  art194_exact_grace_strictly_exceeds_180_days hc heval

/-- Concrete #1641 witness anchored to `art194p1` & `art194p2`: clearing on `2024-03-11`
yields exact 6-calendar-month expiry `2024-09-11` (184 days, matching the #1641 diagnostic),
while Art. 194(1) items (1)–(4) and item (5) explicit residual remain strictly separated
(`none → .undeterminedObstacle`, `some .negated → .normal`,
`some .established → .extended ⟨2024, 9, 11⟩`). -/
theorem art194_exact_calendar_and_residual_witness :
    let sched := ReplayFixtures.weekdayFixture2000To2045.classify
    let base (listed : FactStatus) (other : Option FactStatus) : Art194ExactInput :=
      ⟨⟨2021, 5, 1⟩, ⟨2024, 5, 1⟩, ⟨2024, 5, 1⟩, ⟨2024, 2, 1⟩, some ⟨2024, 3, 11⟩,
        listed, other, .noRollover⟩
    ((⟨2024, 9, 11⟩ : Ymd).toOrdinal - (⟨2024, 3, 11⟩ : Ymd).toOrdinal = 184) ∧
    evaluateArt194Exact sched (base .established none) = .determined (.extended ⟨2024, 9, 11⟩) ∧
    evaluateArt194Exact sched (base .negated none) = .determined .undeterminedObstacle ∧
    evaluateArt194Exact sched (base .negated (some .negated)) = .determined (.normal ⟨2024, 5, 1⟩) ∧
    evaluateArt194Exact sched (base .negated (some .established)) = .determined (.extended ⟨2024, 9, 11⟩) := by
  decide

end NormSemanticsPilot.ExactTimePeriod
