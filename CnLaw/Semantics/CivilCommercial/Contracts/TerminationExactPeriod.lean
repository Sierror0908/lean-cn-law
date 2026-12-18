import CnLaw.Kernel.StatutoryHolidayCalendar
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Shared.GregorianPeriodBounds
import CnLaw.Semantics.CivilCommercial.Contracts.Termination

/-!
# CnLaw.Semantics.CivilCommercial.Contracts.TerminationExactPeriod

Topic-level exact Gregorian + `StatutoryHolidayCalendar` adapter for Civil Code Art. 564(2)
contract termination-right 1-year exclusion period (`Termination.lean`, tracking `#2260`).
-/

namespace CnLaw.Semantics.ExactPeriodRetrospectiveBridge

open CnLaw CnLaw.LawSource CnLaw.LegalModel
open CnLaw.TimePeriod
open CnLaw.Semantics.ContractTermination

/-- Exact Gregorian 1-year statutory termination-right exclusion period (Civil Code Art. 564(2)):
compares `exerciseDay` against the exact 1-calendar-year deadline from `knownGroundDay`
(and any earlier demand-plus-grace expiry `demandEndDay`). Without a known ground,
an expiry alone can show lateness but cannot establish that the window has opened. -/
@[legal_model] def evaluateTerminationRightPeriodExact
    (cal : StatutoryHolidayCalendar)
    (knownGroundDay exerciseDay : Option Ymd)
    (demandEndDay : Option Ymd := none)
    (policy : HolidayPolicy := .rolloverToNextWorkday)
    (demandDay : Option Ymd := none) :
    TimeOutcome TerminationRightStatus :=
  let reversedDemand := match demandDay, demandEndDay with
    | some start, some finish => finish.lt start
    | _, _ => false
  if !optionYmdValid knownGroundDay || !optionYmdValid exerciseDay ||
      !optionYmdValid demandDay || !optionYmdValid demandEndDay then
    .unknown .invalidDate
  else if reversedDemand then .unknown .chronologyViolation
  else
    match exerciseDay with
    | none => .determined .unexercised
    | some e =>
      match knownGroundDay with
      | none =>
        match demandDay, demandEndDay with
        | _, none => .determined .undeterminedNoStart
        | none, some d => .determined (if d.lt e then .extinguished else .undeterminedNoStart)
        | some dm, some d =>
          if e.lt dm then .determined .undeterminedNoStart
          else if d.lt e then .determined .extinguished
          else .determined .alive
      | some k =>
        if e.lt k then .determined .undeterminedNoStart
        else
          match demandEndDay with
          | some d =>
            if d.lt e then .determined .extinguished
            else
              match cal.computePeriodEnd k (.years 1) .excludeStartDay policy with
              | .unknown reason => .unknown reason
              | .determined oneYearEnd =>
                if e.le oneYearEnd then .determined .alive
                else .determined .extinguished
          | none =>
            match cal.computePeriodEnd k (.years 1) .excludeStartDay policy with
            | .unknown reason => .unknown reason
            | .determined oneYearEnd =>
              if e.le oneYearEnd then .determined .alive
              else .determined .extinguished

/-- The end of the demand window alone cannot establish a timely exercise. -/
theorem termination_missing_starts_never_alive
    (cal : StatutoryHolidayCalendar) (policy : HolidayPolicy) (e d : Option Ymd) :
    evaluateTerminationRightPeriodExact cal none e d policy ≠ .determined .alive := by
  cases e <;> cases d <;> simp [evaluateTerminationRightPeriodExact, optionYmdValid] <;>
    split <;> simp_all <;> split <;> simp

/-- Independent demand-expiry short-circuit (Civil Code Art. 564(2)): once dates are valid,
chronologically consistent, and `exerciseDay` has already passed `demandEndDay` (with `k ≤ e`),
the termination right is independently `.determined .extinguished` even if the calendar lacks
holiday data for the 1-year deadline from `knownGroundDay`. -/
theorem termination_expired_demand_independent_of_calendar
    (cal : StatutoryHolidayCalendar) (policy : HolidayPolicy)
    {k e d : Ymd} (demandDay : Option Ymd)
    (hk : k.valid = true) (he : e.valid = true) (hd : d.valid = true)
    (hdm : optionYmdValid demandDay = true)
    (hord : match demandDay with | some start => d.lt start = false | none => True)
    (hke : k.toOrdinal ≤ e.toOrdinal) (hde : d.toOrdinal < e.toOrdinal) :
    evaluateTerminationRightPeriodExact cal (some k) (some e) (some d) policy demandDay =
      .determined .extinguished := by
  have hnotlt : e.lt k = false := by
    cases h : e.lt k
    · rfl
    · have := (toOrdinal_lt_iff he hk).mpr h; omega
  have hdlt : d.lt e = true := (toOrdinal_lt_iff hd he).mp hde
  unfold evaluateTerminationRightPeriodExact
  cases demandDay with
  | none =>
    simp only [optionYmdValid, hk, he, hd, Bool.not_true, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, hnotlt, hdlt]
  | some dm =>
    simp only [optionYmdValid] at hdm
    simp only [optionYmdValid, hk, he, hd, hdm, hord, Bool.not_true, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, hnotlt, hdlt]

/-- When `exerciseDay` is still within `demandEndDay` (and `k ≤ e`), the 1-year calendar
deadline from `knownGroundDay` is still required, so missing/conflicting holiday data
preserves `.unknown reason`. -/
theorem termination_within_demand_preserves_calendar_unknown
    (cal : StatutoryHolidayCalendar) (policy : HolidayPolicy)
    {k e d : Ymd} (demandDay : Option Ymd) {reason : TimeUnknownReason}
    (hk : k.valid = true) (he : e.valid = true) (hd : d.valid = true)
    (hdm : optionYmdValid demandDay = true)
    (hord : match demandDay with | some start => d.lt start = false | none => True)
    (hke : k.toOrdinal ≤ e.toOrdinal) (hed : e.toOrdinal ≤ d.toOrdinal)
    (hunk : cal.computePeriodEnd k (.years 1) .excludeStartDay policy = .unknown reason) :
    evaluateTerminationRightPeriodExact cal (some k) (some e) (some d) policy demandDay =
      .unknown reason := by
  have hnotlt : e.lt k = false := by
    cases h : e.lt k
    · rfl
    · have := (toOrdinal_lt_iff he hk).mpr h; omega
  have hnotdlt : d.lt e = false := by
    cases h : d.lt e
    · rfl
    · have := (toOrdinal_lt_iff hd he).mpr h; omega
  unfold evaluateTerminationRightPeriodExact
  cases demandDay with
  | none =>
    simp only [optionYmdValid, hk, he, hd, Bool.not_true, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, hnotlt, hnotdlt, hunk]
  | some dm =>
    simp only [optionYmdValid] at hdm
    simp only [optionYmdValid, hk, he, hd, hdm, hord, Bool.not_true, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, hnotlt, hnotdlt, hunk]

/-- With only a documented demand window, the exact adapter agrees with
the original evaluator for every exercise date, including dates before the demand. -/
theorem termination_demand_only_agrees
    (cal : StatutoryHolidayCalendar) (policy : HolidayPolicy) {dm d e : Ymd}
    (hm : dm.valid = true) (hd : d.valid = true) (he : e.valid = true)
    (ordered : dm.toOrdinal ≤ d.toOrdinal) :
    evaluateTerminationRightPeriodExact cal none (some e) (some d) policy (some dm) =
      .determined (evaluateTerminationRightPeriod
        ⟨none, none, some dm.toOrdinal, some (d.toOrdinal - dm.toOrdinal), some e.toOrdinal⟩) := by
  have total : dm.toOrdinal + (d.toOrdinal - dm.toOrdinal) = d.toOrdinal := by omega
  simp [evaluateTerminationRightPeriodExact, optionYmdValid, he, hm, hd,
    ← toOrdinal_lt_iff hd hm, ← toOrdinal_lt_iff he hm, ← toOrdinal_lt_iff hd he,
    Nat.not_lt.mpr ordered, evaluateTerminationRightPeriod, total]
  split
  · rfl
  · split
    · rename_i h
      rw [ite_eq_right (Nat.not_le.mpr h)]
    · rename_i h
      rw [ite_eq_left (Nat.le_of_not_gt h)]

@[legal_source] def civilCodeArt564p2Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 564, "2"⟩
  quotation := "法律没有规定或者当事人没有约定解除权行使期限，自解除权人知道或者应当知道解除事由之日起一年内不行使，或者经对方催告后在合理期限内不行使的，该权利消灭。"

@[legal_model] def terminationPeriodExactModel :
    LegalModel (StatutoryHolidayCalendar → Option Ymd → Option Ymd → Option Ymd → HolidayPolicy → Option Ymd → TimeOutcome TerminationRightStatus) :=
  ⟨{ source := civilCodeArt564p2Source, methods := [.literal]
     conclusion := "法定解除权无约定或法定期间时，按知道或者应当知道解除事由之日起一年公历除斥期间核算，并与催告合理期限取早。"
     scopeNote := "仅核算第 564 条第 2 款期间边界。知道日与催告日均缺失时，仅凭届满日不能认定行使在期限内。"
     externalFacts := ["法定节假日日历表、知道解除事由日、催告日、催告合理期限届满日与行使日。"] },
    @evaluateTerminationRightPeriodExact⟩

end CnLaw.Semantics.ExactPeriodRetrospectiveBridge
