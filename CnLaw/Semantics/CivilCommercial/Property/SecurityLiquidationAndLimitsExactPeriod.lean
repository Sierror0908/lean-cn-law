import CnLaw.Kernel.StatutoryHolidayCalendar
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Shared.GregorianPeriodBounds
import CnLaw.Semantics.CivilCommercial.Property.SecurityLiquidationAndLimits

/-!
# CnLaw.Semantics.CivilCommercial.Property.SecurityLiquidationAndLimitsExactPeriod

Topic-level exact Gregorian + `StatutoryHolidayCalendar` adapter for Civil Code Art. 423(2)
maximum-amount mortgage 2-year crystallization threshold (`SecurityLiquidationAndLimits.lean`,
tracking `#2260`).
-/

namespace CnLaw.Semantics.ExactPeriodRetrospectiveBridge

open CnLaw CnLaw.LawSource CnLaw.LegalModel
open CnLaw.TimePeriod
open CnLaw.Semantics.SecurityLiquidationAndLimits

/-- Exact Gregorian 2-year request threshold for maximum-amount mortgage crystallization
without an agreed period (Civil Code Art. 423(2)): party may request crystallization once
2 calendar years have elapsed since `setupDay`. -/
@[legal_model] def isMaxMortgageCrystallizedByTwoYearRequestExact
    (cal : StatutoryHolidayCalendar) (setupDay reqDay queryDay : Ymd)
    (policy : HolidayPolicy := .noRollover) : TimeOutcome Bool :=
  if !setupDay.valid || !reqDay.valid || !queryDay.valid then .unknown .invalidDate
  else
    match cal.computePeriodEnd setupDay (.years 2) .excludeStartDay policy with
    | .unknown reason => .unknown reason
    | .determined twoYearEnd =>
      .determined (twoYearEnd.le reqDay && reqDay.le queryDay)

/-- Invalid date input fails closed for Civil Code Art. 423(2) exact 2-year crystallization check. -/
theorem maxMortgageCrystallized_invalid_date_fails_closed
    (cal : StatutoryHolidayCalendar) (setupDay reqDay queryDay : Ymd) (policy : HolidayPolicy)
    (hinv : setupDay.valid = false ∨ reqDay.valid = false ∨ queryDay.valid = false) :
    isMaxMortgageCrystallizedByTwoYearRequestExact cal setupDay reqDay queryDay policy =
      .unknown .invalidDate := by
  unfold isMaxMortgageCrystallizedByTwoYearRequestExact
  rcases hinv with h | h | h <;> simp [h]

/-- Two-sided exact 2-year threshold characterization for Civil Code Art. 423(2):
requests before `twoYearEnd` (or queries before `reqDay`) return `.determined false`,
while requests on or after `twoYearEnd` queried on or after `reqDay` return `.determined true`. -/
theorem maxMortgageCrystallized_exact_two_year_boundary
    {cal : StatutoryHolidayCalendar} {setupDay reqDay queryDay twoYearEnd : Ymd}
    {policy : HolidayPolicy}
    (hs : setupDay.valid = true) (hr : reqDay.valid = true) (hq : queryDay.valid = true)
    (h : cal.computePeriodEnd setupDay (.years 2) .excludeStartDay policy = .determined twoYearEnd) :
    (reqDay.toOrdinal < twoYearEnd.toOrdinal →
      isMaxMortgageCrystallizedByTwoYearRequestExact cal setupDay reqDay queryDay policy =
        .determined false) ∧
    (twoYearEnd.toOrdinal ≤ reqDay.toOrdinal ∧ reqDay.toOrdinal ≤ queryDay.toOrdinal →
      isMaxMortgageCrystallizedByTwoYearRequestExact cal setupDay reqDay queryDay policy =
        .determined true) ∧
    (queryDay.toOrdinal < reqDay.toOrdinal →
      isMaxMortgageCrystallizedByTwoYearRequestExact cal setupDay reqDay queryDay policy =
        .determined false) := by
  have hendV : twoYearEnd.valid = true := computePeriodEnd_valid h
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    have hnotle : twoYearEnd.le reqDay = false := by
      cases h' : twoYearEnd.le reqDay
      · rfl
      · have := (ymd_le_iff_toOrdinal_le hendV hr).mp h'; omega
    unfold isMaxMortgageCrystallizedByTwoYearRequestExact
    simp only [hs, hr, hq, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      h, hnotle, Bool.false_and]
  · rintro ⟨h1, h2⟩
    have hle1 : twoYearEnd.le reqDay = true := (ymd_le_iff_toOrdinal_le hendV hr).mpr h1
    have hle2 : reqDay.le queryDay = true := (ymd_le_iff_toOrdinal_le hr hq).mpr h2
    unfold isMaxMortgageCrystallizedByTwoYearRequestExact
    simp only [hs, hr, hq, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      h, hle1, hle2, Bool.and_self]
  · intro hlt
    have hnotle : reqDay.le queryDay = false := by
      cases h' : reqDay.le queryDay
      · rfl
      · have := (ymd_le_iff_toOrdinal_le hr hq).mp h'; omega
    unfold isMaxMortgageCrystallizedByTwoYearRequestExact
    simp only [hs, hr, hq, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      h, hnotle, Bool.and_false]

@[legal_source] def civilCodeArt423Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 423, "1"⟩
  quotation := "有下列情形之一的，抵押权人的债权确定：（一）约定的债权确定期间届满；（二）没有约定债权确定期间或者约定不明确，抵押权人或者抵押人自最高额抵押权设立之日起满二年后请求确定债权；（三）新的债权不可能发生；（四）抵押权人知道或者应当知道抵押财产被查封、扣押；（五）债务人、抵押人被宣告破产或者解散；（六）法律规定债权确定的其他情形。"

@[legal_model] def maxMortgageCrystallizationExactModel :
    LegalModel (StatutoryHolidayCalendar → Ymd → Ymd → Ymd → HolidayPolicy → TimeOutcome Bool) :=
  ⟨{ source := civilCodeArt423Source, methods := [.literal]
     conclusion := "无约定债权确定期间时，最高额抵押权设立满二年按公历二年核算。"
     scopeNote := "仅核算第 423 条第（二）项满二年请求确定债权之时间门槛。"
     externalFacts := ["法定节假日日历表、最高额抵押权设立日、请求确定日与核查日。"] },
    @isMaxMortgageCrystallizedByTwoYearRequestExact⟩

end CnLaw.Semantics.ExactPeriodRetrospectiveBridge
