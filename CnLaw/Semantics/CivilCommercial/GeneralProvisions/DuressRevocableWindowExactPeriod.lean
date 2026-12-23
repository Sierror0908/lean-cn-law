import CnLaw.Kernel.StatutoryHolidayCalendar
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Shared.GregorianPeriodBounds
import CnLaw.Semantics.CivilCommercial.GeneralProvisions.DuressRevocableWindow

/-!
# CnLaw.Semantics.CivilCommercial.GeneralProvisions.DuressRevocableWindowExactPeriod

Topic-level exact Gregorian + `StatutoryHolidayCalendar` adapter for Civil Code
Art. 152(1)(2) & (2) duress revocation 1-year window and 5-year outer ceiling
(`DuressRevocableWindow.lean`, tracking `#2260`).
-/

namespace CnLaw.Semantics.ExactPeriodRetrospectiveBridge

open CnLaw CnLaw.LawSource CnLaw.LegalModel
open CnLaw.TimePeriod
open CnLaw.Semantics.DuressRevocableWindow

/-- Exact Gregorian 1-year duress revocation period from `coercionEndDay` coupled with the
Art. 152(2) 5-year absolute outer ceiling from `actDay`.
Independent-branch priority: once dates are valid and chronologically consistent (`actDay ≤ claimDay`),
if either the 5-year ceiling or the 1-year window has independently expired, returns
`.determined .extinguished` even when the other branch lacks holiday-calendar coverage;
if neither branch has independently confirmed expiry and a required calendar date is uncovered,
fails closed to `.unknown reason`. -/
@[legal_model] def evaluateDuressRevocationExact
    (cal : StatutoryHolidayCalendar)
    (actDay : Ymd) (coercionEndDay : Option Ymd) (claimDay : Ymd)
    (policy : HolidayPolicy := .rolloverToNextWorkday) :
    TimeOutcome RevocationStatus :=
  if !actDay.valid || !claimDay.valid || !optionYmdValid coercionEndDay then .unknown .invalidDate
  else if claimDay.lt actDay then .unknown .chronologyViolation
  else
    let fiveYearRes := cal.computePeriodEnd actDay (.years 5) .excludeStartDay policy
    let oneYearRes :=
      match coercionEndDay with
      | none => none
      | some cEnd => some (cal.computePeriodEnd cEnd (.years 1) .excludeStartDay policy)
    match fiveYearRes, oneYearRes with
    | .determined fiveYearEnd, _ =>
      if fiveYearEnd.lt claimDay then .determined .extinguished
      else
        match oneYearRes with
        | none => .determined .unterminated
        | some (.unknown reason) => .unknown reason
        | some (.determined oneYearEnd) =>
          let effEnd := minYmd oneYearEnd fiveYearEnd
          .determined (if claimDay.le effEnd then .timely else .extinguished)
    | .unknown reason, some (.determined oneYearEnd) =>
      if oneYearEnd.lt claimDay then .determined .extinguished
      else .unknown reason
    | .unknown reason, _ => .unknown reason

/-- Independent-branch priority (Art. 152(1)(2)): when dates are valid and `act ≤ claim`,
if the 1-year window from `coercionEnd` has independently expired (`oneYearEnd < claim`),
missing holiday data on the 5-year outer ceiling cannot downgrade `.determined .extinguished`
to `.unknown`. -/
theorem duress_one_year_expired_independent_of_five_year_calendar
    {cal : StatutoryHolidayCalendar} {act cEnd claim oneYearEnd : Ymd} {policy : HolidayPolicy}
    (ha : act.valid = true) (hce : cEnd.valid = true) (hc : claim.valid = true)
    (hchron : claim.lt act = false)
    (h1 : cal.computePeriodEnd cEnd (.years 1) .excludeStartDay policy = .determined oneYearEnd)
    (hexp : oneYearEnd.lt claim = true) :
    evaluateDuressRevocationExact cal act (some cEnd) claim policy = .determined .extinguished := by
  unfold evaluateDuressRevocationExact
  simp only [optionYmdValid, ha, hce, hc, Bool.not_true, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte, hchron, h1]
  cases h5 : cal.computePeriodEnd act (.years 5) .excludeStartDay policy with
  | unknown _ => simp [hexp]
  | determined fiveEnd =>
    simp only
    by_cases h5exp : fiveEnd.lt claim = true
    · simp [h5exp]
    · simp only [h5exp, Bool.false_eq_true, ↓reduceIte]
      have h1v : oneYearEnd.valid = true := computePeriodEnd_valid h1
      have h5v : fiveEnd.valid = true := computePeriodEnd_valid h5
      have hminV : (minYmd oneYearEnd fiveEnd).valid = true := by
        unfold minYmd; split <;> assumption
      have h1lt : oneYearEnd.toOrdinal < claim.toOrdinal := (toOrdinal_lt_iff h1v hc).mpr hexp
      have hminle : (minYmd oneYearEnd fiveEnd).toOrdinal ≤ oneYearEnd.toOrdinal := by
        unfold minYmd
        split
        · exact Nat.le_refl _
        · rename_i hle
          have hnot : ¬ oneYearEnd.toOrdinal ≤ fiveEnd.toOrdinal := by
            intro hle'; exact hle ((ymd_le_iff_toOrdinal_le h1v h5v).mpr hle')
          omega
      have hnotle : claim.le (minYmd oneYearEnd fiveEnd) = false := by
        cases hle : claim.le (minYmd oneYearEnd fiveEnd)
        · rfl
        · have := (ymd_le_iff_toOrdinal_le hc hminV).mp hle; omega
      simp [hnotle]

/-- Independent-branch priority (Art. 152(2)): when dates are valid and `act ≤ claim`,
if the 5-year absolute outer ceiling from `act` has independently expired (`fiveYearEnd < claim`),
missing holiday data on the 1-year branch cannot downgrade `.determined .extinguished` to `.unknown`. -/
theorem duress_five_year_expired_independent_of_one_year_calendar
    {cal : StatutoryHolidayCalendar} {act claim fiveYearEnd : Ymd} {coercionEnd : Option Ymd}
    {policy : HolidayPolicy}
    (ha : act.valid = true) (hc : claim.valid = true) (hce : optionYmdValid coercionEnd = true)
    (hchron : claim.lt act = false)
    (h5 : cal.computePeriodEnd act (.years 5) .excludeStartDay policy = .determined fiveYearEnd)
    (hexp : fiveYearEnd.lt claim = true) :
    evaluateDuressRevocationExact cal act coercionEnd claim policy = .determined .extinguished := by
  unfold evaluateDuressRevocationExact
  simp only [ha, hc, hce, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    hchron, h5, hexp]

/-- A request before the act is chronologically inconsistent regardless of
holiday coverage or whether coercion has ended. -/
theorem duress_claim_before_act_rejected
    (cal : StatutoryHolidayCalendar) (policy : HolidayPolicy) {act claim : Ymd}
    {coercionEnd : Option Ymd} (ha : act.valid = true) (hc : claim.valid = true)
    (hv : ∀ d ∈ coercionEnd, d.valid = true) (h : claim.lt act = true) :
    evaluateDuressRevocationExact cal act coercionEnd claim policy = .unknown .chronologyViolation := by
  cases coercionEnd <;> simp_all [evaluateDuressRevocationExact, optionYmdValid]

@[legal_source] def civilCodeArt152p1Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 152, "1"⟩
  quotation := "有下列情形之一的，撤销权消灭：（一）当事人自知道或者应当知道撤销事由之日起一年内、重大误解的当事人自知道或者应当知道撤销事由之日起九十日内没有行使撤销权；（二）当事人受胁迫，自胁迫行为终止之日起一年内没有行使撤销权；（三）当事人知道撤销事由后明确表示或者以自己的行为表明放弃撤销权。"

@[legal_source] def civilCodeArt152p2Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 152, "2"⟩
  quotation := "当事人自民事法律行为发生之日起五年内没有行使撤销权的，撤销权消灭。"

@[legal_model] def duressRevocationExactModel :
    LegalModel (StatutoryHolidayCalendar → Ymd → Option Ymd → Ymd → HolidayPolicy → TimeOutcome RevocationStatus) :=
  ⟨{ source := civilCodeArt152p1Source, methods := [.literal, .systematic]
     supporting := [⟨civilCodeArt152p2Source, .relatedProvision, "第 152 条第 2 款规定自民事法律行为发生之日起五年的绝对除斥上限。"⟩]
     conclusion := "胁迫撤销权按胁迫行为终止之日起一年公历除斥期间核算，并受民事法律行为发生之日起五年公历绝对上限约束。"
     scopeNote := "仅核算第 152 条胁迫撤销一年期与五年上限，不含胁迫事实认定。"
     externalFacts := ["法定节假日日历表、民事法律行为发生日、胁迫行为终止日与撤销权行使日。"] },
    @evaluateDuressRevocationExact⟩

end CnLaw.Semantics.ExactPeriodRetrospectiveBridge
