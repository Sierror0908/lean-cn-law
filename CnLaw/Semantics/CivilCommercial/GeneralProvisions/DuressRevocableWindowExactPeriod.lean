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
Art. 152(2) 5-year absolute outer ceiling from `actDay`. -/
@[legal_model] def evaluateDuressRevocationExact
    (cal : StatutoryHolidayCalendar)
    (actDay : Ymd) (coercionEndDay : Option Ymd) (claimDay : Ymd)
    (policy : HolidayPolicy := .rolloverToNextWorkday) :
    TimeOutcome RevocationStatus :=
  if !actDay.valid || !claimDay.valid || !optionYmdValid coercionEndDay then .unknown .invalidDate
  else if claimDay.lt actDay then .unknown .chronologyViolation
  else
    match cal.computePeriodEnd actDay (.years 5) .excludeStartDay policy with
    | .unknown reason => .unknown reason
    | .determined fiveYearEnd =>
      if fiveYearEnd.lt claimDay then .determined .extinguished
      else
        match coercionEndDay with
        | none => .determined .unterminated
        | some cEnd =>
          match cal.computePeriodEnd cEnd (.years 1) .excludeStartDay policy with
          | .unknown reason => .unknown reason
          | .determined oneYearEnd =>
            let effEnd := minYmd oneYearEnd fiveYearEnd
            .determined (if claimDay.le effEnd then .timely else .extinguished)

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
