import CnLaw.Kernel.StatutoryHolidayCalendar
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Shared.GregorianPeriodBounds
import CnLaw.Semantics.CivilCommercial.Property.CoOwnershipPreemption

/-!
# CnLaw.Semantics.CivilCommercial.Property.CoOwnershipPreemptionExactPeriod

Topic-level exact Gregorian + `StatutoryHolidayCalendar` adapter for Civil Code Art. 305
and Property Interpretation (I) Art. 11(4) (`CoOwnershipPreemption.lean`, tracking `#2260`).
-/

namespace CnLaw.Semantics.ExactPeriodRetrospectiveBridge

open CnLaw CnLaw.LawSource CnLaw.LegalModel
open CnLaw.TimePeriod
open CnLaw.Semantics.CoOwnershipPreemption

/-- Exact Gregorian 6-month fallback preemption deadline under Property Interpretation (I)
Art. 11(4) (when no agreement, no notice, and knowledge date cannot be determined). -/
@[legal_model] def preemptionFallbackSixMonthEndExact
    (cal : StatutoryHolidayCalendar) (transferDay : Ymd)
    (policy : HolidayPolicy := .rolloverToNextWorkday) : TimeOutcome Ymd :=
  cal.computePeriodEnd transferDay (.months 6) .excludeStartDay policy

/-- Universal divergence theorem for Property Interpretation (I) Art. 11(4): for EVERY valid
share-transfer date `t` and EVERY `StatutoryHolidayCalendar`, the exact 6-month fallback
preemption deadline strictly exceeds the legacy `t + 180` approximation. -/
theorem coownership_preemption_six_months_strictly_exceeds_180
    {cal : StatutoryHolidayCalendar} {t endDay : Ymd} {policy : HolidayPolicy}
    (h : preemptionFallbackSixMonthEndExact cal t policy = .determined endDay) :
    t.toOrdinal + 180 < endDay.toOrdinal :=
  (StatutoryHolidayCalendar.six_months_strictly_exceeds_180_days h).1

@[legal_source] def civilCodeArt305Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 305, "1"⟩
  quotation := "按份共有人可以转让其享有的共有的不动产或者动产份额。其他共有人在同等条件下享有优先购买的权利。"

@[legal_model] def preemptionFallbackExactModel :
    LegalModel (StatutoryHolidayCalendar → Ymd → HolidayPolicy → TimeOutcome Ymd) :=
  ⟨{ source := civilCodeArt305Source, methods := [.systematic]
     conclusion := "未通知且无法确定知情日时，按共有份额权属转移之日起六个公历月核算优先购买权最长行使期间。"
     scopeNote := "对应《民法典物权编解释（一）》第 11 条第（四）项，替代旧模型 180 日近似。"
     externalFacts := ["法定节假日日历表、共有份额权属转移之日。"] },
    @preemptionFallbackSixMonthEndExact⟩

end CnLaw.Semantics.ExactPeriodRetrospectiveBridge
