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
     supporting := [⟨SourceText.inEdition ⟨"civil_code_property_interp1", "2020-12-25"⟩
       (ArticleId.ordinary 11) "1"
       "优先购买权的行使期间，按份共有人之间有约定的，按照约定处理；没有约定或者约定不明的，按照下列情形确定：（一）转让人向其他按份共有人发出的包含同等条件内容的通知中载明行使期间的，以该期间为准；（二）通知中未载明行使期间，或者载明的期间短于通知送达之日起十五日的，为十五日；（三）转让人未通知的，为其他按份共有人知道或者应当知道最终确定的同等条件之日起十五日；（四）转让人未通知，且无法确定其他按份共有人知道或者应当知道最终确定的同等条件的，为共有份额权属转移之日起六个月。",
       .relatedProvision,
       "《民法典物权编解释（一）》第 11 条明确有约定的按约定处理，并在第（四）项确立未通知且无法确定知情日时自共有份额权属转移之日起六个月的兜底期间。"⟩]
     conclusion := "未通知且无法确定知情日时，按共有份额权属转移之日起六个公历月核算优先购买权最长行使期间。"
     scopeNote := "仅适用于按份共有人之间无有效期限约定、转让人未通知且无法确定知情日的第 11 条第（四）项兜底情形（替代旧模型 180 日近似）；按份共有人之间有明确期限约定的，优先适用约定。"
     externalFacts := ["法定节假日日历表、共有份额权属转移之日，以及无约定、未通知且无法确定知情日的前提事实。"] },
    @preemptionFallbackSixMonthEndExact⟩

end CnLaw.Semantics.ExactPeriodRetrospectiveBridge
