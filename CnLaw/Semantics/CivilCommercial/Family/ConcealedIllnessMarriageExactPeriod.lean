import CnLaw.Kernel.StatutoryHolidayCalendar
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Shared.GregorianPeriodBounds
import CnLaw.Semantics.CivilCommercial.Family.ConcealedIllnessMarriage

/-!
# CnLaw.Semantics.CivilCommercial.Family.ConcealedIllnessMarriageExactPeriod

Topic-level exact Gregorian + `StatutoryHolidayCalendar` adapter for Civil Code Art. 1053(2)
concealed-illness marriage annulment 1-year exclusion period (`ConcealedIllnessMarriage.lean`,
tracking `#2260`).
-/

namespace CnLaw.Semantics.ExactPeriodRetrospectiveBridge

open CnLaw CnLaw.LawSource CnLaw.LegalModel
open CnLaw.TimePeriod
open CnLaw.Semantics.ConcealedIllnessMarriage

/-- Exact Gregorian 1-year marriage annulment exclusion period (Civil Code Art. 1053(2)). -/
@[legal_model] def evaluateConcealedIllnessAnnulmentExact
    (cal : StatutoryHolidayCalendar)
    (hasMajorDisease concealedBeforeRegistration : Bool)
    (knowDay requestDay : Option Ymd)
    (policy : HolidayPolicy := .rolloverToNextWorkday) :
    TimeOutcome AnnulmentStatus :=
  if !optionYmdValid knowDay || !optionYmdValid requestDay then .unknown .invalidDate
  else if !hasMajorDisease || !concealedBeforeRegistration then .determined .noGround
  else
    match knowDay, requestDay with
    | none, _ => .determined .periodNotStarted
    | some _, none => .determined .notRequested
    | some k, some r =>
      if r.le k then .determined .prematureOnKnowDay
      else
        match cal.computePeriodEnd k (.years 1) .excludeStartDay policy with
        | .unknown reason => .unknown reason
        | .determined endDay =>
          .determined (if r.le endDay then .validAnnulmentRequest else .periodExpired)

@[legal_source] def civilCodeArt1053p2Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 1053, "2"⟩
  quotation := "请求撤销婚姻的，应当自知道或者应当知道撤销事由之日起一年内提出。"

@[legal_model] def concealedIllnessAnnulmentExactModel :
    LegalModel (StatutoryHolidayCalendar → Bool → Bool → Option Ymd → Option Ymd → HolidayPolicy → TimeOutcome AnnulmentStatus) :=
  ⟨{ source := civilCodeArt1053p2Source, methods := [.literal]
     conclusion := "隐瞒重大疾病请求撤销婚姻的一年除斥期间按公历一年核算，始日不计入。"
     scopeNote := "仅核算第 1053 条第 2 款一年期，不含重大疾病实体医学认定。"
     externalFacts := ["法定节假日日历表、是否患有重大疾病并隐瞒、知道撤销事由日与请求撤销日。"] },
    @evaluateConcealedIllnessAnnulmentExact⟩

end CnLaw.Semantics.ExactPeriodRetrospectiveBridge
