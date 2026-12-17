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
