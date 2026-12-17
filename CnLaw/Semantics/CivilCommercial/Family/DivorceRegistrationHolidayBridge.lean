import CnLaw.Kernel.StatutoryHolidayCalendar
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.CivilCommercial.Family.DivorceRegistration
import CnLaw.Semantics.CivilCommercial.GeneralProvisions.StatutoryHolidayCalendarBridge

/-!
# CnLaw.Semantics.CivilCommercial.Family.DivorceRegistrationHolidayBridge

Topic-level Civil Code Art. 1077 + Art. 203(1) bridge connecting
`DivorceRegistration.Periods` directly to the multi-year `StatutoryHolidayCalendar`
kernel (#2003, tracking #2260).
-/

namespace CnLaw.Semantics.StatutoryHolidayCalendarBridge

open CnLaw CnLaw.LawSource CnLaw.LegalModel
open CnLaw.TimePeriod
open CnLaw.Semantics.DivorceRegistration

/-- Compute `DivorceRegistration.Periods` (Civil Code Art. 1077(1) 30-day cooling-off period
and Art. 1077(2) subsequent 30-day joint certificate-application period, each subject to
Art. 203(1) statutory holiday rollover) directly from a multi-year `StatutoryHolidayCalendar`. -/
@[legal_model] def divorcePeriodsOfHoliday
    (cal : StatutoryHolidayCalendar) (applicationDay : Ymd) (holidayFuel : Nat := 60) :
    TimeOutcome DivorceRegistration.Periods :=
  match cal.computePeriodEnd applicationDay (.days 30) .excludeStartDay .rolloverToNextWorkday holidayFuel with
  | .unknown reason => .unknown reason
  | .determined coolingAdj =>
    match cal.computePeriodEnd coolingAdj (.days 30) .excludeStartDay .rolloverToNextWorkday holidayFuel with
    | .unknown reason => .unknown reason
    | .determined certAdj =>
      .determined {
        coolingHolidayExtension := coolingAdj.toOrdinal - (applicationDay.toOrdinal + 30)
        certificateHolidayExtension := certAdj.toOrdinal - (coolingAdj.toOrdinal + 30)
      }

/-- Universal soundness of `divorcePeriodsOfHoliday`: whenever both 30-day windows resolve
under `cal` to `coolingAdj` and `certAdj`, the resulting `DivorceRegistration.Periods`
satisfies exact ordinal alignment (`applicationDay + coolingEnd = coolingAdj`,
`applicationDay + certificateEnd = certAdj`) and both endpoints are valid `.workday`s. -/
theorem divorcePeriodsOfHoliday_sound
    {cal : StatutoryHolidayCalendar} {appDay coolingAdj certAdj : Ymd} {holidayFuel : Nat}
    (h1 : cal.computePeriodEnd appDay (.days 30) .excludeStartDay .rolloverToNextWorkday holidayFuel =
      .determined coolingAdj)
    (h2 : cal.computePeriodEnd coolingAdj (.days 30) .excludeStartDay .rolloverToNextWorkday holidayFuel =
      .determined certAdj) :
    ∃ p : DivorceRegistration.Periods,
      divorcePeriodsOfHoliday cal appDay holidayFuel = .determined p ∧
      appDay.toOrdinal + DivorceRegistration.coolingEnd p = coolingAdj.toOrdinal ∧
      appDay.toOrdinal + DivorceRegistration.certificateEnd p = certAdj.toOrdinal ∧
      coolingAdj.valid = true ∧ cal.classify coolingAdj = .workday ∧
      certAdj.valid = true ∧ cal.classify certAdj = .workday := by
  have ⟨hcV, hcW, raw1, hraw1, hle1, _⟩ := StatutoryHolidayCalendar.rollover_sound_and_minimal h1
  have ⟨hfV, hfW, raw2, hraw2, hle2, _⟩ := StatutoryHolidayCalendar.rollover_sound_and_minimal h2
  have hord1 : raw1.toOrdinal = appDay.toOrdinal + 30 := by
    unfold computeRawPeriodEnd at hraw1
    by_cases hv : appDay.valid = true
    · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hraw1
      cases hadd : appDay.addDays? 30 with
      | none => simp [hadd] at hraw1
      | some r =>
        simp only [hadd, TimeOutcome.determined.injEq] at hraw1
        subst hraw1
        exact (addDays?_spec hadd).2.2
    · simp [hv] at hraw1
  have hord2 : raw2.toOrdinal = coolingAdj.toOrdinal + 30 := by
    unfold computeRawPeriodEnd at hraw2
    simp only [hcV, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hraw2
    cases hadd : coolingAdj.addDays? 30 with
    | none => simp [hadd] at hraw2
    | some r =>
      simp only [hadd, TimeOutcome.determined.injEq] at hraw2
      subst hraw2
      exact (addDays?_spec hadd).2.2
  refine ⟨{
      coolingHolidayExtension := coolingAdj.toOrdinal - (appDay.toOrdinal + 30)
      certificateHolidayExtension := certAdj.toOrdinal - (coolingAdj.toOrdinal + 30)
    }, ?_, ?_, ?_, hcV, hcW, hfV, hfW⟩
  · unfold divorcePeriodsOfHoliday
    simp only [h1, h2]
  · unfold DivorceRegistration.coolingEnd
    dsimp only
    omega
  · unfold DivorceRegistration.certificateEnd DivorceRegistration.coolingEnd
    dsimp only
    omega

@[legal_source] def civilCodeArt1077p1Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 1077, "1"⟩
  quotation := "自婚姻登记机关收到离婚登记申请之日起三十日内，任何一方不愿意离婚的，可以向婚姻登记机关撤回离婚登记申请。"

@[legal_source] def civilCodeArt1077p2Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 1077, "2"⟩
  quotation := "前款规定期限届满后三十日内，双方应当亲自到婚姻登记机关申请发给离婚证；未申请的，视为撤回离婚登记申请。"

@[legal_model] def divorcePeriodsOfHolidayModel :
    LegalModel (StatutoryHolidayCalendar → Ymd → Nat → TimeOutcome DivorceRegistration.Periods) :=
  ⟨{ source := civilCodeArt1077p1Source, methods := [.literal, .systematic]
     supporting := [
       ⟨civilCodeArt1077p2Source, .relatedProvision, "第 1077 条第 2 款规定冷静期届满后三十日内共同申请离婚证。"⟩,
       ⟨periodLastDayWithCalendarModel.reading.source, .relatedProvision, "第 203 条第 1 款规定两段三十日期间末日逢法定休假日依次顺延。"⟩]
     conclusion := "依据多年度法定节假日历依次核算离婚冷静期与发证申请期的第 203 条顺延天数并输出 DivorceRegistration.Periods。"
     scopeNote := "仅核算两段三十日期间的节假日顺延天数，婚姻合意与实地申请事实由 DivorceRegistration 既有模型判定。"
     externalFacts := ["经核验的多年度法定节假日日历表与婚姻登记机关收到离婚登记申请之日。"] },
    @divorcePeriodsOfHoliday⟩

/-- Verify by reflexivity that the reused Art. 203(1) supporting source matches General Provisions. -/
theorem divorcePeriodsOfHolidayModel_reuses_art203_source :
    divorcePeriodsOfHolidayModel.reading.supporting.map (·.source) =
      [civilCodeArt1077p2Source, periodLastDayWithCalendarModel.reading.source] := rfl

end CnLaw.Semantics.StatutoryHolidayCalendarBridge
