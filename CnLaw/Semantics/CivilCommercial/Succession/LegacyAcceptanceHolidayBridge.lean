import CnLaw.Kernel.StatutoryHolidayCalendar
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.CivilCommercial.Succession.LegacyAcceptance
import CnLaw.Semantics.CivilCommercial.GeneralProvisions.StatutoryHolidayCalendarBridge

/-!
# CnLaw.Semantics.CivilCommercial.Succession.LegacyAcceptanceHolidayBridge

Topic-level Civil Code Art. 1124(2) + Art. 203(1) bridge connecting
`LegacyAcceptance.ClosingCalendar` directly to the multi-year `StatutoryHolidayCalendar`
kernel (#2003, tracking #2260).
-/

namespace CnLaw.Semantics.StatutoryHolidayCalendarBridge

open CnLaw CnLaw.LawSource CnLaw.LegalModel
open CnLaw.TimePeriod
open CnLaw.Semantics.LegacyAcceptance

/-- Instantiate `LegacyAcceptance.ClosingCalendar` (Civil Code Art. 1124(2) + Art. 203(1))
directly from a multi-year `StatutoryHolidayCalendar`. An uncovered or conflicting closing date
gives `deadline = none`. Given an anchor, `assess` needs that deadline only after day 60. -/
@[legal_model] def legacyClosingCalendarOfHoliday
    (cal : StatutoryHolidayCalendar) (holidayFuel : Nat := 60) :
    LegacyAcceptance.ClosingCalendar :=
  fun nominalOrd =>
    match Ymd.ofOrdinal? nominalOrd with
    | none => none
    | some d =>
      match cal.adjustForHoliday d holidayFuel with
      | .determined res => some res.toOrdinal
      | .unknown _ => none

/-- Universal soundness of `legacyClosingCalendarOfHoliday`: whenever `first` is valid and
the 60-day nominal expiry `nominal = first + 60d` rolls over under `cal` to `res`,
`LegacyAcceptance.deadline` yields `some res.toOrdinal` with verified workday and minimality. -/
theorem legacyClosingCalendarOfHoliday_deadline_eq
    {cal : StatutoryHolidayCalendar} {first nominal res : Ymd} {holidayFuel : Nat}
    (hadd : first.addDays? 60 = some nominal)
    (hadj : cal.adjustForHoliday nominal holidayFuel = .determined res) :
    LegacyAcceptance.deadline (legacyClosingCalendarOfHoliday cal holidayFuel) first.toOrdinal =
      some res.toOrdinal ∧
    res.valid = true ∧
    cal.classify res = .workday ∧
    nominal.toOrdinal ≤ res.toOrdinal := by
  have ⟨_, hnomV, hord⟩ := addDays?_spec hadd
  have ⟨_, hresV, hresW, hle, _⟩ := adjustForHoliday_sound hadj
  refine ⟨?_, hresV, hresW, hle⟩
  unfold LegacyAcceptance.deadline legacyClosingCalendarOfHoliday
  dsimp only
  rw [← hord, ofOrdinal?_toOrdinal_eq_some hnomV]
  dsimp only
  rw [hadj]
  simp [hle]

/-- Fail-closed coverage boundary for `legacyClosingCalendarOfHoliday`: if `cal` does not
cover the 60-day nominal expiry `nominal`, `LegacyAcceptance.deadline` returns `none`. -/
theorem legacyClosingCalendarOfHoliday_uncovered_none
    {cal : StatutoryHolidayCalendar} {first nominal : Ymd} {holidayFuel : Nat}
    (hadd : first.addDays? 60 = some nominal)
    (huncov : cal.isCovered nominal = false) :
    LegacyAcceptance.deadline (legacyClosingCalendarOfHoliday cal holidayFuel) first.toOrdinal =
      none := by
  have ⟨_, hnomV, hord⟩ := addDays?_spec hadd
  unfold LegacyAcceptance.deadline legacyClosingCalendarOfHoliday
  dsimp only
  rw [← hord, ofOrdinal?_toOrdinal_eq_some hnomV]
  dsimp only
  rw [StatutoryHolidayCalendar.adjustForHoliday_uncovered_fails_closed cal nominal holidayFuel hnomV huncov]
  rfl

/-- With a known anchor and an uncovered nominal expiry, the day-level check accepts
day 60 and cannot classify any later day without the rollover calculation. -/
theorem legacy_uncovered_assessment_boundary
    {cal : StatutoryHolidayCalendar} {first nominal : Ymd} {holidayFuel : Nat}
    {r : LegacyAcceptance.Reading} {death day : Nat} {k : LegacyAcceptance.Knowledge}
    (ha : LegacyAcceptance.anchor r death k = some first.toOrdinal)
    (hadd : first.addDays? 60 = some nominal) (huncov : cal.isCovered nominal = false)
    (hlater : first.toOrdinal + 60 < day) :
    LegacyAcceptance.assess (legacyClosingCalendarOfHoliday cal holidayFuel) r death k
      (first.toOrdinal + 60) = .within ∧
    LegacyAcceptance.assess (legacyClosingCalendarOfHoliday cal holidayFuel) r death k day =
      .unestablished := by
  have hd := legacyClosingCalendarOfHoliday_uncovered_none (holidayFuel := holidayFuel) hadd huncov
  constructor
  · exact LegacyAcceptance.known_first_sixty _ _ _ _ _ _ ha (by omega) (by omega)
  · have hlo : ¬ day < first.toOrdinal := by omega
    simp [LegacyAcceptance.assess, ha, hlo, Nat.not_le.mpr hlater, hd]

@[legal_source] def civilCodeArt1124p2Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 1124, "2"⟩
  quotation := "受遗赠人应当在知道受遗赠后六十日内，作出接受或者放弃受遗赠的表示；到期没有表示的，视为放弃受遗赠。"

@[legal_model] def legacyClosingCalendarOfHolidayModel :
    LegalModel (StatutoryHolidayCalendar → Nat → LegacyAcceptance.ClosingCalendar) :=
  ⟨{ source := civilCodeArt1124p2Source, methods := [.literal, .systematic]
     supporting := [⟨periodLastDayWithCalendarModel.reading.source, .relatedProvision, "第 203 条第 1 款规定受遗赠六十日期间末日逢法定休假日顺延至次日。"⟩]
     conclusion := "六十日名义届满日缺少日历覆盖时，顺延末日返回 none。起算日已知时，按日判断至第六十日仍在期内，此后为未定。"
     scopeNote := "仅提供第 1124 条第 2 款名义届满日顺延日历，不含受遗赠知悉日争议裁断。"
     externalFacts := ["经核验的多年度法定节假日日历表与受遗赠人知道受遗赠之日。"] },
    @legacyClosingCalendarOfHoliday⟩

/-- Verify by reflexivity that the reused Art. 203(1) supporting source matches General Provisions. -/
theorem legacyClosingCalendarOfHolidayModel_reuses_art203_source :
    legacyClosingCalendarOfHolidayModel.reading.supporting.map (·.source) =
      [periodLastDayWithCalendarModel.reading.source] := rfl

end CnLaw.Semantics.StatutoryHolidayCalendarBridge
