import CnLaw.Semantics.CivilCommercial.GeneralProvisions.StatutoryHolidayCalendarBridge
import CnLaw.Semantics.CivilCommercial.Succession.LegacyAcceptanceHolidayBridge
import CnLaw.Semantics.CivilCommercial.Family.DivorceRegistrationHolidayBridge

/-!
# CnLaw.Semantics.CivilCommercial.StatutoryHolidayCalendarBridge

CivilCommercial aggregation entry combining the General Provisions, Succession, and Family
`StatutoryHolidayCalendar` bridges (#2003, tracking #2260) together with the full 2024–2025
PRC State Council holiday-notice replay witnesses.
-/

namespace CnLaw.Semantics.StatutoryHolidayCalendarBridge

open CnLaw.TimePeriod
open CnLaw.Semantics.PeriodEndDayAdjust
open CnLaw.Semantics.LegacyAcceptance
open CnLaw.Semantics.DivorceRegistration

/-! ## Official 2024–2025 State Council Notice Replay Witnesses -/

namespace OfficialReplay

/-- Complete public-domain 2024 official holiday notice entry transcribed verbatim from
《国务院办公厅关于2024年部分节假日安排的通知》(国办发明电〔2023〕7号, 2023-10-25),
covering `2024-01-01..2024-12-31` with all seven official holiday blocks and all eight
makeup working weekends (consistent with `CnLaw.Examples.PrcStateCouncilHolidays2024To2025`). -/
@[legal_auxiliary "国务院办公厅2024年放假通知全量公有领域条目，仅用于回放校验"]
def notice2024Entry : AnnualHolidayEntry := {
  targetYear := 2024
  rangeStart := ⟨2024, 1, 1⟩
  rangeEnd := ⟨2024, 12, 31⟩
  statutoryHolidays := [
    -- 元旦: 1月1日放假，与周末连休
    ⟨2024, 1, 1⟩,
    -- 春节: 2月10日至17日放假调休，共8天
    ⟨2024, 2, 10⟩, ⟨2024, 2, 11⟩, ⟨2024, 2, 12⟩, ⟨2024, 2, 13⟩,
    ⟨2024, 2, 14⟩, ⟨2024, 2, 15⟩, ⟨2024, 2, 16⟩, ⟨2024, 2, 17⟩,
    -- 清明节: 4月4日至6日放假调休，共3天
    ⟨2024, 4, 4⟩, ⟨2024, 4, 5⟩, ⟨2024, 4, 6⟩,
    -- 劳动节: 5月1日至5日放假调休，共5天
    ⟨2024, 5, 1⟩, ⟨2024, 5, 2⟩, ⟨2024, 5, 3⟩, ⟨2024, 5, 4⟩, ⟨2024, 5, 5⟩,
    -- 端午节: 6月10日放假，与周末连休
    ⟨2024, 6, 10⟩,
    -- 中秋节: 9月15日至17日放假调休，共3天
    ⟨2024, 9, 15⟩, ⟨2024, 9, 16⟩, ⟨2024, 9, 17⟩,
    -- 国庆节: 10月1日至7日放假调休，共7天
    ⟨2024, 10, 1⟩, ⟨2024, 10, 2⟩, ⟨2024, 10, 3⟩, ⟨2024, 10, 4⟩,
    ⟨2024, 10, 5⟩, ⟨2024, 10, 6⟩, ⟨2024, 10, 7⟩
  ]
  workingWeekends := [
    ⟨2024, 2, 4⟩, ⟨2024, 2, 18⟩,
    ⟨2024, 4, 7⟩,
    ⟨2024, 4, 28⟩, ⟨2024, 5, 11⟩,
    ⟨2024, 9, 14⟩,
    ⟨2024, 9, 29⟩, ⟨2024, 10, 12⟩
  ]
  weekendsAreHolidays := true
  provenance := {
    documentNumber := "国办发明电〔2023〕7号"
    issuedDate := some ⟨2023, 10, 25⟩
    officialUrl := "https://www.gov.cn/zhengce/content/202310/content_6911527.htm"
    publicDomainOfficialNotice := true
  }
}

/-- Complete public-domain 2025 official holiday notice entry transcribed verbatim from
《国务院办公厅关于2025年部分节假日安排的通知》(国办发明电〔2024〕12号, 2024-11-12),
covering `2025-01-01..2025-12-31` with all six official holiday blocks and all five
makeup working weekends (consistent with `CnLaw.Examples.PrcStateCouncilHolidays2024To2025`). -/
@[legal_auxiliary "国务院办公厅2025年放假通知全量公有领域条目，仅用于跨年与全年回放校验"]
def notice2025Entry : AnnualHolidayEntry := {
  targetYear := 2025
  rangeStart := ⟨2025, 1, 1⟩
  rangeEnd := ⟨2025, 12, 31⟩
  statutoryHolidays := [
    -- 元旦: 1月1日（周三）放假1天，不调休
    ⟨2025, 1, 1⟩,
    -- 春节: 1月28日至2月4日放假调休，共8天
    ⟨2025, 1, 28⟩, ⟨2025, 1, 29⟩, ⟨2025, 1, 30⟩, ⟨2025, 1, 31⟩,
    ⟨2025, 2, 1⟩, ⟨2025, 2, 2⟩, ⟨2025, 2, 3⟩, ⟨2025, 2, 4⟩,
    -- 清明节: 4月4日至6日放假，共3天
    ⟨2025, 4, 4⟩, ⟨2025, 4, 5⟩, ⟨2025, 4, 6⟩,
    -- 劳动节: 5月1日至5日放假调休，共5天
    ⟨2025, 5, 1⟩, ⟨2025, 5, 2⟩, ⟨2025, 5, 3⟩, ⟨2025, 5, 4⟩, ⟨2025, 5, 5⟩,
    -- 端午节: 5月31日至6月2日放假，共3天
    ⟨2025, 5, 31⟩, ⟨2025, 6, 1⟩, ⟨2025, 6, 2⟩,
    -- 国庆节、中秋节: 10月1日至8日放假调休，共8天
    ⟨2025, 10, 1⟩, ⟨2025, 10, 2⟩, ⟨2025, 10, 3⟩, ⟨2025, 10, 4⟩,
    ⟨2025, 10, 5⟩, ⟨2025, 10, 6⟩, ⟨2025, 10, 7⟩, ⟨2025, 10, 8⟩
  ]
  workingWeekends := [
    ⟨2025, 1, 26⟩, ⟨2025, 2, 8⟩,
    ⟨2025, 4, 27⟩,
    ⟨2025, 9, 28⟩, ⟨2025, 10, 11⟩
  ]
  weekendsAreHolidays := true
  provenance := {
    documentNumber := "国办发明电〔2024〕12号"
    issuedDate := some ⟨2024, 11, 12⟩
    officialUrl := "https://www.gov.cn/zhengce/content/202411/content_6986382.htm"
    publicDomainOfficialNotice := true
  }
}

/-- Composed complete 2024–2025 multi-year replay calendar built via `StatutoryHolidayCalendar.merge`. -/
@[legal_auxiliary "组合2024与2025全量官方通知的多年度测试日历"]
def replayCalendar2024To2025 : StatutoryHolidayCalendar :=
  StatutoryHolidayCalendar.merge
    { calendarId := "cn-state-council-2024-replay", entries := [notice2024Entry] }
    { calendarId := "cn-state-council-2025-replay", entries := [notice2025Entry] }
    "cn-state-council-2024-2025-replay"

/-- End-to-end concrete verification across `PeriodEndDayAdjust`, `LegacyAcceptance`,
`DivorceRegistration`, and `CivilTimeLimits` on the complete 2024–2025 holiday calendar. -/
theorem holiday_calendar_bridge_concrete_witnesses :
    replayCalendar2024To2025.entriesWellFormed = true ∧
    replayCalendar2024To2025.allOfficialProvenance = true ∧
    periodLastDayWithCalendar replayCalendar2024To2025 ⟨2024, 1, 10⟩ 0 1 =
      .determined ⟨2024, 2, 18⟩ ∧
    periodLastDayWithCalendar replayCalendar2024To2025 ⟨2023, 11, 1⟩ 0 6 =
      .determined ⟨2024, 5, 6⟩ ∧
    periodLastDayWithCalendar replayCalendar2024To2025 ⟨2024, 4, 11⟩ 0 1 =
      .determined ⟨2024, 5, 11⟩ ∧
    periodLastDayWithCalendar replayCalendar2024To2025 ⟨2024, 5, 10⟩ 0 1 =
      .determined ⟨2024, 6, 11⟩ ∧
    periodLastDayWithCalendar replayCalendar2024To2025 ⟨2024, 7, 1⟩ 0 3 =
      .determined ⟨2024, 10, 8⟩ ∧
    periodLastDayWithCalendar replayCalendar2024To2025 ⟨2024, 7, 1⟩ 0 6 =
      .determined ⟨2025, 1, 2⟩ ∧
    periodLastDayWithCalendar replayCalendar2024To2025 ⟨2024, 12, 28⟩ 0 1 =
      .determined ⟨2025, 2, 5⟩ ∧
    periodLastDayWithCalendar replayCalendar2024To2025 ⟨2025, 7, 1⟩ 0 6 =
      .unknown .missingHolidayData ∧
    LegacyAcceptance.deadline (legacyClosingCalendarOfHoliday replayCalendar2024To2025)
        (⟨2024, 3, 2⟩ : Ymd).toOrdinal = some (⟨2024, 5, 6⟩ : Ymd).toOrdinal ∧
    LegacyAcceptance.assess (legacyClosingCalendarOfHoliday replayCalendar2024To2025)
        .caseDeath (⟨2024, 3, 2⟩ : Ymd).toOrdinal (.afterOpening (some (⟨2024, 3, 2⟩ : Ymd).toOrdinal))
        (⟨2024, 5, 6⟩ : Ymd).toOrdinal = .within ∧
    LegacyAcceptance.assess (legacyClosingCalendarOfHoliday replayCalendar2024To2025)
        .caseDeath (⟨2024, 3, 2⟩ : Ymd).toOrdinal (.afterOpening (some (⟨2024, 3, 2⟩ : Ymd).toOrdinal))
        (⟨2024, 5, 7⟩ : Ymd).toOrdinal = .late ∧
    (match divorcePeriodsOfHoliday replayCalendar2024To2025 ⟨2024, 4, 1⟩ with
      | .determined p => p.coolingHolidayExtension == 5 && p.certificateHolidayExtension == 0
      | .unknown _ => false) = true := by
  decide

/-- Replay a covered and an uncovered New Year through two downstream APIs.
The second divorce window depends on the adjusted end of the first. -/
theorem downstream_new_year_boundaries :
    CivilTimeLimits.lastDay (civilTimeLimitsCalendarOfHoliday replayCalendar2024To2025)
        (⟨2024, 1, 1⟩ : Ymd).toOrdinal .oneYear = some (⟨2025, 1, 2⟩ : Ymd).toOrdinal ∧
    CivilTimeLimits.lastDay (civilTimeLimitsCalendarOfHoliday replayCalendar2024To2025)
        (⟨2025, 1, 1⟩ : Ymd).toOrdinal .oneYear = none ∧
    CivilTimeLimits.lastDay (civilTimeLimitsCalendarOfHoliday replayCalendar2024To2025 .noRollover)
        (⟨2025, 1, 1⟩ : Ymd).toOrdinal .oneYear = some (⟨2026, 1, 1⟩ : Ymd).toOrdinal ∧
    (match divorcePeriodsOfHoliday replayCalendar2024To2025 ⟨2024, 11, 2⟩ with
      | .determined p => p.coolingHolidayExtension == 0 && p.certificateHolidayExtension == 1
      | .unknown _ => false) = true ∧
    (match divorcePeriodsOfHoliday replayCalendar2024To2025 ⟨2025, 11, 2⟩ with
      | .unknown .missingHolidayData => true
      | _ => false) = true := by
  decide

end OfficialReplay

end CnLaw.Semantics.StatutoryHolidayCalendarBridge
