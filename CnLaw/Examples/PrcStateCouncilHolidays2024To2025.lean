import CnLaw.Kernel.StatutoryHolidayCalendar

/-!
# CnLaw.Examples.PrcStateCouncilHolidays2024To2025

Public-domain multi-year reference instantiation of `CnLaw.TimePeriod.StatutoryHolidayCalendar`
transcribed strictly from official PRC State Council General Office holiday notices
(excluded from copyright under PRC Copyright Law Art. 5; zero third-party repository data):
1. **2024**: 《国务院办公厅关于2024年部分节假日安排的通知》(国办发明电〔2023〕7号,
   issued 2023-10-25, `https://www.gov.cn/zhengce/content/202310/content_6911527.htm`);
2. **2025**: 《国务院办公厅关于2025年部分节假日安排的通知》(国办发明电〔2024〕12号,
   issued 2024-11-12, `https://www.gov.cn/zhengce/content/202411/content_6986382.htm`).

Serves as both:
- a machine-checked template for plugging future verified annual PRC State Council notices
  (e.g., 2007–2027) into `CnLaw.TimePeriod.StatutoryHolidayCalendar`; and
- a regression suite covering cross-year holiday rollover, makeup working weekends,
  working-day counting across statutory holidays, calendar-month vs. 180-day deadline
  divergence, uncovered-year fail-closed behavior, and conflicting-notice detection.
-/

namespace CnLaw.Examples.PrcStateCouncilHolidays2024To2025

open CnLaw.TimePeriod

/-- Official 2024 PRC statutory holiday & makeup-workday entry transcribed from
《国务院办公厅关于2024年部分节假日安排的通知》(国办发明电〔2023〕7号, 2023-10-25),
scoped to calendar year `2024-01-01..2024-12-31`.
Note: New Year's weekend `2023-12-30..2023-12-31` falls in 2023 and is intentionally left
to a dedicated 2023 entry so each annual entry covers its own disjoint calendar year. -/
def prcStateCouncil2024Entry : AnnualHolidayEntry := {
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

/-- Official 2025 PRC statutory holiday & makeup-workday entry transcribed from
《国务院办公厅关于2025年部分节假日安排的通知》(国办发明电〔2024〕12号, 2024-11-12),
scoped to calendar year `2025-01-01..2025-12-31`. -/
def prcStateCouncil2025Entry : AnnualHolidayEntry := {
  targetYear := 2025
  rangeStart := ⟨2025, 1, 1⟩
  rangeEnd := ⟨2025, 12, 31⟩
  statutoryHolidays := [
    -- 元旦: 1月1日（周三）放假1天，不调休
    ⟨2025, 1, 1⟩,
    -- 春节: 1月28日（农历除夕、周二）至2月4日（农历正月初七、周二）放假调休，共8天
    ⟨2025, 1, 28⟩, ⟨2025, 1, 29⟩, ⟨2025, 1, 30⟩, ⟨2025, 1, 31⟩,
    ⟨2025, 2, 1⟩, ⟨2025, 2, 2⟩, ⟨2025, 2, 3⟩, ⟨2025, 2, 4⟩,
    -- 清明节: 4月4日（周五）至6日（周日）放假，共3天
    ⟨2025, 4, 4⟩, ⟨2025, 4, 5⟩, ⟨2025, 4, 6⟩,
    -- 劳动节: 5月1日（周四）至5日（周一）放假调休，共5天
    ⟨2025, 5, 1⟩, ⟨2025, 5, 2⟩, ⟨2025, 5, 3⟩, ⟨2025, 5, 4⟩, ⟨2025, 5, 5⟩,
    -- 端午节: 5月31日（周六）至6月2日（周一）放假，共3天
    ⟨2025, 5, 31⟩, ⟨2025, 6, 1⟩, ⟨2025, 6, 2⟩,
    -- 国庆节、中秋节: 10月1日（周三）至8日（周三）放假调休，共8天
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

/-- Composed 2024–2025 PRC State Council multi-year statutory holiday calendar
built via `StatutoryHolidayCalendar.merge`. -/
def prcStateCouncil2024To2025Calendar : StatutoryHolidayCalendar :=
  StatutoryHolidayCalendar.merge
    { calendarId := "prc-state-council-2024", entries := [prcStateCouncil2024Entry] }
    { calendarId := "prc-state-council-2025", entries := [prcStateCouncil2025Entry] }
    "prc-state-council-2024-2025"

/-- Both official 2024 and 2025 entries are well-formed (valid dates, zero internal conflicts,
every makeup working day is a real weekend) and carry verified public-domain official provenance. -/
theorem prcStateCouncil2024To2025_wellFormed_and_provenance :
    prcStateCouncil2024To2025Calendar.entriesWellFormed = true ∧
    prcStateCouncil2024To2025Calendar.allOfficialProvenance = true ∧
    prcStateCouncil2024To2025Calendar.coveredYears = [2024, 2025] := by
  decide

/-- Statutory holiday rollover, makeup working weekend, cross-year boundary rollover,
working-day counting, and fail-closed boundary regressions on `prcStateCouncil2024To2025Calendar`:
1. May 2024 Labor Day rollover (`2024-04-01 + 1m → 2024-05-06`) & makeup Saturday
   (`2024-04-11 + 1m → 2024-05-11`, no rollover);
2. Cross-year rollover (`2024-12-22 + 10d = 2025-01-01` New Year's Day → `2025-01-02`);
3. 2025 Spring Festival 8-day rollover (`2024-12-28 + 1m = 2025-01-28 → 2025-02-05`) &
   makeup working Sunday (`2024-12-26 + 1m = 2025-01-26`, no rollover);
4. 2025 National Day + Mid-Autumn 8-day rollover (`2025-09-01 + 1m = 2025-10-01 → 2025-10-09`);
5. Working-day counting across Labor Day (`2024-04-30 + 3wd → 2024-05-08`), across the
   2024/2025 New Year boundary (`2024-12-30 + 3wd → 2025-01-03`), and across makeup Sunday
   + 8-day Spring Festival (`2025-01-24 + 3wd → 2025-02-05`);
6. Uncovered year fails closed (`2025-12-22 + 10d = 2026-01-01 → .unknown .missingHolidayData`);
7. Conflicting overlapping notice fails closed (`2025-01-01` marked workday in a contradictory
   entry → `.unknown .scheduleConflict`). -/
theorem prcStateCouncil2024To2025_rollover_workingDays_and_failClosed :
    let cal := prcStateCouncil2024To2025Calendar
    let contradictoryEntry : AnnualHolidayEntry := {
      targetYear := 2025
      rangeStart := ⟨2025, 1, 1⟩
      rangeEnd := ⟨2025, 1, 5⟩
      statutoryHolidays := []
      workingWeekends := []
      weekendsAreHolidays := false
      provenance := {
        documentNumber := "synthetic-conflict-fixture"
        officialUrl := "about:synthetic-conflict-fixture"
        publicDomainOfficialNotice := false
      }
    }
    let conflictCal := cal.appendEntry contradictoryEntry
    cal.computePeriodEnd ⟨2024, 4, 1⟩ (.months 1) = .determined ⟨2024, 5, 6⟩ ∧
    cal.computePeriodEnd ⟨2024, 4, 11⟩ (.months 1) = .determined ⟨2024, 5, 11⟩ ∧
    cal.computePeriodEnd ⟨2024, 12, 22⟩ (.days 10) = .determined ⟨2025, 1, 2⟩ ∧
    cal.computePeriodEnd ⟨2024, 12, 28⟩ (.months 1) = .determined ⟨2025, 2, 5⟩ ∧
    cal.computePeriodEnd ⟨2024, 12, 26⟩ (.months 1) = .determined ⟨2025, 1, 26⟩ ∧
    cal.computePeriodEnd ⟨2025, 9, 1⟩ (.months 1) = .determined ⟨2025, 10, 9⟩ ∧
    cal.computePeriodEnd ⟨2024, 4, 30⟩ (.workingDays 3) = .determined ⟨2024, 5, 8⟩ ∧
    cal.computePeriodEnd ⟨2024, 12, 30⟩ (.workingDays 3) = .determined ⟨2025, 1, 3⟩ ∧
    cal.computePeriodEnd ⟨2025, 1, 24⟩ (.workingDays 3) = .determined ⟨2025, 2, 5⟩ ∧
    cal.computePeriodEnd ⟨2025, 12, 22⟩ (.days 10) = .unknown .missingHolidayData ∧
    conflictCal.computePeriodEnd ⟨2024, 12, 22⟩ (.days 10) = .unknown .scheduleConflict := by
  decide

/-- Concrete calendar-month vs. 180-day deadline divergence witnesses on the official
2024–2025 PRC State Council holiday calendar:
1. `2024-03-01`: `.months 6` lands on Sunday `2024-09-01` → rolls to `2024-09-02` (`185` days),
   whereas `.days 180` lands on Wednesday `2024-08-28` (`180` days) — a **5-day gap**;
2. `2024-07-01`: `.months 6` crosses into 2025 New Year's Day `2025-01-01` → rolls to
   `2025-01-02` (`185` days), whereas `.days 180` lands on Saturday `2024-12-28` → rolls to
   `2024-12-30` (`182` days) — a **3-day cross-year gap**;
3. `2025-04-01`: `.months 6` lands on `2025-10-01` (8-day National Day + Mid-Autumn holiday) →
   rolls to Thursday `2025-10-09` (`191` days), whereas `.days 180` lands on Sunday `2025-09-28`
   (an official makeup working Sunday under 国办发明电〔2024〕12号, so NO rollover!) →
   `2025-09-28` (`180` days) — an **11-day real-world legal deadline divergence**. -/
theorem prcStateCouncil2024To2025_six_months_vs_180_days_divergence :
    let cal := prcStateCouncil2024To2025Calendar
    cal.computePeriodEnd ⟨2024, 3, 1⟩ (.months 6) = .determined ⟨2024, 9, 2⟩ ∧
    cal.computePeriodEnd ⟨2024, 3, 1⟩ (.days 180) = .determined ⟨2024, 8, 28⟩ ∧
    (⟨2024, 9, 2⟩ : Ymd).toOrdinal - (⟨2024, 8, 28⟩ : Ymd).toOrdinal = 5 ∧
    cal.computePeriodEnd ⟨2024, 7, 1⟩ (.months 6) = .determined ⟨2025, 1, 2⟩ ∧
    cal.computePeriodEnd ⟨2024, 7, 1⟩ (.days 180) = .determined ⟨2024, 12, 30⟩ ∧
    (⟨2025, 1, 2⟩ : Ymd).toOrdinal - (⟨2024, 12, 30⟩ : Ymd).toOrdinal = 3 ∧
    cal.computePeriodEnd ⟨2025, 4, 1⟩ (.months 6) = .determined ⟨2025, 10, 9⟩ ∧
    cal.computePeriodEnd ⟨2025, 4, 1⟩ (.days 180) = .determined ⟨2025, 9, 28⟩ ∧
    (⟨2025, 10, 9⟩ : Ymd).toOrdinal - (⟨2025, 9, 28⟩ : Ymd).toOrdinal = 11 := by
  decide

end CnLaw.Examples.PrcStateCouncilHolidays2024To2025
