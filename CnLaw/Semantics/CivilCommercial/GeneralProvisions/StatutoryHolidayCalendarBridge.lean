import CnLaw.Kernel.StatutoryHolidayCalendar
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.CivilCommercial.GeneralProvisions.PeriodEndDayAdjust
import CnLaw.Semantics.CivilCommercial.GeneralProvisions.StatutoryTimePeriod

/-!
# CnLaw.Semantics.CivilCommercial.GeneralProvisions.StatutoryHolidayCalendarBridge

Non-breaking Civil Code General Provisions bridge connecting the multi-year statutory holiday
calendar kernel `CnLaw.Kernel.StatutoryHolidayCalendar` (#2003, tracking #2260) to:

1. **`PeriodEndDayAdjust` (Civil Code Arts. 202–203)**: lossless `Date ↔ Ymd` bijection,
   universal equivalence proofs for month/year/next-day arithmetic, and fail-closed
   `periodLastDayWithCalendar`;
2. **`CivilTimeLimits.Calendar` (Civil Code Arts. 200–204)**: direct calendar instantiation;
3. **`StatutoryTimePeriod` (Civil Code Arts. 188, 194, 195, 199)**: direct multi-year
   calendar wrappers for ordinary limitation, 20-year long-stop ceiling, and exclusion periods.
-/

namespace CnLaw.Semantics.StatutoryHolidayCalendarBridge

open CnLaw CnLaw.LawSource CnLaw.LegalModel
open CnLaw.TimePeriod
open CnLaw.Semantics.PeriodEndDayAdjust
open CnLaw.Semantics.CivilCommercial.GeneralProvisions.StatutoryTimePeriod

/-! ## 1. `PeriodEndDayAdjust` (`Date`) ↔ `TimePeriod` (`Ymd`) & `StatutoryHolidayCalendar` -/

/-- Convert `PeriodEndDayAdjust.Date` to `TimePeriod.Ymd`. -/
@[legal_auxiliary "同构日期三元组转换：PeriodEndDayAdjust.Date → TimePeriod.Ymd"]
def dateToYmd (d : PeriodEndDayAdjust.Date) : Ymd :=
  { year := d.year, month := d.month, day := d.day }

/-- Convert `TimePeriod.Ymd` to `PeriodEndDayAdjust.Date`. -/
@[legal_auxiliary "同构日期三元组转换：TimePeriod.Ymd → PeriodEndDayAdjust.Date"]
def ymdToDate (d : Ymd) : PeriodEndDayAdjust.Date :=
  { year := d.year, month := d.month, day := d.day }

@[legal_auxiliary "同构往返恒等式：ymdToDate ∘ dateToYmd = id"]
theorem ymdToDate_dateToYmd (d : PeriodEndDayAdjust.Date) :
    ymdToDate (dateToYmd d) = d := by
  cases d; rfl

@[legal_auxiliary "同构往返恒等式：dateToYmd ∘ ymdToDate = id"]
theorem dateToYmd_ymdToDate (d : Ymd) :
    dateToYmd (ymdToDate d) = d := by
  cases d; rfl

@[legal_auxiliary "闰年判定同构辅助引理"]
private theorem isLeapYear_eq (y : Nat) :
    PeriodEndDayAdjust.isLeapYear y = TimePeriod.isLeapYear y := rfl

@[legal_auxiliary "月天数判定同构辅助引理"]
private theorem daysInMonth_eq (y m : Nat) :
    PeriodEndDayAdjust.daysInMonth y m = TimePeriod.daysInMonth y m := by
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m <;>
    simp [PeriodEndDayAdjust.daysInMonth, TimePeriod.daysInMonth, isLeapYear_eq] <;> rfl

/-- Universal Art. 202 month-addition agreement: for every valid Gregorian date `start` and
every `n : Nat`, `PeriodEndDayAdjust.periodEndMonths start n` agrees identically with
`TimePeriod.Ymd.addMonthsClamped? (dateToYmd start) n`. -/
@[legal_auxiliary "公历加月纯日历同构引理，供 periodLastDayWithCalendar 桥接使用"]
theorem periodEndMonths_agrees_with_addMonthsClamped
    (start : PeriodEndDayAdjust.Date) (n : Nat)
    (hv : (dateToYmd start).valid = true) :
    (dateToYmd start).addMonthsClamped? n =
      some (dateToYmd (PeriodEndDayAdjust.periodEndMonths start n)) := by
  have hv' : 1 ≤ start.year ∧ 1 ≤ start.month ∧ start.month ≤ 12 ∧ 1 ≤ start.day ∧
      start.day ≤ TimePeriod.daysInMonth start.year start.month := by
    have h0 := hv
    unfold Ymd.valid dateToYmd at h0
    exact of_decide_eq_true h0
  rcases hv' with ⟨hy, hm1, hm12, hd1, hdm⟩
  unfold Ymd.addMonthsClamped?
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  unfold PeriodEndDayAdjust.periodEndMonths dateToYmd
  dsimp only
  have hdiv : ((start.year - 1) * 12 + (start.month - 1) + n) / 12 + 1 =
      start.year + (start.month + n - 1) / 12 := by omega
  have hmod : ((start.year - 1) * 12 + (start.month - 1) + n) % 12 + 1 =
      (start.month + n - 1) % 12 + 1 := by omega
  simp only [hdiv, hmod, daysInMonth_eq]

/-- Universal Art. 202 year-addition agreement: for every valid Gregorian date `start` and
every `n : Nat`, `PeriodEndDayAdjust.periodEndYears start n` agrees identically with
`TimePeriod.Ymd.addYearsClamped? (dateToYmd start) n`. -/
@[legal_auxiliary "公历加年纯日历同构引理"]
theorem periodEndYears_agrees_with_addYearsClamped
    (start : PeriodEndDayAdjust.Date) (n : Nat)
    (hv : (dateToYmd start).valid = true) :
    (dateToYmd start).addYearsClamped? n =
      some (dateToYmd (PeriodEndDayAdjust.periodEndYears start n)) := by
  unfold Ymd.addYearsClamped?
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  unfold PeriodEndDayAdjust.periodEndYears dateToYmd
  simp only [daysInMonth_eq]

/-- Universal Art. 202 combined years+months agreement with `addMonthsClamped?`. -/
@[legal_auxiliary "公历年月合并纯日历同构引理"]
theorem periodEnd_agrees_with_addMonthsClamped
    (start : PeriodEndDayAdjust.Date) (years months : Nat)
    (hv : (dateToYmd start).valid = true) :
    (dateToYmd start).addMonthsClamped? (12 * years + months) =
      some (dateToYmd (PeriodEndDayAdjust.periodEnd start years months)) :=
  periodEndMonths_agrees_with_addMonthsClamped start (12 * years + months) hv

/-- Universal next-day agreement: for every valid Gregorian date `d`,
`PeriodEndDayAdjust.nextDate d` agrees identically with `TimePeriod.Ymd.nextDay? (dateToYmd d)`. -/
@[legal_auxiliary "公历次日计算纯日历同构引理"]
theorem nextDate_agrees_with_nextDay
    (d : PeriodEndDayAdjust.Date) (hv : (dateToYmd d).valid = true) :
    (dateToYmd d).nextDay? = some (dateToYmd (PeriodEndDayAdjust.nextDate d)) := by
  have hv' : 1 ≤ d.year ∧ 1 ≤ d.month ∧ d.month ≤ 12 ∧ 1 ≤ d.day ∧
      d.day ≤ TimePeriod.daysInMonth d.year d.month := by
    have h0 := hv
    unfold Ymd.valid dateToYmd at h0
    exact of_decide_eq_true h0
  rcases hv' with ⟨hy, hm1, hm12, hd1, hdm⟩
  have hnext_valid_and_ord :
      (dateToYmd (PeriodEndDayAdjust.nextDate d)).valid = true ∧
      (dateToYmd (PeriodEndDayAdjust.nextDate d)).toOrdinal = (dateToYmd d).toOrdinal + 1 := by
    unfold PeriodEndDayAdjust.nextDate
    rw [daysInMonth_eq]
    by_cases hlt : d.day < TimePeriod.daysInMonth d.year d.month
    · simp only [hlt, ↓reduceIte, Ymd.valid, Ymd.toOrdinal, dateToYmd, decide_eq_true_eq]
      exact ⟨⟨hy, hm1, hm12, by omega, by omega⟩, by omega⟩
    · simp only [hlt, ↓reduceIte]
      have hdeq : d.day = TimePeriod.daysInMonth d.year d.month := by omega
      by_cases hmlt : d.month < 12
      · simp only [hmlt, ↓reduceIte, Ymd.valid, Ymd.toOrdinal, dateToYmd, decide_eq_true_eq]
        have hcases :
            d.month = 1 ∨ d.month = 2 ∨ d.month = 3 ∨ d.month = 4 ∨
            d.month = 5 ∨ d.month = 6 ∨ d.month = 7 ∨ d.month = 8 ∨
            d.month = 9 ∨ d.month = 10 ∨ d.month = 11 := by omega
        rcases hcases with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm <;>
        · simp only [hm, TimePeriod.daysInMonth, TimePeriod.daysBeforeMonth] at hdeq ⊢
          cases hL : TimePeriod.isLeapYear d.year <;>
            simp only [hL, Bool.false_eq_true, ↓reduceIte] at hdeq ⊢ <;> omega
      · simp only [hmlt, ↓reduceIte, Ymd.valid, Ymd.toOrdinal, dateToYmd, decide_eq_true_eq]
        have hm12eq : d.month = 12 := by omega
        have hsucc := daysBeforeYear_succ d.year hy
        simp only [hm12eq, TimePeriod.daysInMonth, TimePeriod.daysBeforeMonth] at hdeq ⊢
        unfold TimePeriod.daysInYear at hsucc
        cases hL : TimePeriod.isLeapYear d.year <;>
          simp only [hL, Bool.false_eq_true, ↓reduceIte] at hsucc hdeq ⊢ <;> omega
  have ⟨hnextV, hnextOrd⟩ := hnext_valid_and_ord
  unfold Ymd.nextDay? Ymd.addDays?
  simp only [hv, ↓reduceIte]
  rw [← hnextOrd, ofOrdinal?_toOrdinal_eq_some hnextV]

/-- Civil Code Arts. 202 + 203(1) pipeline bridged to a multi-year `StatutoryHolidayCalendar`.
Computes the exact Art. 202 corresponding/month-end date for `years` years and `months` months
(requiring `years + months > 0` so zero-length periods fail closed as `.nonPositivePeriod`) and
rolls over statutory holidays using `cal.computePeriodEnd` (failing closed to
`.missingHolidayData` on uncovered dates and `.scheduleConflict` on contradictory notices). -/
@[legal_model] def periodLastDayWithCalendar
    (cal : StatutoryHolidayCalendar) (start : PeriodEndDayAdjust.Date)
    (years months : Nat) (holidayFuel : Nat := 60) :
    TimeOutcome PeriodEndDayAdjust.Date :=
  match cal.computePeriodEnd (dateToYmd start) (.months (12 * years + months))
      .excludeStartDay .rolloverToNextWorkday holidayFuel with
  | .determined res => .determined (ymdToDate res)
  | .unknown reason => .unknown reason

/-- Universal soundness and first-workday minimality for `periodLastDayWithCalendar`:
whenever a last day `res` is determined for a valid `start` and positive duration,
`res` is a valid Gregorian `.workday` under `cal`, lies on or after the Art. 202 raw expiry
`raw = periodEnd start years months`, and every date strictly between `raw` and `res`
(inclusive of `raw` when rolled over) is a `.statutoryHoliday` under `cal`. -/
theorem periodLastDayWithCalendar_sound_and_minimal
    {cal : StatutoryHolidayCalendar} {start res : PeriodEndDayAdjust.Date}
    {years months holidayFuel : Nat}
    (h : periodLastDayWithCalendar cal start years months holidayFuel = .determined res) :
    (dateToYmd res).valid = true ∧
    cal.classify (dateToYmd res) = .workday ∧
    (dateToYmd (PeriodEndDayAdjust.periodEnd start years months)).toOrdinal ≤
      (dateToYmd res).toOrdinal ∧
    (∀ x : Ymd, x.valid = true →
      (dateToYmd (PeriodEndDayAdjust.periodEnd start years months)).toOrdinal ≤ x.toOrdinal →
      x.toOrdinal < (dateToYmd res).toOrdinal →
      cal.classify x = .statutoryHoliday) := by
  unfold periodLastDayWithCalendar at h
  cases hcomp : cal.computePeriodEnd (dateToYmd start) (.months (12 * years + months))
      .excludeStartDay .rolloverToNextWorkday holidayFuel with
  | unknown _ => simp [hcomp] at h
  | determined resYmd =>
    simp only [hcomp, TimeOutcome.determined.injEq] at h
    subst h
    rw [dateToYmd_ymdToDate]
    have ⟨hresV, hresW, raw, hraw, hle, hmin⟩ :=
      StatutoryHolidayCalendar.rollover_sound_and_minimal hcomp
    unfold computeRawPeriodEnd at hraw
    by_cases hv : (dateToYmd start).valid = true
    · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hraw
      cases hm : 12 * years + months with
      | zero => simp [hm] at hraw
      | succ k =>
        simp only [hm] at hraw
        have hadd := periodEnd_agrees_with_addMonthsClamped start years months hv
        rw [hm] at hadd
        rw [hadd] at hraw
        simp only [TimeOutcome.determined.injEq] at hraw
        subst hraw
        exact ⟨hresV, hresW, hle, hmin⟩
    · simp [hv] at hraw

/-- Exact workday agreement: when the Art. 202 raw expiry `raw = periodEnd start years months`
is classified as `.workday` by `cal` (and `start` is valid with `12 * years + months > 0`),
`periodLastDayWithCalendar` produces `raw` with zero rollover, agreeing identically with
`PeriodEndDayAdjust.periodLastDay start years months (fun _ => false) dummy`. -/
theorem periodLastDayWithCalendar_workday_agrees
    {cal : StatutoryHolidayCalendar} {start dummy : PeriodEndDayAdjust.Date}
    {years months holidayFuel : Nat}
    (hv : (dateToYmd start).valid = true)
    (hpos : 0 < 12 * years + months)
    (hwork : cal.classify (dateToYmd (PeriodEndDayAdjust.periodEnd start years months)) = .workday) :
    periodLastDayWithCalendar cal start years months holidayFuel =
      .determined (PeriodEndDayAdjust.periodLastDay start years months (fun _ => false) dummy) := by
  obtain ⟨k, hk⟩ : ∃ k, 12 * years + months = k + 1 := ⟨12 * years + months - 1, by omega⟩
  unfold periodLastDayWithCalendar StatutoryHolidayCalendar.computePeriodEnd
    TimePeriod.computePeriodEnd computeRawPeriodEnd
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hk]
  have hadd := periodEnd_agrees_with_addMonthsClamped start years months hv
  have hrawV : (dateToYmd (PeriodEndDayAdjust.periodEnd start years months)).valid = true :=
    (addMonthsClamped?_valid hadd).2
  rw [hk] at hadd
  rw [hadd]
  dsimp only
  rw [adjustForHoliday_workday_unchanged hrawV hwork]
  simp only [ymdToDate_dateToYmd, PeriodEndDayAdjust.periodLastDay, PeriodEndDayAdjust.adjustLastDay,
    Bool.false_eq_true, ↓reduceIte]

/-- Exact single-day holiday-rollover agreement with `PeriodEndDayAdjust.adjustLastDay`:
if `raw = periodEnd start years months` is a `.statutoryHoliday` and its next day
`nextDate raw` is a `.workday` under `cal` (with `holidayFuel ≥ 1`), then
`periodLastDayWithCalendar` equals `PeriodEndDayAdjust.adjustLastDay (fun _ => true) raw raw`. -/
theorem periodLastDayWithCalendar_single_holiday_agrees
    {cal : StatutoryHolidayCalendar} {start : PeriodEndDayAdjust.Date}
    {years months holidayFuel : Nat}
    (hv : (dateToYmd start).valid = true)
    (hpos : 0 < 12 * years + months)
    (hfuel : 1 ≤ holidayFuel)
    (hhol : cal.classify (dateToYmd (PeriodEndDayAdjust.periodEnd start years months)) = .statutoryHoliday)
    (hnextW : cal.classify (dateToYmd (PeriodEndDayAdjust.nextDate
        (PeriodEndDayAdjust.periodEnd start years months))) = .workday) :
    periodLastDayWithCalendar cal start years months holidayFuel =
      .determined (PeriodEndDayAdjust.adjustLastDay (fun _ => true)
        (PeriodEndDayAdjust.periodEnd start years months)
        (PeriodEndDayAdjust.periodEnd start years months)) := by
  obtain ⟨f, rfl⟩ : ∃ f, holidayFuel = f + 1 := ⟨holidayFuel - 1, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, 12 * years + months = k + 1 := ⟨12 * years + months - 1, by omega⟩
  unfold periodLastDayWithCalendar StatutoryHolidayCalendar.computePeriodEnd
    TimePeriod.computePeriodEnd computeRawPeriodEnd
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hk]
  have hadd := periodEnd_agrees_with_addMonthsClamped start years months hv
  have hrawV : (dateToYmd (PeriodEndDayAdjust.periodEnd start years months)).valid = true :=
    (addMonthsClamped?_valid hadd).2
  rw [hk] at hadd
  rw [hadd]
  dsimp only
  have hnext := nextDate_agrees_with_nextDay (PeriodEndDayAdjust.periodEnd start years months) hrawV
  have hnextV : (dateToYmd (PeriodEndDayAdjust.nextDate
      (PeriodEndDayAdjust.periodEnd start years months))).valid = true :=
    (addDays?_spec hnext).2.1
  unfold adjustForHoliday
  simp only [hrawV, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  unfold adjustForHoliday.go
  simp only [hhol, hnext]
  have hnextAdj : adjustForHoliday.go cal.classify f
      (dateToYmd (PeriodEndDayAdjust.nextDate (PeriodEndDayAdjust.periodEnd start years months))) =
      .determined (dateToYmd (PeriodEndDayAdjust.nextDate (PeriodEndDayAdjust.periodEnd start years months))) := by
    cases f <;> simp [adjustForHoliday.go, hnextW]
  rw [hnextAdj]
  simp only [ymdToDate_dateToYmd, PeriodEndDayAdjust.adjustLastDay, ↓reduceIte]

/-- Fail-closed coverage boundary: if `cal` does not cover the Art. 202 raw expiry date,
`periodLastDayWithCalendar` returns `.unknown .missingHolidayData` rather than assuming
the date is a non-holiday workday. -/
theorem periodLastDayWithCalendar_uncovered_fails_closed
    {cal : StatutoryHolidayCalendar} {start : PeriodEndDayAdjust.Date}
    {years months holidayFuel : Nat}
    (hv : (dateToYmd start).valid = true)
    (hpos : 0 < 12 * years + months)
    (huncov : cal.isCovered (dateToYmd (PeriodEndDayAdjust.periodEnd start years months)) = false) :
    periodLastDayWithCalendar cal start years months holidayFuel =
      .unknown .missingHolidayData := by
  obtain ⟨k, hk⟩ : ∃ k, 12 * years + months = k + 1 := ⟨12 * years + months - 1, by omega⟩
  unfold periodLastDayWithCalendar StatutoryHolidayCalendar.computePeriodEnd
    TimePeriod.computePeriodEnd computeRawPeriodEnd
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hk]
  have hadd := periodEnd_agrees_with_addMonthsClamped start years months hv
  have hrawV : (dateToYmd (PeriodEndDayAdjust.periodEnd start years months)).valid = true :=
    (addMonthsClamped?_valid hadd).2
  rw [hk] at hadd
  rw [hadd]
  dsimp only
  have hunk := StatutoryHolidayCalendar.classify_uncovered_is_unknown cal _ huncov
  rw [adjustForHoliday_unknown_fails_closed hrawV hunk]

/-- Fail-closed conflict boundary: if two notices in `cal` disagree on the Art. 202 raw
expiry date, `periodLastDayWithCalendar` returns `.unknown .scheduleConflict`. -/
theorem periodLastDayWithCalendar_conflict_fails_closed
    {cal : StatutoryHolidayCalendar} {e₁ e₂ : AnnualHolidayEntry}
    {start : PeriodEndDayAdjust.Date} {years months holidayFuel : Nat}
    (hv : (dateToYmd start).valid = true)
    (hpos : 0 < 12 * years + months)
    (h1 : e₁ ∈ cal.entries) (h2 : e₂ ∈ cal.entries)
    (hw : e₁.classify (dateToYmd (PeriodEndDayAdjust.periodEnd start years months)) = .workday)
    (hh : e₂.classify (dateToYmd (PeriodEndDayAdjust.periodEnd start years months)) = .statutoryHoliday) :
    periodLastDayWithCalendar cal start years months holidayFuel =
      .unknown .scheduleConflict := by
  obtain ⟨k, hk⟩ : ∃ k, 12 * years + months = k + 1 := ⟨12 * years + months - 1, by omega⟩
  unfold periodLastDayWithCalendar StatutoryHolidayCalendar.computePeriodEnd
    TimePeriod.computePeriodEnd computeRawPeriodEnd
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hk]
  have hadd := periodEnd_agrees_with_addMonthsClamped start years months hv
  have hrawV : (dateToYmd (PeriodEndDayAdjust.periodEnd start years months)).valid = true :=
    (addMonthsClamped?_valid hadd).2
  rw [hk] at hadd
  rw [hadd]
  dsimp only
  have hconf := StatutoryHolidayCalendar.classify_conflict_of_disagree h1 h2 hw hh
  rw [adjustForHoliday_conflict_fails_closed hrawV hconf]

/-! ## 2. `CivilTimeLimits.Calendar` ↔ `StatutoryHolidayCalendar` (Civil Code Arts. 200–204) -/

/-- Instantiate `CivilTimeLimits.Calendar` directly from a multi-year `StatutoryHolidayCalendar`. -/
@[legal_model] def civilTimeLimitsCalendarOfHoliday
    (cal : StatutoryHolidayCalendar)
    (policy : HolidayPolicy := .rolloverToNextWorkday) :
    CivilTimeLimits.Calendar :=
  gregorianArt201Calendar policy cal.classify

/-- Universal soundness of `civilTimeLimitsCalendarOfHoliday`: whenever `cal.computePeriodEnd`
determines `endDay` from a valid `start`, `CivilTimeLimits.lastDay` computes `endDay.toOrdinal`. -/
theorem civilTimeLimitsCalendarOfHoliday_lastDay_eq
    {cal : StatutoryHolidayCalendar} {start endDay : Ymd}
    {dur : CivilTimeLimits.Duration} {policy : HolidayPolicy}
    (hv : start.valid = true)
    (hcomp : cal.computePeriodEnd start (toPeriodSpec dur) .excludeStartDay policy = .determined endDay) :
    CivilTimeLimits.lastDay (civilTimeLimitsCalendarOfHoliday cal policy) start.toOrdinal dur =
      some endDay.toOrdinal :=
  gregorianArt201Calendar_lastDay_eq hv hcomp

/-- An unresolved calculation never supplies a fallback duration to the downstream calendar. -/
theorem civilTimeLimitsCalendarOfHoliday_unknown_none
    {cal : StatutoryHolidayCalendar} {start : Ymd}
    {dur : CivilTimeLimits.Duration} {policy : HolidayPolicy} {reason : TimeUnknownReason}
    (hv : start.valid = true)
    (h : cal.computePeriodEnd start (toPeriodSpec dur) .excludeStartDay policy = .unknown reason) :
    CivilTimeLimits.lastDay (civilTimeLimitsCalendarOfHoliday cal policy) start.toOrdinal dur =
      none := by
  unfold CivilTimeLimits.lastDay civilTimeLimitsCalendarOfHoliday gregorianArt201Calendar
  rw [ofOrdinal?_toOrdinal_eq_some hv]
  dsimp only
  unfold StatutoryHolidayCalendar.computePeriodEnd at h
  rw [h]
  rfl

/-! ## 3. `StatutoryTimePeriod` Direct `StatutoryHolidayCalendar` Wrappers -/

/-- Civil Code Arts. 188, 194, 195, 197, 200–204 ordinary limitation evaluator accepting a
multi-year `StatutoryHolidayCalendar` directly. -/
@[legal_model] def evaluateCivilOrdinaryLimitationWithCalendar
    (damageDay knownDay : Ymd)
    (events : List LimitationEvent)
    (cal : StatutoryHolidayCalendar)
    (courtExtendedCeiling : Option Ymd := none)
    (holidayPolicy : HolidayPolicy := .rolloverToNextWorkday) :
    TimeOutcome PeriodState :=
  evaluateCivilOrdinaryLimitation damageDay knownDay events cal.classify
    courtExtendedCeiling holidayPolicy

/-- Civil Code Art. 188(2) 20-year long-stop evaluator accepting `StatutoryHolidayCalendar`. -/
@[legal_model] def evaluateCivilLongStopWithCalendar
    (damageDay : Ymd)
    (events : List LimitationEvent)
    (cal : StatutoryHolidayCalendar)
    (courtExtendedTo : Option Ymd := none)
    (holidayPolicy : HolidayPolicy := .rolloverToNextWorkday) :
    TimeOutcome PeriodState :=
  evaluateCivilLongStopPeriod damageDay events cal.classify courtExtendedTo holidayPolicy

/-- Civil Code Art. 199 exclusion-period evaluator accepting `StatutoryHolidayCalendar`. -/
@[legal_model] def evaluateCivilExclusionWithCalendar
    (anchorDay : Ymd)
    (duration : PeriodSpec)
    (outerCap : Option LongStopConfig)
    (events : List LimitationEvent)
    (cal : StatutoryHolidayCalendar)
    (holidayPolicy : HolidayPolicy := .rolloverToNextWorkday) :
    TimeOutcome PeriodState :=
  evaluateCivilExclusionPeriod anchorDay duration outerCap events cal.classify holidayPolicy

/-- Universal 20-year cap soundness when plugged into any multi-year `StatutoryHolidayCalendar`. -/
theorem civil_ordinary_limitation_with_calendar_bounded
    {damageDay knownDay cap : Ymd} {events : List LimitationEvent}
    {cal : StatutoryHolidayCalendar} {ext : Option Ymd}
    {policy : HolidayPolicy} {st : PeriodState}
    (h : evaluateCivilOrdinaryLimitationWithCalendar damageDay knownDay events cal ext policy =
      .determined st)
    (hcap : st.longStopExpiry = some cap) :
    st.effectiveExpiry.toOrdinal ≤ cap.toOrdinal :=
  civil_ordinary_limitation_bounded_by_twenty_year_cap h hcap

/-! ## 4. Statutory Source Anchors & `LegalModel` Conformance Records -/

@[legal_source] def civilCodeArt202Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 202, "1"⟩
  quotation := "按照年、月计算期间的，到期月的对应日为期间的最后一日；没有对应日的，月末日为期间的最后一日。"

@[legal_source] def civilCodeArt203p1Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 203, "1"⟩
  quotation := "期间的最后一日是法定休假日的，以法定休假日结束的次日为期间的最后一日。"

@[legal_source] def civilCodeArt188p2Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 188, "2"⟩
  quotation := "诉讼时效期间自权利人知道或者应当知道权利受到损害以及义务人之日起计算。法律另有规定的，依照其规定。但是，自权利受到损害之日起超过二十年的，人民法院不予保护，有特殊情况的，人民法院可以根据权利人的申请决定延长。"

@[legal_source] def civilCodeArt199Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 199, "1"⟩
  quotation := "法律规定或者当事人约定的撤销权、解除权等权利的存续期间，除法律另有规定外，自权利人知道或者应当知道权利产生之日起计算，不适用有关诉讼时效中止、中断和延长的规定。存续期间届满，撤销权、解除权等权利消灭。"

@[legal_model] def periodLastDayWithCalendarModel :
    LegalModel (StatutoryHolidayCalendar → PeriodEndDayAdjust.Date → Nat → Nat → Nat → TimeOutcome PeriodEndDayAdjust.Date) :=
  ⟨{ source := civilCodeArt203p1Source, methods := [.literal, .systematic]
     supporting := [⟨civilCodeArt202Source, .relatedProvision, "第 202 条确定按年、月计算期间的对应日或月末日。"⟩]
     conclusion := "以多年度组合节假日历替代调用方手填休假日结束日，自动完成第 202 条对应日/月末日与第 203 条第 1 款连续休假日顺延，并在缺日历数据或通知冲突时失效关闭。"
     scopeNote := "仅桥接第 202 条与第 203 条第 1 款公历日期与节假日顺延，第 203 条第 2 款截止时点仍由既有模型承载。"
     externalFacts := ["经核验的多年度国务院办公厅法定节假日通知日历表、期间起算日与年/月长度。"] },
    @periodLastDayWithCalendar⟩

@[legal_model] def civilTimeLimitsCalendarOfHolidayModel :
    LegalModel (StatutoryHolidayCalendar → HolidayPolicy → CivilTimeLimits.Calendar) :=
  ⟨{ source := civilCodeArt203p1Source, methods := [.literal, .systematic]
     supporting := [⟨civilCodeArt202Source, .relatedProvision, "第 202 条确定按年、月计算期间的对应日或月末日。"⟩]
     conclusion := "将多年度法定节假日历接入 CivilTimeLimits.Calendar。需要顺延而日历未覆盖时返回 none，禁用顺延时仅按公历计算。"
     scopeNote := "仅提供日历接口实例，具体请求权成立与时效中断事由由 CivilTimeLimits 既有模型核定。"
     externalFacts := ["经核验的多年度法定节假日日历表及是否适用节假日顺延的策略。"] },
    @civilTimeLimitsCalendarOfHoliday⟩

@[legal_model] def civilOrdinaryLimitationWithCalendarModel :
    LegalModel (Ymd → Ymd → List LimitationEvent → StatutoryHolidayCalendar → Option Ymd → HolidayPolicy → TimeOutcome PeriodState) :=
  ⟨{ source := civilCodeArt203p1Source, methods := [.literal, .systematic]
     supporting := [⟨civilCodeArt188p2Source, .relatedProvision, "第 188 条第 2 款规定起算日与二十年最长保护期上限。"⟩]
     conclusion := "以多年度 StatutoryHolidayCalendar 直接驱动民法典普通诉讼时效核算并保留二十年最长保护期上限。"
     scopeNote := "仅将既有 StatutoryTimePeriod 入口适配为直接接收多年度节假日历。"
     externalFacts := ["经核验的多年度法定节假日日历表、损害发生日、知悉日及中止/中断事件序列。"] },
    @evaluateCivilOrdinaryLimitationWithCalendar⟩

@[legal_model] def civilLongStopWithCalendarModel :
    LegalModel (Ymd → List LimitationEvent → StatutoryHolidayCalendar → Option Ymd → HolidayPolicy → TimeOutcome PeriodState) :=
  ⟨{ source := civilCodeArt188p2Source, methods := [.literal, .systematic]
     supporting := [⟨civilCodeArt203p1Source, .relatedProvision, "第 203 条第 1 款提供节假日顺延规则。"⟩]
     conclusion := "以多年度 StatutoryHolidayCalendar 驱动二十年最长保护期核算，免疫中止中断且仅接受法院明示延长。"
     scopeNote := "仅适配既有 evaluateCivilLongStopPeriod 入口以直接接收多年度节假日历。"
     externalFacts := ["经核验的多年度法定节假日日历表、权利受到损害日及法院是否依申请延长。"] },
    @evaluateCivilLongStopWithCalendar⟩

@[legal_model] def civilExclusionWithCalendarModel :
    LegalModel (Ymd → PeriodSpec → Option LongStopConfig → List LimitationEvent → StatutoryHolidayCalendar → HolidayPolicy → TimeOutcome PeriodState) :=
  ⟨{ source := civilCodeArt199Source, methods := [.literal, .systematic]
     supporting := [⟨civilCodeArt203p1Source, .relatedProvision, "第 203 条第 1 款提供法定休假日顺延规则。"⟩]
     conclusion := "以多年度 StatutoryHolidayCalendar 驱动除斥期间核算并严格免疫中止、中断与延长。"
     scopeNote := "仅适配既有 evaluateCivilExclusionPeriod 入口以直接接收多年度节假日历。"
     externalFacts := ["经核验的多年度法定节假日日历表、除斥期间起算日与法定长度。"] },
    @evaluateCivilExclusionWithCalendar⟩

end CnLaw.Semantics.StatutoryHolidayCalendarBridge
