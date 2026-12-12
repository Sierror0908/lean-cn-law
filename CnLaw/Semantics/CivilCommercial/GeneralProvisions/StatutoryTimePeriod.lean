import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.Organization
import CnLaw.Semantics.CivilCommercial.GeneralProvisions.CivilTimeLimits

/-!
# CnLaw.Semantics.CivilCommercial.GeneralProvisions.StatutoryTimePeriod

Semantic bridge connecting the law-agnostic `CnLaw.Kernel.TimePeriod` engine to:
1. **PRC Civil Code (《中华人民共和国民法典》, enacted 2020-05-28, effective 2021-01-01)**:
   - Arts. 200–204 (Gregorian calendar units, start-day exclusion, corresponding month/year day
     with end-of-month clamping, statutory holiday rollover, 24:00 / business-hours cutoff,
     and statutory/agreed overrides);
   - Arts. 188, 194, 195, 197, 199 (3-year ordinary limitation, 20-year long-stop ceiling and
     court extension, last-6-month suspension, interruption & procedure-end restart, invalidity
     of agreements altering limitation rules or waiving limitation in advance, and
     exclusion-period immunity).
2. **SPC General Provisions Interpretation (法释〔2022〕6号, effective 2022-03-01)**:
   - Art. 35 (3-year ordinary limitation admits suspension & interruption but not extension;
     20-year long-stop period does not admit suspension or interruption);
   - Art. 38(1) (multiple consecutive interruptions during renewed limitation periods).
3. **Existing repository modules**:
   - Instantiates `CnLaw.Semantics.CivilTimeLimits.Calendar` with a verified Gregorian Art. 201–203
     calendar engine and proves exact computed agreement with `CivilTimeLimits.marchCalendar`;
   - Proves exact agreement between `TimePeriod.checkDeadline` and `CivilTimeLimits.afterCutoff`
     both strictly off the last day and on the last day via `CivilTimeLimits.afterClosing`;
   - Provides a lossless bijection between `TimePeriod.Epistemic` and `Organization.FactStatus`.

Official partial-window holiday schedules (such as May 2024 under 国办发明电〔2023〕7号) are
clearly distinguished from synthetic multi-decade weekday-only replay fixtures inside
`ReplayFixtures`.
-/

namespace CnLaw.Semantics.CivilCommercial.GeneralProvisions.StatutoryTimePeriod

open CnLaw.TimePeriod
open CnLaw.Organization
open CnLaw.Semantics.CivilTimeLimits

/-! ## 1. Epistemic Bridge to `CnLaw.Kernel.Organization` -/

/-- Convert `TimePeriod.Epistemic` to `Organization.FactStatus`. -/
def toFactStatus : Epistemic → FactStatus
  | .confirmed => .established
  | .refuted => .negated
  | .unverified => .undetermined

/-- Convert `Organization.FactStatus` to `TimePeriod.Epistemic`. -/
def ofFactStatus : FactStatus → Epistemic
  | .established => .confirmed
  | .negated => .refuted
  | .undetermined => .unverified

theorem ofFactStatus_toFactStatus (e : Epistemic) : ofFactStatus (toFactStatus e) = e := by
  cases e <;> rfl

theorem toFactStatus_ofFactStatus (f : FactStatus) : toFactStatus (ofFactStatus f) = f := by
  cases f <;> rfl

/-! ## 2. Verified Gregorian Bridge to `CivilTimeLimits.Calendar` -/

/-- Map `CivilTimeLimits.Duration` constructors onto `TimePeriod.PeriodSpec`. -/
def toPeriodSpec : CivilTimeLimits.Duration → PeriodSpec
  | .ninetyDays => .days 90
  | .oneYear => .years 1
  | .threeYears => .years 3
  | .fiveYears => .years 5
  | .twentyYears => .years 20

/-- Real proleptic Gregorian instantiation of `CivilTimeLimits.Calendar` under
Civil Code Arts. 200–203 (`excludeStartDay` + `holidayPolicy` + fail-closed `DaySchedule`). -/
def gregorianArt201Calendar (holidayPolicy : HolidayPolicy) (sched : DaySchedule) :
    CivilTimeLimits.Calendar :=
  fun startOrd dur =>
    match Ymd.ofOrdinal? startOrd with
    | none => none
    | some startYmd =>
      match computePeriodEnd startYmd (toPeriodSpec dur) .excludeStartDay holidayPolicy sched with
      | .unknown _ => none
      | .determined endYmd =>
        if startOrd < endYmd.toOrdinal then some (endYmd.toOrdinal - startOrd)
        else none

/-- Soundness of the `CivilTimeLimits.Calendar` bridge: whenever `computePeriodEnd` determines
`endDay` from a valid `start` under `excludeStartDay`, `CivilTimeLimits.lastDay` computes
`endDay.toOrdinal` (strictly positive span proved internally via `computePeriodEnd_excludeStart_gt`). -/
theorem gregorianArt201Calendar_lastDay_eq
    {start endDay : Ymd} {dur : CivilTimeLimits.Duration}
    {policy : HolidayPolicy} {sched : DaySchedule}
    (hv : start.valid = true)
    (hcomp : computePeriodEnd start (toPeriodSpec dur) .excludeStartDay policy sched = .determined endDay) :
    CivilTimeLimits.lastDay (gregorianArt201Calendar policy sched) start.toOrdinal dur =
      some endDay.toOrdinal := by
  have hlt : start.toOrdinal < endDay.toOrdinal := computePeriodEnd_excludeStart_gt hcomp
  unfold CivilTimeLimits.lastDay gregorianArt201Calendar
  rw [ofOrdinal?_toOrdinal_eq_some hv]
  dsimp only
  rw [hcomp]
  simp only [hlt, ↓reduceIte, Option.map_some]
  congr 1
  omega

/-- Strict non-last-day agreement (`e ≠ l`) between `TimePeriod.checkDeadline` and
`CivilTimeLimits.afterCutoff` when `start < last` and `start ≤ e`. -/
theorem checkDeadline_agrees_with_afterCutoff_strict
    {s l e : Ymd} {clock : Option (Nat × Nat)} {afterClose : Option Bool}
    (hs : s.valid = true) (hl : l.valid = true) (he : e.valid = true)
    (hsl : s.lt l = true) (hse : e.lt s = false) (hne : e ≠ l) :
    (checkDeadline s l e clock = .determined .expired ↔
      CivilTimeLimits.afterCutoff s.toOrdinal l.toOrdinal e.toOrdinal afterClose = some true) ∧
    (checkDeadline s l e clock = .determined .timely ↔
      CivilTimeLimits.afterCutoff s.toOrdinal l.toOrdinal e.toOrdinal afterClose = some false) := by
  have hord_sl : s.toOrdinal < l.toOrdinal := (toOrdinal_lt_iff hs hl).mpr hsl
  have hnot_ls : l.lt s = false := by
    cases h : l.lt s
    · rfl
    · have := (toOrdinal_lt_iff hl hs).mpr h; omega
  have hord_se : s.toOrdinal ≤ e.toOrdinal := by
    by_cases hlt : e.toOrdinal < s.toOrdinal
    · have := (toOrdinal_lt_iff he hs).mp hlt; rw [this] at hse; cases hse
    · omega
  have hord_ne : e.toOrdinal ≠ l.toOrdinal := fun h => hne (toOrdinal_inj he hl h)
  have hbeq : (e == l) = false := beq_false_of_ne hne
  unfold checkDeadline CivilTimeLimits.afterCutoff
  simp only [hs, hl, he, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    hse, hnot_ls, hbeq]
  have hcond1 : ¬(e.toOrdinal < s.toOrdinal ∨ l.toOrdinal ≤ s.toOrdinal) := by omega
  simp only [hcond1, hord_ne, ↓reduceIte]
  by_cases hle : l.lt e = true
  · have hord_le : l.toOrdinal < e.toOrdinal := (toOrdinal_lt_iff hl he).mpr hle
    simp [hle, hord_le]
  · have hle_f : l.lt e = false := by cases h : l.lt e <;> simp_all
    have hnot_le : ¬(l.toOrdinal < e.toOrdinal) := fun h =>
      hle ((toOrdinal_lt_iff hl he).mp h)
    simp [hle_f, hnot_le]

/-- Exact last-day (`e = l`) agreement between `TimePeriod.checkDeadline` and
`CivilTimeLimits.afterCutoff` paired with `CivilTimeLimits.afterClosing`. -/
theorem checkDeadline_agrees_with_afterCutoff_lastDay
    {s l : Ymd} {eventMin closingMin : Nat}
    (hs : s.valid = true) (hl : l.valid = true) (hsl : s.lt l = true) :
    (checkDeadline s l l (some (eventMin, closingMin)) = .determined .expired ↔
      CivilTimeLimits.afterCutoff s.toOrdinal l.toOrdinal l.toOrdinal
        (CivilTimeLimits.afterClosing eventMin closingMin) = some true) ∧
    (checkDeadline s l l (some (eventMin, closingMin)) = .determined .timely ↔
      CivilTimeLimits.afterCutoff s.toOrdinal l.toOrdinal l.toOrdinal
        (CivilTimeLimits.afterClosing eventMin closingMin) = some false) ∧
    (checkDeadline s l l (some (eventMin, closingMin)) = .unknown .invalidClockTime ↔
      CivilTimeLimits.afterCutoff s.toOrdinal l.toOrdinal l.toOrdinal
        (CivilTimeLimits.afterClosing eventMin closingMin) = none) := by
  have hord_sl : s.toOrdinal < l.toOrdinal := (toOrdinal_lt_iff hs hl).mpr hsl
  have hnot_ls : l.lt s = false := by
    cases h : l.lt s
    · rfl
    · have := (toOrdinal_lt_iff hl hs).mpr h; omega
  have hnot_ll : l.lt l = false := by simp [Ymd.lt]
  have hcond1 : ¬(l.toOrdinal < s.toOrdinal ∨ l.toOrdinal ≤ s.toOrdinal) := by omega
  unfold checkDeadline CivilTimeLimits.afterCutoff CivilTimeLimits.afterClosing
  simp only [hs, hl, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    hnot_ls, hnot_ll, beq_self_eq_true, hcond1]
  by_cases hvalid : eventMin ≤ 1440 ∧ closingMin ≤ 1440
  · by_cases hle : eventMin ≤ closingMin
    · have hgt : ¬(closingMin < eventMin) := by omega
      simp [hvalid, hle, hgt]
    · have hgt : closingMin < eventMin := by omega
      simp [hvalid, hle, hgt]
  · have hb : (decide (eventMin ≤ 1440) && decide (closingMin ≤ 1440)) = false := by
      by_cases h1 : eventMin ≤ 1440
      · have h2 : ¬(closingMin ≤ 1440) := fun hc => hvalid ⟨h1, hc⟩
        simp [h1, h2]
      · simp [h1]
    simp [hvalid, hb]

/-! ## 3. PRC Civil Code Arts. 188, 194, 195, 197, 199, 200–204 API -/

/-- Evaluate an ordinary PRC civil claim limitation period under Civil Code Arts. 188, 194,
195, 197, 200–204 and SPC General Provisions Interpretation Arts. 35 & 38:
- 3-year ordinary limitation from `knownDay` (admitting suspension in the final 6 months and
  single/consecutive interruptions, not court extension);
- 20-year long-stop ceiling from `damageDay` (immune to suspension and interruption; extendable
  only via an explicit court decision `courtExtendedCeiling`). -/
def evaluateCivilOrdinaryLimitation
    (damageDay knownDay : Ymd)
    (events : List LimitationEvent)
    (sched : DaySchedule)
    (courtExtendedCeiling : Option Ymd := none)
    (holidayPolicy : HolidayPolicy := .rolloverToNextWorkday) :
    TimeOutcome PeriodState :=
  evaluateLimitation
    .ordinaryLimitation
    knownDay
    (.years 3)
    (some { damageDay, duration := .years 20, courtExtendedTo := courtExtendedCeiling })
    events
    holidayPolicy
    sched
    6

/-- Evaluate the standalone 20-year long-stop period under Civil Code Art. 188(2) and
SPC General Provisions Interpretation Art. 35(2): immune to suspension and interruption,
extendable only by an explicit court extension `courtExtendedTo`. -/
def evaluateCivilLongStopPeriod
    (damageDay : Ymd)
    (events : List LimitationEvent)
    (sched : DaySchedule)
    (courtExtendedTo : Option Ymd := none)
    (holidayPolicy : HolidayPolicy := .rolloverToNextWorkday) :
    TimeOutcome PeriodState :=
  evaluateLimitation
    .longStopLimitation
    damageDay
    (.years 20)
    (some { damageDay, duration := .years 20, courtExtendedTo })
    events
    holidayPolicy
    sched
    6

/-- Evaluate a statutory exclusion period under Civil Code Art. 199 (e.g. revocation right
under Art. 152: 1 year / 90 days subject to a 5-year outer ceiling from the juridical act).
Immune to suspension, interruption, prohibited alteration, and court extension. -/
def evaluateCivilExclusionPeriod
    (anchorDay : Ymd)
    (duration : PeriodSpec)
    (outerCap : Option LongStopConfig)
    (events : List LimitationEvent)
    (sched : DaySchedule)
    (holidayPolicy : HolidayPolicy := .rolloverToNextWorkday) :
    TimeOutcome PeriodState :=
  evaluateLimitation
    .exclusionPeriod
    anchorDay
    duration
    outerCap
    events
    holidayPolicy
    sched
    6

/-! ## 4. Universal Civil Code Theorems -/

/-- Civil Code Art. 188(2) + SPC General Provisions Interp Art. 35(2):
no sequence of suspensions or interruptions can push an ordinary 3-year civil claim
past its 20-year long-stop ceiling `cap`. -/
theorem civil_ordinary_limitation_bounded_by_twenty_year_cap
    {damageDay knownDay cap : Ymd} {events : List LimitationEvent}
    {sched : DaySchedule} {ext : Option Ymd} {policy : HolidayPolicy} {st : PeriodState}
    (h : evaluateCivilOrdinaryLimitation damageDay knownDay events sched ext policy = .determined st)
    (hcap : st.longStopExpiry = some cap) :
    st.effectiveExpiry.toOrdinal ≤ cap.toOrdinal :=
  evaluateLimitation_bounded_by_longStop h hcap

/-- Civil Code Art. 188(2) + SPC General Provisions Interp Art. 35(2):
the 20-year long-stop period itself is strictly invariant under suspension and interruption. -/
theorem civil_longStop_immune_to_events
    {damageDay : Ymd} {events : List LimitationEvent}
    {sched : DaySchedule} {ext : Option Ymd} {policy : HolidayPolicy}
    {st st0 : PeriodState}
    (h0 : evaluateCivilLongStopPeriod damageDay [] sched ext policy = .determined st0)
    (h1 : evaluateCivilLongStopPeriod damageDay events sched ext policy = .determined st) :
    st = st0 :=
  longStop_immune_to_events h0 h1

/-- Civil Code Art. 199: an exclusion period (such as a revocation or rescission period)
is strictly invariant under suspension, interruption, and prohibited-alteration events. -/
theorem civil_exclusion_period_immune_to_events
    {anchorDay : Ymd} {dur : PeriodSpec} {outerCap : Option LongStopConfig}
    {events : List LimitationEvent} {sched : DaySchedule} {policy : HolidayPolicy}
    {st st0 : PeriodState}
    (h0 : evaluateCivilExclusionPeriod anchorDay dur outerCap [] sched policy = .determined st0)
    (h1 : evaluateCivilExclusionPeriod anchorDay dur outerCap events sched policy = .determined st) :
    st = st0 :=
  exclusion_immune_to_events h0 h1

/-- Civil Code Art. 199: an exclusion period ignores any `courtExtendedTo` date on its outer cap. -/
theorem civil_exclusion_ignores_courtExtension
    {anchorDay actDay ext : Ymd} {dur : PeriodSpec} {policy : HolidayPolicy} {sched : DaySchedule}
    (hext : ext.valid = true) :
    computeLongStopCap .exclusionPeriod anchorDay
      (some { damageDay := actDay, duration := dur, courtExtendedTo := some ext }) policy sched =
    computeLongStopCap .exclusionPeriod anchorDay
      (some { damageDay := actDay, duration := dur, courtExtendedTo := none }) policy sched :=
  exclusion_ignores_courtExtension hext

/-- Civil Code Art. 197(1)-(2): an agreement purporting to alter the statutory limitation period,
calculation method, or suspension/interruption grounds (or waiving limitation in advance)
leaves both ordinary and long-stop limitation states unchanged. -/
theorem civil_art197_party_agreement_invalid
    {st : PeriodState} {agreedDay : Ymd} {sched : DaySchedule} {policy : HolidayPolicy}
    (hv : agreedDay.valid = true) :
    stepLimitationEvent .ordinaryLimitation (.years 3) 6 policy sched st
      (.prohibitedLimitationAlteration agreedDay) = .determined st ∧
    stepLimitationEvent .longStopLimitation (.years 20) 6 policy sched st
      (.prohibitedLimitationAlteration agreedDay) = .determined st :=
  ⟨prohibited_alteration_leaves_state_unchanged hv,
   prohibited_alteration_leaves_state_unchanged hv⟩

/-- Civil Code Art. 202 (end-of-month clamping without holiday rollover):
Jan 31 + 1 month clamps to Feb 28 in non-leap year 2023 and Feb 29 in leap year 2024;
Feb 29, 2024 + 1 year clamps to Feb 28, 2025, while + 4 years lands on Feb 29, 2028. -/
theorem civil_art202_month_end_and_leap_year_clamping :
    let dummySched : DaySchedule := fun _ => .unknown
    computePeriodEnd ⟨2023, 1, 31⟩ (.months 1) .excludeStartDay .noRollover dummySched =
      .determined ⟨2023, 2, 28⟩ ∧
    computePeriodEnd ⟨2024, 1, 31⟩ (.months 1) .excludeStartDay .noRollover dummySched =
      .determined ⟨2024, 2, 29⟩ ∧
    computePeriodEnd ⟨2024, 2, 29⟩ (.years 1) .excludeStartDay .noRollover dummySched =
      .determined ⟨2025, 2, 28⟩ ∧
    computePeriodEnd ⟨2024, 2, 29⟩ (.years 4) .excludeStartDay .noRollover dummySched =
      .determined ⟨2028, 2, 29⟩ := by
  decide

/-- Civil Code Art. 201(1) vs. Art. 204 (`includeStartDay`), including month-end non-double-clamping:
- `2024-01-01 + 1y` ends `2025-01-01` (`excludeStartDay`) vs `2024-12-31` (`includeStartDay`);
- `2024-03-01 + 1m` inclusive ends `2024-03-31`;
- `2024-03-31 + 1m` inclusive ends `2024-04-30` (NOT Apr 29);
- `2024-01-31 + 1m` inclusive ends `2024-02-29` and `2023-01-31 + 1m` inclusive ends `2023-02-28`;
- `2024-02-29 + 1y` inclusive ends `2025-02-28` (NOT Feb 27);
- `2024-03-11 + 10d` ends `2024-03-21` (`excludeStartDay`) vs `2024-03-20` (`includeStartDay`). -/
theorem civil_art201_vs_art204_start_day_rule :
    let dummySched : DaySchedule := fun _ => .unknown
    computePeriodEnd ⟨2024, 1, 1⟩ (.years 1) .excludeStartDay .noRollover dummySched =
      .determined ⟨2025, 1, 1⟩ ∧
    computePeriodEnd ⟨2024, 1, 1⟩ (.years 1) .includeStartDay .noRollover dummySched =
      .determined ⟨2024, 12, 31⟩ ∧
    computePeriodEnd ⟨2024, 3, 1⟩ (.months 1) .includeStartDay .noRollover dummySched =
      .determined ⟨2024, 3, 31⟩ ∧
    computePeriodEnd ⟨2024, 3, 31⟩ (.months 1) .includeStartDay .noRollover dummySched =
      .determined ⟨2024, 4, 30⟩ ∧
    computePeriodEnd ⟨2024, 1, 31⟩ (.months 1) .includeStartDay .noRollover dummySched =
      .determined ⟨2024, 2, 29⟩ ∧
    computePeriodEnd ⟨2023, 1, 31⟩ (.months 1) .includeStartDay .noRollover dummySched =
      .determined ⟨2023, 2, 28⟩ ∧
    computePeriodEnd ⟨2024, 2, 29⟩ (.years 1) .includeStartDay .noRollover dummySched =
      .determined ⟨2025, 2, 28⟩ ∧
    computePeriodEnd ⟨2024, 3, 11⟩ (.days 10) .excludeStartDay .noRollover dummySched =
      .determined ⟨2024, 3, 21⟩ ∧
    computePeriodEnd ⟨2024, 3, 11⟩ (.days 10) .includeStartDay .noRollover dummySched =
      .determined ⟨2024, 3, 20⟩ := by
  decide

/-- Civil Code Art. 203(2): cutoff clock on the last day distinguishes 24:00 (1440 min)
from business closing time (e.g. 17:00 = 1020 min), and missing clock evidence fails closed. -/
theorem civil_art203_last_day_cutoff_clock :
    checkDeadline ⟨2024, 1, 1⟩ ⟨2024, 3, 11⟩ ⟨2024, 3, 11⟩ none =
      .unknown .missingLastDayClock ∧
    checkDeadline ⟨2024, 1, 1⟩ ⟨2024, 3, 11⟩ ⟨2024, 3, 11⟩ (some (1440, 1440)) =
      .determined .timely ∧
    checkDeadline ⟨2024, 1, 1⟩ ⟨2024, 3, 11⟩ ⟨2024, 3, 11⟩ (some (1020, 1020)) =
      .determined .timely ∧
    checkDeadline ⟨2024, 1, 1⟩ ⟨2024, 3, 11⟩ ⟨2024, 3, 11⟩ (some (1021, 1020)) =
      .determined .expired ∧
    checkDeadline ⟨2024, 1, 1⟩ ⟨2024, 3, 11⟩ ⟨2024, 3, 12⟩ none =
      .determined .expired ∧
    checkDeadline ⟨2024, 1, 1⟩ ⟨2024, 3, 11⟩ ⟨2024, 3, 10⟩ none =
      .determined .timely := by
  decide

/-! ## 5. Official Partial-Window Schedule & Labeled Replay Fixtures -/

namespace ReplayFixtures

/-- Synthetic weekday-only replay schedule covering 2000-01-01..2045-12-31
(explicitly a regression-replay fixture with no statutory holiday overrides, NOT an official
State Council holiday notice). -/
def weekdayFixture2000To2045 : RangeSchedule := {
  rangeStart := ⟨2000, 1, 1⟩
  rangeEnd := ⟨2045, 12, 31⟩
  statutoryHolidays := []
  workingWeekends := []
  weekendsAreHolidays := true
}

/-- May 2024 holiday schedule transcribed from State Council General Office Notice
《国务院办公厅关于2024年部分节假日安排的通知》(国办发明电〔2023〕7号, 2023-10-25),
scoped strictly to `2024-05-01..2024-05-31`: Labor Day holiday `2024-05-01..2024-05-05`
and makeup working Saturday `2024-05-11` (note: the earlier makeup Sunday `2024-04-28`
lies outside this May window, so dates outside May 2024 fail closed to `.unknown`). -/
def may2024StateCouncilSchedule : RangeSchedule := {
  rangeStart := ⟨2024, 5, 1⟩
  rangeEnd := ⟨2024, 5, 31⟩
  statutoryHolidays := [⟨2024, 5, 1⟩, ⟨2024, 5, 2⟩, ⟨2024, 5, 3⟩, ⟨2024, 5, 4⟩, ⟨2024, 5, 5⟩]
  workingWeekends := [⟨2024, 5, 11⟩]
  weekendsAreHolidays := true
}

/-- Computed reproduction of every entry in `CivilTimeLimits.marchCalendar` and
`CivilTimeLimits.march_claim_and_revocation` using the real Gregorian Art. 201–203 engine
(no hardcoded ordinal lookup table). -/
theorem gregorianArt201Calendar_reproduces_civilTimeLimits_march_case :
    let cal := gregorianArt201Calendar .rolloverToNextWorkday weekdayFixture2000To2045.classify
    (⟨2021, 3, 11⟩ : Ymd).toOrdinal = 737860 ∧
    (⟨2022, 3, 10⟩ : Ymd).toOrdinal = 738224 ∧
    CivilTimeLimits.lastDay cal 737860 .oneYear = some 738225 ∧
    CivilTimeLimits.lastDay cal 737860 .threeYears = some 738956 ∧
    CivilTimeLimits.lastDay cal 737860 .fiveYears = some 739686 ∧
    CivilTimeLimits.lastDay cal 737860 .twentyYears = some 745165 ∧
    CivilTimeLimits.lastDay cal 738224 .threeYears = some 739320 ∧
    CivilTimeLimits.revocationDeadline cal 737860 (.fraudOrOther 737860) = some 738225 ∧
    CivilTimeLimits.ordinaryClaimDeadline cal 737860 737860 none = some 738956 ∧
    CivilTimeLimits.ordinaryClaimDeadline cal 737860 737860 (some 738224) = some 739320 := by
  decide

/-- Civil Code Art. 203(1) holiday rollover, makeup workday, schedule conflict, and fail-closed
coverage boundary (using `may2024StateCouncilSchedule` under 国办发明电〔2023〕7号):
- Period ending May 1, 2024 (inside 5-day Labor Day holiday) rolls over to Monday May 6, 2024;
- Period ending Saturday May 11, 2024 (makeup workday) does NOT roll over;
- Period ending June 1, 2024 (outside recorded May window) fails closed to `.missingHolidayData`;
- A conflicting holiday/makeup-workday record fails closed to `.scheduleConflict`;
- A 3-working-day period starting April 30, 2024 skips May 1–5 and lands on May 8, 2024. -/
theorem civil_art203_holiday_rollover_makeup_and_fail_closed :
    let conflictSched : RangeSchedule := {
      rangeStart := ⟨2024, 5, 1⟩, rangeEnd := ⟨2024, 5, 31⟩,
      statutoryHolidays := [⟨2024, 5, 11⟩], workingWeekends := [⟨2024, 5, 11⟩]
    }
    computePeriodEnd ⟨2024, 4, 1⟩ (.months 1) .excludeStartDay .rolloverToNextWorkday
      may2024StateCouncilSchedule.classify = .determined ⟨2024, 5, 6⟩ ∧
    computePeriodEnd ⟨2024, 4, 11⟩ (.months 1) .excludeStartDay .rolloverToNextWorkday
      may2024StateCouncilSchedule.classify = .determined ⟨2024, 5, 11⟩ ∧
    computePeriodEnd ⟨2024, 5, 1⟩ (.months 1) .excludeStartDay .rolloverToNextWorkday
      may2024StateCouncilSchedule.classify = .unknown .missingHolidayData ∧
    computePeriodEnd ⟨2024, 4, 11⟩ (.months 1) .excludeStartDay .rolloverToNextWorkday
      conflictSched.classify = .unknown .scheduleConflict ∧
    computePeriodEnd ⟨2024, 4, 30⟩ (.workingDays 3) .excludeStartDay .rolloverToNextWorkday
      may2024StateCouncilSchedule.classify = .determined ⟨2024, 5, 8⟩ := by
  decide

/-- Civil Code Art. 194 exact last-6-months boundaries & holiday-window protection:
1. For `2021-03-11 + 3y` (`2021-03-12..2024-03-11`), the exact final 6 months begin `2023-09-12`:
   an obstacle ending `2023-09-11` leaves a full 6 months remaining (NO suspension), whereas
   an obstacle ending `2023-09-12` triggers suspension to `2024-03-12`;
2. For `2021-08-31 + 3y` (`2021-09-01..2024-08-31`), the exact final 6 months begin `2024-03-01`:
   an obstacle ending `2024-02-29` triggers NO suspension, while `2024-03-01` extends to `2024-09-02`
   (rolled from Sunday `2024-09-01`);
3. Unverified statutory ground inside the final 6 months fails closed to `.unknown .unverifiedFact`;
4. Holiday rollover (`2021-05-01 + 3y` → unadjusted `2024-05-01`, rolled to `2024-05-06`) does NOT
   shrink the suspension window: an obstacle `[2023-11-02, 2023-11-05]` still triggers suspension;
5. Under SPC Interp Art. 35(2), an obstacle inside the last 6 months of the 20-year long-stop
   ceiling (`2025-06-02`) but BEFORE the 3-year period's last 6 months (`2025-07-02..2026-01-01`)
   does NOT trigger suspension (and does not fail on `.unverified`). -/
theorem civil_art194_suspension_exact_boundaries :
    let sched := weekdayFixture2000To2045.classify
    let mayExtSched : RangeSchedule := {
      rangeStart := ⟨2020, 1, 1⟩, rangeEnd := ⟨2045, 12, 31⟩,
      statutoryHolidays := [⟨2024, 5, 1⟩, ⟨2024, 5, 2⟩, ⟨2024, 5, 3⟩, ⟨2024, 5, 4⟩, ⟨2024, 5, 5⟩],
      workingWeekends := [⟨2024, 5, 11⟩]
    }
    (match evaluateCivilOrdinaryLimitation ⟨2021, 3, 11⟩ ⟨2021, 3, 11⟩
        [.suspension ⟨2023, 8, 1⟩ ⟨2023, 9, 11⟩ .confirmed] sched with
      | .determined st => st.effectiveExpiry == ⟨2024, 3, 11⟩ && st.suspensionAppliedCount == 0
      | .unknown _ => false) = true ∧
    (match evaluateCivilOrdinaryLimitation ⟨2021, 3, 11⟩ ⟨2021, 3, 11⟩
        [.suspension ⟨2023, 9, 1⟩ ⟨2023, 9, 12⟩ .confirmed] sched with
      | .determined st => st.effectiveExpiry == ⟨2024, 3, 12⟩ && st.suspensionAppliedCount == 1
      | .unknown _ => false) = true ∧
    (match evaluateLimitation .ordinaryLimitation ⟨2021, 8, 31⟩ (.years 3) none
        [.suspension ⟨2024, 2, 1⟩ ⟨2024, 2, 29⟩ .confirmed] .noRollover sched 6 with
      | .determined st => st.effectiveExpiry == ⟨2024, 8, 31⟩ && st.suspensionAppliedCount == 0
      | .unknown _ => false) = true ∧
    (match evaluateLimitation .ordinaryLimitation ⟨2021, 8, 31⟩ (.years 3) none
        [.suspension ⟨2024, 2, 1⟩ ⟨2024, 3, 1⟩ .confirmed] .rolloverToNextWorkday sched 6 with
      | .determined st => st.effectiveExpiry == ⟨2024, 9, 2⟩ && st.suspensionAppliedCount == 1
      | .unknown _ => false) = true ∧
    evaluateCivilOrdinaryLimitation ⟨2021, 3, 11⟩ ⟨2021, 3, 11⟩
      [.suspension ⟨2023, 10, 1⟩ ⟨2023, 10, 15⟩ .unverified] sched = .unknown .unverifiedFact ∧
    (match evaluateCivilOrdinaryLimitation ⟨2021, 5, 1⟩ ⟨2021, 5, 1⟩
        [.suspension ⟨2023, 11, 2⟩ ⟨2023, 11, 5⟩ .confirmed] mayExtSched.classify with
      | .determined st => st.effectiveExpiry == ⟨2024, 5, 6⟩ && st.suspensionAppliedCount == 1
      | .unknown _ => false) = true ∧
    (match evaluateCivilOrdinaryLimitation ⟨2005, 6, 1⟩ ⟨2023, 1, 1⟩
        [.suspension ⟨2025, 1, 1⟩ ⟨2025, 3, 1⟩ .unverified] sched with
      | .determined st => st.effectiveExpiry == ⟨2025, 6, 2⟩ && st.suspensionAppliedCount == 0
      | .unknown _ => false) = true := by
  decide

/-- Civil Code Art. 188(2), Art. 194, Art. 195 & SPC General Provisions Interp Arts. 35(2), 38(1):
1. Consecutive interruptions (2022-03-10 demand + 2024-06-03 litigation ending 2024-10-08)
   restart the 3-year period twice to `2027-10-08`;
2. Ongoing obstacle (`2021-06-01..2024-10-01`) spanning a mid-obstacle interruption (`2022-01-01`)
   carries into the restarted period (`2022-01-01..2025-01-01`) and extends expiry to `2025-04-01`;
3. Overlapping proceedings (`2023-01-10..2024-06-01` and `2023-08-01..2025-01-02`) advance
   `currentStart` monotonically to `2025-01-02` without spurious chronology errors;
4. 20-year long-stop ceiling (`damageDay = 2005-06-01` → rolled to Monday `2025-06-02`) caps
   an interrupted claim, while `evaluateCivilLongStopPeriod` honors an explicit court extension;
5. When discovery (`knownDay = 2021-01-04`) occurs AFTER the 20-year ceiling from
   `damageDay = 2000-01-03` (`2020-01-03`), suing on `2021-06-01` evaluates to `.determined .expired`. -/
theorem civil_art195_interruptions_overlaps_and_twenty_year_cap :
    let sched := weekdayFixture2000To2045.classify
    (match evaluateCivilOrdinaryLimitation ⟨2021, 3, 11⟩ ⟨2021, 3, 11⟩
        [ .interruption ⟨2022, 3, 10⟩ ⟨2022, 3, 10⟩ .confirmed,
          .interruption ⟨2024, 6, 3⟩ ⟨2024, 10, 8⟩ .confirmed ] sched with
      | .determined st =>
        st.effectiveExpiry == ⟨2027, 10, 8⟩ && st.interruptionAppliedCount == 2
      | .unknown _ => false) = true ∧
    (match evaluateCivilOrdinaryLimitation ⟨2021, 3, 11⟩ ⟨2021, 3, 11⟩
        [ .suspension ⟨2021, 6, 1⟩ ⟨2024, 10, 1⟩ .confirmed,
          .interruption ⟨2022, 1, 1⟩ ⟨2022, 1, 1⟩ .confirmed ] sched with
      | .determined st =>
        st.effectiveExpiry == ⟨2025, 4, 1⟩ && st.suspensionAppliedCount == 1 &&
        st.interruptionAppliedCount == 1
      | .unknown _ => false) = true ∧
    (match evaluateCivilOrdinaryLimitation ⟨2021, 3, 11⟩ ⟨2021, 3, 11⟩
        [ .interruption ⟨2023, 1, 10⟩ ⟨2024, 6, 1⟩ .confirmed,
          .interruption ⟨2023, 8, 1⟩ ⟨2025, 1, 2⟩ .confirmed ] sched with
      | .determined st =>
        st.currentStart == ⟨2025, 1, 2⟩ && st.effectiveExpiry == ⟨2028, 1, 3⟩ &&
        st.interruptionAppliedCount == 2
      | .unknown _ => false) = true ∧
    (match evaluateCivilOrdinaryLimitation ⟨2005, 6, 1⟩ ⟨2021, 3, 11⟩
        [ .interruption ⟨2024, 3, 1⟩ ⟨2024, 3, 1⟩ .confirmed ] sched with
      | .determined st =>
        st.rawExpiry == ⟨2027, 3, 1⟩ &&
        st.longStopExpiry == some ⟨2025, 6, 2⟩ &&
        st.effectiveExpiry == ⟨2025, 6, 2⟩
      | .unknown _ => false) = true ∧
    (match evaluateCivilLongStopPeriod ⟨2005, 6, 1⟩ [] sched (some ⟨2028, 6, 1⟩) with
      | .determined st => st.effectiveExpiry == ⟨2028, 6, 1⟩
      | .unknown _ => false) = true ∧
    (match evaluateCivilOrdinaryLimitation ⟨2000, 1, 3⟩ ⟨2021, 1, 4⟩ [] sched with
      | .determined st =>
        checkLimitationStatus st ⟨2021, 6, 1⟩ none == .determined .expired
      | .unknown _ => false) = true := by
  decide

end ReplayFixtures

end CnLaw.Semantics.CivilCommercial.GeneralProvisions.StatutoryTimePeriod
