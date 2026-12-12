import CnLaw.Kernel.DatedReference

/-!
# CnLaw.Kernel.TimePeriod — Generic Legal Calendar, Statutory Period & Limitation Kernel

Pure, law-agnostic kernel primitives (importing only `CnLaw.Kernel.DatedReference`) for:
1. **Proleptic Gregorian calendar (`Ymd`)** with verified O(1) bijections and strict order
   preservation to both `DatedReference.Day` (`YYYYMMDD`) and Gregorian ordinal days
   (`0001-01-01 ↦ 1`, matching `CivilTimeLimits` and standard ISO/Python ordinals), plus
   weekday calculation and exact day/month/year arithmetic;
2. **Statutory period computation** supporting start-day exclusion vs. inclusion (without
   double-penalizing end-of-month clamping), corresponding month/year-day calculation with
   end-of-month clamping, fail-closed statutory holiday rollover with proved first-workday
   minimality, schedule conflict detection, working-day counting, hour-based periods, and
   last-day cutoff clock checks (24:00 or business closing time);
3. **Limitation & exclusion period state machine** distinguishing ordinary limitation periods
   (subject to suspension and interruption, not court extension), long-stop ceilings (immune
   to suspension and interruption, extendable only by explicit competent-authority grant), and
   exclusion periods (immune to suspension, interruption, and court extension), with exact
   unadjusted last-N-month suspension window calculation, deferred active-obstacle handling
   across overlapping intervals, overlapping-procedure interruption handling, last-day clock
   checks on interruptions, and fail-closed epistemic handling.
-/

namespace CnLaw.TimePeriod

open CnLaw.DatedReference

/-! ## 1. Epistemic & Result Types -/

/-- Three-valued epistemic status for factual predicates relevant to time-period rules.
Unverified facts never collapse to `false`. -/
inductive Epistemic where
  | confirmed
  | refuted
  | unverified
  deriving DecidableEq, Repr, Inhabited

/-- Structured reasons why a calendar, period, or limitation evaluation fails closed. -/
inductive TimeUnknownReason where
  | invalidDate
  | nonPositivePeriod
  | chronologyViolation
  | missingHolidayData
  | scheduleConflict
  | fuelExhausted
  | missingLastDayClock
  | invalidClockTime
  | unverifiedFact
  deriving DecidableEq, Repr, Inhabited

/-- Generic fail-closed evaluation outcome for time-period computations. -/
inductive TimeOutcome (α : Type) where
  | determined (value : α)
  | unknown (reason : TimeUnknownReason)
  deriving DecidableEq, Repr

namespace TimeOutcome

def map {α β : Type} (f : α → β) : TimeOutcome α → TimeOutcome β
  | .determined a => .determined (f a)
  | .unknown r => .unknown r

def bind {α β : Type} (x : TimeOutcome α) (f : α → TimeOutcome β) : TimeOutcome β :=
  match x with
  | .determined a => f a
  | .unknown r => .unknown r

def isDetermined {α : Type} : TimeOutcome α → Bool
  | .determined _ => true
  | .unknown _ => false

def isUnknown {α : Type} : TimeOutcome α → Bool
  | .determined _ => false
  | .unknown _ => true

end TimeOutcome

/-! ## 2. Proleptic Gregorian Calendar (`Ymd`) -/

/-- Proleptic Gregorian calendar date (`year ≥ 1`, `month ∈ 1..12`, `day ∈ 1..daysInMonth`). -/
structure Ymd where
  year : Nat
  month : Nat
  day : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Gregorian leap-year rule: divisible by 4, excluding centuries unless divisible by 400. -/
def isLeapYear (y : Nat) : Bool :=
  (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

/-- Number of calendar days in Gregorian year `y`. -/
def daysInYear (y : Nat) : Nat :=
  if isLeapYear y then 366 else 365

/-- Number of calendar days in `(y, m)` (`0` for out-of-range months). -/
def daysInMonth (y m : Nat) : Nat :=
  match m with
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | 4 | 6 | 9 | 11 => 30
  | 2 => if isLeapYear y then 29 else 28
  | _ => 0

/-- Cumulative days elapsed in Gregorian year `y` strictly before month `m` (`m ∈ 1..12`). -/
def daysBeforeMonth (y m : Nat) : Nat :=
  let leap := if isLeapYear y then 1 else 0
  match m with
  | 1 => 0
  | 2 => 31
  | 3 => 59 + leap
  | 4 => 90 + leap
  | 5 => 120 + leap
  | 6 => 151 + leap
  | 7 => 181 + leap
  | 8 => 212 + leap
  | 9 => 243 + leap
  | 10 => 273 + leap
  | 11 => 304 + leap
  | 12 => 334 + leap
  | _ => 0

/-- Total days in proleptic Gregorian years `1 .. y - 1`. -/
def daysBeforeYear (y : Nat) : Nat :=
  let y' := y - 1
  y' * 365 + y' / 4 - y' / 100 + y' / 400

/-- Decidable validity check for a proleptic Gregorian date `Ymd`. -/
def Ymd.valid (d : Ymd) : Bool :=
  decide (1 ≤ d.year ∧ 1 ≤ d.month ∧ d.month ≤ 12 ∧ 1 ≤ d.day ∧ d.day ≤ daysInMonth d.year d.month)

/-- Lexicographical strict order on `Ymd`. -/
def Ymd.lt (a b : Ymd) : Bool :=
  decide (a.year < b.year ∨
    (a.year = b.year ∧ a.month < b.month) ∨
    (a.year = b.year ∧ a.month = b.month ∧ a.day < b.day))

/-- Lexicographical weak order on `Ymd`. -/
def Ymd.le (a b : Ymd) : Bool :=
  a == b || a.lt b

/-- Convert `Ymd` to a `YYYYMMDD` `DatedReference.Day` key. -/
def Ymd.toDay (d : Ymd) : Day :=
  d.year * 10000 + d.month * 100 + d.day

/-- Parse and validate a `YYYYMMDD` `DatedReference.Day` key into `Ymd`. -/
def Ymd.ofDay? (k : Day) : Option Ymd :=
  let d : Ymd := { year := k / 10000, month := (k / 100) % 100, day := k % 100 }
  if d.valid then some d else none

/-- Proleptic Gregorian ordinal day (`0001-01-01 ↦ 1`). -/
def Ymd.toOrdinal (d : Ymd) : Nat :=
  daysBeforeYear d.year + daysBeforeMonth d.year d.month + d.day

private def monthAndDayFromDoy0 (y doy0 : Nat) : Nat × Nat :=
  let leap := if isLeapYear y then 1 else 0
  if doy0 < 31 then (1, doy0 + 1)
  else if doy0 < 59 + leap then (2, doy0 - 31 + 1)
  else if doy0 < 90 + leap then (3, doy0 - (59 + leap) + 1)
  else if doy0 < 120 + leap then (4, doy0 - (90 + leap) + 1)
  else if doy0 < 151 + leap then (5, doy0 - (120 + leap) + 1)
  else if doy0 < 181 + leap then (6, doy0 - (151 + leap) + 1)
  else if doy0 < 212 + leap then (7, doy0 - (181 + leap) + 1)
  else if doy0 < 243 + leap then (8, doy0 - (212 + leap) + 1)
  else if doy0 < 273 + leap then (9, doy0 - (243 + leap) + 1)
  else if doy0 < 304 + leap then (10, doy0 - (273 + leap) + 1)
  else if doy0 < 334 + leap then (11, doy0 - (304 + leap) + 1)
  else (12, doy0 - (334 + leap) + 1)

/-- O(1) inverse of `Ymd.toOrdinal`: converts any positive Gregorian ordinal `n ≥ 1`
to its unique valid `Ymd` (`0 ↦ none`). -/
def Ymd.ofOrdinal? (n : Nat) : Option Ymd :=
  if n == 0 then none
  else
    let z := n - 1
    let q400 := z / 146097
    let r400 := z % 146097
    let q100 := Nat.min (r400 / 36524) 3
    let r100 := r400 - q100 * 36524
    let q4 := r100 / 1461
    let r4 := r100 - q4 * 1461
    let q1 := Nat.min (r4 / 365) 3
    let doy0 := r4 - q1 * 365
    let year := q400 * 400 + q100 * 100 + q4 * 4 + q1 + 1
    let (month, day) := monthAndDayFromDoy0 year doy0
    some { year, month, day }

/-- Day of the week in the proleptic Gregorian calendar (`0001-01-01` = Monday). -/
inductive DayOfWeek where
  | monday | tuesday | wednesday | thursday | friday | saturday | sunday
  deriving DecidableEq, Repr, Inhabited

def DayOfWeek.isWeekend : DayOfWeek → Bool
  | .saturday | .sunday => true
  | _ => false

/-- Weekday of a valid proleptic Gregorian date (`none` for invalid dates). -/
def Ymd.dayOfWeek? (d : Ymd) : Option DayOfWeek :=
  if !d.valid then none
  else
    match (d.toOrdinal - 1) % 7 with
    | 0 => some .monday
    | 1 => some .tuesday
    | 2 => some .wednesday
    | 3 => some .thursday
    | 4 => some .friday
    | 5 => some .saturday
    | _ => some .sunday

/-- Add `k` calendar days to a valid date (`none` for invalid input). -/
def Ymd.addDays? (d : Ymd) (k : Nat) : Option Ymd :=
  if d.valid then Ymd.ofOrdinal? (d.toOrdinal + k) else none

/-- Subtract `k` calendar days from a valid date (`none` if invalid or before `0001-01-01`). -/
def Ymd.subDays? (d : Ymd) (k : Nat) : Option Ymd :=
  if d.valid && decide (k < d.toOrdinal) then Ymd.ofOrdinal? (d.toOrdinal - k) else none

/-- Next calendar day of a valid date. -/
def Ymd.nextDay? (d : Ymd) : Option Ymd :=
  d.addDays? 1

/-- Previous calendar day of a valid date (`none` for `0001-01-01` or invalid input). -/
def Ymd.prevDay? (d : Ymd) : Option Ymd :=
  d.subDays? 1

/-- Add `n` calendar months to a valid date (default start-day-excluded corresponding-day rule),
clamping `day` to the target month's last day when no corresponding day exists. -/
def Ymd.addMonthsClamped? (d : Ymd) (n : Nat) : Option Ymd :=
  if !d.valid then none
  else
    let total := (d.year - 1) * 12 + (d.month - 1) + n
    let year := total / 12 + 1
    let month := total % 12 + 1
    let day := Nat.min d.day (daysInMonth year month)
    some { year, month, day }

/-- Add `n ≥ 1` calendar months to a valid date under `StartRule.includeStartDay`,
avoiding double-clamping on month ends:
- if `d.day = 1` (e.g. Mar 1 + 1m inclusive → Mar 31; Jan 1 + 12m inclusive → Dec 31),
  returns the last day of the `(n - 1)`-th month forward;
- if `d.day > 1` (e.g. Mar 31 + 1m inclusive → Apr 30; Jan 31 + 1m inclusive → Feb 28/29),
  clamps `d.day - 1` to the target month's last day (`none` when `n = 0` or `d` invalid). -/
def Ymd.addMonthsInclusive? (d : Ymd) (n : Nat) : Option Ymd :=
  if !d.valid || n == 0 then none
  else if d.day == 1 then
    let total := (d.year - 1) * 12 + (d.month - 1) + (n - 1)
    let year := total / 12 + 1
    let month := total % 12 + 1
    some { year, month, day := daysInMonth year month }
  else
    let total := (d.year - 1) * 12 + (d.month - 1) + n
    let year := total / 12 + 1
    let month := total % 12 + 1
    let day := Nat.min (d.day - 1) (daysInMonth year month)
    some { year, month, day }

/-- Subtract `n` calendar months from a valid date, clamping `day` to the target month's
last day (`none` if invalid or target precedes `0001-01`). -/
def Ymd.subMonthsClamped? (d : Ymd) (n : Nat) : Option Ymd :=
  if !d.valid then none
  else
    let cur := (d.year - 1) * 12 + (d.month - 1)
    if cur < n then none
    else
      let total := cur - n
      let year := total / 12 + 1
      let month := total % 12 + 1
      let day := Nat.min d.day (daysInMonth year month)
      some { year, month, day }

/-- Add `n` calendar years to a valid date, clamping Feb 29 to Feb 28 in non-leap years. -/
def Ymd.addYearsClamped? (d : Ymd) (n : Nat) : Option Ymd :=
  if !d.valid then none
  else
    let year := d.year + n
    let day := Nat.min d.day (daysInMonth year d.month)
    some { year, month := d.month, day }

/-- Add `n ≥ 1` calendar years under `StartRule.includeStartDay` (equivalent to `n * 12` months). -/
def Ymd.addYearsInclusive? (d : Ymd) (n : Nat) : Option Ymd :=
  d.addMonthsInclusive? (n * 12)

/-- Earlier of two `Ymd` dates under lexicographical order. -/
def minYmd (a b : Ymd) : Ymd :=
  if a.le b then a else b

/-- Later of two `Ymd` dates under lexicographical order. -/
def maxYmd (a b : Ymd) : Ymd :=
  if a.le b then b else a

/-! ### Calendar Correctness & Bijection Theorems -/

private theorem daysInMonth_le_31 (y m : Nat) : daysInMonth y m ≤ 31 := by
  unfold daysInMonth
  split <;> try omega
  split <;> omega

private theorem daysInMonth_pos (y m : Nat) (hm1 : 1 ≤ m) (hm12 : m ≤ 12) :
    1 ≤ daysInMonth y m := by
  have : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
         m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [daysInMonth]
  all_goals try omega
  split <;> omega

theorem ofDay?_toDay_eq_some {d : Ymd} (hv : d.valid = true) :
    Ymd.ofDay? d.toDay = some d := by
  simp only [Ymd.valid, decide_eq_true_eq] at hv
  have h31 : d.day ≤ 31 := Nat.le_trans hv.2.2.2.2 (daysInMonth_le_31 d.year d.month)
  have hy : (d.year * 10000 + d.month * 100 + d.day) / 10000 = d.year := by omega
  have hm : ((d.year * 10000 + d.month * 100 + d.day) / 100) % 100 = d.month := by omega
  have hd : (d.year * 10000 + d.month * 100 + d.day) % 100 = d.day := by omega
  unfold Ymd.ofDay? Ymd.toDay
  dsimp only
  rw [hy, hm, hd]
  have hval : ({ year := d.year, month := d.month, day := d.day } : Ymd).valid = true := by
    simp only [Ymd.valid, decide_eq_true_eq]; exact hv
  simp [hval]

theorem toDay_ofDay?_eq {k : Day} {d : Ymd} (h : Ymd.ofDay? k = some d) :
    d.toDay = k ∧ d.valid = true := by
  unfold Ymd.ofDay? at h
  dsimp only at h
  split at h
  · rename_i hv
    cases h
    refine ⟨?_, hv⟩
    have hsplit : ∀ m : Nat, (m / 10000) * 10000 + ((m / 100) % 100) * 100 + (m % 100) = m :=
      fun m => by omega
    exact hsplit k
  · cases h

theorem toDay_lt_iff {a b : Ymd} (ha : a.valid = true) (hb : b.valid = true) :
    a.toDay < b.toDay ↔ a.lt b = true := by
  simp only [Ymd.valid, decide_eq_true_eq] at ha hb
  have ha31 : a.day ≤ 31 := Nat.le_trans ha.2.2.2.2 (daysInMonth_le_31 a.year a.month)
  have hb31 : b.day ≤ 31 := Nat.le_trans hb.2.2.2.2 (daysInMonth_le_31 b.year b.month)
  change (a.year * 10000 + a.month * 100 + a.day < b.year * 10000 + b.month * 100 + b.day) ↔
    a.lt b = true
  unfold Ymd.lt
  simp only [decide_eq_true_eq]
  omega

theorem daysBeforeYear_succ (y : Nat) (hy : 1 ≤ y) :
    daysBeforeYear (y + 1) = daysBeforeYear y + daysInYear y := by
  unfold daysBeforeYear daysInYear isLeapYear
  by_cases h400 : y % 400 = 0
  · have h100 : y % 100 = 0 := by omega
    have h4 : y % 4 = 0 := by omega
    simp [h400, h100, h4]
    omega
  · by_cases h100 : y % 100 = 0
    · have h4 : y % 4 = 0 := by omega
      simp [h400, h100, h4]
      omega
    · by_cases h4 : y % 4 = 0
      · simp [h400, h100, h4]
        omega
      · simp [h400, h100, h4]
        omega

private theorem daysBeforeYear_le_of_lt :
    ∀ (k y : Nat), 1 ≤ y → daysBeforeYear y + daysInYear y ≤ daysBeforeYear (y + 1 + k)
  | 0, y, hy => by
    rw [Nat.add_zero, daysBeforeYear_succ y hy]
    exact Nat.le_refl _
  | k + 1, y, hy => by
    have h1 := daysBeforeYear_le_of_lt k y hy
    have h2 : daysBeforeYear (y + 1 + k + 1) =
        daysBeforeYear (y + 1 + k) + daysInYear (y + 1 + k) :=
      daysBeforeYear_succ (y + 1 + k) (by omega)
    have h3 : y + 1 + (k + 1) = y + 1 + k + 1 := by omega
    rw [h3, h2]
    omega

private theorem daysBeforeMonth_bound (y m : Nat) (hm1 : 1 ≤ m) (hm12 : m ≤ 12) :
    daysBeforeMonth y m + daysInMonth y m ≤ daysInYear y := by
  have : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
         m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals unfold daysBeforeMonth daysInMonth daysInYear
  all_goals cases isLeapYear y <;> simp <;> omega

private theorem daysBeforeMonth_lt_step (y m₁ m₂ : Nat)
    (h1 : 1 ≤ m₁) (hlt : m₁ < m₂) (h12 : m₂ ≤ 12) :
    daysBeforeMonth y m₁ + daysInMonth y m₁ ≤ daysBeforeMonth y m₂ := by
  have hm1 : m₁ = 1 ∨ m₁ = 2 ∨ m₁ = 3 ∨ m₁ = 4 ∨ m₁ = 5 ∨ m₁ = 6 ∨
             m₁ = 7 ∨ m₁ = 8 ∨ m₁ = 9 ∨ m₁ = 10 ∨ m₁ = 11 := by omega
  have hm2 : m₂ = 2 ∨ m₂ = 3 ∨ m₂ = 4 ∨ m₂ = 5 ∨ m₂ = 6 ∨
             m₂ = 7 ∨ m₂ = 8 ∨ m₂ = 9 ∨ m₂ = 10 ∨ m₂ = 11 ∨ m₂ = 12 := by omega
  rcases hm1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hm2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  try (exfalso; omega)
  all_goals unfold daysBeforeMonth daysInMonth
  all_goals cases isLeapYear y <;> simp <;> omega

theorem toOrdinal_pos {d : Ymd} (hv : d.valid = true) : 1 ≤ d.toOrdinal := by
  simp only [Ymd.valid, decide_eq_true_eq] at hv
  unfold Ymd.toOrdinal
  omega

theorem toOrdinal_lt_iff {a b : Ymd} (ha : a.valid = true) (hb : b.valid = true) :
    a.toOrdinal < b.toOrdinal ↔ a.lt b = true := by
  have hdir : ∀ {x y : Ymd}, x.valid = true → y.valid = true → x.lt y = true →
      x.toOrdinal < y.toOrdinal := by
    intro x y hx hy hlt
    simp only [Ymd.valid, decide_eq_true_eq] at hx hy
    simp only [Ymd.lt, decide_eq_true_eq] at hlt
    unfold Ymd.toOrdinal
    rcases hlt with hylt | ⟨hyeq, hmlt⟩ | ⟨hyeq, hmeq, hdlt⟩
    · have hk : y.year = x.year + 1 + (y.year - x.year - 1) := by omega
      have hby := daysBeforeYear_le_of_lt (y.year - x.year - 1) x.year hx.1
      rw [← hk] at hby
      have hbm := daysBeforeMonth_bound x.year x.month hx.2.1 hx.2.2.1
      omega
    · rw [hyeq] at hx ⊢
      have hbm := daysBeforeMonth_lt_step y.year x.month y.month hx.2.1 hmlt hy.2.2.1
      omega
    · rw [hyeq, hmeq]
      omega
  constructor
  · intro hord
    by_cases hlt : a.lt b = true
    · exact hlt
    · exfalso
      by_cases heq : a = b
      · subst heq; exact Nat.lt_irrefl _ hord
      · have hrev : b.lt a = true := by
          cases a with | mk y1 m1 d1 =>
          cases b with | mk y2 m2 d2 =>
          simp only [Ymd.lt, decide_eq_true_eq, Ymd.mk.injEq] at hlt heq ⊢
          omega
        have hord2 := hdir hb ha hrev
        omega
  · exact hdir ha hb

theorem toOrdinal_lt_iff_toDay_lt {a b : Ymd} (ha : a.valid = true) (hb : b.valid = true) :
    a.toOrdinal < b.toOrdinal ↔ a.toDay < b.toDay := by
  rw [toOrdinal_lt_iff ha hb, toDay_lt_iff ha hb]

theorem toOrdinal_inj {a b : Ymd} (ha : a.valid = true) (hb : b.valid = true)
    (heq : a.toOrdinal = b.toOrdinal) : a = b := by
  by_cases h : a = b
  · exact h
  · exfalso
    have hcases : a.lt b = true ∨ b.lt a = true := by
      cases a with | mk y1 m1 d1 =>
      cases b with | mk y2 m2 d2 =>
      simp only [Ymd.lt, decide_eq_true_eq, Ymd.mk.injEq] at h ⊢
      omega
    rcases hcases with h1 | h2
    · have := (toOrdinal_lt_iff ha hb).mpr h1; omega
    · have := (toOrdinal_lt_iff hb ha).mpr h2; omega

private theorem monthAndDayFromDoy0_spec (y doy0 : Nat) (h : doy0 < daysInYear y) :
    let (m, d) := monthAndDayFromDoy0 y doy0
    1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ daysInMonth y m ∧
    daysBeforeMonth y m + d = doy0 + 1 := by
  unfold daysInYear at h
  unfold monthAndDayFromDoy0
  cases hleap : isLeapYear y <;> simp only [hleap, ↓reduceIte, Bool.false_eq_true] at h ⊢
  · by_cases c1 : doy0 < 31
    · simp [c1, daysInMonth, daysBeforeMonth]; omega
    · by_cases c2 : doy0 < 59
      · simp [c1, c2, daysInMonth, daysBeforeMonth, hleap]; omega
      · by_cases c3 : doy0 < 90
        · simp [c1, c2, c3, daysInMonth, daysBeforeMonth, hleap]; omega
        · by_cases c4 : doy0 < 120
          · simp [c1, c2, c3, c4, daysInMonth, daysBeforeMonth, hleap]; omega
          · by_cases c5 : doy0 < 151
            · simp [c1, c2, c3, c4, c5, daysInMonth, daysBeforeMonth, hleap]; omega
            · by_cases c6 : doy0 < 181
              · simp [c1, c2, c3, c4, c5, c6, daysInMonth, daysBeforeMonth, hleap]; omega
              · by_cases c7 : doy0 < 212
                · simp [c1, c2, c3, c4, c5, c6, c7, daysInMonth, daysBeforeMonth, hleap]; omega
                · by_cases c8 : doy0 < 243
                  · simp [c1, c2, c3, c4, c5, c6, c7, c8, daysInMonth, daysBeforeMonth, hleap]; omega
                  · by_cases c9 : doy0 < 273
                    · simp [c1, c2, c3, c4, c5, c6, c7, c8, c9, daysInMonth, daysBeforeMonth, hleap]; omega
                    · by_cases c10 : doy0 < 304
                      · simp [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, daysInMonth, daysBeforeMonth, hleap]; omega
                      · by_cases c11 : doy0 < 334
                        · simp [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, daysInMonth, daysBeforeMonth, hleap]; omega
                        · simp [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, daysInMonth, daysBeforeMonth, hleap]; omega
  · by_cases c1 : doy0 < 31
    · simp [c1, daysInMonth, daysBeforeMonth]; omega
    · by_cases c2 : doy0 < 60
      · simp [c1, c2, daysInMonth, daysBeforeMonth, hleap]; omega
      · by_cases c3 : doy0 < 91
        · simp [c1, c2, c3, daysInMonth, daysBeforeMonth, hleap]; omega
        · by_cases c4 : doy0 < 121
          · simp [c1, c2, c3, c4, daysInMonth, daysBeforeMonth, hleap]; omega
          · by_cases c5 : doy0 < 152
            · simp [c1, c2, c3, c4, c5, daysInMonth, daysBeforeMonth, hleap]; omega
            · by_cases c6 : doy0 < 182
              · simp [c1, c2, c3, c4, c5, c6, daysInMonth, daysBeforeMonth, hleap]; omega
              · by_cases c7 : doy0 < 213
                · simp [c1, c2, c3, c4, c5, c6, c7, daysInMonth, daysBeforeMonth, hleap]; omega
                · by_cases c8 : doy0 < 244
                  · simp [c1, c2, c3, c4, c5, c6, c7, c8, daysInMonth, daysBeforeMonth, hleap]; omega
                  · by_cases c9 : doy0 < 274
                    · simp [c1, c2, c3, c4, c5, c6, c7, c8, c9, daysInMonth, daysBeforeMonth, hleap]; omega
                    · by_cases c10 : doy0 < 305
                      · simp [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, daysInMonth, daysBeforeMonth, hleap]; omega
                      · by_cases c11 : doy0 < 335
                        · simp [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, daysInMonth, daysBeforeMonth, hleap]; omega
                        · simp [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, daysInMonth, daysBeforeMonth, hleap]; omega

private theorem min_div3_spec (r d : Nat) (hd : 0 < d) (hr : r ≤ 4 * d) :
    let q := Nat.min (r / d) 3
    q ≤ 3 ∧ q * d ≤ r ∧
    ((r < 4 * d ∧ r - q * d < d) ∨ (r = 4 * d ∧ q = 3 ∧ r - q * d = d)) := by
  dsimp only
  have hdiv : (r / d) * d + r % d = r := by
    have := Nat.div_add_mod r d; rw [Nat.mul_comm] at this; exact this
  have hmod : r % d < d := Nat.mod_lt r hd
  by_cases hlt : r < 4 * d
  · have hqle : r / d ≤ 3 := by
      have : r / d < 4 := (Nat.div_lt_iff_lt_mul hd).mpr hlt
      omega
    have hmin : Nat.min (r / d) 3 = r / d := Nat.min_eq_left hqle
    rw [hmin]
    refine ⟨hqle, by omega, Or.inl ⟨hlt, by omega⟩⟩
  · have heq : r = 4 * d := by omega
    have h4 : r / d = 4 := by
      rw [heq]
      exact Nat.mul_div_left 4 hd
    have hmin : Nat.min (r / d) 3 = 3 := by rw [h4]; rfl
    rw [hmin]
    refine ⟨Nat.le_refl 3, by omega, Or.inr ⟨heq, rfl, by omega⟩⟩

private theorem daysBeforeYear_from_parts (q400 q100 q4 q1 : Nat)
    (h100 : q100 ≤ 3) (h4 : q4 ≤ 24) (h1 : q1 ≤ 3) :
    daysBeforeYear (q400 * 400 + q100 * 100 + q4 * 4 + q1 + 1) =
      q400 * 146097 + q100 * 36524 + q4 * 1461 + q1 * 365 := by
  unfold daysBeforeYear
  dsimp only
  omega

private theorem leap_of_parts (q400 q100 q4 : Nat)
    (h100 : q100 ≤ 3) (h4 : q4 ≤ 24) (hnot : q4 = 24 → q100 = 3) :
    isLeapYear (q400 * 400 + q100 * 100 + q4 * 4 + 3 + 1) = true := by
  unfold isLeapYear
  by_cases hq4 : q4 = 24
  · have hq100 : q100 = 3 := hnot hq4
    subst hq4; subst hq100
    have h400 : (q400 * 400 + 3 * 100 + 24 * 4 + 3 + 1) % 400 = 0 := by omega
    simp [h400]
  · have h4d : (q400 * 400 + q100 * 100 + q4 * 4 + 3 + 1) % 4 = 0 := by omega
    have h100d : (q400 * 400 + q100 * 100 + q4 * 4 + 3 + 1) % 100 ≠ 0 := by omega
    simp [h4d, h100d]

private theorem ordinal_decomp_bounds (z : Nat) :
    let q400 := z / 146097
    let r400 := z % 146097
    let q100 := Nat.min (r400 / 36524) 3
    let r100 := r400 - q100 * 36524
    let q4 := r100 / 1461
    let r4 := r100 - q4 * 1461
    let q1 := Nat.min (r4 / 365) 3
    let doy0 := r4 - q1 * 365
    let year := q400 * 400 + q100 * 100 + q4 * 4 + q1 + 1
    doy0 < daysInYear year ∧ daysBeforeYear year + doy0 = z := by
  dsimp only
  have hr400_lt : z % 146097 < 146097 := Nat.mod_lt z (by omega)
  have hz_eq : (z / 146097) * 146097 + z % 146097 = z := by
    have := Nat.div_add_mod z 146097; omega
  have ⟨hq100_le, h100_mul, h100_cases⟩ :=
    min_div3_spec (z % 146097) 36524 (by omega) (by omega)
  have hr100_le : z % 146097 - Nat.min (z % 146097 / 36524) 3 * 36524 ≤ 36524 := by
    rcases h100_cases with ⟨_, h⟩ | ⟨_, _, h⟩ <;> omega
  have hq4_le : (z % 146097 - Nat.min (z % 146097 / 36524) 3 * 36524) / 1461 ≤ 24 := by omega
  have hq4_eq :
      ((z % 146097 - Nat.min (z % 146097 / 36524) 3 * 36524) / 1461) * 1461 +
      ((z % 146097 - Nat.min (z % 146097 / 36524) 3 * 36524) % 1461) =
      z % 146097 - Nat.min (z % 146097 / 36524) 3 * 36524 := by
    have h := Nat.div_add_mod (z % 146097 - Nat.min (z % 146097 / 36524) 3 * 36524) 1461
    rw [Nat.mul_comm] at h
    exact h
  have hq4_mul :
      ((z % 146097 - Nat.min (z % 146097 / 36524) 3 * 36524) / 1461) * 1461 ≤
      z % 146097 - Nat.min (z % 146097 / 36524) 3 * 36524 := by
    have h := Nat.le_add_right
      (((z % 146097 - Nat.min (z % 146097 / 36524) 3 * 36524) / 1461) * 1461)
      ((z % 146097 - Nat.min (z % 146097 / 36524) 3 * 36524) % 1461)
    rw [hq4_eq] at h
    exact h
  have hr4_le :
      (z % 146097 - Nat.min (z % 146097 / 36524) 3 * 36524) -
      (z % 146097 - Nat.min (z % 146097 / 36524) 3 * 36524) / 1461 * 1461 ≤ 1460 := by
    have hmod := Nat.mod_lt (z % 146097 - Nat.min (z % 146097 / 36524) 3 * 36524) (by omega : 0 < 1461)
    have hsub : ∀ (a b c : Nat), a + b = c → c - a = b := fun a b c heq => by omega
    rw [hsub _ _ _ hq4_eq]
    omega
  have ⟨hq1_le, h1_mul, h1_cases⟩ :=
    min_div3_spec
      ((z % 146097 - Nat.min (z % 146097 / 36524) 3 * 36524) -
        (z % 146097 - Nat.min (z % 146097 / 36524) 3 * 36524) / 1461 * 1461)
      365 (by omega) hr4_le
  have hby := daysBeforeYear_from_parts
    (z / 146097)
    (Nat.min (z % 146097 / 36524) 3)
    ((z % 146097 - Nat.min (z % 146097 / 36524) 3 * 36524) / 1461)
    (Nat.min (((z % 146097 - Nat.min (z % 146097 / 36524) 3 * 36524) -
      (z % 146097 - Nat.min (z % 146097 / 36524) 3 * 36524) / 1461 * 1461) / 365) 3)
    hq100_le hq4_le hq1_le
  refine ⟨?_, ?_⟩
  · unfold daysInYear
    rcases h1_cases with ⟨_, hdoy_lt⟩ | ⟨hr4_eq, hq1_eq, hdoy_eq⟩
    · split <;> omega
    · have hnot :
          (z % 146097 - Nat.min (z % 146097 / 36524) 3 * 36524) / 1461 = 24 →
          Nat.min (z % 146097 / 36524) 3 = 3 := by
        intro h24
        rcases h100_cases with ⟨_, hlt⟩ | ⟨_, h3, _⟩
        · omega
        · exact h3
      have hleap := leap_of_parts
        (z / 146097)
        (Nat.min (z % 146097 / 36524) 3)
        ((z % 146097 - Nat.min (z % 146097 / 36524) 3 * 36524) / 1461)
        hq100_le hq4_le hnot
      rw [hq1_eq, hleap]
      simp only [↓reduceIte]
      omega
  · rw [hby]
    have htele : ∀ (a b c d e f : Nat),
        a + b = f → c ≤ b → d ≤ b - c → e ≤ (b - c) - d →
        (a + c + d + e) + ((b - c) - d - e) = f :=
      fun a b c d e f h1 h2 h3 h4 => by omega
    exact htele _ _ _ _ _ z hz_eq h100_mul hq4_mul h1_mul

theorem toOrdinal_ofOrdinal?_eq {n : Nat} {d : Ymd} (h : Ymd.ofOrdinal? n = some d) :
    d.toOrdinal = n ∧ d.valid = true := by
  unfold Ymd.ofOrdinal? at h
  by_cases hn : n = 0
  · simp [hn] at h
  · have hpos : 1 ≤ n := by omega
    simp only [beq_iff_eq, hn, ↓reduceIte] at h
    have ⟨hdoy_bound, hsum⟩ := ordinal_decomp_bounds (n - 1)
    let z := n - 1
    let q400 := z / 146097
    let r400 := z % 146097
    let q100 := Nat.min (r400 / 36524) 3
    let r100 := r400 - q100 * 36524
    let q4 := r100 / 1461
    let r4 := r100 - q4 * 1461
    let q1 := Nat.min (r4 / 365) 3
    let doy0 := r4 - q1 * 365
    let year := q400 * 400 + q100 * 100 + q4 * 4 + q1 + 1
    have hmd := monthAndDayFromDoy0_spec year doy0 hdoy_bound
    cases hpair : monthAndDayFromDoy0 year doy0 with
    | mk m day =>
      change (match monthAndDayFromDoy0 year doy0 with
        | (month, day) => some { year := year, month := month, day := day }) = some d at h
      rw [hpair] at h hmd
      dsimp only at h hmd
      cases h
      refine ⟨?_, ?_⟩
      · unfold Ymd.toOrdinal
        dsimp only
        have : daysBeforeYear year + doy0 = n - 1 := hsum
        omega
      · simp only [Ymd.valid, decide_eq_true_eq]
        have hypos : 1 ≤ year := by dsimp only [year]; omega
        exact ⟨hypos, hmd.1, hmd.2.1, hmd.2.2.1, hmd.2.2.2.1⟩

theorem ofOrdinal?_pos_exists {n : Nat} (hn : 1 ≤ n) :
    ∃ d : Ymd, Ymd.ofOrdinal? n = some d := by
  unfold Ymd.ofOrdinal?
  have hne : n ≠ 0 := by omega
  simp only [beq_iff_eq, hne, ↓reduceIte]
  exact ⟨_, rfl⟩

theorem ofOrdinal?_toOrdinal_eq_some {d : Ymd} (hv : d.valid = true) :
    Ymd.ofOrdinal? d.toOrdinal = some d := by
  obtain ⟨d', hd'⟩ := ofOrdinal?_pos_exists (toOrdinal_pos hv)
  obtain ⟨hord, hv'⟩ := toOrdinal_ofOrdinal?_eq hd'
  have heq : d' = d := toOrdinal_inj hv' hv hord
  rw [heq] at hd'
  exact hd'

theorem addDays?_spec {d d' : Ymd} {k : Nat} (h : d.addDays? k = some d') :
    d.valid = true ∧ d'.valid = true ∧ d'.toOrdinal = d.toOrdinal + k := by
  unfold Ymd.addDays? at h
  split at h
  · rename_i hv
    obtain ⟨hord, hv'⟩ := toOrdinal_ofOrdinal?_eq h
    exact ⟨hv, hv', hord⟩
  · cases h

theorem addMonthsClamped?_valid {d d' : Ymd} {n : Nat} (h : d.addMonthsClamped? n = some d') :
    d.valid = true ∧ d'.valid = true := by
  unfold Ymd.addMonthsClamped? at h
  split at h
  · cases h
  · rename_i hnv
    have hv : d.valid = true := by cases hdv : d.valid <;> simp_all
    cases h
    refine ⟨hv, ?_⟩
    simp only [Ymd.valid, decide_eq_true_eq] at hv ⊢
    let total := (d.year - 1) * 12 + (d.month - 1) + n
    have hm1 : 1 ≤ total % 12 + 1 := by omega
    have hm12 : total % 12 + 1 ≤ 12 := by omega
    have hdim := daysInMonth_pos (total / 12 + 1) (total % 12 + 1) hm1 hm12
    exact ⟨by omega, hm1, hm12, Nat.le_min.mpr ⟨hv.2.2.2.1, hdim⟩, Nat.min_le_right _ _⟩

theorem addMonthsClamped?_strict_gt {d d' : Ymd} {n : Nat} (hn : 1 ≤ n)
    (h : d.addMonthsClamped? n = some d') :
    d.toOrdinal < d'.toOrdinal := by
  have ⟨hdv, hdv'⟩ := addMonthsClamped?_valid h
  unfold Ymd.addMonthsClamped? at h
  have hnv : (!d.valid) = false := by simp [hdv]
  simp only [hnv, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
  subst h
  have hlt : d.lt {
      year := ((d.year - 1) * 12 + (d.month - 1) + n) / 12 + 1
      month := ((d.year - 1) * 12 + (d.month - 1) + n) % 12 + 1
      day := d.day.min (daysInMonth (((d.year - 1) * 12 + (d.month - 1) + n) / 12 + 1)
        (((d.year - 1) * 12 + (d.month - 1) + n) % 12 + 1)) } = true := by
    simp only [Ymd.valid, decide_eq_true_eq] at hdv
    simp only [Ymd.lt, decide_eq_true_eq]
    omega
  exact (toOrdinal_lt_iff hdv hdv').mpr hlt

theorem addMonthsInclusive?_valid {d d' : Ymd} {n : Nat} (h : d.addMonthsInclusive? n = some d') :
    d.valid = true ∧ d'.valid = true := by
  unfold Ymd.addMonthsInclusive? at h
  by_cases h1 : (!d.valid || n == 0) = true
  · rw [ite_eq_left h1] at h; cases h
  · rw [ite_eq_right h1] at h
    have hv : d.valid = true := by cases hdv : d.valid <;> simp_all
    refine ⟨hv, ?_⟩
    simp only [Ymd.valid, decide_eq_true_eq] at hv
    by_cases hd1 : (d.day == 1) = true
    · rw [ite_eq_left hd1] at h; dsimp only at h; cases h
      simp only [Ymd.valid, decide_eq_true_eq]
      let total := (d.year - 1) * 12 + (d.month - 1) + (n - 1)
      have hm1 : 1 ≤ total % 12 + 1 := by omega
      have hm12 : total % 12 + 1 ≤ 12 := by omega
      have hdim := daysInMonth_pos (total / 12 + 1) (total % 12 + 1) hm1 hm12
      exact ⟨by omega, hm1, hm12, hdim, Nat.le_refl _⟩
    · rw [ite_eq_right hd1] at h; dsimp only at h; cases h
      simp only [Ymd.valid, decide_eq_true_eq]
      have hdgt : 2 ≤ d.day := by
        have hne : d.day ≠ 1 := by intro heq; apply hd1; simp [heq]
        omega
      let total := (d.year - 1) * 12 + (d.month - 1) + n
      have hm1 : 1 ≤ total % 12 + 1 := by omega
      have hm12 : total % 12 + 1 ≤ 12 := by omega
      have hdim := daysInMonth_pos (total / 12 + 1) (total % 12 + 1) hm1 hm12
      exact ⟨by omega, hm1, hm12, Nat.le_min.mpr ⟨by omega, hdim⟩, Nat.min_le_right _ _⟩

theorem addYearsClamped?_eq_addMonthsClamped? (d : Ymd) (n : Nat) :
    d.addYearsClamped? n = d.addMonthsClamped? (n * 12) := by
  unfold Ymd.addYearsClamped? Ymd.addMonthsClamped?
  split
  · rfl
  · rename_i hnv
    have hv : d.valid = true := by cases hdv : d.valid <;> simp_all
    simp only [Ymd.valid, decide_eq_true_eq] at hv
    have hy : ((d.year - 1) * 12 + (d.month - 1) + n * 12) / 12 + 1 = d.year + n := by omega
    have hm : ((d.year - 1) * 12 + (d.month - 1) + n * 12) % 12 + 1 = d.month := by omega
    simp only [hy, hm]

theorem addYearsClamped?_valid {d d' : Ymd} {n : Nat} (h : d.addYearsClamped? n = some d') :
    d.valid = true ∧ d'.valid = true := by
  rw [addYearsClamped?_eq_addMonthsClamped?] at h
  exact addMonthsClamped?_valid h

theorem addYearsClamped?_strict_gt {d d' : Ymd} {n : Nat} (hn : 1 ≤ n)
    (h : d.addYearsClamped? n = some d') :
    d.toOrdinal < d'.toOrdinal := by
  rw [addYearsClamped?_eq_addMonthsClamped?] at h
  exact addMonthsClamped?_strict_gt (by omega) h

theorem subMonthsClamped?_valid {d d' : Ymd} {n : Nat} (h : d.subMonthsClamped? n = some d') :
    d.valid = true ∧ d'.valid = true := by
  unfold Ymd.subMonthsClamped? at h
  split at h
  · cases h
  · rename_i hnv
    have hv : d.valid = true := by cases hdv : d.valid <;> simp_all
    dsimp only at h
    split at h
    · cases h
    · cases h
      refine ⟨hv, ?_⟩
      simp only [Ymd.valid, decide_eq_true_eq] at hv ⊢
      let total := (d.year - 1) * 12 + (d.month - 1) - n
      have hm1 : 1 ≤ total % 12 + 1 := by omega
      have hm12 : total % 12 + 1 ≤ 12 := by omega
      have hdim := daysInMonth_pos (total / 12 + 1) (total % 12 + 1) hm1 hm12
      exact ⟨by omega, hm1, hm12, Nat.le_min.mpr ⟨hv.2.2.2.1, hdim⟩, Nat.min_le_right _ _⟩

/-! ## 3. Statutory Holiday Schedule & Period Computation -/

/-- Classification of a calendar day under an official holiday/workday schedule.
Unrecorded days MUST return `.unknown` and conflicting holiday/workday records MUST return
`.conflict` so rollover and working-day calculations fail closed with distinct reasons. -/
inductive DayClass where
  | workday
  | statutoryHoliday
  | unknown
  | conflict
  deriving DecidableEq, Repr, Inhabited

/-- Function mapping each calendar date to its recorded holiday/workday status. -/
abbrev DaySchedule := Ymd → DayClass

/-- Structured, fail-closed schedule covering a recorded closed interval `[rangeStart, rangeEnd]`.
- Days outside `[rangeStart, rangeEnd]` or invalid dates return `.unknown`;
- Dates listed in both `statutoryHolidays` and `workingWeekends` return `.conflict`. -/
structure RangeSchedule where
  rangeStart : Ymd
  rangeEnd : Ymd
  statutoryHolidays : List Ymd := []
  workingWeekends : List Ymd := []
  weekendsAreHolidays : Bool := true
  deriving DecidableEq, Repr

/-- Convert a `RangeSchedule` to a fail-closed `DaySchedule`. -/
def RangeSchedule.classify (s : RangeSchedule) (d : Ymd) : DayClass :=
  if !s.rangeStart.valid || !s.rangeEnd.valid || !d.valid then .unknown
  else if !(s.rangeStart.le d && d.le s.rangeEnd) then .unknown
  else
    let inHol := s.statutoryHolidays.contains d
    let inWork := s.workingWeekends.contains d
    if inHol && inWork then .conflict
    else if inWork then .workday
    else if inHol then .statutoryHoliday
    else if s.weekendsAreHolidays then
      match d.dayOfWeek? with
      | some dow => if dow.isWeekend then .statutoryHoliday else .workday
      | none => .unknown
    else .workday

/-- Whether the start day itself is counted in a statutory period.
- `excludeStartDay`: default under PRC Civil Code Art. 201(1) & Civil Procedure Law Art. 85(2);
- `includeStartDay`: when statute or valid agreement includes the start day (Art. 204). -/
inductive StartRule where
  | excludeStartDay
  | includeStartDay
  deriving DecidableEq, Repr, Inhabited

/-- Whether a period ending on a statutory holiday rolls over to the next workday. -/
inductive HolidayPolicy where
  | rolloverToNextWorkday
  | noRollover
  deriving DecidableEq, Repr, Inhabited

/-- Statutory period length specification (calendar days, working days, months, or years). -/
inductive PeriodSpec where
  | days (count : Nat)
  | workingDays (count : Nat)
  | months (count : Nat)
  | years (count : Nat)
  deriving DecidableEq, Repr

/-- Roll forward from `d` across consecutive `.statutoryHoliday` days until the first `.workday`.
Fails closed with distinct reasons on `.unknown` (`.missingHolidayData`), `.conflict`
(`.scheduleConflict`), or exhausted `fuel` (`.fuelExhausted`). -/
def adjustForHoliday (sched : DaySchedule) (d : Ymd) (fuel : Nat := 60) : TimeOutcome Ymd :=
  if !d.valid then .unknown .invalidDate
  else go fuel d
where
  go : Nat → Ymd → TimeOutcome Ymd
    | 0, cur =>
      match sched cur with
      | .workday => .determined cur
      | .statutoryHoliday => .unknown .fuelExhausted
      | .unknown => .unknown .missingHolidayData
      | .conflict => .unknown .scheduleConflict
    | k + 1, cur =>
      match sched cur with
      | .workday => .determined cur
      | .unknown => .unknown .missingHolidayData
      | .conflict => .unknown .scheduleConflict
      | .statutoryHoliday =>
        match cur.nextDay? with
        | some nxt => go k nxt
        | none => .unknown .invalidDate

/-- Step forward counting `remaining` `.workday` dates from `cur` (inclusive).
Fails closed with distinct reasons on `.unknown`, `.conflict`, or exhausted `fuel`. -/
private def advanceWorkingDays (sched : DaySchedule) :
    Nat → Nat → Ymd → TimeOutcome Ymd
  | 0, _, _ => .unknown .fuelExhausted
  | _ + 1, 0, _ => .unknown .nonPositivePeriod
  | fuel + 1, rem + 1, cur =>
    match sched cur with
    | .unknown => .unknown .missingHolidayData
    | .conflict => .unknown .scheduleConflict
    | .statutoryHoliday =>
      match cur.nextDay? with
      | some nxt => advanceWorkingDays sched fuel (rem + 1) nxt
      | none => .unknown .invalidDate
    | .workday =>
      match rem with
      | 0 => .determined cur
      | r + 1 =>
        match cur.nextDay? with
        | some nxt => advanceWorkingDays sched fuel (r + 1) nxt
        | none => .unknown .invalidDate

/-- Compute the raw (pre-holiday-rollover) last day of a calendar period. -/
def computeRawPeriodEnd (start : Ymd) (spec : PeriodSpec) (startRule : StartRule)
    (sched : DaySchedule) (maxStepFuel : Nat := 4000) : TimeOutcome Ymd :=
  if !start.valid then .unknown .invalidDate
  else
    match spec with
    | .days 0 | .workingDays 0 | .months 0 | .years 0 => .unknown .nonPositivePeriod
    | .days (n + 1) =>
      let delta := match startRule with
        | .excludeStartDay => n + 1
        | .includeStartDay => n
      match start.addDays? delta with
      | some endDay => .determined endDay
      | none => .unknown .invalidDate
    | .months (n + 1) =>
      let res := match startRule with
        | .excludeStartDay => start.addMonthsClamped? (n + 1)
        | .includeStartDay => start.addMonthsInclusive? (n + 1)
      match res with
      | some endDay => .determined endDay
      | none => .unknown .invalidDate
    | .years (n + 1) =>
      let res := match startRule with
        | .excludeStartDay => start.addYearsClamped? (n + 1)
        | .includeStartDay => start.addYearsInclusive? (n + 1)
      match res with
      | some endDay => .determined endDay
      | none => .unknown .invalidDate
    | .workingDays (n + 1) =>
      let first := match startRule with
        | .excludeStartDay => start.nextDay?
        | .includeStartDay => some start
      match first with
      | none => .unknown .invalidDate
      | some firstDay => advanceWorkingDays sched maxStepFuel (n + 1) firstDay

/-- Compute the final adjusted last eligible day of a statutory period, applying
`holidayPolicy` when applicable. -/
def computePeriodEnd (start : Ymd) (spec : PeriodSpec) (startRule : StartRule)
    (holidayPolicy : HolidayPolicy) (sched : DaySchedule)
    (holidayFuel : Nat := 60) (workdayFuel : Nat := 4000) : TimeOutcome Ymd :=
  match computeRawPeriodEnd start spec startRule sched workdayFuel with
  | .unknown r => .unknown r
  | .determined rawEnd =>
    match holidayPolicy with
    | .noRollover => .determined rawEnd
    | .rolloverToNextWorkday => adjustForHoliday sched rawEnd holidayFuel

/-- Hour-based period addition (e.g., PRC Civil Code Art. 201(2)):
given a valid date and `startMinute ∈ [0, 1439]`, adds `hours > 0` and returns
`(endDate, endMinute)` with `endMinute ∈ [0, 1439]`. -/
def addHours (startDay : Ymd) (startMinute hours : Nat) : TimeOutcome (Ymd × Nat) :=
  if !startDay.valid then .unknown .invalidDate
  else if hours == 0 then .unknown .nonPositivePeriod
  else if 1440 ≤ startMinute then .unknown .invalidClockTime
  else
    let total := startMinute + hours * 60
    match startDay.addDays? (total / 1440) with
    | some d' => .determined (d', total % 1440)
    | none => .unknown .invalidDate

/-- Result of checking whether an act on `eventDay` (and optional last-day clock time)
is within a statutory period `[startDay, lastDay]`. -/
inductive DeadlineStatus where
  | timely
  | expired
  deriving DecidableEq, Repr, Inhabited

/-- Compare an action on `eventDay` against `[startDay, lastDay]`.
On `eventDay = lastDay`, requires verified `(eventMinute, closingMinute)` in `0..1440`
(where `1440` represents 24:00); missing clock evidence fails closed to `.unknown .missingLastDayClock`. -/
def checkDeadline (startDay lastDay eventDay : Ymd)
    (lastDayClock : Option (Nat × Nat)) : TimeOutcome DeadlineStatus :=
  if !startDay.valid || !lastDay.valid || !eventDay.valid then .unknown .invalidDate
  else if eventDay.lt startDay || lastDay.lt startDay then .unknown .chronologyViolation
  else if lastDay.lt eventDay then .determined .expired
  else if eventDay == lastDay then
    match lastDayClock with
    | none => .unknown .missingLastDayClock
    | some (eventMin, closingMin) =>
      if eventMin ≤ 1440 && closingMin ≤ 1440 then
        .determined (if eventMin ≤ closingMin then .timely else .expired)
      else .unknown .invalidClockTime
  else .determined .timely

/-! ### Period & Holiday Rollover Theorems -/

private theorem adjustForHoliday_go_spec (sched : DaySchedule) :
    ∀ (fuel : Nat) (cur res : Ymd),
      cur.valid = true →
      adjustForHoliday.go sched fuel cur = .determined res →
      res.valid = true ∧ sched res = .workday ∧ cur.toOrdinal ≤ res.toOrdinal ∧
      (∀ x : Ymd, x.valid = true → cur.toOrdinal ≤ x.toOrdinal → x.toOrdinal < res.toOrdinal →
        sched x = .statutoryHoliday)
  | 0, cur, res, hcur, h => by
    unfold adjustForHoliday.go at h
    cases hs : sched cur <;> simp [hs] at h
    subst h
    refine ⟨hcur, hs, Nat.le_refl _, ?_⟩
    intro x _ hle hlt; omega
  | k + 1, cur, res, hcur, h => by
    unfold adjustForHoliday.go at h
    cases hs : sched cur <;> simp [hs] at h
    · subst h
      refine ⟨hcur, hs, Nat.le_refl _, ?_⟩
      intro x _ hle hlt; omega
    · cases hnxt : cur.nextDay? with
      | none => simp [hnxt] at h
      | some nxt =>
        rw [hnxt] at h
        have ⟨_, hnv, hnord⟩ := addDays?_spec hnxt
        have ⟨hresv, hresw, hle, hmin⟩ := adjustForHoliday_go_spec sched k nxt res hnv h
        refine ⟨hresv, hresw, by omega, ?_⟩
        intro x hxv hxge hxlt
        by_cases heq : x.toOrdinal = cur.toOrdinal
        · have hxcur : x = cur := toOrdinal_inj hxv hcur heq
          rw [hxcur]; exact hs
        · exact hmin x hxv (by omega) hxlt

/-- Soundness and first-workday minimality of `adjustForHoliday` (Art. 203(1)):
when `adjustForHoliday` returns `.determined res`, `res` is a valid `.workday` at or after `d`,
and every calendar day strictly between `d` (inclusive) and `res` (exclusive) is a
`.statutoryHoliday`. -/
theorem adjustForHoliday_sound {sched : DaySchedule} {d res : Ymd} {fuel : Nat}
    (h : adjustForHoliday sched d fuel = .determined res) :
    d.valid = true ∧ res.valid = true ∧ sched res = .workday ∧ d.toOrdinal ≤ res.toOrdinal ∧
    (∀ x : Ymd, x.valid = true → d.toOrdinal ≤ x.toOrdinal → x.toOrdinal < res.toOrdinal →
      sched x = .statutoryHoliday) := by
  unfold adjustForHoliday at h
  split at h
  · cases h
  · rename_i hnv
    have hv : d.valid = true := by cases hdv : d.valid <;> simp_all
    have hgo := adjustForHoliday_go_spec sched fuel d res hv h
    exact ⟨hv, hgo⟩

theorem adjustForHoliday_workday_unchanged {sched : DaySchedule} {d : Ymd} {fuel : Nat}
    (hv : d.valid = true) (hw : sched d = .workday) :
    adjustForHoliday sched d fuel = .determined d := by
  unfold adjustForHoliday
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases fuel <;> simp [adjustForHoliday.go, hw]

theorem adjustForHoliday_unknown_fails_closed {sched : DaySchedule} {d : Ymd} {fuel : Nat}
    (hv : d.valid = true) (hu : sched d = .unknown) :
    adjustForHoliday sched d fuel = .unknown .missingHolidayData := by
  unfold adjustForHoliday
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases fuel <;> simp [adjustForHoliday.go, hu]

theorem adjustForHoliday_conflict_fails_closed {sched : DaySchedule} {d : Ymd} {fuel : Nat}
    (hv : d.valid = true) (hc : sched d = .conflict) :
    adjustForHoliday sched d fuel = .unknown .scheduleConflict := by
  unfold adjustForHoliday
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases fuel <;> simp [adjustForHoliday.go, hc]

private theorem advanceWorkingDays_sound (sched : DaySchedule) :
    ∀ (fuel rem : Nat) (cur res : Ymd),
      cur.valid = true →
      advanceWorkingDays sched fuel rem cur = .determined res →
      res.valid = true ∧ sched res = .workday ∧ cur.toOrdinal ≤ res.toOrdinal
  | 0, _, _, _, _, h => by cases h
  | _ + 1, 0, _, _, _, h => by cases h
  | fuel + 1, rem + 1, cur, res, hcur, h => by
    unfold advanceWorkingDays at h
    cases hs : sched cur <;> simp [hs] at h
    · cases rem with
      | zero =>
        simp only at h
        cases h
        exact ⟨hcur, hs, Nat.le_refl _⟩
      | succ r =>
        cases hnxt : cur.nextDay? with
        | none => simp [hnxt] at h
        | some nxt =>
          rw [hnxt] at h
          have ⟨_, hnv, hnord⟩ := addDays?_spec hnxt
          have ⟨hresv, hresw, hle⟩ := advanceWorkingDays_sound sched fuel (r + 1) nxt res hnv h
          exact ⟨hresv, hresw, by omega⟩
    · cases hnxt : cur.nextDay? with
      | none => simp [hnxt] at h
      | some nxt =>
        rw [hnxt] at h
        have ⟨_, hnv, hnord⟩ := addDays?_spec hnxt
        have ⟨hresv, hresw, hle⟩ := advanceWorkingDays_sound sched fuel (rem + 1) nxt res hnv h
        exact ⟨hresv, hresw, by omega⟩

theorem workingDays_period_result_is_workday {start res : Ymd} {n : Nat}
    {rule : StartRule} {policy : HolidayPolicy} {sched : DaySchedule}
    {hf wf : Nat}
    (h : computePeriodEnd start (.workingDays n) rule policy sched hf wf = .determined res) :
    res.valid = true ∧ sched res = .workday := by
  unfold computePeriodEnd at h
  cases hraw : computeRawPeriodEnd start (.workingDays n) rule sched wf with
  | unknown r => rw [hraw] at h; cases h
  | determined raw =>
    rw [hraw] at h
    have hrawSpec : raw.valid = true ∧ sched raw = .workday := by
      unfold computeRawPeriodEnd at hraw
      split at hraw
      · cases hraw
      · rename_i hnv
        have hv : start.valid = true := by cases hdv : start.valid <;> simp_all
        cases n with
        | zero => cases hraw
        | succ m =>
          dsimp only at hraw
          cases rule with
          | excludeStartDay =>
            cases hnxt : start.nextDay? with
            | none => simp [hnxt] at hraw
            | some nxt =>
              simp only [hnxt] at hraw
              have ⟨_, hnv2, _⟩ := addDays?_spec hnxt
              have hs := advanceWorkingDays_sound sched wf (m + 1) nxt raw hnv2 hraw
              exact ⟨hs.1, hs.2.1⟩
          | includeStartDay =>
            simp only at hraw
            have hs := advanceWorkingDays_sound sched wf (m + 1) start raw hv hraw
            exact ⟨hs.1, hs.2.1⟩
    cases policy with
    | noRollover =>
      cases h
      exact hrawSpec
    | rolloverToNextWorkday =>
      have ha := adjustForHoliday_sound h
      exact ⟨ha.2.1, ha.2.2.1⟩

/-- Every valid positive period computed under `StartRule.excludeStartDay` strictly
advances the ordinal day (`start.toOrdinal < res.toOrdinal`). -/
theorem computePeriodEnd_excludeStart_gt {start res : Ymd} {spec : PeriodSpec}
    {policy : HolidayPolicy} {sched : DaySchedule} {hf wf : Nat}
    (h : computePeriodEnd start spec .excludeStartDay policy sched hf wf = .determined res) :
    start.toOrdinal < res.toOrdinal := by
  unfold computePeriodEnd at h
  cases hraw : computeRawPeriodEnd start spec .excludeStartDay sched wf with
  | unknown r => rw [hraw] at h; cases h
  | determined raw =>
    rw [hraw] at h
    have hrawGt : start.toOrdinal < raw.toOrdinal := by
      unfold computeRawPeriodEnd at hraw
      split at hraw
      · cases hraw
      · cases spec with
        | days n =>
          cases n with
          | zero => cases hraw
          | succ m =>
            dsimp only at hraw
            cases hadd : start.addDays? (m + 1) with
            | none => rw [hadd] at hraw; cases hraw
            | some e =>
              rw [hadd] at hraw; cases hraw
              have ⟨_, _, hord⟩ := addDays?_spec hadd
              omega
        | months n =>
          cases n with
          | zero => cases hraw
          | succ m =>
            dsimp only at hraw
            cases hadd : start.addMonthsClamped? (m + 1) with
            | none => rw [hadd] at hraw; cases hraw
            | some e =>
              rw [hadd] at hraw; cases hraw
              exact addMonthsClamped?_strict_gt (by omega) hadd
        | years n =>
          cases n with
          | zero => cases hraw
          | succ m =>
            dsimp only at hraw
            cases hadd : start.addYearsClamped? (m + 1) with
            | none => rw [hadd] at hraw; cases hraw
            | some e =>
              rw [hadd] at hraw; cases hraw
              exact addYearsClamped?_strict_gt (by omega) hadd
        | workingDays n =>
          cases n with
          | zero => cases hraw
          | succ m =>
            dsimp only at hraw
            cases hnxt : start.nextDay? with
            | none => rw [hnxt] at hraw; cases hraw
            | some nxt =>
              rw [hnxt] at hraw
              have ⟨_, hnv, hnord⟩ := addDays?_spec hnxt
              have hs := advanceWorkingDays_sound sched wf (m + 1) nxt raw hnv hraw
              omega
    cases policy with
    | noRollover => cases h; exact hrawGt
    | rolloverToNextWorkday =>
      have ha := adjustForHoliday_sound h
      omega

theorem rangeSchedule_outside_is_unknown (s : RangeSchedule) (d : Ymd)
    (hout : d.lt s.rangeStart = true ∨ s.rangeEnd.lt d = true) :
    s.classify d = .unknown := by
  unfold RangeSchedule.classify
  by_cases hinv : !s.rangeStart.valid || !s.rangeEnd.valid || !d.valid
  · simp [hinv]
  · simp only [hinv, Bool.false_eq_true, ↓reduceIte]
    have hnot : (s.rangeStart.le d && d.le s.rangeEnd) = false := by
      have hsr : s.rangeStart.valid = true := by cases h1 : s.rangeStart.valid <;> simp_all
      have her : s.rangeEnd.valid = true := by cases h2 : s.rangeEnd.valid <;> simp_all
      have hd : d.valid = true := by cases h3 : d.valid <;> simp_all
      rcases hout with h1 | h2
      · have hord := (toOrdinal_lt_iff hd hsr).mpr h1
        have hle_false : s.rangeStart.le d = false := by
          unfold Ymd.le
          by_cases heq : s.rangeStart = d
          · subst heq; omega
          · have hlt_false : s.rangeStart.lt d = false := by
              cases hlt : s.rangeStart.lt d
              · rfl
              · have := (toOrdinal_lt_iff hsr hd).mpr hlt; omega
            simp [heq, hlt_false]
        simp [hle_false]
      · have hord := (toOrdinal_lt_iff her hd).mpr h2
        have hle_false : d.le s.rangeEnd = false := by
          unfold Ymd.le
          by_cases heq : d = s.rangeEnd
          · subst heq; omega
          · have hlt_false : d.lt s.rangeEnd = false := by
              cases hlt : d.lt s.rangeEnd
              · rfl
              · have := (toOrdinal_lt_iff hd her).mpr hlt; omega
            simp [heq, hlt_false]
        simp [hle_false]
    simp [hnot]

/-- A date listed inside `[rangeStart, rangeEnd]` in both `statutoryHolidays` and
`workingWeekends` is classified as `.conflict` (which `adjustForHoliday` and
`advanceWorkingDays` surface as `.unknown .scheduleConflict`). -/
theorem rangeSchedule_conflict_is_conflict (s : RangeSchedule) (d : Ymd)
    (hsr : s.rangeStart.valid = true) (her : s.rangeEnd.valid = true) (hd : d.valid = true)
    (hin : s.rangeStart.le d = true ∧ d.le s.rangeEnd = true)
    (h1 : s.statutoryHolidays.contains d = true)
    (h2 : s.workingWeekends.contains d = true) :
    s.classify d = .conflict := by
  unfold RangeSchedule.classify
  simp only [hsr, her, hd, hin.1, hin.2, Bool.not_true, Bool.or_self, Bool.and_self,
    Bool.false_eq_true, ↓reduceIte]
  rw [h1, h2]
  rfl

theorem checkDeadline_last_day_requires_clock {s l : Ymd}
    (hs : s.valid = true) (hl : l.valid = true) (hord : s.le l = true) :
    checkDeadline s l l none = .unknown .missingLastDayClock := by
  unfold checkDeadline
  have hnot_lt_ls : l.lt s = false := by
    cases hlt : l.lt s
    · rfl
    · exfalso
      have h1 := (toOrdinal_lt_iff hl hs).mpr hlt
      unfold Ymd.le at hord
      simp only [Bool.or_eq_true, beq_iff_eq] at hord
      rcases hord with rfl | h2
      · omega
      · have := (toOrdinal_lt_iff hs hl).mpr h2; omega
  have hnot_lt_ll : l.lt l = false := by
    simp [Ymd.lt]
  simp [hs, hl, hnot_lt_ls, hnot_lt_ll]

theorem addHours_total_minutes {d d' : Ymd} {m h m' : Nat}
    (heq : addHours d m h = .determined (d', m')) :
    d.valid = true ∧ d'.valid = true ∧ m' < 1440 ∧
    d'.toOrdinal * 1440 + m' = d.toOrdinal * 1440 + m + h * 60 := by
  unfold addHours at heq
  split at heq
  · cases heq
  · rename_i hnv
    have hv : d.valid = true := by cases hdv : d.valid <;> simp_all
    split at heq
    · cases heq
    · split at heq
      · cases heq
      · rename_i hm
        dsimp only at heq
        cases hadd : d.addDays? ((m + h * 60) / 1440) with
        | none => simp [hadd] at heq
        | some x =>
          simp only [hadd, TimeOutcome.determined.injEq, Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          have ⟨_, hv', hord⟩ := addDays?_spec hadd
          refine ⟨hv, hv', Nat.mod_lt _ (by omega), ?_⟩
          rw [hord]
          have hdm := Nat.div_add_mod (m + h * 60) 1440
          omega

/-! ## 4. Limitation & Exclusion Period State Machine -/

/-- Legal regime governing whether suspension, interruption, or court extension may apply.
- `ordinaryLimitation`: suspension & interruption allowed; direct extension of the ordinary
  period is disallowed, while an attached outer `LongStopConfig` may be court-extended
  (Civil Code Art. 188 + SPC General Provisions Interp Art. 35);
- `longStopLimitation`: suspension & interruption disallowed; court extension allowed
  (Art. 188(2) + Interp Art. 35(2));
- `exclusionPeriod`: suspension, interruption, and court extension all disallowed (Art. 199). -/
inductive PeriodRegime where
  | ordinaryLimitation
  | longStopLimitation
  | exclusionPeriod
  deriving DecidableEq, Repr, Inhabited

def PeriodRegime.allowsSuspension : PeriodRegime → Bool
  | .ordinaryLimitation => true
  | .longStopLimitation | .exclusionPeriod => false

def PeriodRegime.allowsInterruption : PeriodRegime → Bool
  | .ordinaryLimitation => true
  | .longStopLimitation | .exclusionPeriod => false

def PeriodRegime.allowsCourtExtension : PeriodRegime → Bool
  | .longStopLimitation => true
  | .ordinaryLimitation | .exclusionPeriod => false

/-- Optional long-stop outer cap (e.g. 20 years from date of damage under Civil Code Art. 188(2)).
Immune to suspension and interruption; extendable only via explicit `courtExtendedTo`. -/
structure LongStopConfig where
  damageDay : Ymd
  duration : PeriodSpec := .years 20
  courtExtendedTo : Option Ymd := none
  deriving DecidableEq, Repr

/-- Chronological event occurring during a limitation or exclusion period timeline. -/
inductive LimitationEvent where
  /-- Statutory obstacle during `[obstacleStart, obstacleEnd]` (Art. 194). -/
  | suspension (obstacleStart : Ymd) (obstacleEnd : Ymd) (statutoryGround : Epistemic)
  /-- Statutory interruption triggered on `triggerDay`, restarting on `restartDay`
  (equal for demand/consent; `restartDay` = procedure end for litigation/arbitration, Art. 195).
  If `triggerDay` falls on the exact last day of the active limitation period, `lastDayClock`
  must supply `(eventMinute, closingMinute)` under Art. 203(2) or evaluation fails closed. -/
  | interruption (triggerDay : Ymd) (restartDay : Ymd) (statutoryGround : Epistemic)
      (lastDayClock : Option (Nat × Nat) := none)
  /-- Agreement purporting to alter statutory limitation periods, calculation methods, or
  suspension/interruption grounds, or waive limitation benefits in advance (Civil Code Art. 197;
  distinct from Art. 192(2) post-expiry performance agreements and Art. 199/204 valid terms). -/
  | prohibitedLimitationAlteration (agreedDay : Ymd)
  deriving DecidableEq, Repr

/-- Chronological anchor day of an event for non-decreasing event-order checks. -/
def LimitationEvent.anchorDay : LimitationEvent → Ymd
  | .suspension s _ _ => s
  | .interruption t _ _ _ => t
  | .prohibitedLimitationAlteration d => d

/-- Recorded suspension obstacle carried across overlapping intervals. -/
structure RecordedObstacle where
  obstacleStart : Ymd
  obstacleEnd : Ymd
  statutoryGround : Epistemic
  deriving DecidableEq, Repr

/-- Running state of a limitation or exclusion period evaluation.
- `anchorFloor`: `damageDay` when a `LongStopConfig` is present, otherwise initial `startDay`;
- `minTriggerFloor`: earliest permissible trigger date for subsequent interruptions (tracks
  prior `triggerDay` rather than `restartDay` so concurrent proceedings during pending
  litigation/arbitration do not trigger spurious chronology violations);
- `currentStart`: start/restart anchor of the active period;
- `rawUnadjustedExpiry`: pre-holiday-rollover expiry of the active period (used as the exact
  anchor for Art. 194(1)'s "last 6 months" window so holiday rollover never shrinks the window);
- `rawExpiry`: holiday-adjusted expiry of the active period (before applying `longStopExpiry`);
- `effectiveExpiry`: `min(rawExpiry, longStopExpiry)` (or court-extended ceiling for
  `.longStopLimitation`);
- `suspensionAppliedCount`: number of suspensions applied to the currently active period
  (resets to `0` when a timely interruption starts a fresh period);
- `interruptionAppliedCount`: cumulative number of timely interruptions applied. -/
structure PeriodState where
  anchorFloor : Ymd
  minTriggerFloor : Ymd
  currentStart : Ymd
  rawUnadjustedExpiry : Ymd
  rawExpiry : Ymd
  effectiveExpiry : Ymd
  longStopExpiry : Option Ymd
  suspensionAppliedCount : Nat := 0
  interruptionAppliedCount : Nat := 0
  deriving DecidableEq, Repr

private def applyLongStopCap (expiry : Ymd) (cap : Option Ymd) : Ymd :=
  match cap with
  | none => expiry
  | some c => minYmd expiry c

/-- Resolve the optional long-stop ceiling for `evaluateLimitation`.
Court extensions apply to the outer ceiling under `.ordinaryLimitation` and `.longStopLimitation`
(Civil Code Art. 188(2) + SPC Interp Art. 35(2)), never under `.exclusionPeriod` (Art. 199),
and can never shorten `baseCap`. -/
def computeLongStopCap (regime : PeriodRegime) (startDay : Ymd)
    (longStop : Option LongStopConfig) (holidayPolicy : HolidayPolicy)
    (sched : DaySchedule) : TimeOutcome (Option Ymd) :=
  match longStop with
  | none => .determined none
  | some cfg =>
    if !cfg.damageDay.valid then .unknown .invalidDate
    else if startDay.lt cfg.damageDay then .unknown .chronologyViolation
    else
      match computePeriodEnd cfg.damageDay cfg.duration .excludeStartDay holidayPolicy sched with
      | .unknown r => .unknown r
      | .determined baseCap =>
        match cfg.courtExtendedTo with
        | none => .determined (some baseCap)
        | some ext =>
          if !ext.valid then .unknown .invalidDate
          else if regime == .exclusionPeriod then .determined (some baseCap)
          else if ext.lt baseCap then .unknown .chronologyViolation
          else .determined (some ext)

/-- Exact first day of the final `tailMonths` of an unadjusted period ending on
`rawUnadjustedExpiry` under Civil Code Arts. 194(1), 201(1), and 202:
`nextDay(subMonthsClamped(rawUnadjustedExpiry, tailMonths))`.
For example:
- `2024-03-11` → `2023-09-12` (so `2023-09-12..2024-03-11` is the exact final 6 months);
- `2024-08-31` → `2024-03-01` (exact Mar–Aug 6 months);
- `2024-03-31` → `2023-10-01` (exact Oct–Mar 6 months). -/
def suspensionTailStart? (rawUnadjustedExpiry : Ymd) (tailMonths : Nat) : Option Ymd :=
  if tailMonths == 0 then none
  else
    match rawUnadjustedExpiry.subMonthsClamped? tailMonths with
    | none => none
    | some prev => prev.nextDay?

/-- Apply a single validated obstacle to the active ordinary limitation period.
Anchors the last-`tailMonths` window strictly to `st.rawUnadjustedExpiry` (pre-holiday-rollover,
and strictly to the ordinary period rather than `longStopExpiry`, per SPC Interp Art. 35(2)).
Suspension never shortens `rawUnadjustedExpiry`, `rawExpiry`, or `effectiveExpiry`. -/
def applyObstacleToState (regime : PeriodRegime) (tailMonths : Nat)
    (holidayPolicy : HolidayPolicy) (sched : DaySchedule)
    (st : PeriodState) (obs : RecordedObstacle) : TimeOutcome PeriodState :=
  if !obs.obstacleStart.valid || !obs.obstacleEnd.valid then .unknown .invalidDate
  else if obs.obstacleEnd.lt obs.obstacleStart then .unknown .chronologyViolation
  else if !regime.allowsSuspension then .determined st
  else if obs.statutoryGround == .refuted then .determined st
  else if tailMonths == 0 then .unknown .nonPositivePeriod
  else
    match suspensionTailStart? st.rawUnadjustedExpiry tailMonths with
    | none => .unknown .invalidDate
    | some tailStart =>
      -- Active window of the ordinary period is `[max(currentStart, tailStart), rawExpiry]`,
      -- bounded above by any outer long-stop ceiling (Art. 188(2) + Interp Art. 35(2)):
      -- obstacles arising only after the 20-year ceiling expired cannot revive the claim.
      let winStart := maxYmd st.currentStart tailStart
      let winEnd := applyLongStopCap st.rawExpiry st.longStopExpiry
      if winEnd.lt winStart || obs.obstacleEnd.lt winStart || winEnd.lt obs.obstacleStart then
        .determined st
      else if obs.statutoryGround == .unverified then
        .unknown .unverifiedFact
      else
        match computeRawPeriodEnd obs.obstacleEnd (.months tailMonths) .excludeStartDay sched with
        | .unknown r => .unknown r
        | .determined extUnadj =>
          let extAdjOut : TimeOutcome Ymd := match holidayPolicy with
            | .noRollover => .determined extUnadj
            | .rolloverToNextWorkday => adjustForHoliday sched extUnadj
          match extAdjOut with
          | .unknown r => .unknown r
          | .determined extAdj =>
            let newRawUnadj := maxYmd st.rawUnadjustedExpiry extUnadj
            let newRaw := maxYmd st.rawExpiry extAdj
            let newEff := applyLongStopCap newRaw st.longStopExpiry
            .determined {
              st with
              rawUnadjustedExpiry := newRawUnadj
              rawExpiry := newRaw
              effectiveExpiry := newEff
              suspensionAppliedCount := st.suspensionAppliedCount + 1
            }

private def materializeObstacles (regime : PeriodRegime) (tailMonths : Nat)
    (holidayPolicy : HolidayPolicy) (sched : DaySchedule) :
    PeriodState → List RecordedObstacle → TimeOutcome PeriodState
  | st, [] => .determined st
  | st, obs :: rest =>
    match applyObstacleToState regime tailMonths holidayPolicy sched st obs with
    | .unknown r => .unknown r
    | .determined st' => materializeObstacles regime tailMonths holidayPolicy sched st' rest

/-- Check whether an interruption triggered on `triggerDay` (with optional `lastDayClock`)
is timely against `effectiveExpiry` (Art. 203(2)). -/
private def interruptionTimeliness (effectiveExpiry triggerDay : Ymd)
    (lastDayClock : Option (Nat × Nat)) : TimeOutcome Bool :=
  if effectiveExpiry.lt triggerDay then .determined false
  else if triggerDay == effectiveExpiry then
    match lastDayClock with
    | none => .unknown .missingLastDayClock
    | some (evMin, closeMin) =>
      if evMin ≤ 1440 && closeMin ≤ 1440 then .determined (decide (evMin ≤ closeMin))
      else .unknown .invalidClockTime
  else .determined true

/-- Apply a single `LimitationEvent` to `st` (standalone one-step transition).
For timelines with overlapping suspensions and interruptions, use `evaluateLimitation`,
which defers obstacle materialization across interruptions so mid-obstacle interruptions
never drop an ongoing suspension and never fail on superseded unverified obstacles. -/
def stepLimitationEvent (regime : PeriodRegime) (basePeriod : PeriodSpec)
    (suspensionTailMonths : Nat) (holidayPolicy : HolidayPolicy) (sched : DaySchedule)
    (st : PeriodState) (ev : LimitationEvent) : TimeOutcome PeriodState :=
  match ev with
  | .prohibitedLimitationAlteration agreedDay =>
    if !agreedDay.valid then .unknown .invalidDate
    else .determined st
  | .suspension obsStart obsEnd ground =>
    applyObstacleToState regime suspensionTailMonths holidayPolicy sched st
      { obstacleStart := obsStart, obstacleEnd := obsEnd, statutoryGround := ground }
  | .interruption triggerDay restartDay ground lastDayClock =>
    if !triggerDay.valid || !restartDay.valid then .unknown .invalidDate
    else if restartDay.lt triggerDay then .unknown .chronologyViolation
    else if triggerDay.lt st.minTriggerFloor then .unknown .chronologyViolation
    else if !regime.allowsInterruption then .determined st
    else if ground == .refuted then .determined st
    else
      match interruptionTimeliness st.effectiveExpiry triggerDay lastDayClock with
      | .unknown r => .unknown r
      | .determined false => .determined st
      | .determined true =>
        if ground == .unverified then .unknown .unverifiedFact
        else
          let newStart := maxYmd st.currentStart restartDay
          let newFloor := maxYmd st.minTriggerFloor triggerDay
          match computeRawPeriodEnd newStart basePeriod .excludeStartDay sched with
          | .unknown r => .unknown r
          | .determined newUnadj =>
            let newAdjOut : TimeOutcome Ymd := match holidayPolicy with
              | .noRollover => .determined newUnadj
              | .rolloverToNextWorkday => adjustForHoliday sched newUnadj
            match newAdjOut with
            | .unknown r => .unknown r
            | .determined newAdj =>
              let newEff := applyLongStopCap newAdj st.longStopExpiry
              .determined {
                st with
                minTriggerFloor := newFloor
                currentStart := newStart
                rawUnadjustedExpiry := newUnadj
                rawExpiry := newAdj
                effectiveExpiry := newEff
                suspensionAppliedCount := 0
                interruptionAppliedCount := st.interruptionAppliedCount + 1
              }

private def anchorOrderOk (prev : Option Ymd) (anc : Ymd) : Bool :=
  match prev with
  | none => true
  | some p => !(anc.lt p)

/-- Replay chronological events with deferred active-obstacle materialization:
- Suspensions are validated immediately and appended to `obstacles` so an interruption
  occurring mid-obstacle restarts the period cleanly and the obstacle is evaluated against
  the restarted period's last-`tailMonths` window;
- If an interruption occurs on or after `st.effectiveExpiry`, pending `obstacles` are first
  materialized on the pre-interruption period so a suspension that kept the claim alive
  enables the timely interruption;
- Overlapping proceedings (`triggerDay₁ ≤ triggerDay₂ ≤ restartDay₁`) advance `currentStart`
  monotonically via `maxYmd st.currentStart restartDay` without spurious chronology errors. -/
private def replayEventsWithObstacles (regime : PeriodRegime) (basePeriod : PeriodSpec)
    (suspensionTailMonths : Nat) (holidayPolicy : HolidayPolicy) (sched : DaySchedule) :
    Option Ymd → List RecordedObstacle → PeriodState → List LimitationEvent →
    TimeOutcome PeriodState
  | _, obstacles, st, [] =>
    materializeObstacles regime suspensionTailMonths holidayPolicy sched st obstacles.reverse
  | prevAnchor, obstacles, st, ev :: rest =>
    let anc := ev.anchorDay
    if !anc.valid then .unknown .invalidDate
    else
      if !(anchorOrderOk prevAnchor anc) then .unknown .chronologyViolation
      else
        match ev with
        | .prohibitedLimitationAlteration _ =>
          replayEventsWithObstacles regime basePeriod suspensionTailMonths holidayPolicy sched
            (some anc) obstacles st rest
        | .suspension obsStart obsEnd ground =>
          if !obsEnd.valid then .unknown .invalidDate
          else if obsEnd.lt obsStart then .unknown .chronologyViolation
          else
            let obs : RecordedObstacle := {
              obstacleStart := obsStart
              obstacleEnd := obsEnd
              statutoryGround := ground
            }
            replayEventsWithObstacles regime basePeriod suspensionTailMonths holidayPolicy sched
              (some anc) (obs :: obstacles) st rest
        | .interruption triggerDay restartDay ground lastDayClock =>
          if !restartDay.valid then .unknown .invalidDate
          else if restartDay.lt triggerDay then .unknown .chronologyViolation
          else if triggerDay.lt st.minTriggerFloor then .unknown .chronologyViolation
          else if !regime.allowsInterruption || ground == .refuted then
            replayEventsWithObstacles regime basePeriod suspensionTailMonths holidayPolicy sched
              (some anc) obstacles st rest
          else
            -- If `triggerDay` is before `st.effectiveExpiry`, the claim is already alive without
            -- needing prior obstacles; if `triggerDay ≥ st.effectiveExpiry`, first materialize
            -- prior obstacles to determine whether a suspension kept the claim alive on `triggerDay`.
            let preStateOut : TimeOutcome PeriodState :=
              if triggerDay.lt st.effectiveExpiry then .determined st
              else materializeObstacles regime suspensionTailMonths holidayPolicy sched st obstacles.reverse
            match preStateOut with
            | .unknown r => .unknown r
            | .determined stPre =>
              match interruptionTimeliness stPre.effectiveExpiry triggerDay lastDayClock with
              | .unknown r => .unknown r
              | .determined false =>
                -- Late interruption: no restart; `stPre` already materialized prior obstacles, so clear `obstacles`.
                replayEventsWithObstacles regime basePeriod suspensionTailMonths holidayPolicy sched
                  (some anc) [] stPre rest
              | .determined true =>
                if ground == .unverified then .unknown .unverifiedFact
                else
                  let newStart := maxYmd st.currentStart restartDay
                  let newFloor := maxYmd st.minTriggerFloor triggerDay
                  match computeRawPeriodEnd newStart basePeriod .excludeStartDay sched with
                  | .unknown r => .unknown r
                  | .determined newUnadj =>
                    let newAdjOut : TimeOutcome Ymd := match holidayPolicy with
                      | .noRollover => .determined newUnadj
                      | .rolloverToNextWorkday => adjustForHoliday sched newUnadj
                    match newAdjOut with
                    | .unknown r => .unknown r
                    | .determined newAdj =>
                      let newEff := applyLongStopCap newAdj st.longStopExpiry
                      let stNext : PeriodState := {
                        st with
                        minTriggerFloor := newFloor
                        currentStart := newStart
                        rawUnadjustedExpiry := newUnadj
                        rawExpiry := newAdj
                        effectiveExpiry := newEff
                        suspensionAppliedCount := 0
                        interruptionAppliedCount := st.interruptionAppliedCount + 1
                      }
                      -- Carry forward only obstacles that persist into or past `newStart`.
                      let carried := obstacles.filter (fun (o : RecordedObstacle) => !(o.obstacleEnd.lt newStart))
                      replayEventsWithObstacles regime basePeriod suspensionTailMonths holidayPolicy sched
                        (some anc) carried stNext rest

/-- Evaluate a statutory limitation or exclusion period from `startDay` across a chronological
list of `events`, optionally subject to an outer `longStop` ceiling (immune to suspension and
interruption).
- Under `.longStopLimitation`, `courtExtendedTo` on `longStop` directly extends `effectiveExpiry`
  (Civil Code Art. 188(2) + SPC Interp Art. 35(2));
- Under `.ordinaryLimitation`, `courtExtendedTo` extends only the outer `longStop` ceiling;
- Under `.exclusionPeriod`, suspension, interruption, and court extension are all disallowed. -/
def evaluateLimitation (regime : PeriodRegime) (startDay : Ymd) (basePeriod : PeriodSpec)
    (longStop : Option LongStopConfig) (events : List LimitationEvent)
    (holidayPolicy : HolidayPolicy) (sched : DaySchedule)
    (suspensionTailMonths : Nat := 6) : TimeOutcome PeriodState :=
  if !startDay.valid then .unknown .invalidDate
  else
    match computeLongStopCap regime startDay longStop holidayPolicy sched with
    | .unknown r => .unknown r
    | .determined capOpt =>
      match computeRawPeriodEnd startDay basePeriod .excludeStartDay sched with
      | .unknown r => .unknown r
      | .determined initialUnadj =>
        let initialAdjOut : TimeOutcome Ymd := match holidayPolicy with
          | .noRollover => .determined initialUnadj
          | .rolloverToNextWorkday => adjustForHoliday sched initialUnadj
        match initialAdjOut with
        | .unknown r => .unknown r
        | .determined initialRaw =>
          let floorDay := match longStop with
            | some cfg => cfg.damageDay
            | none => startDay
          let (eff0, raw0, unadj0) :=
            if regime.allowsCourtExtension then
              match capOpt with
              | some extCap => (extCap, maxYmd initialRaw extCap, maxYmd initialUnadj extCap)
              | none => (initialRaw, initialRaw, initialUnadj)
            else
              (applyLongStopCap initialRaw capOpt, initialRaw, initialUnadj)
          let st0 : PeriodState := {
            anchorFloor := floorDay
            minTriggerFloor := startDay
            currentStart := startDay
            rawUnadjustedExpiry := unadj0
            rawExpiry := raw0
            effectiveExpiry := eff0
            longStopExpiry := capOpt
          }
          replayEventsWithObstacles regime basePeriod suspensionTailMonths holidayPolicy sched
            none [] st0 events

/-- Check whether an action on `actionDay` (with optional last-day clock `(eventMin, closingMin)`)
is timely against an evaluated `PeriodState`.
- Rejects malformed states (`effectiveExpiry < anchorFloor` or `currentStart < anchorFloor`) and
  actions preceding `currentStart` with `.unknown .chronologyViolation` (consistent with
  `stepLimitationEvent` and `CivilTimeLimits.afterCutoff`);
- Handles discovery after an expired 20-year long-stop (`effectiveExpiry < currentStart ≤ actionDay`)
  deterministically as `.determined .expired`. -/
def checkLimitationStatus (st : PeriodState) (actionDay : Ymd)
    (lastDayClock : Option (Nat × Nat)) : TimeOutcome DeadlineStatus :=
  if !st.anchorFloor.valid || !st.currentStart.valid || !st.effectiveExpiry.valid || !actionDay.valid then
    .unknown .invalidDate
  else if st.effectiveExpiry.lt st.anchorFloor || st.currentStart.lt st.anchorFloor ||
      actionDay.lt st.currentStart then
    .unknown .chronologyViolation
  else if st.effectiveExpiry.lt actionDay then
    .determined .expired
  else if actionDay == st.effectiveExpiry then
    match lastDayClock with
    | none => .unknown .missingLastDayClock
    | some (eventMin, closingMin) =>
      if eventMin ≤ 1440 && closingMin ≤ 1440 then
        .determined (if eventMin ≤ closingMin then .timely else .expired)
      else .unknown .invalidClockTime
  else
    .determined .timely

/-! ### Limitation & Exclusion State-Machine Theorems -/

private theorem maxYmd_ge_left {a b : Ymd} (ha : a.valid = true) (hb : b.valid = true) :
    a.toOrdinal ≤ (maxYmd a b).toOrdinal := by
  unfold maxYmd
  cases hle : a.le b
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.le_refl _
  · simp only [↓reduceIte]
    unfold Ymd.le at hle
    simp only [Bool.or_eq_true, beq_iff_eq] at hle
    rcases hle with rfl | hlt
    · exact Nat.le_refl _
    · exact Nat.le_of_lt ((toOrdinal_lt_iff ha hb).mpr hlt)

private theorem minYmd_le_right {a b : Ymd} (ha : a.valid = true) (hb : b.valid = true) :
    (minYmd a b).toOrdinal ≤ b.toOrdinal := by
  unfold minYmd
  cases hle : a.le b
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.le_refl _
  · simp only [↓reduceIte]
    unfold Ymd.le at hle
    simp only [Bool.or_eq_true, beq_iff_eq] at hle
    rcases hle with rfl | hlt
    · exact Nat.le_refl _
    · exact Nat.le_of_lt ((toOrdinal_lt_iff ha hb).mpr hlt)

private theorem minYmd_mono_left {a a' c : Ymd}
    (ha : a.valid = true) (ha' : a'.valid = true) (hc : c.valid = true)
    (hle : a.toOrdinal ≤ a'.toOrdinal) :
    (minYmd a c).toOrdinal ≤ (minYmd a' c).toOrdinal := by
  have hspec : ∀ x y : Ymd, x.valid = true → y.valid = true →
      (minYmd x y).toOrdinal = Nat.min x.toOrdinal y.toOrdinal := by
    intro x y hx hy
    unfold minYmd
    cases hxy : x.le y
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hgt : y.toOrdinal < x.toOrdinal := by
        unfold Ymd.le at hxy
        have hne : x ≠ y := by
          intro heq; subst heq; simp at hxy
        have hnotlt : x.lt y = false := by
          cases hlt : x.lt y
          · rfl
          · simp [hlt] at hxy
        have hlt : y.lt x = true := by
          cases x with | mk y1 m1 d1 =>
          cases y with | mk y2 m2 d2 =>
          have hne' : ¬(y1 = y2 ∧ m1 = m2 ∧ d1 = d2) := by
            intro ⟨hy, hm, hd⟩; subst hy hm hd; exact hne rfl
          simp only [Ymd.lt, decide_eq_true_eq, decide_eq_false_iff_not] at hnotlt ⊢
          omega
        exact (toOrdinal_lt_iff hy hx).mpr hlt
      exact (Nat.min_eq_right (Nat.le_of_lt hgt)).symm
    · simp only [↓reduceIte]
      have hle' : x.toOrdinal ≤ y.toOrdinal := by
        unfold Ymd.le at hxy
        simp only [Bool.or_eq_true, beq_iff_eq] at hxy
        rcases hxy with rfl | hlt
        · exact Nat.le_refl _
        · exact Nat.le_of_lt ((toOrdinal_lt_iff hx hy).mpr hlt)
      exact (Nat.min_eq_left hle').symm
  rw [hspec a c ha hc, hspec a' c ha' hc]
  exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) hle, Nat.min_le_right _ _⟩

private theorem computeRawPeriodEnd_valid {start res : Ymd} {spec : PeriodSpec}
    {rule : StartRule} {sched : DaySchedule} {wf : Nat}
    (h : computeRawPeriodEnd start spec rule sched wf = .determined res) :
    res.valid = true := by
  unfold computeRawPeriodEnd at h
  split at h
  · cases h
  · rename_i hnv
    have hv : start.valid = true := by cases hdv : start.valid <;> simp_all
    cases spec with
    | days n =>
      cases n with
      | zero => cases h
      | succ m =>
        dsimp only at h
        cases rule with
        | excludeStartDay =>
          dsimp only at h
          cases hadd : start.addDays? (m + 1) with
          | none => rw [hadd] at h; cases h
          | some e => rw [hadd] at h; cases h; exact (addDays?_spec hadd).2.1
        | includeStartDay =>
          dsimp only at h
          cases hadd : start.addDays? m with
          | none => rw [hadd] at h; cases h
          | some e => rw [hadd] at h; cases h; exact (addDays?_spec hadd).2.1
    | months n =>
      cases n with
      | zero => cases h
      | succ m =>
        dsimp only at h
        cases rule with
        | excludeStartDay =>
          dsimp only at h
          cases hadd : start.addMonthsClamped? (m + 1) with
          | none => rw [hadd] at h; cases h
          | some raw => rw [hadd] at h; cases h; exact (addMonthsClamped?_valid hadd).2
        | includeStartDay =>
          dsimp only at h
          cases hadd : start.addMonthsInclusive? (m + 1) with
          | none => rw [hadd] at h; cases h
          | some raw => rw [hadd] at h; cases h; exact (addMonthsInclusive?_valid hadd).2
    | years n =>
      cases n with
      | zero => cases h
      | succ m =>
        dsimp only at h
        cases rule with
        | excludeStartDay =>
          dsimp only at h
          cases hadd : start.addYearsClamped? (m + 1) with
          | none => rw [hadd] at h; cases h
          | some raw => rw [hadd] at h; cases h; exact (addYearsClamped?_valid hadd).2
        | includeStartDay =>
          dsimp only at h
          cases hadd : start.addYearsInclusive? (m + 1) with
          | none => rw [hadd] at h; cases h
          | some raw =>
            rw [hadd] at h; cases h
            exact (addMonthsInclusive?_valid hadd).2
    | workingDays n =>
      cases n with
      | zero => cases h
      | succ m =>
        dsimp only at h
        cases rule with
        | excludeStartDay =>
          cases hnxt : start.nextDay? with
          | none => rw [hnxt] at h; cases h
          | some nxt =>
            rw [hnxt] at h
            exact (advanceWorkingDays_sound sched wf (m + 1) nxt res (addDays?_spec hnxt).2.1 h).1
        | includeStartDay =>
          exact (advanceWorkingDays_sound sched wf (m + 1) start res hv h).1

theorem computePeriodEnd_valid {start res : Ymd} {spec : PeriodSpec}
    {rule : StartRule} {policy : HolidayPolicy} {sched : DaySchedule} {hf wf : Nat}
    (h : computePeriodEnd start spec rule policy sched hf wf = .determined res) :
    res.valid = true := by
  unfold computePeriodEnd at h
  cases hraw : computeRawPeriodEnd start spec rule sched wf with
  | unknown r => rw [hraw] at h; cases h
  | determined raw =>
    rw [hraw] at h
    cases policy with
    | noRollover => cases h; exact computeRawPeriodEnd_valid hraw
    | rolloverToNextWorkday => exact (adjustForHoliday_sound h).2.1

private theorem computeLongStopCap_valid {regime : PeriodRegime} {startDay : Ymd}
    {longStop : Option LongStopConfig} {policy : HolidayPolicy} {sched : DaySchedule}
    {capOpt : Option Ymd}
    (h : computeLongStopCap regime startDay longStop policy sched = .determined capOpt) :
    ∀ c, capOpt = some c → c.valid = true := by
  intro c hc
  unfold computeLongStopCap at h
  cases longStop with
  | none => cases h; cases hc
  | some cfg =>
    dsimp only at h
    by_cases h1 : (!cfg.damageDay.valid) = true
    · rw [ite_eq_left h1] at h; cases h
    · rw [ite_eq_right h1] at h
      by_cases h2 : startDay.lt cfg.damageDay = true
      · rw [ite_eq_left h2] at h; cases h
      · rw [ite_eq_right h2] at h
        cases hbc : computePeriodEnd cfg.damageDay cfg.duration .excludeStartDay policy sched with
        | unknown r => rw [hbc] at h; cases h
        | determined baseCap =>
          rw [hbc] at h; dsimp only at h
          cases hext : cfg.courtExtendedTo with
          | none =>
            rw [hext] at h; dsimp only at h
            cases h; cases hc
            exact computePeriodEnd_valid hbc
          | some ext =>
            rw [hext] at h; dsimp only at h
            by_cases h3 : (!ext.valid) = true
            · rw [ite_eq_left h3] at h; cases h
            · rw [ite_eq_right h3] at h
              have hev : ext.valid = true := by cases h1v : ext.valid <;> simp_all
              by_cases h4 : (regime == .exclusionPeriod) = true
              · rw [ite_eq_left h4] at h; cases h; cases hc
                exact computePeriodEnd_valid hbc
              · rw [ite_eq_right h4] at h
                by_cases h5 : ext.lt baseCap = true
                · rw [ite_eq_left h5] at h; cases h
                · rw [ite_eq_right h5] at h; cases h; cases hc
                  exact hev

private theorem materializeObstacles_no_suspension {regime : PeriodRegime} {tail : Nat}
    {policy : HolidayPolicy} {sched : DaySchedule}
    (hno : regime.allowsSuspension = false) :
    ∀ (st st' : PeriodState) (obs : List RecordedObstacle),
      materializeObstacles regime tail policy sched st obs = .determined st' → st' = st
  | st, st', [], h => by
    simp only [materializeObstacles, TimeOutcome.determined.injEq] at h
    exact h.symm
  | st, st', o :: rest, h => by
    unfold materializeObstacles at h
    cases ha : applyObstacleToState regime tail policy sched st o with
    | unknown r => rw [ha] at h; cases h
    | determined st1 =>
      rw [ha] at h
      have heq : st1 = st := by
        unfold applyObstacleToState at ha
        by_cases h1 : (!o.obstacleStart.valid || !o.obstacleEnd.valid) = true
        · rw [ite_eq_left h1] at ha; cases ha
        · rw [ite_eq_right h1] at ha
          by_cases h2 : o.obstacleEnd.lt o.obstacleStart = true
          · rw [ite_eq_left h2] at ha; cases ha
          · rw [ite_eq_right h2] at ha
            simp only [hno, Bool.not_false, ↓reduceIte, TimeOutcome.determined.injEq] at ha
            exact ha.symm
      subst heq
      exact materializeObstacles_no_suspension hno st1 st' rest h

private theorem replayEventsWithObstacles_no_mod {regime : PeriodRegime} {basePeriod : PeriodSpec}
    {tail : Nat} {policy : HolidayPolicy} {sched : DaySchedule}
    (hs : regime.allowsSuspension = false) (hi : regime.allowsInterruption = false) :
    ∀ (prev : Option Ymd) (obs : List RecordedObstacle) (st st' : PeriodState)
      (evs : List LimitationEvent),
      replayEventsWithObstacles regime basePeriod tail policy sched prev obs st evs = .determined st' →
      st' = st
  | _, obs, st, st', [], h =>
    materializeObstacles_no_suspension hs st st' obs.reverse h
  | prev, obs, st, st', ev :: rest, h => by
    unfold replayEventsWithObstacles at h
    dsimp only at h
    by_cases hanc : (!ev.anchorDay.valid) = true
    · rw [ite_eq_left hanc] at h; cases h
    · rw [ite_eq_right hanc] at h
      by_cases hord : (!(anchorOrderOk prev ev.anchorDay)) = true
      · rw [ite_eq_left hord] at h; cases h
      · rw [ite_eq_right hord] at h
        cases ev with
        | prohibitedLimitationAlteration d =>
          dsimp only at h
          exact replayEventsWithObstacles_no_mod hs hi (some _) obs st st' rest h
        | suspension s e g =>
          dsimp only at h
          by_cases h1 : (!e.valid) = true
          · rw [ite_eq_left h1] at h; cases h
          · rw [ite_eq_right h1] at h
            by_cases h2 : e.lt s = true
            · rw [ite_eq_left h2] at h; cases h
            · rw [ite_eq_right h2] at h
              exact replayEventsWithObstacles_no_mod hs hi (some _) (_ :: obs) st st' rest h
        | interruption t r g clk =>
          dsimp only at h
          by_cases h1 : (!r.valid) = true
          · rw [ite_eq_left h1] at h; cases h
          · rw [ite_eq_right h1] at h
            by_cases h2 : r.lt t = true
            · rw [ite_eq_left h2] at h; cases h
            · rw [ite_eq_right h2] at h
              by_cases h3 : t.lt st.minTriggerFloor = true
              · rw [ite_eq_left h3] at h; cases h
              · rw [ite_eq_right h3] at h
                simp only [hi, Bool.not_false, Bool.true_or, ↓reduceIte] at h
                exact replayEventsWithObstacles_no_mod hs hi (some _) obs st st' rest h

private theorem evaluateLimitation_regime_immune_to_events {regime : PeriodRegime}
    (hs : regime.allowsSuspension = false) (hi : regime.allowsInterruption = false)
    {startDay : Ymd} {basePeriod : PeriodSpec}
    {longStop : Option LongStopConfig} {events : List LimitationEvent}
    {policy : HolidayPolicy} {sched : DaySchedule} {tail : Nat} {st st0 : PeriodState}
    (h0 : evaluateLimitation regime startDay basePeriod longStop [] policy sched tail = .determined st0)
    (h1 : evaluateLimitation regime startDay basePeriod longStop events policy sched tail = .determined st) :
    st = st0 := by
  unfold evaluateLimitation at h0 h1
  by_cases hv : (!startDay.valid) = true
  · rw [ite_eq_left hv] at h0; cases h0
  · rw [ite_eq_right hv] at h0 h1
    cases hcap : computeLongStopCap regime startDay longStop policy sched with
    | unknown r => rw [hcap] at h0; cases h0
    | determined capOpt =>
      rw [hcap] at h0 h1; dsimp only at h0 h1
      cases hraw : computeRawPeriodEnd startDay basePeriod .excludeStartDay sched with
      | unknown r => rw [hraw] at h0; cases h0
      | determined initUnadj =>
        rw [hraw] at h0 h1; dsimp only at h0 h1
        cases hadj : (match policy with
          | .noRollover => TimeOutcome.determined initUnadj
          | .rolloverToNextWorkday => adjustForHoliday sched initUnadj) with
        | unknown r => rw [hadj] at h0; cases h0
        | determined initRaw =>
          rw [hadj] at h0 h1; dsimp only at h0 h1
          simp only [replayEventsWithObstacles, List.reverse_nil, materializeObstacles,
            TimeOutcome.determined.injEq] at h0
          have heq := replayEventsWithObstacles_no_mod hs hi none [] _ st events h1
          rw [heq, h0]

/-- Exclusion periods (Civil Code Art. 199) are strictly invariant under all
suspension, interruption, and prohibited-alteration events. -/
theorem exclusion_immune_to_events {startDay : Ymd} {basePeriod : PeriodSpec}
    {longStop : Option LongStopConfig} {events : List LimitationEvent}
    {policy : HolidayPolicy} {sched : DaySchedule} {tail : Nat} {st st0 : PeriodState}
    (h0 : evaluateLimitation .exclusionPeriod startDay basePeriod longStop [] policy sched tail = .determined st0)
    (h1 : evaluateLimitation .exclusionPeriod startDay basePeriod longStop events policy sched tail = .determined st) :
    st = st0 :=
  evaluateLimitation_regime_immune_to_events rfl rfl h0 h1

/-- Long-stop limitation periods (Civil Code Art. 188(2) + SPC General Provisions Interp Art. 35(2))
are strictly invariant under all suspension, interruption, and prohibited-alteration events. -/
theorem longStop_immune_to_events {startDay : Ymd} {basePeriod : PeriodSpec}
    {longStop : Option LongStopConfig} {events : List LimitationEvent}
    {policy : HolidayPolicy} {sched : DaySchedule} {tail : Nat} {st st0 : PeriodState}
    (h0 : evaluateLimitation .longStopLimitation startDay basePeriod longStop [] policy sched tail = .determined st0)
    (h1 : evaluateLimitation .longStopLimitation startDay basePeriod longStop events policy sched tail = .determined st) :
    st = st0 :=
  evaluateLimitation_regime_immune_to_events rfl rfl h0 h1

/-- Exclusion periods (Civil Code Art. 199) ignore any `courtExtendedTo` date on their
outer cap (provided `ext` is a valid date). -/
theorem exclusion_ignores_courtExtension {startDay damageDay ext : Ymd} {dur : PeriodSpec}
    {policy : HolidayPolicy} {sched : DaySchedule}
    (hext : ext.valid = true) :
    computeLongStopCap .exclusionPeriod startDay
      (some { damageDay, duration := dur, courtExtendedTo := some ext }) policy sched =
    computeLongStopCap .exclusionPeriod startDay
      (some { damageDay, duration := dur, courtExtendedTo := none }) policy sched := by
  unfold computeLongStopCap
  dsimp only
  by_cases h1 : (!damageDay.valid) = true
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : startDay.lt damageDay = true
    · rw [ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right h2]
      cases hbc : computePeriodEnd damageDay dur .excludeStartDay policy sched with
      | unknown r => rfl
      | determined baseCap =>
        simp [hext]

/-- Prohibited limitation alteration agreements (Civil Code Art. 197) never change
the limitation period state. -/
theorem prohibited_alteration_leaves_state_unchanged {regime : PeriodRegime} {basePeriod : PeriodSpec}
    {tail : Nat} {policy : HolidayPolicy} {sched : DaySchedule} {st : PeriodState} {d : Ymd}
    (hv : d.valid = true) :
    stepLimitationEvent regime basePeriod tail policy sched st (.prohibitedLimitationAlteration d) =
      .determined st := by
  simp [stepLimitationEvent, hv]

/-- Suspension never shortens `rawExpiry` OR `effectiveExpiry`, and never alters `longStopExpiry`. -/
theorem suspension_never_shortens_and_preserves_longStop
    {regime : PeriodRegime} {basePeriod : PeriodSpec} {tail : Nat}
    {policy : HolidayPolicy} {sched : DaySchedule} {st st' : PeriodState}
    {obsStart obsEnd : Ymd} {g : Epistemic}
    (hrawV : st.rawExpiry.valid = true)
    (heffEq : st.effectiveExpiry = applyLongStopCap st.rawExpiry st.longStopExpiry)
    (hcapV : ∀ c, st.longStopExpiry = some c → c.valid = true)
    (h : stepLimitationEvent regime basePeriod tail policy sched st
      (.suspension obsStart obsEnd g) = .determined st') :
    st.rawExpiry.toOrdinal ≤ st'.rawExpiry.toOrdinal ∧
    st.effectiveExpiry.toOrdinal ≤ st'.effectiveExpiry.toOrdinal ∧
    st'.longStopExpiry = st.longStopExpiry := by
  simp only [stepLimitationEvent] at h
  unfold applyObstacleToState at h
  dsimp only at h
  by_cases h1 : (!obsStart.valid || !obsEnd.valid) = true
  · rw [ite_eq_left h1] at h; cases h
  · rw [ite_eq_right h1] at h
    by_cases h2 : obsEnd.lt obsStart = true
    · rw [ite_eq_left h2] at h; cases h
    · rw [ite_eq_right h2] at h
      by_cases h3 : (!regime.allowsSuspension) = true
      · rw [ite_eq_left h3] at h; cases h; exact ⟨Nat.le_refl _, Nat.le_refl _, rfl⟩
      · rw [ite_eq_right h3] at h
        by_cases h4 : (g == .refuted) = true
        · rw [ite_eq_left h4] at h; cases h; exact ⟨Nat.le_refl _, Nat.le_refl _, rfl⟩
        · rw [ite_eq_right h4] at h
          by_cases h5 : (tail == 0) = true
          · rw [ite_eq_left h5] at h; cases h
          · rw [ite_eq_right h5] at h
            cases hsub : suspensionTailStart? st.rawUnadjustedExpiry tail with
            | none => rw [hsub] at h; cases h
            | some tailStart =>
              rw [hsub] at h; dsimp only at h
              by_cases h6 : ((applyLongStopCap st.rawExpiry st.longStopExpiry).lt (maxYmd st.currentStart tailStart) ||
                  obsEnd.lt (maxYmd st.currentStart tailStart) ||
                  (applyLongStopCap st.rawExpiry st.longStopExpiry).lt obsStart) = true
              · rw [ite_eq_left h6] at h; cases h; exact ⟨Nat.le_refl _, Nat.le_refl _, rfl⟩
              · rw [ite_eq_right h6] at h
                by_cases h7 : (g == .unverified) = true
                · rw [ite_eq_left h7] at h; cases h
                · rw [ite_eq_right h7] at h
                  cases hraw : computeRawPeriodEnd obsEnd (.months tail) .excludeStartDay sched with
                  | unknown r => rw [hraw] at h; cases h
                  | determined extUnadj =>
                    rw [hraw] at h; dsimp only at h
                    cases hadj : (match policy with
                      | .noRollover => TimeOutcome.determined extUnadj
                      | .rolloverToNextWorkday => adjustForHoliday sched extUnadj) with
                    | unknown r => rw [hadj] at h; cases h
                    | determined extAdj =>
                      rw [hadj] at h; dsimp only at h; cases h
                      have hextV : extAdj.valid = true := by
                        cases policy with
                        | noRollover => cases hadj; exact computeRawPeriodEnd_valid hraw
                        | rolloverToNextWorkday => exact (adjustForHoliday_sound hadj).2.1
                      have hmonoRaw : st.rawExpiry.toOrdinal ≤ (maxYmd st.rawExpiry extAdj).toOrdinal :=
                        maxYmd_ge_left hrawV hextV
                      have hnewRawV : (maxYmd st.rawExpiry extAdj).valid = true := by
                        unfold maxYmd; split
                        · exact hextV
                        · exact hrawV
                      refine ⟨hmonoRaw, ?_, rfl⟩
                      rw [heffEq]
                      cases hls : st.longStopExpiry with
                      | none => simp only [applyLongStopCap]; exact hmonoRaw
                      | some c =>
                        simp only [applyLongStopCap]
                        exact minYmd_mono_left hrawV hnewRawV (hcapV c hls) hmonoRaw

/-- A late interruption occurring strictly after `effectiveExpiry` has no restarting effect. -/
theorem late_interruption_is_noop
    {regime : PeriodRegime} {basePeriod : PeriodSpec} {tail : Nat}
    {policy : HolidayPolicy} {sched : DaySchedule} {st : PeriodState}
    {triggerDay restartDay : Ymd} {g : Epistemic} {clk : Option (Nat × Nat)}
    (htv : triggerDay.valid = true) (hrv : restartDay.valid = true)
    (hord : restartDay.lt triggerDay = false)
    (hstart : triggerDay.lt st.minTriggerFloor = false)
    (hlate : st.effectiveExpiry.lt triggerDay = true) :
    stepLimitationEvent regime basePeriod tail policy sched st
      (.interruption triggerDay restartDay g clk) = .determined st := by
  simp only [stepLimitationEvent, htv, hrv, Bool.not_true, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte, hord, hstart]
  by_cases h1 : (!regime.allowsInterruption) = true
  · rw [ite_eq_left h1]
  · rw [ite_eq_right h1]
    by_cases h2 : (g == .refuted) = true
    · rw [ite_eq_left h2]
    · rw [ite_eq_right h2]
      simp [interruptionTimeliness, hlate]

private theorem applyObstacleToState_invariants
    {regime : PeriodRegime} {tail : Nat} {policy : HolidayPolicy} {sched : DaySchedule}
    {st st1 : PeriodState} {obs : RecordedObstacle}
    (hrawV : st.rawExpiry.valid = true)
    (hcap : ∀ c, st.longStopExpiry = some c → c.valid = true ∧ st.effectiveExpiry.toOrdinal ≤ c.toOrdinal)
    (h : applyObstacleToState regime tail policy sched st obs = .determined st1) :
    st1.longStopExpiry = st.longStopExpiry ∧ st1.rawExpiry.valid = true ∧
    (∀ c, st1.longStopExpiry = some c → c.valid = true ∧ st1.effectiveExpiry.toOrdinal ≤ c.toOrdinal) := by
  unfold applyObstacleToState at h
  by_cases h1 : (!obs.obstacleStart.valid || !obs.obstacleEnd.valid) = true
  · rw [ite_eq_left h1] at h; cases h
  · rw [ite_eq_right h1] at h
    by_cases h2 : obs.obstacleEnd.lt obs.obstacleStart = true
    · rw [ite_eq_left h2] at h; cases h
    · rw [ite_eq_right h2] at h
      by_cases h3 : (!regime.allowsSuspension) = true
      · rw [ite_eq_left h3] at h; cases h; exact ⟨rfl, hrawV, hcap⟩
      · rw [ite_eq_right h3] at h
        by_cases h4 : (obs.statutoryGround == .refuted) = true
        · rw [ite_eq_left h4] at h; cases h; exact ⟨rfl, hrawV, hcap⟩
        · rw [ite_eq_right h4] at h
          by_cases h5 : (tail == 0) = true
          · rw [ite_eq_left h5] at h; cases h
          · rw [ite_eq_right h5] at h
            cases hsub : suspensionTailStart? st.rawUnadjustedExpiry tail with
            | none => rw [hsub] at h; cases h
            | some ts =>
              rw [hsub] at h; dsimp only at h
              by_cases h6 : ((applyLongStopCap st.rawExpiry st.longStopExpiry).lt (maxYmd st.currentStart ts) ||
                  obs.obstacleEnd.lt (maxYmd st.currentStart ts) ||
                  (applyLongStopCap st.rawExpiry st.longStopExpiry).lt obs.obstacleStart) = true
              · rw [ite_eq_left h6] at h; cases h; exact ⟨rfl, hrawV, hcap⟩
              · rw [ite_eq_right h6] at h
                by_cases h7 : (obs.statutoryGround == .unverified) = true
                · rw [ite_eq_left h7] at h; cases h
                · rw [ite_eq_right h7] at h
                  cases hraw : computeRawPeriodEnd obs.obstacleEnd (.months tail) .excludeStartDay sched with
                  | unknown r => rw [hraw] at h; cases h
                  | determined extUnadj =>
                    rw [hraw] at h; dsimp only at h
                    cases hadj : (match policy with
                      | .noRollover => TimeOutcome.determined extUnadj
                      | .rolloverToNextWorkday => adjustForHoliday sched extUnadj) with
                    | unknown r => rw [hadj] at h; cases h
                    | determined extAdj =>
                      rw [hadj] at h; dsimp only at h; cases h
                      have hextV : extAdj.valid = true := by
                        cases policy with
                        | noRollover => cases hadj; exact computeRawPeriodEnd_valid hraw
                        | rolloverToNextWorkday => exact (adjustForHoliday_sound hadj).2.1
                      have hmV : (maxYmd st.rawExpiry extAdj).valid = true := by
                        unfold maxYmd; split
                        · exact hextV
                        · exact hrawV
                      refine ⟨rfl, hmV, ?_⟩
                      intro c hc
                      have ⟨hcv, _⟩ := hcap c hc
                      refine ⟨hcv, ?_⟩
                      unfold applyLongStopCap
                      rw [hc]
                      exact minYmd_le_right hmV hcv

private theorem materializeObstacles_invariants
    (regime : PeriodRegime) (tail : Nat) (policy : HolidayPolicy) (sched : DaySchedule) :
    ∀ (st st' : PeriodState) (obs : List RecordedObstacle),
      st.rawExpiry.valid = true →
      (∀ c, st.longStopExpiry = some c → c.valid = true ∧ st.effectiveExpiry.toOrdinal ≤ c.toOrdinal) →
      materializeObstacles regime tail policy sched st obs = .determined st' →
      st'.longStopExpiry = st.longStopExpiry ∧ st'.rawExpiry.valid = true ∧
      (∀ c, st'.longStopExpiry = some c → c.valid = true ∧ st'.effectiveExpiry.toOrdinal ≤ c.toOrdinal)
  | st, st', [], hrawV, hcap, h => by
    simp only [materializeObstacles, TimeOutcome.determined.injEq] at h
    subst h; exact ⟨rfl, hrawV, hcap⟩
  | st, st', o :: rest, hrawV, hcap, h => by
    unfold materializeObstacles at h
    cases ha : applyObstacleToState regime tail policy sched st o with
    | unknown r => rw [ha] at h; cases h
    | determined st1 =>
      rw [ha] at h
      have ⟨hls1, hrv1, hcap1⟩ := applyObstacleToState_invariants hrawV hcap ha
      have ⟨hls2, hrv2, hcap2⟩ := materializeObstacles_invariants regime tail policy sched st1 st' rest hrv1 hcap1 h
      exact ⟨hls2.trans hls1, hrv2, hcap2⟩

/-- Every standalone `stepLimitationEvent` preserves `longStopExpiry` verbatim. -/
theorem stepLimitationEvent_preserves_longStop
    {regime : PeriodRegime} {basePeriod : PeriodSpec} {tail : Nat}
    {policy : HolidayPolicy} {sched : DaySchedule} {st st' : PeriodState} {ev : LimitationEvent}
    (h : stepLimitationEvent regime basePeriod tail policy sched st ev = .determined st') :
    st'.longStopExpiry = st.longStopExpiry := by
  cases ev with
  | prohibitedLimitationAlteration d =>
    simp only [stepLimitationEvent] at h
    by_cases h1 : (!d.valid) = true
    · rw [ite_eq_left h1] at h; cases h
    · rw [ite_eq_right h1] at h; cases h; rfl
  | suspension s e g =>
    simp only [stepLimitationEvent] at h
    unfold applyObstacleToState at h; dsimp only at h
    by_cases h1 : (!s.valid || !e.valid) = true
    · rw [ite_eq_left h1] at h; cases h
    · rw [ite_eq_right h1] at h
      by_cases h2 : e.lt s = true
      · rw [ite_eq_left h2] at h; cases h
      · rw [ite_eq_right h2] at h
        by_cases h3 : (!regime.allowsSuspension) = true
        · rw [ite_eq_left h3] at h; cases h; rfl
        · rw [ite_eq_right h3] at h
          by_cases h4 : (g == .refuted) = true
          · rw [ite_eq_left h4] at h; cases h; rfl
          · rw [ite_eq_right h4] at h
            by_cases h5 : (tail == 0) = true
            · rw [ite_eq_left h5] at h; cases h
            · rw [ite_eq_right h5] at h
              cases hsub : suspensionTailStart? st.rawUnadjustedExpiry tail with
              | none => rw [hsub] at h; cases h
              | some ts =>
                rw [hsub] at h; dsimp only at h
                by_cases h6 : ((applyLongStopCap st.rawExpiry st.longStopExpiry).lt (maxYmd st.currentStart ts) ||
                    e.lt (maxYmd st.currentStart ts) ||
                    (applyLongStopCap st.rawExpiry st.longStopExpiry).lt s) = true
                · rw [ite_eq_left h6] at h; cases h; rfl
                · rw [ite_eq_right h6] at h
                  by_cases h7 : (g == .unverified) = true
                  · rw [ite_eq_left h7] at h; cases h
                  · rw [ite_eq_right h7] at h
                    cases hraw : computeRawPeriodEnd e (.months tail) .excludeStartDay sched with
                    | unknown r => rw [hraw] at h; cases h
                    | determined eu =>
                      rw [hraw] at h; dsimp only at h
                      cases hadj : (match policy with
                        | .noRollover => TimeOutcome.determined eu
                        | .rolloverToNextWorkday => adjustForHoliday sched eu) with
                      | unknown r => rw [hadj] at h; cases h
                      | determined ea => rw [hadj] at h; dsimp only at h; cases h; rfl
  | interruption t r g clk =>
    simp only [stepLimitationEvent] at h
    by_cases h1 : (!t.valid || !r.valid) = true
    · rw [ite_eq_left h1] at h; cases h
    · rw [ite_eq_right h1] at h
      by_cases h2 : r.lt t = true
      · rw [ite_eq_left h2] at h; cases h
      · rw [ite_eq_right h2] at h
        by_cases h3 : t.lt st.minTriggerFloor = true
        · rw [ite_eq_left h3] at h; cases h
        · rw [ite_eq_right h3] at h
          by_cases h4 : (!regime.allowsInterruption) = true
          · rw [ite_eq_left h4] at h; cases h; rfl
          · rw [ite_eq_right h4] at h
            by_cases h5 : (g == .refuted) = true
            · rw [ite_eq_left h5] at h; cases h; rfl
            · rw [ite_eq_right h5] at h
              cases htim : interruptionTimeliness st.effectiveExpiry t clk with
              | unknown err => rw [htim] at h; cases h
              | determined ok =>
                rw [htim] at h
                cases ok with
                | false => cases h; rfl
                | true =>
                  dsimp only at h
                  by_cases h7 : (g == .unverified) = true
                  · rw [ite_eq_left h7] at h; cases h
                  · rw [ite_eq_right h7] at h
                    cases hraw : computeRawPeriodEnd (maxYmd st.currentStart r) basePeriod .excludeStartDay sched with
                    | unknown err => rw [hraw] at h; cases h
                    | determined nu =>
                      rw [hraw] at h; dsimp only at h
                      cases hadj : (match policy with
                        | .noRollover => TimeOutcome.determined nu
                        | .rolloverToNextWorkday => adjustForHoliday sched nu) with
                      | unknown err => rw [hadj] at h; cases h
                      | determined na => rw [hadj] at h; dsimp only at h; cases h; rfl

private theorem replayEventsWithObstacles_preserves_longStop_and_cap
    (regime : PeriodRegime) (basePeriod : PeriodSpec)
    (tail : Nat) (policy : HolidayPolicy) (sched : DaySchedule) :
    ∀ (prev : Option Ymd) (obs : List RecordedObstacle) (st st' : PeriodState)
      (evs : List LimitationEvent),
      st.rawExpiry.valid = true →
      (∀ c, st.longStopExpiry = some c → c.valid = true ∧ st.effectiveExpiry.toOrdinal ≤ c.toOrdinal) →
      replayEventsWithObstacles regime basePeriod tail policy sched prev obs st evs = .determined st' →
      st'.longStopExpiry = st.longStopExpiry ∧
      (∀ c, st'.longStopExpiry = some c → st'.effectiveExpiry.toOrdinal ≤ c.toOrdinal)
  | _, obs, st, st', [], hrawV, hcap, h => by
    have ⟨hls, _, hcap'⟩ := materializeObstacles_invariants regime tail policy sched st st' obs.reverse hrawV hcap h
    exact ⟨hls, fun c hc => (hcap' c hc).2⟩
  | prev, obs, st, st', ev :: rest, hrawV, hcap, h => by
    unfold replayEventsWithObstacles at h
    dsimp only at h
    by_cases hanc : (!ev.anchorDay.valid) = true
    · rw [ite_eq_left hanc] at h; cases h
    · rw [ite_eq_right hanc] at h
      by_cases hord : (!(anchorOrderOk prev ev.anchorDay)) = true
      · rw [ite_eq_left hord] at h; cases h
      · rw [ite_eq_right hord] at h
        cases ev with
        | prohibitedLimitationAlteration d =>
          dsimp only at h
          exact replayEventsWithObstacles_preserves_longStop_and_cap regime basePeriod tail policy sched
            (some _) obs st st' rest hrawV hcap h
        | suspension s e g =>
          dsimp only at h
          by_cases h1 : (!e.valid) = true
          · rw [ite_eq_left h1] at h; cases h
          · rw [ite_eq_right h1] at h
            by_cases h2 : e.lt s = true
            · rw [ite_eq_left h2] at h; cases h
            · rw [ite_eq_right h2] at h
              exact replayEventsWithObstacles_preserves_longStop_and_cap regime basePeriod tail policy sched
                (some _) (_ :: obs) st st' rest hrawV hcap h
        | interruption t r g clk =>
          dsimp only at h
          by_cases h1 : (!r.valid) = true
          · rw [ite_eq_left h1] at h; cases h
          · rw [ite_eq_right h1] at h
            by_cases h2 : r.lt t = true
            · rw [ite_eq_left h2] at h; cases h
            · rw [ite_eq_right h2] at h
              by_cases h3 : t.lt st.minTriggerFloor = true
              · rw [ite_eq_left h3] at h; cases h
              · rw [ite_eq_right h3] at h
                by_cases h4 : (!regime.allowsInterruption || g == .refuted) = true
                · rw [ite_eq_left h4] at h
                  exact replayEventsWithObstacles_preserves_longStop_and_cap regime basePeriod tail policy sched
                    (some _) obs st st' rest hrawV hcap h
                · rw [ite_eq_right h4] at h
                  cases hpre : (if t.lt st.effectiveExpiry then TimeOutcome.determined st
                    else materializeObstacles regime tail policy sched st obs.reverse) with
                  | unknown err => rw [hpre] at h; cases h
                  | determined stPre =>
                    rw [hpre] at h; dsimp only at h
                    have ⟨hlsPre, hrvPre, hcapPre⟩ :
                        stPre.longStopExpiry = st.longStopExpiry ∧ stPre.rawExpiry.valid = true ∧
                        (∀ c, stPre.longStopExpiry = some c → c.valid = true ∧ stPre.effectiveExpiry.toOrdinal ≤ c.toOrdinal) := by
                      by_cases hlt : t.lt st.effectiveExpiry = true
                      · rw [ite_eq_left hlt] at hpre; cases hpre; exact ⟨rfl, hrawV, hcap⟩
                      · rw [ite_eq_right hlt] at hpre
                        exact materializeObstacles_invariants regime tail policy sched st stPre obs.reverse hrawV hcap hpre
                    cases htim : interruptionTimeliness stPre.effectiveExpiry t clk with
                    | unknown err => rw [htim] at h; cases h
                    | determined ok =>
                      rw [htim] at h
                      cases ok with
                      | false =>
                        dsimp only at h
                        have ⟨hls2, hcap2⟩ := replayEventsWithObstacles_preserves_longStop_and_cap regime basePeriod tail policy sched
                          (some _) [] stPre st' rest hrvPre hcapPre h
                        exact ⟨hls2.trans hlsPre, hcap2⟩
                      | true =>
                        dsimp only at h
                        by_cases h7 : (g == .unverified) = true
                        · rw [ite_eq_left h7] at h; cases h
                        · rw [ite_eq_right h7] at h
                          cases hraw : computeRawPeriodEnd (maxYmd st.currentStart r) basePeriod .excludeStartDay sched with
                          | unknown err => rw [hraw] at h; cases h
                          | determined nu =>
                            rw [hraw] at h; dsimp only at h
                            cases hadj : (match policy with
                              | .noRollover => TimeOutcome.determined nu
                              | .rolloverToNextWorkday => adjustForHoliday sched nu) with
                            | unknown err => rw [hadj] at h; cases h
                            | determined na =>
                              rw [hadj] at h; dsimp only at h
                              have hnaV : na.valid = true := by
                                cases policy with
                                | noRollover => cases hadj; exact computeRawPeriodEnd_valid hraw
                                | rolloverToNextWorkday => exact (adjustForHoliday_sound hadj).2.1
                              have hcapNext : ∀ c, st.longStopExpiry = some c →
                                  c.valid = true ∧ (applyLongStopCap na st.longStopExpiry).toOrdinal ≤ c.toOrdinal := by
                                intro c hc
                                have ⟨hcv, _⟩ := hcap c hc
                                refine ⟨hcv, ?_⟩
                                unfold applyLongStopCap; rw [hc]
                                exact minYmd_le_right hnaV hcv
                              let stNext : PeriodState := {
                                st with
                                minTriggerFloor := maxYmd st.minTriggerFloor t
                                currentStart := maxYmd st.currentStart r
                                rawUnadjustedExpiry := nu
                                rawExpiry := na
                                effectiveExpiry := applyLongStopCap na st.longStopExpiry
                                suspensionAppliedCount := 0
                                interruptionAppliedCount := st.interruptionAppliedCount + 1
                              }
                              exact replayEventsWithObstacles_preserves_longStop_and_cap regime basePeriod tail policy sched
                                (some _) _ stNext st' rest hnaV hcapNext h

/-- Universal long-stop ceiling theorem: whenever `evaluateLimitation` produces a state `st`
with an active `longStopExpiry = some cap`, the effective expiry can never exceed `cap`
regardless of how many suspensions or interruptions occur. -/
theorem evaluateLimitation_bounded_by_longStop
    {regime : PeriodRegime} {startDay : Ymd} {basePeriod : PeriodSpec}
    {longStop : Option LongStopConfig} {events : List LimitationEvent}
    {policy : HolidayPolicy} {sched : DaySchedule} {tail : Nat}
    {st : PeriodState} {cap : Ymd}
    (h : evaluateLimitation regime startDay basePeriod longStop events policy sched tail = .determined st)
    (hcap : st.longStopExpiry = some cap) :
    st.effectiveExpiry.toOrdinal ≤ cap.toOrdinal := by
  unfold evaluateLimitation at h
  by_cases hv : (!startDay.valid) = true
  · rw [ite_eq_left hv] at h; cases h
  · rw [ite_eq_right hv] at h
    cases hls : computeLongStopCap regime startDay longStop policy sched with
    | unknown r => rw [hls] at h; cases h
    | determined capOpt =>
      rw [hls] at h; dsimp only at h
      have hcapValid := computeLongStopCap_valid hls
      cases hraw : computeRawPeriodEnd startDay basePeriod .excludeStartDay sched with
      | unknown r => rw [hraw] at h; cases h
      | determined initUnadj =>
        rw [hraw] at h; dsimp only at h
        cases hadj : (match policy with
          | .noRollover => TimeOutcome.determined initUnadj
          | .rolloverToNextWorkday => adjustForHoliday sched initUnadj) with
        | unknown r => rw [hadj] at h; cases h
        | determined initRaw =>
          rw [hadj] at h; dsimp only at h
          have hinitV : initRaw.valid = true := by
            cases policy with
            | noRollover => cases hadj; exact computeRawPeriodEnd_valid hraw
            | rolloverToNextWorkday => exact (adjustForHoliday_sound hadj).2.1
          by_cases hextReg : regime.allowsCourtExtension = true
          · rw [ite_eq_left hextReg] at h
            cases capOpt with
            | none =>
              dsimp only at h
              have ⟨hlsEq, _⟩ := replayEventsWithObstacles_preserves_longStop_and_cap
                regime basePeriod tail policy sched none [] _ st events hinitV
                (fun c hc => by cases hc) h
              rw [hlsEq] at hcap; cases hcap
            | some extCap =>
              dsimp only at h
              have hextV := hcapValid extCap rfl
              have hraw0V : (maxYmd initRaw extCap).valid = true := by
                unfold maxYmd; split
                · exact hextV
                · exact hinitV
              have hcap0 : ∀ c, some extCap = some c → c.valid = true ∧ extCap.toOrdinal ≤ c.toOrdinal := by
                intro c hc; cases hc; exact ⟨hextV, Nat.le_refl _⟩
              have ⟨_, hbound⟩ := replayEventsWithObstacles_preserves_longStop_and_cap
                regime basePeriod tail policy sched none [] _ st events hraw0V hcap0 h
              exact hbound cap hcap
          · rw [ite_eq_right hextReg] at h
            dsimp only at h
            have hcap0 : ∀ c, capOpt = some c → c.valid = true ∧
                (applyLongStopCap initRaw capOpt).toOrdinal ≤ c.toOrdinal := by
              intro c hc
              have hcv := hcapValid c hc
              refine ⟨hcv, ?_⟩
              simp only [applyLongStopCap, hc]
              exact minYmd_le_right hinitV hcv
            have ⟨_, hbound⟩ := replayEventsWithObstacles_preserves_longStop_and_cap
              regime basePeriod tail policy sched none [] _ st events hinitV hcap0 h
            exact hbound cap hcap

/-- Any action strictly after `st.effectiveExpiry` (on a well-formed `PeriodState` with
`anchorFloor ≤ currentStart ≤ actionDay` and `anchorFloor ≤ effectiveExpiry`) is
deterministically `.expired` — including when an outer 20-year long-stop ceiling expired
prior to discovery (`effectiveExpiry < currentStart ≤ actionDay`). -/
theorem checkLimitationStatus_after_expiry {st : PeriodState} {actionDay : Ymd}
    {clock : Option (Nat × Nat)}
    (hf : st.anchorFloor.valid = true) (hs : st.currentStart.valid = true)
    (he : st.effectiveExpiry.valid = true) (ha : actionDay.valid = true)
    (hef : st.effectiveExpiry.lt st.anchorFloor = false)
    (hsf : st.currentStart.lt st.anchorFloor = false)
    (hge : actionDay.lt st.currentStart = false)
    (hlate : st.effectiveExpiry.lt actionDay = true) :
    checkLimitationStatus st actionDay clock = .determined .expired := by
  simp [checkLimitationStatus, hf, hs, he, ha, hef, hsf, hge, hlate]

end CnLaw.TimePeriod
