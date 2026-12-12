import CnLaw.Generated.Social.LaborContractLaw

/-!
Numerical screens for Articles 68 and 72 of the Labor Contract Law (2012 amendment).
The output does not establish an employment relationship, classify the arrangement, or
decide whether remuneration is primarily hourly (the rest of Article 68).
-/
namespace CnLaw.Semantics.NonFullTimeWork

open CnLaw.Generated.LaborContractLaw

def workTimeProvision : Loc := ⟨sec_68, "1", some 0⟩
def hourlyWageProvision : Loc := ⟨sec_72, "1", some 0⟩
def paymentCycleProvision : Loc := ⟨sec_72, "2", some 1⟩

theorem provisions_in_force :
    workTimeProvision.inForce = true ∧ hourlyWageProvision.inForce = true ∧
      paymentCycleProvision.inForce = true := by decide

/-- Only the result of the individual numerical comparison. -/
inductive Check where
  | pending
  | meets
  | outside
  deriving DecidableEq, Repr

/-- Same-employer minutes and the day count for the factually and legally
established averaging basis. No averaging window or denominator is presumed. -/
structure DailyWork where
  minutes : Nat
  countedDays : Nat

/-- Article 68's ordinary daily average, not a cap on each individual day.
Multiplication preserves a fractional minute above the line. An empty
denominator or more minutes than the counted days can contain is not evidence. -/
def checkDaily (facts : Option DailyWork) : Check :=
  match facts with
  | none => .pending
  | some ⟨minutes, days⟩ =>
    if days = 0 ∨ 1440 * days < minutes then .pending
    else if minutes ≤ 240 * days then .meets else .outside

/-- Article 68's cumulative total in one verified week for this employer.
A total longer than the entire week is inconsistent input. -/
def checkWeekly (minutes : Option Nat) : Check :=
  match minutes with
  | none => .pending
  | some n => if 10080 < n then .pending else if n ≤ 1440 then .meets else .outside

/-- Article 72(1). Compare exact fen per hour, after verification of the
applicable locality, effective period, and comparable wage components.
An absent or zero benchmark is not accepted as an applicable minimum. -/
def checkHourlyWage (rate localMinimum : Option Nat) : Check :=
  match rate, localMinimum with
  | some r, some m => if m = 0 then .pending else if m ≤ r then .meets else .outside
  | _, _ => .pending

/-- Article 72(2). Input is the verified duration of the entire settlement-and-payment
cycle in days. Paying on settlement day does not make the cycle zero days. -/
def checkPaymentCycle (days : Option Nat) : Check :=
  match days with
  | none => .pending
  | some n => if n ≤ 15 then .meets else .outside

/-- Article 72 inputs for a screen whose applicability has been checked.
Unverified rates, minimums and settlement-and-payment cycles remain absent. -/
structure PayFacts where
  hourlyRateFen : Option Nat := none
  localMinimumHourlyFen : Option Nat := none
  paymentCycleDays : Option Nat := none

/-- Evidence for one worker and one verified employer. Hours from other
employers are not included. Assess other employers separately. -/
structure EmployerFacts where
  daily : Option DailyWork := none
  weeklyMinutes : Option Nat := none
  /-- None if Article 72's application to the arrangement is not established. -/
  pay : Option PayFacts := none

structure Checks where
  daily : Check
  weekly : Check
  hourlyWage : Check
  paymentCycle : Check
  deriving DecidableEq, Repr

/-- If the employer or common attribution is unverified, pass none.
Otherwise only the checks with insufficient or inconsistent evidence are pending. -/
def assess (facts : Option EmployerFacts) : Checks :=
  let facts := facts.getD {}
  let pay := facts.pay.getD {}
  ⟨checkDaily facts.daily, checkWeekly facts.weeklyMinutes,
    checkHourlyWage pay.hourlyRateFen pay.localMinimumHourlyFen,
    checkPaymentCycle pay.paymentCycleDays⟩

theorem daily_pending_iff (facts : Option DailyWork) :
    checkDaily facts = .pending ↔
      facts = none ∨ ∃ minutes days, facts = some ⟨minutes, days⟩ ∧
        (days = 0 ∨ 1440 * days < minutes) := by
  cases facts with
  | none => simp [checkDaily]
  | some f =>
    rcases f with ⟨minutes, days⟩
    by_cases h : days = 0 ∨ 1440 * days < minutes
    · simpa [checkDaily, h] using
        (show ∃ m d, (minutes = m ∧ days = d) ∧ (d = 0 ∨ 1440 * d < m)
          from ⟨minutes, days, ⟨rfl, rfl⟩, h⟩)
    · by_cases h' : minutes ≤ 240 * days <;> simp [checkDaily, h, h'] <;> omega

theorem daily_threshold (minutes days : Nat) :
    (checkDaily (some ⟨minutes, days⟩) = .meets ↔
      0 < days ∧ minutes ≤ 240 * days) ∧
    (checkDaily (some ⟨minutes, days⟩) = .outside ↔
      0 < days ∧ 240 * days < minutes ∧ minutes ≤ 1440 * days) := by
  by_cases h : days = 0 ∨ 1440 * days < minutes <;>
    by_cases h' : minutes ≤ 240 * days <;> simp [checkDaily, h, h'] <;> omega

theorem daily_boundary (days : Nat) (h : 0 < days) :
    checkDaily (some ⟨240 * days, days⟩) = .meets ∧
      checkDaily (some ⟨240 * days + 1, days⟩) = .outside := by
  exact ⟨(daily_threshold _ _).1.mpr ⟨h, by omega⟩,
    (daily_threshold _ _).2.mpr ⟨h, by omega, by omega⟩⟩

theorem weekly_pending_iff (minutes : Option Nat) :
    checkWeekly minutes = .pending ↔
      minutes = none ∨ ∃ n, minutes = some n ∧ 10080 < n := by
  cases minutes with
  | none => simp [checkWeekly]
  | some n =>
    by_cases h : 10080 < n <;> by_cases h' : n ≤ 1440 <;> simp [checkWeekly, h, h']

theorem weekly_threshold (minutes : Nat) :
    (checkWeekly (some minutes) = .meets ↔ minutes ≤ 1440) ∧
    (checkWeekly (some minutes) = .outside ↔ 1440 < minutes ∧ minutes ≤ 10080) := by
  by_cases h : 10080 < minutes <;>
    by_cases h' : minutes ≤ 1440 <;> simp [checkWeekly, h, h'] <;> omega

theorem hourly_wage_pending_iff (rate localMinimum : Option Nat) :
    checkHourlyWage rate localMinimum = .pending ↔
      rate = none ∨ localMinimum = none ∨ localMinimum = some 0 := by
  cases rate <;> cases localMinimum <;> simp [checkHourlyWage]
  rename_i r m
  by_cases h : m = 0 <;> by_cases h' : m ≤ r <;> simp [h, h']

theorem hourly_wage_threshold (rate localMinimum : Nat) :
    (checkHourlyWage (some rate) (some localMinimum) = .meets ↔
      0 < localMinimum ∧ localMinimum ≤ rate) ∧
    (checkHourlyWage (some rate) (some localMinimum) = .outside ↔
      0 < localMinimum ∧ rate < localMinimum) := by
  by_cases h : localMinimum = 0 <;>
    by_cases h' : localMinimum ≤ rate <;> simp [checkHourlyWage, h, h'] <;> omega

theorem hourly_wage_boundary (localMinimum : Nat) (h : 0 < localMinimum) :
    checkHourlyWage (some localMinimum) (some localMinimum) = .meets ∧
    checkHourlyWage (some (localMinimum - 1)) (some localMinimum) = .outside := by
  exact ⟨(hourly_wage_threshold _ _).1.mpr ⟨h, by omega⟩,
    (hourly_wage_threshold _ _).2.mpr ⟨h, by omega⟩⟩

theorem payment_cycle_pending_iff (days : Option Nat) :
    checkPaymentCycle days = .pending ↔ days = none := by
  cases days with
  | none => simp [checkPaymentCycle]
  | some n => by_cases h : n ≤ 15 <;> simp [checkPaymentCycle, h]

theorem payment_cycle_threshold (days : Nat) :
    (checkPaymentCycle (some days) = .meets ↔ days ≤ 15) ∧
    (checkPaymentCycle (some days) = .outside ↔ 15 < days) := by
  by_cases h : days ≤ 15 <;> simp [checkPaymentCycle, h] <;> omega

theorem employer_pending :
    assess none = ⟨.pending, .pending, .pending, .pending⟩ := rfl

theorem pay_scope_pending (daily : Option DailyWork) (weekly : Option Nat) :
    assess (some { daily := daily, weeklyMinutes := weekly }) =
      ⟨checkDaily daily, checkWeekly weekly, .pending, .pending⟩ := rfl

theorem weekly_boundary :
    checkWeekly (some (24 * 60)) = .meets ∧
      checkWeekly (some (24 * 60 + 1)) = .outside := by decide

theorem payment_cycle_boundary :
    checkPaymentCycle (some 15) = .meets ∧ checkPaymentCycle (some 16) = .outside := by decide

/-- Crossing the weekly limit by a minute need not cross the ordinary daily
average. The wage and payment-cycle comparisons also remain independent. -/
theorem independent_checks_example :
    assess (some {
      daily := some ⟨1441, 7⟩
      weeklyMinutes := some 1441
      pay := some { hourlyRateFen := some 2500, localMinimumHourlyFen := some 2500 } }) =
      ⟨.meets, .outside, .meets, .pending⟩ ∧
    assess (some {
      weeklyMinutes := some 1440
      pay := some {
        hourlyRateFen := some 2499
        localMinimumHourlyFen := some 2500
        paymentCycleDays := some 16 } }) =
      ⟨.pending, .meets, .outside, .outside⟩ := by decide

end CnLaw.Semantics.NonFullTimeWork
