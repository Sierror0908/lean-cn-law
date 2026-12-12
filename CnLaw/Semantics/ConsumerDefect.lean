import Std.Time.Date.PlainDate

/-! Consumer Rights Protection Law (2013 amendment), Arts. 2 and 23(3).
One operator-supplied item or service. Art. 62 analogies are outside this model.
Dates follow the Gregorian convention of InsolvencySetoff.filingLimit. -/
namespace CnLaw.Semantics.ConsumerDefect
open Std.Time

/-- External classification under the open lists in Art. 23(3). -/
inductive Subject where
  | durableGoods | coveredService | outside
  deriving DecidableEq, Repr

structure Facts where
  personalConsumption : Bool
  subject : Subject
  defectDisputed : Bool
  deriving Repr

def eligible (f : Facts) : Prop :=
  f.personalConsumption = true ∧ f.subject ≠ .outside ∧ f.defectDisputed = true

instance (f : Facts) : Decidable (eligible f) := by unfold eligible; infer_instance

/-- Local civil days as integer epoch days. Extension is the independently
established adjustment in days, zero if none. -/
def lastDay (accepted : PlainDate) (extensionDays : Nat) : Int :=
  (accepted.addMonthsClip 6).toEpochDay.val + extensionDays

/-- No constructor decides whether the alleged defect exists. -/
inductive Allocation where
  | operator | noShiftUnder23 | unresolved
  deriving DecidableEq, Repr

/-- Same-day discovery presupposes acceptance first. If that order is
uncertain, supply no discovery date. Filing is optional procedural context. -/
def allocate (f : Facts) (accepted : PlainDate) (discovered : Option Int)
    (adjustment : Option Nat) (_filed : Option Int) : Allocation :=
  if eligible f then
    match discovered, adjustment with
    | some d, some n =>
      if d < accepted.toEpochDay.val then .unresolved
      else if d ≤ lastDay accepted n then .operator else .noShiftUnder23
    | _, _ => .unresolved
  else .noShiftUnder23

theorem operator_iff (f : Facts) (a : PlainDate) (d : Int) (n : Nat) (filed : Option Int) :
    allocate f a (some d) (some n) filed = .operator ↔
      (f.personalConsumption = true ∧ f.subject ≠ .outside ∧ f.defectDisputed = true) ∧
      a.toEpochDay.val ≤ d ∧ d ≤ lastDay a n := by
  simp only [← eligible.eq_def, allocate]
  by_cases h : eligible f <;> by_cases he : d < a.toEpochDay.val <;>
    by_cases hl : d ≤ lastDay a n <;> simp [h, he, hl] <;> omega

theorem filing_independent (f : Facts) (a : PlainDate) (d : Option Int) (n : Option Nat)
    (first later : Option Int) :
    allocate f a d n first = allocate f a d n later := rfl

theorem excluded (f : Facts) (h : ¬ eligible f) (a : PlainDate)
    (d filed : Option Int) (n : Option Nat) :
    allocate f a d n filed = .noShiftUnder23 := by simp [allocate, h]

theorem incomplete (f : Facts) (h : eligible f) (a : PlainDate)
    (d filed : Option Int) (n : Option Nat) (missing : d = none ∨ n = none) :
    allocate f a d n filed = .unresolved := by
  rcases missing with rfl | rfl
  · simp [allocate, h]
  · cases d <;> simp [allocate, h]

theorem reversed_dates (f : Facts) (h : eligible f) (a : PlainDate)
    (d : Int) (n : Nat) (filed : Option Int) (early : d < a.toEpochDay.val) :
    allocate f a (some d) (some n) filed = .unresolved := by simp [allocate, h, early]

theorem late_discovery (f : Facts) (a : PlainDate) (d : Int) (n : Nat)
    (filed : Option Int) (ordered : a.toEpochDay.val ≤ d) (late : lastDay a n < d) :
    allocate f a (some d) (some n) filed = .noShiftUnder23 := by
  simp [allocate, Int.not_lt.mpr ordered, Int.not_le.mpr late]

theorem cutoff (f : Facts) (h : eligible f) (a : PlainDate) (n : Nat)
    (filed : Option Int) (ordered : a.toEpochDay.val ≤ lastDay a n) :
    allocate f a (some (lastDay a n)) (some n) filed = .operator ∧
    allocate f a (some (lastDay a n + 1)) (some n) filed = .noShiftUnder23 := by
  exact ⟨(operator_iff ..).2 ⟨h, ordered, Int.le_refl _⟩, late_discovery f a _ n filed (by omega) (by omega)⟩

/-- Moving discovery changes the allocation exactly when it crosses the
cutoff, even if the filing dates also differ. -/
theorem crossing_iff (f : Facts) (h : eligible f) (a : PlainDate) (n : Nat)
    (d₁ d₂ : Int) (s₁ s₂ : Option Int) (start : a.toEpochDay.val ≤ d₁) (later : d₁ ≤ d₂) :
    allocate f a (some d₁) (some n) s₁ ≠ allocate f a (some d₂) (some n) s₂ ↔
      d₁ ≤ lastDay a n ∧ lastDay a n < d₂ := by
  have start₂ := Int.le_trans start later
  simp only [allocate, h, ↓reduceIte, Int.not_lt.mpr start, Int.not_lt.mpr start₂]
  by_cases h₁ : d₁ ≤ lastDay a n <;> by_cases h₂ : d₂ ≤ lastDay a n <;>
    simp [h₁, h₂] <;> omega

/-- Refrigerator accepted on January 10, discovery in May or July, suit in August. -/
example :
    let f : Facts := ⟨true, .durableGoods, true⟩
    let a := PlainDate.ofYearMonthDayClip 2025 1 10
    let filed := some (PlainDate.ofYearMonthDayClip 2025 8 20).toEpochDay.val
    allocate f a (some (PlainDate.ofYearMonthDayClip 2025 5 20).toEpochDay.val)
      (some 0) filed = .operator ∧
    allocate f a (some (PlainDate.ofYearMonthDayClip 2025 7 20).toEpochDay.val)
      (some 0) filed = .noShiftUnder23 := by decide

example : lastDay (PlainDate.ofYearMonthDayClip 2023 8 31) 0 =
    (PlainDate.ofYearMonthDayClip 2024 2 29).toEpochDay.val := by decide

end CnLaw.Semantics.ConsumerDefect
