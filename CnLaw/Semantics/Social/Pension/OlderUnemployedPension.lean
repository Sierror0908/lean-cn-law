import Init

/-!
人社部发〔2024〕76号第一、二、五部分及文末执行期。
见 corpus/older_unemployed_pension_notice.md。按缴费所属月核验，金额单位为分。
-/

namespace CnLaw.Semantics.OlderUnemployedPension

/-- 续发指期满仍未就业而依法续发，状态由经办记录核定。 -/
inductive Receipt where
  | regular | extended | absent
  deriving DecidableEq, Repr

/-- 未到龄时取尚余的完整月数。零个完整月仍可能尚未到龄。 -/
inductive Retirement where
  | before (months : Nat)
  | reached
  deriving DecidableEq, Repr

structure Facts where
  year : Nat
  receipt : Receipt
  retirement : Retirement
  statutoryStop : Bool
  atBenefitLocation : Bool
  personalEnrollment : Bool
  paid : Nat
  minimum : Nat

inductive Result where
  | pending
  | excluded
  | split (fund individual : Nat)
  deriving DecidableEq, Repr

/-- 第一、五部分。法定停领事由即使尚未反映在发放记录中也独立阻断。 -/
def eligible (f : Facts) : Prop :=
  2025 ≤ f.year ∧ f.year ≤ 2039 ∧ f.receipt ≠ .absent ∧
  f.statutoryStop = false ∧ (match f.retirement with
    | .before months => months < 12
    | .reached => False) ∧
  f.atBenefitLocation = true ∧ f.personalEnrollment = true ∧ 0 < f.paid

instance (f : Facts) : Decidable (eligible f) := by
  unfold eligible
  cases f.retirement <;> simp only <;> infer_instance

/-- 任一关键事实缺失时传入 none。零标准和低于最低标准的正实缴先核对凭证。
零实缴表示确认未缴费。Nat 减法即非负差额。 -/
def assess : Option Facts → Result
  | none => .pending
  | some f =>
    if eligible f then
      if f.minimum = 0 ∨ f.paid < f.minimum then .pending
      else .split f.minimum (f.paid - f.minimum)
    else .excluded

theorem pending_iff (input : Option Facts) :
    assess input = .pending ↔ input = none ∨
      ∃ f, input = some f ∧ eligible f ∧ (f.minimum = 0 ∨ f.paid < f.minimum) := by
  cases input with
  | none => simp [assess]
  | some f => by_cases h : eligible f <;> simp [assess, h] <;> omega

theorem excluded_iff (f : Facts) :
    assess (some f) = .excluded ↔ ¬ eligible f := by
  simp only [assess]
  split
  · split <;> simp_all
  · simp_all

theorem split_iff (f : Facts) (fund individual : Nat) :
    assess (some f) = .split fund individual ↔
      eligible f ∧ 0 < f.minimum ∧ f.minimum ≤ f.paid ∧
      fund = f.minimum ∧ individual = f.paid - f.minimum := by
  simp only [assess]
  split
  · split <;> simp_all <;> omega
  · simp_all

theorem conserved (f : Facts) (fund individual : Nat)
    (h : assess (some f) = .split fund individual) :
    fund + individual = f.paid ∧ 0 < fund := by
  obtain ⟨_, _, _, rfl, rfl⟩ := (split_iff ..).mp h
  omega

theorem at_or_above_minimum (f : Facts) (h : eligible f) (pos : 0 < f.minimum)
    (extra : Nat) (paid : f.paid = f.minimum + extra) :
    assess (some f) = .split f.minimum extra := by
  rw [split_iff]
  exact ⟨h, pos, by omega, rfl, by omega⟩

theorem zero_payment (f : Facts) (h : f.paid = 0) : assess (some f) = .excluded := by
  simp [excluded_iff, eligible, h]

theorem cessation (f : Facts) (h : f.retirement = .reached ∨ f.statutoryStop = true) :
    assess (some f) = .excluded := by
  rcases h with h | h <;> simp [excluded_iff, eligible, h]

theorem outside_window (f : Facts) (h : f.year < 2025 ∨ 2039 < f.year) :
    assess (some f) = .excluded := by
  rw [excluded_iff]
  intro e
  have := e.1
  have := e.2.1
  omega

theorem too_early (f : Facts) (m : Nat) (r : f.retirement = .before m) (h : 12 ≤ m) :
    assess (some f) = .excluded := by
  simp [excluded_iff, eligible, r, Nat.not_lt.mpr h]

theorem extension_parity (f : Facts) :
    assess (some { f with receipt := .extended }) =
    assess (some { f with receipt := .regular }) := by
  have h : eligible { f with receipt := .extended } ↔ eligible { f with receipt := .regular } := by
    simp [eligible]
  simp only [assess]
  by_cases e : eligible { f with receipt := .extended }
  · rw [ite_eq_left e, ite_eq_left (h.mp e)]
  · rw [ite_eq_right e, ite_eq_right (mt h.mpr e)]

private def sample (year months : Nat) (receipt : Receipt) (paid := 180000) : Option Facts :=
  some ⟨year, receipt, .before months, false, true, true, paid, 120000⟩

example : assess (sample 2025 11 .regular) = .split 120000 60000 := by decide
example : assess (sample 2039 11 .extended) = .split 120000 60000 := by decide
example : assess (sample 2025 12 .regular) = .excluded := by decide
example : assess (sample 2025 0 .extended 120000) = .split 120000 0 := by decide
example : assess (sample 2025 11 .regular 120001) = .split 120000 1 := by decide
example : assess (sample 2025 11 .regular 119999) = .pending := by decide

end CnLaw.Semantics.OlderUnemployedPension
