import Lean

/-!
《深圳市员工工资支付条例》（2025 年第四次修正）第 23 条。
第 2 条主体、停工医疗事实、国家规定医疗期及同周期工资基数由事实层核定。
仅求满足本条的最小整数分，不推算医疗期、折日、合同加给或第 24 条工伤待遇。
-/
namespace CnLaw.Semantics.ShenzhenSickPay

inductive Cause where
  | illness | nonWorkInjury | workInjury
  deriving DecidableEq

structure Facts where
  covered : Bool
  cause : Cause
  stoppedForTreatment : Bool
  withinPeriod : Bool

/-- 先比较精确分子，再向上取到整数分。 -/
def leastFen (normal minimum : Nat) : Nat :=
  (max (3 * normal) (4 * minimum) + 4) / 5

/-- 第 4 条约定基数低于最低工资或标准为零时留待核实，none 不表示零待遇。 -/
def assess (f : Facts) (normal minimum : Nat) : Option Nat :=
  if f.covered ∧ f.cause ≠ .workInjury ∧ f.stoppedForTreatment ∧ f.withinPeriod ∧
      0 < minimum ∧ minimum ≤ normal then
    some (leastFen normal minimum)
  else none

theorem none_iff (f : Facts) (n m : Nat) :
    assess f n m = none ↔
      f.covered = false ∨ f.cause = .workInjury ∨ f.stoppedForTreatment = false ∨
      f.withinPeriod = false ∨ m = 0 ∨ n < m := by
  unfold assess
  split <;> simp <;> grind

theorem some_iff (f : Facts) (n m amount : Nat) :
    assess f n m = some amount ↔
      f.covered ∧ (f.cause = .illness ∨ f.cause = .nonWorkInjury) ∧
      f.stoppedForTreatment ∧ f.withinPeriod ∧ 0 < m ∧ m ≤ n ∧ leastFen n m = amount := by
  cases h : f.cause <;> simp [assess, h, and_assoc]

/-- 对任意候选支付额，两项原始百分比约束恰好刻画所有达标支付。 -/
theorem meets_iff (n m paid : Nat) :
    leastFen n m ≤ paid ↔ 60 * n ≤ 100 * paid ∧ 80 * m ≤ 100 * paid := by
  unfold leastFen
  omega

theorem one_fen_short (f : Facts) (n m amount : Nat) (h : assess f n m = some amount) :
    0 < amount ∧ (100 * (amount - 1) < 60 * n ∨ 100 * (amount - 1) < 80 * m) := by
  obtain ⟨_, _, _, _, hm, _, rfl⟩ := (some_iff ..).mp h
  have := meets_iff n m (leastFen n m - 1)
  unfold leastFen at *
  omega

theorem minimum_controls (n m : Nat) (h : 3 * n ≤ 4 * m) :
    leastFen n m = (4 * m + 4) / 5 := by
  simp [leastFen, Nat.max_eq_right h]

theorem normal_controls (n m : Nat) (h : 4 * m ≤ 3 * n) :
    leastFen n m = (3 * n + 4) / 5 := by
  simp [leastFen, Nat.max_eq_left h]

theorem equal_bases (m : Nat) : leastFen m m = (4 * m + 4) / 5 :=
  minimum_controls m m (by omega)

theorem tie (n m : Nat) (h : 3 * n = 4 * m) :
    leastFen n m = (3 * n + 4) / 5 ∧ leastFen n m = (4 * m + 4) / 5 :=
  ⟨normal_controls n m (by omega), minimum_controls n m (by omega)⟩

example : assess ⟨true, .illness, true, true⟩ 300000 250000 = some 200000 := by decide
example : assess ⟨true, .nonWorkInjury, true, true⟩ 400001 250000 = some 240001 := by decide

end CnLaw.Semantics.ShenzhenSickPay
