import CnLaw.Semantics.CivilCommercial.JudicialInterpretations.CivilProcedureAndCompensation

/-!
民事诉讼法（2023 年修正，2024-01-01 施行）第 253–255 条。
https://ipc.court.gov.cn/zh-cn/news/view-6231.html
One unpaid monetary obligation, one period of divisible income, amounts in fen.
See docs/civil-income-execution.md for exclusions and procedural assumptions.
-/
namespace CnLaw.Semantics.CivilIncomeExecution

/-- Art. 254. Reuse only the arithmetic of a capped payment. The reserve covers
the debtor and supported family together, as assessed for this period. -/
def cap (debt income reserve : Nat) : Nat :=
  CivilProcedureAndCompensation.remainingCappedPayment income reserve debt

/-- The greatest amount leaving all available protected funds in place.
When income falls short, even taking one fen fails this test. -/
theorem cap_iff (debt income reserve amount : Nat) :
    amount ≤ cap debt income reserve ↔
      amount ≤ debt ∧ amount + min reserve income ≤ income := by
  unfold cap CivilProcedureAndCompensation.remainingCappedPayment
  omega

/-- Art. 254(1–2). Missing assessment or procedural facts block calculation.
A verified zero ceiling remains a valid result. -/
def assess (unperformedAfterNotice ruling assistanceNotice : Bool)
    (debt income : Nat) (reserve : Option Nat) : Option Nat :=
  if unperformedAfterNotice && ruling && assistanceNotice then
    reserve.map (cap debt income)
  else none

theorem assess_none_iff (u r a : Bool) (d i : Nat) (p : Option Nat) :
    assess u r a d i p = none ↔
      u = false ∨ r = false ∨ a = false ∨ p = none := by
  cases u <;> cases r <;> cases a <;> cases p <;> simp [assess]

theorem assess_ready (d i p : Nat) :
    assess true true true d i (some p) = some (min d (i - p)) := by
  simp [assess, cap, CivilProcedureAndCompensation.remainingCappedPayment, Nat.min_comm]

theorem assess_zero_iff (d i p : Nat) :
    assess true true true d i (some p) = some 0 ↔ d = 0 ∨ i ≤ p := by
  simp [assess, cap, CivilProcedureAndCompensation.remainingCappedPayment]
  <;> omega

/-- Only actual credits count. A hold followed by collection is one credit.
Deposit funds are independently available and distinct from this income. -/
inductive Credit where
  | income (fen : Nat)
  | deposit (fen : Nat)

def total : List Credit → Nat
  | [] => 0
  | .income n :: xs | .deposit n :: xs => n + total xs

def fromIncome : List Credit → Nat
  | [] => 0
  | .income n :: xs => n + fromIncome xs
  | .deposit _ :: xs => fromIncome xs

/-- Check each proposed credit against the balances at that step. All
measure-specific prerequisites have already been verified for each entry. -/
def accepts (d i p : Nat) : List Credit → Bool
  | [] => true
  | .income n :: xs => decide (n ≤ cap d i p) && accepts (d - n) (i - n) p xs
  | .deposit n :: xs => decide (n ≤ d) && accepts (d - n) i p xs

/-- A chronological check is equivalent to two aggregate constraints,
independently of how payments are split or interleaved. -/
theorem accepts_iff (xs : List Credit) (d i p : Nat) :
    accepts d i p xs = true ↔ total xs ≤ d ∧ fromIncome xs + min p i ≤ i := by
  induction xs generalizing d i with
  | nil => simp [accepts, total, fromIncome, Nat.min_le_right]
  | cons x xs ih =>
    cases x <;> simp only [accepts, Bool.and_eq_true, decide_eq_true_eq,
      ih, total, fromIncome, cap_iff] <;> omega

/-- After any accepted history the exact remaining income ceiling can be
taken in one more step. Every larger amount is rejected. -/
theorem append_income_iff (xs : List Credit) (d i p n : Nat)
    (h : accepts d i p xs = true) :
    accepts d i p (xs ++ [.income n]) = true ↔
      n ≤ cap (d - total xs) (i - fromIncome xs) p := by
  have sums : total (xs ++ [.income n]) = total xs + n ∧
      fromIncome (xs ++ [.income n]) = fromIncome xs + n := by
    clear h
    induction xs with
    | nil => simp [total, fromIncome]
    | cons x xs ih =>
      cases x <;> simp [total, fromIncome, ih, Nat.add_assoc]
  rw [accepts_iff] at h
  rw [accepts_iff, sums.1, sums.2, cap_iff]
  omega

example : assess true true true 600000 900000 (some 500000) = some 400000 := by decide
example : accepts 600000 900000 500000 [.deposit 300000, .income 300000] = true := by decide
example : accepts 600000 900000 500000 [.deposit 300000, .income 300001] = false := by decide
example : accepts 600000 900000 500000 [.income 200000, .income 200001] = false := by decide

end CnLaw.Semantics.CivilIncomeExecution
