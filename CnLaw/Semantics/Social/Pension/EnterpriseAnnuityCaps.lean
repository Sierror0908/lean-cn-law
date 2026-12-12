import Init.Omega

/-!
《企业年金办法》（人力资源社会保障部、财政部令第36号，2018-02-01施行）
第15条第1款前两句。输入为同一企业同一年度经核定的工资总额、企业缴费、
全体职工个人缴费之和，单位为分。只判断两项上限，不决定协商缴费额。
-/

namespace CnLaw.Semantics.EnterpriseAnnuityCaps

structure Result where
  employerWithin : Bool
  combinedWithin : Bool
  deriving DecidableEq, Repr

def Result.passes (r : Result) : Bool := r.employerWithin && r.combinedWithin

/-- Missing evidence leaves the whole check pending. A known zero is an amount. -/
def check : Option Nat → Option Nat → Option Nat → Option Result
  | some payroll, some employer, some employees =>
    some ⟨decide (100 * employer ≤ 8 * payroll),
          decide (100 * (employer + employees) ≤ 12 * payroll)⟩
  | _, _, _ => none

theorem pending_iff (w e p : Option Nat) :
    check w e p = none ↔ w = none ∨ e = none ∨ p = none := by
  cases w <;> cases e <;> cases p <;> simp [check]

theorem passes_iff (w e p : Nat) :
    (check (some w) (some e) (some p)).map Result.passes = some true ↔
      100 * e ≤ 8 * w ∧ 100 * (e + p) ≤ 12 * w := by
  simp [check, Result.passes]

theorem zero_payroll_iff (e p : Nat) :
    (check (some 0) (some e) (some p)).map Result.passes = some true ↔
      e = 0 ∧ p = 0 := by
  rw [passes_iff]
  omega

/-- For any payroll of at least 25 fen, shift one fen from employees to
    the employer at the combined limit. Only the employer cap fails. -/
theorem employer_only_over (w : Nat) (hw : 25 ≤ w) :
    check (some w) (some (8 * w / 100 + 1))
      (some (12 * w / 100 - (8 * w / 100 + 1))) = some ⟨false, true⟩ := by
  simp [check]
  omega

/-- At the maximum whole-fen employer amount, one extra fen in the total
    breaks only the combined cap, even for payrolls below 25 fen. -/
theorem combined_only_over (w : Nat) :
    check (some w) (some (8 * w / 100))
      (some (12 * w / 100 - 8 * w / 100 + 1)) = some ⟨true, false⟩ := by
  simp [check]
  omega

theorem both_at_limit (w : Nat) :
    check (some w) (some (8 * w / 100))
      (some (12 * w / 100 - 8 * w / 100)) = some ⟨true, true⟩ := by
  simp [check]
  omega

theorem million_yuan_examples :
    check (some 100000000) (some 8000000) (some 4000000) = some ⟨true, true⟩ ∧
    check (some 100000000) (some 8100000) (some 3900000) = some ⟨false, true⟩ ∧
    check (some 100000000) (some 8000000) (some 4100000) = some ⟨true, false⟩ := by
  decide

end CnLaw.Semantics.EnterpriseAnnuityCaps
