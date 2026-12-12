import CnLaw.Generated.Economic.PersonalPensionTaxNotice

/-!
# Personal pension contribution deductions and withdrawal tax

Announcement No. 21 of 2024, first numbered section. The caller verifies the
applicable edition and the facts for each stage independently.
-/

namespace CnLaw.Semantics.PersonalPensionTax

inductive DeductionBase where
  | comprehensiveIncome
  | businessIncome
  deriving DecidableEq, Repr

structure Deduction where
  base : DeductionBase
  deductibleFen : Nat
  deriving DecidableEq, Repr

structure WithdrawalTax where
  /-- Exact tax in hundredths of one fen, before any settlement rounding. -/
  separateTaxHundredthsOfFen : Nat
  addedToComprehensiveIncomeFen : Nat
  deriving DecidableEq, Repr

def annualLimitFen : Nat := 1200000

/-- Supply the verified deduction base and the supported total actually paid
into the personal pension account for one tax year. An absent fact is pending. -/
def assessContribution (base : Option DeductionBase) (annualPaidFen : Option Nat) :
    Option Deduction := do
  let base ← base
  let paid ← annualPaidFen
  return ⟨base, min paid annualLimitFen⟩

/-- Supply the verified amount of a withdrawal approved outside this model.
The result describes separate tax and its effect on comprehensive income. -/
def assessWithdrawal (approvedWithdrawalFen : Option Nat) : Option WithdrawalTax := do
  let amount ← approvedWithdrawalFen
  return ⟨3 * amount, 0⟩

/-- The January tax-policy window applies to the Section I excerpt. -/
theorem source_location :
    CnLaw.Generated.PersonalPensionTaxNotice.sections =
      [CnLaw.Generated.PersonalPensionTaxNotice.sec_1] ∧
    CnLaw.Generated.PersonalPensionTaxNotice.sec_1.hasPath [1] = true ∧
    CnLaw.Generated.PersonalPensionTaxNotice.statute.effectiveDate = "2024-01-01" := by
  decide

theorem contribution_pending_iff (base : Option DeductionBase) (paid : Option Nat) :
    assessContribution base paid = none ↔ base = none ∨ paid = none := by
  cases base <;> cases paid <;> simp [assessContribution]

theorem contribution_at_or_below_limit (base : DeductionBase) (paid : Nat)
    (within : paid ≤ annualLimitFen) :
    assessContribution (some base) (some paid) = some ⟨base, paid⟩ := by
  simp [assessContribution, Nat.min_eq_left within]

theorem contribution_at_or_above_limit (base : DeductionBase) (paid : Nat)
    (atLeast : annualLimitFen ≤ paid) :
    assessContribution (some base) (some paid) = some ⟨base, annualLimitFen⟩ := by
  simp [assessContribution, Nat.min_eq_right atLeast]

theorem contribution_boundaries (base : DeductionBase) :
    assessContribution (some base) (some 0) = some ⟨base, 0⟩ ∧
    assessContribution (some base) (some (annualLimitFen - 1)) =
      some ⟨base, annualLimitFen - 1⟩ ∧
    assessContribution (some base) (some annualLimitFen) = some ⟨base, annualLimitFen⟩ ∧
    assessContribution (some base) (some (annualLimitFen + 1)) =
      some ⟨base, annualLimitFen⟩ := by
  cases base <;> decide

theorem withdrawal_pending_iff (approved : Option Nat) :
    assessWithdrawal approved = none ↔ approved = none := by
  cases approved <;> simp [assessWithdrawal]

theorem withdrawal_separate (amount : Nat) :
    assessWithdrawal (some amount) = some ⟨3 * amount, 0⟩ := rfl

theorem withdrawal_zero_and_one_fen :
    assessWithdrawal (some 0) = some ⟨0, 0⟩ ∧
    assessWithdrawal (some 1) = some ⟨3, 0⟩ := by decide

theorem acceptance_example :
    assessContribution (some .comprehensiveIncome) (some 800000) =
      some ⟨.comprehensiveIncome, 800000⟩ ∧
    assessWithdrawal (some 1000000) = some ⟨30000 * 100, 0⟩ := by decide

end CnLaw.Semantics.PersonalPensionTax
