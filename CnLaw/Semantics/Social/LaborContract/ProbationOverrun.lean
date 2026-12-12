import CnLaw.Semantics.Social.LaborContract.LaborContract

/-!
# 《劳动合同法》第19条第1款、第83条：已履行超期试用的赔偿

模型适用于同一单位全日制、独立约定固定合同期限和首次试用期的场景。
合同期限、约定试用期和已履行的约定试用期均使用核定的整月数。
金额以分计，月工资以已经核定的试用期满月工资为基数。
-/

namespace CnLaw.Semantics.ProbationOverrun

open CnLaw.Semantics.LaborContract (maxProbationMonths)

structure FixedTermProbation where
  contractMonths : Nat
  agreedMonths : Nat
  performedMonths : Nat
  monthlyWageAfterProbationFen : Nat

/-- 核对输入的正期限、正工资及已履行期间的归属。 -/
abbrev FixedTermProbation.Valid (facts : FixedTermProbation) : Prop :=
  0 < facts.contractMonths ∧
  facts.performedMonths ≤ facts.contractMonths ∧
  facts.performedMonths ≤ facts.agreedMonths ∧
  0 < facts.monthlyWageAfterProbationFen

/-- 第83条赔偿额仅计已履行的超期部分。输入不一致时返回 `none`。 -/
def compensationFen (facts : FixedTermProbation) : Option Nat :=
  if facts.Valid then
    some ((facts.performedMonths - maxProbationMonths (.fixedTerm facts.contractMonths)) *
      facts.monthlyWageAfterProbationFen)
  else
    none

theorem art83_invalid_input_iff (facts : FixedTermProbation) :
    compensationFen facts = none ↔ ¬facts.Valid := by
  by_cases valid : facts.Valid <;> simp [compensationFen, valid]

theorem art83_compensation_exact (facts : FixedTermProbation) (fen : Nat) :
    compensationFen facts = some fen ↔
      facts.Valid ∧
        (facts.performedMonths - maxProbationMonths (.fixedTerm facts.contractMonths)) *
          facts.monthlyWageAfterProbationFen = fen := by
  by_cases valid : facts.Valid <;> simp [compensationFen, valid]

theorem art83_zero_iff (facts : FixedTermProbation) (valid : facts.Valid) :
    compensationFen facts = some 0 ↔
      facts.performedMonths ≤ maxProbationMonths (.fixedTerm facts.contractMonths) := by
  rw [art83_compensation_exact, and_iff_right valid]
  simp [Nat.mul_eq_zero, Nat.ne_of_gt valid.2.2.2, Nat.sub_eq_zero_iff_le]

theorem art83_one_month_overrun (facts : FixedTermProbation) (valid : facts.Valid)
    (performed : facts.performedMonths = maxProbationMonths (.fixedTerm facts.contractMonths) + 1) :
    compensationFen facts = some facts.monthlyWageAfterProbationFen := by
  have excess : facts.performedMonths - maxProbationMonths (.fixedTerm facts.contractMonths) = 1 := by
    omega
  simp [compensationFen, valid, excess]

theorem art83_unperformed_agreement_irrelevant
    (facts : FixedTermProbation) (otherAgreedMonths : Nat)
    (original : facts.performedMonths ≤ facts.agreedMonths)
    (updated : facts.performedMonths ≤ otherAgreedMonths) :
    compensationFen { facts with agreedMonths := otherAgreedMonths } = compensationFen facts := by
  simp [compensationFen, FixedTermProbation.Valid, original, updated]

/-- 合同11个月，约定并履行2个月，超过上限1个月。 -/
theorem art83_eleven_months_two_performed :
    maxProbationMonths (.fixedTerm 11) = 1 ∧
      compensationFen ⟨11, 2, 2, 800000⟩ = some 800000 := by
  decide

/-- 合同恰好12个月，约定并履行2个月，达到上限。 -/
theorem art83_twelve_months_two_performed :
    maxProbationMonths (.fixedTerm 12) = 2 ∧
      compensationFen ⟨12, 2, 2, 800000⟩ = some 0 := by
  decide

/-- 合同11个月，虽约定2个月，仅履行1个月。 -/
theorem art83_eleven_months_one_performed :
    maxProbationMonths (.fixedTerm 11) = 1 ∧
      compensationFen ⟨11, 2, 1, 800000⟩ = some 0 := by
  decide

end CnLaw.Semantics.ProbationOverrun
