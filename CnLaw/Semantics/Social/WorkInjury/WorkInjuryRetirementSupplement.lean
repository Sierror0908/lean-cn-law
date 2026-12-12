import CnLaw.Generated.Social.WorkInjuryRegulationArticle35
import Std.Tactic

/-! Work Injury Insurance Regulations, Article 35(3), 2010 amended text
(effective 2011-01-01). This model applies the payment transition to legally
confirmed facts. It does not determine a retirement date, contract termination,
pension eligibility or how either input amount is assessed. -/

namespace CnLaw.Semantics.WorkInjuryRetirementSupplement

inductive InjuryGrade where
  | one | two | three | four
  /-- Confirmed outside the work-injury grades covered by Article 35. -/
  | other
  deriving DecidableEq, Repr

def InjuryGrade.inScope : InjuryGrade → Bool
  | .one | .two | .three | .four => true
  | .other => false

/-- Missing evidence is represented by `none`, not by zero or a negative finding.
`retirementConfirmed` records whether the worker has reached the applicable
retirement age and lawfully completed the retirement formalities. The amounts
are the established monthly amounts, in fen, for the same payment period. -/
structure Facts where
  grade : Option InjuryGrade
  retirementConfirmed : Option Bool
  formerAllowanceFen : Option Nat
  basicPensionFen : Option Nat
  deriving DecidableEq, Repr

structure MonthlyPayment where
  continuingAllowanceFen : Nat
  basicPensionFen : Nat
  fundSupplementFen : Nat
  deriving DecidableEq, Repr

def MonthlyPayment.totalFen (p : MonthlyPayment) : Nat :=
  p.continuingAllowanceFen + p.basicPensionFen + p.fundSupplementFen

inductive Assessment where
  | applies (payment : MonthlyPayment)
  | pendingReview
  | outsideRule
  deriving DecidableEq, Repr

/-- Natural-number subtraction is truncated at zero. -/
def fundSupplementFen (allowance pension : Nat) : Nat := allowance - pension

/-- A confirmed exclusion is conclusive for this item even if other facts are
missing. Otherwise, all inputs must be established before returning a payment. -/
def assess (f : Facts) : Assessment :=
  match f.grade.map InjuryGrade.inScope, f.retirementConfirmed,
      f.formerAllowanceFen, f.basicPensionFen with
  | some false, _, _, _ | _, some false, _, _ => .outsideRule
  | some true, some true, some allowance, some pension =>
      .applies ⟨0, pension, fundSupplementFen allowance pension⟩
  | _, _, _, _ => .pendingReview

theorem source_item_path :
    Generated.WorkInjuryRegulationArticle35.sec_35.hasPath [1, 3] = true ∧
      Generated.WorkInjuryRegulationArticle35.sec_35.hasPath [2, 3] = false := by decide

theorem assessment_applies_iff (f : Facts) (p : MonthlyPayment) :
    assess f = .applies p ↔
      f.grade.map InjuryGrade.inScope = some true ∧
      f.retirementConfirmed = some true ∧
      ∃ allowance pension,
        f.formerAllowanceFen = some allowance ∧ f.basicPensionFen = some pension ∧
          p = ⟨0, pension, fundSupplementFen allowance pension⟩ := by
  rcases f with ⟨grade, retired, allowance, pension⟩
  rcases grade with _ | (_ | _ | _ | _ | _) <;> rcases retired with _ | (_ | _) <;>
    cases allowance <;> cases pension <;> simp [assess, InjuryGrade.inScope, eq_comm]

theorem assessment_outside_iff (f : Facts) :
    assess f = .outsideRule ↔
      f.grade.map InjuryGrade.inScope = some false ∨ f.retirementConfirmed = some false := by
  rcases f with ⟨grade, retired, allowance, pension⟩
  rcases grade with _ | (_ | _ | _ | _ | _) <;> rcases retired with _ | (_ | _) <;>
    cases allowance <;> cases pension <;> simp [assess, InjuryGrade.inScope]

theorem assessment_pending_iff (f : Facts) :
    assess f = .pendingReview ↔
      f.grade.map InjuryGrade.inScope ≠ some false ∧ f.retirementConfirmed ≠ some false ∧
        (f.grade = none ∨ f.retirementConfirmed = none ∨
          f.formerAllowanceFen = none ∨ f.basicPensionFen = none) := by
  rcases f with ⟨grade, retired, allowance, pension⟩
  rcases grade with _ | (_ | _ | _ | _ | _) <;> rcases retired with _ | (_ | _) <;>
    cases allowance <;> cases pension <;> simp [assess, InjuryGrade.inScope]

theorem supplement_zero_iff (allowance pension : Nat) :
    fundSupplementFen allowance pension = 0 ↔ allowance ≤ pension := by
  unfold fundSupplementFen
  omega

theorem supplement_shortfall (allowance pension : Nat) (h : pension < allowance) :
    0 < fundSupplementFen allowance pension ∧
      pension + fundSupplementFen allowance pension = allowance := by
  unfold fundSupplementFen
  omega

theorem supplement_one_fen_boundary (pension : Nat) :
    fundSupplementFen (pension + 1) pension = 1 ∧
      fundSupplementFen pension pension = 0 ∧
      fundSupplementFen pension (pension + 1) = 0 := by
  unfold fundSupplementFen
  omega

theorem supplement_zero_amounts (amount : Nat) :
    fundSupplementFen amount 0 = amount ∧ fundSupplementFen 0 amount = 0 := by
  simp [fundSupplementFen]

theorem assessed_payment_total (f : Facts) (p : MonthlyPayment)
    (h : assess f = .applies p) :
    ∃ allowance pension, f.formerAllowanceFen = some allowance ∧
      f.basicPensionFen = some pension ∧ p.continuingAllowanceFen = 0 ∧
      p.basicPensionFen = pension ∧ p.fundSupplementFen = fundSupplementFen allowance pension ∧
      p.totalFen = max allowance pension := by
  obtain ⟨_, _, a, b, ha, hb, rfl⟩ := (assessment_applies_iff f p).mp h
  refine ⟨a, b, ha, hb, rfl, rfl, rfl, ?_⟩
  simp [MonthlyPayment.totalFen, fundSupplementFen, Nat.max_def]
  split <;> omega

theorem monthly_examples :
    assess ⟨some .one, some true, some 500_000, some 420_000⟩ =
      .applies ⟨0, 420_000, 80_000⟩ ∧
    (⟨0, 420_000, 80_000⟩ : MonthlyPayment).totalFen = 500_000 ∧
    assess ⟨some .two, some true, some 500_000, some 500_000⟩ =
      .applies ⟨0, 500_000, 0⟩ ∧
    assess ⟨some .four, some true, some 500_000, some 550_000⟩ =
      .applies ⟨0, 550_000, 0⟩ := by decide

end CnLaw.Semantics.WorkInjuryRetirementSupplement
