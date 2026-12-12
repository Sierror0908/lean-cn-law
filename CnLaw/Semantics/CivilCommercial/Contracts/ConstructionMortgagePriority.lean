import Init.Omega

namespace CnLaw.Semantics.CivilProcedureAndCompensation

/-- Construction II art. 21: only these two supported alternatives are encoded.
    Unverified reasons/agreement or a missing settlement date yield `none`;
    other origin rules and the finding of reasonableness remain outside scope. -/
inductive ConstructionStart where
  | agreedChangeDueToObjectiveReason (newDue : Nat)
  | unspecifiedInContractAndExplicitInSettlement (settlementDue : Nat)
  | unverified
  deriving DecidableEq, Repr

def confirmedPriorityStart : ConstructionStart → Option Nat
  | .agreedChangeDueToObjectiveReason newDue => some newDue
  | .unspecifiedInContractAndExplicitInSettlement settlementDue => some settlementDue
  | .unverified => none

theorem alternateConstructionStarts :
    confirmedPriorityStart (.agreedChangeDueToObjectiveReason 20260803) = some 20260803 ∧
    confirmedPriorityStart (.unspecifiedInContractAndExplicitInSettlement 20260719) = some 20260719 ∧
    confirmedPriorityStart .unverified = none := by decide

/-- Construction I arts. 36 and 40; Construction II art. 17: scenario with a
    court-verified eligible construction-price claim on the same proceeds and
    one otherwise admissible mortgage. No other rank, consumer exception or
    several mortgages are resolved here. Input `construction` excludes amounts
    that are not entitled to construction-price priority. Units: fen. -/
def constructionMortgagePayments (pool construction mortgage : Nat) : Nat × Nat :=
  let first := min pool construction
  (first, min (pool - first) mortgage)

theorem constructionMortgageDoesNotExceedPool (pool construction mortgage : Nat) :
    (constructionMortgagePayments pool construction mortgage).1 +
    (constructionMortgagePayments pool construction mortgage).2 ≤ pool := by
  simp [constructionMortgagePayments]
  omega

theorem exhaustedPoolLeavesMortgageUnpaid (pool construction mortgage : Nat)
    (h : pool ≤ construction) :
    constructionMortgagePayments pool construction mortgage = (pool, 0) := by
  simp [constructionMortgagePayments, Nat.min_eq_left h]

end CnLaw.Semantics.CivilProcedureAndCompensation
