import Std

/-! Civil Code 1168 and 1170–1172. Multiple actors and one injury. -/
namespace CnLaw.Semantics.MultipleTortfeasors

/-- Each constructor represents an established factual and legal basis.
    The dangerous-acts case requires endangerment and proof that one or more of the actors caused harm.
    The separate-acts case requires independent tortious acts causing the same harm. -/
inductive Basis where
  | jointTort
  | dangerousActs (specificTortfeasorsIdentified : Bool)
  | separateActs (eachSufficientForEntireHarm respectiveSharesAscertainable : Bool)

inductive Consequence where
  | jointAndSeveral
  | identifiedTortfeasors
  | respectiveShares
  | equalShares
  deriving DecidableEq

/-- All four articles require two or more actors. Article 1170's identified group
    bears liability; this route does not decide how members of that group share it. -/
def liability (actors : Nat) (basis : Basis) : Option Consequence :=
  if actors < 2 then none else some <| match basis with
    | .jointTort => .jointAndSeveral
    | .dangerousActs true => .identifiedTortfeasors
    | .dangerousActs false => .jointAndSeveral
    | .separateActs true _ => .jointAndSeveral
    | .separateActs false true => .respectiveShares
    | .separateActs false false => .equalShares

theorem requires_multiple (n : Nat) (b : Basis) :
    liability n b = none ↔ n < 2 := by simp [liability]

theorem dangerous_acts_identification (n : Nat) (h : 2 ≤ n) :
    liability n (.dangerousActs true) = some .identifiedTortfeasors ∧
    liability n (.dangerousActs false) = some .jointAndSeveral := by
  simp [liability, Nat.not_lt.mpr h]

theorem independent_sufficiency_controls (n : Nat) (shares : Bool) (h : 2 ≤ n) :
    liability n (.separateActs true shares) = some .jointAndSeveral := by
  simp [liability, Nat.not_lt.mpr h]

theorem separate_acts_fallback (n : Nat) (h : 2 ≤ n) :
    liability n (.separateActs false true) = some .respectiveShares ∧
    liability n (.separateActs false false) = some .equalShares := by
  simp [liability, Nat.not_lt.mpr h]

/-- Exact share under the equal-division branch, as numerator and denominator of a ratio.
    This specifies each actor's fraction of liability before monetary rounding. -/
def equalFraction (n : Nat) (b : Basis) : Option (Nat × Nat) :=
  if liability n b = some .equalShares then some (1, n) else none

theorem equal_fraction_only_on_fallback (n : Nat) (b : Basis) :
    equalFraction n b = some (1, n) ↔ liability n b = some .equalShares := by
  simp [equalFraction]

theorem group_boundaries :
    liability 1 .jointTort = none ∧ liability 2 .jointTort = some .jointAndSeveral ∧
    equalFraction 3 (.separateActs false false) = some (1, 3) ∧
    equalFraction 3 (.separateActs true false) = none := by decide

end CnLaw.Semantics.MultipleTortfeasors
