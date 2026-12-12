import Lean

/-! Scope of a personal exception and of removal of a common exclusion from a
collective distribution plan. Other qualification facts and actual payment are
established separately. The Langzhong source and effective laws are in the
Phase III legal mapping. -/

namespace CnLaw.Semantics.CollectiveDistributionRemedies

structure Applicant where
  /-- Verified unique identity within this distribution. -/
  memberId : Nat
  /-- All other conditions for inclusion in this distribution. -/
  otherwiseQualified : Option Bool
  /-- Whether the verified facts meet the predicates of the disputed clause. -/
  withinExclusion : Bool
  deriving DecidableEq

inductive Disposition where
  | unchanged
  | individualException (memberId : Nat)
  | clauseRemoved
  deriving DecidableEq

inductive Inclusion where
  | needsEvidence
  | excludedByOtherConditions
  | excludedByClause
  | included
  deriving DecidableEq, Repr

/-- Compute the scope of an established disposition. Inclusion is a claim about
the resulting plan. Payment must be established separately from the outcome. -/
def inclusion (disposition : Disposition) (a : Applicant) : Inclusion :=
  match a.otherwiseQualified with
  | none => .needsEvidence
  | some false => .excludedByOtherConditions
  | some true =>
    match disposition with
    | .clauseRemoved => .included
    | .unchanged => if a.withinExclusion then .excludedByClause else .included
    | .individualException id =>
      if a.withinExclusion && a.memberId != id then .excludedByClause else .included

theorem unknown_qualification_stays_open (d : Disposition) (a : Applicant)
    (h : a.otherwiseQualified = none) : inclusion d a = .needsEvidence := by
  simp [inclusion, h]

theorem other_exclusion_survives (d : Disposition) (a : Applicant)
    (h : a.otherwiseQualified = some false) : inclusion d a = .excludedByOtherConditions := by
  simp [inclusion, h]

theorem exception_has_no_effect_on_others (id : Nat) (a : Applicant) (h : a.memberId ≠ id) :
    inclusion (.individualException id) a = inclusion .unchanged a := by
  cases hq : a.otherwiseQualified with
  | none => simp [inclusion, hq]
  | some q => cases q <;> simp [inclusion, hq, h]

theorem exception_includes_qualified_recipient (a : Applicant) (h : a.otherwiseQualified = some true) :
    inclusion (.individualException a.memberId) a = .included := by
  simp [inclusion, h]

theorem removed_clause_reaches_all_qualified (a : Applicant) :
    inclusion .clauseRemoved a = .included ↔ a.otherwiseQualified = some true := by
  cases hq : a.otherwiseQualified with
  | none => simp [inclusion, hq]
  | some q => cases q <;> simp [inclusion, hq]

/-- Two otherwise-qualified people affected by the same clause. The second person
is a comparison input, without a claim about their identity or individual payment. -/
theorem two_person_scope :
    let a : Applicant := ⟨1, some true, true⟩
    let b : Applicant := ⟨2, some true, true⟩
    inclusion (.individualException 1) a = .included ∧
    inclusion (.individualException 1) b = .excludedByClause ∧
    inclusion .clauseRemoved a = .included ∧ inclusion .clauseRemoved b = .included := by decide

end CnLaw.Semantics.CollectiveDistributionRemedies
