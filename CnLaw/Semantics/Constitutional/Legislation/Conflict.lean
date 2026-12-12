import CnLaw.Semantics.Constitutional.Legislation.Authority

/-! # 《立法法》第 98–106 条

位阶比较、地域变通、溯及力和法定裁决是不同的查询。调用者须先确定规范类型、
制定机关、适用地域及同一事项上的不一致，依法核定例外与未决条件。 -/
namespace CnLaw.Semantics.Legislation

inductive Kind where
  | constitution | law | administrativeRegulation | localRegulation | autonomousRegulation
  | departmentalRule | localGovernmentRule
  deriving Repr, DecidableEq

/-- An explicit higher-rank relation in Arts. 98–100 within their listed instrument classes.
The first territorial fact means that the local regulation covers that same or lower-level
government. The second means a province/autonomous-region government and a prefecture-level
city or autonomous prefecture government inside its territory, in that order. -/
def higher (upper lower : Kind) (sameOrLowerRegion provinceOverCity : Bool) : Bool :=
  match upper, lower with
  | .constitution, .constitution => false
  | .constitution, _ => true
  | .law, .administrativeRegulation | .law, .localRegulation
  | .law, .departmentalRule | .law, .localGovernmentRule
  | .administrativeRegulation, .localRegulation | .administrativeRegulation, .departmentalRule
  | .administrativeRegulation, .localGovernmentRule => true
  | .localRegulation, .localGovernmentRule => sameOrLowerRegion
  | .localGovernmentRule, .localGovernmentRule => provinceOverCity
  | _, _ => false

inductive Variation where | autonomyOrSeparateRegulation | specialEconomicZoneRegulation
  deriving Repr, DecidableEq

/-- Art. 101. The autonomy regulation must lawfully vary a law, administrative regulation
or local regulation; a special economic zone regulation needs an authorized variation. -/
def art101Applies (variation : Variation) (target : Kind) (inTerritory lawfulOrAuthorized : Bool) : Bool :=
  match variation, target with
  | _, .law | _, .administrativeRegulation | _, .localRegulation => inTerritory && lawfulOrAuthorized
  | _, _ => false

inductive Side where | left | right
  deriving Repr, DecidableEq

/-- Relative specialness and newness after establishing inconsistency in the same matter.
`none` means neither side has that preference. Insufficient factual evidence is separate. -/
structure Preference where
  special : Option Side
  newer : Option Side
  deriving Repr, DecidableEq

def art103Select (sameIssuer : Bool) (p : Preference) : Option Side :=
  if sameIssuer then match p.special, p.newer with
  | none, n => n
  | s, none => s
  | some s, some n => if s == n then some s else none
  else none

/-- Art. 104 only allows retrospective application under a special provision
made to better protect the rights and interests of citizens, legal persons or other organizations. -/
def art104PastFacts (specialProvision protectivePurpose : Bool) : Bool :=
  specialProvision && protectivePurpose

inductive Authority where | standingCommittee | stateCouncil | issuingBody
  deriving Repr, DecidableEq

inductive CouncilOpinion where | pending | preferLocal | preferDepartmental
  deriving Repr, DecidableEq

/-- Verified patterns under Arts. 105–106, including the State Council's
already issued opinion where a local regulation conflicts with a department rule. -/
inductive Residual where
  | oldSpecialNewGeneralLaws | oldSpecialNewGeneralAdmin
  | oldSpecialNewGeneralLocalSameIssuer
  | localVersusDepartmental (opinion : CouncilOpinion)
  | differentDepartmentRules | departmentVersusLocalGovernment
  | authorizedRegulationVersusLaw
  deriving Repr, DecidableEq

inductive Outcome where
  | insufficientFacts | article105ConditionsNotMet | refer (toBody : Authority) | seekStateCouncilOpinion | applyLocalByCouncilDecision
  deriving Repr, DecidableEq

/-- `none` means that the facts needed to identify a statutory route have not
been established. The stated routes presuppose incompatible rules on the same
matter and, where the statute requires it, undetermined application. -/
def referral : Option Residual → Outcome
  | none => .insufficientFacts
  | some .oldSpecialNewGeneralLaws | some .authorizedRegulationVersusLaw => .refer .standingCommittee
  | some .oldSpecialNewGeneralAdmin | some .differentDepartmentRules
  | some .departmentVersusLocalGovernment => .refer .stateCouncil
  | some .oldSpecialNewGeneralLocalSameIssuer => .refer .issuingBody
  | some (.localVersusDepartmental .pending) => .seekStateCouncilOpinion
  | some (.localVersusDepartmental .preferLocal) => .applyLocalByCouncilDecision
  | some (.localVersusDepartmental .preferDepartmental) => .refer .standingCommittee

/-- Art. 105: laws on the same matter, with opposing specialness and newness,
and an established inability to determine applicability. -/
def art105Laws (sameMatter inconsistent cannotDetermine : Bool) (p : Preference) : Outcome :=
  match p.special, p.newer with
  | some s, some n =>
    if sameMatter && inconsistent && cannotDetermine && s != n then referral (some .oldSpecialNewGeneralLaws)
    else .article105ConditionsNotMet
  | _, _ => .article105ConditionsNotMet

theorem local_rank_needs_territory (territory province : Bool) :
    higher .localRegulation .localGovernmentRule territory province = territory ∧
    higher .localGovernmentRule .localGovernmentRule territory province = province := by
  exact ⟨rfl, rfl⟩

theorem equal_rule_ranks (territory province : Bool) :
    higher .departmentalRule .localGovernmentRule territory province = false ∧
    higher .localGovernmentRule .departmentalRule territory province = false ∧
    higher .departmentalRule .departmentalRule territory province = false := by decide +revert

theorem outside_variation_territory (v : Variation) (k : Kind) (authorized : Bool) :
    art101Applies v k false authorized = false := by cases k <;> rfl

theorem aligned_preferences (s : Side) :
    art103Select true ⟨some s, some s⟩ = some s ∧
    art103Select true ⟨some s, none⟩ = some s ∧ art103Select true ⟨none, some s⟩ = some s := by
  cases s <;> decide

theorem different_issuer_no_art103_choice (p : Preference) : art103Select false p = none := rfl

theorem conflicting_preferences (s n : Side) (h : s ≠ n) :
    art103Select true ⟨some s, some n⟩ = none ∧
    art105Laws true true true ⟨some s, some n⟩ = .refer .standingCommittee := by
  cases s <;> cases n <;> first | contradiction | decide

theorem favorable_retroactivity (special protective : Bool) :
    art104PastFacts special protective = true ↔ special = true ∧ protective = true := by
  simp [art104PastFacts]

theorem referral_requires_evidence (r : Residual) : referral (some r) ≠ .insufficientFacts := by
  cases r <;> try decide
  rename_i opinion
  cases opinion <;> decide

theorem department_local_routes :
    referral (some (.localVersusDepartmental .pending)) = .seekStateCouncilOpinion ∧
    referral (some (.localVersusDepartmental .preferLocal)) = .applyLocalByCouncilDecision ∧
    referral (some (.localVersusDepartmental .preferDepartmental)) = .refer .standingCommittee ∧
    referral none = .insufficientFacts := by decide

end CnLaw.Semantics.Legislation
