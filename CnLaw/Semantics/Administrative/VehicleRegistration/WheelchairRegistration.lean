import Lean

/-! Registration screening for otherwise-qualified applicants for a motorized
wheelchair plate. The local basis and evidence need checking before invoking
the model. See the Phase III source mapping for the Beijing and Hangzhou cases. -/

namespace CnLaw.Semantics.WheelchairRegistration

structure Applicant where
  /-- Residence for routing is a separate fact from household registration. -/
  residesHere : Option Bool
  localHukou : Option Bool
  /-- A verified local residence-registration credential or residence permit. -/
  localResidenceDocument : Option Bool
  /-- All other requirements for the particular pathway, including disability,
  safety, vehicle and registration documents. -/
  otherRequirements : Option Bool
  deriving DecidableEq

inductive LocalRequirement where
  | hukouRequired
  | residenceDocumentAlternative
  deriving DecidableEq

/-- Whether this office is the residence-based filing office, where that rule applies. -/
def residenceBasedOffice (a : Applicant) : Option Bool := a.residesHere

def localityEvidence (rule : LocalRequirement) (a : Applicant) : Option Bool := do
  let hukou ← a.localHukou
  match rule with
  | .hukouRequired => some hukou
  | .residenceDocumentAlternative => if hukou then some true else a.localResidenceDocument

/-- Check the specified local filing path, using the applicable version
selected by the caller. A positive screen does not establish actual registration. -/
def screen (rule : LocalRequirement) (a : Applicant) : Option Bool := do
  if !(← a.residesHere) then some false
  else if !(← a.otherRequirements) then some false
  else localityEvidence rule a

theorem office_independent_of_hukou (a : Applicant) (hukou : Option Bool) :
    residenceBasedOffice { a with localHukou := hukou } = residenceBasedOffice a := rfl

theorem local_hukou_gate_ignores_residence_document (a : Applicant) (doc : Option Bool) :
    screen .hukouRequired { a with localResidenceDocument := doc } = screen .hukouRequired a := rfl

theorem not_residing_here (rule : LocalRequirement) (a : Applicant)
    (h : a.residesHere = some false) : screen rule a = some false := by
  simp [screen, h]

theorem other_requirements_stay_required (rule : LocalRequirement) (a : Applicant)
    (local_ : a.residesHere = some true) (failed : a.otherRequirements = some false) :
    screen rule a = some false := by
  simp [screen, local_, failed]

theorem alternative_preserves_local_hukou_path (a : Applicant) (local_ : a.residesHere = some true)
    (qualified : a.otherRequirements = some true) (hukou : a.localHukou = some true) :
    screen .residenceDocumentAlternative a = some true := by
  simp [screen, localityEvidence, local_, qualified, hukou]

theorem nonlocal_hukou_uses_residence_document (a : Applicant) (local_ : a.residesHere = some true)
    (qualified : a.otherRequirements = some true) (hukou : a.localHukou = some false) :
    screen .hukouRequired a = some false ∧
      screen .residenceDocumentAlternative a = a.localResidenceDocument := by
  simp [screen, localityEvidence, local_, qualified, hukou]

theorem identical_residence_comparison :
    let a : Applicant := ⟨some true, some true, some true, some true⟩
    let b : Applicant := { a with localHukou := some false }
    residenceBasedOffice a = residenceBasedOffice b ∧
      screen .hukouRequired a = some true ∧ screen .hukouRequired b = some false ∧
      screen .residenceDocumentAlternative a = some true ∧
      screen .residenceDocumentAlternative b = some true := by decide

end CnLaw.Semantics.WheelchairRegistration
