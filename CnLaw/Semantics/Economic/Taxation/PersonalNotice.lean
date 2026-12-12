import Init

/-!
An organisation may receive a notice while the person whose conduct is
being reviewed remains unaware of it. Check whether that person knew the
required content in time and could act in the verified period.
-/
namespace CnLaw.Semantics.PersonalNotice

structure Evidence where
  /-- Receipt by the organisation is recorded separately from personal knowledge. -/
  organisationReceived : Option Bool
  /-- The person knew the material content. -/
  knowsContent : Option Bool
  /-- Knowledge was established in time under the applicable rule. -/
  timelyKnowledge : Option Bool
  /-- The person could perform or cooperate during the applicable opportunity. -/
  practicalOpportunity : Option Bool
  deriving DecidableEq, Repr

/-- Check the evidence of opportunity to act without inferring knowledge
from receipt, timeliness from transmission, or ability from knowledge. -/
def personalOpportunity (facts : Evidence) : Option Bool :=
  if facts.knowsContent = some false ∨ facts.timelyKnowledge = some false ∨
      facts.practicalOpportunity = some false then some false
  else if facts.knowsContent = some true ∧ facts.timelyKnowledge = some true ∧
      facts.practicalOpportunity = some true then some true
  else none

theorem opportunity_iff (facts : Evidence) :
    personalOpportunity facts = some true ↔
      facts.knowsContent = some true ∧ facts.timelyKnowledge = some true ∧
      facts.practicalOpportunity = some true := by
  unfold personalOpportunity
  split
  · rename_i contradicted
    constructor
    · intro h
      cases h
    · rintro ⟨known, timely, able⟩
      simp [known, timely, able] at contradicted
  · split <;> simp_all

theorem company_receipt_is_independent (r r' k t a : Option Bool) :
    personalOpportunity ⟨r, k, t, a⟩ = personalOpportunity ⟨r', k, t, a⟩ := rfl

theorem unproved_transmission (received : Option Bool) :
    personalOpportunity ⟨received, none, none, some true⟩ = none := rfl

theorem no_opportunity_despite_knowledge (received : Option Bool) :
    personalOpportunity ⟨received, some true, some true, some false⟩ = some false := rfl

end CnLaw.Semantics.PersonalNotice
