import CnLaw.Generated.DatedReferenceData
import CnLaw.Semantics.Social.LaborDisputes.LaborDispute

namespace CnLaw.Semantics.DatedLaborReference

open CnLaw.DatedReference

/-- The same document identifier and article, but each paragraph has its own window. -/
def para (n : Nat) : Target := ⟨"labor_dispute_interp1", 32, 0, n⟩
def authority : Target := ⟨"labor_dispute_interp2", 21, 0, 1⟩

def liveAt (q : Target) (d : Day) : Bool :=
  match resolve Generated.windows q d with
  | .unique _ => true
  | _ => false

theorem partial_repeal_authority_recorded :
    (⟨authority, para 1, 20250901⟩ : RepealEvent) ∈ Generated.events := by decide

theorem authority_and_target_never_live_together (d : Nat) :
    liveAt authority d = true → liveAt (para 1) d = false := by
  intro h
  by_cases h₁ : d < 20250901
  · have h₂ : ¬ 20250901 ≤ d := by omega
    simp [liveAt, resolve, Generated.windows, Window.covers, authority, h₂] at h
  · have h₂ : 20210101 ≤ d := by omega
    simp [liveAt, resolve, Generated.windows, Window.covers, para, h₁]

theorem paragraph_liveness_agrees (paragraph d : Nat) :
    liveAt (para paragraph) d =
      decide (LaborDispute.interp1Article32ParagraphStatus paragraph d = some .inForce) := by
  by_cases h₁ : d < 20210101
  · have ha : ¬ 20210101 ≤ d := by omega
    by_cases hp : paragraph = 1 <;> by_cases hq : paragraph = 2
    all_goals simp [liveAt, resolve, Generated.windows, Window.covers, para,
      LaborDispute.interp1Article32ParagraphStatus, h₁, ha, hp, hq] <;> simp [Ne.symm hp, Ne.symm hq]
  · have ha : 20210101 ≤ d := by omega
    by_cases hb : d < 20250901
    all_goals
      have hc : (decide (20250901 ≤ d)) = !decide (d < 20250901) := by
        by_cases hx : d < 20250901
        · have hh : ¬ 20250901 ≤ d := by omega
          simp [hx, hh]
        · have hh : 20250901 ≤ d := by omega
          simp [hx, hh]
      by_cases hp : paragraph = 1 <;> by_cases hq : paragraph = 2
      all_goals simp [liveAt, resolve, Generated.windows, Window.covers, para,
        LaborDispute.interp1Article32ParagraphStatus, h₁, ha, hb, hc, hp, hq] <;> simp [Ne.symm hp, Ne.symm hq]
end CnLaw.Semantics.DatedLaborReference
