import Init.Omega

namespace CnLaw.Semantics.CivilProcedureAndCompensation

/-- Personal injury 2022 arts. 12, 15: compensation years at completed age.
    The applicable annual standard, disability level, statutory adjustments,
    entitlement and factual proof are external inputs, not inferred here. -/
def personalInjuryYears (completedAge : Nat) : Nat :=
  max 5 (20 - (completedAge - 60))

def deathCompensationBaseline (annualStandardFen completedAge : Nat) : Nat :=
  annualStandardFen * personalInjuryYears completedAge

theorem personalInjuryYearsBounded (age : Nat) :
    5 ≤ personalInjuryYears age ∧ personalInjuryYears age ≤ 20 := by
  unfold personalInjuryYears
  omega

theorem personalInjuryYears_antitone_and_piecewise (a b : Nat) :
    (a ≤ b → personalInjuryYears b ≤ personalInjuryYears a) ∧
    (a ≤ 60 → personalInjuryYears a = 20) ∧
    (75 ≤ a → personalInjuryYears a = 5) := by
  unfold personalInjuryYears
  refine ⟨?_, ?_, ?_⟩
  · intro h; omega
  · intro h; omega
  · intro h; omega

theorem deathCompensationBaseline_bounds (annualStandardFen completedAge : Nat) :
    5 * annualStandardFen ≤ deathCompensationBaseline annualStandardFen completedAge ∧
    deathCompensationBaseline annualStandardFen completedAge ≤ 20 * annualStandardFen := by
  unfold deathCompensationBaseline
  have ⟨hlo, hhi⟩ := personalInjuryYearsBounded completedAge
  rw [Nat.mul_comm 5 annualStandardFen, Nat.mul_comm 20 annualStandardFen]
  exact ⟨Nat.mul_le_mul_left annualStandardFen hlo, Nat.mul_le_mul_left annualStandardFen hhi⟩

theorem personalInjuryAgeCutoffs :
    personalInjuryYears 59 = 20 ∧ personalInjuryYears 60 = 20 ∧
    personalInjuryYears 61 = 19 ∧ personalInjuryYears 74 = 6 ∧
    personalInjuryYears 75 = 5 ∧ personalInjuryYears 76 = 5 := by decide

end CnLaw.Semantics.CivilProcedureAndCompensation
