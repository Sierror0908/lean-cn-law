import Std

/-! Civil Code 46–48, 1121 and the SPC Succession Interpretation I, Article 1. -/
namespace CnLaw.Semantics.DeclarationOfDeath

/-- Includes the evidence required from the competent authority under Article 46(2). -/
inductive Disappearance
  | ordinary
  | accident (certifiedCannotSurvive : Bool)
  deriving DecidableEq

/-- Elapsed years are completed statutory years of disappearance, supplied by the fact finder. -/
def mayApply (interested : Bool) (cause : Disappearance) (years : Nat) : Bool :=
  interested && match cause with
  | .ordinary => decide (4 ≤ years)
  | .accident certified => certified || decide (2 ≤ years)

theorem ordinary_application_iff (i : Bool) (y : Nat) :
    mayApply i .ordinary y = true ↔ i = true ∧ 4 ≤ y := by
  simp [mayApply]

theorem accident_application_iff (i c : Bool) (y : Nat) :
    mayApply i (.accident c) y = true ↔ i = true ∧ (c = true ∨ 2 ≤ y) := by
  simp [mayApply]

/-- Article 47 orders the court to declare death on competing applications for this same person. -/
def mandatoryOnCompetition (deathApplicationByInterested missingApplicationByInterested : Bool)
    (cause : Disappearance) (years : Nat) : Bool :=
  missingApplicationByInterested && mayApply deathApplicationByInterested cause years

theorem competing_applications_iff (d m : Bool) (c : Disappearance) (y : Nat) :
    mandatoryOnCompetition d m c y = true ↔ m = true ∧ mayApply d c y = true := by
  simp [mandatoryOnCompetition]

/-- Ordinary and accident dates are taken from the court's declaration. -/
inductive DeathDeclaration where
  | ordinary (judgmentDate : Nat)
  | accident (judgmentDate accidentDate : Nat)
  deriving DecidableEq

def deemedDate : DeathDeclaration → Nat
  | .ordinary judgment => judgment
  | .accident _ accident => accident

inductive DeathEvidence where
  | pending
  | physiological (deathDate : Nat)
  | declared (judgment : DeathDeclaration)

/-- Civil Code 1121(1) and Succession Interpretation I 1: the date succession opens. -/
def successionStarts : DeathEvidence → Option Nat
  | .pending => none
  | .physiological date => some date
  | .declared declaration => some (deemedDate declaration)

theorem succession_dates (physical judgment accident : Nat) :
    successionStarts .pending = none ∧
    successionStarts (.physiological physical) = some physical ∧
    successionStarts (.declared (.ordinary judgment)) = some judgment ∧
    successionStarts (.declared (.accident judgment accident)) = some accident := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem accident_date_independent_of_judgment (first second accident : Nat) :
    successionStarts (.declared (.accident first accident)) =
      successionStarts (.declared (.accident second accident)) := rfl

theorem application_boundaries :
    mayApply true .ordinary 3 = false ∧ mayApply true .ordinary 4 = true ∧
    mayApply true (.accident false) 1 = false ∧ mayApply true (.accident false) 2 = true ∧
    mayApply true (.accident true) 0 = true ∧ mayApply false (.accident true) 4 = false := by
  decide

end CnLaw.Semantics.DeclarationOfDeath
