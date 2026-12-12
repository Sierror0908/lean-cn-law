import CnLaw.Generated.Social.LaborContractLawImpl

/-!
# Selection of the full-time monthly minimum wage across localities

Article 14 of the Implementing Regulation of the Labor Contract Law (State Council
Order No. 535, effective 2008-09-18). This module selects a standard, not actual wages
owed. The caller must establish that Article 14 governs the full-time employment at
issue. The special rule for cross-region agency dispatch under Labor Contract Law
Article 61 is outside scope. The model does not determine the places, period, local
tier, or the existence, content or validity of an agreement.
-/

namespace CnLaw.Semantics.CrossLocalMinimumWage

def article14 : Sec := Generated.LaborContractLawImpl.sec_14

/-- Rates are exact fen per month for the same verified period. -/
structure Facts where
  /-- Whether the place of contract performance and the employer's registered place differ. -/
  differentPlaces : Option Bool
  performanceFen : Option Nat
  registrationFen : Option Nat
  /-- Whether the parties have clearly agreed to apply the registered place's rules.
  `some false` means verified absence of such an agreement, not missing evidence. -/
  agreedRegistrationRules : Option Bool

/-- The source and amount of the selected monthly standard. -/
inductive Selection where
  | performance (fen : Nat)
  | registration (fen : Nat)
  deriving DecidableEq, Repr

/-- Select within the scope of Article 14. Supply verified facts and use `none`
for unknown facts. A return value of `none` means this check cannot select a standard.
Zero input is invalid. With unequal places established, a known absence of the
agreement makes the registration rate unnecessary, and a known non-higher
registration rate makes the agreement fact unnecessary. -/
def selectMonthlyMinimum (f : Facts) : Option Selection := do
  let performance ← f.performanceFen
  if f.differentPlaces ≠ some true ∨ performance = 0 ∨ f.registrationFen = some 0 then
    none
  else if f.agreedRegistrationRules = some false then
    some (.performance performance)
  else do
    let registration ← f.registrationFen
    if registration ≤ performance then
      some (.performance performance)
    else if f.agreedRegistrationRules = some true then
      some (.registration registration)
    else
      none

theorem registration_iff (f : Facts) (fen : Nat) :
    selectMonthlyMinimum f = some (.registration fen) ↔
      f.differentPlaces = some true ∧ f.agreedRegistrationRules = some true ∧
      f.registrationFen = some fen ∧ ∃ p, f.performanceFen = some p ∧ 0 < p ∧ p < fen := by
  cases f with
  | mk places performance registration agreement =>
    rcases places with _ | (_ | _) <;> rcases agreement with _ | (_ | _) <;>
      rcases performance with _ | p <;> rcases registration with _ | r <;>
      simp [selectMonthlyMinimum]
    all_goals (repeat' split) <;> (try simp_all) <;> omega

theorem performance_iff (f : Facts) (fen : Nat) :
    selectMonthlyMinimum f = some (.performance fen) ↔
      f.differentPlaces = some true ∧ f.performanceFen = some fen ∧
      0 < fen ∧ f.registrationFen ≠ some 0 ∧
      (f.agreedRegistrationRules = some false ∨
        ∃ r, f.registrationFen = some r ∧ r ≤ fen) := by
  cases f with
  | mk places performance registration agreement =>
    rcases places with _ | (_ | _) <;> rcases agreement with _ | (_ | _) <;>
      rcases performance with _ | p <;> rcases registration with _ | r <;>
      simp [selectMonthlyMinimum]
    all_goals (repeat' split) <;> (try simp_all) <;> omega

theorem pending_iff (f : Facts) :
    selectMonthlyMinimum f = none ↔
      f.differentPlaces ≠ some true ∨ f.performanceFen = none ∨
      f.performanceFen = some 0 ∨ f.registrationFen = some 0 ∨
      (f.agreedRegistrationRules ≠ some false ∧ f.registrationFen = none) ∨
      (f.agreedRegistrationRules = none ∧
        ∃ p r, f.performanceFen = some p ∧ f.registrationFen = some r ∧ p < r) := by
  cases f with
  | mk places performance registration agreement =>
    rcases places with _ | (_ | _) <;> rcases agreement with _ | (_ | _) <;>
      rcases performance with _ | p <;> rcases registration with _ | r <;>
      simp [selectMonthlyMinimum]
    all_goals (repeat' split) <;> (try simp_all) <;> omega

theorem zero_rates_pending (places agreement : Option Bool) (p r : Option Nat) :
    selectMonthlyMinimum ⟨places, some 0, r, agreement⟩ = none ∧
    selectMonthlyMinimum ⟨places, p, some 0, agreement⟩ = none := by
  constructor <;> rw [pending_iff] <;> simp

theorem one_fen_boundary (p : Nat) (hp : 0 < p) :
    selectMonthlyMinimum ⟨some true, some p, some p, some true⟩ =
      some (.performance p) ∧
    selectMonthlyMinimum ⟨some true, some p, some (p + 1), some true⟩ =
      some (.registration (p + 1)) ∧
    selectMonthlyMinimum ⟨some true, some p, some (p + 1), some false⟩ =
      some (.performance p) ∧
    selectMonthlyMinimum ⟨some true, some p, some (p + 1), none⟩ = none := by
  have nz : p ≠ 0 := by omega
  simp [selectMonthlyMinimum, nz]

-- Hypothetical standards, not published rates for named localities.
example :
    selectMonthlyMinimum ⟨some true, some 250000, some 280000, some false⟩ =
      some (.performance 250000) ∧
    selectMonthlyMinimum ⟨some true, some 250000, some 280000, some true⟩ =
      some (.registration 280000) ∧
    selectMonthlyMinimum ⟨some true, some 250000, some 240000, some true⟩ =
      some (.performance 250000) := by decide

end CnLaw.Semantics.CrossLocalMinimumWage
