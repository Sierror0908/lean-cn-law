import CnLaw.Generated.Social.IllegalEmploymentCompensation
import Std.Tactic

/-! MOHRSS Order No. 9, effective 2011-01-01. The caller establishes the
applicable edition and facts. Only the disability component of Art. 3 is
computed. Treatment costs (Art. 4) and death benefits (Art. 6) are separate. -/

namespace CnLaw.Semantics.IllegalEmploymentCompensation

inductive UnitStatus where
  | noLicence | unregistered | unfiled | licenceRevoked
  | registrationRevoked | filingRevoked | other
  deriving DecidableEq

inductive Cause where
  | accident | occupationalDisease | other
  deriving DecidableEq

inductive Person where
  | employee (unit : UnitStatus)
  /-- The disability was caused by the employer's use of child labour. -/
  | childLabour
  | other
  deriving DecidableEq

def covered : Person → Bool
  | .employee .other | .other => false
  | .employee _ | .childLabour => true

structure Facts where
  person : Person
  cause : Cause
  deceased : Bool
  /-- Only a grade established by the Art. 3 labour capacity appraisal. -/
  assessedGrade : Option Nat
  /-- Prior-year average annual employee wage in the unit's work injury
  insurance pooling area, in fen. -/
  annualFen : Option Nat

def eligible (f : Facts) : Bool :=
  covered f.person && f.cause != .other && !f.deceased

/-- Art. 5. Only grades 1–10 enter this calculation. -/
private def factor (g : Nat) : Nat :=
  if g ≤ 7 then 18 - 2 * g else 11 - g

def awardFen (f : Facts) : Option Nat :=
  match f.assessedGrade, f.annualFen with
  | some g, some w =>
    if eligible f ∧ 1 ≤ g ∧ g ≤ 10 ∧ 0 < w then some (w * factor g) else none
  | _, _ => none

open CnLaw.Generated.IllegalEmploymentCompensation in
theorem source_paths :
    sec_2.hasPath [1] ∧ sec_2.hasPath [2] ∧ sec_3.hasPath [1] ∧ sec_3.hasPath [2] ∧
    sec_5.hasPath [1] ∧ sec_5.hasPath [2] ∧ sec_5.hasPath [3] := by decide

theorem scope_iff (f : Facts) :
    eligible f = true ↔
      ((∃ u, f.person = .employee u ∧ u ≠ .other) ∨ f.person = .childLabour) ∧
      (f.cause = .accident ∨ f.cause = .occupationalDisease) ∧ f.deceased = false := by
  rcases f with ⟨(_|_|_), c, d, g, w⟩
  · rename_i u
    cases u <;> cases c <;> simp [eligible, covered]
  all_goals cases c <;> simp [eligible, covered]

theorem no_award_iff (f : Facts) :
    awardFen f = none ↔ eligible f = false ∨ f.assessedGrade = none ∨
      (∃ g, f.assessedGrade = some g ∧ (g = 0 ∨ 10 < g)) ∨
      f.annualFen = none ∨ f.annualFen = some 0 := by
  cases hg : f.assessedGrade <;> cases hw : f.annualFen <;>
    simp [awardFen, hg, hw]
  cases eligible f <;> simp <;> omega

theorem grade_table (f : Facts) (w : Nat) (he : eligible f) (hw : 0 < w) :
    let pay := fun g => awardFen { f with assessedGrade := some g, annualFen := some w }
    pay 1 = some (w * 16) ∧ pay 2 = some (w * 14) ∧ pay 3 = some (w * 12) ∧
    pay 4 = some (w * 10) ∧ pay 5 = some (w * 8) ∧ pay 6 = some (w * 6) ∧
    pay 7 = some (w * 4) ∧ pay 8 = some (w * 3) ∧ pay 9 = some (w * 2) ∧
    pay 10 = some w := by
  simp [awardFen, eligible, factor, hw] at *
  simp_all

theorem strict_drop (f : Facts) (g h w : Nat) (he : eligible f) (hw : 0 < w)
    (lo : 1 ≤ g) (lt : g < h) (hi : h ≤ 10) :
    ∃ a b, awardFen { f with assessedGrade := some g, annualFen := some w } = some a ∧
      awardFen { f with assessedGrade := some h, annualFen := some w } = some b ∧ b < a := by
  refine ⟨w * factor g, w * factor h, ?_, ?_, Nat.mul_lt_mul_of_pos_left ?_ hw⟩
  · exact ite_eq_left ⟨he, lo, by omega, hw⟩
  · exact ite_eq_left ⟨he, by omega, hi, hw⟩
  · unfold factor
    split <;> split <;> omega

def gradeEightExample : Facts :=
  ⟨.employee .noLicence, .accident, false, some 8, some 10000000⟩

theorem grade_eight_example : awardFen gradeEightExample = some 30000000 := by decide

end CnLaw.Semantics.IllegalEmploymentCompensation
