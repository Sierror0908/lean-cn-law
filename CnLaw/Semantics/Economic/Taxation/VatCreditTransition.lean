import Lean

/-!
# VAT general-method credit and the legacy-to-new return bridge

This bounded model takes independently validated amounts in fen. It uses the
legacy return's general-items column with rows 15 and 16 zero, and transfers
only its row 20 balance to the new return's general-items row 0B03. The
computed tax is before any additional credit; it equals legacy row 19 only
when the actual additional credit applied is zero. It does not decide credit
eligibility, refund entitlement, or which taxpayers used a pilot form. See docs/vat-credit-transition.md.
-/

namespace CnLaw.Semantics.VatCreditTransition

structure LegacyInputs where
  outputFen : Nat
  inputFen : Nat
  openingFen : Nat
  transferOutFen : Nat
  deriving DecidableEq, Repr

structure LegacyRows where
  availableFen : Nat
  usedFen : Nat
  /-- Tax before actual additional credit (加计抵减). -/
  dueBeforeAdditionalCreditFen : Nat
  endingFen : Nat
  deriving DecidableEq, Repr

/-- The numeric split shared by the three ordinary coverage cases. -/
def split (output available : Nat) : LegacyRows :=
  let used := min output available
  ⟨available, used, output - used, available - used⟩

/-- Outside the nonnegative-available-credit slice, reject rather than silently truncating. -/
def computeLegacy (i : LegacyInputs) : Option LegacyRows :=
  if i.transferOutFen ≤ i.inputFen + i.openingFen then
    some (split i.outputFen (i.inputFen + i.openingFen - i.transferOutFen))
  else none

/-- Caller-verified facts for the same taxpayer and consecutive tax periods.
The immediately preceding period used the legacy form (use its effective
balance after any correction), and this period is the first to use the published
new form. These flags neither infer filing dates or pilot status nor prevent
repeated calls. -/
structure Transition where
  previousWasLegacy : Bool
  firstOnNew : Bool
  deriving DecidableEq, Repr

/-- Copy the confirmed legacy row-20 balance to general-items row 0B03.
This handoff is independent of the tax before or after additional credit. -/
def newOpening (t : Transition) (legacyEnding : Nat) : Option Nat :=
  if t.previousWasLegacy && t.firstOnNew then some legacyEnding else none

/-- End-to-end bridge for the supported legacy computation. -/
def migrate (t : Transition) (i : LegacyInputs) : Option Nat := do
  let rows ← computeLegacy i
  newOpening t rows.endingFen

theorem used_le_both (o a : Nat) :
    (split o a).usedFen ≤ o ∧ (split o a).usedFen ≤ a := by
  exact ⟨Nat.min_le_left o a, Nat.min_le_right o a⟩

theorem split_conserves (o a : Nat) :
    (split o a).usedFen + (split o a).dueBeforeAdditionalCreditFen = o ∧
    (split o a).usedFen + (split o a).endingFen = a := by
  have h := used_le_both o a
  change min o a + (o - min o a) = o ∧ min o a + (a - min o a) = a
  change min o a ≤ o ∧ min o a ≤ a at h
  omega

theorem split_branches (o a : Nat) :
    ((split o a).dueBeforeAdditionalCreditFen > 0 ↔ a < o) ∧
    ((split o a).endingFen > 0 ↔ o < a) ∧
    (((split o a).dueBeforeAdditionalCreditFen = 0) ∧ ((split o a).endingFen = 0) ↔ o = a) := by
  change ((o - min o a > 0) ↔ a < o) ∧
    ((a - min o a > 0) ↔ o < a) ∧
    (((o - min o a = 0) ∧ (a - min o a = 0)) ↔ o = a)
  by_cases h : o ≤ a
  · rw [Nat.min_eq_left h]
    omega
  · rw [Nat.min_eq_right (by omega)]
    omega

theorem computeLegacy_none_iff (i : LegacyInputs) :
    computeLegacy i = none ↔ i.inputFen + i.openingFen < i.transferOutFen := by
  simp [computeLegacy, ite_eq_right_iff, Nat.not_le]

theorem newOpening_some_iff (t : Transition) (e opening : Nat) :
    newOpening t e = some opening ↔
      t.previousWasLegacy = true ∧ t.firstOnNew = true ∧ e = opening := by
  cases t with
  | mk old first => cases old <;> cases first <;> simp [newOpening]

theorem migrate_preserves_ending (t : Transition) (i : LegacyInputs) (r : LegacyRows)
    (h : computeLegacy i = some r) (old : t.previousWasLegacy = true)
    (first : t.firstOnNew = true) :
    migrate t i = some r.endingFen := by
  simp [migrate, h, newOpening, old, first]

theorem migrate_refuses_nonlegacy (t : Transition) (i : LegacyInputs)
    (h : t.previousWasLegacy = false) : migrate t i = none := by
  cases he : computeLegacy i <;> simp [migrate, he, newOpening, h]

theorem migrate_refuses_later_filing (t : Transition) (i : LegacyInputs)
    (h : t.firstOnNew = false) : migrate t i = none := by
  cases he : computeLegacy i <;> simp [migrate, he, newOpening, h]

theorem acceptance_three_cases :
    computeLegacy ⟨13000, 6500, 1500, 500⟩ = some ⟨7500, 7500, 5500, 0⟩ ∧
    computeLegacy ⟨7500, 6500, 1500, 500⟩ = some ⟨7500, 7500, 0, 0⟩ ∧
    computeLegacy ⟨3000, 6500, 1500, 500⟩ = some ⟨7500, 3000, 0, 4500⟩ := by
  decide

/-- A 55-yuan pre-credit amount is distinct from the 50-yuan row 19
when a separately verified additional credit of 5 yuan applies. The 0B03
handoff below still receives the zero row-20 balance. -/
theorem acceptance_additional_credit_boundary :
    ((computeLegacy ⟨13000, 6500, 1500, 500⟩).map
      LegacyRows.dueBeforeAdditionalCreditFen) = some 5500 ∧
    5500 - 500 = (5000 : Nat) ∧
    migrate ⟨true, true⟩ ⟨13000, 6500, 1500, 500⟩ = some 0 := by
  decide

theorem acceptance_bridge :
    migrate ⟨true, true⟩ ⟨3000, 6500, 1500, 500⟩ = some 4500 ∧
    migrate ⟨true, true⟩ ⟨7500, 6500, 1500, 500⟩ = some 0 ∧
    migrate ⟨false, true⟩ ⟨3000, 6500, 1500, 500⟩ = none ∧
    migrate ⟨true, false⟩ ⟨3000, 6500, 1500, 500⟩ = none ∧
    migrate ⟨true, true⟩ ⟨3000, 30, 0, 31⟩ = none := by
  decide

end CnLaw.Semantics.VatCreditTransition
