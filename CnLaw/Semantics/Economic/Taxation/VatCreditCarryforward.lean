import Lean

namespace CnLaw.Semantics.VatCreditCarryforward

/-- Confirmed general-item amounts in fen under the official new return.
Only the 0B05/0B06 intermediates may be negative in this slice. -/
structure Period where
  output : Nat
  current : Nat
  transfer : Nat

def available (opening : Int) (p : Period) : Int :=
  (p.current : Int) + opening - (p.transfer : Int)

/-- Signed value printed by the 0B06 formula; a negative result is not a
discretionary credit or an independent eligibility decision. -/
def actual (opening : Int) (p : Period) : Int :=
  min (available opening p) (p.output : Int)

def dueBeforeAdjustments (opening : Int) (p : Period) : Int :=
  (p.output : Int) - actual opening p

def ending (opening : Int) (p : Period) : Int :=
  available opening p - actual opening p

theorem nonnegative_rows (opening : Int) (p : Period) :
    0 ≤ dueBeforeAdjustments opening p ∧ 0 ≤ ending opening p := by
  constructor
  · have h := Int.min_le_right (available opening p) (p.output : Int)
    simpa [dueBeforeAdjustments, actual] using (Int.sub_nonneg.mpr h)
  · have h := Int.min_le_left (available opening p) (p.output : Int)
    simpa [ending, actual] using (Int.sub_nonneg.mpr h)

theorem negative_available (opening : Int) (p : Period)
    (h : available opening p < 0) :
    actual opening p = available opening p ∧ ending opening p = 0 ∧
      dueBeforeAdjustments opening p = (p.output : Int) - available opening p := by
  have hp : (0 : Int) ≤ (p.output : Int) := Int.natCast_nonneg _
  have hmin : actual opening p = available opening p := Int.min_eq_left (by omega)
  simp [hmin, ending, dueBeforeAdjustments]

/-- From a nonnegative confirmed opening balance, the second period always
uses the computed first ending balance, not a second external opening value. -/
def secondOpening (opening : Nat) (first : Period) : Int :=
  ending (opening : Int) first

theorem secondOpening_nonnegative (opening : Nat) (first : Period) :
    0 ≤ secondOpening opening first := (nonnegative_rows (opening : Int) first).2

theorem two_period_formula_balance (opening : Int) (a b : Period) :
    actual opening a + actual (ending opening a) b + ending (ending opening a) b +
      (a.transfer : Int) + (b.transfer : Int) =
    opening + (a.current : Int) + (b.current : Int) := by
  unfold ending available
  omega

theorem acceptance_signed_and_ordinary :
    available 1000 ⟨10000, 2000, 4500⟩ = -1500 ∧
    actual 1000 ⟨10000, 2000, 4500⟩ = -1500 ∧
    dueBeforeAdjustments 1000 ⟨10000, 2000, 4500⟩ = 11500 ∧
    secondOpening 1000 ⟨10000, 2000, 4500⟩ = 0 ∧
    secondOpening 25 ⟨20, 10, 0⟩ = 15 ∧
    ending (secondOpening 25 ⟨20, 10, 0⟩) ⟨19, 5, 1⟩ = 0 ∧
    dueBeforeAdjustments (secondOpening 14 ⟨14, 0, 0⟩) ⟨4, 0, 0⟩ = 4 ∧
    ending (secondOpening 12 ⟨0, 0, 0⟩) ⟨0, 0, 0⟩ = 12 := by decide

end CnLaw.Semantics.VatCreditCarryforward
