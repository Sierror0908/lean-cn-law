import Lean

namespace CnLaw.Semantics.VatAdditionalCredit

/-- Confirmed general-item amounts in integer fen, for applicable taxpayers only.
The arithmetic does not validate signs of the underlying items, eligibility,
accrual rates, source rounding or acceptance of a return. -/
structure Inputs where
  opening : Int
  accrued : Int
  excluded : Int
  adjustment : Int

def available (i : Inputs) := i.opening + i.accrued - i.excluded - i.adjustment

private def printedMinimum (i : Inputs) (due : Int) := min (available i) due

private def literalEnding (i : Inputs) (due : Int) := available i - printedMinimum i due

/-- A negative column 6 is outside this filing model, not a zero.
Only call for applicable taxpayers; eligibility is established upstream.
The caller supplies the confirmed nonnegative general-item 0B07 as d, in fen.
First component: col 7 = 0B09; second: col 8. -/
private def arithmeticRows (i : Inputs) (d : Nat) : Option (Int × Int) :=
  if 0 ≤ available i then some (printedMinimum i ((d : Int)),
    literalEnding i ((d : Int))) else none

private theorem nonnegative_bridge (i : Inputs) (d : Nat) (h : 0 ≤ available i) :
    arithmeticRows i d = some (min (available i) ((d : Int)),
      available i - min (available i) ((d : Int))) := by
  simp [arithmeticRows, h, printedMinimum, literalEnding]

private theorem available_binds (i : Inputs) (d : Nat) (h : 0 ≤ available i)
    (hb : available i ≤ (d : Int)) :
    arithmeticRows i d = some (available i, 0) := by
  simp [nonnegative_bridge _ _ h, Int.min_eq_left hb]

private theorem due_binds (i : Inputs) (d : Nat) (h : (d : Int) ≤ available i) :
    arithmeticRows i d = some ((d : Int), available i - (d : Int)) := by
  have hd := Int.natCast_nonneg d
  simp [nonnegative_bridge i d (by omega), Int.min_eq_right h]

private theorem zero_due (i : Inputs) (d : Nat) (h : 0 ≤ available i)
    (hz : (d : Int) = 0) : arithmeticRows i d = some (0, available i) := by
  simpa [hz] using due_binds i d (by omega)

private theorem accepted_balance (i : Inputs) (d : Nat) (a e : Int)
    (h : arithmeticRows i d = some (a,e)) :
    0 ≤ a ∧ a ≤ (d : Int) ∧ 0 ≤ e ∧
    a + e + i.excluded + i.adjustment = i.opening + i.accrued := by
  unfold arithmeticRows at h
  split at h
  · rename_i hg
    cases h
    unfold literalEnding printedMinimum
    have hd := Int.natCast_nonneg d
    have hl := Int.min_le_left (available i) ((d : Int))
    have hr := Int.min_le_right (available i) ((d : Int))
    have hn := Int.le_min.mpr (And.intro hg hd)
    unfold available at *
    omega
  · contradiction

/-- An out-of-slice result requires review. Negative opening balance is
retained. Column 4 and 5 are nonnegative deduction magnitudes in this API,
not signed changes. The caller verifies applicability and source amounts. -/
def rows (i : Inputs) (d : Nat) : Option (Int × Int) :=
  if 0 ≤ i.excluded ∧ 0 ≤ i.adjustment then arithmeticRows i d else none

theorem requires_review_iff (i : Inputs) (d : Nat) :
    rows i d = none ↔ i.excluded < 0 ∨ i.adjustment < 0 ∨ available i < 0 := by
  by_cases h : 0 ≤ i.excluded ∧ 0 ≤ i.adjustment
  · by_cases v : 0 ≤ available i
    · simp [rows, h, arithmeticRows, v, Int.not_lt.mpr h.1, Int.not_lt.mpr h.2,
        Int.not_lt.mpr v]
    · simp [rows, h, arithmeticRows, v, Int.not_le.mp v]
  · have bad : i.excluded < 0 ∨ i.adjustment < 0 := by omega
    simp [rows, h, bad.elim (fun a => Or.inl a) (fun b => Or.inr (Or.inl b))]

theorem supported_formula (i : Inputs) (d : Nat)
    (hx : 0 ≤ i.excluded) (hy : 0 ≤ i.adjustment) (h : 0 ≤ available i) :
    rows i d = some (min (available i) (d : Int), available i - min (available i) (d : Int)) := by
  simp [rows, hx, hy, nonnegative_bridge i d h]

theorem accepted_conserves (i : Inputs) (d : Nat) (a e : Int)
    (h : rows i d = some (a,e)) :
    0 ≤ a ∧ a ≤ (d : Int) ∧ 0 ≤ e ∧
    a + e + i.excluded + i.adjustment = i.opening + i.accrued := by
  by_cases hg : 0 ≤ i.excluded ∧ 0 ≤ i.adjustment
  · exact accepted_balance i d a e (by simpa [rows, hg] using h)
  · simp [rows, hg] at h

theorem when_due_is_zero (i : Inputs) (hx : 0 ≤ i.excluded) (hy : 0 ≤ i.adjustment)
    (h : 0 ≤ available i) : rows i 0 = some (0, available i) := by
  simpa [rows, hx, hy] using zero_due i 0 h (by decide)

theorem when_credit_is_small (i : Inputs) (d : Nat)
    (hx : 0 ≤ i.excluded) (hy : 0 ≤ i.adjustment)
    (h : 0 ≤ available i) (cap : available i ≤ (d : Int)) :
    rows i d = some (available i, 0) := by
  simpa [rows, hx, hy] using available_binds i d h cap

theorem when_due_is_small (i : Inputs) (d : Nat)
    (hx : 0 ≤ i.excluded) (hy : 0 ≤ i.adjustment)
    (cap : (d : Int) ≤ available i) :
    rows i d = some ((d : Int), available i - (d : Int)) := by
  simpa [rows, hx, hy] using due_binds i d cap

theorem verified_cases :
    rows ⟨0,0,0,-12⟩ 7 = none ∧ rows ⟨0,0,-12,0⟩ 7 = none ∧
    rows ⟨-10,15,0,0⟩ 7 = some (5,0) ∧
    rows ⟨0,0,0,1⟩ 0 = none ∧ rows ⟨0,0,0,1⟩ 7 = none ∧
    rows ⟨5,8,2,3⟩ 6 = some (6,2) := by decide

end CnLaw.Semantics.VatAdditionalCredit
