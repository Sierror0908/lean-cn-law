import Std

/-! VAT Law arts. 11, 14(2), effective 2026-01-01: conditional arithmetic only.
Input is an already established nonnegative, VAT-exclusive simplified-method base in fen.
Output is a statutory 3% benchmark, NOT a determination of actual liability, eligibility,
exemptions, time-limited relief, invoicing, prepayments or return-row amounts. -/
namespace CnLaw.Semantics.VatSimplifiedBaseline

/-- Exact amount in hundredths of one fen. No division or rounding. -/
def baselineHundredthsOfFen (netSalesFen : Nat) : Nat := 3 * netSalesFen

/-- Optional whole-fen representation of the benchmark. Not a rounding policy. -/
def exactBaselineFen? (netSalesFen : Nat) : Option Nat :=
  let t := baselineHundredthsOfFen netSalesFen
  if t % 100 = 0 then some (t / 100) else none

theorem wholeFen_iff (s f : Nat) :
    exactBaselineFen? s = some f ↔ 100 * f = 3 * s := by
  unfold exactBaselineFen? baselineHundredthsOfFen
  dsimp only
  split <;> simp_all <;> omega

theorem noWholeFen_iff (s : Nat) :
    exactBaselineFen? s = none ↔ ¬ ∃ f : Nat, 100 * f = 3 * s := by
  cases h : exactBaselineFen? s with
  | none =>
    simp only [true_iff]
    rintro ⟨f, hf⟩
    have := (wholeFen_iff s f).2 hf
    simp_all
  | some f =>
    have := (wholeFen_iff s f).1 h
    simp only [Option.some_ne_none, false_iff, Classical.not_not]
    exact ⟨f, this⟩

theorem baseline_mono (a b : Nat) (h : a ≤ b) :
    baselineHundredthsOfFen a ≤ baselineHundredthsOfFen b :=
  Nat.mul_le_mul_left 3 h

theorem baseline_strict (a b : Nat) (h : a < b) :
    baselineHundredthsOfFen a < baselineHundredthsOfFen b := by
  unfold baselineHundredthsOfFen
  omega

theorem baseline_add (a b : Nat) :
    baselineHundredthsOfFen (a + b) = baselineHundredthsOfFen a + baselineHundredthsOfFen b :=
  Nat.mul_add 3 a b

/-- Whole-yuan sales have a whole-fen statutory benchmark. -/
theorem wholeYuan_exact (yuan : Nat) : exactBaselineFen? (100 * yuan) = some (3 * yuan) := by
  apply (wholeFen_iff _ _).2
  omega

example : exactBaselineFen? 0 = some 0 := by decide
example : baselineHundredthsOfFen 1 = 3 ∧ exactBaselineFen? 1 = none := by decide
example : exactBaselineFen? 50 = none ∧ exactBaselineFen? (50 + 50) = some 3 := by decide
example : exactBaselineFen? 10000000 = some 300000 := by decide

end CnLaw.Semantics.VatSimplifiedBaseline
