import CnLaw.Semantics.Economic.Taxation.VatRateEdges

namespace CnLaw.Semantics.VatDomesticOutput

open CnLaw.Semantics.VatRateEdges (Rate)

/-- Unit = one hundredth of one RMB fen, not one fen. -/
def exactHundredthsFen (r : Rate) (netSalesFen : Nat) : Nat :=
  netSalesFen * r.pct

def exactFen? (r : Rate) (netSalesFen : Nat) : Option Nat :=
  let n := exactHundredthsFen r netSalesFen
  if n % 100 = 0 then some (n / 100) else none

theorem sameRate_add (r : Rate) (a b : Nat) :
    exactHundredthsFen r (a+b) = exactHundredthsFen r a + exactHundredthsFen r b :=
  Nat.add_mul ..

theorem amount_mono (r : Rate) {a b : Nat} (h : a ≤ b) :
    exactHundredthsFen r a ≤ exactHundredthsFen r b := Nat.mul_le_mul_right _ h

theorem exactFen_iff (r : Rate) (a k : Nat) :
    exactFen? r a = some k ↔ exactHundredthsFen r a = 100 * k := by
  dsimp only [exactFen?]
  split <;> simp_all <;> omega

theorem rejects_iff (r : Rate) (a : Nat) :
    exactFen? r a = none ↔ exactHundredthsFen r a % 100 ≠ 0 := by
  simp [exactFen?]

theorem zero (r : Rate) : exactFen? r 0 = some 0 := by cases r <;> rfl

/-- Add only independently exact lines. No silent netting of fractional lines. -/
def checkedTotalFen : List (Rate × Nat) → Option Nat
  | [] => some 0
  | (r,a)::xs => do
    let k ← exactFen? r a
    let rest ← checkedTotalFen xs
    return k + rest

theorem checkedTotal_append (xs ys : List (Rate × Nat)) :
    checkedTotalFen (xs ++ ys) = (do
      let a ← checkedTotalFen xs
      let b ← checkedTotalFen ys
      return a+b) := by
  induction xs with
  | nil => cases h : checkedTotalFen ys <;> simp [checkedTotalFen, h]
  | cons p xs ih =>
    rcases p with ⟨r,a⟩
    simp only [List.cons_append, checkedTotalFen, ih]
    cases exactFen? r a <;> cases checkedTotalFen xs <;> cases checkedTotalFen ys <;>
      simp [Nat.add_assoc]

example : exactFen? .six 50 = some 3 := rfl
example : exactFen? .nine 100 = some 9 := rfl
example : exactFen? .thirteen 100 = some 13 := rfl
example : exactFen? .six 49 = none := rfl
example : exactFen? .nine 99 = none := rfl
example : exactFen? .thirteen 101 = none := rfl
example : checkedTotalFen [(.six, 50), (.nine, 100), (.thirteen, 100)] = some 25 := rfl
example : checkedTotalFen [(.six,25),(.six,25)] = none := rfl

end CnLaw.Semantics.VatDomesticOutput
