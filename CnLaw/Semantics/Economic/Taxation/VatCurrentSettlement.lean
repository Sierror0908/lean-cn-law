import Std

namespace CnLaw.Semantics.VatCurrentSettlement

/-- Caller-verified filing cells, in fen, for one general-items column and
period. 0B07 is calculated tax before later adjustments. 0B09, 0B11 and 0C01
are actual reported offset amounts, not entitlement, pool balances or cash paid. -/
structure Cells where
  b07 : Nat
  b09 : Nat
  b10 : Nat
  b11 : Nat
  c01 : Nat
  deriving DecidableEq, Repr

/-- Result pair = (0B20, 0C02). No eligibility, carryforward or refund determination. -/
def settle (i : Cells) : Option (Nat × Nat) :=
  if i.b10 = 0 ∧ i.b09 ≤ i.b07 ∧ i.b11 ≤ i.b07 - i.b09 ∧
      i.c01 ≤ i.b07 - i.b09 - i.b11 then
    some (i.b07 - i.b09 - i.b11, i.b07 - i.b09 - i.b11 - i.c01)
  else none

theorem accepted_iff (i : Cells) (b c : Nat) :
    settle i = some (b,c) ↔ i.b10 = 0 ∧ b + i.b11 + i.b09 = i.b07 ∧ c + i.c01 = b := by
  unfold settle
  split <;> simp_all <;> omega

theorem rejected_iff (i : Cells) : settle i = none ↔
    i.b10 ≠ 0 ∨ i.b07 < i.b09 ∨ i.b07 - i.b09 < i.b11 ∨
    i.b07 - i.b09 - i.b11 < i.c01 := by
  unfold settle
  split <;> simp_all <;> omega

theorem zero_offsets (b : Nat) : settle ⟨b,0,0,0,0⟩ = some (b,b) := by
  apply (accepted_iff ..).2; simp

theorem full_additional (b : Nat) : settle ⟨b,b,0,0,0⟩ = some (0,0) := by
  apply (accepted_iff ..).2; simp

theorem full_reduction (a r : Nat) : settle ⟨a+r,a,0,r,0⟩ = some (0,0) := by
  apply (accepted_iff ..).2; simp [Nat.add_comm]

theorem full_prepayment (a r p : Nat) : settle ⟨a+r+p,a,0,r,p⟩ = some (p,0) := by
  apply (accepted_iff ..).2; simp; omega

example : settle ⟨1000,100,0,200,300⟩ = some (700,400) := by decide
example : settle ⟨0,0,0,0,0⟩ = some (0,0) := by decide
example : settle ⟨100,0,1,0,0⟩ = none := by decide
example : settle ⟨100,101,0,0,0⟩ = none := by decide
example : settle ⟨100,10,0,91,0⟩ = none := by decide
example : settle ⟨100,10,0,40,51⟩ = none := by decide


end CnLaw.Semantics.VatCurrentSettlement
