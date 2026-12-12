import CnLaw.Semantics.CivilCommercial.Contracts.LeaseTerms
import CnLaw.Generated.CivilCommercial.CivilCodeContracts.Part003

/-! Civil Code Article 719. All amounts are nonnegative integer fen. -/
namespace CnLaw.Semantics.SubtenantPayment

open LeaseTerms CnLaw.Generated.CivilCodeContracts

theorem article_paragraphs :
    sec_719.articleNo = 719 ∧ sec_719.status = .inForce ∧
    sec_719.subs = [("1", .inForce), ("2", .inForce)] := by decide

/-- Apply the Article 717 default to one unit of the sublet (numbered from 1).
Inside the term, binding force still depends on the other grounds. -/
def bindingAt (consent otherAgreement otherwiseBinding : Option Bool)
    (remaining requested unit : Nat) : Option Bool := do
  let term ← subletTerm consent otherAgreement remaining requested
  if unit = 0 ∨ requested < unit then none
  else if unit ≤ term.withinRemaining then otherwiseBinding else some false

theorem binding_at_spec (c a b : Option Bool) (r s i : Nat) :
    bindingAt c a b r s i =
      if c = some true ∧ a = some false ∧ 0 < r ∧ 0 < i ∧ i ≤ s then
        if i ≤ r then b else some false
      else none := by
  unfold bindingAt subletTerm
  split
  · simp [Nat.le_min] <;> grind
  · simp <;> grind

structure Allocation where
  credit : Nat
  recourse : Nat
  deriving DecidableEq, Repr

/-- Arrears and penalty are outstanding before payment. The payment is attributed
to those debts. Rent is owed by the subtenant to the tenant. Both rights are
optional. Compute the maximum credit and the excess, with zero as a baseline. -/
def allocate (binding : Option Bool) (arrears penalty rent paid : Nat) : Option Allocation :=
  if binding = some true ∧ 0 < arrears ∧ paid ≤ arrears + penalty then
    some ⟨min paid rent, paid - rent⟩
  else none

theorem excluded_iff (b : Option Bool) (a p r x : Nat) :
    allocate b a p r x = none ↔ b ≠ some true ∨ a = 0 ∨ a + p < x := by
  unfold allocate
  split <;> simp_all <;> grind

theorem excess_term_excluded (b : Option Bool) (rem req i a p r x : Nat)
    (h : rem < i) (hs : i ≤ req) (hr : 0 < rem) :
    bindingAt (some true) (some false) b rem req i = some false ∧
    allocate (bindingAt (some true) (some false) b rem req i) a p r x = none := by
  simp [binding_at_spec, hr, Nat.lt_trans hr h, hs, Nat.not_le.mpr h, allocate]

theorem allocation_spec (b : Option Bool) (a p r x : Nat) (v : Allocation) :
    allocate b a p r x = some v ↔
      b = some true ∧ 0 < a ∧ x ≤ a + p ∧ v.credit = min x r ∧ v.recourse = x - r := by
  cases v
  unfold allocate
  split <;> simp_all [eq_comm] <;> grind

theorem conservation (b : Option Bool) (a p r x : Nat) (v : Allocation)
    (h : allocate b a p r x = some v) :
    v.credit + v.recourse = x ∧ v.credit ≤ r ∧
    (v.recourse > 0 ↔ r < x) ∧ (v.recourse > 0 → v.credit = r) := by
  obtain ⟨_, _, _, hc, he⟩ := (allocation_spec ..).mp h
  omega

theorem recourse_monotone (b : Option Bool) (a p r x y : Nat) (v w : Allocation)
    (hx : allocate b a p r x = some v) (hy : allocate b a p r y = some w) (h : x ≤ y) :
    v.recourse ≤ w.recourse ∧ w.recourse - v.recourse ≤ y - x := by
  obtain ⟨_, _, _, _, hv⟩ := (allocation_spec ..).mp hx
  obtain ⟨_, _, _, _, hw⟩ := (allocation_spec ..).mp hy
  omega

theorem zero_boundaries (a p r x : Nat) (ha : 0 < a) (hx : x ≤ a + p) :
    allocate (some true) a p r 0 = some ⟨0, 0⟩ ∧
    allocate (some true) a p 0 x = some ⟨0, x⟩ := by
  simp [allocate, ha, hx]

theorem rent_threshold (a p r : Nat) (ha : 0 < a) (h : r < a + p) :
    allocate (some true) a p r r = some ⟨r, 0⟩ ∧
    allocate (some true) a p r (r + 1) = some ⟨r, 1⟩ := by
  simp [allocation_spec, ha] <;> omega

theorem debt_ceiling (a p r : Nat) (ha : 0 < a) :
    allocate (some true) a p r (a + p) = some ⟨min (a + p) r, a + p - r⟩ ∧
    allocate (some true) a p r (a + p + 1) = none := by
  simp [allocate, ha]

theorem payment_example :
    allocate (bindingAt (some true) (some false) (some true) 8 12 8)
      600000 50000 600000 650000 = some ⟨600000, 50000⟩ ∧
    allocate (bindingAt (some true) (some false) (some true) 8 12 9)
      600000 50000 600000 650000 = none := by decide

end CnLaw.Semantics.SubtenantPayment
