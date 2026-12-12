import Std

/-! Enterprise Bankruptcy Law (2006), arts. 44 and 46. Whole days from a common
origin, amounts in fen. Acceptance is the exclusive cutoff for daily accrual. -/
namespace CnLaw.Semantics.BankruptcyInterest

/-- The classification is supplied on evidence. Only a subsisting, unconditional,
ordinary unsecured monetary claim against the debtor qualifies. -/
structure Claim where
  ordinaryUnsecured : Bool
  subsisting : Bool
  conditional : Bool
  arose : Nat
  due : Nat
  principal : Nat
  daily : Nat
  first : Nat
  stop : Nat

/-- Common-benefit debts and new financing are outside this class.
The effective interest interval [first, stop) need not end at maturity. -/
def eligible (c : Claim) (accepted : Nat) : Bool :=
  c.ordinaryUnsecured && c.subsisting && !c.conditional &&
  decide (c.arose < accepted ∧ c.arose ≤ c.due ∧ c.arose ≤ c.first ∧
    c.first ≤ c.stop ∧ 0 < c.principal ∧ 0 < c.daily)

/-- Count complete days before an observation, even if it precedes acceptance. -/
def days (c : Claim) (accepted observation : Nat) : Nat :=
  min (min c.stop accepted) observation - c.first

structure Balance where
  due : Nat
  total : Nat
  deriving DecidableEq, Repr

/-- Value of the original claim in the proceedings, before any distributions.
An out-of-scope input has no valuation here. -/
def assess (c : Claim) (accepted observation : Nat) : Option Balance :=
  if eligible c accepted && decide (accepted ≤ observation) then
    some ⟨min c.due accepted, c.principal + days c accepted observation * c.daily⟩
  else none

variable (c : Claim) (a t : Nat)

theorem no_valuation_iff :
    assess c a t = none ↔ eligible c a = false ∨ t < a := by
  cases h : eligible c a <;> simp [assess, h]

theorem excluded (h : c.ordinaryUnsecured = false ∨ c.subsisting = false ∨
    c.conditional = true ∨ a ≤ c.arose ∨ c.due < c.arose ∨ c.first < c.arose ∨
    c.stop < c.first ∨ c.principal = 0 ∨ c.daily = 0) : assess c a t = none := by
  apply (no_valuation_iff c a t).mpr
  left
  simp [eligible]
  grind

/-- Exact one-day increment, including the zero increment on acceptance day. -/
theorem day_increment :
    days c a (t + 1) = days c a t +
      (if c.first ≤ t ∧ t < c.stop ∧ t < a then 1 else 0) := by
  unfold days
  split <;> omega

theorem principal_only (ok : eligible c a = true) (ht : a ≤ t)
    (h : a ≤ c.first ∨ c.stop ≤ c.first) :
    assess c a t = some ⟨min c.due a, c.principal⟩ := by
  have hz : days c a t = 0 := by unfold days; omega
  simp [assess, ok, ht, hz]

theorem valuation (ok : eligible c a = true) (ht : a ≤ t) :
    assess c a t = some ⟨min c.due a, c.principal + (min c.stop a - c.first) * c.daily⟩ := by
  have hd : days c a t = min c.stop a - c.first := by unfold days; omega
  simp [assess, ok, ht, hd]

theorem maturity (b : Balance) (h : assess c a t = some b) :
    (a < c.due → b.due = a) ∧ (c.due ≤ a → b.due = c.due) := by
  unfold assess at h
  split at h
  · cases h
    simp only
    omega
  · contradiction

/-- Any two post-acceptance observations (filing, declaration or distribution). -/
theorem delay_invariant (ok : eligible c a = true) (ht : a ≤ t) (delay : Nat) :
    assess c a (t + delay) = assess c a t := by
  rw [valuation c a _ ok (by omega), valuation c a t ok ht]

/-- Moving acceptance itself by one day adds precisely one daily amount when
the day is inside the effective interval and the claim qualifies at both dates. -/
theorem acceptance_shift (ok : eligible c a = true) (next : eligible c (a + 1) = true)
    (h : c.first ≤ a ∧ a < c.stop) :
    (assess c (a + 1) (a + 1)).map Balance.total =
      (assess c a a).map (fun b => b.total + c.daily) := by
  rw [valuation c _ _ next (Nat.le_refl _), valuation c _ _ ok (Nat.le_refl _)]
  have step : min c.stop (a + 1) - c.first = min c.stop a - c.first + 1 := by omega
  simp [step, Nat.add_mul, Nat.add_assoc]

theorem twenty_days :
    assess ⟨true, true, false, 0, 30, 10000000, 1000, 0, 30⟩ 20 21 =
      some ⟨20, 10020000⟩ := by decide

end CnLaw.Semantics.BankruptcyInterest
