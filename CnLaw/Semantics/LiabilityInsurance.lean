import Std

/-! Insurance Law art. 65 and SPC Interpretation IV art. 15.
One injured third party, fixed liability, ordinary cover, no prior insurance payment,
no deductible or other adjustment. Amounts are in fen. Facts are assessed at filing
(or at the assessment date without a qualifying suit). -/
namespace CnLaw.Semantics.LiabilityInsurance

inductive Suit where
  | insurer | insurerAndInsured | otherOrNone
  deriving DecidableEq, Repr

structure Facts where
  liability : Nat
  limit : Nat
  paidByInsured : Nat
  requestedDirectPayment : Bool
  /-- Failure to perform is separately established, e.g. payment is already due. -/
  nonperformance : Bool
  suit : Suit
  deriving Repr

/-- Only the wholly unpaid case is assessed. Partial payment requires separate analysis. -/
def inScope (f : Facts) : Prop :=
  0 < f.liability ∧ 0 < f.limit ∧ f.paidByInsured = 0

instance (f : Facts) : Decidable (inScope f) := by unfold inScope; infer_instance

/-- Art. 65(3) operates independently of a request or litigation. -/
def barredToInsured (f : Facts) (proposed : Nat) : Bool :=
  f.paidByInsured == 0 && proposed > 0

theorem unpaid_bar (f : Facts) (h : f.paidByInsured = 0) (n : Nat) :
    barredToInsured f n = true ↔ 0 < n := by
  simp [barredToInsured, h]

/-- Art. 15 gives one sufficient basis for a discretionary finding. -/
def mayFindDelay (f : Facts) : Bool :=
  decide (inScope f) && f.nonperformance && !f.requestedDirectPayment &&
    f.suit != .otherOrNone

theorem mayFindDelay_iff (f : Facts) :
    mayFindDelay f = true ↔ inScope f ∧ f.nonperformance = true ∧
      f.requestedDirectPayment = false ∧
      (f.suit = .insurer ∨ f.suit = .insurerAndInsured) := by
  cases f with
  | mk l c p r d s => cases s <;> simp [mayFindDelay, and_assoc]

inductive Route where
  | mustPayThirdParty (fen : Nat)
  | thirdPartyMayClaim (fen : Nat)
  | unresolved
  deriving DecidableEq, Repr

/-- The court's exercise of discretion is external. An affirmative choice has effect
only on the modeled art. 15 facts. Unresolved leaves other bases open. -/
def assess (f : Facts) (recognizeDelay : Bool) : Option Route :=
  if inScope f then
    let amount := min f.liability f.limit
    if f.requestedDirectPayment then some (.mustPayThirdParty amount)
    else if mayFindDelay f && recognizeDelay then some (.thirdPartyMayClaim amount)
    else some .unresolved
  else none

theorem outside_iff (f : Facts) (b : Bool) :
    assess f b = none ↔ f.liability = 0 ∨ f.limit = 0 ∨ 0 < f.paidByInsured := by
  unfold assess inScope
  grind

theorem duty_iff (f : Facts) (b : Bool) (n : Nat) :
    assess f b = some (.mustPayThirdParty n) ↔
      inScope f ∧ f.requestedDirectPayment = true ∧ n = min f.liability f.limit := by
  unfold assess
  grind

theorem claim_iff (f : Facts) (b : Bool) (n : Nat) :
    assess f b = some (.thirdPartyMayClaim n) ↔
      mayFindDelay f = true ∧ b = true ∧ n = min f.liability f.limit := by
  unfold assess
  have := mayFindDelay_iff f
  grind

theorem unresolved_iff (f : Facts) (b : Bool) :
    assess f b = some .unresolved ↔ inScope f ∧ f.requestedDirectPayment = false ∧
      (mayFindDelay f = false ∨ b = false) := by
  unfold assess
  grind

/-- The two readings of the very same filing lead to distinct outcomes. -/
theorem discretion (f : Facts) (h : mayFindDelay f = true) :
    assess f false = some .unresolved ∧
    assess f true = some (.thirdPartyMayClaim (min f.liability f.limit)) := by
  obtain ⟨hs, _, hr, _⟩ := (mayFindDelay_iff f).mp h
  simp [assess, hs, hr, h]

theorem claim_bounds (f : Facts) (b : Bool) (n : Nat)
    (h : assess f b = some (.thirdPartyMayClaim n)) :
    0 < n ∧ n ≤ f.limit ∧ n ≤ f.liability ∧
    (n < f.liability ↔ f.limit < f.liability) ∧ barredToInsured f n = true := by
  obtain ⟨hm, _, hn⟩ := (claim_iff f b n).mp h
  obtain ⟨hl, hc, hp⟩ := ((mayFindDelay_iff f).mp hm).1
  rw [unpaid_bar f hp]
  omega

theorem one_fen_short (f : Facts) (h : mayFindDelay f = true)
    (gap : f.liability = f.limit + 1) :
    assess f true = some (.thirdPartyMayClaim f.limit) ∧
    assess f true ≠ some (.thirdPartyMayClaim f.liability) := by
  rw [(discretion f h).2, Nat.min_eq_right (by omega)]
  simp [gap]

theorem full_claim_iff (f : Facts) (h : mayFindDelay f = true) :
    assess f true = some (.thirdPartyMayClaim f.liability) ↔ f.liability ≤ f.limit := by
  rw [claim_iff]
  simp [h]
  omega

theorem request_redirects (f : Facts) (b : Bool) (hs : inScope f) :
    let requested := { f with requestedDirectPayment := true }
    let n := min f.liability f.limit
    assess requested b = some (.mustPayThirdParty n) ∧
      barredToInsured requested n = true ∧ mayFindDelay requested = false := by
  obtain ⟨hl, hc, hp⟩ := hs
  simp [assess, inScope, hl, hc, hp, barredToInsured, mayFindDelay]
  omega

example : assess ⟨8000000, 5000000, 0, false, true, .insurer⟩ true =
    some (.thirdPartyMayClaim 5000000) := by decide

end CnLaw.Semantics.LiabilityInsurance
