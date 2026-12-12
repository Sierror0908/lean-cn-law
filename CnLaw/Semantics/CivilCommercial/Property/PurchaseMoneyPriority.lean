import Init.Omega

namespace CnLaw.Semantics.CivilProcedureAndCompensation

/-- Security Interpretation art. 57(1)–(2): a bounded registration gate for a
    qualifying purchase-price or lease creditor on the same movable. The
    underlying transaction, registration and qualifying competing interest
    are independently established. Day count is supplied under the applicable
    legal calendar/counting rules, not by subtracting YYYYMMDD keys. -/
def pricePriorityRegistrationGate (qualifyingCreditor securityAgreed competingInterest : Bool)
    (daysAfterDelivery : Option Nat) : Bool :=
  qualifyingCreditor && securityAgreed && competingInterest &&
    (daysAfterDelivery.map (fun days => decide (days ≤ 10))).getD false

theorem pricePriorityRegistrationGate_spec
    (qualifyingCreditor securityAgreed competingInterest : Bool) (days : Nat) :
    pricePriorityRegistrationGate qualifyingCreditor securityAgreed competingInterest (some days) = true ↔
      qualifyingCreditor = true ∧ securityAgreed = true ∧ competingInterest = true ∧ days ≤ 10 := by
  simp [pricePriorityRegistrationGate, Bool.and_eq_true, and_assoc]

theorem pricePriorityRegistrationGate_none
    (qualifyingCreditor securityAgreed competingInterest : Bool) :
    pricePriorityRegistrationGate qualifyingCreditor securityAgreed competingInterest none = false := by
  simp [pricePriorityRegistrationGate]

theorem purchaseMoneyRegistrationBoundaries :
    pricePriorityRegistrationGate true true true (some 10) = true ∧
    pricePriorityRegistrationGate true true true (some 11) = false ∧
    pricePriorityRegistrationGate true true true none = false ∧
    pricePriorityRegistrationGate true true false (some 3) = false := by decide

/-- Security Interpretation art. 57(3): for two already-qualified price
    priorities on the same movable, with verified registration order keys.
    Identical order keys are not used to invent a tiebreaker. -/
inductive PriorityFirst where
  | claimant1 | claimant2
  deriving DecidableEq, Repr

def pricePriorityOrder (registration1 registration2 : Nat) : Option PriorityFirst :=
  if registration1 < registration2 then some .claimant1
  else if registration2 < registration1 then some .claimant2
  else none

theorem pricePriorityOrder_strict (r1 r2 : Nat) :
    (pricePriorityOrder r1 r1 = none) ∧
    (pricePriorityOrder r1 r2 = some .claimant1 ↔ r1 < r2) ∧
    (pricePriorityOrder r1 r2 = some .claimant2 ↔ r2 < r1) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [pricePriorityOrder]
  · unfold pricePriorityOrder
    by_cases h1 : r1 < r2
    · simp [h1]
    · by_cases h2 : r2 < r1 <;> simp [h1, h2]
  · unfold pricePriorityOrder
    by_cases h1 : r1 < r2
    · have hn : ¬ r2 < r1 := by omega
      simp [h1, hn]
    · by_cases h2 : r2 < r1 <;> simp [h1, h2]

theorem earlierPriceRegistrationFirst :
    pricePriorityOrder 10 11 = some .claimant1 ∧ pricePriorityOrder 11 10 = some .claimant2 ∧
    pricePriorityOrder 10 10 = none := by decide

/-! Article 57(1), (3) of the SPC Security Interpretation (法释〔2020〕28号,
effective 2021-01-01). The claimant invokes priority against a floating mortgage
on the identified movable. Paragraph (2) concerns a different competing right. -/

inductive Acquisition where
  | purchase | financeLease
  deriving DecidableEq, Repr

/-- The form of security on the identified movable, established from the transaction. -/
inductive PriceClaimant where
  | sellerMortgage | sellerRetainingTitle | priceFinancierMortgage | financeLessor | other
  deriving DecidableEq, Repr

def listedPriceClaimant : Acquisition → PriceClaimant → Bool
  | .purchase, .sellerMortgage | .purchase, .sellerRetainingTitle
  | .purchase, .priceFinancierMortgage | .financeLease, .financeLessor => true
  | _, _ => false

structure FloatingMortgageCase where
  movable : Nat
  acquisition : Acquisition
  /-- The floating mortgage covered this asset and was established and registered
      before the new purchase or finance lease. -/
  priorRegisteredMortgage : Bool
  deriving Repr

/-- Evidence of registration after delivery. `periodDay` is the verified legal
    count used by pricePriorityRegistrationGate. A registry order key, when
    available, records chronology including ordering within the same day. -/
structure PriceRegistration where
  periodDay : Nat
  orderKey : Option Nat
  deriving Repr

structure PriceClaim where
  movable : Nat
  claimant : PriceClaimant
  /-- A security contract was concluded to secure this price claim or lease rent. -/
  priceOrRentSecured : Bool
  registration : Option PriceRegistration
  deriving Repr

/-- Paragraph (1), assuming priority has been claimed. A false result only
    withholds this statutory preference against the specified floating mortgage. -/
def art57FloatingPriority (c : FloatingMortgageCase) (p : PriceClaim) : Bool :=
  pricePriorityRegistrationGate (listedPriceClaimant c.acquisition p.claimant)
    p.priceOrRentSecured (c.priorRegisteredMortgage && (p.movable == c.movable))
    (p.registration.map (·.periodDay))

theorem art57_floating_priority_iff (c : FloatingMortgageCase) (p : PriceClaim) :
    art57FloatingPriority c p = true ↔
      listedPriceClaimant c.acquisition p.claimant = true ∧ p.priceOrRentSecured = true ∧
      c.priorRegisteredMortgage = true ∧ p.movable = c.movable ∧
      ∃ r, p.registration = some r ∧ r.periodDay ≤ 10 := by
  cases h : p.registration <;>
    simp [art57FloatingPriority, pricePriorityRegistrationGate, h, Bool.and_eq_true, and_assoc]

/-- All listed forms, including both forms available to a seller. -/
theorem art57_listed_forms (a : Acquisition) (k : PriceClaimant) :
    listedPriceClaimant a k = true ↔
      (a = .purchase ∧ (k = .sellerMortgage ∨ k = .sellerRetainingTitle ∨
        k = .priceFinancierMortgage)) ∨ (a = .financeLease ∧ k = .financeLessor) := by
  cases a <;> cases k <;> decide

theorem art57_registration_boundary (a : Acquisition) (k : PriceClaimant)
    (h : listedPriceClaimant a k = true) (asset day : Nat) (key : Option Nat) :
    let c : FloatingMortgageCase := ⟨asset, a, true⟩
    let claim := fun d => PriceClaim.mk asset k true (some ⟨d, key⟩)
    art57FloatingPriority c (claim 10) = true ∧
      (10 < day → art57FloatingPriority c (claim day) = false) := by
  simp [art57FloatingPriority, pricePriorityRegistrationGate, h]

/-- Paragraph (3) restricted to two claimants in the same paragraph (1) case. -/
def art57QualifiedKey (c : FloatingMortgageCase) (p : PriceClaim) : Option Nat :=
  if art57FloatingPriority c p then p.registration.bind (·.orderKey) else none

def art57ClaimOrder (c : FloatingMortgageCase) (p q : PriceClaim) : Option PriorityFirst := do
  let first ← art57QualifiedKey c p
  let second ← art57QualifiedKey c q
  pricePriorityOrder first second

theorem art57_qualified_key_iff (c : FloatingMortgageCase) (p : PriceClaim) (key : Nat) :
    art57QualifiedKey c p = some key ↔ art57FloatingPriority c p = true ∧
      ∃ r, p.registration = some r ∧ r.orderKey = some key := by
  cases h : art57FloatingPriority c p <;> cases hr : p.registration <;>
    simp [art57QualifiedKey, h, hr]

/-- Both directions use the same eligibility check. Failure to qualify, a
    missing key or a tie cannot produce a strict priority for either claimant. -/
theorem art57_claim_order_iff (c : FloatingMortgageCase) (p q : PriceClaim) (winner : PriorityFirst) :
    art57ClaimOrder c p q = some winner ↔
      ∃ x y, art57QualifiedKey c p = some x ∧ art57QualifiedKey c q = some y ∧
        (match winner with | .claimant1 => x < y | .claimant2 => y < x) := by
  cases hp : art57QualifiedKey c p <;> cases hq : art57QualifiedKey c q <;>
    cases winner <;> simp [art57ClaimOrder, hp, hq, (pricePriorityOrder_strict _ _).2.1,
      (pricePriorityOrder_strict _ _).2.2]

theorem art57_no_strict_order_iff (c : FloatingMortgageCase) (p q : PriceClaim) :
    art57ClaimOrder c p q = none ↔ art57QualifiedKey c p = none ∨
      art57QualifiedKey c q = none ∨ art57QualifiedKey c p = art57QualifiedKey c q := by
  cases hp : art57QualifiedKey c p <;> cases hq : art57QualifiedKey c q <;>
    simp [art57ClaimOrder, hp, hq, pricePriorityOrder] <;> split <;> simp_all <;> omega

end CnLaw.Semantics.CivilProcedureAndCompensation
