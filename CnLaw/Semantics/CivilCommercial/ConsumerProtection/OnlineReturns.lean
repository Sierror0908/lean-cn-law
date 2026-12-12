import Init.Omega

/-! Online purchases, Consumer Protection Law art. 25, SAMR return rules arts. 6–11,
13, 17, 18 and 20, SPC online consumer interpretation (I) arts. 2–3.
Ordinals are calendar days. Facts concerning the nature, condition and seller's
promise are established outside the model. Amounts are fen for a single cash purchase. -/
namespace CnLaw.Semantics.OnlineReturns

inductive Product where
  | ordinary | custom | freshPerishable | qualifyingDigital | deliveredPeriodical
  | natureException | unknown
  deriving DecidableEq, Repr

inductive Scope where | covered | excluded | establishFacts
  deriving DecidableEq, Repr

/-- Explicit confirmation is conspicuous in the mandatory purchase flow for this specific order. -/
inductive Confirmation where | explicitPerOrder | genericOnly | absent | unknown
  deriving DecidableEq, Repr

/-- The digital class means downloaded online or unsealed by the consumer.
The art. 7 class presupposes the separate nature conditions in that article. -/
def scope (product : Product) (promised : Option Bool) (confirm : Confirmation) : Scope :=
  if promised == some true then .covered else
  match product with
  | .ordinary => .covered
  | .unknown => .establishFacts
  | .natureException => match confirm with
    | .absent | .genericOnly => .covered
    | .unknown => .establishFacts
    | .explicitPerOrder => if promised.isNone then .establishFacts else .excluded
  | .custom | .freshPerishable | .qualifyingDigital | .deliveredPeriodical =>
    if promised.isNone then .establishFacts else .excluded

inductive Condition where | intact | necessaryInspectionIntact | excessUseCausingMajorDepreciation | disputed
  deriving DecidableEq, Repr

def conditionMet : Condition → Option Bool
  | .intact | .necessaryInspectionIntact => some true
  | .excessUseCausingMajorDepreciation => some false
  | .disputed => none

inductive Timing where | timely | late | invalid | unknown
  deriving DecidableEq, Repr

/-- The regular last day is receipt + 7, counting the following day as day 1.
The optional later endpoint incorporates any independently confirmed holiday adjustment. -/
def timing (receipt action : Nat) (last : Option Nat) : Timing :=
  if action < receipt then .invalid else
  match last with
  | some d => if d < receipt + 7 then .invalid else if action ≤ d then .timely else .late
  | none => if action ≤ receipt + 7 then .timely else .unknown

def noticeTiming (signed sent last : Nat) : Timing := timing signed sent (some last)

inductive Entitlement where | eligible | outsideRule | investigate
  deriving DecidableEq, Repr

def returnClaim (productScope : Scope) (condition : Condition) (notice : Timing) : Entitlement :=
  match productScope, conditionMet condition, notice with
  | .excluded, _, _ | _, some false, _ | _, _, .late => .outsideRule
  | .covered, some true, .timely => .eligible
  | _, _, _ => .investigate

inductive Freight where | consumer | seller | unestablished
  deriving DecidableEq, Repr

structure Refund where
  priceFen : Nat
  freightPayer : Freight
  clock : Timing
  deriving DecidableEq, Repr

/-- Art. 13 refund for an intact returned good, net cash price actually paid.
Art. 18: absent a freight agreement the consumer pays return freight. A disputed
agreement is distinct from no agreement. Mixed tenders, group discounts and
the possible loss of a promotional outward-shipping waiver require separate accounting. -/
def refund (claim : Entitlement) (returnedIntact : Option Bool) (paidFen : Nat)
    (sellerReceipt : Option Nat) (paymentDay : Nat) (last : Option Nat)
    (agreement : Option Freight) : Option Refund := do
  guard (claim == .eligible && returnedIntact == some true)
  let received ← sellerReceipt
  let clock := timing received paymentDay last
  guard (clock != .invalid)
  return ⟨paidFen, agreement.getD .consumer, clock⟩

structure ReturnShipment where
  signed : Nat
  notified : Nat
  dispatched : Nat
  receivedBySeller : Nat
  deriving Repr

/-- An order-level replay validates the sequence. Dispatch is recorded separately
from notice. It is not substituted into the consumer's seven-day test. -/
def refundForShipment (product : Scope) (condition : Condition) (s : ReturnShipment)
    (noticeEnd refundEnd : Option Nat) (paid paidOn : Nat) (freight : Option Freight) :
    Option Refund := do
  guard (s.notified ≤ s.dispatched ∧ s.dispatched ≤ s.receivedBySeller)
  let claim := returnClaim product condition (timing s.signed s.notified noticeEnd)
  refund claim (conditionMet condition) paid (some s.receivedBySeller) paidOn refundEnd freight

theorem shipment_sequence (p : Scope) (c : Condition) (s : ReturnShipment) (n f : Option Nat)
    (paid day : Nat) (freight : Option Freight) (r : Refund)
    (h : refundForShipment p c s n f paid day freight = some r) :
    s.notified ≤ s.dispatched ∧ s.dispatched ≤ s.receivedBySeller := by
  by_cases seq : s.notified ≤ s.dispatched ∧ s.dispatched ≤ s.receivedBySeller
  · exact seq
  · simp [refundForShipment, guard, seq, failure, bind, Option.bind] at h

theorem dispatch_after_notice_deadline :
    refundForShipment .covered .necessaryInspectionIntact ⟨100, 107, 109, 111⟩
      (some 107) (some 118) 8800 118 none = some ⟨8800, .consumer, .timely⟩ ∧
    refundForShipment .covered .intact ⟨100, 107, 109, 105⟩
      (some 107) (some 112) 8800 110 none = none := by decide

theorem express_promise (p : Product) (c : Confirmation) :
    scope p (some true) c = .covered := by simp [scope]

theorem four_statutory_exclusions (c : Confirmation) :
    scope .custom (some false) c = .excluded ∧ scope .freshPerishable (some false) c = .excluded ∧
    scope .qualifyingDigital (some false) c = .excluded ∧
    scope .deliveredPeriodical (some false) c = .excluded := by cases c <;> decide

theorem generic_terms_do_not_exclude (promise : Option Bool) :
    scope .natureException promise .genericOnly = .covered := by
  cases promise with | none => rfl | some b => cases b <;> rfl

theorem per_order_confirmation :
    scope .natureException (some false) .explicitPerOrder = .excluded ∧
    scope .natureException (some false) .unknown = .establishFacts ∧
    scope .natureException (some false) .absent = .covered := by decide

theorem inspection_preserves_eligibility :
    returnClaim .covered .necessaryInspectionIntact .timely = .eligible ∧
    returnClaim .covered .excessUseCausingMajorDepreciation .timely = .outsideRule ∧
    returnClaim .covered .disputed .timely = .investigate := by decide

theorem seventh_and_eighth (d : Nat) :
    noticeTiming d (d+7) (d+7) = .timely ∧ noticeTiming d (d+8) (d+7) = .late := by
  simp [noticeTiming, timing]

theorem missing_calendar (d : Nat) :
    timing d (d+7) none = .timely ∧ timing d (d+8) none = .unknown := by simp [timing]

theorem no_seller_receipt (c : Entitlement) (intact : Option Bool) (paid day : Nat)
    (last : Option Nat) (agreement : Option Freight) :
    refund c intact paid none day last agreement = none := by
  cases c <;> cases intact with
  | none => rfl
  | some b => cases b <;> rfl

theorem refund_price_clock_and_freight (n r : Nat) :
    refund .eligible (some true) n (some r) (r+7) (some (r+7)) none =
      some ⟨n, .consumer, .timely⟩ ∧
    refund .eligible (some true) n (some r) (r+8) (some (r+7)) (some .seller) =
      some ⟨n, .seller, .late⟩ := by
  have h₇ : ¬ r + 7 < r := by omega
  have h₈ : ¬ r + 8 < r := by omega
  simp [refund, timing, guard, h₇, h₈]

theorem two_clocks_example :
    returnClaim (scope .natureException (some false) .absent) .necessaryInspectionIntact
      (noticeTiming 100 107 107) = .eligible ∧
    refund .eligible (some true) 8800 (some 111) 118 (some 118) none =
      some ⟨8800, .consumer, .timely⟩ := by decide

end CnLaw.Semantics.OnlineReturns
