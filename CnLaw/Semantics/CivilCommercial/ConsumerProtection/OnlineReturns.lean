import CnLaw.Semantics.CivilCommercial.GeneralProvisions.CivilTimeLimits

/-! Online purchases, Consumer Protection Law art. 25, its Implementing Regulations
art. 19 (effective 1 July 2024), SAMR return rules arts. 6–11,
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

/-- Only an active choice following conspicuous notice for this order is explicit.
A preselected box records the seller's default, even on an order-specific screen. -/
inductive Confirmation where | explicitPerOrder | defaultSelected | genericOnly | absent | unknown
  deriving DecidableEq, Repr

/-- The digital class means downloaded online or unsealed by the consumer.
The art. 7 class presupposes the separate nature conditions in that article. -/
def scope (product : Product) (promised : Option Bool) (confirm : Confirmation) : Scope :=
  if promised == some true then .covered else
  match product with
  | .ordinary => .covered
  | .unknown => .establishFacts
  | .natureException => match confirm with
    | .absent | .defaultSelected | .genericOnly => .covered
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

/-- Count from the following day. A verified endpoint includes any applicable holiday
extension. If the calendar is missing, the regular seventh day gives a lower bound:
an action already late against that bound might still fall inside an extension. -/
def timing (receipt action : Nat) (last : Option Nat) (afterClosing : Option Bool := none) : Timing :=
  if action < receipt then .invalid else
  let endpoint := last.getD (receipt + 7)
  if endpoint < receipt + 7 then .invalid else
  match CivilTimeLimits.afterCutoff receipt endpoint action afterClosing with
  | some false => .timely
  | some true => if last.isSome then .late else .unknown
  | none => .unknown

def noticeTiming (signed sent last : Nat) (afterClosing : Option Bool := none) : Timing :=
  timing signed sent (some last) afterClosing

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
    (agreement : Option Freight) (afterClosing : Option Bool := none) : Option Refund := do
  guard (claim == .eligible && returnedIntact == some true)
  let received ← sellerReceipt
  let clock := timing received paymentDay last afterClosing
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
    (noticeEnd refundEnd : Option Nat) (paid paidOn : Nat) (freight : Option Freight)
    (noticeAfterClosing refundAfterClosing : Option Bool := none) :
    Option Refund := do
  guard (s.notified ≤ s.dispatched ∧ s.dispatched ≤ s.receivedBySeller)
  let claim := returnClaim product condition (timing s.signed s.notified noticeEnd noticeAfterClosing)
  refund claim (conditionMet condition) paid (some s.receivedBySeller) paidOn refundEnd freight refundAfterClosing

theorem shipment_sequence (p : Scope) (c : Condition) (s : ReturnShipment) (n f : Option Nat)
    (paid day : Nat) (freight : Option Freight) (nc fc : Option Bool) (r : Refund)
    (h : refundForShipment p c s n f paid day freight nc fc = some r) :
    s.notified ≤ s.dispatched ∧ s.dispatched ≤ s.receivedBySeller := by
  by_cases seq : s.notified ≤ s.dispatched ∧ s.dispatched ≤ s.receivedBySeller
  · exact seq
  · simp [refundForShipment, guard, seq, failure, bind, Option.bind] at h

theorem dispatch_after_notice_deadline :
    refundForShipment .covered .necessaryInspectionIntact ⟨100, 107, 109, 111⟩
      (some 107) (some 118) 8800 118 none (some false) (some false) = some ⟨8800, .consumer, .timely⟩ ∧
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

theorem default_does_not_confirm (promise : Option Bool) :
    scope .natureException promise .defaultSelected = .covered := by
  cases promise with | none => rfl | some b => cases b <;> rfl

theorem inspection_preserves_eligibility :
    returnClaim .covered .necessaryInspectionIntact .timely = .eligible ∧
    returnClaim .covered .excessUseCausingMajorDepreciation .timely = .outsideRule ∧
    returnClaim .covered .disputed .timely = .investigate := by decide

theorem seventh_and_eighth (d : Nat) :
    noticeTiming d (d+7) (d+7) (some false) = .timely ∧ noticeTiming d (d+8) (d+7) = .late := by
  simp [noticeTiming, timing, CivilTimeLimits.afterCutoff, show ¬ d + 7 < d by omega,
    show ¬ d + 8 < d by omega, show ¬ d + 7 ≤ d by omega]

theorem missing_calendar (d : Nat) :
    timing d (d+6) none = .timely ∧ timing d (d+7) none (some false) = .timely ∧
    timing d (d+7) none = .unknown ∧ timing d (d+7) none (some true) = .unknown ∧
    timing d (d+8) none = .unknown := by
  simp [timing, CivilTimeLimits.afterCutoff, show ¬ d + 6 < d by omega,
    show ¬ d + 7 < d by omega, show ¬ d + 8 < d by omega, show ¬ d + 7 ≤ d by omega]

theorem adjusted_last_day (receipt last : Nat) (valid : receipt + 7 ≤ last) :
    timing receipt last (some last) (some false) = .timely ∧
    timing receipt last (some last) (some true) = .late ∧
    timing receipt last (some last) none = .unknown := by
  have later : receipt < last := by omega
  simp [timing, CivilTimeLimits.afterCutoff, Nat.not_lt.mpr valid,
    Nat.not_lt.mpr (Nat.le_of_lt later), Nat.not_le.mpr later]

theorem no_seller_receipt (c : Entitlement) (intact : Option Bool) (paid day : Nat)
    (last : Option Nat) (agreement : Option Freight) (clock : Option Bool) :
    refund c intact paid none day last agreement clock = none := by
  cases c <;> cases intact with
  | none => rfl
  | some b => cases b <;> rfl

theorem refund_price_clock_and_freight (n r : Nat) :
    refund .eligible (some true) n (some r) (r+7) (some (r+7)) none (some false) =
      some ⟨n, .consumer, .timely⟩ ∧
    refund .eligible (some true) n (some r) (r+8) (some (r+7)) (some .seller) =
      some ⟨n, .seller, .late⟩ := by
  simp [refund, timing, CivilTimeLimits.afterCutoff, guard, show ¬ r + 7 < r by omega,
    show ¬ r + 8 < r by omega, show ¬ r + 7 ≤ r by omega]

theorem two_clocks_example :
    returnClaim (scope .natureException (some false) .absent) .necessaryInspectionIntact
      (noticeTiming 100 107 107 (some false)) = .eligible ∧
    refund .eligible (some true) 8800 (some 111) 118 (some 118) none (some false) =
      some ⟨8800, .consumer, .timely⟩ := by decide

/-- Both endpoints have a certified holiday extension and an 18:00 closing time. -/
theorem holiday_and_independent_clocks :
    let order : ReturnShipment := ⟨100, 109, 110, 111⟩
    let replay := fun nc fc => refundForShipment .covered .intact order (some 109) (some 120) 8800 120 none nc fc
    let before := CivilTimeLimits.afterClosing 1079 1080
    let atClose := CivilTimeLimits.afterClosing 1080 1080
    let after := CivilTimeLimits.afterClosing 1081 1080
    replay before atClose = some ⟨8800, .consumer, .timely⟩ ∧
    replay atClose before = some ⟨8800, .consumer, .timely⟩ ∧
    replay after atClose = none ∧ replay none atClose = none ∧
    replay atClose after = some ⟨8800, .consumer, .late⟩ ∧
    replay atClose none = some ⟨8800, .consumer, .unknown⟩ := by decide

end CnLaw.Semantics.OnlineReturns
