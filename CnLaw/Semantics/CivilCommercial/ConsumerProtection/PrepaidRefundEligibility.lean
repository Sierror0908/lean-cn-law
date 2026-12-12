import CnLaw.Semantics.CivilCommercial.ConsumerProtection.OnlineReturns

/-!
最高人民法院关于审理预付式消费民事纠纷案件适用法律若干问题的解释
法释〔2025〕4号，第1、14、26、27条，2025-05-01施行。
https://www.court.gov.cn/zixun/xiangqing/459321.html
Only established facts under this edition. The claim is for prepaid principal
without cause. Same-day payment precedes the request. No settlement calculation.
-/
namespace CnLaw.Semantics.PrepaidRefundEligibility

structure Scope where
  livingConsumption : Bool
  repeatedOrContinuousSupply : Bool
  multiPurposeCard : Bool

def covered (s : Scope) : Bool :=
  s.livingConsumption && s.repeatedOrContinuousSupply && !s.multiPurposeCard

/-- Event order, including within a day. Each entry is the first receipt of
identical goods or services from that source. None means established absence. -/
structure History where
  signing : Nat
  operator : Option Nat
  others : Option Nat

def already (signing : Nat) : Option Nat → Bool
  | none => false
  | some event => decide (event ≤ signing)

def exceptionApplies (h : History) : Bool :=
  already h.signing h.operator || already h.signing h.others

/-- Civil Code arts. 201, 203–204. Calendar adjustment and end-of-business
facts are established separately for each deadline. -/
structure Deadline where
  day : Nat
  withinCutoff : Bool

def covers (d : Deadline) (request : Nat) : Bool :=
  decide (request < d.day) || (request == d.day && d.withinCutoff)

inductive Basis where
  | outsideScope | invalidDates | agreement | statute | noBasisHere
  deriving DecidableEq, Repr

/-- The optional term is a confirmed more favourable unconditional refund
window from payment. A shorter contractual window cannot cut statutory rights. -/
def assess (s : Scope) (h : History) (paid request : Nat)
    (last : Deadline) (term : Option Deadline) : Basis :=
  if !covered s then .outsideScope
  else if OnlineReturns.timing paid request (some last.day) == .invalid then .invalidDates
  else if term.any (fun d => covers d request) then .agreement
  else if covers last request && !exceptionApplies h then .statute
  else .noBasisHere

theorem scope_iff (s : Scope) (h : History) (p r : Nat) (d : Deadline) (t : Option Deadline) :
    assess s h p r d t = .outsideScope ↔
      s.livingConsumption = false ∨ s.repeatedOrContinuousSupply = false ∨
      s.multiPurposeCard = true := by
  unfold assess covered
  grind

theorem invalid_iff (s : Scope) (hs : covered s = true) (h : History)
    (p r : Nat) (d : Deadline) (t : Option Deadline) :
    assess s h p r d t = .invalidDates ↔ r < p ∨ d.day < p + 7 := by
  unfold assess OnlineReturns.timing
  grind

theorem swap_sources (s : Scope) (a : Nat) (x y : Option Nat)
    (p r : Nat) (d : Deadline) (t : Option Deadline) :
    assess s ⟨a,x,y⟩ p r d t = assess s ⟨a,y,x⟩ p r d t := by
  simp [assess, exceptionApplies, Bool.or_comm]

theorem later_first_receipt (a : Nat) (x y : Option Nat)
    (hx : ∀ i ∈ x, a < i) (hy : ∀ i ∈ y, a < i) :
    exceptionApplies ⟨a,x,y⟩ = false := by
  cases x <;> cases y <;> simp_all [exceptionApplies, already]

variable (s : Scope) (hs : covered s = true) (h : History)
  (p r : Nat) (d : Deadline) (hr : p ≤ r) (hd : p + 7 ≤ d.day)

include hs hr hd in
theorem valid_cases (t : Option Deadline) :
    assess s h p r d t =
      if t.any (fun e => covers e r) then .agreement
      else if covers d r && !exceptionApplies h then .statute
      else .noBasisHere := by
  simp [assess, hs, OnlineReturns.timing, Nat.not_lt.mpr hr, Nat.not_lt.mpr hd]
  split <;> simp

include hs hr hd in
theorem statutory_iff :
    assess s h p r d none = .statute ↔
      (r < d.day ∨ (r = d.day ∧ d.withinCutoff = true)) ∧
      (∀ i ∈ h.operator, h.signing < i) ∧ (∀ i ∈ h.others, h.signing < i) := by
  rw [valid_cases s hs h p r d hr hd]
  unfold exceptionApplies
  cases h.operator <;> cases h.others <;> simp [covers, already]
  grind

include hs hr hd in
theorem better_term (e : Deadline) :
    assess s h p r d (some e) =
      if covers e r then .agreement else assess s h p r d none := by
  simp [valid_cases s hs h p r d hr hd]

include hs hd in
theorem seventh_day (clear : exceptionApplies h = false) (cut : d.withinCutoff = true) :
    assess s h p (p+7) d none = .statute := by
  rw [valid_cases s hs h p _ d (by omega) hd]
  rcases Nat.eq_or_lt_of_le hd with eq | lt
  · simp [covers, clear, cut, eq]
  · simp [covers, clear, lt]

include hs hr hd in
theorem other_operator_before (a i : Nat) (x : Option Nat) (hi : i ≤ a) :
    assess s ⟨a,x,some i⟩ p r d none = .noBasisHere := by
  rw [valid_cases s hs _ p r d hr hd]
  simp [exceptionApplies, already, hi]

include hs in
theorem eighth_day (h : History) (p : Nat) :
    assess s h p (p+8) ⟨p+7,true⟩ none = .noBasisHere ∧
    assess s h p (p+8) ⟨p+7,true⟩ (some ⟨p+10,true⟩) = .agreement := by
  simp [valid_cases s hs h p (p+8) ⟨p+7,true⟩ (by omega) (by simp), covers]

def demo : Basis :=
  assess ⟨true, true, false⟩ ⟨5, none, some 3⟩ 100 108 ⟨107, true⟩ (some ⟨110, true⟩)

end CnLaw.Semantics.PrepaidRefundEligibility
