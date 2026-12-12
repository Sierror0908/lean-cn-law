import CnLaw.Kernel.RulePair
import CnLaw.Semantics.CivilCommercial.Succession.Succession

namespace CnLaw.Semantics.ExceptionCases

open CnLaw.RulePair

/-! Labour Contract Law (2012 amendment, effective 2013-07-01), Arts. 42(4), 44(1), 45.
Consider one fixed-term contract and its expiry date. Pregnancy is the only Art. 42
ground under consideration. Assume no independent ground for ending the contract. -/
structure ExpiryFacts where
  termReached : Bool
  pregnant : Bool
  deriving Repr, DecidableEq

inductive ContractEffect where | endsAtExpiry | continuesAtExpiry
  deriving Repr, DecidableEq

def expiryRule : Rule ExpiryFacts ContractEffect :=
  ⟨(·.termReached), (·.pregnant), .endsAtExpiry⟩

def extensionRule : Rule ExpiryFacts ContractEffect :=
  ⟨fun f => f.termReached && f.pregnant, fun _ => false, .continuesAtExpiry⟩

def expiryCheck (f : ExpiryFacts) : Result :=
  assess expiryRule extensionRule f (· != ·) .neither

/-- Translation fixture: apply each article alone and vary the priority of Art. 45.
Both raw effects refer to the status of the very same contract at the expiry date. -/
def unlinkedExpiry (f : ExpiryFacts) (priority : Priority) : Result :=
  assess { expiryRule with blocked := fun _ => false } extensionRule f (· != ·) priority

theorem priority_restores_expiry (f : ExpiryFacts) :
    unlinkedExpiry f .right = expiryCheck f := by
  cases f with
  | mk t p => cases t <;> cases p <;> rfl

theorem expiry_routes (t p : Bool) :
    expiryCheck ⟨t, p⟩ = if t then (if p then .onlyRight else .onlyLeft) else .noEffect := by
  cases t <;> cases p <;> rfl

theorem extension_has_own_premises (f : ExpiryFacts) :
    extensionRule.active f = true ↔ f.termReached = true ∧ f.pregnant = true := by
  simp [Rule.active, extensionRule]

/-! Positive control from the archived phase-one Art. 1121(2) translation.
The two rule instances concern opposite directions for one pair. When both are
active, neither direction has priority. Require two distinct persons who could
inherit from each other, died in one event and have no established order of death. -/
open CnLaw.Semantics.Succession

structure DisasterFacts where
  first : DisasterPerson
  second : DisasterPerson
  mutualHeirs : Bool
  sameEvent : Bool
  orderUnknown : Bool
  deriving Repr, DecidableEq

def jointPremises (f : DisasterFacts) : Bool :=
  f.first.id != f.second.id && f.mutualHeirs && f.sameEvent && f.orderUnknown

inductive StrictOrder where | firstBeforeSecond | secondBeforeFirst
  deriving Repr, DecidableEq

def earlierRules (before : DisasterPerson → DisasterPerson → Bool) :
    Rule DisasterFacts StrictOrder × Rule DisasterFacts StrictOrder :=
  (⟨fun f => jointPremises f && before f.first f.second, fun _ => false, .firstBeforeSecond⟩,
   ⟨fun f => jointPremises f && before f.second f.first, fun _ => false, .secondBeforeFirst⟩)

def orderCheck (before : DisasterPerson → DisasterPerson → Bool) (f : DisasterFacts) : Result :=
  let rules := earlierRules before
  assess rules.1 rules.2 f (· != ·) .neither

theorem historical_conflict_iff (f : DisasterFacts) :
    orderCheck diesBeforeLiteral f = .conflict ↔
      jointPremises f = true ∧ f.first.hasOtherHeirs = false ∧ f.second.hasOtherHeirs = false := by
  simp [orderCheck, earlierRules, conflict_iff, Rule.active, diesBeforeLiteral, and_assoc,
    and_left_comm, and_comm]

def pairedEarlier (a b : DisasterPerson) : Bool :=
  decide (resolveDeathOrderLiteral a b = some .firstDiesEarlier)

theorem corrected_pair_consistent (f : DisasterFacts) : orderCheck pairedEarlier f ≠ .conflict := by
  intro h
  simp [orderCheck, conflict_iff, earlierRules, Rule.active, pairedEarlier] at h
  exact art1121_literal_never_mutual_predecease f.first f.second ⟨h.1.2, h.2.2⟩

end CnLaw.Semantics.ExceptionCases
