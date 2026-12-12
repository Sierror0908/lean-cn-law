import CnLaw.Generated.Procedural.LaborArbitrationLaw
import CnLaw.Generated.Procedural.LaborArbitrationCaseRules

namespace CnLaw.Semantics.LaborDisputeRepresentatives

open CnLaw.Generated

theorem sources :
    LaborArbitrationLaw.sec_7.subs = [("1", Status.inForce)] ∧
    LaborArbitrationCaseRules.sec_62.subs = [("1", Status.inForce), ("2", Status.inForce)] ∧
    LaborArbitrationCaseRules.sec_63.subs = [("1", Status.inForce), ("2", Status.inForce)] :=
  ⟨rfl, rfl, rfl⟩

/-- Art. 7 permits election in mediation, arbitration and litigation.
The inputs concern the workers' side of one established labor dispute. -/
def mayElect (workers : Option Nat) (common : Option Bool) : Option Bool := do
  let n ← workers
  let c ← common
  return decide (10 ≤ n) && c

theorem election_iff (n : Nat) (c : Bool) :
    mayElect (some n) (some c) = some true ↔ 10 ≤ n ∧ c = true := by
  simp [mayElect]

theorem election_pending (n : Option Nat) (c : Option Bool) :
    mayElect n c = none ↔ n = none ∨ c = none := by
  cases n <;> cases c <;> simp [mayElect]

/-- Art. 62(1) also covers disputes over performance of a collective contract.
Either established ground suffices even if the other is unknown. -/
def withinSectionScope (workers : Option Nat) (common collectivePerformance : Option Bool) :
    Option Bool :=
  match mayElect workers common, collectivePerformance with
  | some true, _ | _, some true => some true
  | some false, some false => some false
  | _, _ => none

theorem section_iff (n : Option Nat) (c k : Option Bool) :
    withinSectionScope n c k = some true ↔ mayElect n c = some true ∨ k = some true := by
  unfold withinSectionScope
  cases mayElect n c <;> cases k <;> repeat' first | cases ‹Bool› | decide

theorem section_pending (n : Option Nat) (c k : Option Bool) :
    withinSectionScope n c k = none ↔
      (mayElect n c = none ∧ k ≠ some true) ∨ (k = none ∧ mayElect n c ≠ some true) := by
  unfold withinSectionScope
  cases mayElect n c <;> cases k <;> repeat' first | cases ‹Bool› | decide

/-- Art. 62(2). For a case already in scope, distinguish eligibility
under Art. 56(1) from actual use of simplified handling. -/
def sectionRestrictions (eligible simplified : Option Bool) : Option Bool :=
  match eligible, simplified with
  | _, some false => some true
  | some true, some true => some false
  | _, _ => none

theorem simplified_exception (e s : Option Bool) :
    sectionRestrictions e s = some false ↔ e = some true ∧ s = some true := by
  cases e <;> cases s <;> repeat' first | cases ‹Bool› | decide

theorem restrictions_pending (e s : Option Bool) :
    sectionRestrictions e s = none ↔ s = none ∨ (s = some true ∧ e ≠ some true) := by
  cases e <;> cases s <;> repeat' first | cases ‹Bool› | decide

/-- Art. 63(1) only, assuming section restrictions apply. Check a proposed slate for common-claim arbitration.
A failed Art. 7 gate needs no slate. Election itself remains optional. -/
def arbitrationSlate (workers : Option Nat) (common : Option Bool) (reps : Option Nat) :
    Option Bool := do
  if ← mayElect workers common then
    let r ← reps
    return decide (3 ≤ r ∧ r ≤ 5)
  else return false

theorem slate_iff (n r : Nat) (c : Bool) :
    arbitrationSlate (some n) (some c) (some r) = some true ↔
      10 ≤ n ∧ c = true ∧ 3 ≤ r ∧ r ≤ 5 := by
  simp [arbitrationSlate, mayElect]
  split <;> simp_all <;> omega

theorem slate_pending (n : Option Nat) (c : Option Bool) (r : Option Nat) :
    arbitrationSlate n c r = none ↔
      mayElect n c = none ∨ (mayElect n c = some true ∧ r = none) := by
  unfold arbitrationSlate
  cases mayElect n c with
  | none => simp
  | some b => cases b <;> cases r <;> simp

theorem outside_range (n r : Nat) (h : r < 3 ∨ 5 < r) :
    arbitrationSlate (some n) (some true) (some r) = some false := by
  simp [arbitrationSlate, mayElect]
  omega

inductive Disposition where
  | changeClaim | abandonClaim | admitOpposingClaim | settle

inductive Act where
  | ordinary
  | dispose (action : Disposition)

/-- Given an established arbitration representative and a specific represented
party, check only the Art. 63(1) consent requirement for this act. -/
def authorized (act : Option Act) (consent : Disposition → Option Bool) : Option Bool :=
  match act with
  | none => none
  | some .ordinary => some true
  | some (.dispose d) => consent d

theorem ordinary_effect (consent : Disposition → Option Bool) :
    authorized (some .ordinary) consent = some true := rfl

theorem disposition_requires_consent (d : Disposition) (consent : Disposition → Option Bool) :
    authorized (some (.dispose d)) consent = consent d := rfl

theorem authority_pending (a : Option Act) (consent : Disposition → Option Bool) :
    authorized a consent = none ↔
      a = none ∨ ∃ d, a = some (.dispose d) ∧ consent d = none := by
  cases a with
  | none => simp [authorized]
  | some a => cases a <;> simp [authorized]

theorem no_abandonment (consent : Disposition → Option Bool)
    (h : consent .abandonClaim = some false) :
    authorized (some (.dispose .abandonClaim)) consent = some false := h

example : arbitrationSlate (some 10) (some true) (some 3) = some true := rfl
example : arbitrationSlate (some 10) (some true) (some 5) = some true := rfl
example : arbitrationSlate (some 9) (some true) (some 3) = some false := rfl
example : arbitrationSlate (some 10) (some true) (some 2) = some false := rfl
example : arbitrationSlate (some 10) (some true) (some 6) = some false := rfl

end CnLaw.Semantics.LaborDisputeRepresentatives
