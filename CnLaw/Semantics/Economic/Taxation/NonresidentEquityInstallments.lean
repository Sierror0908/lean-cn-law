import Lean

namespace CnLaw.Semantics.NonresidentEquityInstallments

/-- The result of an installment is (remaining verified basis, taxable gain).
This is the elected cost-first calculation for one already-qualified transfer. -/
def step (basis receipt : Nat) : Nat × Nat :=
  (basis - receipt, receipt - basis)

def account (basis : Nat) : List Nat → Nat × Nat
  | [] => (basis, 0)
  | receipt :: rest =>
    let period := step basis receipt
    let later := account period.1 rest
    (later.1, period.2 + later.2)

theorem account_eq (basis : Nat) (receipts : List Nat) :
    account basis receipts = (basis - receipts.sum, receipts.sum - basis) := by
  induction receipts generalizing basis with
  | nil => simp [account]
  | cons x xs ih =>
    simp only [account, step, ih, List.sum_cons]
    congr 1 <;> omega

theorem installment_partition_invariant (basis : Nat) (a b : List Nat)
    (h : a.sum = b.sum) : account basis a = account basis b := by
  rw [account_eq, account_eq, h]

structure TaggedReceipt where
  transferId : Nat
  receivedFen : Nat
  deriving DecidableEq, Repr

/-- This entry accepts only rows from the specified transaction and only
when the elective cost-first treatment is confirmed by the caller. -/
def accountChecked (transferId basis : Nat) (elected : Bool)
    (receipts : List TaggedReceipt) : Option (Nat × Nat) :=
  if elected && receipts.all (fun r => r.transferId == transferId) then
    some (account basis (receipts.map TaggedReceipt.receivedFen))
  else none

theorem checked_iff (transferId basis : Nat) (elected : Bool)
    (receipts : List TaggedReceipt) (r : Nat × Nat) :
    accountChecked transferId basis elected receipts = some r ↔
      elected = true ∧ (∀ x ∈ receipts, x.transferId = transferId) ∧
        account basis (receipts.map TaggedReceipt.receivedFen) = r := by
  simp only [accountChecked, Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
  split
  next h => exact ⟨fun e => ⟨h.1, h.2, Option.some.inj e⟩, fun e => congrArg some e.2.2⟩
  next h =>
    constructor
    · intro hh
      contradiction
    · intro hh
      exact (h ⟨hh.1, hh.2.1⟩).elim

theorem acceptance :
    account 100 [40] = (60, 0) ∧
    account 100 [40, 60] = (0, 0) ∧
    account 100 [40, 61] = (0, 1) ∧
    accountChecked 1 100 true [⟨1, 40⟩, ⟨2, 61⟩] = none ∧
    accountChecked 1 100 false [⟨1, 101⟩] = none := by decide

/-- SAT's official explanation, question 7; amounts are in fen. -/
theorem official_example :
    step 500000000 300000000 = (200000000, 0) ∧
    step 200000000 400000000 = (0, 200000000) ∧
    step 0 300000000 = (0, 300000000) ∧
    account 500000000 [300000000, 400000000, 300000000] = (0, 500000000) := by decide

end CnLaw.Semantics.NonresidentEquityInstallments
