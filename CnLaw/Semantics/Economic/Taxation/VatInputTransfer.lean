import CnLaw.Semantics.Economic.Taxation.VatGeneralMainline

namespace CnLaw.Semantics.VatInputTransfer

/-- Effective facts determined outside the checker for purchased inventory
    (not fixed assets) of a general taxpayer. A confirmed event applies in the
    current tax period, and the whole identified tax lot is affected. -/
inductive Event where
  | confirmedAbnormalLoss
  | confirmedCollectiveWelfare
  | outsideOrUnresolved
  deriving DecidableEq, Repr

structure TaxLot where
  canonicalLotId : String
  /-- Input tax already deducted, directly attributable and not yet reversed. -/
  priorDeductedFen : Int
  event : Event
  deriving DecidableEq, Repr

def supports (x : TaxLot) : Prop :=
  x.canonicalLotId ≠ "" ∧ 0 < x.priorDeductedFen ∧
    (x.event = .confirmedAbnormalLoss ∨ x.event = .confirmedCollectiveWelfare)

instance (x : TaxLot) : Decidable (supports x) := by unfold supports; infer_instance

structure FilingEvidence where
  /-- Same taxpayer and period; the complete supported 2B03/2B04 amounts
      are represented without omitted or previously reversed tax lots. -/
  complete : Bool
  lots : List TaxLot
  /-- The remaining 2B rows are individually known zero, not merely net zero. -/
  other2BConfirmedZero : Bool
  immediate2C02Fen : Option Int

structure Rows where
  loss2B03 : Nat
  welfare2B04 : Nat
  deriving DecidableEq, Repr

def categorise : List TaxLot → Rows
  | [] => ⟨0,0⟩
  | x :: xs =>
    let r := categorise xs
    match x.event with
    | .confirmedAbnormalLoss => ⟨x.priorDeductedFen.toNat + r.loss2B03, r.welfare2B04⟩
    | .confirmedCollectiveWelfare => ⟨r.loss2B03, x.priorDeductedFen.toNat + r.welfare2B04⟩
    | .outsideOrUnresolved => r

def accepted (e : FilingEvidence) : Prop :=
  e.complete = true ∧ e.other2BConfirmedZero = true ∧ e.immediate2C02Fen = some 0 ∧
  (e.lots.map (·.canonicalLotId)).Nodup ∧ e.lots.all (fun x => decide (supports x)) = true

instance (e : FilingEvidence) : Decidable (accepted e) := by unfold accepted; infer_instance

def reconcileRows (e : FilingEvidence) : Option Rows :=
  if accepted e then some (categorise e.lots) else none

def general0B04? (e : FilingEvidence) : Option Nat :=
  (reconcileRows e).map fun r => r.loss2B03 + r.welfare2B04

theorem rows_iff (e : FilingEvidence) (r : Rows) :
    reconcileRows e = some r ↔ accepted e ∧ categorise e.lots = r := by
  by_cases h : accepted e <;> simp [reconcileRows,h]

theorem rejected_iff (e : FilingEvidence) : general0B04? e = none ↔ ¬ accepted e := by
  by_cases h : accepted e <;> simp [general0B04?,reconcileRows,h]

theorem accepted_lot (e : FilingEvidence) (r : Rows) (x : TaxLot)
    (h : reconcileRows e = some r) (hx : x ∈ e.lots) : supports x :=
  of_decide_eq_true ((List.all_eq_true.mp ((rows_iff e r).mp h).1.2.2.2.2) x hx)

theorem accepted_no_duplicates (e : FilingEvidence) (r : Rows)
    (h : reconcileRows e = some r) : (e.lots.map (·.canonicalLotId)).Nodup :=
  ((rows_iff e r).mp h).1.2.2.2.1

private theorem categorical_conservation (xs : List TaxLot)
    (h : ∀ x ∈ xs, supports x) :
    ((categorise xs).loss2B03 : Int) + ((categorise xs).welfare2B04 : Int) =
      (xs.map (·.priorDeductedFen)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨_,positive,kind⟩ := h x (by simp)
    have sub := ih (fun y hy => h y (by simp [hy]))
    have exactAmt := Int.toNat_of_nonneg (Int.le_of_lt positive)
    rcases kind with kind | kind
    · simp only [categorise,kind,List.map_cons,List.sum_cons,Int.natCast_add,exactAmt]
      omega
    · simp only [categorise,kind,List.map_cons,List.sum_cons,Int.natCast_add,exactAmt]
      omega

theorem accepted_matches_form (e : FilingEvidence) (r : Rows) (h : reconcileRows e = some r) :
    general0B04? e = some (r.loss2B03 + r.welfare2B04) ∧
    (r.loss2B03 : Int) + (r.welfare2B04 : Int) = (e.lots.map (·.priorDeductedFen)).sum := by
  constructor
  · simp [general0B04?,h]
  · have eqr := ((rows_iff e r).mp h).2
    rw [← eqr]
    exact categorical_conservation e.lots (fun x hx => accepted_lot e r x h hx)

open CnLaw.Semantics.VatGeneralMainline (Opening Filing Result run)

def runWithVerifiedTransfer (o : Opening) (confirmed0B01 : Nat) (e : FilingEvidence)
    (f : Filing) : Option Result := do
  let transfer ← general0B04? e
  if f.b04 = transfer then run o confirmed0B01 f else none

theorem run_eq (o : Opening) (b01 : Nat) (e : FilingEvidence) (f : Filing)
    (h : general0B04? e = some f.b04) :
    runWithVerifiedTransfer o b01 e f = run o b01 f := by
  simp [runWithVerifiedTransfer,h]

theorem mismatch_rejected (o : Opening) (b01 : Nat) (e : FilingEvidence) (f : Filing)
    (h : general0B04? e ≠ some f.b04) : runWithVerifiedTransfer o b01 e f = none := by
  cases ht : general0B04? e with
  | none => simp [runWithVerifiedTransfer,ht]
  | some k =>
    have neq : f.b04 ≠ k := fun eqn => h (by simp [eqn,ht])
    simp [runWithVerifiedTransfer,ht,neq]

private def evidence : FilingEvidence :=
  ⟨true,[⟨"A",80,.confirmedAbnormalLoss⟩,⟨"B",50,.confirmedCollectiveWelfare⟩],true,some 0⟩

example : reconcileRows evidence = some ⟨80,50⟩ := by decide
example : general0B04? evidence = some 130 := by decide
example : general0B04? {evidence with immediate2C02Fen := none} = none := by decide
example : general0B04? {evidence with immediate2C02Fen := some 1} = none := by decide
example : general0B04? {evidence with other2BConfirmedZero := false} = none := by decide
example : general0B04? {evidence with lots := [], complete := false} = none := by decide
example : general0B04? {evidence with lots := []} = some 0 := by decide
example : general0B04? {evidence with lots :=
  [⟨"A",80,.confirmedAbnormalLoss⟩,⟨"A",50,.confirmedCollectiveWelfare⟩]} = none := by decide
example : general0B04? {evidence with lots := [⟨"A",0,.confirmedAbnormalLoss⟩]} = none := by decide
example : general0B04? {evidence with lots := [⟨"A",-50,.confirmedCollectiveWelfare⟩]} = none := by decide
example : general0B04? {evidence with lots := [⟨"A",50,.outsideOrUnresolved⟩]} = none := by decide

-- 130 fen already deducted can exceed current 0B02 of 100 fen.
-- Preserve signed 0B05/0B06; 0B07 rises by 30, not by zero.
example : runWithVerifiedTransfer ⟨0,0⟩ 600 evidence ⟨100,130,0,0,0,0,0,0⟩ =
    some ⟨-30,-30,630,0,630,630,⟨0,0⟩⟩ := by decide
example : runWithVerifiedTransfer ⟨0,0⟩ 600 evidence ⟨100,129,0,0,0,0,0,0⟩ = none := by decide

end CnLaw.Semantics.VatInputTransfer
