import CnLaw.Semantics.Economic.Taxation.VatGeneralMainline

namespace CnLaw.Semantics.VatInputCredit

/-- These are external determinations about a canonical invoice record,
    not judgments made by the arithmetic checker. A confirmed special invoice
    has verified taxpayer, current-period use, non-agricultural 2A01 routing,
    eligible ordinary general use, and no previous deduction. -/
inductive Disposition where
  | confirmedCurrentGeneralSpecialInvoice
  | knownOutsideSlice
  | unresolved
  deriving DecidableEq, Repr

structure Invoice where
  canonicalId : String
  taxFen : Int
  disposition : Disposition
  deriving DecidableEq, Repr

def supported (i : Invoice) : Prop :=
  i.canonicalId ≠ "" ∧ 0 < i.taxFen ∧
    i.disposition = .confirmedCurrentGeneralSpecialInvoice

instance (i : Invoice) : Decidable (supported i) := by unfold supported; infer_instance

/-- The caller verifies that the list covers the whole 2A01 tax column for
    one taxpayer and one applicable tax period, without unmodeled adjustments.
    No mixed allocation, red/negative adjustments or netting of unsupported items.
    The remaining fields are independent form evidence, not default zeros. -/
structure Input where
  confirmedComplete : Bool
  invoices : List Invoice
  other2AConfirmedFen : Option Int
  immediateRefund2C01Fen : Option Int

def invoiceTax (is : List Invoice) : Nat := (is.map (·.taxFen.toNat)).sum

def eligibleInput (x : Input) : Prop :=
  x.confirmedComplete = true ∧
  x.other2AConfirmedFen = some 0 ∧ x.immediateRefund2C01Fen = some 0 ∧
  (x.invoices.map (·.canonicalId)).Nodup ∧ x.invoices.all (fun i => decide (supported i)) = true

instance (x : Input) : Decidable (eligibleInput x) := by unfold eligibleInput; infer_instance

/-- Reconcile the narrow scope where 2A01 is the entire 2A00 tax and
    2C01 is known to be zero. This does not check 2B00, 2C02 or 0B04. -/
def general0B02? (x : Input) : Option Nat :=
  if eligibleInput x then some (invoiceTax x.invoices) else none

theorem accepted_iff (x : Input) (k : Nat) :
    general0B02? x = some k ↔ eligibleInput x ∧ invoiceTax x.invoices = k := by
  by_cases h : eligibleInput x <;> simp [general0B02?, h]

theorem rejected_iff (x : Input) : general0B02? x = none ↔ ¬ eligibleInput x := by
  by_cases h : eligibleInput x <;> simp [general0B02?, h]

theorem accepted_invoice_supported (x : Input) (k : Nat) (i : Invoice)
    (h : general0B02? x = some k) (hi : i ∈ x.invoices) : supported i := by
  have checked := ((accepted_iff x k).mp h).1.2.2.2.2
  exact of_decide_eq_true ((List.all_eq_true.mp checked) i hi)

theorem accepted_no_duplicate_ids (x : Input) (k : Nat) (h : general0B02? x = some k) :
    (x.invoices.map (·.canonicalId)).Nodup :=
  ((accepted_iff x k).mp h).1.2.2.2.1

private theorem cast_invoice_tax (is : List Invoice)
    (h : ∀ i ∈ is, 0 < i.taxFen) :
    (invoiceTax is : Int) = (is.map (·.taxFen)).sum := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have h₁ := h i (by simp)
    have h₂ := ih (fun j hj => h j (by simp [hj]))
    simp only [invoiceTax, List.map_cons, List.sum_cons, Int.natCast_add] at h₂ ⊢
    rw [Int.toNat_of_nonneg (Int.le_of_lt h₁), h₂]

theorem accepted_matches_form (x : Input) (k : Nat) (h : general0B02? x = some k) :
    ∃ other immediate : Int,
      x.other2AConfirmedFen = some other ∧ x.immediateRefund2C01Fen = some immediate ∧
      (k : Int) = (x.invoices.map (·.taxFen)).sum + other - immediate := by
  obtain ⟨⟨_,hOther,hImmediate,_,_⟩, hSum⟩ := (accepted_iff x k).mp h
  have exactSum := cast_invoice_tax x.invoices
    (fun i hi => (accepted_invoice_supported x k i h hi).2.1)
  exact ⟨0,0,hOther,hImmediate,by simpa [hSum] using exactSum⟩

private def fixture : Input :=
  ⟨true, [⟨"a",1300,.confirmedCurrentGeneralSpecialInvoice⟩,
          ⟨"b",900,.confirmedCurrentGeneralSpecialInvoice⟩], some 0, some 0⟩

example : general0B02? fixture = some 2200 := by decide
example : general0B02? {fixture with invoices :=
  [⟨"a",900,.confirmedCurrentGeneralSpecialInvoice⟩,
   ⟨"b",900,.confirmedCurrentGeneralSpecialInvoice⟩]} = some 1800 := by decide
example : general0B02? {fixture with invoices := []} = some 0 := by decide
example : general0B02? {fixture with invoices := [], confirmedComplete := false} = none := by decide
example : general0B02? {fixture with other2AConfirmedFen := none} = none := by decide
example : general0B02? {fixture with immediateRefund2C01Fen := some 1} = none := by decide
example : general0B02? {fixture with invoices :=
  [⟨"a",1300,.confirmedCurrentGeneralSpecialInvoice⟩,
   ⟨"a",900,.confirmedCurrentGeneralSpecialInvoice⟩]} = none := by decide
example : general0B02? {fixture with invoices := [⟨"a",900,.unresolved⟩]} = none := by decide
example : general0B02? {fixture with invoices := [⟨"a",900,.knownOutsideSlice⟩]} = none := by decide
example : general0B02? {fixture with invoices :=
  [⟨"a",-900,.confirmedCurrentGeneralSpecialInvoice⟩]} = none := by decide
example : general0B02? {fixture with invoices :=
  [⟨"",900,.confirmedCurrentGeneralSpecialInvoice⟩]} = none := by decide

section Mainline
open CnLaw.Semantics.VatGeneralMainline (Opening Filing Result)
open CnLaw.Semantics.VatGeneralMainline

/-- In this optional entry point the proposed 0B02 must reconcile with the
    complete narrow invoice list; 0B04 remains the separate filing input. -/
def runWithVerifiedInput (o : Opening) (a : Annex1A.Input) (x : Input) (f : Filing) :
    Option Result := do
  let b02 ← general0B02? x
  if f.b02 = b02 then runWithAnnex o a f else none

theorem runWithVerifiedInput_eq (o : Opening) (a : Annex1A.Input) (x : Input)
    (f : Filing) (h : general0B02? x = some f.b02) :
    runWithVerifiedInput o a x f = runWithAnnex o a f := by
  simp [runWithVerifiedInput, h]

theorem runWithVerifiedInput_rejects (o : Opening) (a : Annex1A.Input) (x : Input)
    (f : Filing) (h : general0B02? x ≠ some f.b02) :
    runWithVerifiedInput o a x f = none := by
  cases hx : general0B02? x with
  | none => simp [runWithVerifiedInput, hx]
  | some k =>
    have hn : f.b02 ≠ k := by
      intro he
      exact h (by simp [hx, he])
    simp [runWithVerifiedInput, hx, hn]

private def outputFixture : Annex1A.Input :=
  ⟨true,.confirmedAbsent,.confirmedAbsent,.reported ⟨20000,none,20000,2600⟩⟩

-- Ordinary 0B04 transfer of 100 fen remains independent of the 2200 fen
-- reconciled as 0B02. The final net is 2600 - (2200 - 100) = 500 fen.
example : runWithVerifiedInput ⟨0,0⟩ outputFixture fixture ⟨2200,100,0,0,0,0,0,0⟩ =
    some ⟨2100,2100,500,0,500,500,⟨0,0⟩⟩ := by decide
example : runWithVerifiedInput ⟨0,0⟩ outputFixture fixture ⟨2199,100,0,0,0,0,0,0⟩ =
    none := by decide

end Mainline

end CnLaw.Semantics.VatInputCredit
