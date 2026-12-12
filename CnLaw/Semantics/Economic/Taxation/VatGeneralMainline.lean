import CnLaw.Semantics.Economic.Taxation.VatCreditCarryforward
import CnLaw.Semantics.Economic.Taxation.VatAdditionalCredit
import CnLaw.Semantics.Economic.Taxation.VatCurrentSettlement
import CnLaw.Semantics.Economic.Taxation.VatDomesticOutput

namespace CnLaw.Semantics.VatGeneralMainline

namespace Annex1A
open CnLaw.Semantics.VatDomesticOutput
open CnLaw.Semantics.VatRateEdges (Rate)
/-- Reported values from the 1A “全部业务” row for this rate only.
    No raw transaction or invoice field. All monetary values in fen. -/
structure Row where
  col7 : Nat
  col10 : Option Nat -- blank for a taxpayer without deduction items
  col11 : Nat
  col12 : Nat
deriving Repr
/-- Absence requires evidence of non-applicability, not a missing cell. -/
inductive Slot where
  | unknown | confirmedAbsent | reported (row : Row)
def slot? (r : Rate) : Slot → Option Nat
  | .unknown => none
  | .confirmedAbsent => some 0
  | .reported a =>
    if a.col10.isNone && a.col7 == a.col11 && exactFen? r a.col11 == some a.col12
    then some a.col12 else none
/-- Caller attests complete, single taxpayer/period, normal domestic-only return,
    no deductions, no unsupported rates or cases, nonnegative reported numbers.
    This declaration is not evidence independently verified by this function. -/
structure Input where
  scopeConfirmed : Bool
  six : Slot
  nine : Slot
  thirteen : Slot
def general0B01? (t : Input) : Option Nat := do
  if !t.scopeConfirmed then none else
    let x ← slot? .six t.six
    let y ← slot? .nine t.nine
    let z ← slot? .thirteen t.thirteen
    return x+y+z
theorem accepted_report_is_col12 (r : Rate) (a : Row) (k : Nat)
    (h : slot? r (.reported a) = some k) : k = a.col12 := by
  simp only [slot?] at h
  split at h <;> simp_all
end Annex1A

open CnLaw.Semantics
abbrev CF := VatCreditCarryforward.Period
structure Opening where
  input : Nat
  additional : Int
  deriving DecidableEq, Repr
structure Filing where
  b02 : Nat
  b04 : Nat
  accrued : Int
  excluded : Int
  adjustment : Int
  wholeB10 : Nat -- complete confirmed cell, including any branch prelevy
  b11 : Nat
  c01 : Nat
structure Result where
  b05 : Int
  b06 : Int
  b07 : Nat
  b09 : Nat
  b20 : Nat
  c02 : Nat
  closing : Opening -- input = 0B08, additional = 2D01 column 8
  deriving DecidableEq, Repr
/-- Compute the covered general-item path from an already confirmed 0B01.
The caller supplies validated form cells, not raw transactions or claims of eligibility.
A result is not a filing or an assessment. -/
def run (o : Opening) (confirmed0B01 : Nat) (f : Filing) : Option Result := do
  if f.wholeB10 ≠ 0 then none else
  let p : CF := ⟨confirmed0B01,f.b02,f.b04⟩
  let d := (VatCreditCarryforward.dueBeforeAdjustments o.input p).toNat
  let (used,rest) ← VatAdditionalCredit.rows ⟨o.additional,f.accrued,f.excluded,f.adjustment⟩ d
  let (tax,net) ← VatCurrentSettlement.settle ⟨d,used.toNat,f.wholeB10,f.b11,f.c01⟩
  return ⟨VatCreditCarryforward.available o.input p, VatCreditCarryforward.actual o.input p,
    d,used.toNat,tax,net,⟨(VatCreditCarryforward.ending o.input p).toNat,rest⟩⟩
theorem outside_b10 (o : Opening) (confirmed0B01 : Nat) (f : Filing) (h : f.wholeB10 ≠ 0) :
    run o confirmed0B01 f = none := by simp [run,h]
theorem convert_exact (o : Opening) (p : CF) :
    (((VatCreditCarryforward.dueBeforeAdjustments o.input p).toNat : Nat) : Int) =
      VatCreditCarryforward.dueBeforeAdjustments o.input p ∧
    (((VatCreditCarryforward.ending o.input p).toNat : Nat) : Int) =
      VatCreditCarryforward.ending o.input p := by
  obtain ⟨a,b⟩ := VatCreditCarryforward.nonnegative_rows (o.input : Int) p
  exact ⟨Int.toNat_of_nonneg a,Int.toNat_of_nonneg b⟩
theorem used_exact (i : VatAdditionalCredit.Inputs) (d : Nat) (a e : Int)
    (h : VatAdditionalCredit.rows i d = some (a,e)) :
    ((a.toNat : Nat) : Int) = a ∧ 0 ≤ e := by
  have t := VatAdditionalCredit.accepted_conserves i d a e h
  exact ⟨Int.toNat_of_nonneg t.1,t.2.2.1⟩


/-- Optional upstream reconciliation for complete, already reported domestic
1A rows in the no-deduction, exact-fen slice. -/
def runWithAnnex (o : Opening) (a : Annex1A.Input) (f : Filing) : Option Result := do
  let confirmed ← Annex1A.general0B01? a
  run o confirmed f

theorem runWithAnnex_eq (o : Opening) (a : Annex1A.Input) (f : Filing) :
    runWithAnnex o a f = (Annex1A.general0B01? a).bind (fun x => run o x f) := rfl

private def periodOne : Annex1A.Input :=
  ⟨true, .reported ⟨10000,none,10000,600⟩, .confirmedAbsent, .confirmedAbsent⟩
private def periodTwo : Annex1A.Input :=
  ⟨true, .confirmedAbsent, .reported ⟨10000,none,10000,900⟩, .confirmedAbsent⟩
private def first : Filing := ⟨900,0,60,0,0,0,0,0⟩
private def second : Filing := ⟨100,0,70,0,0,0,130,200⟩

-- Synthetic adjacent periods in which carry is independently applicable.
-- This is not a theorem about continuation of eligibility.
private def replay : Option (Result × Result) := do
  let x ← runWithAnnex ⟨0,0⟩ periodOne first
  let y ← runWithAnnex x.closing periodTwo second
  return (x,y)

example : replay =
    some (⟨900,600,0,0,0,0,⟨300,60⟩⟩, ⟨400,400,500,130,240,40,⟨0,0⟩⟩) := by decide
example : runWithAnnex ⟨0,0⟩ {periodOne with nine := .unknown} first = none := by decide
example : runWithAnnex ⟨300,60⟩
    {periodTwo with nine := .reported ⟨10000,none,10000,901⟩} second = none := by decide
example : run ⟨0,0⟩ 100 ⟨10,40,0,0,0,0,0,0⟩ =
    some ⟨-30,-30,130,0,130,130,⟨0,0⟩⟩ := by decide
example : run ⟨0,0⟩ 600 {first with wholeB10 := 1} = none := by decide
example : run ⟨0,0⟩ 600 {first with adjustment := 61} = none := by decide
example : run ⟨0,0⟩ 600 {first with excluded := -1} = none := by decide
example : run ⟨300,60⟩ 900 {second with b11 := 371} = none := by decide
example : run ⟨300,60⟩ 900 {second with c01 := 241} = none := by decide

end CnLaw.Semantics.VatGeneralMainline
