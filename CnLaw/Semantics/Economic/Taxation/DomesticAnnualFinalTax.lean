import CnLaw.Semantics.Economic.Taxation.DomesticAnnualSettlement

/-!
# A100000 第45行：境内非跨地区经营企业，且第42–44行无调整

本模型只适用于第42–44行均经核实为零的分支，不把缺失数据解释为零，
也不把报表中的应退税额解释为实际已到账。金额使用精确的1/20分。
-/
namespace CnLaw.Semantics.DomesticAnnualFinalTax

open CnLaw.Semantics

/-- 已核实的第42–44行金额；保留符号，不预设查补或调整只增不减。 -/
structure Adjustments where
  localRelief42 : Int
  audit43 : Int
  special44 : Int
  deriving Repr, DecidableEq

def ZeroAdjustments (a : Adjustments) : Prop :=
  a.localRelief42 = 0 ∧ a.audit43 = 0 ∧ a.special44 = 0

instance (a : Adjustments) : Decidable (ZeroAdjustments a) := by
  unfold ZeroAdjustments
  infer_instance

structure Worksheet where
  calculation : DomesticAnnualTaxRows.Worksheet
  settlement : DomesticAnnualSettlement.Rows
  balance45 : Int
  deriving Repr, DecidableEq

def fromLedger (b : FiveYearLossCarryforward.Ledger) (x : DomesticAnnualTaxBase.Inputs)
    (p : SmallLowProfitCIT.AnnualInputs) (s : DomesticAnnualSettlement.Inputs)
    (a : Adjustments) : Option Worksheet :=
  if ZeroAdjustments a then
    (DomesticAnnualSettlement.fromLedger b x p s).map fun (w, r) =>
      ⟨w, r, r.balance38 - a.localRelief42 - a.audit43 - a.special44⟩
  else none

theorem supported_iff (b : FiveYearLossCarryforward.Ledger) (x : DomesticAnnualTaxBase.Inputs)
    (p : SmallLowProfitCIT.AnnualInputs) (s : DomesticAnnualSettlement.Inputs)
    (a : Adjustments) :
    fromLedger b x p s a ≠ none ↔
      ZeroAdjustments a ∧ DomesticAnnualSettlement.fromLedger b x p s ≠ none := by
  by_cases h : ZeroAdjustments a
  · cases e : DomesticAnnualSettlement.fromLedger b x p s <;> simp [fromLedger, h, e]
  · simp [fromLedger, h]

theorem exact_result (b : FiveYearLossCarryforward.Ledger) (x : DomesticAnnualTaxBase.Inputs)
    (p : SmallLowProfitCIT.AnnualInputs) (s : DomesticAnnualSettlement.Inputs)
    (a : Adjustments) (w : Worksheet) :
    fromLedger b x p s a = some w ↔
      ZeroAdjustments a ∧
        DomesticAnnualSettlement.fromLedger b x p s = some (w.calculation, w.settlement) ∧
        w.balance45 = w.settlement.balance38 := by
  by_cases h : ZeroAdjustments a
  · have ⟨h42, h43, h44⟩ := h
    cases e : DomesticAnnualSettlement.fromLedger b x p s with
    | none => simp [fromLedger, h, e]
    | some pair =>
      rcases pair with ⟨c, r⟩
      cases w with
      | mk c' r' net =>
        simp [fromLedger, h, e, h42, h43, h44, eq_comm, and_assoc]
        intro _ hr
        cases hr
        rfl
  · simp [fromLedger, h]

theorem signed_balance_identity (b : FiveYearLossCarryforward.Ledger)
    (x : DomesticAnnualTaxBase.Inputs) (p : SmallLowProfitCIT.AnnualInputs)
    (s : DomesticAnnualSettlement.Inputs) (a : Adjustments) (w : Worksheet)
    (hw : fromLedger b x p s a = some w) :
    w.balance45 + (w.settlement.prepay37 : Int) = (w.calculation.rows.net33 : Int) := by
  obtain ⟨_, hs, h45⟩ := (exact_result b x p s a w).mp hw
  obtain ⟨_, ht, hb⟩ := DomesticAnnualSettlement.linked b x p s _ _ hs
  rw [h45, hb, ht]

theorem worked_example :
    let b : FiveYearLossCarryforward.Ledger := ⟨1_200_000, 800_000, 0, 0, 0⟩
    let x : DomesticAnnualTaxBase.Inputs :=
      ⟨10_000_000, 0, 2_000_000, 1_000_000, 500_000, 0, 500_000, 0, 1_000_000⟩
    let p : SmallLowProfitCIT.AnnualInputs := ⟨2026, true, 0, 30, 1, 20_000_000, 1⟩
    let settle := fun fen => (fromLedger b x p ⟨true, 0, 0, fen⟩ ⟨0, 0, 0⟩).map Worksheet.balance45
    settle 300_000 = some 1_000_000 ∧ settle 350_000 = some 0 ∧
      settle 400_000 = some (-1_000_000) ∧
      fromLedger b x p ⟨true, 0, 0, 400_000⟩ ⟨0, 0, -20⟩ = none := by decide

end CnLaw.Semantics.DomesticAnnualFinalTax
