import CnLaw.Semantics.Economic.Taxation.ProductionMachineDepreciation

/-!
# A105050 第1、3行：普通工资薪金与职工福利费

仅纳入本年度入账且归属本年度的合理工资；核实实际支付及其年度汇算截止口径。
福利实际发生额须已按税法分类核实。本模块不判断合理性、福利性补贴的归类，
不处理以前年度工资补扣、股权激励或其他薪酬项。
-/
namespace CnLaw.Semantics.WageAndWelfareAdjustment

open CnLaw.Semantics

structure Inputs where
  bookedWageFen : Nat
  paidInYearFen : Nat
  paidAfterYearBeforeCloseFen : Nat
  bookedWelfareFen : Nat
  actualWelfareFen : Nat
  deriving Repr, DecidableEq

def wageTaxFen (x : Inputs) : Nat := x.paidInYearFen + x.paidAfterYearBeforeCloseFen

/-- 以1/50分为单位：14% = 7/50。 -/
def welfareTax (x : Inputs) : Nat :=
  min (50 * x.bookedWelfareFen) (min (50 * x.actualWelfareFen) (7 * wageTaxFen x))

def Supported (x : Inputs) : Prop :=
  wageTaxFen x ≤ x.bookedWageFen ∧ welfareTax x % 50 = 0

instance (x : Inputs) : Decidable (Supported x) := by
  unfold Supported
  infer_instance

theorem welfare_caps (x : Inputs) :
    welfareTax x ≤ 50 * x.bookedWelfareFen ∧
    welfareTax x ≤ 50 * x.actualWelfareFen ∧ welfareTax x ≤ 7 * wageTaxFen x := by
  unfold welfareTax
  omega

theorem wage_cap_binds (x : Inputs) :
    welfareTax x = 7 * wageTaxFen x ↔
      7 * wageTaxFen x ≤ 50 * x.bookedWelfareFen ∧
      7 * wageTaxFen x ≤ 50 * x.actualWelfareFen := by
  unfold welfareTax
  omega

theorem no_deductible_wage_no_welfare (x : Inputs) (h : wageTaxFen x = 0) :
    welfareTax x = 0 := by
  have hc := (welfare_caps x).2.2
  omega

structure Rows where
  wageTax1Fen : Nat
  welfareTax3Fen : Nat
  increase13Fen : Nat
  deriving Repr, DecidableEq

def rows (x : Inputs) : Option Rows :=
  if Supported x then
    let w := wageTaxFen x
    let f := welfareTax x / 50
    some ⟨w, f, x.bookedWageFen - w + (x.bookedWelfareFen - f)⟩
  else none

theorem rejects_iff (x : Inputs) : rows x = none ↔ ¬ Supported x := by
  unfold rows
  split <;> simp_all

theorem reconciles (x : Inputs) (r : Rows) (hr : rows x = some r) :
    r.wageTax1Fen = x.paidInYearFen + x.paidAfterYearBeforeCloseFen ∧
    50 * r.welfareTax3Fen = welfareTax x ∧
    r.increase13Fen + r.wageTax1Fen + r.welfareTax3Fen =
      x.bookedWageFen + x.bookedWelfareFen := by
  by_cases h : Supported x
  · have e := Option.some.inj (by simpa [rows, h] using hr)
    subst r
    have hw := h.1
    have hm := h.2
    have hf := (welfare_caps x).1
    change wageTaxFen x = x.paidInYearFen + x.paidAfterYearBeforeCloseFen ∧
      50 * (welfareTax x / 50) = welfareTax x ∧
      x.bookedWageFen - wageTaxFen x + (x.bookedWelfareFen - welfareTax x / 50) +
        wageTaxFen x + welfareTax x / 50 = x.bookedWageFen + x.bookedWelfareFen
    refine ⟨rfl, ?_, ?_⟩ <;> omega
  · simp [rows, h] at hr

/-- 本入口要求 A105050 未建模各行已核实为零；other 不含工资福利、招待费与折旧。 -/
def throughFinalTax (x : Inputs) (assets : List ProductionMachineDepreciation.Asset)
    (e : BusinessEntertainmentAdjustment.Inputs) (other : BusinessEntertainmentAdjustment.OtherRows)
    (m : DomesticAnnualTaxBase.Inputs) (b : FiveYearLossCarryforward.Ledger)
    (p : SmallLowProfitCIT.AnnualInputs) (s : DomesticAnnualSettlement.Inputs)
    (a : DomesticAnnualFinalTax.Adjustments) : Option DomesticAnnualFinalTax.Worksheet := do
  let r ← rows x
  ProductionMachineDepreciation.throughFinalTax assets e
    { other with increaseFen := other.increaseFen + r.increase13Fen } m b p s a

theorem welfare_threshold_examples :
    let x : Inputs := ⟨5_000_000, 4_500_000, 300_000, 800_000, 700_000⟩
    rows x = some ⟨4_800_000, 672_000, 328_000⟩ ∧
    rows {x with actualWelfareFen := 600_000} = some ⟨4_800_000, 600_000, 400_000⟩ ∧
    rows {x with bookedWelfareFen := 650_000} = some ⟨4_800_000, 650_000, 200_000⟩ ∧
    rows ⟨1, 1, 0, 1, 1⟩ = none ∧ rows ⟨0, 1, 0, 1, 1⟩ = none := by decide

theorem worked_example :
    let x : Inputs := ⟨5_000_000, 4_500_000, 300_000, 800_000, 700_000⟩
    let a : ProductionMachineDepreciation.Asset := ⟨1_200_000, 0, 12 * 2025 + 11, none, 150_000⟩
    let c : ProductionMachineDepreciation.Asset := {a with bookedAnnualFen := 80_000}
    let m : DomesticAnnualTaxBase.Inputs :=
      ⟨10_000_000, 0, 0, 0, 500_000, 0, 500_000, 0, 1_000_000⟩
    let ledger : FiveYearLossCarryforward.Ledger := ⟨1_200_000, 800_000, 0, 0, 0⟩
    let p : SmallLowProfitCIT.AnnualInputs := ⟨2026, true, 0, 30, 1, 20_000_000, 1⟩
    (throughFinalTax x [a,c] ⟨1_000_000, 100_000_000, 0⟩
       ⟨1_500_000, 1_000_000⟩ m ledger p ⟨true, 0, 0, 300_000⟩ ⟨0, 0, 0⟩).map
      (fun r => (r.calculation.row28Fen, r.balance45)) = some (7_318_000, 1_318_000) := by decide

end CnLaw.Semantics.WageAndWelfareAdjustment
