import CnLaw.Semantics.Economic.Taxation.DomesticAnnualTaxBase
import CnLaw.Semantics.Economic.Taxation.FiveYearLossCarryforward
import CnLaw.Semantics.Economic.Taxation.SmallLowProfitCIT

/-!
# A100000 第29–33行：一般税率与小型微利企业优惠对账

限定境内、无其他减免及税额抵免。优惠算术与旧报表行号适用期分开；完整工作表从2024税年度起使用修订后的行号。
第29行保留25%，小型微利企业优惠体现为第31行减免，不改第29行。
第30–33行使用1/20分的精确中间单位，不模拟实际填报取整。
-/
namespace CnLaw.Semantics.DomesticAnnualTaxRows

open CnLaw.Semantics

structure TaxRows where
  rate29Percent : Nat
  gross30 : Nat
  relief31 : Nat
  credit32 : Nat
  net33 : Nat
  deriving Repr, DecidableEq

def model (p : SmallLowProfitCIT.AnnualInputs) : Option TaxRows :=
  if SmallLowProfitCIT.supported p then
    let gross := 5 * p.taxableIncomeFen
    let relief := if SmallLowProfitCIT.qualifies p then 4 * p.taxableIncomeFen else 0
    some ⟨25, gross, relief, 0, gross - relief⟩
  else none

theorem unsupported_iff (p : SmallLowProfitCIT.AnnualInputs) :
    model p = none ↔ ¬ SmallLowProfitCIT.supported p := by
  unfold model
  split <;> simp_all

theorem eligible_lines (p : SmallLowProfitCIT.AnnualInputs)
    (hs : SmallLowProfitCIT.supported p) (hq : SmallLowProfitCIT.qualifies p) :
    model p = some ⟨25, 5 * p.taxableIncomeFen, 4 * p.taxableIncomeFen, 0, p.taxableIncomeFen⟩ := by
  have h : 5 * p.taxableIncomeFen - 4 * p.taxableIncomeFen = p.taxableIncomeFen := by omega
  simp [model, hs, hq, h]

theorem ordinary_lines (p : SmallLowProfitCIT.AnnualInputs)
    (hs : SmallLowProfitCIT.supported p) (hq : ¬ SmallLowProfitCIT.qualifies p) :
    model p = some ⟨25, 5 * p.taxableIncomeFen, 0, 0, 5 * p.taxableIncomeFen⟩ := by
  simp [model, hs, hq]

theorem equivalent_to_direct_tax_for_all_inputs (p : SmallLowProfitCIT.AnnualInputs) :
    (model p).map TaxRows.net33 = SmallLowProfitCIT.taxTwentiethFen p := by
  by_cases hs : SmallLowProfitCIT.supported p
  · by_cases hq : SmallLowProfitCIT.qualifies p
    · rw [eligible_lines p hs hq, SmallLowProfitCIT.discounted p hs hq]
      rfl
    · rw [ordinary_lines p hs hq, SmallLowProfitCIT.standard p hs hq]
      rfl
  · simp [model, SmallLowProfitCIT.taxTwentiethFen, hs]

/-- 2025年第1号公告修订的表式自2024税年度汇算起使用。 -/
def formModel (p : SmallLowProfitCIT.AnnualInputs) : Option TaxRows :=
  if 2024 ≤ p.year then model p else none

theorem earlier_form_excluded (p : SmallLowProfitCIT.AnnualInputs) (h : p.year < 2024) :
    formModel p = none := by
  simp [formModel, Nat.not_le.mpr h]

structure Worksheet where
  row26Fen : Nat
  row28Fen : Nat
  rows : TaxRows
  deriving Repr, DecidableEq

/-- 档案 p 的税基字段由第28行覆盖；x 的第26行由已核实旧亏损台账重算。 -/
def fromLedger (b : FiveYearLossCarryforward.Ledger) (x : DomesticAnnualTaxBase.Inputs)
    (p : SmallLowProfitCIT.AnnualInputs) : Option Worksheet := do
  let used := FiveYearLossCarryforward.row26Fen b (DomesticAnnualTaxBase.adjusted24Fen x) x.relief25Fen
  let taxBase ← DomesticAnnualTaxBase.model { x with priorLoss26Fen := used }
  let rows ← formModel { p with taxableIncomeFen := taxBase.taxable28Fen }
  return ⟨used, taxBase.taxable28Fen, rows⟩

theorem worked_example :
    let b : FiveYearLossCarryforward.Ledger := ⟨1_200_000, 800_000, 0, 0, 0⟩
    let x : DomesticAnnualTaxBase.Inputs :=
      ⟨10_000_000, 0, 2_000_000, 1_000_000, 500_000, 0, 500_000, 0, 1_000_000⟩
    let p : SmallLowProfitCIT.AnnualInputs := ⟨2026, true, 0, 30, 1, 20_000_000, 1⟩
    fromLedger b x p = some ⟨2_000_000, 7_000_000, ⟨25, 35_000_000, 28_000_000, 0, 7_000_000⟩⟩ := by
  decide

theorem cap_and_one_yuan_above :
    let p : SmallLowProfitCIT.AnnualInputs := ⟨2026, true, 300_000_000, 300, 1, 5_000_000_000, 1⟩
    model p = some ⟨25, 1_500_000_000, 1_200_000_000, 0, 300_000_000⟩ ∧
    model {p with taxableIncomeFen := 300_000_100} =
      some ⟨25, 1_500_000_500, 0, 0, 1_500_000_500⟩ := by decide

end CnLaw.Semantics.DomesticAnnualTaxRows
