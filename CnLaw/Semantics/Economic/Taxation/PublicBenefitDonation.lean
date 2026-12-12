import CnLaw.Semantics.Economic.Taxation.WageAndWelfareAdjustment

/-!
# A105070：一般限额公益性捐赠

同一企业连续纳税年度，捐赠已经核实符合资格且本年捐赠已全额计入损益。
只覆盖受12%限额的项目；台账输入为已核实的未扣余额。
-/
namespace CnLaw.Semantics.PublicBenefitDonation

open CnLaw.Semantics

structure Ledger where
  age3 : Nat
  age2 : Nat
  age1 : Nat
  deriving Repr, DecidableEq

structure Rows where
  used3 : Nat
  used2 : Nat
  used1 : Nat
  usedCurrent : Nat
  expired : Nat
  next : Ledger
  increaseFen : Nat
  decreaseFen : Nat
  deriving Repr, DecidableEq

def allocate (b : Ledger) (current cap : Nat) : Rows :=
  let u3 := min b.age3 cap
  let c2 := cap - u3
  let u2 := min b.age2 c2
  let c1 := c2 - u2
  let u1 := min b.age1 c1
  let u0 := min current (c1 - u1)
  ⟨u3, u2, u1, u0, b.age3 - u3,
    ⟨b.age2 - u2, b.age1 - u1, current - u0⟩, current - u0, u3 + u2 + u1⟩

theorem total_deducted (b : Ledger) (current cap : Nat) :
    let r := allocate b current cap
    r.used3 + r.used2 + r.used1 + r.usedCurrent =
      min cap (b.age3 + b.age2 + b.age1 + current) := by
  simp only [allocate]
  omega

theorem older_first (b : Ledger) (current cap : Nat) :
    let r := allocate b current cap
    (0 < r.used2 → r.used3 = b.age3) ∧
    (0 < r.used1 → r.used3 = b.age3 ∧ r.used2 = b.age2) ∧
    (0 < r.usedCurrent → r.used3 = b.age3 ∧ r.used2 = b.age2 ∧ r.used1 = b.age1) := by
  simp only [allocate]
  omega

theorem ledger_rolls_without_expired (b : Ledger) (current cap : Nat) :
    let r := allocate b current cap
    r.expired = b.age3 - r.used3 ∧ r.next.age3 = b.age2 - r.used2 ∧
    r.next.age2 = b.age1 - r.used1 ∧ r.next.age1 = current - r.usedCurrent := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem conservation (b : Ledger) (current cap : Nat) :
    let r := allocate b current cap
    r.used3 + r.used2 + r.used1 + r.usedCurrent + r.expired +
      r.next.age3 + r.next.age2 + r.next.age1 = b.age3 + b.age2 + b.age1 + current := by
  simp only [allocate]
  omega

theorem adjustments_not_netted (b : Ledger) (current cap : Nat) :
    let r := allocate b current cap
    r.increaseFen = current - r.usedCurrent ∧ r.decreaseFen = r.used3 + r.used2 + r.used1 ∧
    (r.increaseFen : Int) - (r.decreaseFen : Int) =
      (current : Int) - ((r.used3 + r.used2 + r.used1 + r.usedCurrent : Nat) : Int) := by
  simp only [allocate]
  refine ⟨ trivial, trivial, ?_⟩
  omega

/-- 12% = 3/25；以1/25分表示扣除上限。 -/
def capNumerator (profit : Int) : Nat := 3 * profit.toNat

def totalDemand (b : Ledger) (current : Nat) : Nat :=
  b.age3 + b.age2 + b.age1 + current

/-- 只有上限实际约束扣除且产生不足分的金额时，才需要舍入口径。 -/
def Supported (b : Ledger) (current : Nat) (p : Int) : Prop :=
  capNumerator p % 25 = 0 ∨ 25 * totalDemand b current ≤ capNumerator p

instance (b : Ledger) (current : Nat) (p : Int) : Decidable (Supported b current p) := by
  unfold Supported
  infer_instance

def model (b : Ledger) (current : Nat) (profit18Fen : Int) : Option Rows :=
  if Supported b current profit18Fen then
    some (allocate b current (capNumerator profit18Fen / 25))
  else none

theorem rejects_fractional_cap (b : Ledger) (current : Nat) (p : Int) :
    model b current p = none ↔
      capNumerator p % 25 ≠ 0 ∧ capNumerator p < 25 * totalDemand b current := by
  simp only [model, Supported]
  split <;> simp_all <;> omega

theorem nonbinding_exact (b : Ledger) (current : Nat) (p : Int)
    (h : 25 * totalDemand b current ≤ capNumerator p) :
    ∃ r, model b current p = some r ∧ r.used3 + r.used2 + r.used1 + r.usedCurrent =
      totalDemand b current := by
  have hc : totalDemand b current ≤ capNumerator p / 25 := by omega
  refine ⟨allocate b current (capNumerator p / 25), ?_, ?_⟩
  · simp [model, Supported, h]
  · rw [total_deducted]
    exact Nat.min_eq_right hc

theorem nonpositive_profit (b : Ledger) (current : Nat) (p : Int) (h : p ≤ 0) :
    model b current p = some ⟨0, 0, 0, 0, b.age3, ⟨b.age2, b.age1, current⟩, current, 0⟩ := by
  have hp : p.toNat = 0 := by omega
  simp [model, Supported, capNumerator, hp, allocate]

/-- 其他捐赠行已核实为零；other 不重复包含捐赠、工资福利、招待费或折旧。
返回成功的主表和捐赠结转台账。本年利润使用主表原始第18行，不用调整后税基。 -/
def throughFinalTax (d : Ledger) (current : Nat) (x : WageAndWelfareAdjustment.Inputs)
    (assets : List ProductionMachineDepreciation.Asset) (e : BusinessEntertainmentAdjustment.Inputs)
    (other : BusinessEntertainmentAdjustment.OtherRows) (m : DomesticAnnualTaxBase.Inputs)
    (b : FiveYearLossCarryforward.Ledger) (p : SmallLowProfitCIT.AnnualInputs)
    (s : DomesticAnnualSettlement.Inputs) (a : DomesticAnnualFinalTax.Adjustments) :
    Option (Rows × DomesticAnnualFinalTax.Worksheet) := do
  let r ← model d current m.profit18Fen
  let w ← WageAndWelfareAdjustment.throughFinalTax x assets e
    ⟨other.increaseFen + r.increaseFen, other.decreaseFen + r.decreaseFen⟩ m b p s a
  return (r, w)

theorem fractional_examples :
    (model ⟨0,0,0⟩ 1 9).map Rows.usedCurrent = some 1 ∧
    model ⟨0,0,0⟩ 2 9 = none ∧
    (model ⟨0,0,0⟩ 0 1).map Rows.usedCurrent = some 0 := by decide

theorem expiration_example :
    allocate ⟨80_000, 40_000, 0⟩ 10_000 60_000 =
      ⟨60_000, 0, 0, 0, 20_000, ⟨40_000, 0, 10_000⟩, 10_000, 60_000⟩ := by decide

theorem worked_example :
    let d : Ledger := ⟨800_000, 600_000, 0⟩
    let x : WageAndWelfareAdjustment.Inputs := ⟨5_000_000, 4_500_000, 300_000, 800_000, 700_000⟩
    let a : ProductionMachineDepreciation.Asset := ⟨1_200_000, 0, 12 * 2025 + 11, none, 150_000⟩
    let c : ProductionMachineDepreciation.Asset := {a with bookedAnnualFen := 80_000}
    let m : DomesticAnnualTaxBase.Inputs :=
      ⟨10_000_000, 0, 0, 0, 500_000, 0, 500_000, 0, 1_000_000⟩
    let b : FiveYearLossCarryforward.Ledger := ⟨1_200_000, 800_000, 0, 0, 0⟩
    let p : SmallLowProfitCIT.AnnualInputs := ⟨2026, true, 0, 30, 1, 20_000_000, 1⟩
    (throughFinalTax d 1_500_000 x [a,c] ⟨1_000_000, 100_000_000, 0⟩
       ⟨1_500_000, 1_000_000⟩ m b p ⟨true, 0, 0, 300_000⟩ ⟨0, 0, 0⟩).map
      (fun (r,w) => (r.increaseFen, r.decreaseFen, r.next, w.balance45)) =
        some (1_500_000, 1_200_000, ⟨200_000, 0, 1_500_000⟩, 1_618_000) := by decide

end CnLaw.Semantics.PublicBenefitDonation
