import CnLaw.Semantics.Economic.Taxation.BusinessEntertainmentAdjustment

/-!
# A105080：生产机器设备的普通十年直线折旧

只纳入已核实可折旧、无加速的一般生产机器设备，税务年限取十年；不声称
其他合法年限也须是十年。期间用连续月份编码，账载本年折旧由外部核实。
-/
namespace CnLaw.Semantics.ProductionMachineDepreciation

open CnLaw.Semantics

structure Asset where
  taxBasisFen : Nat
  fixedResidualFen : Nat
  usedMonth : Nat
  stoppedMonth : Option Nat
  bookedAnnualFen : Nat
  deriving Repr, DecidableEq

def firstMonth (a : Asset) : Nat := a.usedMonth + 1

def endMonth (a : Asset) : Nat :=
  match a.stoppedMonth with
  | none => firstMonth a + 120
  | some s => min (firstMonth a + 120) (s + 1)

def monthsInYear (a : Asset) (year : Nat) : Nat :=
  min (endMonth a) (12 * year + 12) - max (firstMonth a) (12 * year)

theorem month_bounds (a : Asset) (year : Nat) :
    monthsInYear a year ≤ 12 ∧ monthsInYear a year ≤ endMonth a - firstMonth a := by
  unfold monthsInYear
  omega

theorem outside_window (a : Asset) (year : Nat)
    (h : 12 * year + 12 ≤ firstMonth a ∨ endMonth a ≤ 12 * year) :
    monthsInYear a year = 0 := by
  unfold monthsInYear
  omega

theorem start_stop_and_cap (a : Asset) :
    firstMonth a = a.usedMonth + 1 ∧
    endMonth a ≤ firstMonth a + 120 ∧
    ∀ s, a.stoppedMonth = some s → endMonth a ≤ s + 1 := by
  cases h : a.stoppedMonth <;> simp [firstMonth, endMonth, h, Nat.min_le_left, Nat.min_le_right]

def DatesOK (a : Asset) : Prop :=
  match a.stoppedMonth with
  | none => True
  | some s => a.usedMonth ≤ s

instance (a : Asset) : Decidable (DatesOK a) := by
  unfold DatesOK
  split <;> infer_instance

def annualNumerator (a : Asset) (y : Nat) : Nat :=
  (a.taxBasisFen - a.fixedResidualFen) * monthsInYear a y

def Supported (a : Asset) (y : Nat) : Prop :=
  a.fixedResidualFen ≤ a.taxBasisFen ∧ DatesOK a ∧ annualNumerator a y % 120 = 0

instance (a : Asset) (y : Nat) : Decidable (Supported a y) := by
  unfold Supported
  infer_instance

structure Totals where
  bookedFen : Nat
  taxFen : Nat
  deriving Repr, DecidableEq

def annual (a : Asset) (y : Nat) : Option Totals :=
  if Supported a y then some ⟨a.bookedAnnualFen, annualNumerator a y / 120⟩ else none

theorem rejects_iff (a : Asset) (y : Nat) : annual a y = none ↔ ¬ Supported a y := by
  unfold annual
  split <;> simp_all

theorem annual_exact (a : Asset) (y : Nat) (t : Totals) (h : annual a y = some t) :
    t.bookedFen = a.bookedAnnualFen ∧ 120 * t.taxFen = annualNumerator a y := by
  by_cases hs : Supported a y
  · have he := Option.some.inj (by simpa [annual, hs] using h)
    subst t
    have hm := hs.2.2
    change a.bookedAnnualFen = a.bookedAnnualFen ∧
      120 * (annualNumerator a y / 120) = annualNumerator a y
    omega
  · simp [annual, hs] at h

def total (y : Nat) : List Asset → Option Totals
  | [] => some ⟨0, 0⟩
  | a :: as => do
    let t ← annual a y
    let ts ← total y as
    return ⟨t.bookedFen + ts.bookedFen, t.taxFen + ts.taxFen⟩

/-- 先汇总 A105080 再按差额方向分列 A105000，不逐资产分拆。 -/
def transfer (t : Totals) : BusinessEntertainmentAdjustment.OtherRows :=
  ⟨t.bookedFen - t.taxFen, t.taxFen - t.bookedFen⟩

theorem totals_split (t : Totals) :
    ((transfer t).increaseFen : Int) - ((transfer t).decreaseFen : Int) =
      (t.bookedFen : Int) - (t.taxFen : Int) := by
  simp only [transfer]
  omega

theorem directions (t : Totals) :
    (0 < (transfer t).increaseFen ↔ t.taxFen < t.bookedFen) ∧
    (0 < (transfer t).decreaseFen ↔ t.bookedFen < t.taxFen) ∧
    ((transfer t).increaseFen = 0 ∨ (transfer t).decreaseFen = 0) := by
  simp only [transfer]
  omega

/-- other 已核实且不含折旧；如再接招待费，也须不含招待费。 -/
def withOther (t : Totals) (other : BusinessEntertainmentAdjustment.OtherRows) :
    BusinessEntertainmentAdjustment.OtherRows :=
  ⟨other.increaseFen + (transfer t).increaseFen, other.decreaseFen + (transfer t).decreaseFen⟩

/-- 非本模块覆盖的折旧项必须已核实为零，或先计入 totals 后再调用 withOther。
此入口按列表计算折旧，且并入第15行招待费后接主表。 -/
def throughFinalTax (assets : List Asset) (e : BusinessEntertainmentAdjustment.Inputs)
    (other : BusinessEntertainmentAdjustment.OtherRows) (m : DomesticAnnualTaxBase.Inputs)
    (b : FiveYearLossCarryforward.Ledger) (p : SmallLowProfitCIT.AnnualInputs)
    (s : DomesticAnnualSettlement.Inputs) (a : DomesticAnnualFinalTax.Adjustments) :
    Option DomesticAnnualFinalTax.Worksheet := do
  let t ← total p.year assets
  BusinessEntertainmentAdjustment.throughFinalTax e (withOther t other) m b p s a

theorem month_examples :
    let dec : Asset := ⟨1_200_000, 0, 12 * 2025 + 11, none, 120_000⟩
    let janStop : Asset := { dec with stoppedMonth := some (12 * 2026) }
    monthsInYear dec 2025 = 0 ∧ monthsInYear dec 2026 = 12 ∧
    monthsInYear janStop 2026 = 1 ∧ monthsInYear dec 2036 = 0 := by decide

theorem residual_and_rejection_examples :
    let a : Asset := ⟨1_320_000, 120_000, 12 * 2025 + 11, none, 150_000⟩
    annual a 2026 = some ⟨150_000, 120_000⟩ ∧
    annual {a with fixedResidualFen := 1_320_001} 2026 = none ∧
    annual {a with stoppedMonth := some (12 * 2025 + 10)} 2026 = none ∧
    annual {a with taxBasisFen := 1_320_001} 2026 = none := by decide

theorem offset_and_final_example :
    let a : Asset := ⟨1_200_000, 0, 12 * 2025 + 11, none, 150_000⟩
    let b : Asset := {a with bookedAnnualFen := 80_000}
    let m : DomesticAnnualTaxBase.Inputs :=
      ⟨10_000_000, 0, 0, 0, 500_000, 0, 500_000, 0, 1_000_000⟩
    let ledger : FiveYearLossCarryforward.Ledger := ⟨1_200_000, 800_000, 0, 0, 0⟩
    let p : SmallLowProfitCIT.AnnualInputs := ⟨2026, true, 0, 30, 1, 20_000_000, 1⟩
    (total 2026 [a]).map transfer = some ⟨30_000, 0⟩ ∧
    (total 2026 [b]).map transfer = some ⟨0, 40_000⟩ ∧
    (total 2026 [a,b]).map transfer = some ⟨0, 10_000⟩ ∧
    (throughFinalTax [a,b] ⟨1_000_000, 100_000_000, 0⟩
       ⟨1_500_000, 1_000_000⟩ m ledger p ⟨true, 0, 0, 300_000⟩ ⟨0, 0, 0⟩).map
      (fun r => (r.calculation.row28Fen, r.balance45)) = some (6_990_000, 990_000) := by decide

end CnLaw.Semantics.ProductionMachineDepreciation
