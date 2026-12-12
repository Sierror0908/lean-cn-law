import Init.Omega

/-!
# 小型微利企业年度企业所得税：资格与税额边界

企业所得税法第4、28条及财政部、税务总局公告2023年第12号第三、五项。
输入为已核定的汇算数据；从业人数、资产总额传入法定口径的精确全年季度平均值。
只比较本优惠与25%一般税率，不涵盖其他优惠、亏损抵扣、预缴、抵免或申报取整。
-/
namespace CnLaw.Semantics.SmallLowProfitCIT

structure AnnualInputs where
  year : Nat
  unrestrictedIndustry : Bool
  taxableIncomeFen : Nat
  workerAvgNum : Nat
  workerAvgDen : Nat
  assetAvgFenNum : Nat
  assetAvgDen : Nat
  deriving Repr

def incomeLimitFen : Nat := 300_000_000

def supported (x : AnnualInputs) : Prop :=
  2023 ≤ x.year ∧ x.year ≤ 2027 ∧ 0 < x.workerAvgDen ∧ 0 < x.assetAvgDen
instance (x : AnnualInputs) : Decidable (supported x) := by
  unfold supported
  infer_instance

def qualifies (x : AnnualInputs) : Prop :=
  x.unrestrictedIndustry = true ∧ x.taxableIncomeFen ≤ incomeLimitFen ∧
    x.workerAvgNum ≤ 300 * x.workerAvgDen ∧ x.assetAvgFenNum ≤ 5_000_000_000 * x.assetAvgDen
instance (x : AnnualInputs) : Decidable (qualifies x) := by
  unfold qualifies
  infer_instance

/-- 单位为1/20分。优惠税额为税基的5%，一般税额为税基的25%，保留精确值。
适用年度外或平均值的分母为零时不自动套用其他政策。 -/
def taxTwentiethFen (x : AnnualInputs) : Option Nat :=
  if supported x then
    if qualifies x then some x.taxableIncomeFen else some (5 * x.taxableIncomeFen)
  else none

theorem unavailable_iff (x : AnnualInputs) :
    taxTwentiethFen x = none ↔ ¬ supported x := by
  unfold taxTwentiethFen
  split <;> simp_all
  split <;> simp_all

theorem discounted (x : AnnualInputs) (h : supported x) (hq : qualifies x) :
    taxTwentiethFen x = some x.taxableIncomeFen := by
  simp [taxTwentiethFen, h, hq]

theorem standard (x : AnnualInputs) (h : supported x) (hq : ¬ qualifies x) :
    taxTwentiethFen x = some (5 * x.taxableIncomeFen) := by
  simp [taxTwentiethFen, h, hq]

private def exampleAtCap : AnnualInputs := ⟨2026, true, incomeLimitFen, 300, 1, 5_000_000_000, 1⟩

theorem one_yuan_boundary :
    taxTwentiethFen exampleAtCap = some 300_000_000 ∧
      taxTwentiethFen { exampleAtCap with taxableIncomeFen := incomeLimitFen + 100 } =
        some 1_500_000_500 := by decide

theorem exact_average_boundaries :
    taxTwentiethFen { exampleAtCap with workerAvgNum := 600, workerAvgDen := 2 } =
        some 300_000_000 ∧
      taxTwentiethFen { exampleAtCap with workerAvgNum := 601, workerAvgDen := 2 } =
        some 1_500_000_000 ∧
      taxTwentiethFen { exampleAtCap with assetAvgFenNum := 10_000_000_001, assetAvgDen := 2 } =
        some 1_500_000_000 := by decide

theorem year_endpoints :
    taxTwentiethFen { exampleAtCap with year := 2022 } = none ∧
      taxTwentiethFen { exampleAtCap with year := 2023 } = some 300_000_000 ∧
      taxTwentiethFen { exampleAtCap with year := 2027 } = some 300_000_000 ∧
      taxTwentiethFen { exampleAtCap with year := 2028 } = none := by decide

/-- 税基减模型税额，不等同于会计利润或现金流。 -/
def residualTwentiethFen (x : AnnualInputs) : Option Nat :=
  (taxTwentiethFen x).map (fun tax => 20 * x.taxableIncomeFen - tax)

theorem post_threshold_residual_lower_iff (x : AnnualInputs) (extraFen : Nat)
    (hvalid : supported x) (hqual : qualifies x)
    (hcap : x.taxableIncomeFen = incomeLimitFen) (hpos : 0 < extraFen) :
    (∃ low high, residualTwentiethFen x = some low ∧
      residualTwentiethFen { x with taxableIncomeFen := x.taxableIncomeFen + extraFen } =
        some high ∧ high < low) ↔ extraFen < 80_000_000 := by
  let y := { x with taxableIncomeFen := x.taxableIncomeFen + extraFen }
  have hy : supported y := hvalid
  have hyq : ¬ qualifies y := by
    intro h
    have hle := h.2.1
    change x.taxableIncomeFen + extraFen ≤ incomeLimitFen at hle
    omega
  change (∃ low high, residualTwentiethFen x = some low ∧
      residualTwentiethFen y = some high ∧ high < low) ↔ _
  unfold residualTwentiethFen
  rw [discounted x hvalid hqual, standard y hy hyq]
  simp [y, hcap, incomeLimitFen]
  omega

end CnLaw.Semantics.SmallLowProfitCIT
