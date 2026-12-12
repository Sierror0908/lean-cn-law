import Init

/-!
# 《民法典》机动车交通事故三层赔偿顺位与好意同乘减责核验（第 1213、1217 条）

本模块基于仓库已收录的 `corpus/civil_code_tort.md`（第 1213、1217 条），对属于机动车一方责任的交通事故三层赔偿顺位
（第一层：交强险责任限额内优先赔偿；第二层：不足部分由商业三者险按合同赔偿；第三层：仍不足或未投保商业险的由侵权人赔偿）
的金额守恒与限额约束，以及非营运机动车好意同乘（无偿搭乘）应当减轻赔偿责任及故意/重大过失除外规则进行 Lean 4 正面核验。

与既有 `CnLaw/Semantics/TrafficVictimReservation.lean` 的分工：既有模块建模《道路交通事故损害赔偿司法解释》第 19 条及
粤高法发〔2024〕3 号第 4 条下同一事故多名被侵权人在先诉与共同起诉之间的交强险份额分流；本模块仅建模《民法典》第 1213 条三层顺位
与第 1217 条好意同乘减责，两者条文完全不重叠、功能互补。

## 建模口径与未建模范围声明
- 现行交强险分项责任限额（如原银保监会 2020 年调整后的总限额 200,000 元等）未收录于仓库 `corpus/`，
  因此本模块将 `compulsoryLimit : Nat` 作为显式参数输入（具体算例中采用 `200_000` 元作为说明性参数输入），不将监管限额硬编码为法律常量。
- 金额统一以非负整数元（`Nat`）计量；商业险是否投保及保额上限以 `Option Nat` 承载（`none` 表示未投保商业险）。
- 交强险内部医疗费/死亡伤残/财产损失三分项限额拆算、商业险免赔条款效力审查、好意同乘的具体减责比例裁量以及未投保交强险时投保义务人连带责任均属外部范围，不在本模块建模。

## 定理分层声明（反空洞锚定理 vs 接口与边界规格定理）
- **反空洞锚定理（模型定义若出错则必然编译失败）**：
  1. `art1213_three_tier_boundaries_concrete`（`decide` 具体数字锚 #1：交强险限额 200,000、商业险 500,000 时，15 万/20 万/45 万/80 万损害及无商业险 `none` 五组边界精确分配）；
  2. `art1217_gratuitous_ride_all_branches_concrete`（`decide` 具体数字锚 #2：覆盖非营运 × 无偿搭乘 × 属于本方责任 × 故意或重大过失的全核心分支）；
  3. `art1213_allocation_conserved`（全称金额守恒锚：凡属于机动车一方责任，三层赔付之和恒等于总损害额）。
- **接口与边界规格定理**：
  `art1213_not_at_fault_returns_none`、`art1213_within_compulsory_limit_zero_commercial_and_tortfeasor`、
  `art1213_no_commercial_insurance_tortfeasor_pays_remainder`、`art1213_tier_caps_respected`、
  `art1217_operating_vehicle_no_reduction`、`art1217_intentional_or_gross_negligence_bars_reduction`、
  `art1217_reduction_iff`。
-/

namespace CnLaw.Semantics.TrafficCompensationOrder

/-- 《民法典》第 1213 条三层赔偿顺位分配结果。 -/
structure TierAllocation where
  compulsoryPaid : Nat
  commercialPaid : Nat
  tortfeasorPaid : Nat
  deriving Repr, DecidableEq

/-- 《民法典》第 1213 条：
“机动车发生交通事故造成损害，属于该机动车一方责任的，先由承保机动车强制保险的保险人在强制保险责任限额范围内予以赔偿；不足部分，由承保机动车商业保险的保险人按照保险合同的约定予以赔偿；仍然不足或者没有投保机动车商业保险的，由侵权人赔偿。”
`commercialLimit = none` 表示未投保机动车商业保险。 -/
def allocateThreeTierCompensation (motorVehicleAtFault : Bool) (totalDamage : Nat)
    (compulsoryLimit : Nat) (commercialLimit : Option Nat) : Option TierAllocation :=
  if !motorVehicleAtFault then none
  else
    let c1 := min totalDamage compulsoryLimit
    let rem1 := totalDamage - c1
    let c2 := match commercialLimit with
      | some cap => min rem1 cap
      | none => 0
    let c3 := rem1 - c2
    some { compulsoryPaid := c1, commercialPaid := c2, tortfeasorPaid := c3 }

/-- 《民法典》第 1217 条好意同乘输入参数。 -/
structure GratuitousRideInput where
  isNonOperatingVehicle : Bool
  isGratuitousPassenger : Bool
  motorVehicleAtFault : Bool
  operatorIntentionalOrGrossNegligence : Bool
  deriving Repr, DecidableEq

/-- 《民法典》第 1217 条：
“非营运机动车发生交通事故造成无偿搭乘人损害，属于该机动车一方责任的，应当减轻其赔偿责任，但是机动车使用人有故意或者重大过失的除外。” -/
def shouldReduceGratuitousRideLiability (inp : GratuitousRideInput) : Bool :=
  inp.isNonOperatingVehicle && inp.isGratuitousPassenger &&
    inp.motorVehicleAtFault && !inp.operatorIntentionalOrGrossNegligence

/-- 反空洞锚定理（`decide` 数字锚 #1）：第 1213 条三层赔偿顺位在交强险限额内外、商业险上限内外及无商业险（`none`）下的精确分配。 -/
theorem art1213_three_tier_boundaries_concrete :
    allocateThreeTierCompensation true 150000 200000 (some 500000) = some ⟨150000, 0, 0⟩ ∧
    allocateThreeTierCompensation true 200000 200000 (some 500000) = some ⟨200000, 0, 0⟩ ∧
    allocateThreeTierCompensation true 450000 200000 (some 500000) = some ⟨200000, 250000, 0⟩ ∧
    allocateThreeTierCompensation true 800000 200000 (some 500000) = some ⟨200000, 500000, 100000⟩ ∧
    allocateThreeTierCompensation true 450000 200000 none = some ⟨200000, 0, 250000⟩ ∧
    allocateThreeTierCompensation false 450000 200000 (some 500000) = none := by
  decide

/-- 反空洞锚定理（`decide` 数字锚 #2）：第 1217 条好意同乘四维布尔组合分支核验。 -/
theorem art1217_gratuitous_ride_all_branches_concrete :
    shouldReduceGratuitousRideLiability ⟨true, true, true, false⟩ = true ∧
    shouldReduceGratuitousRideLiability ⟨true, true, true, true⟩ = false ∧
    shouldReduceGratuitousRideLiability ⟨false, true, true, false⟩ = false ∧
    shouldReduceGratuitousRideLiability ⟨true, false, true, false⟩ = false ∧
    shouldReduceGratuitousRideLiability ⟨true, true, false, false⟩ = false := by
  decide

/-- 反空洞全称锚定理：第 1213 条属于机动车一方责任时，三层实赔总额恒等于总损害额（严格守恒）。 -/
theorem art1213_allocation_conserved (totalDamage compulsoryLimit : Nat)
    (commercialLimit : Option Nat) :
    ∃ a, allocateThreeTierCompensation true totalDamage compulsoryLimit commercialLimit = some a ∧
      a.compulsoryPaid + a.commercialPaid + a.tortfeasorPaid = totalDamage := by
  cases commercialLimit with
  | none =>
    refine ⟨⟨min totalDamage compulsoryLimit, 0, totalDamage - min totalDamage compulsoryLimit⟩, rfl, ?_⟩
    dsimp only; omega
  | some cap =>
    refine ⟨⟨min totalDamage compulsoryLimit,
             min (totalDamage - min totalDamage compulsoryLimit) cap,
             (totalDamage - min totalDamage compulsoryLimit) -
               min (totalDamage - min totalDamage compulsoryLimit) cap⟩, rfl, ?_⟩
    dsimp only; omega

/-- 规格定理：第 1213 条不属于机动车一方责任时返回 `none`。 -/
theorem art1213_not_at_fault_returns_none (dmg comp : Nat) (comm : Option Nat) :
    allocateThreeTierCompensation false dmg comp comm = none := by
  rfl

/-- 规格定理：损害不超过交强险限额时，商业险与侵权人赔付恒为 0。 -/
theorem art1213_within_compulsory_limit_zero_commercial_and_tortfeasor
    (dmg comp : Nat) (comm : Option Nat) (h : dmg ≤ comp) :
    allocateThreeTierCompensation true dmg comp comm = some ⟨dmg, 0, 0⟩ := by
  have hmin : min dmg comp = dmg := Nat.min_eq_left h
  cases comm <;> simp [allocateThreeTierCompensation, hmin]

/-- 规格定理：未投保商业保险（`none`）时，超出交强险限额部分全部由侵权人赔偿。 -/
theorem art1213_no_commercial_insurance_tortfeasor_pays_remainder (dmg comp : Nat) :
    allocateThreeTierCompensation true dmg comp none =
      some ⟨min dmg comp, 0, dmg - min dmg comp⟩ := by
  rfl

/-- 规格定理：交强险与商业险实赔额恒不超过各自责任限额。 -/
theorem art1213_tier_caps_respected (dmg comp cap : Nat) :
    ∃ a, allocateThreeTierCompensation true dmg comp (some cap) = some a ∧
      a.compulsoryPaid ≤ comp ∧ a.commercialPaid ≤ cap := by
  refine ⟨⟨min dmg comp, min (dmg - min dmg comp) cap,
           (dmg - min dmg comp) - min (dmg - min dmg comp) cap⟩, rfl,
          Nat.min_le_right _ _, Nat.min_le_right _ _⟩

/-- 规格定理：第 1217 条营运机动车不适用好意同乘减责。 -/
theorem art1217_operating_vehicle_no_reduction (grat fault intent : Bool) :
    shouldReduceGratuitousRideLiability ⟨false, grat, fault, intent⟩ = false := by
  rfl

/-- 规格定理：第 1217 条机动车使用人有故意或重大过失的，恒不减责。 -/
theorem art1217_intentional_or_gross_negligence_bars_reduction (nonOp grat fault : Bool) :
    shouldReduceGratuitousRideLiability ⟨nonOp, grat, fault, true⟩ = false := by
  cases nonOp <;> cases grat <;> cases fault <;> decide

/-- 规格定理：第 1217 条好意同乘减责充要条件。 -/
theorem art1217_reduction_iff (inp : GratuitousRideInput) :
    shouldReduceGratuitousRideLiability inp = true ↔
      inp.isNonOperatingVehicle = true ∧
      inp.isGratuitousPassenger = true ∧
      inp.motorVehicleAtFault = true ∧
      inp.operatorIntentionalOrGrossNegligence = false := by
  cases inp with
  | mk a b c d =>
    cases a <;> cases b <;> cases c <;> cases d <;> decide

end CnLaw.Semantics.TrafficCompensationOrder
