import Init

/-!
# CnLaw.Semantics.CustodySupportModification — 《婚姻家庭编解释（一）》子女请求增加抚养费法定情形与增额守恒证明

本模块基于仓库已收录的官方固定语料：
- `corpus/civil_code_family_interp1.md`（《最高人民法院关于适用〈中华人民共和国民法典〉婚姻家庭编的解释（一）》，法释〔2020〕22号，2020 年 12 月 25 日发布，2021 年 1 月 1 日起施行）第 58 条（第 211、213、215、217 行）。

计量口径：统一以分（fen）为货币计量单位（1 元 = 100 分）；原定抚养费数额、当地实际生活水平所需数额、子女患病上学实际需要数额与请求增加后数额均以 `Option Nat` 承载，父或母负担能力以 `Option Bool` 承载（`none` 表示尚未查明，不静默归零或推定）。条款编号以阿拉伯数字简称指代语料汉字条号。

## 核验要点与规范发现

1. **负担能力前提与请求增额要件**（第 58 条首句）：“具有下列情形之一，子女要求有负担能力的父或者母增加抚养费的，人民法院应予支持：”。经证明，父或母缺乏负担能力时，即使存在法定生活水平不足或患病上学事由亦不予支持（`art58_lacks_ability_not_supported`）；子女请求数额未超过原定数额时不构成增加抚养费请求（`art58_non_increase_rejected`）；获支持的请求恒满足负担能力成立且请求额严格高于原定额（`art58_supported_implies_ability_and_increase`）。
2. **三类法定增额情形的择一充分性**（第 58 条第 1、2、3 项）：
   - 第 1 项：“原定抚养费数额不足以维持当地实际生活水平”；原定数额严格低于当地实际生活水平所需数额即单独触发支持（`art58_ground1_sufficient`、`art58_ground1_exact_equality_insufficient`）。
   - 第 2 项：“因子女患病、上学，实际需要已超过原定数额”；具备患病或上学事由且实际需要严格高于原定数额即单独触发支持，无该事由时不触发第 2 项（`art58_ground2_sufficient`、`art58_illness_flag_false_blocks_ground2`）。
   - 第 3 项：“有其他正当理由应当增加”；该项独立于前两项数额核查，即便当地生活水平数额尚未查明仍可支持（`art58_ground3_sufficient`）。
3. **增额与缺口守恒及未查明事实隔离**：凡构成有效增额请求，原定数额与新增差额之和恒等于请求数额且新增差额为正（`art58_increase_delta_conserved`）；原定数额低于当地实际生活水平时，原定数额与生活缺口之和恒等于当地实际生活水平（`art58_living_shortfall_conserved`）；负担能力、原定数额或请求数额任一项为 `none` 时均返回待核定（`art58_ability_none_undetermined`、`art58_original_none_undetermined`、`art58_requested_none_undetermined`）。
4. **具体算例（原定抚养费 2,000 元两侧各差 1 分）**：以原定月抚养费 2,000.00 元（200,000 分）、子女请求增至 2,500.00 元（250,000 分）为例：
   - 当地实际生活水平所需为 2,000.00 元（200,000 分）时未构成不足而不予支持，为 2,000.01 元（200,001 分）时即构成不足而应予支持；因子女患病上学实际需要为 2,000.00 元时不触发，为 2,000.01 元时即应予支持——各差 1 分即发生支持与否转换（`art58_ground1_and_ground2_concrete`）。
   - 父或母无负担能力时即便当地生活水平达 3,000.00 元仍不予支持；有其他正当理由时即便当地生活水平数额为 `none` 亦应予支持；请求数额仍为 2,000.00 元不构成增额，负担能力为 `none` 时返回待核定（`art58_ability_ground3_and_none_concrete`）。

## 建模边界

建模边界：本模块与既有 `ChildSupportRatio.lean`（第 49 条抚养费 20%–30% 及 50% 上限比例）保持正交；本模块不建模父或母负担能力的财产核实与收入查明过程、第 58 条第 3 项“其他正当理由”的具体个案认定，以及具体增加幅度的自由裁量——上述裁量事实由审理者认定。
-/

namespace CnLaw.Semantics.CustodySupportModification

/-! ## 一、核心数据结构（婚姻家庭编解释（一）第 58 条） -/

/-- 第 58 条子女请求增加抚养费核验结论。 -/
inductive SupportModVerdict where
  | insufficientData
  | parentLacksAbilityToPay
  | notAnIncrease
  | noStatutoryGround
  | supported
  deriving DecidableEq, Repr

/-- 子女请求增加抚养费案件要素（第 58 条）。 -/
structure SupportModCase where
  /-- 父或者母是否具有负担能力（none 表示尚未查明）。 -/
  parentHasAbilityToPay : Option Bool
  /-- 原定抚养费数额（单位：分；none 表示尚未查明）。 -/
  originalSupportFen : Option Nat
  /-- 子女请求变更后的抚养费数额（单位：分；none 表示尚未提供）。 -/
  requestedSupportFen : Option Nat
  /-- 当地实际生活水平所需数额（单位：分；none 表示尚未查明）。 -/
  localLivingCostFen : Option Nat
  /-- 是否存在子女患病、上学事由（第 58 条第 2 项前提）。 -/
  hasIllnessOrSchoolChange : Bool
  /-- 因子女患病、上学产生的实际需要数额（单位：分；none 表示尚未查明）。 -/
  actualNeedForIllnessOrSchoolFen : Option Nat
  /-- 是否存在第 58 条第 3 项所称其他正当理由应当增加。 -/
  hasOtherJustifiedReason : Bool
  deriving DecidableEq, Repr

/-! ## 二、法定情形判定与差额计算函数（第 58 条） -/

/-- 抚养费请求新增差额（单位：分）。 -/
def increaseDeltaFen (origFen reqFen : Nat) : Nat :=
  reqFen - origFen

/-- 当地实际生活水平资金缺口（单位：分）。 -/
def livingShortfallFen (origFen localFen : Nat) : Nat :=
  localFen - origFen

/-- 第 58 条第 1 项：原定抚养费数额不足以维持当地实际生活水平。 -/
def ground1Met (origFen : Nat) (localFen : Option Nat) : Bool :=
  match localFen with
  | some localCost => decide (origFen < localCost)
  | none => false

/-- 第 58 条第 2 项：因子女患病、上学，实际需要已超过原定数额。 -/
def ground2Met (origFen : Nat) (hasChange : Bool) (actualNeed : Option Nat) : Bool :=
  if hasChange then
    match actualNeed with
    | some need => decide (origFen < need)
    | none => false
  else
    false

/-- 判断在三类情形均未命中时，是否存在尚未查明的相关对比基数。 -/
def missingRelevantBaseline (c : SupportModCase) : Bool :=
  c.localLivingCostFen.isNone ||
  (c.hasIllnessOrSchoolChange && c.actualNeedForIllnessOrSchoolFen.isNone)

/-- 第 58 条子女请求增加抚养费综合核验：
    负担能力、原定数额或请求数额任一项为 `none` 时返回待核定；
    父或母无负担能力返回不具备负担能力；请求额未高于原定额返回不构成增额；
    三类法定情形具备其一即应予支持；均未命中但存在未查明对比基数时返回待核定，否则不具备法定情形。 -/
def evalSupportModification (c : SupportModCase) : SupportModVerdict :=
  match c.parentHasAbilityToPay, c.originalSupportFen, c.requestedSupportFen with
  | none, _, _ => .insufficientData
  | _, none, _ => .insufficientData
  | _, _, none => .insufficientData
  | some false, some _, some _ => .parentLacksAbilityToPay
  | some true, some orig, some req =>
    if req ≤ orig then
      .notAnIncrease
    else if ground1Met orig c.localLivingCostFen ||
            ground2Met orig c.hasIllnessOrSchoolChange c.actualNeedForIllnessOrSchoolFen ||
            c.hasOtherJustifiedReason then
      .supported
    else if missingRelevantBaseline c then
      .insufficientData
    else
      .noStatutoryGround

/-! ## 三、规则定理与守恒证明（16 条公开定理） -/

/-- 父或母负担能力尚未查明（`none`）时返回待核定，不静默推定。 -/
theorem art58_ability_none_undetermined (c : SupportModCase)
    (h : c.parentHasAbilityToPay = none) :
    evalSupportModification c = .insufficientData := by
  simp [evalSupportModification, h]

/-- 原定抚养费数额尚未查明（`none`）时返回待核定，不静默归零。 -/
theorem art58_original_none_undetermined (c : SupportModCase)
    (h : c.originalSupportFen = none) :
    evalSupportModification c = .insufficientData := by
  cases ha : c.parentHasAbilityToPay <;> simp [evalSupportModification, ha, h]

/-- 请求变更后数额尚未提供（`none`）时返回待核定。 -/
theorem art58_requested_none_undetermined (c : SupportModCase)
    (h : c.requestedSupportFen = none) :
    evalSupportModification c = .insufficientData := by
  cases ha : c.parentHasAbilityToPay <;> cases ho : c.originalSupportFen <;>
    simp [evalSupportModification, ha, ho, h]

/-- 负担能力必要前提（第 58 条首句）：父或母无负担能力时，即便存在法定情形亦不予支持。 -/
theorem art58_lacks_ability_not_supported (c : SupportModCase) (orig req : Nat)
    (ha : c.parentHasAbilityToPay = some false)
    (ho : c.originalSupportFen = some orig)
    (hr : c.requestedSupportFen = some req) :
    evalSupportModification c = .parentLacksAbilityToPay := by
  simp [evalSupportModification, ha, ho, hr]

/-- 非增额请求排除：请求数额未超过原定数额时，不构成第 58 条增加抚养费请求。 -/
theorem art58_non_increase_rejected (c : SupportModCase) (orig req : Nat)
    (ha : c.parentHasAbilityToPay = some true)
    (ho : c.originalSupportFen = some orig)
    (hr : c.requestedSupportFen = some req)
    (hle : req ≤ orig) :
    evalSupportModification c = .notAnIncrease := by
  simp [evalSupportModification, ha, ho, hr, hle]

/-- 第 58 条第 1 项充分条件：原定抚养费数额低于当地实际生活水平且具备负担能力与增额请求时，人民法院应予支持。 -/
theorem art58_ground1_sufficient (c : SupportModCase) (orig req localCost : Nat)
    (ha : c.parentHasAbilityToPay = some true)
    (ho : c.originalSupportFen = some orig)
    (hr : c.requestedSupportFen = some req)
    (hinc : orig < req)
    (hloc : c.localLivingCostFen = some localCost)
    (hshort : orig < localCost) :
    evalSupportModification c = .supported := by
  have hnotle : ¬ (req ≤ orig) := by omega
  simp [evalSupportModification, ha, ho, hr, hnotle, ground1Met, hloc, hshort]

/-- 第 58 条第 2 项充分条件：因子女患病、上学实际需要已超过原定数额且具备负担能力与增额请求时，人民法院应予支持。 -/
theorem art58_ground2_sufficient (c : SupportModCase) (orig req need : Nat)
    (ha : c.parentHasAbilityToPay = some true)
    (ho : c.originalSupportFen = some orig)
    (hr : c.requestedSupportFen = some req)
    (hinc : orig < req)
    (hchg : c.hasIllnessOrSchoolChange = true)
    (hneed : c.actualNeedForIllnessOrSchoolFen = some need)
    (hexceed : orig < need) :
    evalSupportModification c = .supported := by
  have hnotle : ¬ (req ≤ orig) := by omega
  simp [evalSupportModification, ha, ho, hr, hnotle, ground2Met, hchg, hneed, hexceed]

/-- 第 58 条第 3 项充分条件：存在其他正当理由应当增加且具备负担能力与增额请求时，独立于前两项数额即应予支持。 -/
theorem art58_ground3_sufficient (c : SupportModCase) (orig req : Nat)
    (ha : c.parentHasAbilityToPay = some true)
    (ho : c.originalSupportFen = some orig)
    (hr : c.requestedSupportFen = some req)
    (hinc : orig < req)
    (hother : c.hasOtherJustifiedReason = true) :
    evalSupportModification c = .supported := by
  have hnotle : ¬ (req ≤ orig) := by omega
  simp [evalSupportModification, ha, ho, hr, hnotle, hother]

/-- 三类法定情形均不满足时，在对比基数均已查明的前提下返回不具备法定情形。 -/
theorem art58_no_ground_not_supported (c : SupportModCase) (orig req localCost : Nat)
    (ha : c.parentHasAbilityToPay = some true)
    (ho : c.originalSupportFen = some orig)
    (hr : c.requestedSupportFen = some req)
    (hinc : orig < req)
    (hloc : c.localLivingCostFen = some localCost)
    (hloc_ok : localCost ≤ orig)
    (hg2_false : ground2Met orig c.hasIllnessOrSchoolChange c.actualNeedForIllnessOrSchoolFen = false)
    (hchg_known : c.hasIllnessOrSchoolChange = false ∨ c.actualNeedForIllnessOrSchoolFen.isSome = true)
    (hother : c.hasOtherJustifiedReason = false) :
    evalSupportModification c = .noStatutoryGround := by
  have hnotle : ¬ (req ≤ orig) := by omega
  have hg1 : ground1Met orig (some localCost) = false := by
    simp [ground1Met]
    omega
  have hmiss : missingRelevantBaseline c = false := by
    rcases hchg_known with hfalse | hsome
    · simp [missingRelevantBaseline, hloc, hfalse]
    · cases hneed : c.actualNeedForIllnessOrSchoolFen with
      | none => simp [hneed] at hsome
      | some _ => simp [missingRelevantBaseline, hloc, hneed]
  simp [evalSupportModification, ha, ho, hr, hnotle, hloc, hg1, hg2_false, hother, hmiss]

/-- 支持结论必要要件定理：凡获人民法院支持的请求，必已查明父或母具有负担能力且请求数额严格大于原定数额。 -/
theorem art58_supported_implies_ability_and_increase (c : SupportModCase)
    (h : evalSupportModification c = .supported) :
    c.parentHasAbilityToPay = some true ∧
    ∃ orig req, c.originalSupportFen = some orig ∧
      c.requestedSupportFen = some req ∧ orig < req := by
  cases ha : c.parentHasAbilityToPay with
  | none => simp [evalSupportModification, ha] at h
  | some b =>
    cases b with
    | false =>
      cases ho : c.originalSupportFen <;> cases hr : c.requestedSupportFen <;>
        simp [evalSupportModification, ha, ho, hr] at h
    | true =>
      cases ho : c.originalSupportFen with
      | none => simp [evalSupportModification, ha, ho] at h
      | some orig =>
        cases hr : c.requestedSupportFen with
        | none => simp [evalSupportModification, ha, ho, hr] at h
        | some req =>
          simp [evalSupportModification, ha, ho, hr] at h
          by_cases hle : req ≤ orig
          · simp [hle] at h
          · exact ⟨rfl, orig, req, rfl, rfl, by omega⟩

/-- 增额守恒定理（全称不变量）：凡请求数额高于原定数额，原定抚养费与新增差额之和恒等于请求数额且差额为正。 -/
theorem art58_increase_delta_conserved (orig req : Nat) (h : orig < req) :
    orig + increaseDeltaFen orig req = req ∧ increaseDeltaFen orig req > 0 := by
  simp only [increaseDeltaFen]
  omega

/-- 生活水平缺口守恒定理：原定数额不足以维持当地实际生活水平时，原定数额与资金缺口之和恒等于当地实际生活水平。 -/
theorem art58_living_shortfall_conserved (orig localCost : Nat) (h : orig < localCost) :
    orig + livingShortfallFen orig localCost = localCost ∧ livingShortfallFen orig localCost > 0 := by
  simp only [livingShortfallFen]
  omega

/-- 无患病或上学事由时不触发第 58 条第 2 项，即使填写了其他实际需要数额亦然。 -/
theorem art58_illness_flag_false_blocks_ground2 (orig : Nat) (need : Option Nat) :
    ground2Met orig false need = false := by
  simp [ground2Met]

/-- 第 58 条第 1 项严格不足边界：原定抚养费数额恰好等于当地实际生活水平时，不触发第 1 项。 -/
theorem art58_ground1_exact_equality_insufficient (x : Nat) :
    ground1Met x (some x) = false := by
  simp [ground1Met]

/-! ## 四、具体算例（decide 零公理核验） -/

/-- 具体算例一（原定月抚养费 2,000.00 元，第 1 项与第 2 项各差 1 分）：
    当地实际生活水平所需为 2,000.00 元（200,000 分）时不予支持，为 2,000.01 元（200,001 分）时应予支持；
    因子女患病上学实际需要为 2,000.00 元时不予支持，为 2,000.01 元时应予支持。 -/
theorem art58_ground1_and_ground2_concrete :
    let g1Eq : SupportModCase :=
      ⟨some true, some 200000, some 250000, some 200000, false, none, false⟩
    let g1AboveByOneFen : SupportModCase :=
      ⟨some true, some 200000, some 250000, some 200001, false, none, false⟩
    let g2Eq : SupportModCase :=
      ⟨some true, some 200000, some 250000, some 180000, true, some 200000, false⟩
    let g2AboveByOneFen : SupportModCase :=
      ⟨some true, some 200000, some 250000, some 180000, true, some 200001, false⟩
    evalSupportModification g1Eq = .noStatutoryGround ∧
    evalSupportModification g1AboveByOneFen = .supported ∧
    evalSupportModification g2Eq = .noStatutoryGround ∧
    evalSupportModification g2AboveByOneFen = .supported := by
  decide

/-- 具体算例二（负担能力前提、第 3 项独立性、非增额与 `none` 隔离）：
    父或母无负担能力时即便当地生活水平达 3,000 元仍不予支持；
    具备其他正当理由时即便当地生活水平为 `none` 亦应予支持；
    请求数额与原定相等不构成增额；负担能力为 `none` 时返回待核定。 -/
theorem art58_ability_ground3_and_none_concrete :
    let noAbility : SupportModCase :=
      ⟨some false, some 200000, some 250000, some 300000, true, some 350000, true⟩
    let ground3Only : SupportModCase :=
      ⟨some true, some 200000, some 250000, none, false, none, true⟩
    let noIncrease : SupportModCase :=
      ⟨some true, some 200000, some 200000, some 300000, false, none, false⟩
    let unknownAbility : SupportModCase :=
      ⟨none, some 200000, some 250000, some 300000, false, none, false⟩
    evalSupportModification noAbility = .parentLacksAbilityToPay ∧
    evalSupportModification ground3Only = .supported ∧
    evalSupportModification noIncrease = .notAnIncrease ∧
    evalSupportModification unknownAbility = .insufficientData := by
  decide

/-! ## 五、演示输出 -/

/-- 运行时演示输出。 -/
def demoOutput : IO Unit := do
  let g1Eq : SupportModCase :=
    ⟨some true, some 200000, some 250000, some 200000, false, none, false⟩
  let g1Over : SupportModCase :=
    ⟨some true, some 200000, some 250000, some 200001, false, none, false⟩
  let noAbil : SupportModCase :=
    ⟨some false, some 200000, some 250000, some 300000, false, none, false⟩
  IO.println "=== 婚姻家庭编解释（一）第 58 条：增加抚养费法定情形核验 ==="
  IO.println s!"原定 2,000.00 元 / 当地生活水平 2,000.00 元: {repr (evalSupportModification g1Eq)}"
  IO.println s!"原定 2,000.00 元 / 当地生活水平 2,000.01 元: {repr (evalSupportModification g1Over)}"
  IO.println s!"父或母无负担能力 / 当地生活水平 3,000.00 元: {repr (evalSupportModification noAbil)}"

end CnLaw.Semantics.CustodySupportModification
