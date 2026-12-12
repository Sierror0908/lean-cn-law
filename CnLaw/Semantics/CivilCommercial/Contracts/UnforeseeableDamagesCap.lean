import Init.Omega

/-!
# CnLaw.Semantics.UnforeseeableDamagesCap — 《民法典》第 584 条可预见性上限语义建模、额度参数化与守恒证明

本模块基于仓库已收录的 `corpus/civil_code_contracts.md`（第 584 条，第 513 行），对《中华人民共和国民法典》
（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）违约损失赔偿的可预见性上限规则进行 Lean 4 正面核验。
计量口径：金额统一以分（fen）为货币计量单位（1 元 = 100 分）；日期以“日序号”自然数表示；本模块不计算期间，
期间口径与 `CivilTimeLimits.lean` 一致；可得利益与可预见额度均以 `Option Nat` 承载，`none` 分支有显式定理，
不静默归零。

**语料位置说明**：第 584 条位于《民法典》合同编违约责任章，原文收录于 `corpus/civil_code_contracts.md`
（第 513 行）；专题菜单标注的语料为 `corpus/civil_code_contracts.md`，与实际位置一致，引文逐字一致。

## 编号发现列表

1. **可预见性上限结构**（第 584 条）：损失赔偿额以“因违约所造成的损失”为基数（包括合同履行后可以获得的
   利益），以“违约一方订立合同时预见到或者应当预见到的因违约可能造成的损失”为上限，二者取低。证明
   `art584_cap_iff`、`art584_award_amount_eq_min`。
2. **上限捆绑侧悬崖**（第 584 条）：可预见额度低于实际损失的，赔偿额恰为可预见额度。算例
   `art584_cap_cliff_concrete`（预见 80 万元 vs 实际损失 100 万元 → 赔 80 万元）。
3. **全额赔偿侧悬崖**（第 584 条）：可预见额度不低于实际损失的，赔偿额恰为实际损失，上限不削减赔偿。算例
   `art584_cap_cliff_concrete`（预见 120 万元 vs 损失 100 万元 → 赔 100 万元）。
4. **边界恒等**（第 584 条）：可预见额度恰等于实际损失的，赔偿额等于该额度（也等于实际损失）。证明
   `art584_boundary_identity`。
5. **上限恒不越实际损失（守恒/一致性）**：赔偿额恒不超过实际损失。证明 `art584_award_le_actual`。
6. **上限恒不越可预见额度**：赔偿额恒不超过可预见额度。证明 `art584_award_le_foreseeable`。
7. **额度参数化单调**：实际损失增加不减损赔偿额（`art584_award_monotone_in_actual`）；可预见额度增加不减损
   赔偿额（`art584_award_monotone_in_cap`）。
8. **可得利益计入赔偿基数**（第 584 条“包括合同履行后可以获得的利益”）：可得利益确定时计入基数，未确定
   （`none`）时基数仅由直接损失构成，不静默填补。证明 `art584_lost_profit_included`、
   `art584_lost_profit_none_base_direct`、`art584_lost_profit_raises_base`、`art584_base_includes_direct`。
9. **可预见性标准之析取**（第 584 条“预见到或者应当预见到”）：实际预见与应当预见任一成立即满足可预见性
   标准。证明 `art584_foreseeability_standard_iff`、`art584_foreseeability_standard_concrete`。
10. **`Option Nat` 上限未认定不推定**：可预见额度未认定（`none`）时赔偿额返回 `none`，不推定为 0 或实际损失。
    证明 `art584_cap_none_no_award`、`art584_total_award_none_iff_cap_none`、`art584_total_award_none_concrete`。
11. **综合赔偿额的一致性定理**：综合入口 `damagesAwardFen` 的赔偿额恒不超过损失基数与可预见额度，且
    `none` 当且仅当上限未认定。证明 `art584_total_award_some_iff`、`art584_total_award_le_base`、
    `art584_total_award_le_cap`、`art584_total_award_concrete`。

## 具体算例（两侧悬崖）
- **上限捆绑侧**：甲向乙订购设备，乙违约不交付，致甲实际损失 100,000,000 分（含可得利益），订约时乙预见或
  应当预见的损失为 80,000,000 分——赔偿额以可预见额度为限，为 80,000,000 分（80 万元），实际损失超出部分
  20,000,000 分不得请求。
- **全额赔偿侧**：同一违约致实际损失 100,000,000 分，订约时乙预见或应当预见的损失为 120,000,000 分——可预见
  额度高于实际损失，上限不削减赔偿，赔偿额为 100,000,000 分（100 万元）。
- **边界两侧**：可预见额度恰为 100,000,000 分时，赔偿额 100,000,000 分；额度 99,999,999 分时赔偿 99,999,999 分；
  额度 100,000,001 分时赔偿仍为 100,000,000 分——额度在边界两侧 1 分之差，赔偿额在 99,999,999 与 100,000,000
  之间跳变，而全额赔偿侧的赔偿额恒为实际损失。

建模边界：本模块不建模第 585 条违约金调整（`LiquidatedDamagesAdjustment.lean` 已建模违约金的增加与适当
减少，并把经认定的实际损失作为参数输入；其注释仅引用第 584 条为实际损失的基础，本模块不重复 585 的
违约金酌减规则）；不建模第 563–566 条合同解除与解除后果（`Contracts/Termination.lean` 核验解除事由、
解除权行使期限与解除后果，本模块仅处理违约损失赔偿额度的上限，与解除制度不同）；不建模第 591 条减损
义务、第 590 条不可抗力免责（同批其他专题）；不建模可预见性标准的个案裁量认定（预见到或者应当预见到
的事实查明）、可得利益的具体计算、违约与损失间因果关系的认定，以及惩罚性赔偿（本条为补偿性赔偿）。
-/

namespace CnLaw.Semantics.UnforeseeableDamagesCap

/-- 《民法典》第 584 条：
“当事人一方不履行合同义务或者履行合同义务不符合约定，造成对方损失的，损失赔偿额应当相当于因违约所造成的损失，包括合同履行后可以获得的利益；但是，不得超过违约一方订立合同时预见到或者应当预见到的因违约可能造成的损失。”
可预见性标准（预见到或者应当预见到的）：违约方实际预见或者应当预见，任一成立即满足。 -/
def foreseeabilityStandard (actuallyForeseen oughtForeseen : Bool) : Bool :=
  actuallyForeseen || oughtForeseen

/-- 第 584 条损失构成（因违约所造成的损失，包括合同履行后可以获得的利益）：
`directLossFen` 为直接损失；`lostProfitFen` 为合同履行后可以获得的利益（可得利益），
`none` 表示可得利益尚未确定或者不能证明。 -/
structure BreachLoss where
  directLossFen : Nat
  lostProfitFen : Option Nat
  deriving Repr, DecidableEq

/-- 第 584 条赔偿基数：因违约所造成的损失，包括合同履行后可以获得的利益。
可得利益确定（`some p`）时计入基数；未确定（`none`）时基数仅由直接损失构成，不静默填补。 -/
def lossBaseFen (l : BreachLoss) : Nat :=
  match l.lostProfitFen with
  | some p => l.directLossFen + p
  | none => l.directLossFen

/-- 第 584 条额度参数化核心：赔偿额取实际损失与可预见额度中较低者。 -/
def awardAmountFen (actualLossFen foreseeableLossFen : Nat) : Nat :=
  min actualLossFen foreseeableLossFen

/-- 第 584 条可预见性上限：以赔偿基数为实际损失、以可预见额度为上限，取二者中较低者。
`foreseeableLossFen = some f` 时赔偿额为 `min base f`；`none` 表示可预见额度尚未认定，
不作推定（返回 `none`，不静默归零）。 -/
def foreseeableCappedDamages (baseFen : Nat) (foreseeableLossFen : Option Nat) : Option Nat :=
  match foreseeableLossFen with
  | some f => some (awardAmountFen baseFen f)
  | none => none

/-- 综合赔偿额：先由损失构成计算赔偿基数，再适用可预见性上限。 -/
def damagesAwardFen (l : BreachLoss) (foreseeableLossFen : Option Nat) : Option Nat :=
  foreseeableCappedDamages (lossBaseFen l) foreseeableLossFen

/-- 规格定理（第 584 条可预见性标准之析取）：实际预见或者应当预见任一成立，即满足可预见性标准。 -/
theorem art584_foreseeability_standard_iff (actuallyForeseen oughtForeseen : Bool) :
    foreseeabilityStandard actuallyForeseen oughtForeseen = true ↔
      actuallyForeseen = true ∨ oughtForeseen = true := by
  cases actuallyForeseen <;> cases oughtForeseen <;> decide

/-- 反空洞锚定理（`decide` 枚举锚 #1）：第 584 条可预见性标准真值表——实际预见、应当预见、二者同时、
二者皆无。 -/
theorem art584_foreseeability_standard_concrete :
    foreseeabilityStandard true false = true ∧
    foreseeabilityStandard false true = true ∧
    foreseeabilityStandard true true = true ∧
    foreseeabilityStandard false false = false := by
  decide

/-- 规格定理（额度参数化核心）：赔偿额函数即实际损失与可预见额度的取低。 -/
theorem art584_award_amount_eq_min (actualLossFen foreseeableLossFen : Nat) :
    awardAmountFen actualLossFen foreseeableLossFen =
      min actualLossFen foreseeableLossFen := rfl

/-- 规格定理（上限接口）：可预见额度确定时，赔偿额等于取低结果。 -/
theorem art584_cap_iff (baseFen foreseeableFen resultFen : Nat) :
    foreseeableCappedDamages baseFen (some foreseeableFen) = some resultFen ↔
      resultFen = awardAmountFen baseFen foreseeableFen := by
  simp [foreseeableCappedDamages, eq_comm]

/-- 一致性/守恒定理（上限恒不越实际损失）：赔偿额恒不超过实际损失。 -/
theorem art584_award_le_actual (actualLossFen foreseeableLossFen : Nat) :
    awardAmountFen actualLossFen foreseeableLossFen ≤ actualLossFen :=
  Nat.min_le_left _ _

/-- 一致性/守恒定理（上限恒不越可预见额度）：赔偿额恒不超过可预见额度。 -/
theorem art584_award_le_foreseeable (actualLossFen foreseeableLossFen : Nat) :
    awardAmountFen actualLossFen foreseeableLossFen ≤ foreseeableLossFen :=
  Nat.min_le_right _ _

/-- 全称单调性定理（实际损失增加不减损赔偿额）：实际损失由 `b1` 增至 `b2` 时，同一可预见额度下的
赔偿额不减少。 -/
theorem art584_award_monotone_in_actual (b1 b2 f : Nat) (h : b1 ≤ b2) :
    awardAmountFen b1 f ≤ awardAmountFen b2 f := by
  unfold awardAmountFen
  by_cases hb : b1 ≤ f
  · rw [Nat.min_eq_left hb]
    exact Nat.le_min_of_le_of_le h hb
  · have hlt : f < b1 := Nat.lt_of_not_le hb
    rw [Nat.min_eq_right (Nat.le_of_lt hlt),
      Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_lt_of_le hlt h))]
    exact Nat.le_refl f

/-- 全称单调性定理（可预见额度增加不减损赔偿额）：可预见额度由 `f1` 增至 `f2` 时，同一实际损失下的
赔偿额不减少。 -/
theorem art584_award_monotone_in_cap (b f1 f2 : Nat) (h : f1 ≤ f2) :
    awardAmountFen b f1 ≤ awardAmountFen b f2 := by
  unfold awardAmountFen
  by_cases hb : b ≤ f1
  · rw [Nat.min_eq_left hb, Nat.min_eq_left (Nat.le_trans hb h)]
    exact Nat.le_refl b
  · have hlt : f1 < b := Nat.lt_of_not_le hb
    rw [Nat.min_eq_right (Nat.le_of_lt hlt)]
    exact Nat.le_min_of_le_of_le (Nat.le_of_lt hlt) h

/-- 规格定理（边界恒等）：可预见额度恰等于实际损失的，赔偿额等于该额度。 -/
theorem art584_boundary_identity (lossFen : Nat) :
    awardAmountFen lossFen lossFen = lossFen := Nat.min_self lossFen

/-- 反空洞锚定理（`decide` 数字锚 #2，两侧悬崖）：可预见额度 80,000,000 分（80 万元）低于实际损失
100,000,000 分（100 万元）时赔偿 80,000,000 分；额度 120,000,000 分（120 万元）高于实际损失时赔偿
100,000,000 分；额度恰为 100,000,000 分时赔偿 100,000,000 分；额度 99,999,999 分与 100,000,001 分在边界
两侧 1 分之差，赔偿额分别为 99,999,999 分与 100,000,000 分。 -/
theorem art584_cap_cliff_concrete :
    foreseeableCappedDamages 100000000 (some 80000000) = some 80000000 ∧
    foreseeableCappedDamages 100000000 (some 120000000) = some 100000000 ∧
    foreseeableCappedDamages 100000000 (some 100000000) = some 100000000 ∧
    foreseeableCappedDamages 100000000 (some 99999999) = some 99999999 ∧
    foreseeableCappedDamages 100000000 (some 100000001) = some 100000000 := by
  decide

/-- 接口与边界规格定理（`none` 分支不推定）：可预见额度未认定（`none`）时赔偿额返回 `none`，
不推定为 0，也不静默取实际损失。 -/
theorem art584_cap_none_no_award (baseFen : Nat) :
    foreseeableCappedDamages baseFen none = none := rfl

/-- 规格定理（可得利益计入赔偿基数）：可得利益确定时，赔偿基数为直接损失与可得利益之和。 -/
theorem art584_lost_profit_included (directFen profitFen : Nat) :
    lossBaseFen ⟨directFen, some profitFen⟩ = directFen + profitFen := rfl

/-- 接口与边界规格定理（可得利益未确定时基数仅由直接损失构成）：可得利益为 `none` 时，赔偿基数等于
直接损失，不静默填补。 -/
theorem art584_lost_profit_none_base_direct (directFen : Nat) :
    lossBaseFen ⟨directFen, none⟩ = directFen := rfl

/-- 一致性定理（可得利益只会抬高赔偿基数）：同一直接损失下，可得利益确定时的基数不低于未确定时的基数。 -/
theorem art584_lost_profit_raises_base (directFen profitFen : Nat) :
    lossBaseFen ⟨directFen, none⟩ ≤ lossBaseFen ⟨directFen, some profitFen⟩ := by
  simp [lossBaseFen]

/-- 一致性定理（直接损失恒在赔偿基数之内）：无论可得利益是否确定，直接损失均计入赔偿基数。 -/
theorem art584_base_includes_direct (directFen : Nat) (profitFen : Option Nat) :
    directFen ≤ lossBaseFen ⟨directFen, profitFen⟩ := by
  cases profitFen <;> simp [lossBaseFen] <;> omega

/-- 一致性定理（综合入口 `none` 当且仅当上限未认定）：综合赔偿额为 `none` 当且仅当可预见额度未认定，
与损失构成无关。 -/
theorem art584_total_award_none_iff_cap_none (l : BreachLoss) (capFen : Option Nat) :
    damagesAwardFen l capFen = none ↔ capFen = none := by
  cases capFen <;> simp [damagesAwardFen, foreseeableCappedDamages]

/-- 规格定理（综合入口上限接口）：可预见额度确定时，综合赔偿额等于损失基数与可预见额度的取低。 -/
theorem art584_total_award_some_iff (l : BreachLoss) (foreseeableFen resultFen : Nat) :
    damagesAwardFen l (some foreseeableFen) = some resultFen ↔
      resultFen = awardAmountFen (lossBaseFen l) foreseeableFen := by
  simp [damagesAwardFen, foreseeableCappedDamages, eq_comm]

/-- 一致性定理（综合赔偿额恒不越损失基数）：综合赔偿额在可预见额度确定时不超过损失基数。 -/
theorem art584_total_award_le_base (l : BreachLoss) (foreseeableFen resultFen : Nat)
    (h : damagesAwardFen l (some foreseeableFen) = some resultFen) :
    resultFen ≤ lossBaseFen l := by
  have h' : resultFen = awardAmountFen (lossBaseFen l) foreseeableFen := by
    simpa [damagesAwardFen, foreseeableCappedDamages, eq_comm] using h
  rw [h']
  exact Nat.min_le_left _ _

/-- 一致性定理（综合赔偿额恒不越可预见额度）：综合赔偿额在可预见额度确定时不超过该额度。 -/
theorem art584_total_award_le_cap (l : BreachLoss) (foreseeableFen resultFen : Nat)
    (h : damagesAwardFen l (some foreseeableFen) = some resultFen) :
    resultFen ≤ foreseeableFen := by
  have h' : resultFen = awardAmountFen (lossBaseFen l) foreseeableFen := by
    simpa [damagesAwardFen, foreseeableCappedDamages, eq_comm] using h
  rw [h']
  exact Nat.min_le_right _ _

/-- 反空洞锚定理（`decide` 数字锚 #3）：综合入口在损失基数 100,000,000 分下，可预见额度 80,000,000 分
（捆绑侧）与 120,000,000 分（全额侧）分别赔偿 80,000,000 分与 100,000,000 分；直接损失 100,000,000 分
而可得利益未确定时结论相同。 -/
theorem art584_total_award_concrete :
    damagesAwardFen ⟨60000000, some 40000000⟩ (some 80000000) = some 80000000 ∧
    damagesAwardFen ⟨60000000, some 40000000⟩ (some 120000000) = some 100000000 ∧
    damagesAwardFen ⟨100000000, none⟩ (some 80000000) = some 80000000 ∧
    damagesAwardFen ⟨100000000, none⟩ (some 120000000) = some 100000000 := by
  decide

/-- 接口与边界规格定理（综合入口 `none` 分支）：可预见额度未认定时，综合赔偿额返回 `none`。 -/
theorem art584_total_award_none_concrete :
    damagesAwardFen ⟨100000000, some 20000000⟩ none = none := rfl

/-- Main.lean 演示输出入口（由 Main 以单条语句调用，避免主文件 do 块随批次累积过深）：第 584 条可预见性
上限两侧悬崖、边界、`none` 分支、可得利益计入与可预见性标准真值表演示。 -/
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《民法典》第584条违约损失赔偿的可预见性上限（额度参数化）"
  IO.println s!"    - 上限捆绑侧(实际损失100万, 预见80万): {repr (foreseeableCappedDamages 100000000 (some 80000000))}"
  IO.println s!"    - 全额赔偿侧(实际损失100万, 预见120万): {repr (foreseeableCappedDamages 100000000 (some 120000000))}"
  IO.println s!"    - 边界两侧(预见额度99999999/100000000/100000001): {repr (foreseeableCappedDamages 100000000 (some 99999999))} / {repr (foreseeableCappedDamages 100000000 (some 100000000))} / {repr (foreseeableCappedDamages 100000000 (some 100000001))}"
  IO.println s!"    - 上限未认定(none): {repr (foreseeableCappedDamages 100000000 none)}"
  IO.println s!"    - 可得利益计入(直接损失600万+可得利益400万 vs 仅直接损失): {lossBaseFen ⟨60000000, some 40000000⟩} / {lossBaseFen ⟨60000000, none⟩}"
  IO.println s!"    - 综合赔偿额(捆绑侧/全额侧): {repr (damagesAwardFen ⟨60000000, some 40000000⟩ (some 80000000))} / {repr (damagesAwardFen ⟨60000000, some 40000000⟩ (some 120000000))}"
  IO.println s!"    - 可预见性标准(实际预见×应当预见): {foreseeabilityStandard true false} / {foreseeabilityStandard false true} / {foreseeabilityStandard false false}"

end CnLaw.Semantics.UnforeseeableDamagesCap
