import Init

/-!
# CnLaw.Semantics.GoodSamaritanImmunity — 《民法典》自愿紧急救助免责语义建模、全额免责守恒证明与重大过失无关性证明

本模块基于仓库已收录的 `corpus/civil_code_general.md`（第一百八十四条，语料第 731 行），对《中华人民共和国民法典》
（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）中自愿紧急救助免责规则进行 Lean 4 正面核验。计量口径：金额统一
以分（fen）为货币计量单位（1 元 = 100 分）；受助人损害金额以 `Option Nat` 承载，`none` 表示尚未确定，不静默归零；
本条不涉及期间计算，期间口径与 `CivilTimeLimits.lean` 互补、不重叠。

**语料位置声明（三处之一：模块头）**：第 184 条位于《民法典》**总则编**第八章民事责任（紧接第 183 条、第 185 条），
原文逐字引自 `corpus/civil_code_general.md` 第 731 行，而非侵权责任编的 `corpus/civil_code_tort.md`；菜单来源列记为
`corpus civil_code_general`，本模块按语料实际位置引用。本模块已与聚法现行版《中华人民共和国民法典（2020）》（law_uuid
`b21469a7f5cdcf82352d3b4eefc4804f`，现行有效）第 184 条交叉核对一致（2026-12-12）。

规范内容：第一百八十四条规定“因自愿实施紧急救助行为造成受助人损害的，救助人不承担民事责任。”据此，免责的适用
以四项事实要件齐备为前提：其一，救助人**自愿**实施救助，而非基于法定或者约定的义务；其二，情形**紧急**；其三，
实施了**救助行为**；其四，该救助行为**造成受助人损害**。四要件齐备的，救助人**不承担民事责任**——本模块以免责
比例 10000 基点（全部免责）与救助人责任金额 `some 0` 表达该法律效果。

## 编号发现列表

1. **免责适用的四要件齐备性**（第 184 条）：自愿、紧急、救助行为、造成受助人损害四项齐备，免责适用；任一缺失的，
   本条不适用。证明 `art184_immunity_iff`、`art184_rescue_characterization_iff`、`art184_any_element_missing_bars`
   与算例 `art184_immunity_cliffs_concrete`。
2. **重大过失非法定要件**（第 184 条；与一般侵权的根本差异）：条文原文并未将“无重大过失”设为免责要件，亦未设
   重大过失例外；本模块以布尔参数 `grossNegligence` 承载该争议事实，并证明免责适用与免责比例**不因**重大过失
   之有无而改变——重大过失情形下仍全部免责。证明 `art184_gross_negligence_irrelevant`、
   `art184_gross_negligence_no_exception` 与算例 `art184_gross_negligence_two_states_concrete`。
3. **全额免责的比例与责任金额**（第 184 条）：免责适用时免责比例为 10000 基点（全部免责）、剩余比例为 0，救助人
   责任金额为 `some 0`；不适用时免责比例为 0、剩余比例为 10000，责任金额返回 `none`（一般侵权另算，不静默归零）。
   证明 `art184_exemption_full_iff`、`art184_exemption_zero_iff`、`art184_liability_some_zero_iff`、
   `art184_no_immunity_liability_none`。
4. **免责比例守恒**（第 184 条）：免责比例与剩余比例之和恒为 10000。证明 `art184_rate_conserved`。
5. **免除金额与责任金额的守恒**（第 184 条）：受助人损害金额确定且免责适用时，免除金额与救助人责任金额之和恒等于
   损害金额。证明 `art184_amount_conserved`。
6. **免除金额的 `Option Nat` 承载**（第 184 条）：受助人损害金额未确定时为 `none`，不静默归零；已确定且免责适用时
   免除金额等于损害金额。证明 `art184_exempt_amount_some_iff`、`art184_exempt_none_iff`、
   `art184_damage_none_exempt_none`、`art184_damage_none_not_zero`。
7. **紧急救助致害 vs 非紧急的两态算例**（第 184 条）：紧急救助致害全部免责 1,000,000 分、责任 0 分；非紧急情形
   本条不适用，责任金额 `none`、免责比例 0。证明 `art184_emergency_two_states_concrete`、
   `art184_amount_cliff_concrete`。
8. **重大过失争议的两态算例**（第 184 条）：重大过失为真与为假时，免责均适用、免责比例均为 10000、责任金额均为
   `some 0`；非紧急且有重大过失时本条不适用。证明 `art184_gross_negligence_two_states_concrete`。
9. **未致害与损害未确定的边界**（第 184 条）：未造成受助人损害的，本条不进入适用（无损害即无责任问题）；损害金额
   未确定的，免除金额为 `none` 而责任金额仍为 `some 0`。证明 `art184_damage_none_concrete`。
10. **与一般侵权及侵权矩阵的边界**（第 184 条）：一般侵权责任（过错要件）与同批侵权矩阵（#36–#40）不建模；既有
    `TortLiabilityBoundaries.lean`（第 1176、1198、1217 条）将“故意或者重大过失”交回一般侵权规则，与本条恰成对照。
    本模块只判定第 184 条免责是否适用，不审查过错、不核算一般侵权责任。

## 具体算例（悬崖两侧）
- **紧急救助致害（免责成立）**：甲见乙突发心脏病倒地，自愿实施心肺复苏，致乙肋骨骨折，医疗费 1,000,000 分。四要件
  齐备——免责适用，免除 1,000,000 分，甲责任金额 0 分。
- **非紧急情形（本条不适用）**：甲在非紧急情形下为乙施治致乙损害 1,000,000 分。紧急要件缺失——本条不适用，免责
  比例 0，甲的责任金额返回 `none`，是否担责由一般侵权规则另行核定。
- **重大过失争议的两态**：同一紧急救助致害，纵甲有重大过失，条文原文无重大过失例外——免责仍适用、比例 10000、
  责任 0 分；无重大过失时结论相同。此与一般侵权“重大过失”加重责任的结构根本不同。

建模边界：本模块不建模一般侵权责任的过错要件、违法性、因果关系与损害事实认定（该等要件由审理者认定，一般侵权
规则与侵权责任编特别规定不在本模块范围）；不建模同批侵权矩阵（#36–#40 教育机构、医疗、环境、动物致害、高空抛物）
与既有 `TortLiabilityBoundaries.lean`（第 1176、1198、1217 条）的特别规则；不建模第 182 条紧急避险、第 183 条
保护他人民事权益致自己受损的补偿、第 186 条责任竞合择一（同批 `victim-choice-election` 专题）与第 185 条英烈保护；
不建模“自愿”的反面（法定或约定义务）之具体认定、紧急与否的事实认定、重大过失的事实认定，以及受助人损害金额的
核定——本模块仅以布尔与 `Option Nat` 参数承载既定结论。日期以日序号表示；本条不涉及期间，期间口径与
`CivilTimeLimits.lean` 一致。
-/

namespace CnLaw.Semantics.GoodSamaritanImmunity

/-- 第 184 条自愿紧急救助免责的既成事实（构成要件）：
- `voluntary`：救助人自愿实施救助，而非基于法定或者约定的义务；
- `emergency`：情形紧急；
- `rescueAct`：实施了救助行为；
- `damageToRescuee`：该救助行为造成受助人损害；
- `grossNegligence`：救助人有无重大过失（争议事实，条文未设为例外，仅作对照参数）；
- `damageFen`：受助人损害金额（分，`none` 表示尚未确定）。 -/
structure RescueFacts where
  voluntary : Bool
  emergency : Bool
  rescueAct : Bool
  damageToRescuee : Bool
  grossNegligence : Bool
  damageFen : Option Nat
  deriving Repr, DecidableEq

/-- 第 184 条“自愿实施紧急救助行为”的定性：自愿、紧急、实施救助行为三项同时具备。 -/
def voluntaryEmergencyRescue (e : RescueFacts) : Bool :=
  e.voluntary && e.emergency && e.rescueAct

/-- 《民法典》第一百八十四条：
“因自愿实施紧急救助行为造成受助人损害的，救助人不承担民事责任。”
自愿、紧急、救助行为、造成受助人损害四要件齐备的，免责适用；任一要件缺失的，本条不适用。 -/
def immunityApplies (e : RescueFacts) : Bool :=
  voluntaryEmergencyRescue e && e.damageToRescuee

/-- 第 184 条免责比例（基点，10000 = 全部免责）：免责适用的为 10000，不适用的为 0。 -/
def exemptionBps (e : RescueFacts) : Nat :=
  if immunityApplies e then 10000 else 0

/-- 第 184 条剩余责任比例（基点）：与免责比例之和恒为 10000。 -/
def residualBps (e : RescueFacts) : Nat := 10000 - exemptionBps e

/-- 第 184 条救助人责任金额（分）：免责适用的为 `some 0`（不承担民事责任）；本条不适用的返回 `none`，
不静默归零，是否担责由一般侵权规则另行核定。 -/
def rescuerLiabilityFen (e : RescueFacts) : Option Nat :=
  if immunityApplies e then some 0 else none

/-- 第 184 条免除金额（分）：受助人损害金额未确定时为 `none`，不静默归零；已确定且免责适用的，
免除金额等于损害金额；本条不适用的返回 `none`。 -/
def exemptAmountFen (e : RescueFacts) : Option Nat :=
  match e.damageFen with
  | none => none
  | some d => if immunityApplies e then some d else none

/-- 接口与边界规格定理：自愿、紧急、救助行为三项同时具备，当且仅当“自愿实施紧急救助行为”的定性成立。 -/
theorem art184_rescue_characterization_iff (e : RescueFacts) :
    voluntaryEmergencyRescue e = true ↔
      e.voluntary = true ∧ e.emergency = true ∧ e.rescueAct = true := by
  simp [voluntaryEmergencyRescue, Bool.and_eq_true, and_assoc]

/-- 接口与边界规格定理：免责适用，当且仅当自愿、紧急、救助行为、造成受助人损害四要件全部满足。 -/
theorem art184_immunity_iff (e : RescueFacts) :
    immunityApplies e = true ↔
      e.voluntary = true ∧ e.emergency = true ∧ e.rescueAct = true ∧
        e.damageToRescuee = true := by
  simp [immunityApplies, voluntaryEmergencyRescue, Bool.and_eq_true, and_assoc]

/-- 接口与边界规格定理：四要件中任一不满足的，免责不适用。 -/
theorem art184_any_element_missing_bars (e : RescueFacts)
    (h : e.voluntary = false ∨ e.emergency = false ∨ e.rescueAct = false ∨
      e.damageToRescuee = false) :
    immunityApplies e = false := by
  rcases h with h | h | h | h
  · simp [immunityApplies, voluntaryEmergencyRescue, h]
  · simp [immunityApplies, voluntaryEmergencyRescue, h]
  · simp [immunityApplies, voluntaryEmergencyRescue, h]
  · simp [immunityApplies, voluntaryEmergencyRescue, h]

/-- 一致性定理（重大过失非法定要件）：免责适用不因重大过失之有无而改变——将 `grossNegligence` 任取真或假，
免责适用状态恒定。此与一般侵权以过错（含重大过失）为责任基础的结构根本不同。 -/
theorem art184_gross_negligence_irrelevant (e : RescueFacts) (g : Bool) :
    immunityApplies { e with grossNegligence := g } = immunityApplies e := by
  rfl

/-- 一致性定理（重大过失无例外）：免责适用的，纵将重大过失置为真，免责仍适用——条文原文未设重大过失例外。 -/
theorem art184_gross_negligence_no_exception (e : RescueFacts)
    (h : immunityApplies e = true) :
    immunityApplies { e with grossNegligence := true } = true := by
  rw [art184_gross_negligence_irrelevant e true, h]

/-- 接口与边界规格定理：免责比例为 10000（全部免责）当且仅当免责适用。 -/
theorem art184_exemption_full_iff (e : RescueFacts) :
    exemptionBps e = 10000 ↔ immunityApplies e = true := by
  by_cases h : immunityApplies e = true <;> simp [exemptionBps, h]

/-- 接口与边界规格定理：免责比例为 0 当且仅当免责不适用。 -/
theorem art184_exemption_zero_iff (e : RescueFacts) :
    exemptionBps e = 0 ↔ immunityApplies e = false := by
  by_cases h : immunityApplies e = true <;> simp [exemptionBps, h]

/-- 接口与边界规格定理：免责比例恒不超过 10000。 -/
theorem art184_exemption_le_full (e : RescueFacts) : exemptionBps e ≤ 10000 := by
  by_cases h : immunityApplies e = true <;> simp [exemptionBps, h]

/-- 守恒定理（免责比例守恒）：免责比例与剩余责任比例之和恒为 10000。 -/
theorem art184_rate_conserved (e : RescueFacts) :
    exemptionBps e + residualBps e = 10000 := by
  have hb : exemptionBps e ≤ 10000 := art184_exemption_le_full e
  simp only [residualBps]
  omega

/-- 接口与边界规格定理：救助人责任金额为 `some 0` 当且仅当免责适用。 -/
theorem art184_liability_some_zero_iff (e : RescueFacts) :
    rescuerLiabilityFen e = some 0 ↔ immunityApplies e = true := by
  by_cases h : immunityApplies e = true <;> simp [rescuerLiabilityFen, h]

/-- 一致性定理（免责即无责任）：免责适用的，救助人责任金额恒为 `some 0`，即不承担民事责任。 -/
theorem art184_liability_zero_iff (e : RescueFacts) (h : immunityApplies e = true) :
    rescuerLiabilityFen e = some 0 := by
  simp [rescuerLiabilityFen, h]

/-- 接口与边界规格定理：免责不适用的，救助人责任金额返回 `none`，不静默归零为 0——本条不解决一般侵权责任。 -/
theorem art184_no_immunity_liability_none (e : RescueFacts) (h : immunityApplies e = false) :
    rescuerLiabilityFen e = none := by
  simp [rescuerLiabilityFen, h]

/-- 接口与边界规格定理：受助人损害金额确定为 `d` 时，免除金额为 `some d` 当且仅当免责适用。 -/
theorem art184_exempt_amount_some_iff (e : RescueFacts) (d : Nat) (h : e.damageFen = some d) :
    exemptAmountFen e = some d ↔ immunityApplies e = true := by
  by_cases hi : immunityApplies e = true <;> simp [exemptAmountFen, h, hi]

/-- 接口与边界规格定理：免除金额为 `none` 当且仅当损害金额未确定或免责不适用；二者必居其一。 -/
theorem art184_exempt_none_iff (e : RescueFacts) :
    exemptAmountFen e = none ↔ e.damageFen = none ∨ immunityApplies e = false := by
  cases hd : e.damageFen <;> by_cases hi : immunityApplies e = true <;>
    simp [exemptAmountFen, hd, hi]

/-- 接口与边界规格定理（`none` 不静默归零）：受助人损害金额未确定的，免除金额恒为 `none`，不静默计零。 -/
theorem art184_damage_none_exempt_none (e : RescueFacts) (h : e.damageFen = none) :
    exemptAmountFen e = none := by
  simp [exemptAmountFen, h]

/-- 接口与边界规格定理（`none` 非“零”）：受助人损害金额未确定的，免除金额恒非 `some 0`。 -/
theorem art184_damage_none_not_zero (e : RescueFacts) (h : e.damageFen = none) :
    exemptAmountFen e ≠ some 0 := by
  simp [exemptAmountFen, h]

/-- 守恒定理（免除金额与责任金额守恒）：受助人损害金额确定且免责适用时，免除金额与救助人责任金额之和恒等于
损害金额——全部免除时责任金额恒为 0。 -/
theorem art184_amount_conserved (e : RescueFacts) (d : Nat)
    (h : immunityApplies e = true) (hd : e.damageFen = some d) :
    ∃ x y, exemptAmountFen e = some x ∧ rescuerLiabilityFen e = some y ∧ x + y = d := by
  refine ⟨d, 0, ?_, ?_, ?_⟩
  · simp [exemptAmountFen, hd, h]
  · simp [rescuerLiabilityFen, h]
  · omega

/-- 接口与边界规格定理：剩余责任比例为 0 当且仅当免责适用（全部免责）。 -/
theorem art184_residual_zero_iff_full (e : RescueFacts) :
    residualBps e = 0 ↔ immunityApplies e = true := by
  by_cases h : immunityApplies e = true <;> simp [residualBps, exemptionBps, h]

/-- 接口与边界规格定理：剩余责任比例为 10000 当且仅当免责不适用（本条不免除任何责任）。 -/
theorem art184_residual_full_iff_no_immunity (e : RescueFacts) :
    residualBps e = 10000 ↔ immunityApplies e = false := by
  by_cases h : immunityApplies e = true <;> simp [residualBps, exemptionBps, h]

/-- 反空洞锚定理（`decide` 布尔锚 #1）：四要件齐备性的五组悬崖——四要件齐备时免责适用；自愿、紧急、救助行为、
造成受助人损害中任一缺失的，免责均不适用。 -/
theorem art184_immunity_cliffs_concrete :
    immunityApplies ⟨true, true, true, true, false, some 1000000⟩ = true ∧
    immunityApplies ⟨false, true, true, true, false, some 1000000⟩ = false ∧
    immunityApplies ⟨true, false, true, true, false, some 1000000⟩ = false ∧
    immunityApplies ⟨true, true, false, true, false, some 1000000⟩ = false ∧
    immunityApplies ⟨true, true, true, false, false, some 1000000⟩ = false := by
  decide

/-- 反空洞锚定理（`decide` 布尔锚 #2）：紧急救助致害与非紧急的两态——同一自愿、救助行为、致害事实下，紧急情形
存在则免责适用、免责比例 10000、责任金额 `some 0`；紧急情形缺失则免责不适用、免责比例 0、责任金额 `none`。 -/
theorem art184_emergency_two_states_concrete :
    immunityApplies ⟨true, true, true, true, false, some 1000000⟩ = true ∧
    exemptionBps ⟨true, true, true, true, false, some 1000000⟩ = 10000 ∧
    rescuerLiabilityFen ⟨true, true, true, true, false, some 1000000⟩ = some 0 ∧
    immunityApplies ⟨true, false, true, true, false, some 1000000⟩ = false ∧
    exemptionBps ⟨true, false, true, true, false, some 1000000⟩ = 0 ∧
    rescuerLiabilityFen ⟨true, false, true, true, false, some 1000000⟩ = none := by
  decide

/-- 反空洞锚定理（`decide` 布尔锚 #3）：重大过失争议的两态——同一紧急救助致害，无重大过失与有重大过失时免责
均适用、免责比例均为 10000、责任金额均为 `some 0`；非紧急且有重大过失时免责不适用、免责比例为 0、责任金额
为 `none`。 -/
theorem art184_gross_negligence_two_states_concrete :
    immunityApplies ⟨true, true, true, true, false, some 1000000⟩ = true ∧
    immunityApplies ⟨true, true, true, true, true, some 1000000⟩ = true ∧
    exemptionBps ⟨true, true, true, true, false, some 1000000⟩ = 10000 ∧
    exemptionBps ⟨true, true, true, true, true, some 1000000⟩ = 10000 ∧
    rescuerLiabilityFen ⟨true, true, true, true, false, some 1000000⟩ = some 0 ∧
    rescuerLiabilityFen ⟨true, true, true, true, true, some 1000000⟩ = some 0 ∧
    immunityApplies ⟨true, false, true, true, true, some 1000000⟩ = false ∧
    exemptionBps ⟨true, false, true, true, true, some 1000000⟩ = 0 ∧
    rescuerLiabilityFen ⟨true, false, true, true, true, some 1000000⟩ = none := by
  decide

/-- 反空洞锚定理（`decide` 数字锚 #4）：紧急救助致害与非紧急的金额两态——损害 1,000,000 分时，紧急救助致害
免除 1,000,000 分、责任 0 分、免责比例 10000、剩余比例 0；非紧急情形免除 `none`、责任 `none`、免责比例 0、
剩余比例 10000。 -/
theorem art184_amount_cliff_concrete :
    exemptAmountFen ⟨true, true, true, true, false, some 1000000⟩ = some 1000000 ∧
    rescuerLiabilityFen ⟨true, true, true, true, false, some 1000000⟩ = some 0 ∧
    exemptionBps ⟨true, true, true, true, false, some 1000000⟩ = 10000 ∧
    residualBps ⟨true, true, true, true, false, some 1000000⟩ = 0 ∧
    exemptAmountFen ⟨true, false, true, true, false, some 1000000⟩ = none ∧
    rescuerLiabilityFen ⟨true, false, true, true, false, some 1000000⟩ = none ∧
    exemptionBps ⟨true, false, true, true, false, some 1000000⟩ = 0 ∧
    residualBps ⟨true, false, true, true, false, some 1000000⟩ = 10000 := by
  decide

/-- 反空洞锚定理（`decide` 布尔锚 #5）：未致害与损害未确定的边界——未造成受助人损害时免责不适用；损害金额
未确定时免除金额为 `none`（不静默归零）而责任金额仍为 `some 0`；有重大过失且损害未确定时免除金额同为 `none`。 -/
theorem art184_damage_none_concrete :
    immunityApplies ⟨true, true, true, false, false, none⟩ = false ∧
    exemptionBps ⟨true, true, true, false, false, none⟩ = 0 ∧
    exemptAmountFen ⟨true, true, true, true, false, none⟩ = none ∧
    rescuerLiabilityFen ⟨true, true, true, true, false, none⟩ = some 0 ∧
    exemptionBps ⟨true, true, true, true, false, none⟩ = 10000 ∧
    exemptAmountFen ⟨true, true, true, true, true, none⟩ = none := by
  decide

/-- Main.lean 演示输出入口（由 Main 以单条语句调用，避免主文件 do 块随批次累积过深）：第 184 条免责四要件、
全额免责与重大过失无关性算例演示文案。 -/
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《民法典》第184条自愿紧急救助免责：四要件、全额免责与重大过失无关性"
  IO.println s!"    - 四要件悬崖(齐备 vs 自愿/紧急/救助/致害任一缺失): {repr (CnLaw.Semantics.GoodSamaritanImmunity.immunityApplies ⟨true, true, true, true, false, some 1000000⟩)} / {repr (CnLaw.Semantics.GoodSamaritanImmunity.immunityApplies ⟨false, true, true, true, false, some 1000000⟩)} / {repr (CnLaw.Semantics.GoodSamaritanImmunity.immunityApplies ⟨true, false, true, true, false, some 1000000⟩)} / {repr (CnLaw.Semantics.GoodSamaritanImmunity.immunityApplies ⟨true, true, false, true, false, some 1000000⟩)} / {repr (CnLaw.Semantics.GoodSamaritanImmunity.immunityApplies ⟨true, true, true, false, false, some 1000000⟩)}"
  IO.println s!"    - 紧急救助致害(全部免责): 免责比例={CnLaw.Semantics.GoodSamaritanImmunity.exemptionBps ⟨true, true, true, true, false, some 1000000⟩} 免除={repr (CnLaw.Semantics.GoodSamaritanImmunity.exemptAmountFen ⟨true, true, true, true, false, some 1000000⟩)} 责任={repr (CnLaw.Semantics.GoodSamaritanImmunity.rescuerLiabilityFen ⟨true, true, true, true, false, some 1000000⟩)}"
  IO.println s!"    - 非紧急(本条不适用): 免责比例={CnLaw.Semantics.GoodSamaritanImmunity.exemptionBps ⟨true, false, true, true, false, some 1000000⟩} 免除={repr (CnLaw.Semantics.GoodSamaritanImmunity.exemptAmountFen ⟨true, false, true, true, false, some 1000000⟩)} 责任={repr (CnLaw.Semantics.GoodSamaritanImmunity.rescuerLiabilityFen ⟨true, false, true, true, false, some 1000000⟩)}"
  IO.println s!"    - 重大过失争议两态(无/有重大过失): 免责比例={CnLaw.Semantics.GoodSamaritanImmunity.exemptionBps ⟨true, true, true, true, false, some 1000000⟩}/{CnLaw.Semantics.GoodSamaritanImmunity.exemptionBps ⟨true, true, true, true, true, some 1000000⟩} 责任={repr (CnLaw.Semantics.GoodSamaritanImmunity.rescuerLiabilityFen ⟨true, true, true, true, false, some 1000000⟩)}/{repr (CnLaw.Semantics.GoodSamaritanImmunity.rescuerLiabilityFen ⟨true, true, true, true, true, some 1000000⟩)}"
  IO.println s!"    - 损害未确定(不静默归零): 免除={repr (CnLaw.Semantics.GoodSamaritanImmunity.exemptAmountFen ⟨true, true, true, true, false, none⟩)} 责任={repr (CnLaw.Semantics.GoodSamaritanImmunity.rescuerLiabilityFen ⟨true, true, true, true, false, none⟩)}"

end CnLaw.Semantics.GoodSamaritanImmunity
