import Init

/-!
# CnLaw.Semantics.DamageMitigationSplit — 《民法典》减损义务损失切割语义建模与守恒证明（第 591 条）

本模块基于仓库已收录的 `corpus/civil_code_contracts.md` 所载《民法典》第 591 条（语料实际位置：`corpus/civil_code_contracts.md` 第 539 行），
对违约后守约方的减损义务、扩大部分不得请求赔偿的损失切割（第 591 条第 1 款）以及防止损失扩大所支出合理费用由违约方负担
（第 591 条第 2 款）进行 Lean 4 正面核验。

## 版本与计量口径
- 所依版本：《民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）。
- 金额统一以分（fen）为货币计量单位（1 元 = 100 分）；日期以日序号自然数表示；期间口径与 `CivilTimeLimits.lean`
  一致（第 201 条次日起算、闭区间）。第 591 条本身不含期间规则，本模块不另行引入期间计算。
- 第 200–204 条期间末日规则已被 `CivilTimeLimits.lean` 参数化为 `Calendar` 输入，与本模块无交叉，特此声明互补关系。

## 编号发现
1. **减损义务与损失切割**（第 591 条第 1 款）：一方违约后，对方应当采取适当措施防止损失的扩大；没有采取适当措施致使损失扩大的，
   不得就扩大的损失请求赔偿。证明：可赔损失 = 损失总额 − 不得请求的扩大部分（`compensableLossFen`）；两要件（未采取适当措施 +
   致使损失扩大）同时具备时不得请求额恰为扩大部分（`art591_disallowed_eq_expanded_iff`），缺任一要件时不得请求额为零
   （`art591_no_causation_no_disallowance`）；全称守恒：可赔损失与不得请求额之和恒等于损失总额（`art591_loss_conserved`）。
   具体算例：违约直接损失 1,000,000 元（100,000,000 分）、未减损致扩大 400,000 元（40,000,000 分），损失总额 1,400,000 元，
   可赔 1,000,000 元、不得请求 400,000 元。
2. **采取适当措施不发生切割**（第 591 条第 1 款）：已采取适当措施的，即使损失仍在扩大，扩大部分仍归因于违约而非不作为，
   可赔损失恒等于损失总额（`art591_mitigated_full_compensation`）。具体算例：违约直接损失 1,000,000 元、采取减损措施后仅扩大
   100,000 元，可赔 1,100,000 元（较未减损情形多 100,000 元）。
3. **切割额恰为扩大部分**（第 591 条第 1 款）：同等事实下，未采取适当措施且致使扩大与采取适当措施之间的可赔损失差额，
   恰等于扩大部分（`art591_cut_equals_expanded_when_omission`）；采取适当措施至少不减少可赔损失
   （`art591_mitigation_taken_increases_compensable`）；不得请求额随扩大部分增大而不减（`art591_disallowed_monotone`）。
4. **合理费用归属与不静默归零**（第 591 条第 2 款）：防止损失扩大支出的合理费用由违约方负担，费用额以 `Option Nat` 承载；
   支出若干即由违约方负担若干（`art591_cost_some_passthrough`），未支出（`none`）时负担额为零且不静默填补
   （`art591_cost_none_zero`）。
5. **违约方负担守恒**（第 591 条）：违约方总负担（可赔损失 + 合理费用）与守约方自担的不得请求额之和，恒等于损失总额
   与合理费用之和（`art591_total_burden_conserved`）；可赔损失恒不超过损失总额（`art591_compensable_le_total`）。

## 建模边界
本模块不建模：何者为适当措施的裁量认定、未采取适当措施与损失扩大之间因果关系的举证与认定、损失数额与扩大数额的事实核定、
第 584 条可预见性上限（由同批 `UnforeseeableDamagesCap` 建模，本模块的可赔损失系在该上限之内再作减损切割，两模块先后衔接、
条文不重叠）、第 563–566 条解除规则（解除权成立与解除后果，本模块仅以违约已发生为前提）、第 592 条双方违约与有过失的酌减、
减损费用的合理性认定与数额核定。上述裁量与事实认定由审理者认定。
-/

namespace CnLaw.Semantics.DamageMitigationSplit

/-- 第 591 条减损义务场景输入（金额单位：分）。
- `directLossFen`：违约直接造成的损失（未扩大部分）；
- `expandedLossFen`：因违约后损失扩大而增加的损失额；
- `mitigationTaken`：守约方是否已采取适当措施防止损失扩大；
- `lossExpandedByOmission`：扩大部分是否因未采取适当措施所致（因果事实）；
- `mitigationCostFen`：为防止损失扩大而支出的合理费用，`none` 表示未支出。
前提：一方违约已发生（第 591 条以违约后为适用时点），违约事实本身由外部认定。 -/
structure MitigationFacts where
  directLossFen : Nat
  expandedLossFen : Nat
  mitigationTaken : Bool
  lossExpandedByOmission : Bool
  mitigationCostFen : Option Nat
  deriving Repr, DecidableEq

/-- 减损义务的损失总额（第 591 条第 1 款）：损失总额 = 违约直接损失 + 扩大部分。 -/
def totalLossFen (f : MitigationFacts) : Nat :=
  f.directLossFen + f.expandedLossFen

/-- 不得请求赔偿的扩大部分（第 591 条第 1 款）：“当事人一方违约后，对方应当采取适当措施防止损失的扩大；
没有采取适当措施致使损失扩大的，不得就扩大的损失请求赔偿。”
两项要件（未采取适当措施 + 致使损失扩大）同时具备的，扩大部分全额不得请求；缺任一要件的，不得请求额为零。 -/
def disallowedLossFen (f : MitigationFacts) : Nat :=
  if f.mitigationTaken || !f.lossExpandedByOmission then 0 else f.expandedLossFen

/-- 可请求赔偿的损失（第 591 条第 1 款）：可赔损失 = 损失总额 − 不得请求的扩大部分。 -/
def compensableLossFen (f : MitigationFacts) : Nat :=
  totalLossFen f - disallowedLossFen f

/-- 违约方负担的合理费用（第 591 条第 2 款）：“当事人因防止损失扩大而支出的合理费用，由违约方负担。”
费用额以 `Option Nat` 承载；未支出费用（`none`）时负担额为零，不静默填补。 -/
def breacherMitigationCostFen (f : MitigationFacts) : Nat :=
  f.mitigationCostFen.getD 0

/-- 违约方总负担（第 591 条）：可赔损失 + 合理费用。 -/
def breacherTotalBurdenFen (f : MitigationFacts) : Nat :=
  compensableLossFen f + breacherMitigationCostFen f

/-- 反空洞锚定理（`decide` 数字锚 #1）：损失切割悬崖算例——违约直接损失 1,000,000 元（100,000,000 分）、
未采取减损措施且致使损失扩大 400,000 元（40,000,000 分）：损失总额 1,400,000 元，不得请求额 400,000 元，
可赔损失 1,000,000 元。 -/
theorem art591_loss_split_concrete :
    compensableLossFen ⟨100000000, 40000000, false, true, none⟩ = 100000000 ∧
    disallowedLossFen ⟨100000000, 40000000, false, true, none⟩ = 40000000 ∧
    totalLossFen ⟨100000000, 40000000, false, true, none⟩ = 140000000 := by
  decide

/-- 反空洞锚定理（`decide` 数字锚 #2）：采取减损措施后仅扩大 100,000 元（10,000,000 分）并支出合理费用 5,000 元
（500,000 分）——不得请求额为零，可赔损失 1,100,000 元（110,000,000 分），费用 500,000 分由违约方负担。 -/
theorem art591_mitigated_expansion_concrete :
    compensableLossFen ⟨100000000, 10000000, true, false, some 500000⟩ = 110000000 ∧
    disallowedLossFen ⟨100000000, 10000000, true, false, some 500000⟩ = 0 ∧
    breacherMitigationCostFen ⟨100000000, 10000000, true, false, some 500000⟩ = 500000 := by
  decide

/-- 反空洞锚定理（`decide` 数字锚 #3）：未采取减损措施但扩大部分与不作为无因果关系——不得请求额为零，
损失总额 1,400,000 元（140,000,000 分）全额可赔。 -/
theorem art591_omission_without_causation_concrete :
    compensableLossFen ⟨100000000, 40000000, false, false, none⟩ = 140000000 ∧
    disallowedLossFen ⟨100000000, 40000000, false, false, none⟩ = 0 := by
  decide

/-- 反空洞锚定理（`decide` 数字锚 #4）：未采取减损措施但损失并未扩大——不得请求额为零，可赔损失等于直接损失
1,000,000 元（100,000,000 分）。 -/
theorem art591_zero_expansion_concrete :
    compensableLossFen ⟨100000000, 0, false, true, none⟩ = 100000000 ∧
    disallowedLossFen ⟨100000000, 0, false, true, none⟩ = 0 := by
  decide

/-- 规格定理：不得请求额等于扩大部分的充要条件——两要件同时具备，或扩大部分为零。 -/
theorem art591_disallowed_eq_expanded_iff (f : MitigationFacts) :
    disallowedLossFen f = f.expandedLossFen ↔
      (f.mitigationTaken = false ∧ f.lossExpandedByOmission = true) ∨ f.expandedLossFen = 0 := by
  cases f with
  | mk direct expanded taken omission cost =>
    cases expanded with
    | zero => simp [disallowedLossFen]
    | succ n =>
      cases taken <;> cases omission <;> simp [disallowedLossFen]

/-- 规格定理：不得请求额大于零的充要条件——未采取适当措施、致使损失扩大且扩大部分为正三者同时成立。 -/
theorem art591_disallowed_pos_iff (f : MitigationFacts) :
    disallowedLossFen f > 0 ↔
      f.mitigationTaken = false ∧ f.lossExpandedByOmission = true ∧ f.expandedLossFen > 0 := by
  cases f with
  | mk direct expanded taken omission cost =>
    cases taken <;> cases omission <;> simp [disallowedLossFen]

/-- 全称守恒定理：可赔损失与不得请求额之和恒等于损失总额——损失切割只重分配请求权，不消灭损失。 -/
theorem art591_loss_conserved (f : MitigationFacts) :
    compensableLossFen f + disallowedLossFen f = totalLossFen f := by
  cases f with
  | mk direct expanded taken omission cost =>
    cases taken <;> cases omission <;>
      simp [compensableLossFen, totalLossFen, disallowedLossFen] <;> omega

/-- 全称单调定理：扩大部分增大时，不得请求额不减。 -/
theorem art591_disallowed_monotone (f : MitigationFacts) (e : Nat) (h : f.expandedLossFen ≤ e) :
    disallowedLossFen f ≤ disallowedLossFen { f with expandedLossFen := e } := by
  cases f with
  | mk direct expanded taken omission cost =>
    cases taken <;> cases omission <;> simp [disallowedLossFen] <;> omega

/-- 全称上界定理：可赔损失恒不超过损失总额。 -/
theorem art591_compensable_le_total (f : MitigationFacts) :
    compensableLossFen f ≤ totalLossFen f := by
  simp [compensableLossFen]

/-- 规格定理：可赔损失等于损失总额的充要条件为不得请求额为零。 -/
theorem art591_compensable_eq_total_iff_no_disallowance (f : MitigationFacts) :
    compensableLossFen f = totalLossFen f ↔ disallowedLossFen f = 0 := by
  cases f with
  | mk direct expanded taken omission cost =>
    cases taken <;> cases omission <;>
      simp [compensableLossFen, totalLossFen, disallowedLossFen] <;>
      constructor <;> intro h <;> omega

/-- 规格定理：已采取适当措施的，可赔损失恒等于损失总额（不发生切割）。 -/
theorem art591_mitigated_full_compensation (f : MitigationFacts) (h : f.mitigationTaken = true) :
    compensableLossFen f = totalLossFen f := by
  simp [compensableLossFen, totalLossFen, disallowedLossFen, h]

/-- 规格定理：扩大部分与不作为无因果关系的，不得请求额为零。 -/
theorem art591_no_causation_no_disallowance (f : MitigationFacts)
    (h : f.lossExpandedByOmission = false) :
    disallowedLossFen f = 0 := by
  simp [disallowedLossFen, h]

/-- 规格定理：未支出合理费用的，违约方费用负担额为零（`none` 不静默归零以外的任何填补）。 -/
theorem art591_cost_none_zero (f : MitigationFacts) (h : f.mitigationCostFen = none) :
    breacherMitigationCostFen f = 0 := by
  simp [breacherMitigationCostFen, h]

/-- 规格定理：支出合理费用若干的，违约方负担额恰为该数额（费用额原样穿透）。 -/
theorem art591_cost_some_passthrough (f : MitigationFacts) (c : Nat)
    (h : f.mitigationCostFen = some c) :
    breacherMitigationCostFen f = c := by
  simp [breacherMitigationCostFen, h]

/-- 全称守恒定理：违约方总负担与守约方自担的不得请求额之和，恒等于损失总额与合理费用之和。 -/
theorem art591_total_burden_conserved (f : MitigationFacts) :
    breacherTotalBurdenFen f + disallowedLossFen f =
      totalLossFen f + breacherMitigationCostFen f := by
  cases f with
  | mk direct expanded taken omission cost =>
    cases taken <;> cases omission <;>
      simp [breacherTotalBurdenFen, compensableLossFen, totalLossFen, disallowedLossFen] <;> omega

/-- 全称单调定理：同等事实下，采取适当措施时的可赔损失不小于未采取时的可赔损失。 -/
theorem art591_mitigation_taken_increases_compensable
    (direct expanded : Nat) (omission : Bool) (cost : Option Nat) :
    compensableLossFen ⟨direct, expanded, false, omission, cost⟩ ≤
      compensableLossFen ⟨direct, expanded, true, omission, cost⟩ := by
  cases omission <;> simp [compensableLossFen, disallowedLossFen, totalLossFen] <;> omega

/-- 反空洞锚定理（悬崖两侧差额）：未采取适当措施且致使扩大与采取适当措施之间的可赔损失差额，
恰等于扩大部分——减损义务的损失切割额被精确锁定。 -/
theorem art591_cut_equals_expanded_when_omission (direct expanded : Nat) (cost : Option Nat) :
    compensableLossFen ⟨direct, expanded, true, false, cost⟩ -
      compensableLossFen ⟨direct, expanded, false, true, cost⟩ = expanded := by
  simp [compensableLossFen, disallowedLossFen, totalLossFen] <;> omega

/-- Main.lean 演示输出入口（由 Main 以单条语句调用，避免主文件 do 块随批次累积过深）：第 591 条锚点算例演示文案。 -/
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《民法典》第591条减损义务的损失切割：采取/未采取减损措施 × 损失是否扩大"
  IO.println s!"    - 未减损且扩大40万(直接损失100万): 可赔={CnLaw.Semantics.DamageMitigationSplit.compensableLossFen ⟨100000000, 40000000, false, true, none⟩} 不得请求={CnLaw.Semantics.DamageMitigationSplit.disallowedLossFen ⟨100000000, 40000000, false, true, none⟩} 总额={CnLaw.Semantics.DamageMitigationSplit.totalLossFen ⟨100000000, 40000000, false, true, none⟩}"
  IO.println s!"    - 采取减损后仅扩10万(费用5000元): 可赔={CnLaw.Semantics.DamageMitigationSplit.compensableLossFen ⟨100000000, 10000000, true, false, some 500000⟩} 不得请求={CnLaw.Semantics.DamageMitigationSplit.disallowedLossFen ⟨100000000, 10000000, true, false, some 500000⟩} 费用负担={CnLaw.Semantics.DamageMitigationSplit.breacherMitigationCostFen ⟨100000000, 10000000, true, false, some 500000⟩}"
  IO.println s!"    - 未减损但扩大与不作为无因果: 可赔={CnLaw.Semantics.DamageMitigationSplit.compensableLossFen ⟨100000000, 40000000, false, false, none⟩} 不得请求={CnLaw.Semantics.DamageMitigationSplit.disallowedLossFen ⟨100000000, 40000000, false, false, none⟩}"
  IO.println s!"    - 未减损但无扩大: 可赔={CnLaw.Semantics.DamageMitigationSplit.compensableLossFen ⟨100000000, 0, false, true, none⟩} 不得请求={CnLaw.Semantics.DamageMitigationSplit.disallowedLossFen ⟨100000000, 0, false, true, none⟩}"
  IO.println s!"    - 未减损与减损的可赔差额恰为扩大部分: {CnLaw.Semantics.DamageMitigationSplit.compensableLossFen ⟨100000000, 10000000, true, false, none⟩ - CnLaw.Semantics.DamageMitigationSplit.compensableLossFen ⟨100000000, 10000000, false, true, none⟩}"

end CnLaw.Semantics.DamageMitigationSplit
