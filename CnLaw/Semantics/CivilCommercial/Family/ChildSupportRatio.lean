import Init

/-!
# CnLaw.Semantics.ChildSupportRatio — 《婚姻家庭编解释（一）》子女抚养费比例标准语义建模与收入守恒证明

本模块基于仓库已收录的官方固定语料：
- `corpus/civil_code_family_interp1.md`（《最高人民法院关于适用〈中华人民共和国民法典〉婚姻家庭编的解释（一）》，法释〔2020〕22号，2020 年 12 月 25 日发布，2021 年 1 月 1 日起施行）第 49 条（第 177、179、181、183 行）。

计量口径：统一以分（fen）为货币计量单位（1 元 = 100 分）；参考月总收入及拟定月抚养费总额均以 `Option Nat` 承载（`none` 表示尚未查明，不静默归零）。比例核验一律采用整数交叉相乘（`support * 100` 与 `income * 20`、`income * 30`、`income * 50` 比较），消除整数除法舍入偏差。条款编号以阿拉伯数字简称指代语料汉字条号。

## 核验要点与规范发现

1. **有固定收入的单子女与多子女比例标准**（第 49 条第 2 款）：“有固定收入的，抚养费一般可以按其月总收入的百分之二十至三十的比例给付。负担两个以上子女抚养费的，比例可以适当提高，但一般不得超过月总收入的百分之五十。”经证明，单子女一般比例区间 `20%–30%` 恒位于多子女 `50%` 上限之内（`art49_single_child_range_iff`、`art49_multi_child_cap_iff`、`art49_single_child_within_multi_cap`）。
2. **无固定收入的参照口径与特殊情况调整**（第 49 条第 3、4 款）：“无固定收入的，抚养费的数额可以依据当年总收入或者同行业平均收入，参照上述比例确定。”“有特殊情况的，可以适当提高或者降低上述比例。”经证明，无固定收入在折算月均收入基数后适用与有固定收入完全一致的比例标准（`art49_nonfixed_same_ratio_as_fixed`）；存在特殊情况时允许突破一般比例限制（`art49_special_circumstance_allows_adjustment`）。
3. **收入分配守恒与给付方自留底线**：凡符合一般 `50%` 上限的抚养费数额，抚养费支出与给付方自留月收入之和恒等于月总收入（`art49_income_split_conserved`），且给付方自留月收入恒不低于所付抚养费总额（`art49_payer_retains_at_least_half`）。
4. **具体算例（单子女 20%/30% 与多子女 50% 两侧各差 1 分）**：以月总收入 10,000 元（1,000,000 分）为例：
   - 抚养 1 名子女：1,999.99 元（199,999 分）未达到 20% 而超出一般比例，2,000.00 元（200,000 分）与 3,000.00 元（300,000 分）均符合一般比例，3,000.01 元（300,001 分）超过 30% 而超出一般比例——两端各差 1 分即发生合规性转换；有特殊情况时 3,500.00 元（350,000 分）允许适当提高（`art49_single_child_boundaries_concrete`）。
   - 负担 2 名子女：5,000.00 元（500,000 分，恰达 50%）符合一般上限，5,000.01 元（500,001 分）超过 50% 而超出一般比例；无固定收入按同行业平均月收入 10,000 元参照同样比例；收入基数或拟定数额为 `none` 时返回待核定，子女数为 0 时无抚养费给付义务（`art49_multi_child_nonfixed_and_none_concrete`）。

## 建模边界

建模边界：本模块不建模第 49 条第 1 款“子女的实际需要、父母双方的负担能力和当地的实际生活水平”的综合酌定权重、第 49 条第 4 款“有特殊情况”的具体事实认定、当年总收入或同行业平均收入的证据采集与折算方法，以及第 50–53 条的给付方式、财物折抵与给付期限（十八周岁/十六周岁独立生活）——上述裁量事实由审理者认定。
-/

namespace CnLaw.Semantics.ChildSupportRatio

/-! ## 一、核心数据结构（婚姻家庭编解释（一）第 49 条） -/

/-- 收入核算口径（第 49 条第 2、3 款）：有固定收入，或无固定收入依据当年总收入/同行业平均收入折算。 -/
inductive IncomeBasis where
  | fixedMonthly
  | nonFixedAnnualAvg
  | nonFixedIndustryAvg
  deriving DecidableEq, Repr

/-- 第 49 条比例核验结论。 -/
inductive SupportRatioVerdict where
  | noChildObligation
  | insufficientData
  | withinGeneralRatio
  | outsideGeneralRatio
  | specialAdjustmentPermitted
  deriving DecidableEq, Repr

/-- 子女抚养费比例核验案件要素（第 49 条）。 -/
structure ChildSupportCase where
  /-- 收入核算口径。 -/
  basis : IncomeBasis
  /-- 需负担抚养费的子女人数。 -/
  childCount : Nat
  /-- 参考月总收入（单位：分；none 表示尚未查明）。 -/
  monthlyBaseIncomeFen : Option Nat
  /-- 拟定月抚养费总额（单位：分；none 表示尚未提供）。 -/
  proposedSupportFen : Option Nat
  /-- 是否存在第 49 条第 4 款所称特殊情况。 -/
  hasSpecialCircumstance : Bool
  deriving DecidableEq, Repr

/-! ## 二、比例判定与收入留存函数（第 49 条） -/

/-- 单子女一般比例核验（第 49 条第 2 款前段）：月总收入的百分之二十至三十（闭区间，整数交叉相乘无舍入偏差）。 -/
def withinSingleChildRange (incomeFen supportFen : Nat) : Bool :=
  decide (incomeFen * 20 ≤ supportFen * 100 ∧ supportFen * 100 ≤ incomeFen * 30)

/-- 两个以上子女一般比例上限核验（第 49 条第 2 款后段）：一般不得超过月总收入的百分之五十。 -/
def withinMultiChildCap (incomeFen supportFen : Nat) : Bool :=
  decide (supportFen * 100 ≤ incomeFen * 50)

/-- 给付抚养费后，给付方自留月收入（单位：分）。 -/
def retainedIncomeFen (incomeFen supportFen : Nat) : Nat :=
  incomeFen - supportFen

/-- 第 49 条子女抚养费比例综合核验：
    子女数为 0 时无给付义务；收入基数或拟定数额为 `none` 时返回待核定；
    有特殊情况时允许适当提高或降低比例；否则单子女核验 20%–30%，两个以上子女核验不超过 50%。 -/
def evalChildSupport (c : ChildSupportCase) : SupportRatioVerdict :=
  if c.childCount == 0 then
    .noChildObligation
  else
    match c.monthlyBaseIncomeFen, c.proposedSupportFen with
    | none, _ => .insufficientData
    | _, none => .insufficientData
    | some income, some support =>
      if c.hasSpecialCircumstance then
        .specialAdjustmentPermitted
      else if c.childCount == 1 then
        if withinSingleChildRange income support then
          .withinGeneralRatio
        else
          .outsideGeneralRatio
      else
        if withinMultiChildCap income support then
          .withinGeneralRatio
        else
          .outsideGeneralRatio

/-! ## 三、规则定理与守恒证明（16 条公开定理） -/

/-- 单子女一般比例充要条件（第 49 条第 2 款前段）：20% ≤ 抚养费/月总收入 ≤ 30%。 -/
theorem art49_single_child_range_iff (income support : Nat) :
    withinSingleChildRange income support = true ↔
    income * 20 ≤ support * 100 ∧ support * 100 ≤ income * 30 := by
  simp [withinSingleChildRange]

/-- 两个以上子女一般比例上限充要条件（第 49 条第 2 款后段）：抚养费/月总收入 ≤ 50%。 -/
theorem art49_multi_child_cap_iff (income support : Nat) :
    withinMultiChildCap income support = true ↔ support * 100 ≤ income * 50 := by
  simp [withinMultiChildCap]

/-- 单子女一般比例区间（20%–30%）恒位于多子女一般上限（50%）之内。 -/
theorem art49_single_child_within_multi_cap (income support : Nat)
    (h : withinSingleChildRange income support = true) :
    withinMultiChildCap income support = true := by
  rw [art49_single_child_range_iff] at h
  rw [art49_multi_child_cap_iff]
  omega

/-- 月收入分配守恒定理（全称不变量）：在一般 50% 上限内，抚养费与给付方自留月收入之和恒等于月总收入。 -/
theorem art49_income_split_conserved (income support : Nat)
    (hcap : withinMultiChildCap income support = true) :
    support + retainedIncomeFen income support = income := by
  rw [art49_multi_child_cap_iff] at hcap
  unfold retainedIncomeFen
  omega

/-- 给付方自留收入不变量：在一般 50% 上限内，给付方自留月收入恒不低于所给付抚养费总额。 -/
theorem art49_payer_retains_at_least_half (income support : Nat)
    (hcap : withinMultiChildCap income support = true) :
    support ≤ retainedIncomeFen income support := by
  rw [art49_multi_child_cap_iff] at hcap
  unfold retainedIncomeFen
  omega

/-- 子女人数为 0 时，不发生第 49 条抚养费比例核验义务。 -/
theorem art49_zero_children_not_applicable (c : ChildSupportCase)
    (hzero : c.childCount = 0) :
    evalChildSupport c = .noChildObligation := by
  simp [evalChildSupport, hzero]

/-- 参考月总收入未查明（`none` 分支）：存在子女时返回待核定，不静默归零。 -/
theorem art49_income_none_undetermined (c : ChildSupportCase)
    (hpos : c.childCount > 0) (hnone : c.monthlyBaseIncomeFen = none) :
    evalChildSupport c = .insufficientData := by
  have hne : (c.childCount == 0) = false := by
    simp; omega
  simp [evalChildSupport, hne, hnone]

/-- 拟定抚养费数额未提供（`none` 分支）：存在子女时返回待核定，不静默归零。 -/
theorem art49_proposed_none_undetermined (c : ChildSupportCase)
    (hpos : c.childCount > 0) (hnone : c.proposedSupportFen = none) :
    evalChildSupport c = .insufficientData := by
  have hne : (c.childCount == 0) = false := by
    simp; omega
  cases hinc : c.monthlyBaseIncomeFen <;> simp [evalChildSupport, hne, hinc, hnone]

/-- 存在特殊情况（第 49 条第 4 款）：子女数大于 0 且两项数额查明时，允许适当提高或者降低比例。 -/
theorem art49_special_circumstance_allows_adjustment (c : ChildSupportCase) (inc sup : Nat)
    (hpos : c.childCount > 0)
    (hinc : c.monthlyBaseIncomeFen = some inc)
    (hsup : c.proposedSupportFen = some sup)
    (hsp : c.hasSpecialCircumstance = true) :
    evalChildSupport c = .specialAdjustmentPermitted := by
  have hne : (c.childCount == 0) = false := by
    simp; omega
  simp [evalChildSupport, hne, hinc, hsup, hsp]

/-- 无固定收入参照适用（第 49 条第 3 款）：折算月均收入基数后，核验结论与有固定收入口径完全一致。 -/
theorem art49_nonfixed_same_ratio_as_fixed
    (b1 b2 : IncomeBasis) (n : Nat) (inc sup : Option Nat) (sp : Bool) :
    evalChildSupport ⟨b1, n, inc, sup, sp⟩ = evalChildSupport ⟨b2, n, inc, sup, sp⟩ := by
  rfl

/-- 整元月收入（`100 * k` 分）下，单子女 20%（`20 * k`）与 30%（`30 * k`）端点精确符合，越界 1 分即超出。 -/
theorem art49_single_child_exact_endpoints (k : Nat) (hk : k > 0) :
    withinSingleChildRange (100 * k) (20 * k) = true ∧
    withinSingleChildRange (100 * k) (30 * k) = true ∧
    withinSingleChildRange (100 * k) (20 * k - 1) = false ∧
    withinSingleChildRange (100 * k) (30 * k + 1) = false := by
  simp [withinSingleChildRange]
  omega

/-- 整元月收入（`100 * k` 分）下，多子女 50%（`50 * k`）上限精确符合，超出 1 分即越界。 -/
theorem art49_multi_child_exact_cap (k : Nat) :
    withinMultiChildCap (100 * k) (50 * k) = true ∧
    withinMultiChildCap (100 * k) (50 * k + 1) = false := by
  simp [withinMultiChildCap]
  omega

/-- 无特殊情况且抚养 1 名子女时，超过月总收入 30% 必判定为超出一般比例。 -/
theorem art49_single_child_above_30_exceeds (c : ChildSupportCase) (inc sup : Nat)
    (h1 : c.childCount = 1)
    (hinc : c.monthlyBaseIncomeFen = some inc)
    (hsup : c.proposedSupportFen = some sup)
    (hsp : c.hasSpecialCircumstance = false)
    (hgt : sup * 100 > inc * 30) :
    evalChildSupport c = .outsideGeneralRatio := by
  have hfail : withinSingleChildRange inc sup = false := by
    simp [withinSingleChildRange]; omega
  simp [evalChildSupport, h1, hinc, hsup, hsp, hfail]

/-- 无特殊情况且负担两个以上子女时，超过月总收入 50% 必判定为超出一般比例。 -/
theorem art49_multi_child_above_50_exceeds (c : ChildSupportCase) (inc sup : Nat)
    (hge : c.childCount ≥ 2)
    (hinc : c.monthlyBaseIncomeFen = some inc)
    (hsup : c.proposedSupportFen = some sup)
    (hsp : c.hasSpecialCircumstance = false)
    (hgt : sup * 100 > inc * 50) :
    evalChildSupport c = .outsideGeneralRatio := by
  have hne0 : (c.childCount == 0) = false := by simp; omega
  have hne1 : (c.childCount == 1) = false := by simp; omega
  have hfail : withinMultiChildCap inc sup = false := by
    simp [withinMultiChildCap]; omega
  simp [evalChildSupport, hne0, hne1, hinc, hsup, hsp, hfail]

/-! ## 四、具体算例（20%/30%/50% 两侧各差 1 分与无固定收入） -/

/-- 具体算例一（月总收入 10,000 元，单子女 20%–30% 两侧各差 1 分及特殊情况）：
    199,999 分低于 20% 超出一般比例；200,000 分与 300,000 分符合一般比例；
    300,001 分高于 30% 超出一般比例；存在特殊情况时 350,000 分允许适当提高。 -/
theorem art49_single_child_boundaries_concrete :
    let below20 : ChildSupportCase := ⟨.fixedMonthly, 1, some 1000000, some 199999, false⟩
    let at20 : ChildSupportCase := ⟨.fixedMonthly, 1, some 1000000, some 200000, false⟩
    let at30 : ChildSupportCase := ⟨.fixedMonthly, 1, some 1000000, some 300000, false⟩
    let above30 : ChildSupportCase := ⟨.fixedMonthly, 1, some 1000000, some 300001, false⟩
    let special35 : ChildSupportCase := ⟨.fixedMonthly, 1, some 1000000, some 350000, true⟩
    evalChildSupport below20 = .outsideGeneralRatio ∧
    evalChildSupport at20 = .withinGeneralRatio ∧
    evalChildSupport at30 = .withinGeneralRatio ∧
    evalChildSupport above30 = .outsideGeneralRatio ∧
    evalChildSupport special35 = .specialAdjustmentPermitted := by
  decide

/-- 具体算例二（月总收入 10,000 元，两子女 50% 上限两侧各差 1 分、无固定收入及 `none` 分支）：
    500,000 分（50%）符合一般上限，500,001 分超出；无固定收入按同行业平均收入参照同等比例；
    收入基数或拟定数额为 `none` 时返回待核定，子女数为 0 时无给付义务。 -/
theorem art49_multi_child_nonfixed_and_none_concrete :
    let twoAt50 : ChildSupportCase := ⟨.fixedMonthly, 2, some 1000000, some 500000, false⟩
    let twoAbove50 : ChildSupportCase := ⟨.fixedMonthly, 2, some 1000000, some 500001, false⟩
    let nonFixed40 : ChildSupportCase := ⟨.nonFixedIndustryAvg, 2, some 1000000, some 400000, false⟩
    let nonFixedOver : ChildSupportCase := ⟨.nonFixedAnnualAvg, 2, some 1000000, some 500001, false⟩
    let missingInc : ChildSupportCase := ⟨.fixedMonthly, 1, none, some 250000, false⟩
    let zeroChild : ChildSupportCase := ⟨.fixedMonthly, 0, some 1000000, some 250000, false⟩
    evalChildSupport twoAt50 = .withinGeneralRatio ∧
    evalChildSupport twoAbove50 = .outsideGeneralRatio ∧
    evalChildSupport nonFixed40 = .withinGeneralRatio ∧
    evalChildSupport nonFixedOver = .outsideGeneralRatio ∧
    evalChildSupport missingInc = .insufficientData ∧
    evalChildSupport zeroChild = .noChildObligation := by
  decide

/-! ## 五、演示输出 -/

/-- 运行时演示输出。 -/
def demoOutput : IO Unit := do
  let sAt20 : ChildSupportCase := ⟨.fixedMonthly, 1, some 1000000, some 200000, false⟩
  let sOver30 : ChildSupportCase := ⟨.fixedMonthly, 1, some 1000000, some 300001, false⟩
  let mAt50 : ChildSupportCase := ⟨.fixedMonthly, 2, some 1000000, some 500000, false⟩
  let mOver50 : ChildSupportCase := ⟨.fixedMonthly, 2, some 1000000, some 500001, false⟩
  IO.println "=== 婚姻家庭编解释（一）第 49 条：子女抚养费比例标准核验 ==="
  IO.println s!"月收入 10,000 元 / 1 子女 / 2,000.00 元 (20%): {repr (evalChildSupport sAt20)}"
  IO.println s!"月收入 10,000 元 / 1 子女 / 3,000.01 元 (>30%): {repr (evalChildSupport sOver30)}"
  IO.println s!"月收入 10,000 元 / 2 子女 / 5,000.00 元 (50%): {repr (evalChildSupport mAt50)}"
  IO.println s!"月收入 10,000 元 / 2 子女 / 5,000.01 元 (>50%): {repr (evalChildSupport mOver50)}"

end CnLaw.Semantics.ChildSupportRatio
