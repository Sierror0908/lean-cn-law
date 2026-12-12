import Init

/-!
# CnLaw.Semantics.BequestSupportAgreement — 《民法典》遗赠扶养协议语义建模与守恒证明

版本与口径：本模块依据《中华人民共和国民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）
继承编第一千一百五十八条（语料 `corpus/civil_code_succession.md` 第 189 行）及
《最高人民法院关于适用〈中华人民共和国民法典〉继承编的解释（一）》（2020 年 12 月 25 日通过，
2021 年 1 月 1 日起施行）第三条、第四十条（语料 `corpus/civil_code_succession_interp1.md`
第 19 行、第 111 行），对遗赠扶养协议的主体适格、生养死葬义务履行与受遗赠权取得或丧失的对价联动、
供养费用补偿与偿还以及遗赠扶养协议与遗嘱竞合处理进行 Lean 4 正面核验。语料汉字条号在本模块注释中以
阿拉伯数字第 1158 条、继承编解释（一）第 3 条、第 40 条简称指代。

计量口径：统一以分（fen）为货币计量单位（1 元 = 100 分）；协议约定遗赠财产价值与已支付供养费用均以
`Option Nat` 承载（`none` 表示尚未核定，不静默归零）。

1. **主体适格与对价权利义务**（第 1158 条）：“自然人可以与继承人以外的组织或者个人签订遗赠扶养协议。按照协议，该组织或者个人承担该自然人生养死葬的义务，享有受遗赠的权利。”经证明：协议相对方适格当且仅当
   其为继承人以外的组织或者个人（`art1158_eligible_iff_not_heir`、`art1158_org_and_individual_eligible`），
   法定继承人本人不能作为遗赠扶养协议的扶养人（`art1158_statutory_heir_invalid`）；适格主体依约履行
   生养死葬义务且遗赠财产价值已核定时，享有受遗赠权利（`art1158_performed_entitled_to_legacy`），
   遗赠价值缺失（`none`）时返回 `none` 不作静默归零（`art1158_performed_missing_legacy_none`）。

2. **无正当理由不履行导致协议解除的双向法律效果**（继承编解释（一）第 40 条）：“继承人以外的组织或者个人与自然人签订遗赠扶养协议后，无正当理由不履行，导致协议解除的，不能享有受遗赠的权利，其支付的供养费用一般不予补偿；遗赠人无正当理由不履行，导致协议解除的，则应当偿还继承人以外的组织或者个人已支付的供养费用。”经证明：
   扶养人无正当理由不履行致协议解除的，丧失受遗赠权利且已付供养费用一般不予补偿
   （`interp40_supporter_breach_forfeits_legacy_no_comp`）；遗赠人无正当理由不履行致协议解除的，
   应当全额偿还已支付的供养费用（`interp40_testator_breach_reimburses_paid_cost`），已付供养费用缺失
   （`none`）时返回 `none`（`interp40_testator_breach_missing_cost_none`）；两种解除情形下，
   供养费偿还额与未获补偿额之和恒等于已支付供养费用且两种效果互斥
   （`interp40_support_cost_partition_conserved`、`interp40_reimburse_and_forfeit_mutually_exclusive`）。

3. **遗赠扶养协议与遗嘱竞合的处理规则**（继承编解释（一）第 3 条）：“被继承人生前与他人订有遗赠扶养协议，同时又立有遗嘱的，继承开始后，如果遗赠扶养协议与遗嘱没有抵触，遗产分别按协议和遗嘱处理；如果有抵触，按协议处理，与协议抵触的遗嘱全部或者部分无效。”经证明：无抵触时分别按协议和遗嘱处理
   （`interp3_no_conflict_separate_execution`），有抵触时按协议处理且抵触遗嘱部分无效
   （`interp3_conflict_agreement_prevails`），未同时具备协议与遗嘱时返回 `none`
   （`interp3_missing_agreement_or_will_none`）；遗产按协议处分部分、无抵触遗嘱处分部分与剩余法定继承
   部分之和恒等于遗产总额（`interp3_estate_allocation_conserved`）。

4. **具体算例**（第 1158 条、继承编解释（一）第 3 条、第 40 条）：设协议约定遗赠房产价值 800,000 元
   （80,000,000 分），扶养人已支付供养费用 120,000 元（12,000,000 分）。继承人以外的个人依约履行义务的
   取得 800,000 元遗赠；若系法定继承人签订则主体不适格；若扶养人无正当理由不履行致解除则丧失受遗赠权且
   120,000 元供养费一般不予补偿；若遗赠人无正当理由不履行致解除则应偿还 120,000 元供养费；金额为 `none`
   时返回 `none`（`art1158_interp40_eligibility_and_breach_concrete`）。另设总遗产 1,000,000 元
   （100,000,000 分），协议处分 600,000 元、无抵触遗嘱处分 250,000 元，剩余 150,000 元归法定继承且
   三项之和守恒；存在抵触时按协议处理（`interp3_will_coordination_concrete`）。

建模边界：本模块不建模“无正当理由”的个案事实认定、扶养义务履行程度酌情折抵、一般不予补偿之例外酌定、
遗赠扶养协议书面形式与意思表示瑕疵，亦不重复建模《民法典》第 1123 条继承方式一般顺位（见既有
`Succession/Basic.lean`）、第 1124 条受遗赠 60 日表示期间（见 `Succession/LegacyAcceptance.lean`）
及第 1159–1162 条遗产债务清偿（见 `Succession/EstateDebts.lean`）——上述裁量事实由审理者认定。
-/

namespace CnLaw.Semantics.BequestSupportAgreement

/-! ## 一、主体适格与履行状态定义（第 1158 条、继承编解释（一）第 40 条） -/

/-- 遗赠扶养协议相对方身份分类（第 1158 条）：区分继承人以外的组织、继承人以外的个人与法定继承人。 -/
inductive CounterpartyStatus where
  /-- 继承人以外的组织 -/
  | outsideHeirsOrganization
  /-- 继承人以外的个人 -/
  | outsideHeirsIndividual
  /-- 法定继承人（不适格） -/
  | statutoryHeir
  deriving Repr, DecidableEq

/-- 主体适格判定（第 1158 条）：自然人可以与继承人以外的组织或者个人签订遗赠扶养协议。 -/
def isEligibleCounterparty (c : CounterpartyStatus) : Bool :=
  match c with
  | .outsideHeirsOrganization => true
  | .outsideHeirsIndividual => true
  | .statutoryHeir => false

/-- 协议履行与解除状态（第 1158 条、继承编解释（一）第 40 条）：覆盖依约履行、双方无正当理由违约致解除及其他未决情形。 -/
inductive PerformanceStatus where
  /-- 扶养人依约承担生养死葬义务 -/
  | performed
  /-- 扶养人无正当理由不履行，导致协议解除 -/
  | supporterUnjustifiedBreachRescinded
  /-- 遗赠人无正当理由不履行，导致协议解除 -/
  | testatorUnjustifiedBreachRescinded
  /-- 其他未决或存在正当理由中止情形 -/
  | otherUnresolved
  deriving Repr, DecidableEq

/-- 遗赠扶养协议核验输入：金额单位均为分，`none` 表示尚未核定。 -/
structure AgreementInput where
  /-- 相对方身份 -/
  counterparty : CounterpartyStatus
  /-- 协议履行与解除状态 -/
  performance : PerformanceStatus
  /-- 协议约定遗赠财产价值（分） -/
  legacyValueFen : Option Nat
  /-- 扶养人已支付的供养费用（分） -/
  paidSupportFen : Option Nat
  deriving Repr, DecidableEq

/-- 遗赠扶养协议法律效果（第 1158 条、继承编解释（一）第 40 条）。 -/
inductive AgreementOutcome where
  /-- 主体不适格（相对方系法定继承人） -/
  | invalidCounterparty
  /-- 依约履行，享有受遗赠权利并取得约定遗赠财产（分） -/
  | entitledToLegacy (legacyFen : Nat)
  /-- 扶养人无正当理由不履行致解除：不能享有受遗赠权利，已付供养费一般不予补偿 -/
  | forfeitedNoCompensation
  /-- 遗赠人无正当理由不履行致解除：应当偿还已支付的供养费用（分） -/
  | reimburseSupportCost (reimburseFen : Nat)
  /-- 非第 40 条典型无正当理由解除情形，留待个案审理 -/
  | pendingEvaluation
  deriving Repr, DecidableEq

/-- 遗赠扶养协议法律效果求值（第 1158 条、继承编解释（一）第 40 条）：关键金额为 `none` 时返回 `none`。 -/
def evalBequestSupport (inp : AgreementInput) : Option AgreementOutcome :=
  if !isEligibleCounterparty inp.counterparty then
    some .invalidCounterparty
  else
    match inp.performance with
    | .performed =>
      match inp.legacyValueFen with
      | none => none
      | some v => some (.entitledToLegacy v)
    | .supporterUnjustifiedBreachRescinded =>
      some .forfeitedNoCompensation
    | .testatorUnjustifiedBreachRescinded =>
      match inp.paidSupportFen with
      | none => none
      | some c => some (.reimburseSupportCost c)
    | .otherUnresolved =>
      some .pendingEvaluation

/-- 供养费用偿还额（继承编解释（一）第 40 条）：遗赠人无正当理由不履行致解除时全额偿还，扶养人违约致解除时一般不予补偿。 -/
def supportCostReimbursed (perf : PerformanceStatus) (paidFen : Nat) : Nat :=
  match perf with
  | .testatorUnjustifiedBreachRescinded => paidFen
  | _ => 0

/-- 供养费用未获补偿额（继承编解释（一）第 40 条）：与偿还额互补，合计恒等于已支付供养费用。 -/
def supportCostUncompensated (perf : PerformanceStatus) (paidFen : Nat) : Nat :=
  match perf with
  | .testatorUnjustifiedBreachRescinded => 0
  | _ => paidFen

/-! ## 二、遗赠扶养协议与遗嘱竞合处理（继承编解释（一）第 3 条） -/

/-- 遗赠扶养协议与遗嘱竞合的处理方式（继承编解释（一）第 3 条）。 -/
inductive WillCoordinationEffect where
  /-- 无抵触：遗产分别按协议和遗嘱处理 -/
  | separateExecution
  /-- 有抵触：按协议处理，与协议抵触的遗嘱全部或者部分无效 -/
  | agreementPrevailsConflictingWillInvalid
  deriving Repr, DecidableEq

/-- 遗赠扶养协议与遗嘱竞合判定（继承编解释（一）第 3 条）：未同时存在协议与遗嘱时返回 `none`。 -/
def evalWillCoordination (hasAgreement hasWill hasConflict : Bool) :
    Option WillCoordinationEffect :=
  if hasAgreement && hasWill then
    if hasConflict then
      some .agreementPrevailsConflictingWillInvalid
    else
      some .separateExecution
  else
    none

/-- 无抵触情形下的遗产分配份额（分）：按协议处分额、无抵触遗嘱处分额与剩余法定继承额。 -/
def residualStatutoryShare (totalEstateFen agreementFen willFen : Nat) : Nat :=
  totalEstateFen - agreementFen - willFen

/-! ## 三、规则定理、守恒定理与具体算例 -/

/-- 主体适格充要定理（第 1158 条）：相对方适格当且仅当其非法定继承人。 -/
theorem art1158_eligible_iff_not_heir (c : CounterpartyStatus) :
    isEligibleCounterparty c = true ↔ c ≠ .statutoryHeir := by
  cases c <;> simp [isEligibleCounterparty]

/-- 继承人不适格定理（第 1158 条）：法定继承人签订遗赠扶养协议的主体不适格。 -/
theorem art1158_statutory_heir_invalid (inp : AgreementInput)
    (h : inp.counterparty = .statutoryHeir) :
    evalBequestSupport inp = some .invalidCounterparty := by
  simp [evalBequestSupport, h, isEligibleCounterparty]

/-- 继承人以外的组织与个人均适格（第 1158 条）。 -/
theorem art1158_org_and_individual_eligible :
    isEligibleCounterparty .outsideHeirsOrganization = true ∧
    isEligibleCounterparty .outsideHeirsIndividual = true := by
  decide

/-- 遗赠财产价值缺失保留定理（第 1158 条）：适格主体依约履行但遗赠价值为 `none` 时返回 `none`。 -/
theorem art1158_performed_missing_legacy_none (inp : AgreementInput)
    (helig : isEligibleCounterparty inp.counterparty = true)
    (hperf : inp.performance = .performed)
    (hnone : inp.legacyValueFen = none) :
    evalBequestSupport inp = none := by
  simp [evalBequestSupport, helig, hperf, hnone]

/-- 依约履行享有受遗赠权定理（第 1158 条）：适格主体承担生养死葬义务的，享有受遗赠权利。 -/
theorem art1158_performed_entitled_to_legacy (inp : AgreementInput) (v : Nat)
    (helig : isEligibleCounterparty inp.counterparty = true)
    (hperf : inp.performance = .performed)
    (hval : inp.legacyValueFen = some v) :
    evalBequestSupport inp = some (.entitledToLegacy v) := by
  simp [evalBequestSupport, helig, hperf, hval]

/-- 扶养人无正当理由不履行致解除定理（继承编解释（一）第 40 条）：不能享有受遗赠权利，供养费一般不予补偿。 -/
theorem interp40_supporter_breach_forfeits_legacy_no_comp (inp : AgreementInput)
    (helig : isEligibleCounterparty inp.counterparty = true)
    (hperf : inp.performance = .supporterUnjustifiedBreachRescinded) :
    evalBequestSupport inp = some .forfeitedNoCompensation := by
  simp [evalBequestSupport, helig, hperf]

/-- 遗赠人违约解除供养费缺失保留定理（继承编解释（一）第 40 条）：已付供养费为 `none` 时返回 `none`。 -/
theorem interp40_testator_breach_missing_cost_none (inp : AgreementInput)
    (helig : isEligibleCounterparty inp.counterparty = true)
    (hperf : inp.performance = .testatorUnjustifiedBreachRescinded)
    (hnone : inp.paidSupportFen = none) :
    evalBequestSupport inp = none := by
  simp [evalBequestSupport, helig, hperf, hnone]

/-- 遗赠人无正当理由不履行致解除定理（继承编解释（一）第 40 条）：应当偿还已支付的供养费用。 -/
theorem interp40_testator_breach_reimburses_paid_cost (inp : AgreementInput) (c : Nat)
    (helig : isEligibleCounterparty inp.counterparty = true)
    (hperf : inp.performance = .testatorUnjustifiedBreachRescinded)
    (hcost : inp.paidSupportFen = some c) :
    evalBequestSupport inp = some (.reimburseSupportCost c) := by
  simp [evalBequestSupport, helig, hperf, hcost]

/-- 供养费用守恒定理（继承编解释（一）第 40 条）：任意履行状态下，偿还额与未获补偿额之和恒等于已支付供养费用。 -/
theorem interp40_support_cost_partition_conserved (perf : PerformanceStatus) (paidFen : Nat) :
    supportCostReimbursed perf paidFen + supportCostUncompensated perf paidFen = paidFen := by
  cases perf <;> simp [supportCostReimbursed, supportCostUncompensated]

/-- 双方违约解除法律效果互斥定理（继承编解释（一）第 40 条）：扶养人违约与遗赠人违约所生结果互不重合。 -/
theorem interp40_reimburse_and_forfeit_mutually_exclusive (c : Nat) :
    AgreementOutcome.forfeitedNoCompensation ≠ AgreementOutcome.reimburseSupportCost c := by
  intro h
  cases h

/-- 协议与遗嘱无抵触定理（继承编解释（一）第 3 条）：无抵触时遗产分别按协议和遗嘱处理。 -/
theorem interp3_no_conflict_separate_execution :
    evalWillCoordination true true false = some .separateExecution := by
  decide

/-- 协议与遗嘱有抵触定理（继承编解释（一）第 3 条）：有抵触时按协议处理，抵触遗嘱无效。 -/
theorem interp3_conflict_agreement_prevails :
    evalWillCoordination true true true = some .agreementPrevailsConflictingWillInvalid := by
  decide

/-- 非同时具备协议与遗嘱时不适用第 3 条竞合分支（继承编解释（一）第 3 条）。 -/
theorem interp3_missing_agreement_or_will_none (hasA hasW hasC : Bool)
    (h : hasA = false ∨ hasW = false) :
    evalWillCoordination hasA hasW hasC = none := by
  rcases h with rfl | rfl <;> simp [evalWillCoordination]

/-- 遗产分配守恒定理（继承编解释（一）第 3 条）：无抵触情形下协议处分额、遗嘱处分额与剩余法定继承额之和恒等于遗产总额。 -/
theorem interp3_estate_allocation_conserved (totalEstateFen agreementFen willFen : Nat)
    (hsum : agreementFen + willFen ≤ totalEstateFen) :
    agreementFen + willFen + residualStatutoryShare totalEstateFen agreementFen willFen =
      totalEstateFen := by
  unfold residualStatutoryShare
  omega

/-- 具体算例一（第 1158 条、继承编解释（一）第 40 条）：遗赠房产 800,000 元、已付供养费 120,000 元，
核验适格主体依约履行、法定继承人不适格、扶养人违约解除、遗赠人违约解除及金额缺失 `none` 分支。 -/
theorem art1158_interp40_eligibility_and_breach_concrete :
    let legacy : Nat := 80_000_000
    let paid : Nat := 12_000_000
    evalBequestSupport
      { counterparty := .outsideHeirsIndividual, performance := .performed,
        legacyValueFen := some legacy, paidSupportFen := some paid } =
        some (.entitledToLegacy 80_000_000) ∧
    evalBequestSupport
      { counterparty := .statutoryHeir, performance := .performed,
        legacyValueFen := some legacy, paidSupportFen := some paid } =
        some .invalidCounterparty ∧
    evalBequestSupport
      { counterparty := .outsideHeirsOrganization,
        performance := .supporterUnjustifiedBreachRescinded,
        legacyValueFen := some legacy, paidSupportFen := some paid } =
        some .forfeitedNoCompensation ∧
    evalBequestSupport
      { counterparty := .outsideHeirsIndividual,
        performance := .testatorUnjustifiedBreachRescinded,
        legacyValueFen := some legacy, paidSupportFen := some paid } =
        some (.reimburseSupportCost 12_000_000) ∧
    evalBequestSupport
      { counterparty := .outsideHeirsIndividual, performance := .performed,
        legacyValueFen := none, paidSupportFen := some paid } = none ∧
    evalBequestSupport
      { counterparty := .outsideHeirsIndividual,
        performance := .testatorUnjustifiedBreachRescinded,
        legacyValueFen := some legacy, paidSupportFen := none } = none := by
  decide

/-- 具体算例二（继承编解释（一）第 3 条）：总遗产 1,000,000 元、协议处分 600,000 元、无抵触遗嘱处分 250,000 元，
核验无抵触分别执行与份额守恒，以及有抵触时按协议处理。 -/
theorem interp3_will_coordination_concrete :
    evalWillCoordination true true false = some .separateExecution ∧
    evalWillCoordination true true true = some .agreementPrevailsConflictingWillInvalid ∧
    evalWillCoordination true false false = none ∧
    residualStatutoryShare 100_000_000 60_000_000 25_000_000 = 15_000_000 ∧
    60_000_000 + 25_000_000 + residualStatutoryShare 100_000_000 60_000_000 25_000_000 =
      100_000_000 := by
  decide

/-- Main.lean 演示输出入口：展示第 1158 条与继承编解释（一）第 3 条、第 40 条判定算例。 -/
def demoOutput : IO Unit := do
  let performedCase : AgreementInput :=
    { counterparty := .outsideHeirsIndividual, performance := .performed,
      legacyValueFen := some 80_000_000, paidSupportFen := some 12_000_000 }
  let supporterBreach : AgreementInput :=
    { counterparty := .outsideHeirsOrganization,
      performance := .supporterUnjustifiedBreachRescinded,
      legacyValueFen := some 80_000_000, paidSupportFen := some 12_000_000 }
  let testatorBreach : AgreementInput :=
    { counterparty := .outsideHeirsIndividual,
      performance := .testatorUnjustifiedBreachRescinded,
      legacyValueFen := some 80_000_000, paidSupportFen := some 12_000_000 }
  IO.println ""
  IO.println "《民法典》第1158条及继承编解释（一）第3条、第40条遗赠扶养协议"
  IO.println s!"    - 适格主体依约履行(遗赠800,000元): {repr (evalBequestSupport performedCase)}"
  IO.println s!"    - 扶养人无正当理由不履行致解除: {repr (evalBequestSupport supporterBreach)}"
  IO.println s!"    - 遗赠人无正当理由不履行致解除(供养费120,000元): {repr (evalBequestSupport testatorBreach)}"
  IO.println s!"    - 协议与遗嘱有抵触处理: {repr (evalWillCoordination true true true)}"

end CnLaw.Semantics.BequestSupportAgreement
