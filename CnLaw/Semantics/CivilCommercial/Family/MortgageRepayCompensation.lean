import Init

/-!
# CnLaw.Semantics.MortgageRepayCompensation — 《婚姻家庭编解释（一）》婚前按揭婚后共同还贷补偿语义建模与守恒证明

本模块基于仓库已收录的官方固定语料：
- `corpus/civil_code_family_interp1.md`（《最高人民法院关于适用〈中华人民共和国民法典〉婚姻家庭编的解释（一）》，法释〔2020〕22号，2020 年 12 月 25 日发布，2021 年 1 月 1 日起施行）第 78 条（第 293、295 行）；
- 衔接 `corpus/civil_code_family.md`（《中华人民共和国民法典》，2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）第 1087 条第 1 款（第 227 行）。

计量口径：统一以分（fen）为货币计量单位（1 元 = 100 分）；尚欠贷款余额、婚后共同还贷款项及相对应财产增值部分均以 `Option Nat` 承载（`none` 表示尚未核定或未查明，不静默归零）。条款编号以阿拉伯数字简称指代语料汉字条号。

## 核验要点与规范发现

1. **四项前置要件与协议优先**（第 78 条第 1 款）：“夫妻一方婚前签订不动产买卖合同，以个人财产支付首付款并在银行贷款，婚后用夫妻共同财产还贷，不动产登记于首付款支付方名下的，离婚时该不动产由双方协议处理。”经证明，四项构成要件须全部具备方适用本条，缺任一项均不适用（`art78_prerequisites_iff`、`art78_missing_prerequisite_not_applicable`）；要件具备且双方达成协议时，优先依双方协议处理（`art78_agreement_first`）。
2. **协议不成时的不动产归属、剩余贷款定性与补偿义务**（第 78 条第 2 款）：“依前款规定不能达成协议的，人民法院可以判决该不动产归登记一方，尚未归还的贷款为不动产登记一方的个人债务。双方婚后共同还贷支付的款项及其相对应财产增值部分，离婚时应根据民法典第一千零八十七条第一款规定的原则，由不动产登记一方对另一方进行补偿。”经证明，四项要件具备且协议不成时，判决归登记一方并由登记一方个人承担尚未归还贷款、同时向另一方支付补偿（`art78_no_agreement_to_registered_party`）。
3. **均等基准下的补偿公式、整数倍界与总额守恒**：就已核定的婚后共同还贷支付款项 `repay` 与相对应财产增值部分 `appr`，在均等分割基准下，登记一方对另一方的补偿额 `(repay + appr) / 2` 与登记一方留存份额 `(repay + appr) - (repay + appr) / 2` 之和恒等于 `repay + appr`（`art78_compensation_retained_conserved`、`art78_option_conservation`），且精确满足二倍关系 `2 * comp ≤ repay + appr ≤ 2 * comp + 1`（偶数分时 `2 * comp = repay + appr` 且双方份额相等，消除整除舍入歧义；`art78_compensation_double_bounds`、`art78_compensation_even_exact_double`）。
4. **未查明数额隔离与具体算例**：尚欠贷款、共同还贷款项或相对应增值任一项为 `none` 时，对应结果均返回 `none` 而不静默归零（`art78_joint_repay_none_no_comp`、`art78_appreciation_none_no_comp`、`art78_remaining_loan_none_no_debt`）。以婚后共同还贷 400,000 元（40,000,000 分）、相对应增值 200,000 元（20,000,000 分）、尚未归还贷款 600,000 元（60,000,000 分）为例：协议不成时不动产归登记一方，60,000,000 分剩余贷款归其个人债务，均等基准下补偿另一方 30,000,000 分（300,000 元）、登记方留存 30,000,000 分；而若共同还贷为奇数分 10,000,001 分且增值为 0 分，补偿 5,000,000 分、留存 5,000,001 分，二者之和仍严格守恒于 10,000,001 分（`art78_compensation_and_debt_concrete`、`art78_prerequisites_and_none_concrete`）。

## 建模边界

建模边界：本模块不建模不动产市场评估价与相对应增值率的个案测算方法、银行贷款本息明细对账、婚前首付款资金来源的证据认定，以及《民法典》第 1087 条第 1 款“照顾子女、女方和无过错方权益的原则”在个案中的偏离均等比例裁量——上述裁量事实由审理者认定。本模块聚焦第 78 条的构成要件、协议优先、剩余贷款个人债务定性及均等基准下的补偿守恒算术。
-/

namespace CnLaw.Semantics.MortgageRepayCompensation

/-! ## 一、核心数据结构（婚姻家庭编解释（一）第 78 条） -/

/-- 第 78 条离婚处理结论：不适用本条、由双方协议处理，或判决归登记一方并承担剩余个人贷款及补偿另一方。 -/
inductive DivorcePropertyOutcome where
  | notApplicable
  | byAgreement
  | toRegisteredWithPersonalDebtAndComp
  deriving DecidableEq, Repr

/-- 婚前按揭购房婚后共同还贷案件要素（第 78 条）。 -/
structure MortgageCase where
  /-- 夫妻一方是否于婚前签订不动产买卖合同。 -/
  preMarriageContract : Bool
  /-- 是否以个人财产支付首付款并在银行贷款。 -/
  personalDownPayment : Bool
  /-- 婚后是否用夫妻共同财产还贷。 -/
  postMarriageJointRepay : Bool
  /-- 不动产是否登记于首付款支付方名下。 -/
  registeredToPayer : Bool
  /-- 离婚时双方是否就该不动产达成处理协议（第 78 条第 1 款）。 -/
  hasAgreement : Bool
  /-- 尚未归还的贷款数额（单位：分；none 表示尚未查明）。 -/
  remainingLoanFen : Option Nat
  /-- 双方婚后共同还贷支付的款项（单位：分；none 表示尚未查明）。 -/
  jointRepayFen : Option Nat
  /-- 共同还贷相对应财产增值部分（单位：分；none 表示尚未查明）。 -/
  appreciationFen : Option Nat
  deriving DecidableEq, Repr

/-! ## 二、构成要件、归属判定与补偿算术（第 78 条） -/

/-- 判定案件是否全部满足第 78 条第 1 款四项前置构成要件。 -/
def meetsArt78Prerequisites (c : MortgageCase) : Bool :=
  c.preMarriageContract && c.personalDownPayment &&
  c.postMarriageJointRepay && c.registeredToPayer

/-- 第 78 条离婚处理路径判定：
    要件不备则不适用；要件具备且达成协议则“由双方协议处理”；
    不能达成协议则“人民法院可以判决该不动产归登记一方，尚未归还的贷款为不动产登记一方的个人债务”并由其向另一方补偿。 -/
def divorceOutcome (c : MortgageCase) : DivorcePropertyOutcome :=
  if !meetsArt78Prerequisites c then
    .notApplicable
  else if c.hasAgreement then
    .byAgreement
  else
    .toRegisteredWithPersonalDebtAndComp

/-- 均等基准下不动产登记一方对另一方的补偿额（单位：分）：`(共同还贷 + 相对应增值) / 2`。 -/
def equalCompensationFen (repay appr : Nat) : Nat :=
  (repay + appr) / 2

/-- 均等基准下不动产登记一方在共同还贷及相对应增值中的留存份额（单位：分）。 -/
def registeredRetainedShareFen (repay appr : Nat) : Nat :=
  (repay + appr) - (repay + appr) / 2

/-- 可选数额口径的法院判决补偿额（仅在协议不成且共同还贷与相对应增值均已查明时产出 `some`）。 -/
def compensationOptionFen (c : MortgageCase) : Option Nat :=
  match divorceOutcome c, c.jointRepayFen, c.appreciationFen with
  | .toRegisteredWithPersonalDebtAndComp, some r, some a =>
    some (equalCompensationFen r a)
  | _, _, _ => none

/-- 可选数额口径的登记方留存份额（仅在协议不成且两项数额均已查明时产出 `some`）。 -/
def retainedShareOptionFen (c : MortgageCase) : Option Nat :=
  match divorceOutcome c, c.jointRepayFen, c.appreciationFen with
  | .toRegisteredWithPersonalDebtAndComp, some r, some a =>
    some (registeredRetainedShareFen r a)
  | _, _, _ => none

/-- 判决归登记一方时，尚未归还贷款作为登记一方个人债务的数额（单位：分）。 -/
def personalDebtOptionFen (c : MortgageCase) : Option Nat :=
  match divorceOutcome c with
  | .toRegisteredWithPersonalDebtAndComp => c.remainingLoanFen
  | _ => none

/-! ## 三、规则定理与守恒证明（16 条公开定理） -/

/-- 第 78 条第 1 款四项构成要件充要条件。 -/
theorem art78_prerequisites_iff (c : MortgageCase) :
    meetsArt78Prerequisites c = true ↔
    c.preMarriageContract = true ∧ c.personalDownPayment = true ∧
    c.postMarriageJointRepay = true ∧ c.registeredToPayer = true := by
  simp [meetsArt78Prerequisites, Bool.and_eq_true, and_assoc]

/-- 欠缺第 78 条第 1 款任一前置要件时，不适用本条规则。 -/
theorem art78_missing_prerequisite_not_applicable (c : MortgageCase)
    (hmiss : meetsArt78Prerequisites c = false) :
    divorceOutcome c = .notApplicable := by
  simp [divorceOutcome, hmiss]

/-- 四项要件具备且双方达成协议（第 78 条第 1 款）：由双方协议处理。 -/
theorem art78_agreement_first (c : MortgageCase)
    (hpre : meetsArt78Prerequisites c = true) (hag : c.hasAgreement = true) :
    divorceOutcome c = .byAgreement := by
  simp [divorceOutcome, hpre, hag]

/-- 四项要件具备且不能达成协议（第 78 条第 2 款）：归登记一方、余贷归其个人债务并补偿另一方。 -/
theorem art78_no_agreement_to_registered_party (c : MortgageCase)
    (hpre : meetsArt78Prerequisites c = true) (hnoag : c.hasAgreement = false) :
    divorceOutcome c = .toRegisteredWithPersonalDebtAndComp := by
  simp [divorceOutcome, hpre, hnoag]

/-- 第 78 条处理结论三态穷尽。 -/
theorem art78_outcome_exhaustive (c : MortgageCase) :
    divorceOutcome c = .notApplicable ∨
    divorceOutcome c = .byAgreement ∨
    divorceOutcome c = .toRegisteredWithPersonalDebtAndComp := by
  cases h : divorceOutcome c <;> simp

/-- 共同还贷及相对应增值分额守恒定理（全称不变量）：
    登记一方补偿额与留存份额之和恒等于共同还贷支付款项与相对应增值之和。 -/
theorem art78_compensation_retained_conserved (repay appr : Nat) :
    equalCompensationFen repay appr + registeredRetainedShareFen repay appr = repay + appr := by
  unfold equalCompensationFen registeredRetainedShareFen
  omega

/-- 补偿额精确二倍界定理：消除整除舍入歧义，`2 * comp` 与总基数之差至多为 1 分。 -/
theorem art78_compensation_double_bounds (repay appr : Nat) :
    2 * equalCompensationFen repay appr ≤ repay + appr ∧
    repay + appr ≤ 2 * equalCompensationFen repay appr + 1 := by
  unfold equalCompensationFen
  omega

/-- 共同还贷与相对应增值之和为偶数分时，二倍补偿额精确等于总基数且双方份额相等。 -/
theorem art78_compensation_even_exact_double (repay appr : Nat)
    (heven : (repay + appr) % 2 = 0) :
    2 * equalCompensationFen repay appr = repay + appr ∧
    equalCompensationFen repay appr = registeredRetainedShareFen repay appr := by
  unfold equalCompensationFen registeredRetainedShareFen
  omega

/-- 补偿额关于共同还贷款项与相对应增值的单调性。 -/
theorem art78_compensation_monotone (r1 r2 a1 a2 : Nat)
    (hr : r1 ≤ r2) (ha : a1 ≤ a2) :
    equalCompensationFen r1 a1 ≤ equalCompensationFen r2 a2 := by
  unfold equalCompensationFen
  omega

/-- 可选数额口径下的总基数守恒定理：法院判决补偿与留存份额均产出时，二者之和等于 `r + a`。 -/
theorem art78_option_conservation (c : MortgageCase) (r a comp ret : Nat)
    (hr : c.jointRepayFen = some r) (ha : c.appreciationFen = some a)
    (hc : compensationOptionFen c = some comp)
    (hret : retainedShareOptionFen c = some ret) :
    comp + ret = r + a := by
  unfold compensationOptionFen at hc
  unfold retainedShareOptionFen at hret
  rw [hr, ha] at hc hret
  cases hout : divorceOutcome c <;> rw [hout] at hc hret <;> simp at hc hret
  subst hc; subst hret
  exact art78_compensation_retained_conserved r a

/-- 共同还贷款项未查明（`none` 分支）：补偿额返回 `none`，不静默归零。 -/
theorem art78_joint_repay_none_no_comp (c : MortgageCase)
    (hnone : c.jointRepayFen = none) :
    compensationOptionFen c = none := by
  unfold compensationOptionFen
  rw [hnone]
  cases divorceOutcome c <;> rfl

/-- 相对应财产增值未查明（`none` 分支）：补偿额返回 `none`，不静默归零。 -/
theorem art78_appreciation_none_no_comp (c : MortgageCase)
    (hnone : c.appreciationFen = none) :
    compensationOptionFen c = none := by
  unfold compensationOptionFen
  rw [hnone]
  cases divorceOutcome c <;> cases c.jointRepayFen <;> rfl

/-- 尚未归还贷款数额未查明（`none` 分支）：登记方个人债务数额返回 `none`。 -/
theorem art78_remaining_loan_none_no_debt (c : MortgageCase)
    (hnone : c.remainingLoanFen = none) :
    personalDebtOptionFen c = none := by
  unfold personalDebtOptionFen
  cases divorceOutcome c <;> simp [hnone]

/-- 双方达成协议或不适用第 78 条时，不触发法院判决口径的补偿与个人债务数额产出。 -/
theorem art78_agreement_or_inapplicable_no_court_comp (c : MortgageCase)
    (hne : divorceOutcome c ≠ .toRegisteredWithPersonalDebtAndComp) :
    compensationOptionFen c = none ∧ personalDebtOptionFen c = none := by
  unfold compensationOptionFen personalDebtOptionFen
  cases hout : divorceOutcome c
  · simp
  · simp
  · exact absurd hout hne

/-! ## 四、具体算例（协议与判决对比、奇分守恒与要件缺失） -/

/-- 具体算例一（婚后共同还贷 400,000 元 + 相对应增值 200,000 元，尚欠贷款 600,000 元，附奇分守恒）：
    协议不成时不动产归登记一方，60,000,000 分余贷归其个人债务，补偿另一方 30,000,000 分、留存 30,000,000 分；
    达成协议时交由协议处理；奇分 10,000,001 分时补偿 5,000,000 分、留存 5,000,001 分。 -/
theorem art78_compensation_and_debt_concrete :
    let courtCase : MortgageCase :=
      ⟨true, true, true, true, false, some 60000000, some 40000000, some 20000000⟩
    let agreedCase : MortgageCase :=
      ⟨true, true, true, true, true, some 60000000, some 40000000, some 20000000⟩
    let oddFenCase : MortgageCase :=
      ⟨true, true, true, true, false, some 0, some 10000001, some 0⟩
    divorceOutcome courtCase = .toRegisteredWithPersonalDebtAndComp ∧
    personalDebtOptionFen courtCase = some 60000000 ∧
    compensationOptionFen courtCase = some 30000000 ∧
    retainedShareOptionFen courtCase = some 30000000 ∧
    divorceOutcome agreedCase = .byAgreement ∧
    compensationOptionFen agreedCase = none ∧
    compensationOptionFen oddFenCase = some 5000000 ∧
    retainedShareOptionFen oddFenCase = some 5000001 := by
  decide

/-- 具体算例二（要件缺失与 `none` 分支）：
    未登记于首付款支付方名下或婚后未用共同财产还贷均不适用第 78 条；
    共同还贷或相对应增值或余贷任一项为 `none` 时对应输出为 `none`。 -/
theorem art78_prerequisites_and_none_concrete :
    let notRegistered : MortgageCase :=
      ⟨true, true, true, false, false, some 60000000, some 40000000, some 20000000⟩
    let noJointRepay : MortgageCase :=
      ⟨true, true, false, true, false, some 60000000, some 40000000, some 20000000⟩
    let missingAppr : MortgageCase :=
      ⟨true, true, true, true, false, some 60000000, some 40000000, none⟩
    let missingLoan : MortgageCase :=
      ⟨true, true, true, true, false, none, some 40000000, some 20000000⟩
    divorceOutcome notRegistered = .notApplicable ∧
    compensationOptionFen notRegistered = none ∧
    divorceOutcome noJointRepay = .notApplicable ∧
    divorceOutcome missingAppr = .toRegisteredWithPersonalDebtAndComp ∧
    compensationOptionFen missingAppr = none ∧
    personalDebtOptionFen missingLoan = none := by
  decide

/-! ## 五、演示输出 -/

/-- 运行时演示输出。 -/
def demoOutput : IO Unit := do
  let courtCase : MortgageCase :=
    ⟨true, true, true, true, false, some 60000000, some 40000000, some 20000000⟩
  let agreedCase : MortgageCase :=
    ⟨true, true, true, true, true, some 60000000, some 40000000, some 20000000⟩
  IO.println "=== 婚姻家庭编解释（一）第 78 条：婚前按揭婚后共同还贷补偿核验 ==="
  IO.println s!"协议不成（还贷 400,000 元 + 增值 200,000 元，余贷 600,000 元）: 结论={repr (divorceOutcome courtCase)}, 补偿分={repr (compensationOptionFen courtCase)}, 留存分={repr (retainedShareOptionFen courtCase)}, 个人余贷分={repr (personalDebtOptionFen courtCase)}"
  IO.println s!"达成协议处理: 结论={repr (divorceOutcome agreedCase)}, 法院补偿分={repr (compensationOptionFen agreedCase)}"

end CnLaw.Semantics.MortgageRepayCompensation
