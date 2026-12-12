import Init

/-!
# 《民法典》建设工程价款优先受偿权的行使期限、顺位与放弃限制核验（第 807 条及《施工合同司法解释（一）》第 35–37、41–42 条）

本模块基于仓库已收录的 `corpus/civil_code_contracts.md`（第 807 条）及
`corpus/construction_contract_interp1.md`（第 35、36、37、41、42 条），对建设工程价款优先受偿权的权利主体
（与发包人订立施工合同的承包人及具备折价/拍卖条件的装饰装修工程承包人）、催告逾期要件与工程适宜折价/拍卖条件、
优先于抵押权和其他债权的清偿顺位与价款分配守恒、自应当给付工程价款之日起最长 18 个月（含合理期限截断）行使期间、
以及损害建筑工人利益的放弃/限制约定无效规则进行 Lean 4 正面核验。

## 整日算术口径与未建模范围声明
- 《施工合同司法解释（一）》第 41 条中的“十八个月”按 `540` 日（`18 × 30` 平年整日算术近似）建模，
  不替代具体个案的自然月日历届满日核算。
- 建设工程质量是否合格（解释一第 38 条）、工程价款范围是否排除逾期违约金与损害赔偿（解释一第 40 条）、
  消费者商品房买受人超级优先权与工程价款优先权之竞合、以及“损害建筑工人利益”的事实举证均属外部事实与规则范围，不在本模块建模。

## 定理分层声明（反空洞锚定理 vs 接口与边界规格定理）
- **反空洞锚定理（模型定义若出错则必然编译失败）**：
  1. `interp41_18month_and_reasonable_cliff_concrete`（`decide` 具体数字锚 #1：应付日第 100 日、无另定合理期限时第 640 日（+540）支持 vs 第 641 日（+541）逾期；合理期限 200 日时第 300 日支持 vs 第 301 日逾期；合理期限 700 日仍受 540 日法定上限截断；`exerciseDay = none` 返回 `.undeterminedMissingDates`）；
  2. `interp36_allocation_conservation_concrete`（`decide` 具体数字锚 #2：工程拍卖款 1000 万元、承包人价款 600 万元、抵押权 500 万元、普通债权 300 万元时，精准分配 `(600, 400, 0, 0)`，承包人全额优先于抵押权与普通债权）；
  3. `interp36_proceeds_conserved`（全称分配守恒锚：对任意拍卖款与三类债权额，实得分配与余款之和恒等于拍卖款总额且各方不超各自债权额）。
- **接口与边界规格定理**：
  `interp36_contractor_outranks_mortgage_and_ordinary`、`art807_unsuitable_project_denied`、
  `interp35_non_contractor_denied`、`interp37_decoration_suitable_supported`、
  `interp41_effective_deadline_never_exceeds_540`、`interp42_waiver_harming_workers_invalid`、
  `interp42_waiver_not_harming_workers_denies`。
-/

namespace CnLaw.Semantics.ConstructionPricePriority

/-- 《施工合同司法解释（一）》第 36 条三类受偿顺位主体枚举。 -/
inductive ClaimantCategory where
  | constructionPricePriority
  | mortgage
  | ordinaryClaim
  deriving Repr, DecidableEq

/-- 《施工合同司法解释（一）》第 36 条：
“承包人根据民法典第八百零七条规定享有的建设工程价款优先受偿权优于抵押权和其他债权。”
返回清偿顺位序号（数字越小顺位越优先）。 -/
def claimantRank (c : ClaimantCategory) : Nat :=
  match c with
  | .constructionPricePriority => 0
  | .mortgage => 1
  | .ordinaryClaim => 2

/-- 《施工合同司法解释（一）》第 41 条：
“承包人应当在合理期限内行使建设工程价款优先受偿权，但最长不得超过十八个月，自发包人应当给付建设工程价款之日起算。”
整日算术口径：十八个月按 `540` 日（`18 × 30` 平年整日算术近似）计；存在更短合理期限时取 `min r 540`。 -/
def effectivePriorityDeadline (payableDay : Nat) (reasonablePeriodDays : Option Nat) : Nat :=
  match reasonablePeriodDays with
  | some r => payableDay + min r 540
  | none => payableDay + 540

/-- 建设工程价款优先受偿权审查输入参数（所有可选日期与期限均采用 `Option Nat`）。 -/
structure ConstructionPriorityInput where
  isContractingContractor : Bool
  isDecorationProject : Bool
  suitableForDiscountOrAuction : Bool
  demandedAndOverdue : Bool
  waiverOrRestrictionAgreed : Bool
  harmsConstructionWorkers : Bool
  payableDay : Option Nat
  reasonablePeriodDays : Option Nat
  exerciseDay : Option Nat
  deriving Repr, DecidableEq

/-- 建设工程价款优先受偿权审查结果。 -/
inductive ConstructionPriorityStatus where
  | supported
  | deniedIneligibleSubjectOrProject
  | deniedNotOverdue
  | deniedWaived
  | deniedExpired
  | undeterminedMissingDates
  deriving Repr, DecidableEq

/-- 《民法典》第 807 条及《施工合同司法解释（一）》第 35、37、41、42 条：
- 第 807 条：“发包人未按照约定支付价款的，承包人可以催告发包人在合理期限内支付价款。发包人逾期不支付的，除根据建设工程的性质不宜折价、拍卖外，承包人可以与发包人协议将该工程折价，也可以请求人民法院将该工程依法拍卖。建设工程的价款就该工程折价或者拍卖的价款优先受偿。”
- 解释一第 35 条：“与发包人订立建设工程施工合同的承包人，依据民法典第八百零七条的规定请求其承建工程的价款就工程折价或者拍卖的价款优先受偿的，人民法院应予支持。”
- 解释一第 37 条：“装饰装修工程具备折价或者拍卖条件，装饰装修工程的承包人请求工程价款就该装饰装修工程折价或者拍卖的价款优先受偿的，人民法院应予支持。”
- 解释一第 42 条：“发包人与承包人约定放弃或者限制建设工程价款优先受偿权，损害建筑工人利益，发包人根据该约定主张承包人不享有建设工程价款优先受偿权的，人民法院不予支持。” -/
def evaluateConstructionPriority (inp : ConstructionPriorityInput) : ConstructionPriorityStatus :=
  if !inp.isContractingContractor || !inp.suitableForDiscountOrAuction then
    .deniedIneligibleSubjectOrProject
  else if !inp.demandedAndOverdue then
    .deniedNotOverdue
  else if inp.waiverOrRestrictionAgreed && !inp.harmsConstructionWorkers then
    .deniedWaived
  else
    match inp.payableDay, inp.exerciseDay with
    | some payDay, some exDay =>
      if exDay < payDay then .undeterminedMissingDates
      else
        let dl := effectivePriorityDeadline payDay inp.reasonablePeriodDays
        if exDay ≤ dl then .supported else .deniedExpired
    | _, _ => .undeterminedMissingDates

/-- 按《施工合同司法解释（一）》第 36 条顺位分配工程折价或拍卖价款：
返回 `(承包人实得, 抵押权人实得, 普通债权人实得, 剩余价款)`。 -/
def allocateConstructionProceeds (proceeds contractorClaim mortgageClaim ordinaryClaim : Nat) :
    Nat × Nat × Nat × Nat :=
  let cPaid := min proceeds contractorClaim
  let rem1 := proceeds - cPaid
  let mPaid := min rem1 mortgageClaim
  let rem2 := rem1 - mPaid
  let oPaid := min rem2 ordinaryClaim
  let surplus := rem2 - oPaid
  (cPaid, mPaid, oPaid, surplus)

/-- 反空洞锚定理（`decide` 数字锚 #1）：解释一第 41 条 18 个月（540 日平年近似）与合理期限断崖及 `none` 兜底。 -/
theorem interp41_18month_and_reasonable_cliff_concrete :
    evaluateConstructionPriority ⟨true, false, true, true, false, false, some 100, none, some 640⟩ = .supported ∧
    evaluateConstructionPriority ⟨true, false, true, true, false, false, some 100, none, some 641⟩ = .deniedExpired ∧
    evaluateConstructionPriority ⟨true, false, true, true, false, false, some 100, some 200, some 300⟩ = .supported ∧
    evaluateConstructionPriority ⟨true, false, true, true, false, false, some 100, some 200, some 301⟩ = .deniedExpired ∧
    evaluateConstructionPriority ⟨true, false, true, true, false, false, some 100, some 700, some 640⟩ = .supported ∧
    evaluateConstructionPriority ⟨true, false, true, true, false, false, some 100, some 700, some 641⟩ = .deniedExpired ∧
    evaluateConstructionPriority ⟨true, false, true, true, false, false, some 100, none, none⟩ = .undeterminedMissingDates := by
  decide

/-- 反空洞锚定理（`decide` 数字锚 #2）：解释一第 36 条清偿顺位与价款分配精确算例。 -/
theorem interp36_allocation_conservation_concrete :
    allocateConstructionProceeds 1000 600 500 300 = (600, 400, 0, 0) ∧
    allocateConstructionProceeds 500 600 500 300 = (500, 0, 0, 0) ∧
    allocateConstructionProceeds 1500 600 500 300 = (600, 500, 300, 100) := by
  decide

/-- 规格定理：解释一第 36 条建设工程价款优先受偿权严格优于抵押权和其他债权。 -/
theorem interp36_contractor_outranks_mortgage_and_ordinary :
    claimantRank .constructionPricePriority < claimantRank .mortgage ∧
    claimantRank .constructionPricePriority < claimantRank .ordinaryClaim ∧
    claimantRank .mortgage < claimantRank .ordinaryClaim := by
  decide

/-- 反空洞全称锚定理：解释一第 36 条工程变价款三层顺位分配严格守恒且不超各自债权额。 -/
theorem interp36_proceeds_conserved (proceeds c m o : Nat) :
    let r := allocateConstructionProceeds proceeds c m o
    r.1 + r.2.1 + r.2.2.1 + r.2.2.2 = proceeds ∧
    r.1 ≤ c ∧ r.2.1 ≤ m ∧ r.2.2.1 ≤ o := by
  simp only [allocateConstructionProceeds]
  refine ⟨?_, Nat.min_le_right _ _, Nat.min_le_right _ _, Nat.min_le_right _ _⟩
  omega

/-- 规格定理：民法典第 807 条工程性质不宜折价、拍卖的，不支持优先受偿。 -/
theorem art807_unsuitable_project_denied (inp : ConstructionPriorityInput)
    (h : inp.suitableForDiscountOrAuction = false) :
    evaluateConstructionPriority inp = .deniedIneligibleSubjectOrProject := by
  simp [evaluateConstructionPriority, h]

/-- 规格定理：解释一第 35 条非与发包人订立施工合同的承包人不支持优先受偿。 -/
theorem interp35_non_contractor_denied (inp : ConstructionPriorityInput)
    (h : inp.isContractingContractor = false) :
    evaluateConstructionPriority inp = .deniedIneligibleSubjectOrProject := by
  simp [evaluateConstructionPriority, h]

/-- 规格定理：解释一第 37 条具备折价或拍卖条件的装饰装修工程承包人在期限内依法受支持。 -/
theorem interp37_decoration_suitable_supported (payDay exDay : Nat)
    (h1 : payDay ≤ exDay) (h2 : exDay ≤ payDay + 540) :
    evaluateConstructionPriority ⟨true, true, true, true, false, false, some payDay, none, some exDay⟩ =
      .supported := by
  have hnot : ¬ exDay < payDay := Nat.not_lt.mpr h1
  simp [evaluateConstructionPriority, effectivePriorityDeadline, hnot, h2]

/-- 规格定理：解释一第 41 条无论合理期限如何约定或认定，有效截止日恒不超过应付日 + 540 日。 -/
theorem interp41_effective_deadline_never_exceeds_540 (payDay : Nat) (r : Option Nat) :
    effectivePriorityDeadline payDay r ≤ payDay + 540 := by
  cases r with
  | none => simp [effectivePriorityDeadline]
  | some d =>
    simp only [effectivePriorityDeadline]
    exact Nat.add_le_add_left (Nat.min_le_right d 540) payDay

/-- 规格定理：解释一第 42 条约定放弃或限制优先受偿权但损害建筑工人利益的，不阻断优先受偿权。 -/
theorem interp42_waiver_harming_workers_invalid (payDay exDay : Nat)
    (h1 : payDay ≤ exDay) (h2 : exDay ≤ payDay + 540) :
    evaluateConstructionPriority ⟨true, false, true, true, true, true, some payDay, none, some exDay⟩ =
      .supported := by
  have hnot : ¬ exDay < payDay := Nat.not_lt.mpr h1
  simp [evaluateConstructionPriority, effectivePriorityDeadline, hnot, h2]

/-- 规格定理：解释一第 42 条约定放弃优先受偿权且未损害建筑工人利益的，不支持优先受偿。 -/
theorem interp42_waiver_not_harming_workers_denies
    (dec : Bool) (p r e : Option Nat) :
    evaluateConstructionPriority ⟨true, dec, true, true, true, false, p, r, e⟩ = .deniedWaived := by
  rfl

end CnLaw.Semantics.ConstructionPricePriority
