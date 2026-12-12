import Init.Omega

/-!
# CnLaw.Semantics.BankruptcyDischargeRemainder — 《企业破产法》重整/和解减免债务豁免与破产程序终结语义建模与守恒证明

本模块对《中华人民共和国企业破产法》（2006 年 8 月 27 日通过，2007 年 6 月 1 日起施行）
第四十三条第四款、第九十四条、第一百零六条及第一百二十条中重整计划与和解协议减免债务的免责生效时点、
减免债务守恒、管理人提请终结破产程序的法定情形以及人民法院十五日裁定期间与公告义务进行形式化建模。
计量口径：统一以分（fen）为货币计量单位（1 元 = 100 分）；日期以日序号自然数表示；
期间起算口径与《民法典》第 201 条第 1 款一致（次日起算、闭区间，即 `requestDay < d ∧ d ≤ requestDay + 15`）；
未核定金额以 `Option Nat` 表示，不静默归零。

1. **重整计划与和解协议减免债务的免责时点与双轨对称性**（第 94 条、第 106 条）：
   按照重整计划或者和解协议减免的债务，均自执行完毕时起债务人不再承担清偿责任；
   在执行过程中或者因不能执行被终止执行时，减免债务尚未发生最终免责效力。
   经证明已免责额与存续减免额之和恒等于有效减免额，计划应清偿额与有效减免额之和恒等于原债务总额。
   具体算例：原债务 10,000,000 元、协议减免 6,000,000 元，执行中已免责 0 元、存续减免额 6,000,000 元；
   自执行完毕时起，已免责 6,000,000 元、存续清偿责任 0 元（第 94 条重整与第 106 条和解结果完全一致）。
2. **管理人应当提请终结破产程序的三项法定情形**（第 43 条第 4 款、第 120 条第 1 款、第 2 款）：
   债务人财产不足以清偿破产费用（`estateFen < expensesFen`）、破产人无财产可供分配（`distributableFen = 0`）、
   或者最后分配完结且已提交破产财产分配报告时，管理人应当提请人民法院裁定终结破产程序。
   具体算例：破产费用 500,000 元（50,000,000 分），债务人财产 499,999.99 元（49,999,999 分）触发第 43 条第 4 款提请终结，
   而财产恰为 500,000.00 元（50,000,000 分）时不触发财产不足以清偿破产费用情形——相差 1 分法律后果分流。
3. **人民法院十五日裁定终结期间与公告义务**（第 43 条第 4 款、第 120 条第 3 款）：
   人民法院自收到管理人终结破产程序请求之日起十五日内作出裁定，裁定终结的应当予以公告。
   按次日起算口径，第 100 日收到请求时，当日（第 100 日）未入期间，第 101 日至第 115 日在十五日期间内，第 116 日超期。

建模边界：本模块与既有 `Bankruptcy/Basic.lean`、`Compromise.lean`、`ReorganizationPlan.lean` 及 `SupplementaryFiling.lean` 条文正交、分工互补；
不建模未申报债权补充分配（第 56 条）、破产程序终结后二年内追加分配（第 123 条）、
注销登记与管理人终止执行职务（第 121–122 条）及保证人和其他连带债务人继续承担清偿责任的例外（第 92 条第 3 款、第 101 条、第 124 条）；
个案适用的十五日期间末日休假日顺延（《民法典》第 203 条）须另行结合日历核定。
-/

namespace CnLaw.Semantics.BankruptcyDischargeRemainder

/-! ## 一、重整计划与和解协议减免债务免责规则（第 94 条、第 106 条） -/

/-- 减免债务所依程序轨道（第 94 条、第 106 条）。 -/
inductive DebtReliefTrack where
  | reorganization
  | compromise
  deriving Repr, DecidableEq

/-- 重整计划或和解协议执行状态。 -/
inductive PlanExecutionStatus where
  | executing
  | completed
  | terminatedNonPerformance
  deriving Repr, DecidableEq

/-- 减免债务案情输入（第 94 条、第 106 条）：
    - 第 94 条：“按照重整计划减免的债务，自重整计划执行完毕时起，债务人不再承担清偿责任。”
    - 第 106 条：“按照和解协议减免的债务，自和解协议执行完毕时起，债务人不再承担清偿责任。” -/
structure DebtReliefCase where
  track : DebtReliefTrack
  originalDebtFen : Option Nat
  reducedAmountFen : Option Nat
  status : PlanExecutionStatus
  deriving Repr, DecidableEq

/-- 减免债务核定结果（单位：分）：计划应清偿部分、已免责减免部分、未免责存续减免部分。 -/
structure DischargeBreakdown where
  planPayableFen : Nat
  dischargedReducedFen : Nat
  survivingReducedFen : Nat
  deriving Repr, DecidableEq

/-- 核定重整计划或和解协议下的债务免责拆分（第 94 条、第 106 条）：
    原债务总额或减免数额任一项未核定时返回 `none`，不静默归零。 -/
def evaluateDebtDischarge (c : DebtReliefCase) : Option DischargeBreakdown :=
  match c.originalDebtFen, c.reducedAmountFen with
  | some orig, some red =>
    let effRed := min orig red
    let payable := orig - effRed
    match c.status with
    | .completed =>
      some { planPayableFen := payable, dischargedReducedFen := effRed, survivingReducedFen := 0 }
    | .executing | .terminatedNonPerformance =>
      some { planPayableFen := payable, dischargedReducedFen := 0, survivingReducedFen := effRed }
  | _, _ => none

/-! ## 二、破产程序终结提请条件、十五日裁定期间与公告义务（第 43 条第 4 款、第 120 条） -/

/-- 破产程序终结审查输入（第 43 条第 4 款、第 120 条）：
    - 第 43 条第 4 款：“债务人财产不足以清偿破产费用的，管理人应当提请人民法院终结破产程序。人民法院应当自收到请求之日起十五日内裁定终结破产程序，并予以公告。”
    - 第 120 条第 1 款：“破产人无财产可供分配的，管理人应当请求人民法院裁定终结破产程序。”
    - 第 120 条第 2 款：“管理人在最后分配完结后，应当及时向人民法院提交破产财产分配报告，并提请人民法院裁定终结破产程序。”
    - 第 120 条第 3 款：“人民法院应当自收到管理人终结破产程序的请求之日起十五日内作出是否终结破产程序的裁定。裁定终结的，应当予以公告。” -/
structure TerminationPetitionInput where
  estateFen : Nat
  bankruptcyExpensesFen : Nat
  distributableAssetFen : Nat
  finalDistributionCompleted : Bool
  distributionReportSubmitted : Bool
  deriving Repr, DecidableEq

/-- 是否满足第 43 条第 4 款“债务人财产不足以清偿破产费用”情形。 -/
def isInsufficientForExpenses (inp : TerminationPetitionInput) : Bool :=
  decide (inp.estateFen < inp.bankruptcyExpensesFen)

/-- 管理人是否应当提请人民法院裁定终结破产程序（第 43 条第 4 款、第 120 条第 1 款、第 2 款）。 -/
def administratorMustPetitionTermination (inp : TerminationPetitionInput) : Bool :=
  isInsufficientForExpenses inp ||
  decide (inp.distributableAssetFen = 0) ||
  (inp.finalDistributionCompleted && inp.distributionReportSubmitted)

/-- 人民法院十五日裁定期间核验（第 43 条第 4 款、第 120 条第 3 款，依民法典第 201 条第 1 款次日起算闭区间）。 -/
def courtRulingWithin15Days (requestDay rulingDay : Nat) : Bool :=
  decide (requestDay < rulingDay ∧ rulingDay ≤ requestDay + 15)

/-- 人民法院裁定终结破产程序时是否应当予以公告（第 43 条第 4 款、第 120 条第 3 款）。 -/
def announcementRequiredOnTermination (courtRuledTermination : Bool) : Bool :=
  courtRuledTermination

/-! ## 三、公开定理 -/

/-- 第 94 条：重整计划执行完毕时，有效减免债务全部免责，债务人不再承担该部分清偿责任。 -/
theorem art94_reorg_completed_discharges_reduced (orig red : Nat) :
    evaluateDebtDischarge ⟨.reorganization, some orig, some red, .completed⟩ =
      some ⟨orig - min orig red, min orig red, 0⟩ := by
  rfl

/-- 第 106 条：和解协议执行完毕时，有效减免债务全部免责，债务人不再承担该部分清偿责任。 -/
theorem art106_compromise_completed_discharges_reduced (orig red : Nat) :
    evaluateDebtDischarge ⟨.compromise, some orig, some red, .completed⟩ =
      some ⟨orig - min orig red, min orig red, 0⟩ := by
  rfl

/-- 第 94 条、第 106 条：计划或协议尚未执行完毕（执行中或终止执行）时，减免债务尚未免责，存续额等于有效减免额。 -/
theorem art94_art106_incomplete_no_discharge
    (track : DebtReliefTrack) (orig red : Nat) (st : PlanExecutionStatus)
    (h : st ≠ .completed) :
    evaluateDebtDischarge ⟨track, some orig, some red, st⟩ =
      some ⟨orig - min orig red, 0, min orig red⟩ := by
  cases st with
  | executing => rfl
  | terminatedNonPerformance => rfl
  | completed => exact absurd rfl h

/-- 第 94 条、第 106 条：相同债务额与执行状态下，重整轨道与和解轨道的免责结果完全对称。 -/
theorem art94_art106_track_symmetry
    (orig red : Option Nat) (st : PlanExecutionStatus) :
    evaluateDebtDischarge ⟨.reorganization, orig, red, st⟩ =
      evaluateDebtDischarge ⟨.compromise, orig, red, st⟩ := by
  cases orig <;> cases red <;> cases st <;> rfl

/-- 第 94 条、第 106 条：已免责减免额与未免责存续减免额之和恒等于有效减免总额。 -/
theorem art94_art106_reduction_conservation
    (track : DebtReliefTrack) (orig red : Nat) (st : PlanExecutionStatus)
    (res : DischargeBreakdown)
    (h : evaluateDebtDischarge ⟨track, some orig, some red, st⟩ = some res) :
    res.dischargedReducedFen + res.survivingReducedFen = min orig red := by
  cases st <;> simp [evaluateDebtDischarge] at h <;> subst h <;> dsimp <;> omega

/-- 第 94 条、第 106 条：计划应清偿额、已免责额与存续减免额三项之和恒等于原债务总额。 -/
theorem art94_art106_total_debt_conservation
    (track : DebtReliefTrack) (orig red : Nat) (st : PlanExecutionStatus)
    (res : DischargeBreakdown)
    (h : evaluateDebtDischarge ⟨track, some orig, some red, st⟩ = some res) :
    res.planPayableFen + res.dischargedReducedFen + res.survivingReducedFen = orig := by
  cases st <;> simp [evaluateDebtDischarge] at h <;> subst h <;> dsimp <;> omega

/-- 第 94 条、第 106 条：原债务总额或减免额任一项未核定时返回 `none`，不静默归零。 -/
theorem art94_art106_unspecified_amount_preserves_none
    (c : DebtReliefCase)
    (h : c.originalDebtFen = none ∨ c.reducedAmountFen = none) :
    evaluateDebtDischarge c = none := by
  rcases h with h | h <;> cases c <;> simp [evaluateDebtDischarge] at h ⊢ <;> simp [h]

/-- 第 43 条第 4 款：债务人财产不足以清偿破产费用时，管理人应当提请终结破产程序。 -/
theorem art43_insufficient_for_expenses_triggers_termination
    (inp : TerminationPetitionInput) (h : inp.estateFen < inp.bankruptcyExpensesFen) :
    administratorMustPetitionTermination inp = true := by
  simp [administratorMustPetitionTermination, isInsufficientForExpenses, h]

/-- 第 43 条第 4 款：债务人财产恰等于或高于破产费用时，不构成“不足以清偿破产费用”。 -/
theorem art43_exact_expenses_not_insufficient
    (inp : TerminationPetitionInput) (h : inp.bankruptcyExpensesFen ≤ inp.estateFen) :
    isInsufficientForExpenses inp = false := by
  have hnot : ¬ inp.estateFen < inp.bankruptcyExpensesFen := by omega
  simp [isInsufficientForExpenses, hnot]

/-- 第 120 条第 1 款：破产人无财产可供分配时，管理人应当请求裁定终结破产程序。 -/
theorem art120_no_distributable_assets_triggers_termination
    (inp : TerminationPetitionInput) (h : inp.distributableAssetFen = 0) :
    administratorMustPetitionTermination inp = true := by
  simp [administratorMustPetitionTermination, h]

/-- 第 120 条第 2 款：财产足以覆盖破产费用且尚有可供分配财产时，仅当最后分配完结且已提交分配报告才应提请终结。 -/
theorem art120_final_distribution_requires_report
    (inp : TerminationPetitionInput)
    (hExp : inp.bankruptcyExpensesFen ≤ inp.estateFen)
    (hDist : 0 < inp.distributableAssetFen) :
    administratorMustPetitionTermination inp = true ↔
      inp.finalDistributionCompleted = true ∧ inp.distributionReportSubmitted = true := by
  have h1 : ¬ inp.estateFen < inp.bankruptcyExpensesFen := by omega
  have h2 : ¬ inp.distributableAssetFen = 0 := by omega
  simp [administratorMustPetitionTermination, isInsufficientForExpenses, h1, h2]

/-- 第 43 条第 4 款、第 120 条第 3 款：十五日裁定期间依《民法典》第 201 条第 1 款自次日起算，收到请求当日不计入。 -/
theorem art43_120_ruling_deadline_excludes_request_day (d : Nat) :
    courtRulingWithin15Days d d = false := by
  simp [courtRulingWithin15Days]

/-- 第 43 条第 4 款、第 120 条第 3 款：收到请求次日与第 15 日均在期间内，第 16 日超出期间。 -/
theorem art43_120_ruling_deadline_bounds (d : Nat) :
    courtRulingWithin15Days d (d + 1) = true ∧
    courtRulingWithin15Days d (d + 15) = true ∧
    courtRulingWithin15Days d (d + 16) = false := by
  simp [courtRulingWithin15Days]

/-- 第 43 条第 4 款、第 120 条第 3 款：人民法院裁定终结破产程序的，应当予以公告。 -/
theorem art43_120_termination_requires_announcement :
    announcementRequiredOnTermination true = true ∧
    announcementRequiredOnTermination false = false := by
  decide

/-- 具体算例（第 94 条、第 106 条）：原债务 10,000,000 元、减免 6,000,000 元，执行中不免责、执行完毕全部免责；
    未核定原债务或减免额保持 `none`。 -/
theorem art94_art106_discharge_concrete :
    evaluateDebtDischarge ⟨.reorganization, some 1000000000, some 600000000, .executing⟩ =
      some ⟨400000000, 0, 600000000⟩ ∧
    evaluateDebtDischarge ⟨.reorganization, some 1000000000, some 600000000, .completed⟩ =
      some ⟨400000000, 600000000, 0⟩ ∧
    evaluateDebtDischarge ⟨.compromise, some 1000000000, some 600000000, .completed⟩ =
      some ⟨400000000, 600000000, 0⟩ ∧
    evaluateDebtDischarge ⟨.compromise, some 1000000000, none, .completed⟩ = none := by
  decide

/-- 具体算例（第 43 条第 4 款、第 120 条）：破产费用 500,000 元，财产 499,999.99 元应提请终结而 500,000.00 元不因费用不足终结；
    第 100 日收到请求，第 100 日与第 116 日不在期间内，第 101 日与第 115 日在十五日期间内。 -/
theorem art43_120_termination_and_15day_concrete :
    administratorMustPetitionTermination ⟨49999999, 50000000, 10000000, false, false⟩ = true ∧
    administratorMustPetitionTermination ⟨50000000, 50000000, 10000000, false, false⟩ = false ∧
    administratorMustPetitionTermination ⟨50000000, 50000000, 0, false, false⟩ = true ∧
    administratorMustPetitionTermination ⟨50000000, 50000000, 10000000, true, false⟩ = false ∧
    administratorMustPetitionTermination ⟨50000000, 50000000, 10000000, true, true⟩ = true ∧
    courtRulingWithin15Days 100 100 = false ∧
    courtRulingWithin15Days 100 101 = true ∧
    courtRulingWithin15Days 100 115 = true ∧
    courtRulingWithin15Days 100 116 = false := by
  decide

/-- 演示输出。 -/
def demoOutput : IO Unit := do
  IO.println "=== 企业破产法减免债务豁免与程序终结（第 43、94、106、120 条） ==="
  IO.println s!"第 106 条和解执行完毕核定: {repr (evaluateDebtDischarge ⟨.compromise, some 1000000000, some 600000000, .completed⟩)}"

end CnLaw.Semantics.BankruptcyDischargeRemainder
