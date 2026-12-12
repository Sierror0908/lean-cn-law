import Init.Omega

/-!
# 《民法典》保证合同核心规则形式化核验（第 686–702 条及《担保制度解释》第 32 条）

本模块基于仓库已收录的 `corpus/civil_code_contracts.md`（第 686–690、692–697、699–702 条）
与 `corpus/civil_code_security_interp.md`（第 32 条），对保证方式默认推定、一般保证先诉抗辩权、
最高额保证限额、保证期间 6 个月兜底与“直至本息还清为止”约定不明规则、第 693–694 条双分支失效与
诉讼时效起算、第 695–697 条主合同内容变更及债务转移/加入边界、第 699 条按份/连带共同保证、
第 701–702 条保证人援引债务人抗辩及抵销/撤销拒绝权进行 Lean 4 正面核验。

与既有 `CnLaw/Semantics/MixedJointGuarantee.lean` 互补：该模块以第 392 条混合共同担保为背景，
并以外部核定的日历届满日建模第 692–694 条保证期间；本模块在全章统一模型内以 180 日近似
给出可判定的数字锚，并新增第 686、687、690、695、697、699、701、702 条及《担保制度解释》第 32 条的核验。

## 整日算术口径与未建模范围声明
- 第 692 条及《担保制度解释》第 32 条中的“六个月”在本模型中采用 `180` 日（平年整日算术近似），
  不替代具体个案的自然月日历届满日核算。
- 保证合同自身效力（如机关法人、公司越权担保）、宽限期合理长度认定（第 692 条第 3 款）、
  保证人追偿权内部份额清算（第 700 条）以及一般保证人提供可供执行财产后债权人怠于行权的举证与估值
  （第 698 条）均属外部事实与程序审查范围，不在本模块建模。
-/

namespace CnLaw.Semantics.SuretyshipContract

/-- 保证合同对保证方式的约定情形（第 686 条）。 -/
inductive GuaranteeModeClause where
  | noneOrUnclear
  | general
  | jointAndSeveral
  deriving Repr, DecidableEq

/-- 生效的法定保证方式（第 686 条第 1 款）。 -/
inductive GuaranteeMode where
  | general
  | jointAndSeveral
  deriving Repr, DecidableEq

/-- 《民法典》第 686 条保证方式推定规则。

> “第六百八十六条 保证的方式包括一般保证和连带责任保证。
> 当事人在保证合同中对保证方式没有约定或者约定不明确的，按照一般保证承担保证责任。”

未建模范围：当事人意思表示解释是否构成“约定不明确”由外部合同解释规则认定。
-/
def resolveGuaranteeMode (clause : GuaranteeModeClause) : GuaranteeMode :=
  match clause with
  | .noneOrUnclear => .general
  | .general => .general
  | .jointAndSeveral => .jointAndSeveral

/-- 《民法典》第 687 条第 2 款一般保证人先诉抗辩权的四项法定除外情形。 -/
structure Art687Exceptions where
  debtorMissingNoAssets : Bool
  bankruptcyAccepted : Bool
  assetsInsufficientProven : Bool
  writtenWaiver : Bool
  deriving Repr, DecidableEq

/-- 《民法典》第 687 条一般保证人先诉抗辩权判定。

> “第六百八十七条 ……一般保证的保证人在主合同纠纷未经审判或者仲裁，并就债务人财产依法强制执行
> 仍不能履行债务前，有权拒绝向债权人承担保证责任，但是有下列情形之一的除外：
> （一）债务人下落不明，且无财产可供执行；
> （二）人民法院已经受理债务人破产案件；
> （三）债权人有证据证明债务人的财产不足以履行全部债务或者丧失履行债务能力；
> （四）保证人书面表示放弃本款规定的权利。”

未建模范围：是否已“依法强制执行仍不能履行”及第（三）项举证充分性属外部执行/证据认定。
-/
def hasDefenseOfPriorExecution (mode : GuaranteeMode) (trialAndExecutionFailed : Bool)
    (exc : Art687Exceptions) : Bool :=
  match mode with
  | .jointAndSeveral => false
  | .general =>
      !trialAndExecutionFailed &&
      !exc.debtorMissingNoAssets &&
      !exc.bankruptcyAccepted &&
      !exc.assetsInsufficientProven &&
      !exc.writtenWaiver

/-- 保证期间约定条款类型（第 692 条第 2 款、《担保制度解释》第 32 条）。 -/
inductive GuaranteePeriodClause where
  | noneOrUnclear
  | untilPaidOff
  | agreedEndDay (endDay : Nat)
  deriving Repr, DecidableEq

/-- 《民法典》第 692 条第 2 款及《担保制度解释》第 32 条保证期间届满日计算（6 个月按 180 日平年整日近似）。

> “第六百九十二条 ……债权人与保证人可以约定保证期间，但是约定的保证期间早于主债务履行期限或者
> 与主债务履行期限同时届满的，视为没有约定；没有约定或者约定不明确的，保证期间为主债务履行期限
> 届满之日起六个月。”
> “第三十二条 保证合同约定保证人承担保证责任直至主债务本息还清时为止等类似内容的，视为约定不明，
> 保证期间为主债务履行期限届满之日起六个月。”

建模边界：`dueDay : Option Nat` 为 `none` 时表示主债务履行期限尚未确定（待宽限期届满确定），返回 `none`。
-/
def effectiveGuaranteePeriodEnd (dueDay : Option Nat) (clause : GuaranteePeriodClause) :
    Option Nat :=
  match dueDay with
  | none => none
  | some due =>
      match clause with
      | .noneOrUnclear => some (due + 180)
      | .untilPaidOff => some (due + 180)
      | .agreedEndDay d =>
          if d ≤ due then some (due + 180) else some d

/-- 保证期间核验与保证债务诉讼时效起算状态（第 693–694 条）。 -/
inductive SuretyPeriodStatus where
  | pendingDueDay
  | active (limitationStartDay : Option Nat)
  | extinguished
  deriving Repr, DecidableEq

/-- 《民法典》第 693–694 条保证期间双分支行权与保证债务诉讼时效起算。

> “第六百九十三条 一般保证的债权人未在保证期间对债务人提起诉讼或者申请仲裁的，保证人不再承担保证责任。
> 连带责任保证的债权人未在保证期间请求保证人承担保证责任的，保证人不再承担保证责任。”
> “第六百九十四条 一般保证的债权人在保证期间届满前对债务人提起诉讼或者申请仲裁的，从保证人拒绝承担
> 保证责任的权利消灭之日起，开始计算保证债务的诉讼时效。
> 连带责任保证的债权人在保证期间届满前请求保证人承担保证责任的，从债权人请求保证人承担保证责任之日起，
> 开始计算保证债务的诉讼时效。”

建模边界：所有时间点均为 `Option Nat`，覆盖未确定履行期与未行权（`none`）分支；保证期间不发生中止、中断和延长。
-/
def evaluateGuaranteePeriod (mode : GuaranteeMode) (dueDay : Option Nat)
    (clause : GuaranteePeriodClause) (lawsuitOrArbDay : Option Nat)
    (demandDay : Option Nat) (defenseExtinguishedDay : Option Nat) : SuretyPeriodStatus :=
  match effectiveGuaranteePeriodEnd dueDay clause with
  | none => .pendingDueDay
  | some endDay =>
      match mode with
      | .general =>
          match lawsuitOrArbDay with
          | some actDay =>
              if actDay ≤ endDay then .active defenseExtinguishedDay else .extinguished
          | none => .extinguished
      | .jointAndSeveral =>
          match demandDay with
          | some reqDay =>
              if reqDay ≤ endDay then .active (some reqDay) else .extinguished
          | none => .extinguished

/-- 《民法典》第 695 条与第 697 条主合同内容变更、债务转移与第三人加入债务后的保证责任基数（单位：分）。

> “第六百九十五条 债权人和债务人未经保证人书面同意，协商变更主债权债务合同内容，减轻债务的，
> 保证人仍对变更后的债务承担保证责任；加重债务的，保证人对加重的部分不承担保证责任。”
> “第六百九十七条 债权人未经保证人书面同意，允许债务人转移全部或者部分债务，保证人对未经其同意
> 转移的债务不再承担保证责任，但是债权人和保证人另有约定的除外。
> 第三人加入债务的，保证人的保证责任不受影响。”

未建模范围：主合同履行期限变更对保证期间之影响（第 695 条第 2 款）及债权转让通知效力（第 696 条）另由对应规则审查。
-/
def evaluateMainContractChange (originalDebtFen newDebtFen : Nat) (writtenConsent : Bool)
    (transferredDebtFen : Nat) (transferConsent : Bool) (transferOverrideAgreement : Bool)
    (_thirdPartyJoined : Bool) : Nat :=
  let afterContentChange :=
    if writtenConsent then newDebtFen else min originalDebtFen newDebtFen
  if transferConsent || transferOverrideAgreement then
    afterContentChange
  else
    afterContentChange - transferredDebtFen

/-- 《民法典》第 690 条最高额保证的最高债权额限度截断（单位：分）。

> “第六百九十条 保证人与债权人可以协商订立最高额保证的合同，约定在最高债权额限度内就一定期间
> 连续发生的债权提供保证。最高额保证除适用本章规定外，参照适用本法第二编最高额抵押权的有关规定。”

未建模范围：最高额债权确定事由参照适用物权编最高额抵押权（见 `SecurityLiquidationAndLimits.lean` 第 423 条）。
-/
def maxAmountSuretyCap (accumulatedClaimFen maxAmountFen : Nat) : Nat :=
  min accumulatedClaimFen maxAmountFen

/-- 《民法典》第 699、701、702 条共同保证份额限制与保证人援引债务人抗辩/抵销/撤销拒绝权（单位：分）。

> “第六百九十九条 同一债务有两个以上保证人的，保证人应当按照保证合同约定的保证份额，承担保证责任；
> 没有约定保证份额的，债权人可以请求任何一个保证人在其保证范围内承担保证责任。”
> “第七百零一条 保证人可以主张债务人对债权人的抗辩。债务人放弃抗辩的，保证人仍有权向债权人主张抗辩。”
> “第七百零二条 债务人对债权人享有抵销权或者撤销权的，保证人可以在相应范围内拒绝承担保证责任。”

建模边界：`agreedShareFen : Option Nat` 为 `none` 时表示未约定保证份额，债权人可请求该保证人承担全部债务。
-/
def evaluateCoSuretyAndDefenses (totalDebtFen : Nat) (agreedShareFen : Option Nat)
    (debtorDefenseValid : Bool) (_debtorWaivedDefense : Bool)
    (debtorSetoffOrRescissionFen : Nat) : Nat :=
  let shareBase :=
    match agreedShareFen with
    | some s => min totalDebtFen s
    | none => totalDebtFen
  if debtorDefenseValid then
    0
  else
    shareBase - debtorSetoffOrRescissionFen

/-! ### 公开核验定理（10 条） -/

/-- 第 686 条：无约定或约定不明时，法定推定为一般保证。 -/
theorem art686_default_mode_is_general :
    resolveGuaranteeMode .noneOrUnclear = .general := rfl

/-- 第 687 条具体边界锚：一般保证先诉抗辩权、四项法定除外及连带保证不享有先诉抗辩权。 -/
theorem art687_prior_execution_defense_and_exceptions_concrete :
    let noExc : Art687Exceptions := ⟨false, false, false, false⟩
    hasDefenseOfPriorExecution .general false noExc = true ∧
    hasDefenseOfPriorExecution .general true noExc = false ∧
    hasDefenseOfPriorExecution .general false { noExc with debtorMissingNoAssets := true } = false ∧
    hasDefenseOfPriorExecution .general false { noExc with bankruptcyAccepted := true } = false ∧
    hasDefenseOfPriorExecution .general false { noExc with assetsInsufficientProven := true } = false ∧
    hasDefenseOfPriorExecution .general false { noExc with writtenWaiver := true } = false ∧
    hasDefenseOfPriorExecution .jointAndSeveral false noExc = false := by
  decide

/-- 《担保制度解释》第 32 条：约定“直至主债务本息还清时为止”视为约定不明，按届满日起 180 日（6 个月）计。 -/
theorem interp32_until_paid_off_falls_back_180 (due : Nat) :
    effectiveGuaranteePeriodEnd (some due) .untilPaidOff = some (due + 180) := rfl

/-- 第 692 条第 2 款：约定保证期间早于或等于主债务履行期届满日的，重置为 180 日；履行期为 `none` 时返回 `none`。 -/
theorem art692_early_agreed_resets_to_180_and_none_due (due d : Nat) (clause : GuaranteePeriodClause) :
    (d ≤ due → effectiveGuaranteePeriodEnd (some due) (.agreedEndDay d) = some (due + 180)) ∧
    effectiveGuaranteePeriodEnd none clause = none := by
  constructor
  · intro h
    simp [effectiveGuaranteePeriodEnd, h]
  · rfl

/-- 第 692–694 条具体数字锚：180 日断崖（第 280 日有效 vs 第 281 日消灭）、行权方式错配消灭及诉讼时效起算双分支。 -/
theorem art692_art693_180day_cliff_and_dual_branch_concrete :
    evaluateGuaranteePeriod .general (some 100) .untilPaidOff (some 280) none (some 350) = .active (some 350) ∧
    evaluateGuaranteePeriod .general (some 100) .untilPaidOff (some 281) none (some 350) = .extinguished ∧
    evaluateGuaranteePeriod .general (some 100) .untilPaidOff none (some 200) (some 350) = .extinguished ∧
    evaluateGuaranteePeriod .jointAndSeveral (some 100) .noneOrUnclear none (some 280) none = .active (some 280) ∧
    evaluateGuaranteePeriod .jointAndSeveral (some 100) .noneOrUnclear none (some 281) none = .extinguished ∧
    evaluateGuaranteePeriod .jointAndSeveral (some 100) .noneOrUnclear (some 200) none none = .extinguished ∧
    evaluateGuaranteePeriod .general none .noneOrUnclear (some 200) (some 200) (some 300) = .pendingDueDay := by
  decide

/-- 第 693 条全称定理：确定主债务履行期后，若债权人既未诉仲也未请求（双 `none`），无论一般或连带保证均消灭。 -/
theorem art693_unclaimed_always_extinguishes (mode : GuaranteeMode) (due : Nat)
    (clause : GuaranteePeriodClause) (defDay : Option Nat) :
    evaluateGuaranteePeriod mode (some due) clause none none defDay = .extinguished := by
  cases clause with
  | noneOrUnclear =>
      cases mode <;> rfl
  | untilPaidOff =>
      cases mode <;> rfl
  | agreedEndDay d =>
      by_cases h : d ≤ due <;> simp [evaluateGuaranteePeriod, effectiveGuaranteePeriodEnd, h] <;> cases mode <;> rfl

/-- 第 695 条第 1 款全称定理：未经保证人书面同意变更主合同内容时，加重部分不担责、减轻部分自动惠及保证人。 -/
theorem art695_unconsented_increase_capped_reduction_passes (orig newD : Nat) (joined : Bool) :
    (orig ≤ newD → evaluateMainContractChange orig newD false 0 true false joined = orig) ∧
    (newD ≤ orig → evaluateMainContractChange orig newD false 0 true false joined = newD) := by
  constructor <;> intro h <;> simp [evaluateMainContractChange, h]

/-- 第 697 条全称定理：未经同意且无另有约定时，全部转移的债务保证人不再担责；第三人加入债务不影响保证责任。 -/
theorem art697_unconsented_transfer_released_joinder_unaffected (orig newD trans : Nat)
    (wc tc ov : Bool) :
    evaluateMainContractChange orig orig false orig false false false = 0 ∧
    evaluateMainContractChange orig newD wc trans tc ov true =
      evaluateMainContractChange orig newD wc trans tc ov false := by
  constructor
  · simp [evaluateMainContractChange]
  · rfl

/-- 第 690 条全称定理：最高额保证责任既不超过实际累计债权额，也不超过约定的最高债权额限度。 -/
theorem art690_max_amount_never_exceeds_cap (acc cap : Nat) :
    maxAmountSuretyCap acc cap ≤ cap ∧ maxAmountSuretyCap acc cap ≤ acc := by
  exact ⟨Nat.min_le_right acc cap, Nat.min_le_left acc cap⟩

/-- 第 699、701、702 条综合定理：债务人放弃抗辩不影响保证人援引归零；抵销/撤销权扣减责任；有/无份额约定分流。 -/
theorem art699_701_702_defenses_and_cosurety_concrete (total setoff : Nat) (share : Option Nat)
    (waived : Bool) :
    evaluateCoSuretyAndDefenses total share true waived setoff = 0 ∧
    evaluateCoSuretyAndDefenses 1_000_000 (some 400_000) false false 100_000 = 300_000 ∧
    evaluateCoSuretyAndDefenses 1_000_000 none false false 100_000 = 900_000 := by
  refine ⟨?_, by decide, by decide⟩
  simp [evaluateCoSuretyAndDefenses]

end CnLaw.Semantics.SuretyshipContract
