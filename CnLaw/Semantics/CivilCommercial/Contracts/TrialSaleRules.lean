import Init

/-!
# CnLaw.Semantics.TrialSaleRules — 《民法典》试用买卖视为购买、使用费与试用期风险语义建模与守恒证明

版本与口径：本模块依据《民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）合同编买卖合同章
第六百三十八条至第六百四十条（语料 `corpus/civil_code_contracts.md` 第 663–669 行），对试用买卖买受人的
购买与拒绝选择权、试用期限届满未作表示视为购买、试用期内支付部分价款或处分行为视为同意购买、标的物使用费
无约定或约定不明确的请求权排除以及试用期内毁损灭失风险归属进行 Lean 4 正面核验。语料汉字条号在本模块注释中
以阿拉伯数字第 638–640 条简称指代。

计量口径：统一以分（fen）为货币计量单位（1 元 = 100 分）；日期以日序号自然数表示；评估日、标的物毁损灭失
发生日及使用费请求数额均以 `Option Nat` 承载（`none` 表示未核定、未发生或无权请求，不静默归零）。期间口径与
`CivilTimeLimits.lean` 一致（第 201 条次日起算、闭区间）：试用起算日 `trialStartDay` 当日不计入，试用期
`trialDurationDays` 日对应第 `trialStartDay + 1` 日至第 `trialStartDay + trialDurationDays` 日（含届满当日），
自第 `trialStartDay + trialDurationDays + 1` 日起试用期限届满。

1. **视为同意购买的四类明文行为与计数守恒**（第 638 条第 2 款）：“试用买卖的买受人在试用期内已经支付部分价款
   或者对标的物实施出卖、出租、设立担保物权等行为的，视为同意购买。”以 `DeemedPurchaseAct` 枚举四类明文行为，
   证明总数为 4 且编号覆盖 1 至 4（`art638_four_conducts_conserved`）；任意行为组合中已实施项数与未实施项数之和
   恒等于 4（`art638_conduct_partition_conserved`）；实施其中任意一项行为均视为同意购买
   （`art638_each_deemed_conduct_triggers_purchase`）。

2. **试用期内选择权与期满沉默视为购买**（第 638 条第 1 款）：“试用买卖的买受人在试用期内可以购买标的物，
   也可以拒绝购买。试用期限届满，买受人对是否购买标的物未作表示的，视为购买。”经证明：评估日缺失（`none`）时
   返回 `none` 不静默推定（`art638_missing_eval_day_returns_none`）；试用期内明示购买则成立购买、明示拒绝且无
   视为同意购买行为则拒绝购买、未作表示且无视为同意购买行为则仍处于试用中（`art638_within_trial_express_purchase`、
   `art638_within_trial_express_refusal`、`art638_within_trial_silence_pending`）；试用期限届满后仍未作表示的，
   视为购买（`art638_after_expiry_silence_deemed_purchase`）。

3. **标的物使用费的明确约定要件**（第 639 条）：“试用买卖的当事人对标的物使用费没有约定或者约定不明确的，
   出卖人无权请求买受人支付。”经证明：没有约定或约定不明确时，出卖人无权请求支付且可请求数额返回 `none`
   （`art639_no_agreement_bars_usage_fee`、`art639_unclear_agreement_bars_usage_fee`）；有明确约定时，
   出卖人有权请求并原样保留约定数额（`art639_clear_agreement_preserves_usage_fee`）。

4. **试用期内毁损灭失风险归属与损失守恒**（第 640 条）：“标的物在试用期内毁损、灭失的风险由出卖人承担。”
   经证明：毁损灭失发生日为 `none` 时返回 `none`（`art640_missing_loss_day_returns_none`）；发生于试用期内时
   风险由出卖人承担（`art640_within_trial_risk_on_seller`）；风险归属确定时，出卖人与买受人承担的损失之和恒等于
   标的物损失总额（`art640_trial_loss_conservation`）。

5. **具体算例**（第 638–640 条）：设第 100 日交付试用、试用期 30 日（第 101 日至第 130 日为试用期），
   买受人未作表示且无处分行为时，第 130 日仍处于试用中、第 131 日起视为购买；试用期内第 110 日支付部分价款、
   出租或设立担保物权的，均视为同意购买；评估日为 `none` 时返回 `none`（`art638_expiry_and_conduct_concrete`）。
   使用费方面，明确约定 2,000 元（200,000 分）时可请求 200,000 分，无约定或约定不明确时均返回 `none`；
   价值 50,000 元（5,000,000 分）的标的物在第 101 日与第 130 日毁损的，均由出卖人承担 5,000,000 分、买受人承担 0 分，
   发生日为 `none` 时返回 `none`（`art639_art640_usage_fee_and_risk_concrete`）。

建模边界：本模块不建模“约定不明确”能否通过合同解释补正、试用期内“等行为”的个案扩张认定、第 637 条未约定试用期限的
补缺规则，以及试用买卖成立购买后的所有权与风险衔接——上述裁量事实由审理者认定。与既有 `RetentionOfTitleSale.lean`
（第 641–643 条所有权保留买卖）、`InstallmentSaleTermination.lean`（第 634 条分期付款买卖）及同批
`RiskTransferDelivery`（第 604–607 条买卖合同一般风险转移，本模块第 640 条构成第 604 条“法律另有规定”的特别规则）
条文不重叠、分工互补。
-/

namespace CnLaw.Semantics.TrialSaleRules

/-! ## 一、视为同意购买的四类明文行为与计数守恒（第 638 条第 2 款） -/

/-- 第 638 条第 2 款：“试用买卖的买受人在试用期内已经支付部分价款或者对标的物实施出卖、出租、
设立担保物权等行为的，视为同意购买。” -/
inductive DeemedPurchaseAct where
  | paidPartialPrice
  | soldGoods
  | leasedGoods
  | createdSecurityInterest
  deriving Repr, DecidableEq

/-- 第 638 条第 2 款：四类明文视为同意购买行为的编号（1 至 4）。 -/
def deemedActNumber (a : DeemedPurchaseAct) : Nat :=
  match a with
  | .paidPartialPrice => 1
  | .soldGoods => 2
  | .leasedGoods => 3
  | .createdSecurityInterest => 4

/-- 第 638 条第 2 款：四类明文行为完整列表。 -/
def allDeemedActs : List DeemedPurchaseAct :=
  [ .paidPartialPrice
  , .soldGoods
  , .leasedGoods
  , .createdSecurityInterest
  ]

/-- 第 638 条第 2 款：四类明文视为同意购买行为总数为 4 且编号覆盖 1 至 4。 -/
theorem art638_four_conducts_conserved :
    allDeemedActs.length = 4 ∧
    allDeemedActs.map deemedActNumber = [1, 2, 3, 4] := by
  decide

/-- 第 638 条第 2 款：买受人在试用期内实施视为同意购买行为的状态记录。 -/
structure DeemedPurchaseConduct where
  paidPartialPrice : Bool
  soldGoods : Bool
  leasedGoods : Bool
  createdSecurityInterest : Bool
  otherDisposalAct : Bool
  deriving Repr, DecidableEq

/-- 第 638 条第 2 款：未实施任何视为同意购买行为的空记录。 -/
def noDeemedConduct : DeemedPurchaseConduct :=
  { paidPartialPrice := false
  , soldGoods := false
  , leasedGoods := false
  , createdSecurityInterest := false
  , otherDisposalAct := false
  }

/-- 第 638 条第 2 款：仅实施指定单一明文行为的记录。 -/
def singleDeemedConduct (a : DeemedPurchaseAct) : DeemedPurchaseConduct :=
  match a with
  | .paidPartialPrice => { noDeemedConduct with paidPartialPrice := true }
  | .soldGoods => { noDeemedConduct with soldGoods := true }
  | .leasedGoods => { noDeemedConduct with leasedGoods := true }
  | .createdSecurityInterest => { noDeemedConduct with createdSecurityInterest := true }

/-- 第 638 条第 2 款：判定买受人在试用期内是否实施了视为同意购买的行为。 -/
def hasDeemedPurchaseConduct (c : DeemedPurchaseConduct) : Bool :=
  c.paidPartialPrice || c.soldGoods || c.leasedGoods ||
    c.createdSecurityInterest || c.otherDisposalAct

/-- 辅助计数：将单项行为状态转为 1 或 0。 -/
def actFlagNat (b : Bool) : Nat :=
  if b then 1 else 0

/-- 第 638 条第 2 款：四类明文行为中已实施的项数（0 至 4）。 -/
def establishedConductCount (c : DeemedPurchaseConduct) : Nat :=
  actFlagNat c.paidPartialPrice + actFlagNat c.soldGoods +
    actFlagNat c.leasedGoods + actFlagNat c.createdSecurityInterest

/-- 第 638 条第 2 款：四类明文行为中未实施的项数（0 至 4）。 -/
def unestablishedConductCount (c : DeemedPurchaseConduct) : Nat :=
  actFlagNat (!c.paidPartialPrice) + actFlagNat (!c.soldGoods) +
    actFlagNat (!c.leasedGoods) + actFlagNat (!c.createdSecurityInterest)

/-- 第 638 条第 2 款守恒定理：任意行为组合下，四类明文行为已实施项数与未实施项数之和恒等于 4。 -/
theorem art638_conduct_partition_conserved (c : DeemedPurchaseConduct) :
    establishedConductCount c + unestablishedConductCount c = 4 := by
  obtain ⟨b1, b2, b3, b4, _⟩ := c
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl

/-! ## 二、试用期内选择权与期满沉默视为购买（第 638 条） -/

/-- 第 638 条第 1 款：买受人在试用期内对是否购买标的物的意思表示。 -/
inductive BuyerExpression where
  | expressedPurchase
  | expressedRefusal
  | noExpression
  deriving Repr, DecidableEq

/-- 第 638 条：试用买卖购买状态判定结果。 -/
inductive TrialPurchaseStatus where
  | purchased
  | refused
  | pendingTrial
  deriving Repr, DecidableEq

/-- 第 638–640 条：试用买卖案件输入——试用起算日（当日不计入）、试用期日数、评估日（`Option Nat`）、
买受人意思表示、试用期内视为同意购买行为记录以及标的物价值（单位：分）。 -/
structure TrialSaleCase where
  trialStartDay : Nat
  trialDurationDays : Nat
  evalDay : Option Nat
  buyerExpression : BuyerExpression
  trialConduct : DeemedPurchaseConduct
  goodsValueFen : Nat
  deriving Repr, DecidableEq

/-- 第 638 条（衔接总则编第 201 条）：试用期限届满当日（次日起算、闭区间）。 -/
def trialEndDay (c : TrialSaleCase) : Nat :=
  c.trialStartDay + c.trialDurationDays

/-- 第 638 条、第 640 条：判定某一日序号是否处于试用期内（第 `trialStartDay + 1` 日至届满当日）。 -/
def isWithinTrialPeriod (c : TrialSaleCase) (d : Nat) : Bool :=
  c.trialStartDay < d && d ≤ trialEndDay c

/-- 《民法典》第 638 条：判定试用买卖的购买状态；评估日为 `none` 时返回 `none`。 -/
def evalTrialPurchaseStatus (c : TrialSaleCase) : Option TrialPurchaseStatus :=
  match c.evalDay with
  | none => none
  | some d =>
    if hasDeemedPurchaseConduct c.trialConduct then
      some .purchased
    else
      match c.buyerExpression with
      | .expressedPurchase => some .purchased
      | .expressedRefusal => some .refused
      | .noExpression =>
        if trialEndDay c < d then some .purchased else some .pendingTrial

/-- 第 638 条：评估日缺失（`none`）时返回 `none`，不静默归零或推定购买。 -/
theorem art638_missing_eval_day_returns_none (c : TrialSaleCase)
    (h : c.evalDay = none) :
    evalTrialPurchaseStatus c = none := by
  simp [evalTrialPurchaseStatus, h]

/-- 第 638 条第 1 款：“试用买卖的买受人在试用期内可以购买标的物”——明示购买时成立购买。 -/
theorem art638_within_trial_express_purchase (c : TrialSaleCase) (d : Nat)
    (hDay : c.evalDay = some d)
    (hExpr : c.buyerExpression = .expressedPurchase) :
    evalTrialPurchaseStatus c = some .purchased := by
  cases hAct : hasDeemedPurchaseConduct c.trialConduct <;>
    simp [evalTrialPurchaseStatus, hDay, hAct, hExpr]

/-- 第 638 条第 1 款：“也可以拒绝购买”——买受人在试用期内明示拒绝且未实施视为同意购买行为时，
成立拒绝购买。 -/
theorem art638_within_trial_express_refusal (c : TrialSaleCase) (d : Nat)
    (hDay : c.evalDay = some d)
    (hNoAct : hasDeemedPurchaseConduct c.trialConduct = false)
    (hExpr : c.buyerExpression = .expressedRefusal) :
    evalTrialPurchaseStatus c = some .refused := by
  simp [evalTrialPurchaseStatus, hDay, hNoAct, hExpr]

/-- 第 638 条第 1 款：试用期限尚未届满、买受人未作表示且未实施视为同意购买行为时，仍处于试用中。 -/
theorem art638_within_trial_silence_pending (c : TrialSaleCase) (d : Nat)
    (hDay : c.evalDay = some d)
    (hNoAct : hasDeemedPurchaseConduct c.trialConduct = false)
    (hExpr : c.buyerExpression = .noExpression)
    (hNotExpired : d ≤ trialEndDay c) :
    evalTrialPurchaseStatus c = some .pendingTrial := by
  have hNotGt : ¬ (trialEndDay c < d) := by omega
  simp [evalTrialPurchaseStatus, hDay, hNoAct, hExpr, hNotGt]

/-- 第 638 条第 1 款：“试用期限届满，买受人对是否购买标的物未作表示的，视为购买。” -/
theorem art638_after_expiry_silence_deemed_purchase (c : TrialSaleCase) (d : Nat)
    (hDay : c.evalDay = some d)
    (hExpr : c.buyerExpression = .noExpression)
    (hExpired : trialEndDay c < d) :
    evalTrialPurchaseStatus c = some .purchased := by
  cases hAct : hasDeemedPurchaseConduct c.trialConduct <;>
    simp [evalTrialPurchaseStatus, hDay, hAct, hExpr, hExpired]

/-- 第 638 条第 2 款：支付部分价款、出卖、出租、设立担保物权四类行为中任实施一项，均视为同意购买。 -/
theorem art638_each_deemed_conduct_triggers_purchase (a : DeemedPurchaseAct)
    (startDay dur d val : Nat) (expr : BuyerExpression) :
    evalTrialPurchaseStatus
      { trialStartDay := startDay
      , trialDurationDays := dur
      , evalDay := some d
      , buyerExpression := expr
      , trialConduct := singleDeemedConduct a
      , goodsValueFen := val
      } = some .purchased := by
  cases a <;> rfl

/-! ## 三、试用买卖标的物使用费规则（第 639 条） -/

/-- 第 639 条：当事人对试用买卖标的物使用费的约定状态（有明确约定时以分计）。 -/
inductive UsageFeeAgreement where
  | clearAgreement (feeFen : Nat)
  | noAgreement
  | unclearAgreement
  deriving Repr, DecidableEq

/-- 《民法典》第 639 条：“试用买卖的当事人对标的物使用费没有约定或者约定不明确的，
出卖人无权请求买受人支付。” -/
def sellerCanClaimUsageFee (ag : UsageFeeAgreement) : Bool :=
  match ag with
  | .clearAgreement _ => true
  | .noAgreement => false
  | .unclearAgreement => false

/-- 第 639 条：出卖人可请求的标的物使用费数额（单位：分；无权请求时返回 `none`）。 -/
def claimableUsageFeeFen (ag : UsageFeeAgreement) : Option Nat :=
  match ag with
  | .clearAgreement fee => some fee
  | .noAgreement => none
  | .unclearAgreement => none

/-- 第 639 条：对标的物使用费没有约定的，出卖人无权请求支付且可请求数额为 `none`。 -/
theorem art639_no_agreement_bars_usage_fee :
    sellerCanClaimUsageFee .noAgreement = false ∧
    claimableUsageFeeFen .noAgreement = none := by
  decide

/-- 第 639 条：对标的物使用费约定不明确的，出卖人无权请求支付且可请求数额为 `none`。 -/
theorem art639_unclear_agreement_bars_usage_fee :
    sellerCanClaimUsageFee .unclearAgreement = false ∧
    claimableUsageFeeFen .unclearAgreement = none := by
  decide

/-- 第 639 条：对标的物使用费有明确约定时，出卖人有权请求支付并原样保留约定数额。 -/
theorem art639_clear_agreement_preserves_usage_fee (fee : Nat) :
    sellerCanClaimUsageFee (.clearAgreement fee) = true ∧
    claimableUsageFeeFen (.clearAgreement fee) = some fee := by
  simp [sellerCanClaimUsageFee, claimableUsageFeeFen]

/-! ## 四、试用期内标的物毁损、灭失风险归属与损失守恒（第 640 条） -/

/-- 第 640 条：试用买卖中标的物毁损、灭失的风险负担主体。 -/
inductive TrialRiskBearer where
  | seller
  | buyer
  deriving Repr, DecidableEq

/-- 《民法典》第 640 条：“标的物在试用期内毁损、灭失的风险由出卖人承担。”
毁损灭失发生日为 `none` 或处于试用期之外（非本条适用范围）时返回 `none`。 -/
def trialPeriodRiskBearer (c : TrialSaleCase) (lossDay : Option Nat) : Option TrialRiskBearer :=
  match lossDay with
  | none => none
  | some lDay =>
    if isWithinTrialPeriod c lDay then some .seller else none

/-- 第 640 条：出卖人在试用期内承担的标的物损失金额（单位：分）。 -/
def sellerTrialLossFen (c : TrialSaleCase) (lossDay : Option Nat) : Nat :=
  match trialPeriodRiskBearer c lossDay with
  | some .seller => c.goodsValueFen
  | _ => 0

/-- 第 640 条：买受人在试用期内承担的标的物损失金额（单位：分）。 -/
def buyerTrialLossFen (c : TrialSaleCase) (lossDay : Option Nat) : Nat :=
  match trialPeriodRiskBearer c lossDay with
  | some .buyer => c.goodsValueFen
  | _ => 0

/-- 第 640 条：毁损、灭失发生日缺失（`none`）时返回 `none`，不静默归零或推定。 -/
theorem art640_missing_loss_day_returns_none (c : TrialSaleCase) :
    trialPeriodRiskBearer c none = none := by
  rfl

/-- 第 640 条：“标的物在试用期内毁损、灭失的风险由出卖人承担。” -/
theorem art640_within_trial_risk_on_seller (c : TrialSaleCase) (lDay : Nat)
    (hStart : c.trialStartDay < lDay)
    (hEnd : lDay ≤ trialEndDay c) :
    trialPeriodRiskBearer c (some lDay) = some .seller := by
  simp [trialPeriodRiskBearer, isWithinTrialPeriod, hStart, hEnd]

/-- 第 640 条守恒定理：风险归属确定时，出卖人与买受人分担的损失之和恒等于标的物损失总额。 -/
theorem art640_trial_loss_conservation (c : TrialSaleCase) (lossDay : Option Nat)
    (b : TrialRiskBearer)
    (h : trialPeriodRiskBearer c lossDay = some b) :
    sellerTrialLossFen c lossDay + buyerTrialLossFen c lossDay = c.goodsValueFen := by
  cases b <;> simp [sellerTrialLossFen, buyerTrialLossFen, h]

/-! ## 五、具体算例核验（第 638–640 条） -/

/-- 第 638 条具体算例：第 100 日交付试用、试用期 30 日（第 101 日至第 130 日），
核验第 130 日未作表示仍处于试用中、第 131 日起视为购买，试用期内第 110 日支付部分价款、出租或
设立担保物权均视为同意购买，明示拒绝且无行为时拒绝购买，评估日为 `none` 时返回 `none`。 -/
theorem art638_expiry_and_conduct_concrete :
    let base : TrialSaleCase :=
      { trialStartDay := 100, trialDurationDays := 30, evalDay := some 130
      , buyerExpression := .noExpression, trialConduct := noDeemedConduct
      , goodsValueFen := 5000000 }
    evalTrialPurchaseStatus base = some .pendingTrial ∧
    evalTrialPurchaseStatus { base with evalDay := some 131 } = some .purchased ∧
    evalTrialPurchaseStatus { base with evalDay := some 110, trialConduct := singleDeemedConduct .paidPartialPrice } = some .purchased ∧
    evalTrialPurchaseStatus { base with evalDay := some 110, trialConduct := singleDeemedConduct .leasedGoods } = some .purchased ∧
    evalTrialPurchaseStatus { base with evalDay := some 110, trialConduct := singleDeemedConduct .createdSecurityInterest } = some .purchased ∧
    evalTrialPurchaseStatus { base with evalDay := some 110, buyerExpression := .expressedRefusal } = some .refused ∧
    evalTrialPurchaseStatus { base with evalDay := none } = none := by
  decide

/-- 第 639–640 条具体算例：使用费明确约定 2,000 元（200,000 分）时可请求 200,000 分，
无约定或约定不明确时均返回 `none`；价值 50,000 元（5,000,000 分）标的物在试用期第 101 日与第 130 日
毁损均由出卖人承担 5,000,000 分、买受人承担 0 分，发生日为 `none` 时返回 `none`。 -/
theorem art639_art640_usage_fee_and_risk_concrete :
    let base : TrialSaleCase :=
      { trialStartDay := 100, trialDurationDays := 30, evalDay := some 110
      , buyerExpression := .noExpression, trialConduct := noDeemedConduct
      , goodsValueFen := 5000000 }
    claimableUsageFeeFen (.clearAgreement 200000) = some 200000 ∧
    claimableUsageFeeFen .noAgreement = none ∧
    claimableUsageFeeFen .unclearAgreement = none ∧
    trialPeriodRiskBearer base (some 101) = some .seller ∧
    sellerTrialLossFen base (some 101) = 5000000 ∧
    buyerTrialLossFen base (some 101) = 0 ∧
    trialPeriodRiskBearer base (some 130) = some .seller ∧
    trialPeriodRiskBearer base none = none := by
  decide

/-- Main.lean 演示输出入口：展示第 638–640 条试用买卖视为购买、使用费与试用期风险算例。 -/
def demoOutput : IO Unit := do
  let base : TrialSaleCase :=
    { trialStartDay := 100, trialDurationDays := 30, evalDay := some 130
    , buyerExpression := .noExpression, trialConduct := noDeemedConduct
    , goodsValueFen := 5000000 }
  let afterExpiry := { base with evalDay := some 131 }
  let partialPay := { base with evalDay := some 110, trialConduct := singleDeemedConduct .paidPartialPrice }
  IO.println ""
  IO.println "《民法典》第638-640条试用买卖视为购买、使用费与试用期风险"
  IO.println s!"    - 试用期第101-130日未作表示: 第130日={repr (evalTrialPurchaseStatus base)} / 第131日={repr (evalTrialPurchaseStatus afterExpiry)}"
  IO.println s!"    - 试用期内支付部分价款: {repr (evalTrialPurchaseStatus partialPay)}"
  IO.println s!"    - 使用费(明确2000元/无约定/约定不明确): {repr (claimableUsageFeeFen (.clearAgreement 200000))} / {repr (claimableUsageFeeFen .noAgreement)} / {repr (claimableUsageFeeFen .unclearAgreement)}"
  IO.println s!"    - 试用期内(第101日)50000元标的物风险: {repr (trialPeriodRiskBearer base (some 101))} 承担(分)={sellerTrialLossFen base (some 101)}"

end CnLaw.Semantics.TrialSaleRules
