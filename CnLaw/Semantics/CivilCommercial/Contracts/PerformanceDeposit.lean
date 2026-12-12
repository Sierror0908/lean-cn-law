import Init

/-!
# 《民法典》合同编提存制度核验（第 570–574 条）

本模块基于仓库已收录的 `corpus/civil_code_contracts.md`（第 570 条至第 574 条），对《中华人民共和国民法典》合同编提存制度
进行 Lean 4 正面核验。提存是债务人难以履行债务时以交付提存部门消灭债之关系的法定替代路径：第 570 条规定可以提存的法定情形，
以及标的物不适于提存或者提存费用过高时拍卖、变卖标的物并提存所得价款的例外；第 571 条规定提存自交付提存部门时成立，并赋予
提存范围内已经交付标的物的法律拟制；第 572 条课以债务人提存后的及时通知义务；第 573 条将毁损、灭失的风险、孳息与提存费用
在提存成立后转由债权人承担；第 574 条确认债权人随时领取原则、债权人对债务人负有到期债务且未履行亦未提供担保时提存部门的
拒绝领取义务，以及领取权五年不行使而消灭、提存物扣除提存费用后归国家所有与债务人例外取回规则。

## 建模口径与未建模范围声明
- 期间口径：第 574 条第 2 款五年领取权期间自提存之日起算，依《民法典》第 201 条第 1 款开始的当日不计入、自次日起算并按
  闭区间算至届满日。本模块以日序数承载：提存日为第 `D` 日时，五年按 `1826` 日建模（`5 × 365 + 1` 平年整日加一闰日容许，
  与 `CnLaw/Semantics/CivilCommercial/Company/CompanyForfeitureLifecycle.lean` 第 47 条五年口径一致）：领取权在第 `D + 1826` 日（含）之前存续，
  自第 `D + 1827` 日起消灭。该平年整日近似系显式声明的建模口径，不替代具体个案的闰年与自然年日历核算；
  `CnLaw/Semantics/CreditorRevocation.lean` 第 541 条采用 `1825` 日系其自身条文的独立近似，两者互不通用。
- 通知分支口径：第 572 条正文仅规定及时通知义务；无法通知时以适当方式公告的分支系认领任务书给出的核验口径，其规范文本
  （提存公证规则等提存实务规范）未收录于 `corpus/`，本模块以 `unableToNotify`、`announcedProperly` 布尔参数承载，
  如实声明为建模扩展，不作为第 572 条原文引用。
- 第 574 条第 1 款提存部门拒绝领取以债务人提出要求为程序前提；该程序事实是否发生属外部认定，本模块刻画债权人处于拒绝情形
  （对债务人负有到期债务且未履行、未提供担保）时提存部门应当拒绝领取的实体规则边界。
- 第 570 条第 2 款拍卖、变卖的依法程序与价款提存的实际情况以 `proceeds` 参数承载：`none` 表示债务人虽经拍卖、变卖但未将
  所得价款交付提存部门，此时不发生价款提存；标的物适于提存且提存费用不高时本参数恒为 `none`（此时应径行提存标的物）。
- 怠于通知的损害赔偿数额、提存费用具体数额与扣缴、提存物归国家所有后的移交程序、提存部门内部程序规则均属外部范围，
  不在本模块建模；金额统一以非负整数元（`Nat`）计量。

## 定理分层声明（反空洞锚定理 vs 接口与边界规格定理）
- **反空洞锚定理（模型定义若出错则必然编译失败）**：
  1. `art570_five_scenarios_all_branches_concrete`（`decide` 枚举锚 #1：第 570 条第 1 款情形（一）至（四）与难以履行
     债务门槛的真值组合双向边界）；
  2. `art570_proceeds_deposit_branches_concrete`（`decide` 数字锚：第 570 条第 2 款价款提存与未提存 `none` 分支）；
  3. `art571_establishment_switch_concrete`（`decide` 时点锚：交付第 10 日时第 9 日视为交付未生效、第 10 日起生效，
     未交付恒不成立、不发生视为交付）；
  4. `art572_notice_duty_all_branches_concrete`（`decide` 枚举锚 #2：第 572 条通知义务八种真值组合全分支）；
  5. `art573_risk_switch_concrete`（`decide` 时点锚：毁损灭失风险承担主体在交付提存部门之日前后切换）；
  6. `art574_refusal_cliff_concrete`（`decide` 枚举锚 #3：拒绝领取规则四象限）；
  7. `art574_five_year_cliff_concrete`（`decide` 数字锚 #4：提存日后第 1826 日领取权存续、第 1827 日消灭的双向悬崖）；
  8. `art574_withdraw_window_refusal_concrete`（`decide` 组合锚：领取资格 = 期间存续 ∧ 非拒绝情形）；
  9. `art574_debtor_retrieval_concrete`（`decide` 枚举锚 #5：债务人取回权四象限）。
- **接口与边界规格定理**：
  `art570_may_deposit_iff_ground_and_difficulty`、`art570_proceeds_follows_auction_ground_iff`、
  `art571_deemed_delivery_iff_after_establishment`、`art572_notice_duty_iff`、
  `art573_risk_bearer_flips_exactly_at_establishment`、`art573_risk_bearer_switch_at_delivery_day`、
  `art573_fruits_fees_risk_burden_switch_iff`、`art574_refusal_rule_iff`、`art574_claim_window_iff`、
  `art574_state_ownership_iff`、`art574_debtor_retrieval_iff`。
-/

namespace CnLaw.Semantics.PerformanceDeposit

/-- 第 570 条第 1 款提存情形输入：（一）至（四）项法定情形与难以履行债务的门槛布尔。 -/
structure DepositGrounds where
  creditorRefusesWithoutReason : Bool
  creditorMissing : Bool
  creditorDeceasedOrIncapacitated : Bool
  otherLawGrounds : Bool
  hardToPerform : Bool
  deriving Repr, DecidableEq

/-- 《民法典》第 570 条第 1 款规定：“有下列情形之一，难以履行债务的，债务人可以将标的物提存：”其四项法定情形为：
“（一）债权人无正当理由拒绝受领；”
“（二）债权人下落不明；”
“（三）债权人死亡未确定继承人、遗产管理人，或者丧失民事行为能力未确定监护人；”
“（四）法律规定的其他情形。”
任一法定情形成立且难以履行债务的，债务人可以将标的物提存。 -/
def mayDeposit (g : DepositGrounds) : Bool :=
  (g.creditorRefusesWithoutReason || g.creditorMissing ||
      g.creditorDeceasedOrIncapacitated || g.otherLawGrounds) && g.hardToPerform

/-- 第 570 条第 2 款拍卖、变卖与价款提存输入：标的物适提性、费用高低的布尔及所得价款是否提存（`none` 表示未提存价款）。 -/
structure AuctionSaleDeposit where
  unsuitableForDeposit : Bool
  depositFeeTooHigh : Bool
  proceeds : Option Nat
  deriving Repr, DecidableEq

/-- 《民法典》第 570 条第 2 款规定：
“标的物不适于提存或者提存费用过高的，债务人依法可以拍卖或者变卖标的物，提存所得的价款。”
标的物不适于提存或者提存费用过高的，债务人依法可以拍卖或者变卖标的物并提存所得价款；提存的价款即拍卖、变卖所得价款。 -/
def proceedsDeposited (a : AuctionSaleDeposit) : Option Nat :=
  if a.unsuitableForDeposit || a.depositFeeTooHigh then a.proceeds else none

/-- 第 571 条第 1 款交付提存部门输入：标的物或者拍卖、变卖所得价款是否已交付提存部门及交付之日（日序数）。 -/
structure DeliveryToOffice where
  delivered : Bool
  deliveryDay : Nat
  deriving Repr, DecidableEq

/-- 《民法典》第 571 条第 1 款规定：
“债务人将标的物或者将标的物依法拍卖、变卖所得价款交付提存部门时，提存成立。”
已交付提存部门的，提存自交付之日 `t` 成立；未交付提存部门的，提存不成立（`none`）。 -/
def depositEstablishedDay (d : DeliveryToOffice) : Option Nat :=
  if d.delivered then some d.deliveryDay else none

/-- 《民法典》第 571 条第 2 款规定：
“提存成立的，视为债务人在其提存范围内已经交付标的物。”
视为交付的清偿拟制自提存成立之日（交付提存部门之日）起发生；提存未成立的，不发生视为交付效果。 -/
def deemedDeliveryEffective (d : DeliveryToOffice) (currentDay : Nat) : Bool :=
  d.delivered && decide (d.deliveryDay ≤ currentDay)

/-- 第 572 条通知义务输入：是否已及时通知债权人或者其继承人、遗产管理人、监护人、财产代管人，是否无法通知及是否已公告。 -/
structure NoticeDuty where
  timelyNotice : Bool
  unableToNotify : Bool
  announcedProperly : Bool
  deriving Repr, DecidableEq

/-- 《民法典》第 572 条规定：
“标的物提存后，债务人应当及时通知债权人或者债权人的继承人、遗产管理人、监护人、财产代管人。”
通知义务以及时通知履行；无法通知时以适当方式公告的分支系认领任务书给出的建模扩展（其规范文本未收录于 `corpus/`），
未及时通知且并非无法通知的，属怠于通知。 -/
def noticeDutyFulfilled (n : NoticeDuty) : Bool :=
  n.timelyNotice || (n.unableToNotify && n.announcedProperly)

/-- 第 572 条怠于通知判定：并非无法通知而未及时通知。怠于通知造成债权人损害的赔偿责任由外部衔接，本模块不建模赔偿数额。 -/
def noticeNeglect (n : NoticeDuty) : Bool :=
  !n.timelyNotice && !n.unableToNotify

/-- 第 573 条毁损、灭失风险与孳息、费用负担主体：提存成立前由债务人承担，提存成立后转由债权人承担。 -/
inductive Bearer where
  | debtor
  | creditor
  deriving Repr, DecidableEq

/-- 《民法典》第 573 条第 1 句规定：
“标的物提存后，毁损、灭失的风险由债权人承担。”
提存成立（交付提存部门）后毁损、灭失风险由债权人承担；提存成立前风险仍由债务人承担。 -/
def riskBearerAt (d : DeliveryToOffice) (currentDay : Nat) : Bearer :=
  if deemedDeliveryEffective d currentDay then Bearer.creditor else Bearer.debtor

/-- 《民法典》第 573 条第 2 句规定：
“提存期间，标的物的孳息归债权人所有。”
提存成立后标的物孳息归债权人所有；提存成立前孳息归属仍循原债务关系由债务人方面处理。 -/
def fruitsCreditorSide (d : DeliveryToOffice) (currentDay : Nat) : Bool :=
  deemedDeliveryEffective d currentDay

/-- 《民法典》第 573 条第 3 句规定：
“提存费用由债权人负担。”
提存成立后提存费用由债权人负担；提存成立前提存尚未发生，不产生该费用负担转移。 -/
def feesCreditorSide (d : DeliveryToOffice) (currentDay : Nat) : Bool :=
  deemedDeliveryEffective d currentDay

/-- 第 574 条第 1 款拒绝领取情形输入：债权人对债务人负有到期债务及其履行、担保状态。 -/
structure CreditorClaimInput where
  hasDueDebtToDebtor : Bool
  dueDebtFulfilled : Bool
  dueDebtSecured : Bool
  deriving Repr, DecidableEq

/-- 《民法典》第 574 条第 1 款但书规定：
“但是，债权人对债务人负有到期债务的，在债权人未履行债务或者提供担保之前，提存部门根据债务人的要求应当拒绝其领取提存物。”
债权人对债务人负有到期债务且既未履行又未提供担保的，提存部门应当拒绝其领取提存物（债务人提出要求的程序前提属外部认定）。 -/
def depositOfficeMustRefuse (c : CreditorClaimInput) : Bool :=
  c.hasDueDebtToDebtor && !c.dueDebtFulfilled && !c.dueDebtSecured

/-- 《民法典》第 574 条第 1 款前句规定：
“债权人可以随时领取提存物。”
债权人未处于拒绝情形的，可以随时领取提存物。 -/
def creditorMayClaim (c : CreditorClaimInput) : Bool :=
  !depositOfficeMustRefuse c

/-- 《民法典》第 574 条第 2 款前句规定：
“债权人领取提存物的权利，自提存之日起五年内不行使而消灭，提存物扣除提存费用后归国家所有。”
期间口径：依第 201 条第 1 款自提存日次日起算、按闭区间算至届满日，五年按 `1826` 日平年整日加一闰日近似
（提存日为第 `D` 日时，第 `D + 1826` 日（含）前领取权存续，自第 `D + 1827` 日起消灭；近似口径已在模块头显式声明）。 -/
def claimRightAlive (depositDay currentDay : Nat) : Bool :=
  decide (currentDay ≤ depositDay + 1826)

/-- 第 574 条第 2 款提存物归属：领取权消灭后，提存物扣除提存费用后归国家所有。 -/
def depositGoesToState (depositDay currentDay : Nat) : Bool :=
  !claimRightAlive depositDay currentDay

/-- 第 574 条第 1、2 款领取资格合成：领取权存续且不处于拒绝情形的，债权人可以领取提存物。 -/
def creditorMayWithdraw (c : CreditorClaimInput) (depositDay currentDay : Nat) : Bool :=
  creditorMayClaim c && claimRightAlive depositDay currentDay

/-- 第 574 条第 2 款但书取回输入：债权人对债务人到期债务的履行状态、是否书面放弃领取权利及债务人是否已负担提存费用。 -/
structure DebtorRetrievalInput where
  hasDueDebtToDebtor : Bool
  dueDebtFulfilled : Bool
  writtenWaiver : Bool
  debtorPaidFees : Bool
  deriving Repr, DecidableEq

/-- 《民法典》第 574 条第 2 款但书规定：
“但是，债权人未履行对债务人的到期债务，或者债权人向提存部门书面表示放弃领取提存物权利的，债务人负担提存费用后有权取回提存物。”
债权人未履行对债务人的到期债务或者书面表示放弃领取权利的，债务人负担提存费用后有权取回提存物。 -/
def debtorMayRetrieve (e : DebtorRetrievalInput) : Bool :=
  ((e.hasDueDebtToDebtor && !e.dueDebtFulfilled) || e.writtenWaiver) && e.debtorPaidFees

/-- 反空洞锚定理（`decide` 枚举锚 #1）：第 570 条第 1 款情形（一）至（四）与难以履行债务门槛的真值组合双向边界。
任一法定情形成立且难以履行债务的可以提存；无任何法定情形或者虽有情由但并非难以履行债务的，不得提存。 -/
theorem art570_five_scenarios_all_branches_concrete :
    mayDeposit ⟨true, false, false, false, true⟩ = true ∧
    mayDeposit ⟨true, false, false, false, false⟩ = false ∧
    mayDeposit ⟨false, true, false, false, true⟩ = true ∧
    mayDeposit ⟨false, false, true, false, true⟩ = true ∧
    mayDeposit ⟨false, false, false, true, true⟩ = true ∧
    mayDeposit ⟨false, false, false, false, true⟩ = false ∧
    mayDeposit ⟨true, true, true, true, true⟩ = true ∧
    mayDeposit ⟨true, true, true, true, false⟩ = false := by
  decide

/-- 接口与边界规格定理：第 570 条第 1 款提存许可的充要条件为存在任一法定情形且难以履行债务。 -/
theorem art570_may_deposit_iff_ground_and_difficulty (g : DepositGrounds) :
    mayDeposit g = true ↔
      (g.creditorRefusesWithoutReason = true ∨ g.creditorMissing = true ∨
        g.creditorDeceasedOrIncapacitated = true ∨ g.otherLawGrounds = true) ∧
      g.hardToPerform = true := by
  cases g with
  | mk a b c d e => cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- 反空洞锚定理（`decide` 数字锚）：第 570 条第 2 款价款提存分支。不适于提存或者费用过高时提存所得价款；
两者均不成立时无价款提存；虽经拍卖、变卖但未提存价款（`none`）的，不发生价款提存。 -/
theorem art570_proceeds_deposit_branches_concrete :
    proceedsDeposited ⟨true, false, some 80000⟩ = some 80000 ∧
    proceedsDeposited ⟨false, true, some 50000⟩ = some 50000 ∧
    proceedsDeposited ⟨false, false, some 30000⟩ = none ∧
    proceedsDeposited ⟨true, true, none⟩ = none := by
  decide

/-- 接口与边界规格定理：第 570 条第 2 款价款提存的充要分支——适提性例外成立时提存所得价款，不成立时无价款提存。 -/
theorem art570_proceeds_follows_auction_ground_iff (a : AuctionSaleDeposit) :
    ((a.unsuitableForDeposit = true ∨ a.depositFeeTooHigh = true) →
        proceedsDeposited a = a.proceeds) ∧
    (a.unsuitableForDeposit = false ∧ a.depositFeeTooHigh = false) →
      proceedsDeposited a = none := by
  cases a with
  | mk u f p => cases u <;> cases f <;> simp [proceedsDeposited]

/-- 反空洞锚定理（`decide` 时点锚）：第 571 条提存成立时点与视为交付切换。
交付提存部门之日（第 10 日）提存成立；第 9 日视为交付尚未生效，自第 10 日起生效；未交付提存部门的提存不成立，
无论何时均不发生视为交付效果。 -/
theorem art571_establishment_switch_concrete :
    depositEstablishedDay ⟨true, 10⟩ = some 10 ∧
    depositEstablishedDay ⟨false, 10⟩ = none ∧
    deemedDeliveryEffective ⟨true, 10⟩ 9 = false ∧
    deemedDeliveryEffective ⟨true, 10⟩ 10 = true ∧
    deemedDeliveryEffective ⟨true, 10⟩ 2000 = true ∧
    deemedDeliveryEffective ⟨false, 10⟩ 2000 = false := by
  decide

/-- 接口与边界规格定理：第 571 条第 2 款视为交付效果自提存成立之日起发生的充要刻画，及其以第 571 条第 1 款
提存成立为前提。 -/
theorem art571_deemed_delivery_iff_after_establishment (d : DeliveryToOffice) (currentDay : Nat) :
    (d.delivered = true →
        (deemedDeliveryEffective d currentDay = true ↔ currentDay ≥ d.deliveryDay)) ∧
    (d.delivered = false → deemedDeliveryEffective d currentDay = false) ∧
    (deemedDeliveryEffective d currentDay = true →
        depositEstablishedDay d = some d.deliveryDay) := by
  cases d with
  | mk del t =>
    cases del <;> simp [deemedDeliveryEffective, depositEstablishedDay]

/-- 反空洞锚定理（`decide` 枚举锚 #2）：第 572 条通知义务八种真值组合全分支。
已及时通知的义务履行；无法通知且已以适当方式公告的义务履行；无法通知而未公告或者能够通知而未及时通知的，义务未履行；
能够通知而未及时通知的属怠于通知。 -/
theorem art572_notice_duty_all_branches_concrete :
    noticeDutyFulfilled ⟨true, false, false⟩ = true ∧
    noticeDutyFulfilled ⟨true, true, false⟩ = true ∧
    noticeDutyFulfilled ⟨true, false, true⟩ = true ∧
    noticeDutyFulfilled ⟨true, true, true⟩ = true ∧
    noticeDutyFulfilled ⟨false, true, true⟩ = true ∧
    noticeDutyFulfilled ⟨false, true, false⟩ = false ∧
    noticeDutyFulfilled ⟨false, false, true⟩ = false ∧
    noticeDutyFulfilled ⟨false, false, false⟩ = false ∧
    noticeNeglect ⟨false, false, true⟩ = true ∧
    noticeNeglect ⟨false, true, false⟩ = false := by
  decide

/-- 接口与边界规格定理：第 572 条通知义务履行与怠于通知的充要刻画。 -/
theorem art572_notice_duty_iff (n : NoticeDuty) :
    (noticeDutyFulfilled n = true ↔
      (n.timelyNotice = true ∨ (n.unableToNotify = true ∧ n.announcedProperly = true))) ∧
    (noticeNeglect n = true ↔ (n.timelyNotice = false ∧ n.unableToNotify = false)) := by
  cases n with
  | mk a b c => cases a <;> cases b <;> cases c <;> decide

/-- 反空洞锚定理（`decide` 时点锚）：第 573 条毁损、灭失风险承担主体在提存成立之日（交付提存部门之日）前后切换。
已交付第 10 日的：第 9 日风险仍由债务人承担，自第 10 日起由债权人承担；未交付提存部门的提存不成立，
风险不发生转移。 -/
theorem art573_risk_switch_concrete :
    riskBearerAt ⟨true, 10⟩ 9 = Bearer.debtor ∧
    riskBearerAt ⟨true, 10⟩ 10 = Bearer.creditor ∧
    riskBearerAt ⟨true, 10⟩ 2000 = Bearer.creditor ∧
    riskBearerAt ⟨false, 10⟩ 2000 = Bearer.debtor := by
  decide

/-- 接口与边界规格定理：第 573 条风险承担主体恰在提存成立时切换（提存成立后由债权人承担，成立前由债务人承担）。 -/
theorem art573_risk_bearer_flips_exactly_at_establishment (d : DeliveryToOffice) (currentDay : Nat) :
    riskBearerAt d currentDay = Bearer.creditor ↔ deemedDeliveryEffective d currentDay = true := by
  cases hc : deemedDeliveryEffective d currentDay <;> simp [riskBearerAt, hc]

/-- 接口与边界规格定理：第 573 条风险承担主体切换以交付提存部门之日为界——已交付的自该日起由债权人承担，
未交付的提存不成立、风险恒由债务人承担。 -/
theorem art573_risk_bearer_switch_at_delivery_day (d : DeliveryToOffice) (currentDay : Nat) :
    (d.delivered = true →
        (riskBearerAt d currentDay = Bearer.creditor ↔ currentDay ≥ d.deliveryDay)) ∧
    (d.delivered = false → riskBearerAt d currentDay = Bearer.debtor) := by
  cases d with
  | mk del t =>
    cases del <;> simp [riskBearerAt, deemedDeliveryEffective]

/-- 接口与边界规格定理：第 573 条三项债权人负担效果（毁损灭失风险、孳息、提存费用）与提存成立同进退——
提存成立后均由债权人承担，提存未成立或者尚未成立的均不发生。 -/
theorem art573_fruits_fees_risk_burden_switch_iff (d : DeliveryToOffice) (currentDay : Nat) :
    (fruitsCreditorSide d currentDay = true ∧ feesCreditorSide d currentDay = true ∧
        riskBearerAt d currentDay = Bearer.creditor) ↔
    deemedDeliveryEffective d currentDay = true := by
  cases hc : deemedDeliveryEffective d currentDay <;>
    simp [fruitsCreditorSide, feesCreditorSide, riskBearerAt, hc]

/-- 接口与边界规格定理：第 574 条第 1 款拒绝领取的充要刻画——债权人对债务人负有到期债务且未履行、未提供担保时，
提存部门应当拒绝领取；反之债权人可以随时领取。 -/
theorem art574_refusal_rule_iff (c : CreditorClaimInput) :
    (depositOfficeMustRefuse c = true ↔
      (c.hasDueDebtToDebtor = true ∧ c.dueDebtFulfilled = false ∧ c.dueDebtSecured = false)) ∧
    (creditorMayClaim c = true ↔ depositOfficeMustRefuse c = false) := by
  cases c with
  | mk a b s => cases a <;> cases b <;> cases s <;> decide

/-- 反空洞锚定理（`decide` 枚举锚 #3）：第 574 条第 1 款拒绝领取四象限。
负有到期债务且未履行、未担保的应当拒绝领取；已履行或者已提供担保或者不负有到期债务的，债权人可以随时领取。 -/
theorem art574_refusal_cliff_concrete :
    depositOfficeMustRefuse ⟨true, false, false⟩ = true ∧
    creditorMayClaim ⟨true, false, false⟩ = false ∧
    creditorMayClaim ⟨true, true, false⟩ = true ∧
    creditorMayClaim ⟨true, false, true⟩ = true ∧
    creditorMayClaim ⟨false, false, false⟩ = true := by
  decide

/-- 反空洞锚定理（`decide` 数字锚 #4）：第 574 条第 2 款五年领取权悬崖（提存日第 0 日与第 100 日两套算例）。
第 1826 日（含）前领取权存续，自第 1827 日起消灭；五年按 `1826` 日平年整日加一闰日近似，已在模块头显式声明。 -/
theorem art574_five_year_cliff_concrete :
    claimRightAlive 0 0 = true ∧
    claimRightAlive 0 1825 = true ∧
    claimRightAlive 0 1826 = true ∧
    claimRightAlive 0 1827 = false ∧
    claimRightAlive 0 3000 = false ∧
    claimRightAlive 100 1926 = true ∧
    claimRightAlive 100 1927 = false := by
  decide

/-- 接口与边界规格定理：第 574 条第 2 款领取权存续的充要刻画——当前日在提存日加 `1826` 日（含）之前存续。 -/
theorem art574_claim_window_iff (depositDay currentDay : Nat) :
    claimRightAlive depositDay currentDay = true ↔ currentDay ≤ depositDay + 1826 := by
  simp [claimRightAlive]

/-- 接口与边界规格定理：第 574 条第 2 款提存物归国家所有的充要刻画——领取权消灭（自提存日加 `1827` 日起）后，
提存物扣除提存费用后归国家所有。 -/
theorem art574_state_ownership_iff (depositDay currentDay : Nat) :
    depositGoesToState depositDay currentDay = true ↔ depositDay + 1826 < currentDay := by
  simp [depositGoesToState, claimRightAlive]

/-- 反空洞锚定理（`decide` 组合锚）：第 574 条第 1、2 款领取资格合成双向边界。
不处于拒绝情形且领取权存续的可以领取提存物；处于拒绝情形或者领取权已消灭的均不得领取。 -/
theorem art574_withdraw_window_refusal_concrete :
    creditorMayWithdraw ⟨false, false, false⟩ 0 1826 = true ∧
    creditorMayWithdraw ⟨true, false, false⟩ 0 1826 = false ∧
    creditorMayWithdraw ⟨false, false, false⟩ 0 1827 = false ∧
    creditorMayWithdraw ⟨false, false, false⟩ 100 1926 = true ∧
    creditorMayWithdraw ⟨false, false, false⟩ 100 1927 = false := by
  decide

/-- 接口与边界规格定理：第 574 条第 2 款但书债务人取回权的充要刻画——债权人未履行对债务人的到期债务或者
书面表示放弃领取权利，且债务人已负担提存费用的，债务人有权取回提存物。 -/
theorem art574_debtor_retrieval_iff (e : DebtorRetrievalInput) :
    debtorMayRetrieve e = true ↔
      ((e.hasDueDebtToDebtor = true ∧ e.dueDebtFulfilled = false) ∨ e.writtenWaiver = true) ∧
        e.debtorPaidFees = true := by
  cases e with
  | mk a b w f => cases a <;> cases b <;> cases w <;> cases f <;> decide

/-- 反空洞锚定理（`decide` 枚举锚 #5）：第 574 条第 2 款但书取回四象限。
债权人未履行到期债务且债务人已负担费用的可以取回；书面放弃领取权利且债务人已负担费用的可以取回；
未负担提存费用或者既未违约亦未放弃的，债务人无权取回。 -/
theorem art574_debtor_retrieval_concrete :
    debtorMayRetrieve ⟨true, false, false, true⟩ = true ∧
    debtorMayRetrieve ⟨false, true, true, true⟩ = true ∧
    debtorMayRetrieve ⟨false, true, true, false⟩ = false ∧
    debtorMayRetrieve ⟨false, true, false, true⟩ = false ∧
    debtorMayRetrieve ⟨true, false, false, false⟩ = false := by
  decide

end CnLaw.Semantics.PerformanceDeposit
