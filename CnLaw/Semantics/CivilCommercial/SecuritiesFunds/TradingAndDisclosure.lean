import CnLaw.Semantics.CivilCommercial.SecuritiesFunds.Common
import CnLaw.Semantics.CivilCommercial.SecuritiesFunds.InvestmentLimits

/-!
# 《中华人民共和国证券投资基金法》第六章与第七章 基金交易、申购赎回与信息披露（第 61–71、74–77 条）

正式法名：《中华人民共和国证券投资基金法》（2012 年修订，2015 年 4 月 24 日修正并施行，
法律编号 `cn_03_018`，版别键 `2015-04-24`）。
官方公开文本：https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_f70635e95c74402c878c9f9a0a362c16.html

## 模块范围与阅读导航
本模块完整建模第六章全部 **10 条**（第 61–70 条）与第七章未认领条款 **5 条**（第 71、74–77 条），
共 **15 条**（第 72、73 条由社区在途 PR 覆盖，本模块严格排除、零重叠）：
- 第 61–64 条：基金份额上市交易申请与协议、五项上市条件（合同期 ≥ 5 自然年、募集金额 ≥ 2 亿元 = `20_000_000_000` 分、持有人 ≥ 1000 人）、上市规则证监会批准、终止上市四类事由及报备；
- 第 65–69 条：开放式申赎登记主体、每工作日默认办理与合同另约按约履行及申购/赎回“成立 vs 生效”双阶段区分、按时付赎回款与三类法定例外及独立当日报备义务、依证监会配套口径核定合格资产与计算基数的流动性备付（衔接既有办法第 28 条模型）、申赎价格净值加减费用精确整数分公式；
- 第 70 条：基金份额净值计价错误立即纠正减损义务、误差达到净值 **0.5%**（精确交叉相乘 `200 * errorFen ≥ navFen` 且 `0 < navFen`）须公告并报备（附 `.unverified` 双候选解释精确刻画“达到”含端点与严格超过在 `200 * errorFen = navFen` 处分歧）及赔偿请求权；
- 第 71、74–77 条：资产组合投资义务（证监会另规除外）、信息披露真实准确完整、规定时间披露与查阅复制保障、十一类公开披露信息范围与五项信息披露禁止行为。
-/

namespace CnLaw.Semantics.CivilCommercial.SecuritiesInvestmentFundDisjoint.TradingAndDisclosure
open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.Interpretation CnLaw.LegalModel
open CnLaw.Semantics.CivilCommercial.SecuritiesInvestmentFundDisjoint

/-! ## 第 61–64 条 · 基金份额上市交易条件、规则批准与终止上市 -/

/-- 第 61 条上市交易申请、交易所审核同意与上市协议签订核验事实。 -/
@[legal_model] structure Art61Facts where
  managerAppliedToExchange : FactStatus
  exchangeLawfullyApproved : FactStatus
  listingAgreementSigned : FactStatus

@[legal_model] def art61ListingApplicationAndAgreement : LegalModel (Art61Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 61) "1"
      "申请基金份额上市交易，基金管理人应当向证券交易所提出申请，证券交易所依法审核同意的，双方应当签订上市协议。")
    "基金份额上市交易须经管理人向证券交易所提出申请、交易所依法审核同意并由双方签订上市协议。"
    "实体上市门槛见第 62 条。"
    (fun f => FactStatus.all
      [f.managerAppliedToExchange, f.exchangeLawfullyApproved, f.listingAgreementSigned])
    (externalFacts := ["管理人申请记录、交易所依法审核同意文件及双方签署之上市协议。"])

theorem art61_listing_application_iff (f : Art61Facts) :
    (art61ListingApplicationAndAgreement.expected f = .established ↔
      f.managerAppliedToExchange = .established ∧ f.exchangeLawfullyApproved = .established ∧
      f.listingAgreementSigned = .established) ∧
    (art61ListingApplicationAndAgreement.expected f = .negated ↔
      f.managerAppliedToExchange = .negated ∨ f.exchangeLawfullyApproved = .negated ∨
      f.listingAgreementSigned = .negated) := by
  simp [art61ListingApplicationAndAgreement, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg]

/-- 第 62 条上市交易五项条件核验事实（金额单位：人民币分；2 亿元 = 20_000_000_000 分）。 -/
@[legal_model] structure Art62Facts where
  raisingConformsToThisLaw : FactStatus
  contractStartDate : Ymd
  contractEndDate : Ymd
  raisedAmountFen : Nat
  unitHolderCount : Nat
  otherListingRuleConditionsMet : FactStatus

@[legal_model] def art62ListingConditions : LegalModel (Art62Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 62) "1"
      "基金份额上市交易，应当符合下列条件：\n\n（一）基金的募集符合本法规定；\n\n（二）基金合同期限为五年以上；\n\n（三）基金募集金额不低于二亿元人民币；\n\n（四）基金份额持有人不少于一千人；\n\n（五）基金份额上市交易规则规定的其他条件。")
    "基金份额上市须同时满足募集合法、合同期限 ≥ 5 自然年（`hasReachedCalendarYears` 精确核验）、募集金额 ≥ 2 亿元人民币（`20_000_000_000` 分）、持有人 ≥ 1000 人及上市规则其他条件全部五项。"
    "非法或倒序合同起止日期保持 `.undetermined`；“五年以上”“不低于二亿元”“不少于一千人”均含本数。"
    (fun f =>
      let termAtLeast5Years := fsOfOptionBool (hasReachedCalendarYears f.contractStartDate f.contractEndDate 5)
      let amountOk := FactStatus.ofBool (decide (20_000_000_000 ≤ f.raisedAmountFen))
      let holdersOk := FactStatus.ofBool (decide (1000 ≤ f.unitHolderCount))
      FactStatus.all
        [f.raisingConformsToThisLaw, termAtLeast5Years, amountOk, holdersOk,
         f.otherListingRuleConditionsMet])
    (externalFacts := ["募集程序合规性、基金合同起止日期、实际募集总金额、持有人户数及交易所上市规则其他条件。"])

theorem art62_listing_conditions_iff (f : Art62Facts) :
    (art62ListingConditions.expected f = .established ↔
      f.raisingConformsToThisLaw = .established ∧
      hasReachedCalendarYears f.contractStartDate f.contractEndDate 5 = some true ∧
      20_000_000_000 ≤ f.raisedAmountFen ∧
      1000 ≤ f.unitHolderCount ∧
      f.otherListingRuleConditionsMet = .established) ∧
    (art62ListingConditions.expected f = .negated ↔
      f.raisingConformsToThisLaw = .negated ∨
      hasReachedCalendarYears f.contractStartDate f.contractEndDate 5 = some false ∨
      f.raisedAmountFen < 20_000_000_000 ∨
      f.unitHolderCount < 1000 ∨
      f.otherListingRuleConditionsMet = .negated) := by
  simp only [art62ListingConditions, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_ofBool_est, fs_ofBool_neg,
    fsOfOptionBool_est, fsOfOptionBool_neg,
    decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_le]
  grind

/-- 第 63 条上市交易规则制定与证监会批准核验事实。 -/
@[legal_model] structure Art63Facts where
  formulatedByStockExchange : FactStatus
  approvedByCsrc : FactStatus

@[legal_model] def art63ListingRulesApproval : LegalModel (Art63Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 63) "1"
      "基金份额上市交易规则由证券交易所制定，报国务院证券监督管理机构批准。")
    "基金份额上市交易规则须由证券交易所制定并报国务院证券监督管理机构批准方具法定效力。"
    "未经证监会批准的交易所规则草案不满足本条要件。"
    (fun f => f.formulatedByStockExchange.and f.approvedByCsrc)
    (externalFacts := ["制定主体是否为证券交易所及是否取得证监会批准文件。"])

theorem art63_listing_rules_iff (f : Art63Facts) :
    (art63ListingRulesApproval.expected f = .established ↔
      f.formulatedByStockExchange = .established ∧ f.approvedByCsrc = .established) ∧
    (art63ListingRulesApproval.expected f = .negated ↔
      f.formulatedByStockExchange = .negated ∨ f.approvedByCsrc = .negated) := by
  simp [art63ListingRulesApproval, LegalModel.literal, fs_and_est, fs_and_neg]

/-- 第 64 条终止上市交易四类事由及交易所终止并报证监会备案核验事实。 -/
@[legal_model] structure Art64Facts where
  lostArt62Conditions : FactStatus
  contractTermExpired : FactStatus
  holderMeetingDecidedEarlyDelisting : FactStatus
  otherContractOrRuleCause : FactStatus
  exchangeTerminatedListing : FactStatus
  filedWithCsrc : FactStatus

/-- 第 64 条输出：是否触发终止上市法定事由、终止与备案程序是否合规。 -/
@[legal_model] structure Art64Outcome where
  delistingTriggered : FactStatus
  delistingProcedureCompliant : FactStatus

@[legal_model] def art64Delisting : LegalModel (Art64Facts → Art64Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 64) "1"
      "基金份额上市交易后，有下列情形之一的，由证券交易所终止其上市交易，并报国务院证券监督管理机构备案：\n\n（一）不再具备本法第六十二条规定的上市交易条件；\n\n（二）基金合同期限届满；\n\n（三）基金份额持有人大会决定提前终止上市交易；\n\n（四）基金合同约定的或者基金份额上市交易规则规定的终止上市交易的其他情形。")
    "四类情形具其一即触发终止上市交易，须由证券交易所终止其上市交易并报证监会备案。"
    "四类情形均不成立时不触发本条强制终止上市。"
    (fun f =>
      let triggered := fsAny
        [f.lostArt62Conditions, f.contractTermExpired,
         f.holderMeetingDecidedEarlyDelisting, f.otherContractOrRuleCause]
      { delistingTriggered := triggered
        delistingProcedureCompliant :=
          fsImplies triggered (f.exchangeTerminatedListing.and f.filedWithCsrc) })
    (externalFacts := ["四类终止上市事由核查记录、交易所终止决定及报证监会备案回执。"])

theorem art64_delisting_iff (f : Art64Facts) :
    ((art64Delisting.expected f).delistingTriggered = .established ↔
      f.lostArt62Conditions = .established ∨ f.contractTermExpired = .established ∨
      f.holderMeetingDecidedEarlyDelisting = .established ∨ f.otherContractOrRuleCause = .established) ∧
    ((art64Delisting.expected f).delistingTriggered = .negated ↔
      f.lostArt62Conditions = .negated ∧ f.contractTermExpired = .negated ∧
      f.holderMeetingDecidedEarlyDelisting = .negated ∧ f.otherContractOrRuleCause = .negated) ∧
    ((art64Delisting.expected f).delistingProcedureCompliant = .established ↔
      (f.lostArt62Conditions = .negated ∧ f.contractTermExpired = .negated ∧
       f.holderMeetingDecidedEarlyDelisting = .negated ∧ f.otherContractOrRuleCause = .negated) ∨
      (f.exchangeTerminatedListing = .established ∧ f.filedWithCsrc = .established)) ∧
    ((art64Delisting.expected f).delistingProcedureCompliant = .negated ↔
      (f.lostArt62Conditions = .established ∨ f.contractTermExpired = .established ∨
       f.holderMeetingDecidedEarlyDelisting = .established ∨ f.otherContractOrRuleCause = .established) ∧
      (f.exchangeTerminatedListing = .negated ∨ f.filedWithCsrc = .negated)) := by
  simp only [art64Delisting, LegalModel.literal, fsAny,
    fs_or_est, fs_or_neg, fs_and_est, fs_and_neg, fs_implies_est, fs_implies_neg]
  grind

/-! ## 第 65–69 条 · 开放式申购赎回：经办主体、成立与生效二分、支付例外、流动性备付与净值定价 -/

/-- 第 65 条开放式基金申购、赎回、登记经办主体核验事实。 -/
@[legal_model] structure Art65Facts where
  handledByManager : FactStatus
  handledByEntrustedServiceProvider : FactStatus

@[legal_model] def art65OpenEndSubscriptionRedemptionHandler : LegalModel (Art65Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 65) "1"
      "开放式基金的基金份额的申购、赎回、登记，由基金管理人或者其委托的基金服务机构办理。")
    "开放式基金份额申购、赎回与登记须由基金管理人或其委托的基金服务机构办理。"
    "管理人法定责任不因委托而免除（衔接第 101 条）。"
    (fun f => f.handledByManager.or f.handledByEntrustedServiceProvider)
    (externalFacts := ["实际办理申购、赎回及份额登记的主体及其委托关系。"])

theorem art65_handler_iff (f : Art65Facts) :
    (art65OpenEndSubscriptionRedemptionHandler.expected f = .established ↔
      f.handledByManager = .established ∨ f.handledByEntrustedServiceProvider = .established) ∧
    (art65OpenEndSubscriptionRedemptionHandler.expected f = .negated ↔
      f.handledByManager = .negated ∧ f.handledByEntrustedServiceProvider = .negated) := by
  simp [art65OpenEndSubscriptionRedemptionHandler, LegalModel.literal, fs_or_est, fs_or_neg]

/-- 第 66 条工作日办理（默认每工作日 vs 合同另约按约履行）与申购/赎回“成立 vs 生效”双阶段核验事实。 -/
@[legal_model] structure Art66Facts where
  /-- 未另有合同时，是否在每个工作日办理基金份额申购、赎回业务。 -/
  handlesEveryBusinessDay : FactStatus
  /-- 基金合同是否对办理申购、赎回的日期或时间另有约定。 -/
  contractAgreesOtherwise : FactStatus
  /-- 基金合同另有约定时，管理人是否严格按照基金合同约定的日期与时间办理（衔接《运作管理办法》第 18 条）。 -/
  compliesWithContractSchedule : FactStatus
  subscriptionPaymentDelivered : FactStatus
  registrarConfirmedSubscription : FactStatus
  redemptionApplicationSubmitted : FactStatus
  registrarConfirmedRedemption : FactStatus

/-- 第 66 条输出：办理日合规（区分默认每工作日与按合同约定履行）、申购成立、申购生效、赎回成立、赎回生效。 -/
@[legal_model] structure Art66Outcome where
  businessDayHandlingCompliant : FactStatus
  subscriptionFormed : FactStatus
  subscriptionEffective : FactStatus
  redemptionFormed : FactStatus
  redemptionEffective : FactStatus

@[legal_model] def art66FormationAndEffectiveness : LegalModel (Art66Facts → Art66Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 66) "1"
      "基金管理人应当在每个工作日办理基金份额的申购、赎回业务；基金合同另有约定的，从其约定。")
    "管理人默认须在每个工作日办理申赎；基金合同另有约定的，须按合同约定的日期和时间办理（不得仅因存在另约而免除按约履行义务）；投资人交付申购款项时申购成立、登记机构确认份额时生效；持有人递交赎回申请时赎回成立、登记机构确认赎回时生效。"
    "办理日合规严格按是否有另约分流：无另约检验 `handlesEveryBusinessDay`，有另约检验 `compliesWithContractSchedule`，另约存在但履行待查或另约本身待查时均保持 `.undetermined`；生效以成立和登记机构确认为双前提。"
    (fun f =>
      let scheduleCompliant :=
        match f.contractAgreesOtherwise with
        | .established => f.compliesWithContractSchedule
        | .negated => f.handlesEveryBusinessDay
        | .undetermined => .undetermined
      { businessDayHandlingCompliant := scheduleCompliant
        subscriptionFormed := f.subscriptionPaymentDelivered
        subscriptionEffective := f.subscriptionPaymentDelivered.and f.registrarConfirmedSubscription
        redemptionFormed := f.redemptionApplicationSubmitted
        redemptionEffective := f.redemptionApplicationSubmitted.and f.registrarConfirmedRedemption })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 66) "2"
          "投资人交付申购款项，申购成立；基金份额登记机构确认基金份额时，申购生效。",
        .relatedProvision, "第 66 条第 2 款区分申购成立与申购生效两节点。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 66) "3"
          "基金份额持有人递交赎回申请，赎回成立；基金份额登记机构确认赎回时，赎回生效。",
        .relatedProvision, "第 66 条第 3 款区分赎回成立与赎回生效两节点。"⟩])
    (externalFacts := ["是否每个工作日开放申赎、基金合同是否另约办理日程、有另约时是否按合同约定办理、缴款与递交赎回申请事实、登记机构确认记录。"])

theorem art66_formation_effectiveness_iff (f : Art66Facts) :
    ((art66FormationAndEffectiveness.expected f).businessDayHandlingCompliant = .established ↔
      (f.contractAgreesOtherwise = .negated ∧ f.handlesEveryBusinessDay = .established) ∨
      (f.contractAgreesOtherwise = .established ∧ f.compliesWithContractSchedule = .established)) ∧
    ((art66FormationAndEffectiveness.expected f).businessDayHandlingCompliant = .negated ↔
      (f.contractAgreesOtherwise = .negated ∧ f.handlesEveryBusinessDay = .negated) ∨
      (f.contractAgreesOtherwise = .established ∧ f.compliesWithContractSchedule = .negated)) ∧
    ((art66FormationAndEffectiveness.expected f).businessDayHandlingCompliant = .undetermined ↔
      f.contractAgreesOtherwise = .undetermined ∨
      (f.contractAgreesOtherwise = .negated ∧ f.handlesEveryBusinessDay = .undetermined) ∨
      (f.contractAgreesOtherwise = .established ∧ f.compliesWithContractSchedule = .undetermined)) ∧
    ((art66FormationAndEffectiveness.expected f).subscriptionFormed = .established ↔
      f.subscriptionPaymentDelivered = .established) ∧
    ((art66FormationAndEffectiveness.expected f).subscriptionFormed = .negated ↔
      f.subscriptionPaymentDelivered = .negated) ∧
    ((art66FormationAndEffectiveness.expected f).subscriptionEffective = .established ↔
      f.subscriptionPaymentDelivered = .established ∧ f.registrarConfirmedSubscription = .established) ∧
    ((art66FormationAndEffectiveness.expected f).subscriptionEffective = .negated ↔
      f.subscriptionPaymentDelivered = .negated ∨ f.registrarConfirmedSubscription = .negated) ∧
    ((art66FormationAndEffectiveness.expected f).redemptionFormed = .established ↔
      f.redemptionApplicationSubmitted = .established) ∧
    ((art66FormationAndEffectiveness.expected f).redemptionFormed = .negated ↔
      f.redemptionApplicationSubmitted = .negated) ∧
    ((art66FormationAndEffectiveness.expected f).redemptionEffective = .established ↔
      f.redemptionApplicationSubmitted = .established ∧ f.registrarConfirmedRedemption = .established) ∧
    ((art66FormationAndEffectiveness.expected f).redemptionEffective = .negated ↔
      f.redemptionApplicationSubmitted = .negated ∨ f.registrarConfirmedRedemption = .negated) := by
  cases hc : f.contractAgreesOtherwise <;>
    simp only [art66FormationAndEffectiveness, LegalModel.literal, hc,
      fs_and_est, fs_and_neg] <;> grind

/-- 第 66 条第 1 款合同另约履行与默认日程回归见证：
约定仅周一办理时，实际周一办理合规、实际周二办理不合规、履行待查保留待核；无另约时区分每工作日与非每工作日办理。 -/
theorem art66_contract_schedule_regression :
    let mondayAgreedCompliant : Art66Facts :=
      ⟨.negated, .established, .established, .established, .established, .established, .established⟩
    let mondayAgreedTuesdayActual : Art66Facts :=
      { mondayAgreedCompliant with compliesWithContractSchedule := .negated }
    let mondayAgreedComplianceUnknown : Art66Facts :=
      { mondayAgreedCompliant with compliesWithContractSchedule := .undetermined }
    let defaultEveryDay : Art66Facts :=
      ⟨.established, .negated, .negated, .established, .established, .established, .established⟩
    let defaultMissedDay : Art66Facts :=
      { defaultEveryDay with handlesEveryBusinessDay := .negated }
    (art66FormationAndEffectiveness.expected mondayAgreedCompliant).businessDayHandlingCompliant = .established ∧
    (art66FormationAndEffectiveness.expected mondayAgreedTuesdayActual).businessDayHandlingCompliant = .negated ∧
    (art66FormationAndEffectiveness.expected mondayAgreedComplianceUnknown).businessDayHandlingCompliant = .undetermined ∧
    (art66FormationAndEffectiveness.expected defaultEveryDay).businessDayHandlingCompliant = .established ∧
    (art66FormationAndEffectiveness.expected defaultMissedDay).businessDayHandlingCompliant = .negated := by
  decide

/-- 第 67 条按时支付赎回款义务、三类法定例外、当日报备及情形消失后及时支付事实。 -/
@[legal_model] structure Art67Facts where
  paidOnTime : FactStatus
  forceMajeurePreventsPayment : FactStatus
  exchangeTempHaltPreventsNav : FactStatus
  otherContractualSpecialCase : FactStatus
  filedWithCsrcSameDay : FactStatus
  exceptionEnded : FactStatus
  paidPromptlyAfterExceptionEnded : FactStatus

/-- 第 67 条输出：是否发生第 1 款法定例外、第 2 款当日报备义务合规、第 1/3 款支付时效义务合规、整体合规。 -/
@[legal_model] structure Art67Outcome where
  statutoryExceptionActive : FactStatus
  sameDayFilingCompliant : FactStatus
  paymentDutyCompliant : FactStatus
  redemptionPaymentCompliant : FactStatus

@[legal_model] def art67RedemptionPaymentAndExceptions : LegalModel (Art67Facts → Art67Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 67) "1"
      "基金管理人应当按时支付赎回款项，但是下列情形除外：\n\n（一）因不可抗力导致基金管理人不能支付赎回款项；\n\n（二）证券交易场所依法决定临时停市，导致基金管理人无法计算当日基金资产净值；\n\n（三）基金合同约定的其他特殊情形。")
    "管理人应当按时支付赎回款项；发生不可抗力、临时停市无法计净值或合同约定特殊情形之一的，无论最终是否在原期限内付款，均须于当日报国务院证券监督管理机构备案，并在情形消失后及时支付赎回款项。"
    "将第 2 款发生例外后的当日备案义务（`sameDayFilingCompliant := fsImplies exc filedWithCsrcSameDay`）与第 1/3 款支付时效义务分列并合取入总判断，避免按时付款掩盖漏备案或备案待查。"
    (fun f =>
      let exc := fsAny
        [f.forceMajeurePreventsPayment, f.exchangeTempHaltPreventsNav, f.otherContractualSpecialCase]
      let sameDayFiling := fsImplies exc f.filedWithCsrcSameDay
      let paymentDuty :=
        f.paidOnTime.or (exc.and (fsImplies f.exceptionEnded f.paidPromptlyAfterExceptionEnded))
      { statutoryExceptionActive := exc
        sameDayFilingCompliant := sameDayFiling
        paymentDutyCompliant := paymentDuty
        redemptionPaymentCompliant := paymentDuty.and sameDayFiling })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 67) "2"
          "发生上述情形之一的，基金管理人应当在当日报国务院证券监督管理机构备案。",
        .relatedProvision, "第 67 条第 2 款要求例外情形当日报证监会备案。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 67) "3"
          "本条第一款规定的情形消失后，基金管理人应当及时支付赎回款项。",
        .relatedProvision, "第 67 条第 3 款要求例外情形消失后及时支付赎回款。"⟩])
    (externalFacts := ["是否按时付款、三类例外情形事实、当日备案回执、例外消失状态及恢复支付时效。"])

theorem art67_redemption_payment_iff (f : Art67Facts) :
    let r := art67RedemptionPaymentAndExceptions.expected f
    let excEst :=
      f.forceMajeurePreventsPayment = .established ∨ f.exchangeTempHaltPreventsNav = .established ∨
      f.otherContractualSpecialCase = .established
    let excNeg :=
      f.forceMajeurePreventsPayment = .negated ∧ f.exchangeTempHaltPreventsNav = .negated ∧
      f.otherContractualSpecialCase = .negated
    (r.statutoryExceptionActive = .established ↔ excEst) ∧
    (r.statutoryExceptionActive = .negated ↔ excNeg) ∧
    (r.sameDayFilingCompliant = .established ↔ excNeg ∨ f.filedWithCsrcSameDay = .established) ∧
    (r.sameDayFilingCompliant = .negated ↔ excEst ∧ f.filedWithCsrcSameDay = .negated) ∧
    (r.paymentDutyCompliant = .established ↔
      f.paidOnTime = .established ∨
      (excEst ∧ (f.exceptionEnded = .negated ∨ f.paidPromptlyAfterExceptionEnded = .established))) ∧
    (r.paymentDutyCompliant = .negated ↔
      f.paidOnTime = .negated ∧
      (excNeg ∨ (f.exceptionEnded = .established ∧ f.paidPromptlyAfterExceptionEnded = .negated))) ∧
    (r.redemptionPaymentCompliant = .established ↔
      (f.paidOnTime = .established ∨
        (excEst ∧ (f.exceptionEnded = .negated ∨ f.paidPromptlyAfterExceptionEnded = .established))) ∧
      (excNeg ∨ f.filedWithCsrcSameDay = .established)) ∧
    (r.redemptionPaymentCompliant = .negated ↔
      (f.paidOnTime = .negated ∧
        (excNeg ∨ (f.exceptionEnded = .established ∧ f.paidPromptlyAfterExceptionEnded = .negated))) ∨
      (excEst ∧ f.filedWithCsrcSameDay = .negated)) := by
  simp only [art67RedemptionPaymentAndExceptions, LegalModel.literal, fsAny,
    fs_or_est, fs_or_neg, fs_and_est, fs_and_neg, fs_implies_est, fs_implies_neg]
  grind

/-- 第 67 条当日备案独立义务回归见证：
合同特殊情形已发生、随后消失并及时在原期限内支付时，已备案判合规、漏备案判不合规、备案待查保持待核；
同时保留无例外且按时支付的正例（无需备案仍判整体合规）。 -/
theorem art67_same_day_filing_regression :
    let specialCaseFiled : Art67Facts :=
      ⟨.established, .negated, .negated, .established, .established, .established, .established⟩
    let specialCaseUnfiled : Art67Facts :=
      { specialCaseFiled with filedWithCsrcSameDay := .negated }
    let specialCaseFilingUnknown : Art67Facts :=
      { specialCaseFiled with filedWithCsrcSameDay := .undetermined }
    let noExceptionPaidOnTime : Art67Facts :=
      ⟨.established, .negated, .negated, .negated, .negated, .negated, .negated⟩
    (art67RedemptionPaymentAndExceptions.expected specialCaseFiled).sameDayFilingCompliant = .established ∧
    (art67RedemptionPaymentAndExceptions.expected specialCaseFiled).redemptionPaymentCompliant = .established ∧
    (art67RedemptionPaymentAndExceptions.expected specialCaseUnfiled).sameDayFilingCompliant = .negated ∧
    (art67RedemptionPaymentAndExceptions.expected specialCaseUnfiled).redemptionPaymentCompliant = .negated ∧
    (art67RedemptionPaymentAndExceptions.expected specialCaseFilingUnknown).sameDayFilingCompliant = .undetermined ∧
    (art67RedemptionPaymentAndExceptions.expected specialCaseFilingUnknown).redemptionPaymentCompliant = .undetermined ∧
    (art67RedemptionPaymentAndExceptions.expected noExceptionPaidOnTime).statutoryExceptionActive = .negated ∧
    (art67RedemptionPaymentAndExceptions.expected noExceptionPaidOnTime).sameDayFilingCompliant = .established ∧
    (art67RedemptionPaymentAndExceptions.expected noExceptionPaidOnTime).redemptionPaymentCompliant = .established := by
  decide

/-- 第 68 条开放式基金流动性备付比例核验输入（金额单位：人民币分，比例以分子/分母表示）。
本法授权国务院证券监督管理机构规定具体比例、合格流动性资产口径、计算基数及特殊品种豁免：
接入《公开募集证券投资基金运作管理办法》第 28 条时，计算基数应取**基金资产净值**（而非基金总资产），
合格流动性资产应取**现金及到期日在一年以内的政府债券**（不含到期日超过一年的政府债券），比例下限为 `5 / 100`，
并排除中国证监会规定的特殊基金品种（参见 `CnLaw.Semantics.SecuritiesFunds.InvestmentLimits.liquidityStatus`）。 -/
@[legal_model] structure Art68Facts where
  /-- 是否属于开放式基金（第 68 条仅适用于开放式基金）。 -/
  isOpenEndFund : FactStatus
  /-- 是否属于国务院证券监督管理机构规定豁免该流动性比例要求的特殊基金品种。 -/
  csrcSpecialVarietyExempt : FactStatus
  /-- 依证监会配套规定核定的合格现金及合格政府债券合计金额（分；如办法第 28 条仅含现金与一年内到期政府债券）。 -/
  csrcQualifyingLiquidAssetsFen : Nat
  /-- 依证监会配套规定核定的计算基数金额（分；如办法第 28 条口径为基金资产净值，而非总资产）。 -/
  csrcRatioBaseFen : Nat
  /-- 证监会规定的最低流动性比例分子。 -/
  csrcMinRatioNum : Nat
  /-- 证监会规定的最低流动性比例分母。 -/
  csrcMinRatioDen : Nat

/-- 第 68 条输出：是否适用强制比例检验、外部核定口径下比例是否达标、第 68 条整体流动性备付合规状态。 -/
@[legal_model] structure Art68Outcome where
  ratioRequirementApplies : FactStatus
  ratioThresholdMet : FactStatus
  liquidityCompliant : FactStatus

@[legal_model] def art68LiquidityReserve : LegalModel (Art68Facts → Art68Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 68) "1"
      "开放式基金应当保持足够的现金或者政府债券，以备支付基金份额持有人的赎回款项。基金财产中应当保持的现金或者政府债券的具体比例，由国务院证券监督管理机构规定。")
    "开放式基金（除证监会规定豁免的特殊品种外）依证监会配套口径核定的合格现金及政府债券占核定计算基数的比例，须不低于证监会规定的最低比例（精确交叉相乘 `base * minNum ≤ qualifyingLiquid * minDen`）；计算基数或比例分母为零或 `minNum > minDen` 时比例项保持 `.undetermined`。"
    "本函数作为第 68 条授权框架下的通用比例检验，严格使用外部核定的合格流动性资产与计算基数，不将基金总资产冒充净值基数，亦不将超期政府债券计入合格资产；与《运作管理办法》第 28 条既有模型 `InvestmentLimits.liquidityStatus` 的精确等价性由 `art68_measures_art28_alignment_and_boundaries` 机器证成。"
    (fun f =>
      let applies := f.isOpenEndFund.and f.csrcSpecialVarietyExempt.not
      let ratioOk :=
        if f.csrcRatioBaseFen = 0 ∨ f.csrcMinRatioDen = 0 ∨ f.csrcMinRatioDen < f.csrcMinRatioNum then
          .undetermined
        else
          FactStatus.ofBool (decide (f.csrcRatioBaseFen * f.csrcMinRatioNum ≤
            f.csrcQualifyingLiquidAssetsFen * f.csrcMinRatioDen))
      { ratioRequirementApplies := applies
        ratioThresholdMet := ratioOk
        liquidityCompliant := fsImplies applies ratioOk })
    (externalFacts := ["是否开放式基金、是否属证监会规定豁免的特殊基金品种、依证监会配套规定核定的合格现金及合格政府债券金额（分）、核定计算基数金额（分）及最低比例分子/分母。"])

theorem art68_liquidity_reserve_iff (f : Art68Facts) :
    let r := art68LiquidityReserve.expected f
    let validParams :=
      0 < f.csrcRatioBaseFen ∧ 0 < f.csrcMinRatioDen ∧ f.csrcMinRatioNum ≤ f.csrcMinRatioDen
    (r.ratioRequirementApplies = .established ↔
      f.isOpenEndFund = .established ∧ f.csrcSpecialVarietyExempt = .negated) ∧
    (r.ratioRequirementApplies = .negated ↔
      f.isOpenEndFund = .negated ∨ f.csrcSpecialVarietyExempt = .established) ∧
    (r.ratioThresholdMet = .established ↔
      validParams ∧
      f.csrcRatioBaseFen * f.csrcMinRatioNum ≤ f.csrcQualifyingLiquidAssetsFen * f.csrcMinRatioDen) ∧
    (r.ratioThresholdMet = .negated ↔
      validParams ∧
      f.csrcQualifyingLiquidAssetsFen * f.csrcMinRatioDen < f.csrcRatioBaseFen * f.csrcMinRatioNum) ∧
    (r.liquidityCompliant = .established ↔
      (f.isOpenEndFund = .negated ∨ f.csrcSpecialVarietyExempt = .established) ∨
      (validParams ∧
        f.csrcRatioBaseFen * f.csrcMinRatioNum ≤ f.csrcQualifyingLiquidAssetsFen * f.csrcMinRatioDen)) ∧
    (r.liquidityCompliant = .negated ↔
      f.isOpenEndFund = .established ∧ f.csrcSpecialVarietyExempt = .negated ∧
      validParams ∧
      f.csrcQualifyingLiquidAssetsFen * f.csrcMinRatioDen < f.csrcRatioBaseFen * f.csrcMinRatioNum) := by
  unfold art68LiquidityReserve LegalModel.literal
  dsimp only
  by_cases h : f.csrcRatioBaseFen = 0 ∨ f.csrcMinRatioDen = 0 ∨ f.csrcMinRatioDen < f.csrcMinRatioNum
  · have hbad : ¬ (0 < f.csrcRatioBaseFen ∧ 0 < f.csrcMinRatioDen ∧ f.csrcMinRatioNum ≤ f.csrcMinRatioDen) := by
      omega
    simp only [h, ↓reduceIte, fs_and_est, fs_and_neg, fs_not_est, fs_not_neg,
      fs_implies_est, fs_implies_neg, reduceCtorEq]
    grind
  · have hvalid : 0 < f.csrcRatioBaseFen ∧ 0 < f.csrcMinRatioDen ∧ f.csrcMinRatioNum ≤ f.csrcMinRatioDen := by
      omega
    simp only [h, ↓reduceIte, fs_and_est, fs_and_neg, fs_not_est, fs_not_neg,
      fs_implies_est, fs_implies_neg, fs_ofBool_est, fs_ofBool_neg,
      decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_le]
    grind

/-- 第 68 条与《公开募集证券投资基金运作管理办法》第 28 条既有模型 `InvestmentLimits.liquidityStatus`
的全称衔接等价定理、两组口径差异复验及 5% 精确临界值定理：
1. 对全体开放式/非开放式、特殊品种/普通品种、净值与合格现金及一年内到期政府债券金额（`0 < nav`），
   将第 68 条通用函数以办法第 28 条口径（基数 = 净值 `nav`、合格资产 = 现金与一年内到期政府债券、比例 = `5/100`）
   实例化后，与 `InvestmentLimits.liquidityStatus` 严格逐项对齐；
2. 复验审校两组对照算例：
   - 一般开放式基金净值 1 亿元、总资产 1.1 亿元、现金 500 万元：按净值基数与既有模型均达标，而若误用总资产 1.1 亿元作基数则反转判不足；净值等于总资产 1 亿元时双方均达标；
   - 将其中 400 万元现金换为两年后到期政府债券（不计入办法第 28 条“一年内到期政府债券”合格分子，合格资产余 100 万元）：本模型与既有模型均判不足；
3. 复验全称 5% 临界边界（`n * 5` 达标、`n * 5 - 1` 不足）及 `nav = 0` 失败关闭。 -/
theorem art68_measures_art28_alignment_and_boundaries :
    (∀ (isOpenEnd special : Bool) (cashAndShortGov nav : Nat), 0 < nav →
      let out := art68LiquidityReserve.expected
        ⟨FactStatus.ofBool isOpenEnd, FactStatus.ofBool special, cashAndShortGov, nav, 5, 100⟩
      (CnLaw.Semantics.SecuritiesFunds.InvestmentLimits.liquidityStatus
          isOpenEnd special cashAndShortGov nav = some .compliant ↔
        out.ratioRequirementApplies = .established ∧ out.ratioThresholdMet = .established) ∧
      (CnLaw.Semantics.SecuritiesFunds.InvestmentLimits.liquidityStatus
          isOpenEnd special cashAndShortGov nav = some .shortfall ↔
        out.ratioRequirementApplies = .established ∧ out.ratioThresholdMet = .negated) ∧
      (CnLaw.Semantics.SecuritiesFunds.InvestmentLimits.liquidityStatus
          isOpenEnd special cashAndShortGov nav = some .notOpenEnd →
        out.ratioRequirementApplies = .negated ∧ out.liquidityCompliant = .established) ∧
      (CnLaw.Semantics.SecuritiesFunds.InvestmentLimits.liquidityStatus
          isOpenEnd special cashAndShortGov nav = some .specialExempt →
        out.ratioRequirementApplies = .negated ∧ out.liquidityCompliant = .established)) ∧
    -- 算例 1：净值 1 亿元（10_000_000_000 分）、总资产 1.1 亿元、现金 500 万元（500_000_000 分）
    ((art68LiquidityReserve.expected
        ⟨.established, .negated, 500000000, 10000000000, 5, 100⟩).liquidityCompliant = .established ∧
      CnLaw.Semantics.SecuritiesFunds.InvestmentLimits.liquidityStatus
        true false 500000000 10000000000 = some .compliant ∧
      -- 若误以总资产 1.1 亿元（11_000_000_000 分）作基数则反转判不足
      (art68LiquidityReserve.expected
        ⟨.established, .negated, 500000000, 11000000000, 5, 100⟩).ratioThresholdMet = .negated) ∧
    -- 算例 2：将 400 万元换成两年后到期政府债券，合格流动性资产（现金 + 一年内到期国债）仅余 100 万元（100_000_000 分）
    ((art68LiquidityReserve.expected
        ⟨.established, .negated, 100000000, 10000000000, 5, 100⟩).liquidityCompliant = .negated ∧
      CnLaw.Semantics.SecuritiesFunds.InvestmentLimits.liquidityStatus
        true false 100000000 10000000000 = some .shortfall) ∧
    -- 临界边界与零基数失败关闭
    (∀ n : Nat, 0 < n →
      (art68LiquidityReserve.expected ⟨.established, .negated, n * 5, n * 100, 5, 100⟩).liquidityCompliant = .established ∧
      (art68LiquidityReserve.expected ⟨.established, .negated, n * 5 - 1, n * 100, 5, 100⟩).liquidityCompliant = .negated ∧
      CnLaw.Semantics.SecuritiesFunds.InvestmentLimits.liquidityStatus true false (n * 5) (n * 100) = some .compliant ∧
      CnLaw.Semantics.SecuritiesFunds.InvestmentLimits.liquidityStatus true false (n * 5 - 1) (n * 100) = some .shortfall) ∧
    ((art68LiquidityReserve.expected ⟨.established, .negated, 500, 0, 5, 100⟩).ratioThresholdMet = .undetermined ∧
      CnLaw.Semantics.SecuritiesFunds.InvestmentLimits.liquidityStatus true false 500 0 = none) := by
  refine ⟨?_, by decide, by decide, ?_, by decide⟩
  · intro isOpenEnd special cashAndShortGov nav hnav
    have hnz : nav ≠ 0 := by omega
    cases isOpenEnd <;> cases special
    · simp [CnLaw.Semantics.SecuritiesFunds.InvestmentLimits.liquidityStatus, hnz,
        art68LiquidityReserve, LegalModel.literal, FactStatus.ofBool, FactStatus.not,
        FactStatus.and, fsImplies, FactStatus.or]
    · simp [CnLaw.Semantics.SecuritiesFunds.InvestmentLimits.liquidityStatus, hnz,
        art68LiquidityReserve, LegalModel.literal, FactStatus.ofBool, FactStatus.not,
        FactStatus.and, fsImplies, FactStatus.or]
    · by_cases hlt : cashAndShortGov * 100 < nav * 5
      · have hnotle : ¬ (nav * 5 ≤ cashAndShortGov * 100) := by omega
        simp [CnLaw.Semantics.SecuritiesFunds.InvestmentLimits.liquidityStatus, hnz,
          art68LiquidityReserve, LegalModel.literal, FactStatus.ofBool, FactStatus.not,
          FactStatus.and, fsImplies, FactStatus.or, hlt, hnotle]
      · have hle : nav * 5 ≤ cashAndShortGov * 100 := by omega
        simp [CnLaw.Semantics.SecuritiesFunds.InvestmentLimits.liquidityStatus, hnz,
          art68LiquidityReserve, LegalModel.literal, FactStatus.ofBool, FactStatus.not,
          FactStatus.and, fsImplies, FactStatus.or, hlt, hle]
    · simp [CnLaw.Semantics.SecuritiesFunds.InvestmentLimits.liquidityStatus, hnz,
        art68LiquidityReserve, LegalModel.literal, FactStatus.ofBool, FactStatus.not,
        FactStatus.and, fsImplies, FactStatus.or]
  · intro n hn
    have h1 : (art68LiquidityReserve.expected ⟨.established, .negated, n * 5, n * 100, 5, 100⟩).liquidityCompliant = .established := by
      rw [(art68_liquidity_reserve_iff _).2.2.2.2.1]
      dsimp only
      right
      refine ⟨⟨by omega, by omega, by omega⟩, by omega⟩
    have h2 : (art68LiquidityReserve.expected ⟨.established, .negated, n * 5 - 1, n * 100, 5, 100⟩).liquidityCompliant = .negated := by
      rw [(art68_liquidity_reserve_iff _).2.2.2.2.2]
      dsimp only
      refine ⟨rfl, rfl, ⟨by omega, by omega, by omega⟩, by omega⟩
    have h3 := CnLaw.Semantics.SecuritiesFunds.InvestmentLimits.liquidity_boundary n hn
    exact ⟨h1, h2, h3.1, h3.2⟩

/-- 第 69 条申购、赎回价格精确整数分计算输入（单位：人民币分）。 -/
@[legal_model] structure Art69Facts where
  navPerUnitFen : Nat
  subscriptionFeeFen : Nat
  redemptionFeeFen : Nat

/-- 第 69 条输出：申购价格（净值 + 申购费）与赎回价格（赎回费超净值时返回 `none` 失败关闭）。 -/
@[legal_model] structure Art69Outcome where
  subscriptionPriceFen : Nat
  redemptionPriceFen? : Option Nat

@[legal_model] def art69SubscriptionAndRedemptionPricing : LegalModel (Art69Facts → Art69Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 69) "1"
      "基金份额的申购、赎回价格，依据申购、赎回日基金份额净值加、减有关费用计算。")
    "申购价格等于申购日基金份额净值加上有关费用，赎回价格等于赎回日基金份额净值减去有关费用（费用超净值时失败关闭返回 `none`，避免自然数截断误报零价）。"
    "全部金额采用整数分精确计算，杜绝浮点误差。"
    (fun f =>
      { subscriptionPriceFen := f.navPerUnitFen + f.subscriptionFeeFen
        redemptionPriceFen? :=
          if f.redemptionFeeFen ≤ f.navPerUnitFen then
            some (f.navPerUnitFen - f.redemptionFeeFen)
          else
            none })
    (externalFacts := ["申购/赎回当日基金份额净值及按合同费率计算的申购/赎回费用。"])

theorem art69_pricing_properties (f : Art69Facts) :
    (art69SubscriptionAndRedemptionPricing.expected f).subscriptionPriceFen =
      f.navPerUnitFen + f.subscriptionFeeFen ∧
    (∀ p, (art69SubscriptionAndRedemptionPricing.expected f).redemptionPriceFen? = some p ↔
      f.redemptionFeeFen ≤ f.navPerUnitFen ∧ p + f.redemptionFeeFen = f.navPerUnitFen) ∧
    ((art69SubscriptionAndRedemptionPricing.expected f).redemptionPriceFen? = none ↔
      f.navPerUnitFen < f.redemptionFeeFen) := by
  simp only [art69SubscriptionAndRedemptionPricing, LegalModel.literal]
  refine ⟨trivial, ?_, ?_⟩
  · intro p
    by_cases h : f.redemptionFeeFen ≤ f.navPerUnitFen
    · simp only [h, ↓reduceIte, Option.some.injEq, true_and]
      constructor <;> intro hp <;> omega
    · simp only [h, ↓reduceIte, reduceCtorEq, false_and]
  · by_cases h : f.redemptionFeeFen ≤ f.navPerUnitFen
    · simp only [h, ↓reduceIte, reduceCtorEq, false_iff]; omega
    · simp only [h, ↓reduceIte, true_iff]; omega

/-! ## 第 70 条 · 净值计价错误纠正、0.5% 公告备案门槛（双候选解释）与赔偿权 -/

/-- 第 70 条净值计价错误核验事实（金额单位：人民币分）。 -/
@[legal_model] structure Art70Facts where
  valuationErrorOccurred : FactStatus
  immediatelyCorrectedAndMitigated : FactStatus
  navPerUnitFen : Nat
  errorAmountFen : Nat
  strictAboveHalfPercent : Bool
  announcedAndFiledWithCsrc : FactStatus
  causedHolderLoss : FactStatus

/-- 第 70 条输出：触发公告备案门槛、管理人纠错公告合规、持有人享有损害赔偿请求权。 -/
@[legal_model] structure Art70Outcome where
  triggersNoticeAndFiling : FactStatus
  managerErrorHandlingCompliant : FactStatus
  holderEntitledToCompensation : FactStatus

@[legal_model] def art70ValuationErrorHandling : LegalModel (Art70Facts → Art70Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 70) "1"
      "基金份额净值计价出现错误时，基金管理人应当立即纠正，并采取合理的措施防止损失进一步扩大。计价错误达到基金份额净值百分之零点五时，基金管理人应当公告，并报国务院证券监督管理机构备案。")
    "计价错误出现时管理人须立即纠正并减损；误差达到净值 0.5%（精确交叉相乘 `navFen ≤ 200 * errorFen`，或严格口径 `navFen < 200 * errorFen`）时须公告并报证监会备案；造成持有人损失时持有人有权要求管理人、托管人赔偿。"
    "净值为 0 时 0.5% 门槛保持 `.undetermined`；管理人与托管人各自赔偿与共同行为连带责任衔接第 145 条第 2 款。"
    (fun f =>
      let hitsHalfPct :=
        if f.navPerUnitFen = 0 then .undetermined
        else if f.strictAboveHalfPercent then
          FactStatus.ofBool (decide (f.navPerUnitFen < 200 * f.errorAmountFen))
        else
          FactStatus.ofBool (decide (f.navPerUnitFen ≤ 200 * f.errorAmountFen))
      let triggers := f.valuationErrorOccurred.and hitsHalfPct
      { triggersNoticeAndFiling := triggers
        managerErrorHandlingCompliant :=
          (fsImplies f.valuationErrorOccurred f.immediatelyCorrectedAndMitigated).and
            (fsImplies triggers f.announcedAndFiledWithCsrc)
        holderEntitledToCompensation := f.valuationErrorOccurred.and f.causedHolderLoss })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 70) "2"
          "因基金份额净值计价错误造成基金份额持有人损失的，基金份额持有人有权要求基金管理人、基金托管人予以赔偿。",
        .relatedProvision, "第 70 条第 2 款赋予持有人对计价错误致损的损害赔偿请求权。"⟩])
    (externalFacts := ["是否发生计价错误、正确净值与误差绝对值（分）、纠正减损措施、公告备案记录及持有人损失事实。"])

theorem art70_valuation_error_iff (f : Art70Facts) :
    ((art70ValuationErrorHandling.expected f).triggersNoticeAndFiling = .established ↔
      f.valuationErrorOccurred = .established ∧ 0 < f.navPerUnitFen ∧
      (if f.strictAboveHalfPercent then f.navPerUnitFen < 200 * f.errorAmountFen
       else f.navPerUnitFen ≤ 200 * f.errorAmountFen)) ∧
    ((art70ValuationErrorHandling.expected f).triggersNoticeAndFiling = .negated ↔
      f.valuationErrorOccurred = .negated ∨
      (0 < f.navPerUnitFen ∧
        (if f.strictAboveHalfPercent then 200 * f.errorAmountFen ≤ f.navPerUnitFen
         else 200 * f.errorAmountFen < f.navPerUnitFen))) ∧
    ((art70ValuationErrorHandling.expected f).holderEntitledToCompensation = .established ↔
      f.valuationErrorOccurred = .established ∧ f.causedHolderLoss = .established) ∧
    ((art70ValuationErrorHandling.expected f).holderEntitledToCompensation = .negated ↔
      f.valuationErrorOccurred = .negated ∨ f.causedHolderLoss = .negated) := by
  unfold art70ValuationErrorHandling LegalModel.literal
  dsimp only
  cases hstrict : f.strictAboveHalfPercent <;> by_cases hzero : f.navPerUnitFen = 0
  · simp only [hzero, ↓reduceIte, fs_and_est, fs_and_neg]
    constructor
    · constructor
      · intro ⟨_, hbad⟩; cases hbad
      · intro ⟨_, hpos, _⟩; omega
    · constructor
      · constructor
        · intro h1
          rcases h1 with hneg | hbad
          · exact Or.inl hneg
          · cases hbad
        · intro h2
          rcases h2 with hneg | ⟨hpos, _⟩
          · exact Or.inl hneg
          · omega
      · grind
  · have hpos : 0 < f.navPerUnitFen := by omega
    simp only [hzero, ↓reduceIte, Bool.false_eq_true, fs_and_est, fs_and_neg,
      fs_ofBool_est, fs_ofBool_neg, decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_le]
    grind
  · simp only [hzero, ↓reduceIte, fs_and_est, fs_and_neg]
    constructor
    · constructor
      · intro ⟨_, hbad⟩; cases hbad
      · intro ⟨_, hpos, _⟩; omega
    · constructor
      · constructor
        · intro h1
          rcases h1 with hneg | hbad
          · exact Or.inl hneg
          · cases hbad
        · intro h2
          rcases h2 with hneg | ⟨hpos, _⟩
          · exact Or.inl hneg
          · omega
      · grind
  · have hpos : 0 < f.navPerUnitFen := by omega
    simp only [hzero, ↓reduceIte, fs_and_est, fs_and_neg,
      fs_ofBool_est, fs_ofBool_neg, decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt]
    grind

theorem art70_handling_compliant_iff (f : Art70Facts) :
    ((art70ValuationErrorHandling.expected f).managerErrorHandlingCompliant = .established ↔
      (f.valuationErrorOccurred = .negated ∨ f.immediatelyCorrectedAndMitigated = .established) ∧
      ((art70ValuationErrorHandling.expected f).triggersNoticeAndFiling = .negated ∨
        f.announcedAndFiledWithCsrc = .established)) ∧
    ((art70ValuationErrorHandling.expected f).managerErrorHandlingCompliant = .negated ↔
      (f.valuationErrorOccurred = .established ∧ f.immediatelyCorrectedAndMitigated = .negated) ∨
      ((art70ValuationErrorHandling.expected f).triggersNoticeAndFiling = .established ∧
        f.announcedAndFiledWithCsrc = .negated)) := by
  simp only [art70ValuationErrorHandling, LegalModel.literal,
    fs_and_est, fs_and_neg, fs_implies_est, fs_implies_neg]
  grind

/-- 第 70 条第 1 款候选解释 A（`.unverified`）：“达到百分之零点五”含端点（`navFen ≤ 200 * errorFen`）。 -/
@[legal_model] def art70HalfPercentInclusiveCandidate : LegalModel (Candidate (Nat × Nat)) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 70) "1"
      "基金份额净值计价出现错误时，基金管理人应当立即纠正，并采取合理的措施防止损失进一步扩大。计价错误达到基金份额净值百分之零点五时，基金管理人应当公告，并报国务院证券监督管理机构备案。")
    "候选解释 A（含端点）：计价误差达到净值 0.5%（`nav ≤ 200 * err`）即触发公告与备案义务。"
    "标为 `.unverified`，与严格超过口径并列刻画精确边界点差异。"
    { id := "cn_03_018_art70_half_percent_inclusive"
      provisionId := "cn_03_018:2015-04-24:70:1"
      methods := [.literal]
      basis :=
        { kind := .statutoryText
          sourceTitle := "中华人民共和国证券投资基金法（2015修正）第七十条第一款"
          effectiveDate := some 20150424
          scopeNote := "含端点口径：nav ≤ 200 * err（待法学复核）。" }
      status := .unverified
      applies := fun p => 0 < p.1
      holds := fun p => 0 < p.1 ∧ p.1 ≤ 200 * p.2 }

/-- 第 70 条第 1 款候选解释 B（`.unverified`）：严格超过 0.5%（`navFen < 200 * errorFen`）方触发公告备案。 -/
@[legal_model] def art70HalfPercentStrictCandidate : LegalModel (Candidate (Nat × Nat)) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 70) "1"
      "基金份额净值计价出现错误时，基金管理人应当立即纠正，并采取合理的措施防止损失进一步扩大。计价错误达到基金份额净值百分之零点五时，基金管理人应当公告，并报国务院证券监督管理机构备案。")
    "候选解释 B（严格超过）：计价误差严格超过净值 0.5%（`nav < 200 * err`）方触发公告与备案义务。"
    "标为 `.unverified`，用于与字面含端点口径形成精确边界对照。"
    { id := "cn_03_018_art70_half_percent_strict"
      provisionId := "cn_03_018:2015-04-24:70:1"
      methods := [.custom "边界敏感度对照"]
      basis :=
        { kind := .statutoryText
          sourceTitle := "中华人民共和国证券投资基金法（2015修正）第七十条第一款"
          effectiveDate := some 20150424
          scopeNote := "严格超过口径：nav < 200 * err（待法学复核）。" }
      status := .unverified
      applies := fun p => 0 < p.1
      holds := fun p => 0 < p.1 ∧ p.1 < 200 * p.2 }

theorem art70_half_percent_candidates_disagree_iff (navFen errorFen : Nat) (hpos : 0 < navFen) :
    (art70HalfPercentInclusiveCandidate.expected.holds (navFen, errorFen) ∧
      ¬ art70HalfPercentStrictCandidate.expected.holds (navFen, errorFen)) ↔
      navFen = 200 * errorFen := by
  simp only [art70HalfPercentInclusiveCandidate, art70HalfPercentStrictCandidate,
    LegalModel.literal, hpos, true_and]
  omega

theorem art70_half_percent_disagreement_witness :
    DisagreeOn
      (fun p => 0 < p.1)
      art70HalfPercentInclusiveCandidate.expected.holds
      art70HalfPercentStrictCandidate.expected.holds := by
  refine ⟨(200, 1), by omega, ?_⟩
  simp only [art70HalfPercentInclusiveCandidate, art70HalfPercentStrictCandidate, LegalModel.literal]
  omega

/-! ## 第 71、74–77 条 · 资产组合投资义务与基金信息披露规范（第 72–73 条严格排除） -/

/-- 第 71 条资产组合投资方式及合同约定比例核验事实。 -/
@[legal_model] structure Art71Facts where
  usesAssetPortfolio : FactStatus
  csrcProvidesException : FactStatus
  portfolioAndRatiosAgreedInContractPerLaw : FactStatus

@[legal_model] def art71AssetPortfolioInvestment : LegalModel (Art71Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 71) "1"
      "基金管理人运用基金财产进行证券投资，除国务院证券监督管理机构另有规定外，应当采用资产组合的方式。")
    "管理人运用基金财产进行证券投资除证监会另有规定外须采用资产组合方式，且具体方式和投资比例须依法在基金合同中约定。"
    "投资范围与禁止投资行为（第 72、73 条）不在本模块范围，保持零重叠。"
    (fun f =>
      (f.usesAssetPortfolio.or f.csrcProvidesException).and f.portfolioAndRatiosAgreedInContractPerLaw)
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 71) "2"
          "资产组合的具体方式和投资比例，依照本法和国务院证券监督管理机构的规定在基金合同中约定。",
        .relatedProvision, "第 71 条第 2 款要求在基金合同中约定资产组合具体方式和投资比例。"⟩])
    (externalFacts := ["是否采用资产组合、是否存在证监会例外规定及基金合同约定是否合规。"])

theorem art71_portfolio_iff (f : Art71Facts) :
    (art71AssetPortfolioInvestment.expected f = .established ↔
      (f.usesAssetPortfolio = .established ∨ f.csrcProvidesException = .established) ∧
      f.portfolioAndRatiosAgreedInContractPerLaw = .established) ∧
    (art71AssetPortfolioInvestment.expected f = .negated ↔
      (f.usesAssetPortfolio = .negated ∧ f.csrcProvidesException = .negated) ∨
      f.portfolioAndRatiosAgreedInContractPerLaw = .negated) := by
  simp [art71AssetPortfolioInvestment, LegalModel.literal,
    fs_and_est, fs_and_neg, fs_or_est, fs_or_neg]

/-- 第 74 条信息披露真实性、准确性、完整性三要件。 -/
@[legal_model] structure Art74Facts where
  disclosedPerLaw : FactStatus
  isTrue : FactStatus
  isAccurate : FactStatus
  isComplete : FactStatus

@[legal_model] def art74DisclosureQuality : LegalModel (Art74Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 74) "1"
      "基金管理人、基金托管人和其他基金信息披露义务人应当依法披露基金信息，并保证所披露信息的真实性、准确性和完整性。")
    "基金信息披露义务人须依法披露基金信息，并同时保证信息真实、准确、完整；任一缺失即不合规（罚则衔接第 131 条）。"
    "不区分管理人、托管人与其他信息披露义务人，均须满足全部四要件。"
    (fun f => FactStatus.all [f.disclosedPerLaw, f.isTrue, f.isAccurate, f.isComplete])
    (externalFacts := ["依法披露程序及信息真实性、准确性、完整性核查结论。"])

theorem art74_disclosure_quality_iff (f : Art74Facts) :
    (art74DisclosureQuality.expected f = .established ↔
      f.disclosedPerLaw = .established ∧ f.isTrue = .established ∧
      f.isAccurate = .established ∧ f.isComplete = .established) ∧
    (art74DisclosureQuality.expected f = .negated ↔
      f.disclosedPerLaw = .negated ∨ f.isTrue = .negated ∨
      f.isAccurate = .negated ∨ f.isComplete = .negated) := by
  simp [art74DisclosureQuality, LegalModel.literal, FactStatus.all, fs_and_est, fs_and_neg]

/-- 第 75 条信息披露时效与投资人查阅复制保障核验事实。 -/
@[legal_model] structure Art75Facts where
  disclosedWithinCsrcDeadline : FactStatus
  investorCanInspectOrCopyPerContract : FactStatus

@[legal_model] def art75DisclosureTimingAndAccess : LegalModel (Art75Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 75) "1"
      "基金信息披露义务人应当确保应予披露的基金信息在国务院证券监督管理机构规定时间内披露，并保证投资人能够按照基金合同约定的时间和方式查阅或者复制公开披露的信息资料。")
    "信息披露义务人须同时保证在证监会规定时间内披露且投资人能按合同约定时间与方式查阅或复制公开披露资料。"
    "具体各类临时与定期报告的披露时限另依证监会信息披露管理办法核定。"
    (fun f => f.disclosedWithinCsrcDeadline.and f.investorCanInspectOrCopyPerContract)
    (externalFacts := ["是否按证监会规定时限披露及是否保障投资人依合同查阅复制。"])

theorem art75_timing_access_iff (f : Art75Facts) :
    (art75DisclosureTimingAndAccess.expected f = .established ↔
      f.disclosedWithinCsrcDeadline = .established ∧
      f.investorCanInspectOrCopyPerContract = .established) ∧
    (art75DisclosureTimingAndAccess.expected f = .negated ↔
      f.disclosedWithinCsrcDeadline = .negated ∨
      f.investorCanInspectOrCopyPerContract = .negated) := by
  simp [art75DisclosureTimingAndAccess, LegalModel.literal, fs_and_est, fs_and_neg]

/-- 第 76 条公开披露基金信息十一类法定范围核验事实。 -/
@[legal_model] structure Art76Facts where
  coreOfferDocsAndRaisingStatus : FactStatus
  listingNavAndPrices : FactStatus
  periodicAndTemporaryReports : FactStatus
  resolutionsPersonnelLitigationAndOther : FactStatus

@[legal_model] def art76PublicDisclosureScope : LegalModel (Art76Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 76) "1"
      "公开披露的基金信息包括：\n\n（一）基金招募说明书、基金合同、基金托管协议；\n\n（二）基金募集情况；\n\n（三）基金份额上市交易公告书；\n\n（四）基金资产净值、基金份额净值；\n\n（五）基金份额申购、赎回价格；\n\n（六）基金财产的资产组合季度报告、财务会计报告及中期和年度基金报告；\n\n（七）临时报告；\n\n（八）基金份额持有人大会决议；\n\n（九）基金管理人、基金托管人的专门基金托管部门的重大人事变动；\n\n（十）涉及基金财产、基金管理业务、基金托管业务的诉讼或者仲裁；\n\n（十一）国务院证券监督管理机构规定应予披露的其他信息。")
    "公开披露基金信息须全面覆盖招募说明书与合同协议、募集与上市、净值与申赎价格、季/中/年报与临时报告、大会决议、重大人事变动、重大诉讼仲裁及证监会规定其他信息全部十一类事项。"
    "对适用具体基金的必备披露类别按全集核验完整性。"
    (fun f => FactStatus.all
      [f.coreOfferDocsAndRaisingStatus, f.listingNavAndPrices,
       f.periodicAndTemporaryReports, f.resolutionsPersonnelLitigationAndOther])
    (externalFacts := ["十一类法定公开披露信息在对应业务节点的实际披露完备情况。"])

theorem art76_disclosure_scope_iff (f : Art76Facts) :
    (art76PublicDisclosureScope.expected f = .established ↔
      f.coreOfferDocsAndRaisingStatus = .established ∧ f.listingNavAndPrices = .established ∧
      f.periodicAndTemporaryReports = .established ∧
      f.resolutionsPersonnelLitigationAndOther = .established) ∧
    (art76PublicDisclosureScope.expected f = .negated ↔
      f.coreOfferDocsAndRaisingStatus = .negated ∨ f.listingNavAndPrices = .negated ∨
      f.periodicAndTemporaryReports = .negated ∨
      f.resolutionsPersonnelLitigationAndOther = .negated) := by
  simp [art76PublicDisclosureScope, LegalModel.literal, FactStatus.all, fs_and_est, fs_and_neg]

/-- 第 77 条公开披露基金信息五项禁止行为核验事实。 -/
@[legal_model] structure Art77Facts where
  falseMisleadingOrMajorOmission : FactStatus
  predictsInvestmentPerformance : FactStatus
  promisesReturnOrLossBearing : FactStatus
  disparagesOtherInstitutions : FactStatus
  otherProhibitedDisclosureAct : FactStatus

@[legal_model] def art77ProhibitedDisclosureActs : LegalModel (Art77Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 77) "1"
      "公开披露基金信息，不得有下列行为：\n\n（一）虚假记载、误导性陈述或者重大遗漏；\n\n（二）对证券投资业绩进行预测；\n\n（三）违规承诺收益或者承担损失；\n\n（四）诋毁其他基金管理人、基金托管人或者基金销售机构；\n\n（五）法律、行政法规和国务院证券监督管理机构规定禁止的其他行为。")
    "公开披露基金信息存在五项禁止行为中任一项即构成违法（亦被第 56 条第 3 款宣传推介活动直接援引）。"
    "返回 `.established` 表示触发信息披露违法禁止行为，`.negated` 表示五项禁令均未触犯。"
    (fun f => fsAny
      [f.falseMisleadingOrMajorOmission, f.predictsInvestmentPerformance,
       f.promisesReturnOrLossBearing, f.disparagesOtherInstitutions,
       f.otherProhibitedDisclosureAct])
    (externalFacts := ["信息披露文本及宣传推介材料中五类禁止行为的监管核查事实。"])

theorem art77_prohibited_disclosure_iff (f : Art77Facts) :
    (art77ProhibitedDisclosureActs.expected f = .established ↔
      f.falseMisleadingOrMajorOmission = .established ∨
      f.predictsInvestmentPerformance = .established ∨
      f.promisesReturnOrLossBearing = .established ∨
      f.disparagesOtherInstitutions = .established ∨
      f.otherProhibitedDisclosureAct = .established) ∧
    (art77ProhibitedDisclosureActs.expected f = .negated ↔
      f.falseMisleadingOrMajorOmission = .negated ∧
      f.predictsInvestmentPerformance = .negated ∧
      f.promisesReturnOrLossBearing = .negated ∧
      f.disparagesOtherInstitutions = .negated ∧
      f.otherProhibitedDisclosureAct = .negated) := by
  simp [art77ProhibitedDisclosureActs, LegalModel.literal, fsAny, fs_or_est, fs_or_neg]

end CnLaw.Semantics.CivilCommercial.SecuritiesInvestmentFundDisjoint.TradingAndDisclosure
