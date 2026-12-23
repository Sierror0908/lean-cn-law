import CnLaw.Semantics.CivilCommercial.SecuritiesFunds.Common

/-!
# 《中华人民共和国证券投资基金法》第十一章至第十三章 基金服务机构、行业协会与监督管理（第 97–118 条）

正式法名：《中华人民共和国证券投资基金法》（2012 年修订，2015 年 4 月 24 日修正并施行，
法律编号 `cn_03_018`，版别键 `2015-04-24`）。
官方公开文本：https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_f70635e95c74402c878c9f9a0a362c16.html

## 模块范围与阅读导航
本模块完整建模第十一章（第 97–107 条）、第十二章（第 108–111 条）与第十三章（第 112–118 条）
全部 **22 条**（第 119 条已由仓库既有 `Findings` 覆盖，本模块严格排除、零重叠）：
- 第 97–101 条：公募七类服务业务注册/备案准入、销售风险揭示与适当性匹配、销售支付安全及时划付、销售结算资金与基金份额独立性及破产强执隔离与禁挪用、管理人/托管人委托代办范围界分及**法定责任不因委托而免除**；
- 第 102–107 条：电子登记数据权利归属根据与质权登记设立、销户起 **不少于 20 自然年**（`hasReachedCalendarYears`）数据保存备份与防篡改毁损、投顾严禁承诺保底、评价客观防冲突、IT 系统合规与资料提供、律所/会所虚假误导重大遗漏致损与委托人**连带赔偿责任**、应急风控灾备与保密义务；
- 第 108–111 条：行业协会社会团体法人属性及强制加入（管理人/托管人）vs 自愿加入（服务机构）二分、会员大会与选举理事会、章程制定报备、协会八项自律与私募登记备案职责；
- 第 112–118 条：证监会七项监管职责、七项调查检查措施（冻结查封与限制买卖须**主要负责人批准**，限制买卖单次 ≤ **15 个交易日**、复杂案情可延长 ≤ **15 个交易日**、总上限 **30 个交易日**）、执法人员 **不少于 2 人** 与出示证件保密义务、监管廉洁自律、被查方配合义务、涉嫌犯罪移送司法机关、在职及离职后《公务员法》期限内旋转门禁止。
-/

namespace CnLaw.Semantics.CivilCommercial.SecuritiesInvestmentFundDisjoint.ServiceProvidersAndAssociation
open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.LegalModel
open CnLaw.Semantics.CivilCommercial.SecuritiesInvestmentFundDisjoint

/-! ## 第 97–101 条 · 基金服务机构准入、适当性、支付独立性与委托不免责 -/

/-- 第 97 条公募基金服务机构注册或备案准入核验事实。 -/
@[legal_model] structure Art97Facts where
  engagesInPublicFundServiceBusiness : FactStatus
  registeredOrFiledPerCsrcRules : FactStatus

@[legal_model] def art97ServiceProviderEntry : LegalModel (Art97Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 97) "1"
      "从事公开募集基金的销售、销售支付、份额登记、估值、投资顾问、评价、信息技术系统服务等基金服务业务的机构，应当按照国务院证券监督管理机构的规定进行注册或者备案。")
    "从事公募基金销售、销售支付、份额登记、估值、投顾、评价、IT 系统服务等业务须按证监会规定完成注册或备案（擅自从事罚则衔接第 136 条）。"
    "具体业务应走注册抑或备案按证监会配套规章核定。"
    (fun f => fsImplies f.engagesInPublicFundServiceBusiness f.registeredOrFiledPerCsrcRules)
    (externalFacts := ["是否从事七类公募基金服务业务及证监会注册/备案状态。"])

theorem art97_service_entry_iff (f : Art97Facts) :
    (art97ServiceProviderEntry.expected f = .established ↔
      f.engagesInPublicFundServiceBusiness = .negated ∨
      f.registeredOrFiledPerCsrcRules = .established) ∧
    (art97ServiceProviderEntry.expected f = .negated ↔
      f.engagesInPublicFundServiceBusiness = .established ∧
      f.registeredOrFiledPerCsrcRules = .negated) := by
  simp [art97ServiceProviderEntry, LegalModel.literal, fs_implies_est, fs_implies_neg]

/-- 第 98 条销售机构风险揭示与适当性匹配核验事实。 -/
@[legal_model] structure Art98Facts where
  fullyDisclosedInvestmentRisks : FactStatus
  productRiskMatchedToInvestorTolerance : FactStatus

@[legal_model] def art98SalesSuitability : LegalModel (Art98Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 98) "1"
      "基金销售机构应当向投资人充分揭示投资风险，并根据投资人的风险承担能力销售不同风险等级的基金产品。")
    "基金销售机构须同时做到充分揭示投资风险且按投资人风险承担能力匹配销售相应风险等级产品（违规罚则衔接第 137 条）。"
    "仅概括提示风险而错配高风险产品，或仅匹配等级而未充分揭示风险，均不满足第 98 条。"
    (fun f => f.fullyDisclosedInvestmentRisks.and f.productRiskMatchedToInvestorTolerance)
    (externalFacts := ["风险揭示留痕充分性及投资人风险测评等级与产品风险等级匹配情况。"])

theorem art98_sales_suitability_iff (f : Art98Facts) :
    (art98SalesSuitability.expected f = .established ↔
      f.fullyDisclosedInvestmentRisks = .established ∧
      f.productRiskMatchedToInvestorTolerance = .established) ∧
    (art98SalesSuitability.expected f = .negated ↔
      f.fullyDisclosedInvestmentRisks = .negated ∨
      f.productRiskMatchedToInvestorTolerance = .negated) := by
  simp [art98SalesSuitability, LegalModel.literal, fs_and_est, fs_and_neg]

/-- 第 99 条基金销售支付机构资金划付义务核验事实。 -/
@[legal_model] structure Art99Facts where
  transferredPerRegulations : FactStatus
  settlementFundsSafeAndTimely : FactStatus

@[legal_model] def art99PaymentSettlement : LegalModel (Art99Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 99) "1"
      "基金销售支付机构应当按照规定办理基金销售结算资金的划付，确保基金销售结算资金安全、及时划付。")
    "销售支付机构须按规定办理销售结算资金划付并确保安全、及时（违规罚则衔接第 138 条）。"
    "两项均须满足。"
    (fun f => f.transferredPerRegulations.and f.settlementFundsSafeAndTimely)
    (externalFacts := ["资金划付合规程序、资金安全与到账时效记录。"])

theorem art99_payment_settlement_iff (f : Art99Facts) :
    (art99PaymentSettlement.expected f = .established ↔
      f.transferredPerRegulations = .established ∧ f.settlementFundsSafeAndTimely = .established) ∧
    (art99PaymentSettlement.expected f = .negated ↔
      f.transferredPerRegulations = .negated ∨ f.settlementFundsSafeAndTimely = .negated) := by
  simp [art99PaymentSettlement, LegalModel.literal, fs_and_est, fs_and_neg]

/-- 第 100 条销售结算资金与基金份额独立性、破产强执隔离与禁挪用核验事实。 -/
@[legal_model] structure Art100Facts where
  providerInBankruptcyOrLiquidation : FactStatus
  debtOfInvestorItself : FactStatus
  otherStatutorySeizureCircumstance : FactStatus
  misappropriationOccurred : FactStatus

/-- 第 100 条输出：破产清算隔离、允许查封冻结扣划强执、发生禁止挪用违法。 -/
@[legal_model] structure Art100Outcome where
  excludedFromProviderEstate : FactStatus
  seizureOrEnforcementPermitted : FactStatus
  misappropriationViolation : FactStatus

@[legal_model] def art100SettlementAssetIndependence : LegalModel (Art100Facts → Art100Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 100) "1"
      "基金销售结算资金、基金份额独立于基金销售机构、基金销售支付机构或者基金份额登记机构的自有财产。基金销售机构、基金销售支付机构或者基金份额登记机构破产或者清算时，基金销售结算资金、基金份额不属于其破产财产或者清算财产。非因投资人本身的债务或者法律规定的其他情形，不得查封、冻结、扣划或者强制执行基金销售结算资金、基金份额。")
    "销售结算资金与基金份额独立于三类服务机构自有财产且不入其破产/清算财产；仅因投资人本身债务或法律规定其他情形方可查封冻结扣划强执；严禁任何单位或个人以任何形式挪用（罚则衔接第 139 条）。"
    "与第 5、7 条基金财产独立性形成全链条隔离保护。"
    (fun f =>
      { excludedFromProviderEstate := f.providerInBankruptcyOrLiquidation
        seizureOrEnforcementPermitted :=
          f.debtOfInvestorItself.or f.otherStatutorySeizureCircumstance
        misappropriationViolation := f.misappropriationOccurred })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 100) "2"
          "基金销售机构、基金销售支付机构、基金份额登记机构应当确保基金销售结算资金、基金份额的安全、独立，禁止任何单位或者个人以任何形式挪用基金销售结算资金、基金份额。",
        .relatedProvision, "第 100 条第 2 款严禁任何形式挪用销售结算资金与基金份额。"⟩])
    (externalFacts := ["服务机构破产清算状态、债务是否属投资人本身债务、法定强执例外及挪用事实。"])

theorem art100_settlement_independence_iff (f : Art100Facts) :
    ((art100SettlementAssetIndependence.expected f).excludedFromProviderEstate = .established ↔
      f.providerInBankruptcyOrLiquidation = .established) ∧
    ((art100SettlementAssetIndependence.expected f).excludedFromProviderEstate = .negated ↔
      f.providerInBankruptcyOrLiquidation = .negated) ∧
    ((art100SettlementAssetIndependence.expected f).seizureOrEnforcementPermitted = .established ↔
      f.debtOfInvestorItself = .established ∨ f.otherStatutorySeizureCircumstance = .established) ∧
    ((art100SettlementAssetIndependence.expected f).seizureOrEnforcementPermitted = .negated ↔
      f.debtOfInvestorItself = .negated ∧ f.otherStatutorySeizureCircumstance = .negated) ∧
    ((art100SettlementAssetIndependence.expected f).misappropriationViolation = .established ↔
      f.misappropriationOccurred = .established) ∧
    ((art100SettlementAssetIndependence.expected f).misappropriationViolation = .negated ↔
      f.misappropriationOccurred = .negated) := by
  simp [art100SettlementAssetIndependence, LegalModel.literal, fs_or_est, fs_or_neg]

/-- 第 101 条管理人/托管人委托代办范围与法定责任不因委托而免除核验事实。 -/
@[legal_model] structure Art101Facts where
  entrustedToServiceProvider : FactStatus
  withinManagerDelegableScope : FactStatus
  withinCustodianDelegableScope : FactStatus
  statutoryLiabilityOriginated : FactStatus

/-- 第 101 条输出：管理人委托合法、托管人委托合法、原受托人法定责任仍存续（不受委托免除）。 -/
@[legal_model] structure Art101Outcome where
  managerDelegationPermitted : FactStatus
  custodianDelegationPermitted : FactStatus
  statutoryLiabilityRetained : FactStatus

@[legal_model] def art101DelegationNonExemption : LegalModel (Art101Facts → Art101Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 101) "1"
      "基金管理人可以委托基金服务机构代为办理基金的份额登记、核算、估值、投资顾问等事项，基金托管人可以委托基金服务机构代为办理基金的核算、估值、复核等事项，但基金管理人、基金托管人依法应当承担的责任不因委托而免除。")
    "管理人可委托份额登记、核算、估值、投顾等事项，托管人可委托核算、估值、复核等事项，但无论是否委托，管理人与托管人依法应当承担的法定责任绝不因委托而免除。"
    "精确刻画法定责任存续完全独立于 `entrustedToServiceProvider`。"
    (fun f =>
      { managerDelegationPermitted := fsImplies f.entrustedToServiceProvider f.withinManagerDelegableScope
        custodianDelegationPermitted := fsImplies f.entrustedToServiceProvider f.withinCustodianDelegableScope
        statutoryLiabilityRetained := f.statutoryLiabilityOriginated })
    (externalFacts := ["是否委托基金服务机构、委托事项范围及管理人/托管人原法定责任是否成立。"])

theorem art101_delegation_non_exemption_iff (f : Art101Facts) :
    ((art101DelegationNonExemption.expected f).managerDelegationPermitted = .established ↔
      f.entrustedToServiceProvider = .negated ∨ f.withinManagerDelegableScope = .established) ∧
    ((art101DelegationNonExemption.expected f).managerDelegationPermitted = .negated ↔
      f.entrustedToServiceProvider = .established ∧ f.withinManagerDelegableScope = .negated) ∧
    ((art101DelegationNonExemption.expected f).custodianDelegationPermitted = .established ↔
      f.entrustedToServiceProvider = .negated ∨ f.withinCustodianDelegableScope = .established) ∧
    ((art101DelegationNonExemption.expected f).custodianDelegationPermitted = .negated ↔
      f.entrustedToServiceProvider = .established ∧ f.withinCustodianDelegableScope = .negated) ∧
    ((art101DelegationNonExemption.expected f).statutoryLiabilityRetained = .established ↔
      f.statutoryLiabilityOriginated = .established) ∧
    ((art101DelegationNonExemption.expected f).statutoryLiabilityRetained = .negated ↔
      f.statutoryLiabilityOriginated = .negated) := by
  simp [art101DelegationNonExemption, LegalModel.literal, fs_implies_est, fs_implies_neg]

/-! ## 第 102–107 条 · 份额登记（20 年保存）、投顾/评价/IT、律所会所连带赔偿与灾备保密 -/

/-- 第 102 条份额登记归属、质权登记设立与自销户起不少于 20 自然年数据保存核验事实。 -/
@[legal_model] structure Art102Facts where
  pledgeRegisteredByRegistrar : FactStatus
  accountClosureDate : Ymd
  retentionEndDate : Ymd
  backedUpToCsrcDesignatedBody : FactStatus
  dataTrueAccurateComplete : FactStatus
  concealedForgedAlteredOrDestroyed : FactStatus

/-- 第 102 条输出：基金份额质权设立、20 年保存与备份合规、数据完整性合规。 -/
@[legal_model] structure Art102Outcome where
  pledgeCreated : FactStatus
  retentionAndBackupCompliant : FactStatus
  dataIntegrityCompliant : FactStatus

@[legal_model] def art102UnitRegistrationAndRetention : LegalModel (Art102Facts → Art102Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 102) "1"
      "基金份额登记机构以电子介质登记的数据，是基金份额持有人权利归属的根据。基金份额持有人以基金份额出质的，质权自基金份额登记机构办理出质登记时设立。")
    "基金份额质权自登记机构办理出质登记时设立；登记机构须妥善保存并备份至证监会认定机构，保存期限自基金账户销户之日起不少于 20 自然年（`hasReachedCalendarYears ... 20` 精确核验），并确保真实准确完整且不得隐匿伪造篡改毁损。"
    "两类数据违法行为的分级罚则衔接第 140 条第 1、2 款。"
    (fun f =>
      let kept20Years := fsOfOptionBool (hasReachedCalendarYears f.accountClosureDate f.retentionEndDate 20)
      { pledgeCreated := f.pledgeRegisteredByRegistrar
        retentionAndBackupCompliant := kept20Years.and f.backedUpToCsrcDesignatedBody
        dataIntegrityCompliant :=
          f.dataTrueAccurateComplete.and f.concealedForgedAlteredOrDestroyed.not })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 102) "2"
          "基金份额登记机构应当妥善保存登记数据，并将基金份额持有人名称、身份信息及基金份额明细等数据备份至国务院证券监督管理机构认定的机构。其保存期限自基金账户销户之日起不得少于二十年。",
        .relatedProvision, "第 102 条第 2 款确立 20 自然年保存期限与指定机构备份义务。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 102) "3"
          "基金份额登记机构应当保证登记数据的真实、准确、完整，不得隐匿、伪造、篡改或者毁损。",
        .relatedProvision, "第 102 条第 3 款确立数据真实准确完整与禁止毁损篡改红线。"⟩])
    (externalFacts := ["质押登记记录、销户日期与保存截止日期、证监会认定备份机构回执及数据完整性核查。"])

theorem art102_registration_retention_iff (f : Art102Facts) :
    ((art102UnitRegistrationAndRetention.expected f).pledgeCreated = .established ↔
      f.pledgeRegisteredByRegistrar = .established) ∧
    ((art102UnitRegistrationAndRetention.expected f).pledgeCreated = .negated ↔
      f.pledgeRegisteredByRegistrar = .negated) ∧
    ((art102UnitRegistrationAndRetention.expected f).retentionAndBackupCompliant = .established ↔
      hasReachedCalendarYears f.accountClosureDate f.retentionEndDate 20 = some true ∧
      f.backedUpToCsrcDesignatedBody = .established) ∧
    ((art102UnitRegistrationAndRetention.expected f).retentionAndBackupCompliant = .negated ↔
      hasReachedCalendarYears f.accountClosureDate f.retentionEndDate 20 = some false ∨
      f.backedUpToCsrcDesignatedBody = .negated) ∧
    ((art102UnitRegistrationAndRetention.expected f).dataIntegrityCompliant = .established ↔
      f.dataTrueAccurateComplete = .established ∧ f.concealedForgedAlteredOrDestroyed = .negated) ∧
    ((art102UnitRegistrationAndRetention.expected f).dataIntegrityCompliant = .negated ↔
      f.dataTrueAccurateComplete = .negated ∨ f.concealedForgedAlteredOrDestroyed = .established) := by
  simp only [art102UnitRegistrationAndRetention, LegalModel.literal,
    fs_and_est, fs_and_neg, fs_not_est, fs_not_neg, fsOfOptionBool_est, fsOfOptionBool_neg]
  grind

/-- 第 103 条基金投资顾问合规核验事实。 -/
@[legal_model] structure Art103Facts where
  hasReasonableBasisAndTruthfulStatement : FactStatus
  promisesOrGuaranteesReturn : FactStatus
  harmsClientLawfulRights : FactStatus

@[legal_model] def art103InvestmentAdvisoryConduct : LegalModel (Art103Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 103) "1"
      "基金投资顾问机构及其从业人员提供基金投资顾问服务，应当具有合理的依据，对其服务能力和经营业绩进行如实陈述，不得以任何方式承诺或者保证投资收益，不得损害服务对象的合法权益。")
    "基金投顾机构及从业人员须具备合理依据并如实陈述服务能力与业绩，严禁任何方式承诺或保证投资收益，且不得损害服务对象合法权益（罚则衔接第 141 条）。"
    "三项条件缺一即构成违规。"
    (fun f => FactStatus.all
      [f.hasReasonableBasisAndTruthfulStatement, f.promisesOrGuaranteesReturn.not,
       f.harmsClientLawfulRights.not])
    (externalFacts := ["投顾建议合理依据、宣传陈述真实性、是否存在收益承诺及是否损害客户权益。"])

theorem art103_advisory_iff (f : Art103Facts) :
    (art103InvestmentAdvisoryConduct.expected f = .established ↔
      f.hasReasonableBasisAndTruthfulStatement = .established ∧
      f.promisesOrGuaranteesReturn = .negated ∧ f.harmsClientLawfulRights = .negated) ∧
    (art103InvestmentAdvisoryConduct.expected f = .negated ↔
      f.hasReasonableBasisAndTruthfulStatement = .negated ∨
      f.promisesOrGuaranteesReturn = .established ∨ f.harmsClientLawfulRights = .established) := by
  simp [art103InvestmentAdvisoryConduct, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_not_est, fs_not_neg]

/-- 第 104 条基金评价机构执业规范事实。 -/
@[legal_model] structure Art104Facts where
  objectiveFairAndPerRules : FactStatus
  misleadsInvestors : FactStatus
  preventsConflictOfInterest : FactStatus

@[legal_model] def art104FundRatingConduct : LegalModel (Art104Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 104) "1"
      "基金评价机构及其从业人员应当客观公正，按照依法制定的业务规则开展基金评价业务，禁止误导投资人，防范可能发生的利益冲突。")
    "基金评价机构及从业人员须客观公正、依规执业、不得误导投资人且防范利益冲突（罚则衔接第 141 条）。"
    "三项条件均须同时满足。"
    (fun f => FactStatus.all
      [f.objectiveFairAndPerRules, f.misleadsInvestors.not, f.preventsConflictOfInterest])
    (externalFacts := ["评价方法客观性及合规性、是否误导投资人及利益冲突防范机制。"])

theorem art104_rating_iff (f : Art104Facts) :
    (art104FundRatingConduct.expected f = .established ↔
      f.objectiveFairAndPerRules = .established ∧ f.misleadsInvestors = .negated ∧
      f.preventsConflictOfInterest = .established) ∧
    (art104FundRatingConduct.expected f = .negated ↔
      f.objectiveFairAndPerRules = .negated ∨ f.misleadsInvestors = .established ∨
      f.preventsConflictOfInterest = .negated) := by
  simp [art104FundRatingConduct, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_not_est, fs_not_neg]

/-- 第 105 条信息技术系统合规及向证监会提供系统资料事实。 -/
@[legal_model] structure Art105Facts where
  itSystemMeetsRequirements : FactStatus
  csrcRequestedSystemMaterials : FactStatus
  itProviderSubmittedAccurateMaterials : FactStatus

@[legal_model] def art105ItSystemCompliance : LegalModel (Art105Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 105) "1"
      "基金管理人、基金托管人、基金服务机构的信息技术系统，应当符合规定的要求。国务院证券监督管理机构可以要求信息技术系统服务机构提供该信息技术系统的相关资料。")
    "管理人、托管人与服务机构信息技术系统须符合规定要求，且证监会要求提供系统资料时 IT 服务机构须依法如实提供（罚则衔接第 142 条）。"
    "未收到证监会资料要求时仅核验系统本身合规性。"
    (fun f =>
      f.itSystemMeetsRequirements.and
        (fsImplies f.csrcRequestedSystemMaterials f.itProviderSubmittedAccurateMaterials))
    (externalFacts := ["信息系统合规验收状态、证监会资料调取通知及 IT 服务机构提交记录。"])

theorem art105_it_system_iff (f : Art105Facts) :
    (art105ItSystemCompliance.expected f = .established ↔
      f.itSystemMeetsRequirements = .established ∧
      (f.csrcRequestedSystemMaterials = .negated ∨
        f.itProviderSubmittedAccurateMaterials = .established)) ∧
    (art105ItSystemCompliance.expected f = .negated ↔
      f.itSystemMeetsRequirements = .negated ∨
      (f.csrcRequestedSystemMaterials = .established ∧
        f.itProviderSubmittedAccurateMaterials = .negated)) := by
  simp only [art105ItSystemCompliance, LegalModel.literal,
    fs_and_est, fs_and_neg, fs_implies_est, fs_implies_neg]
  grind

/-- 第 106 条律所/会所勤勉尽责核查及虚假/误导/重大遗漏致损连带赔偿责任事实。 -/
@[legal_model] structure Art106Facts where
  diligentlyVerifiedSourceMaterials : FactStatus
  documentHasFalseMisleadingOrOmission : FactStatus
  causedPropertyLossToOthers : FactStatus

/-- 第 106 条输出：核查勤勉尽责合规、与委托人承担连带赔偿责任。 -/
@[legal_model] structure Art106Outcome where
  diligenceDutyCompliant : FactStatus
  jointAndSeveralLiabilityWithPrincipal : FactStatus

@[legal_model] def art106LawAndAccountingFirmLiability : LegalModel (Art106Facts → Art106Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 106) "1"
      "律师事务所、会计师事务所接受基金管理人、基金托管人的委托，为有关基金业务活动出具法律意见书、审计报告、内部控制评价报告等文件，应当勤勉尽责，对所依据的文件资料内容的真实性、准确性、完整性进行核查和验证。其制作、出具的文件有虚假记载、误导性陈述或者重大遗漏，给他人财产造成损失的，应当与委托人承担连带赔偿责任。")
    "律所与会所须勤勉尽责核查验证所依据资料；其出具文件存在虚假记载、误导性陈述或重大遗漏且给他人财产造成损失的，与委托人承担连带赔偿责任（行政罚则衔接第 143 条）。"
    "精准区分过错/勤勉履责核查与对外连带赔偿触发条件（民事举证倒置抗辩另结合《民法典》与证券虚假陈述司法解释核定）。"
    (fun f =>
      { diligenceDutyCompliant := f.diligentlyVerifiedSourceMaterials
        jointAndSeveralLiabilityWithPrincipal :=
          f.documentHasFalseMisleadingOrOmission.and f.causedPropertyLossToOthers })
    (externalFacts := ["核查验证工作底稿勤勉程度、出具文件是否存在虚假误导或重大遗漏及他人财产损失因果关系。"])

theorem art106_intermediary_liability_iff (f : Art106Facts) :
    ((art106LawAndAccountingFirmLiability.expected f).diligenceDutyCompliant = .established ↔
      f.diligentlyVerifiedSourceMaterials = .established) ∧
    ((art106LawAndAccountingFirmLiability.expected f).diligenceDutyCompliant = .negated ↔
      f.diligentlyVerifiedSourceMaterials = .negated) ∧
    ((art106LawAndAccountingFirmLiability.expected f).jointAndSeveralLiabilityWithPrincipal = .established ↔
      f.documentHasFalseMisleadingOrOmission = .established ∧
      f.causedPropertyLossToOthers = .established) ∧
    ((art106LawAndAccountingFirmLiability.expected f).jointAndSeveralLiabilityWithPrincipal = .negated ↔
      f.documentHasFalseMisleadingOrOmission = .negated ∨
      f.causedPropertyLossToOthers = .negated) := by
  simp [art106LawAndAccountingFirmLiability, LegalModel.literal, fs_and_est, fs_and_neg]

/-- 第 107 条基金服务机构应急风控、灾备系统与非公开信息保密核验事实。 -/
@[legal_model] structure Art107Facts where
  diligentAndFaithful : FactStatus
  emergencyRiskAndDisasterRecoveryEstablished : FactStatus
  leakedNonPublicHolderOrOpsInfo : FactStatus

@[legal_model] def art107ServiceProviderRiskAndConfidentiality : LegalModel (Art107Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 107) "1"
      "基金服务机构应当勤勉尽责、恪尽职守，建立应急等风险管理制度和灾难备份系统，不得泄露与基金份额持有人、基金投资运作相关的非公开信息。")
    "基金服务机构须勤勉尽责、建立应急风控制度与灾难备份系统且不得泄露持有人及投资运作非公开信息（罚则衔接第 144 条）。"
    "三项条件缺一即构成违规。"
    (fun f => FactStatus.all
      [f.diligentAndFaithful, f.emergencyRiskAndDisasterRecoveryEstablished,
       f.leakedNonPublicHolderOrOpsInfo.not])
    (externalFacts := ["勤勉履职记录、应急风控与灾备系统验收及是否存在非公开信息泄露。"])

theorem art107_risk_confidentiality_iff (f : Art107Facts) :
    (art107ServiceProviderRiskAndConfidentiality.expected f = .established ↔
      f.diligentAndFaithful = .established ∧
      f.emergencyRiskAndDisasterRecoveryEstablished = .established ∧
      f.leakedNonPublicHolderOrOpsInfo = .negated) ∧
    (art107ServiceProviderRiskAndConfidentiality.expected f = .negated ↔
      f.diligentAndFaithful = .negated ∨
      f.emergencyRiskAndDisasterRecoveryEstablished = .negated ∨
      f.leakedNonPublicHolderOrOpsInfo = .established) := by
  simp [art107ServiceProviderRiskAndConfidentiality, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_not_est, fs_not_neg]

/-! ## 第 108–111 条 · 基金行业协会性质、强制/自愿入会二分、治理与八项职责 -/

/-- 第 108 条行业协会强制入会（管理人/托管人）vs 自愿入会（服务机构）核验事实。 -/
@[legal_model] structure Art108Facts where
  isManagerOrCustodian : FactStatus
  isServiceProvider : FactStatus
  joinedAssociation : FactStatus

/-- 第 108 条输出：是否负有法定强制入会义务、入会状态是否合规、是否具备自愿入会资格。 -/
@[legal_model] structure Art108Outcome where
  membershipMandatory : FactStatus
  membershipStatusCompliant : FactStatus
  eligibleForOptionalMembership : FactStatus

@[legal_model] def art108AssociationMembership : LegalModel (Art108Facts → Art108Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 108) "1"
      "基金行业协会是证券投资基金行业的自律性组织，是社会团体法人。")
    "基金管理人、基金托管人应当加入基金行业协会（强制义务）；基金服务机构可以加入基金行业协会（自愿权利，未加入不构成违法）。"
    "精确区分“应当加入”与“可以加入”两类主体。"
    (fun f =>
      { membershipMandatory := f.isManagerOrCustodian
        membershipStatusCompliant := fsImplies f.isManagerOrCustodian f.joinedAssociation
        eligibleForOptionalMembership := f.isServiceProvider })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 108) "2"
          "基金管理人、基金托管人应当加入基金行业协会，基金服务机构可以加入基金行业协会。",
        .relatedProvision, "第 108 条第 2 款确立管理人/托管人强制入会与服务机构自愿入会之二分。"⟩])
    (externalFacts := ["机构主体类别（管理人、托管人或服务机构）及协会会员登记状态。"])

theorem art108_membership_iff (f : Art108Facts) :
    ((art108AssociationMembership.expected f).membershipMandatory = .established ↔
      f.isManagerOrCustodian = .established) ∧
    ((art108AssociationMembership.expected f).membershipMandatory = .negated ↔
      f.isManagerOrCustodian = .negated) ∧
    ((art108AssociationMembership.expected f).membershipStatusCompliant = .established ↔
      f.isManagerOrCustodian = .negated ∨ f.joinedAssociation = .established) ∧
    ((art108AssociationMembership.expected f).membershipStatusCompliant = .negated ↔
      f.isManagerOrCustodian = .established ∧ f.joinedAssociation = .negated) ∧
    ((art108AssociationMembership.expected f).eligibleForOptionalMembership = .established ↔
      f.isServiceProvider = .established) ∧
    ((art108AssociationMembership.expected f).eligibleForOptionalMembership = .negated ↔
      f.isServiceProvider = .negated) := by
  simp [art108AssociationMembership, LegalModel.literal, fs_implies_est, fs_implies_neg]

/-- 第 109 条协会治理结构（全体会员大会为权力机构、理事会依章程选举产生）事实。 -/
@[legal_model] structure Art109Facts where
  generalAssemblyComposedOfAllMembers : FactStatus
  councilElectedPerCharter : FactStatus

@[legal_model] def art109AssociationGovernance : LegalModel (Art109Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 109) "1"
      "基金行业协会的权力机构为全体会员组成的会员大会。")
    "基金行业协会须以全体会员组成的会员大会为权力机构，并设立依章程选举产生的理事会。"
    "两项治理结构要件均须满足。"
    (fun f => f.generalAssemblyComposedOfAllMembers.and f.councilElectedPerCharter)
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 109) "2"
          "基金行业协会设理事会。理事会成员依章程的规定由选举产生。",
        .relatedProvision, "第 109 条第 2 款要求设立理事会并依章程选举产生理事。"⟩])
    (externalFacts := ["会员大会组成与理事会选举程序记录。"])

theorem art109_governance_iff (f : Art109Facts) :
    (art109AssociationGovernance.expected f = .established ↔
      f.generalAssemblyComposedOfAllMembers = .established ∧
      f.councilElectedPerCharter = .established) ∧
    (art109AssociationGovernance.expected f = .negated ↔
      f.generalAssemblyComposedOfAllMembers = .negated ∨
      f.councilElectedPerCharter = .negated) := by
  simp [art109AssociationGovernance, LegalModel.literal, fs_and_est, fs_and_neg]

/-- 第 110 条协会章程制定与报证监会备案事实。 -/
@[legal_model] structure Art110Facts where
  charterAdoptedByGeneralAssembly : FactStatus
  charterFiledWithCsrc : FactStatus

@[legal_model] def art110AssociationCharter : LegalModel (Art110Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 110) "1"
      "基金行业协会章程由会员大会制定，并报国务院证券监督管理机构备案。")
    "基金行业协会章程须经会员大会制定并报国务院证券监督管理机构备案。"
    "缺会员大会制定或未报备案均不满足第 110 条。"
    (fun f => f.charterAdoptedByGeneralAssembly.and f.charterFiledWithCsrc)
    (externalFacts := ["会员大会章程表决决议及证监会备案回执。"])

theorem art110_charter_iff (f : Art110Facts) :
    (art110AssociationCharter.expected f = .established ↔
      f.charterAdoptedByGeneralAssembly = .established ∧ f.charterFiledWithCsrc = .established) ∧
    (art110AssociationCharter.expected f = .negated ↔
      f.charterAdoptedByGeneralAssembly = .negated ∨ f.charterFiledWithCsrc = .negated) := by
  simp [art110AssociationCharter, LegalModel.literal, fs_and_est, fs_and_neg]

/-- 第 111 条基金行业协会八项法定职责核验事实。 -/
@[legal_model] structure Art111Facts where
  educatesComplianceAndProtectsMembers : FactStatus
  selfRegulationRulesAndDiscipline : FactStatus
  standardsExamsTrainingAndServices : FactStatus
  disputeMediationAndPrivateFundFiling : FactStatus
  otherCharterDuties : FactStatus

@[legal_model] def art111AssociationDuties : LegalModel (Art111Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 111) "1"
      "基金行业协会履行下列职责：\n\n（一）教育和组织会员遵守有关证券投资的法律、行政法规，维护投资人合法权益；\n\n（二）依法维护会员的合法权益，反映会员的建议和要求；\n\n（三）制定和实施行业自律规则，监督、检查会员及其从业人员的执业行为，对违反自律规则和协会章程的，按照规定给予纪律处分；\n\n（四）制定行业执业标准和业务规范，组织基金从业人员的从业考试、资质管理和业务培训；\n\n（五）提供会员服务，组织行业交流，推动行业创新，开展行业宣传和投资人教育活动；\n\n（六）对会员之间、会员与客户之间发生的基金业务纠纷进行调解；\n\n（七）依法办理非公开募集基金的登记、备案；\n\n（八）协会章程规定的其他职责。")
    "基金行业协会须在八项法定职责范围内开展行业自律、纪律处分、从业考试、纠纷调解及非公开募集基金登记备案等工作。"
    "私募登记与备案分别衔接第 89、94 条。"
    (fun f => FactStatus.all
      [f.educatesComplianceAndProtectsMembers, f.selfRegulationRulesAndDiscipline,
       f.standardsExamsTrainingAndServices, f.disputeMediationAndPrivateFundFiling,
       f.otherCharterDuties])
    (externalFacts := ["协会八项职责的实际履职与授权依据核查。"])

theorem art111_association_duties_iff (f : Art111Facts) :
    (art111AssociationDuties.expected f = .established ↔
      f.educatesComplianceAndProtectsMembers = .established ∧
      f.selfRegulationRulesAndDiscipline = .established ∧
      f.standardsExamsTrainingAndServices = .established ∧
      f.disputeMediationAndPrivateFundFiling = .established ∧
      f.otherCharterDuties = .established) ∧
    (art111AssociationDuties.expected f = .negated ↔
      f.educatesComplianceAndProtectsMembers = .negated ∨
      f.selfRegulationRulesAndDiscipline = .negated ∨
      f.standardsExamsTrainingAndServices = .negated ∨
      f.disputeMediationAndPrivateFundFiling = .negated ∨
      f.otherCharterDuties = .negated) := by
  simp [art111AssociationDuties, LegalModel.literal, FactStatus.all, fs_and_est, fs_and_neg]

/-! ## 第 112–118 条 · 证监会监管职责、七项检查措施（15+15 交易日上限）、双人执法与旋转门禁止 -/

/-- 第 112 条国务院证券监督管理机构七项法定监管职责事实。 -/
@[legal_model] structure Art112Facts where
  rulemakingAndLicensing : FactStatus
  fundFilingAndEnforcementAnnouncement : FactStatus
  practitionerStandardsAndDisclosureSupervision : FactStatus
  associationGuidanceAndOtherStatutoryDuties : FactStatus

@[legal_model] def art112CsrcSupervisoryDuties : LegalModel (Art112Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 112) "1"
      "国务院证券监督管理机构依法履行下列职责：\n\n（一）制定有关证券投资基金活动监督管理的规章、规则，并行使审批、核准或者注册权；\n\n（二）办理基金备案；\n\n（三）对基金管理人、基金托管人及其他机构从事证券投资基金活动进行监督管理，对违法行为进行查处，并予以公告；\n\n（四）制定基金从业人员的资格标准和行为准则，并监督实施；\n\n（五）监督检查基金信息的披露情况；\n\n（六）指导和监督基金行业协会的活动；\n\n（七）法律、行政法规规定的其他职责。")
    "国务院证券监督管理机构依法履行规章制定与审批核准注册、基金备案、监管查处公告、从业标准、信息披露监督、指导监督行业协会及其他法定职责。"
    "各项职责行使须遵循法定程序（第 113–118 条）。"
    (fun f => FactStatus.all
      [f.rulemakingAndLicensing, f.fundFilingAndEnforcementAnnouncement,
       f.practitionerStandardsAndDisclosureSupervision,
       f.associationGuidanceAndOtherStatutoryDuties])
    (externalFacts := ["证监会七项监管职责的依法履职与授权依据。"])

theorem art112_csrc_duties_iff (f : Art112Facts) :
    (art112CsrcSupervisoryDuties.expected f = .established ↔
      f.rulemakingAndLicensing = .established ∧
      f.fundFilingAndEnforcementAnnouncement = .established ∧
      f.practitionerStandardsAndDisclosureSupervision = .established ∧
      f.associationGuidanceAndOtherStatutoryDuties = .established) ∧
    (art112CsrcSupervisoryDuties.expected f = .negated ↔
      f.rulemakingAndLicensing = .negated ∨
      f.fundFilingAndEnforcementAnnouncement = .negated ∨
      f.practitionerStandardsAndDisclosureSupervision = .negated ∨
      f.associationGuidanceAndOtherStatutoryDuties = .negated) := by
  simp [art112CsrcSupervisoryDuties, LegalModel.literal, FactStatus.all, fs_and_est, fs_and_neg]

/-- 第 113 条证监会七项执法措施程序与交易日上限核验事实。 -/
@[legal_model] structure Art113Facts where
  lawfullyPerformingDuties : FactStatus
  evidenceOfAssetOrEvidenceRisk : FactStatus
  approvedByCsrcChief : FactStatus
  investigatingMajorSecuritiesViolation : FactStatus
  caseIsComplex : FactStatus
  tradingRestrictionTradingDays : Nat

/-- 第 113 条输出：常规五项检查取证措施合法、第（六）项冻结查封合法、第（七）项限制买卖合法（含 15 / 30 交易日上限）。 -/
@[legal_model] structure Art113Outcome where
  standardInspectionMeasuresPermitted : FactStatus
  freezeOrSealPermitted : FactStatus
  tradingRestrictionPermitted : FactStatus

@[legal_model] def art113CsrcEnforcementMeasures : LegalModel (Art113Facts → Art113Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 113) "1"
      "国务院证券监督管理机构依法履行职责，有权采取下列措施：\n\n（一）对基金管理人、基金托管人、基金服务机构进行现场检查，并要求其报送有关的业务资料；\n\n（二）进入涉嫌违法行为发生场所调查取证；\n\n（三）询问当事人和与被调查事件有关的单位和个人，要求其对与被调查事件有关的事项作出说明；\n\n（四）查阅、复制与被调查事件有关的财产权登记、通讯记录等资料；\n\n（五）查阅、复制当事人和与被调查事件有关的单位和个人的证券交易记录、登记过户记录、财务会计资料及其他相关文件和资料；对可能被转移、隐匿或者毁损的文件和资料，可以予以封存；\n\n（六）查询当事人和与被调查事件有关的单位和个人的资金账户、证券账户和银行账户；对有证据证明已经或者可能转移或者隐匿违法资金、证券等涉案财产或者隐匿、伪造、毁损重要证据的，经国务院证券监督管理机构主要负责人批准，可以冻结或者查封；\n\n（七）在调查操纵证券市场、内幕交易等重大证券违法行为时，经国务院证券监督管理机构主要负责人批准，可以限制被调查事件当事人的证券买卖，但限制的期限不得超过十五个交易日；案情复杂的，可以延长十五个交易日。")
    "第（一）至（五）项常规检查取证措施依法履职即可采取；第（六）项冻结/查封须有证据证明转移隐匿或毁损风险并经证监会主要负责人批准；第（七）项限制证券买卖须系调查操纵市场/内幕交易等重大违法、经主要负责人批准，且一般不得超过 15 个交易日、案情复杂时延长后总计不得超过 30 个交易日（交易日非自然日，按精确交易日计数核验）。"
    "严格区分 15 个交易日基准上限与案情复杂 30 个交易日总上限。"
    (fun f =>
      let within15 := FactStatus.ofBool (decide (f.tradingRestrictionTradingDays ≤ 15))
      let within30 := FactStatus.ofBool (decide (f.tradingRestrictionTradingDays ≤ 30))
      let durationOk := within15.or (f.caseIsComplex.and within30)
      { standardInspectionMeasuresPermitted := f.lawfullyPerformingDuties
        freezeOrSealPermitted :=
          FactStatus.all [f.lawfullyPerformingDuties, f.evidenceOfAssetOrEvidenceRisk, f.approvedByCsrcChief]
        tradingRestrictionPermitted :=
          FactStatus.all
            [f.lawfullyPerformingDuties, f.investigatingMajorSecuritiesViolation,
             f.approvedByCsrcChief, durationOk] })
    (externalFacts := ["是否依法履职、转移隐匿毁损证据、证监会主要负责人批准文件、是否属重大违法及案情复杂认定、限制买卖交易日数。"])

theorem art113_enforcement_measures_iff (f : Art113Facts) :
    ((art113CsrcEnforcementMeasures.expected f).standardInspectionMeasuresPermitted = .established ↔
      f.lawfullyPerformingDuties = .established) ∧
    ((art113CsrcEnforcementMeasures.expected f).standardInspectionMeasuresPermitted = .negated ↔
      f.lawfullyPerformingDuties = .negated) ∧
    ((art113CsrcEnforcementMeasures.expected f).freezeOrSealPermitted = .established ↔
      f.lawfullyPerformingDuties = .established ∧ f.evidenceOfAssetOrEvidenceRisk = .established ∧
      f.approvedByCsrcChief = .established) ∧
    ((art113CsrcEnforcementMeasures.expected f).freezeOrSealPermitted = .negated ↔
      f.lawfullyPerformingDuties = .negated ∨ f.evidenceOfAssetOrEvidenceRisk = .negated ∨
      f.approvedByCsrcChief = .negated) ∧
    ((art113CsrcEnforcementMeasures.expected f).tradingRestrictionPermitted = .established ↔
      f.lawfullyPerformingDuties = .established ∧
      f.investigatingMajorSecuritiesViolation = .established ∧
      f.approvedByCsrcChief = .established ∧
      (f.tradingRestrictionTradingDays ≤ 15 ∨
        (f.caseIsComplex = .established ∧ f.tradingRestrictionTradingDays ≤ 30))) ∧
    ((art113CsrcEnforcementMeasures.expected f).tradingRestrictionPermitted = .negated ↔
      f.lawfullyPerformingDuties = .negated ∨
      f.investigatingMajorSecuritiesViolation = .negated ∨
      f.approvedByCsrcChief = .negated ∨
      (15 < f.tradingRestrictionTradingDays ∧
        (f.caseIsComplex = .negated ∨ 30 < f.tradingRestrictionTradingDays))) := by
  simp only [art113CsrcEnforcementMeasures, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_or_est, fs_or_neg, fs_ofBool_est, fs_ofBool_neg,
    decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_le]
  grind

/-- 第 114 条双人执法（不少于 2 人）、出示合法证件与商业秘密保密义务事实。 -/
@[legal_model] structure Art114Facts where
  inspectorCount : Nat
  lawfulCredentialsShown : FactStatus
  tradeSecretsKeptConfidential : FactStatus

@[legal_model] def art114InspectionProcedureAndConfidentiality : LegalModel (Art114Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 114) "1"
      "国务院证券监督管理机构工作人员依法履行职责，进行调查或者检查时，不得少于二人，并应当出示合法证件；对调查或者检查中知悉的商业秘密负有保密的义务。")
    "证监会工作人员进行调查或检查时，人数不得少于 2 人（`2 ≤ inspectorCount`），并须出示合法证件且对知悉的商业秘密保密。"
    "单人检查或未出示证件即违反第 114 条程序底线。"
    (fun f =>
      FactStatus.all
        [FactStatus.ofBool (decide (2 ≤ f.inspectorCount)),
         f.lawfulCredentialsShown, f.tradeSecretsKeptConfidential])
    (externalFacts := ["实际到场执法人员人数、出示合法证件记录及商业秘密保密履行情况。"])

theorem art114_inspection_procedure_iff (f : Art114Facts) :
    (art114InspectionProcedureAndConfidentiality.expected f = .established ↔
      2 ≤ f.inspectorCount ∧ f.lawfulCredentialsShown = .established ∧
      f.tradeSecretsKeptConfidential = .established) ∧
    (art114InspectionProcedureAndConfidentiality.expected f = .negated ↔
      f.inspectorCount < 2 ∨ f.lawfulCredentialsShown = .negated ∨
      f.tradeSecretsKeptConfidential = .negated) := by
  simp only [art114InspectionProcedureAndConfidentiality, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_ofBool_est, fs_ofBool_neg,
    decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_le]
  grind

/-- 第 115 条监管人员忠于职守、依法办事、公正廉洁、接受监督与不得谋私事实。 -/
@[legal_model] structure Art115Facts where
  faithfulLawfulImpartialClean : FactStatus
  acceptsSupervision : FactStatus
  seeksPrivateGainUsingOffice : FactStatus

@[legal_model] def art115RegulatorIntegrity : LegalModel (Art115Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 115) "1"
      "国务院证券监督管理机构工作人员应当忠于职守，依法办事，公正廉洁，接受监督，不得利用职务牟取私利。")
    "证监会工作人员须忠于职守、依法办事、公正廉洁、接受监督且不得利用职务牟取私利（违规处分衔接第 146 条）。"
    "三项均须满足。"
    (fun f => FactStatus.all
      [f.faithfulLawfulImpartialClean, f.acceptsSupervision, f.seeksPrivateGainUsingOffice.not])
    (externalFacts := ["监管人员廉洁自律与履职监督核查记录。"])

theorem art115_regulator_integrity_iff (f : Art115Facts) :
    (art115RegulatorIntegrity.expected f = .established ↔
      f.faithfulLawfulImpartialClean = .established ∧ f.acceptsSupervision = .established ∧
      f.seeksPrivateGainUsingOffice = .negated) ∧
    (art115RegulatorIntegrity.expected f = .negated ↔
      f.faithfulLawfulImpartialClean = .negated ∨ f.acceptsSupervision = .negated ∨
      f.seeksPrivateGainUsingOffice = .established) := by
  simp [art115RegulatorIntegrity, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_not_est, fs_not_neg]

/-- 第 116 条被调查检查单位和个人配合、如实提供、不得拒绝阻碍隐瞒义务事实。 -/
@[legal_model] structure Art116Facts where
  cooperatesAndProvidesTruthfully : FactStatus
  refusesObstructsOrConceals : FactStatus

@[legal_model] def art116CooperationDuty : LegalModel (Art116Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 116) "1"
      "国务院证券监督管理机构依法履行职责时，被调查、检查的单位和个人应当配合，如实提供有关文件和资料，不得拒绝、阻碍和隐瞒。")
    "被调查检查单位与个人须配合并如实提供资料，且不得拒绝、阻碍或隐瞒（非暴力拒绝阻碍衔接第 147 条治安处罚）。"
    "两要件缺一即构成违反配合义务。"
    (fun f => f.cooperatesAndProvidesTruthfully.and f.refusesObstructsOrConceals.not)
    (externalFacts := ["被查对象配合提供资料情况及是否存在拒绝、阻碍、隐瞒行为。"])

theorem art116_cooperation_iff (f : Art116Facts) :
    (art116CooperationDuty.expected f = .established ↔
      f.cooperatesAndProvidesTruthfully = .established ∧ f.refusesObstructsOrConceals = .negated) ∧
    (art116CooperationDuty.expected f = .negated ↔
      f.cooperatesAndProvidesTruthfully = .negated ∨ f.refusesObstructsOrConceals = .established) := by
  simp [art116CooperationDuty, LegalModel.literal,
    fs_and_est, fs_and_neg, fs_not_est, fs_not_neg]

/-- 第 117 条发现违法行为涉嫌犯罪应当移送司法机关处理核验事实。 -/
@[legal_model] structure Art117Facts where
  violationSuspectedOfCrime : FactStatus
  transferredToJudicialAuthority : FactStatus

@[legal_model] def art117CriminalReferral : LegalModel (Art117Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 117) "1"
      "国务院证券监督管理机构依法履行职责，发现违法行为涉嫌犯罪的，应当将案件移送司法机关处理。")
    "证监会依法履职发现违法行为涉嫌犯罪时，负有强制移送司法机关处理的法定职责。"
    "未涉嫌犯罪时不触发本条移送义务。"
    (fun f => fsImplies f.violationSuspectedOfCrime f.transferredToJudicialAuthority)
    (externalFacts := ["违法行为是否涉嫌犯罪及是否已履行司法移送程序。"])

theorem art117_criminal_referral_iff (f : Art117Facts) :
    (art117CriminalReferral.expected f = .established ↔
      f.violationSuspectedOfCrime = .negated ∨ f.transferredToJudicialAuthority = .established) ∧
    (art117CriminalReferral.expected f = .negated ↔
      f.violationSuspectedOfCrime = .established ∧ f.transferredToJudicialAuthority = .negated) := by
  simp [art117CriminalReferral, LegalModel.literal, fs_implies_est, fs_implies_neg]

/-- 第 118 条证监会工作人员在职及离职后《公务员法》规定期限内禁止在被监管机构任职事实。 -/
@[legal_model] structure Art118Facts where
  currentlyInCsrcOffice : FactStatus
  withinCivilServantLawCoolingOffPeriod : FactStatus
  holdsPostInSupervisedInstitution : FactStatus

@[legal_model] def art118RevolvingDoorProhibition : LegalModel (Art118Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 118) "1"
      "国务院证券监督管理机构工作人员在任职期间，或者离职后在《中华人民共和国公务员法》规定的期限内，不得在被监管的机构中担任职务。")
    "证监会工作人员在任职期间，或离职后在《公务员法》规定期限内，均不得在被监管机构任职（返回 `.established` 表示触发任职禁止违法）。"
    "《公务员法》规定之具体离职冷却年限（如领导成员 3 年、其他公务员 2 年）另依《公务员法》核定并作为外源事实传入。"
    (fun f =>
      (f.currentlyInCsrcOffice.or f.withinCivilServantLawCoolingOffPeriod).and
        f.holdsPostInSupervisedInstitution)
    (externalFacts := ["是否处于在职状态、是否处于《公务员法》规定离职期限内及是否在被监管机构担任职务。"])

theorem art118_revolving_door_iff (f : Art118Facts) :
    (art118RevolvingDoorProhibition.expected f = .established ↔
      (f.currentlyInCsrcOffice = .established ∨
        f.withinCivilServantLawCoolingOffPeriod = .established) ∧
      f.holdsPostInSupervisedInstitution = .established) ∧
    (art118RevolvingDoorProhibition.expected f = .negated ↔
      (f.currentlyInCsrcOffice = .negated ∧
        f.withinCivilServantLawCoolingOffPeriod = .negated) ∨
      f.holdsPostInSupervisedInstitution = .negated) := by
  simp [art118RevolvingDoorProhibition, LegalModel.literal,
    fs_and_est, fs_and_neg, fs_or_est, fs_or_neg]

end CnLaw.Semantics.CivilCommercial.SecuritiesInvestmentFundDisjoint.ServiceProvidersAndAssociation
