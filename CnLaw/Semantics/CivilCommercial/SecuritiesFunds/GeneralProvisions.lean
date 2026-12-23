import CnLaw.Semantics.CivilCommercial.SecuritiesFunds.Common

/-!
# 《中华人民共和国证券投资基金法》第一章 总则（第 1–11 条）

正式法名：《中华人民共和国证券投资基金法》（2012 年 12 月 28 日第十一届全国人民代表大会常务委员会
第三十次会议修订，2015 年 4 月 24 日第十二届全国人民代表大会常务委员会第十四次会议修正并施行，
法律编号 `cn_03_018`，版别键 `2015-04-24`）。
官方公开文本：https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_f70635e95c74402c878c9f9a0a362c16.html

## 模块范围与阅读导航
本模块完整建模第一章总则全部 **11 条**（第 1–11 条）：
- 第 1–4 条：立法宗旨、境内募集适用域与《信托法》/《证券法》补漏顺位、三方合同权义与公募按份额/私募按约定收益风险非对称、自愿公平诚信与公序良俗红线；
- 第 5–7 条：基金财产独立性与持有人有限责任封顶（精确分额比较与合同依法另约例外）、清算破产隔离、双向抵销禁止与强制执行隔离；
- 第 8–11 条：基金财产投资税收由持有人承担及代扣代缴、忠实勤勉/审慎经营/从业资格义务、基金行业协会法定设立与自律职能、国务院证券监督管理机构及其派出机构授权监管职责。
-/

namespace CnLaw.Semantics.CivilCommercial.SecuritiesInvestmentFundDisjoint.GeneralProvisions
open CnLaw CnLaw.Organization CnLaw.LegalModel
open CnLaw.Semantics.CivilCommercial.SecuritiesInvestmentFundDisjoint

/-! ## 第 1 条 · 立法宗旨与保护对象 -/

/-- 第 1 条：规范基金活动、保护投资人及相关当事人合法权益、促进基金和资本市场健康发展。 -/
@[legal_model] structure Art1Facts where
  regulatesFundActivities : FactStatus
  protectsInvestorsAndParties : FactStatus
  promotesFundAndCapitalMarket : FactStatus

@[legal_model] def art1Purpose : LegalModel (Art1Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 1) "1"
      "为了规范证券投资基金活动，保护投资人及相关当事人的合法权益，促进证券投资基金和资本市场的健康发展，制定本法。")
    "第 1 条确立规范证券投资基金活动、保护投资人及相关当事人合法权益、促进证券投资基金和资本市场健康发展的立法宗旨。"
    "仅用于立法宗旨符合性结构化核验，不单独替代具体请求权或监管要件。"
    (fun f => FactStatus.all
      [f.regulatesFundActivities, f.protectsInvestorsAndParties, f.promotesFundAndCapitalMarket])
    (externalFacts := ["相关行为是否符合第 1 条三项宗旨要素须结合个案认定。"])

theorem art1_purpose_iff (f : Art1Facts) :
    (art1Purpose.expected f = .established ↔
      f.regulatesFundActivities = .established ∧
      f.protectsInvestorsAndParties = .established ∧
      f.promotesFundAndCapitalMarket = .established) ∧
    (art1Purpose.expected f = .negated ↔
      f.regulatesFundActivities = .negated ∨
      f.protectsInvestorsAndParties = .negated ∨
      f.promotesFundAndCapitalMarket = .negated) := by
  simp [art1Purpose, LegalModel.literal, FactStatus.all, fs_and_est, fs_and_neg]

/-! ## 第 2 条 · 适用范围与补漏法律适用顺位 -/

/-- 第 2 条适用范围与补充法适用核验事实。 -/
@[legal_model] structure Art2Facts where
  inPrcTerritory : FactStatus
  publicRaising : FactStatus
  nonPublicRaising : FactStatus
  managedByManager : FactStatus
  custodiedByCustodian : FactStatus
  securitiesInvestmentForHolders : FactStatus
  coveredByThisLaw : FactStatus

/-- 第 2 条输出：本法直接适用、本法未规定时转致《信托法》/《证券法》等补充规范。 -/
@[legal_model] structure Art2Outcome where
  subjectToThisLaw : FactStatus
  fallbackToTrustSecuritiesAndOtherLaws : FactStatus

@[legal_model] def art2ScopeAndFallback : LegalModel (Art2Facts → Art2Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 2) "1"
      "在中华人民共和国境内，公开或者非公开募集资金设立证券投资基金（以下简称基金），由基金管理人管理，基金托管人托管，为基金份额持有人的利益，进行证券投资活动，适用本法；本法未规定的，适用《中华人民共和国信托法》、《中华人民共和国证券法》和其他有关法律、行政法规的规定。")
    "在中华人民共和国境内公开或非公开募集设立基金，由管理人管理、托管人托管并为持有人利益进行证券投资活动适用本法；落入适用域且本法未作规定时，补充适用《信托法》《证券法》及其他有关法律、行政法规。"
    "私募基金依第 88 条合同另有约定不设托管人及第 153 条公司型/合伙型基金另结合特别条文适用。"
    (fun f =>
      let inScope := FactStatus.all
        [f.inPrcTerritory, f.publicRaising.or f.nonPublicRaising,
         f.managedByManager, f.custodiedByCustodian, f.securitiesInvestmentForHolders]
      { subjectToThisLaw := inScope
        fallbackToTrustSecuritiesAndOtherLaws := inScope.and f.coveredByThisLaw.not })
    (externalFacts := ["募集地是否在中国境内、募集方式、管理/托管安排、投资目的是否为持有人利益及本法是否存在明文规定。"])

theorem art2_scope_and_fallback_iff (f : Art2Facts) :
    ((art2ScopeAndFallback.expected f).subjectToThisLaw = .established ↔
      f.inPrcTerritory = .established ∧
      (f.publicRaising = .established ∨ f.nonPublicRaising = .established) ∧
      f.managedByManager = .established ∧
      f.custodiedByCustodian = .established ∧
      f.securitiesInvestmentForHolders = .established) ∧
    ((art2ScopeAndFallback.expected f).subjectToThisLaw = .negated ↔
      f.inPrcTerritory = .negated ∨
      (f.publicRaising = .negated ∧ f.nonPublicRaising = .negated) ∨
      f.managedByManager = .negated ∨
      f.custodiedByCustodian = .negated ∨
      f.securitiesInvestmentForHolders = .negated) ∧
    ((art2ScopeAndFallback.expected f).fallbackToTrustSecuritiesAndOtherLaws = .established ↔
      f.inPrcTerritory = .established ∧
      (f.publicRaising = .established ∨ f.nonPublicRaising = .established) ∧
      f.managedByManager = .established ∧
      f.custodiedByCustodian = .established ∧
      f.securitiesInvestmentForHolders = .established ∧
      f.coveredByThisLaw = .negated) ∧
    ((art2ScopeAndFallback.expected f).fallbackToTrustSecuritiesAndOtherLaws = .negated ↔
      f.inPrcTerritory = .negated ∨
      (f.publicRaising = .negated ∧ f.nonPublicRaising = .negated) ∨
      f.managedByManager = .negated ∨
      f.custodiedByCustodian = .negated ∨
      f.securitiesInvestmentForHolders = .negated ∨
      f.coveredByThisLaw = .established) := by
  simp [art2ScopeAndFallback, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_or_est, fs_or_neg, fs_not_est, fs_not_neg]
  grind

/-! ## 第 3 条 · 合同约定、受托职责及公募/私募收益风险分配二分 -/

/-- 第 3 条：三方权义合同约定、受托履职与公私募收益风险规则核验事实。 -/
@[legal_model] structure Art3Facts where
  rightsAgreedPerLaw : FactStatus
  fiduciaryDutiesPerformedPerLawAndContract : FactStatus
  isPublicFund : FactStatus
  isNonPublicFund : FactStatus
  allocatedProRataByUnits : FactStatus
  allocatedPerContract : FactStatus

/-- 第 3 条输出：合同权义与受托履职合规、公募按份额比例分配、私募按基金合同约定分配。 -/
@[legal_model] structure Art3Outcome where
  fiduciaryFrameworkCompliant : FactStatus
  publicProRataCompliant : FactStatus
  privateContractualCompliant : FactStatus

@[legal_model] def art3RightsAndRiskAllocation : LegalModel (Art3Facts → Art3Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 3) "1"
      "基金管理人、基金托管人和基金份额持有人的权利、义务，依照本法在基金合同中约定。")
    "管理人、托管人与持有人依本法在基金合同中约定权义并履行受托职责；公募基金份额持有人按所持份额享收益担风险，私募基金收益分配与风险承担由基金合同约定。"
    "区分公募强制按份额比例与私募合同意思自治两套分配基准，不直接计算具体分红金额。"
    (fun f =>
      { fiduciaryFrameworkCompliant :=
          f.rightsAgreedPerLaw.and f.fiduciaryDutiesPerformedPerLawAndContract
        publicProRataCompliant := f.isPublicFund.and f.allocatedProRataByUnits
        privateContractualCompliant := f.isNonPublicFund.and f.allocatedPerContract })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 3) "2"
          "基金管理人、基金托管人依照本法和基金合同的约定，履行受托职责。",
        .relatedProvision, "第 3 条第 2 款确立受托职责双依据（本法与基金合同）。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 3) "3"
          "通过公开募集方式设立的基金（以下简称公开募集基金）的基金份额持有人按其所持基金份额享受收益和承担风险，通过非公开募集方式设立的基金（以下简称非公开募集基金）的收益分配和风险承担由基金合同约定。",
        .relatedProvision, "第 3 条第 3 款区分公开募集基金与非公开募集基金收益风险承担规则。"⟩])
    (externalFacts := ["募集方式、合同约定内容及实际收益风险分配是否符合比例或合同约定。"])

theorem art3_rights_and_risk_iff (f : Art3Facts) :
    ((art3RightsAndRiskAllocation.expected f).fiduciaryFrameworkCompliant = .established ↔
      f.rightsAgreedPerLaw = .established ∧
      f.fiduciaryDutiesPerformedPerLawAndContract = .established) ∧
    ((art3RightsAndRiskAllocation.expected f).fiduciaryFrameworkCompliant = .negated ↔
      f.rightsAgreedPerLaw = .negated ∨
      f.fiduciaryDutiesPerformedPerLawAndContract = .negated) ∧
    ((art3RightsAndRiskAllocation.expected f).publicProRataCompliant = .established ↔
      f.isPublicFund = .established ∧ f.allocatedProRataByUnits = .established) ∧
    ((art3RightsAndRiskAllocation.expected f).publicProRataCompliant = .negated ↔
      f.isPublicFund = .negated ∨ f.allocatedProRataByUnits = .negated) ∧
    ((art3RightsAndRiskAllocation.expected f).privateContractualCompliant = .established ↔
      f.isNonPublicFund = .established ∧ f.allocatedPerContract = .established) ∧
    ((art3RightsAndRiskAllocation.expected f).privateContractualCompliant = .negated ↔
      f.isNonPublicFund = .negated ∨ f.allocatedPerContract = .negated) := by
  simp [art3RightsAndRiskAllocation, LegalModel.literal, fs_and_est, fs_and_neg]

/-! ## 第 4 条 · 基本原则与公共利益红线 -/

/-- 第 4 条基本原则核验事实。 -/
@[legal_model] structure Art4Facts where
  voluntary : FactStatus
  fair : FactStatus
  goodFaith : FactStatus
  harmsStateInterest : FactStatus
  harmsSocialPublicInterest : FactStatus

@[legal_model] def art4Principles : LegalModel (Art4Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 4) "1"
      "从事证券投资基金活动，应当遵循自愿、公平、诚实信用的原则，不得损害国家利益和社会公共利益。")
    "从事基金活动须同时遵循自愿、公平、诚实信用三原则，且既不得损害国家利益亦不得损害社会公共利益。"
    "一般原则合规性核验，具体民事无效或行政罚则须结合专门条文。"
    (fun f => FactStatus.all
      [f.voluntary, f.fair, f.goodFaith, f.harmsStateInterest.not, f.harmsSocialPublicInterest.not])
    (externalFacts := ["交易是否自愿公平诚信及是否损害国家利益或社会公共利益。"])

theorem art4_principles_iff (f : Art4Facts) :
    (art4Principles.expected f = .established ↔
      f.voluntary = .established ∧ f.fair = .established ∧ f.goodFaith = .established ∧
      f.harmsStateInterest = .negated ∧ f.harmsSocialPublicInterest = .negated) ∧
    (art4Principles.expected f = .negated ↔
      f.voluntary = .negated ∨ f.fair = .negated ∨ f.goodFaith = .negated ∨
      f.harmsStateInterest = .established ∨ f.harmsSocialPublicInterest = .established) := by
  simp [art4Principles, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_not_est, fs_not_neg]

/-! ## 第 5 条 · 基金财产独立性、有限责任封顶与破产清算隔离 -/

/-- 第 5 条基金财产独立性与持有人有限责任核验事实（金额单位：人民币分）。 -/
@[legal_model] structure Art5Facts where
  isFundPropertyDebt : FactStatus
  contributionCapFen : Nat
  claimedHolderLiabilityFen : Nat
  contractLawfullyAgreesOtherwise : FactStatus
  assetFromFundManagementOrUse : FactStatus
  fiduciaryInLiquidation : FactStatus

/-- 第 5 条四项独立性结论。 -/
@[legal_model] structure Art5Outcome where
  borneByFundProperty : FactStatus
  holderLiabilityWithinDefaultCap : FactStatus
  accruesToFundProperty : FactStatus
  excludedFromFiduciaryLiquidationEstate : FactStatus

@[legal_model] def art5FundPropertyIndependence : LegalModel (Art5Facts → Art5Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 5) "1"
      "基金财产的债务由基金财产本身承担，基金份额持有人以其出资为限对基金财产的债务承担责任。但基金合同依照本法另有约定的，从其约定。")
    "基金财产债务由基金财产本身承担；除基金合同依本法另有约定（如第 93 条无限连带私募基金）外，持有人对基金财产债务的责任不得超过其出资额；因管理运用基金财产取得的财产收益归入基金财产；管理人/托管人解散、撤销或破产清算时基金财产不属于其清算财产。"
    "精确核验出资封顶分额及合同依法另约例外，不替代具体债务数额审计。"
    (fun f =>
      let withinCap := FactStatus.ofBool (decide (f.claimedHolderLiabilityFen ≤ f.contributionCapFen))
      { borneByFundProperty := f.isFundPropertyDebt
        holderLiabilityWithinDefaultCap :=
          f.isFundPropertyDebt.and (f.contractLawfullyAgreesOtherwise.or withinCap)
        accruesToFundProperty := f.assetFromFundManagementOrUse
        excludedFromFiduciaryLiquidationEstate := f.fiduciaryInLiquidation })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 5) "2"
          "基金财产独立于基金管理人、基金托管人的固有财产。基金管理人、基金托管人不得将基金财产归入其固有财产。",
        .relatedProvision, "第 5 条第 2 款确立基金财产与固有财产绝对分离。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 5) "3"
          "基金管理人、基金托管人因基金财产的管理、运用或者其他情形而取得的财产和收益，归入基金财产。",
        .relatedProvision, "第 5 条第 3 款确立基金财产代位物与孳息归入规则。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 5) "4"
          "基金管理人、基金托管人因依法解散、被依法撤销或者被依法宣告破产等原因进行清算的，基金财产不属于其清算财产。",
        .relatedProvision, "第 5 条第 4 款确立受托人破产清算隔离。"⟩])
    (externalFacts := ["债务是否属基金财产本身债务、持有人出资额及追责额、合同是否依法另约（如第 93 条）、财产取得原因及受托人是否进入清算程序。"])

theorem art5_independence_iff (f : Art5Facts) :
    ((art5FundPropertyIndependence.expected f).borneByFundProperty = .established ↔
      f.isFundPropertyDebt = .established) ∧
    ((art5FundPropertyIndependence.expected f).borneByFundProperty = .negated ↔
      f.isFundPropertyDebt = .negated) ∧
    ((art5FundPropertyIndependence.expected f).holderLiabilityWithinDefaultCap = .established ↔
      f.isFundPropertyDebt = .established ∧
      (f.contractLawfullyAgreesOtherwise = .established ∨
        f.claimedHolderLiabilityFen ≤ f.contributionCapFen)) ∧
    ((art5FundPropertyIndependence.expected f).holderLiabilityWithinDefaultCap = .negated ↔
      f.isFundPropertyDebt = .negated ∨
      (f.contractLawfullyAgreesOtherwise = .negated ∧
        f.contributionCapFen < f.claimedHolderLiabilityFen)) ∧
    ((art5FundPropertyIndependence.expected f).accruesToFundProperty = .established ↔
      f.assetFromFundManagementOrUse = .established) ∧
    ((art5FundPropertyIndependence.expected f).accruesToFundProperty = .negated ↔
      f.assetFromFundManagementOrUse = .negated) ∧
    ((art5FundPropertyIndependence.expected f).excludedFromFiduciaryLiquidationEstate = .established ↔
      f.fiduciaryInLiquidation = .established) ∧
    ((art5FundPropertyIndependence.expected f).excludedFromFiduciaryLiquidationEstate = .negated ↔
      f.fiduciaryInLiquidation = .negated) := by
  simp only [art5FundPropertyIndependence, LegalModel.literal,
    fs_and_est, fs_and_neg, fs_or_est, fs_or_neg, fs_ofBool_est, fs_ofBool_neg,
    decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_le]
  grind

/-! ## 第 6 条 · 双向抵销禁止 -/

/-- 第 6 条：基金债权与受托人固有债务禁止抵销；不同基金债权债务禁止相互抵销。 -/
@[legal_model] structure Art6Facts where
  fundClaimAgainstFiduciaryOwnDebt : FactStatus
  crossFundClaimsAndDebts : FactStatus

@[legal_model] def art6SetoffProhibition : LegalModel (Art6Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 6) "1"
      "基金财产的债权，不得与基金管理人、基金托管人固有财产的债务相抵销；不同基金财产的债权债务，不得相互抵销。")
    "凡涉及基金财产债权与管理人/托管人固有财产债务抵销，或不同基金财产之间债权债务相互抵销的，一律禁止抵销（返回禁止成立）。"
    "返回 `.established` 表示触发法定禁止抵销，`.negated` 表示两类禁止情形均不存在。"
    (fun f => f.fundClaimAgainstFiduciaryOwnDebt.or f.crossFundClaimsAndDebts)
    (externalFacts := ["拟抵销的债权债务归属主体与所属基金账户。"])

theorem art6_setoff_prohibition_iff (f : Art6Facts) :
    (art6SetoffProhibition.expected f = .established ↔
      f.fundClaimAgainstFiduciaryOwnDebt = .established ∨
      f.crossFundClaimsAndDebts = .established) ∧
    (art6SetoffProhibition.expected f = .negated ↔
      f.fundClaimAgainstFiduciaryOwnDebt = .negated ∧
      f.crossFundClaimsAndDebts = .negated) := by
  simp [art6SetoffProhibition, LegalModel.literal, fs_or_est, fs_or_neg]

/-! ## 第 7 条 · 基金财产强制执行隔离 -/

/-- 第 7 条：强制执行基金财产前提事实。 -/
@[legal_model] structure Art7Facts where
  debtBorneByFundPropertyItself : FactStatus

/-- 第 7 条输出：是否允许强制执行、是否被禁止强制执行。 -/
@[legal_model] structure Art7Outcome where
  enforcementPermitted : FactStatus
  enforcementProhibited : FactStatus

@[legal_model] def art7EnforcementImmunity : LegalModel (Art7Facts → Art7Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 7) "1"
      "非因基金财产本身承担的债务，不得对基金财产强制执行。")
    "仅因基金财产本身承担的债务方可对基金财产强制执行；非因基金财产本身承担的债务禁止对基金财产强制执行。"
    "不替代具体执行依据生效与否的程序审查。"
    (fun f =>
      { enforcementPermitted := f.debtBorneByFundPropertyItself
        enforcementProhibited := f.debtBorneByFundPropertyItself.not })
    (externalFacts := ["执行依据所涉债务是否依法由该基金财产本身承担。"])

theorem art7_enforcement_immunity_iff (f : Art7Facts) :
    ((art7EnforcementImmunity.expected f).enforcementPermitted = .established ↔
      f.debtBorneByFundPropertyItself = .established) ∧
    ((art7EnforcementImmunity.expected f).enforcementPermitted = .negated ↔
      f.debtBorneByFundPropertyItself = .negated) ∧
    ((art7EnforcementImmunity.expected f).enforcementProhibited = .established ↔
      f.debtBorneByFundPropertyItself = .negated) ∧
    ((art7EnforcementImmunity.expected f).enforcementProhibited = .negated ↔
      f.debtBorneByFundPropertyItself = .established) := by
  simp [art7EnforcementImmunity, LegalModel.literal, fs_not_est, fs_not_neg]

/-! ## 第 8 条 · 基金投资税收承担与代扣代缴 -/

/-- 第 8 条：税收归属与代扣代缴合规核验事实。 -/
@[legal_model] structure Art8Facts where
  isFundInvestmentTax : FactStatus
  borneByUnitHolder : FactStatus
  withheldByManagerOrWithholdingAgent : FactStatus

@[legal_model] def art8TaxLiabilityAndWithholding : LegalModel (Art8Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 8) "1"
      "基金财产投资的相关税收，由基金份额持有人承担，基金管理人或者其他扣缴义务人按照国家有关税收征收的规定代扣代缴。")
    "基金财产投资相关税收须由基金份额持有人承担，并由基金管理人或其他法定扣缴义务人依法代扣代缴。"
    "具体税目、税率与税收优惠政策另依国家税收法律行政法规核定。"
    (fun f => FactStatus.all
      [f.isFundInvestmentTax, f.borneByUnitHolder, f.withheldByManagerOrWithholdingAgent])
    (externalFacts := ["税款是否属基金财产投资相关税收、最终负担主体及代扣代缴履责情况。"])

theorem art8_tax_iff (f : Art8Facts) :
    (art8TaxLiabilityAndWithholding.expected f = .established ↔
      f.isFundInvestmentTax = .established ∧
      f.borneByUnitHolder = .established ∧
      f.withheldByManagerOrWithholdingAgent = .established) ∧
    (art8TaxLiabilityAndWithholding.expected f = .negated ↔
      f.isFundInvestmentTax = .negated ∨
      f.borneByUnitHolder = .negated ∨
      f.withheldByManagerOrWithholdingAgent = .negated) := by
  simp [art8TaxLiabilityAndWithholding, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg]

/-! ## 第 9 条 · 受托忠实勤勉、审慎经营风控与从业资格 -/

/-- 第 9 条三款合规核验事实。 -/
@[legal_model] structure Art9Facts where
  fiduciaryHonestDiligent : FactStatus
  prudentOperationAndRiskControl : FactStatus
  practitionerQualifiedAndEthical : FactStatus

/-- 第 9 条三款分项合规结论。 -/
@[legal_model] structure Art9Outcome where
  fiduciaryDutyCompliant : FactStatus
  managerPrudentInvestmentCompliant : FactStatus
  practitionerQualificationCompliant : FactStatus
  overallCompliant : FactStatus

@[legal_model] def art9FiduciaryPrudenceAndQualification : LegalModel (Art9Facts → Art9Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 9) "1"
      "基金管理人、基金托管人管理、运用基金财产，基金服务机构从事基金服务活动，应当恪尽职守，履行诚实信用、谨慎勤勉的义务。")
    "第 9 条分别确立管理人/托管人/服务机构诚实信用谨慎勤勉义务、管理人审慎经营与风控制度义务及从业人员基金从业资格与职业道德义务。"
    "三款分别记账并汇总整体合规状态，不以总则替代分章具体罚则。"
    (fun f =>
      { fiduciaryDutyCompliant := f.fiduciaryHonestDiligent
        managerPrudentInvestmentCompliant := f.prudentOperationAndRiskControl
        practitionerQualificationCompliant := f.practitionerQualifiedAndEthical
        overallCompliant := FactStatus.all
          [f.fiduciaryHonestDiligent, f.prudentOperationAndRiskControl,
           f.practitionerQualifiedAndEthical] })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 9) "2"
          "基金管理人运用基金财产进行证券投资，应当遵守审慎经营规则，制定科学合理的投资策略和风险管理制度，有效防范和控制风险。",
        .relatedProvision, "第 9 条第 2 款要求管理人遵守审慎经营规则并建立策略与风控制度。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 9) "3"
          "基金从业人员应当具备基金从业资格，遵守法律、行政法规，恪守职业道德和行为规范。",
        .relatedProvision, "第 9 条第 3 款确立基金从业人员资格与职业道德底线。"⟩])
    (externalFacts := ["各主体忠实勤勉履职事实、投资策略与风控制度建设情况及从业人员资质记录。"])

theorem art9_fiduciary_prudence_iff (f : Art9Facts) :
    ((art9FiduciaryPrudenceAndQualification.expected f).fiduciaryDutyCompliant = .established ↔
      f.fiduciaryHonestDiligent = .established) ∧
    ((art9FiduciaryPrudenceAndQualification.expected f).fiduciaryDutyCompliant = .negated ↔
      f.fiduciaryHonestDiligent = .negated) ∧
    ((art9FiduciaryPrudenceAndQualification.expected f).managerPrudentInvestmentCompliant = .established ↔
      f.prudentOperationAndRiskControl = .established) ∧
    ((art9FiduciaryPrudenceAndQualification.expected f).managerPrudentInvestmentCompliant = .negated ↔
      f.prudentOperationAndRiskControl = .negated) ∧
    ((art9FiduciaryPrudenceAndQualification.expected f).practitionerQualificationCompliant = .established ↔
      f.practitionerQualifiedAndEthical = .established) ∧
    ((art9FiduciaryPrudenceAndQualification.expected f).practitionerQualificationCompliant = .negated ↔
      f.practitionerQualifiedAndEthical = .negated) ∧
    ((art9FiduciaryPrudenceAndQualification.expected f).overallCompliant = .established ↔
      f.fiduciaryHonestDiligent = .established ∧
      f.prudentOperationAndRiskControl = .established ∧
      f.practitionerQualifiedAndEthical = .established) ∧
    ((art9FiduciaryPrudenceAndQualification.expected f).overallCompliant = .negated ↔
      f.fiduciaryHonestDiligent = .negated ∨
      f.prudentOperationAndRiskControl = .negated ∨
      f.practitionerQualifiedAndEthical = .negated) := by
  simp [art9FiduciaryPrudenceAndQualification, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg]

/-! ## 第 10 条 · 基金行业协会的设立与自律职能 -/

/-- 第 10 条：基金行业协会设立主体与自律职能核验事实。 -/
@[legal_model] structure Art10Facts where
  formedByManagersCustodiansAndServiceProviders : FactStatus
  establishedPerThisLaw : FactStatus
  performsSelfRegulationAndService : FactStatus

@[legal_model] def art10IndustryAssociation : LegalModel (Art10Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 10) "1"
      "基金管理人、基金托管人和基金服务机构，应当依照本法成立证券投资基金行业协会（以下简称基金行业协会），进行行业自律，协调行业关系，提供行业服务，促进行业发展。")
    "基金管理人、基金托管人与基金服务机构依本法成立基金行业协会并履行行业自律、协调关系、提供服务与促进行业发展职能。"
    "会员加入的强制与自愿二分（管理人/托管人应当加入、服务机构可以加入）另由第 108 条细化。"
    (fun f => FactStatus.all
      [f.formedByManagersCustodiansAndServiceProviders, f.establishedPerThisLaw,
       f.performsSelfRegulationAndService])
    (externalFacts := ["协会设立主体构成、依法设立程序及自律服务履职情况。"])

theorem art10_association_iff (f : Art10Facts) :
    (art10IndustryAssociation.expected f = .established ↔
      f.formedByManagersCustodiansAndServiceProviders = .established ∧
      f.establishedPerThisLaw = .established ∧
      f.performsSelfRegulationAndService = .established) ∧
    (art10IndustryAssociation.expected f = .negated ↔
      f.formedByManagersCustodiansAndServiceProviders = .negated ∨
      f.establishedPerThisLaw = .negated ∨
      f.performsSelfRegulationAndService = .negated) := by
  simp [art10IndustryAssociation, LegalModel.literal, FactStatus.all, fs_and_est, fs_and_neg]

/-! ## 第 11 条 · 证监会监管职责与派出机构授权履职 -/

/-- 第 11 条监管权限核验事实。 -/
@[legal_model] structure Art11Facts where
  isCsrc : FactStatus
  isCsrcLocalOffice : FactStatus
  actsWithinAuthorization : FactStatus
  actsLawfully : FactStatus

@[legal_model] def art11SupervisoryAuthority : LegalModel (Art11Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 11) "1"
      "国务院证券监督管理机构依法对证券投资基金活动实施监督管理；其派出机构依照授权履行职责。")
    "国务院证券监督管理机构依法实施监管；其派出机构须在授权范围内依法履职，无授权的派出机构行为不具第 11 条授权基础。"
    "具体监管措施及主要负责人批准要件另依第 112–118 条核验。"
    (fun f =>
      f.actsLawfully.and (f.isCsrc.or (f.isCsrcLocalOffice.and f.actsWithinAuthorization)))
    (externalFacts := ["履职机关身份、授权文件范围及执法合法性。"])

theorem art11_supervisory_authority_iff (f : Art11Facts) :
    (art11SupervisoryAuthority.expected f = .established ↔
      f.actsLawfully = .established ∧
      (f.isCsrc = .established ∨
        (f.isCsrcLocalOffice = .established ∧ f.actsWithinAuthorization = .established))) ∧
    (art11SupervisoryAuthority.expected f = .negated ↔
      f.actsLawfully = .negated ∨
      (f.isCsrc = .negated ∧
        (f.isCsrcLocalOffice = .negated ∨ f.actsWithinAuthorization = .negated))) := by
  simp [art11SupervisoryAuthority, LegalModel.literal,
    fs_and_est, fs_and_neg, fs_or_est, fs_or_neg]

end CnLaw.Semantics.CivilCommercial.SecuritiesInvestmentFundDisjoint.GeneralProvisions
