import CnLaw.Semantics.Ecology.YellowRiver.Common

/-!
# 《中华人民共和国黄河保护法》第九章 保障与监督、第十章（未认领部分）与第十一章 附则（共 13 条）

本模块形式化《中华人民共和国黄河保护法》（`cn_07_022`，2023 年 4 月 1 日施行）
第九章保障与监督全部 8 条（第 100 至 107 条）、第十章法律责任未认领 3 条（第 108、119、120 条；
严格排除 `main` 既有第 111、116 条及开放社区 PR #2806 覆盖的第 109、110、112 至 115、117、118 条），
以及第十一章附则全部 2 条（第 121、122 条），共计 13 条未认领条文。

核心建模内容与法学发现：
1. **财政、税收金融价格、生态补偿、考核与执法司法协同**（第 100–107 条）：
   - 资源高消耗行业限制类项目实行限制性价格政策（第 101 条第 2 款）；
   - 纵向财政转移支付、横向生态补偿与用水权市场化交易（第 102 条）；
   - 约谈裁量权与“约谈和整改情况应当向社会公布”强制公开义务（第 106 条）；
   - 国务院向全国人大常委会报告 vs 地方政府向本级人大“或者”其常委会报告的非对称受报主体（第 107 条）；
2. **公职违法处分升级与主要负责人“引咎辞职”双读法**（第 108 条）：
   - 明列四项机关及流域机构违法行为（`Art108Misconduct`）；
   - 一般情形给予警告/记过/记大过/降级处分；造成严重后果升级为撤职/开除且主要负责人应当引咎辞职；
   - 并列呈现关于主要负责人“引咎辞职”是否仅凭机关严重后果即严格触发（`strictInstitutional`）抑或另须
     查明主要负责人个人领导失察过错（`requiresPersonalFault`）的双候选解释（`.unverified`）及精确分歧域定理；
3. **民事侵权与生态环境损害赔偿双轨独立及刑事追责衔接**（第 119–120 条）：
   - 显式建模第 119 条第 1 款“在黄河流域”行为地前提（`inYellowRiverBasin`，仅判断能否依本款触发侵权责任，
     不否认流域外行为人依其他法律承担民事责任），并证明第 119 条第 1 款私益侵权责任与第 2 款公益生态环境损害
     修复赔偿请求权彼此独立（单纯妨碍防洪或破坏文化遗产致他人损害不当然触发第 2 款生态环境损害请求权，反之亦然，
     且第 2 款结论不随第 1 款行为地单独改变）；
4. **十三条重要支流法定用语定义与 2023-04-01 施行日精确公历边界**（第 121–122 条）：
   - 完整枚举第 121 条第 3 项十三条黄河重要支流（`MajorTributary`）；
   - 调用 `CnLaw.Kernel.TimePeriod.Ymd` 精确证出 `2023-03-31`（未施行）、`2023-04-01`（施行）与非法日期
     `2023-02-29`（未定）三态边界。
-/

namespace CnLaw.Semantics.Ecology.YellowRiverProtectionDisjoint.SafeguardsLiabilityAndSupplementary

open CnLaw CnLaw.Organization CnLaw.LegalModel CnLaw.Interpretation CnLaw.TimePeriod
open CnLaw.Semantics.Ecology.YellowRiverProtectionDisjoint

/-! ## 第九章：保障与监督（第 100–107 条） -/

@[legal_model] structure Art100Facts where
  fiscalInvestmentIncreased : FactStatus
  fundsArrangedPerFiscalResponsibility : FactStatus
  /-- 基金专项用途限制遵守状态（未设立基金且无支出时填 `.established`，存在挪用填 `.negated`，已支出但用途待查填 `.undetermined`；本字段不强制要求已经设立基金）。 -/
  fundUsedForDesignatedBasinPurposes : FactStatus
  deriving DecidableEq

@[legal_model] structure Art100Result where
  fiscalGuaranteeCompliant : FactStatus
  deriving DecidableEq

/-- 第 100 条：加大财政投入、按中央与地方财政事权和支出责任划分安排资金，及发展基金专项用途约束。 -/
@[legal_model] def art100FiscalInvestmentAndFund : LegalModel (Art100Facts → Art100Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 100 "3"
      "国家支持设立黄河流域生态保护和高质量发展基金，专项用于黄河流域生态保护与修复、资源能源节约集约利用、战略性新兴产业培育、黄河文化保护传承弘扬等。")
    "财政保障须同时满足加大投入、按央地财政事权支出责任安排资金及基金专项用于法定流域目标。"
    "涵括第 100 条全部三款财政与基金规定。"
    (fun f =>
      { fiscalGuaranteeCompliant := FactStatus.all
          [f.fiscalInvestmentIncreased, f.fundsArrangedPerFiscalResponsibility,
           f.fundUsedForDesignatedBasinPurposes] })
    (supporting :=
      [.related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 100 "1"
          "国务院和黄河流域县级以上地方人民政府应当加大对黄河流域生态保护和高质量发展的财政投入。")
          "第 100 条第 1 款加大财政投入义务",
       .related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 100 "2"
          "国务院和黄河流域省级人民政府按照中央与地方财政事权和支出责任划分原则，安排资金用于黄河流域生态保护和高质量发展。")
          "第 100 条第 2 款央地财政事权和支出责任划分"])
    (externalFacts := ["财政投入、央地支出责任划分安排及基金专项用途符合状态。"])

theorem art100_fiscal_investment_and_fund_iff (f : Art100Facts) :
    ((art100FiscalInvestmentAndFund.expected f).fiscalGuaranteeCompliant = .established ↔
      f.fiscalInvestmentIncreased = .established ∧
      f.fundsArrangedPerFiscalResponsibility = .established ∧
      f.fundUsedForDesignatedBasinPurposes = .established) ∧
    ((art100FiscalInvestmentAndFund.expected f).fiscalGuaranteeCompliant = .negated ↔
      f.fiscalInvestmentIncreased = .negated ∨
      f.fundsArrangedPerFiscalResponsibility = .negated ∨
      f.fundUsedForDesignatedBasinPurposes = .negated) := by
  simp [art100FiscalInvestmentAndFund, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

@[legal_model] structure Art101Facts where
  greenTaxAndFinanceApplied : FactStatus
  isHighResourceConsumptionIndustry : FactStatus
  isRestrictedCategoryProject : FactStatus
  restrictivePricingApplied : FactStatus
  deriving DecidableEq

@[legal_model] structure Art101Result where
  restrictivePricingRequired : FactStatus
  taxFinanceAndPricingCompliant : FactStatus
  deriving DecidableEq

/-- 第 101 条：绿色税收与绿色金融支持，以及对资源高消耗行业中的限制类项目实行限制性价格政策。 -/
@[legal_model] def art101TaxFinanceAndRestrictivePricing : LegalModel (Art101Facts → Art101Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 101 "2"
      "国家在黄河流域建立有利于水、电、气等资源性产品节约集约利用的价格机制，对资源高消耗行业中的限制类项目，实行限制性价格政策。")
    "同时属于资源高消耗行业且属于限制类项目时，触发实行限制性价格政策的法定要求。"
    "非限制类项目或不属资源高消耗行业者，不因本款自动触发限制性价格。"
    (fun f =>
      let req := f.isHighResourceConsumptionIndustry.and f.isRestrictedCategoryProject
      { restrictivePricingRequired := req
        taxFinanceAndPricingCompliant :=
          f.greenTaxAndFinanceApplied.and (fsImplies req f.restrictivePricingApplied) })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 101 "1"
        "国家实行有利于节水、节能、生态环境保护和资源综合利用的税收政策，鼓励发展绿色信贷、绿色债券、绿色保险等金融产品，为黄河流域生态保护和高质量发展提供支持。")
      "第 101 条第 1 款绿色税收与绿色金融支持"])
    (externalFacts := ["绿色税融政策状态、资源高消耗行业属性、限制类项目属性及限制性价格执行状态。"])

theorem art101_tax_finance_and_restrictive_pricing_iff (f : Art101Facts) :
    ((art101TaxFinanceAndRestrictivePricing.expected f).restrictivePricingRequired = .established ↔
      f.isHighResourceConsumptionIndustry = .established ∧ f.isRestrictedCategoryProject = .established) ∧
    ((art101TaxFinanceAndRestrictivePricing.expected f).restrictivePricingRequired = .negated ↔
      f.isHighResourceConsumptionIndustry = .negated ∨ f.isRestrictedCategoryProject = .negated) ∧
    ((art101TaxFinanceAndRestrictivePricing.expected f).taxFinanceAndPricingCompliant = .established ↔
      f.greenTaxAndFinanceApplied = .established ∧
      (f.isHighResourceConsumptionIndustry = .negated ∨ f.isRestrictedCategoryProject = .negated ∨
       f.restrictivePricingApplied = .established)) ∧
    ((art101TaxFinanceAndRestrictivePricing.expected f).taxFinanceAndPricingCompliant = .negated ↔
      f.greenTaxAndFinanceApplied = .negated ∨
      (f.isHighResourceConsumptionIndustry = .established ∧ f.isRestrictedCategoryProject = .established ∧
       f.restrictivePricingApplied = .negated)) := by
  simp [art101TaxFinanceAndRestrictivePricing, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_implies_eq_established_iff, fs_implies_eq_negated_iff, and_assoc, or_assoc]

@[legal_model] structure Art102Facts where
  isImportantEcoFunctionArea : FactStatus
  verticalFiscalTransferProvided : FactStatus
  horizontalCompensationCoordinated : FactStatus
  marketFundAndWaterRightsTradingSupported : FactStatus
  deriving DecidableEq

@[legal_model] structure Art102Result where
  ecoCompensationSystemCompliant : FactStatus
  deriving DecidableEq

/-- 第 102 条：生态保护补偿制度、重要生态功能区纵向转移支付、跨行政区横向生态补偿及市场化补偿基金与用水权市场化交易。 -/
@[legal_model] def art102EcologicalCompensationAndWaterRights : LegalModel (Art102Facts → Art102Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 102 "2"
      "国家加大财政转移支付力度，对黄河流域生态功能重要区域予以补偿。具体办法由国务院财政部门会同国务院有关部门制定。")
    "生态功能重要区域应获纵向财政转移支付补偿，并统筹引导上下游/左右岸/干支流横向生态补偿及用水权市场化交易。"
    "涵括第 102 条全部四款生态补偿与用水权交易机制。"
    (fun f =>
      { ecoCompensationSystemCompliant := FactStatus.all
          [fsImplies f.isImportantEcoFunctionArea f.verticalFiscalTransferProvided,
           f.horizontalCompensationCoordinated, f.marketFundAndWaterRightsTradingSupported] })
    (supporting :=
      [.related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 102 "1"
          "国家建立健全黄河流域生态保护补偿制度。")
          "第 102 条第 1 款生态保护补偿制度",
       .related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 102 "3"
          "国家加强对黄河流域行政区域间生态保护补偿的统筹指导、协调，引导和支持黄河流域上下游、左右岸、干支流地方人民政府之间通过协商或者按照市场规则，采用资金补偿、产业扶持等多种形式开展横向生态保护补偿。")
          "第 102 条第 3 款跨行政区域横向生态保护补偿",
       .related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 102 "4"
          "国家鼓励社会资金设立市场化运作的黄河流域生态保护补偿基金。国家支持在黄河流域开展用水权市场化交易。")
          "第 102 条第 4 款市场化补偿基金与用水权交易"])
    (externalFacts := ["生态功能重要区属性、纵向转移支付、横向补偿协调及市场化基金与用水权交易支持状态。"])

theorem art102_ecological_compensation_and_water_rights_iff (f : Art102Facts) :
    ((art102EcologicalCompensationAndWaterRights.expected f).ecoCompensationSystemCompliant = .established ↔
      (f.isImportantEcoFunctionArea = .negated ∨ f.verticalFiscalTransferProvided = .established) ∧
      f.horizontalCompensationCoordinated = .established ∧
      f.marketFundAndWaterRightsTradingSupported = .established) ∧
    ((art102EcologicalCompensationAndWaterRights.expected f).ecoCompensationSystemCompliant = .negated ↔
      (f.isImportantEcoFunctionArea = .established ∧ f.verticalFiscalTransferProvided = .negated) ∨
      f.horizontalCompensationCoordinated = .negated ∨
      f.marketFundAndWaterRightsTradingSupported = .negated) := by
  simp [art102EcologicalCompensationAndWaterRights, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_implies_eq_established_iff, fs_implies_eq_negated_iff]

@[legal_model] structure Art103Facts where
  mandatoryWaterIndicatorsAssessed : FactStatus
  mandatorySoilConservationIndicatorsAssessed : FactStatus
  overallEcoQualityGoalsAssessed : FactStatus
  deriving DecidableEq

@[legal_model] structure Art103Result where
  responsibilityAssessmentCompliant : FactStatus
  deriving DecidableEq

/-- 第 103 条：上级人民政府对下级人民政府水资源、水土保持强制性约束控制指标及生态保护高质量发展目标完成情况进行考核。 -/
@[legal_model] def art103ResponsibilityAndAssessment : LegalModel (Art103Facts → Art103Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 103 "1"
      "国家实行黄河流域生态保护和高质量发展责任制和考核评价制度。上级人民政府应当对下级人民政府水资源、水土保持强制性约束控制指标落实情况等生态保护和高质量发展目标完成情况进行考核。")
    "上级政府考核下级政府须涵盖水资源与水土保持两项强制性约束控制指标及总体生态保护高质量发展目标。"
    "责任制和考核评价法定核心指标。"
    (fun f =>
      { responsibilityAssessmentCompliant := FactStatus.all
          [f.mandatoryWaterIndicatorsAssessed, f.mandatorySoilConservationIndicatorsAssessed,
           f.overallEcoQualityGoalsAssessed] })
    (externalFacts := ["水资源强约束指标、水土保持强约束指标及总体目标纳入考核状态。"])

theorem art103_responsibility_and_assessment_iff (f : Art103Facts) :
    ((art103ResponsibilityAndAssessment.expected f).responsibilityAssessmentCompliant = .established ↔
      f.mandatoryWaterIndicatorsAssessed = .established ∧
      f.mandatorySoilConservationIndicatorsAssessed = .established ∧
      f.overallEcoQualityGoalsAssessed = .established) ∧
    ((art103ResponsibilityAndAssessment.expected f).responsibilityAssessmentCompliant = .negated ↔
      f.mandatoryWaterIndicatorsAssessed = .negated ∨
      f.mandatorySoilConservationIndicatorsAssessed = .negated ∨
      f.overallEcoQualityGoalsAssessed = .negated) := by
  simp [art103ResponsibilityAndAssessment, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

@[legal_model] structure Art104Facts where
  supervisionAndEnforcementConducted : FactStatus
  infoDisclosedAndParticipationFacilitated : FactStatus
  lawfulInfoRequestOrViolationReport : FactStatus
  deriving DecidableEq

@[legal_model] structure Art104Result where
  agencySupervisionAndTransparencyCompliant : FactStatus
  /-- 第 2 款受保护的具体依法申请知情或举报控告行使行为判定（未提出申请或举报时为 `.negated`，仅表示该个案未发生对应行使行为，不否认单位和个人享有的法定权利，亦不替代核验机关实际保障义务）。 -/
  publicInfoAndReportingRightProtected : FactStatus
  deriving DecidableEq

/-- 第 104 条：四类监管执法主体监督检查、信息公开与公众参与便利义务，以及单位和个人依法获取信息与举报控告权。 -/
@[legal_model] def art104SupervisionDisclosureAndPublicRight : LegalModel (Art104Facts → Art104Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 104 "1"
      "国务院有关部门、黄河流域县级以上地方人民政府有关部门、黄河流域管理机构及其所属管理机构、黄河流域生态环境监督管理机构按照职责分工，对黄河流域各类生产生活、开发建设等活动进行监督检查，依法查处违法行为，公开黄河保护工作相关信息，完善公众参与程序，为单位和个人参与和监督黄河保护工作提供便利。")
    "监管机关须同步履行监督查处与信息公开、公众参与便利义务；单位和个人依法享有获取黄河保护信息及举报控告违法行为的法定权利。"
    "涵括第 104 条两款义务与权利。"
    (fun f =>
      { agencySupervisionAndTransparencyCompliant :=
          f.supervisionAndEnforcementConducted.and f.infoDisclosedAndParticipationFacilitated
        publicInfoAndReportingRightProtected := f.lawfulInfoRequestOrViolationReport })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 104 "2"
        "单位和个人有权依法获取黄河保护工作相关信息，举报和控告违法行为。")
      "第 104 条第 2 款公众知情权与举报控告权"])
    (externalFacts := ["监管查处、信息公开便利状态及依法申请知情或举报控告状态。"])

theorem art104_supervision_disclosure_and_public_right_iff (f : Art104Facts) :
    ((art104SupervisionDisclosureAndPublicRight.expected f).agencySupervisionAndTransparencyCompliant = .established ↔
      f.supervisionAndEnforcementConducted = .established ∧
      f.infoDisclosedAndParticipationFacilitated = .established) ∧
    ((art104SupervisionDisclosureAndPublicRight.expected f).agencySupervisionAndTransparencyCompliant = .negated ↔
      f.supervisionAndEnforcementConducted = .negated ∨
      f.infoDisclosedAndParticipationFacilitated = .negated) ∧
    ((art104SupervisionDisclosureAndPublicRight.expected f).publicInfoAndReportingRightProtected = .established ↔
      f.lawfulInfoRequestOrViolationReport = .established) ∧
    ((art104SupervisionDisclosureAndPublicRight.expected f).publicInfoAndReportingRightProtected = .negated ↔
      f.lawfulInfoRequestOrViolationReport = .negated) := by
  simp [art104SupervisionDisclosureAndPublicRight, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

@[legal_model] structure Art105Facts where
  isCrossRegionCase : FactStatus
  isEcoSensitiveAreaCase : FactStatus
  isMajorIllegalCase : FactStatus
  jointEnforcementConducted : FactStatus
  judicialCollaborationAndAdminSynergyActive : FactStatus
  deriving DecidableEq

@[legal_model] structure Art105Result where
  jointEnforcementTriggered : FactStatus
  jointEnforcementCompliant : FactStatus
  judicialSafeguardCompliant : FactStatus
  deriving DecidableEq

/-- 第 105 条：跨行政区域、生态敏感区域或重大违法案件依法联合执法，以及黄河流域司法协作与行政执法司法协同。 -/
@[legal_model] def art105JointEnforcementAndJudicialCollab : LegalModel (Art105Facts → Art105Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 105 "1"
      "国务院有关部门、黄河流域县级以上地方人民政府及其有关部门、黄河流域管理机构及其所属管理机构、黄河流域生态环境监督管理机构应当加强黄河保护监督管理能力建设，提高科技化、信息化水平，建立执法协调机制，对跨行政区域、生态敏感区域以及重大违法案件，依法开展联合执法。")
    "案件属跨行政区域、生态敏感区域或重大违法案件之一即触发依法开展联合执法；同步加强流域司法协作与行刑/行司衔接。"
    "涵括第 105 条两款执法与司法协同。"
    (fun f =>
      let trig := fsAny [f.isCrossRegionCase, f.isEcoSensitiveAreaCase, f.isMajorIllegalCase]
      { jointEnforcementTriggered := trig
        jointEnforcementCompliant := fsImplies trig f.jointEnforcementConducted
        judicialSafeguardCompliant := f.judicialCollaborationAndAdminSynergyActive })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 105 "2"
        "国家加强黄河流域司法保障建设，组织开展黄河流域司法协作，推进行政执法机关与司法机关协同配合，鼓励有关单位为黄河流域生态环境保护提供法律服务。")
      "第 105 条第 2 款黄河流域司法协作与行司协同"])
    (externalFacts := ["案件跨区域/敏感区/重大性、联合执法开展状态及司法协作落实状态。"])

theorem art105_joint_enforcement_and_judicial_collab_iff (f : Art105Facts) :
    ((art105JointEnforcementAndJudicialCollab.expected f).jointEnforcementTriggered = .established ↔
      f.isCrossRegionCase = .established ∨ f.isEcoSensitiveAreaCase = .established ∨
      f.isMajorIllegalCase = .established) ∧
    ((art105JointEnforcementAndJudicialCollab.expected f).jointEnforcementTriggered = .negated ↔
      f.isCrossRegionCase = .negated ∧ f.isEcoSensitiveAreaCase = .negated ∧
      f.isMajorIllegalCase = .negated) ∧
    ((art105JointEnforcementAndJudicialCollab.expected f).jointEnforcementCompliant = .established ↔
      (f.isCrossRegionCase = .negated ∧ f.isEcoSensitiveAreaCase = .negated ∧
       f.isMajorIllegalCase = .negated) ∨
      f.jointEnforcementConducted = .established) ∧
    ((art105JointEnforcementAndJudicialCollab.expected f).jointEnforcementCompliant = .negated ↔
      (f.isCrossRegionCase = .established ∨ f.isEcoSensitiveAreaCase = .established ∨
       f.isMajorIllegalCase = .established) ∧
      f.jointEnforcementConducted = .negated) ∧
    ((art105JointEnforcementAndJudicialCollab.expected f).judicialSafeguardCompliant = .established ↔
      f.judicialCollaborationAndAdminSynergyActive = .established) ∧
    ((art105JointEnforcementAndJudicialCollab.expected f).judicialSafeguardCompliant = .negated ↔
      f.judicialCollaborationAndAdminSynergyActive = .negated) := by
  simp [art105JointEnforcementAndJudicialCollab, LegalModel.literal, fsAny,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    fs_implies_eq_established_iff, fs_implies_eq_negated_iff]

@[legal_model] structure Art106Facts where
  protectionWeakProminentOrPublicComplaints : FactStatus
  interviewActuallyConducted : FactStatus
  interviewAndRectificationPublished : FactStatus
  deriving DecidableEq

@[legal_model] structure Art106Result where
  interviewAuthorized : FactStatus
  publicationDutyCompliant : FactStatus
  deriving DecidableEq

/-- 第 106 条：保护不力、问题突出、群众反映集中地区裁量约谈权，以及一经约谈则约谈和整改情况强制向社会公开义务。 -/
@[legal_model] def art106SupervisoryInterviewAndDisclosure : LegalModel (Art106Facts → Art106Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 106 "1"
      "国务院有关部门和黄河流域省级人民政府对黄河保护不力、问题突出、群众反映集中的地区，可以约谈该地区县级以上地方人民政府及其有关部门主要负责人，要求其采取措施及时整改。约谈和整改情况应当向社会公布。")
    "约谈属“可以”裁量权限，但一旦实施约谈，约谈和整改情况须“应当”向社会公布，不得内部消化不公开。"
    "明确区分前句裁量权与后句强制公开义务。"
    (fun f =>
      { interviewAuthorized := f.protectionWeakProminentOrPublicComplaints
        publicationDutyCompliant :=
          fsImplies f.interviewActuallyConducted f.interviewAndRectificationPublished })
    (externalFacts := ["地区问题突出状态、是否实施约谈及约谈和整改情况公开状态。"])

theorem art106_supervisory_interview_and_disclosure_iff (f : Art106Facts) :
    ((art106SupervisoryInterviewAndDisclosure.expected f).interviewAuthorized = .established ↔
      f.protectionWeakProminentOrPublicComplaints = .established) ∧
    ((art106SupervisoryInterviewAndDisclosure.expected f).interviewAuthorized = .negated ↔
      f.protectionWeakProminentOrPublicComplaints = .negated) ∧
    ((art106SupervisoryInterviewAndDisclosure.expected f).publicationDutyCompliant = .established ↔
      f.interviewActuallyConducted = .negated ∨ f.interviewAndRectificationPublished = .established) ∧
    ((art106SupervisoryInterviewAndDisclosure.expected f).publicationDutyCompliant = .negated ↔
      f.interviewActuallyConducted = .established ∧ f.interviewAndRectificationPublished = .negated) := by
  simp [art106SupervisoryInterviewAndDisclosure, LegalModel.literal,
    fs_implies_eq_established_iff, fs_implies_eq_negated_iff]

@[legal_model] structure Art107Facts where
  stateCouncilReportsPeriodicallyToNpcsc : FactStatus
  localGovReportsToLocalPeoplesCongress : FactStatus
  localGovReportsToLocalStandingCommittee : FactStatus
  deriving DecidableEq

@[legal_model] structure Art107Result where
  stateCouncilReportingCompliant : FactStatus
  localGovReportingCompliant : FactStatus
  deriving DecidableEq

/-- 第 107 条：国务院定期向全国人大常委会报告；流域县级以上地方政府定期向本级人大或者其常委会报告。 -/
@[legal_model] def art107PeriodicLegislativeReporting : LegalModel (Art107Facts → Art107Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 107 "1"
      "国务院应当定期向全国人民代表大会常务委员会报告黄河流域生态保护和高质量发展工作情况。")
    "国务院受报主体定向为全国人大常委会；县级以上地方政府受报主体为本级人大或者其常委会（择一即合规）。"
    "精确反映中央单轨受报与地方双选受报的结构差异。"
    (fun f =>
      { stateCouncilReportingCompliant := f.stateCouncilReportsPeriodicallyToNpcsc
        localGovReportingCompliant :=
          f.localGovReportsToLocalPeoplesCongress.or f.localGovReportsToLocalStandingCommittee })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 107 "2"
        "黄河流域县级以上地方人民政府应当定期向本级人民代表大会或者其常务委员会报告本级人民政府黄河流域生态保护和高质量发展工作情况。")
      "第 107 条第 2 款地方政府向本级人大或其常委会定期报告"])
    (externalFacts := ["国务院向全国人大常委会报告状态及地方政府向本级人大或常委会报告状态。"])

theorem art107_periodic_legislative_reporting_iff (f : Art107Facts) :
    ((art107PeriodicLegislativeReporting.expected f).stateCouncilReportingCompliant = .established ↔
      f.stateCouncilReportsPeriodicallyToNpcsc = .established) ∧
    ((art107PeriodicLegislativeReporting.expected f).stateCouncilReportingCompliant = .negated ↔
      f.stateCouncilReportsPeriodicallyToNpcsc = .negated) ∧
    ((art107PeriodicLegislativeReporting.expected f).localGovReportingCompliant = .established ↔
      f.localGovReportsToLocalPeoplesCongress = .established ∨
      f.localGovReportsToLocalStandingCommittee = .established) ∧
    ((art107PeriodicLegislativeReporting.expected f).localGovReportingCompliant = .negated ↔
      f.localGovReportsToLocalPeoplesCongress = .negated ∧
      f.localGovReportsToLocalStandingCommittee = .negated) := by
  simp [art107PeriodicLegislativeReporting, LegalModel.literal,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-! ## 第十章（未认领部分）：第 108、119、120 条（严格排除第 109–118 条） -/

/-- 第 108 条明列的四类监管机关及流域机构违法行为。 -/
@[legal_model, legal_non_action] inductive Art108Misconduct where
  | unlawfulPermitGrant
  | failureToOrderSuspensionOrClosure
  | failureToInvestigateViolationOrReport
  | otherNeglectAbuseOrFavoritism
  deriving DecidableEq

@[legal_model] def art108MisconductTypes : LegalModel (List Art108Misconduct) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 108 "1"
      "国务院有关部门、黄河流域县级以上地方人民政府及其有关部门、黄河流域管理机构及其所属管理机构、黄河流域生态环境监督管理机构违反本法规定，有下列行为之一的，对直接负责的主管人员和其他直接责任人员依法给予警告、记过、记大过或者降级处分；造成严重后果的，给予撤职或者开除处分，其主要负责人应当引咎辞职：\n（一）不符合行政许可条件准予行政许可；\n（二）依法应当作出责令停业、关闭等决定而未作出；\n（三）发现违法行为或者接到举报不依法查处；\n（四）有其他玩忽职守、滥用职权、徇私舞弊行为。")
    "四类违法行为具备其一即触发直接责任人员基础档处分；造成严重后果则升级为撤职/开除并触发主要负责人引咎辞职义务。"
    "对主要负责人引咎辞职是否另需个人领导过错，并列呈现双候选解释供法学复核。"
    [.unlawfulPermitGrant, .failureToOrderSuspensionOrClosure,
     .failureToInvestigateViolationOrReport, .otherNeglectAbuseOrFavoritism]

@[legal_model] def art108MisconductTerms : LegalModel.EnumerationMapping art108MisconductTypes :=
  art108MisconductTypes.mapAtoms
    [("不符合行政许可条件准予行政许可", .unlawfulPermitGrant),
     ("依法应当作出责令停业、关闭等决定而未作出", .failureToOrderSuspensionOrClosure),
     ("发现违法行为或者接到举报不依法查处", .failureToInvestigateViolationOrReport),
     ("有其他玩忽职守、滥用职权、徇私舞弊行为", .otherNeglectAbuseOrFavoritism)]

@[legal_model] structure Art108Facts where
  isCoveredOfficialAgency : FactStatus
  misconductOccurs : Art108Misconduct → FactStatus
  causedSeriousConsequences : FactStatus
  principalLeaderPersonalFaultEstablished : FactStatus

@[legal_model] structure Art108Result where
  baseSanctionTriggered : FactStatus
  aggravatedSanctionTriggered : FactStatus
  principalResignationStrictInstitutional : FactStatus
  principalResignationWithPersonalFault : FactStatus
  deriving DecidableEq

/-- 第 108 条：行政机关及流域管理/生态监管机构四类违法行为两档处分及主要负责人“引咎辞职”双读法。 -/
@[legal_model] def art108OfficialMisconductLiability : LegalModel (Art108Facts → Art108Result) :=
  LegalModel.literal
    art108MisconductTypes.reading.source
    "主体属法定四类机关或流域机构且具四项违法行为之一：一般情形触发警告/记过/记大过/降级；造成严重后果触发撤职/开除；关于主要负责人引咎辞职，并列呈现严格机构问责读法与附加个人领导过错读法。"
    "绝不越界覆盖第 109 至 118 条；两种引咎辞职读法均暂标未核验。"
    (fun f =>
      let anyAct := fsAny (art108MisconductTypes.expected.map f.misconductOccurs)
      let baseTrigger := f.isCoveredOfficialAgency.and anyAct
      let severeTrigger := baseTrigger.and f.causedSeriousConsequences
      { baseSanctionTriggered := baseTrigger.and f.causedSeriousConsequences.not
        aggravatedSanctionTriggered := severeTrigger
        principalResignationStrictInstitutional := severeTrigger
        principalResignationWithPersonalFault :=
          severeTrigger.and f.principalLeaderPersonalFaultEstablished })
    (externalFacts := ["主体机关类别、四类违法行为事实、是否造成严重后果及主要负责人个人领导失察过错状态。"])

/-- 第 108 条主要负责人“引咎辞职”双候选解释（均标 `.unverified`）：`true` 为严重后果即严格触发，`false` 为须另核主要负责人个人领导过错。 -/
@[legal_model] def art108ResignationCandidate :
    LegalModel (Bool → Interpretation.Candidate Art108Facts) :=
  LegalModel.literal
    art108MisconductTypes.reading.source
    "并列记录第 108 条“造成严重后果的，……其主要负责人应当引咎辞职”的严格机构问责与过错问责两种读法，保持未核验。"
    "两候选仅反映同一事实输入下引咎辞职义务是否触发的分歧，不预设采纳结论。"
    (fun strictInstitutional =>
      { id := if strictInstitutional then "yriv.art108.resignation_strict_institutional"
              else "yriv.art108.resignation_requires_personal_fault"
        provisionId := "cn_07_022#art108.1"
        methods := [.literal, .systematic]
        basis :=
          { kind := .statutoryText
            sourceTitle := "中华人民共和国黄河保护法第一百零八条"
            scopeNote := if strictInstitutional then
              "文义直读：机关存在四类违法行为并造成严重后果即触发主要负责人引咎辞职义务"
            else
              "体系衔接《公务员法》与党政领导干部问责规定：须另行核定主要负责人存在领导责任过错" }
        status := .unverified
        applies := fun f =>
          let r := art108OfficialMisconductLiability.expected f
          if strictInstitutional then r.principalResignationStrictInstitutional ≠ .undetermined
          else r.principalResignationWithPersonalFault ≠ .undetermined
        holds := fun f =>
          let r := art108OfficialMisconductLiability.expected f
          if strictInstitutional then r.principalResignationStrictInstitutional = .established
          else r.principalResignationWithPersonalFault = .established })

theorem art108_official_misconduct_liability_iff (f : Art108Facts) :
    ((art108OfficialMisconductLiability.expected f).baseSanctionTriggered = .established ↔
      f.isCoveredOfficialAgency = .established ∧
      (f.misconductOccurs .unlawfulPermitGrant = .established ∨
       f.misconductOccurs .failureToOrderSuspensionOrClosure = .established ∨
       f.misconductOccurs .failureToInvestigateViolationOrReport = .established ∨
       f.misconductOccurs .otherNeglectAbuseOrFavoritism = .established) ∧
      f.causedSeriousConsequences = .negated) ∧
    ((art108OfficialMisconductLiability.expected f).baseSanctionTriggered = .negated ↔
      f.isCoveredOfficialAgency = .negated ∨
      (f.misconductOccurs .unlawfulPermitGrant = .negated ∧
       f.misconductOccurs .failureToOrderSuspensionOrClosure = .negated ∧
       f.misconductOccurs .failureToInvestigateViolationOrReport = .negated ∧
       f.misconductOccurs .otherNeglectAbuseOrFavoritism = .negated) ∨
      f.causedSeriousConsequences = .established) ∧
    ((art108OfficialMisconductLiability.expected f).aggravatedSanctionTriggered = .established ↔
      f.isCoveredOfficialAgency = .established ∧
      (f.misconductOccurs .unlawfulPermitGrant = .established ∨
       f.misconductOccurs .failureToOrderSuspensionOrClosure = .established ∨
       f.misconductOccurs .failureToInvestigateViolationOrReport = .established ∨
       f.misconductOccurs .otherNeglectAbuseOrFavoritism = .established) ∧
      f.causedSeriousConsequences = .established) ∧
    ((art108OfficialMisconductLiability.expected f).aggravatedSanctionTriggered = .negated ↔
      f.isCoveredOfficialAgency = .negated ∨
      (f.misconductOccurs .unlawfulPermitGrant = .negated ∧
       f.misconductOccurs .failureToOrderSuspensionOrClosure = .negated ∧
       f.misconductOccurs .failureToInvestigateViolationOrReport = .negated ∧
       f.misconductOccurs .otherNeglectAbuseOrFavoritism = .negated) ∨
      f.causedSeriousConsequences = .negated) ∧
    ((art108OfficialMisconductLiability.expected f).principalResignationWithPersonalFault = .established ↔
      f.isCoveredOfficialAgency = .established ∧
      (f.misconductOccurs .unlawfulPermitGrant = .established ∨
       f.misconductOccurs .failureToOrderSuspensionOrClosure = .established ∨
       f.misconductOccurs .failureToInvestigateViolationOrReport = .established ∨
       f.misconductOccurs .otherNeglectAbuseOrFavoritism = .established) ∧
      f.causedSeriousConsequences = .established ∧
      f.principalLeaderPersonalFaultEstablished = .established) ∧
    ((art108OfficialMisconductLiability.expected f).principalResignationWithPersonalFault = .negated ↔
      f.isCoveredOfficialAgency = .negated ∨
      (f.misconductOccurs .unlawfulPermitGrant = .negated ∧
       f.misconductOccurs .failureToOrderSuspensionOrClosure = .negated ∧
       f.misconductOccurs .failureToInvestigateViolationOrReport = .negated ∧
       f.misconductOccurs .otherNeglectAbuseOrFavoritism = .negated) ∨
      f.causedSeriousConsequences = .negated ∨
      f.principalLeaderPersonalFaultEstablished = .negated) ∧
    ((art108OfficialMisconductLiability.expected f).principalResignationStrictInstitutional = .established ↔
      f.isCoveredOfficialAgency = .established ∧
      (f.misconductOccurs .unlawfulPermitGrant = .established ∨
       f.misconductOccurs .failureToOrderSuspensionOrClosure = .established ∨
       f.misconductOccurs .failureToInvestigateViolationOrReport = .established ∨
       f.misconductOccurs .otherNeglectAbuseOrFavoritism = .established) ∧
      f.causedSeriousConsequences = .established) ∧
    ((art108OfficialMisconductLiability.expected f).principalResignationStrictInstitutional = .negated ↔
      f.isCoveredOfficialAgency = .negated ∨
      (f.misconductOccurs .unlawfulPermitGrant = .negated ∧
       f.misconductOccurs .failureToOrderSuspensionOrClosure = .negated ∧
       f.misconductOccurs .failureToInvestigateViolationOrReport = .negated ∧
       f.misconductOccurs .otherNeglectAbuseOrFavoritism = .negated) ∨
      f.causedSeriousConsequences = .negated) := by
  simp [art108OfficialMisconductLiability, art108MisconductTypes, LegalModel.literal, fsAny,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff, and_assoc, or_assoc]

/-- **第 108 条双候选精确分歧域与单向蕴含定理**：
1. 绑定双候选 `applies` / `holds` 与 `art108OfficialMisconductLiability` 业务输出分量；
2. 证出双适用时“附加个人领导过错读法成立必蕴含严格机构问责读法成立”（排除反向分歧）；
3. 证出双适用且两读法结论异值（无方向对称相反分歧），当且仅当法定机关实施四类违法行为并造成严重后果，但主要负责人个人领导失察过错已被明确否定。 -/
theorem art108_resignation_exact_disagreement_domain (f : Art108Facts) :
    (((art108ResignationCandidate.expected true).applies f ↔
        (art108OfficialMisconductLiability.expected f).principalResignationStrictInstitutional ≠ .undetermined) ∧
     ((art108ResignationCandidate.expected false).applies f ↔
        (art108OfficialMisconductLiability.expected f).principalResignationWithPersonalFault ≠ .undetermined) ∧
     ((art108ResignationCandidate.expected true).holds f ↔
        (art108OfficialMisconductLiability.expected f).principalResignationStrictInstitutional = .established) ∧
     ((art108ResignationCandidate.expected false).holds f ↔
        (art108OfficialMisconductLiability.expected f).principalResignationWithPersonalFault = .established)) ∧
    (((art108ResignationCandidate.expected true).applies f ∧
      (art108ResignationCandidate.expected false).applies f →
      (art108ResignationCandidate.expected false).holds f →
      (art108ResignationCandidate.expected true).holds f)) ∧
    (((art108ResignationCandidate.expected true).applies f ∧
      (art108ResignationCandidate.expected false).applies f ∧
      ¬ ((art108ResignationCandidate.expected true).holds f ↔
         (art108ResignationCandidate.expected false).holds f)) ↔
      (f.isCoveredOfficialAgency = .established ∧
       (f.misconductOccurs .unlawfulPermitGrant = .established ∨
        f.misconductOccurs .failureToOrderSuspensionOrClosure = .established ∨
        f.misconductOccurs .failureToInvestigateViolationOrReport = .established ∨
        f.misconductOccurs .otherNeglectAbuseOrFavoritism = .established) ∧
       f.causedSeriousConsequences = .established ∧
       f.principalLeaderPersonalFaultEstablished = .negated)) := by
  have hspec := art108_official_misconduct_liability_iff f
  have hMono :
      (art108ResignationCandidate.expected false).holds f →
      (art108ResignationCandidate.expected true).holds f := by
    intro hHoldF
    have hP : (art108OfficialMisconductLiability.expected f).principalResignationWithPersonalFault = .established := by
      simpa [art108ResignationCandidate, LegalModel.literal] using hHoldF
    rcases hspec.2.2.2.2.1.mp hP with ⟨hAg, hAct, hSev, _⟩
    have hS : (art108OfficialMisconductLiability.expected f).principalResignationStrictInstitutional = .established :=
      hspec.2.2.2.2.2.2.1.mpr ⟨hAg, hAct, hSev⟩
    simpa [art108ResignationCandidate, LegalModel.literal] using hS
  refine ⟨⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩, fun _ hF => hMono hF, ?_⟩
  constructor
  · rintro ⟨_, hAppF, hNeq⟩
    have hHoldT : (art108ResignationCandidate.expected true).holds f := by
      by_cases ht : (art108ResignationCandidate.expected true).holds f
      · exact ht
      · exfalso
        apply hNeq
        exact ⟨fun h => absurd h ht, fun hf => absurd (hMono hf) ht⟩
    have hNotHoldF : ¬ (art108ResignationCandidate.expected false).holds f := by
      intro hf
      exact hNeq ⟨fun _ => hf, fun _ => hHoldT⟩
    have hS : (art108OfficialMisconductLiability.expected f).aggravatedSanctionTriggered = .established := by
      simpa [art108ResignationCandidate, art108OfficialMisconductLiability, LegalModel.literal] using hHoldT
    rcases hspec.2.2.1.mp hS with ⟨hAg, hAct, hSev⟩
    have hPNeUndet : (art108OfficialMisconductLiability.expected f).principalResignationWithPersonalFault ≠ .undetermined := by
      simpa [art108ResignationCandidate, LegalModel.literal] using hAppF
    have hPNeEst : (art108OfficialMisconductLiability.expected f).principalResignationWithPersonalFault ≠ .established := by
      simpa [art108ResignationCandidate, LegalModel.literal] using hNotHoldF
    have hPNeg : (art108OfficialMisconductLiability.expected f).principalResignationWithPersonalFault = .negated := by
      cases h : (art108OfficialMisconductLiability.expected f).principalResignationWithPersonalFault
      · exact absurd h hPNeEst
      · rfl
      · exact absurd h hPNeUndet
    have hPF : f.principalLeaderPersonalFaultEstablished = .negated := by
      cases hp : f.principalLeaderPersonalFaultEstablished
      · have hEst := hspec.2.2.2.2.1.mpr ⟨hAg, hAct, hSev, hp⟩
        rw [hEst] at hPNeg; cases hPNeg
      · rfl
      · have hEq : (art108OfficialMisconductLiability.expected f).principalResignationWithPersonalFault =
            (art108OfficialMisconductLiability.expected f).aggravatedSanctionTriggered.and
              f.principalLeaderPersonalFaultEstablished := rfl
        rw [hEq, hS, hp] at hPNeg
        cases hPNeg
    exact ⟨hAg, hAct, hSev, hPF⟩
  · rintro ⟨hAg, hAct, hSev, hPF⟩
    have hS : (art108OfficialMisconductLiability.expected f).aggravatedSanctionTriggered = .established :=
      hspec.2.2.1.mpr ⟨hAg, hAct, hSev⟩
    have hP : (art108OfficialMisconductLiability.expected f).principalResignationWithPersonalFault = .negated :=
      hspec.2.2.2.2.2.1.mpr (Or.inr (Or.inr (Or.inr hPF)))
    have hEqS : (art108OfficialMisconductLiability.expected f).principalResignationStrictInstitutional =
        (art108OfficialMisconductLiability.expected f).aggravatedSanctionTriggered := rfl
    simp [art108ResignationCandidate, LegalModel.literal, hEqS, hS, hP]

@[legal_model] structure Art119Facts where
  violatedThisLaw : FactStatus
  /-- 侵害行为是否发生在黄河流域（对应第 2 条第 2 款流域范围；第 119 条第 1 款法定行为地要件）。 -/
  inYellowRiverBasin : FactStatus
  harmedResourcesEcologyPollutionFloodOrHeritage : FactStatus
  causedDamageToOthers : FactStatus
  causedBasinEcologicalEnvDamage : FactStatus
  claimantIsStateDesignatedOrganOrLawfulOrg : FactStatus
  deriving DecidableEq

@[legal_model] structure Art119Result where
  privateTortLiabilityTriggered : FactStatus
  publicEcoDamageClaimRightTriggered : FactStatus
  deriving DecidableEq

/-- 第 119 条：私益民事侵权责任（第 1 款，含“在黄河流域”行为地前提）与国家规定机关或法律规定组织生态环境损害修复赔偿请求权（第 2 款）双轨并立。 -/
@[legal_model] def art119TortAndEcologicalDamageLiability : LegalModel (Art119Facts → Art119Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 119 "1"
      "违反本法规定，在黄河流域破坏自然资源和生态、污染环境、妨碍防洪安全、破坏文化遗产等造成他人损害的，侵权人应当依法承担侵权责任。")
    "第 1 款民事侵权责任要求同时满足违反本法规定、侵害行为发生在黄河流域、实施四类侵害行为及造成他人损害四项要件；第 2 款生态环境损害修复与赔偿请求权以违反本法规定、造成黄河流域生态环境损害及请求主体适格为要件，两条救济轨道相互独立，且第 2 款不随第 1 款行为地单独改变。"
    "第 1 款仅判断能否依《黄河保护法》第 119 条第 1 款触发侵权责任（如流域外其他黄河供水区虽可违反第 52 条第 3 款，但行为不在流域内时不满足本款行为地要件），不否认依《民法典》等其他法律主张民事侵权请求权；衔接《民法典》侵权责任编及生态环境损害赔偿制度。"
    (fun f =>
      { privateTortLiabilityTriggered := FactStatus.all
          [f.violatedThisLaw, f.inYellowRiverBasin,
           f.harmedResourcesEcologyPollutionFloodOrHeritage,
           f.causedDamageToOthers]
        publicEcoDamageClaimRightTriggered := FactStatus.all
          [f.violatedThisLaw, f.causedBasinEcologicalEnvDamage,
           f.claimantIsStateDesignatedOrganOrLawfulOrg] })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 119 "2"
        "违反本法规定，造成黄河流域生态环境损害的，国家规定的机关或者法律规定的组织有权请求侵权人承担修复责任、赔偿损失和相关费用。")
      "第 119 条第 2 款生态环境损害修复与赔偿请求权"])
    (externalFacts := ["违反本法事实、侵害行为是否发生在黄河流域、四类侵害行为、他人损害事实、黄河流域生态环境损害事实及公益请求主体资格。"])

theorem art119_tort_and_ecological_damage_liability_iff (f : Art119Facts) :
    ((art119TortAndEcologicalDamageLiability.expected f).privateTortLiabilityTriggered = .established ↔
      f.violatedThisLaw = .established ∧ f.inYellowRiverBasin = .established ∧
      f.harmedResourcesEcologyPollutionFloodOrHeritage = .established ∧
      f.causedDamageToOthers = .established) ∧
    ((art119TortAndEcologicalDamageLiability.expected f).privateTortLiabilityTriggered = .negated ↔
      f.violatedThisLaw = .negated ∨ f.inYellowRiverBasin = .negated ∨
      f.harmedResourcesEcologyPollutionFloodOrHeritage = .negated ∨
      f.causedDamageToOthers = .negated) ∧
    ((art119TortAndEcologicalDamageLiability.expected f).publicEcoDamageClaimRightTriggered = .established ↔
      f.violatedThisLaw = .established ∧ f.causedBasinEcologicalEnvDamage = .established ∧
      f.claimantIsStateDesignatedOrganOrLawfulOrg = .established) ∧
    ((art119TortAndEcologicalDamageLiability.expected f).publicEcoDamageClaimRightTriggered = .negated ↔
      f.violatedThisLaw = .negated ∨ f.causedBasinEcologicalEnvDamage = .negated ∨
      f.claimantIsStateDesignatedOrganOrLawfulOrg = .negated) := by
  simp [art119TortAndEcologicalDamageLiability, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-- **第 119 条双轨独立性与行为地边界定理**：
1. 流域内单纯破坏文化遗产或妨碍防洪致他人受损但未造成生态环境损害时，仅触发第 1 款侵权责任而不触发第 2 款；
2. 造成流域生态环境损害但无特定个人受损时，不触发第 1 款而仍触发第 2 款公益修复赔偿请求权；
3. 固定违法、侵害与致他人损害三要件均成立且无流域生态损害，仅变动行为地 `inYellowRiverBasin` 为流域内（`.established`）、流域外其他供水区（`.negated`）与地域待查（`.undetermined`）时，第 1 款依次返回 `.established`、`.negated`、`.undetermined`（仅判断本款触发，不否认其他民事请求权）；
4. 对任意事实记录，单独变动第 1 款行为地 `inYellowRiverBasin` 不改变第 2 款生态环境损害请求权输出。 -/
theorem art119_private_tort_and_public_eco_damage_separation :
    let heritageOnlyPrivateHarm : Art119Facts :=
      ⟨.established, .established, .established, .established, .negated, .established⟩
    let purePublicEcoDamage : Art119Facts :=
      ⟨.established, .established, .established, .negated, .established, .established⟩
    let inBasinPrivateTort : Art119Facts :=
      ⟨.established, .established, .established, .established, .negated, .negated⟩
    let outsideBasinSupplyZone : Art119Facts :=
      ⟨.established, .negated, .established, .established, .negated, .negated⟩
    let unknownBasinLocation : Art119Facts :=
      ⟨.established, .undetermined, .established, .established, .negated, .negated⟩
    (art119TortAndEcologicalDamageLiability.expected heritageOnlyPrivateHarm).privateTortLiabilityTriggered = .established ∧
    (art119TortAndEcologicalDamageLiability.expected heritageOnlyPrivateHarm).publicEcoDamageClaimRightTriggered = .negated ∧
    (art119TortAndEcologicalDamageLiability.expected purePublicEcoDamage).privateTortLiabilityTriggered = .negated ∧
    (art119TortAndEcologicalDamageLiability.expected purePublicEcoDamage).publicEcoDamageClaimRightTriggered = .established ∧
    (art119TortAndEcologicalDamageLiability.expected inBasinPrivateTort).privateTortLiabilityTriggered = .established ∧
    (art119TortAndEcologicalDamageLiability.expected outsideBasinSupplyZone).privateTortLiabilityTriggered = .negated ∧
    (art119TortAndEcologicalDamageLiability.expected unknownBasinLocation).privateTortLiabilityTriggered = .undetermined ∧
    (∀ (f : Art119Facts) (loc : FactStatus),
      (art119TortAndEcologicalDamageLiability.expected { f with inYellowRiverBasin := loc }).publicEcoDamageClaimRightTriggered =
        (art119TortAndEcologicalDamageLiability.expected f).publicEcoDamageClaimRightTriggered) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, fun _ _ => rfl⟩

@[legal_model] structure Art120Facts where
  violatedThisLaw : FactStatus
  constitutesCriminalOffense : FactStatus
  deriving DecidableEq

@[legal_model] structure Art120Result where
  criminalLiabilityPursued : FactStatus
  deriving DecidableEq

/-- 第 120 条：违反本法规定构成犯罪的，依法追究刑事责任。 -/
@[legal_model] def art120CriminalLiabilityReferral : LegalModel (Art120Facts → Art120Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 120 "1"
      "违反本法规定，构成犯罪的，依法追究刑事责任。")
    "同时满足违反本法规定且符合刑法构成犯罪要件的，依法追究刑事责任；具体罪名与量刑适用刑法。"
    "刑事追责转致条款，不替代刑法构成要件独立审查。"
    (fun f =>
      { criminalLiabilityPursued := f.violatedThisLaw.and f.constitutesCriminalOffense })
    (externalFacts := ["是否违反本法规定及是否达到刑法构成犯罪标准。"])

theorem art120_criminal_liability_referral_iff (f : Art120Facts) :
    ((art120CriminalLiabilityReferral.expected f).criminalLiabilityPursued = .established ↔
      f.violatedThisLaw = .established ∧ f.constitutesCriminalOffense = .established) ∧
    ((art120CriminalLiabilityReferral.expected f).criminalLiabilityPursued = .negated ↔
      f.violatedThisLaw = .negated ∨ f.constitutesCriminalOffense = .negated) := by
  simp [art120CriminalLiabilityReferral, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第十一章：附则（第 121–122 条） -/

/-- 第 121 条第（三）项明列的十三条黄河重要支流（一级支流）。 -/
@[legal_model, legal_non_action] inductive MajorTributary where
  | huangshui | taohe | zulihe | qingshuihe | daheihe | huangfuchuan
  | kuyehe | wudinghe | fenhe | weihe | yiluohe | qinhe | dawenhe
  deriving DecidableEq

@[legal_model] def art121MajorTributaries : LegalModel (List MajorTributary) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 121 "1"
      "本法下列用语的含义：\n（一）黄河干流，是指黄河源头至黄河河口，流经青海省、四川省、甘肃省、宁夏回族自治区、内蒙古自治区、山西省、陕西省、河南省、山东省的黄河主河段（含入海流路）；\n（二）黄河支流，是指直接或者间接流入黄河干流的河流，支流可以分为一级支流、二级支流等；\n（三）黄河重要支流，是指湟水、洮河、祖厉河、清水河、大黑河、皇甫川、窟野河、无定河、汾河、渭河、伊洛河、沁河、大汶河等一级支流；\n（四）黄河滩区，是指黄河流域河道管理范围内具有行洪、滞洪、沉沙功能，由于历史原因形成的有群众居住、耕种的滩地。")
    "第 121 条第（三）项明列十三条黄河重要支流，同时限定其须为一级支流并以“等”保留其他一级重要支流核定入口。"
    "完整枚举十三条明文重要支流，与第 121 条其余三项法定用语共同构成全法基础概念界定。"
    [.huangshui, .taohe, .zulihe, .qingshuihe, .daheihe, .huangfuchuan,
     .kuyehe, .wudinghe, .fenhe, .weihe, .yiluohe, .qinhe, .dawenhe]

@[legal_model] def art121MajorTributaryTerms : LegalModel.EnumerationMapping art121MajorTributaries :=
  art121MajorTributaries.mapAtoms
    [("湟水", .huangshui), ("洮河", .taohe), ("祖厉河", .zulihe), ("清水河", .qingshuihe),
     ("大黑河", .daheihe), ("皇甫川", .huangfuchuan), ("窟野河", .kuyehe), ("无定河", .wudinghe),
     ("汾河", .fenhe), ("渭河", .weihe), ("伊洛河", .yiluohe), ("沁河", .qinhe), ("大汶河", .dawenhe)]

@[legal_model] structure Art121Facts where
  isMainChannelFromSourceToEstuary : FactStatus
  flowsDirectlyOrIndirectlyIntoMainstem : FactStatus
  /-- 第（三）项明列十三条重要支流身份（`.named _` 命中十三条之一，`.excluded` 已查明排除全部十三条，`.unknown` 明列身份待核查）。 -/
  namedMajorTributary : NamedMembership MajorTributary
  isOtherPrimaryMajorTributary : FactStatus
  inRiverManagementScopeWithFloodSedimentFunction : FactStatus
  historicallyInhabitedOrFarmedShoal : FactStatus
  deriving DecidableEq

@[legal_model] structure Art121Result where
  isYellowRiverMainstem : FactStatus
  isYellowRiverTributary : FactStatus
  isYellowRiverMajorTributary : FactStatus
  isYellowRiverFloodplain : FactStatus
  deriving DecidableEq

/-- 第 121 条：黄河干流、黄河支流、黄河重要支流（明列十三条一级支流，显式区分命中、已排除与明列身份未知）及黄河滩区四项法定用语界定。 -/
@[legal_model] def art121StatutoryDefinitions : LegalModel (Art121Facts → Art121Result) :=
  LegalModel.literal
    art121MajorTributaries.reading.source
    "精确界定黄河干流（含入海流路）、支流（直接或间接流入干流）、重要支流（明列十三条一级支流及其他依法认定一级支流，明列身份待查且排除其他一级重要支流时保持 `.undetermined`）与黄河滩区（河道管理范围内具行洪滞洪沉沙功能且历史形成居住耕种滩地）。"
    "法定用语定义条文，为第 26、37、50、63、66、70、111 条等提供统一基础概念边界。"
    (fun f =>
      let inNamed : FactStatus := match f.namedMajorTributary with
        | .named t => FactStatus.ofBool (decide (t ∈ art121MajorTributaries.expected))
        | .excluded => .negated
        | .unknown => .undetermined
      { isYellowRiverMainstem := f.isMainChannelFromSourceToEstuary
        isYellowRiverTributary := f.flowsDirectlyOrIndirectlyIntoMainstem
        isYellowRiverMajorTributary := inNamed.or f.isOtherPrimaryMajorTributary
        isYellowRiverFloodplain :=
          f.inRiverManagementScopeWithFloodSedimentFunction.and f.historicallyInhabitedOrFarmedShoal })
    (externalFacts := ["主河段属性、直接/间接汇入干流属性、明列十三条重要支流身份（区分命中/已排除/未知）及其他一级重要支流属性、滩区历史居住耕种与行洪滞洪沉沙功能核定状态。"])

theorem art121_statutory_definitions_iff (f : Art121Facts) :
    ((art121StatutoryDefinitions.expected f).isYellowRiverMainstem = .established ↔
      f.isMainChannelFromSourceToEstuary = .established) ∧
    ((art121StatutoryDefinitions.expected f).isYellowRiverMainstem = .negated ↔
      f.isMainChannelFromSourceToEstuary = .negated) ∧
    ((art121StatutoryDefinitions.expected f).isYellowRiverTributary = .established ↔
      f.flowsDirectlyOrIndirectlyIntoMainstem = .established) ∧
    ((art121StatutoryDefinitions.expected f).isYellowRiverTributary = .negated ↔
      f.flowsDirectlyOrIndirectlyIntoMainstem = .negated) ∧
    ((art121StatutoryDefinitions.expected f).isYellowRiverMajorTributary = .established ↔
      (∃ t, f.namedMajorTributary = .named t) ∨ f.isOtherPrimaryMajorTributary = .established) ∧
    ((art121StatutoryDefinitions.expected f).isYellowRiverMajorTributary = .negated ↔
      f.namedMajorTributary = .excluded ∧ f.isOtherPrimaryMajorTributary = .negated) ∧
    ((art121StatutoryDefinitions.expected f).isYellowRiverFloodplain = .established ↔
      f.inRiverManagementScopeWithFloodSedimentFunction = .established ∧
      f.historicallyInhabitedOrFarmedShoal = .established) ∧
    ((art121StatutoryDefinitions.expected f).isYellowRiverFloodplain = .negated ↔
      f.inRiverManagementScopeWithFloodSedimentFunction = .negated ∨
      f.historicallyInhabitedOrFarmedShoal = .negated) := by
  cases ht : f.namedMajorTributary with
  | named t =>
    have hmem : t ∈ art121MajorTributaries.expected := by cases t <;> decide
    simp [art121StatutoryDefinitions, LegalModel.literal, ht, hmem, FactStatus.ofBool,
      FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
      fs_or_eq_established_iff, FactStatus.or_eq_negated_iff]
  | excluded =>
    simp [art121StatutoryDefinitions, LegalModel.literal, ht,
      FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
      fs_or_eq_established_iff, FactStatus.or_eq_negated_iff]
  | unknown =>
    simp [art121StatutoryDefinitions, LegalModel.literal, ht,
      FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
      fs_or_eq_established_iff, FactStatus.or_eq_negated_iff]

@[legal_model] structure Art122Facts where
  queryDate : Ymd
  deriving DecidableEq

@[legal_model] structure Art122Result where
  statuteInForceOnQueryDate : FactStatus
  deriving DecidableEq

/-- 第 122 条：本法自 2023 年 4 月 1 日起施行（调用 `CnLaw.Kernel.TimePeriod.Ymd` 精确公历日期比较）。 -/
@[legal_model] def art122EffectiveDate : LegalModel (Art122Facts → Art122Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 122 "1"
      "本法自2023年4月1日起施行。")
    "查询日期为合法公历日期且不早于 2023 年 4 月 1 日时本法施行状态成立，早于 2023 年 4 月 1 日为否定，非法公历日期保持未定。"
    "因 `CnLaw.Generated.ValidityEvents` 尚未登记 `cn_07_022`，本模型仅就施行日起算日作精确公历比较，不冒充已审核整法效力事件登记。"
    (fun f =>
      { statuteInForceOnQueryDate := ymdOnOrAfterStatus f.queryDate effectiveDate20230401 })
    (externalFacts := ["待核查行为或事项的公历日期。"])

theorem art122_effective_date_iff (f : Art122Facts) :
    ((art122EffectiveDate.expected f).statuteInForceOnQueryDate = .established ↔
      f.queryDate.valid = true ∧ effectiveDate20230401.le f.queryDate = true) ∧
    ((art122EffectiveDate.expected f).statuteInForceOnQueryDate = .negated ↔
      f.queryDate.valid = true ∧ effectiveDate20230401.le f.queryDate = false) ∧
    ((art122EffectiveDate.expected f).statuteInForceOnQueryDate = .undetermined ↔
      f.queryDate.valid = false) := by
  have hEffValid : effectiveDate20230401.valid = true := by decide
  simp [art122EffectiveDate, LegalModel.literal, ymdOnOrAfterStatus_spec, hEffValid]

/-- 第 122 条精确公历边界定理：2023-03-31 未施行、2023-04-01 当日生效施行、2023-02-29 非法日期保持 `.undetermined`。 -/
theorem art122_effective_date_exact_boundaries :
    (art122EffectiveDate.expected ⟨⟨2023, 3, 31⟩⟩).statuteInForceOnQueryDate = .negated ∧
    (art122EffectiveDate.expected ⟨⟨2023, 4, 1⟩⟩).statuteInForceOnQueryDate = .established ∧
    (art122EffectiveDate.expected ⟨⟨2023, 2, 29⟩⟩).statuteInForceOnQueryDate = .undetermined := by
  decide

end CnLaw.Semantics.Ecology.YellowRiverProtectionDisjoint.SafeguardsLiabilityAndSupplementary
