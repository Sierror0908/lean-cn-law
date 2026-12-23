import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Ecology.EcologyCodeBook1.Common

/-!
# 《中华人民共和国生态环境法典》第一编总则：生态保护补偿与突发生态环境事件应对（第111至126条）

- **正式法名**：《中华人民共和国生态环境法典》（全国目录 `cn_07_001`）
- **版本与施行**：2026年3月12日通过，2026年8月15日施行；逐字核对固定镜像
  `lexifina/china-law@8cfb75cfc5/法律/生态环境法典`（第111至126条）。
- **已建模条款**：
  1. 第六章 生态保护补偿（第111至116条）：三类补偿机制与六种补偿方式、县级以上稳定资金投入、
     财政纵向分类补偿与高红线覆盖率差异化支持及专款专用、受益与保护地区横向补偿与中央省级引导支持、
     市场化购买生态产品服务与社会资金补偿基金、监测/统计/标准技术支撑体系；
  2. 第七章 突发生态环境事件应对（第117至126条）：五阶段全周期应对职责、四级突发事件分级及国务院批准确立标准、
     分级负责属地为主部门协同体系、生态与应急部门协同联动、生产经营者防控制度储备演练与事发五步即时处置、
     自然灾害/事故灾难/公共卫生事件次生生态危害防控、三级应急预案制定与备案、县级以上监测预警启动与部门建议、
     跨相邻行政区域及时通报与接报联动响应、以及应急处置结束后立即评估并及时公布结果。
-/

namespace CnLaw.Semantics.Ecology.EcologyCodeBook1.CompensationAndEmergency

open CnLaw CnLaw.Organization CnLaw.LegalModel
open CnLaw.Semantics.Ecology.EcologyCodeBook1

/-! ## 第六章 生态保护补偿（第111至116条） -/

/-- 第111条第1款明列的三类生态保护补偿机制。 -/
@[legal_model, legal_non_action] inductive EcoCompensationMechanism where
  | fiscalVertical
  | interRegionalHorizontal
  | marketMechanism
  deriving DecidableEq, Repr

@[legal_model] def art111Mechanisms : LegalModel (List EcoCompensationMechanism) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 111) "1"
      "国家建立健全生态保护补偿制度，通过财政纵向补偿、地区间横向补偿、市场机制补偿等机制，对按照规定或者约定开展生态环境保护的地区、单位和个人予以补偿，按照生态系统的整体性、系统性及其内在规律，建立健全政府主导、企业和社会参与、市场化运作、可持续的生态保护补偿机制，促进对生态环境的整体保护。")
    "第111条第1款确立财政纵向补偿、地区间横向补偿与市场机制补偿三类核心机制，面向按规定或约定开展生态保护的地区、单位和个人。"
    "具体三类机制分别由第113、114、115条细化。"
    [.fiscalVertical, .interRegionalHorizontal, .marketMechanism]

@[legal_model] def art111MechanismTerms : LegalModel.EnumerationMapping art111Mechanisms :=
  art111Mechanisms.mapAtoms [
    ("财政纵向补偿", .fiscalVertical),
    ("地区间横向补偿", .interRegionalHorizontal),
    ("市场机制补偿", .marketMechanism)
  ]

/-- 第111条第2款明列的六种生态保护补偿方式。 -/
@[legal_model, legal_non_action] inductive EcoCompensationForm where
  | financialCompensation
  | counterpartCooperation
  | industrialTransfer
  | talentTraining
  | jointParkConstruction
  | ecoProductServicePurchase
  deriving DecidableEq, Repr

@[legal_model] def art111CompensationForms : LegalModel (List EcoCompensationForm) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 111) "2" "生态保护补偿可以采取资金补偿、对口协作、产业转移、人才培训、共建园区、购买生态产品和服务等多种方式。")
    "生态保护补偿不限于纯资金给付，可采取资金补偿、对口协作、产业转移、人才培训、共建园区、购买生态产品和服务等多种方式。"
    "“等多种方式”保留地方与市场创新的开放空间。"
    [.financialCompensation, .counterpartCooperation, .industrialTransfer,
     .talentTraining, .jointParkConstruction, .ecoProductServicePurchase]

@[legal_model] def art111CompensationFormTerms :
    LegalModel.EnumerationMapping art111CompensationForms :=
  art111CompensationForms.mapAtoms [
    ("资金补偿", .financialCompensation),
    ("对口协作", .counterpartCooperation),
    ("产业转移", .industrialTransfer),
    ("人才培训", .talentTraining),
    ("共建园区", .jointParkConstruction),
    ("购买生态产品和服务", .ecoProductServicePurchase)
  ]

/-- 第111条：生态保护补偿对象资格要件。 -/
@[legal_model] structure Art111Facts where
  mechanism : EcoCompensationMechanism
  form : EcoCompensationForm
  protectsEcologyByRuleOrAgreement : FactStatus
  isEligibleRegionUnitOrIndividual : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art111CompensationEligibility : LegalModel (Art111Facts → FactStatus) :=
  art111Mechanisms.withExpected
    (fun f => f.protectsEcologyByRuleOrAgreement.and f.isEligibleRegionUnitOrIndividual)
    "地区、单位和个人按照规定或者约定开展生态环境保护的，具备生态保护补偿受偿资格。"
    "具体补偿额度与分配方式依财政及横向协议确定。"

theorem art111_compensation_eligibility_full_spec (f : Art111Facts) :
    (art111CompensationEligibility.expected f = .established ↔
      f.protectsEcologyByRuleOrAgreement = .established ∧
      f.isEligibleRegionUnitOrIndividual = .established) ∧
    (art111CompensationEligibility.expected f = .negated ↔
      f.protectsEcologyByRuleOrAgreement = .negated ∨
      f.isEligibleRegionUnitOrIndividual = .negated) := by
  simp [art111CompensationEligibility, LegalModel.withExpected, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第112条：县级以上人民政府稳定资金投入机制与多元资金渠道要件。 -/
@[legal_model] structure Art112Facts where
  isCountyOrAboveGov : FactStatus
  stableFundingMechanismBuilt : FactStatus
  diversifiedFundingChannelsLawfullyExpanded : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art112StableCompensationFunding : LegalModel (Art112Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 112) "1" "县级以上人民政府应当构建稳定的生态保护补偿资金投入机制，依法通过多种方式拓宽生态保护补偿资金渠道。")
    "县级以上人民政府须同时构建稳定资金投入机制并依法拓宽多元补偿资金渠道。"
    "乡级人民政府不在本条强制主体之列。"
    (fun f => fsAnd3 f.isCountyOrAboveGov f.stableFundingMechanismBuilt
      f.diversifiedFundingChannelsLawfullyExpanded)
    (externalFacts := ["是否为县级以上政府", "稳定资金投入机制与多元资金渠道建设事实"])

theorem art112_stable_funding_full_spec (f : Art112Facts) :
    (art112StableCompensationFunding.expected f = .established ↔
      f.isCountyOrAboveGov = .established ∧
      f.stableFundingMechanismBuilt = .established ∧
      f.diversifiedFundingChannelsLawfullyExpanded = .established) ∧
    (art112StableCompensationFunding.expected f = .negated ↔
      f.isCountyOrAboveGov = .negated ∨
      f.stableFundingMechanismBuilt = .negated ∨
      f.diversifiedFundingChannelsLawfullyExpanded = .negated) := by
  simp [art112StableCompensationFunding, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-- 第113条：财政纵向分类补偿、重点生态功能区差异化转移支付与地方专款专用要件。 -/
@[legal_model] structure Art113Facts where
  protectsImportantEcoElement : FactStatus
  protectsKeyFunctionalRedlineOrReserveArea : FactStatus
  highRedlineCoverageDifferentiatedSupport : FactStatus
  localGovEnsuresEarmarkedForCompensation : FactStatus
  deriving DecidableEq, Repr

/-- 第113条双输出：`(符合财政纵向转移支付补偿对象范围, 地方政府落实补偿资金专款专用合规)`。 -/
@[legal_model] structure Art113Outcome where
  verticalTransferEligible : FactStatus
  localEarmarkedUseMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art113FiscalVerticalCompensation : LegalModel (Art113Facts → Art113Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 113) "1"
      "国家通过财政转移支付等方式，对开展重要生态环境要素保护的地区、单位和个人，以及在依法划定的重点生态功能区、生态保护红线、自然保护地等生态功能重要区域开展生态环境保护的地区、单位和个人，予以补偿。")
    "第113条覆盖重要生态环境要素分类补偿与重点生态功能区/红线/自然保护地转移支付补偿两条受偿范围，并强制要求有关地方人民政府确保补偿资金专款用于生态保护补偿。"
    "第2、3款同时明确中央财政按七大要素及法定野生动植物资源分类补偿，并加大对红线覆盖比例较高地区差异化支持。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 113) "2" "中央财政按照森林、草原、湿地、荒漠、海洋、水流、耕地以及法律、行政法规和国家规定的水生生物资源、陆生野生动植物资源等其他重要生态环境要素分类实施补偿。有关地方人民政府可以在中央财政分类补偿的基础上，按照中央与地方财政事权和支出责任划分原则，结合本地实际建立分类补偿制度，对开展重要生态环境要素保护的单位和个人加大补偿力度。") "第113条第2款中央分类补偿与地方叠加补偿。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 113) "3" "中央财政安排重点生态功能区转移支付，结合财力状况逐步增加转移支付规模。根据生态效益外溢性、生态功能重要性、生态环境敏感性和脆弱性等特点，在重点生态功能区转移支付中实施差异化补偿，加大对生态保护红线覆盖比例较高地区支持力度。") "第113条第3款差异化转移支付。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 113) "4" "有关地方人民政府应当落实生态保护补偿资金，确保其用于生态保护补偿。") "第113条第4款补偿资金专款专用义务。"
    ])
    (fun f =>
      ⟨f.protectsImportantEcoElement.or f.protectsKeyFunctionalRedlineOrReserveArea,
       f.localGovEnsuresEarmarkedForCompensation⟩)
    (externalFacts := ["是否开展重要生态要素保护或重点生态功能区/红线/保护地保护", "地方政府是否确保资金专款用于生态保护补偿"])

theorem art113_vertical_compensation_full_spec (f : Art113Facts) :
    ((art113FiscalVerticalCompensation.expected f).verticalTransferEligible = .established ↔
      f.protectsImportantEcoElement = .established ∨
      f.protectsKeyFunctionalRedlineOrReserveArea = .established) ∧
    ((art113FiscalVerticalCompensation.expected f).verticalTransferEligible = .negated ↔
      f.protectsImportantEcoElement = .negated ∧
      f.protectsKeyFunctionalRedlineOrReserveArea = .negated) ∧
    ((art113FiscalVerticalCompensation.expected f).localEarmarkedUseMet = .established ↔
      f.localGovEnsuresEarmarkedForCompensation = .established) ∧
    ((art113FiscalVerticalCompensation.expected f).localEarmarkedUseMet = .negated ↔
      f.localGovEnsuresEarmarkedForCompensation = .negated) := by
  simp [art113FiscalVerticalCompensation, LegalModel.literal, fs_or_eq_established_iff,
    fs_or_eq_negated_iff]

/-- 第114条：地区间横向生态保护补偿协商/协调建立及中央省级财政引导支持要件。 -/
@[legal_model] structure Art114Facts where
  beneficiaryAndProtectingGovsConsult : FactStatus
  superiorGovOrganizesCoordination : FactStatus
  crossProvOrPrefecturalCriticalEcoRegion : FactStatus
  notableHorizontalCompAchievement : FactStatus
  deriving DecidableEq, Repr

/-- 第114条双输出：`(横向补偿机制具备合法建立路径, 符合中央/省级财政或部委引导支持条件)`。 -/
@[legal_model] structure Art114Outcome where
  horizontalMechanismPathValid : FactStatus
  guidanceSupportEligible : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art114HorizontalCompensation : LegalModel (Art114Facts → Art114Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 114) "1"
      "国家鼓励、指导、推动受益地区与保护地区人民政府通过协商等方式建立生态保护补偿机制，开展地区间横向生态保护补偿。根据生态环境保护的需要，上级人民政府可以组织、协调下级人民政府之间开展地区间横向生态保护补偿。")
    "横向生态保护补偿可通过受益地与保护地协商建立或上级政府组织协调建立；对跨省/跨市州生态功能特别重要重点区域或取得显著成效的，中央/省级财政及发展改革、财政等部门可给予引导或规划资金项目支持。"
    "“可以给予”属裁量性财政激励授权。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 114) "2" "对在生态功能特别重要的跨省、自治区、直辖市和跨自治州、设区的市重点区域开展地区间横向生态保护补偿的，中央财政和省级财政可以给予引导支持。对开展地区间横向生态保护补偿取得显著成效的，国务院发展改革、财政等有关部门可以在规划、资金、项目安排等方面给予适当支持。") "第114条第2款中央省级引导支持与部委激励。"
    ])
    (fun f =>
      let path := f.beneficiaryAndProtectingGovsConsult.or f.superiorGovOrganizesCoordination
      ⟨path, path.and (f.crossProvOrPrefecturalCriticalEcoRegion.or f.notableHorizontalCompAchievement)⟩)
    (externalFacts := ["是否通过受益与保护地协商或上级协调建立", "是否属跨省/跨市州特别重要区域或取得显著成效"])

theorem art114_horizontal_compensation_full_spec (f : Art114Facts) :
    ((art114HorizontalCompensation.expected f).horizontalMechanismPathValid = .established ↔
      f.beneficiaryAndProtectingGovsConsult = .established ∨
      f.superiorGovOrganizesCoordination = .established) ∧
    ((art114HorizontalCompensation.expected f).horizontalMechanismPathValid = .negated ↔
      f.beneficiaryAndProtectingGovsConsult = .negated ∧
      f.superiorGovOrganizesCoordination = .negated) ∧
    ((art114HorizontalCompensation.expected f).guidanceSupportEligible = .established ↔
      (f.beneficiaryAndProtectingGovsConsult = .established ∨
       f.superiorGovOrganizesCoordination = .established) ∧
      (f.crossProvOrPrefecturalCriticalEcoRegion = .established ∨
       f.notableHorizontalCompAchievement = .established)) ∧
    ((art114HorizontalCompensation.expected f).guidanceSupportEligible = .negated ↔
      (f.beneficiaryAndProtectingGovsConsult = .negated ∧
       f.superiorGovOrganizesCoordination = .negated) ∨
      (f.crossProvOrPrefecturalCriticalEcoRegion = .negated ∧
       f.notableHorizontalCompAchievement = .negated)) := by
  simp [art114HorizontalCompensation, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff]

/-- 第115条：市场机制补偿（购买生态产品服务及市场化补偿基金）要件。 -/
@[legal_model] structure Art115Facts where
  followsMarketRules : FactStatus
  purchasesEcoProductsOrServices : FactStatus
  socialCapitalEstablishesMarketizedFundLawfully : FactStatus
  deriving DecidableEq, Repr

/-- 第115条双输出：`(市场规则购买生态产品服务路径合规, 社会资金设立市场化补偿基金路径合规)`。 -/
@[legal_model] structure Art115Outcome where
  marketPurchaseValid : FactStatus
  marketizedFundValid : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art115MarketCompensation : LegalModel (Art115Facts → Art115Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 115) "2"
      "国家鼓励企业、公益组织等社会力量以及地方人民政府按照市场规则，通过购买生态产品和服务等方式开展生态保护补偿。")
    "市场化生态保护补偿包含依市场规则购买生态产品和服务以及依法设立市场化运作的生态保护补偿基金两条路径。"
    "基金运作仍须遵守金融与公益基金监管法律。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 115) "1" "国家充分发挥市场机制在生态保护补偿中的作用，推进生态保护补偿市场化发展。") "第115条第1款市场机制总则。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 115) "3" "国家鼓励、引导社会资金建立市场化运作的生态保护补偿基金，依法有序参与生态保护补偿。") "第115条第3款社会资金设立补偿基金。"
    ])
    (fun f => ⟨f.followsMarketRules.and f.purchasesEcoProductsOrServices,
      f.socialCapitalEstablishesMarketizedFundLawfully⟩)
    (externalFacts := ["是否按市场规则购买生态产品服务", "是否依法设立市场化运作的生态保护补偿基金"])

theorem art115_market_compensation_full_spec (f : Art115Facts) :
    ((art115MarketCompensation.expected f).marketPurchaseValid = .established ↔
      f.followsMarketRules = .established ∧ f.purchasesEcoProductsOrServices = .established) ∧
    ((art115MarketCompensation.expected f).marketPurchaseValid = .negated ↔
      f.followsMarketRules = .negated ∨ f.purchasesEcoProductsOrServices = .negated) ∧
    ((art115MarketCompensation.expected f).marketizedFundValid = .established ↔
      f.socialCapitalEstablishesMarketizedFundLawfully = .established) ∧
    ((art115MarketCompensation.expected f).marketizedFundValid = .negated ↔
      f.socialCapitalEstablishesMarketizedFundLawfully = .negated) := by
  simp [art115MarketCompensation, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第116条：生态保护补偿监测、统计与标准三大技术支撑体系要件。 -/
@[legal_model] structure Art116Facts where
  monitoringSupportInPlace : FactStatus
  statisticsSystemInPlace : FactStatus
  standardSystemInPlace : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art116CompensationTechSupport : LegalModel (Art116Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 116) "1"
      "国家完善生态保护补偿监测支撑体系，建立健全生态保护补偿统计体系，完善生态保护补偿标准体系，为生态保护补偿工作提供技术支撑。")
    "生态保护补偿技术支撑要求监测支撑体系、统计体系与标准体系三项齐备。"
    "为横向及纵向补偿核定提供客观技术依据。"
    (fun f => fsAnd3 f.monitoringSupportInPlace f.statisticsSystemInPlace f.standardSystemInPlace)
    (externalFacts := ["生态保护补偿监测、统计与标准三项技术支撑体系建设事实"])

theorem art116_comp_tech_support_full_spec (f : Art116Facts) :
    (art116CompensationTechSupport.expected f = .established ↔
      f.monitoringSupportInPlace = .established ∧
      f.statisticsSystemInPlace = .established ∧
      f.standardSystemInPlace = .established) ∧
    (art116CompensationTechSupport.expected f = .negated ↔
      f.monitoringSupportInPlace = .negated ∨
      f.statisticsSystemInPlace = .negated ∨
      f.standardSystemInPlace = .negated) := by
  simp [art116CompensationTechSupport, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-! ## 第七章 突发生态环境事件应对（第117至126条） -/

/-- 第117条明列的突发生态环境事件全周期五个应对阶段。 -/
@[legal_model, legal_non_action] inductive EmergencyLifecycleStage where
  | preventionAndPreparedness
  | monitoringAndEarlyWarning
  | emergencyDisposal
  | investigationAndAssessment
  | postEventRecovery
  deriving DecidableEq, Repr

@[legal_model] def art117EmergencyStages : LegalModel (List EmergencyLifecycleStage) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 117) "1"
      "各级人民政府及其有关部门、企业事业单位和其他生产经营者，应当依法做好突发生态环境事件的预防准备、监测预警、应急处置、调查评估、事后恢复等工作。")
    "第117条要求各级政府及其有关部门与生产经营者依法覆盖预防准备、监测预警、应急处置、调查评估、事后恢复全周期五阶段。"
    "具体预案、预警与评估职责由第121至126条展开。"
    [.preventionAndPreparedness, .monitoringAndEarlyWarning, .emergencyDisposal,
     .investigationAndAssessment, .postEventRecovery]

@[legal_model] def art117EmergencyStageTerms : LegalModel.EnumerationMapping art117EmergencyStages :=
  art117EmergencyStages.mapAtoms [
    ("预防准备", .preventionAndPreparedness),
    ("监测预警", .monitoringAndEarlyWarning),
    ("应急处置", .emergencyDisposal),
    ("调查评估", .investigationAndAssessment),
    ("事后恢复", .postEventRecovery)
  ]

/-- 第117条：突发事件全周期应对义务履行要件。 -/
@[legal_model] structure Art117Facts where
  stage : EmergencyLifecycleStage
  isGovDeptOrOperator : FactStatus
  lawfullyPerformsStageDuty : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art117EmergencyLifecycleDuty : LegalModel (Art117Facts → FactStatus) :=
  art117EmergencyStages.withExpected
    (fun f => f.isGovDeptOrOperator.and f.lawfullyPerformsStageDuty)
    "各级人民政府及其有关部门、企业事业单位和其他生产经营者均须依法履行各阶段突发事件应对义务。"
    "与《突发事件应对法》一般规则衔接适用。"

theorem art117_emergency_lifecycle_full_spec (f : Art117Facts) :
    (art117EmergencyLifecycleDuty.expected f = .established ↔
      f.isGovDeptOrOperator = .established ∧ f.lawfullyPerformsStageDuty = .established) ∧
    (art117EmergencyLifecycleDuty.expected f = .negated ↔
      f.isGovDeptOrOperator = .negated ∨ f.lawfullyPerformsStageDuty = .negated) := by
  simp [art117EmergencyLifecycleDuty, LegalModel.withExpected, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第118条明列的突发生态环境事件四级分类。 -/
@[legal_model, legal_non_action] inductive EmergencySeverityGrade where
  | especiallyMajor
  | major
  | relativelyMajor
  | general
  deriving DecidableEq, Repr

@[legal_model] def art118SeverityGrades : LegalModel (List EmergencySeverityGrade) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 118) "1"
      "按照社会危害程度、影响范围等因素，突发生态环境事件分为特别重大、重大、较大和一般四级。突发生态环境事件的分级标准由国务院生态环境主管部门会同有关部门制定，报国务院批准后公布实施。")
    "第118条确立特别重大、重大、较大和一般四级分级体制，且分级标准须报国务院批准后公布实施。"
    "未经国务院批准的部门草案不具有法定统一分级效力。"
    [.especiallyMajor, .major, .relativelyMajor, .general]

@[legal_model] def art118SeverityGradeTerms : LegalModel.EnumerationMapping art118SeverityGrades :=
  art118SeverityGrades.mapAtoms [
    ("特别重大", .especiallyMajor),
    ("重大", .major),
    ("较大", .relativelyMajor),
    ("一般", .general)
  ]

/-- 第118条：事件分级标准合法生效与定级核对要件。 -/
@[legal_model] structure Art118Facts where
  grade : EmergencySeverityGrade
  gradingStandardApprovedByStateCouncil : FactStatus
  classifiedBySocialHarmAndScope : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art118EmergencyGrading : LegalModel (Art118Facts → FactStatus) :=
  art118SeverityGrades.withExpected
    (fun f => f.gradingStandardApprovedByStateCouncil.and f.classifiedBySocialHarmAndScope)
    "突发生态环境事件定级须依据经国务院批准公布的分级标准并综合社会危害程度与影响范围认定。"
    "具体分级定量阈值以国务院批准公布的分级标准为准。"

theorem art118_emergency_grading_full_spec (f : Art118Facts) :
    (art118EmergencyGrading.expected f = .established ↔
      f.gradingStandardApprovedByStateCouncil = .established ∧
      f.classifiedBySocialHarmAndScope = .established) ∧
    (art118EmergencyGrading.expected f = .negated ↔
      f.gradingStandardApprovedByStateCouncil = .negated ∨
      f.classifiedBySocialHarmAndScope = .negated) := by
  simp [art118EmergencyGrading, LegalModel.withExpected, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第119条：分级负责、属地为主、部门协同应急责任体系要件。 -/
@[legal_model] structure Art119Facts where
  tieredAndTerritorialPrimaryAndSectoralCoord : FactStatus
  controlsRiskAndProtectsSensitiveTargets : FactStatus
  timelyProperScientificDisposal : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art119EmergencyResponsibilitySystem : LegalModel (Art119Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 119) "1"
      "国家建立健全分级负责、属地为主、部门协同的突发生态环境事件应对责任体系，严密防控生态环境风险、保护生态环境敏感目标，及时妥善科学处置各类突发生态环境事件。")
    "应急责任体系须同时满足分级负责属地为主部门协同、严密防控风险保护敏感目标与及时妥善科学处置三要件。"
    "属应急应对基本责任原则。"
    (fun f => fsAnd3 f.tieredAndTerritorialPrimaryAndSectoralCoord
      f.controlsRiskAndProtectsSensitiveTargets f.timelyProperScientificDisposal)
    (externalFacts := ["责任体系三原则、敏感目标保护与科学处置落实事实"])

theorem art119_emergency_resp_full_spec (f : Art119Facts) :
    (art119EmergencyResponsibilitySystem.expected f = .established ↔
      f.tieredAndTerritorialPrimaryAndSectoralCoord = .established ∧
      f.controlsRiskAndProtectsSensitiveTargets = .established ∧
      f.timelyProperScientificDisposal = .established) ∧
    (art119EmergencyResponsibilitySystem.expected f = .negated ↔
      f.tieredAndTerritorialPrimaryAndSectoralCoord = .negated ∨
      f.controlsRiskAndProtectsSensitiveTargets = .negated ∨
      f.timelyProperScientificDisposal = .negated) := by
  simp [art119EmergencyResponsibilitySystem, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-- 第120条：生态环境与应急管理等部门信息共享和协调联动要件。 -/
@[legal_model] structure Art120Facts where
  ecoAndEmergencyDeptsCooperate : FactStatus
  infoSharedAndCoordinatedLinkage : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art120InterDeptEmergencyLinkage : LegalModel (Art120Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 120) "1" "生态环境、应急管理等有关部门应当密切配合，加强信息共享、协调联动，共同做好突发生态环境事件应对工作。")
    "生态环境、应急管理等有关部门须密切配合并同步加强信息共享与协调联动。"
    "避免部门信息壁垒延误处置。"
    (fun f => f.ecoAndEmergencyDeptsCooperate.and f.infoSharedAndCoordinatedLinkage)
    (externalFacts := ["生态环境与应急管理部门配合、信息共享和协调联动事实"])

theorem art120_inter_dept_linkage_full_spec (f : Art120Facts) :
    (art120InterDeptEmergencyLinkage.expected f = .established ↔
      f.ecoAndEmergencyDeptsCooperate = .established ∧
      f.infoSharedAndCoordinatedLinkage = .established) ∧
    (art120InterDeptEmergencyLinkage.expected f = .negated ↔
      f.ecoAndEmergencyDeptsCooperate = .negated ∨
      f.infoSharedAndCoordinatedLinkage = .negated) := by
  simp [art120InterDeptEmergencyLinkage, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第121条：生产经营者事前隐患排查/物资储备/定期演练与事发即时处置/通报/报告五步义务要件。 -/
@[legal_model] structure Art121Facts where
  riskControlAndHazardEliminationMet : FactStatus
  emergencySuppliesReservedAndDrillsHeld : FactStatus
  incidentOccurredOrImminent : FactStatus
  immediateHandlingAndSourceControl : FactStatus
  timelyNotifiedPotentiallyAffected : FactStatus
  reportedToEcoAndEmergencyDeptsAndAcceptedProbe : FactStatus
  deriving DecidableEq, Repr

/-- 第121条双输出：`(事前防控储备演练合规, 事发或可能发生时即时处置通报报告合规)`。 -/
@[legal_model] structure Art121Outcome where
  preparednessCompliant : FactStatus
  incidentResponseCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art121OperatorEmergencyDuties : LegalModel (Art121Facts → Art121Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 121) "2"
      "企业事业单位和其他生产经营者应当按照国家规定储备必要的生态环境应急物资和装备，定期开展应急演练，做好应急准备。在发生或者可能发生突发生态环境事件时，企业事业单位和其他生产经营者应当立即采取措施处理，切断或者控制污染源，防止危害扩大，及时通报可能受到危害者，并向生态环境、应急管理等有关部门报告，接受调查处理。")
    "生产经营者事前须完成风险防控隐患消除、必要应急物资装备储备与定期演练；发生或可能发生突发事件时须同步立即处理控源防扩散、及时通报可能受危害者、并向生态环境及应急管理等部门报告且接受调查处理。"
    "“发生或者可能发生”均触发即时响应义务，无须等待损害既遂。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 121) "1" "企业事业单位和其他生产经营者应当依法完善突发生态环境事件风险防控措施，开展隐患排查，及时消除隐患。") "第121条第1款风险防控与隐患排查消除。"
    ])
    (fun f =>
      ⟨f.riskControlAndHazardEliminationMet.and f.emergencySuppliesReservedAndDrillsHeld,
       f.incidentOccurredOrImminent.not.or
         (fsAnd3 f.immediateHandlingAndSourceControl f.timelyNotifiedPotentiallyAffected
           f.reportedToEcoAndEmergencyDeptsAndAcceptedProbe)⟩)
    (externalFacts := ["事前防控、物资储备、演练事实", "是否发生或可能发生突发事件及即时控源、通报、报告事实"])

theorem art121_operator_emergency_full_spec (f : Art121Facts) :
    ((art121OperatorEmergencyDuties.expected f).preparednessCompliant = .established ↔
      f.riskControlAndHazardEliminationMet = .established ∧
      f.emergencySuppliesReservedAndDrillsHeld = .established) ∧
    ((art121OperatorEmergencyDuties.expected f).preparednessCompliant = .negated ↔
      f.riskControlAndHazardEliminationMet = .negated ∨
      f.emergencySuppliesReservedAndDrillsHeld = .negated) ∧
    ((art121OperatorEmergencyDuties.expected f).incidentResponseCompliant = .established ↔
      f.incidentOccurredOrImminent = .negated ∨
      (f.immediateHandlingAndSourceControl = .established ∧
       f.timelyNotifiedPotentiallyAffected = .established ∧
       f.reportedToEcoAndEmergencyDeptsAndAcceptedProbe = .established)) ∧
    ((art121OperatorEmergencyDuties.expected f).incidentResponseCompliant = .negated ↔
      f.incidentOccurredOrImminent = .established ∧
      (f.immediateHandlingAndSourceControl = .negated ∨
       f.timelyNotifiedPotentiallyAffected = .negated ∨
       f.reportedToEcoAndEmergencyDeptsAndAcceptedProbe = .negated)) := by
  simp [art121OperatorEmergencyDuties, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff, fsAnd3_est, fsAnd3_neg]

/-- 第122条明列的三类可能引发次生生态危害的突发事件类别。 -/
@[legal_model, legal_non_action] inductive SecondaryEcoHarmTrigger where
  | naturalDisaster
  | accidentDisaster
  | publicHealthIncident
  deriving DecidableEq, Repr

@[legal_model] def art122SecondaryTriggers : LegalModel (List SecondaryEcoHarmTrigger) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 122) "1"
      "各级人民政府及其有关部门、企业事业单位和其他生产经营者，在自然灾害、事故灾难、公共卫生事件应急处置过程中，应当采取必要措施，避免或者减少对生态环境造成的危害。")
    "在自然灾害、事故灾难、公共卫生事件三类突发事件应急处置过程中，政府及其部门与生产经营者均须采取必要措施避免或减少次生生态环境危害。"
    "防范消防废水、医疗废物等应急处置次生环境污染。"
    [.naturalDisaster, .accidentDisaster, .publicHealthIncident]

@[legal_model] def art122SecondaryTriggerTerms :
    LegalModel.EnumerationMapping art122SecondaryTriggers :=
  art122SecondaryTriggers.mapAtoms [
    ("自然灾害", .naturalDisaster),
    ("事故灾难", .accidentDisaster),
    ("公共卫生事件", .publicHealthIncident)
  ]

/-- 第122条：三类突发事件应急处置中次生生态危害防控要件。 -/
@[legal_model] structure Art122Facts where
  triggerKind : SecondaryEcoHarmTrigger
  inEmergencyDisposalProcess : FactStatus
  takesNecessaryMeasuresToAvoidOrReduceEcoHarm : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art122SecondaryEcoHarmPrevention : LegalModel (Art122Facts → FactStatus) :=
  art122SecondaryTriggers.withExpected
    (fun f => f.inEmergencyDisposalProcess.not.or f.takesNecessaryMeasuresToAvoidOrReduceEcoHarm)
    "处于自然灾害、事故灾难或公共卫生事件应急处置过程中时，须采取必要措施避免或减少生态环境危害。"
    "不替代对应专项应急处置法。"

theorem art122_secondary_eco_harm_full_spec (f : Art122Facts) :
    (art122SecondaryEcoHarmPrevention.expected f = .established ↔
      f.inEmergencyDisposalProcess = .negated ∨
      f.takesNecessaryMeasuresToAvoidOrReduceEcoHarm = .established) ∧
    (art122SecondaryEcoHarmPrevention.expected f = .negated ↔
      f.inEmergencyDisposalProcess = .established ∧
      f.takesNecessaryMeasuresToAvoidOrReduceEcoHarm = .negated) := by
  simp [art122SecondaryEcoHarmPrevention, LegalModel.withExpected, fs_or_eq_established_iff,
    fs_or_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第123条：国家、县级以上地方政府与生产经营者三级应急预案制定及备案要件。 -/
@[legal_model] structure Art123Facts where
  stateCouncilNationalPlanFormulatedAndImplemented : FactStatus
  countyAboveLocalPlanFormulatedAndFiled : FactStatus
  operatorPlanFormulatedAndFiledWithEcoDept : FactStatus
  deriving DecidableEq, Repr

/-- 第123条三轨输出：`(国家应急预案合规, 县级以上地方政府预案制定并备案合规, 生产经营者预案制定并报生态等部门备案合规)`。 -/
@[legal_model] structure Art123Outcome where
  nationalPlanMet : FactStatus
  localPlanMet : FactStatus
  operatorPlanMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art123EmergencyPlans : LegalModel (Art123Facts → Art123Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 123) "1"
      "国务院组织制定国家突发生态环境事件应急预案并组织实施。县级以上地方人民政府应当制定本行政区域的突发生态环境事件应急预案并按照规定备案。")
    "第123条分设国务院国家应急预案、县级以上地方政府应急预案及备案、生产经营者应急预案及向生态环境等部门备案三轨独立义务。"
    "地方政府与生产经营者预案均须依法履行备案程序。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 123) "2" "企业事业单位和其他生产经营者应当按照国家规定制定突发生态环境事件应急预案，报生态环境等有关部门备案。") "第123条第2款生产经营者应急预案及备案义务。"
    ])
    (fun f => ⟨f.stateCouncilNationalPlanFormulatedAndImplemented,
      f.countyAboveLocalPlanFormulatedAndFiled,
      f.operatorPlanFormulatedAndFiledWithEcoDept⟩)
    (externalFacts := ["三级应急预案制定、实施与备案事实"])

theorem art123_emergency_plans_full_spec (f : Art123Facts) :
    ((art123EmergencyPlans.expected f).nationalPlanMet = .established ↔
      f.stateCouncilNationalPlanFormulatedAndImplemented = .established) ∧
    ((art123EmergencyPlans.expected f).nationalPlanMet = .negated ↔
      f.stateCouncilNationalPlanFormulatedAndImplemented = .negated) ∧
    ((art123EmergencyPlans.expected f).localPlanMet = .established ↔
      f.countyAboveLocalPlanFormulatedAndFiled = .established) ∧
    ((art123EmergencyPlans.expected f).localPlanMet = .negated ↔
      f.countyAboveLocalPlanFormulatedAndFiled = .negated) ∧
    ((art123EmergencyPlans.expected f).operatorPlanMet = .established ↔
      f.operatorPlanFormulatedAndFiledWithEcoDept = .established) ∧
    ((art123EmergencyPlans.expected f).operatorPlanMet = .negated ↔
      f.operatorPlanFormulatedAndFiledWithEcoDept = .negated) := by
  simp [art123EmergencyPlans, LegalModel.literal]

/-- 第124条：县级以上政府突发事件预警发布启动应急措施与生态环境主管部门研判建议要件。 -/
@[legal_model] structure Art124Facts where
  isCountyOrAboveGov : FactStatus
  ecoDamagedAndMayAffectHealthAndEcoSecurity : FactStatus
  timelyWarningPublishedAndMeasuresLaunched : FactStatus
  ecoDeptJudgesIncidentPossible : FactStatus
  timelyAdvisedSameLevelGovToWarn : FactStatus
  deriving DecidableEq, Repr

/-- 第124条双输出：`(政府依法及时发布预警并启动应急措施合规, 生态环境主管部门研判并及时提出预警建议合规)`。 -/
@[legal_model] structure Art124Outcome where
  govWarningAndLaunchMet : FactStatus
  ecoDeptWarningAdviceMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art124MonitoringAndEarlyWarning : LegalModel (Art124Facts → Art124Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 124) "1"
      "县级以上人民政府应当建立健全突发生态环境事件监测预警机制，组织制定预警方案；生态环境受到损害，可能影响公众健康和生态安全时，依法及时发布预警信息，启动应急措施。")
    "当生态环境受损且可能影响公众健康和生态安全时，县级以上人民政府须依法及时发布预警并启动应急措施；生态环境主管部门研判可能发生突发事件时须及时向本级政府提出预警建议。"
    "两项职责分别对应政府决定发布权与生态部门风险研判建议权。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 124) "2" "生态环境主管部门应当加强对可能导致突发生态环境事件的风险信息的收集、分析和研判，经研判可能发生突发生态环境事件时，及时向本级人民政府提出预警信息发布建议。") "第124条第2款生态环境主管部门风险研判与预警建议义务。"
    ])
    (fun f =>
      ⟨(f.isCountyOrAboveGov.and f.ecoDamagedAndMayAffectHealthAndEcoSecurity).not.or
         f.timelyWarningPublishedAndMeasuresLaunched,
       f.ecoDeptJudgesIncidentPossible.not.or f.timelyAdvisedSameLevelGovToWarn⟩)
    (externalFacts := ["是否属县级以上政府及生态环境受损是否可能影响公众健康与生态安全", "预警发布与应急启动事实", "部门研判结论与建议提交事实"])

theorem art124_monitoring_warning_full_spec (f : Art124Facts) :
    ((art124MonitoringAndEarlyWarning.expected f).govWarningAndLaunchMet = .established ↔
      f.isCountyOrAboveGov = .negated ∨
      f.ecoDamagedAndMayAffectHealthAndEcoSecurity = .negated ∨
      f.timelyWarningPublishedAndMeasuresLaunched = .established) ∧
    ((art124MonitoringAndEarlyWarning.expected f).govWarningAndLaunchMet = .negated ↔
      f.isCountyOrAboveGov = .established ∧
      f.ecoDamagedAndMayAffectHealthAndEcoSecurity = .established ∧
      f.timelyWarningPublishedAndMeasuresLaunched = .negated) ∧
    ((art124MonitoringAndEarlyWarning.expected f).ecoDeptWarningAdviceMet = .established ↔
      f.ecoDeptJudgesIncidentPossible = .negated ∨ f.timelyAdvisedSameLevelGovToWarn = .established) ∧
    ((art124MonitoringAndEarlyWarning.expected f).ecoDeptWarningAdviceMet = .negated ↔
      f.ecoDeptJudgesIncidentPossible = .established ∧ f.timelyAdvisedSameLevelGovToWarn = .negated) := by
  simp [art124MonitoringAndEarlyWarning, LegalModel.literal, fs_or_eq_established_iff,
    fs_or_eq_negated_iff, fs_and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff, and_assoc, or_assoc]

/-- 第125条：涉相邻行政区域突发事件及时通报与接报政府启动联动应急响应要件。 -/
@[legal_model] structure Art125Facts where
  involvesOrMayInvolveAdjacentRegion : FactStatus
  originTimelyNotifiedAdjacentSameLevel : FactStatus
  adjacentGovReceivedNotification : FactStatus
  adjacentTimelyLaunchedResponseAndLinkage : FactStatus
  deriving DecidableEq, Repr

/-- 第125条双输出：`(事发地政府及生态部门及时通报合规, 接报相邻政府及时启动响应联动合规)`。 -/
@[legal_model] structure Art125Outcome where
  originNotificationMet : FactStatus
  adjacentResponseMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art125CrossRegionEmergencyNotice : LegalModel (Art125Facts → Art125Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 125) "1"
      "突发生态环境事件涉及或者可能涉及相邻行政区域的，事发地人民政府及其生态环境主管部门应当及时通报相邻行政区域同级人民政府及其生态环境主管部门。")
    "事件涉及或可能涉及相邻行政区域时，事发地政府及生态部门须及时通报相邻同级政府及生态部门；接到通报的人民政府须按国家规定及时启动应急响应并采取应急联动措施。"
    "“可能涉及”即触发通报义务，无须等到跨界污染实际抵达。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 125) "2" "接到通报的人民政府应当按照国家规定，及时启动应急响应，采取应急联动措施。") "第125条第2款接报政府应急响应与联动义务。"
    ])
    (fun f =>
      ⟨f.involvesOrMayInvolveAdjacentRegion.not.or f.originTimelyNotifiedAdjacentSameLevel,
       f.adjacentGovReceivedNotification.not.or f.adjacentTimelyLaunchedResponseAndLinkage⟩)
    (externalFacts := ["事件是否涉及或可能涉及相邻行政区域", "事发地通报及时性", "相邻政府接报与启动应急联动事实"])

theorem art125_cross_region_notice_full_spec (f : Art125Facts) :
    ((art125CrossRegionEmergencyNotice.expected f).originNotificationMet = .established ↔
      f.involvesOrMayInvolveAdjacentRegion = .negated ∨
      f.originTimelyNotifiedAdjacentSameLevel = .established) ∧
    ((art125CrossRegionEmergencyNotice.expected f).originNotificationMet = .negated ↔
      f.involvesOrMayInvolveAdjacentRegion = .established ∧
      f.originTimelyNotifiedAdjacentSameLevel = .negated) ∧
    ((art125CrossRegionEmergencyNotice.expected f).adjacentResponseMet = .established ↔
      f.adjacentGovReceivedNotification = .negated ∨
      f.adjacentTimelyLaunchedResponseAndLinkage = .established) ∧
    ((art125CrossRegionEmergencyNotice.expected f).adjacentResponseMet = .negated ↔
      f.adjacentGovReceivedNotification = .established ∧
      f.adjacentTimelyLaunchedResponseAndLinkage = .negated) := by
  simp [art125CrossRegionEmergencyNotice, LegalModel.literal, fs_or_eq_established_iff,
    fs_or_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第126条：应急处置结束后立即评估生态影响损失、及时公布结果及作为后续重要依据要件。 -/
@[legal_model] structure Art126Facts where
  emergencyDisposalEnded : FactStatus
  immediateImpactAndLossAssessed : FactStatus
  assessmentResultsTimelyPublished : FactStatus
  usedAsBasisForProbeCompAndRestoration : FactStatus
  deriving DecidableEq, Repr

/-- 第126条双输出：`(立即评估且及时公布结果合规, 评估结果用于调查赔偿修复依据合规)`。 -/
@[legal_model] structure Art126Outcome where
  postAssessmentAndPublicationMet : FactStatus
  evidentiaryUseMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art126PostEmergencyAssessment : LegalModel (Art126Facts → Art126Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 126) "1"
      "突发生态环境事件应急处置工作结束后，有关人民政府应当立即组织评估事件造成的生态环境影响和损失，并及时公布评估结果。")
    "应急处置结束后，有关人民政府须立即组织评估生态影响与损失并及时公布结果；评估结果应当作为调查处理、损害赔偿与生态修复的重要依据。"
    "未公布评估结果即使已完成内部评估亦不满足第1款完整义务。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 126) "2" "评估结果应当作为突发生态环境事件调查处理、损害赔偿、生态修复等的重要依据。") "第126条第2款评估结果后续重要依据效力。"
    ])
    (fun f =>
      ⟨f.emergencyDisposalEnded.not.or
         (f.immediateImpactAndLossAssessed.and f.assessmentResultsTimelyPublished),
       f.emergencyDisposalEnded.not.or f.usedAsBasisForProbeCompAndRestoration⟩)
    (externalFacts := ["应急处置是否已结束", "是否立即评估并及时公布结果", "是否作为后续调查赔偿修复依据"])

theorem art126_post_assessment_full_spec (f : Art126Facts) :
    ((art126PostEmergencyAssessment.expected f).postAssessmentAndPublicationMet = .established ↔
      f.emergencyDisposalEnded = .negated ∨
      (f.immediateImpactAndLossAssessed = .established ∧
       f.assessmentResultsTimelyPublished = .established)) ∧
    ((art126PostEmergencyAssessment.expected f).postAssessmentAndPublicationMet = .negated ↔
      f.emergencyDisposalEnded = .established ∧
      (f.immediateImpactAndLossAssessed = .negated ∨
       f.assessmentResultsTimelyPublished = .negated)) ∧
    ((art126PostEmergencyAssessment.expected f).evidentiaryUseMet = .established ↔
      f.emergencyDisposalEnded = .negated ∨
      f.usedAsBasisForProbeCompAndRestoration = .established) ∧
    ((art126PostEmergencyAssessment.expected f).evidentiaryUseMet = .negated ↔
      f.emergencyDisposalEnded = .established ∧
      f.usedAsBasisForProbeCompAndRestoration = .negated) := by
  simp [art126PostEmergencyAssessment, LegalModel.literal, fs_or_eq_established_iff,
    fs_or_eq_negated_iff, fs_and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

end CnLaw.Semantics.Ecology.EcologyCodeBook1.CompensationAndEmergency
