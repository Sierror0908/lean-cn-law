import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Administrative.DrugAdministrationDisjoint.Common

/-!
# 《中华人民共和国药品管理法》第一章 总则（第 1 至 15 条）

- **正式法名**：《中华人民共和国药品管理法》（全国目录 `cn_04_007`）
- **版本与施行**：2019 年 8 月 26 日修订，2019 年 12 月 1 日施行（版本键 `2019-12-01`；
  原文逐字核对固定镜像 `lexifina/china-law@8cfb75cfc5/法律/药品管理法`）。
- **已建模条款**：第一章总则第 1 至 15 条，共 15 条。
- **阅读导航**：
  1. 第 1 至 5 条：立法四重目的、中华人民共和国境内适用范围与药品法定三要件定义、
     以人民健康为中心之三原则、现代药与传统药及野生药材/道地药材保护、新药创制合法权益保护；
  2. 第 6 至 10 条：药品上市许可持有人全过程三性责任制度、全过程依法合规与信息四性要求、
     国家/省/市县三级药品监督管理体制与部门分工、县级以上地方政府属地总责与突发事件应对、
     国民经济规划与政府预算经费保障；
  3. 第 11 至 15 条：药品专业技术机构五类法定技术职责、药品追溯制度与药物警戒制度、
     普法宣传及新闻媒体“全面、科学、客观、公正”报道红线、行业协会四项自律职责、突出贡献表彰奖励。
-/

namespace CnLaw.Semantics.Administrative.DrugAdministrationDisjoint.GeneralProvisions

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.LegalModel
open CnLaw.Semantics.Administrative.DrugAdministrationDisjoint

/-! ## 第 1 至 5 条：立法目的、适用范围、药品定义、管理原则与发展保护 -/

/-- 第 1 条：立法目的与政策合致性要件。 -/
@[legal_model] structure Art1Facts where
  strengthensDrugAdministration : FactStatus
  guaranteesDrugQuality : FactStatus
  safeguardsPublicMedicationSafetyAndRights : FactStatus
  protectsAndPromotesPublicHealth : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1LegislativePurpose : LegalModel (Art1Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 1) "1"
      "为了加强药品管理，保证药品质量，保障公众用药安全和合法权益，保护和促进公众健康，制定本法。")
    "本法确立加强药品管理、保证药品质量、保障公众用药安全和合法权益、保护和促进公众健康四重立法目的。"
    "立法目的条款用于体系解释与政策合致性检视，不单独创设具体行政处罚要件。"
    (fun f => FactStatus.all
      [f.strengthensDrugAdministration, f.guaranteesDrugQuality,
       f.safeguardsPublicMedicationSafetyAndRights, f.protectsAndPromotesPublicHealth])
    (externalFacts := ["是否加强药品管理", "是否保证药品质量", "是否保障公众用药安全和合法权益", "是否保护和促进公众健康"])

theorem art1_purpose_all_four_required (f : Art1Facts) :
    (art1LegislativePurpose.expected f = .established ↔
      f.strengthensDrugAdministration = .established ∧
      f.guaranteesDrugQuality = .established ∧
      f.safeguardsPublicMedicationSafetyAndRights = .established ∧
      f.protectsAndPromotesPublicHealth = .established) ∧
    (art1LegislativePurpose.expected f = .negated ↔
      f.strengthensDrugAdministration = .negated ∨
      f.guaranteesDrugQuality = .negated ∨
      f.safeguardsPublicMedicationSafetyAndRights = .negated ∨
      f.protectsAndPromotesPublicHealth = .negated) := by
  simp [art1LegislativePurpose, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff]

/-- 第 2 条：地域/行为适用范围与药品法定定义要件。 -/
@[legal_model] structure Art2Facts where
  withinPrcTerritory : FactStatus
  engagesInDrugResearch : FactStatus
  engagesInDrugProduction : FactStatus
  engagesInDrugDistribution : FactStatus
  engagesInDrugUse : FactStatus
  engagesInDrugSupervision : FactStatus
  intendedForHumanDiseasePreventTreatDiagnose : FactStatus
  purposefullyRegulatesHumanPhysiology : FactStatus
  specifiesIndicationsDosageAndUsage : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art2Outcome where
  coveredActivity : FactStatus
  lawApplies : FactStatus
  qualifiesAsStatutoryDrug : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2ScopeAndDrugDefinition : LegalModel (Art2Facts → Art2Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 2) "1"
      "在中华人民共和国境内从事药品研制、生产、经营、使用和监督管理活动，适用本法。")
    "在中华人民共和国境内从事药品研制、生产、经营、使用或监督管理活动任一环节的均适用本法；本法所称药品须同时具备用于预防/治疗/诊断人的疾病、有目的地调节人的生理机能以及规定有适应症/功能主治与用法用量三要件。"
    "第2款明列包括中药、化学药和生物制品等；兽药等非用于人体的物质不落入本法药品定义，境外企业对境内上市药品的义务衔接另见第38条与第136条。"
    (fun f =>
      let act := anyFactStatus
        [f.engagesInDrugResearch, f.engagesInDrugProduction, f.engagesInDrugDistribution,
         f.engagesInDrugUse, f.engagesInDrugSupervision]
      let applies := f.withinPrcTerritory.and act
      let isDrug := FactStatus.all
        [f.intendedForHumanDiseasePreventTreatDiagnose,
         f.purposefullyRegulatesHumanPhysiology,
         f.specifiesIndicationsDosageAndUsage]
      ⟨act, applies, isDrug⟩)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 2) "2"
        "本法所称药品，是指用于预防、治疗、诊断人的疾病，有目的地调节人的生理机能并规定有适应症或者功能主治、用法和用量的物质，包括中药、化学药和生物制品等。")
        "第2款确立药品法定三要件定义与开放例示类别。"
    ])
    (externalFacts := ["活动是否发生在中华人民共和国境内", "是否从事研制/生产/经营/使用/监管活动", "物质是否具备药品三要件"])

theorem art2_drug_definition_requires_all_three_elements (f : Art2Facts) :
    ((art2ScopeAndDrugDefinition.expected f).qualifiesAsStatutoryDrug = .established ↔
      f.intendedForHumanDiseasePreventTreatDiagnose = .established ∧
      f.purposefullyRegulatesHumanPhysiology = .established ∧
      f.specifiesIndicationsDosageAndUsage = .established) ∧
    ((art2ScopeAndDrugDefinition.expected f).qualifiesAsStatutoryDrug = .negated ↔
      f.intendedForHumanDiseasePreventTreatDiagnose = .negated ∨
      f.purposefullyRegulatesHumanPhysiology = .negated ∨
      f.specifiesIndicationsDosageAndUsage = .negated) := by
  simp [art2ScopeAndDrugDefinition, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff]

theorem art2_law_applies_iff (f : Art2Facts) :
    ((art2ScopeAndDrugDefinition.expected f).lawApplies = .established ↔
      f.withinPrcTerritory = .established ∧
      (f.engagesInDrugResearch = .established ∨ f.engagesInDrugProduction = .established ∨
       f.engagesInDrugDistribution = .established ∨ f.engagesInDrugUse = .established ∨
       f.engagesInDrugSupervision = .established)) ∧
    ((art2ScopeAndDrugDefinition.expected f).lawApplies = .negated ↔
      f.withinPrcTerritory = .negated ∨
      (f.engagesInDrugResearch = .negated ∧ f.engagesInDrugProduction = .negated ∧
       f.engagesInDrugDistribution = .negated ∧ f.engagesInDrugUse = .negated ∧
       f.engagesInDrugSupervision = .negated)) := by
  simp [art2ScopeAndDrugDefinition, LegalModel.literal, fs_and_eq_established_iff, fs_any_cons_established_iff, fs_any_nil, fs_any_cons_negated_iff, fs_and_eq_negated_iff]

/-- 第 3 条：药品管理基本原则与三性保障目标要件。 -/
@[legal_model] structure Art3Facts where
  peopleHealthCentered : FactStatus
  riskManagementPrinciple : FactStatus
  fullProcessControlPrinciple : FactStatus
  socialCoGovernancePrinciple : FactStatus
  scientificStrictSupervision : FactStatus
  ensuresSafetyEfficacyAccessibility : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3ManagementPrinciples : LegalModel (Art3Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 3) "1"
      "药品管理应当以人民健康为中心，坚持风险管理、全程管控、社会共治的原则，建立科学、严格的监督管理制度，全面提升药品质量，保障药品的安全、有效、可及。")
    "药品管理须坚持以人民健康为中心及风险管理、全程管控、社会共治原则，依托科学严格监管制度保障药品安全、有效、可及。"
    "原则性条款作为全法监管与风险评估框架基准。"
    (fun f => FactStatus.all
      [f.peopleHealthCentered, f.riskManagementPrinciple, f.fullProcessControlPrinciple,
       f.socialCoGovernancePrinciple, f.scientificStrictSupervision,
       f.ensuresSafetyEfficacyAccessibility])
    (externalFacts := ["是否以人民健康为中心", "是否贯彻风险管理/全程管控/社会共治三原则", "是否建立科学严格监管并保障安全有效可及"])

theorem art3_principles_established_iff (f : Art3Facts) :
    (art3ManagementPrinciples.expected f = .established ↔
      f.peopleHealthCentered = .established ∧ f.riskManagementPrinciple = .established ∧
      f.fullProcessControlPrinciple = .established ∧ f.socialCoGovernancePrinciple = .established ∧
      f.scientificStrictSupervision = .established ∧ f.ensuresSafetyEfficacyAccessibility = .established) ∧
    (art3ManagementPrinciples.expected f = .negated ↔
      f.peopleHealthCentered = .negated ∨ f.riskManagementPrinciple = .negated ∨
      f.fullProcessControlPrinciple = .negated ∨ f.socialCoGovernancePrinciple = .negated ∨
      f.scientificStrictSupervision = .negated ∨ f.ensuresSafetyEfficacyAccessibility = .negated) := by
  simp [art3ManagementPrinciples, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff]

/-- 第 4 条：现代药与传统药发展及野生药材资源/中药品种保护要件。 -/
@[legal_model] structure Art4Facts where
  developsModernAndTraditionalDrugs : FactStatus
  protectsWildMedicinalResources : FactStatus
  protectsTcmVarieties : FactStatus
  encouragesAuthenticRegionalHerbs : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art4ModernTraditionalAndHerbalProtection : LegalModel (Art4Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 4) "1"
      "国家发展现代药和传统药，充分发挥其在预防、医疗和保健中的作用。")
    "国家并重发展现代药和传统药，同时保护野生药材资源和中药品种、鼓励培育道地中药材。"
    "野生药材资源保护与中药品种保护具体名录及许可规则由国务院专项行政法规配套规定。"
    (fun f => FactStatus.all
      [f.developsModernAndTraditionalDrugs, f.protectsWildMedicinalResources,
       f.protectsTcmVarieties, f.encouragesAuthenticRegionalHerbs])
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 4) "2"
        "国家保护野生药材资源和中药品种，鼓励培育道地中药材。")
        "第2款明确野生药材资源与中药品种保护及道地中药材培育导向。"
    ])
    (externalFacts := ["是否发展现代药与传统药", "是否保护野生药材资源与中药品种", "是否鼓励培育道地中药材"])

theorem art4_herbal_protection_iff (f : Art4Facts) :
    (art4ModernTraditionalAndHerbalProtection.expected f = .established ↔
      f.developsModernAndTraditionalDrugs = .established ∧
      f.protectsWildMedicinalResources = .established ∧
      f.protectsTcmVarieties = .established ∧
      f.encouragesAuthenticRegionalHerbs = .established) ∧
    (art4ModernTraditionalAndHerbalProtection.expected f = .negated ↔
      f.developsModernAndTraditionalDrugs = .negated ∨
      f.protectsWildMedicinalResources = .negated ∨
      f.protectsTcmVarieties = .negated ∨
      f.encouragesAuthenticRegionalHerbs = .negated) := by
  simp [art4ModernTraditionalAndHerbalProtection, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff]

/-- 第 5 条：鼓励新药研制与合法权益保护要件。 -/
@[legal_model] structure Art5Facts where
  entityIsCitizenLegalPersonOrOtherOrg : FactStatus
  conductsNewDrugResearchAndDevelopment : FactStatus
  lawfulRightsRespectedAndProtected : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5NewDrugInnovationProtection : LegalModel (Art5Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 5) "1"
      "国家鼓励研究和创制新药，保护公民、法人和其他组织研究、开发新药的合法权益。")
    "公民、法人和其他组织依法开展新药研究开发活动的，其合法权益受国家保护。"
    "专利保护、数据保护及优先审评等具体制度由专利法及本法第二章等配套落实。"
    (fun f => FactStatus.all
      [f.entityIsCitizenLegalPersonOrOtherOrg, f.conductsNewDrugResearchAndDevelopment,
       f.lawfulRightsRespectedAndProtected])
    (externalFacts := ["主体是否为公民/法人/其他组织", "是否开展新药研发", "其合法权益是否获得尊重和保护"])

theorem art5_new_drug_rights_protected_iff (f : Art5Facts) :
    (art5NewDrugInnovationProtection.expected f = .established ↔
      f.entityIsCitizenLegalPersonOrOtherOrg = .established ∧
      f.conductsNewDrugResearchAndDevelopment = .established ∧
      f.lawfulRightsRespectedAndProtected = .established) ∧
    (art5NewDrugInnovationProtection.expected f = .negated ↔
      f.entityIsCitizenLegalPersonOrOtherOrg = .negated ∨
      f.conductsNewDrugResearchAndDevelopment = .negated ∨
      f.lawfulRightsRespectedAndProtected = .negated) := by
  simp [art5NewDrugInnovationProtection, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff]

/-! ## 第 6 至 10 条：持有人总责、全过程合规与政府监管体系 -/

/-- 第 6 条：药品上市许可持有人全过程安全性、有效性与质量可控性责任要件。 -/
@[legal_model] structure Art6Facts where
  isMarketingAuthorizationHolder : FactStatus
  assumesSafetyResponsibility : FactStatus
  assumesEfficacyResponsibility : FactStatus
  assumesQualityControllabilityResponsibility : FactStatus
  coversFullLifecycle : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6MahLifecycleAccountability : LegalModel (Art6Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 6) "1"
      "国家对药品管理实行药品上市许可持有人制度。药品上市许可持有人依法对药品研制、生产、经营、使用全过程中药品的安全性、有效性和质量可控性负责。")
    "药品上市许可持有人依法对药品研制、生产、经营、使用全过程中的安全性、有效性和质量可控性承担法定主体责任。"
    "持有人具体定义、委托生产销售、境外持有人境内连带责任等细则见第三章第30至40条。"
    (fun f => FactStatus.all
      [f.isMarketingAuthorizationHolder, f.assumesSafetyResponsibility,
       f.assumesEfficacyResponsibility, f.assumesQualityControllabilityResponsibility,
       f.coversFullLifecycle])
    (externalFacts := ["主体是否为药品上市许可持有人", "是否对安全性/有效性/质量可控性承担全过程责任"])

theorem art6_mah_lifecycle_iff (f : Art6Facts) :
    (art6MahLifecycleAccountability.expected f = .established ↔
      f.isMarketingAuthorizationHolder = .established ∧
      f.assumesSafetyResponsibility = .established ∧
      f.assumesEfficacyResponsibility = .established ∧
      f.assumesQualityControllabilityResponsibility = .established ∧
      f.coversFullLifecycle = .established) ∧
    (art6MahLifecycleAccountability.expected f = .negated ↔
      f.isMarketingAuthorizationHolder = .negated ∨
      f.assumesSafetyResponsibility = .negated ∨
      f.assumesEfficacyResponsibility = .negated ∨
      f.assumesQualityControllabilityResponsibility = .negated ∨
      f.coversFullLifecycle = .negated) := by
  simp [art6MahLifecycleAccountability, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff]

/-- 第 7 条：药品活动全过程依法依规与信息真实、准确、完整、可追溯要件。 -/
@[legal_model] structure Art7Facts where
  compliesWithLawsRegsRulesStandardsNorms : FactStatus
  informationAuthentic : FactStatus
  informationAccurate : FactStatus
  informationComplete : FactStatus
  informationTraceable : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art7FullProcessComplianceAndDataIntegrity : LegalModel (Art7Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 7) "1"
      "从事药品研制、生产、经营、使用活动，应当遵守法律、法规、规章、标准和规范，保证全过程信息真实、准确、完整和可追溯。")
    "从事药品研制、生产、经营、使用活动须遵守法律、法规、规章、标准和规范，并保证全过程信息真实、准确、完整和可追溯。"
    "违反生产检验记录真实性或编造记录的具体法律责任另见第44条与第124条（本专题不重复建模第124条）。"
    (fun f => FactStatus.all
      [f.compliesWithLawsRegsRulesStandardsNorms, f.informationAuthentic,
       f.informationAccurate, f.informationComplete, f.informationTraceable])
    (externalFacts := ["是否遵守法律法规规章标准规范", "全过程信息是否真实/准确/完整/可追溯"])

theorem art7_data_integrity_all_five_required (f : Art7Facts) :
    (art7FullProcessComplianceAndDataIntegrity.expected f = .established ↔
      f.compliesWithLawsRegsRulesStandardsNorms = .established ∧
      f.informationAuthentic = .established ∧ f.informationAccurate = .established ∧
      f.informationComplete = .established ∧ f.informationTraceable = .established) ∧
    (art7FullProcessComplianceAndDataIntegrity.expected f = .negated ↔
      f.compliesWithLawsRegsRulesStandardsNorms = .negated ∨
      f.informationAuthentic = .negated ∨ f.informationAccurate = .negated ∨
      f.informationComplete = .negated ∨ f.informationTraceable = .negated) := by
  simp [art7FullProcessComplianceAndDataIntegrity, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff]

/-- 第 8 条：三级药品监督管理部门职权层级枚举。 -/
@[legal_model, legal_non_action] inductive Art8JurisdictionLevel where
  | stateCouncilDrugAdmin
  | provincialDrugAdmin
  | municipalOrCountyDrugAdmin
  | otherRelevantDepartment
  deriving DecidableEq, Repr

@[legal_model] def art8JurisdictionLevels : LegalModel (List Art8JurisdictionLevel) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 8) "1"
      "国务院药品监督管理部门主管全国药品监督管理工作。国务院有关部门在各自职责范围内负责与药品有关的监督管理工作。国务院药品监督管理部门配合国务院有关部门，执行国家药品行业发展规划和产业政策。")
    "第8条第1、2款确立国务院、省级、设区的市级/县级药监部门及有关部门四类法定监管主体层级。"
    "各级部门在法定职责与行政区域范围内依法履职。"
    [.stateCouncilDrugAdmin, .provincialDrugAdmin, .municipalOrCountyDrugAdmin, .otherRelevantDepartment]
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 8) "2"
        "省、自治区、直辖市人民政府药品监督管理部门负责本行政区域内的药品监督管理工作。设区的市级、县级人民政府承担药品监督管理职责的部门（以下称药品监督管理部门）负责本行政区域内的药品监督管理工作。县级以上地方人民政府有关部门在各自职责范围内负责与药品有关的监督管理工作。")
        "第2款界定省级、市县级药品监督管理部门及地方有关部门。"
    ])

@[legal_model] def art8JurisdictionLevelTerms : LegalModel.EnumerationMapping art8JurisdictionLevels :=
  art8JurisdictionLevels.mapAtoms [
    ("国务院药品监督管理部门", .stateCouncilDrugAdmin),
    ("省、自治区、直辖市人民政府药品监督管理部门", .provincialDrugAdmin),
    ("设区的市级、县级人民政府承担药品监督管理职责的部门", .municipalOrCountyDrugAdmin),
    ("有关部门", .otherRelevantDepartment)
  ]

/-- 第 8 条：全国与地方药品监督管理职权配置要件。 -/
@[legal_model] structure Art8Facts where
  level : Art8JurisdictionLevel
  actsWithinStatutoryTerritoryAndMandate : FactStatus
  cooperatesOnIndustryPlanIfStateCouncil : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art8RegulatoryAuthorityAllocation : LegalModel (Art8Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 8) "1"
      "国务院药品监督管理部门主管全国药品监督管理工作。国务院有关部门在各自职责范围内负责与药品有关的监督管理工作。国务院药品监督管理部门配合国务院有关部门，执行国家药品行业发展规划和产业政策。")
    "国务院药监部门主管全国药品监管并配合执行国家药品行业发展规划与产业政策，省及设区的市、县级药监部门分别负责本行政区域内药品监管，有关部门在各自职责范围内负责。"
    "具体审批许可与吊销权限的层级分工另见各分章及第139条。"
    (fun f =>
      match f.level with
      | .stateCouncilDrugAdmin =>
        f.actsWithinStatutoryTerritoryAndMandate.and f.cooperatesOnIndustryPlanIfStateCouncil
      | .provincialDrugAdmin | .municipalOrCountyDrugAdmin | .otherRelevantDepartment =>
        f.actsWithinStatutoryTerritoryAndMandate)
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 8) "2"
        "省、自治区、直辖市人民政府药品监督管理部门负责本行政区域内的药品监督管理工作。设区的市级、县级人民政府承担药品监督管理职责的部门（以下称药品监督管理部门）负责本行政区域内的药品监督管理工作。县级以上地方人民政府有关部门在各自职责范围内负责与药品有关的监督管理工作。")
        "第2款界定省级、设区的市级与县级药品监督管理部门及地方有关部门的属地监管分工。"
    ])
    (externalFacts := ["执法主体层级", "是否在法定行政区域和职责范围内履职", "国务院药监部门是否配合执行规划与产业政策"])

theorem art8_state_council_requires_plan_cooperation (m c : FactStatus) :
    art8RegulatoryAuthorityAllocation.expected ⟨.stateCouncilDrugAdmin, m, c⟩ = m.and c := rfl

/-- 第 9 条：县级以上地方人民政府药品安全属地管理与机制建设要件。 -/
@[legal_model] structure Art9Facts where
  isCountyOrAboveLocalGov : FactStatus
  unifiedLeadershipAndCoordination : FactStatus
  handlesDrugSafetyEmergencies : FactStatus
  establishesSupervisionAndInfoSharingMechanisms : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art9LocalGovernmentResponsibility : LegalModel (Art9Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 9) "1"
      "县级以上地方人民政府对本行政区域内的药品监督管理工作负责，统一领导、组织、协调本行政区域内的药品监督管理工作以及药品安全突发事件应对工作，建立健全药品监督管理工作机制和信息共享机制。")
    "县级以上地方人民政府对本行政区域药品监管工作负责，履行统一领导组织协调、突发事件应对及工作与信息共享机制建设三项法定职责。"
    "地方人民政府未履职的约谈与处分后果见第109条与第148条。"
    (fun f => FactStatus.all
      [f.isCountyOrAboveLocalGov, f.unifiedLeadershipAndCoordination,
       f.handlesDrugSafetyEmergencies, f.establishesSupervisionAndInfoSharingMechanisms])
    (externalFacts := ["是否为县级以上地方政府", "是否履行统一领导协调/突发事件应对/机制建设职责"])

theorem art9_local_gov_duty_iff (f : Art9Facts) :
    (art9LocalGovernmentResponsibility.expected f = .established ↔
      f.isCountyOrAboveLocalGov = .established ∧ f.unifiedLeadershipAndCoordination = .established ∧
      f.handlesDrugSafetyEmergencies = .established ∧
      f.establishesSupervisionAndInfoSharingMechanisms = .established) ∧
    (art9LocalGovernmentResponsibility.expected f = .negated ↔
      f.isCountyOrAboveLocalGov = .negated ∨ f.unifiedLeadershipAndCoordination = .negated ∨
      f.handlesDrugSafetyEmergencies = .negated ∨
      f.establishesSupervisionAndInfoSharingMechanisms = .negated) := by
  simp [art9LocalGovernmentResponsibility, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff]

/-- 第 10 条：县级以上人民政府规划纳入与预算经费保障要件。 -/
@[legal_model] structure Art10Facts where
  isCountyOrAboveGov : FactStatus
  includedInEconomicSocialDevPlan : FactStatus
  fundingIncludedInSameLevelBudget : FactStatus
  strengthensSupervisionCapacity : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art10PlanningAndBudgetGuarantee : LegalModel (Art10Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 10) "1"
      "县级以上人民政府应当将药品安全工作纳入本级国民经济和社会发展规划，将药品安全工作经费列入本级政府预算，加强药品监督管理能力建设，为药品安全工作提供保障。")
    "县级以上人民政府须将药品安全工作纳入本级规划、将经费列入本级预算并加强监管能力建设。"
    "经费具体预算科目及审批程序适用预算法规定。"
    (fun f => FactStatus.all
      [f.isCountyOrAboveGov, f.includedInEconomicSocialDevPlan,
       f.fundingIncludedInSameLevelBudget, f.strengthensSupervisionCapacity])
    (externalFacts := ["是否为县级以上政府", "是否纳入本级规划", "经费是否列入本级预算", "是否加强能力建设"])

theorem art10_planning_and_budget_iff (f : Art10Facts) :
    (art10PlanningAndBudgetGuarantee.expected f = .established ↔
      f.isCountyOrAboveGov = .established ∧ f.includedInEconomicSocialDevPlan = .established ∧
      f.fundingIncludedInSameLevelBudget = .established ∧
      f.strengthensSupervisionCapacity = .established) ∧
    (art10PlanningAndBudgetGuarantee.expected f = .negated ↔
      f.isCountyOrAboveGov = .negated ∨ f.includedInEconomicSocialDevPlan = .negated ∨
      f.fundingIncludedInSameLevelBudget = .negated ∨
      f.strengthensSupervisionCapacity = .negated) := by
  simp [art10PlanningAndBudgetGuarantee, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff]

/-! ## 第 11 至 15 条：技术机构、追溯与警戒、宣传舆论、行业自律与表彰 -/

/-- 第 11 条：药品专业技术机构法定技术工作事项。 -/
@[legal_model, legal_non_action] inductive Art11TechnicalFunction where
  | technicalReview
  | inspectionTesting
  | onSiteVerification
  | monitoring
  | evaluation
  deriving DecidableEq, Repr

/-- 第 11 条：药品专业技术机构授权与履职要件（`task = none` 表示超出五类法定技术职责）。 -/
@[legal_model] structure Art11Facts where
  establishedOrDesignatedByDrugAdmin : FactStatus
  task : Option Art11TechnicalFunction
  conductedForLawfulSupervision : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11TechnicalInstitutionFunctions : LegalModel (List Art11TechnicalFunction) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 11) "1"
      "药品监督管理部门设置或者指定的药品专业技术机构，承担依法实施药品监督管理所需的审评、检验、核查、监测与评价等工作。")
    "药品监督管理部门设置或指定的专业技术机构承担审评、检验、核查、监测与评价五类法定技术工作。"
    "专业技术机构及其人员禁止参与药品生产经营及推荐监制监销的红线见第111条与第145条。"
    [.technicalReview, .inspectionTesting, .onSiteVerification, .monitoring, .evaluation]

@[legal_model] def art11TechnicalFunctionTerms :
    LegalModel.EnumerationMapping art11TechnicalInstitutionFunctions :=
  art11TechnicalInstitutionFunctions.mapAtoms [
    ("审评", .technicalReview),
    ("检验", .inspectionTesting),
    ("核查", .onSiteVerification),
    ("监测", .monitoring),
    ("评价", .evaluation)
  ]

@[legal_model] def art11TechnicalInstitutionCompetence : LegalModel (Art11Facts → FactStatus) :=
  art11TechnicalInstitutionFunctions.withExpected
    (fun f =>
      let taskInMandate :=
        match f.task with
        | some _ => FactStatus.established
        | none => FactStatus.negated
      FactStatus.all [f.establishedOrDesignatedByDrugAdmin, taskInMandate, f.conductedForLawfulSupervision])
    "仅由药品监督管理部门依法设置或指定的专业技术机构，方可在法定监管范围内承担审评、检验、核查、监测与评价五类技术工作。"
    "具体检验机构出具虚假报告的法律责任见第138条。"

theorem art11_technical_institution_iff (f : Art11Facts) :
    (art11TechnicalInstitutionCompetence.expected f = .established ↔
      f.establishedOrDesignatedByDrugAdmin = .established ∧
      f.task.isSome = true ∧
      f.conductedForLawfulSupervision = .established) ∧
    (art11TechnicalInstitutionCompetence.expected f = .negated ↔
      f.establishedOrDesignatedByDrugAdmin = .negated ∨
      f.task.isNone = true ∨
      f.conductedForLawfulSupervision = .negated) := by
  cases ht : f.task <;>
    simp [art11TechnicalInstitutionCompetence, art11TechnicalInstitutionFunctions,
      LegalModel.withExpected, LegalModel.literal, ht,
      fs_all_cons_established_iff, fs_all_cons_negated_iff,
      fs_all_nil_established, fs_all_nil_negated]

/-- 第 12 条：国家药品追溯制度与药物警戒制度要件。 -/
@[legal_model] structure Art12Facts where
  stateCouncilSetsUnifiedTraceabilityStandards : FactStatus
  promotesTraceabilityDataInteroperability : FactStatus
  monitorsIdentifiesAssessesControlsAdverseReactions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art12Outcome where
  traceabilitySystemCompliant : FactStatus
  pharmacovigilanceSystemCompliant : FactStatus
  bothSystemsCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art12TraceabilityAndPharmacovigilance : LegalModel (Art12Facts → Art12Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 12) "1"
      "国家建立健全药品追溯制度。国务院药品监督管理部门应当制定统一的药品追溯标准和规范，推进药品追溯信息互通互享，实现药品可追溯。")
    "国家并行建立药品追溯制度（国务院药监部门制定统一标准并推进互通互享）与药物警戒制度（监测、识别、评估、控制药品不良反应及其他与用药有关的有害反应）。"
    "企业与医疗机构执行追溯及不良反应报告的具体义务见第36条、第80至81条，罚则见第127条与第134条。"
    (fun f =>
      let trace := f.stateCouncilSetsUnifiedTraceabilityStandards.and
        f.promotesTraceabilityDataInteroperability
      let pv := f.monitorsIdentifiesAssessesControlsAdverseReactions
      ⟨trace, pv, trace.and pv⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 12) "2"
        "国家建立药物警戒制度，对药品不良反应及其他与用药有关的有害反应进行监测、识别、评估和控制。")
        "第2款确立覆盖不良反应及其他用药有关有害反应的药物警戒制度。"
    ])
    (externalFacts := ["国务院药监部门是否制定统一追溯标准", "是否推进追溯信息互通互享", "是否对不良反应及其他有害反应开展监测识别评估控制"])

theorem art12_both_systems_iff (f : Art12Facts) :
    ((art12TraceabilityAndPharmacovigilance.expected f).bothSystemsCompliant = .established ↔
      f.stateCouncilSetsUnifiedTraceabilityStandards = .established ∧
      f.promotesTraceabilityDataInteroperability = .established ∧
      f.monitorsIdentifiesAssessesControlsAdverseReactions = .established) ∧
    ((art12TraceabilityAndPharmacovigilance.expected f).bothSystemsCompliant = .negated ↔
      f.stateCouncilSetsUnifiedTraceabilityStandards = .negated ∨
      f.promotesTraceabilityDataInteroperability = .negated ∨
      f.monitorsIdentifiesAssessesControlsAdverseReactions = .negated) := by
  simp [art12TraceabilityAndPharmacovigilance, LegalModel.literal, fs_and_eq_established_iff, and_assoc, fs_and_eq_negated_iff, or_assoc]

/-- 第 13 条：药品安全宣传教育及新闻媒体报道四要件。 -/
@[legal_model] structure Art13Facts where
  govAndAssocConductSafetyEducation : FactStatus
  mediaConductsPublicInterestEducationAndOversight : FactStatus
  mediaReportComprehensive : FactStatus
  mediaReportScientific : FactStatus
  mediaReportObjective : FactStatus
  mediaReportFair : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art13Outcome where
  mediaReportingCompliant : FactStatus
  overallCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art13PublicEducationAndMediaStandards : LegalModel (Art13Facts → Art13Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 13) "1"
      "各级人民政府及其有关部门、药品行业协会等应当加强药品安全宣传教育，开展药品安全法律法规等知识的普及工作。")
    "各级政府、有关部门及行业协会须开展普法宣教；新闻媒体开展公益宣传与舆论监督时，有关药品的宣传报道必须同时满足全面、科学、客观、公正四项法定标准。"
    "编造、散布虚假药品安全信息的禁止及治安处罚另见第107条与第143条。"
    (fun f =>
      let mediaOk := FactStatus.all
        [f.mediaConductsPublicInterestEducationAndOversight,
         f.mediaReportComprehensive, f.mediaReportScientific,
         f.mediaReportObjective, f.mediaReportFair]
      ⟨mediaOk, f.govAndAssocConductSafetyEducation.and mediaOk⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 13) "2"
        "新闻媒体应当开展药品安全法律法规等知识的公益宣传，并对药品违法行为进行舆论监督。有关药品的宣传报道应当全面、科学、客观、公正。")
        "第2款明确新闻媒体公益宣传、舆论监督与报道全面科学客观公正四要件。"
    ])
    (externalFacts := ["政府与行业协会是否开展宣教", "媒体是否履行公益宣传与舆论监督", "报道是否全面/科学/客观/公正"])

theorem art13_media_reporting_requires_four_standards (f : Art13Facts) :
    ((art13PublicEducationAndMediaStandards.expected f).mediaReportingCompliant = .established ↔
      f.mediaConductsPublicInterestEducationAndOversight = .established ∧
      f.mediaReportComprehensive = .established ∧ f.mediaReportScientific = .established ∧
      f.mediaReportObjective = .established ∧ f.mediaReportFair = .established) ∧
    ((art13PublicEducationAndMediaStandards.expected f).mediaReportingCompliant = .negated ↔
      f.mediaConductsPublicInterestEducationAndOversight = .negated ∨
      f.mediaReportComprehensive = .negated ∨ f.mediaReportScientific = .negated ∨
      f.mediaReportObjective = .negated ∨ f.mediaReportFair = .negated) := by
  simp [art13PublicEducationAndMediaStandards, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff]

/-- 第 14 条：药品行业协会四项自律职责要件。 -/
@[legal_model] structure Art14Facts where
  strengthensSelfRegulation : FactStatus
  establishesIndustryNorms : FactStatus
  promotesIntegritySystem : FactStatus
  guidesMembersLawfulOperations : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art14IndustryAssociationSelfRegulation : LegalModel (Art14Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 14) "1"
      "药品行业协会应当加强行业自律，建立健全行业规范，推动行业诚信体系建设，引导和督促会员依法开展药品生产经营等活动。")
    "药品行业协会须全面履行加强自律、健全规范、推动诚信体系建设、引导督促会员依法经营四项法定职责。"
    "行业协会不得作为药品广告推荐证明主体，详见第90条第2款。"
    (fun f => FactStatus.all
      [f.strengthensSelfRegulation, f.establishesIndustryNorms,
       f.promotesIntegritySystem, f.guidesMembersLawfulOperations])
    (externalFacts := ["是否加强行业自律", "是否健全行业规范", "是否推动诚信体系", "是否引导督促会员依法开展活动"])

theorem art14_association_duties_iff (f : Art14Facts) :
    (art14IndustryAssociationSelfRegulation.expected f = .established ↔
      f.strengthensSelfRegulation = .established ∧ f.establishesIndustryNorms = .established ∧
      f.promotesIntegritySystem = .established ∧ f.guidesMembersLawfulOperations = .established) ∧
    (art14IndustryAssociationSelfRegulation.expected f = .negated ↔
      f.strengthensSelfRegulation = .negated ∨ f.establishesIndustryNorms = .negated ∨
      f.promotesIntegritySystem = .negated ∨ f.guidesMembersLawfulOperations = .negated) := by
  simp [art14IndustryAssociationSelfRegulation, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff]

/-- 第 15 条：药品工作突出贡献表彰与奖励要件。 -/
@[legal_model] structure Art15Facts where
  grantingAuthorityIsCountyOrAboveGovOrDept : FactStatus
  outstandingContributionInCoveredDrugWork : FactStatus
  followsNationalAwardRegulations : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art15CommendationAndReward : LegalModel (Art15Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 15) "1"
      "县级以上人民政府及其有关部门对在药品研制、生产、经营、使用和监督管理工作中做出突出贡献的单位和个人，按照国家有关规定给予表彰、奖励。")
    "县级以上人民政府及其有关部门对在药品研制、生产、经营、使用和监督管理中做出突出贡献的单位和个人，按照国家有关规定给予表彰、奖励。"
    "查证属实的违法举报奖励另见第106条第1款。"
    (fun f => FactStatus.all
      [f.grantingAuthorityIsCountyOrAboveGovOrDept,
       f.outstandingContributionInCoveredDrugWork,
       f.followsNationalAwardRegulations])
    (externalFacts := ["授奖主体是否为县级以上政府及有关部门", "单位或个人是否在五大领域做出突出贡献", "是否符合国家表彰奖励规定"])

theorem art15_commendation_iff (f : Art15Facts) :
    (art15CommendationAndReward.expected f = .established ↔
      f.grantingAuthorityIsCountyOrAboveGovOrDept = .established ∧
      f.outstandingContributionInCoveredDrugWork = .established ∧
      f.followsNationalAwardRegulations = .established) ∧
    (art15CommendationAndReward.expected f = .negated ↔
      f.grantingAuthorityIsCountyOrAboveGovOrDept = .negated ∨
      f.outstandingContributionInCoveredDrugWork = .negated ∨
      f.followsNationalAwardRegulations = .negated) := by
  simp [art15CommendationAndReward, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff]

/-! ## 全输出字段三态普遍刻画定理（第 1 至 15 条） -/

theorem art1_to_art15_full_tristate_spec
    (f1 : Art1Facts) (f2 : Art2Facts) (f3 : Art3Facts) (f4 : Art4Facts) (f5 : Art5Facts)
    (f6 : Art6Facts) (f7 : Art7Facts) (f8 : Art8Facts) (f9 : Art9Facts) (f10 : Art10Facts)
    (f11 : Art11Facts) (f12 : Art12Facts) (f13 : Art13Facts) (f14 : Art14Facts) (f15 : Art15Facts) :
    (art1LegislativePurpose.expected f1 = .negated ↔
      f1.strengthensDrugAdministration = .negated ∨ f1.guaranteesDrugQuality = .negated ∨
      f1.safeguardsPublicMedicationSafetyAndRights = .negated ∨
      f1.protectsAndPromotesPublicHealth = .negated) ∧
    ((art2ScopeAndDrugDefinition.expected f2).coveredActivity = .established ↔
      f2.engagesInDrugResearch = .established ∨ f2.engagesInDrugProduction = .established ∨
      f2.engagesInDrugDistribution = .established ∨ f2.engagesInDrugUse = .established ∨
      f2.engagesInDrugSupervision = .established) ∧
    ((art2ScopeAndDrugDefinition.expected f2).coveredActivity = .negated ↔
      f2.engagesInDrugResearch = .negated ∧ f2.engagesInDrugProduction = .negated ∧
      f2.engagesInDrugDistribution = .negated ∧ f2.engagesInDrugUse = .negated ∧
      f2.engagesInDrugSupervision = .negated) ∧
    ((art2ScopeAndDrugDefinition.expected f2).lawApplies = .negated ↔
      f2.withinPrcTerritory = .negated ∨
      (f2.engagesInDrugResearch = .negated ∧ f2.engagesInDrugProduction = .negated ∧
       f2.engagesInDrugDistribution = .negated ∧ f2.engagesInDrugUse = .negated ∧
       f2.engagesInDrugSupervision = .negated)) ∧
    ((art2ScopeAndDrugDefinition.expected f2).qualifiesAsStatutoryDrug = .negated ↔
      f2.intendedForHumanDiseasePreventTreatDiagnose = .negated ∨
      f2.purposefullyRegulatesHumanPhysiology = .negated ∨
      f2.specifiesIndicationsDosageAndUsage = .negated) ∧
    (art3ManagementPrinciples.expected f3 = .negated ↔
      f3.peopleHealthCentered = .negated ∨ f3.riskManagementPrinciple = .negated ∨
      f3.fullProcessControlPrinciple = .negated ∨ f3.socialCoGovernancePrinciple = .negated ∨
      f3.scientificStrictSupervision = .negated ∨ f3.ensuresSafetyEfficacyAccessibility = .negated) ∧
    (art4ModernTraditionalAndHerbalProtection.expected f4 = .negated ↔
      f4.developsModernAndTraditionalDrugs = .negated ∨ f4.protectsWildMedicinalResources = .negated ∨
      f4.protectsTcmVarieties = .negated ∨ f4.encouragesAuthenticRegionalHerbs = .negated) ∧
    (art5NewDrugInnovationProtection.expected f5 = .negated ↔
      f5.entityIsCitizenLegalPersonOrOtherOrg = .negated ∨
      f5.conductsNewDrugResearchAndDevelopment = .negated ∨
      f5.lawfulRightsRespectedAndProtected = .negated) ∧
    (art6MahLifecycleAccountability.expected f6 = .negated ↔
      f6.isMarketingAuthorizationHolder = .negated ∨ f6.assumesSafetyResponsibility = .negated ∨
      f6.assumesEfficacyResponsibility = .negated ∨
      f6.assumesQualityControllabilityResponsibility = .negated ∨ f6.coversFullLifecycle = .negated) ∧
    (art7FullProcessComplianceAndDataIntegrity.expected f7 = .negated ↔
      f7.compliesWithLawsRegsRulesStandardsNorms = .negated ∨ f7.informationAuthentic = .negated ∨
      f7.informationAccurate = .negated ∨ f7.informationComplete = .negated ∨
      f7.informationTraceable = .negated) ∧
    (art8RegulatoryAuthorityAllocation.expected f8 = .established ↔
      f8.actsWithinStatutoryTerritoryAndMandate = .established ∧
      (f8.level = .stateCouncilDrugAdmin → f8.cooperatesOnIndustryPlanIfStateCouncil = .established)) ∧
    (art8RegulatoryAuthorityAllocation.expected f8 = .negated ↔
      f8.actsWithinStatutoryTerritoryAndMandate = .negated ∨
      (f8.level = .stateCouncilDrugAdmin ∧ f8.cooperatesOnIndustryPlanIfStateCouncil = .negated)) ∧
    (art9LocalGovernmentResponsibility.expected f9 = .negated ↔
      f9.isCountyOrAboveLocalGov = .negated ∨ f9.unifiedLeadershipAndCoordination = .negated ∨
      f9.handlesDrugSafetyEmergencies = .negated ∨
      f9.establishesSupervisionAndInfoSharingMechanisms = .negated) ∧
    (art10PlanningAndBudgetGuarantee.expected f10 = .negated ↔
      f10.isCountyOrAboveGov = .negated ∨ f10.includedInEconomicSocialDevPlan = .negated ∨
      f10.fundingIncludedInSameLevelBudget = .negated ∨ f10.strengthensSupervisionCapacity = .negated) ∧
    (art11TechnicalInstitutionCompetence.expected f11 = .negated ↔
      f11.establishedOrDesignatedByDrugAdmin = .negated ∨
      f11.task = none ∨
      f11.conductedForLawfulSupervision = .negated) ∧
    ((art12TraceabilityAndPharmacovigilance.expected f12).traceabilitySystemCompliant = .established ↔
      f12.stateCouncilSetsUnifiedTraceabilityStandards = .established ∧
      f12.promotesTraceabilityDataInteroperability = .established) ∧
    ((art12TraceabilityAndPharmacovigilance.expected f12).traceabilitySystemCompliant = .negated ↔
      f12.stateCouncilSetsUnifiedTraceabilityStandards = .negated ∨
      f12.promotesTraceabilityDataInteroperability = .negated) ∧
    ((art12TraceabilityAndPharmacovigilance.expected f12).pharmacovigilanceSystemCompliant =
      f12.monitorsIdentifiesAssessesControlsAdverseReactions) ∧
    ((art12TraceabilityAndPharmacovigilance.expected f12).bothSystemsCompliant = .negated ↔
      f12.stateCouncilSetsUnifiedTraceabilityStandards = .negated ∨
      f12.promotesTraceabilityDataInteroperability = .negated ∨
      f12.monitorsIdentifiesAssessesControlsAdverseReactions = .negated) ∧
    ((art13PublicEducationAndMediaStandards.expected f13).mediaReportingCompliant = .negated ↔
      f13.mediaConductsPublicInterestEducationAndOversight = .negated ∨
      f13.mediaReportComprehensive = .negated ∨ f13.mediaReportScientific = .negated ∨
      f13.mediaReportObjective = .negated ∨ f13.mediaReportFair = .negated) ∧
    ((art13PublicEducationAndMediaStandards.expected f13).overallCompliant = .established ↔
      f13.govAndAssocConductSafetyEducation = .established ∧
      f13.mediaConductsPublicInterestEducationAndOversight = .established ∧
      f13.mediaReportComprehensive = .established ∧ f13.mediaReportScientific = .established ∧
      f13.mediaReportObjective = .established ∧ f13.mediaReportFair = .established) ∧
    ((art13PublicEducationAndMediaStandards.expected f13).overallCompliant = .negated ↔
      f13.govAndAssocConductSafetyEducation = .negated ∨
      f13.mediaConductsPublicInterestEducationAndOversight = .negated ∨
      f13.mediaReportComprehensive = .negated ∨ f13.mediaReportScientific = .negated ∨
      f13.mediaReportObjective = .negated ∨ f13.mediaReportFair = .negated) ∧
    (art14IndustryAssociationSelfRegulation.expected f14 = .negated ↔
      f14.strengthensSelfRegulation = .negated ∨ f14.establishesIndustryNorms = .negated ∨
      f14.promotesIntegritySystem = .negated ∨ f14.guidesMembersLawfulOperations = .negated) ∧
    (art15CommendationAndReward.expected f15 = .negated ↔
      f15.grantingAuthorityIsCountyOrAboveGovOrDept = .negated ∨
      f15.outstandingContributionInCoveredDrugWork = .negated ∨
      f15.followsNationalAwardRegulations = .negated) := by
  have h8 :
      (art8RegulatoryAuthorityAllocation.expected f8 = .established ↔
        f8.actsWithinStatutoryTerritoryAndMandate = .established ∧
        (f8.level = .stateCouncilDrugAdmin → f8.cooperatesOnIndustryPlanIfStateCouncil = .established)) ∧
      (art8RegulatoryAuthorityAllocation.expected f8 = .negated ↔
        f8.actsWithinStatutoryTerritoryAndMandate = .negated ∨
        (f8.level = .stateCouncilDrugAdmin ∧ f8.cooperatesOnIndustryPlanIfStateCouncil = .negated)) := by
    cases hl : f8.level <;>
      simp [art8RegulatoryAuthorityAllocation, LegalModel.literal, hl,
        fs_and_eq_established_iff, fs_and_eq_negated_iff]
  have h11 :
      art11TechnicalInstitutionCompetence.expected f11 = .negated ↔
        f11.establishedOrDesignatedByDrugAdmin = .negated ∨
        f11.task = none ∨
        f11.conductedForLawfulSupervision = .negated := by
    cases ht : f11.task <;>
      simp [art11TechnicalInstitutionCompetence, art11TechnicalInstitutionFunctions,
        LegalModel.withExpected, LegalModel.literal, ht,
        fs_all_cons_negated_iff, fs_all_nil_negated]
  simp [art1LegislativePurpose, art2ScopeAndDrugDefinition, art3ManagementPrinciples,
    art4ModernTraditionalAndHerbalProtection, art5NewDrugInnovationProtection,
    art6MahLifecycleAccountability, art7FullProcessComplianceAndDataIntegrity,
    art9LocalGovernmentResponsibility, art10PlanningAndBudgetGuarantee,
    art12TraceabilityAndPharmacovigilance, art13PublicEducationAndMediaStandards,
    art14IndustryAssociationSelfRegulation, art15CommendationAndReward,
    LegalModel.literal,
    fs_all_cons_established_iff, fs_all_cons_negated_iff, fs_all_nil_established, fs_all_nil_negated,
    fs_any_cons_established_iff, fs_any_cons_negated_iff, fs_any_nil_established, fs_any_nil_negated,
    fs_and_eq_established_iff, fs_and_eq_negated_iff,
    or_assoc, h8, h11]

end CnLaw.Semantics.Administrative.DrugAdministrationDisjoint.GeneralProvisions
