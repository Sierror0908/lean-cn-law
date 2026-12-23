import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Ecology.EcologyCodeBook1.Common
import CnLaw.Semantics.Ecology.EcologyCodeBook1.GeneralAndGovernance

/-!
# 《中华人民共和国生态环境法典》第一编总则：监督管理制度（下）（第40至55条）

- **正式法名**：《中华人民共和国生态环境法典》（全国目录 `cn_07_001`）
- **版本与施行**：2026年3月12日通过，2026年8月15日施行；逐字核对固定镜像
  `lexifina/china-law@8cfb75cfc5/法律/生态环境法典`（第40至55条）。
- **已建模条款**：第二章第二节后半部（第40至55条，共16条），涵盖自然资源开发保护方案、
  水资源刚性约束“四水四定”、生物多样性与外来物种/生物技术风险防范、三级自然保护地体系、
  国家生态屏障区与重要江河湖泊保护、重点海域划定与沿海设区的市实施方案、农业农村生态保护、
  城乡建设生态保护、生态环境与健康监测风险评估、**第49条严重污染破坏技术设备淘汰期限与“被淘汰”禁止转让时点双候选读法分歧证明**、
  联合/跨区/交叉执法、现场检查与保密义务、查封扣押法定要件、设区的市生态环境派出机构五项独立执法权、
  信用监管与信用修复双轨、以及第55条域外必要措施（附与第3条第2款跨条衔接证明）。
-/

namespace CnLaw.Semantics.Ecology.EcologyCodeBook1.SupervisionSystemsB

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.LegalModel CnLaw.Interpretation
open CnLaw.Semantics.Ecology.EcologyCodeBook1
open CnLaw.Semantics.Ecology.EcologyCodeBook1.GeneralAndGovernance

/-- 第40条：自然资源开发利用五重合规要件。 -/
@[legal_model] structure Art40Facts where
  developsOrUsesNaturalResources : FactStatus
  rationalIntensiveEfficient : FactStatus
  preventsPollutionAndDamage : FactStatus
  reducesGhgEmissions : FactStatus
  formulatesAndImplementsEcoPlan : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art40ResourceDevelopmentDuty : LegalModel (Art40Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 40) "1"
      "开发利用自然资源，应当合理开发，节约集约，高效利用，防止污染环境、破坏生态，减少温室气体排放，依法制定有关生态环境保护的方案并予以实施。")
    "开发利用自然资源须同时满足合理节约集约高效利用、防止污染破坏、减少温室气体排放以及依法制定并实施生态环境保护方案四项合规条件。"
    "具体矿产、森林、水资源开发许可由专门法律及本法生态保护编细化。"
    (fun f => fsAnd5 f.developsOrUsesNaturalResources f.rationalIntensiveEfficient
      f.preventsPollutionAndDamage f.reducesGhgEmissions f.formulatesAndImplementsEcoPlan)
    (externalFacts := ["是否从事自然资源开发利用及各项保护与方案实施事实"])

theorem art40_resource_development_full_spec (f : Art40Facts) :
    (art40ResourceDevelopmentDuty.expected f = .established ↔
      f.developsOrUsesNaturalResources = .established ∧
      f.rationalIntensiveEfficient = .established ∧
      f.preventsPollutionAndDamage = .established ∧
      f.reducesGhgEmissions = .established ∧
      f.formulatesAndImplementsEcoPlan = .established) ∧
    (art40ResourceDevelopmentDuty.expected f = .negated ↔
      f.developsOrUsesNaturalResources = .negated ∨
      f.rationalIntensiveEfficient = .negated ∨
      f.preventsPollutionAndDamage = .negated ∨
      f.reducesGhgEmissions = .negated ∨
      f.formulatesAndImplementsEcoPlan = .negated) := by
  simp [art40ResourceDevelopmentDuty, LegalModel.literal, fsAnd5_est, fsAnd5_neg]

/-- 第41条第2款明列的水资源刚性约束“四水四定”维度。 -/
@[legal_model, legal_non_action] inductive WaterConstraintDimension where
  | cityByWater
  | landByWater
  | populationByWater
  | industryByWater
  deriving DecidableEq, Repr

@[legal_model] def art41WaterDimensions : LegalModel (List WaterConstraintDimension) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 41) "2"
      "国家实行水资源刚性约束制度，坚持以水定城、以水定地、以水定人、以水定产，促进人口和城市科学合理布局，构建与水资源承载能力相适应的现代产业体系，保障国家水安全。")
    "第41条第2款确立以水定城、以水定地、以水定人、以水定产四项水资源刚性约束维度。"
    "各项定额与承载能力标准由水行政主管部门依据流域规划确定。"
    [.cityByWater, .landByWater, .populationByWater, .industryByWater]

@[legal_model] def art41WaterDimensionTerms : LegalModel.EnumerationMapping art41WaterDimensions :=
  art41WaterDimensions.mapAtoms [
    ("以水定城", .cityByWater),
    ("以水定地", .landByWater),
    ("以水定人", .populationByWater),
    ("以水定产", .industryByWater)
  ]

/-- 第41条：三水统筹与四水四定刚性约束要件。 -/
@[legal_model] structure Art41Facts where
  coordinatesWaterResourceEnvEco : FactStatus
  cityByWaterMet : FactStatus
  landByWaterMet : FactStatus
  populationByWaterMet : FactStatus
  industryByWaterMet : FactStatus
  deriving DecidableEq, Repr

/-- 第41条双输出：`(三水统筹合规, 四水四定刚性约束合规)`。 -/
@[legal_model] structure Art41Outcome where
  threeWatersCoordinated : FactStatus
  rigidConstraintMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art41WaterRigidConstraint : LegalModel (Art41Facts → Art41Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 41) "1" "国家统筹水资源、水环境、水生态治理，加强水生态环境保护。")
    "第41条并行确立水资源/水环境/水生态三水统筹治理与以水定城、地、人、产四项刚性约束。"
    "缺任一“以水定……”维度即不满足刚性约束完备性。"
    (supporting := [.related art41WaterDimensions.reading.source "第41条第2款四水四定刚性约束。"])
    (fun f =>
      ⟨f.coordinatesWaterResourceEnvEco,
       fsAnd4 f.cityByWaterMet f.landByWaterMet f.populationByWaterMet f.industryByWaterMet⟩)
    (externalFacts := ["三水统筹落实情况及城市/土地/人口/产业与水资源承载力适配事实"])

theorem art41_water_constraint_full_spec (f : Art41Facts) :
    ((art41WaterRigidConstraint.expected f).threeWatersCoordinated = .established ↔
      f.coordinatesWaterResourceEnvEco = .established) ∧
    ((art41WaterRigidConstraint.expected f).threeWatersCoordinated = .negated ↔
      f.coordinatesWaterResourceEnvEco = .negated) ∧
    ((art41WaterRigidConstraint.expected f).rigidConstraintMet = .established ↔
      f.cityByWaterMet = .established ∧ f.landByWaterMet = .established ∧
      f.populationByWaterMet = .established ∧ f.industryByWaterMet = .established) ∧
    ((art41WaterRigidConstraint.expected f).rigidConstraintMet = .negated ↔
      f.cityByWaterMet = .negated ∨ f.landByWaterMet = .negated ∨
      f.populationByWaterMet = .negated ∨ f.industryByWaterMet = .negated) := by
  simp [art41WaterRigidConstraint, LegalModel.literal, fsAnd4_est, fsAnd4_neg]

/-- 第42条：生物多样性保护制度与外来物种/生物技术风险防范要件。 -/
@[legal_model] structure Art42Facts where
  biodiversitySystemInPlace : FactStatus
  introducesAlienSpecies : FactStatus
  developsOrUsesBiotech : FactStatus
  effectivePreventionMeasuresTaken : FactStatus
  deriving DecidableEq, Repr

/-- 第42条双输出：`(国家生物多样性保护体系合规, 外来物种引进或生物技术研发利用满足防范义务)`。 -/
@[legal_model] structure Art42Outcome where
  nationalSystemMet : FactStatus
  alienOrBiotechSafeguardMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art42BiodiversityProtection : LegalModel (Art42Facts → Art42Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 42) "2" "引进外来物种以及研究、开发和利用生物技术，应当采取有效措施，防止对生物多样性的破坏。")
    "凡引进外来物种或者研究、开发、利用生物技术的，均须采取有效措施防止破坏生物多样性。"
    "与《生物安全法》审批及名录管理制度并行衔接。"
    (supporting := [
      .related
        (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 42) "1" "国家加强生物多样性保护，建立健全生物多样性保护工作协调机制和生物多样性调查、监测、评估和保护制度，合理布局建设生物多样性保护空间体系。")
        "第42条第1款国家生物多样性调查监测评估和空间保护体系。"
    ])
    (fun f =>
      ⟨f.biodiversitySystemInPlace,
       (f.introducesAlienSpecies.or f.developsOrUsesBiotech).and f.effectivePreventionMeasuresTaken⟩)
    (externalFacts := ["是否引进外来物种或开展生物技术研发利用", "是否采取有效防止破坏措施"])

theorem art42_biodiversity_full_spec (f : Art42Facts) :
    ((art42BiodiversityProtection.expected f).nationalSystemMet = .established ↔
      f.biodiversitySystemInPlace = .established) ∧
    ((art42BiodiversityProtection.expected f).nationalSystemMet = .negated ↔
      f.biodiversitySystemInPlace = .negated) ∧
    ((art42BiodiversityProtection.expected f).alienOrBiotechSafeguardMet = .established ↔
      (f.introducesAlienSpecies = .established ∨ f.developsOrUsesBiotech = .established) ∧
      f.effectivePreventionMeasuresTaken = .established) ∧
    ((art42BiodiversityProtection.expected f).alienOrBiotechSafeguardMet = .negated ↔
      (f.introducesAlienSpecies = .negated ∧ f.developsOrUsesBiotech = .negated) ∨
      f.effectivePreventionMeasuresTaken = .negated) := by
  simp [art42BiodiversityProtection, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff]

/-- 第43条明列的三类自然保护地层级定位。 -/
@[legal_model, legal_non_action] inductive ProtectedAreaTier where
  | nationalPark
  | natureReserve
  | naturalPark
  deriving DecidableEq, Repr

@[legal_model] def art43ProtectedAreaTiers : LegalModel (List ProtectedAreaTier) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 43) "1"
      "国家建设以国家公园为主体、以自然保护区为基础、以各类自然公园为补充的自然保护地体系，确保重要生态系统、自然遗迹、自然景观和生物多样性得到系统性保护。")
    "第43条构建以国家公园为主体、自然保护区为基础、各类自然公园为补充的三级自然保护地体系。"
    "各类保护地的管控强度由专门法及本法生态保护编细化。"
    [.nationalPark, .natureReserve, .naturalPark]

@[legal_model] def art43ProtectedAreaTierTerms :
    LegalModel.EnumerationMapping art43ProtectedAreaTiers :=
  art43ProtectedAreaTiers.mapAtoms [
    ("国家公园", .nationalPark),
    ("自然保护区", .natureReserve),
    ("各类自然公园", .naturalPark)
  ]

/-- 第43条：自然保护地体系系统性保护要件。 -/
@[legal_model] structure Art43Facts where
  tier : ProtectedAreaTier
  includedInProtectedAreaSystem : FactStatus
  systematicProtectionEnsured : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art43ProtectedAreaSystem : LegalModel (Art43Facts → FactStatus) :=
  art43ProtectedAreaTiers.withExpected
    (fun f => f.includedInProtectedAreaSystem.and f.systematicProtectionEnsured)
    "纳入三类自然保护地体系并落实系统性保护要求即符合第43条规定。"
    "不替代国家公园设立审批程序。"

theorem art43_protected_areas_full_spec (f : Art43Facts) :
    (art43ProtectedAreaSystem.expected f = .established ↔
      f.includedInProtectedAreaSystem = .established ∧ f.systematicProtectionEnsured = .established) ∧
    (art43ProtectedAreaSystem.expected f = .negated ↔
      f.includedInProtectedAreaSystem = .negated ∨ f.systematicProtectionEnsured = .negated) := by
  simp [art43ProtectedAreaSystem, LegalModel.withExpected, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第44条：区域生态屏障建设与重要江河湖泊保护要件。 -/
@[legal_model] structure Art44Facts where
  inNationalEcoBarrierZone : FactStatus
  inMajorRiverOrLakeBasin : FactStatus
  barrierOrBasinProtectionImplemented : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art44BarriersAndMajorBasins : LegalModel (Art44Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 44) "1"
      "国家推进青藏高原生态屏障区、长江重点生态区、黄河重点生态区和东北森林带、北方防沙带、南方丘陵山地带、海岸带等区域生态屏障建设，加强长江、黄河、淮河、海河、珠江、松花江、辽河、洞庭湖、鄱阳湖、太湖、洪泽湖、巢湖等重要江河湖泊生态环境保护。")
    "落入国家重点生态屏障区或重要江河湖泊范围的，适用加强区域生态屏障建设与流域生态环境保护要求。"
    "“等”保留对其他重要生态屏障区及江河湖泊的开放适用。"
    (fun f => (f.inNationalEcoBarrierZone.or f.inMajorRiverOrLakeBasin).and
      f.barrierOrBasinProtectionImplemented)
    (externalFacts := ["对象地域是否位于重点生态屏障区或重要江河湖泊并落实加强保护措施"])

theorem art44_barriers_basins_full_spec (f : Art44Facts) :
    (art44BarriersAndMajorBasins.expected f = .established ↔
      (f.inNationalEcoBarrierZone = .established ∨ f.inMajorRiverOrLakeBasin = .established) ∧
      f.barrierOrBasinProtectionImplemented = .established) ∧
    (art44BarriersAndMajorBasins.expected f = .negated ↔
      (f.inNationalEcoBarrierZone = .negated ∧ f.inMajorRiverOrLakeBasin = .negated) ∨
      f.barrierOrBasinProtectionImplemented = .negated) := by
  simp [art44BarriersAndMajorBasins, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff]

/-- 第45条：国家重点海域划定报批与沿海设区的市级以上实施方案双轨要件。 -/
@[legal_model] structure Art45Facts where
  delineatedWithDeptsAndCoastGuard : FactStatus
  actionPlanApprovedByStateCouncil : FactStatus
  isCoastalPrefectureCityOrAbove : FactStatus
  localImplPlanAndSpecialControlsAdopted : FactStatus
  deriving DecidableEq, Repr

/-- 第45条双输出：`(国家重点海域综合治理行动方案获批可实施, 沿海设区的市级以上地方实施方案合规)`。 -/
@[legal_model] structure Art45Outcome where
  nationalActionPlanReady : FactStatus
  coastalLocalImplMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art45KeySeaGovernance : LegalModel (Art45Facts → Art45Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 45) "1"
      "国务院生态环境主管部门根据海洋生态环境状况和质量改善要求，会同国务院发展改革、自然资源、住房城乡建设、交通运输、水行政、渔业渔政、林业草原等有关部门和海警机构，划定国家生态环境治理重点海域及其控制区域，拟订综合治理行动方案，报国务院批准后实施。")
    "第45条第1款要求国务院生态环境主管部门会同有关部门及海警机构划定重点海域并报国务院批准后实施；第2款要求沿海设区的市级以上地方政府据此制定实施方案并采取特别管控措施。"
    "未经国务院批准的重点海域行动方案不具备第1款实施前提。"
    (supporting := [
      .related
        (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 45) "2"
          "沿海设区的市级以上地方人民政府应当根据综合治理行动方案，制定其管理海域的实施方案，因地制宜采取特别管控措施，开展综合治理，协同推进重点海域治理与美丽海湾建设。")
        "第45条第2款沿海设区的市级以上地方实施方案与特别管控义务。"
    ])
    (fun f =>
      let natPlan := f.delineatedWithDeptsAndCoastGuard.and f.actionPlanApprovedByStateCouncil
      ⟨natPlan, fsAnd3 natPlan f.isCoastalPrefectureCityOrAbove f.localImplPlanAndSpecialControlsAdopted⟩)
    (externalFacts := ["是否会同有关部门及海警机构划定并获国务院批准", "是否属沿海设区的市级以上地方政府并制定特别管控实施方案"])

theorem art45_key_sea_governance_full_spec (f : Art45Facts) :
    ((art45KeySeaGovernance.expected f).nationalActionPlanReady = .established ↔
      f.delineatedWithDeptsAndCoastGuard = .established ∧
      f.actionPlanApprovedByStateCouncil = .established) ∧
    ((art45KeySeaGovernance.expected f).nationalActionPlanReady = .negated ↔
      f.delineatedWithDeptsAndCoastGuard = .negated ∨
      f.actionPlanApprovedByStateCouncil = .negated) ∧
    ((art45KeySeaGovernance.expected f).coastalLocalImplMet = .established ↔
      f.delineatedWithDeptsAndCoastGuard = .established ∧
      f.actionPlanApprovedByStateCouncil = .established ∧
      f.isCoastalPrefectureCityOrAbove = .established ∧
      f.localImplPlanAndSpecialControlsAdopted = .established) ∧
    ((art45KeySeaGovernance.expected f).coastalLocalImplMet = .negated ↔
      f.delineatedWithDeptsAndCoastGuard = .negated ∨
      f.actionPlanApprovedByStateCouncil = .negated ∨
      f.isCoastalPrefectureCityOrAbove = .negated ∨
      f.localImplPlanAndSpecialControlsAdopted = .negated) := by
  simp [art45KeySeaGovernance, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fsAnd3_est, fsAnd3_neg, and_assoc, or_assoc]

/-- 第46条：农业生态环境保护与农村人居环境综合整治双轨要件。 -/
@[legal_model] structure Art46Facts where
  promotesAgriEcoTechAndMonitoring : FactStatus
  preventsSoilAndEcoImbalanceAndIpm : FactStatus
  improvesRuralPublicServiceAndEnvironment : FactStatus
  deriving DecidableEq, Repr

/-- 第46条双输出：`(第1款农业生态保护合规, 第2款农村公共服务与人居环境整治合规)`。 -/
@[legal_model] structure Art46Outcome where
  agriculturalEcoProtectionMet : FactStatus
  ruralLivingEnvMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art46AgricultureAndRuralEco : LegalModel (Art46Facts → Art46Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 46) "1"
      "各级人民政府应当加强对农业生态环境的保护，促进农业生态环境保护新技术的应用，加强对农业污染源的监测预警，统筹有关部门采取有效措施，防治土壤污染和土地沙化、酸化、盐渍化、贫瘠化、石漠化、地面沉降以及防治植被破坏、水土流失、水体富营养化、水源枯竭、种源灭绝、外来物种入侵等生态失调现象，推广植物病虫害的综合防治。")
    "第46条分两款并行规范农业污染防治/生态失调防控/病虫害综合防治与农村公共服务及人居环境持续改善。"
    "适用主体为各级人民政府。"
    (supporting := [
      .related
        (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 46) "2" "各级人民政府应当提高农村生态环境保护公共服务水平，推动农村生态环境综合整治，持续改善农村人居环境。")
        "第46条第2款农村生态环境综合整治与人居环境改善。"
    ])
    (fun f =>
      ⟨f.promotesAgriEcoTechAndMonitoring.and f.preventsSoilAndEcoImbalanceAndIpm,
       f.improvesRuralPublicServiceAndEnvironment⟩)
    (externalFacts := ["农业新技术与监测、土壤及生态失调防治与农村人居环境改善事实"])

theorem art46_agriculture_rural_full_spec (f : Art46Facts) :
    ((art46AgricultureAndRuralEco.expected f).agriculturalEcoProtectionMet = .established ↔
      f.promotesAgriEcoTechAndMonitoring = .established ∧
      f.preventsSoilAndEcoImbalanceAndIpm = .established) ∧
    ((art46AgricultureAndRuralEco.expected f).agriculturalEcoProtectionMet = .negated ↔
      f.promotesAgriEcoTechAndMonitoring = .negated ∨
      f.preventsSoilAndEcoImbalanceAndIpm = .negated) ∧
    ((art46AgricultureAndRuralEco.expected f).ruralLivingEnvMet = .established ↔
      f.improvesRuralPublicServiceAndEnvironment = .established) ∧
    ((art46AgricultureAndRuralEco.expected f).ruralLivingEnvMet = .negated ↔
      f.improvesRuralPublicServiceAndEnvironment = .negated) := by
  simp [art46AgricultureAndRuralEco, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第47条：城乡建设保护自然特征、古树名木与园林绿地要件。 -/
@[legal_model] structure Art47Facts where
  fitsLocalNaturalEcoFeatures : FactStatus
  protectsVegetationWatersHeritageAncientTrees : FactStatus
  strengthensUrbanGardensAndGreenSpaces : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art47UrbanRuralConstruction : LegalModel (Art47Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 47) "1"
      "城乡建设应当结合当地自然的生态环境特点，保护植被、水域和自然景观、人文遗迹、古树名木等，加强城市园林、绿地的建设与管理。")
    "城乡建设须同时结合当地自然生态环境特点、保护植被水域景观遗迹及古树名木，并加强城市园林绿地建管。"
    "不替代具体城乡规划许可与古树名木保护条例。"
    (fun f => fsAnd3 f.fitsLocalNaturalEcoFeatures f.protectsVegetationWatersHeritageAncientTrees
      f.strengthensUrbanGardensAndGreenSpaces)
    (externalFacts := ["城乡建设是否契合当地自然特点、保护法定客体并加强园林绿地管理"])

theorem art47_urban_rural_full_spec (f : Art47Facts) :
    (art47UrbanRuralConstruction.expected f = .established ↔
      f.fitsLocalNaturalEcoFeatures = .established ∧
      f.protectsVegetationWatersHeritageAncientTrees = .established ∧
      f.strengthensUrbanGardensAndGreenSpaces = .established) ∧
    (art47UrbanRuralConstruction.expected f = .negated ↔
      f.fitsLocalNaturalEcoFeatures = .negated ∨
      f.protectsVegetationWatersHeritageAncientTrees = .negated ∨
      f.strengthensUrbanGardensAndGreenSpaces = .negated) := by
  simp [art47UrbanRuralConstruction, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-- 第48条：生态环境与健康监测、调查、风险评估及疾病防控要件。 -/
@[legal_model] structure Art48Facts where
  healthMonitoringSurveyRiskAssessInPlace : FactStatus
  supportsHealthImpactResearch : FactStatus
  preventsControlsEcoRelatedDiseases : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art48EcologyAndHealth : LegalModel (Art48Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 48) "1"
      "国家建立健全生态环境与健康监测、调查和风险评估制度；鼓励和组织开展生态环境质量对公众健康影响的研究，采取有效措施预防和控制与环境污染、生态破坏等有关的疾病。")
    "生态环境与健康保障涵盖监测调查风险评估制度、健康影响研究与环境污染/生态破坏相关疾病有效防控三项核心要素。"
    "具体疾控监测分工另见第76条第3款。"
    (fun f => fsAnd3 f.healthMonitoringSurveyRiskAssessInPlace f.supportsHealthImpactResearch
      f.preventsControlsEcoRelatedDiseases)
    (externalFacts := ["环境健康监测评估、研究组织与相关疾病防控落实事实"])

theorem art48_ecology_health_full_spec (f : Art48Facts) :
    (art48EcologyAndHealth.expected f = .established ↔
      f.healthMonitoringSurveyRiskAssessInPlace = .established ∧
      f.supportsHealthImpactResearch = .established ∧
      f.preventsControlsEcoRelatedDiseases = .established) ∧
    (art48EcologyAndHealth.expected f = .negated ↔
      f.healthMonitoringSurveyRiskAssessInPlace = .negated ∨
      f.supportsHealthImpactResearch = .negated ∨
      f.preventsControlsEcoRelatedDiseases = .negated) := by
  simp [art48EcologyAndHealth, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-! ### 第49条：严重污染破坏技术、工艺、设备、材料、产品淘汰制度及“被淘汰”禁止转让时点双候选读法 -/

/-- 第49条明列的实行淘汰制度的五类对象。 -/
@[legal_model, legal_non_action] inductive PhaseOutObjectKind where
  | technology
  | process
  | equipment
  | material
  | product
  deriving DecidableEq, Repr

@[legal_model] def art49PhaseOutObjects : LegalModel (List PhaseOutObjectKind) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 49) "1" "国家对严重污染环境、破坏生态等的技术、工艺、设备、材料、产品实行淘汰制度。")
    "第49条区分技术/工艺（第3款后句停止采用）与设备/材料/产品（第3款前句停止生产进口销售使用，第4款禁止转让给他人使用）。"
    "是否纳入目录由国务院发展改革部门会同有关部门确定（第2款）。"
    [.technology, .process, .equipment, .material, .product]

@[legal_model] def art49PhaseOutObjectTerms : LegalModel.EnumerationMapping art49PhaseOutObjects :=
  art49PhaseOutObjects.mapAtoms [
    ("技术", .technology),
    ("工艺", .process),
    ("设备", .equipment),
    ("材料", .material),
    ("产品", .product)
  ]

/-- 第49条：淘汰目录、精确公历淘汰期限与转让行为要件。 -/
@[legal_model] structure Art49Facts where
  objectKind : PhaseOutObjectKind
  inPhaseOutCatalog : FactStatus
  deadlineDate : Ymd
  actionDate : Ymd
  continuesRestrictedActivity : FactStatus
  transfersToOtherForUse : FactStatus
  deriving DecidableEq, Repr

/-- 第49条主规则输出：`(是否逾越规定淘汰期限仍继续禁止活动, 是否构成第4款禁止转让对象类型)`。 -/
@[legal_model] structure Art49Outcome where
  overdueStopBreach : FactStatus
  isTransferRestrictedKind : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art49PhaseOutEnforcement : LegalModel (Art49Facts → Art49Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 49) "3"
      "生产者、进口者、销售者、使用者应当在规定期限内停止生产、进口、销售、使用列入前款规定目录的设备、材料、产品。技术、工艺的采用者应当在规定期限内停止采用列入前款规定目录的技术、工艺。")
    "列入目录的技术、工艺、设备、材料、产品逾越规定淘汰期限（`deadlineDate < actionDate`）仍继续生产/进口/销售/使用或采用的，违反第3款停止义务；第4款禁止转让仅针对设备、材料、产品三类有体物。"
    "起止日期经 `TimePeriod.Ymd.valid` 与 `toOrdinal` 精确比较，非法日期保持 `.undetermined`；产业结构调整指导目录对淘汰期限常表述为某日期“前”，本模型以严格晚于 `deadlineDate`（`deadlineDate.toOrdinal < actionDate.toOrdinal`）判定逾期，调用方须先依目录规定确定最后允许日作为 `deadlineDate`。第4款“被淘汰的”系自列入目录即禁转让抑或届满后禁转让，另由下方双候选解释显性并列。"
    (supporting := [
      .related
        (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 49) "2" "国务院发展改革部门会同有关部门确定严重污染环境、破坏生态等的技术、工艺、设备、材料、产品淘汰期限，并纳入国家综合性产业政策目录。")
        "第49条第2款规定淘汰期限与目录制定机关。",
      .related
        (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 49) "4" "被淘汰的设备、材料、产品，不得转让给他人使用。")
        "第49条第4款规定被淘汰设备、材料、产品禁止转让给他人使用。"
    ])
    (fun f =>
      let pastDeadline := ymdAfterStatus f.deadlineDate f.actionDate
      let overdue := fsAnd3 f.inPhaseOutCatalog pastDeadline f.continuesRestrictedActivity
      let transferableKind := match f.objectKind with
        | .equipment | .material | .product => .established
        | .technology | .process => .negated
      ⟨overdue, transferableKind⟩)
    (externalFacts := ["对象是否列入国家综合性产业政策淘汰目录", "规定淘汰期限日与实际行为日", "是否继续开展受限行为或转让给他人使用"])

theorem art49_phaseout_enforcement_full_spec (f : Art49Facts) :
    ((art49PhaseOutEnforcement.expected f).overdueStopBreach = .established ↔
      f.inPhaseOutCatalog = .established ∧
      f.deadlineDate.valid = true ∧ f.actionDate.valid = true ∧
      f.deadlineDate.toOrdinal < f.actionDate.toOrdinal ∧
      f.continuesRestrictedActivity = .established) ∧
    ((art49PhaseOutEnforcement.expected f).overdueStopBreach = .negated ↔
      f.inPhaseOutCatalog = .negated ∨
      (f.deadlineDate.valid = true ∧ f.actionDate.valid = true ∧
        f.actionDate.toOrdinal ≤ f.deadlineDate.toOrdinal) ∨
      f.continuesRestrictedActivity = .negated) ∧
    ((art49PhaseOutEnforcement.expected f).isTransferRestrictedKind = .established ↔
      f.objectKind = .equipment ∨ f.objectKind = .material ∨ f.objectKind = .product) ∧
    ((art49PhaseOutEnforcement.expected f).isTransferRestrictedKind = .negated ↔
      f.objectKind = .technology ∨ f.objectKind = .process) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [art49PhaseOutEnforcement, LegalModel.literal, fsAnd3_est, ymdAfterStatus_est, and_assoc]
  · simp [art49PhaseOutEnforcement, LegalModel.literal, fsAnd3_neg, ymdAfterStatus_neg]
  · cases hk : f.objectKind <;> simp [art49PhaseOutEnforcement, LegalModel.literal, hk]
  · cases hk : f.objectKind <;> simp [art49PhaseOutEnforcement, LegalModel.literal, hk]

/-- 第49条第4款“被淘汰的设备、材料、产品，不得转让给他人使用”双候选时点读法并行输出。 -/
@[legal_auxiliary "第49条第4款双候选时点读法并行评估结果结构"]
structure Art49DualTransferBanResult where
  bannedFromCatalogListing : FactStatus
  bannedOnlyAfterDeadline : FactStatus
  deriving DecidableEq, Repr

/-- 第49条第4款双候选时点读法并行评估模型（不自动选边，交法学复核）。 -/
@[legal_model] def art49TransferBanDualEval :
    LegalModel (Art49Facts → Art49DualTransferBanResult) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 49) "4" "被淘汰的设备、材料、产品，不得转让给他人使用。")
    "法典第49条第2、3款设定“淘汰期限”，第4款使用“被淘汰的设备、材料、产品”而未明示系自列入淘汰目录起即禁止转让，抑或自规定淘汰期限届满后始禁止转让；本模型并行计算两项读法。"
    "两项读法在候选解释层均标为 `.unverified`，交由法学复核结合《节约能源法》《大气污染防治法》旧实务与产业政策目录说明裁断。"
    (methods := [.literal, .systematic])
    (supporting := [.related art49PhaseOutEnforcement.reading.source "第49条第3款规定限期停止生产、进口、销售、使用。"])
    (fun f =>
      let isTangible := (art49PhaseOutEnforcement.expected f).isTransferRestrictedKind
      let fromListing := fsAnd3 isTangible f.inPhaseOutCatalog f.transfersToOtherForUse
      let afterDeadline := fsAnd4 isTangible f.inPhaseOutCatalog
        (ymdAfterStatus f.deadlineDate f.actionDate) f.transfersToOtherForUse
      ⟨fromListing, afterDeadline⟩)
    (externalFacts := ["对象类别、目录列入事实、淘汰截止日与转让行为日及是否转让给他人使用"])

/-- 候选解释一（列入目录即禁转让）：一经列入国家淘汰目录即属“被淘汰的”设备、材料、产品，期限内亦不得转让给他人使用。 -/
@[legal_model] def art49TransferBanFromListingCandidate :
    Interpretation.Candidate Art49Facts where
  id := "cn_07_001-art49-transfer-ban-from-listing"
  provisionId := "cn_07_001:2026-08-15:49.4"
  methods := [.purposive, .systematic]
  basis := { kind := .statutoryText
             sourceTitle := "《生态环境法典》第49条第4款（预防风险外溢口径：列入目录即禁转让）"
             scopeNote := "防止淘汰过渡期内将落后高污染设备向他地转移使用；待法学复核。" }
  status := .unverified
  applies := fun f => f.deadlineDate.valid = true ∧ f.actionDate.valid = true
  holds := fun f => (art49TransferBanDualEval.expected f).bannedFromCatalogListing = .established

/-- 候选解释二（届满后始禁转让）：仅当超过第2、3款规定的淘汰期限后方属“被淘汰的”，此前过渡期内不触发第4款禁止转让。 -/
@[legal_model] def art49TransferBanAfterDeadlineCandidate :
    Interpretation.Candidate Art49Facts where
  id := "cn_07_001-art49-transfer-ban-after-deadline"
  provisionId := "cn_07_001:2026-08-15:49.4"
  methods := [.literal, .systematic]
  basis := { kind := .statutoryText
             sourceTitle := "《生态环境法典》第49条第3、4款（过渡期文义口径：届满后始属被淘汰）"
             scopeNote := "与第3款“规定期限内停止销售、使用”之过渡期安排对应；待法学复核。" }
  status := .unverified
  applies := fun f => f.deadlineDate.valid = true ∧ f.actionDate.valid = true
  holds := fun f => (art49TransferBanDualEval.expected f).bannedOnlyAfterDeadline = .established

/-- 第49条第4款双候选读法并列容器。 -/
@[legal_model] structure Art49TransferCandidatePair where
  fromListing : Interpretation.Candidate Art49Facts
  afterDeadline : Interpretation.Candidate Art49Facts

/-- 第49条第4款双候选解释直接法源绑定。 -/
@[legal_model] def art49TransferBanCandidates : LegalModel Art49TransferCandidatePair :=
  LegalModel.literal
    art49TransferBanDualEval.reading.source
    "将第49条第4款“被淘汰的”时点两项未核验候选解释并列绑定于本法源。"
    "两项候选均保持 `.unverified` 状态，不自动择一。"
    (methods := [.literal, .systematic, .purposive])
    ⟨art49TransferBanFromListingCandidate, art49TransferBanAfterDeadlineCandidate⟩

/-- 第49条第4款双候选读法全称三态刻画定理（无日期合法性前置假设）：从原始事实全称刻画
`bannedFromCatalogListing` 与 `bannedOnlyAfterDeadline` 各自成立与否定的充要条件（唯一锁定全部三态返回值），
并显性证明非法日期仅令依赖日期的 `bannedOnlyAfterDeadline` 在其余要件成立时保持 `.undetermined`，而不影响 `bannedFromCatalogListing`。 -/
theorem art49_transfer_ban_dual_eval_full_spec (f : Art49Facts) :
    ((art49TransferBanDualEval.expected f).bannedFromCatalogListing = .established ↔
      (f.objectKind = .equipment ∨ f.objectKind = .material ∨ f.objectKind = .product) ∧
      f.inPhaseOutCatalog = .established ∧ f.transfersToOtherForUse = .established) ∧
    ((art49TransferBanDualEval.expected f).bannedFromCatalogListing = .negated ↔
      (f.objectKind = .technology ∨ f.objectKind = .process) ∨
      f.inPhaseOutCatalog = .negated ∨ f.transfersToOtherForUse = .negated) ∧
    ((art49TransferBanDualEval.expected f).bannedOnlyAfterDeadline = .established ↔
      (f.objectKind = .equipment ∨ f.objectKind = .material ∨ f.objectKind = .product) ∧
      f.inPhaseOutCatalog = .established ∧
      f.deadlineDate.valid = true ∧ f.actionDate.valid = true ∧
      f.deadlineDate.toOrdinal < f.actionDate.toOrdinal ∧
      f.transfersToOtherForUse = .established) ∧
    ((art49TransferBanDualEval.expected f).bannedOnlyAfterDeadline = .negated ↔
      (f.objectKind = .technology ∨ f.objectKind = .process) ∨
      f.inPhaseOutCatalog = .negated ∨
      (f.deadlineDate.valid = true ∧ f.actionDate.valid = true ∧
        f.actionDate.toOrdinal ≤ f.deadlineDate.toOrdinal) ∨
      f.transfersToOtherForUse = .negated) ∧
    ((f.objectKind = .equipment ∨ f.objectKind = .material ∨ f.objectKind = .product) →
      f.inPhaseOutCatalog = .established →
      f.transfersToOtherForUse = .established →
      (f.deadlineDate.valid = false ∨ f.actionDate.valid = false) →
      (art49TransferBanDualEval.expected f).bannedFromCatalogListing = .established ∧
      (art49TransferBanDualEval.expected f).bannedOnlyAfterDeadline = .undetermined) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases hk : f.objectKind <;>
      simp [art49TransferBanDualEval, art49PhaseOutEnforcement, LegalModel.literal, hk, fsAnd3_est]
  · cases hk : f.objectKind <;>
      simp [art49TransferBanDualEval, art49PhaseOutEnforcement, LegalModel.literal, hk, fsAnd3_neg]
  · cases hk : f.objectKind <;>
      simp [art49TransferBanDualEval, art49PhaseOutEnforcement, LegalModel.literal, hk,
        fsAnd4_est, ymdAfterStatus_est, and_assoc]
  · cases hk : f.objectKind <;>
      simp [art49TransferBanDualEval, art49PhaseOutEnforcement, LegalModel.literal, hk,
        fsAnd4_neg, ymdAfterStatus_neg]
  · intro hk hc ht hinv
    have hdate : ymdAfterStatus f.deadlineDate f.actionDate = .undetermined := by
      unfold ymdAfterStatus
      cases hinv with
      | inl h1 => simp [h1]
      | inr h2 => simp [h2]
    rcases hk with hk | hk | hk <;>
      simp [art49TransferBanDualEval, art49PhaseOutEnforcement, LegalModel.literal,
        fsAnd3, fsAnd4, hk, hc, ht, hdate, FactStatus.and]

/-- 第49条第4款双候选读法全称精确刻画与分歧域定理：对任意有效淘汰期限日与转让日，
精确刻画两项候选读法的成立充要条件、严格相反三态输出（`.established` 对 `.negated`）与候选成立异或的精确分歧充要域
（恰好发生在“已列入目录的设备/材料/产品于淘汰期限届满日或之前转让给他人使用”）。 -/
theorem art49_transfer_ban_dual_disagreement_full_spec (f : Art49Facts)
    (hd : f.deadlineDate.valid = true) (ha : f.actionDate.valid = true) :
    (art49TransferBanCandidates.expected.fromListing.holds f ↔
      (f.objectKind = .equipment ∨ f.objectKind = .material ∨ f.objectKind = .product) ∧
      f.inPhaseOutCatalog = .established ∧ f.transfersToOtherForUse = .established) ∧
    (art49TransferBanCandidates.expected.afterDeadline.holds f ↔
      (f.objectKind = .equipment ∨ f.objectKind = .material ∨ f.objectKind = .product) ∧
      f.inPhaseOutCatalog = .established ∧
      f.deadlineDate.toOrdinal < f.actionDate.toOrdinal ∧
      f.transfersToOtherForUse = .established) ∧
    ((((art49TransferBanDualEval.expected f).bannedFromCatalogListing = .established ∧
       (art49TransferBanDualEval.expected f).bannedOnlyAfterDeadline = .negated) ∨
      ((art49TransferBanDualEval.expected f).bannedFromCatalogListing = .negated ∧
       (art49TransferBanDualEval.expected f).bannedOnlyAfterDeadline = .established)) ↔
      (f.objectKind = .equipment ∨ f.objectKind = .material ∨ f.objectKind = .product) ∧
      f.inPhaseOutCatalog = .established ∧
      f.actionDate.toOrdinal ≤ f.deadlineDate.toOrdinal ∧
      f.transfersToOtherForUse = .established) ∧
    (((art49TransferBanCandidates.expected.fromListing.holds f ∧
       ¬ art49TransferBanCandidates.expected.afterDeadline.holds f) ∨
      (art49TransferBanCandidates.expected.afterDeadline.holds f ∧
       ¬ art49TransferBanCandidates.expected.fromListing.holds f)) ↔
      (f.objectKind = .equipment ∨ f.objectKind = .material ∨ f.objectKind = .product) ∧
      f.inPhaseOutCatalog = .established ∧
      f.actionDate.toOrdinal ≤ f.deadlineDate.toOrdinal ∧
      f.transfersToOtherForUse = .established) := by
  have hfull := art49_transfer_ban_dual_eval_full_spec f
  have h1 :
      art49TransferBanCandidates.expected.fromListing.holds f ↔
        (f.objectKind = .equipment ∨ f.objectKind = .material ∨ f.objectKind = .product) ∧
        f.inPhaseOutCatalog = .established ∧ f.transfersToOtherForUse = .established := by
    simpa [art49TransferBanCandidates, art49TransferBanFromListingCandidate, LegalModel.literal] using hfull.1
  have h2 :
      art49TransferBanCandidates.expected.afterDeadline.holds f ↔
        (f.objectKind = .equipment ∨ f.objectKind = .material ∨ f.objectKind = .product) ∧
        f.inPhaseOutCatalog = .established ∧
        f.deadlineDate.toOrdinal < f.actionDate.toOrdinal ∧
        f.transfersToOtherForUse = .established := by
    simpa [art49TransferBanCandidates, art49TransferBanAfterDeadlineCandidate, LegalModel.literal, hd, ha] using hfull.2.2.1
  have hstrict :
      (((art49TransferBanDualEval.expected f).bannedFromCatalogListing = .established ∧
        (art49TransferBanDualEval.expected f).bannedOnlyAfterDeadline = .negated) ∨
       ((art49TransferBanDualEval.expected f).bannedFromCatalogListing = .negated ∧
        (art49TransferBanDualEval.expected f).bannedOnlyAfterDeadline = .established)) ↔
        (f.objectKind = .equipment ∨ f.objectKind = .material ∨ f.objectKind = .product) ∧
        f.inPhaseOutCatalog = .established ∧
        f.actionDate.toOrdinal ≤ f.deadlineDate.toOrdinal ∧
        f.transfersToOtherForUse = .established := by
    rw [hfull.1, hfull.2.1, hfull.2.2.1, hfull.2.2.2.1]
    constructor
    · rintro (⟨⟨hk, hc, ht⟩, hneg⟩ | ⟨hneg, ⟨hk, hc, _, _, _, ht⟩⟩)
      · rcases hneg with hkind | hcneg | ⟨_, _, hle⟩ | htneg
        · rcases hk with hk | hk | hk <;> rcases hkind with h | h <;> rw [hk] at h <;> cases h
        · rw [hc] at hcneg; cases hcneg
        · exact ⟨hk, hc, hle, ht⟩
        · rw [ht] at htneg; cases htneg
      · rcases hneg with hkind | hcneg | htneg
        · rcases hk with hk | hk | hk <;> rcases hkind with h | h <;> rw [hk] at h <;> cases h
        · rw [hc] at hcneg; cases hcneg
        · rw [ht] at htneg; cases htneg
    · rintro ⟨hk, hc, hle, ht⟩
      left
      exact ⟨⟨hk, hc, ht⟩, Or.inr (Or.inr (Or.inl ⟨hd, ha, hle⟩))⟩
  refine ⟨h1, h2, hstrict, ?_⟩
  rw [h1, h2]
  constructor
  · intro h
    rcases h with ⟨⟨hk, hc, ht⟩, hnot⟩ | ⟨⟨hk, hc, hlt, ht⟩, hnot⟩
    · refine ⟨hk, hc, ?_, ht⟩
      exact Classical.byContradiction fun hgt => hnot ⟨hk, hc, by omega, ht⟩
    · exact False.elim (hnot ⟨hk, hc, ht⟩)
  · rintro ⟨hk, hc, hle, ht⟩
    left
    refine ⟨⟨hk, hc, ht⟩, ?_⟩
    rintro ⟨_, _, hlt, _⟩
    omega

theorem art49_transfer_ban_nontautological_witnesses :
    let preDeadlineCase : Art49Facts :=
      ⟨.equipment, .established, ⟨2027, 6, 30⟩, ⟨2027, 6, 15⟩, .negated, .established⟩
    let postDeadlineCase : Art49Facts :=
      ⟨.equipment, .established, ⟨2027, 6, 30⟩, ⟨2027, 7, 1⟩, .negated, .established⟩
    let unlistedCase : Art49Facts :=
      ⟨.equipment, .negated, ⟨2027, 6, 30⟩, ⟨2027, 7, 1⟩, .negated, .established⟩
    let undeterminedListingPreDeadline : Art49Facts :=
      ⟨.equipment, .undetermined, ⟨2027, 6, 30⟩, ⟨2027, 6, 15⟩, .negated, .established⟩
    let invalidDateCase : Art49Facts :=
      ⟨.equipment, .established, ⟨2027, 2, 30⟩, ⟨2027, 6, 15⟩, .negated, .established⟩
    art49TransferBanDualEval.expected preDeadlineCase = ⟨.established, .negated⟩ ∧
    art49TransferBanDualEval.expected postDeadlineCase = ⟨.established, .established⟩ ∧
    art49TransferBanDualEval.expected unlistedCase = ⟨.negated, .negated⟩ ∧
    art49TransferBanDualEval.expected undeterminedListingPreDeadline = ⟨.undetermined, .negated⟩ ∧
    art49TransferBanDualEval.expected invalidDateCase = ⟨.established, .undetermined⟩ := by
  decide

/-- 第50条：联合执法、跨区域/流域/海域执法与交叉执法主体授权要件。 -/
@[legal_model] structure Art50Facts where
  isStateCouncilEcoSupervisionDept : FactStatus
  isKeyRegionBasinSeaProvincialGov : FactStatus
  organizesJointCrossOrExchangeEnforcement : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art50JointCrossEnforcement : LegalModel (Art50Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 50) "1"
      "国务院负有生态环境保护监督管理职责的部门以及重点区域、流域、海域有关省、自治区、直辖市人民政府可以组织有关部门开展联合执法，跨行政区域、流域、海域执法，交叉执法。")
    "仅国务院负有生态环境保护监督管理职责的部门或者重点区域、流域、海域有关省级人民政府有权依据第50条组织联合执法、跨区域执法与交叉执法。"
    "不赋予非重点区域市县政府单方跨行政区执法组织权。"
    (fun f => (f.isStateCouncilEcoSupervisionDept.or f.isKeyRegionBasinSeaProvincialGov).and
      f.organizesJointCrossOrExchangeEnforcement)
    (externalFacts := ["组织主体是否属国务院生态监管部门或重点区域/流域/海域有关省级政府", "是否组织联合/跨区/交叉执法"])

theorem art50_joint_cross_enforcement_full_spec (f : Art50Facts) :
    (art50JointCrossEnforcement.expected f = .established ↔
      (f.isStateCouncilEcoSupervisionDept = .established ∨
       f.isKeyRegionBasinSeaProvincialGov = .established) ∧
      f.organizesJointCrossOrExchangeEnforcement = .established) ∧
    (art50JointCrossEnforcement.expected f = .negated ↔
      (f.isStateCouncilEcoSupervisionDept = .negated ∧
       f.isKeyRegionBasinSeaProvincialGov = .negated) ∨
      f.organizesJointCrossOrExchangeEnforcement = .negated) := by
  simp [art50JointCrossEnforcement, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff]

/-- 第51条：现场检查职权、被检查者如实配合义务与检查机关三项保密义务。 -/
@[legal_model] structure Art51Facts where
  isEcoSupervisionDept : FactStatus
  targetIsOperatorOrTechServiceAgency : FactStatus
  inspectedReportsTruthfullyAndProvidesDocs : FactStatus
  keepsTradeSecretsConfidential : FactStatus
  keepsPrivacyAndPersonalInfoConfidential : FactStatus
  deriving DecidableEq, Repr

/-- 第51条三输出：`(现场检查职权成立, 被检查者配合义务履行, 检查机关及人员保密义务履行)`。 -/
@[legal_model] structure Art51Outcome where
  inspectionAuthorityValid : FactStatus
  inspectedCooperationMet : FactStatus
  confidentialityDutyMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art51OnSiteInspection : LegalModel (Art51Facts → Art51Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 51) "1"
      "负有生态环境保护监督管理职责的部门有权依法对污染环境、破坏生态等的企业事业单位和其他生产经营者以及生态环境技术服务机构等进行现场检查。被检查者应当如实反映情况，提供必要的资料。实施现场检查的部门及其工作人员应当为被检查者保守商业秘密、个人隐私和个人信息。")
    "第51条三句分别确立监管部门对生产经营者及技术服务机构的现场检查权、被检查者如实反映与提供必要资料义务，以及检查方保守商业秘密、个人隐私和个人信息的法定义务。"
    "检查方未履行保密义务不当然否定被检查者如实配合义务，两项输出独立判定。"
    (fun f =>
      let auth := f.isEcoSupervisionDept.and f.targetIsOperatorOrTechServiceAgency
      ⟨auth,
       auth.and f.inspectedReportsTruthfullyAndProvidesDocs,
       auth.and (f.keepsTradeSecretsConfidential.and f.keepsPrivacyAndPersonalInfoConfidential)⟩)
    (externalFacts := ["检查部门与被检查对象身份", "被检查者是否如实配合", "检查方是否保守商业秘密、个人隐私和个人信息"])

theorem art51_onsite_inspection_full_spec (f : Art51Facts) :
    ((art51OnSiteInspection.expected f).inspectionAuthorityValid = .established ↔
      f.isEcoSupervisionDept = .established ∧ f.targetIsOperatorOrTechServiceAgency = .established) ∧
    ((art51OnSiteInspection.expected f).inspectionAuthorityValid = .negated ↔
      f.isEcoSupervisionDept = .negated ∨ f.targetIsOperatorOrTechServiceAgency = .negated) ∧
    ((art51OnSiteInspection.expected f).inspectedCooperationMet = .established ↔
      f.isEcoSupervisionDept = .established ∧ f.targetIsOperatorOrTechServiceAgency = .established ∧
      f.inspectedReportsTruthfullyAndProvidesDocs = .established) ∧
    ((art51OnSiteInspection.expected f).inspectedCooperationMet = .negated ↔
      f.isEcoSupervisionDept = .negated ∨ f.targetIsOperatorOrTechServiceAgency = .negated ∨
      f.inspectedReportsTruthfullyAndProvidesDocs = .negated) ∧
    ((art51OnSiteInspection.expected f).confidentialityDutyMet = .established ↔
      f.isEcoSupervisionDept = .established ∧ f.targetIsOperatorOrTechServiceAgency = .established ∧
      f.keepsTradeSecretsConfidential = .established ∧
      f.keepsPrivacyAndPersonalInfoConfidential = .established) ∧
    ((art51OnSiteInspection.expected f).confidentialityDutyMet = .negated ↔
      f.isEcoSupervisionDept = .negated ∨ f.targetIsOperatorOrTechServiceAgency = .negated ∨
      f.keepsTradeSecretsConfidential = .negated ∨
      f.keepsPrivacyAndPersonalInfoConfidential = .negated) := by
  simp [art51OnSiteInspection, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, and_assoc, or_assoc]

/-- 第52条：依法查封、扣押法定触发要件。 -/
@[legal_model] structure Art52Facts where
  isEcoSupervisionDept : FactStatus
  operatorViolatesLawOrRegulation : FactStatus
  causesOrMayCauseSeriousPollutionOrDamage : FactStatus
  evidenceMayBeLostOrConcealed : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art52SeizureAndDetention : LegalModel (Art52Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 52) "1"
      "企业事业单位和其他生产经营者违反法律法规规定，造成或者可能造成严重污染环境、破坏生态等后果，或者有关证据可能灭失、被隐匿的，负有生态环境保护监督管理职责的部门可以依法查封、扣押有关场所、船舶、设施、设备、工具、物品。")
    "查封、扣押须以监管部门身份及生产经营者违反法律法规为前置，并满足“造成或可能造成严重污染破坏后果”或“有关证据可能灭失、被隐匿”二选一要件。"
    "查封扣押期限及解除程序适用《行政强制法》。"
    (fun f => fsAnd3 f.isEcoSupervisionDept f.operatorViolatesLawOrRegulation
      (f.causesOrMayCauseSeriousPollutionOrDamage.or f.evidenceMayBeLostOrConcealed))
    (externalFacts := ["主体是否为生态监管部门", "生产经营者是否存在违法行为", "是否存在严重污染破坏风险或证据灭失隐匿风险"])

theorem art52_seizure_detention_full_spec (f : Art52Facts) :
    (art52SeizureAndDetention.expected f = .established ↔
      f.isEcoSupervisionDept = .established ∧
      f.operatorViolatesLawOrRegulation = .established ∧
      (f.causesOrMayCauseSeriousPollutionOrDamage = .established ∨
       f.evidenceMayBeLostOrConcealed = .established)) ∧
    (art52SeizureAndDetention.expected f = .negated ↔
      f.isEcoSupervisionDept = .negated ∨
      f.operatorViolatesLawOrRegulation = .negated ∨
      (f.causesOrMayCauseSeriousPollutionOrDamage = .negated ∧
       f.evidenceMayBeLostOrConcealed = .negated)) := by
  simp [art52SeizureAndDetention, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    fs_or_eq_established_iff, fs_or_eq_negated_iff]

/-- 第53条明列的设区的市级生态环境主管部门派出机构五项独立执法权。 -/
@[legal_model, legal_non_action] inductive DispatchedOfficePower where
  | onSiteInspection
  | seizure
  | detention
  | substitutePerformance
  | administrativePenalty
  deriving DecidableEq, Repr

@[legal_model] def art53DispatchedPowers : LegalModel (List DispatchedOfficePower) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 53) "1"
      "设区的市级人民政府生态环境主管部门设立的派出机构，可以以自己的名义依法实施现场检查、查封、扣押、代履行和行政处罚。")
    "第53条明确授予设区的市级人民政府生态环境主管部门设立的派出机构以自己名义依法实施现场检查、查封、扣押、代履行和行政处罚五项职权。"
    "严格限定于设区的市级生态环境主管部门所设派出机构。"
    [.onSiteInspection, .seizure, .detention, .substitutePerformance, .administrativePenalty]

@[legal_model] def art53DispatchedPowerTerms : LegalModel.EnumerationMapping art53DispatchedPowers :=
  art53DispatchedPowers.mapAtoms [
    ("现场检查", .onSiteInspection),
    ("查封", .seizure),
    ("扣押", .detention),
    ("代履行", .substitutePerformance),
    ("行政处罚", .administrativePenalty)
  ]

/-- 第53条：派出机构以自己名义独立执法要件。 -/
@[legal_model] structure Art53Facts where
  power : DispatchedOfficePower
  isPrefectureCityEcoDeptDispatchedOffice : FactStatus
  actsLawfully : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art53DispatchedOfficeAuthority : LegalModel (Art53Facts → FactStatus) :=
  art53DispatchedPowers.withExpected
    (fun f => f.isPrefectureCityEcoDeptDispatchedOffice.and f.actsLawfully)
    "仅设区的市级人民政府生态环境主管部门设立的派出机构依法实施上述五项职权时，具有以自己名义实施的法定授权。"
    "不包含超出五项枚举之外的其他行政强制措施。"

theorem art53_dispatched_authority_full_spec (f : Art53Facts) :
    (art53DispatchedOfficeAuthority.expected f = .established ↔
      f.isPrefectureCityEcoDeptDispatchedOffice = .established ∧ f.actsLawfully = .established) ∧
    (art53DispatchedOfficeAuthority.expected f = .negated ↔
      f.isPrefectureCityEcoDeptDispatchedOffice = .negated ∨ f.actsLawfully = .negated) := by
  simp [art53DispatchedOfficeAuthority, LegalModel.withExpected, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第54条：生态环境违法信息记入信用记录与信用修复双轨要件。 -/
@[legal_model] structure Art54Facts where
  hasEcoViolationInfo : FactStatus
  correctedDishonestConduct : FactStatus
  eliminatedAdverseImpact : FactStatus
  meetsCreditRepairConditions : FactStatus
  submittedRepairApplication : FactStatus
  deriving DecidableEq, Repr

/-- 第54条双输出：`(应当记入信用记录, 应当按规定开展信用修复)`。 -/
@[legal_model] structure Art54Outcome where
  creditRecordRequired : FactStatus
  creditRepairRequired : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art54CreditSupervisionAndRepair : LegalModel (Art54Facts → Art54Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 54) "2"
      "负有生态环境保护监督管理职责的部门应当依法将企业事业单位和其他生产经营者有关生态环境违法信息记入信用记录。")
    "第54条第2款强制将生态环境违法信息记入信用记录；第3款赋予满足纠正失信、消除不良影响、符合修复条件并提出申请的生产经营者信用修复请求权及国家机关修复义务。"
    "三项实质修复要件加申请要件须同时满足，缺任一项均不触发强制信用修复。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 54) "1" "国家构建生态环境信用监管体系。") "第54条第1款信用监管体系总则。",
      .related
        (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 54) "3" "企业事业单位和其他生产经营者纠正失信行为、消除不良影响、符合信用修复条件的，可以提出信用修复申请，有关国家机关应当按照规定开展信用修复。")
        "第54条第3款信用修复要件与机关义务。"
    ])
    (fun f =>
      ⟨f.hasEcoViolationInfo,
       fsAnd4 f.correctedDishonestConduct f.eliminatedAdverseImpact
         f.meetsCreditRepairConditions f.submittedRepairApplication⟩)
    (externalFacts := ["是否存在生态环境违法信息", "是否纠正失信行为、消除不良影响、符合修复条件并提出申请"])

theorem art54_credit_supervision_full_spec (f : Art54Facts) :
    ((art54CreditSupervisionAndRepair.expected f).creditRecordRequired = .established ↔
      f.hasEcoViolationInfo = .established) ∧
    ((art54CreditSupervisionAndRepair.expected f).creditRecordRequired = .negated ↔
      f.hasEcoViolationInfo = .negated) ∧
    ((art54CreditSupervisionAndRepair.expected f).creditRepairRequired = .established ↔
      f.correctedDishonestConduct = .established ∧
      f.eliminatedAdverseImpact = .established ∧
      f.meetsCreditRepairConditions = .established ∧
      f.submittedRepairApplication = .established) ∧
    ((art54CreditSupervisionAndRepair.expected f).creditRepairRequired = .negated ↔
      f.correctedDishonestConduct = .negated ∨
      f.eliminatedAdverseImpact = .negated ∨
      f.meetsCreditRepairConditions = .negated ∨
      f.submittedRepairApplication = .negated) := by
  simp [art54CreditSupervisionAndRepair, LegalModel.literal, fsAnd4_est, fsAnd4_neg]

/-- 第55条：域外环境污染或生态破坏风险下有关部门和机构采取必要措施要件。 -/
@[legal_model] structure Art55Facts where
  outsidePrcTerritoryAndAdminSea : FactStatus
  causesOrMayCauseDomesticPollutionOrDamage : FactStatus
  isCompetentDeptOrAgency : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art55ExtraterritorialMeasures : LegalModel (Art55Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 55) "1"
      "在中华人民共和国领域和中华人民共和国管辖的其他海域以外，造成或者可能造成中华人民共和国领域和中华人民共和国管辖的其他海域环境污染、生态破坏的，有关部门和机构有权采取必要的措施。")
    "域外行为造成或可能造成中华人民共和国领域及管辖海域环境污染、生态破坏的，有关部门和机构有权采取必要措施。"
    "与第3条第2款域外适用范围逐字对齐；具体外交或海事程序依国际法及专门法执行。"
    (fun f => fsAnd3 f.outsidePrcTerritoryAndAdminSea f.causesOrMayCauseDomesticPollutionOrDamage
      f.isCompetentDeptOrAgency)
    (externalFacts := ["行为是否发生在境外", "是否造成或可能造成境内污染或生态破坏", "是否属有关部门和机构"])

theorem art55_extraterritorial_measures_full_spec (f : Art55Facts) :
    (art55ExtraterritorialMeasures.expected f = .established ↔
      f.outsidePrcTerritoryAndAdminSea = .established ∧
      f.causesOrMayCauseDomesticPollutionOrDamage = .established ∧
      f.isCompetentDeptOrAgency = .established) ∧
    (art55ExtraterritorialMeasures.expected f = .negated ↔
      f.outsidePrcTerritoryAndAdminSea = .negated ∨
      f.causesOrMayCauseDomesticPollutionOrDamage = .negated ∨
      f.isCompetentDeptOrAgency = .negated) := by
  simp [art55ExtraterritorialMeasures, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-- 跨条衔接定理（第3条第2款 ↔ 第55条）：当有关部门和机构主体要件成立时，
第55条采取必要措施的法定触发条件与第3条第2款域外适用边界在三值逻辑下逐态一致。 -/
theorem art3_art55_extraterritorial_alignment
    (inDom act outDom harm : FactStatus) :
    let f3 : Art3Facts := ⟨inDom, act, outDom, harm⟩
    let f55 : Art55Facts := ⟨outDom, harm, .established⟩
    art55ExtraterritorialMeasures.expected f55 =
      (art3TerritorialScope.expected f3).extraterritorialApplies := by
  cases outDom <;> cases harm <;> rfl

end CnLaw.Semantics.Ecology.EcologyCodeBook1.SupervisionSystemsB
