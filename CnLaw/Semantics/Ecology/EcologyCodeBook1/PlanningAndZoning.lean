import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Ecology.EcologyCodeBook1.Common

/-!
# 《中华人民共和国生态环境法典》第一编总则：规划和生态环境分区管控（第56至67条）

- **正式法名**：《中华人民共和国生态环境法典》（全国目录 `cn_07_001`）
- **版本与施行**：2026年3月12日通过，2026年8月15日施行；逐字核对固定镜像
  `lexifina/china-law@8cfb75cfc5/法律/生态环境法典`（第56至67条）。
- **已建模条款**：第三章全部12条（第56至67条），涵盖国家规划体系四类规划层级、
  县级以上政府将生态保护纳入国民经济和社会发展规划、国土空间用途管制与规划许可双门槛、
  “三区三线”划定及涉国土空间专项规划衔接、生态保护红线优先划入与人为活动省级监管评估、
  国家与设区的市级以上生态环境保护规划编制报批及必备内容、未达标重点区域限期达标规划、
  部门生态环境领域规划、区域规划、规划编制征求意见与实施后监测评估、
  生态环境分区管控方案备案公布与衔接、三类管控单元及生态环境准入清单刚性禁止。
-/

namespace CnLaw.Semantics.Ecology.EcologyCodeBook1.PlanningAndZoning

open CnLaw CnLaw.Organization CnLaw.LegalModel
open CnLaw.Semantics.Ecology.EcologyCodeBook1

/-- 第56条明列的国家规划体系四类规划定位。 -/
@[legal_model, legal_non_action] inductive NationalPlanCategory where
  | nationalDevelopmentPlan
  | territorialSpatialPlan
  | specialPlan
  | regionalPlan
  deriving DecidableEq, Repr

@[legal_model] def art56PlanCategories : LegalModel (List NationalPlanCategory) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 56) "1"
      "国家建立健全以国家发展规划为统领，以国土空间规划为基础，以专项规划、区域规划为支撑，由国家和地方规划共同组成的国家规划体系，加强规划之间的衔接协调，发挥规划对生态环境保护的引领、指导和约束作用。")
    "第56条明确国家发展规划（统领）、国土空间规划（基础）、专项规划与区域规划（支撑）共同构成国家规划体系。"
    "各项规划须保持衔接协调并发挥引领、指导和约束作用。"
    [.nationalDevelopmentPlan, .territorialSpatialPlan, .specialPlan, .regionalPlan]

@[legal_model] def art56PlanCategoryTerms : LegalModel.EnumerationMapping art56PlanCategories :=
  art56PlanCategories.mapAtoms [
    ("国家发展规划", .nationalDevelopmentPlan),
    ("国土空间规划", .territorialSpatialPlan),
    ("专项规划", .specialPlan),
    ("区域规划", .regionalPlan)
  ]

/-- 第56条：规划体系衔接协调与生态保护约束作用要件。 -/
@[legal_model] structure Art56Facts where
  planCategory : NationalPlanCategory
  coordinatedWithPlanHierarchy : FactStatus
  exercisesEcoGuidanceAndConstraint : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art56NationalPlanSystem : LegalModel (Art56Facts → FactStatus) :=
  art56PlanCategories.withExpected
    (fun f => f.coordinatedWithPlanHierarchy.and f.exercisesEcoGuidanceAndConstraint)
    "纳入国家规划体系的各类规划须同时满足规划间衔接协调及对生态环境保护发挥引领指导约束作用。"
    "具体审批及环评程序由后续各条及第五章细化。"

theorem art56_national_plan_system_full_spec (f : Art56Facts) :
    (art56NationalPlanSystem.expected f = .established ↔
      f.coordinatedWithPlanHierarchy = .established ∧ f.exercisesEcoGuidanceAndConstraint = .established) ∧
    (art56NationalPlanSystem.expected f = .negated ↔
      f.coordinatedWithPlanHierarchy = .negated ∨ f.exercisesEcoGuidanceAndConstraint = .negated) := by
  simp [art56NationalPlanSystem, LegalModel.withExpected, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第57条：县级以上人民政府将生态环境保护纳入国民经济和社会发展规划要件。 -/
@[legal_model] structure Art57Facts where
  isCountyOrAboveGov : FactStatus
  ecoProtectionIncludedInDevPlan : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art57DevPlanInclusion : LegalModel (Art57Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 57) "1" "县级以上人民政府应当将生态环境保护工作纳入国民经济和社会发展规划。")
    "县级以上人民政府须将生态环境保护工作纳入本级国民经济和社会发展规划。"
    "乡级政府不负有本条编入国民经济和社会发展规划的法定义务。"
    (fun f => f.isCountyOrAboveGov.and f.ecoProtectionIncludedInDevPlan)
    (externalFacts := ["是否为县级以上人民政府", "是否已将生态环境保护纳入国民经济和社会发展规划"])

theorem art57_dev_plan_inclusion_full_spec (f : Art57Facts) :
    (art57DevPlanInclusion.expected f = .established ↔
      f.isCountyOrAboveGov = .established ∧ f.ecoProtectionIncludedInDevPlan = .established) ∧
    (art57DevPlanInclusion.expected f = .negated ↔
      f.isCountyOrAboveGov = .negated ∨ f.ecoProtectionIncludedInDevPlan = .negated) := by
  simp [art57DevPlanInclusion, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第58条：国土空间用途管制与规划许可双重准入要件。 -/
@[legal_model] structure Art58Facts where
  isSpatialDevOrUseActivity : FactStatus
  compliesWithSpatialUseControl : FactStatus
  obtainedPlanningPermitLawfully : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art58SpatialUseControlAndPermit : LegalModel (Art58Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 58) "1"
      "国家建立健全覆盖全域全类型、统一衔接的国土空间用途管制和规划许可制度，依据国土空间规划对国土空间实行分区、分类用途管制，国土空间开发利用活动应当符合国土空间用途管制要求，并依法取得规划许可。")
    "国土空间开发利用活动须同时符合国土空间用途管制要求并依法取得规划许可，缺一不可。"
    "规划许可具体发放程序由土地管理与城乡规划规范规定。"
    (fun f => fsAnd3 f.isSpatialDevOrUseActivity f.compliesWithSpatialUseControl
      f.obtainedPlanningPermitLawfully)
    (externalFacts := ["是否属国土空间开发利用活动", "是否符合用途管制要求并依法取得规划许可"])

theorem art58_spatial_use_permit_full_spec (f : Art58Facts) :
    (art58SpatialUseControlAndPermit.expected f = .established ↔
      f.isSpatialDevOrUseActivity = .established ∧
      f.compliesWithSpatialUseControl = .established ∧
      f.obtainedPlanningPermitLawfully = .established) ∧
    (art58SpatialUseControlAndPermit.expected f = .negated ↔
      f.isSpatialDevOrUseActivity = .negated ∨
      f.compliesWithSpatialUseControl = .negated ∨
      f.obtainedPlanningPermitLawfully = .negated) := by
  simp [art58SpatialUseControlAndPermit, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-- 第59条第1款明列的国土空间规划三条控制线。 -/
@[legal_model, legal_non_action] inductive SpatialControlLine where
  | arableAndPermanentFarmland
  | ecologicalProtectionRedline
  | urbanDevelopmentBoundary
  deriving DecidableEq, Repr

@[legal_model] def art59ControlLines : LegalModel (List SpatialControlLine) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 59) "1"
      "国土空间规划应当科学有序统筹安排农业、生态、城镇等功能空间，划定耕地和永久基本农田、生态保护红线、城镇开发边界，优化国土空间结构和布局。")
    "第59条第1款规定国土空间规划须统筹农业、生态、城镇三类空间并划定耕地和永久基本农田、生态保护红线、城镇开发边界三条控制线。"
    "第2款同时要求涉及国土空间利用的专项规划与国土空间规划相衔接。"
    [.arableAndPermanentFarmland, .ecologicalProtectionRedline, .urbanDevelopmentBoundary]

@[legal_model] def art59ControlLineTerms : LegalModel.EnumerationMapping art59ControlLines :=
  art59ControlLines.mapAtoms [
    ("耕地和永久基本农田", .arableAndPermanentFarmland),
    ("生态保护红线", .ecologicalProtectionRedline),
    ("城镇开发边界", .urbanDevelopmentBoundary)
  ]

/-- 第59条：三区三线划定与涉国土空间专项规划衔接双轨要件。 -/
@[legal_model] structure Art59Facts where
  arrangesAgriEcoUrbanSpaces : FactStatus
  delineatesAllThreeControlLines : FactStatus
  isSpecialPlanUsingSpatialSpace : FactStatus
  alignedWithTerritorialSpatialPlan : FactStatus
  deriving DecidableEq, Repr

/-- 第59条双输出：`(第1款国土空间规划内容合规, 第2款涉国土空间利用专项规划衔接合规)`。 -/
@[legal_model] structure Art59Outcome where
  spatialPlanCompliant : FactStatus
  specialPlanAlignmentMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art59SpatialPlanningAndAlignment : LegalModel (Art59Facts → Art59Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 59) "2" "涉及国土空间利用的专项规划应当与国土空间规划相衔接。")
    "第59条第1款要求国土空间规划安排三类空间并划定三条控制线，第2款要求凡涉及国土空间利用的专项规划与国土空间规划相衔接。"
    "不涉及国土空间利用的专项规划不触发第2款衔接要求。"
    (supporting := [.related art59ControlLines.reading.source "第59条第1款三区三线划定要求。"])
    (fun f =>
      ⟨f.arrangesAgriEcoUrbanSpaces.and f.delineatesAllThreeControlLines,
       f.isSpecialPlanUsingSpatialSpace.not.or f.alignedWithTerritorialSpatialPlan⟩)
    (externalFacts := ["国土空间规划是否统筹三类空间并划定三条控制线", "专项规划是否涉及国土空间利用并与国土空间规划衔接"])

theorem art59_spatial_planning_full_spec (f : Art59Facts) :
    ((art59SpatialPlanningAndAlignment.expected f).spatialPlanCompliant = .established ↔
      f.arrangesAgriEcoUrbanSpaces = .established ∧ f.delineatesAllThreeControlLines = .established) ∧
    ((art59SpatialPlanningAndAlignment.expected f).spatialPlanCompliant = .negated ↔
      f.arrangesAgriEcoUrbanSpaces = .negated ∨ f.delineatesAllThreeControlLines = .negated) ∧
    ((art59SpatialPlanningAndAlignment.expected f).specialPlanAlignmentMet = .established ↔
      f.isSpecialPlanUsingSpatialSpace = .negated ∨ f.alignedWithTerritorialSpatialPlan = .established) ∧
    ((art59SpatialPlanningAndAlignment.expected f).specialPlanAlignmentMet = .negated ↔
      f.isSpecialPlanUsingSpatialSpace = .established ∧ f.alignedWithTerritorialSpatialPlan = .negated) := by
  simp [art59SpatialPlanningAndAlignment, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第60条：生态保护红线划入、严守不损害与省级监管评估三轨要件。 -/
@[legal_model] structure Art60Facts where
  isExtremelyImportantOrSensitiveFragileArea : FactStatus
  isResourceDevOrEcoImpactingConstruction : FactStatus
  observesRedlineStrictly : FactStatus
  causesEcoDamage : FactStatus
  isProvincialGov : FactStatus
  supervisesRedlineHumanActivityAndEvaluates : FactStatus
  deriving DecidableEq, Repr

/-- 第60条三输出：`(优先划入红线对象, 开发建设严守红线合规, 省级政府监管评估合规)`。 -/
@[legal_model] structure Art60Outcome where
  priorityForRedline : FactStatus
  devActivityCompliant : FactStatus
  provincialSupervisionMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art60EcologicalRedline : LegalModel (Art60Facts → Art60Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 60) "2" "开发利用自然资源或者从事影响生态环境的建设活动，应当严守生态保护红线，不得造成生态环境的损害。")
    "第60条三款并行规定：生态功能极重要或极敏感脆弱区域优先划入红线；开发建设活动须严守红线且不得造成生态环境损害；省级政府须加强红线内人为活动监管并定期评估成效。"
    "红线内有限人为活动准入清单由国家配套规定细化。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 60) "1" "国家建立健全生态保护红线管理制度，优先将生态功能极重要区域、生态极敏感脆弱区域等区域划入生态保护红线，实行严格保护。") "第60条第1款优先划入区域。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 60) "3" "省、自治区、直辖市人民政府应当加强对生态保护红线内人为活动的监督管理，定期评估保护成效。") "第60条第3款省级政府监管与定期评估职责。"
    ])
    (fun f =>
      ⟨f.isExtremelyImportantOrSensitiveFragileArea,
       f.isResourceDevOrEcoImpactingConstruction.not.or
         (f.observesRedlineStrictly.and f.causesEcoDamage.not),
       f.isProvincialGov.and f.supervisesRedlineHumanActivityAndEvaluates⟩)
    (externalFacts := ["区域生态重要性与敏感脆弱性", "开发建设是否严守红线并无损害", "省级政府监管及定期评估事实"])

theorem art60_ecological_redline_full_spec (f : Art60Facts) :
    ((art60EcologicalRedline.expected f).priorityForRedline = .established ↔
      f.isExtremelyImportantOrSensitiveFragileArea = .established) ∧
    ((art60EcologicalRedline.expected f).priorityForRedline = .negated ↔
      f.isExtremelyImportantOrSensitiveFragileArea = .negated) ∧
    ((art60EcologicalRedline.expected f).devActivityCompliant = .established ↔
      f.isResourceDevOrEcoImpactingConstruction = .negated ∨
      (f.observesRedlineStrictly = .established ∧ f.causesEcoDamage = .negated)) ∧
    ((art60EcologicalRedline.expected f).devActivityCompliant = .negated ↔
      f.isResourceDevOrEcoImpactingConstruction = .established ∧
      (f.observesRedlineStrictly = .negated ∨ f.causesEcoDamage = .established)) ∧
    ((art60EcologicalRedline.expected f).provincialSupervisionMet = .established ↔
      f.isProvincialGov = .established ∧ f.supervisesRedlineHumanActivityAndEvaluates = .established) ∧
    ((art60EcologicalRedline.expected f).provincialSupervisionMet = .negated ↔
      f.isProvincialGov = .negated ∨ f.supervisesRedlineHumanActivityAndEvaluates = .negated) := by
  simp [art60EcologicalRedline, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第61条：国家与设区的市级以上生态环境保护规划编制报批及三大核心内容要件。 -/
@[legal_model] structure Art61Facts where
  isNationalOrPrefectureCityAbovePlan : FactStatus
  alignedWithUpperPlan : FactStatus
  approvedByGovAndPublished : FactStatus
  coversPollutionEcoAndClimate : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art61EcoProtectionPlan : LegalModel (Art61Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 61) "3" "生态环境保护规划的内容应当包括污染防治、生态保护、应对气候变化的目标、任务、保障措施等。")
    "国家及设区的市级以上地方生态环境保护规划须依据上位规划编制、报国务院或本级人民政府批准并公布实施，且内容须涵盖污染防治、生态保护、应对气候变化三领域目标任务保障措施。"
    "县级人民政府不在第2款强制编制本行政区域生态环境保护规划的法定主体之列。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 61) "1" "国务院生态环境主管部门会同有关部门，根据国家发展规划编制国家生态环境保护规划，报国务院批准并公布实施。") "第61条第1款国家生态环境保护规划。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 61) "2" "设区的市级以上地方人民政府生态环境主管部门会同有关部门，根据国家生态环境保护规划的要求，编制本行政区域的生态环境保护规划，报本级人民政府批准并公布实施。") "第61条第2款设区的市级以上地方规划。"
    ])
    (fun f => fsAnd4 f.isNationalOrPrefectureCityAbovePlan f.alignedWithUpperPlan
      f.approvedByGovAndPublished f.coversPollutionEcoAndClimate)
    (externalFacts := ["规划编制层级、与上位规划衔接、报批公布情况以及三领域内容完备性"])

theorem art61_eco_protection_plan_full_spec (f : Art61Facts) :
    (art61EcoProtectionPlan.expected f = .established ↔
      f.isNationalOrPrefectureCityAbovePlan = .established ∧
      f.alignedWithUpperPlan = .established ∧
      f.approvedByGovAndPublished = .established ∧
      f.coversPollutionEcoAndClimate = .established) ∧
    (art61EcoProtectionPlan.expected f = .negated ↔
      f.isNationalOrPrefectureCityAbovePlan = .negated ∨
      f.alignedWithUpperPlan = .negated ∨
      f.approvedByGovAndPublished = .negated ∨
      f.coversPollutionEcoAndClimate = .negated) := by
  simp [art61EcoProtectionPlan, LegalModel.literal, fsAnd4_est, fsAnd4_neg]

/-- 第62条：未达国家生态环境质量标准重点区域限期达标规划与及时公布要件。 -/
@[legal_model] structure Art62Facts where
  isKeyRegionBasinOrSea : FactStatus
  meetsNationalEcoQualityStandard : FactStatus
  attainmentPlanAndImplDrafted : FactStatus
  timelyPublished : FactStatus
  deriving DecidableEq, Repr

/-- 第62条双输出：`(触发限期达标/改善规划法定义务, 编制且及时公布合规)`。 -/
@[legal_model] structure Art62Outcome where
  attainmentPlanRequired : FactStatus
  complianceMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art62AttainmentPlan : LegalModel (Art62Facts → Art62Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 62) "1"
      "未达到国家生态环境质量标准的重点区域、流域、海域的有关地方人民政府，应当依法编制限期达标规划、改善规划及其实施方案，并采取有效措施按期达标、改善生态环境质量。限期达标规划、改善规划及其实施方案应当及时公布。")
    "重点区域、流域、海域未达到国家生态环境质量标准的，触发有关地方人民政府编制限期达标/改善规划及实施方案并及时公布的强制义务。"
    "已达标区域不触发本条强制限期达标义务。"
    (fun f =>
      let req := f.isKeyRegionBasinOrSea.and f.meetsNationalEcoQualityStandard.not
      ⟨req, fsAnd3 req f.attainmentPlanAndImplDrafted f.timelyPublished⟩)
    (externalFacts := ["是否属重点区域/流域/海域", "是否达到国家生态环境质量标准", "是否编制实施方案并及时公布"])

theorem art62_attainment_plan_full_spec (f : Art62Facts) :
    ((art62AttainmentPlan.expected f).attainmentPlanRequired = .established ↔
      f.isKeyRegionBasinOrSea = .established ∧ f.meetsNationalEcoQualityStandard = .negated) ∧
    ((art62AttainmentPlan.expected f).attainmentPlanRequired = .negated ↔
      f.isKeyRegionBasinOrSea = .negated ∨ f.meetsNationalEcoQualityStandard = .established) ∧
    ((art62AttainmentPlan.expected f).complianceMet = .established ↔
      f.isKeyRegionBasinOrSea = .established ∧ f.meetsNationalEcoQualityStandard = .negated ∧
      f.attainmentPlanAndImplDrafted = .established ∧ f.timelyPublished = .established) ∧
    ((art62AttainmentPlan.expected f).complianceMet = .negated ↔
      f.isKeyRegionBasinOrSea = .negated ∨ f.meetsNationalEcoQualityStandard = .established ∨
      f.attainmentPlanAndImplDrafted = .negated ∨ f.timelyPublished = .negated) := by
  simp [art62AttainmentPlan, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    fs_and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff, and_assoc, or_assoc]

/-- 第63条：有关部门按实际需要编制生态环境领域规划要件。 -/
@[legal_model] structure Art63Facts where
  isCompetentSectoralDept : FactStatus
  withinStatutoryDuties : FactStatus
  actualNeedExists : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art63DepartmentalEcoPlanning : LegalModel (Art63Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 63) "1"
      "生态环境、发展改革、自然资源、住房城乡建设、水行政、农业农村、林业草原等有关部门，可以在各自职责范围内根据实际需要编制有关生态环境领域的规划。")
    "有关部门在各自职责范围内根据实际需要有权编制有关生态环境领域的规划；越权编制不受本条授权。"
    "属授权性“可以”条款，不强制无实际需要时编制。"
    (fun f => fsAnd3 f.isCompetentSectoralDept f.withinStatutoryDuties f.actualNeedExists)
    (externalFacts := ["部门主体、职责范围与实际规划需求"])

theorem art63_departmental_planning_full_spec (f : Art63Facts) :
    (art63DepartmentalEcoPlanning.expected f = .established ↔
      f.isCompetentSectoralDept = .established ∧
      f.withinStatutoryDuties = .established ∧
      f.actualNeedExists = .established) ∧
    (art63DepartmentalEcoPlanning.expected f = .negated ↔
      f.isCompetentSectoralDept = .negated ∨
      f.withinStatutoryDuties = .negated ∨
      f.actualNeedExists = .negated) := by
  simp [art63DepartmentalEcoPlanning, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-- 第64条：三类区域规划适用情形要件。 -/
@[legal_model] structure Art64Facts where
  isNationalDevPlanKeyRegion : FactStatus
  isCrossAdminContiguousLinkedRegion : FactStatus
  isMajorStrategicTaskRegion : FactStatus
  actualNeedExists : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art64RegionalEcoPlanning : LegalModel (Art64Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 64) "1"
      "国家可以根据实际需要，对国家发展规划确定的重点地区、跨行政区域且经济社会活动联系紧密的连片区域和承担重大战略任务的特定区域编制区域规划，指导区域生态环境保护和协调协同发展。")
    "符合三类法定区域之一且有实际需要的，国家可编制区域规划指导生态环境保护与协同发展。"
    "三类区域为析取关系，满足其一且具备实际需要即可。"
    (fun f => (fsOr3 f.isNationalDevPlanKeyRegion f.isCrossAdminContiguousLinkedRegion
      f.isMajorStrategicTaskRegion).and f.actualNeedExists)
    (externalFacts := ["目标区域是否属三类法定区域之一及是否存在实际需要"])

theorem art64_regional_planning_full_spec (f : Art64Facts) :
    (art64RegionalEcoPlanning.expected f = .established ↔
      (f.isNationalDevPlanKeyRegion = .established ∨
       f.isCrossAdminContiguousLinkedRegion = .established ∨
       f.isMajorStrategicTaskRegion = .established) ∧
      f.actualNeedExists = .established) ∧
    (art64RegionalEcoPlanning.expected f = .negated ↔
      (f.isNationalDevPlanKeyRegion = .negated ∧
       f.isCrossAdminContiguousLinkedRegion = .negated ∧
       f.isMajorStrategicTaskRegion = .negated) ∨
      f.actualNeedExists = .negated) := by
  simp [art64RegionalEcoPlanning, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fsOr3_est, fsOr3_neg]

/-- 第65条：生态环境领域规划编制征求意见与实施后监测评估双阶段要件。 -/
@[legal_model] structure Art65Facts where
  solicitedDeptsAndExpertsOpinions : FactStatus
  planImplemented : FactStatus
  postMonitoringAnalysisEvaluationConducted : FactStatus
  deriving DecidableEq, Repr

/-- 第65条双输出：`(编制阶段征求意见合规, 实施后监测分析与评估合规)`。 -/
@[legal_model] structure Art65Outcome where
  draftingConsultationMet : FactStatus
  postImplEvaluationMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art65PlanConsultationAndEval : LegalModel (Art65Facts → Art65Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 65) "1"
      "编制生态环境领域的规划，应当征求有关部门、专家等方面的意见；规划实施后，规划编制机关应当按照国家规定组织开展监测分析和评估。")
    "第65条分别设定编制前征求有关部门与专家意见义务，以及规划实施后按国家规定开展监测分析和评估义务。"
    "尚未实施的规划不触发后评估阶段义务。"
    (fun f => ⟨f.solicitedDeptsAndExpertsOpinions,
      f.planImplemented.not.or f.postMonitoringAnalysisEvaluationConducted⟩)
    (externalFacts := ["编制时是否征求部门与专家意见", "规划是否已实施及是否组织监测分析评估"])

theorem art65_plan_consultation_eval_full_spec (f : Art65Facts) :
    ((art65PlanConsultationAndEval.expected f).draftingConsultationMet = .established ↔
      f.solicitedDeptsAndExpertsOpinions = .established) ∧
    ((art65PlanConsultationAndEval.expected f).draftingConsultationMet = .negated ↔
      f.solicitedDeptsAndExpertsOpinions = .negated) ∧
    ((art65PlanConsultationAndEval.expected f).postImplEvaluationMet = .established ↔
      f.planImplemented = .negated ∨ f.postMonitoringAnalysisEvaluationConducted = .established) ∧
    ((art65PlanConsultationAndEval.expected f).postImplEvaluationMet = .negated ↔
      f.planImplemented = .established ∧ f.postMonitoringAnalysisEvaluationConducted = .negated) := by
  simp [art65PlanConsultationAndEval, LegalModel.literal, fs_or_eq_established_iff,
    fs_or_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第66条：设区的市级以上生态环境分区管控方案备案、公布先后顺序与国土空间规划衔接要件。 -/
@[legal_model] structure Art66Facts where
  isPrefectureCityOrAboveLocalGov : FactStatus
  filedWithSuperiorEcoDept : FactStatus
  publishedForImplementation : FactStatus
  filedBeforePublication : FactStatus
  alignedWithTerritorialSpatialPlan : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art66ZoningControlPlan : LegalModel (Art66Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 66) "2"
      "设区的市级以上地方人民政府根据本行政区域的生态环境状况，制定和调整生态环境分区管控方案，报上一级人民政府生态环境主管部门备案后公布实施。")
    "生态环境分区管控方案须由设区的市级以上地方人民政府制定调整、报上一级生态环境主管部门备案且备案先于公布实施，并与国土空间规划相衔接。"
    "须先完成向上一级生态环境主管部门备案而后公布实施；先公布再事后补备案不满足第2款“备案后公布实施”程序先后要求，先后顺序待查时保持 `.undetermined`。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 66) "1" "国家建立健全生态环境分区管控制度。") "第66条第1款制度总则。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 66) "3" "生态环境分区管控方案应当与国土空间规划相衔接。") "第66条第3款与国土空间规划衔接。"
    ])
    (fun f => fsAnd5 f.isPrefectureCityOrAboveLocalGov f.filedWithSuperiorEcoDept
      f.publishedForImplementation f.filedBeforePublication f.alignedWithTerritorialSpatialPlan)
    (externalFacts := ["制定主体是否为设区的市级以上地方政府", "是否已报上一级生态环境主管部门备案与公布实施", "备案是否先于公布实施完成（倒置为否、先后待查为待定）", "方案是否与国土空间规划相衔接"])

theorem art66_zoning_control_plan_full_spec (f : Art66Facts) :
    (art66ZoningControlPlan.expected f = .established ↔
      f.isPrefectureCityOrAboveLocalGov = .established ∧
      f.filedWithSuperiorEcoDept = .established ∧
      f.publishedForImplementation = .established ∧
      f.filedBeforePublication = .established ∧
      f.alignedWithTerritorialSpatialPlan = .established) ∧
    (art66ZoningControlPlan.expected f = .negated ↔
      f.isPrefectureCityOrAboveLocalGov = .negated ∨
      f.filedWithSuperiorEcoDept = .negated ∨
      f.publishedForImplementation = .negated ∨
      f.filedBeforePublication = .negated ∨
      f.alignedWithTerritorialSpatialPlan = .negated) := by
  simp [art66ZoningControlPlan, LegalModel.literal, fsAnd5_est, fsAnd5_neg]

/-- 第66条第2款“备案后公布实施”先后顺序三态定理：其余四项要件均成立时，
备案先于公布为 `.established`、先公布后备案倒置为 `.negated`、先后顺序待查为 `.undetermined`。 -/
theorem art66_filing_before_publication_order_spec (f : Art66Facts)
    (hgov : f.isPrefectureCityOrAboveLocalGov = .established)
    (hfiled : f.filedWithSuperiorEcoDept = .established)
    (hpub : f.publishedForImplementation = .established)
    (halign : f.alignedWithTerritorialSpatialPlan = .established) :
    (f.filedBeforePublication = .established → art66ZoningControlPlan.expected f = .established) ∧
    (f.filedBeforePublication = .negated → art66ZoningControlPlan.expected f = .negated) ∧
    (f.filedBeforePublication = .undetermined → art66ZoningControlPlan.expected f = .undetermined) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    simp [art66ZoningControlPlan, LegalModel.literal, fsAnd5, hgov, hfiled, hpub, halign, h, FactStatus.and]
  · intro h
    simp [art66ZoningControlPlan, LegalModel.literal, fsAnd5, hgov, hfiled, hpub, halign, h, FactStatus.and]
  · intro h
    simp [art66ZoningControlPlan, LegalModel.literal, fsAnd5, hgov, hfiled, hpub, halign, h, FactStatus.and]

/-- 第67条明列的三类生态环境管控单元。 -/
@[legal_model, legal_non_action] inductive ZoningControlUnit where
  | priorityProtection
  | keyControl
  | generalControl
  deriving DecidableEq, Repr

@[legal_model] def art67ControlUnits : LegalModel (List ZoningControlUnit) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 67) "1"
      "生态环境分区管控方案应当落实生态保护红线、环境质量底线、资源利用上线目标，划定优先保护、重点管控、一般管控单元，明确相应的生态环境准入清单。禁止违反生态环境准入清单规定进行生产建设活动。")
    "第67条要求分区管控方案落实“三线一单”并划定优先保护、重点管控、一般管控三类单元，绝对禁止违反生态环境准入清单的生产建设活动。"
    "具体准入清单按所属管控单元适用。"
    [.priorityProtection, .keyControl, .generalControl]

@[legal_model] def art67ControlUnitTerms : LegalModel.EnumerationMapping art67ControlUnits :=
  art67ControlUnits.mapAtoms [
    ("优先保护", .priorityProtection),
    ("重点管控", .keyControl),
    ("一般管控", .generalControl)
  ]

/-- 第67条：三线一单完备性与生产建设活动准入清单合规双轨要件。 -/
@[legal_model] structure Art67Facts where
  unit : ZoningControlUnit
  implementsThreeLinesAndAccessList : FactStatus
  isProductionOrConstructionActivity : FactStatus
  violatesAccessList : FactStatus
  deriving DecidableEq, Repr

/-- 第67条双输出：`(分区管控方案要素完备, 生产建设活动触发准入清单禁止)`。 -/
@[legal_model] structure Art67Outcome where
  zoningPlanSubstantivelyComplete : FactStatus
  activityProhibited : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art67AccessListProhibition : LegalModel (Art67Facts → Art67Outcome) :=
  art67ControlUnits.withExpected
    (fun f =>
      ⟨f.implementsThreeLinesAndAccessList,
       f.isProductionOrConstructionActivity.and f.violatesAccessList⟩)
    "分区管控方案须落实三线目标与准入清单；凡违反生态环境准入清单的生产建设活动均落入法定禁止。"
    "禁止条款不设例外豁免，违者责任依法律责任编处理。"

theorem art67_access_list_full_spec (f : Art67Facts) :
    ((art67AccessListProhibition.expected f).zoningPlanSubstantivelyComplete = .established ↔
      f.implementsThreeLinesAndAccessList = .established) ∧
    ((art67AccessListProhibition.expected f).zoningPlanSubstantivelyComplete = .negated ↔
      f.implementsThreeLinesAndAccessList = .negated) ∧
    ((art67AccessListProhibition.expected f).activityProhibited = .established ↔
      f.isProductionOrConstructionActivity = .established ∧ f.violatesAccessList = .established) ∧
    ((art67AccessListProhibition.expected f).activityProhibited = .negated ↔
      f.isProductionOrConstructionActivity = .negated ∨ f.violatesAccessList = .negated) := by
  simp [art67AccessListProhibition, LegalModel.withExpected, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

end CnLaw.Semantics.Ecology.EcologyCodeBook1.PlanningAndZoning
