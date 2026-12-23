import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Ecology.EcologyCodeBook1.Common

/-!
# 《中华人民共和国生态环境法典》第一编总则：生态环境影响评价一般规定与规划环评（第82至94条）

- **正式法名**：《中华人民共和国生态环境法典》（全国目录 `cn_07_001`）
- **版本与施行**：2026年3月12日通过，2026年8月15日施行；逐字核对固定镜像
  `lexifina/china-law@8cfb75cfc5/法律/生态环境法典`（第82至94条）。
- **已建模条款**：第五章第一节（第82至85条）与第二节（第86至94条），共13条，涵盖生态环境影响评价定义与温室气体环评、
  未依法环评禁止实施规划/禁止开工建设刚性门槛、客观公开公正原则、基础数据库与指标体系、
  综合类规划编写“篇章或者说明”及缺件不予审批、九类专项规划报送“报告书”与指导性规划回转第86条例外、
  国务院核定范围及省级决定县级规划环评、专项规划报告书三项必备内容、公众征求意见（含不予公开除外）与采纳说明、
  未附报告书不予审批、设区的市级以上政府审查小组与专家库随机抽取、
  **第93条审查修改与审批未采纳“生态环境影响报告书结论以及审查意见”之合取/析取双候选读法分歧证明**、
  以及重大影响规划实施后跟踪评价与改进措施。
-/

namespace CnLaw.Semantics.Ecology.EcologyCodeBook1.ImpactAssessmentGeneralAndPlan

open CnLaw CnLaw.Organization CnLaw.LegalModel CnLaw.Interpretation
open CnLaw.Semantics.Ecology.EcologyCodeBook1

/-! ## 第五章第一节 一般规定（第82至85条） -/

/-- 第82条：生态环境影响评价法定三环节与温室气体环评要件。 -/
@[legal_model] structure Art82Facts where
  analyzesPredictsEvaluatesImpact : FactStatus
  proposesPreventionMitigationMeasures : FactStatus
  conductsTrackingMonitoring : FactStatus
  includesGhgImpactPerStateCouncilRules : FactStatus
  deriving DecidableEq, Repr

/-- 第82条双输出：`(符合环评三环节法定定义, 落实温室气体排放环评要求)`。 -/
@[legal_model] structure Art82Outcome where
  eiaDefinitionMet : FactStatus
  ghgEiaAligned : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art82EiaDefinition : LegalModel (Art82Facts → Art82Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 82) "1"
      "本法所称生态环境影响评价，是指对规划和建设项目实施后可能造成的生态环境影响进行分析、预测和评估，提出预防或者减轻不良生态环境影响的对策和措施，进行跟踪监测的方法与制度。")
    "第82条第1款将分析预测评估、提出预防减轻对策措施及跟踪监测界定为环评三要素，第2款授权国务院生态环境主管部门规定温室气体排放环评办法与实施步骤。"
    "仅刻画法定制度外延，具体技术导则依国务院生态环境主管部门规定。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 82) "2" "国家加强温室气体排放的生态环境影响评价，具体办法和实施步骤由国务院生态环境主管部门规定。") "第82条第2款温室气体环评授权。"
    ])
    (fun f =>
      ⟨fsAnd3 f.analyzesPredictsEvaluatesImpact f.proposesPreventionMitigationMeasures
         f.conductsTrackingMonitoring,
       f.includesGhgImpactPerStateCouncilRules⟩)
    (externalFacts := ["是否完成分析预测评估、提出预防减轻措施、开展跟踪监测及温室气体环评落实事实"])

theorem art82_eia_definition_full_spec (f : Art82Facts) :
    ((art82EiaDefinition.expected f).eiaDefinitionMet = .established ↔
      f.analyzesPredictsEvaluatesImpact = .established ∧
      f.proposesPreventionMitigationMeasures = .established ∧
      f.conductsTrackingMonitoring = .established) ∧
    ((art82EiaDefinition.expected f).eiaDefinitionMet = .negated ↔
      f.analyzesPredictsEvaluatesImpact = .negated ∨
      f.proposesPreventionMitigationMeasures = .negated ∨
      f.conductsTrackingMonitoring = .negated) ∧
    ((art82EiaDefinition.expected f).ghgEiaAligned = .established ↔
      f.includesGhgImpactPerStateCouncilRules = .established) ∧
    ((art82EiaDefinition.expected f).ghgEiaAligned = .negated ↔
      f.includesGhgImpactPerStateCouncilRules = .negated) := by
  simp [art82EiaDefinition, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-- 第83条：未依法进行环评的规划禁止组织实施、建设项目禁止开工建设双刚性门槛要件。 -/
@[legal_model] structure Art83Facts where
  isDevUtilizationPlan : FactStatus
  planEiaCompletedLawfully : FactStatus
  isEcoImpactingProject : FactStatus
  projectEiaCompletedLawfully : FactStatus
  deriving DecidableEq, Repr

/-- 第83条双输出：`(开发利用规划禁止组织实施, 建设项目禁止开工建设)`。 -/
@[legal_model] structure Art83Outcome where
  planImplementationProhibited : FactStatus
  projectConstructionProhibited : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art83MandatoryEiaGate : LegalModel (Art83Facts → Art83Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 83) "2"
      "未依法进行生态环境影响评价的开发利用规划，不得组织实施；未依法进行生态环境影响评价的建设项目，不得开工建设。")
    "依法须环评的开发利用规划未完成环评的不得组织实施；对生态环境有影响的建设项目未依法完成环评的不得开工建设。"
    "环评已完成情况未查明时，禁令状态保持 `.undetermined`，绝不误放行或误禁行。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 83) "1" "编制有关开发利用规划，建设对生态环境有影响的项目，应当依法进行生态环境影响评价。") "第83条第1款依法环评义务。"
    ])
    (fun f =>
      ⟨f.isDevUtilizationPlan.and f.planEiaCompletedLawfully.not,
       f.isEcoImpactingProject.and f.projectEiaCompletedLawfully.not⟩)
    (externalFacts := ["是否属有关开发利用规划或有生态影响的建设项目", "是否已依法完成生态环境影响评价"])

theorem art83_mandatory_eia_gate_full_spec (f : Art83Facts) :
    ((art83MandatoryEiaGate.expected f).planImplementationProhibited = .established ↔
      f.isDevUtilizationPlan = .established ∧ f.planEiaCompletedLawfully = .negated) ∧
    ((art83MandatoryEiaGate.expected f).planImplementationProhibited = .negated ↔
      f.isDevUtilizationPlan = .negated ∨ f.planEiaCompletedLawfully = .established) ∧
    ((art83MandatoryEiaGate.expected f).projectConstructionProhibited = .established ↔
      f.isEcoImpactingProject = .established ∧ f.projectEiaCompletedLawfully = .negated) ∧
    ((art83MandatoryEiaGate.expected f).projectConstructionProhibited = .negated ↔
      f.isEcoImpactingProject = .negated ∨ f.projectEiaCompletedLawfully = .established) := by
  simp [art83MandatoryEiaGate, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第84条：第1款个案环评客观公开公正与生态系统综合考量要件、第2款国家鼓励多方依法参与要件（分款独立输入）。 -/
@[legal_model] structure Art84Facts where
  objectiveOpenFair : FactStatus
  considersFactorsAndEcosystemComprehensively : FactStatus
  stateEncouragesUnitExpertPublicParticipation : FactStatus
  deriving DecidableEq, Repr

/-- 第84条双款分立输出：`(第1款个案环评工作符合客观公开公正及生态系统综合考量要求, 第2款国家鼓励有关单位、专家和公众依法参与状态)`。 -/
@[legal_model] structure Art84Outcome where
  eiaSubstantivePrinciplesMet : FactStatus
  stateEncouragementParticipationActive : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art84EiaPrinciples : LegalModel (Art84Facts → Art84Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 84) "1"
      "生态环境影响评价应当客观、公开、公正，综合考虑规划或者建设项目实施后对各种生态环境因素及其所构成的生态系统可能造成的影响，为决策提供科学依据。")
    "第84条两款主体与规范强度有别：第1款规定个案环评须客观、公开、公正并综合考量各生态环境因素及其生态系统影响；第2款系国家层面鼓励有关单位、专家和公众依法参与的倡导性规定，二者分立判定，不以第2款国家倡导状态否定第1款个案环评合规。"
    "规划与建设项目的强制性公众征求意见程序仍分别由第90条、第101条及第103条独立规制。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 84) "2" "国家鼓励有关单位、专家和公众依法参与生态环境影响评价。") "第84条第2款国家鼓励有关单位、专家和公众依法参与的倡导性规定。"
    ])
    (fun f =>
      ⟨f.objectiveOpenFair.and f.considersFactorsAndEcosystemComprehensively,
       f.stateEncouragesUnitExpertPublicParticipation⟩)
    (externalFacts := ["第1款：个案环评是否客观公开公正、是否综合考虑各种生态环境因素及其生态系统影响", "第2款：国家是否采取政策措施鼓励有关单位、专家和公众依法参与生态环境影响评价（国家主体倡导，不影响第1款个案判定）"])

theorem art84_eia_principles_full_spec (f : Art84Facts) :
    ((art84EiaPrinciples.expected f).eiaSubstantivePrinciplesMet = .established ↔
      f.objectiveOpenFair = .established ∧
      f.considersFactorsAndEcosystemComprehensively = .established) ∧
    ((art84EiaPrinciples.expected f).eiaSubstantivePrinciplesMet = .negated ↔
      f.objectiveOpenFair = .negated ∨
      f.considersFactorsAndEcosystemComprehensively = .negated) ∧
    ((art84EiaPrinciples.expected f).stateEncouragementParticipationActive = .established ↔
      f.stateEncouragesUnitExpertPublicParticipation = .established) ∧
    ((art84EiaPrinciples.expected f).stateEncouragementParticipationActive = .negated ↔
      f.stateEncouragesUnitExpertPublicParticipation = .negated) := by
  simp [art84EiaPrinciples, LegalModel.literal, fs_and_eq_established_iff, fs_and_eq_negated_iff]

/-- 第84条分款独立性定理：第2款国家鼓励参与事实为否或未查明均不改变第1款个案环评实质原则判定。 -/
theorem art84_para1_independent_of_para2 (a b s : FactStatus) :
    (art84EiaPrinciples.expected ⟨a, b, s⟩).eiaSubstantivePrinciplesMet =
      (art84EiaPrinciples.expected ⟨a, b, .established⟩).eiaSubstantivePrinciplesMet ∧
    (art84EiaPrinciples.expected ⟨a, b, .negated⟩).eiaSubstantivePrinciplesMet = a.and b ∧
    (art84EiaPrinciples.expected ⟨a, b, .undetermined⟩).eiaSubstantivePrinciplesMet = a.and b := by
  simp [art84EiaPrinciples, LegalModel.literal]

/-- 第85条：环评基础数据库、评价指标体系与信息共享制度要件。 -/
@[legal_model] structure Art85Facts where
  databaseAndIndicatorsBuiltByStateCouncilEcoDept : FactStatus
  infoSharingSystemInPlace : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art85EiaInfrastructure : LegalModel (Art85Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 85) "2" "国务院生态环境主管部门会同有关部门组织建立健全生态环境影响评价的基础数据库和评价指标体系。")
    "国务院生态环境主管部门会同有关部门负责建立健全环评基础数据库与评价指标体系，并配套环评信息共享制度。"
    "属国家环评基础能力保障规范。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 85) "1" "国家加强生态环境影响评价的基础数据库和评价指标体系建设，鼓励、支持对生态环境影响评价的方法、技术规范进行科学研究，建立必要的生态环境影响评价信息共享制度，提高生态环境影响评价的科学性。") "第85条第1款环评科研与信息共享要求。"
    ])
    (fun f => f.databaseAndIndicatorsBuiltByStateCouncilEcoDept.and f.infoSharingSystemInPlace)
    (externalFacts := ["基础数据库、评价指标体系与环评信息共享制度建设事实"])

theorem art85_eia_infrastructure_full_spec (f : Art85Facts) :
    (art85EiaInfrastructure.expected f = .established ↔
      f.databaseAndIndicatorsBuiltByStateCouncilEcoDept = .established ∧
      f.infoSharingSystemInPlace = .established) ∧
    (art85EiaInfrastructure.expected f = .negated ↔
      f.databaseAndIndicatorsBuiltByStateCouncilEcoDept = .negated ∨
      f.infoSharingSystemInPlace = .negated) := by
  simp [art85EiaInfrastructure, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-! ## 第五章第二节 规划的生态环境影响评价（第86至94条） -/

/-- 第86条：综合规划（国土空间规划及区域/流域/海域建设开发利用规划）篇章或说明要件。 -/
@[legal_model] structure Art86Facts where
  isStateCouncilDeptOrPrefectureCityAbove : FactStatus
  isComprehensiveSpatialOrRegionalBasinSeaPlan : FactStatus
  hasEcoImpactChapterOrExplanation : FactStatus
  includesAnalysisMeasuresAndSubmittedWithDraft : FactStatus
  deriving DecidableEq, Repr

/-- 第86条双输出：`(须编写环评篇章或说明且达标可报批, 审批机关应当不予审批)`。 -/
@[legal_model] structure Art86Outcome where
  chapterOrExplanationReady : FactStatus
  mustRefuseApproval : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art86ComprehensivePlanEia : LegalModel (Art86Facts → Art86Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 86) "1"
      "国务院有关部门、设区的市级以上地方人民政府及其有关部门，对其组织编制的国土空间规划，区域、流域、海域的建设、开发利用规划，应当在规划编制过程中组织进行生态环境影响评价，编写该规划有关生态环境影响的篇章或者说明。")
    "国务院有关部门与设区的市级以上地方政府及其部门编制国土空间规划及区域/流域/海域建设开发利用规划时，须编写包含分析预测评估与对策措施的篇章或说明并一并报送；未编写篇章或说明的，审批机关必须不予审批。"
    "县级人民政府编制的规划须另查第88条第2款省级规定。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 86) "2" "规划有关生态环境影响的篇章或者说明，应当对规划实施后可能造成的生态环境影响作出分析、预测和评估，提出预防或者减轻不良生态环境影响的对策和措施，作为规划草案的组成部分一并报送规划审批机关。") "第86条第2款篇章或说明内容及一并报送要求。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 86) "3" "未编写有关生态环境影响的篇章或者说明的规划草案，审批机关不予审批。") "第86条第3款缺件不予审批刚性后果。"
    ])
    (fun f =>
      let covered := f.isStateCouncilDeptOrPrefectureCityAbove.and f.isComprehensiveSpatialOrRegionalBasinSeaPlan
      ⟨fsAnd3 covered f.hasEcoImpactChapterOrExplanation f.includesAnalysisMeasuresAndSubmittedWithDraft,
       covered.and f.hasEcoImpactChapterOrExplanation.not⟩)
    (externalFacts := ["编制主体层级与规划类型", "是否编写环评篇章或说明及其内容与一并报送情况"])

theorem art86_comprehensive_plan_eia_full_spec (f : Art86Facts) :
    ((art86ComprehensivePlanEia.expected f).chapterOrExplanationReady = .established ↔
      f.isStateCouncilDeptOrPrefectureCityAbove = .established ∧
      f.isComprehensiveSpatialOrRegionalBasinSeaPlan = .established ∧
      f.hasEcoImpactChapterOrExplanation = .established ∧
      f.includesAnalysisMeasuresAndSubmittedWithDraft = .established) ∧
    ((art86ComprehensivePlanEia.expected f).chapterOrExplanationReady = .negated ↔
      f.isStateCouncilDeptOrPrefectureCityAbove = .negated ∨
      f.isComprehensiveSpatialOrRegionalBasinSeaPlan = .negated ∨
      f.hasEcoImpactChapterOrExplanation = .negated ∨
      f.includesAnalysisMeasuresAndSubmittedWithDraft = .negated) ∧
    ((art86ComprehensivePlanEia.expected f).mustRefuseApproval = .established ↔
      f.isStateCouncilDeptOrPrefectureCityAbove = .established ∧
      f.isComprehensiveSpatialOrRegionalBasinSeaPlan = .established ∧
      f.hasEcoImpactChapterOrExplanation = .negated) ∧
    ((art86ComprehensivePlanEia.expected f).mustRefuseApproval = .negated ↔
      f.isStateCouncilDeptOrPrefectureCityAbove = .negated ∨
      f.isComprehensiveSpatialOrRegionalBasinSeaPlan = .negated ∨
      f.hasEcoImpactChapterOrExplanation = .established) := by
  simp [art86ComprehensivePlanEia, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    fs_and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff, and_assoc, or_assoc]

/-- 第87条第1款明列的九类专项规划领域。 -/
@[legal_model, legal_non_action] inductive SpecialPlanSector where
  | industry | agriculture | forestry | energy | waterConservancy
  | transport | urbanAndIndustrialPark | tourism | naturalResourceDev
  deriving DecidableEq, Repr

@[legal_model] def art87SpecialPlanSectors : LegalModel (List SpecialPlanSector) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 87) "1"
      "国务院有关部门、设区的市级以上地方人民政府及其有关部门，对其组织编制的工业、农业、林业、能源、水利、交通、城市和产业园区建设、旅游、自然资源开发的有关专项规划，应当在规划编制过程中组织进行生态环境影响评价，并向审批该专项规划的机关提出生态环境影响报告书。")
    "第87条第1款明列九类须提出生态环境影响报告书的专项规划领域；第2款对其中“指导性规划”改按第86条编写篇章或说明。"
    "具体规划范围清单仍受第88条第1款国务院批准目录约束。"
    [.industry, .agriculture, .forestry, .energy, .waterConservancy,
     .transport, .urbanAndIndustrialPark, .tourism, .naturalResourceDev]

@[legal_model] def art87SpecialPlanSectorTerms :
    LegalModel.EnumerationMapping art87SpecialPlanSectors :=
  art87SpecialPlanSectors.mapAtoms [
    ("工业", .industry),
    ("农业", .agriculture),
    ("林业", .forestry),
    ("能源", .energy),
    ("水利", .waterConservancy),
    ("交通", .transport),
    ("城市和产业园区建设", .urbanAndIndustrialPark),
    ("旅游", .tourism),
    ("自然资源开发", .naturalResourceDev)
  ]

/-- 第87条：专项规划提交报告书 vs 指导性规划回转第86条（篇章或说明）分流要件。 -/
@[legal_model] structure Art87Facts where
  sector : SpecialPlanSector
  isStateCouncilDeptOrPrefectureCityAbove : FactStatus
  isRelevantSpecialPlanInScope : FactStatus
  isGuidingPlan : FactStatus
  deriving DecidableEq, Repr

/-- 第87条双轨分流输出：`(应当提出生态环境影响报告书, 应当依第86条编写篇章或者说明)`。 -/
@[legal_model] structure Art87Outcome where
  requiresEiaReportBook : FactStatus
  redirectsToArt86ChapterOrExplanation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art87SpecialPlanTrack : LegalModel (Art87Facts → Art87Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 87) "2" "前款所列专项规划中的指导性规划，依照本法第八十六条规定进行生态环境影响评价。")
    "九类专项规划中非指导性规划须提交生态环境影响报告书（第1款），而其中的指导性规划转依第86条编写篇章或说明（第2款），两轨互斥分流。"
    "规划是否属“指导性规划”未查明时，两轨输出均保持 `.undetermined`。"
    (supporting := [.related art87SpecialPlanSectors.reading.source "第87条第1款九类专项规划提出报告书要求。"])
    (fun f =>
      let covered := f.isStateCouncilDeptOrPrefectureCityAbove.and f.isRelevantSpecialPlanInScope
      ⟨covered.and f.isGuidingPlan.not, covered.and f.isGuidingPlan⟩)
    (externalFacts := ["编制机关层级、是否属第87条专项规划范围以及是否属指导性规划"])

theorem art87_special_plan_track_full_spec (f : Art87Facts) :
    ((art87SpecialPlanTrack.expected f).requiresEiaReportBook = .established ↔
      f.isStateCouncilDeptOrPrefectureCityAbove = .established ∧
      f.isRelevantSpecialPlanInScope = .established ∧
      f.isGuidingPlan = .negated) ∧
    ((art87SpecialPlanTrack.expected f).requiresEiaReportBook = .negated ↔
      f.isStateCouncilDeptOrPrefectureCityAbove = .negated ∨
      f.isRelevantSpecialPlanInScope = .negated ∨
      f.isGuidingPlan = .established) ∧
    ((art87SpecialPlanTrack.expected f).redirectsToArt86ChapterOrExplanation = .established ↔
      f.isStateCouncilDeptOrPrefectureCityAbove = .established ∧
      f.isRelevantSpecialPlanInScope = .established ∧
      f.isGuidingPlan = .established) ∧
    ((art87SpecialPlanTrack.expected f).redirectsToArt86ChapterOrExplanation = .negated ↔
      f.isStateCouncilDeptOrPrefectureCityAbove = .negated ∨
      f.isRelevantSpecialPlanInScope = .negated ∨
      f.isGuidingPlan = .negated) := by
  simp [art87SpecialPlanTrack, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff,
    and_assoc, or_assoc]

/-- 第88条：国务院核定具体规划范围与省级要求县级规划环评要件。 -/
@[legal_model] structure Art88Facts where
  planScopeApprovedByStateCouncil : FactStatus
  isCountyLevelGovPlan : FactStatus
  provincialGovRequiresCountyPlanEia : FactStatus
  deriving DecidableEq, Repr

/-- 第88条双输出：`(第86/87条规划范围已获国务院批准, 县级人民政府规划触发省级规定环评义务)`。 -/
@[legal_model] structure Art88Outcome where
  nationalScopeValid : FactStatus
  countyPlanEiaRequired : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art88PlanScopeAndCountyRule : LegalModel (Art88Facts → Art88Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 88) "2"
      "省、自治区、直辖市人民政府可以根据本地实际情况，要求对本辖区的县级人民政府编制的规划进行生态环境影响评价。具体办法由省、自治区、直辖市参照本节规定制定。")
    "第86、87条具体范围须由国务院生态环境主管部门会同有关部门规定并报国务院批准；县级人民政府规划仅在省级人民政府根据本地实际作出要求时方负有规划环评义务。"
    "无省级专门要求时，县级规划不自动落入第86、87条义务。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 88) "1" "依照本法第八十六条、第八十七条规定进行生态环境影响评价的规划的具体范围，由国务院生态环境主管部门会同有关部门规定，报国务院批准。") "第88条第1款国务院批准规划环评具体范围。"
    ])
    (fun f => ⟨f.planScopeApprovedByStateCouncil,
      f.isCountyLevelGovPlan.and f.provincialGovRequiresCountyPlanEia⟩)
    (externalFacts := ["规划环评具体范围是否报国务院批准", "是否属县级规划及省级政府是否要求环评"])

theorem art88_scope_county_rule_full_spec (f : Art88Facts) :
    ((art88PlanScopeAndCountyRule.expected f).nationalScopeValid = .established ↔
      f.planScopeApprovedByStateCouncil = .established) ∧
    ((art88PlanScopeAndCountyRule.expected f).nationalScopeValid = .negated ↔
      f.planScopeApprovedByStateCouncil = .negated) ∧
    ((art88PlanScopeAndCountyRule.expected f).countyPlanEiaRequired = .established ↔
      f.isCountyLevelGovPlan = .established ∧ f.provincialGovRequiresCountyPlanEia = .established) ∧
    ((art88PlanScopeAndCountyRule.expected f).countyPlanEiaRequired = .negated ↔
      f.isCountyLevelGovPlan = .negated ∨ f.provincialGovRequiresCountyPlanEia = .negated) := by
  simp [art88PlanScopeAndCountyRule, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第89条明列的专项规划生态环境影响报告书三项法定必备内容。 -/
@[legal_model, legal_non_action] inductive SpecialPlanReportItem where
  | impactAnalysisPredictionEval
  | preventionMitigationMeasures
  | eiaConclusion
  deriving DecidableEq, Repr

@[legal_model] def art89ReportItems : LegalModel (List SpecialPlanReportItem) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 89) "1" "专项规划的生态环境影响报告书应当包括下列内容：")
    "专项规划生态环境影响报告书须完备包含影响分析预测评估、预防减轻不良影响对策措施与环评结论三项内容。"
    "缺任一项内容均不满足第89条法定形式完备性。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 89) "1.1" "（一）实施该规划对生态环境可能造成影响的分析、预测和评估；") "第89条第1项。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 89) "1.2" "（二）预防或者减轻不良生态环境影响的对策和措施；") "第89条第2项。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 89) "1.3" "（三）生态环境影响评价的结论。") "第89条第3项。"
    ])
    [.impactAnalysisPredictionEval, .preventionMitigationMeasures, .eiaConclusion]

@[legal_model] def art89ReportItemTerms : LegalModel.EnumerationMapping art89ReportItems :=
  art89ReportItems.mapAtoms [
    ("实施该规划对生态环境可能造成影响的分析、预测和评估", .impactAnalysisPredictionEval),
    ("预防或者减轻不良生态环境影响的对策和措施", .preventionMitigationMeasures),
    ("生态环境影响评价的结论", .eiaConclusion)
  ]

/-- 第89条：专项规划报告书三项内容完备性核对要件。 -/
@[legal_model] structure Art89Facts where
  hasAnalysisPredictionEval : FactStatus
  hasPreventionMitigationMeasures : FactStatus
  hasEiaConclusion : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art89SpecialPlanReportContents : LegalModel (Art89Facts → FactStatus) :=
  art89ReportItems.withExpected
    (fun f => fsAnd3 f.hasAnalysisPredictionEval f.hasPreventionMitigationMeasures f.hasEiaConclusion)
    "三项法定内容同时齐备时专项规划报告书内容完备。"
    "不替代专家审查小组对内容科学性的实质评价。"

theorem art89_report_contents_full_spec (f : Art89Facts) :
    (art89SpecialPlanReportContents.expected f = .established ↔
      f.hasAnalysisPredictionEval = .established ∧
      f.hasPreventionMitigationMeasures = .established ∧
      f.hasEiaConclusion = .established) ∧
    (art89SpecialPlanReportContents.expected f = .negated ↔
      f.hasAnalysisPredictionEval = .negated ∨
      f.hasPreventionMitigationMeasures = .negated ∨
      f.hasEiaConclusion = .negated) := by
  simp [art89SpecialPlanReportContents, LegalModel.withExpected, fsAnd3_est, fsAnd3_neg]

/-- 第90条：专项规划报批前公众征求意见（含不予公开除外）与附具采纳说明要件。 -/
@[legal_model] structure Art90Facts where
  mayCauseAdverseEcoImpact : FactStatus
  directlyInvolvesPublicEcoRights : FactStatus
  exemptFromPublicDisclosureByState : FactStatus
  consultedBeforeSubmission : FactStatus
  attachedAdoptionExplanation : FactStatus
  deriving DecidableEq, Repr

/-- 第90条双输出：`(触发报批前公开征求意见义务, 征求意见与附具采纳说明程序合规)`。 -/
@[legal_model] structure Art90Outcome where
  publicConsultationRequired : FactStatus
  consultationAndExplanationMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art90SpecialPlanPublicConsultation : LegalModel (Art90Facts → Art90Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 90) "1"
      "专项规划的编制机关对可能造成不良生态环境影响并直接涉及公众生态环境权益的规划，应当在该规划草案报送审批前，举行论证会、听证会，或者采取其他形式，征求有关单位、专家和公众对生态环境影响报告书草案的意见。但是，国家规定不予公开的情形除外。")
    "仅当专项规划同时可能造成不良生态环境影响、直接涉及公众生态环境权益且不属国家规定不予公开情形时，触发报送审批前公开征求意见并附具意见采纳或不采纳说明的义务。"
    "国家规定不予公开的情形构成明文但书豁免。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 90) "2" "编制机关应当认真考虑有关单位、专家和公众对生态环境影响报告书草案的意见，并在报送审查的生态环境影响报告书中附具对意见采纳或者不采纳的说明。") "第90条第2款认真考虑并附具采纳或不采纳说明。"
    ])
    (fun f =>
      let req := fsAnd3 f.mayCauseAdverseEcoImpact f.directlyInvolvesPublicEcoRights
        f.exemptFromPublicDisclosureByState.not
      ⟨req, req.not.or (f.consultedBeforeSubmission.and f.attachedAdoptionExplanation)⟩)
    (externalFacts := ["是否可能造成不良生态影响并直接涉及公众生态环境权益", "是否属国家规定不予公开情形", "报批前征求意见及附具说明事实"])

theorem art90_public_consultation_full_spec (f : Art90Facts) :
    ((art90SpecialPlanPublicConsultation.expected f).publicConsultationRequired = .established ↔
      f.mayCauseAdverseEcoImpact = .established ∧
      f.directlyInvolvesPublicEcoRights = .established ∧
      f.exemptFromPublicDisclosureByState = .negated) ∧
    ((art90SpecialPlanPublicConsultation.expected f).publicConsultationRequired = .negated ↔
      f.mayCauseAdverseEcoImpact = .negated ∨
      f.directlyInvolvesPublicEcoRights = .negated ∨
      f.exemptFromPublicDisclosureByState = .established) ∧
    ((art90SpecialPlanPublicConsultation.expected f).consultationAndExplanationMet = .established ↔
      (f.mayCauseAdverseEcoImpact = .negated ∨
       f.directlyInvolvesPublicEcoRights = .negated ∨
       f.exemptFromPublicDisclosureByState = .established) ∨
      (f.consultedBeforeSubmission = .established ∧ f.attachedAdoptionExplanation = .established)) ∧
    ((art90SpecialPlanPublicConsultation.expected f).consultationAndExplanationMet = .negated ↔
      (f.mayCauseAdverseEcoImpact = .established ∧
       f.directlyInvolvesPublicEcoRights = .established ∧
       f.exemptFromPublicDisclosureByState = .negated) ∧
      (f.consultedBeforeSubmission = .negated ∨ f.attachedAdoptionExplanation = .negated)) := by
  simp [art90SpecialPlanPublicConsultation, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    fs_and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第91条：专项规划报批未附送报告书不予审批刚性门槛要件。 -/
@[legal_model] structure Art91Facts where
  isSpecialPlanRequiringReport : FactStatus
  eiaReportAttachedWithDraft : FactStatus
  deriving DecidableEq, Repr

/-- 第91条双输出：`(可进入审批程序, 审批机关应当不予审批)`。 -/
@[legal_model] structure Art91Outcome where
  eligibleForApprovalReview : FactStatus
  mustRefuseApproval : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art91ReportAttachmentGate : LegalModel (Art91Facts → Art91Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 91) "1"
      "专项规划的编制机关在报批规划草案时，应当将生态环境影响报告书一并附送审批机关审查；未附送生态环境影响报告书的，审批机关不予审批。")
    "须编制报告书的专项规划未一并附送生态环境影响报告书的，审批机关必须不予审批。"
    "缺件时审批机关无自由裁量放行空间。"
    (fun f => ⟨f.isSpecialPlanRequiringReport.and f.eiaReportAttachedWithDraft,
      f.isSpecialPlanRequiringReport.and f.eiaReportAttachedWithDraft.not⟩)
    (externalFacts := ["是否属须报送报告书的专项规划", "报批时是否一并附送生态环境影响报告书"])

theorem art91_report_attachment_full_spec (f : Art91Facts) :
    ((art91ReportAttachmentGate.expected f).eligibleForApprovalReview = .established ↔
      f.isSpecialPlanRequiringReport = .established ∧ f.eiaReportAttachedWithDraft = .established) ∧
    ((art91ReportAttachmentGate.expected f).eligibleForApprovalReview = .negated ↔
      f.isSpecialPlanRequiringReport = .negated ∨ f.eiaReportAttachedWithDraft = .negated) ∧
    ((art91ReportAttachmentGate.expected f).mustRefuseApproval = .established ↔
      f.isSpecialPlanRequiringReport = .established ∧ f.eiaReportAttachedWithDraft = .negated) ∧
    ((art91ReportAttachmentGate.expected f).mustRefuseApproval = .negated ↔
      f.isSpecialPlanRequiringReport = .negated ∨ f.eiaReportAttachedWithDraft = .established) := by
  simp [art91ReportAttachmentGate, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第92条：专项规划审查小组召集、专家库随机抽取与书面审查意见程序要件。 -/
@[legal_model] structure Art92Facts where
  isPrefectureCityAboveGovApproving : FactStatus
  convenedByEcoDeptWithDeptsAndExperts : FactStatus
  expertsRandomlyDrawnFromDesignatedPool : FactStatus
  writtenReviewOpinionIssuedBeforeDecision : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art92SpecialPlanReviewPanel : LegalModel (Art92Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 92) "1"
      "设区的市级以上人民政府在审批专项规划草案、作出决策前，应当先由其生态环境主管部门召集有关部门代表和专家组成审查小组，对生态环境影响报告书进行审查，并提出书面审查意见。")
    "设区的市级以上人民政府审批专项规划前，须先由其生态环境主管部门召集有关部门代表与自国务院规定专家库随机抽取的专家组成审查小组，并出具书面审查意见。"
    "省级以上人民政府有关部门审批的专项规划审查办法依第3款另由国务院生态环境主管部门会同有关部门制定。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 92) "2" "参加前款规定的审查小组的专家，应当从按照国务院生态环境主管部门规定设立的专家库内相关专业的专家名单中，以随机抽取的方式确定。") "第92条第2款专家随机抽取刚性要求。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 92) "3" "由省级以上人民政府有关部门负责审批的专项规划，其生态环境影响报告书的审查办法，由国务院生态环境主管部门会同有关部门制定。") "第92条第3款省级以上部门审批规划审查办法授权。"
    ])
    (fun f => fsAnd4 f.isPrefectureCityAboveGovApproving f.convenedByEcoDeptWithDeptsAndExperts
      f.expertsRandomlyDrawnFromDesignatedPool f.writtenReviewOpinionIssuedBeforeDecision)
    (externalFacts := ["审批机关层级", "审查小组召集主体、专家是否从规定专家库随机抽取及是否于决策前出具书面意见"])

theorem art92_review_panel_full_spec (f : Art92Facts) :
    (art92SpecialPlanReviewPanel.expected f = .established ↔
      f.isPrefectureCityAboveGovApproving = .established ∧
      f.convenedByEcoDeptWithDeptsAndExperts = .established ∧
      f.expertsRandomlyDrawnFromDesignatedPool = .established ∧
      f.writtenReviewOpinionIssuedBeforeDecision = .established) ∧
    (art92SpecialPlanReviewPanel.expected f = .negated ↔
      f.isPrefectureCityAboveGovApproving = .negated ∨
      f.convenedByEcoDeptWithDeptsAndExperts = .negated ∨
      f.expertsRandomlyDrawnFromDesignatedPool = .negated ∨
      f.writtenReviewOpinionIssuedBeforeDecision = .negated) := by
  simp [art92SpecialPlanReviewPanel, LegalModel.literal, fsAnd4_est, fsAnd4_neg]

/-! ### 第93条：专项规划修改完善、重要决策依据及第3款未采纳“报告书结论以及审查意见”双候选读法 -/

/-- 第93条：第1款编制机关修改说明、第2款审批机关将结论及审查意见分别作为决策重要依据、以及第3款审批采纳与未采纳说明存档要件。 -/
@[legal_model] structure Art93Facts where
  panelProposedModifications : FactStatus
  draftRevisedAndAdoptionExplained : FactStatus
  reportConclusionUsedAsImportantBasis : FactStatus
  reviewOpinionUsedAsImportantBasis : FactStatus
  adoptedReportConclusion : FactStatus
  adoptedReviewOpinion : FactStatus
  nonAdoptionExplainedAndArchived : FactStatus
  deriving DecidableEq, Repr

/-- 第93条第1款与第2款基础合规输出：`(第1款编制机关修改及采纳说明合规, 第2款审批将报告书结论及审查意见均作为决策重要依据)`。 -/
@[legal_model] structure Art93Outcome where
  draftingModificationMet : FactStatus
  importantDecisionBasisMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art93ReviewAdoptionDuty : LegalModel (Art93Facts → Art93Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 93) "1"
      "审查小组提出修改意见的，专项规划的编制机关应当根据生态环境影响报告书结论和审查意见对规划草案进行修改完善，并对生态环境影响报告书结论和审查意见的采纳情况作出说明；不采纳的，应当说明理由。")
    "第93条第1款要求审查小组提出修改意见时编制机关修改草案并说明采纳情况（不采纳须说明理由）；第2款要求审批时将报告书结论及审查意见均作为决策的重要依据，该依据义务独立于第3款最终是否实际采纳。"
    "审批机关认真权衡两项材料作为重要依据后决定不采纳其一并依法说明存档，仍可满足第2款；第3款“未采纳生态环境影响报告书结论以及审查意见的”触发说明存档义务之两种待核读法由下方双候选解释显性并列。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 93) "2" "设区的市级以上人民政府或者省级以上人民政府有关部门在审批专项规划草案时，应当将生态环境影响报告书结论以及审查意见作为决策的重要依据。") "第93条第2款重要决策依据要求。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 93) "3" "在审批中未采纳生态环境影响报告书结论以及审查意见的，应当作出说明，并存档备查。") "第93条第3款未采纳说明并存档备查义务。"
    ])
    (fun f =>
      ⟨f.panelProposedModifications.not.or f.draftRevisedAndAdoptionExplained,
       f.reportConclusionUsedAsImportantBasis.and f.reviewOpinionUsedAsImportantBasis⟩)
    (externalFacts := ["审查小组是否提出修改意见", "编制机关修改与说明情况", "审批机关是否将报告书结论及审查意见分别作为决策重要依据", "审批机关对报告书结论及审查意见的实际采纳情况（供第3款使用）"])

theorem art93_review_adoption_full_spec (f : Art93Facts) :
    ((art93ReviewAdoptionDuty.expected f).draftingModificationMet = .established ↔
      f.panelProposedModifications = .negated ∨ f.draftRevisedAndAdoptionExplained = .established) ∧
    ((art93ReviewAdoptionDuty.expected f).draftingModificationMet = .negated ↔
      f.panelProposedModifications = .established ∧ f.draftRevisedAndAdoptionExplained = .negated) ∧
    ((art93ReviewAdoptionDuty.expected f).importantDecisionBasisMet = .established ↔
      f.reportConclusionUsedAsImportantBasis = .established ∧
      f.reviewOpinionUsedAsImportantBasis = .established) ∧
    ((art93ReviewAdoptionDuty.expected f).importantDecisionBasisMet = .negated ↔
      f.reportConclusionUsedAsImportantBasis = .negated ∨
      f.reviewOpinionUsedAsImportantBasis = .negated) := by
  simp [art93ReviewAdoptionDuty, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第93条第2款与第3款分离定理：改变报告书结论或审查意见的实际采纳结果，不改变第2款“作为决策重要依据”的合规判定。 -/
theorem art93_basis_independent_of_adoption
    (pm dr rb ob a1 a2 b1 b2 e1 e2 : FactStatus) :
    (art93ReviewAdoptionDuty.expected ⟨pm, dr, rb, ob, a1, b1, e1⟩).importantDecisionBasisMet =
    (art93ReviewAdoptionDuty.expected ⟨pm, dr, rb, ob, a2, b2, e2⟩).importantDecisionBasisMet := by
  rfl

/-- 第93条第3款“未采纳生态环境影响报告书结论以及审查意见的”双候选触发读法并行输出。 -/
@[legal_auxiliary "第93条第3款双候选触发读法并行结果结构"]
structure Art93DualNonAdoptionResult where
  triggeredIfEitherRejected : FactStatus
  triggeredOnlyIfBothRejected : FactStatus
  deriving DecidableEq, Repr

/-- 第93条第3款双候选读法并行评估模型（不自动选边，交法学复核）。 -/
@[legal_model] def art93NonAdoptionDualEval :
    LegalModel (Art93Facts → Art93DualNonAdoptionResult) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 93) "3" "在审批中未采纳生态环境影响报告书结论以及审查意见的，应当作出说明，并存档备查。")
    "“未采纳生态环境影响报告书结论以及审查意见”在汉语否定辖域上存在两种待核读法：析取触发（报告书结论或审查意见任一未采纳即须说明存档）与合取触发（仅二者均未采纳时始触发）。"
    "两项读法在候选解释层均标为 `.unverified`，留交法学复核结合《规划环境影响评价条例》第22条实务口径裁断；在双采纳事实均已查明的适用域内，二者严格相反输出精确对应一采一弃，而在未决域则分别依三值强克林逻辑保留 `.undetermined`。"
    (methods := [.literal, .systematic, .purposive])
    (fun f =>
      ⟨f.adoptedReportConclusion.not.or f.adoptedReviewOpinion.not,
       f.adoptedReportConclusion.not.and f.adoptedReviewOpinion.not⟩)
    (externalFacts := ["审批机关是否采纳环评报告书结论", "审批机关是否采纳审查小组审查意见"])

/-- 候选解释一（析取触发）：报告书结论或审查意见任一项未获采纳，审批机关即应当作出说明并存档备查。 -/
@[legal_model] def art93DisjunctiveNonAdoptionCandidate :
    Interpretation.Candidate Art93Facts where
  id := "cn_07_001-art93-non-adoption-disjunctive"
  provisionId := "cn_07_001:2026-08-15:93.3"
  methods := [.purposive, .systematic]
  basis := { kind := .statutoryText
             sourceTitle := "《生态环境法典》第93条第3款（任一未采纳即说明存档口径）"
             scopeNote := "防止审批机关仅形式采纳其一而规避对另一项不同意见的说明存档义务；待法学复核。" }
  status := .unverified
  applies := fun f =>
    f.adoptedReportConclusion ≠ .undetermined ∧ f.adoptedReviewOpinion ≠ .undetermined
  holds := fun f => (art93NonAdoptionDualEval.expected f).triggeredIfEitherRejected = .established

/-- 候选解释二（合取触发）：严格按“未采纳（A以及B）”之窄辖域，仅当报告书结论与审查意见均未采纳时始触发第3款义务。 -/
@[legal_model] def art93ConjunctiveNonAdoptionCandidate :
    Interpretation.Candidate Art93Facts where
  id := "cn_07_001-art93-non-adoption-conjunctive"
  provisionId := "cn_07_001:2026-08-15:93.3"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "《生态环境法典》第93条第3款（二者均未采纳始触发字面口径）"
             scopeNote := "按并列连词“以及”之字面合取解读；待法学复核。" }
  status := .unverified
  applies := fun f =>
    f.adoptedReportConclusion ≠ .undetermined ∧ f.adoptedReviewOpinion ≠ .undetermined
  holds := fun f => (art93NonAdoptionDualEval.expected f).triggeredOnlyIfBothRejected = .established

/-- 第93条第3款双候选读法并列容器。 -/
@[legal_model] structure Art93NonAdoptionCandidatePair where
  disjunctiveTrigger : Interpretation.Candidate Art93Facts
  conjunctiveTrigger : Interpretation.Candidate Art93Facts

/-- 第93条第3款双候选解释直接法源绑定。 -/
@[legal_model] def art93NonAdoptionCandidates : LegalModel Art93NonAdoptionCandidatePair :=
  LegalModel.literal
    art93NonAdoptionDualEval.reading.source
    "将第93条第3款未采纳说明存档触发条件的析取与合取两项未核验候选解释并列绑定于本法源。"
    "两项候选均保持 `.unverified` 状态，不自动选边。"
    (methods := [.literal, .systematic, .purposive])
    ⟨art93DisjunctiveNonAdoptionCandidate, art93ConjunctiveNonAdoptionCandidate⟩

/-- 第93条第3款双候选读法全称三态刻画与分歧域定理：从原始采纳事实全称刻画两项输出的成立与否定充要条件（唯一锁定全部 9 种三态组合），
并明确区分已知适用域（双事实已知且一采一弃时两输出严格相反：`.established` 对 `.negated`）与未决域（至少一项采纳事实 `.undetermined` 时之精确三态分化）。 -/
theorem art93_non_adoption_dual_disagreement_full_spec (f : Art93Facts) :
    ((art93NonAdoptionDualEval.expected f).triggeredIfEitherRejected = .established ↔
      f.adoptedReportConclusion = .negated ∨ f.adoptedReviewOpinion = .negated) ∧
    ((art93NonAdoptionDualEval.expected f).triggeredIfEitherRejected = .negated ↔
      f.adoptedReportConclusion = .established ∧ f.adoptedReviewOpinion = .established) ∧
    ((art93NonAdoptionDualEval.expected f).triggeredOnlyIfBothRejected = .established ↔
      f.adoptedReportConclusion = .negated ∧ f.adoptedReviewOpinion = .negated) ∧
    ((art93NonAdoptionDualEval.expected f).triggeredOnlyIfBothRejected = .negated ↔
      f.adoptedReportConclusion = .established ∨ f.adoptedReviewOpinion = .established) ∧
    ((((art93NonAdoptionDualEval.expected f).triggeredIfEitherRejected = .established ∧
       (art93NonAdoptionDualEval.expected f).triggeredOnlyIfBothRejected = .negated) ∨
      ((art93NonAdoptionDualEval.expected f).triggeredIfEitherRejected = .negated ∧
       (art93NonAdoptionDualEval.expected f).triggeredOnlyIfBothRejected = .established)) ↔
      (f.adoptedReportConclusion = .established ∧ f.adoptedReviewOpinion = .negated) ∨
      (f.adoptedReportConclusion = .negated ∧ f.adoptedReviewOpinion = .established)) ∧
    (((art93NonAdoptionDualEval.expected f).triggeredIfEitherRejected = .established ∧
      (art93NonAdoptionDualEval.expected f).triggeredOnlyIfBothRejected = .undetermined) ↔
      (f.adoptedReportConclusion = .negated ∧ f.adoptedReviewOpinion = .undetermined) ∨
      (f.adoptedReportConclusion = .undetermined ∧ f.adoptedReviewOpinion = .negated)) ∧
    (((art93NonAdoptionDualEval.expected f).triggeredIfEitherRejected = .undetermined ∧
      (art93NonAdoptionDualEval.expected f).triggeredOnlyIfBothRejected = .negated) ↔
      (f.adoptedReportConclusion = .established ∧ f.adoptedReviewOpinion = .undetermined) ∨
      (f.adoptedReportConclusion = .undetermined ∧ f.adoptedReviewOpinion = .established)) ∧
    (art93NonAdoptionCandidates.expected.disjunctiveTrigger.applies f →
      (((art93NonAdoptionCandidates.expected.disjunctiveTrigger.holds f ∧
         ¬ art93NonAdoptionCandidates.expected.conjunctiveTrigger.holds f) ∨
        (art93NonAdoptionCandidates.expected.conjunctiveTrigger.holds f ∧
         ¬ art93NonAdoptionCandidates.expected.disjunctiveTrigger.holds f)) ↔
        (f.adoptedReportConclusion = .established ∧ f.adoptedReviewOpinion = .negated) ∨
        (f.adoptedReportConclusion = .negated ∧ f.adoptedReviewOpinion = .established))) := by
  cases hc : f.adoptedReportConclusion <;> cases hr : f.adoptedReviewOpinion <;>
    simp [art93NonAdoptionCandidates, art93DisjunctiveNonAdoptionCandidate,
      art93ConjunctiveNonAdoptionCandidate, art93NonAdoptionDualEval, LegalModel.literal,
      hc, hr, FactStatus.not, FactStatus.and, FactStatus.or]

theorem art93_non_adoption_nontautological_witnesses :
    let mixedAdoptReportRejectReview : Art93Facts :=
      ⟨.negated, .established, .established, .established, .established, .negated, .established⟩
    let mixedRejectReportAdoptReview : Art93Facts :=
      ⟨.negated, .established, .established, .established, .negated, .established, .established⟩
    let bothRejectedCase : Art93Facts :=
      ⟨.negated, .established, .established, .established, .negated, .negated, .negated⟩
    let bothAdoptedCase : Art93Facts :=
      ⟨.negated, .established, .established, .established, .established, .established, .negated⟩
    let undeterminedWithRejected : Art93Facts :=
      ⟨.negated, .established, .established, .established, .undetermined, .negated, .established⟩
    let undeterminedWithAdopted : Art93Facts :=
      ⟨.negated, .established, .established, .established, .established, .undetermined, .established⟩
    art93NonAdoptionDualEval.expected mixedAdoptReportRejectReview = ⟨.established, .negated⟩ ∧
    art93NonAdoptionDualEval.expected mixedRejectReportAdoptReview = ⟨.established, .negated⟩ ∧
    art93NonAdoptionDualEval.expected bothRejectedCase = ⟨.established, .established⟩ ∧
    art93NonAdoptionDualEval.expected bothAdoptedCase = ⟨.negated, .negated⟩ ∧
    art93NonAdoptionDualEval.expected undeterminedWithRejected = ⟨.established, .undetermined⟩ ∧
    art93NonAdoptionDualEval.expected undeterminedWithAdopted = ⟨.undetermined, .negated⟩ := by
  decide

/-- 第94条：对生态环境有重大影响的规划实施后跟踪评价、报告通报及改进措施要件。 -/
@[legal_model] structure Art94Facts where
  hasMajorEcoImpactAndImplemented : FactStatus
  trackingEvalReportedAndNotified : FactStatus
  obviousAdverseEcoImpactFound : FactStatus
  timelyImprovementMeasuresProposed : FactStatus
  deriving DecidableEq, Repr

/-- 第94条双输出：`(跟踪评价报告与通报合规, 发现明显不良影响后及时提出改进措施合规)`。 -/
@[legal_model] structure Art94Outcome where
  trackingEvalMet : FactStatus
  improvementMeasuresMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art94PlanTrackingEvaluation : LegalModel (Art94Facts → Art94Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 94) "1"
      "对生态环境有重大影响的规划实施后，编制机关应当及时组织生态环境影响的跟踪评价，将评价结果报告审批机关，并通报生态环境等有关部门；发现有明显不良生态环境影响的，应当及时提出改进措施。")
    "对生态环境有重大影响的规划实施后须及时开展跟踪评价并同时报告审批机关与通报生态环境等部门；发现明显不良影响的须及时提出改进措施。"
    "不具重大生态影响的规划不触发本条强制跟踪评价。"
    (fun f =>
      ⟨f.hasMajorEcoImpactAndImplemented.not.or f.trackingEvalReportedAndNotified,
       (f.hasMajorEcoImpactAndImplemented.and f.obviousAdverseEcoImpactFound).not.or
         f.timelyImprovementMeasuresProposed⟩)
    (externalFacts := ["规划是否具有重大生态影响且已实施", "跟踪评价及报告通报情况", "是否发现明显不良影响并及时提出改进措施"])

theorem art94_tracking_evaluation_full_spec (f : Art94Facts) :
    ((art94PlanTrackingEvaluation.expected f).trackingEvalMet = .established ↔
      f.hasMajorEcoImpactAndImplemented = .negated ∨ f.trackingEvalReportedAndNotified = .established) ∧
    ((art94PlanTrackingEvaluation.expected f).trackingEvalMet = .negated ↔
      f.hasMajorEcoImpactAndImplemented = .established ∧ f.trackingEvalReportedAndNotified = .negated) ∧
    ((art94PlanTrackingEvaluation.expected f).improvementMeasuresMet = .established ↔
      f.hasMajorEcoImpactAndImplemented = .negated ∨
      f.obviousAdverseEcoImpactFound = .negated ∨
      f.timelyImprovementMeasuresProposed = .established) ∧
    ((art94PlanTrackingEvaluation.expected f).improvementMeasuresMet = .negated ↔
      f.hasMajorEcoImpactAndImplemented = .established ∧
      f.obviousAdverseEcoImpactFound = .established ∧
      f.timelyImprovementMeasuresProposed = .negated) := by
  simp [art94PlanTrackingEvaluation, LegalModel.literal, fs_or_eq_established_iff,
    fs_or_eq_negated_iff, fs_and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff, and_assoc, or_assoc]

/-- 跨条分流定理（第86条 ↔ 第87条 ↔ 第91条）：同一设区的市级以上法定九类专项规划，
非指导性规划走第87条第1款报告书轨道（未附报告书触发第91条不予审批），指导性规划转走第86条篇章或说明轨道（不触发第87条第1款报告书义务）。 -/
theorem art87_guiding_plan_track_exclusivity (sec : SpecialPlanSector) (g : FactStatus) :
    let out := art87SpecialPlanTrack.expected ⟨sec, .established, .established, g⟩
    (g = .established → out.requiresEiaReportBook = .negated ∧ out.redirectsToArt86ChapterOrExplanation = .established) ∧
    (g = .negated → out.requiresEiaReportBook = .established ∧ out.redirectsToArt86ChapterOrExplanation = .negated) ∧
    (g = .undetermined → out.requiresEiaReportBook = .undetermined ∧ out.redirectsToArt86ChapterOrExplanation = .undetermined) := by
  cases g <;> simp [art87SpecialPlanTrack, LegalModel.literal, FactStatus.and, FactStatus.not]

end CnLaw.Semantics.Ecology.EcologyCodeBook1.ImpactAssessmentGeneralAndPlan
