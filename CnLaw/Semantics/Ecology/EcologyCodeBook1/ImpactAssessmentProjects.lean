import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Ecology.EcologyCodeBook1.Common

/-!
# 《中华人民共和国生态环境法典》第一编总则：建设项目生态环境影响评价（第95至101、103至105、108至110条）

- **正式法名**：《中华人民共和国生态环境法典》（全国目录 `cn_07_001`）
- **版本与施行**：2026年3月12日通过，2026年8月15日施行；逐字核对固定镜像
  `lexifina/china-law@8cfb75cfc5/法律/生态环境法典`（第95至101、103至105、108至110条）。
- **已建模条款**：第五章第三节13条（第95至101、103至105、108至110条；严格排除在途审校条款第102、106、107条，
  保持完全条款互斥与零重叠），涵盖建设项目分类管理三级名录（报告书/报告表/登记表）、
  报告书八项法定必备内容、规划环评与项目环评防重复及简化衔接、委托编制与具备能力自行编制及技术规范遵守、
  受托技术单位独立性/信用/无利益关联/关键人员/备案五要件、建设单位主体责任与禁止指定技术单位、
  报告书项目报批前公众征求意见（含不予公开除外）与采纳说明、收到报告书全文公开与责成补征意见、
  国务院审批四类项目/省级分级权限/跨区争议共同上一级审批三轨管辖、五项应当不予批准刚性情形、
  建设运行期对策措施实施、不符合情形后评价与双备案/责成后评价、以及投产使用后跟踪检查与查因查责。
-/

namespace CnLaw.Semantics.Ecology.EcologyCodeBook1.ImpactAssessmentProjects

open CnLaw CnLaw.Organization CnLaw.LegalModel
open CnLaw.Semantics.Ecology.EcologyCodeBook1

/-- 第95条明列的建设项目生态环境影响评价三类分级文件。 -/
@[legal_model, legal_non_action] inductive ProjectEiaDocument where
  | reportBook
  | reportForm
  | registrationForm
  deriving DecidableEq, Repr

@[legal_model] def art95EiaDocuments : LegalModel (List ProjectEiaDocument) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 95) "2" "建设单位应当按照下列规定组织编制生态环境影响报告书、生态环境影响报告表或者填报生态环境影响登记表：")
    "第95条按重大影响、轻度影响、影响很小三档分别对应报告书、报告表、登记表三类环评文件。"
    "具体项目归类以国务院生态环境主管部门制定公布的分类管理名录为准（第3款）。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 95) "1" "国家根据建设项目对生态环境的影响程度，对建设项目的生态环境影响评价实行分类管理。") "第95条第1款分类管理原则。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 95) "2.1" "（一）可能造成重大生态环境影响的，应当编制生态环境影响报告书，对产生的生态环境影响进行全面评价；") "第95条第2款第1项。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 95) "2.2" "（二）可能造成轻度生态环境影响的，应当编制生态环境影响报告表，对产生的生态环境影响进行分析或者专项评价；") "第95条第2款第2项。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 95) "2.3" "（三）对生态环境影响很小，不需要编制生态环境影响报告书、生态环境影响报告表的，应当填报生态环境影响登记表。") "第95条第2款第3项。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 95) "3" "建设项目的生态环境影响评价分类管理名录，由国务院生态环境主管部门制定并公布。") "第95条第3款分类管理名录授权。"
    ])
    [.reportBook, .reportForm, .registrationForm]

@[legal_model] def art95EiaDocumentTerms : LegalModel.EnumerationMapping art95EiaDocuments :=
  art95EiaDocuments.mapAtoms [
    ("生态环境影响报告书", .reportBook),
    ("生态环境影响报告表", .reportForm),
    ("生态环境影响登记表", .registrationForm)
  ]

/-- 第95条：建设项目影响程度三档输入。 -/
@[legal_model, legal_non_action] inductive ProjectImpactDegree where
  | major
  | mild
  | minimal
  deriving DecidableEq, Repr

@[legal_model] def art95ImpactDegrees : LegalModel (List ProjectImpactDegree) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 95) "2.1" "（一）可能造成重大生态环境影响的，应当编制生态环境影响报告书，对产生的生态环境影响进行全面评价；")
    "第95条第2款将项目生态环境影响划分为重大、轻度、很小三档。"
    "具体分类界限由国务院分类管理名录进一步细化。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 95) "2.2" "（二）可能造成轻度生态环境影响的，应当编制生态环境影响报告表，对产生的生态环境影响进行分析或者专项评价；") "第95条第2款第2项轻度影响。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 95) "2.3" "（三）对生态环境影响很小，不需要编制生态环境影响报告书、生态环境影响报告表的，应当填报生态环境影响登记表。") "第95条第2款第3项影响很小。"
    ])
    [.major, .mild, .minimal]

@[legal_model] def art95ImpactDegreeTerms : LegalModel.EnumerationMapping art95ImpactDegrees :=
  art95ImpactDegrees.mapAtoms [
    ("重大生态环境影响", .major),
    ("轻度生态环境影响", .mild),
    ("对生态环境影响很小", .minimal)
  ]

/-- 第95条：按影响程度确定法定环评文件类型。 -/
@[legal_model] def art95ClassifiedEiaDocument :
    LegalModel (ProjectImpactDegree → ProjectEiaDocument) :=
  art95EiaDocuments.withExpected
    (fun
      | .major => .reportBook
      | .mild => .reportForm
      | .minimal => .registrationForm)
    "重大影响对应报告书，轻度影响对应报告表，影响很小对应登记表，一一对应。"
    "不替代国务院分类管理名录对具体行业的细化归类。"

theorem art95_classified_eia_full_spec (d : ProjectImpactDegree) :
    (art95ClassifiedEiaDocument.expected d = .reportBook ↔ d = .major) ∧
    (art95ClassifiedEiaDocument.expected d = .reportForm ↔ d = .mild) ∧
    (art95ClassifiedEiaDocument.expected d = .registrationForm ↔ d = .minimal) := by
  cases d <;> simp [art95ClassifiedEiaDocument, LegalModel.withExpected]

/-- 第96条明列的建设项目生态环境影响报告书八项法定必备内容。 -/
@[legal_model, legal_non_action] inductive ProjectReportBookItem where
  | projectOverview
  | surroundingEcoBaseline
  | impactAnalysisPredictionEval
  | protectionMeasuresAndTechEconDemo
  | ecoImpactEconCostBenefit
  | monitoringAndEmissionSuggestions
  | eiaConclusion
  | otherStatutoryContent
  deriving DecidableEq, Repr

@[legal_model] def art96ReportBookItems : LegalModel (List ProjectReportBookItem) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 96) "1" "建设项目的生态环境影响报告书应当包括下列内容：")
    "第96条第1款明列建设项目报告书七项具体必备内容及第8项法律规定的其他内容；第2款授权国务院生态环境主管部门制定报告表与登记表内容格式。"
    "缺少前七项中任一项或法定其他必备内容的报告书不完备。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 96) "1.1" "（一）建设项目概况；") "第1项。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 96) "1.2" "（二）建设项目周围生态环境现状；") "第2项。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 96) "1.3" "（三）建设项目对生态环境可能造成影响的分析、预测和评估；") "第3项。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 96) "1.4" "（四）建设项目生态环境保护措施及其技术、经济论证；") "第4项。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 96) "1.5" "（五）建设项目对生态环境影响的经济损益分析；") "第5项。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 96) "1.6" "（六）对建设项目实施生态环境监测和排放管理的建议；") "第6项。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 96) "1.7" "（七）生态环境影响评价的结论；") "第7项。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 96) "1.8" "（八）法律规定的其他内容。") "第8项。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 96) "2" "生态环境影响报告表和生态环境影响登记表的内容和格式，由国务院生态环境主管部门制定。") "第96条第2款报告表与登记表内容格式授权。"
    ])
    [.projectOverview, .surroundingEcoBaseline, .impactAnalysisPredictionEval,
     .protectionMeasuresAndTechEconDemo, .ecoImpactEconCostBenefit,
     .monitoringAndEmissionSuggestions, .eiaConclusion, .otherStatutoryContent]

@[legal_model] def art96ReportBookItemTerms : LegalModel.EnumerationMapping art96ReportBookItems :=
  art96ReportBookItems.mapAtoms [
    ("建设项目概况", .projectOverview),
    ("建设项目周围生态环境现状", .surroundingEcoBaseline),
    ("建设项目对生态环境可能造成影响的分析、预测和评估", .impactAnalysisPredictionEval),
    ("建设项目生态环境保护措施及其技术、经济论证", .protectionMeasuresAndTechEconDemo),
    ("建设项目对生态环境影响的经济损益分析", .ecoImpactEconCostBenefit),
    ("对建设项目实施生态环境监测和排放管理的建议", .monitoringAndEmissionSuggestions),
    ("生态环境影响评价的结论", .eiaConclusion),
    ("法律规定的其他内容", .otherStatutoryContent)
  ]

/-- 第96条：建设项目报告书八项内容完备性核对要件。 -/
@[legal_model] structure Art96Facts where
  hasOverviewAndBaseline : FactStatus
  hasImpactAnalysisAndMeasuresDemo : FactStatus
  hasEconCostBenefitAndMonitoringSuggestions : FactStatus
  hasConclusion : FactStatus
  hasOtherStatutoryContent : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art96ReportBookCompleteness : LegalModel (Art96Facts → FactStatus) :=
  art96ReportBookItems.withExpected
    (fun f => fsAnd5 f.hasOverviewAndBaseline f.hasImpactAnalysisAndMeasuresDemo
      f.hasEconCostBenefitAndMonitoringSuggestions f.hasConclusion f.hasOtherStatutoryContent)
    "第96条八项法定内容全部齐备时报告书形式完备。"
    "实质质量缺陷（虚假、重大遗漏等）另由第105条第5项否决审查规制。"

theorem art96_report_book_full_spec (f : Art96Facts) :
    (art96ReportBookCompleteness.expected f = .established ↔
      f.hasOverviewAndBaseline = .established ∧
      f.hasImpactAnalysisAndMeasuresDemo = .established ∧
      f.hasEconCostBenefitAndMonitoringSuggestions = .established ∧
      f.hasConclusion = .established ∧
      f.hasOtherStatutoryContent = .established) ∧
    (art96ReportBookCompleteness.expected f = .negated ↔
      f.hasOverviewAndBaseline = .negated ∨
      f.hasImpactAnalysisAndMeasuresDemo = .negated ∨
      f.hasEconCostBenefitAndMonitoringSuggestions = .negated ∨
      f.hasConclusion = .negated ∨
      f.hasOtherStatutoryContent = .negated) := by
  simp [art96ReportBookCompleteness, LegalModel.withExpected, fsAnd5_est, fsAnd5_neg]

/-- 第97条：规划环评与建设项目环评防重复及简化衔接要件。 -/
@[legal_model] structure Art97Facts where
  planIsSingleIntegratedProject : FactStatus
  projectWithinAlreadyEvaluatedPlan : FactStatus
  deriving DecidableEq, Repr

/-- 第97条三输出：`(按建设项目环评、免规划环评, 规划环评结论作重要依据且项目环评内容依法简化)`。 -/
@[legal_model] structure Art97Outcome where
  useProjectEiaInsteadOfPlanEia : FactStatus
  simplifyProjectEiaByPlanReview : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art97PlanProjectAntiDuplication : LegalModel (Art97Facts → Art97Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 97) "2" "作为一项整体建设项目的规划，按照建设项目进行生态环境影响评价，不进行规划的生态环境影响评价。")
    "作为整体建设项目的规划改按建设项目环评且不再进行规划环评（第2款）；已被完成环评的规划所包含的具体建设项目，应以规划环评结论为重要依据并依审查意见简化项目环评内容（第3款）。"
    "两项规则共同落实第1款避免规划环评与项目环评重复原则。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 97) "1" "建设项目的生态环境影响评价，应当避免与规划的生态环境影响评价相重复。") "第97条第1款避免重复总则。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 97) "3" "已经进行了生态环境影响评价的规划包含具体建设项目的，规划的生态环境影响评价结论应当作为建设项目生态环境影响评价的重要依据，建设项目生态环境影响评价的内容应当根据规划的生态环境影响评价审查意见予以简化。") "第97条第3款规划环评衔接简化。"
    ])
    (fun f => ⟨f.planIsSingleIntegratedProject,
      f.planIsSingleIntegratedProject.not.and f.projectWithinAlreadyEvaluatedPlan⟩)
    (externalFacts := ["规划是否构成一项整体建设项目", "具体建设项目是否包含于已完成环评的规划之中"])

theorem art97_anti_duplication_full_spec (f : Art97Facts) :
    ((art97PlanProjectAntiDuplication.expected f).useProjectEiaInsteadOfPlanEia = .established ↔
      f.planIsSingleIntegratedProject = .established) ∧
    ((art97PlanProjectAntiDuplication.expected f).useProjectEiaInsteadOfPlanEia = .negated ↔
      f.planIsSingleIntegratedProject = .negated) ∧
    ((art97PlanProjectAntiDuplication.expected f).simplifyProjectEiaByPlanReview = .established ↔
      f.planIsSingleIntegratedProject = .negated ∧ f.projectWithinAlreadyEvaluatedPlan = .established) ∧
    ((art97PlanProjectAntiDuplication.expected f).simplifyProjectEiaByPlanReview = .negated ↔
      f.planIsSingleIntegratedProject = .established ∨ f.projectWithinAlreadyEvaluatedPlan = .negated) := by
  simp [art97PlanProjectAntiDuplication, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第98条：建设单位委托编制与自行编制资格及遵守国家技术规范要件。 -/
@[legal_model] structure Art98Facts where
  entrustsTechnicalUnit : FactStatus
  selfPrepares : FactStatus
  builderHasEiaTechnicalCapability : FactStatus
  compliesWithNationalStandardsAndNorms : FactStatus
  deriving DecidableEq, Repr

/-- 第98条双输出：`(编制主体路径合法, 整体编制合法合规)`。 -/
@[legal_model] structure Art98Outcome where
  preparerPathValid : FactStatus
  preparationCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art98EiaPreparationModes : LegalModel (Art98Facts → Art98Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 98) "1"
      "建设单位可以委托技术单位对其建设项目开展生态环境影响评价，编制建设项目生态环境影响报告书、生态环境影响报告表；建设单位具备生态环境影响评价技术能力的，可以自行对其建设项目开展生态环境影响评价，编制建设项目生态环境影响报告书、生态环境影响报告表。")
    "建设单位编制报告书或报告表可通过委托技术单位或（具备环评技术能力时）自行编制两条路径，且均须遵守国家有关环评标准与技术规范。"
    "不具备环评技术能力的建设单位不得自行编制报告书、报告表。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 98) "2" "编制建设项目生态环境影响报告书、生态环境影响报告表应当遵守国家有关生态环境影响评价标准、技术规范等规定。") "第98条第2款遵守标准与技术规范。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 98) "3" "建设项目生态环境影响报告书、生态环境影响报告表编制的管理办法由国务院生态环境主管部门制定。") "第98条第3款编制管理办法授权。"
    ])
    (fun f =>
      let path := f.entrustsTechnicalUnit.or (f.selfPrepares.and f.builderHasEiaTechnicalCapability)
      ⟨path, path.and f.compliesWithNationalStandardsAndNorms⟩)
    (externalFacts := ["是否委托技术单位或自行编制", "自行编制时建设单位是否具备环评技术能力", "是否遵守国家环评标准和技术规范"])

theorem art98_preparation_modes_full_spec (f : Art98Facts) :
    ((art98EiaPreparationModes.expected f).preparerPathValid = .established ↔
      f.entrustsTechnicalUnit = .established ∨
      (f.selfPrepares = .established ∧ f.builderHasEiaTechnicalCapability = .established)) ∧
    ((art98EiaPreparationModes.expected f).preparerPathValid = .negated ↔
      f.entrustsTechnicalUnit = .negated ∧
      (f.selfPrepares = .negated ∨ f.builderHasEiaTechnicalCapability = .negated)) ∧
    ((art98EiaPreparationModes.expected f).preparationCompliant = .established ↔
      (f.entrustsTechnicalUnit = .established ∨
       (f.selfPrepares = .established ∧ f.builderHasEiaTechnicalCapability = .established)) ∧
      f.compliesWithNationalStandardsAndNorms = .established) ∧
    ((art98EiaPreparationModes.expected f).preparationCompliant = .negated ↔
      (f.entrustsTechnicalUnit = .negated ∧
       (f.selfPrepares = .negated ∨ f.builderHasEiaTechnicalCapability = .negated)) ∨
      f.compliesWithNationalStandardsAndNorms = .negated) := by
  simp [art98EiaPreparationModes, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff]

/-- 第99条：受托环评技术单位独立客观、质量控制、信用、无利益关联、人员资质与备案要件。 -/
@[legal_model] structure Art99Facts where
  independentObjectiveAndQualityControl : FactStatus
  goodCreditRecord : FactStatus
  hasInterestWithApprovingDept : FactStatus
  keyStaffQualified : FactStatus
  filedWithEcoDept : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art99TechnicalUnitQualification : LegalModel (Art99Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 99) "2"
      "接受委托为建设单位编制建设项目生态环境影响报告书、生态环境影响报告表的技术单位和人员，应当具有良好的信用记录，不得与负责审批建设项目生态环境影响报告书、生态环境影响报告表的生态环境主管部门或者其他有关审批部门存在任何利益关系，编制、审核等关键岗位人员应当具有相关专业技术水平和从业经历。")
    "受托环评技术单位须同时满足独立客观及质控制度、良好信用记录、与审批部门无任何利益关系、关键岗位人员资质达标以及报生态环境主管部门备案五项硬性要件。"
    "与审批部门存在任何利益关系即构成第99条强制不合格。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 99) "1" "接受委托为建设单位编制建设项目生态环境影响报告书、生态环境影响报告表的技术单位应当依法独立客观公正开展业务，建立健全质量控制制度，确保所出具的生态环境影响报告书、生态环境影响报告表客观、真实、准确。") "第99条第1款独立客观与质控制度。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 99) "3" "接受委托为建设单位编制建设项目生态环境影响报告书、生态环境影响报告表的技术单位，应当报生态环境主管部门备案，生态环境主管部门应当加强对技术单位开展生态环境影响评价业务的监督管理。具体办法由国务院生态环境主管部门制定。") "第99条第3款备案与监管要求。"
    ])
    (fun f => fsAnd5 f.independentObjectiveAndQualityControl f.goodCreditRecord
      f.hasInterestWithApprovingDept.not f.keyStaffQualified f.filedWithEcoDept)
    (externalFacts := ["受托单位独立质控、信用记录、与审批部门利益关联、关键岗位人员资质及备案事实"])

theorem art99_technical_unit_qual_full_spec (f : Art99Facts) :
    (art99TechnicalUnitQualification.expected f = .established ↔
      f.independentObjectiveAndQualityControl = .established ∧
      f.goodCreditRecord = .established ∧
      f.hasInterestWithApprovingDept = .negated ∧
      f.keyStaffQualified = .established ∧
      f.filedWithEcoDept = .established) ∧
    (art99TechnicalUnitQualification.expected f = .negated ↔
      f.independentObjectiveAndQualityControl = .negated ∨
      f.goodCreditRecord = .negated ∨
      f.hasInterestWithApprovingDept = .established ∨
      f.keyStaffQualified = .negated ∨
      f.filedWithEcoDept = .negated) := by
  simp [art99TechnicalUnitQualification, LegalModel.literal, fsAnd5_est, fsAnd5_neg,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第100条：建设单位主体责任、受托单位相应责任、信用监管与禁止指定技术单位要件。 -/
@[legal_model] structure Art100Facts where
  isBuilder : FactStatus
  entrustedTechUnitExists : FactStatus
  violationByPreparerOrKeyStaff : FactStatus
  externalUnitOrPersonDesignatesTechUnit : FactStatus
  deriving DecidableEq, Repr

/-- 第100条三输出：`(建设单位对内容结论负责, 受托单位承担相应责任, 触发禁止指定技术单位违禁)`。 -/
@[legal_model] structure Art100Outcome where
  builderPrimaryResponsibility : FactStatus
  techUnitCorrespondingLiability : FactStatus
  designationProhibited : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art100EiaLiabilityAndAntiDesignation : LegalModel (Art100Facts → Art100Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 100) "1"
      "建设单位应当对建设项目生态环境影响报告书、生态环境影响报告表的内容和结论负责，接受委托编制建设项目生态环境影响报告书、生态环境影响报告表的技术单位对其编制的建设项目生态环境影响报告书、生态环境影响报告表承担相应责任。")
    "建设单位承担内容和结论主体责任，受托技术单位承担相应责任；任何单位和个人均不得为建设单位指定环评技术单位。"
    "批准部门亦须依第3款对违法编制单位、编制主持人和主要编制人员实施信用监管。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 100) "2" "设区的市级以上人民政府生态环境主管部门应当加强对建设项目生态环境影响报告书、生态环境影响报告表编制单位和人员的监督管理和质量考核。") "第100条第2款监督管理与质量考核。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 100) "3" "负责审批建设项目生态环境影响报告书、生态环境影响报告表的生态环境主管部门应当对编制单位、编制主持人和主要编制人员有关违法行为，依照法律规定进行信用监管。") "第100条第3款信用监管。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 100) "4" "任何单位和个人不得为建设单位指定编制建设项目生态环境影响报告书、生态环境影响报告表的技术单位。") "第100条第4款绝对禁止指定技术单位。"
    ])
    (fun f =>
      ⟨f.isBuilder,
       f.entrustedTechUnitExists,
       f.externalUnitOrPersonDesignatesTechUnit⟩)
    (externalFacts := ["建设单位与受托技术单位身份", "是否存在任何单位或个人指定技术单位行为"])

theorem art100_liability_anti_designation_full_spec (f : Art100Facts) :
    ((art100EiaLiabilityAndAntiDesignation.expected f).builderPrimaryResponsibility = .established ↔
      f.isBuilder = .established) ∧
    ((art100EiaLiabilityAndAntiDesignation.expected f).builderPrimaryResponsibility = .negated ↔
      f.isBuilder = .negated) ∧
    ((art100EiaLiabilityAndAntiDesignation.expected f).techUnitCorrespondingLiability = .established ↔
      f.entrustedTechUnitExists = .established) ∧
    ((art100EiaLiabilityAndAntiDesignation.expected f).techUnitCorrespondingLiability = .negated ↔
      f.entrustedTechUnitExists = .negated) ∧
    ((art100EiaLiabilityAndAntiDesignation.expected f).designationProhibited = .established ↔
      f.externalUnitOrPersonDesignatesTechUnit = .established) ∧
    ((art100EiaLiabilityAndAntiDesignation.expected f).designationProhibited = .negated ↔
      f.externalUnitOrPersonDesignatesTechUnit = .negated) := by
  simp [art100EiaLiabilityAndAntiDesignation, LegalModel.literal]

/-- 第101条：报告书建设项目报批前向可能受影响公众说明情况、充分征求有关单位/专家/公众意见（含不予公开除外）与附具采纳说明要件。 -/
@[legal_model] structure Art101Facts where
  docType : ProjectEiaDocument
  exemptFromPublicDisclosureByState : FactStatus
  /-- 报批前举行论证会、听证会或者采取其他形式，向可能受影响的公众说明情况。 -/
  explainedSituationToAffectedPublic : FactStatus
  /-- 报批前充分征求有关单位的意见。 -/
  consultedRelevantUnits : FactStatus
  /-- 报批前充分征求专家的意见。 -/
  consultedExperts : FactStatus
  /-- 报批前充分征求公众的意见。 -/
  consultedPublic : FactStatus
  /-- 报批的报告书附具对有关单位、专家和公众的意见采纳或者不采纳的说明（第2款）。 -/
  attachedAdoptionExplanation : FactStatus
  deriving DecidableEq, Repr

/-- 第101条双输出：`(触发报批前说明情况并征求意见义务, 第1款说明情况与三类主体征询及第2款附具说明全流程合规)`。 -/
@[legal_model] structure Art101Outcome where
  consultationRequired : FactStatus
  procedureCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art101ProjectPublicConsultation : LegalModel (Art101Facts → Art101Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 101) "1"
      "除国家规定不予公开的情形外，对生态环境可能造成重大影响、应当编制生态环境影响报告书的建设项目，建设单位应当在报批建设项目生态环境影响报告书前，举行论证会、听证会，或者采取其他形式，向可能受影响的公众说明情况，充分征求有关单位、专家和公众的意见。")
    "第101条强制报批前说明情况、充分征求有关单位/专家/公众意见及附具采纳说明，仅适用于“应当编制生态环境影响报告书”的重大影响项目（不含报告表与登记表），且排除国家规定不予公开的情形；触发后须同时完成向可能受影响公众说明情况、充分征求有关单位/专家/公众三类主体意见及附具意见采纳或不采纳说明方为程序合规。"
    "未充分征求意见的后续行政责令补征由第103条承接。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 101) "2" "建设单位报批的生态环境影响报告书应当附具对有关单位、专家和公众的意见采纳或者不采纳的说明。") "第101条第2款附具意见采纳或不采纳说明。"
    ])
    (fun f =>
      let isReportBook : FactStatus := match f.docType with
        | .reportBook => .established
        | .reportForm | .registrationForm => .negated
      let req := isReportBook.and f.exemptFromPublicDisclosureByState.not
      let stepsMet :=
        f.explainedSituationToAffectedPublic.and
          (f.consultedRelevantUnits.and
            (f.consultedExperts.and
              (f.consultedPublic.and f.attachedAdoptionExplanation)))
      ⟨req, req.not.or stepsMet⟩)
    (externalFacts :=
      ["项目环评文件类别",
       "是否属国家规定不予公开情形",
       "报批前是否向可能受影响的公众说明情况",
       "报批前是否充分征求有关单位、专家与公众三类主体意见",
       "报批报告书是否附具对有关单位、专家和公众意见采纳或不采纳的说明"])

theorem art101_project_consultation_full_spec (f : Art101Facts) :
    ((art101ProjectPublicConsultation.expected f).consultationRequired = .established ↔
      f.docType = .reportBook ∧ f.exemptFromPublicDisclosureByState = .negated) ∧
    ((art101ProjectPublicConsultation.expected f).consultationRequired = .negated ↔
      f.docType ≠ .reportBook ∨ f.exemptFromPublicDisclosureByState = .established) ∧
    ((art101ProjectPublicConsultation.expected f).procedureCompliant = .established ↔
      (f.docType ≠ .reportBook ∨ f.exemptFromPublicDisclosureByState = .established) ∨
      (f.explainedSituationToAffectedPublic = .established ∧
       f.consultedRelevantUnits = .established ∧
       f.consultedExperts = .established ∧
       f.consultedPublic = .established ∧
       f.attachedAdoptionExplanation = .established)) ∧
    ((art101ProjectPublicConsultation.expected f).procedureCompliant = .negated ↔
      (f.docType = .reportBook ∧ f.exemptFromPublicDisclosureByState = .negated) ∧
      (f.explainedSituationToAffectedPublic = .negated ∨
       f.consultedRelevantUnits = .negated ∨
       f.consultedExperts = .negated ∨
       f.consultedPublic = .negated ∨
       f.attachedAdoptionExplanation = .negated)) := by
  cases hd : f.docType <;>
    simp [hd, art101ProjectPublicConsultation, LegalModel.literal,
      fs_and_eq_established_iff, fs_and_eq_negated_iff,
      fs_or_eq_established_iff, fs_or_eq_negated_iff,
      fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第103条：收到建设项目报告书后全文公开与发现未充分征求意见责成补征要件。 -/
@[legal_model] structure Art103Facts where
  receivedReportBook : FactStatus
  exemptFromPublicDisclosureByState : FactStatus
  foundInsufficientPublicConsultation : FactStatus
  deriving DecidableEq, Repr

/-- 第103条双输出：`(生态环境主管部门应当全文公开报告书, 应当责成建设单位征求公众意见)`。 -/
@[legal_model] structure Art103Outcome where
  fullTextDisclosureRequired : FactStatus
  mustOrderConsultationRemediation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art103DeptDisclosureAndOrder : LegalModel (Art103Facts → Art103Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 103) "1"
      "生态环境主管部门在收到建设项目生态环境影响报告书后，除国家规定不予公开的情形外，应当全文公开；发现建设项目未充分征求公众意见的，应当责成建设单位征求公众意见。")
    "生态环境主管部门收到报告书后，除国家规定不予公开情形外须全文公开；发现未充分征求公众意见的须责成建设单位征求公众意见。"
    "不予公开豁免阻断全文公开，但未豁免对未充分征求意见的审查责令权。"
    (fun f =>
      ⟨f.receivedReportBook.and f.exemptFromPublicDisclosureByState.not,
       f.receivedReportBook.and f.foundInsufficientPublicConsultation⟩)
    (externalFacts := ["是否收到建设项目报告书", "是否属国家规定不予公开情形", "是否发现未充分征求公众意见"])

theorem art103_dept_disclosure_order_full_spec (f : Art103Facts) :
    ((art103DeptDisclosureAndOrder.expected f).fullTextDisclosureRequired = .established ↔
      f.receivedReportBook = .established ∧ f.exemptFromPublicDisclosureByState = .negated) ∧
    ((art103DeptDisclosureAndOrder.expected f).fullTextDisclosureRequired = .negated ↔
      f.receivedReportBook = .negated ∨ f.exemptFromPublicDisclosureByState = .established) ∧
    ((art103DeptDisclosureAndOrder.expected f).mustOrderConsultationRemediation = .established ↔
      f.receivedReportBook = .established ∧ f.foundInsufficientPublicConsultation = .established) ∧
    ((art103DeptDisclosureAndOrder.expected f).mustOrderConsultationRemediation = .negated ↔
      f.receivedReportBook = .negated ∨ f.foundInsufficientPublicConsultation = .negated) := by
  simp [art103DeptDisclosureAndOrder, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第104条第1款明列的由国务院生态环境主管部门直接审批的四类建设项目。 -/
@[legal_model, legal_non_action] inductive StateCouncilApprovalCategory where
  | nuclearOrSpecialNature
  | crossProvincial
  | stateCouncilApprovedOrAuthorized
  | otherLawOrAdminRegSpecified
  deriving DecidableEq, Repr

@[legal_model] def art104StateCouncilCategories : LegalModel (List StateCouncilApprovalCategory) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 104) "1" "国务院生态环境主管部门负责审批下列建设项目的生态环境影响报告书、生态环境影响报告表：")
    "第104条第1款明列四类由国务院生态环境主管部门直接审批报告书、报告表的建设项目。"
    "其余项目依第2款由省级政府规定审批权限并报国务院生态环境主管部门备案，跨区争议依第3款提级。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 104) "1.1" "（一）核设施等特殊性质的建设项目；") "第104条第1款第1项。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 104) "1.2" "（二）跨省、自治区、直辖市行政区域的建设项目；") "第104条第1款第2项。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 104) "1.3" "（三）由国务院审批的或者由国务院授权有关部门审批的建设项目；") "第104条第1款第3项。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 104) "1.4" "（四）法律、行政法规规定的其他建设项目。") "第104条第1款第4项。"
    ])
    [.nuclearOrSpecialNature, .crossProvincial, .stateCouncilApprovedOrAuthorized,
     .otherLawOrAdminRegSpecified]

@[legal_model] def art104StateCouncilCategoryTerms :
    LegalModel.EnumerationMapping art104StateCouncilCategories :=
  art104StateCouncilCategories.mapAtoms [
    ("核设施等特殊性质的建设项目", .nuclearOrSpecialNature),
    ("跨省、自治区、直辖市行政区域的建设项目", .crossProvincial),
    ("由国务院审批的或者由国务院授权有关部门审批的建设项目", .stateCouncilApprovedOrAuthorized),
    ("法律、行政法规规定的其他建设项目", .otherLawOrAdminRegSpecified)
  ]

/-- 第104条：建设项目环评审批三轨管辖判定要件。 -/
@[legal_model] structure Art104Facts where
  isNuclearOrSpecial : FactStatus
  isCrossProvincial : FactStatus
  isStateCouncilApprovedOrAuth : FactStatus
  isOtherStatutoryStateCouncilProject : FactStatus
  mayCauseCrossRegionAdverseImpact : FactStatus
  deptsDisputeEiaConclusion : FactStatus
  deriving DecidableEq, Repr

/-- 第104条三轨管辖输出：`(国务院生态环境主管部门直审, 跨区争议提级由共同上一级生态环境主管部门审批, 其余按省级规定审批权限并备案)`。 -/
@[legal_model] structure Art104Outcome where
  stateCouncilEcoDeptApproves : FactStatus
  commonSuperiorEcoDeptEscalation : FactStatus
  provincialAllocatedAuthority : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art104ApprovalJurisdiction : LegalModel (Art104Facts → Art104Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 104) "3"
      "建设项目可能造成跨行政区域的不良生态环境影响，有关生态环境主管部门对该项目的生态环境影响评价结论有争议的，其生态环境影响报告书、生态环境影响报告表由共同的上一级生态环境主管部门审批。")
    "符合第1款四类之一的由国务院生态环境主管部门直接审批；不属第1款但可能造成跨行政区域不良生态影响且有关生态部门对环评结论有争议的，由共同上一级生态部门审批；其余按第2款省级规定权限执行并备案。"
    "国务院生态环境主管部门已为最高级，不向上再发生第3款提级；第3款精准覆盖非第1款跨区争议提级。注：此三轨互斥分流是对最终法定审批权限归属的体系解释，不能据此排除第1款项目客观上存在跨区争议事实或推断实际受委托经办机关。"
    (supporting := [
      .related art104StateCouncilCategories.reading.source "第104条第1款国务院生态环境主管部门直审四类项目。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 104) "2" "前款规定以外的建设项目的生态环境影响报告书、生态环境影响报告表的审批权限，由省、自治区、直辖市人民政府规定，报国务院生态环境主管部门备案。") "第104条第2款省级规定审批权限并备案。"
    ])
    (fun f =>
      let sc := fsOr4 f.isNuclearOrSpecial f.isCrossProvincial
        f.isStateCouncilApprovedOrAuth f.isOtherStatutoryStateCouncilProject
      let dispute := f.mayCauseCrossRegionAdverseImpact.and f.deptsDisputeEiaConclusion
      ⟨sc, sc.not.and dispute, sc.not.and dispute.not⟩)
    (externalFacts := ["项目是否落入第104条第1款四类之一", "是否可能造成跨行政区域不良影响及部门间对环评结论是否存在争议"])

theorem art104_approval_jurisdiction_full_spec (f : Art104Facts) :
    ((art104ApprovalJurisdiction.expected f).stateCouncilEcoDeptApproves = .established ↔
      f.isNuclearOrSpecial = .established ∨ f.isCrossProvincial = .established ∨
      f.isStateCouncilApprovedOrAuth = .established ∨ f.isOtherStatutoryStateCouncilProject = .established) ∧
    ((art104ApprovalJurisdiction.expected f).stateCouncilEcoDeptApproves = .negated ↔
      f.isNuclearOrSpecial = .negated ∧ f.isCrossProvincial = .negated ∧
      f.isStateCouncilApprovedOrAuth = .negated ∧ f.isOtherStatutoryStateCouncilProject = .negated) ∧
    ((art104ApprovalJurisdiction.expected f).commonSuperiorEcoDeptEscalation = .established ↔
      (f.isNuclearOrSpecial = .negated ∧ f.isCrossProvincial = .negated ∧
       f.isStateCouncilApprovedOrAuth = .negated ∧ f.isOtherStatutoryStateCouncilProject = .negated) ∧
      f.mayCauseCrossRegionAdverseImpact = .established ∧ f.deptsDisputeEiaConclusion = .established) ∧
    ((art104ApprovalJurisdiction.expected f).commonSuperiorEcoDeptEscalation = .negated ↔
      (f.isNuclearOrSpecial = .established ∨ f.isCrossProvincial = .established ∨
       f.isStateCouncilApprovedOrAuth = .established ∨ f.isOtherStatutoryStateCouncilProject = .established) ∨
      f.mayCauseCrossRegionAdverseImpact = .negated ∨ f.deptsDisputeEiaConclusion = .negated) ∧
    ((art104ApprovalJurisdiction.expected f).provincialAllocatedAuthority = .established ↔
      (f.isNuclearOrSpecial = .negated ∧ f.isCrossProvincial = .negated ∧
       f.isStateCouncilApprovedOrAuth = .negated ∧ f.isOtherStatutoryStateCouncilProject = .negated) ∧
      (f.mayCauseCrossRegionAdverseImpact = .negated ∨ f.deptsDisputeEiaConclusion = .negated)) ∧
    ((art104ApprovalJurisdiction.expected f).provincialAllocatedAuthority = .negated ↔
      (f.isNuclearOrSpecial = .established ∨ f.isCrossProvincial = .established ∨
       f.isStateCouncilApprovedOrAuth = .established ∨ f.isOtherStatutoryStateCouncilProject = .established) ∨
      (f.mayCauseCrossRegionAdverseImpact = .established ∧ f.deptsDisputeEiaConclusion = .established)) := by
  simp [art104ApprovalJurisdiction, LegalModel.literal, fsOr4_est, fsOr4_neg,
    fs_and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff, and_assoc, or_assoc]

/-- 第105条明列的五项应当作出不予批准决定的刚性否决事由。 -/
@[legal_model, legal_non_action] inductive MandatoryDisapprovalGround where
  | violatesLawOrStatutoryPlan
  | nonAttainmentAreaAndFailsImprovementTarget
  | failsEmissionStdOrEcoProtectionMeasures
  | renovationLacksPreExistingRemediation
  | seriousReportQualityDefect
  deriving DecidableEq, Repr

@[legal_model] def art105DisapprovalGrounds : LegalModel (List MandatoryDisapprovalGround) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 105) "1" "建设项目有下列情形之一的，生态环境主管部门应当对生态环境影响报告书、生态环境影响报告表作出不予批准的决定：")
    "第105条明列五项刚性不予批准情形，满足任一项即强制不予批准，审批机关无自由裁量权。"
    "各项内部仍严格保留法定合取/析取结构（如第2项须未达标且拟采措施不能满足改善目标）。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 105) "1.1" "（一）建设项目类型及其选址、布局、规模等不符合生态环境法律法规规定和相关法定规划；") "第105条第1项。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 105) "1.2" "（二）所在区域、流域、海域生态环境质量未达到生态环境质量标准，且建设项目拟采取的措施不能满足生态环境质量改善目标管理要求；") "第105条第2项。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 105) "1.3" "（三）建设项目采取的污染防治措施无法确保污染物排放达到排放标准，或者未采取必要措施预防和控制生态破坏；") "第105条第3项。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 105) "1.4" "（四）改建、扩建和技术改造项目，未针对项目原有环境污染和生态破坏提出有效防治措施；") "第105条第4项。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 105) "1.5" "（五）建设项目的生态环境影响报告书、生态环境影响报告表存在基础资料明显不实，内容存在重大缺陷、遗漏或者虚假，生态环境影响评价结论不正确或者不合理等严重质量问题。") "第105条第5项。"
    ])
    [.violatesLawOrStatutoryPlan, .nonAttainmentAreaAndFailsImprovementTarget,
     .failsEmissionStdOrEcoProtectionMeasures, .renovationLacksPreExistingRemediation,
     .seriousReportQualityDefect]

@[legal_model] def art105DisapprovalGroundTerms :
    LegalModel.EnumerationMapping art105DisapprovalGrounds :=
  art105DisapprovalGrounds.mapAtoms [
    ("建设项目类型及其选址、布局、规模等不符合生态环境法律法规规定和相关法定规划", .violatesLawOrStatutoryPlan),
    ("所在区域、流域、海域生态环境质量未达到生态环境质量标准，且建设项目拟采取的措施不能满足生态环境质量改善目标管理要求", .nonAttainmentAreaAndFailsImprovementTarget),
    ("建设项目采取的污染防治措施无法确保污染物排放达到排放标准，或者未采取必要措施预防和控制生态破坏", .failsEmissionStdOrEcoProtectionMeasures),
    ("改建、扩建和技术改造项目，未针对项目原有环境污染和生态破坏提出有效防治措施", .renovationLacksPreExistingRemediation),
    ("建设项目的生态环境影响报告书、生态环境影响报告表存在基础资料明显不实，内容存在重大缺陷、遗漏或者虚假，生态环境影响评价结论不正确或者不合理等严重质量问题", .seriousReportQualityDefect)
  ]

/-- 第105条：五项强制不予批准情形精细构成要件。 -/
@[legal_model] structure Art105Facts where
  violatesLawOrStatutoryPlan : FactStatus
  areaBelowQualityStandard : FactStatus
  measuresFailImprovementTarget : FactStatus
  cannotEnsureEmissionStandard : FactStatus
  lacksNecessaryEcoDamagePrevention : FactStatus
  isRenovationExpansionOrTechUpgrade : FactStatus
  lacksEffectiveRemediationForPreExistingHarm : FactStatus
  hasSeriousReportQualityDefect : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art105MandatoryDisapproval : LegalModel (Art105Facts → FactStatus) :=
  art105DisapprovalGrounds.withExpected
    (fun f =>
      let g1 := f.violatesLawOrStatutoryPlan
      let g2 := f.areaBelowQualityStandard.and f.measuresFailImprovementTarget
      let g3 := f.cannotEnsureEmissionStandard.or f.lacksNecessaryEcoDamagePrevention
      let g4 := f.isRenovationExpansionOrTechUpgrade.and f.lacksEffectiveRemediationForPreExistingHarm
      let g5 := f.hasSeriousReportQualityDefect
      fsOr5 g1 g2 g3 g4 g5)
    "第105条五项情形中任一项成立即强制不予批准；其中第2项与第4项内部为合取，第3项内部为析取，全五项间为析取。"
    "不予批准之外的法定许可审查仍需核对其他单行审批要件。"

theorem art105_mandatory_disapproval_full_spec (f : Art105Facts) :
    (art105MandatoryDisapproval.expected f = .established ↔
      f.violatesLawOrStatutoryPlan = .established ∨
      (f.areaBelowQualityStandard = .established ∧ f.measuresFailImprovementTarget = .established) ∨
      (f.cannotEnsureEmissionStandard = .established ∨ f.lacksNecessaryEcoDamagePrevention = .established) ∨
      (f.isRenovationExpansionOrTechUpgrade = .established ∧ f.lacksEffectiveRemediationForPreExistingHarm = .established) ∨
      f.hasSeriousReportQualityDefect = .established) ∧
    (art105MandatoryDisapproval.expected f = .negated ↔
      f.violatesLawOrStatutoryPlan = .negated ∧
      (f.areaBelowQualityStandard = .negated ∨ f.measuresFailImprovementTarget = .negated) ∧
      (f.cannotEnsureEmissionStandard = .negated ∧ f.lacksNecessaryEcoDamagePrevention = .negated) ∧
      (f.isRenovationExpansionOrTechUpgrade = .negated ∨ f.lacksEffectiveRemediationForPreExistingHarm = .negated) ∧
      f.hasSeriousReportQualityDefect = .negated) := by
  simp [art105MandatoryDisapproval, LegalModel.withExpected, fsOr5_est, fsOr5_neg,
    fs_and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, fs_or_eq_negated_iff]

/-- 第108条：建设与运行过程中落实环评文件及审批意见对策措施要件。 -/
@[legal_model] structure Art108Facts where
  inConstructionOrOperation : FactStatus
  implementsEiaDocMeasures : FactStatus
  implementsApprovalOpinionMeasures : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art108ImplementationOfEiaMeasures : LegalModel (Art108Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 108) "1"
      "建设项目建设、运行过程中，建设单位应当实施生态环境影响报告书、生态环境影响报告表及其审批部门审批意见中提出的生态环境保护对策措施。")
    "建设单位在建设和运行阶段须同时实施环评文件自身提出的对策措施与审批部门审批意见提出的对策措施。"
    "仅实施环评文件措施而遗漏审批意见新增要求的不符合本条。"
    (fun f => f.inConstructionOrOperation.not.or
      (f.implementsEiaDocMeasures.and f.implementsApprovalOpinionMeasures))
    (externalFacts := ["项目是否处于建设或运行阶段", "是否同步落实环评文件与审批意见中的保护措施"])

theorem art108_impl_measures_full_spec (f : Art108Facts) :
    (art108ImplementationOfEiaMeasures.expected f = .established ↔
      f.inConstructionOrOperation = .negated ∨
      (f.implementsEiaDocMeasures = .established ∧ f.implementsApprovalOpinionMeasures = .established)) ∧
    (art108ImplementationOfEiaMeasures.expected f = .negated ↔
      f.inConstructionOrOperation = .established ∧
      (f.implementsEiaDocMeasures = .negated ∨ f.implementsApprovalOpinionMeasures = .negated)) := by
  simp [art108ImplementationOfEiaMeasures, LegalModel.literal, fs_or_eq_established_iff,
    fs_or_eq_negated_iff, fs_and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第109条：建设运行出现不符合经审批环评文件情形时的后评价、改进与双备案要件。 -/
@[legal_model] structure Art109Facts where
  nonConformingCircumstanceArises : FactStatus
  postEvalAndImprovementDone : FactStatus
  filedWithOriginalEiaApprovingDept : FactStatus
  filedWithProjectApprovingDept : FactStatus
  deriving DecidableEq, Repr

/-- 第109条双输出：`(触发建设单位后评价改进与双备案义务及原审批部门责成权, 建设单位履行完整合规)`。 -/
@[legal_model] structure Art109Outcome where
  postEvalAndOrderTriggered : FactStatus
  builderDutyCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art109ProjectPostEvaluation : LegalModel (Art109Facts → Art109Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 109) "1"
      "建设项目建设、运行过程中产生不符合经审批的生态环境影响报告书、生态环境影响报告表的情形的，建设单位应当组织生态环境影响的后评价，采取改进措施，并报原生态环境影响报告书、生态环境影响报告表审批部门和建设项目审批部门备案；原生态环境影响报告书、生态环境影响报告表审批部门也可以责成建设单位进行生态环境影响的后评价，采取改进措施。")
    "建设运行中产生不符合经审批环评文件情形的，既触发建设单位组织后评价、采取改进措施并向原环评审批部门与建设项目审批部门双备案的法定义务，也触发原环评审批部门责成开展后评价的权限。"
    "向两部门备案为合取要求，仅向单一部门备案不完备。"
    (fun f =>
      ⟨f.nonConformingCircumstanceArises,
       f.nonConformingCircumstanceArises.not.or
         (fsAnd3 f.postEvalAndImprovementDone f.filedWithOriginalEiaApprovingDept
           f.filedWithProjectApprovingDept)⟩)
    (externalFacts := ["是否产生不符合经审批环评文件的情形", "后评价改进及向两部门备案事实"])

theorem art109_post_evaluation_full_spec (f : Art109Facts) :
    ((art109ProjectPostEvaluation.expected f).postEvalAndOrderTriggered = .established ↔
      f.nonConformingCircumstanceArises = .established) ∧
    ((art109ProjectPostEvaluation.expected f).postEvalAndOrderTriggered = .negated ↔
      f.nonConformingCircumstanceArises = .negated) ∧
    ((art109ProjectPostEvaluation.expected f).builderDutyCompliant = .established ↔
      f.nonConformingCircumstanceArises = .negated ∨
      (f.postEvalAndImprovementDone = .established ∧
       f.filedWithOriginalEiaApprovingDept = .established ∧
       f.filedWithProjectApprovingDept = .established)) ∧
    ((art109ProjectPostEvaluation.expected f).builderDutyCompliant = .negated ↔
      f.nonConformingCircumstanceArises = .established ∧
      (f.postEvalAndImprovementDone = .negated ∨
       f.filedWithOriginalEiaApprovingDept = .negated ∨
       f.filedWithProjectApprovingDept = .negated)) := by
  simp [art109ProjectPostEvaluation, LegalModel.literal, fs_or_eq_established_iff,
    fs_or_eq_negated_iff, fsAnd3_est, fsAnd3_neg,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第110条：建设项目投产使用后跟踪检查及严重污染破坏查因查责要件。 -/
@[legal_model] structure Art110Facts where
  projectPutIntoProductionOrUse : FactStatus
  trackingInspectionConducted : FactStatus
  seriousPollutionOrEcoDamageCaused : FactStatus
  causeAndLiabilityInvestigated : FactStatus
  deriving DecidableEq, Repr

/-- 第110条双输出：`(投产使用后跟踪检查义务履行, 造成严重污染或破坏时查清原因查明责任义务履行)`。 -/
@[legal_model] structure Art110Outcome where
  trackingInspectionMet : FactStatus
  seriousHarmInvestigationMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art110PostCommissionTracking : LegalModel (Art110Facts → Art110Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 110) "1"
      "生态环境主管部门应当对建设项目投入生产或者使用后所产生的生态环境影响进行跟踪检查，对造成严重环境污染或者生态破坏的，应当查清原因、查明责任。")
    "项目投入生产或使用后，生态环境主管部门须进行跟踪检查；对造成严重环境污染或生态破坏的，须进一步查清原因、查明责任。"
    "未投入生产或使用的在建项目适用第108、109条而非本条投产后跟踪检查。"
    (fun f =>
      ⟨f.projectPutIntoProductionOrUse.not.or f.trackingInspectionConducted,
       (f.projectPutIntoProductionOrUse.and f.seriousPollutionOrEcoDamageCaused).not.or
         f.causeAndLiabilityInvestigated⟩)
    (externalFacts := ["项目是否投入生产或使用", "跟踪检查落实情况", "是否造成严重污染破坏及是否查清原因查明责任"])

theorem art110_post_commission_tracking_full_spec (f : Art110Facts) :
    ((art110PostCommissionTracking.expected f).trackingInspectionMet = .established ↔
      f.projectPutIntoProductionOrUse = .negated ∨ f.trackingInspectionConducted = .established) ∧
    ((art110PostCommissionTracking.expected f).trackingInspectionMet = .negated ↔
      f.projectPutIntoProductionOrUse = .established ∧ f.trackingInspectionConducted = .negated) ∧
    ((art110PostCommissionTracking.expected f).seriousHarmInvestigationMet = .established ↔
      f.projectPutIntoProductionOrUse = .negated ∨
      f.seriousPollutionOrEcoDamageCaused = .negated ∨
      f.causeAndLiabilityInvestigated = .established) ∧
    ((art110PostCommissionTracking.expected f).seriousHarmInvestigationMet = .negated ↔
      f.projectPutIntoProductionOrUse = .established ∧
      f.seriousPollutionOrEcoDamageCaused = .established ∧
      f.causeAndLiabilityInvestigated = .negated) := by
  simp [art110PostCommissionTracking, LegalModel.literal, fs_or_eq_established_iff,
    fs_or_eq_negated_iff, fs_and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff, and_assoc, or_assoc]

/-- 跨条不对称定理（第95条 ↔ 第101条）：按第95条分类管理，仅重大影响（编制报告书）项目在非不予公开情形下触发第101条报批前说明情况与三类主体征求意见义务；
轻度影响（报告表）与影响很小（登记表）项目均不触发第101条强制报批前征求意见。 -/
theorem art95_art101_consultation_tier_asymmetry (d : ProjectImpactDegree)
    (exempt explained units experts pub attached : FactStatus) :
    let doc := art95ClassifiedEiaDocument.expected d
    let out := art101ProjectPublicConsultation.expected
      ⟨doc, exempt, explained, units, experts, pub, attached⟩
    (d = .major → (out.consultationRequired = .established ↔ exempt = .negated)) ∧
    (d ≠ .major → out.consultationRequired = .negated) := by
  cases d <;> cases exempt <;>
    simp [art95ClassifiedEiaDocument, art101ProjectPublicConsultation,
      LegalModel.withExpected, LegalModel.literal, FactStatus.and, FactStatus.not]

/-- 第101条完整程序对照回归：全套五步完成合规；仅漏说明或任一类对象征询或附具说明即判否；仅单步待核保留未定；报告表项目不触发。 -/
example :
    art101ProjectPublicConsultation.expected
      ⟨.reportBook, .negated, .established, .established, .established, .established, .established⟩ =
      ⟨.established, .established⟩ ∧
    art101ProjectPublicConsultation.expected
      ⟨.reportBook, .negated, .negated, .established, .established, .established, .established⟩ =
      ⟨.established, .negated⟩ ∧
    art101ProjectPublicConsultation.expected
      ⟨.reportBook, .negated, .established, .negated, .established, .established, .established⟩ =
      ⟨.established, .negated⟩ ∧
    art101ProjectPublicConsultation.expected
      ⟨.reportBook, .negated, .established, .established, .negated, .established, .established⟩ =
      ⟨.established, .negated⟩ ∧
    art101ProjectPublicConsultation.expected
      ⟨.reportBook, .negated, .established, .established, .established, .negated, .established⟩ =
      ⟨.established, .negated⟩ ∧
    art101ProjectPublicConsultation.expected
      ⟨.reportBook, .negated, .established, .established, .undetermined, .established, .established⟩ =
      ⟨.established, .undetermined⟩ ∧
    art101ProjectPublicConsultation.expected
      ⟨.reportBook, .negated, .established, .established, .established, .established, .negated⟩ =
      ⟨.established, .negated⟩ ∧
    art101ProjectPublicConsultation.expected
      ⟨.reportForm, .negated, .negated, .negated, .negated, .negated, .negated⟩ =
      ⟨.negated, .established⟩ := by
  decide

end CnLaw.Semantics.Ecology.EcologyCodeBook1.ImpactAssessmentProjects
