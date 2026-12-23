import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Ecology.EcologyCodeBook1.Common

/-!
# 《中华人民共和国生态环境法典》第一编总则：监督管理制度（上）（第24至39条）

- **正式法名**：《中华人民共和国生态环境法典》（全国目录 `cn_07_001`）
- **版本与施行**：2026年3月12日通过，2026年8月15日施行；逐字核对固定镜像
  `lexifina/china-law@8cfb75cfc5/法律/生态环境法典`（第24至39条）。
- **已建模条款**：第二章第二节前半部（第24至39条，共16条），涵盖分区域差异化精准管控、
  监管能力数字化智能化、经济技术政策生态影响评估与听取意见、目标责任考核与结果公开、
  中央与省级两级生态环境保护督察体制、被督察对象整改方案五要件与追责、县级以上政府向人大与常委会双轨报告、
  生态环境司法保障、损害赔偿与公益诉讼、行政/监察/审判/检察四机关协同、领导干部自然资源资产离任审计、
  山水林田湖草沙一体化修复、主体功能区制度、资源总量管理与节约、产权委托代理与有偿使用、生态产品价值实现机制。
-/

namespace CnLaw.Semantics.Ecology.EcologyCodeBook1.SupervisionSystemsA

open CnLaw CnLaw.Organization CnLaw.LegalModel
open CnLaw.Semantics.Ecology.EcologyCodeBook1

/-- 第24条：分区域差异化精准管控与制度衔接要件。 -/
@[legal_model] structure Art24Facts where
  zonedDifferentiatedPrecise : FactStatus
  aboveBelowAndLandSeaCoordinated : FactStatus
  planStandardMonitoringAligned : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art24PrecisionSupervision : LegalModel (Art24Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 24) "1"
      "国家坚持分区域、差异化、精准管控，实施地上地下、陆海统筹、区域联动的生态环境监督管理制度，加强规划、标准、监测等监督管理制度的衔接协调。")
    "第24条要求生态环境监管制度同时体现分区域差异化精准管控、地上地下陆海统筹区域联动以及规划标准监测衔接协调。"
    "属监管体系总体要求，具体分区管控由第66至67条细化。"
    (fun f => fsAnd3 f.zonedDifferentiatedPrecise f.aboveBelowAndLandSeaCoordinated
      f.planStandardMonitoringAligned)
    (externalFacts := ["监管制度是否落实精准管控、陆海统筹及规划标准监测衔接"])

theorem art24_precision_supervision_full_spec (f : Art24Facts) :
    (art24PrecisionSupervision.expected f = .established ↔
      f.zonedDifferentiatedPrecise = .established ∧
      f.aboveBelowAndLandSeaCoordinated = .established ∧
      f.planStandardMonitoringAligned = .established) ∧
    (art24PrecisionSupervision.expected f = .negated ↔
      f.zonedDifferentiatedPrecise = .negated ∨
      f.aboveBelowAndLandSeaCoordinated = .negated ∨
      f.planStandardMonitoringAligned = .negated) := by
  simp [art24PrecisionSupervision, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-- 第25条：监管能力建设与信息化数字化智能化提升要件。 -/
@[legal_model] structure Art25Facts where
  isGovOrRelevantDept : FactStatus
  strengthensCapacityBuilding : FactStatus
  improvesInfoDigitalSmartLevel : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art25SupervisionCapacity : LegalModel (Art25Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 25) "1"
      "各级人民政府及其有关部门应当加强生态环境保护监督管理能力建设，提高生态环境保护监督管理信息化、数字化、智能化水平。")
    "各级人民政府及其有关部门须同步推进监管能力建设及信息化、数字化、智能化水平提升。"
    "具体信息化系统采购与安全要求另见第11条与第131条。"
    (fun f => fsAnd3 f.isGovOrRelevantDept f.strengthensCapacityBuilding f.improvesInfoDigitalSmartLevel)
    (externalFacts := ["主体是否为各级政府及其有关部门", "监管能力与数字化智能化建设事实"])

theorem art25_supervision_capacity_full_spec (f : Art25Facts) :
    (art25SupervisionCapacity.expected f = .established ↔
      f.isGovOrRelevantDept = .established ∧
      f.strengthensCapacityBuilding = .established ∧
      f.improvesInfoDigitalSmartLevel = .established) ∧
    (art25SupervisionCapacity.expected f = .negated ↔
      f.isGovOrRelevantDept = .negated ∨
      f.strengthensCapacityBuilding = .negated ∨
      f.improvesInfoDigitalSmartLevel = .negated) := by
  simp [art25SupervisionCapacity, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-- 第26条：制定经济技术政策和措施的生态考量与专家/有关方面征求意见要件。 -/
@[legal_model] structure Art26Facts where
  isStateCouncilDeptOrCountyAboveLocalGov : FactStatus
  formulatesEconOrTechPolicy : FactStatus
  fullyConsidersEcoImpact : FactStatus
  solicitsPartiesAndExpertsOpinions : FactStatus
  deriving DecidableEq, Repr

/-- 第26条双输出：`(触发政策制定生态考量与征求意见义务, 已满足第26条程序与实体要求)`。 -/
@[legal_model] structure Art26Outcome where
  obligationTriggered : FactStatus
  procedureCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art26PolicyEcoConsideration : LegalModel (Art26Facts → Art26Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 26) "1"
      "国务院有关部门和县级以上地方人民政府组织制定经济、技术政策和措施，应当充分考虑对生态环境的影响，听取有关方面和专家的意见。")
    "国务院有关部门和县级以上地方人民政府组织制定经济、技术政策措施时，须同时充分考虑生态环境影响并听取有关方面和专家意见。"
    "不适用于乡级政府，亦不替代第86至94条法定规划环评程序。"
    (fun f =>
      let trig := f.isStateCouncilDeptOrCountyAboveLocalGov.and f.formulatesEconOrTechPolicy
      ⟨trig, fsAnd3 trig f.fullyConsidersEcoImpact f.solicitsPartiesAndExpertsOpinions⟩)
    (externalFacts := ["制定主体层级及政策性质", "是否充分考虑生态环境影响并听取有关方面与专家意见"])

theorem art26_policy_consideration_full_spec (f : Art26Facts) :
    ((art26PolicyEcoConsideration.expected f).obligationTriggered = .established ↔
      f.isStateCouncilDeptOrCountyAboveLocalGov = .established ∧
      f.formulatesEconOrTechPolicy = .established) ∧
    ((art26PolicyEcoConsideration.expected f).obligationTriggered = .negated ↔
      f.isStateCouncilDeptOrCountyAboveLocalGov = .negated ∨
      f.formulatesEconOrTechPolicy = .negated) ∧
    ((art26PolicyEcoConsideration.expected f).procedureCompliant = .established ↔
      f.isStateCouncilDeptOrCountyAboveLocalGov = .established ∧
      f.formulatesEconOrTechPolicy = .established ∧
      f.fullyConsidersEcoImpact = .established ∧
      f.solicitsPartiesAndExpertsOpinions = .established) ∧
    ((art26PolicyEcoConsideration.expected f).procedureCompliant = .negated ↔
      f.isStateCouncilDeptOrCountyAboveLocalGov = .negated ∨
      f.formulatesEconOrTechPolicy = .negated ∨
      f.fullyConsidersEcoImpact = .negated ∨
      f.solicitsPartiesAndExpertsOpinions = .negated) := by
  simp [art26PolicyEcoConsideration, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    fs_and_eq_established_iff, fs_and_eq_negated_iff, and_assoc, or_assoc]

/-- 第27条：生态环境保护目标责任制、考核评价与结果公开要件。 -/
@[legal_model] structure Art27Facts where
  includesEcoTargetCompletion : FactStatus
  targetedEffectiveNoFormalism : FactStatus
  resultsDisclosedToPublic : FactStatus
  deriving DecidableEq, Repr

/-- 第27条双输出：`(考核评价内容与方式合规, 考核结果公开合规)`。 -/
@[legal_model] structure Art27Outcome where
  evaluationCompliant : FactStatus
  disclosureCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art27TargetEvaluation : LegalModel (Art27Facts → Art27Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 27) "1"
      "国家实行生态环境保护目标责任制和考核评价制度，将生态环境保护目标完成情况纳入考核评价内容。考核评价工作应当增强针对性、实效性，力戒形式主义。考核结果应当向社会公开。")
    "第27条要求考核评价将目标完成情况纳入内容、增强针对性实效性力戒形式主义，并强制向社会公开考核结果。"
    "未向社会公开考核结果即使内部考核合规亦构成公开义务瑕疵。"
    (fun f => ⟨f.includesEcoTargetCompletion.and f.targetedEffectiveNoFormalism,
      f.resultsDisclosedToPublic⟩)
    (externalFacts := ["考核指标是否纳入目标完成情况、是否力戒形式主义及结果是否向社会公开"])

theorem art27_target_evaluation_full_spec (f : Art27Facts) :
    ((art27TargetEvaluation.expected f).evaluationCompliant = .established ↔
      f.includesEcoTargetCompletion = .established ∧ f.targetedEffectiveNoFormalism = .established) ∧
    ((art27TargetEvaluation.expected f).evaluationCompliant = .negated ↔
      f.includesEcoTargetCompletion = .negated ∨ f.targetedEffectiveNoFormalism = .negated) ∧
    ((art27TargetEvaluation.expected f).disclosureCompliant = .established ↔
      f.resultsDisclosedToPublic = .established) ∧
    ((art27TargetEvaluation.expected f).disclosureCompliant = .negated ↔
      f.resultsDisclosedToPublic = .negated) := by
  simp [art27TargetEvaluation, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第28条明列的生态环境保护两级督察体制层级。 -/
@[legal_model, legal_non_action] inductive InspectionTier where
  | central
  | provincial
  deriving DecidableEq, Repr

@[legal_model] def art28InspectionTiers : LegalModel (List InspectionTier) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 28) "1"
      "国家建立健全生态环境保护督察制度，对有关方面履行生态文明建设和生态环境保护责任组织开展全面督察。生态环境保护督察实行中央和省、自治区、直辖市两级督察体制。")
    "生态环境保护督察严格实行中央与省、自治区、直辖市两级体制。"
    "设区的市级及县级人民政府不享有第28条法定独立督察层级。"
    [.central, .provincial]

@[legal_model] def art28InspectionTierTerms : LegalModel.EnumerationMapping art28InspectionTiers :=
  art28InspectionTiers.mapAtoms [
    ("中央", .central),
    ("省、自治区、直辖市", .provincial)
  ]

/-- 第28条：督察主体层级合法性与全面督察要件。 -/
@[legal_model] structure Art28Facts where
  isCentralOrProvincialTier : FactStatus
  auditsEcoCivilizationAndProtectionDuties : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art28EcoInspection : LegalModel (Art28Facts → FactStatus) :=
  art28InspectionTiers.withExpected
    (fun f => f.isCentralOrProvincialTier.and f.auditsEcoCivilizationAndProtectionDuties)
    "仅当由中央或省、自治区、直辖市两级实施且围绕履行生态文明建设和生态环境保护责任开展全面督察时，符合第28条法定督察体制。"
    "具体督察程序与方式另受督察工作条例规范。"

theorem art28_eco_inspection_full_spec (f : Art28Facts) :
    (art28EcoInspection.expected f = .established ↔
      f.isCentralOrProvincialTier = .established ∧
      f.auditsEcoCivilizationAndProtectionDuties = .established) ∧
    (art28EcoInspection.expected f = .negated ↔
      f.isCentralOrProvincialTier = .negated ∨
      f.auditsEcoCivilizationAndProtectionDuties = .negated) := by
  simp [art28EcoInspection, LegalModel.withExpected, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第29条第2款明列的督察整改方案五项法定必备要素。 -/
@[legal_model, legal_non_action] inductive RectificationPlanElement where
  | implementingSubject
  | rectificationTarget
  | rectificationDeadline
  | keyMeasures
  | acceptanceUnit
  deriving DecidableEq, Repr

@[legal_model] def art29RectificationElements : LegalModel (List RectificationPlanElement) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 29) "2"
      "被督察对象收到生态环境保护督察反馈意见后，应当组织编制督察整改方案，针对督察反馈问题逐项明确整改实施主体、整改目标、整改时限、重点措施和验收单位。")
    "第29条第2款要求督察整改方案针对反馈问题逐项载明实施主体、整改目标、整改时限、重点措施和验收单位五项要素。"
    "缺任一项要素即不符合第29条第2款完备性要求。"
    [.implementingSubject, .rectificationTarget, .rectificationDeadline, .keyMeasures, .acceptanceUnit]

@[legal_model] def art29RectificationElementTerms :
    LegalModel.EnumerationMapping art29RectificationElements :=
  art29RectificationElements.mapAtoms [
    ("整改实施主体", .implementingSubject),
    ("整改目标", .rectificationTarget),
    ("整改时限", .rectificationDeadline),
    ("重点措施", .keyMeasures),
    ("验收单位", .acceptanceUnit)
  ]

/-- 第29条：被督察对象配合、整改方案五要素及失职追责要件。 -/
@[legal_model] structure Art29Facts where
  isInspectedEntity : FactStatus
  cooperatesWithInspection : FactStatus
  receivedFeedback : FactStatus
  hasSubject : FactStatus
  hasTarget : FactStatus
  hasDeadline : FactStatus
  hasKeyMeasures : FactStatus
  hasAcceptanceUnit : FactStatus
  majorProblemOrDerelictionFound : FactStatus
  deriving DecidableEq, Repr

/-- 第29条三输出：`(配合督察合规, 整改方案五要素完备, 触发追责问责)`。 -/
@[legal_model] structure Art29Outcome where
  cooperationMet : FactStatus
  rectificationPlanComplete : FactStatus
  accountabilityTriggered : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art29InspectionRectification : LegalModel (Art29Facts → Art29Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 29) "1" "被督察对象应当自觉接受生态环境保护督察，积极配合督察工作。")
    "被督察对象须配合督察；收到反馈意见后所编整改方案须逐项齐备五要素；督察及整改中发现重要问题及失职失责的触发按国家规定追责问责。"
    "具体党纪政务处分档次依国家追责问责规定认定。"
    (supporting := [
      .related art29RectificationElements.reading.source "第29条第2款整改方案五要素。",
      .related
        (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 29) "3" "对生态环境保护督察及整改中发现的重要生态环境问题及其失职失责情况，按照国家规定追责问责。")
        "第29条第3款追责问责规定。"
    ])
    (fun f =>
      let coop := f.isInspectedEntity.and f.cooperatesWithInspection
      let plan := fsAnd6 f.receivedFeedback f.hasSubject f.hasTarget f.hasDeadline
        f.hasKeyMeasures f.hasAcceptanceUnit
      ⟨coop, plan, f.majorProblemOrDerelictionFound⟩)
    (externalFacts := ["被督察主体配合情况、收到反馈意见事实、五项整改要素是否逐项明确、是否存在重要问题及失职失责"])

theorem art29_inspection_rectification_full_spec (f : Art29Facts) :
    ((art29InspectionRectification.expected f).cooperationMet = .established ↔
      f.isInspectedEntity = .established ∧ f.cooperatesWithInspection = .established) ∧
    ((art29InspectionRectification.expected f).cooperationMet = .negated ↔
      f.isInspectedEntity = .negated ∨ f.cooperatesWithInspection = .negated) ∧
    ((art29InspectionRectification.expected f).rectificationPlanComplete = .established ↔
      f.receivedFeedback = .established ∧ f.hasSubject = .established ∧
      f.hasTarget = .established ∧ f.hasDeadline = .established ∧
      f.hasKeyMeasures = .established ∧ f.hasAcceptanceUnit = .established) ∧
    ((art29InspectionRectification.expected f).rectificationPlanComplete = .negated ↔
      f.receivedFeedback = .negated ∨ f.hasSubject = .negated ∨
      f.hasTarget = .negated ∨ f.hasDeadline = .negated ∨
      f.hasKeyMeasures = .negated ∨ f.hasAcceptanceUnit = .negated) ∧
    ((art29InspectionRectification.expected f).accountabilityTriggered = .established ↔
      f.majorProblemOrDerelictionFound = .established) ∧
    ((art29InspectionRectification.expected f).accountabilityTriggered = .negated ↔
      f.majorProblemOrDerelictionFound = .negated) := by
  simp [art29InspectionRectification, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fsAnd6_est, fsAnd6_neg]

/-- 第30条：县级以上政府向本级人大/常委会年度报告与重大事件及时向常委会报告双轨要件。 -/
@[legal_model] structure Art30Facts where
  isCountyOrAboveGov : FactStatus
  annualReportedToCongress : FactStatus
  annualReportedToStandingCommittee : FactStatus
  majorIncidentOccurred : FactStatus
  timelyReportedIncidentToStandingCommittee : FactStatus
  deriving DecidableEq, Repr

/-- 第30条双输出：`(年度报告合规, 重大事件向常委会及时报告合规)`。 -/
@[legal_model] structure Art30Outcome where
  annualReportCompliant : FactStatus
  majorIncidentReportCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art30CongressReporting : LegalModel (Art30Facts → Art30Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 30) "1"
      "县级以上人民政府应当每年向本级人民代表大会或者人民代表大会常务委员会报告生态环境状况和生态环境保护目标完成情况，对发生的重大生态环境事件应当及时向本级人民代表大会常务委员会报告，依法接受监督。")
    "第30条区分两条受报机关轨道：年度报告可向本级人大或者本级人大常委会作出；发生重大生态环境事件时须及时向本级人大常委会报告。"
    "明确呈现年度报告“人大或者常委会”与重大事件报告“常委会”之法定受报机关不对称。"
    (fun f =>
      let annual := f.isCountyOrAboveGov.and
        (f.annualReportedToCongress.or f.annualReportedToStandingCommittee)
      let incident := fsAnd3 f.isCountyOrAboveGov f.majorIncidentOccurred
        f.timelyReportedIncidentToStandingCommittee
      ⟨annual, incident⟩)
    (externalFacts := ["政府层级", "年度报告提交对象", "是否发生重大生态环境事件及是否及时向本级人大常委会报告"])

theorem art30_congress_reporting_full_spec (f : Art30Facts) :
    ((art30CongressReporting.expected f).annualReportCompliant = .established ↔
      f.isCountyOrAboveGov = .established ∧
      (f.annualReportedToCongress = .established ∨ f.annualReportedToStandingCommittee = .established)) ∧
    ((art30CongressReporting.expected f).annualReportCompliant = .negated ↔
      f.isCountyOrAboveGov = .negated ∨
      (f.annualReportedToCongress = .negated ∧ f.annualReportedToStandingCommittee = .negated)) ∧
    ((art30CongressReporting.expected f).majorIncidentReportCompliant = .established ↔
      f.isCountyOrAboveGov = .established ∧
      f.majorIncidentOccurred = .established ∧
      f.timelyReportedIncidentToStandingCommittee = .established) ∧
    ((art30CongressReporting.expected f).majorIncidentReportCompliant = .negated ↔
      f.isCountyOrAboveGov = .negated ∨
      f.majorIncidentOccurred = .negated ∨
      f.timelyReportedIncidentToStandingCommittee = .negated) := by
  simp [art30CongressReporting, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fsAnd3_est, fsAnd3_neg]

/-- 第31条：生态环境审判与检察监督双轨司法保障要件。 -/
@[legal_model] structure Art31Facts where
  courtStrengthensSpecializedTrial : FactStatus
  procuratorateStrengthensSupervision : FactStatus
  deriving DecidableEq, Repr

/-- 第31条双输出：`(人民法院专业化审判保障, 人民检察院生态环境检察监督保障)`。 -/
@[legal_model] structure Art31Outcome where
  courtGuaranteeMet : FactStatus
  procuratorateGuaranteeMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art31JudicialGuarantee : LegalModel (Art31Facts → Art31Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 31) "2" "人民法院应当加强生态环境审判工作，推进生态环境专业化审判机制建设。")
    "第31条分设人民法院专业化生态环境审判保障与人民检察院生态环境检察监督两项独立司法职责。"
    "具体受案范围与诉讼程序依诉讼法与本法相关分编确定。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 31) "1" "国家加强生态环境司法保障建设。") "第31条第1款司法保障总则。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 31) "3" "人民检察院应当加强生态环境检察工作，强化检察监督。") "第31条第3款检察监督职责。"
    ])
    (fun f => ⟨f.courtStrengthensSpecializedTrial, f.procuratorateStrengthensSupervision⟩)
    (externalFacts := ["法院专业化审判建设与检察院生态环境检察监督落实事实"])

theorem art31_judicial_guarantee_full_spec (f : Art31Facts) :
    ((art31JudicialGuarantee.expected f).courtGuaranteeMet = .established ↔
      f.courtStrengthensSpecializedTrial = .established) ∧
    ((art31JudicialGuarantee.expected f).courtGuaranteeMet = .negated ↔
      f.courtStrengthensSpecializedTrial = .negated) ∧
    ((art31JudicialGuarantee.expected f).procuratorateGuaranteeMet = .established ↔
      f.procuratorateStrengthensSupervision = .established) ∧
    ((art31JudicialGuarantee.expected f).procuratorateGuaranteeMet = .negated ↔
      f.procuratorateStrengthensSupervision = .negated) := by
  simp [art31JudicialGuarantee, LegalModel.literal]

/-- 第32条：生态环境损害赔偿与生态环境公益诉讼双轨救济要件。 -/
@[legal_model] structure Art32Facts where
  ecoDamageCompensationChannel : FactStatus
  ecoPublicInterestLitigationChannel : FactStatus
  protectsStateOrPublicInterest : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art32DamageAndPublicInterest : LegalModel (Art32Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 32) "1" "国家完善生态环境损害赔偿和生态环境公益诉讼制度，维护国家利益、社会公共利益。")
    "生态环境损害赔偿与生态环境公益诉讼两项制度共同服务于维护国家利益与社会公共利益。"
    "两项制度的起诉顺位与衔接规则由专门程序法及司法解释细化。"
    (fun f => (f.ecoDamageCompensationChannel.or f.ecoPublicInterestLitigationChannel).and
      f.protectsStateOrPublicInterest)
    (externalFacts := ["是否适用损害赔偿或公益诉讼路径且旨在维护国家利益或社会公共利益"])

theorem art32_damage_public_interest_full_spec (f : Art32Facts) :
    (art32DamageAndPublicInterest.expected f = .established ↔
      (f.ecoDamageCompensationChannel = .established ∨ f.ecoPublicInterestLitigationChannel = .established) ∧
      f.protectsStateOrPublicInterest = .established) ∧
    (art32DamageAndPublicInterest.expected f = .negated ↔
      (f.ecoDamageCompensationChannel = .negated ∧ f.ecoPublicInterestLitigationChannel = .negated) ∨
      f.protectsStateOrPublicInterest = .negated) := by
  simp [art32DamageAndPublicInterest, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff]

/-- 第33条明列的四类协同配合机关。 -/
@[legal_model, legal_non_action] inductive EnforcementCoordOrgan where
  | administrativeOrgan
  | supervisoryOrgan
  | judicialOrgan
  | procuratorialOrgan
  deriving DecidableEq, Repr

@[legal_model] def art33CoordOrgans : LegalModel (List EnforcementCoordOrgan) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 33) "1"
      "行政机关、监察机关、审判机关和检察机关应当加强协同配合，建立健全案件移送、信息共享等机制，对污染环境、破坏生态等违法行为依法追究法律责任。")
    "第33条明确行政机关、监察机关、审判机关和检察机关四类机关须建立健全案件移送与信息共享协同机制。"
    "各机关仍依各自法定职权追究行政、政务、民事或刑事责任。"
    [.administrativeOrgan, .supervisoryOrgan, .judicialOrgan, .procuratorialOrgan]

@[legal_model] def art33CoordOrganTerms : LegalModel.EnumerationMapping art33CoordOrgans :=
  art33CoordOrgans.mapAtoms [
    ("行政机关", .administrativeOrgan),
    ("监察机关", .supervisoryOrgan),
    ("审判机关", .judicialOrgan),
    ("检察机关", .procuratorialOrgan)
  ]

/-- 第33条四类协同配合机关复用宪法既有国家机关法定类别登记。 -/
@[legal_model, legal_organization_use]
def art33CoordOrganRefs : CnLaw.Organization.OrganizationReferences art33CoordOrganTerms :=
  art33CoordOrganTerms.orgRefs fun
    | .administrativeOrgan => some (.organizationType CnLaw.Semantics.OrganizationAuthority.stateAdministrativeType)
    | .supervisoryOrgan => some (.organizationType CnLaw.Semantics.OrganizationAuthority.supervisionType)
    | .judicialOrgan => some (.organizationType CnLaw.Semantics.OrganizationAuthority.peopleCourtType)
    | .procuratorialOrgan => some (.organizationType CnLaw.Semantics.OrganizationAuthority.peopleProcuratorateType)

/-- 第33条：四机关协同、案件移送与信息共享核对要件。 -/
@[legal_model] structure Art33Facts where
  organ : EnforcementCoordOrgan
  caseTransferMechanismActive : FactStatus
  infoSharingMechanismActive : FactStatus
  lawfullyPursuesViolationLiability : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art33InterOrganCoordination : LegalModel (Art33Facts → FactStatus) :=
  art33CoordOrgans.withExpected
    (fun f => fsAnd3 f.caseTransferMechanismActive f.infoSharingMechanismActive
      f.lawfullyPursuesViolationLiability)
    "四类机关须同时落实案件移送、信息共享与依法追责机制。"
    "不改变刑事立案、监察管辖与行政处罚的各自法定管辖规则。"

theorem art33_inter_organ_coord_full_spec (f : Art33Facts) :
    (art33InterOrganCoordination.expected f = .established ↔
      f.caseTransferMechanismActive = .established ∧
      f.infoSharingMechanismActive = .established ∧
      f.lawfullyPursuesViolationLiability = .established) ∧
    (art33InterOrganCoordination.expected f = .negated ↔
      f.caseTransferMechanismActive = .negated ∨
      f.infoSharingMechanismActive = .negated ∨
      f.lawfullyPursuesViolationLiability = .negated) := by
  simp [art33InterOrganCoordination, LegalModel.withExpected, fsAnd3_est, fsAnd3_neg]

/-- 第34条：领导干部自然资源资产离任审计要件。 -/
@[legal_model] structure Art34Facts where
  isLeadingCadreLeavingOffice : FactStatus
  auditsResourceAssetManagement : FactStatus
  auditsEcoProtectionResponsibility : FactStatus
  deriving DecidableEq, Repr

/-- 第34条双输出：`(触发离任审计, 审计内容双项完备)`。 -/
@[legal_model] structure Art34Outcome where
  auditTriggered : FactStatus
  auditScopeComplete : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art34DepartureAudit : LegalModel (Art34Facts → Art34Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 34) "1"
      "国家实行自然资源资产离任审计，对领导干部履行自然资源资产管理和生态环境保护责任情况进行审计。")
    "领导干部离任时实行自然资源资产离任审计，审计范围须同时覆盖自然资源资产管理责任与生态环境保护责任两项履职情况。"
    "不替代审计法关于审计机关管辖与程序的专门规定。"
    (fun f =>
      ⟨f.isLeadingCadreLeavingOffice,
       fsAnd3 f.isLeadingCadreLeavingOffice f.auditsResourceAssetManagement
         f.auditsEcoProtectionResponsibility⟩)
    (externalFacts := ["是否属应接受离任审计的领导干部", "审计是否涵盖自然资源资产管理与生态环境保护两项责任"])

theorem art34_departure_audit_full_spec (f : Art34Facts) :
    ((art34DepartureAudit.expected f).auditTriggered = .established ↔
      f.isLeadingCadreLeavingOffice = .established) ∧
    ((art34DepartureAudit.expected f).auditTriggered = .negated ↔
      f.isLeadingCadreLeavingOffice = .negated) ∧
    ((art34DepartureAudit.expected f).auditScopeComplete = .established ↔
      f.isLeadingCadreLeavingOffice = .established ∧
      f.auditsResourceAssetManagement = .established ∧
      f.auditsEcoProtectionResponsibility = .established) ∧
    ((art34DepartureAudit.expected f).auditScopeComplete = .negated ↔
      f.isLeadingCadreLeavingOffice = .negated ∨
      f.auditsResourceAssetManagement = .negated ∨
      f.auditsEcoProtectionResponsibility = .negated) := by
  simp [art34DepartureAudit, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-- 第35条：山水林田湖草沙一体化保护与修复要件。 -/
@[legal_model] structure Art35Facts where
  integratedProtectionRestoration : FactStatus
  naturalRecoveryPrimary : FactStatus
  combinedWithArtificialRestoration : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art35IntegratedRestoration : LegalModel (Art35Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 35) "1"
      "国家加强生态的保护与修复，坚持山水林田湖草沙一体化保护与修复，实行自然恢复为主、自然恢复与人工修复相结合的系统治理。")
    "生态保护修复须坚持山水林田湖草沙一体化与自然恢复为主、自然恢复与人工修复相结合的系统治理原则。"
    "具体工程技术方案依生态保护编执行。"
    (fun f => fsAnd3 f.integratedProtectionRestoration f.naturalRecoveryPrimary
      f.combinedWithArtificialRestoration)
    (externalFacts := ["修复方案是否贯彻一体化与自然恢复为主、人工修复结合原则"])

theorem art35_integrated_restoration_full_spec (f : Art35Facts) :
    (art35IntegratedRestoration.expected f = .established ↔
      f.integratedProtectionRestoration = .established ∧
      f.naturalRecoveryPrimary = .established ∧
      f.combinedWithArtificialRestoration = .established) ∧
    (art35IntegratedRestoration.expected f = .negated ↔
      f.integratedProtectionRestoration = .negated ∨
      f.naturalRecoveryPrimary = .negated ∨
      f.combinedWithArtificialRestoration = .negated) := by
  simp [art35IntegratedRestoration, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-- 第36条明列的主体功能区定位类别（含“等”开放兜底）。 -/
@[legal_model, legal_non_action] inductive MainFunctionalZoneKind where
  | urbanizedArea
  | majorAgriculturalArea
  | keyEcologicalZone
  | otherFunctionalZone
  deriving DecidableEq, Repr

@[legal_model] def art36FunctionalZones : LegalModel (List MainFunctionalZoneKind) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 36) "1"
      "国家健全主体功能区制度体系，根据城市化地区、农产品主产区、重点生态功能区等的不同定位，优化国土空间发展格局。")
    "第36条明列城市化地区、农产品主产区、重点生态功能区三类主体功能区定位并保留“等”开放扩展。"
    "各类功能区的具体准入与开发强度由国土空间规划细化。"
    [.urbanizedArea, .majorAgriculturalArea, .keyEcologicalZone, .otherFunctionalZone]

@[legal_model] def art36FunctionalZoneTerms : LegalModel.EnumerationMapping art36FunctionalZones :=
  art36FunctionalZones.mapAtoms [
    ("城市化地区", .urbanizedArea),
    ("农产品主产区", .majorAgriculturalArea),
    ("重点生态功能区", .keyEcologicalZone),
    ("等", .otherFunctionalZone)
  ]

/-- 第36条：主体功能区定位匹配与空间布局优化要件。 -/
@[legal_model] structure Art36Facts where
  zoneKind : MainFunctionalZoneKind
  matchesZonePositioning : FactStatus
  optimizesSpatialPattern : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art36MainFunctionalZones : LegalModel (Art36Facts → FactStatus) :=
  art36FunctionalZones.withExpected
    (fun f => f.matchesZonePositioning.and f.optimizesSpatialPattern)
    "国土空间开发须符合所属主体功能区定位并优化国土空间发展格局。"
    "仅核对定位匹配与格局优化两项原则性要件。"

theorem art36_functional_zones_full_spec (f : Art36Facts) :
    (art36MainFunctionalZones.expected f = .established ↔
      f.matchesZonePositioning = .established ∧ f.optimizesSpatialPattern = .established) ∧
    (art36MainFunctionalZones.expected f = .negated ↔
      f.matchesZonePositioning = .negated ∨ f.optimizesSpatialPattern = .negated) := by
  simp [art36MainFunctionalZones, LegalModel.withExpected, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第37条：资源总量管理与全面节约制度要件。 -/
@[legal_model] structure Art37Facts where
  totalResourceVolumeManaged : FactStatus
  avoidsResourceWaste : FactStatus
  improvesUtilizationEfficiency : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art37ResourceTotalManagement : LegalModel (Art37Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 37) "1" "国家完善资源总量管理和全面节约制度，避免资源浪费，提高资源利用效率。")
    "资源利用制度须同时满足总量管理、避免浪费与提高利用效率三重要求。"
    "具体用水、用地、用能指标按专门资源法确定。"
    (fun f => fsAnd3 f.totalResourceVolumeManaged f.avoidsResourceWaste f.improvesUtilizationEfficiency)
    (externalFacts := ["是否实行资源总量控制、避免浪费并提高效率"])

theorem art37_resource_total_mgmt_full_spec (f : Art37Facts) :
    (art37ResourceTotalManagement.expected f = .established ↔
      f.totalResourceVolumeManaged = .established ∧
      f.avoidsResourceWaste = .established ∧
      f.improvesUtilizationEfficiency = .established) ∧
    (art37ResourceTotalManagement.expected f = .negated ↔
      f.totalResourceVolumeManaged = .negated ∨
      f.avoidsResourceWaste = .negated ∨
      f.improvesUtilizationEfficiency = .negated) := by
  simp [art37ResourceTotalManagement, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-- 第38条：自然资源资产产权、委托代理与有偿使用要件。 -/
@[legal_model] structure Art38Facts where
  propertyRightsSystemClear : FactStatus
  entrustedAgencyMechanismInPlace : FactStatus
  paidUseImplemented : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art38ResourcePropertyRights : LegalModel (Art38Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 38) "1"
      "国家健全自然资源资产产权制度和管理制度体系，完善全民所有自然资源资产所有权委托代理机制，推进自然资源有偿使用。")
    "自然资源资产管理制度统筹产权明晰、全民所有资产所有权委托代理与有偿使用三项支柱。"
    "有偿使用的具体出让金或税费标准由专门法规确定。"
    (fun f => fsAnd3 f.propertyRightsSystemClear f.entrustedAgencyMechanismInPlace f.paidUseImplemented)
    (externalFacts := ["自然资源资产产权、委托代理机制与有偿使用落实事实"])

theorem art38_resource_property_rights_full_spec (f : Art38Facts) :
    (art38ResourcePropertyRights.expected f = .established ↔
      f.propertyRightsSystemClear = .established ∧
      f.entrustedAgencyMechanismInPlace = .established ∧
      f.paidUseImplemented = .established) ∧
    (art38ResourcePropertyRights.expected f = .negated ↔
      f.propertyRightsSystemClear = .negated ∨
      f.entrustedAgencyMechanismInPlace = .negated ∨
      f.paidUseImplemented = .negated) := by
  simp [art38ResourcePropertyRights, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-- 第39条：生态产品价值实现机制要件。 -/
@[legal_model] structure Art39Facts where
  diversifiedRealizationPaths : FactStatus
  advancesEcoIndustrialization : FactStatus
  advancesIndustrialEcologization : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art39EcoProductValue : LegalModel (Art39Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 39) "1"
      "国家健全生态产品价值实现机制，形成多元化的生态产品价值实现路径，推进生态产业化和产业生态化。")
    "生态产品价值实现机制涵盖多元化路径、生态产业化与产业生态化三项核心要素。"
    "与第六章生态保护补偿中购买生态产品和服务机制衔接。"
    (fun f => fsAnd3 f.diversifiedRealizationPaths f.advancesEcoIndustrialization
      f.advancesIndustrialEcologization)
    (externalFacts := ["生态产品价值实现路径、生态产业化及产业生态化推进事实"])

theorem art39_eco_product_value_full_spec (f : Art39Facts) :
    (art39EcoProductValue.expected f = .established ↔
      f.diversifiedRealizationPaths = .established ∧
      f.advancesEcoIndustrialization = .established ∧
      f.advancesIndustrialEcologization = .established) ∧
    (art39EcoProductValue.expected f = .negated ↔
      f.diversifiedRealizationPaths = .negated ∨
      f.advancesEcoIndustrialization = .negated ∨
      f.advancesIndustrialEcologization = .negated) := by
  simp [art39EcoProductValue, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

end CnLaw.Semantics.Ecology.EcologyCodeBook1.SupervisionSystemsA
