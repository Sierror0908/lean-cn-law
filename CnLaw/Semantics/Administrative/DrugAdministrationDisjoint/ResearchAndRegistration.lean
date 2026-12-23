import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Administrative.DrugAdministrationDisjoint.Common

/-!
# 《中华人民共和国药品管理法》第二章 药品研制和注册（未认领条款：第 16 至 18、20 至 25、27 至 29 条）

- **正式法名**：《中华人民共和国药品管理法》（全国目录 `cn_04_007`）
- **版本与施行**：2019 年 8 月 26 日修订，2019 年 12 月 1 日施行（版本键 `2019-12-01`；
  原文逐字核对固定镜像 `lexifina/china-law@8cfb75cfc5/法律/药品管理法`）。
- **已建模条款**：第二章未覆盖的 12 条（第 16 至 18 条、第 20 至 25 条、第 27 至 29 条）。
  第 19 条与第 26 条已由主干既有模块 `CnLaw.Semantics.Administrative.DrugAdministration.MarketAccess` 覆盖，本模块严格隔离不重复登记。
- **阅读导航**：
  1. 第 16 至 18 条：临床价值导向新药创新、中药传承评价体系、儿童用药品优先审评审批；
     药物研制遵守 GLP/GCP；非临床研究条件与数据资料样品真实性；
  2. 第 20 至 23 条：临床试验伦理委员会审查同意、受试者或监护人知情同意、试验期间安全风险调整/暂停/终止并报告、
     严重危及生命且无有效治疗手段药物的院内同病情拓展性临床使用五重门禁；
  3. 第 24 至 25 条与第 27 至 29 条：境内上市注册审批及未实施审批管理中药材/中药饮片除外例外、
     注册双维审评与原料药/辅料/包材/标准工艺标签说明书关联审评审批、审评结论依法公开与商业秘密保密双轨义务、
     国家药品标准与经核准更高标准之阶梯适用规则、药品通用名称不得作为药品商标使用的绝对排他禁令。
-/

namespace CnLaw.Semantics.Administrative.DrugAdministrationDisjoint.ResearchAndRegistration

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.LegalModel
open CnLaw.Semantics.Administrative.DrugAdministrationDisjoint

/-! ## 第 16 至 18 条：创新激励、儿童药优先审评审批与非临床研究规范 -/

/-- 第 16 条：药物创新支持与儿童用药品优先审评审批要件。 -/
@[legal_model] structure Art16Facts where
  isPediatricDrug : FactStatus
  fitsChildPhysiologicalCharacteristics : FactStatus
  isNewVarietyDosageFormOrSpec : FactStatus
  isClinicalValueOrientedInnovation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art16Outcome where
  pediatricPriorityReviewQualified : FactStatus
  innovationSupportQualified : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art16InnovationAndPediatricPriority : LegalModel (Art16Facts → Art16Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 16) "1"
      "国家支持以临床价值为导向、对人的疾病具有明确或者特殊疗效的药物创新，鼓励具有新的治疗机理、治疗严重危及生命的疾病或者罕见病、对人体具有多靶向系统性调节干预功能等的新药研制，推动药品技术进步。")
    "国家支持以临床价值为导向的药物创新与中药传承创新，对符合儿童生理特征的儿童用药品新品种、剂型和规格予以优先审评审批。"
    "短缺药品、防治重大传染病和罕见病新药的优先审评审批另见第96条。"
    (fun f =>
      let pediatricPriority := FactStatus.all
        [f.isPediatricDrug, f.fitsChildPhysiologicalCharacteristics, f.isNewVarietyDosageFormOrSpec]
      ⟨pediatricPriority, f.isClinicalValueOrientedInnovation.or pediatricPriority⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 16) "2"
        "国家鼓励运用现代科学技术和传统中药研究方法开展中药科学技术研究和药物开发，建立和完善符合中药特点的技术评价体系，促进中药传承创新。")
        "第2款规定中药科技研发与符合中药特点的技术评价体系。",
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 16) "3"
        "国家采取有效措施，鼓励儿童用药品的研制和创新，支持开发符合儿童生理特征的儿童用药品新品种、剂型和规格，对儿童用药品予以优先审评审批。")
        "第3款确立儿童用药品优先审评审批规则。"
    ])
    (externalFacts := ["是否为儿童用药品", "是否符合儿童生理特征", "是否为新品种/剂型/规格", "是否属于临床价值导向药物创新"])

theorem art16_pediatric_priority_iff (f : Art16Facts) :
    ((art16InnovationAndPediatricPriority.expected f).pediatricPriorityReviewQualified = .established ↔
      f.isPediatricDrug = .established ∧ f.fitsChildPhysiologicalCharacteristics = .established ∧
      f.isNewVarietyDosageFormOrSpec = .established) ∧
    ((art16InnovationAndPediatricPriority.expected f).pediatricPriorityReviewQualified = .negated ↔
      f.isPediatricDrug = .negated ∨ f.fitsChildPhysiologicalCharacteristics = .negated ∨
      f.isNewVarietyDosageFormOrSpec = .negated) := by
  simp [art16InnovationAndPediatricPriority, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff]

/-- 第 17 条：药品研制活动遵守 GLP、GCP 与持续合规要件。 -/
@[legal_model] structure Art17Facts where
  compliesWithGlp : FactStatus
  compliesWithGcp : FactStatus
  continuousStatutoryCompliance : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17ResearchQualityNorms : LegalModel (Art17Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 17) "1"
      "从事药品研制活动，应当遵守药物非临床研究质量管理规范、药物临床试验质量管理规范，保证药品研制全过程持续符合法定要求。")
    "从事药品研制活动须遵守药物非临床研究质量管理规范（GLP）和药物临床试验质量管理规范（GCP），保证全过程持续符合法定要求。"
    "未遵守 GLP、GCP 的行政处罚与五年禁业后果见第126条。"
    (fun f => FactStatus.all [f.compliesWithGlp, f.compliesWithGcp, f.continuousStatutoryCompliance])
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 17) "2"
        "药物非临床研究质量管理规范、药物临床试验质量管理规范由国务院药品监督管理部门会同国务院有关部门制定。")
        "第2款明确 GLP 与 GCP 联合制定主体。"
    ])
    (externalFacts := ["是否遵守 GLP", "是否遵守 GCP", "是否保证研制全过程持续符合法定要求"])

theorem art17_research_norms_iff (f : Art17Facts) :
    (art17ResearchQualityNorms.expected f = .established ↔
      f.compliesWithGlp = .established ∧ f.compliesWithGcp = .established ∧
      f.continuousStatutoryCompliance = .established) ∧
    (art17ResearchQualityNorms.expected f = .negated ↔
      f.compliesWithGlp = .negated ∨ f.compliesWithGcp = .negated ∨
      f.continuousStatutoryCompliance = .negated) := by
  simp [art17ResearchQualityNorms, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff]

/-- 第 18 条：药物非临床研究条件与数据资料样品真实性要件。 -/
@[legal_model] structure Art18Facts where
  compliesWithNationalProvisions : FactStatus
  hasCommensurateStaffSiteEquipmentSystems : FactStatus
  guaranteesDataMaterialsSamplesAuthenticity : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art18NonClinicalResearchConditions : LegalModel (Art18Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 18) "1"
      "开展药物非临床研究，应当符合国家有关规定，有与研究项目相适应的人员、场地、设备、仪器和管理制度，保证有关数据、资料和样品的真实性。")
    "开展药物非临床研究须同时符合国家规定、具备与项目相适应的人员场地设备仪器与管理制度，并保证数据、资料和样品真实性。"
    "提供虚假数据资料样品骗取许可的罚则另见第123条（另案专题覆盖，本专题不重复建模）。"
    (fun f => FactStatus.all
      [f.compliesWithNationalProvisions, f.hasCommensurateStaffSiteEquipmentSystems,
       f.guaranteesDataMaterialsSamplesAuthenticity])
    (externalFacts := ["是否符合国家有关规定", "是否具备相适应的人员场地设备仪器和管理制度", "是否保证数据资料和样品真实性"])

theorem art18_non_clinical_iff (f : Art18Facts) :
    (art18NonClinicalResearchConditions.expected f = .established ↔
      f.compliesWithNationalProvisions = .established ∧
      f.hasCommensurateStaffSiteEquipmentSystems = .established ∧
      f.guaranteesDataMaterialsSamplesAuthenticity = .established) ∧
    (art18NonClinicalResearchConditions.expected f = .negated ↔
      f.compliesWithNationalProvisions = .negated ∨
      f.hasCommensurateStaffSiteEquipmentSystems = .negated ∨
      f.guaranteesDataMaterialsSamplesAuthenticity = .negated) := by
  simp [art18NonClinicalResearchConditions, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff]

/-! ## 第 20 至 23 条：临床试验伦理、知情同意、风险处置与拓展性同情用药 -/

/-- 第 20 条：临床试验伦理审查与伦理委员会独立公正监督要件。 -/
@[legal_model] structure Art20Facts where
  compliesWithEthicalPrinciples : FactStatus
  hasClinicalTrialProtocol : FactStatus
  approvedByEthicsCommittee : FactStatus
  ethicsReviewIndependentObjectiveFair : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art20EthicsCommitteeReview : LegalModel (Art20Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 20) "1"
      "开展药物临床试验，应当符合伦理原则，制定临床试验方案，经伦理委员会审查同意。")
    "开展药物临床试验必须符合伦理原则、制定临床试验方案并经独立客观公正运作的伦理委员会审查同意。"
    "临床试验的行政审批与生物等效性试验备案规则见既有模块第19条模型。"
    (fun f => FactStatus.all
      [f.compliesWithEthicalPrinciples, f.hasClinicalTrialProtocol,
       f.approvedByEthicsCommittee, f.ethicsReviewIndependentObjectiveFair])
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 20) "2"
        "伦理委员会应当建立伦理审查工作制度，保证伦理审查过程独立、客观、公正，监督规范开展药物临床试验，保障受试者合法权益，维护社会公共利益。")
        "第2款明确伦理委员会工作制度及独立客观公正监督义务。"
    ])
    (externalFacts := ["是否符合伦理原则", "是否制定试验方案", "是否经伦理委员会审查同意", "伦理审查是否独立客观公正"])

theorem art20_ethics_review_iff (f : Art20Facts) :
    (art20EthicsCommitteeReview.expected f = .established ↔
      f.compliesWithEthicalPrinciples = .established ∧ f.hasClinicalTrialProtocol = .established ∧
      f.approvedByEthicsCommittee = .established ∧
      f.ethicsReviewIndependentObjectiveFair = .established) ∧
    (art20EthicsCommitteeReview.expected f = .negated ↔
      f.compliesWithEthicalPrinciples = .negated ∨ f.hasClinicalTrialProtocol = .negated ∨
      f.approvedByEthicsCommittee = .negated ∨
      f.ethicsReviewIndependentObjectiveFair = .negated) := by
  simp [art20EthicsCommitteeReview, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff]

/-- 第 21 条：临床试验受试者知情同意与权益保护要件。 -/
@[legal_model] structure Art21Facts where
  truthfullyExplainedPurposeAndRisks : FactStatus
  voluntarySignedInformedConsent : FactStatus
  effectiveMeasuresProtectSubjectRights : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art21InformedConsent : LegalModel (Art21Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 21) "1"
      "实施药物临床试验，应当向受试者或者其监护人如实说明和解释临床试验的目的和风险等详细情况，取得受试者或者其监护人自愿签署的知情同意书，并采取有效措施保护受试者合法权益。")
    "实施药物临床试验须同时满足向受试者或其监护人如实说明目的与风险、取得自愿签署的知情同意书及采取有效保护措施三要件。"
    "无民事行为能力或限制民事行为能力受试者的监护人代签效力衔接民法典监护规则。"
    (fun f => FactStatus.all
      [f.truthfullyExplainedPurposeAndRisks, f.voluntarySignedInformedConsent,
       f.effectiveMeasuresProtectSubjectRights])
    (externalFacts := ["是否如实说明目的和风险", "是否取得受试者或其监护人自愿签署的知情同意书", "是否采取有效措施保护受试者合法权益"])

theorem art21_informed_consent_iff (f : Art21Facts) :
    (art21InformedConsent.expected f = .established ↔
      f.truthfullyExplainedPurposeAndRisks = .established ∧
      f.voluntarySignedInformedConsent = .established ∧
      f.effectiveMeasuresProtectSubjectRights = .established) ∧
    (art21InformedConsent.expected f = .negated ↔
      f.truthfullyExplainedPurposeAndRisks = .negated ∨
      f.voluntarySignedInformedConsent = .negated ∨
      f.effectiveMeasuresProtectSubjectRights = .negated) := by
  simp [art21InformedConsent, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff]

/-- 第 22 条：临床试验期间安全风险处置与报告要件。 -/
@[legal_model] structure Art22Facts where
  safetyIssueOrOtherRiskFound : FactStatus
  sponsorTimelyAdjustedPausedOrTerminated : FactStatus
  sponsorReportedToStateCouncilDrugAdmin : FactStatus
  necessaryForRegulatoryOrder : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art22Outcome where
  sponsorDutyCompliant : FactStatus
  sponsorViolationTriggered : FactStatus
  regulatoryOrderAuthorized : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art22TrialSafetyRiskResponse : LegalModel (Art22Facts → Art22Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 22) "1"
      "药物临床试验期间，发现存在安全性问题或者其他风险的，临床试验申办者应当及时调整临床试验方案、暂停或者终止临床试验，并向国务院药品监督管理部门报告。必要时，国务院药品监督管理部门可以责令调整临床试验方案、暂停或者终止临床试验。")
    "临床试验期间发现安全问题或其他风险时，申办者须同时及时采取调整方案/暂停/终止措施并向国务院药监部门报告；任一环节缺失即构成违反第22条，对应第127条第2项罚则。"
    "未发现安全问题或其他风险时不触发强制处置或报告义务；国务院药监部门责令调整/暂停/终止须以发现风险且有必要为前提。"
    (fun f =>
      let actionsDone := f.sponsorTimelyAdjustedPausedOrTerminated.and
        f.sponsorReportedToStateCouncilDrugAdmin
      let compliant := f.safetyIssueOrOtherRiskFound.not.or actionsDone
      let violation := f.safetyIssueOrOtherRiskFound.and actionsDone.not
      let orderAuth := f.safetyIssueOrOtherRiskFound.and f.necessaryForRegulatoryOrder
      ⟨compliant, violation, orderAuth⟩)
    (externalFacts := ["试验期间是否发现安全性问题或其他风险", "申办者是否及时调整/暂停/终止", "是否向国务院药监部门报告", "是否存在必要情形"])

theorem art22_risk_violation_iff (f : Art22Facts) :
    ((art22TrialSafetyRiskResponse.expected f).sponsorViolationTriggered = .established ↔
      f.safetyIssueOrOtherRiskFound = .established ∧
      (f.sponsorTimelyAdjustedPausedOrTerminated = .negated ∨
       f.sponsorReportedToStateCouncilDrugAdmin = .negated)) ∧
    ((art22TrialSafetyRiskResponse.expected f).sponsorViolationTriggered = .negated ↔
      f.safetyIssueOrOtherRiskFound = .negated ∨
      (f.sponsorTimelyAdjustedPausedOrTerminated = .established ∧
       f.sponsorReportedToStateCouncilDrugAdmin = .established)) := by
  simp [art22TrialSafetyRiskResponse, LegalModel.literal, fs_and_eq_established_iff, fs_not_eq_established_iff, fs_and_eq_negated_iff, fs_not_eq_negated_iff]

/-- 第 23 条：拓展性临床试验药物同情使用五重门禁要件。 -/
@[legal_model] structure Art23Facts where
  drugInOngoingClinicalTrial : FactStatus
  lifeThreateningWithNoEffectiveTreatment : FactStatus
  medicalObservationIndicatesPossibleBenefit : FactStatus
  compliesWithEthicalPrinciples : FactStatus
  reviewedAndInformedConsentObtained : FactStatus
  withinSameTrialInstitution : FactStatus
  otherPatientsHaveSameCondition : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art23ExpandedAccessUse : LegalModel (Art23Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 23) "1"
      "对正在开展临床试验的用于治疗严重危及生命且尚无有效治疗手段的疾病的药物，经医学观察可能获益，并且符合伦理原则的，经审查、知情同意后可以在开展临床试验的机构内用于其他病情相同的患者。")
    "拓展性同情使用正在临床试验的药物须同时满足七项逐字要件：在研临床试验药物、严重危及生命且无有效治疗手段、医学观察可能获益、符合伦理原则、经审查与知情同意、限于开展该临床试验的机构内、用于其他病情相同的患者。"
    "本条仅判断在开展临床试验的机构内用于同病情患者的法定准入条件，不构成附条件上市批准（第26条）。"
    (fun f => FactStatus.all
      [f.drugInOngoingClinicalTrial, f.lifeThreateningWithNoEffectiveTreatment,
       f.medicalObservationIndicatesPossibleBenefit, f.compliesWithEthicalPrinciples,
       f.reviewedAndInformedConsentObtained, f.withinSameTrialInstitution,
       f.otherPatientsHaveSameCondition])
    (externalFacts := ["是否正在开展临床试验", "是否严重危及生命且无有效疗法", "医学观察是否可能获益", "是否符合伦理并经审查与知情同意", "是否在开展试验机构内用于同病情患者"])

theorem art23_outside_institution_or_different_condition_blocked (f : Art23Facts) :
    (art23ExpandedAccessUse.expected f = .established ↔
      f.drugInOngoingClinicalTrial = .established ∧
      f.lifeThreateningWithNoEffectiveTreatment = .established ∧
      f.medicalObservationIndicatesPossibleBenefit = .established ∧
      f.compliesWithEthicalPrinciples = .established ∧
      f.reviewedAndInformedConsentObtained = .established ∧
      f.withinSameTrialInstitution = .established ∧
      f.otherPatientsHaveSameCondition = .established) ∧
    (art23ExpandedAccessUse.expected f = .negated ↔
      f.drugInOngoingClinicalTrial = .negated ∨
      f.lifeThreateningWithNoEffectiveTreatment = .negated ∨
      f.medicalObservationIndicatesPossibleBenefit = .negated ∨
      f.compliesWithEthicalPrinciples = .negated ∨
      f.reviewedAndInformedConsentObtained = .negated ∨
      f.withinSameTrialInstitution = .negated ∨
      f.otherPatientsHaveSameCondition = .negated) := by
  simp [art23ExpandedAccessUse, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff]

/-! ## 第 24 至 25、27 至 29 条：上市注册、关联审评、公开保密、标准阶梯与通用名排他 -/

/-- 第 24 条：药品品类区分（用于准确刻画中药材/中药饮片审批目录例外）。 -/
@[legal_model, legal_non_action] inductive Art24ProductCategory where
  | generalDrug
  | chineseHerbalMaterial
  | chineseHerbalDecoctionPiece
  deriving DecidableEq, Repr

@[legal_model] def art24ProductCategories : LegalModel (List Art24ProductCategory) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 24) "1"
      "在中国境内上市的药品，应当经国务院药品监督管理部门批准，取得药品注册证书；但是，未实施审批管理的中药材和中药饮片除外。实施审批管理的中药材、中药饮片品种目录由国务院药品监督管理部门会同国务院中医药主管部门制定。")
    "第24条第1款区分一般药品、中药材与中药饮片三类注册管理对象。"
    "一般药品一律注册；中药材与中药饮片按是否列入审批管理品种目录决定是否须注册。"
    [.generalDrug, .chineseHerbalMaterial, .chineseHerbalDecoctionPiece]

@[legal_model] def art24ProductCategoryTerms : LegalModel.EnumerationMapping art24ProductCategories :=
  art24ProductCategories.mapAtoms [
    ("药品", .generalDrug),
    ("中药材", .chineseHerbalMaterial),
    ("中药饮片", .chineseHerbalDecoctionPiece)
  ]

/-- 第 24 条：境内上市注册审批与中药材/中药饮片除外边界要件。 -/
@[legal_model] structure Art24Facts where
  marketedInChina : FactStatus
  category : Art24ProductCategory
  onApprovalManagedHerbalList : FactStatus
  obtainedDrugRegistrationCertificate : FactStatus
  submittedAuthenticSufficientReliableEvidence : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art24Outcome where
  registrationRequired : FactStatus
  marketingCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art24DrugRegistrationGate : LegalModel (Art24Facts → Art24Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 24) "1"
      "在中国境内上市的药品，应当经国务院药品监督管理部门批准，取得药品注册证书；但是，未实施审批管理的中药材和中药饮片除外。实施审批管理的中药材、中药饮片品种目录由国务院药品监督管理部门会同国务院中医药主管部门制定。")
    "中国境内上市药品原则上须经国务院药监部门批准取得药品注册证书；未列入审批管理目录的中药材和中药饮片除外，但列入审批目录的中药材或中药饮片仍须注册审批。"
    "第2款要求申请注册时提供真实、充分、可靠的数据、资料和样品，证明安全性、有效性和质量可控性。"
    (fun f =>
      let req :=
        match f.category with
        | .generalDrug => f.marketedInChina
        | .chineseHerbalMaterial | .chineseHerbalDecoctionPiece =>
          f.marketedInChina.and f.onApprovalManagedHerbalList
      let compliant := req.not.or
        (f.obtainedDrugRegistrationCertificate.and f.submittedAuthenticSufficientReliableEvidence)
      ⟨req, compliant⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 24) "2"
        "申请药品注册，应当提供真实、充分、可靠的数据、资料和样品，证明药品的安全性、有效性和质量可控性。")
        "第2款规定申请注册的真实、充分、可靠证据义务。"
    ])
    (externalFacts := ["是否在中国境内上市", "药品品类", "是否列入审批管理中药材/饮片目录", "是否取得药品注册证书及真实充分可靠数据"])

theorem art24_unlisted_herbal_exempt_but_listed_required :
    (art24DrugRegistrationGate.expected
      ⟨.established, .chineseHerbalMaterial, .negated, .negated, .negated⟩).registrationRequired = .negated ∧
    (art24DrugRegistrationGate.expected
      ⟨.established, .chineseHerbalDecoctionPiece, .negated, .negated, .negated⟩).registrationRequired = .negated ∧
    (art24DrugRegistrationGate.expected
      ⟨.established, .chineseHerbalDecoctionPiece, .established, .negated, .negated⟩).registrationRequired = .established ∧
    (art24DrugRegistrationGate.expected
      ⟨.established, .generalDrug, .negated, .negated, .negated⟩).marketingCompliant = .negated := by
  decide

/-- 第 25 条：药品注册双维审查、关联审评审批与辅料定义要件。 -/
@[legal_model] structure Art25Facts where
  drugSafetyEfficacyQualityVerified : FactStatus
  applicantQualityRiskCompensationCapable : FactStatus
  usesChemicalApi : FactStatus
  chemicalApiJointlyReviewedAndApproved : FactStatus
  excipientsAndDirectPackagingJointlyReviewed : FactStatus
  standardProcessLabelInsertJointlyApproved : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art25Outcome where
  certificateGrantable : FactStatus
  bundledReviewCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art25RegistrationReviewAndBundling : LegalModel (Art25Facts → Art25Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 25) "1"
      "对申请注册的药品，国务院药品监督管理部门应当组织药学、医学和其他技术人员进行审评，对药品的安全性、有效性和质量可控性以及申请人的质量管理、风险防控和责任赔偿等能力进行审查；符合条件的，颁发药品注册证书。")
    "药品注册审批同时审查药品三性与申请人质量管理、风险防控及责任赔偿能力，并同步实施化学原料药一并审评审批、相关辅料及直接接触包装材料容器一并审评以及质量标准、生产工艺、标签说明书一并核准。"
    "第3款界定辅料为生产药品和调配处方时所用的赋形剂和附加剂；使用未经审评审批原料药或未经审评包材的罚则另见第124条与第125条。"
    (fun f =>
      let grantable := f.drugSafetyEfficacyQualityVerified.and f.applicantQualityRiskCompensationCapable
      let apiOk := f.usesChemicalApi.not.or f.chemicalApiJointlyReviewedAndApproved
      let bundled := FactStatus.all
        [apiOk, f.excipientsAndDirectPackagingJointlyReviewed,
         f.standardProcessLabelInsertJointlyApproved]
      ⟨grantable, grantable.and bundled⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 25) "2"
        "国务院药品监督管理部门在审批药品时，对化学原料药一并审评审批，对相关辅料、直接接触药品的包装材料和容器一并审评，对药品的质量标准、生产工艺、标签和说明书一并核准。")
        "第2款确立化学原料药、辅料、直接接触包材容器及标准工艺标签说明书关联审评核准制度。",
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 25) "3"
        "本法所称辅料，是指生产药品和调配处方时所用的赋形剂和附加剂。")
        "第3款界定辅料法定概念。"
    ])
    (externalFacts := ["药品三性是否通过审评", "申请人质量管理/风险防控/责任赔偿能力是否合格", "化学原料药及辅料包材标准工艺标签说明书是否同步审评核准"])

theorem art25_bundled_approval_iff (f : Art25Facts) :
    ((art25RegistrationReviewAndBundling.expected f).bundledReviewCompliant = .established ↔
      f.drugSafetyEfficacyQualityVerified = .established ∧
      f.applicantQualityRiskCompensationCapable = .established ∧
      (f.usesChemicalApi = .negated ∨ f.chemicalApiJointlyReviewedAndApproved = .established) ∧
      f.excipientsAndDirectPackagingJointlyReviewed = .established ∧
      f.standardProcessLabelInsertJointlyApproved = .established) ∧
    ((art25RegistrationReviewAndBundling.expected f).bundledReviewCompliant = .negated ↔
      f.drugSafetyEfficacyQualityVerified = .negated ∨
      f.applicantQualityRiskCompensationCapable = .negated ∨
      (f.usesChemicalApi = .established ∧ f.chemicalApiJointlyReviewedAndApproved = .negated) ∨
      f.excipientsAndDirectPackagingJointlyReviewed = .negated ∨
      f.standardProcessLabelInsertJointlyApproved = .negated) := by
  simp [art25RegistrationReviewAndBundling, LegalModel.literal, fs_and_eq_established_iff, fs_all_cons_established_iff, fs_all_nil, fs_or_eq_established_iff, fs_not_eq_established_iff, and_assoc, fs_all_cons_negated_iff, fs_and_eq_negated_iff, fs_or_eq_negated_iff, fs_not_eq_negated_iff, or_assoc]

/-- 第 27 条：审评审批制度完善、批准结论公开与商业秘密保密要件。 -/
@[legal_model] structure Art27Facts where
  drugApprovedForMarketing : FactStatus
  reviewConclusionAndBasisDisclosedLawfully : FactStatus
  tradeSecretsKnownInReviewKeptConfidential : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art27Outcome where
  disclosureDutyCompliant : FactStatus
  confidentialityDutyCompliant : FactStatus
  overallCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art27TransparencyAndTradeSecretProtection : LegalModel (Art27Facts → Art27Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 27) "2"
      "批准上市药品的审评结论和依据应当依法公开，接受社会监督。对审评审批中知悉的商业秘密应当保密。")
    "已批准上市药品的审评结论和依据应当依法公开，同时审评审批全过程知悉的商业秘密无论是否批准上市均须严格保密。"
    "第1款规定国务院药监部门建立沟通交流、专家咨询机制并优化流程。"
    (fun f =>
      let discOk := f.drugApprovedForMarketing.not.or f.reviewConclusionAndBasisDisclosedLawfully
      let confOk := f.tradeSecretsKnownInReviewKeptConfidential
      ⟨discOk, confOk, discOk.and confOk⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 27) "1"
        "国务院药品监督管理部门应当完善药品审评审批工作制度，加强能力建设，建立健全沟通交流、专家咨询等机制，优化审评审批流程，提高审评审批效率。")
        "第1款规定审评审批制度完善与沟通交流、专家咨询机制。"
    ])
    (externalFacts := ["药品是否已批准上市", "审评结论和依据是否依法公开", "审评审批中知悉的商业秘密是否保密"])

theorem art27_approved_must_disclose_and_always_protect_secrets (f : Art27Facts) :
    ((art27TransparencyAndTradeSecretProtection.expected f).overallCompliant = .established ↔
      (f.drugApprovedForMarketing = .negated ∨
       f.reviewConclusionAndBasisDisclosedLawfully = .established) ∧
      f.tradeSecretsKnownInReviewKeptConfidential = .established) ∧
    ((art27TransparencyAndTradeSecretProtection.expected f).overallCompliant = .negated ↔
      (f.drugApprovedForMarketing = .established ∧
       f.reviewConclusionAndBasisDisclosedLawfully = .negated) ∨
      f.tradeSecretsKnownInReviewKeptConfidential = .negated) := by
  simp [art27TransparencyAndTradeSecretProtection, LegalModel.literal, fs_and_eq_established_iff, fs_or_eq_established_iff, fs_not_eq_established_iff, fs_and_eq_negated_iff, fs_or_eq_negated_iff, fs_not_eq_negated_iff]

/-- 第 28 条：国家药品标准与经核准更高药品质量标准阶梯适用要件。 -/
@[legal_model] structure Art28Facts where
  hasNationalDrugStandard : FactStatus
  approvedQualityStandardHigherThanNational : FactStatus
  meetsNationalDrugStandard : FactStatus
  meetsApprovedQualityStandard : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art28Outcome where
  higherApprovedStandardApplies : FactStatus
  standardCompliance : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art28DrugQualityStandardHierarchy : LegalModel (Art28Facts → Art28Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 28) "1"
      "药品应当符合国家药品标准。经国务院药品监督管理部门核准的药品质量标准高于国家药品标准的，按照经核准的药品质量标准执行；没有国家药品标准的，应当符合经核准的药品质量标准。")
    "药品质量标准实行“就高执行、无国标按核准标准补位”三分支阶梯规则：有国家标准且经核准标准高于国标的，须同时符合更高核准标准；无更高核准标准的，须符合国家药品标准；无国家药品标准的，须符合经核准的药品质量标准。"
    "第2至4款界定《中华人民共和国药典》与国家药品标准渊源、药典委员会职能及国家标准品对照品标定职责。"
    (fun f =>
      let higherApplies := f.hasNationalDrugStandard.and f.approvedQualityStandardHigherThanNational
      let branchHigher := higherApplies.and f.meetsApprovedQualityStandard
      let branchNational :=
        (f.hasNationalDrugStandard.and f.approvedQualityStandardHigherThanNational.not).and
          f.meetsNationalDrugStandard
      let branchFallback := f.hasNationalDrugStandard.not.and f.meetsApprovedQualityStandard
      ⟨higherApplies, branchHigher.or (branchNational.or branchFallback)⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 28) "2"
        "国务院药品监督管理部门颁布的《中华人民共和国药典》和药品标准为国家药品标准。")
        "第2款明确国家药品标准渊源。",
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 28) "3"
        "国务院药品监督管理部门会同国务院卫生健康主管部门组织药典委员会，负责国家药品标准的制定和修订。")
        "第3款明确药典委员会职责。",
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 28) "4"
        "国务院药品监督管理部门设置或者指定的药品检验机构负责标定国家药品标准品、对照品。")
        "第4款明确国家药品标准品与对照品标定主体。"
    ])
    (externalFacts := ["是否存在国家药品标准", "经核准质量标准是否高于国家标准", "药品是否符合国家标准", "药品是否符合经核准标准"])

theorem art28_higher_approved_standard_overrides_national_only_pass :
    (art28DrugQualityStandardHierarchy.expected
      ⟨.established, .established, .established, .negated⟩).standardCompliance = .negated ∧
    (art28DrugQualityStandardHierarchy.expected
      ⟨.established, .established, .established, .established⟩).standardCompliance = .established ∧
    (art28DrugQualityStandardHierarchy.expected
      ⟨.established, .negated, .established, .negated⟩).standardCompliance = .established ∧
    (art28DrugQualityStandardHierarchy.expected
      ⟨.negated, .negated, .negated, .established⟩).standardCompliance = .established := by
  decide

/-- 第 29 条：药品通用名称法定界定及不得作为药品商标使用要件。 -/
@[legal_model] structure Art29Facts where
  listedInNationalDrugStandard : FactStatus
  usedAsDrugTrademark : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art29Outcome where
  isGenericName : FactStatus
  trademarkUseProhibited : FactStatus
  trademarkUseViolation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art29GenericNameTrademarkBar : LegalModel (Art29Facts → Art29Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 29) "1"
      "列入国家药品标准的药品名称为药品通用名称。已经作为药品通用名称的，该名称不得作为药品商标使用。")
    "列入国家药品标准的药品名称即构成药品通用名称，一经作为药品通用名称，绝对禁止作为药品商标使用。"
    "商标注册驳回与无效宣告程序衔接商标法第十一条与第四十四条。"
    (fun f =>
      let generic := f.listedInNationalDrugStandard
      ⟨generic, generic, generic.and f.usedAsDrugTrademark⟩)
    (externalFacts := ["药品名称是否列入国家药品标准", "是否将该名称作为药品商标使用"])

theorem art29_generic_name_bars_trademark (f : Art29Facts) :
    ((art29GenericNameTrademarkBar.expected f).trademarkUseViolation = .established ↔
      f.listedInNationalDrugStandard = .established ∧ f.usedAsDrugTrademark = .established) ∧
    ((art29GenericNameTrademarkBar.expected f).trademarkUseViolation = .negated ↔
      f.listedInNationalDrugStandard = .negated ∨ f.usedAsDrugTrademark = .negated) := by
  simp [art29GenericNameTrademarkBar, LegalModel.literal, fs_and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 全输出字段三态普遍刻画定理（第 16 至 18、20 至 25、27 至 29 条） -/

theorem art16_to_art29_full_tristate_spec
    (f16 : Art16Facts) (f17 : Art17Facts) (f18 : Art18Facts) (f20 : Art20Facts)
    (f21 : Art21Facts) (f22 : Art22Facts) (f23 : Art23Facts) (f24 : Art24Facts)
    (f25 : Art25Facts) (f27 : Art27Facts) (f28 : Art28Facts) (f29 : Art29Facts) :
    ((art16InnovationAndPediatricPriority.expected f16).pediatricPriorityReviewQualified = .negated ↔
      f16.isPediatricDrug = .negated ∨ f16.fitsChildPhysiologicalCharacteristics = .negated ∨
      f16.isNewVarietyDosageFormOrSpec = .negated) ∧
    ((art16InnovationAndPediatricPriority.expected f16).innovationSupportQualified = .established ↔
      f16.isClinicalValueOrientedInnovation = .established ∨
      (f16.isPediatricDrug = .established ∧ f16.fitsChildPhysiologicalCharacteristics = .established ∧
       f16.isNewVarietyDosageFormOrSpec = .established)) ∧
    ((art16InnovationAndPediatricPriority.expected f16).innovationSupportQualified = .negated ↔
      f16.isClinicalValueOrientedInnovation = .negated ∧
      (f16.isPediatricDrug = .negated ∨ f16.fitsChildPhysiologicalCharacteristics = .negated ∨
       f16.isNewVarietyDosageFormOrSpec = .negated)) ∧
    (art17ResearchQualityNorms.expected f17 = .negated ↔
      f17.compliesWithGlp = .negated ∨ f17.compliesWithGcp = .negated ∨
      f17.continuousStatutoryCompliance = .negated) ∧
    (art18NonClinicalResearchConditions.expected f18 = .negated ↔
      f18.compliesWithNationalProvisions = .negated ∨
      f18.hasCommensurateStaffSiteEquipmentSystems = .negated ∨
      f18.guaranteesDataMaterialsSamplesAuthenticity = .negated) ∧
    (art20EthicsCommitteeReview.expected f20 = .negated ↔
      f20.compliesWithEthicalPrinciples = .negated ∨ f20.hasClinicalTrialProtocol = .negated ∨
      f20.approvedByEthicsCommittee = .negated ∨ f20.ethicsReviewIndependentObjectiveFair = .negated) ∧
    (art21InformedConsent.expected f21 = .negated ↔
      f21.truthfullyExplainedPurposeAndRisks = .negated ∨
      f21.voluntarySignedInformedConsent = .negated ∨
      f21.effectiveMeasuresProtectSubjectRights = .negated) ∧
    ((art22TrialSafetyRiskResponse.expected f22).sponsorDutyCompliant = .established ↔
      f22.safetyIssueOrOtherRiskFound = .negated ∨
      (f22.sponsorTimelyAdjustedPausedOrTerminated = .established ∧
       f22.sponsorReportedToStateCouncilDrugAdmin = .established)) ∧
    ((art22TrialSafetyRiskResponse.expected f22).sponsorDutyCompliant = .negated ↔
      f22.safetyIssueOrOtherRiskFound = .established ∧
      (f22.sponsorTimelyAdjustedPausedOrTerminated = .negated ∨
       f22.sponsorReportedToStateCouncilDrugAdmin = .negated)) ∧
    ((art22TrialSafetyRiskResponse.expected f22).sponsorViolationTriggered = .negated ↔
      f22.safetyIssueOrOtherRiskFound = .negated ∨
      (f22.sponsorTimelyAdjustedPausedOrTerminated = .established ∧
       f22.sponsorReportedToStateCouncilDrugAdmin = .established)) ∧
    ((art22TrialSafetyRiskResponse.expected f22).regulatoryOrderAuthorized = .established ↔
      f22.safetyIssueOrOtherRiskFound = .established ∧ f22.necessaryForRegulatoryOrder = .established) ∧
    ((art22TrialSafetyRiskResponse.expected f22).regulatoryOrderAuthorized = .negated ↔
      f22.safetyIssueOrOtherRiskFound = .negated ∨ f22.necessaryForRegulatoryOrder = .negated) ∧
    (art23ExpandedAccessUse.expected f23 = .negated ↔
      f23.drugInOngoingClinicalTrial = .negated ∨
      f23.lifeThreateningWithNoEffectiveTreatment = .negated ∨
      f23.medicalObservationIndicatesPossibleBenefit = .negated ∨
      f23.compliesWithEthicalPrinciples = .negated ∨
      f23.reviewedAndInformedConsentObtained = .negated ∨
      f23.withinSameTrialInstitution = .negated ∨
      f23.otherPatientsHaveSameCondition = .negated) ∧
    ((art24DrugRegistrationGate.expected f24).registrationRequired = .established ↔
      f24.marketedInChina = .established ∧
      (f24.category ≠ .generalDrug → f24.onApprovalManagedHerbalList = .established)) ∧
    ((art24DrugRegistrationGate.expected f24).registrationRequired = .negated ↔
      f24.marketedInChina = .negated ∨
      (f24.category ≠ .generalDrug ∧ f24.onApprovalManagedHerbalList = .negated)) ∧
    ((art24DrugRegistrationGate.expected f24).marketingCompliant =
      (art24DrugRegistrationGate.expected f24).registrationRequired.not.or
        (f24.obtainedDrugRegistrationCertificate.and
          f24.submittedAuthenticSufficientReliableEvidence)) ∧
    ((art25RegistrationReviewAndBundling.expected f25).certificateGrantable = .established ↔
      f25.drugSafetyEfficacyQualityVerified = .established ∧
      f25.applicantQualityRiskCompensationCapable = .established) ∧
    ((art25RegistrationReviewAndBundling.expected f25).certificateGrantable = .negated ↔
      f25.drugSafetyEfficacyQualityVerified = .negated ∨
      f25.applicantQualityRiskCompensationCapable = .negated) ∧
    ((art25RegistrationReviewAndBundling.expected f25).bundledReviewCompliant = .negated ↔
      f25.drugSafetyEfficacyQualityVerified = .negated ∨
      f25.applicantQualityRiskCompensationCapable = .negated ∨
      (f25.usesChemicalApi = .established ∧ f25.chemicalApiJointlyReviewedAndApproved = .negated) ∨
      f25.excipientsAndDirectPackagingJointlyReviewed = .negated ∨
      f25.standardProcessLabelInsertJointlyApproved = .negated) ∧
    ((art27TransparencyAndTradeSecretProtection.expected f27).disclosureDutyCompliant = .established ↔
      f27.drugApprovedForMarketing = .negated ∨
      f27.reviewConclusionAndBasisDisclosedLawfully = .established) ∧
    ((art27TransparencyAndTradeSecretProtection.expected f27).disclosureDutyCompliant = .negated ↔
      f27.drugApprovedForMarketing = .established ∧
      f27.reviewConclusionAndBasisDisclosedLawfully = .negated) ∧
    ((art27TransparencyAndTradeSecretProtection.expected f27).confidentialityDutyCompliant =
      f27.tradeSecretsKnownInReviewKeptConfidential) ∧
    ((art27TransparencyAndTradeSecretProtection.expected f27).overallCompliant = .negated ↔
      (f27.drugApprovedForMarketing = .established ∧
       f27.reviewConclusionAndBasisDisclosedLawfully = .negated) ∨
      f27.tradeSecretsKnownInReviewKeptConfidential = .negated) ∧
    ((art28DrugQualityStandardHierarchy.expected f28).higherApprovedStandardApplies = .established ↔
      f28.hasNationalDrugStandard = .established ∧
      f28.approvedQualityStandardHigherThanNational = .established) ∧
    ((art28DrugQualityStandardHierarchy.expected f28).higherApprovedStandardApplies = .negated ↔
      f28.hasNationalDrugStandard = .negated ∨
      f28.approvedQualityStandardHigherThanNational = .negated) ∧
    ((art28DrugQualityStandardHierarchy.expected f28).standardCompliance = .established ↔
      (f28.hasNationalDrugStandard = .established ∧
       f28.approvedQualityStandardHigherThanNational = .established ∧
       f28.meetsApprovedQualityStandard = .established) ∨
      (f28.hasNationalDrugStandard = .established ∧
       f28.approvedQualityStandardHigherThanNational = .negated ∧
       f28.meetsNationalDrugStandard = .established) ∨
      (f28.hasNationalDrugStandard = .negated ∧
       f28.meetsApprovedQualityStandard = .established)) ∧
    ((art28DrugQualityStandardHierarchy.expected f28).standardCompliance = .negated ↔
      (f28.hasNationalDrugStandard = .negated ∨
       f28.approvedQualityStandardHigherThanNational = .negated ∨
       f28.meetsApprovedQualityStandard = .negated) ∧
      (f28.hasNationalDrugStandard = .negated ∨
       f28.approvedQualityStandardHigherThanNational = .established ∨
       f28.meetsNationalDrugStandard = .negated) ∧
      (f28.hasNationalDrugStandard = .established ∨
       f28.meetsApprovedQualityStandard = .negated)) ∧
    ((art29GenericNameTrademarkBar.expected f29).isGenericName = f29.listedInNationalDrugStandard) ∧
    ((art29GenericNameTrademarkBar.expected f29).trademarkUseProhibited =
      f29.listedInNationalDrugStandard) ∧
    ((art29GenericNameTrademarkBar.expected f29).trademarkUseViolation = .negated ↔
      f29.listedInNationalDrugStandard = .negated ∨ f29.usedAsDrugTrademark = .negated) := by
  have h24 :
      ((art24DrugRegistrationGate.expected f24).registrationRequired = .established ↔
        f24.marketedInChina = .established ∧
        (f24.category ≠ .generalDrug → f24.onApprovalManagedHerbalList = .established)) ∧
      ((art24DrugRegistrationGate.expected f24).registrationRequired = .negated ↔
        f24.marketedInChina = .negated ∨
        (f24.category ≠ .generalDrug ∧ f24.onApprovalManagedHerbalList = .negated)) ∧
      ((art24DrugRegistrationGate.expected f24).marketingCompliant =
        (art24DrugRegistrationGate.expected f24).registrationRequired.not.or
          (f24.obtainedDrugRegistrationCertificate.and
            f24.submittedAuthenticSufficientReliableEvidence)) := by
    cases hc : f24.category <;>
      simp [art24DrugRegistrationGate, LegalModel.literal, hc,
        fs_and_eq_established_iff, fs_and_eq_negated_iff]
  simp [art16InnovationAndPediatricPriority, art17ResearchQualityNorms,
    art18NonClinicalResearchConditions, art20EthicsCommitteeReview, art21InformedConsent,
    art22TrialSafetyRiskResponse, art23ExpandedAccessUse,
    art25RegistrationReviewAndBundling, art27TransparencyAndTradeSecretProtection,
    art28DrugQualityStandardHierarchy, art29GenericNameTrademarkBar, LegalModel.literal,
    fs_all_cons_established_iff, fs_all_cons_negated_iff, fs_all_nil_established, fs_all_nil_negated,
    fs_and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff,
    and_assoc, or_assoc, h24]

end CnLaw.Semantics.Administrative.DrugAdministrationDisjoint.ResearchAndRegistration
