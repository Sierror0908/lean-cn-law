import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.CivilCommercial.Insurance.Common

/-!
# 《中华人民共和国保险法》第三章保险公司（第67至94条）

- **正式法名**：《中华人民共和国保险法》（全国目录 `cn_03_010`）
- **版本与施行**：2015 年 4 月 24 日第三次修正并施行（逐字核对固定镜像
  `lexifina/china-law@8cfb75cfc5/法律/保险法`，共 28 条，全部属于未覆盖目标条款）。
- **已建模条款**（28 条）：第 67 条设立批准与审查考量、第 68 条七项设立条件（含主要股东净资产不低于 2 亿元与 3 年无重大违法）、
  第 69 条最低注册资本 2 亿元实缴货币资本与监管上调下限、第 70 条六项设立申请材料（含明列词表映射）、
  第 71 条精确 6 个月筹建审批与书面说明理由、第 72 条精确 1 年筹建期及禁营令、第 73 条精确 60 日开业审批、
  第 74 条境内分支机构批准及非法人责任归属、第 75 条分支机构申请四项材料、第 76 条精确 60 日分支机构审批、
  第 77 条凭许可证工商登记领照、第 78 条无正当理由逾 6 个月未登记许可证失效、第 79 条境外设子/分支机构批准、
  第 80 条外国保险机构境内代表机构批准及禁营令、第 81 条董监高任职资格事前核准、
  第 82 条公司法第 146 条及两类精确 5 年未逾任职禁止、第 83 条董监高违法违规致损赔偿责任、
  第 84 条八项重大变更审批（含明列词表映射与 5% 股东变动精确比例阈值）、第 85 条精算与合规报告制度、
  第 86 条报送报告报表及禁止虚假记载/误导性陈述/重大遗漏、第 87 条一年以下 5 年与超过一年 10 年账簿凭证精确公历保管期、
  第 88 条聘请/解聘中介报告及解聘说明理由不对称、第 89 条解散批准及寿险公司限制解散与清算、
  第 90 条破产重整/和解/清算申请（含监管机构仅申重整或清算之权限区分）、第 91 条四顺位破产清偿（含明列词表映射与高管工资平均工资上限）、
  第 92 条寿险公司撤销破产合同及准备金强制转让、第 93 条终止业务注销许可证、第 94 条公司法补充适用。
-/

namespace CnLaw.Semantics.CivilCommercial.InsuranceLawDisjoint.CompanyFormationAndGovernance

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.LegalModel CnLaw.Interpretation
open CnLaw.Semantics.CivilCommercial.InsuranceLawDisjoint

/-- 第67条：设立保险公司须经国务院保险监督管理机构批准及审查考量要件。 -/
@[legal_model] structure Art67Facts where
  approvedByStateCouncilRegulator : FactStatus
  consideredIndustryDevelopment : FactStatus
  consideredFairCompetition : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art67Outcome where
  establishmentApproved : FactStatus
  reviewStandardCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art67CompanyEstablishmentApproval : LegalModel (Art67Facts → Art67Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 67) "1"
      "设立保险公司应当经国务院保险监督管理机构批准。")
    "设立保险公司须经国务院保险监督管理机构批准，且审批机关审查设立申请时应当考量保险业发展与公平竞争需要。"
    "擅自设立保险公司的取缔与罚则由第158条规定。"
    (fun f =>
      ⟨f.approvedByStateCouncilRegulator,
       f.consideredIndustryDevelopment.and f.consideredFairCompetition⟩)
    (supporting := [.related
      (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 67) "2"
        "国务院保险监督管理机构审查保险公司的设立申请时，应当考虑保险业的发展和公平竞争的需要。")
      "第67条第2款审查考量标准"])
    (externalFacts := ["国务院保险监管机构是否批准以及审查是否考虑行业发展与公平竞争需要"])

theorem art67_establishment_approval_full_spec (f : Art67Facts) :
    ((art67CompanyEstablishmentApproval.expected f).establishmentApproved = .established ↔
      f.approvedByStateCouncilRegulator = .established) ∧
    ((art67CompanyEstablishmentApproval.expected f).establishmentApproved = .negated ↔
      f.approvedByStateCouncilRegulator = .negated) ∧
    ((art67CompanyEstablishmentApproval.expected f).reviewStandardCompliant = .established ↔
      f.consideredIndustryDevelopment = .established ∧ f.consideredFairCompetition = .established) ∧
    ((art67CompanyEstablishmentApproval.expected f).reviewStandardCompliant = .negated ↔
      f.consideredIndustryDevelopment = .negated ∨ f.consideredFairCompetition = .negated) := by
  simp [art67CompanyEstablishmentApproval, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第68条：设立保险公司七项法定条件（主要股东净资产以精确分计量：2亿元 = 20_000_000_000分）。 -/
@[legal_model] structure Art68Facts where
  majorShareholderProfitableGoodCreditNoViolation3Yrs : FactStatus
  majorShareholderNetAssetsFen : Option Nat
  hasCompliantArticles : FactStatus
  hasCompliantRegisteredCapital : FactStatus
  hasQualifiedDirectorsSupervisorsOfficers : FactStatus
  hasSoundOrgAndManagement : FactStatus
  hasCompliantPremisesAndOtherConditions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art68EstablishmentConditions : LegalModel (Art68Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 68) "1"
      "设立保险公司应当具备下列条件：\n（一）主要股东具有持续盈利能力，信誉良好，最近三年内无重大违法违规记录，净资产不低于人民币二亿元；\n（二）有符合本法和《中华人民共和国公司法》规定的章程；\n（三）有符合本法规定的注册资本；\n（四）有具备任职专业知识和业务工作经验的董事、监事和高级管理人员；\n（五）有健全的组织机构和管理制度；\n（六）有符合要求的营业场所和与经营业务有关的其他设施；\n（七）法律、行政法规和国务院保险监督管理机构规定的其他条件。")
    "设立保险公司须同时具备第68条全部七项条件，其中主要股东净资产下限按精确整数分校验（不低于20_000_000_000分，即人民币二亿元）。"
    "主要股东近三年无重大违法违规记录需由外部合规核查确定；净资产未核定时保持未定。"
    (fun f =>
      fsAnd7 f.majorShareholderProfitableGoodCreditNoViolation3Yrs
        (optNatGeStatus f.majorShareholderNetAssetsFen (some 20000000000))
        f.hasCompliantArticles f.hasCompliantRegisteredCapital
        f.hasQualifiedDirectorsSupervisorsOfficers f.hasSoundOrgAndManagement
        f.hasCompliantPremisesAndOtherConditions)
    (externalFacts := ["七项设立条件及主要股东经审计净资产（分）"])

theorem art68_establishment_conditions_full_spec (f : Art68Facts) :
    (art68EstablishmentConditions.expected f = .established ↔
      f.majorShareholderProfitableGoodCreditNoViolation3Yrs = .established ∧
      (∃ a, f.majorShareholderNetAssetsFen = some a ∧ 20000000000 ≤ a) ∧
      f.hasCompliantArticles = .established ∧
      f.hasCompliantRegisteredCapital = .established ∧
      f.hasQualifiedDirectorsSupervisorsOfficers = .established ∧
      f.hasSoundOrgAndManagement = .established ∧
      f.hasCompliantPremisesAndOtherConditions = .established) ∧
    (art68EstablishmentConditions.expected f = .negated ↔
      f.majorShareholderProfitableGoodCreditNoViolation3Yrs = .negated ∨
      (∃ a, f.majorShareholderNetAssetsFen = some a ∧ a < 20000000000) ∨
      f.hasCompliantArticles = .negated ∨
      f.hasCompliantRegisteredCapital = .negated ∨
      f.hasQualifiedDirectorsSupervisorsOfficers = .negated ∨
      f.hasSoundOrgAndManagement = .negated ∨
      f.hasCompliantPremisesAndOtherConditions = .negated) := by
  simp [art68EstablishmentConditions, LegalModel.literal, fsAnd7_est, fsAnd7_neg,
    optNatGeStatus_est, optNatGeStatus_neg]

/-- 第69条：注册资本最低限额2亿元（20_000_000_000分）、监管上调不得低于2亿元且须为实缴货币资本。 -/
@[legal_model] structure Art69Facts where
  registeredCapitalFen : Option Nat
  regulatorAdjustedFloorFen : Option Nat
  isPaidInMonetaryCapital : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art69Outcome where
  regulatorFloorLawful : FactStatus
  capitalRequirementMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art69MinimumRegisteredCapital : LegalModel (Art69Facts → Art69Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 69) "1"
      "设立保险公司，其注册资本的最低限额为人民币二亿元。")
    "保险公司注册资本须不低于法定最低限额人民币二亿元（20_000_000_000分）及监管机关依法调整后的不低于二亿元限额，且必须为实缴货币资本。"
    "未核定监管调整限额时，最低法定底线仍不得低于二亿元；监管调整限额低于二亿元本身即违反第69条第2款。"
    (fun f =>
      let floorOk := optNatGeStatus f.regulatorAdjustedFloorFen (some 20000000000)
      let capMeetsBase := optNatGeStatus f.registeredCapitalFen (some 20000000000)
      let capMeetsAdj := optNatGeStatus f.registeredCapitalFen f.regulatorAdjustedFloorFen
      ⟨floorOk, fsAnd3 capMeetsBase capMeetsAdj f.isPaidInMonetaryCapital⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 69) "2"
        "国务院保险监督管理机构根据保险公司的业务范围、经营规模，可以调整其注册资本的最低限额，但不得低于本条第一款规定的限额。")
        "第69条第2款监管调整不得低于二亿元",
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 69) "3"
        "保险公司的注册资本必须为实缴货币资本。")
        "第69条第3款实缴货币资本要求"
    ])
    (externalFacts := ["注册资本（分）、监管调整最低限额（分）及是否实缴货币资本"])

theorem art69_registered_capital_full_spec (f : Art69Facts) :
    ((art69MinimumRegisteredCapital.expected f).regulatorFloorLawful = .established ↔
      ∃ fl, f.regulatorAdjustedFloorFen = some fl ∧ 20000000000 ≤ fl) ∧
    ((art69MinimumRegisteredCapital.expected f).regulatorFloorLawful = .negated ↔
      ∃ fl, f.regulatorAdjustedFloorFen = some fl ∧ fl < 20000000000) ∧
    ((art69MinimumRegisteredCapital.expected f).capitalRequirementMet = .established ↔
      (∃ c, f.registeredCapitalFen = some c ∧ 20000000000 ≤ c) ∧
      (∃ c fl, f.registeredCapitalFen = some c ∧ f.regulatorAdjustedFloorFen = some fl ∧ fl ≤ c) ∧
      f.isPaidInMonetaryCapital = .established) ∧
    ((art69MinimumRegisteredCapital.expected f).capitalRequirementMet = .negated ↔
      (∃ c, f.registeredCapitalFen = some c ∧ c < 20000000000) ∨
      (∃ c fl, f.registeredCapitalFen = some c ∧ f.regulatorAdjustedFloorFen = some fl ∧ c < fl) ∨
      f.isPaidInMonetaryCapital = .negated) := by
  simp [art69MinimumRegisteredCapital, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    optNatGeStatus_est, optNatGeStatus_neg]

/-- 第70条明列的六项保险公司设立申请材料。 -/
@[legal_model, legal_non_action] inductive Art70ApplicationDoc where
  | applicationForm
  | feasibilityReport
  | preparationPlan
  | investorDocsAndAuditedReport
  | preparatoryLeadAndNominees
  | otherRegulatorMaterials
  deriving DecidableEq, Repr

@[legal_model] def art70ApplicationDocs : LegalModel (List Art70ApplicationDoc) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 70) "1"
      "申请设立保险公司，应当向国务院保险监督管理机构提出书面申请，并提交下列材料：\n（一）设立申请书，申请书应当载明拟设立的保险公司的名称、注册资本、业务范围等；\n（二）可行性研究报告；\n（三）筹建方案；\n（四）投资人的营业执照或者其他背景资料，经会计师事务所审计的上一年度财务会计报告；\n（五）投资人认可的筹备组负责人和拟任董事长、经理名单及本人认可证明；\n（六）国务院保险监督管理机构规定的其他材料。")
    "第70条完整明列向国务院保险监督管理机构申请设立保险公司须提交的六项书面材料。"
    "第（六）项属监管部门授权兜底材料，具体清单依现行规章确定。"
    [.applicationForm, .feasibilityReport, .preparationPlan,
     .investorDocsAndAuditedReport, .preparatoryLeadAndNominees, .otherRegulatorMaterials]

@[legal_model] def art70ApplicationDocsMap : EnumerationMapping art70ApplicationDocs :=
  art70ApplicationDocs.mapAtoms
    [("设立申请书", .applicationForm),
     ("可行性研究报告", .feasibilityReport),
     ("筹建方案", .preparationPlan),
     ("投资人的营业执照或者其他背景资料，经会计师事务所审计的上一年度财务会计报告", .investorDocsAndAuditedReport),
     ("投资人认可的筹备组负责人和拟任董事长、经理名单及本人认可证明", .preparatoryLeadAndNominees),
     ("国务院保险监督管理机构规定的其他材料", .otherRegulatorMaterials)]

@[legal_model] structure Art70Facts where
  submittedWrittenApplication : FactStatus
  hasFormFeasibilityAndPlan : FactStatus
  hasInvestorAuditAndNomineeProof : FactStatus
  hasOtherRegulatorMaterials : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art70ApplicationSubmission : LegalModel (Art70Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 70) "1"
      "申请设立保险公司，应当向国务院保险监督管理机构提出书面申请，并提交下列材料：\n（一）设立申请书，申请书应当载明拟设立的保险公司的名称、注册资本、业务范围等；\n（二）可行性研究报告；\n（三）筹建方案；\n（四）投资人的营业执照或者其他背景资料，经会计师事务所审计的上一年度财务会计报告；\n（五）投资人认可的筹备组负责人和拟任董事长、经理名单及本人认可证明；\n（六）国务院保险监督管理机构规定的其他材料。")
    "设立申请须以书面提出并齐备六项法定材料。"
    "材料真实性与实质审查由第67、68、71条衔接。"
    (fun f => fsAnd4 f.submittedWrittenApplication f.hasFormFeasibilityAndPlan
      f.hasInvestorAuditAndNomineeProof f.hasOtherRegulatorMaterials)
    (externalFacts := ["是否提出书面申请及六项材料是否齐全"])

theorem art70_application_submission_full_spec (f : Art70Facts) :
    (art70ApplicationSubmission.expected f = .established ↔
      f.submittedWrittenApplication = .established ∧
      f.hasFormFeasibilityAndPlan = .established ∧
      f.hasInvestorAuditAndNomineeProof = .established ∧
      f.hasOtherRegulatorMaterials = .established) ∧
    (art70ApplicationSubmission.expected f = .negated ↔
      f.submittedWrittenApplication = .negated ∨
      f.hasFormFeasibilityAndPlan = .negated ∨
      f.hasInvestorAuditAndNomineeProof = .negated ∨
      f.hasOtherRegulatorMaterials = .negated) := by
  simp [art70ApplicationSubmission, LegalModel.literal, fsAnd4_est, fsAnd4_neg]

/-- 第71条：受理设立申请起精确6个公历月内决定筹建，书面通知；不批准须书面说明理由。 -/
@[legal_model] structure Art71Facts where
  applicationAcceptedDate : Ymd
  decisionDate : Ymd
  writtenNoticeIssued : FactStatus
  decisionIsDisapproval : FactStatus
  writtenReasonsProvided : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art71PreparationApprovalProcedure : LegalModel (Art71Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 71) "1"
      "国务院保险监督管理机构应当对设立保险公司的申请进行审查，自受理之日起六个月内作出批准或者不批准筹建的决定，并书面通知申请人。决定不批准的，应当书面说明理由。")
    "监管机构须自受理之日起精确6个公历月内作出筹建决定并书面通知申请人；不批准的还须书面说明理由。"
    "采用 `Ymd.addMonthsClamped? 6` 精确自然月计算，日期无效保持未定。"
    (fun f =>
      fsAnd3 (withinMonthsStatus f.applicationAcceptedDate f.decisionDate 6)
        f.writtenNoticeIssued (f.decisionIsDisapproval.not.or f.writtenReasonsProvided))
    (externalFacts := ["受理日、决定日、书面通知及不批准时是否书面说明理由"])

theorem art71_preparation_approval_full_spec (f : Art71Facts) :
    (art71PreparationApprovalProcedure.expected f = .established ↔
      (∃ endDate, f.applicationAcceptedDate.addMonthsClamped? 6 = some endDate ∧
        f.decisionDate.valid = true ∧
        f.applicationAcceptedDate.toOrdinal ≤ f.decisionDate.toOrdinal ∧
        f.decisionDate.toOrdinal ≤ endDate.toOrdinal) ∧
      f.writtenNoticeIssued = .established ∧
      (f.decisionIsDisapproval = .negated ∨ f.writtenReasonsProvided = .established)) ∧
    (art71PreparationApprovalProcedure.expected f = .negated ↔
      (∃ endDate, f.applicationAcceptedDate.addMonthsClamped? 6 = some endDate ∧
        f.decisionDate.valid = true ∧
        ¬ (f.applicationAcceptedDate.toOrdinal ≤ f.decisionDate.toOrdinal ∧
           f.decisionDate.toOrdinal ≤ endDate.toOrdinal)) ∨
      f.writtenNoticeIssued = .negated ∨
      (f.decisionIsDisapproval = .established ∧ f.writtenReasonsProvided = .negated)) := by
  simp [art71PreparationApprovalProcedure, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    withinMonthsStatus_est, withinMonthsStatus_neg, fs_or_eq_established_iff,
    fs_or_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第72条：收到批准筹建通知起精确1年内完成筹建且筹建期间不得从事保险经营活动。 -/
@[legal_model] structure Art72Facts where
  approvalNoticeReceivedDate : Ymd
  preparationCompletionDate : Ymd
  operatedInsuranceDuringPreparation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art72PreparationPeriodAndBan : LegalModel (Art72Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 72) "1"
      "申请人应当自收到批准筹建通知之日起一年内完成筹建工作；筹建期间不得从事保险经营活动。")
    "申请人须自收到批准筹建通知起精确1个公历年内完成筹建，且筹建期间严禁从事保险经营活动。"
    "采用 `Ymd.addYearsClamped? 1` 精确公历年计算，避免闰年365/366天偏差。"
    (fun f =>
      (withinYearsStatus f.approvalNoticeReceivedDate f.preparationCompletionDate 1).and
        f.operatedInsuranceDuringPreparation.not)
    (externalFacts := ["收到筹建批文日、筹建完成日及筹建期间是否开展保险经营"])

theorem art72_preparation_period_full_spec (f : Art72Facts) :
    (art72PreparationPeriodAndBan.expected f = .established ↔
      (∃ endDate, f.approvalNoticeReceivedDate.addYearsClamped? 1 = some endDate ∧
        f.preparationCompletionDate.valid = true ∧
        f.approvalNoticeReceivedDate.toOrdinal ≤ f.preparationCompletionDate.toOrdinal ∧
        f.preparationCompletionDate.toOrdinal ≤ endDate.toOrdinal) ∧
      f.operatedInsuranceDuringPreparation = .negated) ∧
    (art72PreparationPeriodAndBan.expected f = .negated ↔
      (∃ endDate, f.approvalNoticeReceivedDate.addYearsClamped? 1 = some endDate ∧
        f.preparationCompletionDate.valid = true ∧
        ¬ (f.approvalNoticeReceivedDate.toOrdinal ≤ f.preparationCompletionDate.toOrdinal ∧
           f.preparationCompletionDate.toOrdinal ≤ endDate.toOrdinal)) ∨
      f.operatedInsuranceDuringPreparation = .established) := by
  simp [art72PreparationPeriodAndBan, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, withinYearsStatus_est, withinYearsStatus_neg,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第73条：开业申请条件及受理起60日内审批颁证或书面说明理由。 -/
@[legal_model] structure Art73Facts where
  preparationCompleted : FactStatus
  meetsArt68Conditions : FactStatus
  commencementAcceptedDate : Ymd
  decisionDate : Ymd
  approved : FactStatus
  licenseIssued : FactStatus
  writtenDisapprovalWithReasons : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art73Outcome where
  eligibleToApplyForCommencement : FactStatus
  regulatorDecisionProcedureCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art73CommencementApproval : LegalModel (Art73Facts → Art73Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 73) "2"
      "国务院保险监督管理机构应当自受理开业申请之日起六十日内，作出批准或者不批准开业的决定。决定批准的，颁发经营保险业务许可证；决定不批准的，应当书面通知申请人并说明理由。")
    "筹建完成且符合第68条条件的，可申请开业；监管机构须自受理起精确60日内决定，批准颁证、不批准书面通知并说明理由。"
    "60日为法条明文日数，采用精确公历序数日计数。"
    (fun f =>
      let elig := f.preparationCompleted.and f.meetsArt68Conditions
      let within60 := withinDaysStatus f.commencementAcceptedDate f.decisionDate 60
      let branchOk :=
        (f.approved.and f.licenseIssued).or (f.approved.not.and f.writtenDisapprovalWithReasons)
      ⟨elig, within60.and branchOk⟩)
    (supporting := [.related
      (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 73) "1"
        "筹建工作完成后，申请人具备本法第六十八条规定的设立条件的，可以向国务院保险监督管理机构提出开业申请。")
      "第73条第1款开业申请前提"])
    (externalFacts := ["筹建完成、符合第68条、受理与决定日、批准颁证或不批准书面说理事实"])

theorem art73_commencement_approval_full_spec (f : Art73Facts) :
    ((art73CommencementApproval.expected f).eligibleToApplyForCommencement = .established ↔
      f.preparationCompleted = .established ∧ f.meetsArt68Conditions = .established) ∧
    ((art73CommencementApproval.expected f).eligibleToApplyForCommencement = .negated ↔
      f.preparationCompleted = .negated ∨ f.meetsArt68Conditions = .negated) ∧
    ((art73CommencementApproval.expected f).regulatorDecisionProcedureCompliant = .established ↔
      (f.commencementAcceptedDate.valid = true ∧ f.decisionDate.valid = true ∧
        f.commencementAcceptedDate.toOrdinal ≤ f.decisionDate.toOrdinal ∧
        f.decisionDate.toOrdinal ≤ f.commencementAcceptedDate.toOrdinal + 60) ∧
      ((f.approved = .established ∧ f.licenseIssued = .established) ∨
       (f.approved = .negated ∧ f.writtenDisapprovalWithReasons = .established))) ∧
    ((art73CommencementApproval.expected f).regulatorDecisionProcedureCompliant = .negated ↔
      (f.commencementAcceptedDate.valid = true ∧ f.decisionDate.valid = true ∧
        ¬ (f.commencementAcceptedDate.toOrdinal ≤ f.decisionDate.toOrdinal ∧
           f.decisionDate.toOrdinal ≤ f.commencementAcceptedDate.toOrdinal + 60)) ∨
      ((f.approved = .negated ∨ f.licenseIssued = .negated) ∧
       (f.approved = .established ∨ f.writtenDisapprovalWithReasons = .negated))) := by
  simp [art73CommencementApproval, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff, withinDaysStatus_est, withinDaysStatus_neg]

/-- 第74条：境内分支机构须经批准，不具有法人资格，民事责任由保险公司承担。 -/
@[legal_model] structure Art74Facts where
  isDomesticBranchOfInsuranceCompany : FactStatus
  approvedByInsuranceRegulator : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art74Outcome where
  branchLawfullyEstablished : FactStatus
  companyBearsBranchCivilLiability : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art74BranchApprovalAndLiability : LegalModel (Art74Facts → Art74Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 74) "2"
      "保险公司分支机构不具有法人资格，其民事责任由保险公司承担。")
    "境内设立分支机构须经保险监管机构批准；分支机构不具有独立法人资格，其民事责任由所属保险公司承担。"
    "未经批准设立分支机构的行政处罚见第164条第（六）项。"
    (fun f =>
      ⟨f.isDomesticBranchOfInsuranceCompany.and f.approvedByInsuranceRegulator,
       f.isDomesticBranchOfInsuranceCompany⟩)
    (supporting := [.related
      (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 74) "1"
        "保险公司在中华人民共和国境内设立分支机构，应当经保险监督管理机构批准。")
      "第74条第1款境内分支机构审批"])
    (externalFacts := ["是否保险公司境内分支机构及是否经保险监管机构批准"])

theorem art74_branch_approval_full_spec (f : Art74Facts) :
    ((art74BranchApprovalAndLiability.expected f).branchLawfullyEstablished = .established ↔
      f.isDomesticBranchOfInsuranceCompany = .established ∧
      f.approvedByInsuranceRegulator = .established) ∧
    ((art74BranchApprovalAndLiability.expected f).branchLawfullyEstablished = .negated ↔
      f.isDomesticBranchOfInsuranceCompany = .negated ∨
      f.approvedByInsuranceRegulator = .negated) ∧
    ((art74BranchApprovalAndLiability.expected f).companyBearsBranchCivilLiability = .established ↔
      f.isDomesticBranchOfInsuranceCompany = .established) ∧
    ((art74BranchApprovalAndLiability.expected f).companyBearsBranchCivilLiability = .negated ↔
      f.isDomesticBranchOfInsuranceCompany = .negated) := by
  simp [art74BranchApprovalAndLiability, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第75条：申请设立分支机构书面申请与四项法定材料。 -/
@[legal_model] structure Art75Facts where
  writtenApplicationSubmitted : FactStatus
  hasThreeYearPlanAndMarketAnalysis : FactStatus
  hasProposedOfficerResumesAndProof : FactStatus
  hasOtherRegulatorMaterials : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art75BranchApplicationMaterials : LegalModel (Art75Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 75) "1"
      "保险公司申请设立分支机构，应当向保险监督管理机构提出书面申请，并提交下列材料：\n（一）设立申请书；\n（二）拟设机构三年业务发展规划和市场分析材料；\n（三）拟任高级管理人员的简历及相关证明材料；\n（四）国务院保险监督管理机构规定的其他材料。")
    "申请设立分支机构须提出书面申请并提交申请书、三年业务发展规划与市场分析、拟任高管简历证明及监管部门规定之其他材料。"
    "第（四）项依现行规章确定具体材料清单。"
    (fun f => fsAnd4 f.writtenApplicationSubmitted f.hasThreeYearPlanAndMarketAnalysis
      f.hasProposedOfficerResumesAndProof f.hasOtherRegulatorMaterials)
    (externalFacts := ["书面申请及四项法定分支机构申报材料是否齐备"])

theorem art75_branch_materials_full_spec (f : Art75Facts) :
    (art75BranchApplicationMaterials.expected f = .established ↔
      f.writtenApplicationSubmitted = .established ∧
      f.hasThreeYearPlanAndMarketAnalysis = .established ∧
      f.hasProposedOfficerResumesAndProof = .established ∧
      f.hasOtherRegulatorMaterials = .established) ∧
    (art75BranchApplicationMaterials.expected f = .negated ↔
      f.writtenApplicationSubmitted = .negated ∨
      f.hasThreeYearPlanAndMarketAnalysis = .negated ∨
      f.hasProposedOfficerResumesAndProof = .negated ∨
      f.hasOtherRegulatorMaterials = .negated) := by
  simp [art75BranchApplicationMaterials, LegalModel.literal, fsAnd4_est, fsAnd4_neg]

/-- 第76条：分支机构设立申请受理起60日内审批颁证或书面说明理由。 -/
@[legal_model] structure Art76Facts where
  acceptedDate : Ymd
  decisionDate : Ymd
  approved : FactStatus
  branchLicenseIssued : FactStatus
  writtenDisapprovalWithReasons : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art76BranchApprovalProcedure : LegalModel (Art76Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 76) "1"
      "保险监督管理机构应当对保险公司设立分支机构的申请进行审查，自受理之日起六十日内作出批准或者不批准的决定。决定批准的，颁发分支机构经营保险业务许可证；决定不批准的，应当书面通知申请人并说明理由。")
    "保险监管机构审查分支机构设立申请，须自受理起精确60日内作出决定，批准颁证、不批准书面通知并说明理由。"
    "60日以精确公历序数日校验。"
    (fun f =>
      (withinDaysStatus f.acceptedDate f.decisionDate 60).and
        ((f.approved.and f.branchLicenseIssued).or
          (f.approved.not.and f.writtenDisapprovalWithReasons)))
    (externalFacts := ["受理日、决定日、批准颁证或不批准书面说理事实"])

theorem art76_branch_approval_procedure_full_spec (f : Art76Facts) :
    (art76BranchApprovalProcedure.expected f = .established ↔
      (f.acceptedDate.valid = true ∧ f.decisionDate.valid = true ∧
        f.acceptedDate.toOrdinal ≤ f.decisionDate.toOrdinal ∧
        f.decisionDate.toOrdinal ≤ f.acceptedDate.toOrdinal + 60) ∧
      ((f.approved = .established ∧ f.branchLicenseIssued = .established) ∨
       (f.approved = .negated ∧ f.writtenDisapprovalWithReasons = .established))) ∧
    (art76BranchApprovalProcedure.expected f = .negated ↔
      (f.acceptedDate.valid = true ∧ f.decisionDate.valid = true ∧
        ¬ (f.acceptedDate.toOrdinal ≤ f.decisionDate.toOrdinal ∧
           f.decisionDate.toOrdinal ≤ f.acceptedDate.toOrdinal + 60)) ∨
      ((f.approved = .negated ∨ f.branchLicenseIssued = .negated) ∧
       (f.approved = .established ∨ f.writtenDisapprovalWithReasons = .negated))) := by
  simp [art76BranchApprovalProcedure, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff, withinDaysStatus_est, withinDaysStatus_neg]

/-- 第77条：凭经营保险业务许可证向工商行政管理机关办理登记并领取营业执照。 -/
@[legal_model] structure Art77Facts where
  approvedAndHoldsInsuranceLicense : FactStatus
  registeredWithCompanyRegistry : FactStatus
  obtainedBusinessLicense : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art77CommercialRegistration : LegalModel (Art77Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 77) "1"
      "经批准设立的保险公司及其分支机构，凭经营保险业务许可证向工商行政管理机关办理登记，领取营业执照。")
    "经批准设立的保险公司及其分支机构须先持经营保险业务许可证办理登记并领取营业执照（前置审批制）。"
    "机构改革后工商行政管理职能由市场监督管理部门承继，原文保持2015年修正版忠实引述。"
    (fun f => fsAnd3 f.approvedAndHoldsInsuranceLicense f.registeredWithCompanyRegistry
      f.obtainedBusinessLicense)
    (externalFacts := ["是否持许可证、办理登记及领取营业执照"])

theorem art77_commercial_registration_full_spec (f : Art77Facts) :
    (art77CommercialRegistration.expected f = .established ↔
      f.approvedAndHoldsInsuranceLicense = .established ∧
      f.registeredWithCompanyRegistry = .established ∧
      f.obtainedBusinessLicense = .established) ∧
    (art77CommercialRegistration.expected f = .negated ↔
      f.approvedAndHoldsInsuranceLicense = .negated ∨
      f.registeredWithCompanyRegistry = .negated ∨
      f.obtainedBusinessLicense = .negated) := by
  simp [art77CommercialRegistration, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-- 第78条：取得经营保险业务许可证起精确6个月内无正当理由未登记的，许可证失效。 -/
@[legal_model] structure Art78Facts where
  licenseObtainedDate : Ymd
  checkDate : Ymd
  registeredWithRegistry : FactStatus
  hasJustifiedReasonForDelay : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art78LicenseLapseAfterSixMonths : LegalModel (Art78Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 78) "1"
      "保险公司及其分支机构自取得经营保险业务许可证之日起六个月内，无正当理由未向工商行政管理机关办理登记的，其经营保险业务许可证失效。")
    "自取得经营保险业务许可证起超过精确6个公历月，仍未办理工商登记且无正当理由的，其许可证依法失效。"
    "存在正当理由或已办理登记或在6个月内均不触发失效；日期无效保持未定。"
    (fun f =>
      fsAnd3 (afterMonthsStatus f.licenseObtainedDate f.checkDate 6)
        f.registeredWithRegistry.not f.hasJustifiedReasonForDelay.not)
    (externalFacts := ["领证日、核查日、是否已登记及是否存在正当理由"])

theorem art78_license_lapse_full_spec (f : Art78Facts) :
    (art78LicenseLapseAfterSixMonths.expected f = .established ↔
      (∃ endDate, f.licenseObtainedDate.addMonthsClamped? 6 = some endDate ∧
        f.checkDate.valid = true ∧ endDate.toOrdinal < f.checkDate.toOrdinal) ∧
      f.registeredWithRegistry = .negated ∧
      f.hasJustifiedReasonForDelay = .negated) ∧
    (art78LicenseLapseAfterSixMonths.expected f = .negated ↔
      (∃ endDate, f.licenseObtainedDate.addMonthsClamped? 6 = some endDate ∧
        f.checkDate.valid = true ∧ f.checkDate.toOrdinal ≤ endDate.toOrdinal) ∨
      f.registeredWithRegistry = .established ∨
      f.hasJustifiedReasonForDelay = .established) := by
  simp [art78LicenseLapseAfterSixMonths, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    afterMonthsStatus_est, afterMonthsStatus_neg, fs_not_eq_established_iff,
    fs_not_eq_negated_iff]

/-- 第79条：保险公司在境外设立子公司或分支机构须经国务院保险监督管理机构批准。 -/
@[legal_model] structure Art79Facts where
  setsUpOverseasSubsidiaryOrBranch : FactStatus
  approvedByStateCouncilRegulator : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art79OverseasEntityApproval : LegalModel (Art79Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 79) "1"
      "保险公司在中华人民共和国境外设立子公司、分支机构，应当经国务院保险监督管理机构批准。")
    "保险公司在境外设立子公司或分支机构须经国务院保险监督管理机构批准（派出机构无权审批）。"
    "东道国准入要求另依境外法确定。"
    (fun f => f.setsUpOverseasSubsidiaryOrBranch.and f.approvedByStateCouncilRegulator)
    (externalFacts := ["是否拟在境外设立子公司/分支机构及是否获国务院保险监管机构批准"])

theorem art79_overseas_entity_full_spec (f : Art79Facts) :
    (art79OverseasEntityApproval.expected f = .established ↔
      f.setsUpOverseasSubsidiaryOrBranch = .established ∧
      f.approvedByStateCouncilRegulator = .established) ∧
    (art79OverseasEntityApproval.expected f = .negated ↔
      f.setsUpOverseasSubsidiaryOrBranch = .negated ∨
      f.approvedByStateCouncilRegulator = .negated) := by
  simp [art79OverseasEntityApproval, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第80条：外国保险机构境内设立代表机构须经国务院保险监管机构批准且不得从事保险经营活动。 -/
@[legal_model] structure Art80Facts where
  isForeignInsurerDomesticRepOffice : FactStatus
  approvedByStateCouncilRegulator : FactStatus
  engagesInInsuranceBusiness : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art80ForeignRepOfficeCompliance : LegalModel (Art80Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 80) "1"
      "外国保险机构在中华人民共和国境内设立代表机构，应当经国务院保险监督管理机构批准。代表机构不得从事保险经营活动。")
    "外国保险机构境内代表机构须经国务院保险监管机构批准设立，且严禁从事保险经营活动。"
    "擅自设立或从事保险经营活动的行政处罚由第173条规范。"
    (fun f => fsAnd3 f.isForeignInsurerDomesticRepOffice f.approvedByStateCouncilRegulator
      f.engagesInInsuranceBusiness.not)
    (externalFacts := ["是否外国保险机构境内代表机构、是否获批及是否从事保险经营活动"])

theorem art80_foreign_rep_office_full_spec (f : Art80Facts) :
    (art80ForeignRepOfficeCompliance.expected f = .established ↔
      f.isForeignInsurerDomesticRepOffice = .established ∧
      f.approvedByStateCouncilRegulator = .established ∧
      f.engagesInInsuranceBusiness = .negated) ∧
    (art80ForeignRepOfficeCompliance.expected f = .negated ↔
      f.isForeignInsurerDomesticRepOffice = .negated ∨
      f.approvedByStateCouncilRegulator = .negated ∨
      f.engagesInInsuranceBusiness = .established) := by
  simp [art80ForeignRepOfficeCompliance, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第81条：保险公司董监高品行、法律熟悉度、经营管理能力及任职前核准资格。 -/
@[legal_model] structure Art81Facts where
  goodCharacter : FactStatus
  familiarWithInsuranceLaws : FactStatus
  hasRequiredManagementCapability : FactStatus
  qualificationApprovedBeforeTakingOffice : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art81OfficerQualification : LegalModel (Art81Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 81) "1"
      "保险公司的董事、监事和高级管理人员，应当品行良好，熟悉与保险相关的法律、行政法规，具有履行职责所需的经营管理能力，并在任职前取得保险监督管理机构核准的任职资格。")
    "保险公司董监高须兼具良好品行、熟悉保险法律法规、履行职责所需经营管理能力，且必须在任职前取得保险监管机构核准资格。"
    "高管范围由第81条第2款授权国务院保险监督管理机构规定；聘任无资格人员的处罚见第167条。"
    (fun f => fsAnd4 f.goodCharacter f.familiarWithInsuranceLaws
      f.hasRequiredManagementCapability f.qualificationApprovedBeforeTakingOffice)
    (supporting := [.related
      (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 81) "2"
        "保险公司高级管理人员的范围由国务院保险监督管理机构规定。")
      "第81条第2款高管范围授权规定"])
    (externalFacts := ["品行、法律熟悉度、经营管理能力及任职前资格核准事实"])

theorem art81_officer_qualification_full_spec (f : Art81Facts) :
    (art81OfficerQualification.expected f = .established ↔
      f.goodCharacter = .established ∧
      f.familiarWithInsuranceLaws = .established ∧
      f.hasRequiredManagementCapability = .established ∧
      f.qualificationApprovedBeforeTakingOffice = .established) ∧
    (art81OfficerQualification.expected f = .negated ↔
      f.goodCharacter = .negated ∨
      f.familiarWithInsuranceLaws = .negated ∨
      f.hasRequiredManagementCapability = .negated ∨
      f.qualificationApprovedBeforeTakingOffice = .negated) := by
  simp [art81OfficerQualification, LegalModel.literal, fsAnd4_est, fsAnd4_neg]

/-- 第82条：董监高任职禁止情形（公司法第146条或两类被取消/吊销资格未逾精确5年）。 -/
@[legal_model] structure Art82Facts where
  hasCompanyLawArt146Disqualification : FactStatus
  financialQualificationRevokedForMisconduct : FactStatus
  professionalLicenseRevokedForMisconduct : FactStatus
  revocationDate : Ymd
  appointmentCheckDate : Ymd
  deriving DecidableEq, Repr

@[legal_model] def art82OfficerDisqualified : LegalModel (Art82Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 82) "1"
      "有《中华人民共和国公司法》第一百四十六条规定的情形或者下列情形之一的，不得担任保险公司的董事、监事、高级管理人员：\n（一）因违法行为或者违纪行为被金融监督管理机构取消任职资格的金融机构的董事、监事、高级管理人员，自被取消任职资格之日起未逾五年的；\n（二）因违法行为或者违纪行为被吊销执业资格的律师、注册会计师或者资产评估机构、验证机构等机构的专业人员，自被吊销执业资格之日起未逾五年的。")
    "凡具公司法第146条情形，或因违法违纪被取消金融高管任职资格/被吊销专业执业资格自该日起未逾精确5个公历年者，均不得担任保险公司董监高。"
    "2023年修订《公司法》将原第146条移列第178条，本条忠实保留2015年修正版法条引用，外部核验须按现行公司法对应条文衔接。"
    (fun f =>
      let within5 := withinYearsStatus f.revocationDate f.appointmentCheckDate 5
      f.hasCompanyLawArt146Disqualification.or
        ((f.financialQualificationRevokedForMisconduct.or
          f.professionalLicenseRevokedForMisconduct).and within5))
    (externalFacts := ["公司法第146条情形、取消/吊销资格事实及处分日与核查日"])

theorem art82_officer_disqualified_full_spec (f : Art82Facts) :
    (art82OfficerDisqualified.expected f = .established ↔
      f.hasCompanyLawArt146Disqualification = .established ∨
      ((f.financialQualificationRevokedForMisconduct = .established ∨
        f.professionalLicenseRevokedForMisconduct = .established) ∧
       ∃ endDate, f.revocationDate.addYearsClamped? 5 = some endDate ∧
         f.appointmentCheckDate.valid = true ∧
         f.revocationDate.toOrdinal ≤ f.appointmentCheckDate.toOrdinal ∧
         f.appointmentCheckDate.toOrdinal ≤ endDate.toOrdinal)) ∧
    (art82OfficerDisqualified.expected f = .negated ↔
      f.hasCompanyLawArt146Disqualification = .negated ∧
      ((f.financialQualificationRevokedForMisconduct = .negated ∧
        f.professionalLicenseRevokedForMisconduct = .negated) ∨
       ∃ endDate, f.revocationDate.addYearsClamped? 5 = some endDate ∧
         f.appointmentCheckDate.valid = true ∧
         ¬ (f.revocationDate.toOrdinal ≤ f.appointmentCheckDate.toOrdinal ∧
            f.appointmentCheckDate.toOrdinal ≤ endDate.toOrdinal))) := by
  simp [art82OfficerDisqualified, LegalModel.literal, fs_or_eq_established_iff,
    fs_or_eq_negated_iff, fs_and_eq_established_iff, fs_and_eq_negated_iff,
    withinYearsStatus_est, withinYearsStatus_neg]

/-- 第83条：董监高执行职务违法、违规或违章程致公司损失的赔偿责任。 -/
@[legal_model] structure Art83Facts where
  isDirectorSupervisorOrOfficerExecutingDuties : FactStatus
  violatedLawAdminRegOrArticles : FactStatus
  causedLossToCompany : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art83OfficerCompensationLiability : LegalModel (Art83Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 83) "1"
      "保险公司的董事、监事、高级管理人员执行公司职务时违反法律、行政法规或者公司章程的规定，给公司造成损失的，应当承担赔偿责任。")
    "董监高执行职务违反法律、行政法规或公司章程并致公司损失的，依法承担赔偿责任。"
    "具体赔偿金额及过错归责衔接民法典与公司法。"
    (fun f => fsAnd3 f.isDirectorSupervisorOrOfficerExecutingDuties
      f.violatedLawAdminRegOrArticles f.causedLossToCompany)
    (externalFacts := ["职务执行身份、违法违规违章程事实及是否造成公司损失"])

theorem art83_officer_liability_full_spec (f : Art83Facts) :
    (art83OfficerCompensationLiability.expected f = .established ↔
      f.isDirectorSupervisorOrOfficerExecutingDuties = .established ∧
      f.violatedLawAdminRegOrArticles = .established ∧
      f.causedLossToCompany = .established) ∧
    (art83OfficerCompensationLiability.expected f = .negated ↔
      f.isDirectorSupervisorOrOfficerExecutingDuties = .negated ∨
      f.violatedLawAdminRegOrArticles = .negated ∨
      f.causedLossToCompany = .negated) := by
  simp [art83OfficerCompensationLiability, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-- 第84条明列的八项须经保险监管机构批准的重大变更事项。 -/
@[legal_model, legal_non_action] inductive Art84MajorChange where
  | changeName
  | changeRegisteredCapital
  | changeBusinessPremises
  | revokeBranch
  | divisionOrMerger
  | amendArticles
  | changeFivePercentShareholder
  | otherRegulatorSpecified
  deriving DecidableEq, Repr

@[legal_model] def art84MajorChanges : LegalModel (List Art84MajorChange) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 84) "1"
      "保险公司有下列情形之一的，应当经保险监督管理机构批准：\n（一）变更名称；\n（二）变更注册资本；\n（三）变更公司或者分支机构的营业场所；\n（四）撤销分支机构；\n（五）公司分立或者合并；\n（六）修改公司章程；\n（七）变更出资额占有限责任公司资本总额百分之五以上的股东，或者变更持有股份有限公司股份百分之五以上的股东；\n（八）国务院保险监督管理机构规定的其他情形。")
    "第84条完整明列八项须经保险监管机构批准的保险公司重大变更事项。"
    "违反本条未经批准变更的行政罚则由第162条规定。"
    [.changeName, .changeRegisteredCapital, .changeBusinessPremises, .revokeBranch,
     .divisionOrMerger, .amendArticles, .changeFivePercentShareholder, .otherRegulatorSpecified]

@[legal_model] def art84MajorChangesMap : EnumerationMapping art84MajorChanges :=
  art84MajorChanges.mapAtoms
    [("变更名称", .changeName),
     ("变更注册资本", .changeRegisteredCapital),
     ("变更公司或者分支机构的营业场所", .changeBusinessPremises),
     ("撤销分支机构", .revokeBranch),
     ("公司分立或者合并", .divisionOrMerger),
     ("修改公司章程", .amendArticles),
     ("变更出资额占有限责任公司资本总额百分之五以上的股东，或者变更持有股份有限公司股份百分之五以上的股东",
      .changeFivePercentShareholder),
     ("国务院保险监督管理机构规定的其他情形", .otherRegulatorSpecified)]

/-- 第84条第（七）项精确5%股东变更门槛（`20 * stake ≥ total` 且 `total > 0`）及其他七项批准触发。 -/
@[legal_model] structure Art84Facts where
  hasOtherListedMajorChange : FactStatus
  changesShareholder : FactStatus
  shareholderStake : Option Nat
  totalCapitalOrShares : Option Nat
  approvedByInsuranceRegulator : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art84Outcome where
  regulatorApprovalRequired : FactStatus
  changeLawful : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art84MajorChangeApproval : LegalModel (Art84Facts → Art84Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 84) "1"
      "保险公司有下列情形之一的，应当经保险监督管理机构批准：\n（一）变更名称；\n（二）变更注册资本；\n（三）变更公司或者分支机构的营业场所；\n（四）撤销分支机构；\n（五）公司分立或者合并；\n（六）修改公司章程；\n（七）变更出资额占有限责任公司资本总额百分之五以上的股东，或者变更持有股份有限公司股份百分之五以上的股东；\n（八）国务院保险监督管理机构规定的其他情形。")
    "发生其余七项重大变更之一，或变更持股/出资达5%以上（以精确整数交叉相乘 `total > 0 ∧ total ≤ 20 * stake` 核验）股东的，均须经保险监管机构批准。"
    "总股本或出资额为0或未核定时保持未定，防止除零或误判。"
    (fun f =>
      let fivePct : FactStatus :=
        match f.shareholderStake, f.totalCapitalOrShares with
        | some s, some t =>
          if t > 0 then FactStatus.ofBool (decide (t ≤ 20 * s)) else .undetermined
        | _, _ => .undetermined
      let req := f.hasOtherListedMajorChange.or (f.changesShareholder.and fivePct)
      ⟨req, req.not.or f.approvedByInsuranceRegulator⟩)
    (externalFacts := ["其他重大变更、是否变更股东、股东出资/持股数与总股本/总出资及监管批准"])

theorem art84_major_change_full_spec (f : Art84Facts) :
    ((art84MajorChangeApproval.expected f).regulatorApprovalRequired = .established ↔
      f.hasOtherListedMajorChange = .established ∨
      (f.changesShareholder = .established ∧
       ∃ s t, f.shareholderStake = some s ∧ f.totalCapitalOrShares = some t ∧
         t > 0 ∧ t ≤ 20 * s)) ∧
    ((art84MajorChangeApproval.expected f).regulatorApprovalRequired = .negated ↔
      f.hasOtherListedMajorChange = .negated ∧
      (f.changesShareholder = .negated ∨
       ∃ s t, f.shareholderStake = some s ∧ f.totalCapitalOrShares = some t ∧
         t > 0 ∧ 20 * s < t)) ∧
    ((art84MajorChangeApproval.expected f).changeLawful = .established ↔
      (f.hasOtherListedMajorChange = .negated ∧
       (f.changesShareholder = .negated ∨
        ∃ s t, f.shareholderStake = some s ∧ f.totalCapitalOrShares = some t ∧
          t > 0 ∧ 20 * s < t)) ∨
      f.approvedByInsuranceRegulator = .established) ∧
    ((art84MajorChangeApproval.expected f).changeLawful = .negated ↔
      (f.hasOtherListedMajorChange = .established ∨
       (f.changesShareholder = .established ∧
        ∃ s t, f.shareholderStake = some s ∧ f.totalCapitalOrShares = some t ∧
          t > 0 ∧ t ≤ 20 * s)) ∧
      f.approvedByInsuranceRegulator = .negated) := by
  cases hs : f.shareholderStake <;> cases ht : f.totalCapitalOrShares
  · simp [art84MajorChangeApproval, LegalModel.literal, hs, ht, fs_or_eq_established_iff,
      fs_or_eq_negated_iff, fs_and_eq_established_iff, fs_and_eq_negated_iff,
      fs_not_eq_established_iff, fs_not_eq_negated_iff]
  · simp [art84MajorChangeApproval, LegalModel.literal, hs, ht, fs_or_eq_established_iff,
      fs_or_eq_negated_iff, fs_and_eq_established_iff, fs_and_eq_negated_iff,
      fs_not_eq_established_iff, fs_not_eq_negated_iff]
  · simp [art84MajorChangeApproval, LegalModel.literal, hs, ht, fs_or_eq_established_iff,
      fs_or_eq_negated_iff, fs_and_eq_established_iff, fs_and_eq_negated_iff,
      fs_not_eq_established_iff, fs_not_eq_negated_iff]
  · case some.some s t =>
    by_cases hpos : t > 0
    · have h1 : FactStatus.ofBool (decide (t ≤ 20 * s)) = .established ↔ t ≤ 20 * s := by
        by_cases h : t ≤ 20 * s <;> simp [FactStatus.ofBool, h]
      have h2 : FactStatus.ofBool (decide (t ≤ 20 * s)) = .negated ↔ 20 * s < t := by
        by_cases h : t ≤ 20 * s
        · have hlt : ¬ 20 * s < t := by omega
          simp [FactStatus.ofBool, h, hlt]
        · have hlt : 20 * s < t := by omega
          simp [FactStatus.ofBool, h, hlt]
      simp [art84MajorChangeApproval, LegalModel.literal, hs, ht, hpos, fs_or_eq_established_iff,
        fs_or_eq_negated_iff, fs_and_eq_established_iff, fs_and_eq_negated_iff,
        fs_not_eq_established_iff, fs_not_eq_negated_iff, h1, h2]
    · simp [art84MajorChangeApproval, LegalModel.literal, hs, ht, hpos, fs_or_eq_established_iff,
        fs_or_eq_negated_iff, fs_and_eq_established_iff, fs_and_eq_negated_iff,
        fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第85条：聘用专业人员并建立精算报告制度与合规报告制度。 -/
@[legal_model] structure Art85Facts where
  hiredQualifiedProfessionals : FactStatus
  establishedActuarialReportingSystem : FactStatus
  establishedComplianceReportingSystem : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art85ActuarialAndComplianceSystems : LegalModel (Art85Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 85) "1"
      "保险公司应当聘用专业人员，建立精算报告制度和合规报告制度。")
    "保险公司须同时聘用专业人员并建立精算报告制度与合规报告制度。"
    "总精算师与合规负责人的任职资格细则由配套规章规范。"
    (fun f => fsAnd3 f.hiredQualifiedProfessionals f.establishedActuarialReportingSystem
      f.establishedComplianceReportingSystem)
    (externalFacts := ["专业人员聘用及精算、合规两项报告制度建立情况"])

theorem art85_actuarial_compliance_full_spec (f : Art85Facts) :
    (art85ActuarialAndComplianceSystems.expected f = .established ↔
      f.hiredQualifiedProfessionals = .established ∧
      f.establishedActuarialReportingSystem = .established ∧
      f.establishedComplianceReportingSystem = .established) ∧
    (art85ActuarialAndComplianceSystems.expected f = .negated ↔
      f.hiredQualifiedProfessionals = .negated ∨
      f.establishedActuarialReportingSystem = .negated ∨
      f.establishedComplianceReportingSystem = .negated) := by
  simp [art85ActuarialAndComplianceSystems, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-- 第86条：按规定报送报告报表及如实记录（禁虚假记载、误导性陈述、重大遗漏）。 -/
@[legal_model] structure Art86Facts where
  submittedRequiredReportsOnRule : FactStatus
  truthfullyRecordedBusinessMatters : FactStatus
  hasFalseRecord : FactStatus
  hasMisleadingStatement : FactStatus
  hasMaterialOmission : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art86TruthfulRegulatoryReporting : LegalModel (Art86Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 86) "2"
      "保险公司的偿付能力报告、财务会计报告、精算报告、合规报告及其他有关报告、报表、文件和资料必须如实记录保险业务事项，不得有虚假记载、误导性陈述和重大遗漏。")
    "保险公司须按规定报送各类监管报告文件，且须如实记录业务事项，不得存在虚假记载、误导性陈述或重大遗漏。"
    "未按规定报送处罚见第169条，编制提供虚假报告资料处罚见第170条第（一）项。"
    (fun f =>
      fsAnd5 f.submittedRequiredReportsOnRule f.truthfullyRecordedBusinessMatters
        f.hasFalseRecord.not f.hasMisleadingStatement.not f.hasMaterialOmission.not)
    (supporting := [.related
      (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 86) "1"
        "保险公司应当按照保险监督管理机构的规定，报送有关报告、报表、文件和资料。")
      "第86条第1款按规定报送报告文件"])
    (externalFacts := ["是否按规报送、是否如实记录及是否存在虚假记载/误导性陈述/重大遗漏"])

theorem art86_truthful_reporting_full_spec (f : Art86Facts) :
    (art86TruthfulRegulatoryReporting.expected f = .established ↔
      f.submittedRequiredReportsOnRule = .established ∧
      f.truthfullyRecordedBusinessMatters = .established ∧
      f.hasFalseRecord = .negated ∧
      f.hasMisleadingStatement = .negated ∧
      f.hasMaterialOmission = .negated) ∧
    (art86TruthfulRegulatoryReporting.expected f = .negated ↔
      f.submittedRequiredReportsOnRule = .negated ∨
      f.truthfullyRecordedBusinessMatters = .negated ∨
      f.hasFalseRecord = .established ∨
      f.hasMisleadingStatement = .established ∨
      f.hasMaterialOmission = .established) := by
  simp [art86TruthfulRegulatoryReporting, LegalModel.literal, fsAnd5_est, fsAnd5_neg,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第87条：账簿原始凭证保管期限——保险期间一年以下不得少于精确5年，超过一年不得少于精确10年。 -/
@[legal_model] structure Art87Facts where
  properlyStoredCompleteBooksAndVouchers : FactStatus
  insurancePeriodExceedsOneYear : FactStatus
  contractTerminationDate : Ymd
  retentionEndDate : Ymd
  deriving DecidableEq, Repr

@[legal_model] def art87RecordRetentionCompliance : LegalModel (Art87Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 87) "2"
      "前款规定的账簿、原始凭证和有关资料的保管期限，自保险合同终止之日起计算，保险期间在一年以下的不得少于五年，保险期间超过一年的不得少于十年。")
    "自保险合同终止之日起算：保险期间在一年以下（含一年）的保管期不得少于精确5个公历年，保险期间超过一年的不得少于精确10个公历年。"
    "以 `Ymd.addYearsClamped? 5` 与 `10` 精确判定保管终止日是否达到法定最低届满日。"
    (fun f =>
      let meets5 : FactStatus :=
        match f.contractTerminationDate.addYearsClamped? 5 with
        | some minEnd => ymdLeStatus minEnd f.retentionEndDate
        | none => .undetermined
      let meets10 : FactStatus :=
        match f.contractTerminationDate.addYearsClamped? 10 with
        | some minEnd => ymdLeStatus minEnd f.retentionEndDate
        | none => .undetermined
      let tierOk :=
        (f.insurancePeriodExceedsOneYear.not.and meets5).or
          (f.insurancePeriodExceedsOneYear.and meets10)
      f.properlyStoredCompleteBooksAndVouchers.and tierOk)
    (supporting := [.related
      (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 87) "1"
        "保险公司应当按照国务院保险监督管理机构的规定妥善保管业务经营活动的完整账簿、原始凭证和有关资料。")
      "第87条第1款妥善保管完整账簿与原始凭证"])
    (externalFacts := ["是否妥善完整保管、保险期间是否超过一年以及合同终止日与实际保管截止日"])

theorem art87_record_retention_full_spec (f : Art87Facts) :
    (art87RecordRetentionCompliance.expected f = .established ↔
      f.properlyStoredCompleteBooksAndVouchers = .established ∧
      ((f.insurancePeriodExceedsOneYear = .negated ∧
        ∃ min5, f.contractTerminationDate.addYearsClamped? 5 = some min5 ∧
          min5.valid = true ∧ f.retentionEndDate.valid = true ∧
          min5.toOrdinal ≤ f.retentionEndDate.toOrdinal) ∨
       (f.insurancePeriodExceedsOneYear = .established ∧
        ∃ min10, f.contractTerminationDate.addYearsClamped? 10 = some min10 ∧
          min10.valid = true ∧ f.retentionEndDate.valid = true ∧
          min10.toOrdinal ≤ f.retentionEndDate.toOrdinal))) ∧
    (art87RecordRetentionCompliance.expected f = .negated ↔
      f.properlyStoredCompleteBooksAndVouchers = .negated ∨
      ((f.insurancePeriodExceedsOneYear = .established ∨
        ∃ min5, f.contractTerminationDate.addYearsClamped? 5 = some min5 ∧
          min5.valid = true ∧ f.retentionEndDate.valid = true ∧
          f.retentionEndDate.toOrdinal < min5.toOrdinal) ∧
       (f.insurancePeriodExceedsOneYear = .negated ∨
        ∃ min10, f.contractTerminationDate.addYearsClamped? 10 = some min10 ∧
          min10.valid = true ∧ f.retentionEndDate.valid = true ∧
          f.retentionEndDate.toOrdinal < min10.toOrdinal))) := by
  cases h5 : f.contractTerminationDate.addYearsClamped? 5 <;>
  cases h10 : f.contractTerminationDate.addYearsClamped? 10 <;>
    simp [art87RecordRetentionCompliance, LegalModel.literal, h5, h10, fs_and_eq_established_iff,
      fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff,
      fs_not_eq_established_iff, fs_not_eq_negated_iff, ymdLeStatus_est, ymdLeStatus_neg]

/-- 第88条：聘请或解聘会计师/评估/评级中介均须报告监管机构，解聘另须说明理由。 -/
@[legal_model] structure Art88Facts where
  engagesIntermediary : FactStatus
  dismissesIntermediary : FactStatus
  reportedToRegulator : FactStatus
  statedReasonsForDismissal : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art88IntermediaryEngagementReport : LegalModel (Art88Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 88) "1"
      "保险公司聘请或者解聘会计师事务所、资产评估机构、资信评级机构等中介服务机构，应当向保险监督管理机构报告；解聘会计师事务所、资产评估机构、资信评级机构等中介服务机构，应当说明理由。")
    "聘请或解聘专业中介服务机构均须向保险监管机构报告；解聘时额外须说明理由（聘请与解聘义务不对称）。"
    "仅在未聘请亦未解聘时不触发本条报告与说明理由义务。"
    (fun f =>
      let reportOk := (f.engagesIntermediary.or f.dismissesIntermediary).not.or f.reportedToRegulator
      let reasonOk := f.dismissesIntermediary.not.or f.statedReasonsForDismissal
      reportOk.and reasonOk)
    (externalFacts := ["是否聘请或解聘专业中介、是否向监管机构报告以及解聘是否说明理由"])

theorem art88_intermediary_report_full_spec (f : Art88Facts) :
    (art88IntermediaryEngagementReport.expected f = .established ↔
      ((f.engagesIntermediary = .negated ∧ f.dismissesIntermediary = .negated) ∨
        f.reportedToRegulator = .established) ∧
      (f.dismissesIntermediary = .negated ∨ f.statedReasonsForDismissal = .established)) ∧
    (art88IntermediaryEngagementReport.expected f = .negated ↔
      ((f.engagesIntermediary = .established ∨ f.dismissesIntermediary = .established) ∧
        f.reportedToRegulator = .negated) ∨
      (f.dismissesIntermediary = .established ∧ f.statedReasonsForDismissal = .negated)) := by
  simp [art88IntermediaryEngagementReport, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第89条：保险公司解散审批、寿险公司限制解散（仅分立/合并/依法撤销）及清算组义务。 -/
@[legal_model] structure Art89Facts where
  isLifeInsuranceCompany : FactStatus
  reasonIsDivisionOrMerger : FactStatus
  reasonIsLawfulRevocation : FactStatus
  reasonIsShareholderResolutionOrArticles : FactStatus
  approvedByStateCouncilRegulator : FactStatus
  liquidationGroupEstablished : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art89CompanyDissolution : LegalModel (Art89Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 89) "2"
      "经营有人寿保险业务的保险公司，除因分立、合并或者被依法撤销外，不得解散。")
    "一般保险公司因分立合并、股东会决议或章程事由解散须经国务院保险监管机构批准；经营人寿保险业务者不得因股东会决议或章程事由自行解散，仅限分立、合并或依法撤销；解散均须依法成立清算组。"
    "寿险公司撤销或破产时的合同及责任准备金强制转让由第92条衔接。"
    (fun f =>
      let lifeAllowed :=
        f.isLifeInsuranceCompany.not.or (f.reasonIsDivisionOrMerger.or f.reasonIsLawfulRevocation)
      let validGround :=
        fsOr3 f.reasonIsDivisionOrMerger f.reasonIsLawfulRevocation
          f.reasonIsShareholderResolutionOrArticles
      let approvalOrRevocation :=
        f.reasonIsLawfulRevocation.or f.approvedByStateCouncilRegulator
      fsAnd4 validGround lifeAllowed approvalOrRevocation f.liquidationGroupEstablished)
    (supporting := [
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 89) "1"
        "保险公司因分立、合并需要解散，或者股东会、股东大会决议解散，或者公司章程规定的解散事由出现，经国务院保险监督管理机构批准后解散。")
        "第89条第1款一般保险公司解散事由与批准",
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 89) "3"
        "保险公司解散，应当依法成立清算组进行清算。")
        "第89条第3款清算组设立义务"
    ])
    (externalFacts := ["是否寿险公司、解散事由类别、监管批准及清算组设立情况"])

theorem art89_company_dissolution_full_spec (f : Art89Facts) :
    (art89CompanyDissolution.expected f = .established ↔
      (f.reasonIsDivisionOrMerger = .established ∨ f.reasonIsLawfulRevocation = .established ∨
       f.reasonIsShareholderResolutionOrArticles = .established) ∧
      (f.isLifeInsuranceCompany = .negated ∨
       f.reasonIsDivisionOrMerger = .established ∨ f.reasonIsLawfulRevocation = .established) ∧
      (f.reasonIsLawfulRevocation = .established ∨ f.approvedByStateCouncilRegulator = .established) ∧
      f.liquidationGroupEstablished = .established) ∧
    (art89CompanyDissolution.expected f = .negated ↔
      (f.reasonIsDivisionOrMerger = .negated ∧ f.reasonIsLawfulRevocation = .negated ∧
       f.reasonIsShareholderResolutionOrArticles = .negated) ∨
      (f.isLifeInsuranceCompany = .established ∧
       f.reasonIsDivisionOrMerger = .negated ∧ f.reasonIsLawfulRevocation = .negated) ∨
      (f.reasonIsLawfulRevocation = .negated ∧ f.approvedByStateCouncilRegulator = .negated) ∨
      f.liquidationGroupEstablished = .negated) := by
  simp [art89CompanyDissolution, LegalModel.literal, fsAnd4_est, fsAnd4_neg, fsOr3_est, fsOr3_neg,
    fs_or_eq_established_iff, fs_or_eq_negated_iff, fs_not_eq_established_iff,
    fs_not_eq_negated_iff]

/-- 第90条：破产重整、和解与清算申请主体及国务院保险监管机构前置同意或直接申请权。 -/
@[legal_model] structure Art90Facts where
  hasBankruptcyLawArt2Ground : FactStatus
  applicantIsCompanyOrCreditor : FactStatus
  applicantIsStateCouncilRegulator : FactStatus
  regulatorConsented : FactStatus
  seeksComposition : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art90BankruptcyPetition : LegalModel (Art90Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 90) "1"
      "保险公司有《中华人民共和国企业破产法》第二条规定情形的，经国务院保险监督管理机构同意，保险公司或者其债权人可以依法向人民法院申请重整、和解或者破产清算；国务院保险监督管理机构也可以依法向人民法院申请对该保险公司进行重整或者破产清算。")
    "具备企业破产法第2条情形时：公司或债权人经国务院保险监管机构同意可申请重整、和解或破产清算；国务院保险监管机构可直接申请重整或破产清算（不含和解）。"
    "被整顿、被接管期间的监管申请权另由第148条重申。"
    (fun f =>
      let partyTrack := f.applicantIsCompanyOrCreditor.and f.regulatorConsented
      let regulatorTrack := f.applicantIsStateCouncilRegulator.and f.seeksComposition.not
      f.hasBankruptcyLawArt2Ground.and (partyTrack.or regulatorTrack))
    (externalFacts := ["是否具备破产法第2条情形、申请人身份、监管机构是否同意及申请程序是否为和解"])

theorem art90_bankruptcy_petition_full_spec (f : Art90Facts) :
    (art90BankruptcyPetition.expected f = .established ↔
      f.hasBankruptcyLawArt2Ground = .established ∧
      ((f.applicantIsCompanyOrCreditor = .established ∧ f.regulatorConsented = .established) ∨
       (f.applicantIsStateCouncilRegulator = .established ∧ f.seeksComposition = .negated))) ∧
    (art90BankruptcyPetition.expected f = .negated ↔
      f.hasBankruptcyLawArt2Ground = .negated ∨
      ((f.applicantIsCompanyOrCreditor = .negated ∨ f.regulatorConsented = .negated) ∧
       (f.applicantIsStateCouncilRegulator = .negated ∨ f.seeksComposition = .established))) := by
  simp [art90BankruptcyPetition, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第91条明列的破产财产四项清偿顺位（在优先清偿破产费用和共益债务之后）。 -/
@[legal_model, legal_non_action] inductive Art91BankruptcyPriority where
  | employeeClaims
  | insurancePayoutClaims
  | socialInsuranceAndTaxes
  | ordinaryClaims
  deriving DecidableEq, Repr

@[legal_model] def art91PriorityTiers : LegalModel (List Art91BankruptcyPriority) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 91) "1"
      "破产财产在优先清偿破产费用和共益债务后，按照下列顺序清偿：\n（一）所欠职工工资和医疗、伤残补助、抚恤费用，所欠应当划入职工个人账户的基本养老保险、基本医疗保险费用，以及法律、行政法规规定应当支付给职工的补偿金；\n（二）赔偿或者给付保险金；\n（三）保险公司欠缴的除第（一）项规定以外的社会保险费用和所欠税款；\n（四）普通破产债权。")
    "第91条第1款确立保险公司破产财产四级清偿顺位：保险金债权优先于非个人账户社保与税款及普通破产债权。"
    "破产费用与共益债务先于全部四顺位清偿；同一顺位不足清偿时按比例分配。"
    [.employeeClaims, .insurancePayoutClaims, .socialInsuranceAndTaxes, .ordinaryClaims]

@[legal_model] def art91PriorityTiersMap : EnumerationMapping art91PriorityTiers :=
  art91PriorityTiers.mapAtoms
    [("所欠职工工资和医疗、伤残补助、抚恤费用，所欠应当划入职工个人账户的基本养老保险、基本医疗保险费用，以及法律、行政法规规定应当支付给职工的补偿金",
      .employeeClaims),
     ("赔偿或者给付保险金", .insurancePayoutClaims),
     ("保险公司欠缴的除第（一）项规定以外的社会保险费用和所欠税款", .socialInsuranceAndTaxes),
     ("普通破产债权", .ordinaryClaims)]

/-- 第91条：破产清偿顺位、同顺位不足按比例分配及高管工资按职工平均工资计算上限。 -/
@[legal_model] structure Art91Facts where
  expensesAndCommonDebtsPaidFirst : FactStatus
  strictFourTierOrderFollowed : FactStatus
  sameTierInsufficientPaidProRata : FactStatus
  executiveSalaryFen : Option Nat
  averageEmployeeSalaryFen : Option Nat
  deriving DecidableEq, Repr

@[legal_model] def art91BankruptcyDistributionCompliance : LegalModel (Art91Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 91) "3"
      "破产保险公司的董事、监事和高级管理人员的工资，按照该公司职工的平均工资计算。")
    "破产财产须优先清偿破产费用与共益债务、严格依四级顺位清偿、同顺位不足时按比例分配，且董监高工资不得高于公司职工平均工资。"
    "实际分摊计算精度依破产清算方案核定。"
    (fun f =>
      fsAnd4 f.expensesAndCommonDebtsPaidFirst f.strictFourTierOrderFollowed
        f.sameTierInsufficientPaidProRata
        (optNatLeStatus f.executiveSalaryFen f.averageEmployeeSalaryFen))
    (supporting := [.related
      (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 91) "2"
        "破产财产不足以清偿同一顺序的清偿要求的，按照比例分配。")
      "第91条第2款同顺位按比例分配"])
    (externalFacts := ["先偿破产费用共益债务、严格四顺位、同顺位按比例分配及董监高工资与职工平均工资（分）"])

theorem art91_bankruptcy_distribution_full_spec (f : Art91Facts) :
    (art91BankruptcyDistributionCompliance.expected f = .established ↔
      f.expensesAndCommonDebtsPaidFirst = .established ∧
      f.strictFourTierOrderFollowed = .established ∧
      f.sameTierInsufficientPaidProRata = .established ∧
      ∃ e a, f.executiveSalaryFen = some e ∧ f.averageEmployeeSalaryFen = some a ∧ e ≤ a) ∧
    (art91BankruptcyDistributionCompliance.expected f = .negated ↔
      f.expensesAndCommonDebtsPaidFirst = .negated ∨
      f.strictFourTierOrderFollowed = .negated ∨
      f.sameTierInsufficientPaidProRata = .negated ∨
      ∃ e a, f.executiveSalaryFen = some e ∧ f.averageEmployeeSalaryFen = some a ∧ a < e) := by
  simp [art91BankruptcyDistributionCompliance, LegalModel.literal, fsAnd4_est, fsAnd4_neg,
    optNatLeStatus_est, optNatLeStatus_neg]

/-- 第92条：寿险公司撤销或宣告破产时寿险合同及责任准备金强制转让（协议或监管指定）及权益保护。 -/
@[legal_model] structure Art92Facts where
  isLifeInsurerRevokedOrBankrupt : FactStatus
  transferredByAgreementToLifeInsurer : FactStatus
  designatedByStateCouncilRegulatorToLifeInsurer : FactStatus
  protectsInsuredAndBeneficiaryRights : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art92LifePolicyMandatoryTransfer : LegalModel (Art92Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 92) "1"
      "经营有人寿保险业务的保险公司被依法撤销或者被依法宣告破产的，其持有的人寿保险合同及责任准备金，必须转让给其他经营有人寿保险业务的保险公司；不能同其他保险公司达成转让协议的，由国务院保险监督管理机构指定经营有人寿保险业务的保险公司接受转让。")
    "经营寿险业务的保险公司被撤销或宣告破产的，其寿险合同及责任准备金必须经协议或监管指定转让给其他寿险公司，并维护被保险人、受益人合法权益。"
    "接受转让公司依第100条第2款第（二）项可依法获得保险保障基金救济。"
    (fun f =>
      f.isLifeInsurerRevokedOrBankrupt.not.or
        ((f.transferredByAgreementToLifeInsurer.or
          f.designatedByStateCouncilRegulatorToLifeInsurer).and
          f.protectsInsuredAndBeneficiaryRights))
    (supporting := [.related
      (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 92) "2"
        "转让或者由国务院保险监督管理机构指定接受转让前款规定的人寿保险合同及责任准备金的，应当维护被保险人、受益人的合法权益。")
      "第92条第2款维护被保险人、受益人合法权益"])
    (externalFacts := ["是否寿险公司撤销/破产、协议或指定转让完成情况及是否维护被保险人受益人合法权益"])

theorem art92_life_policy_transfer_full_spec (f : Art92Facts) :
    (art92LifePolicyMandatoryTransfer.expected f = .established ↔
      f.isLifeInsurerRevokedOrBankrupt = .negated ∨
      ((f.transferredByAgreementToLifeInsurer = .established ∨
        f.designatedByStateCouncilRegulatorToLifeInsurer = .established) ∧
       f.protectsInsuredAndBeneficiaryRights = .established)) ∧
    (art92LifePolicyMandatoryTransfer.expected f = .negated ↔
      f.isLifeInsurerRevokedOrBankrupt = .established ∧
      ((f.transferredByAgreementToLifeInsurer = .negated ∧
        f.designatedByStateCouncilRegulatorToLifeInsurer = .negated) ∨
       f.protectsInsuredAndBeneficiaryRights = .negated)) := by
  simp [art92LifePolicyMandatoryTransfer, LegalModel.literal, fs_or_eq_established_iff,
    fs_or_eq_negated_iff, fs_and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第93条：保险公司依法终止业务活动时应当注销经营保险业务许可证。 -/
@[legal_model] structure Art93Facts where
  lawfullyTerminatedBusinessActivities : FactStatus
  cancelledInsuranceBusinessLicense : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art93LicenseCancellationOnTermination : LegalModel (Art93Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 93) "1"
      "保险公司依法终止其业务活动，应当注销其经营保险业务许可证。")
    "保险公司依法终止业务活动的，负有注销其经营保险业务许可证的法定义务。"
    "未终止业务活动时不触发本条注销义务。"
    (fun f => f.lawfullyTerminatedBusinessActivities.not.or f.cancelledInsuranceBusinessLicense)
    (externalFacts := ["是否依法终止业务活动及是否办理许可证注销"])

theorem art93_license_cancellation_full_spec (f : Art93Facts) :
    (art93LicenseCancellationOnTermination.expected f = .established ↔
      f.lawfullyTerminatedBusinessActivities = .negated ∨
      f.cancelledInsuranceBusinessLicense = .established) ∧
    (art93LicenseCancellationOnTermination.expected f = .negated ↔
      f.lawfullyTerminatedBusinessActivities = .established ∧
      f.cancelledInsuranceBusinessLicense = .negated) := by
  simp [art93LicenseCancellationOnTermination, LegalModel.literal, fs_or_eq_established_iff,
    fs_or_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第94条：保险公司除本法另有规定外适用《中华人民共和国公司法》。 -/
@[legal_model] structure Art94Facts where
  isInsuranceCompany : FactStatus
  insuranceLawProvidesSpecialRule : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art94Outcome where
  insuranceLawSpecialRuleGoverns : FactStatus
  companyLawResidualRuleApplies : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art94CompanyLawFallback : LegalModel (Art94Facts → Art94Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 94) "1"
      "保险公司，除本法另有规定外，适用《中华人民共和国公司法》的规定。")
    "保险公司治理与组织规则实行特别法优先：本法另有规定的适用本法，本法未作特别规定的补充适用《公司法》。"
    "具体公司法条文依现行有效《中华人民共和国公司法》版本核定。"
    (fun f =>
      ⟨f.isInsuranceCompany.and f.insuranceLawProvidesSpecialRule,
       f.isInsuranceCompany.and f.insuranceLawProvidesSpecialRule.not⟩)
    (externalFacts := ["主体是否保险公司及本法对争议事项是否另有特别规定"])

theorem art94_company_law_fallback_full_spec (f : Art94Facts) :
    ((art94CompanyLawFallback.expected f).insuranceLawSpecialRuleGoverns = .established ↔
      f.isInsuranceCompany = .established ∧ f.insuranceLawProvidesSpecialRule = .established) ∧
    ((art94CompanyLawFallback.expected f).insuranceLawSpecialRuleGoverns = .negated ↔
      f.isInsuranceCompany = .negated ∨ f.insuranceLawProvidesSpecialRule = .negated) ∧
    ((art94CompanyLawFallback.expected f).companyLawResidualRuleApplies = .established ↔
      f.isInsuranceCompany = .established ∧ f.insuranceLawProvidesSpecialRule = .negated) ∧
    ((art94CompanyLawFallback.expected f).companyLawResidualRuleApplies = .negated ↔
      f.isInsuranceCompany = .negated ∨ f.insuranceLawProvidesSpecialRule = .established) := by
  simp [art94CompanyLawFallback, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

end CnLaw.Semantics.CivilCommercial.InsuranceLawDisjoint.CompanyFormationAndGovernance
