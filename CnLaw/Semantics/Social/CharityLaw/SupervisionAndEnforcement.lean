import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Social.Charity.Fundraising

/-!
# 《中华人民共和国慈善法》监督管理与附则全章语义模型

法源：`cn_06_024`（2023-12-29 修正，2024-09-05 施行），复用
`CnLaw.Semantics.CharityFundraising.family`，完整覆盖第十一章监督管理（第 103–108 条）
与第十三章附则（第 122–125 条）。

核心建模与证明亮点：
1. **五项监督检查措施与金融账户查询主体范围不对称**（第 103–104 条）：
   - 精确枚举第 104 条第 1 款五项监管措施并绑定 `EnumerationMapping`，证成第（四）项
     查询金融账户须附加“经本级人民政府批准”前置门槛；
   - 依反隐藏冲突铁律显性证明：第 104 条第 1 款首句与第（一）（二）项并列覆盖“慈善组织、
     慈善信托的受托人”，但第（四）项字面仅写“查询慈善组织的金融账户”，未涵摄慈善信托
     受托人账户（同时诚实说明信托公司受金融监管总局另行监管，属待法学复核的解释空白或
     有意分工留白）；
2. **执法程序硬门槛：检查调查人员不得少于二人并双证出示**（第 105 条）：
   精确证成 `officers ≥ 2` 临界点（1 人执法违法、2 人且出示合法证件和通知书方合程序）；
3. **信用记录、第三方评估、行业自律与社会举报监督**（第 106–108 条）；
4. **群众性互助互济边界、其他组织慈善活动、个人求助网络平台与施行日沿革**（第 122–125 条）：
   - 证成第 122 条群众性互助互济严格限于本社区或本单位内部；
   - 精确建模 2023 年修正新增的第 124 条个人求助真实性义务与国务院民政部门指定网络平台
     查验公开义务，并诚实刻画其与第 114 条互联网公募平台罚则的隔离（第 124 条第 2 款明文
     授权另行制定具体管理办法，属立法有意留白而非第 114 条代位适用）；
   - 记录第 125 条保留原施行日（2016-09-01）与 2023 修正施行日（2024-09-05）的精确公历分期。
-/

namespace CnLaw.Semantics.Social.CharityLaw.SupervisionAndEnforcement

open CnLaw CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.CharityFundraising

@[legal_auxiliary "三值逻辑否定等价引理"]
private theorem factStatus_not_established_iff (s : FactStatus) :
    s.not = .established ↔ s = .negated := by
  cases s <;> decide

@[legal_auxiliary "三值逻辑析取成立等价引理"]
private theorem factStatus_or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定为否等价引理"]
private theorem factStatus_not_negated_iff (s : FactStatus) :
    s.not = .negated ↔ s = .established := by
  cases s <;> decide

@[legal_auxiliary "三值逻辑析取为否等价引理"]
private theorem factStatus_or_negated_iff (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

/-! ## 第十一章 监督管理（第 103–108 条） -/

/-- 第 103 条县级以上人民政府民政部门监督检查与行业组织指导职责。 -/
@[legal_model] def mcaSupervisionAndGuidance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 103 "1",
        "县级以上人民政府民政部门应当依法履行职责，对慈善活动进行监督检查，对慈善行业组织进行指导。"⟩
     methods := [.literal]
     conclusion := "县级以上人民政府民政部门依法对慈善活动行使监督检查职权，并对慈善行业组织履行指导职责。"
     scopeNote := "不替代其他部门依第6条在各自职责范围内的监管。"
     externalFacts := ["是否县级以上民政部门、是否依法对慈善活动监督检查、是否对慈善行业组织进行指导。"] },
   fun isCountyPlusMca inspectsActivities guidesIndustryOrg =>
     FactStatus.all [isCountyPlusMca, inspectsActivities, guidesIndustryOrg]⟩

theorem art103_supervision_iff (m i g : FactStatus) :
    (mcaSupervisionAndGuidance.expected m i g = .established ↔
      m = .established ∧ i = .established ∧ g = .established) ∧
    (mcaSupervisionAndGuidance.expected m i g = .negated ↔
      m = .negated ∨ i = .negated ∨ g = .negated) := by
  constructor <;> simp [mcaSupervisionAndGuidance, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第 104 条县级以上民政部门五项监督检查措施。 -/
@[legal_model, legal_non_action] inductive SupervisoryMeasure where
  | onsiteInspection
  | requireExplanationAndCopyRecords
  | thirdPartyInquiry
  | queryCharityFinancialAccounts
  | otherStatutoryMeasures
  deriving DecidableEq, Repr

@[legal_model] def supervisoryMeasures : LegalModel (List SupervisoryMeasure) :=
  ⟨{ source := ⟨.fromFamily family .v2023 104 "1",
        "县级以上人民政府民政部门对涉嫌违反本法规定的慈善组织、慈善信托的受托人，有权采取下列措施："⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 104 "1.1",
         "（一）对慈善组织、慈善信托的受托人的住所和慈善活动发生地进行现场检查；"⟩, .relatedProvision, "第1项现场检查。"⟩,
       ⟨⟨.fromFamily family .v2023 104 "1.2",
         "（二）要求慈善组织、慈善信托的受托人作出说明，查阅、复制有关资料；"⟩, .relatedProvision, "第2项要求说明与查阅复制。"⟩,
       ⟨⟨.fromFamily family .v2023 104 "1.3",
         "（三）向与慈善活动有关的单位和个人调查与监督管理有关的情况；"⟩, .relatedProvision, "第3项向有关单位个人调查。"⟩,
       ⟨⟨.fromFamily family .v2023 104 "1.4",
         "（四）经本级人民政府批准，可以查询慈善组织的金融账户；"⟩, .relatedProvision, "第4项经本级政府批准查询慈善组织金融账户。"⟩,
       ⟨⟨.fromFamily family .v2023 104 "1.5",
         "（五）法律、行政法规规定的其他措施。"⟩, .relatedProvision, "第5项其他法定措施兜底。"⟩]
     methods := [.literal]
     conclusion := "列举五项法定监管措施；其中第（四）项须经本级人民政府批准，且字面对象仅列慈善组织。"
     scopeNote := "采取前四项均须以“涉嫌违反本法规定”为前提。" },
   [.onsiteInspection, .requireExplanationAndCopyRecords, .thirdPartyInquiry,
    .queryCharityFinancialAccounts, .otherStatutoryMeasures]⟩

@[legal_model] def supervisoryMeasureTerms :
    LegalModel.EnumerationMapping supervisoryMeasures where
  entries := [
    ("对慈善组织、慈善信托的受托人的住所和慈善活动发生地进行现场检查", [.onsiteInspection]),
    ("要求慈善组织、慈善信托的受托人作出说明，查阅、复制有关资料", [.requireExplanationAndCopyRecords]),
    ("向与慈善活动有关的单位和个人调查与监督管理有关的情况", [.thirdPartyInquiry]),
    ("经本级人民政府批准，可以查询慈善组织的金融账户", [.queryCharityFinancialAccounts]),
    ("法律、行政法规规定的其他措施", [.otherStatutoryMeasures])]

@[legal_model] structure SupervisoryActionInput where
  isCountyPlusMca : FactStatus
  suspectedViolation : FactStatus
  targetIsCharityOrg : FactStatus
  targetIsTrustTrustee : FactStatus
  targetIsOtherParticipant : FactStatus
  sameLevelGovApproved : FactStatus
  jointWithRelevantDepts : FactStatus
  measure : SupervisoryMeasure

@[legal_model] structure SupervisoryActionOutcome where
  measureAuthorized : FactStatus
  interviewAuthorized : FactStatus
  otherParticipantJointInvestigationAuthorized : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def supervisoryActionAuthority :
    LegalModel (SupervisoryActionInput → SupervisoryActionOutcome) :=
  ⟨{ source := supervisoryMeasures.reading.source
     supporting := supervisoryMeasures.reading.supporting ++ [
       ⟨⟨.fromFamily family .v2023 104 "2",
         "慈善组织、慈善信托的受托人涉嫌违反本法规定的，县级以上人民政府民政部门可以对有关负责人进行约谈，要求其说明情况、提出改进措施。"⟩,
        .relatedProvision, "第2款约谈权。"⟩,
       ⟨⟨.fromFamily family .v2023 104 "3",
         "其他慈善活动参与者涉嫌违反本法规定的，县级以上人民政府民政部门可以会同有关部门调查和处理。"⟩,
        .relatedProvision, "第3款其他参与者会同有关部门调查处理权。"⟩]
     methods := [.literal, .systematic]
     conclusion := "前三项措施与第2款约谈适用于慈善组织及慈善信托受托人；第（四）项金融账户查询须经本级人民政府批准且条文字面仅指向慈善组织；其他慈善参与者依第3款须会同有关部门处理。"
     scopeNote := "第（四）项未列慈善信托受托人系条文字面主体范围不对称（受托人为信托公司时另受金融监管法规规制，属待法学复核的解释空白/部门分工留白）。"
     externalFacts := ["机关层级、是否涉嫌违法、对象身份、是否经本级政府批准、是否会同有关部门。"] },
   fun x =>
     let base := x.isCountyPlusMca.and x.suspectedViolation
     let orgOrTrustee := x.targetIsCharityOrg.or x.targetIsTrustTrustee
     let auth := match x.measure with
       | .onsiteInspection | .requireExplanationAndCopyRecords | .thirdPartyInquiry | .otherStatutoryMeasures =>
         base.and orgOrTrustee
       | .queryCharityFinancialAccounts =>
         FactStatus.all [x.isCountyPlusMca, x.suspectedViolation, x.targetIsCharityOrg, x.sameLevelGovApproved]
     let interview := base.and orgOrTrustee
     let otherJoint := FactStatus.all [x.isCountyPlusMca, x.suspectedViolation,
       x.targetIsOtherParticipant, x.jointWithRelevantDepts]
     ⟨auth, interview, otherJoint⟩⟩

/-- 第 104 条两项核心边界定理：
1. 查询慈善组织金融账户必须经本级人民政府批准（未经批准直接否定）；
2. 主体范围不对称见证：对仅属“慈善信托受托人（如信托公司）”而非“慈善组织”的主体，
   现场检查与约谈均有权适用，但第（四）项查询金融账户在条文字面下返回 `.negated`！ -/
theorem art104_account_query_approval_and_trustee_asymmetry (app : FactStatus) :
    (supervisoryActionAuthority.expected ⟨.established, .established, .established, .negated, .negated, app, .negated, .queryCharityFinancialAccounts⟩).measureAuthorized = app ∧
    (supervisoryActionAuthority.expected ⟨.established, .established, .negated, .established, .negated, .established, .negated, .onsiteInspection⟩).measureAuthorized = .established ∧
    (supervisoryActionAuthority.expected ⟨.established, .established, .negated, .established, .negated, .established, .negated, .queryCharityFinancialAccounts⟩).measureAuthorized = .negated := by
  cases app <;> decide

theorem art104_supervisory_action_complete_iff (x : SupervisoryActionInput) :
    ((supervisoryActionAuthority.expected x).measureAuthorized = .established ↔
      match x.measure with
      | .queryCharityFinancialAccounts =>
        x.isCountyPlusMca = .established ∧ x.suspectedViolation = .established ∧
        x.targetIsCharityOrg = .established ∧ x.sameLevelGovApproved = .established
      | _ =>
        x.isCountyPlusMca = .established ∧ x.suspectedViolation = .established ∧
        (x.targetIsCharityOrg = .established ∨ x.targetIsTrustTrustee = .established)) ∧
    ((supervisoryActionAuthority.expected x).measureAuthorized = .negated ↔
      match x.measure with
      | .queryCharityFinancialAccounts =>
        x.isCountyPlusMca = .negated ∨ x.suspectedViolation = .negated ∨
        x.targetIsCharityOrg = .negated ∨ x.sameLevelGovApproved = .negated
      | _ =>
        x.isCountyPlusMca = .negated ∨ x.suspectedViolation = .negated ∨
        (x.targetIsCharityOrg = .negated ∧ x.targetIsTrustTrustee = .negated)) ∧
    ((supervisoryActionAuthority.expected x).interviewAuthorized = .established ↔
      x.isCountyPlusMca = .established ∧ x.suspectedViolation = .established ∧
      (x.targetIsCharityOrg = .established ∨ x.targetIsTrustTrustee = .established)) ∧
    ((supervisoryActionAuthority.expected x).interviewAuthorized = .negated ↔
      x.isCountyPlusMca = .negated ∨ x.suspectedViolation = .negated ∨
      (x.targetIsCharityOrg = .negated ∧ x.targetIsTrustTrustee = .negated)) ∧
    ((supervisoryActionAuthority.expected x).otherParticipantJointInvestigationAuthorized = .established ↔
      x.isCountyPlusMca = .established ∧ x.suspectedViolation = .established ∧
      x.targetIsOtherParticipant = .established ∧ x.jointWithRelevantDepts = .established) ∧
    ((supervisoryActionAuthority.expected x).otherParticipantJointInvestigationAuthorized = .negated ↔
      x.isCountyPlusMca = .negated ∨ x.suspectedViolation = .negated ∨
      x.targetIsOtherParticipant = .negated ∨ x.jointWithRelevantDepts = .negated) := by
  rcases x with ⟨mca, susp, org, tr, oth, app, jt, m⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases m <;> simp [supervisoryActionAuthority, FactStatus.all, FactStatus.and_eq_established_iff,
      factStatus_or_established_iff, and_assoc]
  · cases m <;> simp [supervisoryActionAuthority, FactStatus.all, FactStatus.and_eq_negated_iff,
      factStatus_or_negated_iff, or_assoc]
  · simp [supervisoryActionAuthority, FactStatus.and_eq_established_iff,
      factStatus_or_established_iff, and_assoc]
  · simp [supervisoryActionAuthority, FactStatus.and_eq_negated_iff,
      factStatus_or_negated_iff, or_assoc]
  · simp [supervisoryActionAuthority, FactStatus.all, FactStatus.and_eq_established_iff]
  · simp [supervisoryActionAuthority, FactStatus.all, FactStatus.and_eq_negated_iff]

/-- 第 105 条检查调查人员不得少于二人及出示合法证件与检查调查通知书。 -/
@[legal_model] structure InspectionProcedureInput where
  officerCount : Nat
  presentedValidCredentials : FactStatus
  presentedInspectionNotice : FactStatus

@[legal_model] def inspectionProceduralSafeguard :
    LegalModel (InspectionProcedureInput → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 105 "1",
        "县级以上人民政府民政部门对慈善组织、有关单位和个人进行检查或者调查时，检查人员或者调查人员不得少于二人，并应当出示合法证件和检查、调查通知书。"⟩
     methods := [.literal]
     conclusion := "现场检查或调查须同时满足执法人员 ≥ 2 人、出示合法证件、出示检查/调查通知书三项硬性程序要件。"
     scopeNote := "仅 1 名执法人员实施检查调查即违反第105条程序底线。"
     externalFacts := ["到场执法人员人数、是否出示合法证件、是否出示检查/调查通知书。"] },
   fun x => FactStatus.all [.ofBool (decide (2 ≤ x.officerCount)),
     x.presentedValidCredentials, x.presentedInspectionNotice]⟩

theorem art105_at_least_two_officers_iff (n : Nat) (cred notice : FactStatus) :
    (inspectionProceduralSafeguard.expected ⟨n, cred, notice⟩ = .established ↔
      2 ≤ n ∧ cred = .established ∧ notice = .established) ∧
    (inspectionProceduralSafeguard.expected ⟨n, cred, notice⟩ = .negated ↔
      n < 2 ∨ cred = .negated ∨ notice = .negated) ∧
    (inspectionProceduralSafeguard.expected ⟨1, .established, .established⟩ = .negated) ∧
    (inspectionProceduralSafeguard.expected ⟨2, .established, .established⟩ = .established) := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · by_cases h : 2 ≤ n <;> simp [inspectionProceduralSafeguard, h, FactStatus.all,
      FactStatus.and_eq_established_iff, FactStatus.ofBool]
  · by_cases h : 2 ≤ n
    · have hnot : ¬ n < 2 := by omega
      simp [inspectionProceduralSafeguard, h, hnot, FactStatus.all,
        FactStatus.and_eq_negated_iff, FactStatus.ofBool]
    · have hlt : n < 2 := by omega
      simp [inspectionProceduralSafeguard, h, hlt, FactStatus.all,
        FactStatus.and_eq_negated_iff, FactStatus.ofBool]

/-- 第 106 条信用记录公布与第三方评估制度。 -/
@[legal_model] structure CreditAndEvalInput where
  creditCoversOrgOfficersAndTrustees : FactStatus
  creditPublishedToPublic : FactStatus
  evalCoversGovernanceFinanceProjectsDisclosure : FactStatus
  evalPublishedToPublic : FactStatus

@[legal_model] def creditRecordAndEvaluation :
    LegalModel (CreditAndEvalInput → FactStatus × FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 106 "1",
        "县级以上人民政府民政部门应当建立慈善组织及其负责人、慈善信托的受托人信用记录制度，并向社会公布。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 106 "2",
         "县级以上人民政府民政部门应当建立慈善组织评估制度，鼓励和支持第三方机构对慈善组织的内部治理、财务状况、项目开展情况以及信息公开等进行评估，并向社会公布评估结果。"⟩,
        .relatedProvision, "第2款第三方评估制度及四维评估指标。"⟩]
     methods := [.literal]
     conclusion := "依次核验信用记录制度（须覆盖慈善组织、其负责人及慈善信托受托人并公开）与评估制度（覆盖内部治理、财务、项目与信息公开并公开评估结果）。"
     scopeNote := "评估结果与信用记录均须向社会公布。"
     externalFacts := ["信用记录覆盖范围与公开状态、评估覆盖范围与结果公开状态。"] },
   fun x =>
     (x.creditCoversOrgOfficersAndTrustees.and x.creditPublishedToPublic,
      x.evalCoversGovernanceFinanceProjectsDisclosure.and x.evalPublishedToPublic)⟩

theorem art106_credit_and_eval_iff (x : CreditAndEvalInput) :
    ((creditRecordAndEvaluation.expected x).1 = .established ↔
      x.creditCoversOrgOfficersAndTrustees = .established ∧ x.creditPublishedToPublic = .established) ∧
    ((creditRecordAndEvaluation.expected x).1 = .negated ↔
      x.creditCoversOrgOfficersAndTrustees = .negated ∨ x.creditPublishedToPublic = .negated) ∧
    ((creditRecordAndEvaluation.expected x).2 = .established ↔
      x.evalCoversGovernanceFinanceProjectsDisclosure = .established ∧ x.evalPublishedToPublic = .established) ∧
    ((creditRecordAndEvaluation.expected x).2 = .negated ↔
      x.evalCoversGovernanceFinanceProjectsDisclosure = .negated ∨ x.evalPublishedToPublic = .negated) :=
  ⟨FactStatus.and_eq_established_iff _ _, FactStatus.and_eq_negated_iff _ _,
   FactStatus.and_eq_established_iff _ _, FactStatus.and_eq_negated_iff _ _⟩

/-- 第 107 条慈善行业组织建立行业规范与行业自律义务。 -/
@[legal_model] def industrySelfRegulation :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 107 "1",
        "慈善行业组织应当建立健全行业规范，加强行业自律。"⟩
     methods := [.literal]
     conclusion := "慈善行业组织须同时建立健全行业规范并加强行业自律。"
     scopeNote := "行业组织接到投诉举报时的处理义务另见第108条。"
     externalFacts := ["是否建立健全行业规范、是否加强行业自律。"] },
   fun hasNorms strengthensSelfReg => hasNorms.and strengthensSelfReg⟩

theorem art107_self_regulation_iff (n s : FactStatus) :
    (industrySelfRegulation.expected n s = .established ↔
      n = .established ∧ s = .established) ∧
    (industrySelfRegulation.expected n s = .negated ↔
      n = .negated ∨ s = .negated) :=
  ⟨FactStatus.and_eq_established_iff n s, FactStatus.and_eq_negated_iff n s⟩

/-- 第 108 条普遍投诉举报权、及时调查处理义务与媒体社会曝光监督。 -/
@[legal_model] structure ComplaintOversightInput where
  reportedToMca : FactStatus
  reportedToOtherDept : FactStatus
  reportedToIndustryOrg : FactStatus
  receiverInvestigatedAndHandledTimely : FactStatus
  publicOrMediaExposesViolation : FactStatus

@[legal_model] def complaintAndPublicOversight :
    LegalModel (ComplaintOversightInput → FactStatus × FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 108 "1",
        "任何单位和个人发现慈善组织、慈善信托有违法行为的，可以向县级以上人民政府民政部门、其他有关部门或者慈善行业组织投诉、举报。民政部门、其他有关部门或者慈善行业组织接到投诉、举报后，应当及时调查处理。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 108 "2",
         "国家鼓励公众、媒体对慈善活动进行监督，对假借慈善名义或者假冒慈善组织骗取财产以及慈善组织、慈善信托的违法违规行为予以曝光，发挥舆论和社会监督作用。"⟩,
        .relatedProvision, "第2款舆论与社会监督鼓励条款。"⟩]
     methods := [.literal]
     conclusion := "向县级以上民政部门、其他有关部门或慈善行业组织任一渠道投诉举报的，受理方须及时调查处理；第2款鼓励公众与媒体对违法违规行为依法曝光。"
     scopeNote := "不限制投诉举报人身份（任何单位和个人均享有举报权）。"
     externalFacts := ["举报受理渠道、受理方是否及时调查处理、舆论监督情形。"] },
   fun x =>
     let validChannel := x.reportedToMca.or (x.reportedToOtherDept.or x.reportedToIndustryOrg)
     (validChannel.and x.receiverInvestigatedAndHandledTimely, x.publicOrMediaExposesViolation)⟩

theorem art108_complaint_channel_iff (x : ComplaintOversightInput) :
    ((complaintAndPublicOversight.expected x).1 = .established ↔
      (x.reportedToMca = .established ∨ x.reportedToOtherDept = .established ∨
       x.reportedToIndustryOrg = .established) ∧
      x.receiverInvestigatedAndHandledTimely = .established) ∧
    ((complaintAndPublicOversight.expected x).1 = .negated ↔
      (x.reportedToMca = .negated ∧ x.reportedToOtherDept = .negated ∧
       x.reportedToIndustryOrg = .negated) ∨
      x.receiverInvestigatedAndHandledTimely = .negated) := by
  constructor <;> simp only [complaintAndPublicOversight,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    factStatus_or_established_iff, factStatus_or_negated_iff]

theorem art108_complaint_and_oversight_complete_iff (x : ComplaintOversightInput) :
    ((complaintAndPublicOversight.expected x).1 = .established ↔
      (x.reportedToMca = .established ∨ x.reportedToOtherDept = .established ∨
       x.reportedToIndustryOrg = .established) ∧
      x.receiverInvestigatedAndHandledTimely = .established) ∧
    ((complaintAndPublicOversight.expected x).1 = .negated ↔
      (x.reportedToMca = .negated ∧ x.reportedToOtherDept = .negated ∧
       x.reportedToIndustryOrg = .negated) ∨
      x.receiverInvestigatedAndHandledTimely = .negated) ∧
    ((complaintAndPublicOversight.expected x).2 = x.publicOrMediaExposesViolation) :=
  ⟨(art108_complaint_channel_iff x).1, (art108_complaint_channel_iff x).2, rfl⟩

/-! ## 第十三章 附则（第 122–125 条） -/

/-- 第 122 条城乡社区组织、单位内部群众性互助互济边界（严禁越出本社区、本单位内部）。 -/
@[legal_model] def internalMutualAidPermission :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 122 "1",
        "城乡社区组织、单位可以在本社区、单位内部开展群众性互助互济活动。"⟩
     methods := [.literal]
     conclusion := "城乡社区组织或单位仅限于在本社区、本单位内部开展群众性互助互济；超出内部范围面向社会公众募集的，不得援引本条豁免公募资格要求。"
     scopeNote := "内部互助互济不等同于慈善组织公开募捐。"
     externalFacts := ["主体是否为城乡社区组织或单位、活动是否严格限定在本社区/本单位内部。"] },
   fun isCommunityOrUnit strictlyInternal => isCommunityOrUnit.and strictlyInternal⟩

theorem art122_mutual_aid_strictly_internal (u i : FactStatus) :
    (internalMutualAidPermission.expected u i = .established ↔
      u = .established ∧ i = .established) ∧
    (internalMutualAidPermission.expected u i = .negated ↔
      u = .negated ∨ i = .negated) :=
  ⟨FactStatus.and_eq_established_iff u i, FactStatus.and_eq_negated_iff u i⟩

/-- 第 123 条慈善组织以外的其他组织开展力所能及慈善活动的许可。 -/
@[legal_model] def otherOrgCharityActivityPermission :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 123 "1",
        "慈善组织以外的其他组织可以开展力所能及的慈善活动。"⟩
     methods := [.literal]
     conclusion := "非慈善组织亦可依法开展力所能及的慈善活动，但不因此自动取得慈善组织特有的公开募捐资格或税收资质。"
     scopeNote := "开展活动仍须遵守第4条基本原则与第33条禁止假冒慈善组织骗财红线。"
     externalFacts := ["是否慈善组织以外的其他组织、活动是否合法且力所能及。"] },
   fun isNonCharityOrg lawfulAndWithinCapacity => isNonCharityOrg.and lawfulAndWithinCapacity⟩

theorem art123_other_org_charity_iff (o l : FactStatus) :
    (otherOrgCharityActivityPermission.expected o l = .established ↔
      o = .established ∧ l = .established) ∧
    (otherOrgCharityActivityPermission.expected o l = .negated ↔
      o = .negated ∨ l = .negated) :=
  ⟨FactStatus.and_eq_established_iff o l, FactStatus.and_eq_negated_iff o l⟩

/-- 第 124 条个人求助真实性义务、个人求助网络服务平台指定查验公开义务与第 114 条罚则隔离（2023 修正新增）。 -/
@[legal_model] structure PersonalHelpSeekingInput where
  familyEconomicHardshipFromIllnessEtc : FactStatus
  seekerAndPublisherTruthful : FactStatus
  fabricatesOrConcealsToDefraud : FactStatus
  platformDesignatedByStateCouncilMca : FactStatus
  platformVerifiesTruthfulness : FactStatus
  platformDisclosesTimelyAndComprehensively : FactStatus

@[legal_model] structure PersonalHelpSeekingOutcome where
  seekerAndPublisherCompliant : FactStatus
  platformDutiesCompliant : FactStatus
  directlyPenalizedByArt114PublicFundraisingClause : Bool
  subjectToDelegatedJointRegulation : Bool
  deriving DecidableEq, Repr

@[legal_model] def personalHelpSeekingCompliance :
    LegalModel (PersonalHelpSeekingInput → PersonalHelpSeekingOutcome) :=
  ⟨{ source := ⟨.fromFamily family .v2023 124 "2",
        "从事个人求助网络服务的平台应当经国务院民政部门指定，对通过其发布的求助信息真实性进行查验，并及时、全面向社会公开相关信息。具体管理办法由国务院民政部门会同网信、工业和信息化等部门另行制定。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 124 "1",
         "个人因疾病等原因导致家庭经济困难，向社会发布求助信息的，求助人和信息发布人应当对信息真实性负责，不得通过虚构、隐瞒事实等方式骗取救助。"⟩,
        .relatedProvision, "第1款求助人与信息发布人真实性责任与禁骗取救助。"⟩]
     methods := [.literal, .systematic]
     conclusion := "分别核验求助人/发布人真实性义务与平台指定/查验/公开三项义务；明确本条个人求助网络服务平台不直接套用第114条互联网公开募捐服务平台罚则，而由国务院民政部门会同网信、工信等部门另行制定具体管理办法（属立法有意授权留白）。"
     scopeNote := "虚构隐瞒骗取救助构成治安违法或犯罪时，另依第121条及治安管理处罚法/刑法追责。"
     externalFacts := ["求助困难事由、信息真实性与骗取情形、平台指定与查验公开履行情况。"] },
   fun x =>
     let seekerOk := FactStatus.all [x.familyEconomicHardshipFromIllnessEtc,
       x.seekerAndPublisherTruthful, x.fabricatesOrConcealsToDefraud.not]
     let platformOk := FactStatus.all [x.platformDesignatedByStateCouncilMca,
       x.platformVerifiesTruthfulness, x.platformDisclosesTimelyAndComprehensively]
     ⟨seekerOk, platformOk, false, true⟩⟩

theorem art124_platform_duties_and_art114_separation (x : PersonalHelpSeekingInput) :
    ((personalHelpSeekingCompliance.expected x).platformDutiesCompliant = .established ↔
      x.platformDesignatedByStateCouncilMca = .established ∧
      x.platformVerifiesTruthfulness = .established ∧
      x.platformDisclosesTimelyAndComprehensively = .established) ∧
    ((personalHelpSeekingCompliance.expected x).platformDutiesCompliant = .negated ↔
      x.platformDesignatedByStateCouncilMca = .negated ∨
      x.platformVerifiesTruthfulness = .negated ∨
      x.platformDisclosesTimelyAndComprehensively = .negated) ∧
    (personalHelpSeekingCompliance.expected x).directlyPenalizedByArt114PublicFundraisingClause = false ∧
    (personalHelpSeekingCompliance.expected x).subjectToDelegatedJointRegulation = true := by
  simp [personalHelpSeekingCompliance, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem art124_personal_help_seeking_complete_iff (x : PersonalHelpSeekingInput) :
    ((personalHelpSeekingCompliance.expected x).seekerAndPublisherCompliant = .established ↔
      x.familyEconomicHardshipFromIllnessEtc = .established ∧
      x.seekerAndPublisherTruthful = .established ∧
      x.fabricatesOrConcealsToDefraud = .negated) ∧
    ((personalHelpSeekingCompliance.expected x).seekerAndPublisherCompliant = .negated ↔
      x.familyEconomicHardshipFromIllnessEtc = .negated ∨
      x.seekerAndPublisherTruthful = .negated ∨
      x.fabricatesOrConcealsToDefraud = .established) ∧
    ((personalHelpSeekingCompliance.expected x).platformDutiesCompliant = .established ↔
      x.platformDesignatedByStateCouncilMca = .established ∧
      x.platformVerifiesTruthfulness = .established ∧
      x.platformDisclosesTimelyAndComprehensively = .established) ∧
    ((personalHelpSeekingCompliance.expected x).platformDutiesCompliant = .negated ↔
      x.platformDesignatedByStateCouncilMca = .negated ∨
      x.platformVerifiesTruthfulness = .negated ∨
      x.platformDisclosesTimelyAndComprehensively = .negated) ∧
    (personalHelpSeekingCompliance.expected x).directlyPenalizedByArt114PublicFundraisingClause = false ∧
    (personalHelpSeekingCompliance.expected x).subjectToDelegatedJointRegulation = true := by
  simp [personalHelpSeekingCompliance, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    factStatus_not_established_iff, factStatus_not_negated_iff]

/-- 第 125 条施行日历史条文与 2023 修正版施行边界公历对照（使用 `TimePeriod.Ymd`，不构造冲突 `Directive`）。 -/
@[legal_model] def charityLawTemporalPhase : LegalModel (Ymd → Option Nat) :=
  ⟨{ source := ⟨.fromFamily family .v2023 125 "1",
        "本法自2016年9月1日起施行。"⟩
     methods := [.literal, .historical]
     conclusion := "对有效公历日区分三个历史阶段：0 表示 2016-09-01 首次施行前；1 表示 2016 原版施行期 [2016-09-01, 2024-09-04]；2 表示 2023 修正版施行期（2024-09-05 起）。"
     scopeNote := "2023-12-29 修正决定保留了第125条原首次施行日文字，并另以修正决定确定新修改条文自2024年9月5日起施行；非法日期返回 none。"
     assumptions := ["以 TimePeriod.Ymd 比较 2016-09-01 与 2024-09-05 两个官方施行界点。"] },
   fun d =>
     if !d.valid then none
     else if d.lt ⟨2016, 9, 1⟩ then some 0
     else if d.lt ⟨2024, 9, 5⟩ then some 1
     else some 2⟩

theorem art125_temporal_phases_boundary :
    charityLawTemporalPhase.expected ⟨2016, 8, 31⟩ = some 0 ∧
    charityLawTemporalPhase.expected ⟨2016, 9, 1⟩ = some 1 ∧
    charityLawTemporalPhase.expected ⟨2024, 9, 4⟩ = some 1 ∧
    charityLawTemporalPhase.expected ⟨2024, 9, 5⟩ = some 2 ∧
    charityLawTemporalPhase.expected ⟨2024, 2, 30⟩ = none := by
  decide

theorem art125_temporal_phase_complete_iff (d : Ymd) :
    (charityLawTemporalPhase.expected d = none ↔ d.valid = false) ∧
    (charityLawTemporalPhase.expected d = some 0 ↔ d.valid = true ∧ d.lt ⟨2016, 9, 1⟩ = true) ∧
    (charityLawTemporalPhase.expected d = some 1 ↔
      d.valid = true ∧ d.lt ⟨2016, 9, 1⟩ = false ∧ d.lt ⟨2024, 9, 5⟩ = true) ∧
    (charityLawTemporalPhase.expected d = some 2 ↔
      d.valid = true ∧ d.lt ⟨2016, 9, 1⟩ = false ∧ d.lt ⟨2024, 9, 5⟩ = false) := by
  cases hv : d.valid <;> cases h1 : d.lt ⟨2016, 9, 1⟩ <;> cases h2 : d.lt ⟨2024, 9, 5⟩ <;>
    simp [charityLawTemporalPhase, hv, h1, h2]

-- 纯内核回归验证
example : inspectionProceduralSafeguard.expected ⟨2, .established, .negated⟩ = .negated ∧
    internalMutualAidPermission.expected .established .negated = .negated := by decide

end CnLaw.Semantics.Social.CharityLaw.SupervisionAndEnforcement
