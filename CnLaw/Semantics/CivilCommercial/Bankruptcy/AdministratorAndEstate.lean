import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.CivilCommercial.Bankruptcy.GeneralAndAcceptance

/-!
# 《中华人民共和国企业破产法》第三章管理人、第四章债务人财产与第五章破产费用和共益债务（未覆盖条款，19条）

- 官方法源：《中华人民共和国企业破产法》（2006年8月27日通过，2007年6月1日起施行，`cn_03_020`）。
- 覆盖范围：
  - 第三章 管理人（第22、23、24、25、26、27、28、29条，共8条）；
  - 第四章 债务人财产（第30、31、32、34、37、38、39、40条，跳过已覆盖第33、35、36条，共8条）；
  - 第五章 破产费用和共益债务（第41、42、43条，共3条）。
- 共计 19 条；第31条（受理前一年）、第32条（受理前六个月）、第40条（破产申请一年前原因例外）与第43条（十五日裁定终结）
  均委托 `CnLaw.Kernel.TimePeriod.computePeriodEnd` 精确公历运算；第37条与第43条采用精确整数分计算。
-/

namespace CnLaw.Semantics.CivilCommercial.EnterpriseBankruptcyDisjoint.AdministratorAndEstate

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.TimePeriod
open CnLaw.Semantics.CivilCommercial.EnterpriseBankruptcyDisjoint.GeneralAndAcceptance

/-! ## 第三章 管理人（第22—29条） -/

/-- 第22条管理人指定与更换申请事实输入。 -/
@[legal_model] structure Art22Facts where
  appointedByCourt : FactStatus
  meetingFindsUnlawfulOrUnfair : FactStatus
  meetingFindsIncompetent : FactStatus
  meetingAppliedForReplacement : FactStatus

/-- 第22条双轨输出：指定权归属有效、债权人会议申请更换管理人适格。 -/
@[legal_model] structure Art22Result where
  appointmentValid : FactStatus
  replacementApplicationEligible : FactStatus
  deriving DecidableEq, Repr

/-- 第22条：管理人由法院指定，债权人会议认为其不能依法公正履职或不胜任时有权申请法院更换。 -/
@[legal_model] def art22Model : LegalModel (Art22Facts → Art22Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 22, "2"⟩,
      "债权人会议认为管理人不能依法、公正执行职务或者有其他不能胜任职务情形的，可以申请人民法院予以更换。"⟩)
    "管理人由人民法院指定；债权人会议认定管理人存在不能依法公正履职或其他不能胜任情形并提出申请的，构成合法更换申请。"
    "指定管理人与确定管理人报酬办法由最高人民法院规定。"
    (fun f =>
      { appointmentValid := f.appointedByCourt
        replacementApplicationEligible :=
          (f.meetingFindsUnlawfulOrUnfair.or f.meetingFindsIncompetent).and
            f.meetingAppliedForReplacement })
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 22, "1"⟩, "管理人由人民法院指定。"⟩) "第22条第1款法院指定权",
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 22, "3"⟩, "指定管理人和确定管理人报酬的办法，由最高人民法院规定。"⟩)
        "第22条第3款最高人民法院制定办法"
    ])
    (externalFacts := ["管理人是否由法院指定、债权人会议是否认定其失职或不胜任并申请更换。"])

/-- 第22条全称双轨成立与否定充要定理。 -/
theorem art22_administrator_appointment_replacement_iff (f : Art22Facts) :
    ((art22Model.expected f).appointmentValid = .established ↔
      f.appointedByCourt = .established) ∧
    ((art22Model.expected f).appointmentValid = .negated ↔
      f.appointedByCourt = .negated) ∧
    ((art22Model.expected f).replacementApplicationEligible = .established ↔
      (f.meetingFindsUnlawfulOrUnfair = .established ∨ f.meetingFindsIncompetent = .established) ∧
      f.meetingAppliedForReplacement = .established) ∧
    ((art22Model.expected f).replacementApplicationEligible = .negated ↔
      (f.meetingFindsUnlawfulOrUnfair = .negated ∧ f.meetingFindsIncompetent = .negated) ∨
      f.meetingAppliedForReplacement = .negated) := by
  simp [art22Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff]

/-- 第23条管理人报告工作与接受监督事实输入。 -/
@[legal_model] structure Art23Facts where
  reportsWorkToCourt : FactStatus
  acceptsMeetingAndCommitteeSupervision : FactStatus
  attendsCreditorsMeeting : FactStatus
  reportsPerformanceAndAnswersInquiries : FactStatus

/-- 第23条：管理人向法院报告工作、接受债权人会议和债权人委员会监督、列席会议报告并回答询问。 -/
@[legal_model] def art23Model : LegalModel (Art23Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 23, "1"⟩, "管理人依照本法规定执行职务，向人民法院报告工作，并接受债权人会议和债权人委员会的监督。"⟩)
    "管理人执行职务须同时履行向法院报告工作、接受债权人会议及债权人委员会监督、列席债权人会议报告履职情况并回答询问四项法定义务。"
    "四项报告与受监督义务须齐备方属全面履职。"
    (fun f => FactStatus.all [
      f.reportsWorkToCourt,
      f.acceptsMeetingAndCommitteeSupervision,
      f.attendsCreditorsMeeting,
      f.reportsPerformanceAndAnswersInquiries
    ])
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 23, "2"⟩, "管理人应当列席债权人会议，向债权人会议报告职务执行情况，并回答询问。"⟩)
        "第23条第2款列席会议与报告答询义务"
    ])
    (externalFacts := ["管理人报告工作、接受监督、列席会议及报告答询情况。"])

/-- 第23条全称成立与否定充要定理。 -/
theorem art23_administrator_supervision_iff (f : Art23Facts) :
    (art23Model.expected f = .established ↔
      f.reportsWorkToCourt = .established ∧
      f.acceptsMeetingAndCommitteeSupervision = .established ∧
      f.attendsCreditorsMeeting = .established ∧
      f.reportsPerformanceAndAnswersInquiries = .established) ∧
    (art23Model.expected f = .negated ↔
      f.reportsWorkToCourt = .negated ∨
      f.acceptsMeetingAndCommitteeSupervision = .negated ∨
      f.attendsCreditorsMeeting = .negated ∨
      f.reportsPerformanceAndAnswersInquiries = .negated) := by
  simp only [art23Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factEst_eq_neg, and_true, or_false, and_self]

/-- 第24条第3款明列的不得担任管理人四类消极禁止情形。 -/
@[legal_model, legal_non_action] inductive Art24Disqualification where
  | criminalPenaltyForIntentionalCrime
  | professionalLicenseRevoked
  | conflictOfInterestWithCase
  | otherCourtDeemedUnsuitable
  deriving DecidableEq, Repr

/-- 第24条第3款不得担任管理人情形清单。 -/
@[legal_model] def art24Disqualifications : LegalModel (List Art24Disqualification) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 24, "3"⟩,
      "有下列情形之一的，不得担任管理人：\n\n（一）因故意犯罪受过刑事处罚；\n\n（二）曾被吊销相关专业执业证书；\n\n（三）与本案有利害关系；\n\n（四）人民法院认为不宜担任管理人的其他情形。"⟩)
    "存在故意犯罪刑事处罚、曾被吊销相关专业执业证书、与本案有利害关系或法院认为不宜担任四种情形之一的，绝对禁止担任管理人。"
    "四类禁止情形任一成立即否定管理人任职资格。"
    [.criminalPenaltyForIntentionalCrime, .professionalLicenseRevoked,
     .conflictOfInterestWithCase, .otherCourtDeemedUnsuitable]

/-- 第24条禁止情形原文词项映射。 -/
@[legal_model] def art24DisqualificationsMapping :
    LegalModel.EnumerationMapping art24Disqualifications :=
  art24Disqualifications.mapAtoms [
    ("因故意犯罪受过刑事处罚", .criminalPenaltyForIntentionalCrime),
    ("曾被吊销相关专业执业证书", .professionalLicenseRevoked),
    ("与本案有利害关系", .conflictOfInterestWithCase),
    ("人民法院认为不宜担任管理人的其他情形", .otherCourtDeemedUnsuitable)
  ]

/-- 第24条管理人主体类别。 -/
@[legal_model, legal_non_action] inductive Art24CandidateType where
  | liquidationGroup
  | socialIntermediaryAgency
  | qualifiedIndividual
  deriving DecidableEq, Repr

/-- 第24条第1—2款管理人三类适格主体清单。 -/
@[legal_model] def art24CandidateTypes : LegalModel (List Art24CandidateType) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 24, "1"⟩,
      "管理人可以由有关部门、机构的人员组成的清算组或者依法设立的律师事务所、会计师事务所、破产清算事务所等社会中介机构担任。"⟩)
    "管理人可由清算组、社会中介机构或经征询意见指定的具备专业执业资格的个人三类主体担任。"
    "三类主体对应不同的设立/执业资格与责任保险前置要件。"
    [.liquidationGroup, .socialIntermediaryAgency, .qualifiedIndividual]
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 24, "2"⟩,
        "人民法院根据债务人的实际情况，可以在征询有关社会中介机构的意见后，指定该机构具备相关专业知识并取得执业资格的人员担任管理人。"⟩)
        "第24条第2款个人管理人"
    ])

/-- 第24条管理人主体类别原文词项映射。 -/
@[legal_model] def art24CandidateTypesMapping :
    LegalModel.EnumerationMapping art24CandidateTypes :=
  art24CandidateTypes.mapAtoms [
    ("清算组", .liquidationGroup),
    ("社会中介机构", .socialIntermediaryAgency),
    ("具备相关专业知识并取得执业资格的人员", .qualifiedIndividual)
  ]

/-- 第24条管理人资格核验事实输入。 -/
@[legal_model] structure Art24Facts where
  candidateType : Art24CandidateType
  lawfullyEstablishedOrComposed : FactStatus
  consultedIntermediaryAndQualified : FactStatus
  hasIntentionalCrimePenalty : FactStatus
  hadLicenseRevoked : FactStatus
  hasConflictOfInterest : FactStatus
  courtDeemsUnsuitable : FactStatus
  hasProfessionalLiabilityInsurance : FactStatus

/-- 第24条双轨输出：不存在禁止情形、具备法定主体及保险要件从而适格担任管理人。 -/
@[legal_model] structure Art24Result where
  disqualified : FactStatus
  eligibleAsAdministrator : FactStatus
  deriving DecidableEq, Repr

/-- 第24条：管理人适格主体（清算组、社会中介机构、个人）、四项禁止情形及个人执业责任保险。 -/
@[legal_model] def art24Model : LegalModel (Art24Facts → Art24Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 24, "1"⟩,
      "管理人可以由有关部门、机构的人员组成的清算组或者依法设立的律师事务所、会计师事务所、破产清算事务所等社会中介机构担任。"⟩)
    "清算组与依法设立的社会中介机构满足主体要件即可担任；个人担任须征询中介机构意见、具备专业执业资格且参加执业责任保险；四类消极情形任一成立均不得担任。"
    "严格区分机构类主体与个人主体之附加保险与执业资格要件。"
    (fun f =>
      let disq := factAny [
        f.hasIntentionalCrimePenalty,
        f.hadLicenseRevoked,
        f.hasConflictOfInterest,
        f.courtDeemsUnsuitable
      ]
      let positive :=
        match f.candidateType with
        | .liquidationGroup => f.lawfullyEstablishedOrComposed
        | .socialIntermediaryAgency => f.lawfullyEstablishedOrComposed
        | .qualifiedIndividual =>
          f.consultedIntermediaryAndQualified.and f.hasProfessionalLiabilityInsurance
      { disqualified := disq
        eligibleAsAdministrator := positive.and disq.not })
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 24, "2"⟩,
        "人民法院根据债务人的实际情况，可以在征询有关社会中介机构的意见后，指定该机构具备相关专业知识并取得执业资格的人员担任管理人。"⟩)
        "第24条第2款个人管理人指定条件",
      .related art24Disqualifications.reading.source "第24条第3款四类禁止担任情形",
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 24, "4"⟩, "个人担任管理人的，应当参加执业责任保险。"⟩)
        "第24条第4款个人管理人执业责任保险"
    ])
    (externalFacts := ["候选主体类型、依法设立/专业执业资格、四项消极情形及个人执业责任保险情况。"])

/-- 第24条全称双轨成立与否定充要定理。 -/
theorem art24_administrator_qualification_iff (f : Art24Facts) :
    ((art24Model.expected f).disqualified = .established ↔
      f.hasIntentionalCrimePenalty = .established ∨
      f.hadLicenseRevoked = .established ∨
      f.hasConflictOfInterest = .established ∨
      f.courtDeemsUnsuitable = .established) ∧
    ((art24Model.expected f).disqualified = .negated ↔
      f.hasIntentionalCrimePenalty = .negated ∧
      f.hadLicenseRevoked = .negated ∧
      f.hasConflictOfInterest = .negated ∧
      f.courtDeemsUnsuitable = .negated) ∧
    ((art24Model.expected f).eligibleAsAdministrator = .established ↔
      (match f.candidateType with
       | .liquidationGroup => f.lawfullyEstablishedOrComposed = .established
       | .socialIntermediaryAgency => f.lawfullyEstablishedOrComposed = .established
       | .qualifiedIndividual =>
         f.consultedIntermediaryAndQualified = .established ∧
         f.hasProfessionalLiabilityInsurance = .established) ∧
      (art24Model.expected f).disqualified = .negated) ∧
    ((art24Model.expected f).eligibleAsAdministrator = .negated ↔
      (match f.candidateType with
       | .liquidationGroup => f.lawfullyEstablishedOrComposed = .negated
       | .socialIntermediaryAgency => f.lawfullyEstablishedOrComposed = .negated
       | .qualifiedIndividual =>
         f.consultedIntermediaryAndQualified = .negated ∨
         f.hasProfessionalLiabilityInsurance = .negated) ∨
      (art24Model.expected f).disqualified = .established) := by
  rcases f with ⟨t, l, c, h1, h2, h3, h4, ins⟩
  cases t <;>
    simp only [art24Model, LegalModel.literal, factAny, FactStatus.and_eq_established_iff,
      factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff,
      factNot_eq_established_iff, factNot_eq_negated_iff,
      factNeg_eq_est, or_false, and_true, and_self]

/-- 第25条第1款明列的管理人九项法定职责。 -/
@[legal_model, legal_non_action] inductive Art25AdminDuty where
  | takeOverAssetsSealsBooks
  | investigateAndReportPropertyStatus
  | decideInternalManagement
  | decideRoutineAndNecessaryExpenses
  | decideContinueOrStopBusinessBeforeFirstMeeting
  | manageAndDisposeDebtorProperty
  | representDebtorInLitigationArbitration
  | proposeCreditorsMeeting
  | otherCourtAssignedDuties
  deriving DecidableEq, Repr

/-- 第25条第1款管理人九项法定职责清单。 -/
@[legal_model] def art25AdminDuties : LegalModel (List Art25AdminDuty) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 25, "1"⟩,
      "管理人履行下列职责：\n\n（一）接管债务人的财产、印章和账簿、文书等资料；\n\n（二）调查债务人财产状况，制作财产状况报告；\n\n（三）决定债务人的内部管理事务；\n\n（四）决定债务人的日常开支和其他必要开支；\n\n（五）在第一次债权人会议召开之前，决定继续或者停止债务人的营业；\n\n（六）管理和处分债务人的财产；\n\n（七）代表债务人参加诉讼、仲裁或者其他法律程序；\n\n（八）提议召开债权人会议；\n\n（九）人民法院认为管理人应当履行的其他职责。"⟩)
    "管理人依法履行九项法定职责，本法另有特别规定的从其规定。"
    "第五项首次债权人会议前决定继续或停止营业须受第26条法院许可约束。"
    [.takeOverAssetsSealsBooks, .investigateAndReportPropertyStatus,
     .decideInternalManagement, .decideRoutineAndNecessaryExpenses,
     .decideContinueOrStopBusinessBeforeFirstMeeting, .manageAndDisposeDebtorProperty,
     .representDebtorInLitigationArbitration, .proposeCreditorsMeeting,
     .otherCourtAssignedDuties]

/-- 第25条九项职责原文词项映射。 -/
@[legal_model] def art25AdminDutiesMapping : LegalModel.EnumerationMapping art25AdminDuties :=
  art25AdminDuties.mapAtoms [
    ("接管债务人的财产、印章和账簿、文书等资料", .takeOverAssetsSealsBooks),
    ("调查债务人财产状况，制作财产状况报告", .investigateAndReportPropertyStatus),
    ("决定债务人的内部管理事务", .decideInternalManagement),
    ("决定债务人的日常开支和其他必要开支", .decideRoutineAndNecessaryExpenses),
    ("在第一次债权人会议召开之前，决定继续或者停止债务人的营业", .decideContinueOrStopBusinessBeforeFirstMeeting),
    ("管理和处分债务人的财产", .manageAndDisposeDebtorProperty),
    ("代表债务人参加诉讼、仲裁或者其他法律程序", .representDebtorInLitigationArbitration),
    ("提议召开债权人会议", .proposeCreditorsMeeting),
    ("人民法院认为管理人应当履行的其他职责", .otherCourtAssignedDuties)
  ]

/-- 第25条职责适用与特别规定优先事实输入。 -/
@[legal_model] structure Art25Facts where
  actionWithinNineDuties : FactStatus
  statuteProvidesSpecialRule : FactStatus

/-- 第25条双轨输出：适用第25条一般职责、适用本法特别规定。 -/
@[legal_model] structure Art25Result where
  applyGeneralDutyRule : FactStatus
  applySpecialProvision : FactStatus
  deriving DecidableEq, Repr

/-- 第25条：管理人履行九项法定职责，本法另有规定的适用其规定。 -/
@[legal_model] def art25Model : LegalModel (Art25Facts → Art25Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 25, "2"⟩, "本法对管理人的职责另有规定的，适用其规定。"⟩)
    "管理人职责事项若本法无特别规定则直接适用第25条第1款一般职责清单；本法另有规定时优先适用特别规定。"
    "特别规定存在与否未查明时两轨均保持未决。"
    (fun f =>
      { applyGeneralDutyRule := f.actionWithinNineDuties.and f.statuteProvidesSpecialRule.not
        applySpecialProvision := f.statuteProvidesSpecialRule })
    (supporting := [.related art25AdminDuties.reading.source "第25条第1款九项法定职责"])
    (externalFacts := ["行为是否属于九项职责范围、本法是否另有特别规定。"])

/-- 第25条全称双轨成立与否定充要定理。 -/
theorem art25_administrator_duties_precedence_iff (f : Art25Facts) :
    ((art25Model.expected f).applyGeneralDutyRule = .established ↔
      f.actionWithinNineDuties = .established ∧ f.statuteProvidesSpecialRule = .negated) ∧
    ((art25Model.expected f).applyGeneralDutyRule = .negated ↔
      f.actionWithinNineDuties = .negated ∨ f.statuteProvidesSpecialRule = .established) ∧
    ((art25Model.expected f).applySpecialProvision = .established ↔
      f.statuteProvidesSpecialRule = .established) ∧
    ((art25Model.expected f).applySpecialProvision = .negated ↔
      f.statuteProvidesSpecialRule = .negated) := by
  simp [art25Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factNot_eq_established_iff, factNot_eq_negated_iff]

/-- 第26条首次债权人会议前特定行为法院许可事实输入。 -/
@[legal_model] structure Art26Facts where
  beforeFirstCreditorsMeeting : FactStatus
  decidesContinueOrStopBusiness : FactStatus
  performsArt69MajorDisposition : FactStatus
  obtainedCourtPermission : FactStatus

/-- 第26条双轨输出：触发法院事前许可义务、行为是否经法院许可而合规。 -/
@[legal_model] structure Art26Result where
  courtPermissionRequired : FactStatus
  actionPermitted : FactStatus
  deriving DecidableEq, Repr

/-- 第26条：首次债权人会议召开前决定继续/停止营业或实施第69条行为，须经法院许可。 -/
@[legal_model] def art26Model : LegalModel (Art26Facts → Art26Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 26, "1"⟩,
      "在第一次债权人会议召开之前，管理人决定继续或者停止债务人的营业或者有本法第六十九条规定行为之一的，应当经人民法院许可。"⟩)
    "在第一次债权人会议召开前，管理人决定继续/停止营业或实施第69条所列重大财产处分行为任一情形，必须经人民法院许可方得合法实施。"
    "首次债权人会议召开后不再适用本条许可前置，转依第61、69条程序处理。"
    (fun f =>
      let trigger :=
        f.beforeFirstCreditorsMeeting.and
          (f.decidesContinueOrStopBusiness.or f.performsArt69MajorDisposition)
      { courtPermissionRequired := trigger
        actionPermitted := trigger.not.or f.obtainedCourtPermission })
    (externalFacts := ["是否在首次债权人会议前、是否涉及营业决定或第69条行为、是否已获法院许可。"])

/-- 第26条全称双轨成立与否定充要定理。 -/
theorem art26_pre_meeting_court_permission_iff (f : Art26Facts) :
    ((art26Model.expected f).courtPermissionRequired = .established ↔
      f.beforeFirstCreditorsMeeting = .established ∧
      (f.decidesContinueOrStopBusiness = .established ∨
        f.performsArt69MajorDisposition = .established)) ∧
    ((art26Model.expected f).courtPermissionRequired = .negated ↔
      f.beforeFirstCreditorsMeeting = .negated ∨
      (f.decidesContinueOrStopBusiness = .negated ∧
        f.performsArt69MajorDisposition = .negated)) ∧
    ((art26Model.expected f).actionPermitted = .established ↔
      (art26Model.expected f).courtPermissionRequired = .negated ∨
      f.obtainedCourtPermission = .established) ∧
    ((art26Model.expected f).actionPermitted = .negated ↔
      (art26Model.expected f).courtPermissionRequired = .established ∧
      f.obtainedCourtPermission = .negated) := by
  simp [art26Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff,
    factNot_eq_established_iff, factNot_eq_negated_iff]

/-- 第27条管理人信义义务事实输入。 -/
@[legal_model] structure Art27Facts where
  actedWithDiligence : FactStatus
  actedWithLoyalty : FactStatus

/-- 第27条：管理人应当勤勉尽责，忠实执行职务。 -/
@[legal_model] def art27Model : LegalModel (Art27Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 27, "1"⟩, "管理人应当勤勉尽责，忠实执行职务。"⟩)
    "管理人履行信义义务必须同时达到勤勉尽责与忠实执行职务两项标准，缺一即违背法定义务。"
    "违反本条义务之罚款与赔偿责任见第130条。"
    (fun f => f.actedWithDiligence.and f.actedWithLoyalty)
    (externalFacts := ["管理人是否勤勉尽责、是否忠实执行职务。"])

/-- 第27条全称成立与否定充要定理。 -/
theorem art27_fiduciary_duty_iff (f : Art27Facts) :
    (art27Model.expected f = .established ↔
      f.actedWithDiligence = .established ∧ f.actedWithLoyalty = .established) ∧
    (art27Model.expected f = .negated ↔
      f.actedWithDiligence = .negated ∨ f.actedWithLoyalty = .negated) := by
  simp [art27Model, LegalModel.literal, FactStatus.and_eq_established_iff, factAnd_eq_negated_iff]

/-- 第28条聘用工作人员与报酬异议事实输入。 -/
@[legal_model] structure Art28Facts where
  staffIsNecessary : FactStatus
  courtPermittedHiring : FactStatus
  remunerationSetByCourt : FactStatus
  meetingObjectsToRemuneration : FactStatus

/-- 第28条三轨输出：合法聘用工作人员、报酬决定有效、债权人会议有权向法院提异议。 -/
@[legal_model] structure Art28Result where
  hiringLawful : FactStatus
  remunerationAuthorityValid : FactStatus
  meetingObjectionRightTriggered : FactStatus
  deriving DecidableEq, Repr

/-- 第28条：管理人经法院许可聘用必要工作人员；报酬由法院确定，债权人会议有权提异议。 -/
@[legal_model] def art28Model : LegalModel (Art28Facts → Art28Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 28, "1"⟩, "管理人经人民法院许可，可以聘用必要的工作人员。"⟩)
    "聘用工作人员须同时满足必要性与法院许可；报酬由法院确定；债权人会议对报酬有异议的有权向法院提出。"
    "报酬具体计费标准另依最高人民法院规定。"
    (fun f =>
      { hiringLawful := f.staffIsNecessary.and f.courtPermittedHiring
        remunerationAuthorityValid := f.remunerationSetByCourt
        meetingObjectionRightTriggered :=
          f.remunerationSetByCourt.and f.meetingObjectsToRemuneration })
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 28, "2"⟩, "管理人的报酬由人民法院确定。债权人会议对管理人的报酬有异议的，有权向人民法院提出。"⟩)
        "第28条第2款报酬决定权与异议权"
    ])
    (externalFacts := ["工作人员必要性、法院许可、报酬是否由法院确定及债权人会议异议情况。"])

/-- 第28条全称三轨成立与否定充要定理。 -/
theorem art28_staff_and_remuneration_iff (f : Art28Facts) :
    ((art28Model.expected f).hiringLawful = .established ↔
      f.staffIsNecessary = .established ∧ f.courtPermittedHiring = .established) ∧
    ((art28Model.expected f).hiringLawful = .negated ↔
      f.staffIsNecessary = .negated ∨ f.courtPermittedHiring = .negated) ∧
    ((art28Model.expected f).remunerationAuthorityValid = .established ↔
      f.remunerationSetByCourt = .established) ∧
    ((art28Model.expected f).remunerationAuthorityValid = .negated ↔
      f.remunerationSetByCourt = .negated) ∧
    ((art28Model.expected f).meetingObjectionRightTriggered = .established ↔
      f.remunerationSetByCourt = .established ∧ f.meetingObjectsToRemuneration = .established) ∧
    ((art28Model.expected f).meetingObjectionRightTriggered = .negated ↔
      f.remunerationSetByCourt = .negated ∨ f.meetingObjectsToRemuneration = .negated) := by
  simp [art28Model, LegalModel.literal, FactStatus.and_eq_established_iff, factAnd_eq_negated_iff]

/-- 第29条管理人辞职限制事实输入。 -/
@[legal_model] structure Art29Facts where
  hasJustifiableReason : FactStatus
  obtainedCourtPermission : FactStatus

/-- 第29条：管理人没有正当理由不得辞去职务，且辞职应当经人民法院许可。 -/
@[legal_model] def art29Model : LegalModel (Art29Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 29, "1"⟩, "管理人没有正当理由不得辞去职务。管理人辞去职务应当经人民法院许可。"⟩)
    "管理人辞职必须同时具备正当理由与人民法院许可，缺一不可。"
    "两要件严格合取，仅具正当理由未经许可或无正当理由均不成立合法辞职。"
    (fun f => f.hasJustifiableReason.and f.obtainedCourtPermission)
    (externalFacts := ["管理人是否具有正当辞职理由、是否已获得人民法院许可。"])

/-- 第29条全称成立与否定充要定理。 -/
theorem art29_administrator_resignation_iff (f : Art29Facts) :
    (art29Model.expected f = .established ↔
      f.hasJustifiableReason = .established ∧ f.obtainedCourtPermission = .established) ∧
    (art29Model.expected f = .negated ↔
      f.hasJustifiableReason = .negated ∨ f.obtainedCourtPermission = .negated) := by
  simp [art29Model, LegalModel.literal, FactStatus.and_eq_established_iff, factAnd_eq_negated_iff]

/-! ## 第四章 债务人财产（第30—32、34、37—40条；跳过已覆盖第33、35、36条） -/

/-- 第30条债务人财产范围事实输入。 -/
@[legal_model] structure Art30Facts where
  belongedToDebtorAtAcceptance : FactStatus
  acquiredAfterAcceptanceBeforeTermination : FactStatus

/-- 第30条：受理时属于债务人的全部财产及受理后至程序终结前取得的财产，为债务人财产。 -/
@[legal_model] def art30Model : LegalModel (Art30Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 30, "1"⟩,
      "破产申请受理时属于债务人的全部财产，以及破产申请受理后至破产程序终结前债务人取得的财产，为债务人财产。"⟩)
    "凡于破产申请受理时属于债务人的财产，或于受理后至破产程序终结前债务人新取得的财产，均纳入债务人财产。"
    "采用膨张主义财产范围；不属于债务人的他人占有财产之取回见第38条。"
    (fun f => f.belongedToDebtorAtAcceptance.or f.acquiredAfterAcceptanceBeforeTermination)
    (externalFacts := ["财产是否于受理时属于债务人、是否于受理后至终结前由债务人取得。"])

/-- 第30条全称成立与否定充要定理。 -/
theorem art30_debtor_estate_scope_iff (f : Art30Facts) :
    (art30Model.expected f = .established ↔
      f.belongedToDebtorAtAcceptance = .established ∨
      f.acquiredAfterAcceptanceBeforeTermination = .established) ∧
    (art30Model.expected f = .negated ↔
      f.belongedToDebtorAtAcceptance = .negated ∧
      f.acquiredAfterAcceptanceBeforeTermination = .negated) := by
  simp [art30Model, LegalModel.literal, factOr_eq_established_iff, factOr_eq_negated_iff]

/-- 第31条明列的受理前一年内五类可撤销涉债务人财产行为。 -/
@[legal_model, legal_non_action] inductive Art31VoidableAct where
  | gratuitousTransfer
  | manifestlyUnreasonablePriceTrade
  | securityForUnsecuredDebt
  | earlyRepaymentOfUndueDebt
  | waiverOfClaim
  deriving DecidableEq, Repr

/-- 第31条五类可撤销行为清单。 -/
@[legal_model] def art31VoidableActs : LegalModel (List Art31VoidableAct) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 31, "1"⟩,
      "人民法院受理破产申请前一年内，涉及债务人财产的下列行为，管理人有权请求人民法院予以撤销：\n\n（一）无偿转让财产的；\n\n（二）以明显不合理的价格进行交易的；\n\n（三）对没有财产担保的债务提供财产担保的；\n\n（四）对未到期的债务提前清偿的；\n\n（五）放弃债权的。"⟩)
    "受理破产申请前精确一年内，涉及债务人财产的五类诈害或偏颇行为，管理人有权请求人民法院予以撤销。"
    "五类行为任一成立且落入受理前一年临界期即触发撤销请求权。"
    [.gratuitousTransfer, .manifestlyUnreasonablePriceTrade, .securityForUnsecuredDebt,
     .earlyRepaymentOfUndueDebt, .waiverOfClaim]

/-- 第31条五类可撤销行为原文词项映射。 -/
@[legal_model] def art31VoidableActsMapping : LegalModel.EnumerationMapping art31VoidableActs :=
  art31VoidableActs.mapAtoms [
    ("无偿转让财产的", .gratuitousTransfer),
    ("以明显不合理的价格进行交易的", .manifestlyUnreasonablePriceTrade),
    ("对没有财产担保的债务提供财产担保的", .securityForUnsecuredDebt),
    ("对未到期的债务提前清偿的", .earlyRepaymentOfUndueDebt),
    ("放弃债权的", .waiverOfClaim)
  ]

/-- 第31、32条撤销权回溯基准日来源（连读最高人民法院《企业破产法规定（二）》（2020年修正）第10条）：
- `directBankruptcyAcceptance d`：普通直接受理破产申请案件，以人民法院受理破产申请之日 `d` 为回溯基准日；
- `convertedFromCompulsoryLiquidation compulsoryDate bankruptcyDate`：由强制清算程序转入破产清算的，
  不得直接套用破产受理日，依法以人民法院受理强制清算申请之日 `compulsoryDate` 为回溯基准日；
- `convertedFromAdminLiquidation revocationDate bankruptcyDate`：由行政清理程序转入破产清算的，
  不得直接套用破产受理日，依法以行政监管机关作出撤销决定之日 `revocationDate` 为回溯基准日。 -/
@[legal_auxiliary "第31、32条撤销权回溯基准日来源选择器（连读《企业破产法规定（二）》第10条区分普通直接受理与强制清算/行政清理转入）"] inductive AvoidanceLookbackAnchor where
  | directBankruptcyAcceptance (bankruptcyAcceptanceDate : Ymd)
  | convertedFromCompulsoryLiquidation (compulsoryLiquidationAcceptanceDate bankruptcyAcceptanceDate : Ymd)
  | convertedFromAdminLiquidation (regulatorRevocationDecisionDate bankruptcyAcceptanceDate : Ymd)
  deriving DecidableEq, Repr

/-- 依法选定的第31、32条撤销权回溯基准日（转入破产案件禁止以破产受理日替代法定前置基准日）。 -/
@[legal_auxiliary "提取依法选定的撤销权回溯基准日（不替代实体撤销要件判断）"] def AvoidanceLookbackAnchor.statutoryAnchorDate : AvoidanceLookbackAnchor → Ymd
  | .directBankruptcyAcceptance d => d
  | .convertedFromCompulsoryLiquidation compulsoryDate _ => compulsoryDate
  | .convertedFromAdminLiquidation revocationDate _ => revocationDate

/-- 第31条可撤销行为事实输入（精确公历一年回溯窗，支持直接受理与强制清算/行政清理转入基准日分流）。 -/
@[legal_model] structure Art31Facts where
  actDate : Ymd
  lookbackAnchor : AvoidanceLookbackAnchor
  schedule : DaySchedule
  involvesDebtorProperty : FactStatus
  isGratuitousTransfer : FactStatus
  isUnreasonablePriceTrade : FactStatus
  isSecurityForUnsecuredDebt : FactStatus
  isEarlyRepaymentOfUndueDebt : FactStatus
  isWaiverOfClaim : FactStatus

/-- 第31条双轨输出：是否落入法定回溯基准日前一年窗口、管理人是否享有撤销请求权。 -/
@[legal_model] structure Art31Result where
  withinOneYearBeforeAnchor : FactStatus
  adminHasAvoidanceRight : FactStatus
  deriving DecidableEq, Repr

/-- 第31条：法定回溯基准日前一年内五类涉债务人财产行为之管理人撤销权。 -/
@[legal_model] def art31Model : LegalModel (Art31Facts → Art31Result) :=
  LegalModel.literal
    art31VoidableActs.reading.source
    "行为日早于或等于依法选定的回溯基准日且基准日不超过自行为日起算精确一年（含闰年月末截断），并涉及债务人财产且属五类法定行为之一的，管理人有权请求法院撤销。"
    "一年回溯窗口委托 `TimePeriod.computePeriodEnd actDate (.years 1)` 精确公历计算，杜绝365日近似；回溯基准日按 `AvoidanceLookbackAnchor.statutoryAnchorDate` 区分普通直接受理（破产受理日）、强制清算转入（受理强制清算申请日）与行政清理转入（监管机关撤销决定日），对应最高人民法院《企业破产法规定（二）》（2020年修正）第10条，防止转入案件误用破产受理日。"
    (fun f =>
      let inYear :=
        withinPeriodExcludeStart f.actDate f.lookbackAnchor.statutoryAnchorDate (.years 1) f.schedule
      let hasAct := factAny [
        f.isGratuitousTransfer,
        f.isUnreasonablePriceTrade,
        f.isSecurityForUnsecuredDebt,
        f.isEarlyRepaymentOfUndueDebt,
        f.isWaiverOfClaim
      ]
      { withinOneYearBeforeAnchor := inYear
        adminHasAvoidanceRight := FactStatus.all [inYear, f.involvesDebtorProperty, hasAct] })
    (externalFacts := ["行为实施日、依法选定的回溯基准日来源（普通受理日/强制清算受理日/行政清理撤销决定日）、日历基线、是否涉及债务人财产及五类行为认定。"])

/-- 第31条全称双轨成立与否定充要定理。 -/
theorem art31_one_year_avoidance_iff (f : Art31Facts) :
    (art31Model.expected f).withinOneYearBeforeAnchor =
      withinPeriodExcludeStart f.actDate f.lookbackAnchor.statutoryAnchorDate (.years 1) f.schedule ∧
    ((art31Model.expected f).adminHasAvoidanceRight = .established ↔
      (art31Model.expected f).withinOneYearBeforeAnchor = .established ∧
      f.involvesDebtorProperty = .established ∧
      (f.isGratuitousTransfer = .established ∨
       f.isUnreasonablePriceTrade = .established ∨
       f.isSecurityForUnsecuredDebt = .established ∨
       f.isEarlyRepaymentOfUndueDebt = .established ∨
       f.isWaiverOfClaim = .established)) ∧
    ((art31Model.expected f).adminHasAvoidanceRight = .negated ↔
      (art31Model.expected f).withinOneYearBeforeAnchor = .negated ∨
      f.involvesDebtorProperty = .negated ∨
      (f.isGratuitousTransfer = .negated ∧
       f.isUnreasonablePriceTrade = .negated ∧
       f.isSecurityForUnsecuredDebt = .negated ∧
       f.isEarlyRepaymentOfUndueDebt = .negated ∧
       f.isWaiverOfClaim = .negated)) := by
  simp only [art31Model, LegalModel.literal, FactStatus.all, factAny,
    FactStatus.and_eq_established_iff, factAnd_eq_negated_iff,
    factOr_eq_established_iff, factOr_eq_negated_iff,
    factEst_eq_neg, factNeg_eq_est,
    and_true, or_false, and_self]

/-- 第31条闰年一年边界及转入破产法定基准日见证：
1. 普通直接受理：2023-03-01 无偿转让，2024-03-01（满366天闰年整年）仍在一年内，2024-03-02 超出一年；
2. 破产规定（二）第10条转入对照：2024-06-01 无偿转让、2025-10-10 受理破产，直接受理已超一年（`.negated`），
   但由 2025-03-10 受理强制清算转入或由 2025-04-15 监管撤销决定行政清理转入时均落入一年回溯期内（`.established`）。 -/
theorem art31_leap_year_one_year_boundaries :
    let mk := fun act anchor => art31Model.expected
      { actDate := act
        lookbackAnchor := anchor
        schedule := calendarOnlySchedule
        involvesDebtorProperty := .established
        isGratuitousTransfer := .established
        isUnreasonablePriceTrade := .negated
        isSecurityForUnsecuredDebt := .negated
        isEarlyRepaymentOfUndueDebt := .negated
        isWaiverOfClaim := .negated }
    (mk ⟨2023, 3, 1⟩ (.directBankruptcyAcceptance ⟨2024, 3, 1⟩)).adminHasAvoidanceRight = .established ∧
    (mk ⟨2023, 3, 1⟩ (.directBankruptcyAcceptance ⟨2024, 3, 2⟩)).adminHasAvoidanceRight = .negated ∧
    (mk ⟨2024, 6, 1⟩ (.directBankruptcyAcceptance ⟨2025, 10, 10⟩)).adminHasAvoidanceRight = .negated ∧
    (mk ⟨2024, 6, 1⟩ (.convertedFromCompulsoryLiquidation ⟨2025, 3, 10⟩ ⟨2025, 10, 10⟩)).adminHasAvoidanceRight = .established ∧
    (mk ⟨2024, 6, 1⟩ (.convertedFromAdminLiquidation ⟨2025, 4, 15⟩ ⟨2025, 10, 10⟩)).adminHasAvoidanceRight = .established := by
  decide

/-- 第32条法定回溯基准日前六个月内个别清偿撤销权与受益但书事实输入（支持直接受理与转入破产基准日分流）。 -/
@[legal_model] structure Art32Facts where
  repaymentDate : Ymd
  lookbackAnchor : AvoidanceLookbackAnchor
  schedule : DaySchedule
  hadArt2Para1Insolvency : FactStatus
  paidIndividualCreditor : FactStatus
  repaymentBenefitedDebtorEstate : FactStatus

/-- 第32条双轨输出：落入法定回溯基准日前六个月窗口、管理人享有撤销请求权。 -/
@[legal_model] structure Art32Result where
  withinSixMonthsBeforeAnchor : FactStatus
  adminHasAvoidanceRight : FactStatus
  deriving DecidableEq, Repr

/-- 第32条：法定回溯基准日前六个月内存在破产原因仍个别清偿的可撤销，但使债务人财产受益的除外。 -/
@[legal_model] def art32Model : LegalModel (Art32Facts → Art32Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 32, "1"⟩,
      "人民法院受理破产申请前六个月内，债务人有本法第二条第一款规定的情形，仍对个别债权人进行清偿的，管理人有权请求人民法院予以撤销。但是，个别清偿使债务人财产受益的除外。"⟩)
    "法定回溯基准日前精确六个月内，债务人已具备第2条第1款破产原因仍个别清偿且未使债务人财产受益的，管理人有权请求法院撤销；使债务人财产受益的排除撤销权。"
    "六个月回溯期委托 `TimePeriod.computePeriodEnd repaymentDate (.months 6)` 精确公历计算（含月末截断）；回溯基准日按 `AvoidanceLookbackAnchor.statutoryAnchorDate` 区分普通直接受理（破产受理日）、强制清算转入（受理强制清算申请日）与行政清理转入（监管机关撤销决定日），对应最高人民法院《企业破产法规定（二）》（2020年修正）第10条，防止转入案件直接套用破产受理日。"
    (fun f =>
      let inSixMonths :=
        withinPeriodExcludeStart f.repaymentDate f.lookbackAnchor.statutoryAnchorDate (.months 6) f.schedule
      { withinSixMonthsBeforeAnchor := inSixMonths
        adminHasAvoidanceRight := FactStatus.all [
          inSixMonths,
          f.hadArt2Para1Insolvency,
          f.paidIndividualCreditor,
          f.repaymentBenefitedDebtorEstate.not
        ] })
    (externalFacts := ["清偿日、依法选定的回溯基准日来源（普通受理日/强制清算受理日/行政清理撤销决定日）、清偿时是否具备第2条第1款破产原因、是否个别清偿及是否使债务人财产受益。"])

/-- 第32条全称双轨成立与否定充要定理。 -/
theorem art32_preferential_repayment_avoidance_iff (f : Art32Facts) :
    (art32Model.expected f).withinSixMonthsBeforeAnchor =
      withinPeriodExcludeStart f.repaymentDate f.lookbackAnchor.statutoryAnchorDate (.months 6) f.schedule ∧
    ((art32Model.expected f).adminHasAvoidanceRight = .established ↔
      (art32Model.expected f).withinSixMonthsBeforeAnchor = .established ∧
      f.hadArt2Para1Insolvency = .established ∧
      f.paidIndividualCreditor = .established ∧
      f.repaymentBenefitedDebtorEstate = .negated) ∧
    ((art32Model.expected f).adminHasAvoidanceRight = .negated ↔
      (art32Model.expected f).withinSixMonthsBeforeAnchor = .negated ∨
      f.hadArt2Para1Insolvency = .negated ∨
      f.paidIndividualCreditor = .negated ∨
      f.repaymentBenefitedDebtorEstate = .established) := by
  simp only [art32Model, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, factAnd_eq_negated_iff,
    factNot_eq_established_iff, factNot_eq_negated_iff,
    factEst_eq_neg, and_true, or_false, and_self]

/-- 第32条六个月月末截断、受益但书与规定（二）第10条转入基准日边界见证：
1. 2023-08-31 清偿满六个月为 2024-02-29，次日 2024-03-01 超期，受益则排除撤销；
2. 2025-01-10 个别清偿、破产受理日均为 2025-10-10：
   - 普通直接受理（基准日 2025-10-10）已超六个月，撤销请求权为 `.negated`；
   - 2025-03-10 受理强制清算转入破产（基准日 2025-03-10）落入六个月内，撤销请求权为 `.established`；
   - 2025-04-15 监管机关作出撤销决定由行政清理转入破产（基准日 2025-04-15）落入六个月内，撤销请求权为 `.established`，
     而若监管撤销决定日为 2025-07-11（超过 2025-07-10 六个月界点）则仍为 `.negated`。 -/
theorem art32_six_month_and_benefit_proviso_boundaries :
    let mk := fun rep anchor benefited => art32Model.expected
      { repaymentDate := rep
        lookbackAnchor := anchor
        schedule := calendarOnlySchedule
        hadArt2Para1Insolvency := .established
        paidIndividualCreditor := .established
        repaymentBenefitedDebtorEstate := benefited }
    (mk ⟨2023, 8, 31⟩ (.directBankruptcyAcceptance ⟨2024, 2, 29⟩) .negated).adminHasAvoidanceRight = .established ∧
    (mk ⟨2023, 8, 31⟩ (.directBankruptcyAcceptance ⟨2024, 3, 1⟩) .negated).adminHasAvoidanceRight = .negated ∧
    (mk ⟨2023, 8, 31⟩ (.directBankruptcyAcceptance ⟨2024, 2, 29⟩) .established).adminHasAvoidanceRight = .negated ∧
    (mk ⟨2025, 1, 10⟩ (.directBankruptcyAcceptance ⟨2025, 10, 10⟩) .negated).adminHasAvoidanceRight = .negated ∧
    (mk ⟨2025, 1, 10⟩ (.convertedFromCompulsoryLiquidation ⟨2025, 3, 10⟩ ⟨2025, 10, 10⟩) .negated).adminHasAvoidanceRight = .established ∧
    (mk ⟨2025, 1, 10⟩ (.convertedFromAdminLiquidation ⟨2025, 4, 15⟩ ⟨2025, 10, 10⟩) .negated).adminHasAvoidanceRight = .established ∧
    (mk ⟨2025, 1, 10⟩ (.convertedFromAdminLiquidation ⟨2025, 7, 11⟩ ⟨2025, 10, 10⟩) .negated).adminHasAvoidanceRight = .negated := by
  decide

/-- 第34条追回权事实输入（源自第31、32或33条行为取得之债务人财产）。 -/
@[legal_model] structure Art34Facts where
  obtainedViaArt31Act : FactStatus
  obtainedViaArt32Act : FactStatus
  obtainedViaArt33Act : FactStatus
  isDebtorProperty : FactStatus

/-- 第34条：因第31、32、33条行为而取得的债务人财产，管理人有权追回。 -/
@[legal_model] def art34Model : LegalModel (Art34Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 34, "1"⟩, "因本法第三十一条、第三十二条或者第三十三条规定的行为而取得的债务人的财产，管理人有权追回。"⟩)
    "凡因第31条可撤销行为、第32条偏颇清偿或第33条无效行为而取得的债务人财产，管理人均享有法定追回权。"
    "三类原因行为择一成立并具备债务人财产属性即成立追回权。"
    (fun f =>
      (factAny [f.obtainedViaArt31Act, f.obtainedViaArt32Act, f.obtainedViaArt33Act]).and
        f.isDebtorProperty)
    (externalFacts := ["财产是否系因第31、32或33条行为取得、是否属于债务人财产。"])

/-- 第34条全称成立与否定充要定理。 -/
theorem art34_recovery_of_avoided_or_void_property_iff (f : Art34Facts) :
    (art34Model.expected f = .established ↔
      (f.obtainedViaArt31Act = .established ∨
       f.obtainedViaArt32Act = .established ∨
       f.obtainedViaArt33Act = .established) ∧
      f.isDebtorProperty = .established) ∧
    (art34Model.expected f = .negated ↔
      (f.obtainedViaArt31Act = .negated ∧
       f.obtainedViaArt32Act = .negated ∧
       f.obtainedViaArt33Act = .negated) ∨
      f.isDebtorProperty = .negated) := by
  simp only [art34Model, LegalModel.literal, factAny, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff,
    factNeg_eq_est, or_false, and_true, and_self]

/-- 第37条质物/留置物取回及市场价值封顶事实输入（精确整数分）。 -/
@[legal_model] structure Art37Facts where
  afterBankruptcyAcceptance : FactStatus
  isPledgeOrLienCollateral : FactStatus
  securedClaimFen : Nat
  collateralMarketValueFen : Nat
  offeredPaymentOrAcceptedSecurityFen : Nat
  paidOrCreditorAcceptedSecurity : FactStatus

/-- 第37条双轨输出：法定取回最高清偿/担保上限（分）、管理人是否满足取回条件。 -/
@[legal_model] structure Art37Result where
  requiredRedemptionCapFen : Nat
  redemptionEligible : FactStatus
  deriving DecidableEq, Repr

/-- 第37条：受理后管理人清偿债务或提供债权人接受的担保可取回质物留置物，担保物市价低于债权额时以市价为限。 -/
@[legal_model] def art37Model : LegalModel (Art37Facts → Art37Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 37, "2"⟩,
      "前款规定的债务清偿或者替代担保，在质物或者留置物的价值低于被担保的债权额时，以该质物或者留置物当时的市场价值为限。"⟩)
    "受理破产申请后，管理人取回质物或留置物所需的清偿额或替代担保额上限为被担保债权额与担保物当时市场价值之较小值（精确整数分）；达到该上限且已完成清偿或担保获债权人接受的，即满足取回条件。"
    "精确整数分计算 `min securedClaimFen collateralMarketValueFen`，杜绝浮点舍入误差。"
    (fun f =>
      let cap := min f.securedClaimFen f.collateralMarketValueFen
      let amountSufficient :=
        FactStatus.ofBool (decide (cap ≤ f.offeredPaymentOrAcceptedSecurityFen))
      { requiredRedemptionCapFen := cap
        redemptionEligible := FactStatus.all [
          f.afterBankruptcyAcceptance,
          f.isPledgeOrLienCollateral,
          f.paidOrCreditorAcceptedSecurity,
          amountSufficient
        ] })
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 37, "1"⟩,
        "人民法院受理破产申请后，管理人可以通过清偿债务或者提供为债权人接受的担保，取回质物、留置物。"⟩)
        "第37条第1款质物留置物取回方式"
    ])
    (externalFacts := ["受理状态、质物/留置物属性、被担保债权额（分）、担保物市价（分）及实际清偿或债权人接受的担保额（分）。"])

/-- 第37条全称双轨及整数分封顶充要定理。 -/
theorem art37_collateral_redemption_cap_iff (f : Art37Facts) :
    (art37Model.expected f).requiredRedemptionCapFen =
      min f.securedClaimFen f.collateralMarketValueFen ∧
    ((art37Model.expected f).redemptionEligible = .established ↔
      f.afterBankruptcyAcceptance = .established ∧
      f.isPledgeOrLienCollateral = .established ∧
      f.paidOrCreditorAcceptedSecurity = .established ∧
      min f.securedClaimFen f.collateralMarketValueFen ≤ f.offeredPaymentOrAcceptedSecurityFen) ∧
    ((art37Model.expected f).redemptionEligible = .negated ↔
      f.afterBankruptcyAcceptance = .negated ∨
      f.isPledgeOrLienCollateral = .negated ∨
      f.paidOrCreditorAcceptedSecurity = .negated ∨
      f.offeredPaymentOrAcceptedSecurityFen < min f.securedClaimFen f.collateralMarketValueFen) := by
  have h1 :
      FactStatus.ofBool (decide (min f.securedClaimFen f.collateralMarketValueFen ≤
          f.offeredPaymentOrAcceptedSecurityFen)) = .established ↔
        min f.securedClaimFen f.collateralMarketValueFen ≤ f.offeredPaymentOrAcceptedSecurityFen := by
    by_cases h : min f.securedClaimFen f.collateralMarketValueFen ≤ f.offeredPaymentOrAcceptedSecurityFen <;>
      simp [FactStatus.ofBool, h]
  have h2 :
      FactStatus.ofBool (decide (min f.securedClaimFen f.collateralMarketValueFen ≤
          f.offeredPaymentOrAcceptedSecurityFen)) = .negated ↔
        f.offeredPaymentOrAcceptedSecurityFen < min f.securedClaimFen f.collateralMarketValueFen := by
    by_cases h : min f.securedClaimFen f.collateralMarketValueFen ≤ f.offeredPaymentOrAcceptedSecurityFen <;>
      simp [FactStatus.ofBool, h] <;> omega
  simp only [art37Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factEst_eq_neg, and_true, or_false, h1, h2, and_self]

/-- 第37条一分钱市场价值封顶见证：债权100万元、质物市价60万元，给付60000000分可取回，少1分即不可。 -/
theorem art37_market_value_cap_one_fen_witness :
    let mk := fun offer => art37Model.expected
      { afterBankruptcyAcceptance := .established
        isPledgeOrLienCollateral := .established
        securedClaimFen := 100000000
        collateralMarketValueFen := 60000000
        offeredPaymentOrAcceptedSecurityFen := offer
        paidOrCreditorAcceptedSecurity := .established }
    (mk 60000000).requiredRedemptionCapFen = 60000000 ∧
    (mk 60000000).redemptionEligible = .established ∧
    (mk 59999999).redemptionEligible = .negated := by
  decide

/-- 第38条一般取回权事实输入。 -/
@[legal_model] structure Art38Facts where
  afterBankruptcyAcceptance : FactStatus
  possessedByDebtor : FactStatus
  belongsToDebtor : FactStatus
  claimantIsOwner : FactStatus
  statuteProvidesException : FactStatus

/-- 第38条：受理后债务人占有的不属于债务人的财产，权利人可通过管理人取回，本法另有规定除外。 -/
@[legal_model] def art38Model : LegalModel (Art38Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 38, "1"⟩,
      "人民法院受理破产申请后，债务人占有的不属于债务人的财产，该财产的权利人可以通过管理人取回。但是，本法另有规定的除外。"⟩)
    "受理破产申请后，债务人占有但不属于债务人的财产，在无本法特别限制（如第76条重整期间约定条件）时，权利人有权通过管理人取回。"
    "特别例外成立即阻断无条件一般取回权。"
    (fun f => FactStatus.all [
      f.afterBankruptcyAcceptance,
      f.possessedByDebtor,
      f.belongsToDebtor.not,
      f.claimantIsOwner,
      f.statuteProvidesException.not
    ])
    (externalFacts := ["是否受理后、是否由债务人占有、权属是否不属于债务人、主张人是否为权利人及是否存在法定例外。"])

/-- 第38条全称成立与否定充要定理。 -/
theorem art38_general_retrieval_right_iff (f : Art38Facts) :
    (art38Model.expected f = .established ↔
      f.afterBankruptcyAcceptance = .established ∧
      f.possessedByDebtor = .established ∧
      f.belongsToDebtor = .negated ∧
      f.claimantIsOwner = .established ∧
      f.statuteProvidesException = .negated) ∧
    (art38Model.expected f = .negated ↔
      f.afterBankruptcyAcceptance = .negated ∨
      f.possessedByDebtor = .negated ∨
      f.belongsToDebtor = .established ∨
      f.claimantIsOwner = .negated ∨
      f.statuteProvidesException = .established) := by
  simp only [art38Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factNot_eq_established_iff, factNot_eq_negated_iff,
    factEst_eq_neg, and_true, or_false, and_self]

/-- 第39条出卖人在途标的物取回权事实输入。 -/
@[legal_model] structure Art39Facts where
  dispatchedBeforeAcceptance : FactStatus
  debtorAlreadyReceivedGoods : FactStatus
  fullPricePaid : FactStatus
  adminPaysFullPriceAndRequestsDelivery : FactStatus

/-- 第39条双轨输出：出卖人享有在途取回权、管理人付清全款请求交付从而阻断取回。 -/
@[legal_model] structure Art39Result where
  sellerCanStopInTransit : FactStatus
  adminCanRequireDelivery : FactStatus
  deriving DecidableEq, Repr

/-- 第39条：受理时出卖人已发运、债务人未收到且未付清全款的在途标的物，出卖人可取回，但管理人可付清全款请求交付。 -/
@[legal_model] def art39Model : LegalModel (Art39Facts → Art39Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 39, "1"⟩,
      "人民法院受理破产申请时，出卖人已将买卖标的物向作为买受人的债务人发运，债务人尚未收到且未付清全部价款的，出卖人可以取回在运途中的标的物。但是，管理人可以支付全部价款，请求出卖人交付标的物。"⟩)
    "受理时已发运、未收到且未付清全部价款的买卖标的物，出卖人享有在途取回权；但若管理人支付全部价款并请求交付，则管理人取得请求交付权并阻断出卖人取回。"
    "管理人是否付款请求交付未查明时，双方结果均保留未决。"
    (fun f =>
      let inTransitBase := FactStatus.all [
        f.dispatchedBeforeAcceptance,
        f.debtorAlreadyReceivedGoods.not,
        f.fullPricePaid.not
      ]
      { sellerCanStopInTransit :=
          inTransitBase.and f.adminPaysFullPriceAndRequestsDelivery.not
        adminCanRequireDelivery :=
          inTransitBase.and f.adminPaysFullPriceAndRequestsDelivery })
    (externalFacts := ["是否受理时已发运、债务人是否已收到、是否已付清全部价款及管理人是否支付全款请求交付。"])

/-- 第39条全称双轨成立与否定充要定理。 -/
theorem art39_stoppage_in_transit_iff (f : Art39Facts) :
    ((art39Model.expected f).sellerCanStopInTransit = .established ↔
      f.dispatchedBeforeAcceptance = .established ∧
      f.debtorAlreadyReceivedGoods = .negated ∧
      f.fullPricePaid = .negated ∧
      f.adminPaysFullPriceAndRequestsDelivery = .negated) ∧
    ((art39Model.expected f).sellerCanStopInTransit = .negated ↔
      f.dispatchedBeforeAcceptance = .negated ∨
      f.debtorAlreadyReceivedGoods = .established ∨
      f.fullPricePaid = .established ∨
      f.adminPaysFullPriceAndRequestsDelivery = .established) ∧
    ((art39Model.expected f).adminCanRequireDelivery = .established ↔
      f.dispatchedBeforeAcceptance = .established ∧
      f.debtorAlreadyReceivedGoods = .negated ∧
      f.fullPricePaid = .negated ∧
      f.adminPaysFullPriceAndRequestsDelivery = .established) ∧
    ((art39Model.expected f).adminCanRequireDelivery = .negated ↔
      f.dispatchedBeforeAcceptance = .negated ∨
      f.debtorAlreadyReceivedGoods = .established ∨
      f.fullPricePaid = .established ∨
      f.adminPaysFullPriceAndRequestsDelivery = .negated) := by
  simp only [art39Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factNot_eq_established_iff, factNot_eq_negated_iff,
    factEst_eq_neg, and_true, or_false, and_assoc, or_assoc, and_self]

/-- 第40条破产抵销权及三项禁止与一年前原因例外事实输入。 -/
@[legal_model] structure Art40Facts where
  creditorOwedDebtBeforeAcceptance : FactStatus
  debtorObligorAcquiredClaimAfterAcceptance : FactStatus
  creditorKnewInsolvencyOrPetitionAndIncurredDebt : FactStatus
  item2ByLawOrCauseOverOneYearBeforePetition : FactStatus
  obligorKnewInsolvencyOrPetitionAndAcquiredClaim : FactStatus
  item3ByLawOrCauseOverOneYearBeforePetition : FactStatus
  causeDate : Option Ymd
  petitionDate : Ymd
  schedule : DaySchedule

/-- 第40条双轨输出：落入三项禁止抵销情形、债权人享有破产抵销权。 -/
@[legal_model] structure Art40Result where
  setoffProhibited : FactStatus
  setoffAllowed : FactStatus
  deriving DecidableEq, Repr

/-- 第40条：受理前互负债务可向管理人主张抵销，但三类恶意或事后制造抵销情形禁止（第2、3项附法律规定或破产申请一年前原因但书）。 -/
@[legal_model] def art40Model : LegalModel (Art40Facts → Art40Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 40, "1"⟩,
      "债权人在破产申请受理前对债务人负有债务的，可以向管理人主张抵销。但是，有下列情形之一的，不得抵销：\n\n（一）债务人的债务人在破产申请受理后取得他人对债务人的债权的；\n\n（二）债权人已知债务人有不能清偿到期债务或者破产申请的事实，对债务人负担债务的；但是，债权人因为法律规定或者有破产申请一年前所发生的原因而负担债务的除外；\n\n（三）债务人的债务人已知债务人有不能清偿到期债务或者破产申请的事实，对债务人取得债权的；但是，债务人的债务人因为法律规定或者有破产申请一年前所发生的原因而取得债权的除外。"⟩)
    "债权人在受理前对债务人负有债务的，原则上可向管理人主张抵销；存在受理后取得他人债权、或明知不能清偿/破产申请仍负担债务或取得债权（且非因法律规定或破产申请一年前发生原因）三类情形之一的，禁止抵销。"
    "第2、3项但书中“破产申请一年前所发生的原因”支持按精确公历 `TimePeriod.computePeriodEnd causeDate (.years 1)` 验证超过一年。"
    (fun f =>
      let causeOverOneYear :=
        match f.causeDate with
        | none => FactStatus.negated
        | some cd => afterPeriodExcludeStart cd f.petitionDate (.years 1) f.schedule
      let item2Exempt := f.item2ByLawOrCauseOverOneYearBeforePetition.or causeOverOneYear
      let item3Exempt := f.item3ByLawOrCauseOverOneYearBeforePetition.or causeOverOneYear
      let prohib1 := f.debtorObligorAcquiredClaimAfterAcceptance
      let prohib2 := f.creditorKnewInsolvencyOrPetitionAndIncurredDebt.and item2Exempt.not
      let prohib3 := f.obligorKnewInsolvencyOrPetitionAndAcquiredClaim.and item3Exempt.not
      let prohibited := factAny [prohib1, prohib2, prohib3]
      { setoffProhibited := prohibited
        setoffAllowed := f.creditorOwedDebtBeforeAcceptance.and prohibited.not })
    (externalFacts := ["受理前负有债务事实、三类禁止情形事实、法律规定或原因发生日与破产申请日。"])

/-- 第40条全称双轨成立与否定充要定理。 -/
theorem art40_bankruptcy_setoff_iff (f : Art40Facts) :
    let causeOverOneYear :=
      match f.causeDate with
      | none => FactStatus.negated
      | some cd => afterPeriodExcludeStart cd f.petitionDate (.years 1) f.schedule
    ((art40Model.expected f).setoffProhibited = .established ↔
      f.debtorObligorAcquiredClaimAfterAcceptance = .established ∨
      (f.creditorKnewInsolvencyOrPetitionAndIncurredDebt = .established ∧
        f.item2ByLawOrCauseOverOneYearBeforePetition = .negated ∧
        causeOverOneYear = .negated) ∨
      (f.obligorKnewInsolvencyOrPetitionAndAcquiredClaim = .established ∧
        f.item3ByLawOrCauseOverOneYearBeforePetition = .negated ∧
        causeOverOneYear = .negated)) ∧
    ((art40Model.expected f).setoffProhibited = .negated ↔
      f.debtorObligorAcquiredClaimAfterAcceptance = .negated ∧
      (f.creditorKnewInsolvencyOrPetitionAndIncurredDebt = .negated ∨
        f.item2ByLawOrCauseOverOneYearBeforePetition = .established ∨
        causeOverOneYear = .established) ∧
      (f.obligorKnewInsolvencyOrPetitionAndAcquiredClaim = .negated ∨
        f.item3ByLawOrCauseOverOneYearBeforePetition = .established ∨
        causeOverOneYear = .established)) ∧
    ((art40Model.expected f).setoffAllowed = .established ↔
      f.creditorOwedDebtBeforeAcceptance = .established ∧
      (art40Model.expected f).setoffProhibited = .negated) ∧
    ((art40Model.expected f).setoffAllowed = .negated ↔
      f.creditorOwedDebtBeforeAcceptance = .negated ∨
      (art40Model.expected f).setoffProhibited = .established) := by
  simp only [art40Model, LegalModel.literal, factAny, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff,
    factNot_eq_established_iff, factNot_eq_negated_iff,
    factNeg_eq_est, or_false, and_true, and_self]

/-- 第40条一年前原因但书精确边界见证：2024-06-01 提出破产申请，2023-05-31 原因超过一年允许抵销，2023-06-01 满一年未超禁止抵销。 -/
theorem art40_one_year_cause_exception_boundaries :
    let mk := fun cd => art40Model.expected
      { creditorOwedDebtBeforeAcceptance := .established
        debtorObligorAcquiredClaimAfterAcceptance := .negated
        creditorKnewInsolvencyOrPetitionAndIncurredDebt := .established
        item2ByLawOrCauseOverOneYearBeforePetition := .negated
        obligorKnewInsolvencyOrPetitionAndAcquiredClaim := .negated
        item3ByLawOrCauseOverOneYearBeforePetition := .negated
        causeDate := some cd
        petitionDate := ⟨2024, 6, 1⟩
        schedule := calendarOnlySchedule }
    (mk ⟨2023, 5, 31⟩).setoffAllowed = .established ∧
    (mk ⟨2023, 6, 1⟩).setoffAllowed = .negated := by
  decide

/-! ## 第五章 破产费用和共益债务（第41—43条） -/

/-- 第41条明列的三类破产费用。 -/
@[legal_model, legal_non_action] inductive Art41BankruptcyExpense where
  | bankruptcyLitigationFees
  | estateManagementValuationDistributionCosts
  | adminDutyRemunerationAndStaffCosts
  deriving DecidableEq, Repr

/-- 第41条破产费用三项清单。 -/
@[legal_model] def art41Expenses : LegalModel (List Art41BankruptcyExpense) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 41, "1"⟩,
      "人民法院受理破产申请后发生的下列费用，为破产费用：\n\n（一）破产案件的诉讼费用；\n\n（二）管理、变价和分配债务人财产的费用；\n\n（三）管理人执行职务的费用、报酬和聘用工作人员的费用。"⟩)
    "受理破产申请后发生的破产案件诉讼费、债务人财产管理变价分配费及管理人履职费用报酬与聘用人员费用为破产费用。"
    "须同时具备受理破产申请后发生与属于三类费用之一。"
    [.bankruptcyLitigationFees, .estateManagementValuationDistributionCosts,
     .adminDutyRemunerationAndStaffCosts]

/-- 第41条破产费用原文词项映射。 -/
@[legal_model] def art41ExpensesMapping : LegalModel.EnumerationMapping art41Expenses :=
  art41Expenses.mapAtoms [
    ("破产案件的诉讼费用", .bankruptcyLitigationFees),
    ("管理、变价和分配债务人财产的费用", .estateManagementValuationDistributionCosts),
    ("管理人执行职务的费用、报酬和聘用工作人员的费用", .adminDutyRemunerationAndStaffCosts)
  ]

/-- 第41条破产费用认定事实输入。 -/
@[legal_model] structure Art41Facts where
  incurredAfterAcceptance : FactStatus
  isLitigationFee : FactStatus
  isEstateMgmtValuationDistCost : FactStatus
  isAdminDutyRemunerationStaffCost : FactStatus

/-- 第41条破产费用认定模型。 -/
@[legal_model] def art41Model : LegalModel (Art41Facts → FactStatus) :=
  LegalModel.literal
    art41Expenses.reading.source
    "破产费用必须满足受理破产申请后发生，且属于诉讼费、管理变价分配费或管理人履职报酬聘员费三类之一。"
    "受理前发生的费用不属破产费用。"
    (fun f =>
      f.incurredAfterAcceptance.and
        (factAny [f.isLitigationFee, f.isEstateMgmtValuationDistCost, f.isAdminDutyRemunerationStaffCost]))
    (externalFacts := ["费用是否发生于受理破产申请后、是否属三类法定破产费用之一。"])

/-- 第41条全称成立与否定充要定理。 -/
theorem art41_bankruptcy_expense_iff (f : Art41Facts) :
    (art41Model.expected f = .established ↔
      f.incurredAfterAcceptance = .established ∧
      (f.isLitigationFee = .established ∨
       f.isEstateMgmtValuationDistCost = .established ∨
       f.isAdminDutyRemunerationStaffCost = .established)) ∧
    (art41Model.expected f = .negated ↔
      f.incurredAfterAcceptance = .negated ∨
      (f.isLitigationFee = .negated ∧
       f.isEstateMgmtValuationDistCost = .negated ∧
       f.isAdminDutyRemunerationStaffCost = .negated)) := by
  simp only [art41Model, LegalModel.literal, factAny, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff,
    factNeg_eq_est, or_false, and_true, and_self]

/-- 第42条明列的六类共益债务。 -/
@[legal_model, legal_non_action] inductive Art42CommonInterestDebt where
  | executoryContractContinuationDebt
  | negotiorumGestioOnEstate
  | unjustEnrichmentOfDebtor
  | continuedBusinessWagesAndSocialInsurance
  | adminTortInDutyPerformance
  | estatePropertyTortDamage
  deriving DecidableEq, Repr

/-- 第42条共益债务六项清单。 -/
@[legal_model] def art42Debts : LegalModel (List Art42CommonInterestDebt) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 42, "1"⟩,
      "人民法院受理破产申请后发生的下列债务，为共益债务：\n\n（一）因管理人或者债务人请求对方当事人履行双方均未履行完毕的合同所产生的债务；\n\n（二）债务人财产受无因管理所产生的债务；\n\n（三）因债务人不当得利所产生的债务；\n\n（四）为债务人继续营业而应支付的劳动报酬和社会保险费用以及由此产生的其他债务；\n\n（五）管理人或者相关人员执行职务致人损害所产生的债务；\n\n（六）债务人财产致人损害所产生的债务。"⟩)
    "受理破产申请后发生的六类为全体债权人共同利益而产生的债务为共益债务。"
    "须同时具备受理后发生与属于六类情形之一。"
    [.executoryContractContinuationDebt, .negotiorumGestioOnEstate,
     .unjustEnrichmentOfDebtor, .continuedBusinessWagesAndSocialInsurance,
     .adminTortInDutyPerformance, .estatePropertyTortDamage]

/-- 第42条共益债务原文词项映射。 -/
@[legal_model] def art42DebtsMapping : LegalModel.EnumerationMapping art42Debts :=
  art42Debts.mapAtoms [
    ("因管理人或者债务人请求对方当事人履行双方均未履行完毕的合同所产生的债务", .executoryContractContinuationDebt),
    ("债务人财产受无因管理所产生的债务", .negotiorumGestioOnEstate),
    ("因债务人不当得利所产生的债务", .unjustEnrichmentOfDebtor),
    ("为债务人继续营业而应支付的劳动报酬和社会保险费用以及由此产生的其他债务", .continuedBusinessWagesAndSocialInsurance),
    ("管理人或者相关人员执行职务致人损害所产生的债务", .adminTortInDutyPerformance),
    ("债务人财产致人损害所产生的债务", .estatePropertyTortDamage)
  ]

/-- 第42条共益债务认定事实输入。 -/
@[legal_model] structure Art42Facts where
  incurredAfterAcceptance : FactStatus
  isExecutoryContractDebt : FactStatus
  isNegotiorumGestioDebt : FactStatus
  isUnjustEnrichmentDebt : FactStatus
  isContinuedBusinessLaborDebt : FactStatus
  isAdminDutyTortDebt : FactStatus
  isEstatePropertyTortDebt : FactStatus

/-- 第42条共益债务认定模型。 -/
@[legal_model] def art42Model : LegalModel (Art42Facts → FactStatus) :=
  LegalModel.literal
    art42Debts.reading.source
    "共益债务须同时满足受理破产申请后发生及落入第42条六类法定情形之一。"
    "受理前发生的同类债务归入普通破产债权或职工债权申报清偿。"
    (fun f =>
      f.incurredAfterAcceptance.and (factAny [
        f.isExecutoryContractDebt,
        f.isNegotiorumGestioDebt,
        f.isUnjustEnrichmentDebt,
        f.isContinuedBusinessLaborDebt,
        f.isAdminDutyTortDebt,
        f.isEstatePropertyTortDebt
      ]))
    (externalFacts := ["债务是否发生于受理后、是否属六类法定共益债务之一。"])

/-- 第42条全称成立与否定充要定理。 -/
theorem art42_common_interest_debt_iff (f : Art42Facts) :
    (art42Model.expected f = .established ↔
      f.incurredAfterAcceptance = .established ∧
      (f.isExecutoryContractDebt = .established ∨
       f.isNegotiorumGestioDebt = .established ∨
       f.isUnjustEnrichmentDebt = .established ∨
       f.isContinuedBusinessLaborDebt = .established ∨
       f.isAdminDutyTortDebt = .established ∨
       f.isEstatePropertyTortDebt = .established)) ∧
    (art42Model.expected f = .negated ↔
      f.incurredAfterAcceptance = .negated ∨
      (f.isExecutoryContractDebt = .negated ∧
       f.isNegotiorumGestioDebt = .negated ∧
       f.isUnjustEnrichmentDebt = .negated ∧
       f.isContinuedBusinessLaborDebt = .negated ∧
       f.isAdminDutyTortDebt = .negated ∧
       f.isEstatePropertyTortDebt = .negated)) := by
  simp only [art42Model, LegalModel.literal, factAny, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff,
    factNeg_eq_est, or_false, and_true, and_self]

/-- 第43条破产费用与共益债务清偿分级状态。 -/
@[legal_model, legal_non_action] inductive Art43SettlementTier where
  | payBothInFull
  | payExpensesInFullAndCommonInterestProRata
  | payExpensesProRataAndTerminate
  deriving DecidableEq, Repr

/-- 第43条破产费用与共益债务三层清偿状态清单。 -/
@[legal_model] def art43SettlementTiers : LegalModel (List Art43SettlementTier) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 43, "1-4"⟩,
      "破产费用和共益债务由债务人财产随时清偿。\n\n债务人财产不足以清偿所有破产费用和共益债务的，先行清偿破产费用。\n\n债务人财产不足以清偿所有破产费用或者共益债务的，按照比例清偿。\n\n债务人财产不足以清偿破产费用的，管理人应当提请人民法院终结破产程序。人民法院应当自收到请求之日起十五日内裁定终结破产程序，并予以公告。"⟩)
    "依债务人财产与破产费用、共益债务总额之对比分为随时全额清偿、优先全额清偿破产费用兼按比例清偿共益债务、按比例清偿破产费用并提请终结三层状态。"
    "三层状态穷尽且互斥。"
    [.payBothInFull, .payExpensesInFullAndCommonInterestProRata, .payExpensesProRataAndTerminate]

/-- 第43条三层清偿状态原文词项映射。 -/
@[legal_model] def art43SettlementTiersMapping :
    LegalModel.EnumerationMapping art43SettlementTiers :=
  art43SettlementTiers.mapAtoms [
    ("随时清偿", .payBothInFull),
    ("先行清偿破产费用", .payExpensesInFullAndCommonInterestProRata),
    ("债务人财产不足以清偿破产费用的", .payExpensesProRataAndTerminate)
  ]

/-- 第43条破产费用与共益债务随时清偿及不足终结事实输入（精确整数分 + 15日裁定终结）。 -/
@[legal_model] structure Art43Facts where
  estateFen : Nat
  bankruptcyExpensesFen : Nat
  commonInterestDebtsFen : Nat
  terminationRequestDate : Ymd
  courtRulingDate : Ymd
  schedule : DaySchedule
  courtAnnouncedTermination : FactStatus

/-- 第43条四轨输出：清偿分级、管理人应当提请终结破产程序、15日裁定终结期限合规、裁定与公告整体合规。 -/
@[legal_model] structure Art43Result where
  settlementTier : Art43SettlementTier
  adminMustRequestTermination : Bool
  rulingWithinFifteenDays : FactStatus
  terminationProcedureCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第43条：破产费用与共益债务随时清偿、破产费用优先、不足按比例清偿、不足清偿破产费用须提请终结且法院15日内裁定并公告。 -/
@[legal_model] def art43Model : LegalModel (Art43Facts → Art43Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 43, "4"⟩,
      "债务人财产不足以清偿破产费用的，管理人应当提请人民法院终结破产程序。人民法院应当自收到请求之日起十五日内裁定终结破产程序，并予以公告。"⟩)
    "债务人财产足以清偿全部破产费用和共益债务的随时全额清偿；不足以同时清偿二者的先行清偿破产费用，余款按比例清偿共益债务；不足以清偿破产费用的按比例清偿破产费用，管理人须提请终结且法院应于收到请求起精确十五日内裁定终结并公告。"
    "金额统一采用精确整数分比较；十五日裁定期委托 `TimePeriod.computePeriodEnd` 精确计算。"
    (fun f =>
      let tier : Art43SettlementTier :=
        if f.bankruptcyExpensesFen + f.commonInterestDebtsFen ≤ f.estateFen then
          .payBothInFull
        else if f.bankruptcyExpensesFen ≤ f.estateFen then
          .payExpensesInFullAndCommonInterestProRata
        else
          .payExpensesProRataAndTerminate
      let mustReq := decide (f.estateFen < f.bankruptcyExpensesFen)
      let timely := withinPeriodExcludeStart f.terminationRequestDate
        f.courtRulingDate (.days 15) f.schedule
      { settlementTier := tier
        adminMustRequestTermination := mustReq
        rulingWithinFifteenDays := timely
        terminationProcedureCompliant :=
          (FactStatus.ofBool mustReq).and (timely.and f.courtAnnouncedTermination) })
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 43, "1"⟩, "破产费用和共益债务由债务人财产随时清偿。"⟩) "第43条第1款随时清偿",
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 43, "2"⟩, "债务人财产不足以清偿所有破产费用和共益债务的，先行清偿破产费用。"⟩)
        "第43条第2款破产费用优先",
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 43, "3"⟩, "债务人财产不足以清偿所有破产费用或者共益债务的，按照比例清偿。"⟩)
        "第43条第3款同顺位按比例清偿"
    ])
    (externalFacts := ["债务人财产总额（分）、破产费用总额（分）、共益债务总额（分）、提请终结日、裁定终结日及公告情况。"])

/-- 第43条全称分级与十五日裁定终结充要定理。 -/
theorem art43_expenses_and_termination_iff (f : Art43Facts) :
    ((art43Model.expected f).settlementTier = .payBothInFull ↔
      f.bankruptcyExpensesFen + f.commonInterestDebtsFen ≤ f.estateFen) ∧
    ((art43Model.expected f).settlementTier = .payExpensesInFullAndCommonInterestProRata ↔
      f.bankruptcyExpensesFen ≤ f.estateFen ∧
      f.estateFen < f.bankruptcyExpensesFen + f.commonInterestDebtsFen) ∧
    ((art43Model.expected f).settlementTier = .payExpensesProRataAndTerminate ↔
      f.estateFen < f.bankruptcyExpensesFen) ∧
    ((art43Model.expected f).adminMustRequestTermination = true ↔
      f.estateFen < f.bankruptcyExpensesFen) ∧
    (art43Model.expected f).rulingWithinFifteenDays =
      withinPeriodExcludeStart f.terminationRequestDate f.courtRulingDate (.days 15) f.schedule ∧
    ((art43Model.expected f).terminationProcedureCompliant = .established ↔
      f.estateFen < f.bankruptcyExpensesFen ∧
      withinPeriodExcludeStart f.terminationRequestDate f.courtRulingDate (.days 15) f.schedule = .established ∧
      f.courtAnnouncedTermination = .established) ∧
    ((art43Model.expected f).terminationProcedureCompliant = .negated ↔
      f.bankruptcyExpensesFen ≤ f.estateFen ∨
      withinPeriodExcludeStart f.terminationRequestDate f.courtRulingDate (.days 15) f.schedule = .negated ∨
      f.courtAnnouncedTermination = .negated) := by
  have hReqEst :
      FactStatus.ofBool (decide (f.estateFen < f.bankruptcyExpensesFen)) = .established ↔
        f.estateFen < f.bankruptcyExpensesFen := by
    by_cases h : f.estateFen < f.bankruptcyExpensesFen <;> simp [FactStatus.ofBool, h]
  have hReqNeg :
      FactStatus.ofBool (decide (f.estateFen < f.bankruptcyExpensesFen)) = .negated ↔
        f.bankruptcyExpensesFen ≤ f.estateFen := by
    by_cases h : f.estateFen < f.bankruptcyExpensesFen <;> simp [FactStatus.ofBool, h] <;> omega
  refine ⟨?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · simp only [art43Model, LegalModel.literal]
    by_cases h1 : f.bankruptcyExpensesFen + f.commonInterestDebtsFen ≤ f.estateFen
    · simp [h1]
    · by_cases h2 : f.bankruptcyExpensesFen ≤ f.estateFen <;> simp [h1, h2]
  · simp only [art43Model, LegalModel.literal]
    by_cases h1 : f.bankruptcyExpensesFen + f.commonInterestDebtsFen ≤ f.estateFen
    · simp [h1]
    · by_cases h2 : f.bankruptcyExpensesFen ≤ f.estateFen <;> simp [h1, h2] <;> omega
  · simp only [art43Model, LegalModel.literal]
    by_cases h1 : f.bankruptcyExpensesFen + f.commonInterestDebtsFen ≤ f.estateFen
    · simp [h1]; omega
    · by_cases h2 : f.bankruptcyExpensesFen ≤ f.estateFen <;> simp [h1, h2] <;> omega
  · simp [art43Model, LegalModel.literal]
  · simp only [art43Model, LegalModel.literal, FactStatus.and_eq_established_iff, hReqEst]
  · simp only [art43Model, LegalModel.literal, factAnd_eq_negated_iff, hReqNeg]

/-- 第43条一分钱分级与十五日裁定终结边界见证。 -/
theorem art43_one_fen_and_fifteen_day_boundaries :
    let mk := fun est rulingDay => art43Model.expected
      { estateFen := est
        bankruptcyExpensesFen := 1000000
        commonInterestDebtsFen := 500000
        terminationRequestDate := ⟨2024, 5, 1⟩
        courtRulingDate := rulingDay
        schedule := calendarOnlySchedule
        courtAnnouncedTermination := .established }
    (mk 1500000 ⟨2024, 5, 16⟩).settlementTier = .payBothInFull ∧
    (mk 1499999 ⟨2024, 5, 16⟩).settlementTier = .payExpensesInFullAndCommonInterestProRata ∧
    (mk 1000000 ⟨2024, 5, 16⟩).settlementTier = .payExpensesInFullAndCommonInterestProRata ∧
    (mk 999999 ⟨2024, 5, 16⟩).settlementTier = .payExpensesProRataAndTerminate ∧
    (mk 999999 ⟨2024, 5, 16⟩).terminationProcedureCompliant = .established ∧
    (mk 999999 ⟨2024, 5, 17⟩).terminationProcedureCompliant = .negated := by
  decide

end CnLaw.Semantics.CivilCommercial.EnterpriseBankruptcyDisjoint.AdministratorAndEstate
