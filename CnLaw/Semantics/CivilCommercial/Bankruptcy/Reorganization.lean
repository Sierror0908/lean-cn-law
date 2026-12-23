import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.CivilCommercial.Bankruptcy.GeneralAndAcceptance

/-!
# 《中华人民共和国企业破产法》第八章重整（未覆盖条款，21条）

- 官方法源：《中华人民共和国企业破产法》（2006年8月27日通过，2007年6月1日起施行，`cn_03_020`）。
- 覆盖范围：第八章 重整（第71、73、74、76、77、78、79、80、81、82、83、84、85、86、87、88、89、90、91、92、94条），
  严格跳过主分支已覆盖的第70、93条以及在途开放PR涵盖的第72、75条，共 21 条。
- 精确计算与阈值：
  - 第79条（6个月及延期3个月）、第84条（30日召开表决会议）、第86条（自通过起10日内提出申请、自法院收到申请起30日内裁定批准，区分提出日与收件日）、第87条（自法院收到强制批准申请起30日内裁定批准，第2款第2项按职工债权组与税款债权组逐组独立判断“通过或全额清偿”）
    全部委托 `CnLaw.Kernel.TimePeriod.computePeriodEnd` 执行精确公历计算；
  - 第84条分组表决双重多数（出席人数严格过半 `presentCount < 2 * yesCount` 且代表债权额占该组总额三分之二以上 `2 * classTotalFen ≤ 3 * yesClaimFen`）
    与第87条第2款第3项普通债权清偿率不低于破产清算清偿率均采用精确整数交叉相乘。
-/

namespace CnLaw.Semantics.CivilCommercial.EnterpriseBankruptcyDisjoint.Reorganization

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.TimePeriod
open CnLaw.Semantics.CivilCommercial.EnterpriseBankruptcyDisjoint.GeneralAndAcceptance

/-! ## 第一节 重整申请和重整期间（第71、73、74、76—78条；跳过第70、72、75条） -/

/-- 第71条重整裁定与公告事实输入。 -/
@[legal_model] structure Art71Facts where
  courtReviewedApplication : FactStatus
  applicationConformsToLaw : FactStatus
  courtAnnouncedReorganization : FactStatus

/-- 第71条双轨输出：应当裁定债务人重整并公告、裁定及公告程序是否完备。 -/
@[legal_model] structure Art71Result where
  mustRuleReorganizationAndAnnounce : FactStatus
  rulingAndAnnouncementComplete : FactStatus
  deriving DecidableEq, Repr

/-- 第71条：人民法院经审查认为重整申请符合本法规定的，应当裁定债务人重整，并予以公告。 -/
@[legal_model] def art71Model : LegalModel (Art71Facts → Art71Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 71, "1"⟩, "人民法院经审查认为重整申请符合本法规定的，应当裁定债务人重整，并予以公告。"⟩)
    "法院审查认定重整申请符合本法规定的，即触发裁定重整并公告的法定义务；完成公告方属程序完备。"
    "限裁定重整阶段，重整期间起止另依第72条。"
    (fun f =>
      let duty := f.courtReviewedApplication.and f.applicationConformsToLaw
      { mustRuleReorganizationAndAnnounce := duty
        rulingAndAnnouncementComplete := duty.and f.courtAnnouncedReorganization })
    (externalFacts := ["法院是否审查、重整申请是否符合本法规定及是否已公告。"])

/-- 第71条全称双轨成立与否定充要定理。 -/
theorem art71_reorganization_ruling_iff (f : Art71Facts) :
    ((art71Model.expected f).mustRuleReorganizationAndAnnounce = .established ↔
      f.courtReviewedApplication = .established ∧ f.applicationConformsToLaw = .established) ∧
    ((art71Model.expected f).mustRuleReorganizationAndAnnounce = .negated ↔
      f.courtReviewedApplication = .negated ∨ f.applicationConformsToLaw = .negated) ∧
    ((art71Model.expected f).rulingAndAnnouncementComplete = .established ↔
      f.courtReviewedApplication = .established ∧
      f.applicationConformsToLaw = .established ∧
      f.courtAnnouncedReorganization = .established) ∧
    ((art71Model.expected f).rulingAndAnnouncementComplete = .negated ↔
      f.courtReviewedApplication = .negated ∨
      f.applicationConformsToLaw = .negated ∨
      f.courtAnnouncedReorganization = .negated) := by
  simp only [art71Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_assoc, or_assoc, and_self]

/-- 第73条重整期间债务人自行管理与管理人移交事实输入。 -/
@[legal_model] structure Art73Facts where
  duringReorganizationPeriod : FactStatus
  debtorAppliedForSelfManagement : FactStatus
  courtApprovedSelfManagement : FactStatus
  adminAlreadyTookOverAssetsAndBusiness : FactStatus

/-- 第73条三轨输出：债务人在管理人监督下自行管理、已接管管理人应当移交财产和营业事务、管理人职权由债务人行使。 -/
@[legal_model] structure Art73Result where
  debtorSelfManagesUnderSupervision : FactStatus
  adminMustHandOverToDebtor : FactStatus
  debtorExercisesAdminPowers : FactStatus
  deriving DecidableEq, Repr

/-- 第73条：重整期间经债务人申请、法院批准，债务人在管理人监督下自行管理，已接管管理人须移交且债务人行使管理人职权。 -/
@[legal_model] def art73Model : LegalModel (Art73Facts → Art73Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 73, "1"⟩,
      "在重整期间，经债务人申请，人民法院批准，债务人可以在管理人的监督下自行管理财产和营业事务。"⟩)
    "在重整期间须经债务人申请并获法院批准，债务人方可在管理人监督下自行管理财产和营业事务并行使管理人职权；此前已接管财产与营业事务的管理人负有移交义务。"
    "未曾接管时不产生移交义务，但债务人仍可行使自行管理职权。"
    (fun f =>
      let dip := FactStatus.all [
        f.duringReorganizationPeriod,
        f.debtorAppliedForSelfManagement,
        f.courtApprovedSelfManagement
      ]
      { debtorSelfManagesUnderSupervision := dip
        adminMustHandOverToDebtor := dip.and f.adminAlreadyTookOverAssetsAndBusiness
        debtorExercisesAdminPowers := dip })
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 73, "2"⟩,
        "有前款规定情形的，依照本法规定已接管债务人财产和营业事务的管理人应当向债务人移交财产和营业事务，本法规定的管理人的职权由债务人行使。"⟩)
        "第73条第2款移交义务与职权转移"
    ])
    (externalFacts := ["是否重整期间、债务人申请与法院批准状态、管理人是否已接管财产和营业事务。"])

/-- 第73条全称三轨成立与否定充要定理。 -/
theorem art73_debtor_self_management_iff (f : Art73Facts) :
    ((art73Model.expected f).debtorSelfManagesUnderSupervision = .established ↔
      f.duringReorganizationPeriod = .established ∧
      f.debtorAppliedForSelfManagement = .established ∧
      f.courtApprovedSelfManagement = .established) ∧
    ((art73Model.expected f).debtorSelfManagesUnderSupervision = .negated ↔
      f.duringReorganizationPeriod = .negated ∨
      f.debtorAppliedForSelfManagement = .negated ∨
      f.courtApprovedSelfManagement = .negated) ∧
    ((art73Model.expected f).adminMustHandOverToDebtor = .established ↔
      (art73Model.expected f).debtorSelfManagesUnderSupervision = .established ∧
      f.adminAlreadyTookOverAssetsAndBusiness = .established) ∧
    ((art73Model.expected f).adminMustHandOverToDebtor = .negated ↔
      (art73Model.expected f).debtorSelfManagesUnderSupervision = .negated ∨
      f.adminAlreadyTookOverAssetsAndBusiness = .negated) ∧
    ((art73Model.expected f).debtorExercisesAdminPowers =
      (art73Model.expected f).debtorSelfManagesUnderSupervision) := by
  simp only [art73Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factEst_eq_neg, and_true, or_false, and_self]

/-- 第74条管理人负责管理时聘任债务人经营管理人员事实输入。 -/
@[legal_model] structure Art74Facts where
  adminManagesAssetsAndBusiness : FactStatus
  appointeeIsDebtorManager : FactStatus

/-- 第74条：管理人负责管理财产和营业事务的，可以聘任债务人的经营管理人员负责营业事务。 -/
@[legal_model] def art74Model : LegalModel (Art74Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 74, "1"⟩, "管理人负责管理财产和营业事务的，可以聘任债务人的经营管理人员负责营业事务。"⟩)
    "仅在管理人负责管理财产和营业事务的前提下，管理人有权聘任债务人原有经营管理人员负责营业事务。"
    "限营业事务聘任权限，不涉及第28条其他工作人员之法院许可边界。"
    (fun f => f.adminManagesAssetsAndBusiness.and f.appointeeIsDebtorManager)
    (externalFacts := ["是否由管理人负责管理财产和营业事务、被聘任人是否为债务人经营管理人员。"])

/-- 第74条全称成立与否定充要定理。 -/
theorem art74_admin_appoint_debtor_managers_iff (f : Art74Facts) :
    (art74Model.expected f = .established ↔
      f.adminManagesAssetsAndBusiness = .established ∧ f.appointeeIsDebtorManager = .established) ∧
    (art74Model.expected f = .negated ↔
      f.adminManagesAssetsAndBusiness = .negated ∨ f.appointeeIsDebtorManager = .negated) := by
  simp only [art74Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-- 第76条重整期间他人财产取回权限制事实输入。 -/
@[legal_model] structure Art76Facts where
  duringReorganizationPeriod : FactStatus
  debtorLawfullyPossessesOtherProperty : FactStatus
  claimantIsPropertyOwner : FactStatus
  preAgreedConditionsMet : FactStatus

/-- 第76条：债务人合法占有的他人财产，权利人在重整期间要求取回的，应当符合事先约定的条件。 -/
@[legal_model] def art76Model : LegalModel (Art76Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 76, "1"⟩, "债务人合法占有的他人财产，该财产的权利人在重整期间要求取回的，应当符合事先约定的条件。"⟩)
    "在重整期间对债务人合法占有的他人财产主张取回，除具备合法占有与权利人身份外，必须满足事先约定的取回条件。"
    "构成第38条一般取回权在重整期间的法定特别限制。"
    (fun f => FactStatus.all [
      f.duringReorganizationPeriod,
      f.debtorLawfullyPossessesOtherProperty,
      f.claimantIsPropertyOwner,
      f.preAgreedConditionsMet
    ])
    (externalFacts := ["是否重整期间、债务人是否合法占有、主张人是否为权利人及是否符合事先约定条件。"])

/-- 第76条全称成立与否定充要定理。 -/
theorem art76_reorganization_retrieval_condition_iff (f : Art76Facts) :
    (art76Model.expected f = .established ↔
      f.duringReorganizationPeriod = .established ∧
      f.debtorLawfullyPossessesOtherProperty = .established ∧
      f.claimantIsPropertyOwner = .established ∧
      f.preAgreedConditionsMet = .established) ∧
    (art76Model.expected f = .negated ↔
      f.duringReorganizationPeriod = .negated ∨
      f.debtorLawfullyPossessesOtherProperty = .negated ∨
      f.claimantIsPropertyOwner = .negated ∨
      f.preAgreedConditionsMet = .negated) := by
  simp only [art76Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factEst_eq_neg, and_true, or_false, and_self]

/-- 第77条重整期间出资人收益分配禁止与董监高股权转让限制事实输入。 -/
@[legal_model] structure Art77Facts where
  duringReorganizationPeriod : FactStatus
  isEquityHolder : FactStatus
  isDirectorSupervisorOrSeniorOfficer : FactStatus
  transferToThirdParty : FactStatus
  courtConsentedToTransfer : FactStatus

/-- 第77条双轨输出：禁止出资人请求投资收益分配、禁止董监高向第三人转让股权（经法院同意除外）。 -/
@[legal_model] structure Art77Result where
  dividendRequestProhibited : FactStatus
  executiveEquityTransferProhibited : FactStatus
  deriving DecidableEq, Repr

/-- 第77条：重整期间出资人不得请求投资收益分配；董监高未经法院同意不得向第三人转让所持债务人股权。 -/
@[legal_model] def art77Model : LegalModel (Art77Facts → Art77Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 77, "2"⟩,
      "在重整期间，债务人的董事、监事、高级管理人员不得向第三人转让其持有的债务人的股权。但是，经人民法院同意的除外。"⟩)
    "重整期间绝对禁止出资人请求投资收益分配，并禁止董监高向第三人转让所持债务人股权，但经人民法院同意转让的除外。"
    "两款分设无例外禁止与经法院同意例外禁止。"
    (fun f =>
      { dividendRequestProhibited := f.duringReorganizationPeriod.and f.isEquityHolder
        executiveEquityTransferProhibited := FactStatus.all [
          f.duringReorganizationPeriod,
          f.isDirectorSupervisorOrSeniorOfficer,
          f.transferToThirdParty,
          f.courtConsentedToTransfer.not
        ] })
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 77, "1"⟩, "在重整期间，债务人的出资人不得请求投资收益分配。"⟩)
        "第77条第1款禁止请求投资收益分配"
    ])
    (externalFacts := ["是否重整期间、出资人或董监高身份、是否向第三人转让股权及法院是否同意。"])

/-- 第77条全称双轨成立与否定充要定理。 -/
theorem art77_dividend_and_equity_transfer_ban_iff (f : Art77Facts) :
    ((art77Model.expected f).dividendRequestProhibited = .established ↔
      f.duringReorganizationPeriod = .established ∧ f.isEquityHolder = .established) ∧
    ((art77Model.expected f).dividendRequestProhibited = .negated ↔
      f.duringReorganizationPeriod = .negated ∨ f.isEquityHolder = .negated) ∧
    ((art77Model.expected f).executiveEquityTransferProhibited = .established ↔
      f.duringReorganizationPeriod = .established ∧
      f.isDirectorSupervisorOrSeniorOfficer = .established ∧
      f.transferToThirdParty = .established ∧
      f.courtConsentedToTransfer = .negated) ∧
    ((art77Model.expected f).executiveEquityTransferProhibited = .negated ↔
      f.duringReorganizationPeriod = .negated ∨
      f.isDirectorSupervisorOrSeniorOfficer = .negated ∨
      f.transferToThirdParty = .negated ∨
      f.courtConsentedToTransfer = .established) := by
  simp only [art77Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factNot_eq_established_iff, factNot_eq_negated_iff,
    factEst_eq_neg, and_true, or_false, and_self]

/-- 第78条明列的重整期间终止重整并宣告破产三类法定事由。 -/
@[legal_model, legal_non_action] inductive Art78TerminationGround where
  | deterioratingAndNoRescueProspect
  | fraudMaliciousAssetReductionOrSeverePrejudice
  | debtorPreventsAdminPerformance
  deriving DecidableEq, Repr

/-- 第78条终止重整三类事由清单。 -/
@[legal_model] def art78Grounds : LegalModel (List Art78TerminationGround) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 78, "1"⟩,
      "在重整期间，有下列情形之一的，经管理人或者利害关系人请求，人民法院应当裁定终止重整程序，并宣告债务人破产：\n\n（一）债务人的经营状况和财产状况继续恶化，缺乏挽救的可能性；\n\n（二）债务人有欺诈、恶意减少债务人财产或者其他显著不利于债权人的行为；\n\n（三）由于债务人的行为致使管理人无法执行职务。"⟩)
    "重整期间经管理人或利害关系人请求，且存在经营与财产继续恶化缺乏挽救可能、欺诈恶意减产显著不利债权人、或债务人行为致管理人无法履职三类情形之一的，法院应裁定终止重整并宣告破产。"
    "第1项要求经营恶化、财产恶化与缺乏挽救可能三要件同时具备；第2、3项独立触发。"
    [.deterioratingAndNoRescueProspect, .fraudMaliciousAssetReductionOrSeverePrejudice,
     .debtorPreventsAdminPerformance]

/-- 第78条三类事由原文词项映射。 -/
@[legal_model] def art78GroundsMapping : LegalModel.EnumerationMapping art78Grounds :=
  art78Grounds.mapAtoms [
    ("债务人的经营状况和财产状况继续恶化，缺乏挽救的可能性", .deterioratingAndNoRescueProspect),
    ("债务人有欺诈、恶意减少债务人财产或者其他显著不利于债权人的行为", .fraudMaliciousAssetReductionOrSeverePrejudice),
    ("由于债务人的行为致使管理人无法执行职务", .debtorPreventsAdminPerformance)
  ]

/-- 第78条终止重整并宣告破产事实输入。 -/
@[legal_model] structure Art78Facts where
  duringReorganizationPeriod : FactStatus
  requestedByAdminOrInterestedParty : FactStatus
  businessContinuesDeteriorating : FactStatus
  assetsContinueDeteriorating : FactStatus
  lacksRescueProspect : FactStatus
  fraudOrMaliciousAssetReductionOrSeverePrejudice : FactStatus
  debtorPreventsAdminFromPerformingDuties : FactStatus

/-- 第78条：重整期间存在三类事由之一并经管理人或利害关系人请求，法院应裁定终止重整并宣告破产。 -/
@[legal_model] def art78Model : LegalModel (Art78Facts → FactStatus) :=
  LegalModel.literal
    art78Grounds.reading.source
    "重整期间、管理人或利害关系人请求及三类法定事由之一同时成立时，人民法院应当裁定终止重整程序并宣告债务人破产。"
    "第1项严格区分“经营状况和财产状况继续恶化”与“缺乏挽救的可能性”三要素合取。"
    (fun f =>
      let ground1 := FactStatus.all [
        f.businessContinuesDeteriorating,
        f.assetsContinueDeteriorating,
        f.lacksRescueProspect
      ]
      let anyGround := factAny [
        ground1,
        f.fraudOrMaliciousAssetReductionOrSeverePrejudice,
        f.debtorPreventsAdminFromPerformingDuties
      ]
      FactStatus.all [f.duringReorganizationPeriod, f.requestedByAdminOrInterestedParty, anyGround])
    (externalFacts := ["是否重整期间、是否有管理人或利害关系人请求及三类事由事实。"])

/-- 第78条全称成立与否定充要定理。 -/
theorem art78_terminate_reorganization_iff (f : Art78Facts) :
    (art78Model.expected f = .established ↔
      f.duringReorganizationPeriod = .established ∧
      f.requestedByAdminOrInterestedParty = .established ∧
      ((f.businessContinuesDeteriorating = .established ∧
        f.assetsContinueDeteriorating = .established ∧
        f.lacksRescueProspect = .established) ∨
       f.fraudOrMaliciousAssetReductionOrSeverePrejudice = .established ∨
       f.debtorPreventsAdminFromPerformingDuties = .established)) ∧
    (art78Model.expected f = .negated ↔
      f.duringReorganizationPeriod = .negated ∨
      f.requestedByAdminOrInterestedParty = .negated ∨
      ((f.businessContinuesDeteriorating = .negated ∨
        f.assetsContinueDeteriorating = .negated ∨
        f.lacksRescueProspect = .negated) ∧
       f.fraudOrMaliciousAssetReductionOrSeverePrejudice = .negated ∧
       f.debtorPreventsAdminFromPerformingDuties = .negated)) := by
  simp only [art78Model, LegalModel.literal, FactStatus.all, factAny,
    FactStatus.and_eq_established_iff, factAnd_eq_negated_iff,
    factOr_eq_established_iff, factOr_eq_negated_iff,
    factEst_eq_neg, factNeg_eq_est, and_true, or_false, and_self]

/-! ## 第二节 重整计划的制定和批准（第79—88条） -/

/-- 第79条重整计划草案六个月提交期与三个月延期事实输入。 -/
@[legal_model] structure Art79Facts where
  reorganizationRulingDate : Ymd
  submissionOrCheckDate : Ymd
  schedule : DaySchedule
  submittedToBothCourtAndMeeting : FactStatus
  requestedExtensionWithJustifiableReason : FactStatus
  courtRuledThreeMonthExtension : FactStatus

/-- 第79条三轨输出：按期提交（含合法延期共9个月）、逾期未按期提交应终止重整并宣告破产、适用截止日。 -/
@[legal_model] structure Art79Result where
  applicableDeadline : TimeOutcome Ymd
  timelySubmitted : FactStatus
  mustTerminateAndDeclareBankruptcy : FactStatus
  deriving DecidableEq, Repr

/-- 第79条：自裁定重整起六个月内同时向法院和债权人会议提交草案；有正当理由经请求法院可裁定延期三个月；未按期提交应终止重整并宣告破产。 -/
@[legal_model] def art79Model : LegalModel (Art79Facts → Art79Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 79, "1"⟩,
      "债务人或者管理人应当自人民法院裁定债务人重整之日起六个月内，同时向人民法院和债权人会议提交重整计划草案。"⟩)
    "自裁定重整之日起精确六个月内须同时向法院和债权人会议提交重整计划草案；经正当理由请求并获法院裁定延期的，期限延长精确三个月（共九个月）；届满未按期提交的，法院应当裁定终止重整程序并宣告债务人破产。"
    "六个月（`.months 6`）与九个月（`.months 9`）均委托 `TimePeriod.computePeriodEnd` 精确计算；是否延期未查明时若落入6至9个月区间则保留未决。"
    (fun f =>
      let extGranted := f.requestedExtensionWithJustifiableReason.and f.courtRuledThreeMonthExtension
      let spec : PeriodSpec := if extGranted = .established then .months 9 else .months 6
      let dead6 := computePeriodEnd f.reorganizationRulingDate (.months 6)
        .excludeStartDay .rolloverToNextWorkday f.schedule
      let dead9 := computePeriodEnd f.reorganizationRulingDate (.months 9)
        .excludeStartDay .rolloverToNextWorkday f.schedule
      let in6 := withinPeriodExcludeStart f.reorganizationRulingDate
        f.submissionOrCheckDate (.months 6) f.schedule
      let in9 := withinPeriodExcludeStart f.reorganizationRulingDate
        f.submissionOrCheckDate (.months 9) f.schedule
      let over6 := afterPeriodExcludeStart f.reorganizationRulingDate
        f.submissionOrCheckDate (.months 6) f.schedule
      let over9 := afterPeriodExcludeStart f.reorganizationRulingDate
        f.submissionOrCheckDate (.months 9) f.schedule
      let withinWindow :=
        match extGranted with
        | .established => in9
        | .negated => in6
        | .undetermined => if in6 = in9 then in6 else .undetermined
      let expiredWindow :=
        match extGranted with
        | .established => over9
        | .negated => over6
        | .undetermined => if over6 = over9 then over6 else .undetermined
      let due :=
        match extGranted with
        | .established => dead9
        | .negated => dead6
        | .undetermined => computePeriodEnd f.reorganizationRulingDate spec
            .excludeStartDay .rolloverToNextWorkday f.schedule
      { applicableDeadline := due
        timelySubmitted := withinWindow.and f.submittedToBothCourtAndMeeting
        mustTerminateAndDeclareBankruptcy :=
          expiredWindow.and f.submittedToBothCourtAndMeeting.not })
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 79, "2"⟩,
        "前款规定的期限届满，经债务人或者管理人请求，有正当理由的，人民法院可以裁定延期三个月。"⟩)
        "第79条第2款裁定延期三个月",
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 79, "3"⟩,
        "债务人或者管理人未按期提出重整计划草案的，人民法院应当裁定终止重整程序，并宣告债务人破产。"⟩)
        "第79条第3款逾期终止重整宣告破产"
    ])
    (externalFacts := ["重整裁定日、提交或核验日、同时提交双主体情况、延期请求与法院延期裁定情况。"])

/-- 第79条全称无延期、批准延期与延期未定三轨完整充要定理（锁定全部三个输出分量及否定域）。 -/
theorem art79_plan_submission_deadline_iff (f : Art79Facts) :
    (f.requestedExtensionWithJustifiableReason.and f.courtRuledThreeMonthExtension = .negated →
      (art79Model.expected f).applicableDeadline =
        computePeriodEnd f.reorganizationRulingDate (.months 6)
          .excludeStartDay .rolloverToNextWorkday f.schedule ∧
      ((art79Model.expected f).timelySubmitted = .established ↔
        withinPeriodExcludeStart f.reorganizationRulingDate f.submissionOrCheckDate (.months 6) f.schedule = .established ∧
        f.submittedToBothCourtAndMeeting = .established) ∧
      ((art79Model.expected f).timelySubmitted = .negated ↔
        withinPeriodExcludeStart f.reorganizationRulingDate f.submissionOrCheckDate (.months 6) f.schedule = .negated ∨
        f.submittedToBothCourtAndMeeting = .negated) ∧
      ((art79Model.expected f).mustTerminateAndDeclareBankruptcy = .established ↔
        afterPeriodExcludeStart f.reorganizationRulingDate f.submissionOrCheckDate (.months 6) f.schedule = .established ∧
        f.submittedToBothCourtAndMeeting = .negated) ∧
      ((art79Model.expected f).mustTerminateAndDeclareBankruptcy = .negated ↔
        afterPeriodExcludeStart f.reorganizationRulingDate f.submissionOrCheckDate (.months 6) f.schedule = .negated ∨
        f.submittedToBothCourtAndMeeting = .established)) ∧
    (f.requestedExtensionWithJustifiableReason.and f.courtRuledThreeMonthExtension = .established →
      (art79Model.expected f).applicableDeadline =
        computePeriodEnd f.reorganizationRulingDate (.months 9)
          .excludeStartDay .rolloverToNextWorkday f.schedule ∧
      ((art79Model.expected f).timelySubmitted = .established ↔
        withinPeriodExcludeStart f.reorganizationRulingDate f.submissionOrCheckDate (.months 9) f.schedule = .established ∧
        f.submittedToBothCourtAndMeeting = .established) ∧
      ((art79Model.expected f).timelySubmitted = .negated ↔
        withinPeriodExcludeStart f.reorganizationRulingDate f.submissionOrCheckDate (.months 9) f.schedule = .negated ∨
        f.submittedToBothCourtAndMeeting = .negated) ∧
      ((art79Model.expected f).mustTerminateAndDeclareBankruptcy = .established ↔
        afterPeriodExcludeStart f.reorganizationRulingDate f.submissionOrCheckDate (.months 9) f.schedule = .established ∧
        f.submittedToBothCourtAndMeeting = .negated) ∧
      ((art79Model.expected f).mustTerminateAndDeclareBankruptcy = .negated ↔
        afterPeriodExcludeStart f.reorganizationRulingDate f.submissionOrCheckDate (.months 9) f.schedule = .negated ∨
        f.submittedToBothCourtAndMeeting = .established)) ∧
    (f.requestedExtensionWithJustifiableReason.and f.courtRuledThreeMonthExtension = .undetermined →
      (art79Model.expected f).timelySubmitted =
        (if withinPeriodExcludeStart f.reorganizationRulingDate f.submissionOrCheckDate (.months 6) f.schedule =
            withinPeriodExcludeStart f.reorganizationRulingDate f.submissionOrCheckDate (.months 9) f.schedule
         then withinPeriodExcludeStart f.reorganizationRulingDate f.submissionOrCheckDate (.months 6) f.schedule
         else .undetermined).and f.submittedToBothCourtAndMeeting ∧
      (art79Model.expected f).mustTerminateAndDeclareBankruptcy =
        (if afterPeriodExcludeStart f.reorganizationRulingDate f.submissionOrCheckDate (.months 6) f.schedule =
            afterPeriodExcludeStart f.reorganizationRulingDate f.submissionOrCheckDate (.months 9) f.schedule
         then afterPeriodExcludeStart f.reorganizationRulingDate f.submissionOrCheckDate (.months 6) f.schedule
         else .undetermined).and f.submittedToBothCourtAndMeeting.not) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    simp only [art79Model, LegalModel.literal, h, FactStatus.and_eq_established_iff,
      factAnd_eq_negated_iff, factNot_eq_established_iff, factNot_eq_negated_iff, and_self]
  · intro h
    simp only [art79Model, LegalModel.literal, h, FactStatus.and_eq_established_iff,
      factAnd_eq_negated_iff, factNot_eq_established_iff, factNot_eq_negated_iff, and_self]
  · intro h
    simp only [art79Model, LegalModel.literal, h, and_self]

/-- 第79条六个月月末截断及延期三个月边界见证：2023-08-31 重整裁定，6个月至 2024-02-29，延期3个月至 2024-05-31。 -/
theorem art79_six_and_nine_month_boundaries :
    let base : Art79Facts :=
      { reorganizationRulingDate := ⟨2023, 8, 31⟩
        submissionOrCheckDate := ⟨2024, 2, 29⟩
        schedule := calendarOnlySchedule
        submittedToBothCourtAndMeeting := .established
        requestedExtensionWithJustifiableReason := .negated
        courtRuledThreeMonthExtension := .negated }
    (art79Model.expected base).timelySubmitted = .established ∧
    (art79Model.expected { base with
        submissionOrCheckDate := ⟨2024, 3, 1⟩
        submittedToBothCourtAndMeeting := .negated }).mustTerminateAndDeclareBankruptcy = .established ∧
    (art79Model.expected { base with
        submissionOrCheckDate := ⟨2024, 5, 31⟩
        requestedExtensionWithJustifiableReason := .established
        courtRuledThreeMonthExtension := .established }).timelySubmitted = .established ∧
    (art79Model.expected { base with
        submissionOrCheckDate := ⟨2024, 6, 1⟩
        submittedToBothCourtAndMeeting := .negated
        requestedExtensionWithJustifiableReason := .established
        courtRuledThreeMonthExtension := .established }).mustTerminateAndDeclareBankruptcy = .established := by
  decide

/-- 第80条重整计划草案制作主体分流事实输入。 -/
@[legal_model] structure Art80Facts where
  debtorSelfManagesAssetsAndBusiness : FactStatus

/-- 第80条双轨输出：由债务人制作、由管理人制作。 -/
@[legal_model] structure Art80Result where
  debtorDraftsPlan : FactStatus
  adminDraftsPlan : FactStatus
  deriving DecidableEq, Repr

/-- 第80条：债务人自行管理的由债务人制作重整计划草案；管理人负责管理的由管理人制作。 -/
@[legal_model] def art80Model : LegalModel (Art80Facts → Art80Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 80, "1"⟩, "债务人自行管理财产和营业事务的，由债务人制作重整计划草案。"⟩)
    "重整计划草案制作主体严格与管理模式一一对应：自行管理归债务人，管理人负责管理归管理人。"
    "管理模式未查明时两轨均保留未决。"
    (fun f =>
      { debtorDraftsPlan := f.debtorSelfManagesAssetsAndBusiness
        adminDraftsPlan := f.debtorSelfManagesAssetsAndBusiness.not })
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 80, "2"⟩, "管理人负责管理财产和营业事务的，由管理人制作重整计划草案。"⟩)
        "第80条第2款管理人制作草案"
    ])
    (externalFacts := ["是否由债务人自行管理财产和营业事务。"])

/-- 第80条全称双轨成立与否定充要定理。 -/
theorem art80_plan_drafter_allocation_iff (f : Art80Facts) :
    ((art80Model.expected f).debtorDraftsPlan = .established ↔
      f.debtorSelfManagesAssetsAndBusiness = .established) ∧
    ((art80Model.expected f).debtorDraftsPlan = .negated ↔
      f.debtorSelfManagesAssetsAndBusiness = .negated) ∧
    ((art80Model.expected f).adminDraftsPlan = .established ↔
      f.debtorSelfManagesAssetsAndBusiness = .negated) ∧
    ((art80Model.expected f).adminDraftsPlan = .negated ↔
      f.debtorSelfManagesAssetsAndBusiness = .established) := by
  simp only [art80Model, LegalModel.literal, factNot_eq_established_iff,
    factNot_eq_negated_iff, and_self]

/-- 第81条明列的重整计划草案七项必备内容。 -/
@[legal_model, legal_non_action] inductive Art81PlanContentItem where
  | businessOperatingPlan
  | claimClassification
  | claimAdjustmentPlan
  | claimRepaymentPlan
  | executionPeriod
  | supervisionPeriod
  | otherBeneficialReorganizationPlans
  deriving DecidableEq, Repr

/-- 第81条重整计划草案七项必备内容清单。 -/
@[legal_model] def art81PlanContents : LegalModel (List Art81PlanContentItem) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 81, "1"⟩,
      "重整计划草案应当包括下列内容：\n\n（一）债务人的经营方案；\n\n（二）债权分类；\n\n（三）债权调整方案；\n\n（四）债权受偿方案；\n\n（五）重整计划的执行期限；\n\n（六）重整计划执行的监督期限；\n\n（七）有利于债务人重整的其他方案。"⟩)
    "重整计划草案必须包含经营方案、债权分类、债权调整方案、债权受偿方案、执行期限、监督期限及有利于重整的其他方案七项内容。"
    "七项要素均须齐备方构成内容完整草案。"
    [.businessOperatingPlan, .claimClassification, .claimAdjustmentPlan,
     .claimRepaymentPlan, .executionPeriod, .supervisionPeriod,
     .otherBeneficialReorganizationPlans]

/-- 第81条七项内容原文词项映射。 -/
@[legal_model] def art81PlanContentsMapping : LegalModel.EnumerationMapping art81PlanContents :=
  art81PlanContents.mapAtoms [
    ("债务人的经营方案", .businessOperatingPlan),
    ("债权分类", .claimClassification),
    ("债权调整方案", .claimAdjustmentPlan),
    ("债权受偿方案", .claimRepaymentPlan),
    ("重整计划的执行期限", .executionPeriod),
    ("重整计划执行的监督期限", .supervisionPeriod),
    ("有利于债务人重整的其他方案", .otherBeneficialReorganizationPlans)
  ]

/-- 第81条草案必备内容核验事实输入。 -/
@[legal_model] structure Art81Facts where
  hasBusinessPlan : FactStatus
  hasClaimClassification : FactStatus
  hasClaimAdjustmentPlan : FactStatus
  hasClaimRepaymentPlan : FactStatus
  hasExecutionPeriod : FactStatus
  hasSupervisionPeriod : FactStatus
  hasOtherBeneficialPlans : FactStatus

/-- 第81条：重整计划草案七项必备内容完备性模型。 -/
@[legal_model] def art81Model : LegalModel (Art81Facts → FactStatus) :=
  LegalModel.literal
    art81PlanContents.reading.source
    "重整计划草案仅在同时包含第81条规定的全部七项内容时满足法定内容完备性要求。"
    "缺任一项即不完备；未查明项保持未决。"
    (fun f => FactStatus.all [
      f.hasBusinessPlan, f.hasClaimClassification, f.hasClaimAdjustmentPlan,
      f.hasClaimRepaymentPlan, f.hasExecutionPeriod, f.hasSupervisionPeriod,
      f.hasOtherBeneficialPlans
    ])
    (externalFacts := ["草案是否包含七项法定必备内容。"])

/-- 第81条全称成立与否定充要定理。 -/
theorem art81_plan_contents_complete_iff (f : Art81Facts) :
    (art81Model.expected f = .established ↔
      f.hasBusinessPlan = .established ∧ f.hasClaimClassification = .established ∧
      f.hasClaimAdjustmentPlan = .established ∧ f.hasClaimRepaymentPlan = .established ∧
      f.hasExecutionPeriod = .established ∧ f.hasSupervisionPeriod = .established ∧
      f.hasOtherBeneficialPlans = .established) ∧
    (art81Model.expected f = .negated ↔
      f.hasBusinessPlan = .negated ∨ f.hasClaimClassification = .negated ∨
      f.hasClaimAdjustmentPlan = .negated ∨ f.hasClaimRepaymentPlan = .negated ∨
      f.hasExecutionPeriod = .negated ∨ f.hasSupervisionPeriod = .negated ∨
      f.hasOtherBeneficialPlans = .negated) := by
  simp only [art81Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factEst_eq_neg, and_true, or_false, and_self]

/-- 第82条第1款明列的四类法定债权表决组。 -/
@[legal_model, legal_non_action] inductive Art82VotingClass where
  | securedClaimsOnSpecificProperty
  | employeeWagesAndPersonalAccountSocialInsurance
  | taxClaims
  | ordinaryClaims
  deriving DecidableEq, Repr

/-- 第82条第1款四类债权表决组清单。 -/
@[legal_model] def art82VotingClasses : LegalModel (List Art82VotingClass) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 82, "1"⟩,
      "下列各类债权的债权人参加讨论重整计划草案的债权人会议，依照下列债权分类，分组对重整计划草案进行表决：\n\n（一）对债务人的特定财产享有担保权的债权；\n\n（二）债务人所欠职工的工资和医疗、伤残补助、抚恤费用，所欠的应当划入职工个人账户的基本养老保险、基本医疗保险费用，以及法律、行政法规规定应当支付给职工的补偿金；\n\n（三）债务人所欠税款；\n\n（四）普通债权。"⟩)
    "讨论重整计划草案的债权人会议依担保债权、职工债权、税款债权、普通债权四类分组表决；法院必要时可在普通债权组内设小额债权组。"
    "非第2项所列的其他社会保险费用依第83条不得减免且不参加表决。"
    [.securedClaimsOnSpecificProperty, .employeeWagesAndPersonalAccountSocialInsurance,
     .taxClaims, .ordinaryClaims]

/-- 第82条四类债权表决组原文词项映射。 -/
@[legal_model] def art82VotingClassesMapping : LegalModel.EnumerationMapping art82VotingClasses :=
  art82VotingClasses.mapAtoms [
    ("对债务人的特定财产享有担保权的债权", .securedClaimsOnSpecificProperty),
    ("债务人所欠职工的工资和医疗、伤残补助、抚恤费用，所欠的应当划入职工个人账户的基本养老保险、基本医疗保险费用，以及法律、行政法规规定应当支付给职工的补偿金", .employeeWagesAndPersonalAccountSocialInsurance),
    ("债务人所欠税款", .taxClaims),
    ("普通债权", .ordinaryClaims)
  ]

/-- 第82条分组表决与小额债权组事实输入。 -/
@[legal_model] structure Art82Facts where
  votingClass : Art82VotingClass
  courtDeemsSmallClaimSubgroupNecessary : FactStatus

/-- 第82条双轨输出：属于法定四类分组表决债权、可设小额债权组（限普通债权组且法院认为必要）。 -/
@[legal_model] structure Art82Result where
  participatesInGroupedVoting : FactStatus
  smallClaimSubgroupAllowed : FactStatus
  deriving DecidableEq, Repr

/-- 第82条：四类债权分组表决及法院必要时在普通债权组中设小额债权组。 -/
@[legal_model] def art82Model : LegalModel (Art82Facts → Art82Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 82, "2"⟩, "人民法院在必要时可以决定在普通债权组中设小额债权组对重整计划草案进行表决。"⟩)
    "四类法定债权人分别按对应类别分组表决；仅在普通债权组中且法院认为必要时，方可增设小额债权组进行表决。"
    "担保、职工、税款组不适用小额债权组拆分。"
    (fun f =>
      let isOrd := match f.votingClass with | .ordinaryClaims => FactStatus.established | _ => .negated
      { participatesInGroupedVoting := .established
        smallClaimSubgroupAllowed := isOrd.and f.courtDeemsSmallClaimSubgroupNecessary })
    (supporting := [.related art82VotingClasses.reading.source "第82条第1款四类债权表决组"])
    (externalFacts := ["债权所属法定类别、法院是否认为有必要设小额债权组。"])

/-- 第82条全称双轨成立与否定充要定理。 -/
theorem art82_voting_classes_and_small_claim_subgroup_iff (f : Art82Facts) :
    (art82Model.expected f).participatesInGroupedVoting = .established ∧
    ((art82Model.expected f).smallClaimSubgroupAllowed = .established ↔
      f.votingClass = .ordinaryClaims ∧ f.courtDeemsSmallClaimSubgroupNecessary = .established) ∧
    ((art82Model.expected f).smallClaimSubgroupAllowed = .negated ↔
      f.votingClass ≠ .ordinaryClaims ∨ f.courtDeemsSmallClaimSubgroupNecessary = .negated) := by
  rcases f with ⟨vc, nec⟩
  cases vc <;> cases nec <;> simp [art82Model, LegalModel.literal, FactStatus.and]

/-- 第83条其他社会保险费用不得减免且不参加表决事实输入。 -/
@[legal_model] structure Art83Facts where
  isNonArt82Item2SocialInsuranceClaim : FactStatus
  planReducesOrExemptsClaim : FactStatus

/-- 第83条双轨输出：重整计划减免条款违法、该项债权人不得参加表决。 -/
@[legal_model] structure Art83Result where
  reductionClauseProhibited : FactStatus
  excludedFromPlanVoting : FactStatus
  deriving DecidableEq, Repr

/-- 第83条：重整计划不得规定减免第82条第1款第2项以外的社会保险费用；该项债权人不参加草案表决。 -/
@[legal_model] def art83Model : LegalModel (Art83Facts → Art83Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 83, "1"⟩,
      "重整计划不得规定减免债务人欠缴的本法第八十二条第一款第二项规定以外的社会保险费用；该项费用的债权人不参加重整计划草案的表决。"⟩)
    "对非属第82条第1款第2项（职工个人账户基本养老医疗）的其他欠缴社会保险费用，重整计划严禁规定减免，且该债权人依法不参加重整计划草案表决。"
    "两项刚性规则均由该项社保债权属性直接触发。"
    (fun f =>
      { reductionClauseProhibited :=
          f.isNonArt82Item2SocialInsuranceClaim.and f.planReducesOrExemptsClaim
        excludedFromPlanVoting := f.isNonArt82Item2SocialInsuranceClaim })
    (externalFacts := ["是否属第82条第1款第2项以外的社会保险费用、重整计划是否规定减免。"])

/-- 第83条全称双轨成立与否定充要定理。 -/
theorem art83_social_insurance_protection_iff (f : Art83Facts) :
    ((art83Model.expected f).reductionClauseProhibited = .established ↔
      f.isNonArt82Item2SocialInsuranceClaim = .established ∧
      f.planReducesOrExemptsClaim = .established) ∧
    ((art83Model.expected f).reductionClauseProhibited = .negated ↔
      f.isNonArt82Item2SocialInsuranceClaim = .negated ∨
      f.planReducesOrExemptsClaim = .negated) ∧
    ((art83Model.expected f).excludedFromPlanVoting = .established ↔
      f.isNonArt82Item2SocialInsuranceClaim = .established) ∧
    ((art83Model.expected f).excludedFromPlanVoting = .negated ↔
      f.isNonArt82Item2SocialInsuranceClaim = .negated) := by
  simp only [art83Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-- 第84条30日召开表决会议与同组双重多数表决通过事实输入（精确整数与整数分交叉相乘）。 -/
@[legal_model] structure Art84Facts where
  planReceiptDate : Ymd
  votingMeetingDate : Ymd
  schedule : DaySchedule
  presentCreditorsInClass : Nat
  yesCreditorsInClass : Nat
  yesClaimAmountFen : Nat
  classTotalClaimAmountFen : Nat
  drafterExplainedAndAnswered : FactStatus

/-- 第84条三轨输出：30日内召开表决会议、该表决组通过草案（过半数且≥2/3债权额）、说明答询义务履行。 -/
@[legal_model] structure Art84Result where
  meetingWithinThirtyDays : FactStatus
  classPassedDraftPlan : FactStatus
  explanationDutyMet : FactStatus
  deriving DecidableEq, Repr

/-- 第84条：法院自收到草案起30日内召开会议；出席同一表决组债权人过半数同意且代表债权额占该组总额三分之二以上即为通过；制作方须说明答询。 -/
@[legal_model] def art84Model : LegalModel (Art84Facts → Art84Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 84, "2"⟩,
      "出席会议的同一表决组的债权人过半数同意重整计划草案，并且其所代表的债权额占该组债权总额的三分之二以上的，即为该组通过重整计划草案。"⟩)
    "法院须自收到草案起精确三十日内召开表决会议；表决组通过须同时满足出席人数严格过半（`present < 2 * yes` 且 `yes ≤ present`）及代表债权额占该组总额三分之二以上（`2 * totalFen ≤ 3 * yesFen` 且 `yesFen ≤ totalFen`），缺一或零分母/超界保留未决或否定。"
    "严格使用精确整数交叉相乘：半数相等（如2人中1人同意）不构成“过半数”；三分之二含本数。"
    (fun f =>
      let timely := withinPeriodExcludeStart f.planReceiptDate f.votingMeetingDate (.days 30) f.schedule
      let passed : FactStatus :=
        if f.presentCreditorsInClass = 0 ∨ f.classTotalClaimAmountFen = 0 ∨
           f.presentCreditorsInClass < f.yesCreditorsInClass ∨
           f.classTotalClaimAmountFen < f.yesClaimAmountFen then
          .undetermined
        else
          FactStatus.ofBool (decide (
            f.presentCreditorsInClass < 2 * f.yesCreditorsInClass ∧
            2 * f.classTotalClaimAmountFen ≤ 3 * f.yesClaimAmountFen))
      { meetingWithinThirtyDays := timely
        classPassedDraftPlan := passed
        explanationDutyMet := f.drafterExplainedAndAnswered })
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 84, "1"⟩, "人民法院应当自收到重整计划草案之日起三十日内召开债权人会议，对重整计划草案进行表决。"⟩)
        "第84条第1款三十日内召开表决会议",
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 84, "3"⟩, "债务人或者管理人应当向债权人会议就重整计划草案作出说明，并回答询问。"⟩)
        "第84条第3款说明并回答询问义务"
    ])
    (externalFacts := ["收到草案日、开会日、出席人数、同意人数、同意债权额（分）、该组总债权额（分）及说明答询情况。"])

/-- 第84条全称双重多数与三十日召开精确充要定理。 -/
theorem art84_class_double_majority_iff (f : Art84Facts) :
    (art84Model.expected f).meetingWithinThirtyDays =
      withinPeriodExcludeStart f.planReceiptDate f.votingMeetingDate (.days 30) f.schedule ∧
    ((art84Model.expected f).classPassedDraftPlan = .established ↔
      0 < f.presentCreditorsInClass ∧
      f.yesCreditorsInClass ≤ f.presentCreditorsInClass ∧
      0 < f.classTotalClaimAmountFen ∧
      f.yesClaimAmountFen ≤ f.classTotalClaimAmountFen ∧
      f.presentCreditorsInClass < 2 * f.yesCreditorsInClass ∧
      2 * f.classTotalClaimAmountFen ≤ 3 * f.yesClaimAmountFen) ∧
    ((art84Model.expected f).classPassedDraftPlan = .negated ↔
      0 < f.presentCreditorsInClass ∧
      f.yesCreditorsInClass ≤ f.presentCreditorsInClass ∧
      0 < f.classTotalClaimAmountFen ∧
      f.yesClaimAmountFen ≤ f.classTotalClaimAmountFen ∧
      (2 * f.yesCreditorsInClass ≤ f.presentCreditorsInClass ∨
       3 * f.yesClaimAmountFen < 2 * f.classTotalClaimAmountFen)) ∧
    (art84Model.expected f).explanationDutyMet = f.drafterExplainedAndAnswered := by
  refine ⟨rfl, ?_, ?_, rfl⟩
  · simp only [art84Model, LegalModel.literal]
    by_cases hbad :
        f.presentCreditorsInClass = 0 ∨ f.classTotalClaimAmountFen = 0 ∨
        f.presentCreditorsInClass < f.yesCreditorsInClass ∨
        f.classTotalClaimAmountFen < f.yesClaimAmountFen
    · simp [hbad]; omega
    · by_cases hpass :
          f.presentCreditorsInClass < 2 * f.yesCreditorsInClass ∧
          2 * f.classTotalClaimAmountFen ≤ 3 * f.yesClaimAmountFen <;>
        simp [hbad, hpass, FactStatus.ofBool] <;> omega
  · simp only [art84Model, LegalModel.literal]
    by_cases hbad :
        f.presentCreditorsInClass = 0 ∨ f.classTotalClaimAmountFen = 0 ∨
        f.presentCreditorsInClass < f.yesCreditorsInClass ∨
        f.classTotalClaimAmountFen < f.yesClaimAmountFen
    · simp [hbad]; omega
    · by_cases hpass :
          f.presentCreditorsInClass < 2 * f.yesCreditorsInClass ∧
          2 * f.classTotalClaimAmountFen ≤ 3 * f.yesClaimAmountFen <;>
        simp [hbad, hpass, FactStatus.ofBool] <;> omega

/-- 第84条过半数临界（4人中2人否、3人通）与三分之二一分钱临界见证。 -/
theorem art84_double_majority_and_thirty_day_boundaries :
    let base : Art84Facts :=
      { planReceiptDate := ⟨2024, 4, 1⟩
        votingMeetingDate := ⟨2024, 5, 1⟩
        schedule := calendarOnlySchedule
        presentCreditorsInClass := 4
        yesCreditorsInClass := 3
        yesClaimAmountFen := 200
        classTotalClaimAmountFen := 300
        drafterExplainedAndAnswered := .established }
    (art84Model.expected base).meetingWithinThirtyDays = .established ∧
    (art84Model.expected { base with votingMeetingDate := ⟨2024, 5, 2⟩ }).meetingWithinThirtyDays = .negated ∧
    (art84Model.expected base).classPassedDraftPlan = .established ∧
    (art84Model.expected { base with yesCreditorsInClass := 2 }).classPassedDraftPlan = .negated ∧
    (art84Model.expected { base with yesClaimAmountFen := 199 }).classPassedDraftPlan = .negated := by
  decide

/-- 第85条出资人列席及出资人权益调整设出资人组事实输入。 -/
@[legal_model] structure Art85Facts where
  isDebtorEquityHolderRep : FactStatus
  planAdjustsEquityHolderRights : FactStatus
  equityHolderClassEstablishedForVote : FactStatus

/-- 第85条三轨输出：出资人代表有权列席、必须设立出资人组、出资人组设置合规。 -/
@[legal_model] structure Art85Result where
  canAttendMeeting : FactStatus
  mustFormEquityHolderClass : FactStatus
  equityClassSetupCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第85条：出资人代表可列席会议；草案涉及出资人权益调整事项的，应当设出资人组表决。 -/
@[legal_model] def art85Model : LegalModel (Art85Facts → Art85Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 85, "2"⟩, "重整计划草案涉及出资人权益调整事项的，应当设出资人组，对该事项进行表决。"⟩)
    "债务人出资人代表享有列席重整计划草案债权人会议之权利；草案涉及出资人权益调整的，必须单设出资人组对该事项表决。"
    "不涉及出资人权益调整时不强制设立出资人组。"
    (fun f =>
      { canAttendMeeting := f.isDebtorEquityHolderRep
        mustFormEquityHolderClass := f.planAdjustsEquityHolderRights
        equityClassSetupCompliant :=
          f.planAdjustsEquityHolderRights.not.or f.equityHolderClassEstablishedForVote })
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 85, "1"⟩, "债务人的出资人代表可以列席讨论重整计划草案的债权人会议。"⟩)
        "第85条第1款出资人代表列席权"
    ])
    (externalFacts := ["是否债务人出资人代表、草案是否涉及出资人权益调整及是否设立出资人组表决。"])

/-- 第85条全称三轨成立与否定充要定理。 -/
theorem art85_equity_holder_class_iff (f : Art85Facts) :
    ((art85Model.expected f).canAttendMeeting = .established ↔
      f.isDebtorEquityHolderRep = .established) ∧
    ((art85Model.expected f).canAttendMeeting = .negated ↔
      f.isDebtorEquityHolderRep = .negated) ∧
    ((art85Model.expected f).mustFormEquityHolderClass = .established ↔
      f.planAdjustsEquityHolderRights = .established) ∧
    ((art85Model.expected f).mustFormEquityHolderClass = .negated ↔
      f.planAdjustsEquityHolderRights = .negated) ∧
    ((art85Model.expected f).equityClassSetupCompliant = .established ↔
      f.planAdjustsEquityHolderRights = .negated ∨
      f.equityHolderClassEstablishedForVote = .established) ∧
    ((art85Model.expected f).equityClassSetupCompliant = .negated ↔
      f.planAdjustsEquityHolderRights = .established ∧
      f.equityHolderClassEstablishedForVote = .negated) := by
  simp only [art85Model, LegalModel.literal, factOr_eq_established_iff, factOr_eq_negated_iff,
    factNot_eq_established_iff, factNot_eq_negated_iff, and_self]

/-- 第86条各表决组均通过、自通过起十日内提出申请与自法院收到申请起三十日内裁定批准事实输入。 -/
@[legal_model] structure Art86Facts where
  allVotingClassesPassed : FactStatus
  /-- 重整计划各表决组均通过之日（十日申请期限起算日）。 -/
  planPassedDate : Ymd
  /-- 债务人或者管理人向人民法院提出批准重整计划申请之日（十日申请期限终点）。 -/
  approvalApplicationSubmittedDate : Ymd
  /-- 人民法院收到批准重整计划申请之日（三十日裁定批准期间起算日；可与提出日相同或晚于提出日）。 -/
  courtReceivedApplicationDate : Ymd
  /-- 人民法院作出批准重整计划裁定之日（三十日裁定批准期间终点）。 -/
  courtApprovalRulingDate : Ymd
  schedule : DaySchedule
  courtFindsLawCompliant : FactStatus
  courtTerminatedAndAnnounced : FactStatus

/-- 第86条四轨输出：重整计划通过、10日内按期提出申请、自收件起30日内裁定批准、批准终止及公告全流程合规。 -/
@[legal_model] structure Art86Result where
  planAdopted : FactStatus
  applicationWithinTenDays : FactStatus
  courtRulingWithinThirtyDays : FactStatus
  approvalProcedureComplete : FactStatus
  deriving DecidableEq, Repr

/-- 第86条：各表决组均通过即通过；通过起十日内提出申请；法院审查合规的，自收到申请起三十日内裁定批准、终止重整程序并公告。 -/
@[legal_model] def art86Model : LegalModel (Art86Facts → Art86Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 86, "2"⟩,
      "自重整计划通过之日起十日内，债务人或者管理人应当向人民法院提出批准重整计划的申请。人民法院经审查认为符合本法规定的，应当自收到申请之日起三十日内裁定批准，终止重整程序，并予以公告。"⟩)
    "全部表决组均通过重整计划草案时计划通过；债务人或管理人须自通过起精确十日内提出申请（`planPassedDate → approvalApplicationSubmittedDate`）；法院审查合法须自收到申请起精确三十日内裁定批准、终止重整并公告（`courtReceivedApplicationDate → courtApprovalRulingDate`）。"
    "十日申请期以提出日检验、三十日裁定期以法院收件日起算，两项期间分别委托 `TimePeriod.computePeriodEnd` 独立计算，互不混用。"
    (fun f =>
      let appTimely :=
        withinPeriodExcludeStart f.planPassedDate f.approvalApplicationSubmittedDate (.days 10) f.schedule
      let ruleTimely :=
        withinPeriodExcludeStart f.courtReceivedApplicationDate f.courtApprovalRulingDate (.days 30) f.schedule
      { planAdopted := f.allVotingClassesPassed
        applicationWithinTenDays := appTimely
        courtRulingWithinThirtyDays := ruleTimely
        approvalProcedureComplete := FactStatus.all [
          f.allVotingClassesPassed,
          appTimely,
          f.courtFindsLawCompliant,
          ruleTimely,
          f.courtTerminatedAndAnnounced
        ] })
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 86, "1"⟩, "各表决组均通过重整计划草案时，重整计划即为通过。"⟩)
        "第86条第1款各表决组均通过即通过"
    ])
    (externalFacts := ["各表决组是否均通过、通过日、提出申请日、法院收到申请日、裁定批准日、合法性审查及终止公告情况。"])

/-- 第86条全称四轨成立与否定充要定理（独立刻画十日提出期、自法院收件日起三十日裁定期及其对全流程合规的影响）。 -/
theorem art86_plan_adoption_and_approval_iff (f : Art86Facts) :
    (art86Model.expected f).planAdopted = f.allVotingClassesPassed ∧
    (art86Model.expected f).applicationWithinTenDays =
      withinPeriodExcludeStart f.planPassedDate f.approvalApplicationSubmittedDate (.days 10) f.schedule ∧
    (art86Model.expected f).courtRulingWithinThirtyDays =
      withinPeriodExcludeStart f.courtReceivedApplicationDate f.courtApprovalRulingDate (.days 30) f.schedule ∧
    ((art86Model.expected f).approvalProcedureComplete = .established ↔
      f.allVotingClassesPassed = .established ∧
      withinPeriodExcludeStart f.planPassedDate f.approvalApplicationSubmittedDate (.days 10) f.schedule = .established ∧
      f.courtFindsLawCompliant = .established ∧
      withinPeriodExcludeStart f.courtReceivedApplicationDate f.courtApprovalRulingDate (.days 30) f.schedule = .established ∧
      f.courtTerminatedAndAnnounced = .established) ∧
    ((art86Model.expected f).approvalProcedureComplete = .negated ↔
      f.allVotingClassesPassed = .negated ∨
      withinPeriodExcludeStart f.planPassedDate f.approvalApplicationSubmittedDate (.days 10) f.schedule = .negated ∨
      f.courtFindsLawCompliant = .negated ∨
      withinPeriodExcludeStart f.courtReceivedApplicationDate f.courtApprovalRulingDate (.days 30) f.schedule = .negated ∨
      f.courtTerminatedAndAnnounced = .negated) := by
  simp only [art86Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factEst_eq_neg, and_true, or_false, and_self]

/-- 第86条十日提出申请与自法院收件日起三十日批准精确边界见证（涵盖同日收件与次日收件对照）。 -/
theorem art86_ten_and_thirty_day_boundaries :
    let sameDayReceipt : Art86Facts :=
      { allVotingClassesPassed := .established
        planPassedDate := ⟨2024, 6, 1⟩
        approvalApplicationSubmittedDate := ⟨2024, 6, 11⟩
        courtReceivedApplicationDate := ⟨2024, 6, 11⟩
        courtApprovalRulingDate := ⟨2024, 7, 11⟩
        schedule := calendarOnlySchedule
        courtFindsLawCompliant := .established
        courtTerminatedAndAnnounced := .established }
    let nextDayReceipt : Art86Facts :=
      { sameDayReceipt with
        courtReceivedApplicationDate := ⟨2024, 6, 12⟩
        courtApprovalRulingDate := ⟨2024, 7, 12⟩ }
    -- 同日收件：6月1日通过、6月11日提出且当日收件、7月11日裁定均合期；各自延后一日即逾期
    (art86Model.expected sameDayReceipt).applicationWithinTenDays = .established ∧
    (art86Model.expected sameDayReceipt).courtRulingWithinThirtyDays = .established ∧
    (art86Model.expected sameDayReceipt).approvalProcedureComplete = .established ∧
    (art86Model.expected { sameDayReceipt with approvalApplicationSubmittedDate := ⟨2024, 6, 12⟩ }).applicationWithinTenDays = .negated ∧
    (art86Model.expected { sameDayReceipt with approvalApplicationSubmittedDate := ⟨2024, 6, 12⟩ }).approvalProcedureComplete = .negated ∧
    (art86Model.expected { sameDayReceipt with courtApprovalRulingDate := ⟨2024, 7, 12⟩ }).courtRulingWithinThirtyDays = .negated ∧
    (art86Model.expected { sameDayReceipt with courtApprovalRulingDate := ⟨2024, 7, 12⟩ }).approvalProcedureComplete = .negated ∧
    -- 异日收件：6月11日提出、6月12日法院收件、7月12日裁定两项期间均合期且全流程成立；7月13日裁定始逾期
    (art86Model.expected nextDayReceipt).applicationWithinTenDays = .established ∧
    (art86Model.expected nextDayReceipt).courtRulingWithinThirtyDays = .established ∧
    (art86Model.expected nextDayReceipt).approvalProcedureComplete = .established ∧
    (art86Model.expected { nextDayReceipt with courtApprovalRulingDate := ⟨2024, 7, 13⟩ }).courtRulingWithinThirtyDays = .negated ∧
    (art86Model.expected { nextDayReceipt with courtApprovalRulingDate := ⟨2024, 7, 13⟩ }).approvalProcedureComplete = .negated ∧
    -- 6月12日始提出申请且当日收件、7月12日裁定：裁定期虽合期，但申请已逾十日、整体流程不合规
    (art86Model.expected { nextDayReceipt with approvalApplicationSubmittedDate := ⟨2024, 6, 12⟩ }).applicationWithinTenDays = .negated ∧
    (art86Model.expected { nextDayReceipt with approvalApplicationSubmittedDate := ⟨2024, 6, 12⟩ }).courtRulingWithinThirtyDays = .established ∧
    (art86Model.expected { nextDayReceipt with approvalApplicationSubmittedDate := ⟨2024, 6, 12⟩ }).approvalProcedureComplete = .negated := by
  decide

/-- 第87条协商再表决及六项强制批准（Cram-down）事实输入（第2项按职工债权组与税款债权组逐组独立表决/全额清偿；
第3款三十日期限自人民法院收到强制批准申请之日起算）。 -/
@[legal_model] structure Art87Facts where
  someClassFailedInitialVote : FactStatus
  negotiationDoesNotHarmOtherClasses : FactStatus
  dissentingClassRefusedOrFailedRevote : FactStatus
  securedClassPassed : FactStatus
  securedFullPayFairDelayNoSubstantialImpairment : FactStatus
  /-- 第82条第1款第2项职工债权表决组是否已通过重整计划草案。 -/
  employeeClassPassed : FactStatus
  /-- 第82条第1款第2项职工债权依重整计划草案是否将获得全额清偿。 -/
  employeeClaimsFullPayment : FactStatus
  /-- 第82条第1款第3项税款债权表决组是否已通过重整计划草案。 -/
  taxClassPassed : FactStatus
  /-- 第82条第1款第3项税款债权依重整计划草案是否将获得全额清偿。 -/
  taxClaimsFullPayment : FactStatus
  ordinaryClassPassed : FactStatus
  ordinaryPlanPayoutFen : Nat
  ordinaryLiquidationPayoutFen : Nat
  equityClassPassed : FactStatus
  equityAdjustmentFairAndJust : FactStatus
  fairWithinSameClassAndRespectsArt113 : FactStatus
  businessPlanFeasible : FactStatus
  /-- 人民法院收到债务人或者管理人依据第87条第2款提出强制批准申请之日（第87条第3款三十日裁定期间起算日）。 -/
  courtReceivedCramDownApplicationDate : Ymd
  /-- 人民法院作出强制批准裁定之日（第87条第3款三十日裁定期间终点）。 -/
  courtApprovalRulingDate : Ymd
  schedule : DaySchedule

/-- 第87条三轨输出：协商合法、满足六项强制批准法定条件、自法院收件起30日内强制批准程序合规。 -/
@[legal_model] structure Art87Result where
  negotiationLawful : FactStatus
  cramDownEligible : FactStatus
  cramDownRulingTimely : FactStatus
  deriving DecidableEq, Repr

/-- 第87条：未通过组协商再表决不损他组利益；拒再表决或再表决仍未通过且满足六项条件的，可申请法院自收到申请起30日内裁定强制批准。 -/
@[legal_model] def art87Model : LegalModel (Art87Facts → Art87Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 87, "2"⟩,
      "未通过重整计划草案的表决组拒绝再次表决或者再次表决仍未通过重整计划草案，但重整计划草案符合下列条件的，债务人或者管理人可以申请人民法院批准重整计划草案：\n\n（一）按照重整计划草案，本法第八十二条第一款第一项所列债权就该特定财产将获得全额清偿，其因延期清偿所受的损失将得到公平补偿，并且其担保权未受到实质性损害，或者该表决组已经通过重整计划草案；\n\n（二）按照重整计划草案，本法第八十二条第一款第二项、第三项所列债权将获得全额清偿，或者相应表决组已经通过重整计划草案；\n\n（三）按照重整计划草案，普通债权所获得的清偿比例，不低于其在重整计划草案被提请批准时依照破产清算程序所能获得的清偿比例，或者该表决组已经通过重整计划草案；\n\n（四）重整计划草案对出资人权益的调整公平、公正，或者出资人组已经通过重整计划草案；\n\n（五）重整计划草案公平对待同一表决组的成员，并且所规定的债权清偿顺序不违反本法第一百一十三条的规定；\n\n（六）债务人的经营方案具有可行性。"⟩)
    "部分表决组未通过草案时可协商再表决一次（不得损害其他表决组利益）；若拒绝再表决或再表决仍未通过，须同时满足全部六项强制批准实体要件（其中第2项依“相应表决组”对职工债权组与税款债权组分别判断“已通过或全额清偿”再合取，第3项为普通债权计划清偿额不低于同基数清算清偿额的精确整数分比较），法院审查符合的应自收到申请起精确三十日内裁定批准。"
    "六项条件严格合取，缺一不可；第2项按第82条第1款第2项（职工债权）与第3项（税款债权）逐组独立判断，允许两组分别满足“已通过”或“全额清偿”而互不捆绑；第3款三十日裁定期以法院收到强制批准申请之日（`courtReceivedCramDownApplicationDate`）起算。"
    (fun f =>
      let cond1 := f.securedClassPassed.or f.securedFullPayFairDelayNoSubstantialImpairment
      let cond2Employee := f.employeeClassPassed.or f.employeeClaimsFullPayment
      let cond2Tax := f.taxClassPassed.or f.taxClaimsFullPayment
      let cond2 := cond2Employee.and cond2Tax
      let ordBestInterest :=
        FactStatus.ofBool (decide (f.ordinaryLiquidationPayoutFen ≤ f.ordinaryPlanPayoutFen))
      let cond3 := f.ordinaryClassPassed.or ordBestInterest
      let cond4 := f.equityClassPassed.or f.equityAdjustmentFairAndJust
      let eligible := FactStatus.all [
        f.someClassFailedInitialVote,
        f.dissentingClassRefusedOrFailedRevote,
        cond1, cond2, cond3, cond4,
        f.fairWithinSameClassAndRespectsArt113,
        f.businessPlanFeasible
      ]
      let timely := withinPeriodExcludeStart f.courtReceivedCramDownApplicationDate
        f.courtApprovalRulingDate (.days 30) f.schedule
      { negotiationLawful := f.someClassFailedInitialVote.and f.negotiationDoesNotHarmOtherClasses
        cramDownEligible := eligible
        cramDownRulingTimely := eligible.and timely })
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 87, "1"⟩,
        "部分表决组未通过重整计划草案的，债务人或者管理人可以同未通过重整计划草案的表决组协商。该表决组可以在协商后再表决一次。双方协商的结果不得损害其他表决组的利益。"⟩)
        "第87条第1款协商再表决与不损他组底线",
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 87, "3"⟩,
        "人民法院经审查认为重整计划草案符合前款规定的，应当自收到申请之日起三十日内裁定批准，终止重整程序，并予以公告。"⟩)
        "第87条第3款自法院收到申请起三十日内裁定强制批准并公告"
    ])
    (externalFacts := ["未通过组与再表决结果、协商无损他组、六项强制批准要件（含职工债权组与税款债权组各自表决与全额清偿事实）、普通债权计划/清算受偿额（分）及法院收到强制批准申请日与裁定日。"])

/-- 第87条全称三轨及六项强制批准精确充要定理（第2项逐组独立刻画职工债权组与税款债权组）。 -/
theorem art87_cram_down_approval_iff (f : Art87Facts) :
    ((art87Model.expected f).negotiationLawful = .established ↔
      f.someClassFailedInitialVote = .established ∧
      f.negotiationDoesNotHarmOtherClasses = .established) ∧
    ((art87Model.expected f).negotiationLawful = .negated ↔
      f.someClassFailedInitialVote = .negated ∨
      f.negotiationDoesNotHarmOtherClasses = .negated) ∧
    ((art87Model.expected f).cramDownEligible = .established ↔
      f.someClassFailedInitialVote = .established ∧
      f.dissentingClassRefusedOrFailedRevote = .established ∧
      (f.securedClassPassed = .established ∨
        f.securedFullPayFairDelayNoSubstantialImpairment = .established) ∧
      (f.employeeClassPassed = .established ∨ f.employeeClaimsFullPayment = .established) ∧
      (f.taxClassPassed = .established ∨ f.taxClaimsFullPayment = .established) ∧
      (f.ordinaryClassPassed = .established ∨
        f.ordinaryLiquidationPayoutFen ≤ f.ordinaryPlanPayoutFen) ∧
      (f.equityClassPassed = .established ∨ f.equityAdjustmentFairAndJust = .established) ∧
      f.fairWithinSameClassAndRespectsArt113 = .established ∧
      f.businessPlanFeasible = .established) ∧
    ((art87Model.expected f).cramDownEligible = .negated ↔
      f.someClassFailedInitialVote = .negated ∨
      f.dissentingClassRefusedOrFailedRevote = .negated ∨
      (f.securedClassPassed = .negated ∧
        f.securedFullPayFairDelayNoSubstantialImpairment = .negated) ∨
      (f.employeeClassPassed = .negated ∧ f.employeeClaimsFullPayment = .negated) ∨
      (f.taxClassPassed = .negated ∧ f.taxClaimsFullPayment = .negated) ∨
      (f.ordinaryClassPassed = .negated ∧
        f.ordinaryPlanPayoutFen < f.ordinaryLiquidationPayoutFen) ∨
      (f.equityClassPassed = .negated ∧ f.equityAdjustmentFairAndJust = .negated) ∨
      f.fairWithinSameClassAndRespectsArt113 = .negated ∨
      f.businessPlanFeasible = .negated) ∧
    ((art87Model.expected f).cramDownRulingTimely = .established ↔
      (art87Model.expected f).cramDownEligible = .established ∧
      withinPeriodExcludeStart f.courtReceivedCramDownApplicationDate f.courtApprovalRulingDate (.days 30) f.schedule = .established) ∧
    ((art87Model.expected f).cramDownRulingTimely = .negated ↔
      (art87Model.expected f).cramDownEligible = .negated ∨
      withinPeriodExcludeStart f.courtReceivedCramDownApplicationDate f.courtApprovalRulingDate (.days 30) f.schedule = .negated) := by
  have h1 :
      FactStatus.ofBool (decide (f.ordinaryLiquidationPayoutFen ≤ f.ordinaryPlanPayoutFen)) = .established ↔
        f.ordinaryLiquidationPayoutFen ≤ f.ordinaryPlanPayoutFen := by
    by_cases h : f.ordinaryLiquidationPayoutFen ≤ f.ordinaryPlanPayoutFen <;> simp [FactStatus.ofBool, h]
  have h2 :
      FactStatus.ofBool (decide (f.ordinaryLiquidationPayoutFen ≤ f.ordinaryPlanPayoutFen)) = .negated ↔
        f.ordinaryPlanPayoutFen < f.ordinaryLiquidationPayoutFen := by
    by_cases h : f.ordinaryLiquidationPayoutFen ≤ f.ordinaryPlanPayoutFen <;>
      simp [FactStatus.ofBool, h] <;> omega
  simp only [art87Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff,
    factEst_eq_neg, and_true, or_false, h1, h2, and_assoc, or_assoc, and_self]

/-- 第87条普通债权最佳利益一分钱边界、职工/税款逐组独立判断与自法院收件起30日强制批准见证。 -/
theorem art87_best_interest_one_fen_and_thirty_day_boundaries :
    let base : Art87Facts :=
      { someClassFailedInitialVote := .established
        negotiationDoesNotHarmOtherClasses := .established
        dissentingClassRefusedOrFailedRevote := .established
        securedClassPassed := .established
        securedFullPayFairDelayNoSubstantialImpairment := .negated
        employeeClassPassed := .negated
        employeeClaimsFullPayment := .established
        taxClassPassed := .established
        taxClaimsFullPayment := .established
        ordinaryClassPassed := .negated
        ordinaryPlanPayoutFen := 3500000
        ordinaryLiquidationPayoutFen := 3500000
        equityClassPassed := .established
        equityAdjustmentFairAndJust := .negated
        fairWithinSameClassAndRespectsArt113 := .established
        businessPlanFeasible := .established
        courtReceivedCramDownApplicationDate := ⟨2024, 7, 1⟩
        courtApprovalRulingDate := ⟨2024, 7, 31⟩
        schedule := calendarOnlySchedule }
    -- 基准：职工组未通过但全额清偿、税款组已通过且全额清偿、普通债权恰等于清算受偿额、收件起第30日裁定
    (art87Model.expected base).cramDownEligible = .established ∧
    (art87Model.expected base).cramDownRulingTimely = .established ∧
    -- 第2项异轨满足：职工组未通过但全额，税款组已通过但未全额 → 逐组均满足，允许申请强制批准
    (art87Model.expected { base with taxClaimsFullPayment := .negated }).cramDownEligible = .established ∧
    -- 第2项对称异轨：职工组已通过但未全额，税款组未通过但全额 → 逐组均满足，允许申请强制批准
    (art87Model.expected { base with
      employeeClassPassed := .established, employeeClaimsFullPayment := .negated,
      taxClassPassed := .negated, taxClaimsFullPayment := .established }).cramDownEligible = .established ∧
    -- 第2项某组两项均否：税款组既未通过又未全额 → 拒绝强制批准
    (art87Model.expected { base with taxClassPassed := .negated, taxClaimsFullPayment := .negated }).cramDownEligible = .negated ∧
    -- 第2项某组已通过而清偿未知：税款组已通过、是否全额为未知 → 强克林析取仍为成立（不误判为未决）
    (art87Model.expected { base with taxClaimsFullPayment := .undetermined }).cramDownEligible = .established ∧
    -- 第2项某组未通过且清偿未知：税款组未通过、是否全额为未知 → 失败关闭保持未决
    (art87Model.expected { base with taxClassPassed := .negated, taxClaimsFullPayment := .undetermined }).cramDownEligible = .undetermined ∧
    -- 第3项一分钱最佳利益边界与第3款30日收件起算边界
    (art87Model.expected { base with ordinaryPlanPayoutFen := 3499999 }).cramDownEligible = .negated ∧
    (art87Model.expected { base with courtApprovalRulingDate := ⟨2024, 8, 1⟩ }).cramDownRulingTimely = .negated := by
  decide

/-- 第88条草案未通过且未强制批准或已通过未获批准应终止重整并宣告破产事实输入。 -/
@[legal_model] structure Art88Facts where
  draftPlanPassed : FactStatus
  approvedUnderArt87CramDown : FactStatus
  passedPlanApprovedByCourt : FactStatus

/-- 第88条：草案未通过且未依第87条获批，或已通过但未获法院批准的，应裁定终止重整并宣告破产。 -/
@[legal_model] def art88Model : LegalModel (Art88Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 88, "1"⟩,
      "重整计划草案未获得通过且未依照本法第八十七条的规定获得批准，或者已通过的重整计划未获得批准的，人民法院应当裁定终止重整程序，并宣告债务人破产。"⟩)
    "凡草案未获通过且未获第87条强制批准，或虽已通过但未获法院批准的，人民法院应当裁定终止重整程序并宣告债务人破产。"
    "两条失败路径择一成立即触发强制转破产清算。"
    (fun f =>
      (f.draftPlanPassed.not.and f.approvedUnderArt87CramDown.not).or
        (f.draftPlanPassed.and f.passedPlanApprovedByCourt.not))
    (externalFacts := ["草案是否获得通过、是否依第87条获得强制批准、已通过计划是否获法院批准。"])

/-- 第88条全称成立与否定充要定理。 -/
theorem art88_failed_plan_termination_iff (f : Art88Facts) :
    (art88Model.expected f = .established ↔
      (f.draftPlanPassed = .negated ∧ f.approvedUnderArt87CramDown = .negated) ∨
      (f.draftPlanPassed = .established ∧ f.passedPlanApprovedByCourt = .negated)) ∧
    (art88Model.expected f = .negated ↔
      (f.draftPlanPassed = .established ∨ f.approvedUnderArt87CramDown = .established) ∧
      (f.draftPlanPassed = .negated ∨ f.passedPlanApprovedByCourt = .established)) := by
  simp only [art88Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff,
    factNot_eq_established_iff, factNot_eq_negated_iff, and_self]

/-! ## 第三节 重整计划的执行（第89—92、94条；跳过主分支已覆盖的第93条） -/

/-- 第89条重整计划由债务人执行及管理人移交事实输入。 -/
@[legal_model] structure Art89Facts where
  courtApprovedPlan : FactStatus
  adminHadTakenOverAssetsAndBusiness : FactStatus

/-- 第89条双轨输出：由债务人负责执行重整计划、已接管管理人应当向债务人移交财产和营业事务。 -/
@[legal_model] structure Art89Result where
  debtorExecutesPlan : FactStatus
  adminMustHandOverToDebtor : FactStatus
  deriving DecidableEq, Repr

/-- 第89条：重整计划由债务人负责执行；法院裁定批准后，已接管管理人应当向债务人移交财产和营业事务。 -/
@[legal_model] def art89Model : LegalModel (Art89Facts → Art89Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 89, "2"⟩,
      "人民法院裁定批准重整计划后，已接管财产和营业事务的管理人应当向债务人移交财产和营业事务。"⟩)
    "法院裁定批准重整计划后，重整计划归债务人负责执行，此前已接管财产和营业事务的管理人必须向债务人移交。"
    "债务人此前已自行管理（未由管理人接管）时无移交义务。"
    (fun f =>
      { debtorExecutesPlan := f.courtApprovedPlan
        adminMustHandOverToDebtor := f.courtApprovedPlan.and f.adminHadTakenOverAssetsAndBusiness })
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 89, "1"⟩, "重整计划由债务人负责执行。"⟩) "第89条第1款债务人负责执行"
    ])
    (externalFacts := ["法院是否裁定批准重整计划、管理人此前是否已接管财产和营业事务。"])

/-- 第89条全称双轨成立与否定充要定理。 -/
theorem art89_plan_execution_and_handover_iff (f : Art89Facts) :
    ((art89Model.expected f).debtorExecutesPlan = .established ↔
      f.courtApprovedPlan = .established) ∧
    ((art89Model.expected f).debtorExecutesPlan = .negated ↔
      f.courtApprovedPlan = .negated) ∧
    ((art89Model.expected f).adminMustHandOverToDebtor = .established ↔
      f.courtApprovedPlan = .established ∧ f.adminHadTakenOverAssetsAndBusiness = .established) ∧
    ((art89Model.expected f).adminMustHandOverToDebtor = .negated ↔
      f.courtApprovedPlan = .negated ∨ f.adminHadTakenOverAssetsAndBusiness = .negated) := by
  simp only [art89Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-- 第90条管理人监督执行与债务人报告义务事实输入。 -/
@[legal_model] structure Art90Facts where
  courtApprovedPlan : FactStatus
  withinPlanSupervisionPeriod : FactStatus

/-- 第90条双轨输出：管理人履行监督职责、债务人负有执行与财务状况报告义务。 -/
@[legal_model] structure Art90Result where
  adminSupervisesExecution : FactStatus
  debtorMustReportExecutionAndFinances : FactStatus
  deriving DecidableEq, Repr

/-- 第90条：自批准重整计划起在监督期内由管理人监督执行，债务人向管理人报告执行情况和财务状况。 -/
@[legal_model] def art90Model : LegalModel (Art90Facts → Art90Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 90, "1"⟩, "自人民法院裁定批准重整计划之日起，在重整计划规定的监督期内，由管理人监督重整计划的执行。"⟩)
    "重整计划获批且处于规定监督期内，管理人依法监督计划执行，债务人对应负有向管理人报告执行情况与财务状况之法定义务。"
    "监督期届满后的终止与延长见第91条。"
    (fun f =>
      let active := f.courtApprovedPlan.and f.withinPlanSupervisionPeriod
      { adminSupervisesExecution := active
        debtorMustReportExecutionAndFinances := active })
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 90, "2"⟩, "在监督期内，债务人应当向管理人报告重整计划执行情况和债务人财务状况。"⟩)
        "第90条第2款债务人报告义务"
    ])
    (externalFacts := ["重整计划是否获法院批准、当前是否处于监督期内。"])

/-- 第90条全称双轨成立与否定充要定理。 -/
theorem art90_supervision_period_duties_iff (f : Art90Facts) :
    ((art90Model.expected f).adminSupervisesExecution = .established ↔
      f.courtApprovedPlan = .established ∧ f.withinPlanSupervisionPeriod = .established) ∧
    ((art90Model.expected f).adminSupervisesExecution = .negated ↔
      f.courtApprovedPlan = .negated ∨ f.withinPlanSupervisionPeriod = .negated) ∧
    ((art90Model.expected f).debtorMustReportExecutionAndFinances =
      (art90Model.expected f).adminSupervisesExecution) := by
  simp only [art90Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-- 第91条监督报告提交、监督职责终止、查阅权与监督期延长事实输入。 -/
@[legal_model] structure Art91Facts where
  supervisionPeriodExpired : FactStatus
  adminSubmittedSupervisionReport : FactStatus
  requesterIsPlanInterestedParty : FactStatus
  adminAppliedForExtension : FactStatus
  courtRuledExtension : FactStatus

/-- 第91条四轨输出：应提交监督报告、监督职责终止、利害关系人有权查阅、监督期限依法延长。 -/
@[legal_model] structure Art91Result where
  adminMustSubmitReport : FactStatus
  supervisionDutyTerminated : FactStatus
  interestedPartyCanInspectReport : FactStatus
  supervisionPeriodExtended : FactStatus
  deriving DecidableEq, Repr

/-- 第91条：监督期届满提交监督报告并自提交日起终止监督职责；利害关系人有权查阅；经管理人申请法院可裁定延长监督期。 -/
@[legal_model] def art91Model : LegalModel (Art91Facts → Art91Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 91, "1"⟩, "监督期届满时，管理人应当向人民法院提交监督报告。自监督报告提交之日起，管理人的监督职责终止。"⟩)
    "监督期届满时管理人须向法院提交监督报告，监督职责自提交监督报告之日起终止（未延长时）；已提交报告供重整计划利害关系人查阅；经管理人申请且法院裁定批准的，监督期限延长。"
    "未提交报告前监督职责不自动终止；延长监督期须同时满足管理人申请与法院裁定。"
    (fun f =>
      let extended := f.adminAppliedForExtension.and f.courtRuledExtension
      { adminMustSubmitReport := f.supervisionPeriodExpired.and extended.not
        supervisionDutyTerminated := f.adminSubmittedSupervisionReport.and extended.not
        interestedPartyCanInspectReport :=
          f.adminSubmittedSupervisionReport.and f.requesterIsPlanInterestedParty
        supervisionPeriodExtended := extended })
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 91, "2"⟩, "管理人向人民法院提交的监督报告，重整计划的利害关系人有权查阅。"⟩)
        "第91条第2款利害关系人查阅权",
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 91, "3"⟩, "经管理人申请，人民法院可以裁定延长重整计划执行的监督期限。"⟩)
        "第91条第3款裁定延长监督期限"
    ])
    (externalFacts := ["监督期是否届满、是否已提交报告、查阅人身份、是否申请并获裁定延长监督期。"])

/-- 第91条全称四轨成立与否定充要定理。 -/
theorem art91_supervision_report_and_extension_iff (f : Art91Facts) :
    ((art91Model.expected f).supervisionPeriodExtended = .established ↔
      f.adminAppliedForExtension = .established ∧ f.courtRuledExtension = .established) ∧
    ((art91Model.expected f).supervisionPeriodExtended = .negated ↔
      f.adminAppliedForExtension = .negated ∨ f.courtRuledExtension = .negated) ∧
    ((art91Model.expected f).adminMustSubmitReport = .established ↔
      f.supervisionPeriodExpired = .established ∧
      (art91Model.expected f).supervisionPeriodExtended = .negated) ∧
    ((art91Model.expected f).adminMustSubmitReport = .negated ↔
      f.supervisionPeriodExpired = .negated ∨
      (art91Model.expected f).supervisionPeriodExtended = .established) ∧
    ((art91Model.expected f).supervisionDutyTerminated = .established ↔
      f.adminSubmittedSupervisionReport = .established ∧
      (art91Model.expected f).supervisionPeriodExtended = .negated) ∧
    ((art91Model.expected f).supervisionDutyTerminated = .negated ↔
      f.adminSubmittedSupervisionReport = .negated ∨
      (art91Model.expected f).supervisionPeriodExtended = .established) ∧
    ((art91Model.expected f).interestedPartyCanInspectReport = .established ↔
      f.adminSubmittedSupervisionReport = .established ∧
      f.requesterIsPlanInterestedParty = .established) ∧
    ((art91Model.expected f).interestedPartyCanInspectReport = .negated ↔
      f.adminSubmittedSupervisionReport = .negated ∨
      f.requesterIsPlanInterestedParty = .negated) := by
  simp only [art91Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factNot_eq_established_iff, factNot_eq_negated_iff, and_self]

/-- 第92条重整计划约束力、未申报债权执行后清偿与保证人连带债务人责任不受影响事实输入。 -/
@[legal_model] structure Art92Facts where
  planApprovedByCourt : FactStatus
  creditorLawfullyFiledClaim : FactStatus
  planExecutionCompleted : FactStatus
  hasGuarantorOrJointDebtor : FactStatus

/-- 第92条四轨输出：对债务人及全体债权人有约束力、未申报债权人在执行期不得行权、执行完毕后可按同类条件受偿、对保证人及连带债务人权利不受影响。 -/
@[legal_model] structure Art92Result where
  bindingOnDebtorAndAllCreditors : FactStatus
  unfiledCreditorBarredDuringExecution : FactStatus
  unfiledCreditorCanClaimAfterCompletion : FactStatus
  rightsAgainstGuarantorsUnaffected : FactStatus
  deriving DecidableEq, Repr

/-- 第92条：批准的重整计划约束债务人和全体债权人；未申报债权人在执行期间不得行权、执行完毕后按同类条件行权；对保证人和连带债务人权利不受影响。 -/
@[legal_model] def art92Model : LegalModel (Art92Facts → Art92Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 92, "2"⟩,
      "债权人未依照本法规定申报债权的，在重整计划执行期间不得行使权利；在重整计划执行完毕后，可以按照重整计划规定的同类债权的清偿条件行使权利。"⟩)
    "法院裁定批准的重整计划约束债务人与全体债权人；未依法申报的债权人在执行期间暂停行权、于执行完毕后按同类债权清偿条件行使权利；债权人对保证人和其他连带债务人的权利始终不受重整计划影响。"
    "严格区分执行期间与执行完毕后未申报债权的行权状态。"
    (fun f =>
      { bindingOnDebtorAndAllCreditors := f.planApprovedByCourt
        unfiledCreditorBarredDuringExecution := FactStatus.all [
          f.planApprovedByCourt,
          f.creditorLawfullyFiledClaim.not,
          f.planExecutionCompleted.not
        ]
        unfiledCreditorCanClaimAfterCompletion := FactStatus.all [
          f.planApprovedByCourt,
          f.creditorLawfullyFiledClaim.not,
          f.planExecutionCompleted
        ]
        rightsAgainstGuarantorsUnaffected :=
          f.planApprovedByCourt.and f.hasGuarantorOrJointDebtor })
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 92, "1"⟩, "经人民法院裁定批准的重整计划，对债务人和全体债权人均有约束力。"⟩)
        "第92条第1款普遍约束力",
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 92, "3"⟩, "债权人对债务人的保证人和其他连带债务人所享有的权利，不受重整计划的影响。"⟩)
        "第92条第3款对保证人及连带债务人权利不受影响"
    ])
    (externalFacts := ["重整计划是否获批、债权人是否依法申报、计划是否执行完毕及是否存在保证人或连带债务人。"])

/-- 第92条全称四轨成立与否定充要定理。 -/
theorem art92_plan_binding_effect_and_unfiled_claims_iff (f : Art92Facts) :
    ((art92Model.expected f).bindingOnDebtorAndAllCreditors = .established ↔
      f.planApprovedByCourt = .established) ∧
    ((art92Model.expected f).bindingOnDebtorAndAllCreditors = .negated ↔
      f.planApprovedByCourt = .negated) ∧
    ((art92Model.expected f).unfiledCreditorBarredDuringExecution = .established ↔
      f.planApprovedByCourt = .established ∧
      f.creditorLawfullyFiledClaim = .negated ∧
      f.planExecutionCompleted = .negated) ∧
    ((art92Model.expected f).unfiledCreditorBarredDuringExecution = .negated ↔
      f.planApprovedByCourt = .negated ∨
      f.creditorLawfullyFiledClaim = .established ∨
      f.planExecutionCompleted = .established) ∧
    ((art92Model.expected f).unfiledCreditorCanClaimAfterCompletion = .established ↔
      f.planApprovedByCourt = .established ∧
      f.creditorLawfullyFiledClaim = .negated ∧
      f.planExecutionCompleted = .established) ∧
    ((art92Model.expected f).unfiledCreditorCanClaimAfterCompletion = .negated ↔
      f.planApprovedByCourt = .negated ∨
      f.creditorLawfullyFiledClaim = .established ∨
      f.planExecutionCompleted = .negated) ∧
    ((art92Model.expected f).rightsAgainstGuarantorsUnaffected = .established ↔
      f.planApprovedByCourt = .established ∧ f.hasGuarantorOrJointDebtor = .established) ∧
    ((art92Model.expected f).rightsAgainstGuarantorsUnaffected = .negated ↔
      f.planApprovedByCourt = .negated ∨ f.hasGuarantorOrJointDebtor = .negated) := by
  simp only [art92Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factNot_eq_established_iff, factNot_eq_negated_iff,
    factEst_eq_neg, and_true, or_false, and_self]

/-- 第94条重整计划减免债务执行完毕免责事实输入。 -/
@[legal_model] structure Art94Facts where
  debtReducedOrExemptedByPlan : FactStatus
  planExecutionCompleted : FactStatus

/-- 第94条：按照重整计划减免的债务，自重整计划执行完毕时起，债务人不再承担清偿责任。 -/
@[legal_model] def art94Model : LegalModel (Art94Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 94, "1"⟩, "按照重整计划减免的债务，自重整计划执行完毕时起，债务人不再承担清偿责任。"⟩)
    "依重整计划减免部分的债务，仅在重整计划执行完毕时起债务人方免除清偿责任；执行完毕前不发生终局免责。"
    "未减免部分或执行未完毕时均不触发本条免责。"
    (fun f => f.debtReducedOrExemptedByPlan.and f.planExecutionCompleted)
    (externalFacts := ["债务是否属重整计划减免部分、重整计划是否已执行完毕。"])

/-- 第94条全称成立与否定充要定理。 -/
theorem art94_reorganization_discharge_iff (f : Art94Facts) :
    (art94Model.expected f = .established ↔
      f.debtReducedOrExemptedByPlan = .established ∧ f.planExecutionCompleted = .established) ∧
    (art94Model.expected f = .negated ↔
      f.debtReducedOrExemptedByPlan = .negated ∨ f.planExecutionCompleted = .negated) := by
  simp only [art94Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

end CnLaw.Semantics.CivilCommercial.EnterpriseBankruptcyDisjoint.Reorganization
