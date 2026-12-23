import CnLaw.Semantics.CivilCommercial.Company.Part1Common

/-!
# 《中华人民共和国公司法》第二章公司登记（第 29–41 条）

正式法名：《中华人民共和国公司法》（2023 年 12 月 29 日第二次修订，2024 年 7 月 1 日施行，
法律编号 `cn_03_007`，版别键 `2023-12-29`）。

## 模块范围与阅读导航
本模块完整建模第二章公司登记全部 **13 条**（第 29–41 条）：
- 第 29–31 条：设立登记申请与前置批准、提交材料真实合法有效与一次性告知补正、分类准予/不予登记；
- 第 32–33 条：六项法定登记事项及国家企业信用信息公示系统公示、营业执照签发日即公司成立日、电子与纸质执照同等法律效力；
- 第 34–36 条：变更登记与未经登记不得对抗善意相对人、变更申请文件及**变更法定代表人由变更后法定代表人签署**（2023 年新规）、换发营业执照；
- 第 37–39 条：注销登记与公告终止、分公司登记领照、欺诈设立登记撤销；
- 第 40–41 条：公司四类法定公示事项及真实准确完整义务、登记便利化与国务院市场监督管理部门制定具体办法授权。
-/

namespace CnLaw.Semantics.CivilCommercial.CompanyLawGeneralAndGovernance.Registration
open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.LegalModel
open CnLaw.Semantics.CivilCommercial.CompanyLawGeneralAndGovernance

/-- 第 29 条：设立登记申请与法定前置批准义务。 -/
@[legal_model] structure Art29Facts where
  appliedForIncorporationRegistration : FactStatus
  requiresPreRegistrationApproval : FactStatus
  approvalObtainedBeforeRegistration : FactStatus

@[legal_model] def art29IncorporationApplication : LegalModel (Art29Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 29) "1" "设立公司，应当依法向公司登记机关申请设立登记。")
    "设立公司须向登记机关申请设立登记；凡法律、行政法规规定必须报经批准的，须在公司登记前办妥批准手续。"
    "未要求前置批准的普通公司直接满足前置条件。"
    (fun f =>
      f.appliedForIncorporationRegistration.and
        (fsImplies f.requiresPreRegistrationApproval f.approvalObtainedBeforeRegistration))
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 29) "2"
      "法律、行政法规规定设立公司必须报经批准的，应当在公司登记前依法办理批准手续。",
      .relatedProvision, "第 29 条第 2 款设定设立前置审批顺序要求。"⟩])
    (externalFacts := ["拟设立公司所属行业是否需前置许可及批文日期须核实。"])

theorem art29_incorporation_application_iff (f : Art29Facts) :
    (art29IncorporationApplication.expected f = .established ↔
      f.appliedForIncorporationRegistration = .established ∧
      (f.requiresPreRegistrationApproval = .negated ∨
        f.approvalObtainedBeforeRegistration = .established)) ∧
    (art29IncorporationApplication.expected f = .negated ↔
      f.appliedForIncorporationRegistration = .negated ∨
      (f.requiresPreRegistrationApproval = .established ∧
        f.approvalObtainedBeforeRegistration = .negated)) := by
  simp [art29IncorporationApplication, LegalModel.literal, fs_and_est, fs_and_neg,
    fs_implies_est, fs_implies_neg]

/-- 第 30 条：设立登记提交材料真实合法有效与不齐时一次性告知补正义务。 -/
@[legal_model] structure Art30Facts where
  submittedApplicationAndCharter : FactStatus
  materialsTrueLawfulValid : FactStatus
  materialsCompleteAndCompliant : FactStatus
  registryNotifiedAllCorrectionsOnce : FactStatus

@[legal_model] structure Art30Outcome where
  applicantSubmissionCompliant : FactStatus
  registryCorrectionNoticeCompliant : FactStatus

@[legal_model] def art30FilingMaterialsAndNotice : LegalModel (Art30Facts → Art30Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 30) "1"
      "申请设立公司，应当提交设立登记申请书、公司章程等文件，提交的相关材料应当真实、合法和有效。")
    "申请人须提交申请书、章程等且材料真实合法有效；材料不齐全或不符合法定形式的，登记机关须一次性告知需补正材料。"
    "将申请人义务与登记机关一次性告知义务分离建模，互不掩盖。"
    (fun f =>
      { applicantSubmissionCompliant := f.submittedApplicationAndCharter.and f.materialsTrueLawfulValid
        registryCorrectionNoticeCompliant :=
          fsImplies f.materialsCompleteAndCompliant.not f.registryNotifiedAllCorrectionsOnce })
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 30) "2"
      "申请材料不齐全或者不符合法定形式的，公司登记机关应当一次性告知需要补正的材料。",
      .relatedProvision, "第 30 条第 2 款要求登记机关一次性告知补正。"⟩])
    (externalFacts := ["申请材料真实性及登记机关补正通知记录须查验。"])

theorem art30_filing_materials_iff (f : Art30Facts) :
    ((art30FilingMaterialsAndNotice.expected f).applicantSubmissionCompliant = .established ↔
      f.submittedApplicationAndCharter = .established ∧ f.materialsTrueLawfulValid = .established) ∧
    ((art30FilingMaterialsAndNotice.expected f).applicantSubmissionCompliant = .negated ↔
      f.submittedApplicationAndCharter = .negated ∨ f.materialsTrueLawfulValid = .negated) ∧
    ((art30FilingMaterialsAndNotice.expected f).registryCorrectionNoticeCompliant = .established ↔
      f.materialsCompleteAndCompliant = .established ∨ f.registryNotifiedAllCorrectionsOnce = .established) ∧
    ((art30FilingMaterialsAndNotice.expected f).registryCorrectionNoticeCompliant = .negated ↔
      f.materialsCompleteAndCompliant = .negated ∧ f.registryNotifiedAllCorrectionsOnce = .negated) := by
  simp [art30FilingMaterialsAndNotice, LegalModel.literal, fs_and_est, fs_and_neg,
    fs_implies_est, fs_implies_neg, fs_not_est, fs_not_neg]

/-- 第 31 条：符合法定设立条件的分别登记为有限责任公司或股份有限公司，不符合的不得登记。 -/
@[legal_model] structure Art31Facts where
  meetsLlcConditions : FactStatus
  meetsJscConditions : FactStatus

@[legal_model] structure Art31Outcome where
  registerAsLlc : FactStatus
  registerAsJsc : FactStatus
  registrationProhibited : FactStatus

@[legal_model] def art31RegistrationDecision : LegalModel (Art31Facts → Art31Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 31) "1"
      "申请设立公司，符合本法规定的设立条件的，由公司登记机关分别登记为有限责任公司或者股份有限公司；不符合本法规定的设立条件的，不得登记为有限责任公司或者股份有限公司。")
    "符合有限公司或股份公司设立条件的分别予以登记；两者均不符合的，不得登记。"
    "两类条件均未查明时保持 .undetermined，不推定拒绝登记。"
    (fun f =>
      { registerAsLlc := f.meetsLlcConditions
        registerAsJsc := f.meetsJscConditions
        registrationProhibited := f.meetsLlcConditions.not.and f.meetsJscConditions.not })
    (externalFacts := ["是否符合第三章或第五章设立要件须逐项核定。"])

theorem art31_registration_decision_iff (f : Art31Facts) :
    ((art31RegistrationDecision.expected f).registerAsLlc = .established ↔
      f.meetsLlcConditions = .established) ∧
    ((art31RegistrationDecision.expected f).registerAsLlc = .negated ↔
      f.meetsLlcConditions = .negated) ∧
    ((art31RegistrationDecision.expected f).registerAsJsc = .established ↔
      f.meetsJscConditions = .established) ∧
    ((art31RegistrationDecision.expected f).registerAsJsc = .negated ↔
      f.meetsJscConditions = .negated) ∧
    ((art31RegistrationDecision.expected f).registrationProhibited = .established ↔
      f.meetsLlcConditions = .negated ∧ f.meetsJscConditions = .negated) ∧
    ((art31RegistrationDecision.expected f).registrationProhibited = .negated ↔
      f.meetsLlcConditions = .established ∨ f.meetsJscConditions = .established) := by
  simp [art31RegistrationDecision, LegalModel.literal, fs_and_est, fs_and_neg, fs_not_est, fs_not_neg]

/-- 第 32 条：六项法定公司登记事项及登记机关通过国家企业信用信息公示系统向社会公示义务。 -/
@[legal_model] structure Art32Facts where
  hasName : FactStatus
  hasDomicile : FactStatus
  hasRegisteredCapital : FactStatus
  hasBusinessScope : FactStatus
  hasLegalRepName : FactStatus
  hasShareholdersOrPromoters : FactStatus
  publishedByRegistry : FactStatus

@[legal_model] def art32RegistrationItemsAndPublicity : LegalModel (Art32Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 32) "1"
      "公司登记事项包括：\n（一）名称；\n（二）住所；\n（三）注册资本；\n（四）经营范围；\n（五）法定代表人的姓名；\n（六）有限责任公司股东、股份有限公司发起人的姓名或者名称。")
    "完整公司登记须涵盖名称、住所、注册资本、经营范围、法定代表人姓名及股东/发起人姓名名称六项，并由登记机关在国家企业信用信息公示系统公示。"
    "不涵盖无须登记的内部备案事项。"
    (fun f => FactStatus.all
      [f.hasName, f.hasDomicile, f.hasRegisteredCapital, f.hasBusinessScope,
       f.hasLegalRepName, f.hasShareholdersOrPromoters, f.publishedByRegistry])
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 32) "2"
      "公司登记机关应当将前款规定的公司登记事项通过国家企业信用信息公示系统向社会公示。",
      .relatedProvision, "第 32 条第 2 款规定登记机关的公示系统公开义务。"⟩])
    (externalFacts := ["六项登记记载与公示系统披露状态须查验登记底档。"])

theorem art32_registration_items_iff (f : Art32Facts) :
    (art32RegistrationItemsAndPublicity.expected f = .established ↔
      f.hasName = .established ∧ f.hasDomicile = .established ∧
      f.hasRegisteredCapital = .established ∧ f.hasBusinessScope = .established ∧
      f.hasLegalRepName = .established ∧ f.hasShareholdersOrPromoters = .established ∧
      f.publishedByRegistry = .established) ∧
    (art32RegistrationItemsAndPublicity.expected f = .negated ↔
      f.hasName = .negated ∨ f.hasDomicile = .negated ∨
      f.hasRegisteredCapital = .negated ∨ f.hasBusinessScope = .negated ∨
      f.hasLegalRepName = .negated ∨ f.hasShareholdersOrPromoters = .negated ∨
      f.publishedByRegistry = .negated) := by
  simp [art32RegistrationItemsAndPublicity, LegalModel.literal, FactStatus.all, fs_and_est, fs_and_neg]

/-- 第 33 条：营业执照签发日期为公司成立日期、执照载明事项及电子与纸质营业执照同等法律效力。 -/
@[legal_model] structure Art33Facts where
  licenseIssued : FactStatus
  licenseIssueDate : Ymd
  listsCoreFiveItems : FactStatus
  isElectronicLicense : FactStatus
  isPaperLicense : FactStatus

@[legal_model] structure Art33Outcome where
  establishmentDate? : Option Ymd
  licenseContentsCompliant : FactStatus
  hasFullLegalEffect : FactStatus

@[legal_model] def art33BusinessLicense : LegalModel (Art33Facts → Art33Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 33) "1"
      "依法设立的公司，由公司登记机关发给公司营业执照。公司营业执照签发日期为公司成立日期。")
    "营业执照签发日期（须为有效公历日期）即公司成立日期；执照须载明名称、住所、注册资本、经营范围、法定代表人姓名等事项；电子营业执照与纸质营业执照具有同等法律效力。"
    "签发日期非法时 `establishmentDate?` 失败关闭返回 `none`；电子与纸质执照无任何效力差等。"
    (fun f =>
      { establishmentDate? := if f.licenseIssueDate.valid then some f.licenseIssueDate else none
        licenseContentsCompliant := f.licenseIssued.and f.listsCoreFiveItems
        hasFullLegalEffect := f.licenseIssued.and (f.isElectronicLicense.or f.isPaperLicense) })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 33) "2"
        "公司营业执照应当载明公司的名称、住所、注册资本、经营范围、法定代表人姓名等事项。",
        .relatedProvision, "第 33 条第 2 款规定营业执照必备载明事项。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 33) "3"
        "公司登记机关可以发给电子营业执照。电子营业执照与纸质营业执照具有同等法律效力。",
        .relatedProvision, "第 33 条第 3 款确认电子与纸质营业执照同等效力。"⟩])
    (externalFacts := ["营业执照是否已签发、载明事项及载体类型须查验原件或官方电子证照。"])

theorem art33_business_license_iff (f : Art33Facts) :
    (art33BusinessLicense.expected f).establishmentDate? =
      (if f.licenseIssueDate.valid then some f.licenseIssueDate else none) ∧
    ((art33BusinessLicense.expected f).licenseContentsCompliant = .established ↔
      f.licenseIssued = .established ∧ f.listsCoreFiveItems = .established) ∧
    ((art33BusinessLicense.expected f).licenseContentsCompliant = .negated ↔
      f.licenseIssued = .negated ∨ f.listsCoreFiveItems = .negated) ∧
    ((art33BusinessLicense.expected f).hasFullLegalEffect = .established ↔
      f.licenseIssued = .established ∧ (f.isElectronicLicense = .established ∨ f.isPaperLicense = .established)) ∧
    ((art33BusinessLicense.expected f).hasFullLegalEffect = .negated ↔
      f.licenseIssued = .negated ∨ (f.isElectronicLicense = .negated ∧ f.isPaperLicense = .negated)) := by
  simp [art33BusinessLicense, LegalModel.literal, fs_and_est, fs_and_neg, fs_or_est, fs_or_neg]

/-- 第 34 条：登记事项变更须办理变更登记；未经登记或未经变更登记的，不得对抗善意相对人。 -/
@[legal_model] structure Art34Facts where
  registrationItemChanged : FactStatus
  changeRegistered : FactStatus
  counterpartyBonaFide : FactStatus

@[legal_model] structure Art34Outcome where
  registrationDutyFulfilled : FactStatus
  opposableToCounterparty : FactStatus

@[legal_model] def art34ChangeRegistrationAndOpposability : LegalModel (Art34Facts → Art34Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 34) "1" "公司登记事项发生变更的，应当依法办理变更登记。")
    "公司登记事项变更应当办理变更登记；未经登记或变更登记的事项，不得对抗善意相对人（对非善意相对人或已完成登记的事项可对抗）。"
    "严格区分登记对抗主义与内部效力生效，未经登记并不使变更决议本身无效。"
    (fun f =>
      { registrationDutyFulfilled := fsImplies f.registrationItemChanged f.changeRegistered
        opposableToCounterparty := f.changeRegistered.or f.counterpartyBonaFide.not })
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 34) "2" "公司登记事项未经登记或者未经变更登记，不得对抗善意相对人。",
      .relatedProvision, "第 34 条第 2 款确立登记对抗善意相对人规则。"⟩])
    (externalFacts := ["变更登记是否完成及交易相对人是否善意须依证据查明。"])

theorem art34_change_registration_iff (f : Art34Facts) :
    ((art34ChangeRegistrationAndOpposability.expected f).registrationDutyFulfilled = .established ↔
      f.registrationItemChanged = .negated ∨ f.changeRegistered = .established) ∧
    ((art34ChangeRegistrationAndOpposability.expected f).registrationDutyFulfilled = .negated ↔
      f.registrationItemChanged = .established ∧ f.changeRegistered = .negated) ∧
    ((art34ChangeRegistrationAndOpposability.expected f).opposableToCounterparty = .established ↔
      f.changeRegistered = .established ∨ f.counterpartyBonaFide = .negated) ∧
    ((art34ChangeRegistrationAndOpposability.expected f).opposableToCounterparty = .negated ↔
      f.changeRegistered = .negated ∧ f.counterpartyBonaFide = .established) := by
  simp [art34ChangeRegistrationAndOpposability, LegalModel.literal,
    fs_implies_est, fs_implies_neg, fs_or_est, fs_or_neg, fs_not_est, fs_not_neg]

/-- 第 35 条：变更登记申请文件；涉及修章的须提交修改后章程；**变更法定代表人的由变更后的法定代表人签署**。 -/
@[legal_model] structure Art35Facts where
  submittedLawfulResolution : FactStatus
  involvesCharterAmendment : FactStatus
  submittedAmendedCharter : FactStatus
  isLegalRepChange : FactStatus
  signedByCurrentLegalRep : FactStatus
  signedByNewLegalRep : FactStatus

@[legal_model] def art35ChangeFilingDocuments : LegalModel (Art35Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 35) "1"
      "公司申请变更登记，应当向公司登记机关提交公司法定代表人签署的变更登记申请书、依法作出的变更决议或者决定等文件。")
    "一般变更登记申请书由现任法定代表人签署，涉及修改章程的并提交修改后的章程；变更法定代表人时，由变更后的法定代表人签署申请书，彻底打破原法定代表人拒签僵局。"
    "当 `isLegalRepChange = .established` 时不再要求原法定代表人签字，仅核验变更后法定代表人签署。"
    (fun f => FactStatus.all
      [f.submittedLawfulResolution,
       fsImplies f.involvesCharterAmendment f.submittedAmendedCharter,
       fsImplies f.isLegalRepChange f.signedByNewLegalRep,
       fsImplies f.isLegalRepChange.not f.signedByCurrentLegalRep])
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 35) "2" "公司变更登记事项涉及修改公司章程的，应当提交修改后的公司章程。",
        .relatedProvision, "第 35 条第 2 款要求同步提交修订后章程。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 35) "3" "公司变更法定代表人的，变更登记申请书由变更后的法定代表人签署。",
        .relatedProvision, "第 35 条第 3 款确立变更法定代表人由新任签署规则。"⟩])
    (externalFacts := ["变更决议效力、章程修正案及申请书签字人身份须登记机关审查。"])

theorem art35_change_filing_iff (f : Art35Facts) :
    (art35ChangeFilingDocuments.expected f = .established ↔
      f.submittedLawfulResolution = .established ∧
      (f.involvesCharterAmendment = .negated ∨ f.submittedAmendedCharter = .established) ∧
      (f.isLegalRepChange = .negated ∨ f.signedByNewLegalRep = .established) ∧
      (f.isLegalRepChange = .established ∨ f.signedByCurrentLegalRep = .established)) ∧
    (art35ChangeFilingDocuments.expected f = .negated ↔
      f.submittedLawfulResolution = .negated ∨
      (f.involvesCharterAmendment = .established ∧ f.submittedAmendedCharter = .negated) ∨
      (f.isLegalRepChange = .established ∧ f.signedByNewLegalRep = .negated) ∨
      (f.isLegalRepChange = .negated ∧ f.signedByCurrentLegalRep = .negated)) := by
  simp [art35ChangeFilingDocuments, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_implies_est, fs_implies_neg, fs_not_est, fs_not_neg]

/-- 第 36 条：营业执照记载事项变更且已办妥变更登记的，登记机关须换发营业执照。 -/
@[legal_model] structure Art36Facts where
  licenseRecordedItemChanged : FactStatus
  changeRegistrationCompleted : FactStatus
  newLicenseIssued : FactStatus

@[legal_model] def art36LicenseReissue : LegalModel (Art36Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 36) "1"
      "公司营业执照记载的事项发生变更的，公司办理变更登记后，由公司登记机关换发营业执照。")
    "营业执照记载事项发生变更并完成变更登记后，登记机关应当换发营业执照。"
    "不涉及未记载于营业执照的股东名册变更。"
    (fun f => fsImplies (f.licenseRecordedItemChanged.and f.changeRegistrationCompleted) f.newLicenseIssued)
    (externalFacts := ["变更内容是否涉及营业执照载明字段及换照状态须核查。"])

theorem art36_license_reissue_iff (f : Art36Facts) :
    (art36LicenseReissue.expected f = .established ↔
      (f.licenseRecordedItemChanged = .negated ∨ f.changeRegistrationCompleted = .negated) ∨
      f.newLicenseIssued = .established) ∧
    (art36LicenseReissue.expected f = .negated ↔
      f.licenseRecordedItemChanged = .established ∧ f.changeRegistrationCompleted = .established ∧
      f.newLicenseIssued = .negated) := by
  simp [art36LicenseReissue, LegalModel.literal, fs_implies_est, fs_implies_neg,
    fs_and_est, fs_and_neg, and_assoc]

/-- 第 37 条：解散、破产或其他法定事由需终止公司的，须申请注销登记并由登记机关公告公司终止。 -/
@[legal_model] structure Art37Facts where
  dissolved : FactStatus
  declaredBankrupt : FactStatus
  otherStatutoryTerminationGround : FactStatus
  appliedForDeregistration : FactStatus
  registryAnnouncedTermination : FactStatus

@[legal_model] def art37Deregistration : LegalModel (Art37Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 37) "1"
      "公司因解散、被宣告破产或者其他法定事由需要终止的，应当依法向公司登记机关申请注销登记，由公司登记机关公告公司终止。")
    "具备解散、宣告破产或其他法定终止事由的，须履行申请注销登记与登记机关公告终止两项法定步骤。"
    "简易注销与强制注销特别程序另见第十二章第 240–241 条。"
    (fun f =>
      let ground := fsAny [f.dissolved, f.declaredBankrupt, f.otherStatutoryTerminationGround]
      fsImplies ground (f.appliedForDeregistration.and f.registryAnnouncedTermination))
    (externalFacts := ["终止事由、清算/破产终结裁定及注销公告须核查。"])

theorem art37_deregistration_iff (f : Art37Facts) :
    (art37Deregistration.expected f = .established ↔
      (f.dissolved = .negated ∧ f.declaredBankrupt = .negated ∧
        f.otherStatutoryTerminationGround = .negated) ∨
      (f.appliedForDeregistration = .established ∧ f.registryAnnouncedTermination = .established)) ∧
    (art37Deregistration.expected f = .negated ↔
      (f.dissolved = .established ∨ f.declaredBankrupt = .established ∨
        f.otherStatutoryTerminationGround = .established) ∧
      (f.appliedForDeregistration = .negated ∨ f.registryAnnouncedTermination = .negated)) := by
  simp [art37Deregistration, LegalModel.literal, fsAny,
    fs_implies_est, fs_implies_neg, fs_and_est, fs_and_neg, fs_or_est, fs_or_neg]

/-- 第 38 条：公司设立分公司应当向公司登记机关申请登记并领取营业执照。 -/
@[legal_model] structure Art38Facts where
  establishingBranch : FactStatus
  appliedForBranchRegistration : FactStatus
  obtainedBranchLicense : FactStatus

@[legal_model] def art38BranchRegistration : LegalModel (Art38Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 38) "1" "公司设立分公司，应当向公司登记机关申请登记，领取营业执照。")
    "设立分公司须完成登记申请并领取分公司营业执照。"
    "分公司民事责任归属另见第 13 条第 2 款。"
    (fun f => fsImplies f.establishingBranch (f.appliedForBranchRegistration.and f.obtainedBranchLicense))
    (externalFacts := ["分公司登记及领照事实须查验登记信息。"])

theorem art38_branch_registration_iff (f : Art38Facts) :
    (art38BranchRegistration.expected f = .established ↔
      f.establishingBranch = .negated ∨
      (f.appliedForBranchRegistration = .established ∧ f.obtainedBranchLicense = .established)) ∧
    (art38BranchRegistration.expected f = .negated ↔
      f.establishingBranch = .established ∧
      (f.appliedForBranchRegistration = .negated ∨ f.obtainedBranchLicense = .negated)) := by
  simp [art38BranchRegistration, LegalModel.literal, fs_implies_est, fs_implies_neg, fs_and_est, fs_and_neg]

/-- 第 39 条：虚报注册资本、提交虚假材料或采取其他欺诈手段隐瞒重要事实取得设立登记的，登记机关应当依法撤销。 -/
@[legal_model] structure Art39Facts where
  falseRegisteredCapital : FactStatus
  submittedFalseMaterials : FactStatus
  otherFraudConcealingMaterialFacts : FactStatus
  registrationObtainedByAct : FactStatus

@[legal_model] def art39FraudulentRegistrationRevocation : LegalModel (Art39Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 39) "1"
      "虚报注册资本、提交虚假材料或者采取其他欺诈手段隐瞒重要事实取得公司设立登记的，公司登记机关应当依照法律、行政法规的规定予以撤销。")
    "具备虚报注册资本、提交虚假材料或其他欺诈隐瞒重要事实之一并据此取得设立登记的，登记机关负有依法撤销登记义务。"
    "行政处罚数额与直接责任人限制另适用第十四章第 250 条及市场主体登记管理条例。"
    (fun f =>
      (fsAny [f.falseRegisteredCapital, f.submittedFalseMaterials, f.otherFraudConcealingMaterialFacts]).and
        f.registrationObtainedByAct)
    (externalFacts := ["欺诈手段与取得设立登记之间的因果关系须由登记机关调查查明。"])

theorem art39_fraud_revocation_iff (f : Art39Facts) :
    (art39FraudulentRegistrationRevocation.expected f = .established ↔
      (f.falseRegisteredCapital = .established ∨ f.submittedFalseMaterials = .established ∨
        f.otherFraudConcealingMaterialFacts = .established) ∧
      f.registrationObtainedByAct = .established) ∧
    (art39FraudulentRegistrationRevocation.expected f = .negated ↔
      (f.falseRegisteredCapital = .negated ∧ f.submittedFalseMaterials = .negated ∧
        f.otherFraudConcealingMaterialFacts = .negated) ∨
      f.registrationObtainedByAct = .negated) := by
  simp [art39FraudulentRegistrationRevocation, LegalModel.literal, fsAny,
    fs_and_est, fs_and_neg, fs_or_est, fs_or_neg]

/-- 第 40 条：公司通过国家企业信用信息公示系统公示四类事项并确保真实、准确、完整。 -/
@[legal_model] structure Art40Facts where
  disclosedCapitalAndShareInfo : FactStatus
  disclosedEquityChangeInfo : FactStatus
  disclosedAdminLicenses : FactStatus
  disclosedOtherStatutoryInfo : FactStatus
  infoTrueAccurateComplete : FactStatus

@[legal_model] def art40EnterprisePublicity : LegalModel (Art40Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 40) "1"
      "公司应当按照规定通过国家企业信用信息公示系统公示下列事项：\n（一）有限责任公司股东认缴和实缴的出资额、出资方式和出资日期，股份有限公司发起人认购的股份数；\n（二）有限责任公司股东、股份有限公司发起人的股权、股份变更信息；\n（三）行政许可取得、变更、注销等信息；\n（四）法律、行政法规规定的其他信息。")
    "公司须通过国家企业信用信息公示系统公示四类法定信息，并确保公示信息真实、准确、完整。"
    "未按规定公示的行政责任另适用第十四章第 251 条。"
    (fun f => FactStatus.all
      [f.disclosedCapitalAndShareInfo, f.disclosedEquityChangeInfo,
       f.disclosedAdminLicenses, f.disclosedOtherStatutoryInfo, f.infoTrueAccurateComplete])
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 40) "2" "公司应当确保前款公示信息真实、准确、完整。",
      .relatedProvision, "第 40 条第 2 款要求公示信息真实、准确、完整。"⟩])
    (externalFacts := ["四类事项公示状态与内容真实性须比对公示系统与公司账册。"])

theorem art40_enterprise_publicity_iff (f : Art40Facts) :
    (art40EnterprisePublicity.expected f = .established ↔
      f.disclosedCapitalAndShareInfo = .established ∧ f.disclosedEquityChangeInfo = .established ∧
      f.disclosedAdminLicenses = .established ∧ f.disclosedOtherStatutoryInfo = .established ∧
      f.infoTrueAccurateComplete = .established) ∧
    (art40EnterprisePublicity.expected f = .negated ↔
      f.disclosedCapitalAndShareInfo = .negated ∨ f.disclosedEquityChangeInfo = .negated ∨
      f.disclosedAdminLicenses = .negated ∨ f.disclosedOtherStatutoryInfo = .negated ∨
      f.infoTrueAccurateComplete = .negated) := by
  simp [art40EnterprisePublicity, LegalModel.literal, FactStatus.all, fs_and_est, fs_and_neg]

/-- 第 41 条：登记机关优化流程与网上办理义务，以及国务院市场监督管理部门制定具体办法授权。 -/
@[legal_model] structure Art41Facts where
  optimizesProcessAndEfficiency : FactStatus
  promotesOnlineConvenience : FactStatus
  ruleMadeBySamr : FactStatus
  conformsToCompanyLawAndStatutes : FactStatus

@[legal_model] structure Art41Outcome where
  registryServiceDutyCompliant : FactStatus
  implementingRulesAuthorized : FactStatus

@[legal_model] def art41DigitalServiceAndRulemaking : LegalModel (Art41Facts → Art41Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 41) "1"
      "公司登记机关应当优化公司登记办理流程，提高公司登记效率，加强信息化建设，推行网上办理等便捷方式，提升公司登记便利化水平。")
    "公司登记机关负有流程优化与推行网上办理义务；公司登记注册具体办法由国务院市场监督管理部门根据本法及有关法律、行政法规制定。"
    "将登记服务义务与部门规章制定权限分离建模。"
    (fun f =>
      { registryServiceDutyCompliant := f.optimizesProcessAndEfficiency.and f.promotesOnlineConvenience
        implementingRulesAuthorized := f.ruleMadeBySamr.and f.conformsToCompanyLawAndStatutes })
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 41) "2"
      "国务院市场监督管理部门根据本法和有关法律、行政法规的规定，制定公司登记注册的具体办法。",
      .relatedProvision, "第 41 条第 2 款明确国务院市场监督管理部门规章制定权。"⟩])
    (externalFacts := ["具体登记办法制定主体及与上位法一致性须依规范性文件核验。"])

theorem art41_digital_service_iff (f : Art41Facts) :
    ((art41DigitalServiceAndRulemaking.expected f).registryServiceDutyCompliant = .established ↔
      f.optimizesProcessAndEfficiency = .established ∧ f.promotesOnlineConvenience = .established) ∧
    ((art41DigitalServiceAndRulemaking.expected f).registryServiceDutyCompliant = .negated ↔
      f.optimizesProcessAndEfficiency = .negated ∨ f.promotesOnlineConvenience = .negated) ∧
    ((art41DigitalServiceAndRulemaking.expected f).implementingRulesAuthorized = .established ↔
      f.ruleMadeBySamr = .established ∧ f.conformsToCompanyLawAndStatutes = .established) ∧
    ((art41DigitalServiceAndRulemaking.expected f).implementingRulesAuthorized = .negated ↔
      f.ruleMadeBySamr = .negated ∨ f.conformsToCompanyLawAndStatutes = .negated) := by
  simp [art41DigitalServiceAndRulemaking, LegalModel.literal, fs_and_est, fs_and_neg]

end CnLaw.Semantics.CivilCommercial.CompanyLawGeneralAndGovernance.Registration
