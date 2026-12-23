import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.CivilCommercial.Bankruptcy.GeneralAndAcceptance

/-!
# 《中华人民共和国企业破产法》第十一章法律责任与第十二章附则（第125—136条，全部12条）

- 官方法源：《中华人民共和国企业破产法》（2006年8月27日第十届全国人大常委会第二十三次会议通过，
  2007年6月1日起施行，`cn_03_020`）。
- 覆盖范围：
  - 第十一章 法律责任（第125—131条，共7条）；
  - 第十二章 附则（第132—136条，共5条）。
- 共计 12 条；第125条（终结起3年董监高任职禁令）委托 `CnLaw.Kernel.TimePeriod.computePeriodEnd` 精确公历运算；
  第132条精确锚定公布日 `2006-08-27` 与施行日 `2007-06-01` 边界并验证历史欠薪不足清偿部分优先于特定财产担保权受偿规则。
-/

namespace CnLaw.Semantics.CivilCommercial.EnterpriseBankruptcyDisjoint.LiabilityAndSupplementary

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.TimePeriod
open CnLaw.Semantics.CivilCommercial.EnterpriseBankruptcyDisjoint.GeneralAndAcceptance

/-! ## 第十一章 法律责任（第125—131条） -/

/-- 第125条董监高违反忠实勤勉义务致企业破产民事责任与三年任职禁止事实输入。 -/
@[legal_model] structure Art125Facts where
  isDirectorSupervisorOrSeniorOfficer : FactStatus
  breachedLoyaltyOrDiligenceDuty : FactStatus
  breachCausedEnterpriseBankruptcy : FactStatus
  procedureTerminationDate : Ymd
  appointmentCheckDate : Ymd
  schedule : DaySchedule

/-- 第125条三轨输出：依法承担民事责任、处于终结日起三年任职禁令窗口、当前禁止担任任何企业董监高。 -/
@[legal_model] structure Art125Result where
  civilLiabilityTriggered : FactStatus
  withinThreeYearBanWindow : FactStatus
  barredFromExecutiveOffice : FactStatus
  deriving DecidableEq, Repr

/-- 第125条：董监高违反忠实勤勉义务致所在企业破产的承担民事责任，且自破产程序终结日起三年内不得担任任何企业董监高。 -/
@[legal_model] def art125Model : LegalModel (Art125Facts → Art125Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 125, "1"⟩, "企业董事、监事或者高级管理人员违反忠实义务、勤勉义务，致使所在企业破产的，依法承担民事责任。"⟩)
    "企业董监高违反忠实或勤勉义务并致使所在企业破产的，依法承担民事责任，且自破产程序终结之日起精确公历三年内不得担任任何企业的董事、监事、高级管理人员。"
    "三年禁任期委托 `TimePeriod.computePeriodEnd (.years 3)` 精确计算，杜绝1095日近似。"
    (fun f =>
      let liable := FactStatus.all [
        f.isDirectorSupervisorOrSeniorOfficer,
        f.breachedLoyaltyOrDiligenceDuty,
        f.breachCausedEnterpriseBankruptcy
      ]
      let inThreeYears := withinPeriodExcludeStart f.procedureTerminationDate
        f.appointmentCheckDate (.years 3) f.schedule
      { civilLiabilityTriggered := liable
        withinThreeYearBanWindow := inThreeYears
        barredFromExecutiveOffice := liable.and inThreeYears })
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 125, "2"⟩, "有前款规定情形的人员，自破产程序终结之日起三年内不得担任任何企业的董事、监事、高级管理人员。"⟩)
        "第125条第2款三年任职禁令"
    ])
    (externalFacts := ["是否企业董监高、是否违反忠实勤勉义务致破产、程序终结日及拟任职核验日。"])

/-- 第125条全称三轨成立与否定充要定理。 -/
theorem art125_executive_liability_and_three_year_ban_iff (f : Art125Facts) :
    ((art125Model.expected f).civilLiabilityTriggered = .established ↔
      f.isDirectorSupervisorOrSeniorOfficer = .established ∧
      f.breachedLoyaltyOrDiligenceDuty = .established ∧
      f.breachCausedEnterpriseBankruptcy = .established) ∧
    ((art125Model.expected f).civilLiabilityTriggered = .negated ↔
      f.isDirectorSupervisorOrSeniorOfficer = .negated ∨
      f.breachedLoyaltyOrDiligenceDuty = .negated ∨
      f.breachCausedEnterpriseBankruptcy = .negated) ∧
    (art125Model.expected f).withinThreeYearBanWindow =
      withinPeriodExcludeStart f.procedureTerminationDate f.appointmentCheckDate (.years 3) f.schedule ∧
    ((art125Model.expected f).barredFromExecutiveOffice = .established ↔
      (art125Model.expected f).civilLiabilityTriggered = .established ∧
      (art125Model.expected f).withinThreeYearBanWindow = .established) ∧
    ((art125Model.expected f).barredFromExecutiveOffice = .negated ↔
      (art125Model.expected f).civilLiabilityTriggered = .negated ∨
      (art125Model.expected f).withinThreeYearBanWindow = .negated) := by
  simp only [art125Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factEst_eq_neg, and_true, or_false, and_self]

/-- 第125条三年任职禁令闰年精确边界见证：2024-02-29 终结，2027-02-28 仍在禁期内，2027-03-01 解除禁任。 -/
theorem art125_three_year_ban_boundaries :
    let base : Art125Facts :=
      { isDirectorSupervisorOrSeniorOfficer := .established
        breachedLoyaltyOrDiligenceDuty := .established
        breachCausedEnterpriseBankruptcy := .established
        procedureTerminationDate := ⟨2024, 2, 29⟩
        appointmentCheckDate := ⟨2027, 2, 28⟩
        schedule := calendarOnlySchedule }
    (art125Model.expected base).barredFromExecutiveOffice = .established ∧
    (art125Model.expected { base with appointmentCheckDate := ⟨2027, 3, 1⟩ }).barredFromExecutiveOffice = .negated := by
  decide

/-- 第126条拒不列席债权人会议与拒不陈述/虚假陈述处罚事实输入。 -/
@[legal_model] structure Art126Facts where
  isDebtorRelevantPersonnel : FactStatus
  obligatedToAttendMeeting : FactStatus
  summonedByCourt : FactStatus
  hasJustifiableReasonForAbsence : FactStatus
  refusedToAttendMeeting : FactStatus
  refusedToStateOrAnswer : FactStatus
  madeFalseStatementOrAnswer : FactStatus

/-- 第126条双轨输出：可拘传并处罚款（传唤无正当理由拒不列席）、可依法处以罚款（任一违规路径）。 -/
@[legal_model] structure Art126Result where
  compulsorySummonsAndFineEligible : FactStatus
  fineEligible : FactStatus
  deriving DecidableEq, Repr

/-- 第126条：有义务列席的有关人员经传唤无正当理由拒不列席的可拘传并罚款；拒不陈述回答或作虚假陈述回答的可处以罚款。 -/
@[legal_model] def art126Model : LegalModel (Art126Facts → Art126Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 126, "1"⟩,
      "有义务列席债权人会议的债务人的有关人员，经人民法院传唤，无正当理由拒不列席债权人会议的，人民法院可以拘传，并依法处以罚款。债务人的有关人员违反本法规定，拒不陈述、回答，或者作虚假陈述、回答的，人民法院可以依法处以罚款。"⟩)
    "经法院传唤且无正当理由拒不列席的债务人有关人员，法院可拘传并处罚款；拒不陈述回答或作虚假陈述回答的，法院可依法处以罚款（无拘传授权）。"
    "严格区分两句处罚种类差异：仅无正当理由拒不列席触发拘传权限。"
    (fun f =>
      let absentTrack := FactStatus.all [
        f.isDebtorRelevantPersonnel,
        f.obligatedToAttendMeeting,
        f.summonedByCourt,
        f.hasJustifiableReasonForAbsence.not,
        f.refusedToAttendMeeting
      ]
      let speechTrack := f.isDebtorRelevantPersonnel.and
        (f.refusedToStateOrAnswer.or f.madeFalseStatementOrAnswer)
      { compulsorySummonsAndFineEligible := absentTrack
        fineEligible := absentTrack.or speechTrack })
    (externalFacts := ["是否债务人有关人员、列席义务、法院传唤、正当理由及拒不列席/拒答/虚假陈述事实。"])

/-- 第126条全称双轨成立与否定充要定理。 -/
theorem art126_meeting_attendance_and_statement_sanction_iff (f : Art126Facts) :
    ((art126Model.expected f).compulsorySummonsAndFineEligible = .established ↔
      f.isDebtorRelevantPersonnel = .established ∧
      f.obligatedToAttendMeeting = .established ∧
      f.summonedByCourt = .established ∧
      f.hasJustifiableReasonForAbsence = .negated ∧
      f.refusedToAttendMeeting = .established) ∧
    ((art126Model.expected f).compulsorySummonsAndFineEligible = .negated ↔
      f.isDebtorRelevantPersonnel = .negated ∨
      f.obligatedToAttendMeeting = .negated ∨
      f.summonedByCourt = .negated ∨
      f.hasJustifiableReasonForAbsence = .established ∨
      f.refusedToAttendMeeting = .negated) ∧
    ((art126Model.expected f).fineEligible = .established ↔
      (art126Model.expected f).compulsorySummonsAndFineEligible = .established ∨
      (f.isDebtorRelevantPersonnel = .established ∧
        (f.refusedToStateOrAnswer = .established ∨ f.madeFalseStatementOrAnswer = .established))) ∧
    ((art126Model.expected f).fineEligible = .negated ↔
      (art126Model.expected f).compulsorySummonsAndFineEligible = .negated ∧
      (f.isDebtorRelevantPersonnel = .negated ∨
        (f.refusedToStateOrAnswer = .negated ∧ f.madeFalseStatementOrAnswer = .negated))) := by
  simp only [art126Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff,
    factNot_eq_established_iff, factNot_eq_negated_iff, factEst_eq_neg, and_true, or_false, and_self]

/-- 第127条拒不提交/虚假提交财产资料及拒不移交/伪造销毁证据罚款事实输入。 -/
@[legal_model] structure Art127Facts where
  refusedOrSubmittedFalseFinancialDocs : FactStatus
  refusedHandoverAssetsSealsBooksToAdmin : FactStatus
  forgedOrDestroyedEvidenceObscuringEstate : FactStatus
  targetIsDirectlyResponsiblePerson : FactStatus

/-- 第127条：债务人拒不提交或虚假提交财产资料、拒不向管理人移交资料或伪造销毁证据致财产不明的，法院可对直接责任人员罚款。 -/
@[legal_model] def art127Model : LegalModel (Art127Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 127, "1"⟩,
      "债务人违反本法规定，拒不向人民法院提交或者提交不真实的财产状况说明、债务清册、债权清册、有关财务会计报告以及职工工资的支付情况和社会保险费用的缴纳情况的，人民法院可以对直接责任人员依法处以罚款。"⟩)
    "债务人实施两款所列三类妨害查明财产状况行为之一的，法院可对直接责任人员依法处以罚款。"
    "处罚对象明确限定于直接责任人员。"
    (fun f =>
      (factAny [
        f.refusedOrSubmittedFalseFinancialDocs,
        f.refusedHandoverAssetsSealsBooksToAdmin,
        f.forgedOrDestroyedEvidenceObscuringEstate
      ]).and f.targetIsDirectlyResponsiblePerson)
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 127, "2"⟩,
        "债务人违反本法规定，拒不向管理人移交财产、印章和账簿、文书等资料的，或者伪造、销毁有关财产证据材料而使财产状况不明的，人民法院可以对直接责任人员依法处以罚款。"⟩)
        "第127条第2款拒不移交与伪造销毁证据罚款"
    ])
    (externalFacts := ["三类违反资料提交/移交/证据保全行为及被处罚人是否为直接责任人员。"])

/-- 第127条全称成立与否定充要定理。 -/
theorem art127_document_obstruction_fine_iff (f : Art127Facts) :
    (art127Model.expected f = .established ↔
      (f.refusedOrSubmittedFalseFinancialDocs = .established ∨
       f.refusedHandoverAssetsSealsBooksToAdmin = .established ∨
       f.forgedOrDestroyedEvidenceObscuringEstate = .established) ∧
      f.targetIsDirectlyResponsiblePerson = .established) ∧
    (art127Model.expected f = .negated ↔
      (f.refusedOrSubmittedFalseFinancialDocs = .negated ∧
       f.refusedHandoverAssetsSealsBooksToAdmin = .negated ∧
       f.forgedOrDestroyedEvidenceObscuringEstate = .negated) ∨
      f.targetIsDirectlyResponsiblePerson = .negated) := by
  simp only [art127Model, LegalModel.literal, factAny, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff,
    factNeg_eq_est, or_false, and_true, and_self]

/-- 第128条实施第31、32、33条行为损害债权人利益赔偿责任事实输入。 -/
@[legal_model] structure Art128Facts where
  committedArt31Or32Or33Act : FactStatus
  harmedCreditorInterests : FactStatus
  isLegalRepOrDirectlyResponsiblePerson : FactStatus

/-- 第128条：债务人有第31、32、33条行为损害债权人利益的，法定代表人和其他直接责任人员依法承担赔偿责任。 -/
@[legal_model] def art128Model : LegalModel (Art128Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 128, "1"⟩,
      "债务人有本法第三十一条、第三十二条、第三十三条规定的行为，损害债权人利益的，债务人的法定代表人和其他直接责任人员依法承担赔偿责任。"⟩)
    "债务人实施第31、32或33条诈害/偏颇/无效行为且实际损害债权人利益的，法定代表人和其他直接责任人员依法承担赔偿责任。"
    "须同时具备法定行为、损害结果及责任主体身份三要件。"
    (fun f => FactStatus.all [
      f.committedArt31Or32Or33Act,
      f.harmedCreditorInterests,
      f.isLegalRepOrDirectlyResponsiblePerson
    ])
    (externalFacts := ["是否实施第31/32/33条行为、是否损害债权人利益及主体是否为法定代表人或直接责任人员。"])

/-- 第128条全称成立与否定充要定理。 -/
theorem art128_fraudulent_act_compensation_liability_iff (f : Art128Facts) :
    (art128Model.expected f = .established ↔
      f.committedArt31Or32Or33Act = .established ∧
      f.harmedCreditorInterests = .established ∧
      f.isLegalRepOrDirectlyResponsiblePerson = .established) ∧
    (art128Model.expected f = .negated ↔
      f.committedArt31Or32Or33Act = .negated ∨
      f.harmedCreditorInterests = .negated ∨
      f.isLegalRepOrDirectlyResponsiblePerson = .negated) := by
  simp only [art128Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factEst_eq_neg, and_true, or_false, and_self]

/-- 第129条擅自离开住所地训诫拘留并处罚款事实输入。 -/
@[legal_model] structure Art129Facts where
  isDebtorRelevantPersonnel : FactStatus
  leftDomicileWithoutCourtPermission : FactStatus

/-- 第129条：债务人有关人员违反本法规定擅自离开住所地的，法院可以予以训诫、拘留，可以依法并处罚款。 -/
@[legal_model] def art129Model : LegalModel (Art129Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 129, "1"⟩, "债务人的有关人员违反本法规定，擅自离开住所地的，人民法院可以予以训诫、拘留，可以依法并处罚款。"⟩)
    "债务人有关人员未经法院许可擅自离开住所地的，触发训诫、拘留及依法并处罚款的强制措施权限。"
    "与第15条第1款第4项居住限制义务精确呼应。"
    (fun f => f.isDebtorRelevantPersonnel.and f.leftDomicileWithoutCourtPermission)
    (externalFacts := ["是否属债务人有关人员、是否未经法院许可擅自离开住所地。"])

/-- 第129条全称成立与否定充要定理。 -/
theorem art129_unauthorized_departure_sanction_iff (f : Art129Facts) :
    (art129Model.expected f = .established ↔
      f.isDebtorRelevantPersonnel = .established ∧
      f.leftDomicileWithoutCourtPermission = .established) ∧
    (art129Model.expected f = .negated ↔
      f.isDebtorRelevantPersonnel = .negated ∨
      f.leftDomicileWithoutCourtPermission = .negated) := by
  simp only [art129Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-- 第130条管理人违反勤勉忠实义务罚款与赔偿责任事实输入。 -/
@[legal_model] structure Art130Facts where
  adminBreachedDiligenceOrLoyalty : FactStatus
  causedLossToCreditorDebtorOrThirdParty : FactStatus

/-- 第130条双轨输出：法院可依法处以罚款、依法承担赔偿责任。 -/
@[legal_model] structure Art130Result where
  fineEligible : FactStatus
  compensationLiabilityTriggered : FactStatus
  deriving DecidableEq, Repr

/-- 第130条：管理人未依法勤勉尽责忠实履职的法院可处以罚款；给债权人、债务人或第三人造成损失的依法承担赔偿责任。 -/
@[legal_model] def art130Model : LegalModel (Art130Facts → Art130Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 130, "1"⟩,
      "管理人未依照本法规定勤勉尽责，忠实执行职务的，人民法院可以依法处以罚款；给债权人、债务人或者第三人造成损失的，依法承担赔偿责任。"⟩)
    "管理人违反勤勉尽责或忠实履职义务即触发法院罚款权限；进一步给债权人、债务人或第三人造成实际损失的，同时触发民事赔偿责任。"
    "罚款不以造成实际损失为前提，赔偿责任以实际损失为附加要件。"
    (fun f =>
      { fineEligible := f.adminBreachedDiligenceOrLoyalty
        compensationLiabilityTriggered :=
          f.adminBreachedDiligenceOrLoyalty.and f.causedLossToCreditorDebtorOrThirdParty })
    (externalFacts := ["管理人是否违反勤勉忠实义务、是否给债权人/债务人/第三人造成损失。"])

/-- 第130条全称双轨成立与否定充要定理。 -/
theorem art130_administrator_breach_liability_iff (f : Art130Facts) :
    ((art130Model.expected f).fineEligible = .established ↔
      f.adminBreachedDiligenceOrLoyalty = .established) ∧
    ((art130Model.expected f).fineEligible = .negated ↔
      f.adminBreachedDiligenceOrLoyalty = .negated) ∧
    ((art130Model.expected f).compensationLiabilityTriggered = .established ↔
      f.adminBreachedDiligenceOrLoyalty = .established ∧
      f.causedLossToCreditorDebtorOrThirdParty = .established) ∧
    ((art130Model.expected f).compensationLiabilityTriggered = .negated ↔
      f.adminBreachedDiligenceOrLoyalty = .negated ∨
      f.causedLossToCreditorDebtorOrThirdParty = .negated) := by
  simp only [art130Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-- 第131条违反本法构成犯罪追究刑事责任事实输入。 -/
@[legal_model] structure Art131Facts where
  violatedThisLaw : FactStatus
  constitutesCrimeUnderCriminalLaw : FactStatus

/-- 第131条：违反本法规定，构成犯罪的，依法追究刑事责任。 -/
@[legal_model] def art131Model : LegalModel (Art131Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 131, "1"⟩, "违反本法规定，构成犯罪的，依法追究刑事责任。"⟩)
    "违反本法规定且达到刑法规定犯罪构成标准的，依法追究刑事责任。"
    "具体罪名与量刑档次另依刑法分则妨害清算罪、虚假破产罪等条文核验。"
    (fun f => f.violatedThisLaw.and f.constitutesCrimeUnderCriminalLaw)
    (externalFacts := ["是否违反本法规定、是否符合刑法犯罪构成要件。"])

/-- 第131条全称成立与否定充要定理。 -/
theorem art131_criminal_liability_iff (f : Art131Facts) :
    (art131Model.expected f = .established ↔
      f.violatedThisLaw = .established ∧ f.constitutesCrimeUnderCriminalLaw = .established) ∧
    (art131Model.expected f = .negated ↔
      f.violatedThisLaw = .negated ∨ f.constitutesCrimeUnderCriminalLaw = .negated) := by
  simp only [art131Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-! ## 第十二章 附则（第132—136条） -/

/-- 本法公布之日（2006年8月27日）与施行之日（2007年6月1日）法定时间锚点。 -/
@[legal_auxiliary "企业破产法公布日（2006-08-27）法定锚点"]
def eblPromulgationDate : Ymd := ⟨2006, 8, 27⟩

/-- 本法施行之日（2007年6月1日）法定锚点。 -/
@[legal_auxiliary "企业破产法施行日（2007-06-01）法定锚点"]
def eblEffectiveDate : Ymd := ⟨2007, 6, 1⟩

/-- 第132条历史欠薪优先于特定财产担保权受偿事实输入（精确公历日期 + 整数分）。 -/
@[legal_model] structure Art132Facts where
  bankruptcyEffectiveCheckDate : Ymd
  wageArrearsIncurredDate : Ymd
  isStatutoryEmployeeClaim : FactStatus
  totalHistoricalEmployeeClaimFen : Nat
  paidUnderArt113Fen : Nat

/-- 第132条三轨输出：发生于本法施行后且欠薪形成于公布日（2006-08-27）前、第113条清偿不足余款（分）、优先于第109条特定财产担保权受偿。 -/
@[legal_model] structure Art132Result where
  temporalWindowMet : FactStatus
  unpaidShortfallFen : Nat
  superPriorityOverArt109Collateral : FactStatus
  deriving DecidableEq, Repr

/-- 第132条：本法施行后，本法公布之日前所欠法定职工债权依第113条清偿后不足部分，以第109条特定财产优先于担保权人受偿。 -/
@[legal_model] def art132Model : LegalModel (Art132Facts → Art132Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 132, "1"⟩,
      "本法施行后，破产人在本法公布之日前所欠职工的工资和医疗、伤残补助、抚恤费用，所欠的应当划入职工个人账户的基本养老保险、基本医疗保险费用，以及法律、行政法规规定应当支付给职工的补偿金，依照本法第一百一十三条的规定清偿后不足以清偿的部分，以本法第一百零九条规定的特定财产优先于对该特定财产享有担保权的权利人受偿。"⟩)
    "本法2007-06-01施行后，破产人于2006-08-27公布之日前所欠法定职工债权，经第113条清偿后仍有未受偿余额（`paidUnderArt113Fen < totalHistoricalEmployeeClaimFen`）的，就该余额以第109条特定财产优先于担保权人受偿。"
    "精确锚定 `2007-06-01 ≤ checkDate` 与 `wageArrearsIncurredDate < 2006-08-27` 两项历史时间界限。"
    (fun f =>
      let afterEff := optBoolToFact (ymdLe? eblEffectiveDate f.bankruptcyEffectiveCheckDate)
      let beforeProm := optBoolToFact (ymdLt? f.wageArrearsIncurredDate eblPromulgationDate)
      let window := afterEff.and beforeProm
      let shortfall := f.totalHistoricalEmployeeClaimFen - f.paidUnderArt113Fen
      let hasShortfall :=
        FactStatus.ofBool (decide (f.paidUnderArt113Fen < f.totalHistoricalEmployeeClaimFen))
      { temporalWindowMet := window
        unpaidShortfallFen := shortfall
        superPriorityOverArt109Collateral := FactStatus.all [
          window, f.isStatutoryEmployeeClaim, hasShortfall
        ] })
    (externalFacts := ["破产程序核验日、职工债权形成日、是否法定职工债权、历史欠薪总额（分）及第113条已清偿额（分）。"])

/-- 第132条全称三轨及历史欠薪超优先顺位完整充要定理。 -/
theorem art132_historical_employee_super_priority_iff (f : Art132Facts) :
    (art132Model.expected f).unpaidShortfallFen =
      f.totalHistoricalEmployeeClaimFen - f.paidUnderArt113Fen ∧
    ((art132Model.expected f).temporalWindowMet = .established ↔
      optBoolToFact (ymdLe? eblEffectiveDate f.bankruptcyEffectiveCheckDate) = .established ∧
      optBoolToFact (ymdLt? f.wageArrearsIncurredDate eblPromulgationDate) = .established) ∧
    ((art132Model.expected f).temporalWindowMet = .negated ↔
      optBoolToFact (ymdLe? eblEffectiveDate f.bankruptcyEffectiveCheckDate) = .negated ∨
      optBoolToFact (ymdLt? f.wageArrearsIncurredDate eblPromulgationDate) = .negated) ∧
    ((art132Model.expected f).superPriorityOverArt109Collateral = .established ↔
      (art132Model.expected f).temporalWindowMet = .established ∧
      f.isStatutoryEmployeeClaim = .established ∧
      f.paidUnderArt113Fen < f.totalHistoricalEmployeeClaimFen) ∧
    ((art132Model.expected f).superPriorityOverArt109Collateral = .negated ↔
      (art132Model.expected f).temporalWindowMet = .negated ∨
      f.isStatutoryEmployeeClaim = .negated ∨
      f.totalHistoricalEmployeeClaimFen ≤ f.paidUnderArt113Fen) := by
  have hltE : FactStatus.ofBool (decide (f.paidUnderArt113Fen < f.totalHistoricalEmployeeClaimFen)) = .established ↔
      f.paidUnderArt113Fen < f.totalHistoricalEmployeeClaimFen := by
    by_cases h : f.paidUnderArt113Fen < f.totalHistoricalEmployeeClaimFen <;> simp [FactStatus.ofBool, h]
  have hltN : FactStatus.ofBool (decide (f.paidUnderArt113Fen < f.totalHistoricalEmployeeClaimFen)) = .negated ↔
      f.totalHistoricalEmployeeClaimFen ≤ f.paidUnderArt113Fen := by
    by_cases h : f.paidUnderArt113Fen < f.totalHistoricalEmployeeClaimFen <;>
      simp [FactStatus.ofBool, h] <;> omega
  simp only [art132Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factEst_eq_neg, and_true, or_false, hltE, hltN, and_self]

/-- 第132条公布日（2006-08-27）与施行日（2007-06-01）精确一日边界见证。 -/
theorem art132_promulgation_and_effective_date_boundaries :
    let base : Art132Facts :=
      { bankruptcyEffectiveCheckDate := ⟨2007, 6, 1⟩
        wageArrearsIncurredDate := ⟨2006, 8, 26⟩
        isStatutoryEmployeeClaim := .established
        totalHistoricalEmployeeClaimFen := 500000
        paidUnderArt113Fen := 499999 }
    (art132Model.expected base).unpaidShortfallFen = 1 ∧
    (art132Model.expected base).superPriorityOverArt109Collateral = .established ∧
    (art132Model.expected { base with wageArrearsIncurredDate := ⟨2006, 8, 27⟩ }).superPriorityOverArt109Collateral = .negated ∧
    (art132Model.expected { base with bankruptcyEffectiveCheckDate := ⟨2007, 5, 31⟩ }).superPriorityOverArt109Collateral = .negated ∧
    (art132Model.expected { base with paidUnderArt113Fen := 500000 }).superPriorityOverArt109Collateral = .negated := by
  decide

/-- 第133条施行前国务院政策性国有企业破产特殊事宜事实输入。 -/
@[legal_model] structure Art133Facts where
  isStateOwnedEnterprise : FactStatus
  withinStateCouncilPreEffectivePeriodAndScope : FactStatus

/-- 第133条：在本法施行前国务院规定的期限和范围内的国有企业实施破产特殊事宜，按照国务院有关规定办理。 -/
@[legal_model] def art133Model : LegalModel (Art133Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 133, "1"⟩, "在本法施行前国务院规定的期限和范围内的国有企业实施破产的特殊事宜，按照国务院有关规定办理。"⟩)
    "仅对落入本法施行前国务院规定期限和范围内的政策性关闭破产国有企业，其特殊事宜适用国务院有关规定。"
    "超出该期限或范围的国有企业统一适用本法一般规定。"
    (fun f => f.isStateOwnedEnterprise.and f.withinStateCouncilPreEffectivePeriodAndScope)
    (externalFacts := ["是否为国有企业、是否落入施行前国务院规定的期限和范围。"])

/-- 第133条全称成立与否定充要定理。 -/
theorem art133_policy_soe_bankruptcy_exception_iff (f : Art133Facts) :
    (art133Model.expected f = .established ↔
      f.isStateOwnedEnterprise = .established ∧
      f.withinStateCouncilPreEffectivePeriodAndScope = .established) ∧
    (art133Model.expected f = .negated ↔
      f.isStateOwnedEnterprise = .negated ∨
      f.withinStateCouncilPreEffectivePeriodAndScope = .negated) := by
  simp only [art133Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-- 第134条金融机构破产申请权、接管托管期间申请中止诉讼执行及国务院实施办法事实输入。 -/
@[legal_model] structure Art134Facts where
  isFinancialInstitution : FactStatus
  hasArt2InsolvencyCondition : FactStatus
  regulatorImposedTakeoverOrTrusteeshipForMajorRisk : FactStatus
  institutionIsDefendantOrEnforcee : FactStatus

/-- 第134条三轨输出：国务院金融监管机构可申请重整或破产清算、可申请中止以该机构为被告或被执行人的诉讼执行、适用国务院制定实施办法。 -/
@[legal_model] structure Art134Result where
  regulatorCanApplyReorgOrLiquidation : FactStatus
  regulatorCanApplyStayOfProceedings : FactStatus
  stateCouncilImplementingRulesApplicable : FactStatus
  deriving DecidableEq, Repr

/-- 第134条：商行、券商、险企等金融机构具备第2条情形的，国务院金融监管机构可申请重整或破产清算；采取接管托管措施的可申请中止相关诉讼或执行；国务院可制定实施办法。 -/
@[legal_model] def art134Model : LegalModel (Art134Facts → Art134Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 134, "1"⟩,
      "商业银行、证券公司、保险公司等金融机构有本法第二条规定情形的，国务院金融监督管理机构可以向人民法院提出对该金融机构进行重整或者破产清算的申请。国务院金融监督管理机构依法对出现重大经营风险的金融机构采取接管、托管等措施的，可以向人民法院申请中止以该金融机构为被告或者被执行人的民事诉讼程序或者执行程序。"⟩)
    "金融机构具备第2条情形时，国务院金融监督管理机构有权向法院申请重整或破产清算；依法采取接管、托管等重大风险处置措施时，可申请中止以该机构为被告或被执行人的民事诉讼与执行程序；国务院可依法制定金融机构破产实施办法。"
    "两项监管机构申请权分别对应破产原因与重大风险接管托管两类前提。"
    (fun f =>
      { regulatorCanApplyReorgOrLiquidation :=
          f.isFinancialInstitution.and f.hasArt2InsolvencyCondition
        regulatorCanApplyStayOfProceedings := FactStatus.all [
          f.isFinancialInstitution,
          f.regulatorImposedTakeoverOrTrusteeshipForMajorRisk,
          f.institutionIsDefendantOrEnforcee
        ]
        stateCouncilImplementingRulesApplicable := f.isFinancialInstitution })
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 134, "2"⟩, "金融机构实施破产的，国务院可以依据本法和其他有关法律的规定制定实施办法。"⟩)
        "第134条第2款国务院金融机构破产实施办法授权"
    ])
    (externalFacts := ["是否商业银行/证券公司/保险公司等金融机构、第2条情形、是否采取接管托管措施及涉诉执行身份。"])

/-- 第134条全称三轨成立与否定充要定理。 -/
theorem art134_financial_institution_bankruptcy_iff (f : Art134Facts) :
    ((art134Model.expected f).regulatorCanApplyReorgOrLiquidation = .established ↔
      f.isFinancialInstitution = .established ∧ f.hasArt2InsolvencyCondition = .established) ∧
    ((art134Model.expected f).regulatorCanApplyReorgOrLiquidation = .negated ↔
      f.isFinancialInstitution = .negated ∨ f.hasArt2InsolvencyCondition = .negated) ∧
    ((art134Model.expected f).regulatorCanApplyStayOfProceedings = .established ↔
      f.isFinancialInstitution = .established ∧
      f.regulatorImposedTakeoverOrTrusteeshipForMajorRisk = .established ∧
      f.institutionIsDefendantOrEnforcee = .established) ∧
    ((art134Model.expected f).regulatorCanApplyStayOfProceedings = .negated ↔
      f.isFinancialInstitution = .negated ∨
      f.regulatorImposedTakeoverOrTrusteeshipForMajorRisk = .negated ∨
      f.institutionIsDefendantOrEnforcee = .negated) ∧
    (art134Model.expected f).stateCouncilImplementingRulesApplicable = f.isFinancialInstitution := by
  simp only [art134Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factEst_eq_neg, and_true, or_false, and_self]

/-- 第135条企业法人以外组织破产清算参照适用事实输入。 -/
@[legal_model] structure Art135Facts where
  isNonEnterpriseLegalPersonOrg : FactStatus
  otherLawProvidesLiquidation : FactStatus
  liquidationIsBankruptcyLiquidation : FactStatus

/-- 第135条：其他法律规定企业法人以外的组织的清算，属于破产清算的，参照适用本法规定的程序。 -/
@[legal_model] def art135Model : LegalModel (Art135Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 135, "1"⟩, "其他法律规定企业法人以外的组织的清算，属于破产清算的，参照适用本法规定的程序。"⟩)
    "企业法人以外的组织（如合伙企业、民办非企业单位等），须其他法律规定其清算且性质属于破产清算的，方参照适用本法规定程序。"
    "非破产清算（如一般解散清算）不适用本条参照规则。"
    (fun f => FactStatus.all [
      f.isNonEnterpriseLegalPersonOrg,
      f.otherLawProvidesLiquidation,
      f.liquidationIsBankruptcyLiquidation
    ])
    (externalFacts := ["是否企业法人以外组织、是否其他法律规定清算、是否属于破产清算。"])

/-- 第135条全称成立与否定充要定理。 -/
theorem art135_non_enterprise_org_reference_iff (f : Art135Facts) :
    (art135Model.expected f = .established ↔
      f.isNonEnterpriseLegalPersonOrg = .established ∧
      f.otherLawProvidesLiquidation = .established ∧
      f.liquidationIsBankruptcyLiquidation = .established) ∧
    (art135Model.expected f = .negated ↔
      f.isNonEnterpriseLegalPersonOrg = .negated ∨
      f.otherLawProvidesLiquidation = .negated ∨
      f.liquidationIsBankruptcyLiquidation = .negated) := by
  simp only [art135Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factEst_eq_neg, and_true, or_false, and_self]

/-- 第136条本法施行日（2007-06-01）与试行法同时废止事实输入。 -/
@[legal_model] structure Art136Facts where
  checkDate : Ymd

/-- 第136条双轨输出：本法已生效、1986年《企业破产法（试行）》已同时废止。 -/
@[legal_model] structure Art136Result where
  thisLawInForce : FactStatus
  trialLawRepealed : FactStatus
  deriving DecidableEq, Repr

/-- 第136条：本法自2007年6月1日起施行，《中华人民共和国企业破产法（试行）》同时废止。 -/
@[legal_model] def art136Model : LegalModel (Art136Facts → Art136Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 136, "1"⟩, "本法自2007年6月1日起施行，《中华人民共和国企业破产法（试行）》同时废止。"⟩)
    "本法自2007年6月1日（含当日）起正式施行，同时废止《中华人民共和国企业破产法（试行）》；无效日期保留未决。"
    "委托精确公历序数 `ymdLe? ⟨2007, 6, 1⟩ checkDate` 判定生效与废止时间分界。"
    (fun f =>
      let inForce := optBoolToFact (ymdLe? eblEffectiveDate f.checkDate)
      { thisLawInForce := inForce
        trialLawRepealed := inForce })
    (externalFacts := ["待核验行为或案件的公历适用日期。"])

/-- 第136条全称生效废止充要与一日边界定理。 -/
theorem art136_effective_date_and_repeal_iff (f : Art136Facts) :
    (art136Model.expected f).thisLawInForce =
      optBoolToFact (ymdLe? eblEffectiveDate f.checkDate) ∧
    (art136Model.expected f).trialLawRepealed = (art136Model.expected f).thisLawInForce ∧
    (art136Model.expected ⟨⟨2007, 5, 31⟩⟩).thisLawInForce = .negated ∧
    (art136Model.expected ⟨⟨2007, 6, 1⟩⟩).thisLawInForce = .established ∧
    (art136Model.expected ⟨⟨2007, 6, 1⟩⟩).trialLawRepealed = .established := by
  exact ⟨rfl, rfl, by decide, by decide, by decide⟩

end CnLaw.Semantics.CivilCommercial.EnterpriseBankruptcyDisjoint.LiabilityAndSupplementary
