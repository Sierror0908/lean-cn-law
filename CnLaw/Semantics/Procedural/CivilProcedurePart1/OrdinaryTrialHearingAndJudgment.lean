import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Procedural.CivilProcedurePart1.GeneralPrinciples

/-!
# 《中华人民共和国民事诉讼法》第十二章第三至五节：开庭审理、诉讼中止终结与判决裁定（第137—151、153—155条）

- 官方法源：《中华人民共和国民事诉讼法》（2023年修正，2024年1月1日施行，`cn_09_003`）。
- 覆盖范围：
  - 第三节 开庭审理（第137—151条）：公开审判原则及法定/依申请两层不公开例外、巡回审理、开庭三日前通知与公开公告、庭前查明与开场程序、法庭调查五顺序、当庭举新证/发问/重新鉴定勘验、合并审理、法庭辩论四顺序与最后意见征询、辩论终结调解与判决、原告缺席按撤诉/反诉缺席判决、被告缺席判决、撤诉裁定与不准撤诉缺席判决、四类延期开庭、法庭笔录五日阅读与不予补正记录在案、一律公开宣判与十日/立即发送判决书及离婚宣判特别告知；
  - 第四节 诉讼中止和终结（第153—154条；第152条六个月一审普通程序审限已由既有模块 `CivilProcedure.OrdinaryTrial` 覆盖，本文件不重复建模或登记）；
  - 第五节 判决和裁定（第155条）：判决书四项必备内容与审判人员/书记员署名及院印。
- 共计 18 条；第139条三日前通知、第150条五日笔录阅读与第151条十日发送判决书均复用 `CnLaw.TimePeriod.computePeriodEnd` 精确公历运算。
-/

namespace CnLaw.Semantics.Procedural.CivilProcedurePart1.OrdinaryTrialHearingAndJudgment

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.TimePeriod
open CnLaw.Semantics.Procedural.CivilProcedurePart1.GeneralPrinciples

/-! ## 第三节 开庭审理（第137—151条） -/

/-- 第137条核验输入：法定不公开三类事由与离婚/商业秘密依申请不公开。 -/
@[legal_model] structure Art137Facts where
  involvesStateSecret : FactStatus
  involvesPersonalPrivacy : FactStatus
  otherLawProvidesNonPublic : FactStatus
  isDivorceOrTradeSecretCase : FactStatus
  partyAppliedForClosedHearing : FactStatus

/-- 第137条三轨输出：法定应当不公开审理、依申请可以不公开审理、原则应当公开审理。 -/
@[legal_model] structure Art137Result where
  mandatoryClosedHearing : FactStatus
  discretionaryClosedOnApplication : FactStatus
  mustBePublicHearing : FactStatus
  deriving DecidableEq, Repr

/-- 第137条：民事案件以公开审理为原则，涉及国家秘密/个人隐私/法律另有规定法定不公开；离婚及商业秘密案件经当事人申请可不公开。 -/
@[legal_model] def art137Model : LegalModel (Art137Facts → Art137Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 137, "1"⟩,
      "人民法院审理民事案件，除涉及国家秘密、个人隐私或者法律另有规定的以外，应当公开进行。"⟩)
    "法定不公开三类事由直接排除公开审理；离婚或涉商业秘密案件须当事人申请才可决定不公开；不属法定不公开且未触发依申请不公开时应当公开审理。"
    "三个输出分量完整覆盖第137条第1款与第2款。"
    (fun f =>
      let mandatory := f.involvesStateSecret.or (f.involvesPersonalPrivacy.or f.otherLawProvidesNonPublic)
      let discretionary :=
        mandatory.not.and (f.isDivorceOrTradeSecretCase.and f.partyAppliedForClosedHearing)
      { mandatoryClosedHearing := mandatory
        discretionaryClosedOnApplication := discretionary
        mustBePublicHearing := mandatory.not.and (f.isDivorceOrTradeSecretCase.and f.partyAppliedForClosedHearing).not })
    (supporting := [.related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 137, "2"⟩,
      "离婚案件，涉及商业秘密的案件，当事人申请不公开审理的，可以不公开审理。"⟩)
      "第137条第2款离婚与商业秘密依申请不公开"])
    (externalFacts := ["是否涉国家秘密/个人隐私/其他法定不公开、是否属离婚或商业秘密案件及当事人是否申请不公开。"])

/-- 第137条全称三轨充要定理。 -/
theorem art137_open_trial_and_exceptions_iff (f : Art137Facts) :
    ((art137Model.expected f).mandatoryClosedHearing = .established ↔
      f.involvesStateSecret = .established ∨
      f.involvesPersonalPrivacy = .established ∨
      f.otherLawProvidesNonPublic = .established) ∧
    ((art137Model.expected f).mandatoryClosedHearing = .negated ↔
      f.involvesStateSecret = .negated ∧
      f.involvesPersonalPrivacy = .negated ∧
      f.otherLawProvidesNonPublic = .negated) ∧
    ((art137Model.expected f).discretionaryClosedOnApplication = .established ↔
      (f.involvesStateSecret = .negated ∧
        f.involvesPersonalPrivacy = .negated ∧
        f.otherLawProvidesNonPublic = .negated) ∧
      f.isDivorceOrTradeSecretCase = .established ∧
      f.partyAppliedForClosedHearing = .established) ∧
    ((art137Model.expected f).discretionaryClosedOnApplication = .negated ↔
      (f.involvesStateSecret = .established ∨
        f.involvesPersonalPrivacy = .established ∨
        f.otherLawProvidesNonPublic = .established) ∨
      f.isDivorceOrTradeSecretCase = .negated ∨
      f.partyAppliedForClosedHearing = .negated) ∧
    ((art137Model.expected f).mustBePublicHearing = .established ↔
      (f.involvesStateSecret = .negated ∧
        f.involvesPersonalPrivacy = .negated ∧
        f.otherLawProvidesNonPublic = .negated) ∧
      (f.isDivorceOrTradeSecretCase = .negated ∨ f.partyAppliedForClosedHearing = .negated)) ∧
    ((art137Model.expected f).mustBePublicHearing = .negated ↔
      (f.involvesStateSecret = .established ∨
        f.involvesPersonalPrivacy = .established ∨
        f.otherLawProvidesNonPublic = .established) ∨
      (f.isDivorceOrTradeSecretCase = .established ∧ f.partyAppliedForClosedHearing = .established)) := by
  simp only [art137Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff,
    factNot_eq_established_iff, factNot_eq_negated_iff, and_self]

/-- 第138条核验输入：根据需要进行巡回审理、就地办案。 -/
@[legal_model] structure Art138Facts where
  isCivilTrial : FactStatus
  practicalNeedForCircuitTrial : FactStatus

/-- 第138条：人民法院审理民事案件，根据需要进行巡回审理，就地办案。 -/
@[legal_model] def art138Model : LegalModel (Art138Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 138, "1"⟩, "人民法院审理民事案件，根据需要进行巡回审理，就地办案。"⟩)
    "民事案件存在审理需要时，法院可以采用巡回审理、就地办案方式。"
    "属法院审判组织便民裁量权，不创设当事人单方强求巡回开庭之义务。"
    (fun f => f.isCivilTrial.and f.practicalNeedForCircuitTrial)
    (externalFacts := ["是否为民事审判案件、是否确有巡回审理与就地办案需要。"])

/-- 第138条全称充要定理。 -/
theorem art138_circuit_trial_iff (f : Art138Facts) :
    (art138Model.expected f = .established ↔
      f.isCivilTrial = .established ∧ f.practicalNeedForCircuitTrial = .established) ∧
    (art138Model.expected f = .negated ↔
      f.isCivilTrial = .negated ∨ f.practicalNeedForCircuitTrial = .negated) := by
  simp only [art138Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-- 第139条核验输入：开庭三日前通知当事人及其他诉讼参与人，公开审理并公告四项信息。 -/
@[legal_model] structure Art139Facts where
  noticeDate : Ymd
  hearingDate : Ymd
  schedule : DaySchedule
  partiesAndParticipantsNotified : FactStatus
  isPublicHearing : FactStatus
  publicAnnouncementContainsNameCauseTimePlace : FactStatus

/-- 第139条：开庭三日前通知（精确公历3日）且公开审理须公告当事人姓名、案由、开庭时间与地点。 -/
@[legal_model] def art139Model : LegalModel (Art139Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 139, "1"⟩,
      "人民法院审理民事案件，应当在开庭三日前通知当事人和其他诉讼参与人。公开审理的，应当公告当事人姓名、案由和开庭的时间、地点。"⟩)
    "开庭通知须至少在开庭日期三日以前送达（即通知日加 3 日 ≤ 开庭日），且公开审理的须同步公告当事人姓名、案由、开庭时间与地点。"
    "非公开审理不要求公开公告；日期无效时保留 `.undetermined`。"
    (fun f =>
      let threeDaysBefore :=
        match computePeriodEnd f.noticeDate (.days 3) .excludeStartDay .noRollover f.schedule with
        | .determined earliestHearing => optBoolToFact (ymdLe? earliestHearing f.hearingDate)
        | .unknown _ => .undetermined
      let announceOk := f.isPublicHearing.not.or f.publicAnnouncementContainsNameCauseTimePlace
      f.partiesAndParticipantsNotified.and (threeDaysBefore.and announceOk))
    (externalFacts := ["通知送达日、开庭日、是否通知全体应通知人、是否公开审理及公告是否完备。"])

/-- 第139条全称等式与三日前边界见证。 -/
theorem art139_pre_hearing_notice_iff (f : Art139Facts) :
    art139Model.expected f =
      (f.partiesAndParticipantsNotified.and
        ((match computePeriodEnd f.noticeDate (.days 3) .excludeStartDay .noRollover f.schedule with
          | .determined earliestHearing => optBoolToFact (ymdLe? earliestHearing f.hearingDate)
          | .unknown _ => .undetermined).and
          (f.isPublicHearing.not.or f.publicAnnouncementContainsNameCauseTimePlace))) := rfl

/-- 第139条三日前通知精确边界见证：2024-03-01 通知，2024-03-04 开庭合规、2024-03-03 提前不足3日违规。 -/
theorem art139_three_days_prior_boundaries :
    art139Model.expected
      ⟨⟨2024, 3, 1⟩, ⟨2024, 3, 4⟩, calendarOnlySchedule, .established, .established, .established⟩ = .established ∧
    art139Model.expected
      ⟨⟨2024, 3, 1⟩, ⟨2024, 3, 3⟩, calendarOnlySchedule, .established, .established, .established⟩ = .negated ∧
    art139Model.expected
      ⟨⟨2024, 3, 1⟩, ⟨2024, 3, 4⟩, calendarOnlySchedule, .established, .negated, .negated⟩ = .established := by
  decide

/-- 第140条核验输入：开庭前书记员核查与宣布纪律，及开庭时审判长/独任审判员五步开场。 -/
@[legal_model] structure Art140Facts where
  clerkVerifiedAttendanceAndAnnouncedDiscipline : FactStatus
  judgeVerifiedPartiesAndCause : FactStatus
  judgeAnnouncedPanelAndStaffNames : FactStatus
  judgeInformedRightsObligationsAndAskedRecusal : FactStatus

/-- 第140条：开庭前书记员程序与开庭时审判长/独任审判员开场程序完整合规性。 -/
@[legal_model] def art140Model : LegalModel (Art140Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 140, "2"⟩,
      "开庭审理时，由审判长或者独任审判员核对当事人，宣布案由，宣布审判人员、法官助理、书记员等的名单，告知当事人有关的诉讼权利义务，询问当事人是否提出回避申请。"⟩)
    "开庭审理序幕须依次完成书记员查明到庭与宣布纪律，及审判长或独任审判员核对当事人、宣布案由、宣布人员名单、告知诉讼权利义务并询问是否申请回避。"
    "四项开庭前与开场要点缺一即程序瑕疵。"
    (fun f =>
      f.clerkVerifiedAttendanceAndAnnouncedDiscipline.and
        (f.judgeVerifiedPartiesAndCause.and
          (f.judgeAnnouncedPanelAndStaffNames.and f.judgeInformedRightsObligationsAndAskedRecusal)))
    (supporting := [.related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 140, "1"⟩,
      "开庭审理前，书记员应当查明当事人和其他诉讼参与人是否到庭，宣布法庭纪律。"⟩)
      "第140条第1款书记员开庭前核查与宣布纪律"])
    (externalFacts := ["书记员核查及宣布纪律、审判长/独任审判员开场五项程序完成状态。"])

/-- 第140条全称充要定理。 -/
theorem art140_hearing_opening_procedure_iff (f : Art140Facts) :
    (art140Model.expected f = .established ↔
      f.clerkVerifiedAttendanceAndAnnouncedDiscipline = .established ∧
      f.judgeVerifiedPartiesAndCause = .established ∧
      f.judgeAnnouncedPanelAndStaffNames = .established ∧
      f.judgeInformedRightsObligationsAndAskedRecusal = .established) ∧
    (art140Model.expected f = .negated ↔
      f.clerkVerifiedAttendanceAndAnnouncedDiscipline = .negated ∨
      f.judgeVerifiedPartiesAndCause = .negated ∨
      f.judgeAnnouncedPanelAndStaffNames = .negated ∨
      f.judgeInformedRightsObligationsAndAskedRecusal = .negated) := by
  simp only [art140Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-- 第141条明列的法庭调查五步法定顺序。 -/
@[legal_model, legal_non_action] inductive Art141InvestigationStep where
  | partyStatements
  | witnessTestimonyAndAbsentTestimonyReadout
  | presentDocumentaryPhysicalAudiovisualElectronic
  | readoutAppraisalOpinions
  | readoutInspectionRecords
  deriving DecidableEq, Repr

/-- 第141条法庭调查五步法定顺序清单。 -/
@[legal_model] def art141Steps : LegalModel (List Art141InvestigationStep) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 141, "1"⟩,
      "法庭调查按照下列顺序进行：\n\n（一）当事人陈述；\n\n（二）告知证人的权利义务，证人作证，宣读未到庭的证人证言；\n\n（三）出示书证、物证、视听资料和电子数据；\n\n（四）宣读鉴定意见；\n\n（五）宣读勘验笔录。"⟩)
    "法庭调查按五项法定顺序展开，存在相应证据材料时均须按序完成调查。"
    "法定顺序以有序五元素列表精确锁定。"
    [.partyStatements, .witnessTestimonyAndAbsentTestimonyReadout,
      .presentDocumentaryPhysicalAudiovisualElectronic,
      .readoutAppraisalOpinions, .readoutInspectionRecords]

/-- 第141条法庭调查顺序原文词项映射。 -/
@[legal_model] def art141StepsMapping : LegalModel.EnumerationMapping art141Steps :=
  art141Steps.mapAtoms [
    ("当事人陈述", .partyStatements),
    ("告知证人的权利义务，证人作证，宣读未到庭的证人证言", .witnessTestimonyAndAbsentTestimonyReadout),
    ("出示书证、物证、视听资料和电子数据", .presentDocumentaryPhysicalAudiovisualElectronic),
    ("宣读鉴定意见", .readoutAppraisalOpinions),
    ("宣读勘验笔录", .readoutInspectionRecords)
  ]

/-- 第141条核验输入。 -/
@[legal_model] structure Art141Facts where
  stepCompletedOrInapplicable : Art141InvestigationStep → FactStatus
  statutorySequenceObserved : FactStatus

/-- 第141条：法庭调查按法定五步顺序完备进行。 -/
@[legal_model] def art141Model : LegalModel (Art141Facts → FactStatus) :=
  art141Steps.withExpected
    (fun f =>
      f.statutorySequenceObserved.and
        (FactStatus.all (art141Steps.expected.map f.stepCompletedOrInapplicable)))
    (conclusion := "须遵循法定先后顺序且五个调查环节均依法完成或确认本案无该类材料。")

/-- 第141条全称充要定理。 -/
theorem art141_court_investigation_order_iff (f : Art141Facts) :
    (art141Model.expected f = .established ↔
      f.statutorySequenceObserved = .established ∧
      ∀ s : Art141InvestigationStep, f.stepCompletedOrInapplicable s = .established) ∧
    (art141Model.expected f = .negated ↔
      f.statutorySequenceObserved = .negated ∨
      ∃ s : Art141InvestigationStep, f.stepCompletedOrInapplicable s = .negated) := by
  constructor
  · simp only [art141Model, LegalModel.withExpected, art141Steps, LegalModel.literal,
      FactStatus.and_eq_established_iff, factAll_eq_established_iff, List.mem_map,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun s => h2 _ ⟨s, by cases s <;> simp, rfl⟩⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rintro _ ⟨s, _, rfl⟩; exact h2 s⟩
  · simp only [art141Model, LegalModel.withExpected, art141Steps, LegalModel.literal,
      factAnd_eq_negated_iff, factAll_eq_negated_iff, List.mem_map,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h1 | ⟨_, ⟨s, _, rfl⟩, hs⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨s, hs⟩
    · rintro (h1 | ⟨s, hs⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨_, ⟨s, by cases s <;> simp, rfl⟩, hs⟩

/-- 第142条核验输入：当庭提出新证据、经法庭许可发问、申请重新调查鉴定勘验经法院准许。 -/
@[legal_model] structure Art142Facts where
  isPartyInCourt : FactStatus
  courtPermittedQuestioning : FactStatus
  partyRequestedReInvestigationAppraisalOrInspection : FactStatus
  courtApprovedReExamination : FactStatus

/-- 第142条三轨输出：可当庭提出新证据、可向证人/鉴定人/勘验人发问、经法院决定准许重新调查/鉴定/勘验。 -/
@[legal_model] structure Art142Result where
  mayPresentNewEvidenceInCourt : FactStatus
  mayQuestionWitnessAppraiserOrInspector : FactStatus
  reExaminationGranted : FactStatus
  deriving DecidableEq, Repr

/-- 第142条：当庭提出新证据权、经法庭许可发问权及重新调查/鉴定/勘验由法院决定。 -/
@[legal_model] def art142Model : LegalModel (Art142Facts → Art142Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 142, "1"⟩, "当事人在法庭上可以提出新的证据。"⟩)
    "当事人有权在法庭上提出新证据；向证人、鉴定人、勘验人发问须经法庭许可；重新调查、鉴定或勘验须经人民法院决定准许。"
    "三个输出分量分别对应第142条第1、2、3款。"
    (fun f =>
      { mayPresentNewEvidenceInCourt := f.isPartyInCourt
        mayQuestionWitnessAppraiserOrInspector := f.isPartyInCourt.and f.courtPermittedQuestioning
        reExaminationGranted :=
          f.isPartyInCourt.and
            (f.partyRequestedReInvestigationAppraisalOrInspection.and f.courtApprovedReExamination) })
    (supporting := [
      .related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 142, "2"⟩, "当事人经法庭许可，可以向证人、鉴定人、勘验人发问。"⟩)
        "第142条第2款经许可发问权",
      .related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 142, "3"⟩, "当事人要求重新进行调查、鉴定或者勘验的，是否准许，由人民法院决定。"⟩)
        "第142条第3款重新调查/鉴定/勘验决定权"
    ])
    (externalFacts := ["当事人身份、法庭发问许可、当事人重新调查鉴定勘验请求及法院准许决定。"])

/-- 第142条全称三轨充要定理。 -/
theorem art142_in_court_evidence_and_questioning_iff (f : Art142Facts) :
    ((art142Model.expected f).mayPresentNewEvidenceInCourt = .established ↔ f.isPartyInCourt = .established) ∧
    ((art142Model.expected f).mayPresentNewEvidenceInCourt = .negated ↔ f.isPartyInCourt = .negated) ∧
    ((art142Model.expected f).mayQuestionWitnessAppraiserOrInspector = .established ↔
      f.isPartyInCourt = .established ∧ f.courtPermittedQuestioning = .established) ∧
    ((art142Model.expected f).mayQuestionWitnessAppraiserOrInspector = .negated ↔
      f.isPartyInCourt = .negated ∨ f.courtPermittedQuestioning = .negated) ∧
    ((art142Model.expected f).reExaminationGranted = .established ↔
      f.isPartyInCourt = .established ∧
      f.partyRequestedReInvestigationAppraisalOrInspection = .established ∧
      f.courtApprovedReExamination = .established) ∧
    ((art142Model.expected f).reExaminationGranted = .negated ↔
      f.isPartyInCourt = .negated ∨
      f.partyRequestedReInvestigationAppraisalOrInspection = .negated ∨
      f.courtApprovedReExamination = .negated) := by
  simp only [art142Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-- 第143条核验输入：合并审理三类新增诉请。 -/
@[legal_model] structure Art143Facts where
  plaintiffAddedClaims : FactStatus
  defendantFiledCounterclaim : FactStatus
  thirdPartyFiledRelatedClaim : FactStatus

/-- 第143条：原告增加诉讼请求、被告提出反诉或第三人提出与本案有关的诉讼请求，可以合并审理。 -/
@[legal_model] def art143Model : LegalModel (Art143Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 143, "1"⟩,
      "原告增加诉讼请求，被告提出反诉，第三人提出与本案有关的诉讼请求，可以合并审理。"⟩)
    "三类与本案关联的新增请求任一提出时，即可触发合并审理权限。"
    "三项触发事由呈析取关系。"
    (fun f => f.plaintiffAddedClaims.or (f.defendantFiledCounterclaim.or f.thirdPartyFiledRelatedClaim))
    (externalFacts := ["原告是否增加诉讼请求、被告是否提出反诉、第三人是否提出与本案有关的诉讼请求。"])

/-- 第143条全称充要定理。 -/
theorem art143_consolidated_trial_iff (f : Art143Facts) :
    (art143Model.expected f = .established ↔
      f.plaintiffAddedClaims = .established ∨
      f.defendantFiledCounterclaim = .established ∨
      f.thirdPartyFiledRelatedClaim = .established) ∧
    (art143Model.expected f = .negated ↔
      f.plaintiffAddedClaims = .negated ∧
      f.defendantFiledCounterclaim = .negated ∧
      f.thirdPartyFiledRelatedClaim = .negated) := by
  simp only [art143Model, LegalModel.literal, factOr_eq_established_iff,
    factOr_eq_negated_iff, and_self]

/-- 第144条第1款明列的法庭辩论四步法定顺序。 -/
@[legal_model, legal_non_action] inductive Art144DebateStep where
  | plaintiffAndAgentSpeak
  | defendantAndAgentReply
  | thirdPartyAndAgentSpeakOrReply
  | mutualDebate
  deriving DecidableEq, Repr

/-- 第144条法庭辩论四步顺序清单。 -/
@[legal_model] def art144Steps : LegalModel (List Art144DebateStep) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 144, "1"⟩,
      "法庭辩论按照下列顺序进行：\n\n（一）原告及其诉讼代理人发言；\n\n（二）被告及其诉讼代理人答辩；\n\n（三）第三人及其诉讼代理人发言或者答辩；\n\n（四）互相辩论。"⟩)
    "法庭辩论按原告方发言、被告方答辩、第三人方发言或答辩、互相辩论四步顺序进行，终结后按原告、被告、第三人先后顺序征询各方最后意见。"
    "同时核验四步辩论顺序与第2款最后意见征询。"
    [.plaintiffAndAgentSpeak, .defendantAndAgentReply,
      .thirdPartyAndAgentSpeakOrReply, .mutualDebate]

/-- 第144条法庭辩论顺序原文词项映射。 -/
@[legal_model] def art144StepsMapping : LegalModel.EnumerationMapping art144Steps :=
  art144Steps.mapAtoms [
    ("原告及其诉讼代理人发言", .plaintiffAndAgentSpeak),
    ("被告及其诉讼代理人答辩", .defendantAndAgentReply),
    ("第三人及其诉讼代理人发言或者答辩", .thirdPartyAndAgentSpeakOrReply),
    ("互相辩论", .mutualDebate)
  ]

/-- 第144条核验输入。 -/
@[legal_model] structure Art144Facts where
  stepCompletedOrNoThirdParty : Art144DebateStep → FactStatus
  finalOpinionsSolicitedInStatutoryOrder : FactStatus

/-- 第144条：法庭辩论四步骤及辩论终结按原告/被告/第三人顺序征询最后意见合规性。 -/
@[legal_model] def art144Model : LegalModel (Art144Facts → FactStatus) :=
  art144Steps.withExpected
    (fun f =>
      (FactStatus.all (art144Steps.expected.map f.stepCompletedOrNoThirdParty)).and
        f.finalOpinionsSolicitedInStatutoryOrder)
    (conclusion := "法庭辩论须完整经过四项步骤且终结后按原告、被告、第三人先后顺序征询最后意见。")

/-- 第144条全称充要定理。 -/
theorem art144_court_debate_order_iff (f : Art144Facts) :
    (art144Model.expected f = .established ↔
      (∀ s : Art144DebateStep, f.stepCompletedOrNoThirdParty s = .established) ∧
      f.finalOpinionsSolicitedInStatutoryOrder = .established) ∧
    (art144Model.expected f = .negated ↔
      (∃ s : Art144DebateStep, f.stepCompletedOrNoThirdParty s = .negated) ∨
      f.finalOpinionsSolicitedInStatutoryOrder = .negated) := by
  constructor
  · simp only [art144Model, LegalModel.withExpected, art144Steps, LegalModel.literal,
      FactStatus.and_eq_established_iff, factAll_eq_established_iff, List.mem_map,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun s => h1 _ ⟨s, by cases s <;> simp, rfl⟩, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by rintro _ ⟨s, _, rfl⟩; exact h1 s, h2⟩
  · simp only [art144Model, LegalModel.withExpected, art144Steps, LegalModel.literal,
      factAnd_eq_negated_iff, factAll_eq_negated_iff, List.mem_map,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨_, ⟨s, _, rfl⟩, hs⟩ | h2)
      · exact Or.inl ⟨s, hs⟩
      · exact Or.inr h2
    · rintro (⟨s, hs⟩ | h2)
      · exact Or.inl ⟨_, ⟨s, by cases s <;> simp, rfl⟩, hs⟩
      · exact Or.inr h2

/-- 第145条核验输入：辩论终结后依法判决或判决前再调解。 -/
@[legal_model] structure Art145Facts where
  courtDebateConcluded : FactStatus
  mediableBeforeJudgment : FactStatus
  postDebateMediationSucceeded : FactStatus

/-- 第145条双轨输出：允许判决前再次调解、应当依法及时作出判决。 -/
@[legal_model] structure Art145Result where
  preJudgmentMediationPermitted : FactStatus
  timelyJudgmentRequired : FactStatus
  deriving DecidableEq, Repr

/-- 第145条：法庭辩论终结应当依法作出判决；判决前能够调解的还可调解，调解不成的应当及时判决。 -/
@[legal_model] def art145Model : LegalModel (Art145Facts → Art145Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 145, "1"⟩,
      "法庭辩论终结，应当依法作出判决。判决前能够调解的，还可以进行调解，调解不成的，应当及时判决。"⟩)
    "辩论终结后若判决前能够调解则允许再次调解；凡未通过判决前调解结案的，均触发依法及时判决义务。"
    "两项输出分量精确刻画辩论终结后调解与判决的衔接。"
    (fun f =>
      { preJudgmentMediationPermitted := f.courtDebateConcluded.and f.mediableBeforeJudgment
        timelyJudgmentRequired := f.courtDebateConcluded.and f.postDebateMediationSucceeded.not })
    (externalFacts := ["法庭辩论是否终结、判决前是否具备调解可能及再调解是否成功。"])

/-- 第145条全称双轨充要定理。 -/
theorem art145_post_debate_mediation_and_judgment_iff (f : Art145Facts) :
    ((art145Model.expected f).preJudgmentMediationPermitted = .established ↔
      f.courtDebateConcluded = .established ∧ f.mediableBeforeJudgment = .established) ∧
    ((art145Model.expected f).preJudgmentMediationPermitted = .negated ↔
      f.courtDebateConcluded = .negated ∨ f.mediableBeforeJudgment = .negated) ∧
    ((art145Model.expected f).timelyJudgmentRequired = .established ↔
      f.courtDebateConcluded = .established ∧ f.postDebateMediationSucceeded = .negated) ∧
    ((art145Model.expected f).timelyJudgmentRequired = .negated ↔
      f.courtDebateConcluded = .negated ∨ f.postDebateMediationSucceeded = .established) := by
  simp only [art145Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factNot_eq_established_iff, factNot_eq_negated_iff, and_self]

/-- 第146条核验输入：原告经传票传唤无正当理由拒不到庭或未经许可中途退庭，以及被告反诉情形。 -/
@[legal_model] structure Art146Facts where
  plaintiffSummonedByWrit : FactStatus
  plaintiffRefusedToAppearWithoutJustCause : FactStatus
  plaintiffLeftMidHearingWithoutPermission : FactStatus
  defendantFiledCounterclaim : FactStatus

/-- 第146条双轨输出：本诉可按撤诉处理、反诉可缺席判决。 -/
@[legal_model] structure Art146Result where
  mayTreatMainClaimAsWithdrawn : FactStatus
  mayRenderDefaultJudgmentOnCounterclaim : FactStatus
  deriving DecidableEq, Repr

/-- 第146条：原告无正当理由拒不到庭或未经许可中途退庭的，可按撤诉处理；被告反诉的，可以缺席判决。 -/
@[legal_model] def art146Model : LegalModel (Art146Facts → Art146Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 146, "1"⟩,
      "原告经传票传唤，无正当理由拒不到庭的，或者未经法庭许可中途退庭的，可以按撤诉处理；被告反诉的，可以缺席判决。"⟩)
    "原告经传票传唤无正当理由拒不到庭，或未经许可中途退庭时，本诉可按撤诉处理；被告提起反诉时并对反诉触发缺席判决权限。"
    "注意：中途退庭分支本身无需另检传票传唤，拒不到庭分支须经传票传唤。"
    (fun f =>
      let defaultAct :=
        (f.plaintiffSummonedByWrit.and f.plaintiffRefusedToAppearWithoutJustCause).or
          f.plaintiffLeftMidHearingWithoutPermission
      { mayTreatMainClaimAsWithdrawn := defaultAct
        mayRenderDefaultJudgmentOnCounterclaim := defaultAct.and f.defendantFiledCounterclaim })
    (externalFacts := ["是否经传票传唤、原告是否无正当理由拒不到庭或未经许可中途退庭、被告是否提起反诉。"])

/-- 第146条全称双轨充要定理。 -/
theorem art146_plaintiff_default_iff (f : Art146Facts) :
    ((art146Model.expected f).mayTreatMainClaimAsWithdrawn = .established ↔
      (f.plaintiffSummonedByWrit = .established ∧
        f.plaintiffRefusedToAppearWithoutJustCause = .established) ∨
      f.plaintiffLeftMidHearingWithoutPermission = .established) ∧
    ((art146Model.expected f).mayTreatMainClaimAsWithdrawn = .negated ↔
      (f.plaintiffSummonedByWrit = .negated ∨
        f.plaintiffRefusedToAppearWithoutJustCause = .negated) ∧
      f.plaintiffLeftMidHearingWithoutPermission = .negated) ∧
    ((art146Model.expected f).mayRenderDefaultJudgmentOnCounterclaim = .established ↔
      ((f.plaintiffSummonedByWrit = .established ∧
          f.plaintiffRefusedToAppearWithoutJustCause = .established) ∨
        f.plaintiffLeftMidHearingWithoutPermission = .established) ∧
      f.defendantFiledCounterclaim = .established) ∧
    ((art146Model.expected f).mayRenderDefaultJudgmentOnCounterclaim = .negated ↔
      ((f.plaintiffSummonedByWrit = .negated ∨
          f.plaintiffRefusedToAppearWithoutJustCause = .negated) ∧
        f.plaintiffLeftMidHearingWithoutPermission = .negated) ∨
      f.defendantFiledCounterclaim = .negated) := by
  simp only [art146Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff, and_self]

/-- 第147条核验输入：被告经传票传唤无正当理由拒不到庭或未经许可中途退庭。 -/
@[legal_model] structure Art147Facts where
  defendantSummonedByWrit : FactStatus
  defendantRefusedToAppearWithoutJustCause : FactStatus
  defendantLeftMidHearingWithoutPermission : FactStatus

/-- 第147条：被告经传票传唤无正当理由拒不到庭或未经许可中途退庭的，可以缺席判决。 -/
@[legal_model] def art147Model : LegalModel (Art147Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 147, "1"⟩,
      "被告经传票传唤，无正当理由拒不到庭的，或者未经法庭许可中途退庭的，可以缺席判决。"⟩)
    "被告经传票传唤无正当理由拒不到庭，或未经法庭许可中途退庭时，可以缺席判决。"
    "两项缺席触发路径呈析取关系，拒不到庭须以传票传唤为前提。"
    (fun f =>
      (f.defendantSummonedByWrit.and f.defendantRefusedToAppearWithoutJustCause).or
        f.defendantLeftMidHearingWithoutPermission)
    (externalFacts := ["被告是否经传票传唤、是否无正当理由拒不到庭或未经许可中途退庭。"])

/-- 第147条全称充要定理。 -/
theorem art147_defendant_default_judgment_iff (f : Art147Facts) :
    (art147Model.expected f = .established ↔
      (f.defendantSummonedByWrit = .established ∧
        f.defendantRefusedToAppearWithoutJustCause = .established) ∨
      f.defendantLeftMidHearingWithoutPermission = .established) ∧
    (art147Model.expected f = .negated ↔
      (f.defendantSummonedByWrit = .negated ∨
        f.defendantRefusedToAppearWithoutJustCause = .negated) ∧
      f.defendantLeftMidHearingWithoutPermission = .negated) := by
  simp only [art147Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff, and_self]

/-- 第148条核验输入：宣判前原告申请撤诉及裁定不准许撤诉后原告拒不到庭缺席判决。 -/
@[legal_model] structure Art148Facts where
  beforeJudgmentPronouncement : FactStatus
  plaintiffAppliedForWithdrawal : FactStatus
  courtRuledToAllowWithdrawal : FactStatus
  plaintiffSummonedByWritAfterDenial : FactStatus
  plaintiffRefusedToAppearWithoutJustCause : FactStatus

/-- 第148条双轨输出：撤诉申请获裁定准许、不准撤诉后原告无正当理由拒不到庭可缺席判决。 -/
@[legal_model] structure Art148Result where
  withdrawalPermittedByRuling : FactStatus
  defaultJudgmentPermittedAfterDenial : FactStatus
  deriving DecidableEq, Repr

/-- 第148条：宣判前申请撤诉由法院裁定是否准许；裁定不准撤诉的，原告经传票传唤无正当理由拒不到庭可缺席判决。 -/
@[legal_model] def art148Model : LegalModel (Art148Facts → Art148Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 148, "1"⟩, "宣判前，原告申请撤诉的，是否准许，由人民法院裁定。"⟩)
    "原告仅能在宣判前申请撤诉且是否准许由法院裁定；若裁定不准许撤诉且原告经传票传唤无正当理由拒不到庭，转入缺席判决而非按撤诉处理。"
    "两款输出严格区分准许撤诉与不准撤诉后缺席判决。"
    (fun f =>
      let timelyApp := f.beforeJudgmentPronouncement.and f.plaintiffAppliedForWithdrawal
      { withdrawalPermittedByRuling := timelyApp.and f.courtRuledToAllowWithdrawal
        defaultJudgmentPermittedAfterDenial :=
          timelyApp.and
            (f.courtRuledToAllowWithdrawal.not.and
              (f.plaintiffSummonedByWritAfterDenial.and f.plaintiffRefusedToAppearWithoutJustCause)) })
    (supporting := [.related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 148, "2"⟩,
      "人民法院裁定不准许撤诉的，原告经传票传唤，无正当理由拒不到庭的，可以缺席判决。"⟩)
      "第148条第2款裁定不准撤诉后原告拒不到庭缺席判决"])
    (externalFacts := ["是否在宣判前申请撤诉、法院是否准许撤诉、不准撤诉后是否传票传唤且原告无正当理由拒不到庭。"])

/-- 第148条全称双轨充要定理。 -/
theorem art148_withdrawal_and_denied_default_iff (f : Art148Facts) :
    ((art148Model.expected f).withdrawalPermittedByRuling = .established ↔
      f.beforeJudgmentPronouncement = .established ∧
      f.plaintiffAppliedForWithdrawal = .established ∧
      f.courtRuledToAllowWithdrawal = .established) ∧
    ((art148Model.expected f).withdrawalPermittedByRuling = .negated ↔
      f.beforeJudgmentPronouncement = .negated ∨
      f.plaintiffAppliedForWithdrawal = .negated ∨
      f.courtRuledToAllowWithdrawal = .negated) ∧
    ((art148Model.expected f).defaultJudgmentPermittedAfterDenial = .established ↔
      f.beforeJudgmentPronouncement = .established ∧
      f.plaintiffAppliedForWithdrawal = .established ∧
      f.courtRuledToAllowWithdrawal = .negated ∧
      f.plaintiffSummonedByWritAfterDenial = .established ∧
      f.plaintiffRefusedToAppearWithoutJustCause = .established) ∧
    ((art148Model.expected f).defaultJudgmentPermittedAfterDenial = .negated ↔
      f.beforeJudgmentPronouncement = .negated ∨
      f.plaintiffAppliedForWithdrawal = .negated ∨
      f.courtRuledToAllowWithdrawal = .established ∨
      f.plaintiffSummonedByWritAfterDenial = .negated ∨
      f.plaintiffRefusedToAppearWithoutJustCause = .negated) := by
  simp only [art148Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factNot_eq_established_iff, factNot_eq_negated_iff,
    and_assoc, or_assoc, and_self]

/-- 第149条明列的四类可以延期开庭审理的情形。 -/
@[legal_model, legal_non_action] inductive Art149AdjournmentGround where
  | necessaryParticipantAbsentWithJustCause
  | adHocRecusalApplicationFiled
  | needNewWitnessEvidenceReAppraisalOrSupplement
  | otherGroundRequiringAdjournment
  deriving DecidableEq, Repr

/-- 第149条延期开庭事由清单。 -/
@[legal_model] def art149Grounds : LegalModel (List Art149AdjournmentGround) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 149, "1"⟩,
      "有下列情形之一的，可以延期开庭审理：\n\n（一）必须到庭的当事人和其他诉讼参与人有正当理由没有到庭的；\n\n（二）当事人临时提出回避申请的；\n\n（三）需要通知新的证人到庭，调取新的证据，重新鉴定、勘验，或者需要补充调查的；\n\n（四）其他应当延期的情形。"⟩)
    "具备四项法定事由之一的，人民法院可以延期开庭审理。"
    "四项事由呈析取关系，第4项保留开放兜底。"
    [.necessaryParticipantAbsentWithJustCause, .adHocRecusalApplicationFiled,
      .needNewWitnessEvidenceReAppraisalOrSupplement, .otherGroundRequiringAdjournment]

/-- 第149条延期开庭事由原文词项映射。 -/
@[legal_model] def art149GroundsMapping : LegalModel.EnumerationMapping art149Grounds :=
  art149Grounds.mapAtoms [
    ("必须到庭的当事人和其他诉讼参与人有正当理由没有到庭的", .necessaryParticipantAbsentWithJustCause),
    ("当事人临时提出回避申请的", .adHocRecusalApplicationFiled),
    ("需要通知新的证人到庭，调取新的证据，重新鉴定、勘验，或者需要补充调查的", .needNewWitnessEvidenceReAppraisalOrSupplement),
    ("其他应当延期的情形", .otherGroundRequiringAdjournment)
  ]

/-- 第149条核验输入。 -/
@[legal_model] structure Art149Facts where
  groundPresent : Art149AdjournmentGround → FactStatus

/-- 第149条：任一延期开庭事由成立即可延期开庭审理。 -/
@[legal_model] def art149Model : LegalModel (Art149Facts → FactStatus) :=
  art149Grounds.withExpected
    (fun f => factAny (art149Grounds.expected.map f.groundPresent))
    (conclusion := "四项延期开庭事由任一成立即触发延期开庭权限，四项皆否定才排除。")

/-- 第149条全称充要定理。 -/
theorem art149_hearing_adjournment_iff (f : Art149Facts) :
    (art149Model.expected f = .established ↔ ∃ g : Art149AdjournmentGround, f.groundPresent g = .established) ∧
    (art149Model.expected f = .negated ↔ ∀ g : Art149AdjournmentGround, f.groundPresent g = .negated) := by
  constructor
  · simp only [art149Model, LegalModel.withExpected, art149Grounds, LegalModel.literal,
      factAny_eq_established_iff, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨_, ⟨g, _, rfl⟩, hg⟩; exact ⟨g, hg⟩
    · rintro ⟨g, hg⟩; exact ⟨_, ⟨g, by cases g <;> simp, rfl⟩, hg⟩
  · simp only [art149Model, LegalModel.withExpected, art149Grounds, LegalModel.literal,
      factAny_eq_negated_iff, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h g; exact h _ ⟨g, by cases g <;> simp, rfl⟩
    · rintro h _ ⟨g, _, rfl⟩; exact h g

/-- 第150条核验输入：法庭笔录制作签名、当庭宣读或五日内阅读、补正及不予补正记入案卷、当事人签章或拒签附卷。 -/
@[legal_model] structure Art150Facts where
  allActivitiesRecordedAndSignedByJudgeAndClerk : FactStatus
  readOutInCourt : FactStatus
  hearingDate : Ymd
  readingDate : Ymd
  schedule : DaySchedule
  correctionRequested : FactStatus
  correctionGranted : FactStatus
  deniedCorrectionRequestRecordedOnFile : FactStatus
  participantSignedOrSealed : FactStatus
  refusalToSignRecordedAndAttachedToFile : FactStatus

/-- 第150条：法庭笔录制作、五日内阅读（精确公历）、补正拒绝记录在案及签章/拒签附卷全流程合规。 -/
@[legal_model] def art150Model : LegalModel (Art150Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 150, "2"⟩,
      "法庭笔录应当当庭宣读，也可以告知当事人和其他诉讼参与人当庭或者在五日内阅读。当事人和其他诉讼参与人认为对自己的陈述记录有遗漏或者差错的，有权申请补正。如果不予补正，应当将申请记录在案。"⟩)
    "法庭笔录须由审判人员和书记员签名，经当庭宣读或当庭/五日内阅读；申请补正不予补正时必须将申请记录在案；参与人签章或拒签记明附卷后程序完整合规。"
    "五日阅读期严格复用 `TimePeriod.computePeriodEnd (.days 5)`。"
    (fun f =>
      let withinFiveDays :=
        match computePeriodEnd f.hearingDate (.days 5) .excludeStartDay .rolloverToNextWorkday f.schedule with
        | .determined due => optBoolToFact (ymdLe? f.readingDate due)
        | .unknown _ => .undetermined
      let readOk := f.readOutInCourt.or withinFiveDays
      let corrOk :=
        f.correctionRequested.not.or
          (f.correctionGranted.or f.deniedCorrectionRequestRecordedOnFile)
      let signOk := f.participantSignedOrSealed.or f.refusalToSignRecordedAndAttachedToFile
      f.allActivitiesRecordedAndSignedByJudgeAndClerk.and (readOk.and (corrOk.and signOk)))
    (supporting := [
      .related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 150, "1"⟩,
        "书记员应当将法庭审理的全部活动记入笔录，由审判人员和书记员签名。"⟩)
        "第150条第1款笔录记录与审判人员/书记员签名",
      .related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 150, "3"⟩,
        "法庭笔录由当事人和其他诉讼参与人签名或者盖章。拒绝签名盖章的，记明情况附卷。"⟩)
        "第150条第3款参与人签章与拒签附卷"
    ])
    (externalFacts := ["审判人员书记员签名、当庭宣读或五日内阅读日期、补正申请与不予补正入卷、参与人签章或拒签附卷。"])

/-- 第150条全称计算等式与五日阅读临界见证。 -/
theorem art150_hearing_transcript_iff (f : Art150Facts) :
    art150Model.expected f =
      (f.allActivitiesRecordedAndSignedByJudgeAndClerk.and
        ((f.readOutInCourt.or
            (match computePeriodEnd f.hearingDate (.days 5) .excludeStartDay .rolloverToNextWorkday f.schedule with
             | .determined due => optBoolToFact (ymdLe? f.readingDate due)
             | .unknown _ => .undetermined)).and
          ((f.correctionRequested.not.or
              (f.correctionGranted.or f.deniedCorrectionRequestRecordedOnFile)).and
            (f.participantSignedOrSealed.or f.refusalToSignRecordedAndAttachedToFile)))) := rfl

/-- 第150条五日阅读边界及拒不补正未记录在案阻断见证。 -/
theorem art150_five_day_reading_and_correction_witness :
    art150Model.expected
      ⟨.established, .negated, ⟨2024, 3, 1⟩, ⟨2024, 3, 6⟩, calendarOnlySchedule,
       .established, .negated, .established, .negated, .established⟩ = .established ∧
    art150Model.expected
      ⟨.established, .negated, ⟨2024, 3, 1⟩, ⟨2024, 3, 7⟩, calendarOnlySchedule,
       .negated, .negated, .negated, .established, .negated⟩ = .negated ∧
    art150Model.expected
      ⟨.established, .established, ⟨2024, 3, 1⟩, ⟨2024, 3, 1⟩, calendarOnlySchedule,
       .established, .negated, .negated, .established, .negated⟩ = .negated := by
  decide

/-- 第151条核验输入：一律公开宣判、当庭宣判十日内发书/定期宣判立即发书、上诉权告知及离婚宣判再婚禁令告知。 -/
@[legal_model] structure Art151Facts where
  judgmentPronouncedPublicly : FactStatus
  pronouncedInCourt : FactStatus
  pronouncementDate : Ymd
  deliveryDate : Ymd
  schedule : DaySchedule
  deliveredImmediatelyUponScheduledPronouncement : FactStatus
  appealRightsPeriodAndCourtInformed : FactStatus
  isDivorceJudgment : FactStatus
  noRemarriageBeforeEffectInformed : FactStatus

/-- 第151条：公开宣判（无例外）、十日/立即发书、告知上诉权期限法院及离婚判前不得另行结婚告知全流程合规。 -/
@[legal_model] def art151Model : LegalModel (Art151Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 151, "1"⟩, "人民法院对公开审理或者不公开审理的案件，一律公开宣告判决。"⟩)
    "无论公开或不公开审理，判决一律公开宣告；当庭宣判须精确十日内发送判决书，定期宣判须宣判后立即发给；宣判须告知上诉权利、期限和法院；离婚判决还须告知生效前不得另行结婚。"
    "十日发送期限复用 `TimePeriod.computePeriodEnd (.days 10)`。"
    (fun f =>
      let withinTenDays :=
        match computePeriodEnd f.pronouncementDate (.days 10) .excludeStartDay .rolloverToNextWorkday f.schedule with
        | .determined due => optBoolToFact (ymdLe? f.deliveryDate due)
        | .unknown _ => .undetermined
      let deliveryOk :=
        (f.pronouncedInCourt.and withinTenDays).or
          (f.pronouncedInCourt.not.and f.deliveredImmediatelyUponScheduledPronouncement)
      let divorceNoticeOk := f.isDivorceJudgment.not.or f.noRemarriageBeforeEffectInformed
      f.judgmentPronouncedPublicly.and
        (deliveryOk.and (f.appealRightsPeriodAndCourtInformed.and divorceNoticeOk)))
    (supporting := [
      .related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 151, "2"⟩,
        "当庭宣判的，应当在十日内发送判决书；定期宣判的，宣判后立即发给判决书。"⟩)
        "第151条第2款当庭十日发书与定期立即发书",
      .related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 151, "3"⟩,
        "宣告判决时，必须告知当事人上诉权利、上诉期限和上诉的法院。"⟩)
        "第151条第3款上诉权利、期限和法院告知",
      .related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 151, "4"⟩,
        "宣告离婚判决，必须告知当事人在判决发生法律效力前不得另行结婚。"⟩)
        "第151条第4款离婚判决生效前不得另行结婚告知"
    ])
    (externalFacts := ["是否公开宣判、是否当庭宣判、宣判与发书日、是否立即发书、上诉信息告知及离婚判决特别告知。"])

/-- 第151条全称等式与十日发书及离婚告知边界见证。 -/
theorem art151_judgment_pronouncement_iff (f : Art151Facts) :
    art151Model.expected f =
      (f.judgmentPronouncedPublicly.and
        ((((f.pronouncedInCourt.and
              (match computePeriodEnd f.pronouncementDate (.days 10) .excludeStartDay .rolloverToNextWorkday f.schedule with
               | .determined due => optBoolToFact (ymdLe? f.deliveryDate due)
               | .unknown _ => .undetermined)).or
            (f.pronouncedInCourt.not.and f.deliveredImmediatelyUponScheduledPronouncement))).and
          (f.appealRightsPeriodAndCourtInformed.and
            (f.isDivorceJudgment.not.or f.noRemarriageBeforeEffectInformed)))) := rfl

/-- 第151条十日发书临界与离婚判决漏告生效前不得另行结婚阻断见证。 -/
theorem art151_ten_day_delivery_and_divorce_notice_witness :
    art151Model.expected
      ⟨.established, .established, ⟨2024, 3, 1⟩, ⟨2024, 3, 11⟩, calendarOnlySchedule,
       .negated, .established, .established, .established⟩ = .established ∧
    art151Model.expected
      ⟨.established, .established, ⟨2024, 3, 1⟩, ⟨2024, 3, 12⟩, calendarOnlySchedule,
       .negated, .established, .established, .established⟩ = .negated ∧
    art151Model.expected
      ⟨.established, .established, ⟨2024, 3, 1⟩, ⟨2024, 3, 11⟩, calendarOnlySchedule,
       .negated, .established, .established, .negated⟩ = .negated := by
  decide

/-! ## 第四节 诉讼中止和终结（第153—154条；第152条由既有模块覆盖） -/

/-- 第153条第1款明列的六类中止诉讼法定情形。 -/
@[legal_model, legal_non_action] inductive Art153SuspensionGround where
  | partyDiedAwaitingHeirs
  | partyLostCapacityAwaitingStatutoryAgent
  | entityTerminatedAwaitingSuccessor
  | irresistibleCausePreventingParticipation
  | dependentOnUnresolvedOtherCase
  | otherGroundRequiringSuspension
  deriving DecidableEq, Repr

/-- 第153条中止诉讼六类情形清单。 -/
@[legal_model] def art153Grounds : LegalModel (List Art153SuspensionGround) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 153, "1"⟩,
      "有下列情形之一的，中止诉讼：\n\n（一）一方当事人死亡，需要等待继承人表明是否参加诉讼的；\n\n（二）一方当事人丧失诉讼行为能力，尚未确定法定代理人的；\n\n（三）作为一方当事人的法人或者其他组织终止，尚未确定权利义务承受人的；\n\n（四）一方当事人因不可抗拒的事由，不能参加诉讼的；\n\n（五）本案必须以另一案的审理结果为依据，而另一案尚未审结的；\n\n（六）其他应当中止诉讼的情形。"⟩)
    "存在六项法定中止事由之一即应当中止诉讼；第2款规定中止原因消除后恢复诉讼。"
    "两项输出分量同步刻画中止触发与原因消除后恢复诉讼。"
    [.partyDiedAwaitingHeirs, .partyLostCapacityAwaitingStatutoryAgent,
      .entityTerminatedAwaitingSuccessor, .irresistibleCausePreventingParticipation,
      .dependentOnUnresolvedOtherCase, .otherGroundRequiringSuspension]

/-- 第153条中止诉讼事由原文词项映射。 -/
@[legal_model] def art153GroundsMapping : LegalModel.EnumerationMapping art153Grounds :=
  art153Grounds.mapAtoms [
    ("一方当事人死亡，需要等待继承人表明是否参加诉讼的", .partyDiedAwaitingHeirs),
    ("一方当事人丧失诉讼行为能力，尚未确定法定代理人的", .partyLostCapacityAwaitingStatutoryAgent),
    ("作为一方当事人的法人或者其他组织终止，尚未确定权利义务承受人的", .entityTerminatedAwaitingSuccessor),
    ("一方当事人因不可抗拒的事由，不能参加诉讼的", .irresistibleCausePreventingParticipation),
    ("本案必须以另一案的审理结果为依据，而另一案尚未审结的", .dependentOnUnresolvedOtherCase),
    ("其他应当中止诉讼的情形", .otherGroundRequiringSuspension)
  ]

/-- 第153条核验输入。 -/
@[legal_model] structure Art153Facts where
  groundPresent : Art153SuspensionGround → FactStatus
  previouslySuspended : FactStatus
  suspensionCauseEliminated : FactStatus

/-- 第153条双轨输出：应当中止诉讼、应当恢复诉讼。 -/
@[legal_model] structure Art153Result where
  mustSuspendLitigation : FactStatus
  mustResumeLitigation : FactStatus
  deriving DecidableEq, Repr

/-- 第153条：六类法定事由触发中止诉讼，中止原因消除后恢复诉讼。 -/
@[legal_model] def art153Model : LegalModel (Art153Facts → Art153Result) :=
  art153Grounds.withExpected
    (fun f =>
      { mustSuspendLitigation := factAny (art153Grounds.expected.map f.groundPresent)
        mustResumeLitigation := f.previouslySuspended.and f.suspensionCauseEliminated })
    (conclusion := "六项事由任一成立即中止诉讼；原已中止且中止原因消除即恢复诉讼。")

/-- 第153条全称双轨充要定理。 -/
theorem art153_litigation_suspension_and_resumption_iff (f : Art153Facts) :
    ((art153Model.expected f).mustSuspendLitigation = .established ↔
      ∃ g : Art153SuspensionGround, f.groundPresent g = .established) ∧
    ((art153Model.expected f).mustSuspendLitigation = .negated ↔
      ∀ g : Art153SuspensionGround, f.groundPresent g = .negated) ∧
    ((art153Model.expected f).mustResumeLitigation = .established ↔
      f.previouslySuspended = .established ∧ f.suspensionCauseEliminated = .established) ∧
    ((art153Model.expected f).mustResumeLitigation = .negated ↔
      f.previouslySuspended = .negated ∨ f.suspensionCauseEliminated = .negated) := by
  have hEst :
      factAny (art153Grounds.expected.map f.groundPresent) = .established ↔
      ∃ g : Art153SuspensionGround, f.groundPresent g = .established := by
    simp only [art153Grounds, LegalModel.literal, factAny_eq_established_iff,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨_, ⟨g, _, rfl⟩, hg⟩; exact ⟨g, hg⟩
    · rintro ⟨g, hg⟩; exact ⟨_, ⟨g, by cases g <;> simp, rfl⟩, hg⟩
  have hNeg :
      factAny (art153Grounds.expected.map f.groundPresent) = .negated ↔
      ∀ g : Art153SuspensionGround, f.groundPresent g = .negated := by
    simp only [art153Grounds, LegalModel.literal, factAny_eq_negated_iff,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h g; exact h _ ⟨g, by cases g <;> simp, rfl⟩
    · rintro h _ ⟨g, _, rfl⟩; exact h g
  simp only [art153Model, LegalModel.withExpected, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, hEst, hNeg, and_self]

/-- 第154条明列的四类终结诉讼法定情形（封闭列举）。 -/
@[legal_model, legal_non_action] inductive Art154TerminationGround where
  | plaintiffDiedNoHeirOrHeirWaived
  | defendantDiedNoEstateAndNoObligor
  | divorcePartyDied
  | supportOrAdoptionDissolutionPartyDied
  deriving DecidableEq, Repr

/-- 第154条终结诉讼四类情形清单。 -/
@[legal_model] def art154Grounds : LegalModel (List Art154TerminationGround) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 154, "1"⟩,
      "有下列情形之一的，终结诉讼：\n\n（一）原告死亡，没有继承人，或者继承人放弃诉讼权利的；\n\n（二）被告死亡，没有遗产，也没有应当承担义务的人的；\n\n（三）离婚案件一方当事人死亡的；\n\n（四）追索赡养费、扶养费、抚养费以及解除收养关系案件的一方当事人死亡的。"⟩)
    "第154条封闭列举四类终结诉讼法定事由（不含“其他”兜底项），任一成立即终结诉讼。"
    "终结诉讼裁定一经作出不得上诉，故严守四项封闭列举边界。"
    [.plaintiffDiedNoHeirOrHeirWaived, .defendantDiedNoEstateAndNoObligor,
      .divorcePartyDied, .supportOrAdoptionDissolutionPartyDied]

/-- 第154条终结诉讼事由原文词项映射。 -/
@[legal_model] def art154GroundsMapping : LegalModel.EnumerationMapping art154Grounds :=
  art154Grounds.mapAtoms [
    ("原告死亡，没有继承人，或者继承人放弃诉讼权利的", .plaintiffDiedNoHeirOrHeirWaived),
    ("被告死亡，没有遗产，也没有应当承担义务的人的", .defendantDiedNoEstateAndNoObligor),
    ("离婚案件一方当事人死亡的", .divorcePartyDied),
    ("追索赡养费、扶养费、抚养费以及解除收养关系案件的一方当事人死亡的", .supportOrAdoptionDissolutionPartyDied)
  ]

/-- 第154条核验输入。 -/
@[legal_model] structure Art154Facts where
  groundPresent : Art154TerminationGround → FactStatus

/-- 第154条：四类封闭列举事由任一成立即终结诉讼。 -/
@[legal_model] def art154Model : LegalModel (Art154Facts → FactStatus) :=
  art154Grounds.withExpected
    (fun f => factAny (art154Grounds.expected.map f.groundPresent))
    (conclusion := "四项封闭列举终结事由任一成立即终结诉讼，四项均否定则不得终结。")

/-- 第154条全称充要定理。 -/
theorem art154_litigation_termination_iff (f : Art154Facts) :
    (art154Model.expected f = .established ↔ ∃ g : Art154TerminationGround, f.groundPresent g = .established) ∧
    (art154Model.expected f = .negated ↔ ∀ g : Art154TerminationGround, f.groundPresent g = .negated) := by
  constructor
  · simp only [art154Model, LegalModel.withExpected, art154Grounds, LegalModel.literal,
      factAny_eq_established_iff, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨_, ⟨g, _, rfl⟩, hg⟩; exact ⟨g, hg⟩
    · rintro ⟨g, hg⟩; exact ⟨_, ⟨g, by cases g <;> simp, rfl⟩, hg⟩
  · simp only [art154Model, LegalModel.withExpected, art154Grounds, LegalModel.literal,
      factAny_eq_negated_iff, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h g; exact h _ ⟨g, by cases g <;> simp, rfl⟩
    · rintro h _ ⟨g, _, rfl⟩; exact h g

/-! ## 第五节 判决和裁定（第155条） -/

/-- 第155条第1款明列的判决书四项法定必备内容。 -/
@[legal_model, legal_non_action] inductive Art155JudgmentElement where
  | causeClaimDisputedFactsAndReasons
  | ascertainedFactsApplicableLawAndReasons
  | rulingResultAndLitigationFeeAllocation
  | appealPeriodAndAppellateCourt
  deriving DecidableEq, Repr

/-- 第155条判决书必备内容清单。 -/
@[legal_model] def art155Elements : LegalModel (List Art155JudgmentElement) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 155, "1"⟩,
      "判决书应当写明判决结果和作出该判决的理由。判决书内容包括：\n\n（一）案由、诉讼请求、争议的事实和理由；\n\n（二）判决认定的事实和理由、适用的法律和理由；\n\n（三）判决结果和诉讼费用的负担；\n\n（四）上诉期间和上诉的法院。"⟩)
    "判决书须完整载明判决结果、说理及四项必备内容，并由审判人员和书记员署名、加盖人民法院印章。"
    "四项法定内容与第2款署名盖章呈严格合取关系。"
    [.causeClaimDisputedFactsAndReasons, .ascertainedFactsApplicableLawAndReasons,
      .rulingResultAndLitigationFeeAllocation, .appealPeriodAndAppellateCourt]

/-- 第155条判决书内容原文词项映射。 -/
@[legal_model] def art155ElementsMapping : LegalModel.EnumerationMapping art155Elements :=
  art155Elements.mapAtoms [
    ("案由、诉讼请求、争议的事实和理由", .causeClaimDisputedFactsAndReasons),
    ("判决认定的事实和理由、适用的法律和理由", .ascertainedFactsApplicableLawAndReasons),
    ("判决结果和诉讼费用的负担", .rulingResultAndLitigationFeeAllocation),
    ("上诉期间和上诉的法院", .appealPeriodAndAppellateCourt)
  ]

/-- 第155条核验输入。 -/
@[legal_model] structure Art155Facts where
  elementIncluded : Art155JudgmentElement → FactStatus
  signedByJudgeAndClerk : FactStatus
  affixedWithCourtSeal : FactStatus

/-- 第155条：判决书四项必备内容及审判人员/书记员署名、院印形式完备性核验。 -/
@[legal_model] def art155Model : LegalModel (Art155Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 155, "2"⟩, "判决书由审判人员、书记员署名，加盖人民法院印章。"⟩)
    "完备合法的民事判决书须同时具备第1款四项内容及第2款审判人员与书记员署名、加盖人民法院印章。"
    "任一必备内容、署名或院印缺失即形式不完备。"
    (fun f =>
      (FactStatus.all (art155Elements.expected.map f.elementIncluded)).and
        (f.signedByJudgeAndClerk.and f.affixedWithCourtSeal))
    (supporting := [.related art155Elements.reading.source "第155条第1款判决书四项必备内容"])
    (externalFacts := ["判决书四项必备内容是否完备、审判人员和书记员是否署名以及是否加盖人民法院印章。"])

/-- 第155条全称充要定理。 -/
theorem art155_judgment_form_and_contents_iff (f : Art155Facts) :
    (art155Model.expected f = .established ↔
      (∀ e : Art155JudgmentElement, f.elementIncluded e = .established) ∧
      f.signedByJudgeAndClerk = .established ∧
      f.affixedWithCourtSeal = .established) ∧
    (art155Model.expected f = .negated ↔
      (∃ e : Art155JudgmentElement, f.elementIncluded e = .negated) ∨
      f.signedByJudgeAndClerk = .negated ∨
      f.affixedWithCourtSeal = .negated) := by
  constructor
  · simp only [art155Model, LegalModel.literal, art155Elements,
      FactStatus.and_eq_established_iff, factAll_eq_established_iff, List.mem_map,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨fun e => h1 _ ⟨e, by cases e <;> simp, rfl⟩, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨by rintro _ ⟨e, _, rfl⟩; exact h1 e, h2, h3⟩
  · simp only [art155Model, LegalModel.literal, art155Elements,
      factAnd_eq_negated_iff, factAll_eq_negated_iff, List.mem_map,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨_, ⟨e, _, rfl⟩, he⟩ | h2 | h3)
      · exact Or.inl ⟨e, he⟩
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    · rintro (⟨e, he⟩ | h2 | h3)
      · exact Or.inl ⟨_, ⟨e, by cases e <;> simp, rfl⟩, he⟩
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)

end CnLaw.Semantics.Procedural.CivilProcedurePart1.OrdinaryTrialHearingAndJudgment
