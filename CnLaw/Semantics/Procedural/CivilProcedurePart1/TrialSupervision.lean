import CnLaw.Semantics.Procedural.CivilProcedurePart1.Common

/-!
# 《中华人民共和国民事诉讼法》（2023 年修正）第十六章（审判监督程序）语义模型

本模块覆盖《中华人民共和国民事诉讼法》（`cn_09_003`，2023-09-01 修正，2024-01-01 施行）第十六章
全部 16 条条款（第 209 条至第 224 条）：
- **法院依职权再审与当事人申请再审（第 209–213 条）**：院长提交审委会、上级院提审/指令再审、向上一级或原审申请再审且不停止执行、
  第 211 条十三项法定应当再审事由、调解书违反自愿/违法再审及解除婚姻关系判决/调解书禁止申请再审红线；
- **再审审查程序与六个月公历期间（第 214–218 条）**：五日送达副本/十五日书面意见且不提交不影响审查、三个月审查期与再审管辖级别、
  第 216 条六个月公历期限及“调解书是否落入第 216 条六个月期间”双未核验候选读法与精确分歧域、再审中止执行及六类民生给付除外、
  再审适用审级与另行组成合议庭；
- **检察监督与抗诉程序（第 219–224 条）**：应当抗诉与同级检察建议、三类向检察院申请情形与三个月审查及不得再次申请禁令、
  检察调查核实权、抗诉后三十日裁定再审与一至五项交下级院再审（经该院再审除外）、制作抗诉书与通知派员出庭。
-/

namespace CnLaw.Semantics.Procedural.CivilProcedurePart2.TrialSupervision

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.Interpretation
open CnLaw.Semantics.Procedural.CivilProcedurePart2

/-! ## 第 209 条：法院依职权启动再审（审委会讨论与上级院提审/指令） -/

/-- 第 209 条：法院依职权启动再审输入。 -/
@[legal_model] structure Art209Facts where
  isEffectiveInstrument : FactStatus
  presidentFindsDefiniteErrorAndNeedsRetrial : FactStatus
  higherCourtOrSpcFindsDefiniteError : FactStatus
  deriving DecidableEq, Repr

/-- 第 209 条输出：院长提交审委会讨论决定与上级院/最高院提审或指令再审权。 -/
@[legal_model] structure Art209Outcome where
  submitToAdjudicationCommitteeRequired : FactStatus
  higherCourtBringUpOrInstructPermitted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art209CourtInitiatedRetrial : LegalModel (Art209Facts → Art209Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 209) "1-2"
      "各级人民法院院长对本院已经发生法律效力的判决、裁定、调解书，发现确有错误，认为需要再审的，应当提交审判委员会讨论决定。\n最高人民法院对地方各级人民法院已经发生法律效力的判决、裁定、调解书，上级人民法院对下级人民法院已经发生法律效力的判决、裁定、调解书，发现确有错误的，有权提审或者指令下级人民法院再审。")
    "院长发现本院生效裁判/调解书确有错误且认为需要再审的应当提交审委会讨论决定；最高院或上级院发现下级院生效裁判/调解书确有错误的有权提审或指令下级院再审。"
    "院长无权个人直接决定本院再审，必须经审判委员会讨论决定。"
    (fun f =>
      ⟨f.isEffectiveInstrument.and f.presidentFindsDefiniteErrorAndNeedsRetrial,
       f.isEffectiveInstrument.and f.higherCourtOrSpcFindsDefiniteError⟩)
    (externalFacts := ["判决、裁定或调解书是否已发生法律效力", "本院院长是否发现确有错误并认为需要再审", "最高院或上级院是否发现下级院生效文书确有错误"])

theorem art209_full_tristate_spec (f : Art209Facts) :
    ((art209CourtInitiatedRetrial.expected f).submitToAdjudicationCommitteeRequired = .established ↔
      f.isEffectiveInstrument = .established ∧ f.presidentFindsDefiniteErrorAndNeedsRetrial = .established) ∧
    ((art209CourtInitiatedRetrial.expected f).submitToAdjudicationCommitteeRequired = .negated ↔
      f.isEffectiveInstrument = .negated ∨ f.presidentFindsDefiniteErrorAndNeedsRetrial = .negated) ∧
    ((art209CourtInitiatedRetrial.expected f).higherCourtBringUpOrInstructPermitted = .established ↔
      f.isEffectiveInstrument = .established ∧ f.higherCourtOrSpcFindsDefiniteError = .established) ∧
    ((art209CourtInitiatedRetrial.expected f).higherCourtBringUpOrInstructPermitted = .negated ↔
      f.isEffectiveInstrument = .negated ∨ f.higherCourtOrSpcFindsDefiniteError = .negated) := by
  simp [art209CourtInitiatedRetrial, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 210 条：当事人申请再审管辖选择与申请不停止执行 -/

/-- 第 210 条：当事人申请再审管辖与执行效力输入。 -/
@[legal_model] structure Art210Facts where
  isEffectiveJudgmentOrRuling : FactStatus
  partyBelievesErroneous : FactStatus
  oneSideNumerousParties : FactStatus
  bothSidesAreCitizens : FactStatus
  deriving DecidableEq, Repr

/-- 第 210 条输出：可向上一级法院申请、可向原审法院申请、以及不停止执行保障。 -/
@[legal_model] structure Art210Outcome where
  applyToNextHigherCourtPermitted : FactStatus
  applyToOriginalCourtPermitted : FactStatus
  enforcementNotStayedByApplication : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art210PartyRetrialApplication : LegalModel (Art210Facts → Art210Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 210) "1"
      "当事人对已经发生法律效力的判决、裁定，认为有错误的，可以向上一级人民法院申请再审；当事人一方人数众多或者当事人双方为公民的案件，也可以向原审人民法院申请再审。当事人申请再审的，不停止判决、裁定的执行。")
    "当事人认为生效判决、裁定有错误的，原则上向上一级法院申请再审；一方人数众多或双方均为公民的，亦可选择向原审法院申请再审；申请再审本身不停止执行。"
    "对解除婚姻关系的判决、调解书申请再审另受第213条绝对禁止；决定再审后的中止执行另见第217条。"
    (fun f =>
      let base := f.isEffectiveJudgmentOrRuling.and f.partyBelievesErroneous
      ⟨base, base.and (f.oneSideNumerousParties.or f.bothSidesAreCitizens), .established⟩)
    (externalFacts := ["判决或裁定是否已生效", "当事人是否认为有错误", "是否一方人数众多", "是否双方均为公民"])

theorem art210_full_tristate_spec (f : Art210Facts) :
    ((art210PartyRetrialApplication.expected f).applyToNextHigherCourtPermitted = .established ↔
      f.isEffectiveJudgmentOrRuling = .established ∧ f.partyBelievesErroneous = .established) ∧
    ((art210PartyRetrialApplication.expected f).applyToNextHigherCourtPermitted = .negated ↔
      f.isEffectiveJudgmentOrRuling = .negated ∨ f.partyBelievesErroneous = .negated) ∧
    ((art210PartyRetrialApplication.expected f).applyToOriginalCourtPermitted = .established ↔
      (f.isEffectiveJudgmentOrRuling = .established ∧ f.partyBelievesErroneous = .established) ∧
      (f.oneSideNumerousParties = .established ∨ f.bothSidesAreCitizens = .established)) ∧
    ((art210PartyRetrialApplication.expected f).applyToOriginalCourtPermitted = .negated ↔
      (f.isEffectiveJudgmentOrRuling = .negated ∨ f.partyBelievesErroneous = .negated) ∨
      (f.oneSideNumerousParties = .negated ∧ f.bothSidesAreCitizens = .negated)) ∧
    ((art210PartyRetrialApplication.expected f).enforcementNotStayedByApplication = .established) := by
  simp [art210PartyRetrialApplication, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-! ## 第 211 条：当事人申请再审的十三项法定应当再审事由 -/

/-- 第 211 条明列的十三项法定应当再审事由。 -/
@[legal_model, legal_non_action] inductive Art211RetrialGround where
  | newDecisiveEvidence
  | basicFactsLackEvidence
  | mainEvidenceForged
  | mainEvidenceNotCrossExamined
  | courtFailedToCollectRequestedEvidence
  | erroneousApplicationOfLaw
  | unlawfulPanelOrNoRecusal
  | incapacitatedUnrepresentedOrOmittedParty
  | deprivedOfDebateRight
  | defaultJudgmentWithoutSummons
  | omittedOrExceededClaims
  | basisInstrumentRevokedOrModified
  | judgeCorruptionOrPerversionOfLaw
  deriving DecidableEq, Repr

@[legal_model] def art211RetrialGrounds : LegalModel (List Art211RetrialGround) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 211) "1"
      "当事人的申请符合下列情形之一的，人民法院应当再审：\n（一）有新的证据，足以推翻原判决、裁定的；\n（二）原判决、裁定认定的基本事实缺乏证据证明的；\n（三）原判决、裁定认定事实的主要证据是伪造的；\n（四）原判决、裁定认定事实的主要证据未经质证的；\n（五）对审理案件需要的主要证据，当事人因客观原因不能自行收集，书面申请人民法院调查收集，人民法院未调查收集的；\n（六）原判决、裁定适用法律确有错误的；\n（七）审判组织的组成不合法或者依法应当回避的审判人员没有回避的；\n（八）无诉讼行为能力人未经法定代理人代为诉讼或者应当参加诉讼的当事人，因不能归责于本人或者其诉讼代理人的事由，未参加诉讼的；\n（九）违反法律规定，剥夺当事人辩论权利的；\n（十）未经传票传唤，缺席判决的；\n（十一）原判决、裁定遗漏或者超出诉讼请求的；\n（十二）据以作出原判决、裁定的法律文书被撤销或者变更的；\n（十三）审判人员审理该案件时有贪污受贿，徇私舞弊，枉法裁判行为的。")
    "第211条明列全部十三项法定应当再审事由，满足其中任一项即触发人民法院应当再审义务。"
    "其中第一项、第三项、第十二项、第十三项在申请期间起算上适用第216条“自知道或者应当知道之日起六个月”特别起算规则。"
    [.newDecisiveEvidence, .basicFactsLackEvidence, .mainEvidenceForged,
     .mainEvidenceNotCrossExamined, .courtFailedToCollectRequestedEvidence,
     .erroneousApplicationOfLaw, .unlawfulPanelOrNoRecusal,
     .incapacitatedUnrepresentedOrOmittedParty, .deprivedOfDebateRight,
     .defaultJudgmentWithoutSummons, .omittedOrExceededClaims,
     .basisInstrumentRevokedOrModified, .judgeCorruptionOrPerversionOfLaw]

@[legal_model] def art211RetrialGroundTerms : LegalModel.EnumerationMapping art211RetrialGrounds :=
  art211RetrialGrounds.mapAtoms [
    ("有新的证据，足以推翻原判决、裁定的", .newDecisiveEvidence),
    ("原判决、裁定认定的基本事实缺乏证据证明的", .basicFactsLackEvidence),
    ("原判决、裁定认定事实的主要证据是伪造的", .mainEvidenceForged),
    ("原判决、裁定认定事实的主要证据未经质证的", .mainEvidenceNotCrossExamined),
    ("对审理案件需要的主要证据，当事人因客观原因不能自行收集，书面申请人民法院调查收集，人民法院未调查收集的", .courtFailedToCollectRequestedEvidence),
    ("原判决、裁定适用法律确有错误的", .erroneousApplicationOfLaw),
    ("审判组织的组成不合法或者依法应当回避的审判人员没有回避的", .unlawfulPanelOrNoRecusal),
    ("无诉讼行为能力人未经法定代理人代为诉讼或者应当参加诉讼的当事人，因不能归责于本人或者其诉讼代理人的事由，未参加诉讼的", .incapacitatedUnrepresentedOrOmittedParty),
    ("违反法律规定，剥夺当事人辩论权利的", .deprivedOfDebateRight),
    ("未经传票传唤，缺席判决的", .defaultJudgmentWithoutSummons),
    ("原判决、裁定遗漏或者超出诉讼请求的", .omittedOrExceededClaims),
    ("据以作出原判决、裁定的法律文书被撤销或者变更的", .basisInstrumentRevokedOrModified),
    ("审判人员审理该案件时有贪污受贿，徇私舞弊，枉法裁判行为的", .judgeCorruptionOrPerversionOfLaw)
  ]

/-- 第 211 条：十三项法定再审事由综合判定输入。 -/
@[legal_model] structure Art211Facts where
  groundPresent : Art211RetrialGround → FactStatus

@[legal_model] def art211MandatoryRetrial : LegalModel (Art211Facts → FactStatus) :=
  art211RetrialGrounds.withExpected
    (fun f => fsAny (art211RetrialGrounds.expected.map f.groundPresent))
    "当事人申请再审符合第211条十三项事由之一的，人民法院应当裁定再审。"
    "全部十三项均否定时否定；任一项未查明且无成立项时保持未决。"

theorem art211_full_tristate_spec (f : Art211Facts) :
    (art211MandatoryRetrial.expected f = .established ↔
      ∃ g : Art211RetrialGround, f.groundPresent g = .established) ∧
    (art211MandatoryRetrial.expected f = .negated ↔
      ∀ g : Art211RetrialGround, f.groundPresent g = .negated) := by
  simp only [art211MandatoryRetrial, LegalModel.withExpected, art211RetrialGrounds,
    LegalModel.literal, fs_any_eq_established_iff, fs_any_eq_negated_iff, List.mem_map]
  constructor
  · constructor
    · rintro ⟨_, ⟨g, _, rfl⟩, h⟩
      exact ⟨g, h⟩
    · rintro ⟨g, h⟩
      exact ⟨f.groundPresent g, ⟨g, by cases g <;> decide, rfl⟩, h⟩
  · constructor
    · intro h g
      exact h (f.groundPresent g) ⟨g, by cases g <;> decide, rfl⟩
    · rintro h _ ⟨g, _, rfl⟩
      exact h g

/-! ## 第 212 条：调解书申请再审（违反自愿原则或内容违法） -/

/-- 第 212 条：生效调解书申请再审输入。 -/
@[legal_model] structure Art212Facts where
  isEffectiveMediationStatement : FactStatus
  evidenceOfVoluntarinessViolation : FactStatus
  evidenceOfUnlawfulContent : FactStatus
  courtVerifiedTrue : FactStatus
  deriving DecidableEq, Repr

/-- 第 212 条输出：可申请再审与经审查属实应当再审。 -/
@[legal_model] structure Art212Outcome where
  applicationPermitted : FactStatus
  mandatoryRetrial : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art212MediationRetrial : LegalModel (Art212Facts → Art212Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 212) "1"
      "当事人对已经发生法律效力的调解书，提出证据证明调解违反自愿原则或者调解协议的内容违反法律的，可以申请再审。经人民法院审查属实的，应当再审。")
    "对生效调解书提出证据证明违反自愿原则或协议内容违法的可以申请再审；经法院审查属实的应当再审。"
    "对解除婚姻关系的调解书申请再审另受第213条禁止；本条申请再审是否受第216条六个月期限约束见第216条双候选读法。"
    (fun f =>
      let app := f.isEffectiveMediationStatement.and
        (f.evidenceOfVoluntarinessViolation.or f.evidenceOfUnlawfulContent)
      ⟨app, app.and f.courtVerifiedTrue⟩)
    (externalFacts := ["调解书是否已发生法律效力", "是否提出证据证明调解违反自愿原则或内容违反法律", "经人民法院审查是否属实"])

theorem art212_full_tristate_spec (f : Art212Facts) :
    ((art212MediationRetrial.expected f).applicationPermitted = .established ↔
      f.isEffectiveMediationStatement = .established ∧
      (f.evidenceOfVoluntarinessViolation = .established ∨ f.evidenceOfUnlawfulContent = .established)) ∧
    ((art212MediationRetrial.expected f).applicationPermitted = .negated ↔
      f.isEffectiveMediationStatement = .negated ∨
      (f.evidenceOfVoluntarinessViolation = .negated ∧ f.evidenceOfUnlawfulContent = .negated)) ∧
    ((art212MediationRetrial.expected f).mandatoryRetrial = .established ↔
      (art212MediationRetrial.expected f).applicationPermitted = .established ∧
      f.courtVerifiedTrue = .established) ∧
    ((art212MediationRetrial.expected f).mandatoryRetrial = .negated ↔
      (art212MediationRetrial.expected f).applicationPermitted = .negated ∨
      f.courtVerifiedTrue = .negated) := by
  simp [art212MediationRetrial, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-! ## 第 213 条：解除婚姻关系的生效判决、调解书禁止申请再审 -/

/-- 第 213 条：解除婚姻关系裁判/调解书禁止申请再审输入。 -/
@[legal_model] structure Art213Facts where
  isEffectiveJudgmentOrMediation : FactStatus
  dissolvesMarriage : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art213MarriageDissolutionRetrialBar : LegalModel (Art213Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 213) "1"
      "当事人对已经发生法律效力的解除婚姻关系的判决、调解书，不得申请再审。")
    "对已生效的解除婚姻关系判决或调解书，当事人不得申请再审。"
    "仅限解除婚姻关系本身；就已分割财产部分申请再审的司法实务区分另见民诉法司法解释第378条。"
    (fun f => f.isEffectiveJudgmentOrMediation.and f.dissolvesMarriage)
    (externalFacts := ["是否为已生效判决或调解书", "是否属于解除婚姻关系裁判或调解内容"])

theorem art213_full_tristate_spec (f : Art213Facts) :
    (art213MarriageDissolutionRetrialBar.expected f = .established ↔
      f.isEffectiveJudgmentOrMediation = .established ∧ f.dissolvesMarriage = .established) ∧
    (art213MarriageDissolutionRetrialBar.expected f = .negated ↔
      f.isEffectiveJudgmentOrMediation = .negated ∨ f.dissolvesMarriage = .negated) := by
  simp [art213MarriageDissolutionRetrialBar, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 214 条：再审申请材料、五日发送副本与十五日书面意见 -/

/-- 第 214 条：再审申请提交与答复期间输入。 -/
@[legal_model] structure Art214Facts where
  submittedPetitionAndMaterials : FactStatus
  petitionReceivedDate : Ymd
  copySentDate : Ymd
  opponentSubmittedComments : FactStatus
  commentsSubmittedDate : Ymd
  deriving DecidableEq, Repr

/-- 第 214 条输出：材料齐全、五日发送副本、十五日书面意见及未提交不影响审查。 -/
@[legal_model] structure Art214Outcome where
  copySentWithin5Days : FactStatus
  commentsWithin15Days : FactStatus
  reviewUnaffectedByNoComments : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art214RetrialSubmissionAndExchange : LegalModel (Art214Facts → Art214Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 214) "1"
      "当事人申请再审的，应当提交再审申请书等材料。人民法院应当自收到再审申请书之日起五日内将再审申请书副本发送对方当事人。对方当事人应当自收到再审申请书副本之日起十五日内提交书面意见；不提交书面意见的，不影响人民法院审查。人民法院可以要求申请人和对方当事人补充有关材料，询问有关事项。")
    "法院收再审申请书后5日内发送副本给对方、对方15日内提交书面意见，但对方不提交书面意见不影响人民法院审查。"
    "采用精确公历加日（`Ymd.addDays?`）；补充材料与询问属于法院审查职权。"
    (fun f =>
      ⟨f.submittedPetitionAndMaterials.and (withinCalendarDays f.petitionReceivedDate f.copySentDate 5),
       f.opponentSubmittedComments.and (withinCalendarDays f.copySentDate f.commentsSubmittedDate 15),
       .established⟩)
    (externalFacts := ["是否提交再审申请书等材料", "收件日与发送副本日", "对方是否提交书面意见及提交日"])

theorem art214_full_tristate_spec (f : Art214Facts) :
    ((art214RetrialSubmissionAndExchange.expected f).copySentWithin5Days = .established ↔
      f.submittedPetitionAndMaterials = .established ∧
      f.petitionReceivedDate.valid = true ∧ f.copySentDate.valid = true ∧
      f.copySentDate.lt f.petitionReceivedDate = false ∧
      ∃ c, f.petitionReceivedDate.addDays? 5 = some c ∧ f.copySentDate.le c = true) ∧
    ((art214RetrialSubmissionAndExchange.expected f).copySentWithin5Days = .negated ↔
      f.submittedPetitionAndMaterials = .negated ∨
        (f.petitionReceivedDate.valid = true ∧ f.copySentDate.valid = true ∧
          f.copySentDate.lt f.petitionReceivedDate = false ∧
          ∃ c, f.petitionReceivedDate.addDays? 5 = some c ∧ f.copySentDate.le c = false)) ∧
    ((art214RetrialSubmissionAndExchange.expected f).commentsWithin15Days = .established ↔
      f.opponentSubmittedComments = .established ∧
      f.copySentDate.valid = true ∧ f.commentsSubmittedDate.valid = true ∧
      f.commentsSubmittedDate.lt f.copySentDate = false ∧
      ∃ c, f.copySentDate.addDays? 15 = some c ∧ f.commentsSubmittedDate.le c = true) ∧
    ((art214RetrialSubmissionAndExchange.expected f).commentsWithin15Days = .negated ↔
      f.opponentSubmittedComments = .negated ∨
        (f.copySentDate.valid = true ∧ f.commentsSubmittedDate.valid = true ∧
          f.commentsSubmittedDate.lt f.copySentDate = false ∧
          ∃ c, f.copySentDate.addDays? 15 = some c ∧ f.commentsSubmittedDate.le c = false)) ∧
    ((art214RetrialSubmissionAndExchange.expected f).reviewUnaffectedByNoComments = .established) := by
  simp [art214RetrialSubmissionAndExchange, LegalModel.literal, withinCalendarDays_spec,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 215 条：三个月再审审查期限及裁定再审后的审理法院级别 -/

/-- 第 215 条：再审审查期限与审理法院层级输入。 -/
@[legal_model] structure Art215Facts where
  petitionReceivedDate : Ymd
  reviewRulingDate : Ymd
  specialCircumstances : FactStatus
  presidentApprovedExtension : FactStatus
  conformsToRetrialConditions : FactStatus
  triedByIntermediateOrAbove : FactStatus
  partyChoseBasicCourtUnderArt210 : FactStatus
  deriving DecidableEq, Repr

/-- 第 215 条输出：三个月内审查或经院长批准延期、裁定再审/驳回及审理级别合规。 -/
@[legal_model] structure Art215Outcome where
  reviewTimely : FactStatus
  ruleRetrial : FactStatus
  ruleDismiss : FactStatus
  retrialCourtLevelCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art215RetrialReviewAndCourtLevel : LegalModel (Art215Facts → Art215Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 215) "1-2"
      "人民法院应当自收到再审申请书之日起三个月内审查，符合本法规定的，裁定再审；不符合本法规定的，裁定驳回申请。有特殊情况需要延长的，由本院院长批准。\n因当事人申请裁定再审的案件由中级人民法院以上的人民法院审理，但当事人依照本法第二百一十条的规定选择向基层人民法院申请再审的除外。最高人民法院、高级人民法院裁定再审的案件，由本院再审或者交其他人民法院再审，也可以交原审人民法院再审。")
    "再审审查期限为收件起三个公历月（特殊情况可经院长批准延长）；符合规定裁定再审、不符合裁定驳回；当事人申请再审案件原则上由中级以上法院审理，依第210条选择向基层法院申请的除外。"
    "采用精确公历月（`Ymd.addMonthsClamped? 3`）；最高院与高院裁定再审后的指定交办权限不限于本院。"
    (fun f =>
      let timely := (withinCalendarMonths f.petitionReceivedDate f.reviewRulingDate 3).or
        (f.specialCircumstances.and f.presidentApprovedExtension)
      let levelOk := f.triedByIntermediateOrAbove.or f.partyChoseBasicCourtUnderArt210
      ⟨timely, f.conformsToRetrialConditions, f.conformsToRetrialConditions.not, levelOk⟩)
    (externalFacts := ["收到再审申请书公历日与审查裁定日", "是否具特殊情况及院长批准延期", "申请是否符合法定再审条件", "是否由中级以上法院审理或当事人依第210条选择基层法院"])

theorem art215_full_tristate_spec (f : Art215Facts) :
    ((art215RetrialReviewAndCourtLevel.expected f).reviewTimely = .established ↔
      (f.petitionReceivedDate.valid = true ∧ f.reviewRulingDate.valid = true ∧
        f.reviewRulingDate.lt f.petitionReceivedDate = false ∧
        ∃ c, f.petitionReceivedDate.addMonthsClamped? 3 = some c ∧ f.reviewRulingDate.le c = true) ∨
      (f.specialCircumstances = .established ∧ f.presidentApprovedExtension = .established)) ∧
    ((art215RetrialReviewAndCourtLevel.expected f).reviewTimely = .negated ↔
      (f.petitionReceivedDate.valid = true ∧ f.reviewRulingDate.valid = true ∧
        f.reviewRulingDate.lt f.petitionReceivedDate = false ∧
        ∃ c, f.petitionReceivedDate.addMonthsClamped? 3 = some c ∧ f.reviewRulingDate.le c = false) ∧
      (f.specialCircumstances = .negated ∨ f.presidentApprovedExtension = .negated)) ∧
    ((art215RetrialReviewAndCourtLevel.expected f).ruleRetrial = .established ↔
      f.conformsToRetrialConditions = .established) ∧
    ((art215RetrialReviewAndCourtLevel.expected f).ruleRetrial = .negated ↔
      f.conformsToRetrialConditions = .negated) ∧
    ((art215RetrialReviewAndCourtLevel.expected f).ruleDismiss = .established ↔
      f.conformsToRetrialConditions = .negated) ∧
    ((art215RetrialReviewAndCourtLevel.expected f).ruleDismiss = .negated ↔
      f.conformsToRetrialConditions = .established) ∧
    ((art215RetrialReviewAndCourtLevel.expected f).retrialCourtLevelCompliant = .established ↔
      f.triedByIntermediateOrAbove = .established ∨ f.partyChoseBasicCourtUnderArt210 = .established) ∧
    ((art215RetrialReviewAndCourtLevel.expected f).retrialCourtLevelCompliant = .negated ↔
      f.triedByIntermediateOrAbove = .negated ∧ f.partyChoseBasicCourtUnderArt210 = .negated) := by
  simp [art215RetrialReviewAndCourtLevel, LegalModel.literal, withinCalendarMonths_spec,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第 216 条：六个月再审申请期间及“调解书是否适用”双候选读法 -/

/-- 第 216 条关联的生效法律文书类别（判决、裁定及第 212 条调解书）。 -/
@[legal_model, legal_non_action] inductive Art216Instrument where
  | judgment
  | ruling
  | mediationStatement
  deriving DecidableEq, Repr

@[legal_model] def art216Instruments : LegalModel (List Art216Instrument) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 216) "1"
      "当事人申请再审，应当在判决、裁定发生法律效力后六个月内提出；有本法第二百一十一条第一项、第三项、第十二项、第十三项规定情形的，自知道或者应当知道之日起六个月内提出。")
    "第216条正面文本明列“判决、裁定”发生法律效力后六个月内提出（及第211条第1/3/12/13项自知道或应当知道起六个月），未明文写入第212条“调解书”。"
    "关于第212条调解书申请再审是否适用本条六个月期间，本模型并列刻画文义留白读法与体系类推读法两项未核验候选（实务配套见民诉法司法解释第381条）。"
    [.judgment, .ruling, .mediationStatement]

@[legal_model] def art216InstrumentTerms : LegalModel.EnumerationMapping art216Instruments :=
  art216Instruments.mapEntries [
    ("判决", [.judgment]),
    ("裁定", [.ruling]),
    ("当事人申请再审", [.mediationStatement])
  ]

/-- 第 216 条：六个月再审申请期限输入。 -/
@[legal_model] structure Art216Facts where
  instrument : Art216Instrument
  hasSpecialGround1_3_12_13 : FactStatus
  effectiveDate : Ymd
  knownOrOughtToKnowDate : Ymd
  applicationDate : Ymd
  deriving DecidableEq, Repr

/-- 第 216 条双候选输出：文义限缩读法（调解书留白未决）与体系类推读法（调解书同等适用生效后六个月）。 -/
@[legal_model] structure Art216Outcome where
  literalTextReading : FactStatus
  systematicMediationIncludedReading : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art216RetrialSixMonthWindow : LegalModel (Art216Facts → Art216Outcome) :=
  art216Instruments.withExpected
    (fun f =>
      let fromEff := withinCalendarMonths f.effectiveDate f.applicationDate 6
      let fromKnow := withinCalendarMonths f.knownOrOughtToKnowDate f.applicationDate 6
      let jrWindow :=
        (f.hasSpecialGround1_3_12_13.not.and fromEff).or
          (f.hasSpecialGround1_3_12_13.and fromKnow)
      let literalRes := match f.instrument with
        | .judgment | .ruling => jrWindow
        | .mediationStatement => .undetermined
      let systematicRes := match f.instrument with
        | .judgment | .ruling => jrWindow
        | .mediationStatement => fromEff
      ⟨literalRes, systematicRes⟩)
    "对判决、裁定申请再审，一般情形自生效起六个月内提出，具第211条第1/3/12/13项情形的改自知道或应当知道起六个月内提出；对调解书则并列呈现法条文义留白（未决）与体系类推（生效后六个月）双候选读法。"
    "采用精确公历月（`Ymd.addMonthsClamped? 6`）；民诉法司法解释第381条将调解书再审期间类推为生效后六个月，但成文法典正文存在显性文本省略。"

/-- 第 216 条双候选读法登记（均标记 `.unverified`，留交法学复核定性）。 -/
@[legal_model] def art216Candidates :
    LegalModel (Candidate Art216Facts × Candidate Art216Facts) :=
  art216Instruments.withExpected
    ( { id := "art216_literal_judgment_ruling_only"
        provisionId := "cn_09_003#art216p1"
        methods := [.literal]
        basis := {
          kind := .statutoryText
          sourceTitle := "中华人民共和国民事诉讼法（2023年修正）第216条"
          effectiveDate := some 20240101
          scopeNote := "严格依第216条字面“判决、裁定”，对第212条调解书申请再审期间在本法典正文内保持未决留白。"
        }
        status := .unverified
        applies := fun f => f.effectiveDate.valid = true ∧ f.applicationDate.valid = true
        holds := fun f => (art216RetrialSixMonthWindow.expected f).literalTextReading = .established },
      { id := "art216_systematic_include_mediation"
        provisionId := "cn_09_003#art216p1"
        methods := [.systematic]
        basis := {
          kind := .judicialInterpretation
          sourceTitle := "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释（2022年修正）第381条"
          effectiveDate := some 20220410
          scopeNote := "结合第212条及配套司法解释体系类推，将生效调解书的再审申请同等纳入生效后六个月期限规制。"
        }
        status := .unverified
        applies := fun f => f.effectiveDate.valid = true ∧ f.applicationDate.valid = true
        holds := fun f =>
          (art216RetrialSixMonthWindow.expected f).systematicMediationIncludedReading = .established } )
    "并列记录第216条对调解书再审期间的文义留白与体系类推两项未核验候选读法。"
    "仅作待法学复核分歧留痕。"

theorem art216_full_tristate_spec (f : Art216Facts) :
    (match f.instrument with
     | .judgment | .ruling =>
       (art216RetrialSixMonthWindow.expected f).literalTextReading =
         (art216RetrialSixMonthWindow.expected f).systematicMediationIncludedReading ∧
       ((art216RetrialSixMonthWindow.expected f).literalTextReading = .established ↔
         (f.hasSpecialGround1_3_12_13 = .negated ∧
           withinCalendarMonths f.effectiveDate f.applicationDate 6 = .established) ∨
         (f.hasSpecialGround1_3_12_13 = .established ∧
           withinCalendarMonths f.knownOrOughtToKnowDate f.applicationDate 6 = .established)) ∧
       ((art216RetrialSixMonthWindow.expected f).literalTextReading = .negated ↔
         (f.hasSpecialGround1_3_12_13 = .established ∨
           withinCalendarMonths f.effectiveDate f.applicationDate 6 = .negated) ∧
         (f.hasSpecialGround1_3_12_13 = .negated ∨
           withinCalendarMonths f.knownOrOughtToKnowDate f.applicationDate 6 = .negated))
     | .mediationStatement =>
       (art216RetrialSixMonthWindow.expected f).literalTextReading = .undetermined ∧
       ((art216RetrialSixMonthWindow.expected f).systematicMediationIncludedReading = .established ↔
         f.effectiveDate.valid = true ∧ f.applicationDate.valid = true ∧
         f.applicationDate.lt f.effectiveDate = false ∧
         ∃ c, f.effectiveDate.addMonthsClamped? 6 = some c ∧ f.applicationDate.le c = true) ∧
       ((art216RetrialSixMonthWindow.expected f).systematicMediationIncludedReading = .negated ↔
         f.effectiveDate.valid = true ∧ f.applicationDate.valid = true ∧
         f.applicationDate.lt f.effectiveDate = false ∧
         ∃ c, f.effectiveDate.addMonthsClamped? 6 = some c ∧ f.applicationDate.le c = false)) := by
  cases hi : f.instrument <;>
    simp [art216RetrialSixMonthWindow, LegalModel.withExpected, hi, withinCalendarMonths_spec,
      FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
      fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
      fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第 216 条双候选读法精确分歧域全称定理：两读法产生实质分歧当且仅当文书为调解书且生效日与申请日构成合法顺序公历日期。 -/
theorem art216_mediation_gap_exact_disagreement_domain (f : Art216Facts) :
    (art216RetrialSixMonthWindow.expected f).literalTextReading ≠
      (art216RetrialSixMonthWindow.expected f).systematicMediationIncludedReading ↔
      (f.instrument = .mediationStatement ∧
        withinCalendarMonths f.effectiveDate f.applicationDate 6 ≠ .undetermined) := by
  cases hi : f.instrument with
  | judgment | ruling =>
    simp [art216RetrialSixMonthWindow, LegalModel.withExpected, hi]
  | mediationStatement =>
    simp [art216RetrialSixMonthWindow, LegalModel.withExpected, hi, ne_comm]

/-- 第 216 条非重言分歧见证：判决按期双成立、判决逾期双否定、调解书六个月内与逾期均出现明确分歧，
且两项 `Candidate.holds` 在共同适用域上均非恒真/恒假并直接满足 `DisagreeOn`。 -/
theorem art216_non_tautological_witnesses :
    art216RetrialSixMonthWindow.expected
      ⟨.judgment, .negated, ⟨2024, 1, 31⟩, ⟨2024, 1, 31⟩, ⟨2024, 7, 31⟩⟩ =
      ⟨.established, .established⟩ ∧
    art216RetrialSixMonthWindow.expected
      ⟨.judgment, .negated, ⟨2024, 1, 31⟩, ⟨2024, 1, 31⟩, ⟨2024, 8, 1⟩⟩ =
      ⟨.negated, .negated⟩ ∧
    art216RetrialSixMonthWindow.expected
      ⟨.mediationStatement, .negated, ⟨2024, 1, 31⟩, ⟨2024, 1, 31⟩, ⟨2024, 7, 31⟩⟩ =
      ⟨.undetermined, .established⟩ ∧
    art216RetrialSixMonthWindow.expected
      ⟨.mediationStatement, .negated, ⟨2024, 1, 31⟩, ⟨2024, 1, 31⟩, ⟨2024, 8, 1⟩⟩ =
      ⟨.undetermined, .negated⟩ ∧
    DisagreeOn art216Candidates.expected.1.applies
      art216Candidates.expected.1.holds art216Candidates.expected.2.holds := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  refine ⟨⟨.mediationStatement, .negated, ⟨2024, 1, 31⟩, ⟨2024, 1, 31⟩, ⟨2024, 7, 31⟩⟩,
    ⟨by decide, by decide⟩, Or.inr ⟨?_, ?_⟩⟩
  · simp only [art216Candidates, LegalModel.withExpected]; decide
  · simp only [art216Candidates, LegalModel.withExpected]; decide

/-! ## 第 217 条：决定再审裁定中止执行及六类民生给付除外 -/

/-- 第 217 条明列的六类可以不中止执行的民生给付案件类别。 -/
@[legal_model, legal_non_action] inductive Art217NonStayCategory where
  | elderlySupport
  | spousalSupport
  | childSupport
  | pensionBenefits
  | medicalExpenses
  | laborRemuneration
  deriving DecidableEq, Repr

@[legal_model] def art217NonStayCategories : LegalModel (List Art217NonStayCategory) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 217) "1"
      "按照审判监督程序决定再审的案件，裁定中止原判决、裁定、调解书的执行，但追索赡养费、扶养费、抚养费、抚恤金、医疗费用、劳动报酬等案件，可以不中止执行。")
    "决定再审原则上应当裁定中止原生效文书执行；但追索赡养费、扶养费、抚养费、抚恤金、医疗费用、劳动报酬等民生给付案件可不中止执行。"
    "“等”字允许存在同类紧迫民生例外，模型单设 `otherLivelihoodException` 保持开放列举忠实性。"
    [.elderlySupport, .spousalSupport, .childSupport,
     .pensionBenefits, .medicalExpenses, .laborRemuneration]

@[legal_model] def art217NonStayCategoryTerms : LegalModel.EnumerationMapping art217NonStayCategories :=
  art217NonStayCategories.mapAtoms [
    ("追索赡养费", .elderlySupport),
    ("扶养费", .spousalSupport),
    ("抚养费", .childSupport),
    ("抚恤金", .pensionBenefits),
    ("医疗费用", .medicalExpenses),
    ("劳动报酬", .laborRemuneration)
  ]

/-- 第 217 条：再审中止执行与民生例外输入。 -/
@[legal_model] structure Art217Facts where
  retrialDecided : FactStatus
  matchesListedCategory : Art217NonStayCategory → FactStatus
  otherLivelihoodException : FactStatus

/-- 第 217 条输出：原则须中止执行、可不中止执行例外成立、以及强制必须中止执行。 -/
@[legal_model] structure Art217Outcome where
  nonStayExceptionAvailable : FactStatus
  mandatoryStayRequired : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art217RetrialStayOfExecution : LegalModel (Art217Facts → Art217Outcome) :=
  art217NonStayCategories.withExpected
    (fun f =>
      let listed := fsAny (art217NonStayCategories.expected.map f.matchesListedCategory)
      let exc := f.retrialDecided.and (listed.or f.otherLivelihoodException)
      let mustStay := f.retrialDecided.and (listed.or f.otherLivelihoodException).not
      ⟨exc, mustStay⟩)
    "决定再审时，非属民生给付例外的必须裁定中止原判决、裁定、调解书的执行；属六类或同类民生给付案件的，法院可裁量不中止执行。"
    "与第210条“申请再审不停止执行”形成鲜明阶段分界：裁定再审前不停止，裁定再审后原则中止。"

theorem art217_full_tristate_spec (f : Art217Facts) :
    ((art217RetrialStayOfExecution.expected f).nonStayExceptionAvailable = .established ↔
      f.retrialDecided = .established ∧
      ((∃ c : Art217NonStayCategory, f.matchesListedCategory c = .established) ∨
        f.otherLivelihoodException = .established)) ∧
    ((art217RetrialStayOfExecution.expected f).nonStayExceptionAvailable = .negated ↔
      f.retrialDecided = .negated ∨
      ((∀ c : Art217NonStayCategory, f.matchesListedCategory c = .negated) ∧
        f.otherLivelihoodException = .negated)) ∧
    ((art217RetrialStayOfExecution.expected f).mandatoryStayRequired = .established ↔
      f.retrialDecided = .established ∧
      (∀ c : Art217NonStayCategory, f.matchesListedCategory c = .negated) ∧
      f.otherLivelihoodException = .negated) ∧
    ((art217RetrialStayOfExecution.expected f).mandatoryStayRequired = .negated ↔
      f.retrialDecided = .negated ∨
      (∃ c : Art217NonStayCategory, f.matchesListedCategory c = .established) ∨
      f.otherLivelihoodException = .established) := by
  have hmem : ∀ c : Art217NonStayCategory, c ∈ art217NonStayCategories.expected := by
    intro c; cases c <;> decide
  have hex : fsAny (art217NonStayCategories.expected.map f.matchesListedCategory) = .established ↔
      ∃ c : Art217NonStayCategory, f.matchesListedCategory c = .established := by
    simp only [fs_any_eq_established_iff, List.mem_map]
    exact ⟨fun ⟨_, ⟨c, _, rfl⟩, hc⟩ => ⟨c, hc⟩, fun ⟨c, hc⟩ => ⟨f.matchesListedCategory c, ⟨c, hmem c, rfl⟩, hc⟩⟩
  have hneg : fsAny (art217NonStayCategories.expected.map f.matchesListedCategory) = .negated ↔
      ∀ c : Art217NonStayCategory, f.matchesListedCategory c = .negated := by
    simp only [fs_any_eq_negated_iff, List.mem_map]
    exact ⟨fun h c => h (f.matchesListedCategory c) ⟨c, hmem c, rfl⟩,
      fun h _ ⟨c, _, heq⟩ => heq ▸ h c⟩
  simp [art217RetrialStayOfExecution, LegalModel.withExpected,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff, hex, hneg]

/-! ## 第 218 条：再审适用程序、上诉权分化及另行组成合议庭 -/

/-- 第 218 条：再审审理程序与合议庭组成输入。 -/
@[legal_model] structure Art218Facts where
  effectiveDecisionByFirstInstance : FactStatus
  broughtUpByHigherCourt : FactStatus
  deriving DecidableEq, Repr

/-- 第 218 条输出：按一审程序可上诉、按二审程序即生效及必须另行组成合议庭。 -/
@[legal_model] structure Art218Outcome where
  firstInstanceProcedureAndAppealable : FactStatus
  secondInstanceProcedureAndFinal : FactStatus
  newCollegialPanelRequired : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art218RetrialProcedureAndPanel : LegalModel (Art218Facts → Art218Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 218) "1-2"
      "人民法院按照审判监督程序再审的案件，发生法律效力的判决、裁定是由第一审法院作出的，按照第一审程序审理，所作的判决、裁定，当事人可以上诉；发生法律效力的判决、裁定是由第二审法院作出的，按照第二审程序审理，所作的判决、裁定，是发生法律效力的判决、裁定；上级人民法院按照审判监督程序提审的，按照第二审程序审理，所作的判决、裁定是发生法律效力的判决、裁定。\n人民法院审理再审案件，应当另行组成合议庭。")
    "原生效裁判由一审法院作出且非上级院提审的按一审程序审理并可上诉；由二审法院作出或上级院提审的按二审程序审理且所作裁判即生效；审理再审案件一律须另行组成合议庭。"
    "上级院提审优先按二审程序一审终审，即便原生效裁判由一审法院作出。"
    (fun f =>
      let firstProc := f.effectiveDecisionByFirstInstance.and f.broughtUpByHigherCourt.not
      let secondProc := f.effectiveDecisionByFirstInstance.not.or f.broughtUpByHigherCourt
      ⟨firstProc, secondProc, .established⟩)
    (externalFacts := ["原生效判决/裁定是否由第一审法院作出", "本案是否由上级人民法院提审"])

theorem art218_full_tristate_spec (f : Art218Facts) :
    ((art218RetrialProcedureAndPanel.expected f).firstInstanceProcedureAndAppealable = .established ↔
      f.effectiveDecisionByFirstInstance = .established ∧ f.broughtUpByHigherCourt = .negated) ∧
    ((art218RetrialProcedureAndPanel.expected f).firstInstanceProcedureAndAppealable = .negated ↔
      f.effectiveDecisionByFirstInstance = .negated ∨ f.broughtUpByHigherCourt = .established) ∧
    ((art218RetrialProcedureAndPanel.expected f).secondInstanceProcedureAndFinal = .established ↔
      f.effectiveDecisionByFirstInstance = .negated ∨ f.broughtUpByHigherCourt = .established) ∧
    ((art218RetrialProcedureAndPanel.expected f).secondInstanceProcedureAndFinal = .negated ↔
      f.effectiveDecisionByFirstInstance = .established ∧ f.broughtUpByHigherCourt = .negated) ∧
    ((art218RetrialProcedureAndPanel.expected f).newCollegialPanelRequired = .established) := by
  simp [art218RetrialProcedureAndPanel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第 219–224 条：人民检察院抗诉与检察建议监督程序 -/

/-- 第 219 条：检察机关抗诉与检察建议权限输入。 -/
@[legal_model] structure Art219Facts where
  isSppOrHigherProcuratorate : FactStatus
  isLocalSameLevelProcuratorate : FactStatus
  hasArt211Ground : FactStatus
  mediationHarmsStateOrPublicInterest : FactStatus
  judgeUnlawfulActInOtherProcedure : FactStatus
  deriving DecidableEq, Repr

/-- 第 219 条输出：应当抗诉、可向同级法院提检察建议或提请上级抗诉、及其他审判程序违法行为检察建议权。 -/
@[legal_model] structure Art219Outcome where
  mandatoryProtest : FactStatus
  localRecommendationOrRequestProtestPermitted : FactStatus
  otherProcedureIllegalActRecommendationPermitted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art219ProcuratorialSupervision : LegalModel (Art219Facts → Art219Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 219) "1-3"
      "最高人民检察院对各级人民法院已经发生法律效力的判决、裁定，上级人民检察院对下级人民法院已经发生法律效力的判决、裁定，发现有本法第二百一十一条规定情形之一的，或者发现调解书损害国家利益、社会公共利益的，应当提出抗诉。\n地方各级人民检察院对同级人民法院已经发生法律效力的判决、裁定，发现有本法第二百一十一条规定情形之一的，或者发现调解书损害国家利益、社会公共利益的，可以向同级人民法院提出检察建议，并报上级人民检察院备案；也可以提请上级人民检察院向同级人民法院提出抗诉。\n各级人民检察院对审判监督程序以外的其他审判程序中审判人员的违法行为，有权向同级人民法院提出检察建议。")
    "最高检或上级检对下级院生效裁判发现第211条情形或调解书损害国家/社会公共利益的应当抗诉；地方检对同级院可提检察建议（报上级检备案）或提请上级抗诉；各级检对其他审判程序审判人员违法行为有权向同级院提检察建议。"
    "对调解书监督以损害国家利益或社会公共利益为限，有别于第212条当事人私益申请再审。"
    (fun f =>
      let trigger := f.hasArt211Ground.or f.mediationHarmsStateOrPublicInterest
      ⟨f.isSppOrHigherProcuratorate.and trigger,
       f.isLocalSameLevelProcuratorate.and trigger,
       f.judgeUnlawfulActInOtherProcedure⟩)
    (externalFacts := ["监督机关为最高检/上级检还是同级地方检", "是否具备第211条再审事由", "调解书是否损害国家利益或社会公共利益", "其他审判程序中是否存在审判人员违法行为"])

theorem art219_full_tristate_spec (f : Art219Facts) :
    ((art219ProcuratorialSupervision.expected f).mandatoryProtest = .established ↔
      f.isSppOrHigherProcuratorate = .established ∧
      (f.hasArt211Ground = .established ∨ f.mediationHarmsStateOrPublicInterest = .established)) ∧
    ((art219ProcuratorialSupervision.expected f).mandatoryProtest = .negated ↔
      f.isSppOrHigherProcuratorate = .negated ∨
      (f.hasArt211Ground = .negated ∧ f.mediationHarmsStateOrPublicInterest = .negated)) ∧
    ((art219ProcuratorialSupervision.expected f).localRecommendationOrRequestProtestPermitted = .established ↔
      f.isLocalSameLevelProcuratorate = .established ∧
      (f.hasArt211Ground = .established ∨ f.mediationHarmsStateOrPublicInterest = .established)) ∧
    ((art219ProcuratorialSupervision.expected f).localRecommendationOrRequestProtestPermitted = .negated ↔
      f.isLocalSameLevelProcuratorate = .negated ∨
      (f.hasArt211Ground = .negated ∧ f.mediationHarmsStateOrPublicInterest = .negated)) ∧
    ((art219ProcuratorialSupervision.expected f).otherProcedureIllegalActRecommendationPermitted = .established ↔
      f.judgeUnlawfulActInOtherProcedure = .established) ∧
    ((art219ProcuratorialSupervision.expected f).otherProcedureIllegalActRecommendationPermitted = .negated ↔
      f.judgeUnlawfulActInOtherProcedure = .negated) := by
  simp [art219ProcuratorialSupervision, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 第 220 条明列的当事人向人民检察院申请检察建议或抗诉的三类前置情形。 -/
@[legal_model, legal_non_action] inductive Art220Trigger where
  | retrialApplicationDismissed
  | retrialReviewOverdue
  | retrialDecisionManifestlyErroneous
  deriving DecidableEq, Repr

@[legal_model] def art220Triggers : LegalModel (List Art220Trigger) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 220) "1"
      "有下列情形之一的，当事人可以向人民检察院申请检察建议或者抗诉：\n（一）人民法院驳回再审申请的；\n（二）人民法院逾期未对再审申请作出裁定的；\n（三）再审判决、裁定有明显错误的。")
    "第220条第1款确立法院再审救济前置原则，仅在驳回再审申请、逾期未裁定或再审裁判明显错误三类情形下允许向检察院申请监督。"
    "当事人在检察院作出决定后不得再次向检察院申请（第220条第2款）。"
    [.retrialApplicationDismissed, .retrialReviewOverdue, .retrialDecisionManifestlyErroneous]

@[legal_model] def art220TriggerTerms : LegalModel.EnumerationMapping art220Triggers :=
  art220Triggers.mapAtoms [
    ("人民法院驳回再审申请的", .retrialApplicationDismissed),
    ("人民法院逾期未对再审申请作出裁定的", .retrialReviewOverdue),
    ("再审判决、裁定有明显错误的", .retrialDecisionManifestlyErroneous)
  ]

/-- 第 220 条：向检察院申请监督、三个月审查及一次性限制输入。 -/
@[legal_model] structure Art220Facts where
  triggerPresent : Art220Trigger → FactStatus
  alreadyAppliedPreviously : FactStatus
  applicationDate : Ymd
  procuratorateDecisionDate : Ymd

/-- 第 220 条输出：允许申请、检察院三个月内审查合规及禁止再次申请红线。 -/
@[legal_model] structure Art220Outcome where
  applicationPermitted : FactStatus
  procuratorateReviewWithinThreeMonths : FactStatus
  reapplicationBarred : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art220ProcuratorialApplicationAndLimit :
    LegalModel (Art220Facts → Art220Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 220) "2"
      "人民检察院对当事人的申请应当在三个月内进行审查，作出提出或者不予提出检察建议或者抗诉的决定。当事人不得再次向人民检察院申请检察建议或者抗诉。")
    "满足第220条第1款三类前置情形之一且非重复申请的，当事人可向检察院申请检察建议或抗诉；检察院须在三个公历月内审查并作出决定，当事人不得再次申请。"
    "采用精确公历月（`Ymd.addMonthsClamped? 3`）；一次性限制防止无休止重复申诉。"
    (fun f =>
      let hasTrig := fsAny (art220Triggers.expected.map f.triggerPresent)
      ⟨hasTrig.and f.alreadyAppliedPreviously.not,
       withinCalendarMonths f.applicationDate f.procuratorateDecisionDate 3,
       f.alreadyAppliedPreviously⟩)
    (supporting := [art220Triggers.asRelatedSupport "第220条第1款三类前置情形。"])
    (externalFacts := ["是否具备三类前置情形之一", "当事人此前是否已向人民检察院申请过检察建议或抗诉", "申请公历日与检察院作出决定公历日"])

theorem art220_full_tristate_spec (f : Art220Facts) :
    ((art220ProcuratorialApplicationAndLimit.expected f).applicationPermitted = .established ↔
      (∃ t : Art220Trigger, f.triggerPresent t = .established) ∧
      f.alreadyAppliedPreviously = .negated) ∧
    ((art220ProcuratorialApplicationAndLimit.expected f).applicationPermitted = .negated ↔
      (∀ t : Art220Trigger, f.triggerPresent t = .negated) ∨
      f.alreadyAppliedPreviously = .established) ∧
    ((art220ProcuratorialApplicationAndLimit.expected f).procuratorateReviewWithinThreeMonths = .established ↔
      f.applicationDate.valid = true ∧ f.procuratorateDecisionDate.valid = true ∧
      f.procuratorateDecisionDate.lt f.applicationDate = false ∧
      ∃ c, f.applicationDate.addMonthsClamped? 3 = some c ∧ f.procuratorateDecisionDate.le c = true) ∧
    ((art220ProcuratorialApplicationAndLimit.expected f).procuratorateReviewWithinThreeMonths = .negated ↔
      f.applicationDate.valid = true ∧ f.procuratorateDecisionDate.valid = true ∧
      f.procuratorateDecisionDate.lt f.applicationDate = false ∧
      ∃ c, f.applicationDate.addMonthsClamped? 3 = some c ∧ f.procuratorateDecisionDate.le c = false) ∧
    ((art220ProcuratorialApplicationAndLimit.expected f).reapplicationBarred = .established ↔
      f.alreadyAppliedPreviously = .established) ∧
    ((art220ProcuratorialApplicationAndLimit.expected f).reapplicationBarred = .negated ↔
      f.alreadyAppliedPreviously = .negated) := by
  have hmem : ∀ t : Art220Trigger, t ∈ art220Triggers.expected := by
    intro t; cases t <;> decide
  have hex : fsAny (art220Triggers.expected.map f.triggerPresent) = .established ↔
      ∃ t : Art220Trigger, f.triggerPresent t = .established := by
    simp only [fs_any_eq_established_iff, List.mem_map]
    exact ⟨fun ⟨_, ⟨t, _, rfl⟩, ht⟩ => ⟨t, ht⟩, fun ⟨t, ht⟩ => ⟨f.triggerPresent t, ⟨t, hmem t, rfl⟩, ht⟩⟩
  have hneg : fsAny (art220Triggers.expected.map f.triggerPresent) = .negated ↔
      ∀ t : Art220Trigger, f.triggerPresent t = .negated := by
    simp only [fs_any_eq_negated_iff, List.mem_map]
    exact ⟨fun h t => h (f.triggerPresent t) ⟨t, hmem t, rfl⟩,
      fun h _ ⟨t, _, heq⟩ => heq ▸ h t⟩
  simp [art220ProcuratorialApplicationAndLimit, LegalModel.literal, withinCalendarMonths_spec,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff, hex, hneg]

/-- 第 221 条：检察机关调查核实权输入。 -/
@[legal_model] structure Art221Facts where
  neededForSupervisionDuty : FactStatus
  targetIsPartyOrNonParty : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art221ProcuratorialInvestigation : LegalModel (Art221Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 221) "1"
      "人民检察院因履行法律监督职责提出检察建议或者抗诉的需要，可以向当事人或者案外人调查核实有关情况。")
    "人民检察院因履行法律监督职责提出检察建议或抗诉需要，有权向当事人或案外人调查核实有关情况。"
    "具体调查核实手段与程序限制见人民检察院民事诉讼监督规则。"
    (fun f => f.neededForSupervisionDuty.and f.targetIsPartyOrNonParty)
    (externalFacts := ["是否因履行法律监督职责提出检察建议或抗诉需要", "调查对象是否为当事人或者案外人"])

theorem art221_full_tristate_spec (f : Art221Facts) :
    (art221ProcuratorialInvestigation.expected f = .established ↔
      f.neededForSupervisionDuty = .established ∧ f.targetIsPartyOrNonParty = .established) ∧
    (art221ProcuratorialInvestigation.expected f = .negated ↔
      f.neededForSupervisionDuty = .negated ∨ f.targetIsPartyOrNonParty = .negated) := by
  simp [art221ProcuratorialInvestigation, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-- 第 222 条：接受抗诉后三十日裁定再审及交下一级法院再审限制输入。 -/
@[legal_model] structure Art222Facts where
  protestReceivedDate : Ymd
  retrialRulingDate : Ymd
  hasArt211Grounds1To5 : FactStatus
  alreadyRetriedByThatLowerCourt : FactStatus
  deriving DecidableEq, Repr

/-- 第 222 条输出：三十日内作出再审裁定及可交下一级法院再审（经该院再审除外）。 -/
@[legal_model] structure Art222Outcome where
  retrialRulingWithinThirtyDays : FactStatus
  delegateToLowerCourtPermitted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art222ProtestRetrialAndDelegation : LegalModel (Art222Facts → Art222Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 222) "1"
      "人民检察院提出抗诉的案件，接受抗诉的人民法院应当自收到抗诉书之日起三十日内作出再审的裁定；有本法第二百一十一条第一项至第五项规定情形之一的，可以交下一级人民法院再审，但经该下一级人民法院再审的除外。")
    "接受抗诉的法院须自收到抗诉书之日起30日内作出再审裁定；仅具第211条第1至5项事实证据事由且未经该下一级法院再审过的，方可交下一级法院再审。"
    "具第211条第6至13项事由或已由该下一级法院再审过的案件，接受抗诉法院不得再交办该下级院。"
    (fun f =>
      ⟨withinCalendarDays f.protestReceivedDate f.retrialRulingDate 30,
       f.hasArt211Grounds1To5.and f.alreadyRetriedByThatLowerCourt.not⟩)
    (externalFacts := ["收到抗诉书公历日与作出再审裁定日", "是否具第211条第1至5项情形之一", "案件是否已经该下一级人民法院再审"])

theorem art222_full_tristate_spec (f : Art222Facts) :
    ((art222ProtestRetrialAndDelegation.expected f).retrialRulingWithinThirtyDays = .established ↔
      f.protestReceivedDate.valid = true ∧ f.retrialRulingDate.valid = true ∧
      f.retrialRulingDate.lt f.protestReceivedDate = false ∧
      ∃ c, f.protestReceivedDate.addDays? 30 = some c ∧ f.retrialRulingDate.le c = true) ∧
    ((art222ProtestRetrialAndDelegation.expected f).retrialRulingWithinThirtyDays = .negated ↔
      f.protestReceivedDate.valid = true ∧ f.retrialRulingDate.valid = true ∧
      f.retrialRulingDate.lt f.protestReceivedDate = false ∧
      ∃ c, f.protestReceivedDate.addDays? 30 = some c ∧ f.retrialRulingDate.le c = false) ∧
    ((art222ProtestRetrialAndDelegation.expected f).delegateToLowerCourtPermitted = .established ↔
      f.hasArt211Grounds1To5 = .established ∧ f.alreadyRetriedByThatLowerCourt = .negated) ∧
    ((art222ProtestRetrialAndDelegation.expected f).delegateToLowerCourtPermitted = .negated ↔
      f.hasArt211Grounds1To5 = .negated ∨ f.alreadyRetriedByThatLowerCourt = .established) := by
  simp [art222ProtestRetrialAndDelegation, LegalModel.literal, withinCalendarDays_spec,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第 223 条：决定抗诉须制作抗诉书输入。 -/
@[legal_model] structure Art223Facts where
  procuratorateDecidedToProtest : FactStatus
  writtenProtestPrepared : FactStatus
  deriving DecidableEq, Repr

/-- 第 223 条输出：制作抗诉书义务触发及形式合规。 -/
@[legal_model] structure Art223Outcome where
  writtenProtestRequired : FactStatus
  protestFormCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art223WrittenProtest : LegalModel (Art223Facts → Art223Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 223) "1"
      "人民检察院决定对人民法院的判决、裁定、调解书提出抗诉的，应当制作抗诉书。")
    "人民检察院决定提出抗诉的，必须制作书面抗诉书。"
    "书面抗诉书是启动第222条三十日再审裁定期间的形式载体。"
    (fun f => ⟨f.procuratorateDecidedToProtest, f.procuratorateDecidedToProtest.and f.writtenProtestPrepared⟩)
    (externalFacts := ["人民检察院是否决定提出抗诉", "是否已制作书面抗诉书"])

theorem art223_full_tristate_spec (f : Art223Facts) :
    ((art223WrittenProtest.expected f).writtenProtestRequired = .established ↔
      f.procuratorateDecidedToProtest = .established) ∧
    ((art223WrittenProtest.expected f).writtenProtestRequired = .negated ↔
      f.procuratorateDecidedToProtest = .negated) ∧
    ((art223WrittenProtest.expected f).protestFormCompliant = .established ↔
      f.procuratorateDecidedToProtest = .established ∧ f.writtenProtestPrepared = .established) ∧
    ((art223WrittenProtest.expected f).protestFormCompliant = .negated ↔
      f.procuratorateDecidedToProtest = .negated ∨ f.writtenProtestPrepared = .negated) := by
  simp [art223WrittenProtest, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-- 第 224 条：抗诉再审通知检察院派员出庭输入。 -/
@[legal_model] structure Art224Facts where
  isProtestedRetrialCase : FactStatus
  courtNotifiedProcuratorateToAttend : FactStatus
  deriving DecidableEq, Repr

/-- 第 224 条输出：通知派员出庭义务触发及程序合规。 -/
@[legal_model] structure Art224Outcome where
  notificationRequired : FactStatus
  notificationCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art224ProcuratorateCourtAttendance : LegalModel (Art224Facts → Art224Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 224) "1"
      "人民检察院提出抗诉的案件，人民法院再审时，应当通知人民检察院派员出席法庭。")
    "对人民检察院抗诉的再审案件，人民法院开庭再审时应当通知人民检察院派员出席法庭。"
    "未依法通知检察院派员出庭构成再审程序瑕疵。"
    (fun f => ⟨f.isProtestedRetrialCase, f.isProtestedRetrialCase.and f.courtNotifiedProcuratorateToAttend⟩)
    (externalFacts := ["是否为人民检察院提出抗诉的再审案件", "法院再审时是否通知人民检察院派员出席法庭"])

theorem art224_full_tristate_spec (f : Art224Facts) :
    ((art224ProcuratorateCourtAttendance.expected f).notificationRequired = .established ↔
      f.isProtestedRetrialCase = .established) ∧
    ((art224ProcuratorateCourtAttendance.expected f).notificationRequired = .negated ↔
      f.isProtestedRetrialCase = .negated) ∧
    ((art224ProcuratorateCourtAttendance.expected f).notificationCompliant = .established ↔
      f.isProtestedRetrialCase = .established ∧ f.courtNotifiedProcuratorateToAttend = .established) ∧
    ((art224ProcuratorateCourtAttendance.expected f).notificationCompliant = .negated ↔
      f.isProtestedRetrialCase = .negated ∨ f.courtNotifiedProcuratorateToAttend = .negated) := by
  simp [art224ProcuratorateCourtAttendance, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 匿名临界回归样例 -/

example : (art213MarriageDissolutionRetrialBar.expected ⟨.established, .established⟩) = .established := by decide
example : (art218RetrialProcedureAndPanel.expected ⟨.established, .established⟩).secondInstanceProcedureAndFinal = .established := by decide
example : (art222ProtestRetrialAndDelegation.expected ⟨⟨2024, 3, 1⟩, ⟨2024, 3, 31⟩, .established, .established⟩).delegateToLowerCourtPermitted = .negated := by decide

end CnLaw.Semantics.Procedural.CivilProcedurePart2.TrialSupervision
