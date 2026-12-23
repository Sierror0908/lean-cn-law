import CnLaw.Semantics.Procedural.CriminalProcedurePart2.Common

/-!
# 《中华人民共和国刑事诉讼法》一审法庭辩论、判决与审理期限（第197–209条）

- 官方法源：《中华人民共和国刑事诉讼法》（2018年10月26日修正施行，`cn_09_001`）。
- 覆盖范围：第三编第二章第一节公诉案件后半部分（第197–209条），共 13 条。
- 建模要点：
  1. 第199条违反法庭秩序制裁：金额严格采用整数分（一千元 = `100000` 分，临界 `100000` vs `100001`）与十五日以下拘留；
  2. 第200条三种法定判决与第201条认罪认罚一般采纳及五项法定例外、量刑建议调整衔接；
  3. 第204–206条延期审理三项事由、补充侦查精确一个月（`PeriodSpec.months 1`）与中止审理四项事由；
  4. 第208条一审公诉案件二个月/至迟三个月/上级法院批准延长三个月精确公历期限，并对“二个月以内宣判，至迟不得超过三个月”
     未明示批准要件的2–3个月区间并列呈现两项 `.unverified` 候选解释及精确分歧域定理。
-/

namespace CnLaw.Semantics.Procedural.CriminalProcedurePart2.FirstInstanceTrialAndJudgment

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.TimePeriod CnLaw.LegalModel CnLaw.Interpretation
open CnLaw.Semantics.Procedural.CriminalProcedurePart2.Common

/-! ## 第197–199条：申请新证据/专门知识人、法庭辩论、最后陈述与法庭秩序制裁 -/

/-- 第197条申请新证人/物证/重新鉴定勘验及有专门知识的人出庭输入。 -/
@[legal_model] structure Art197ApplicationFacts where
  duringTrial : FactStatus
  partyOrCounselAppliedNewEvidence : FactStatus
  anySideAppliedExpertAssistant : FactStatus
  expertAssistantAttending : FactStatus
  deriving DecidableEq, Repr

/-- 第197条三项输出：法庭须对新证据/重鉴申请作决定、法庭须对有专门知识人申请作决定、有专门知识人出庭适用鉴定人规定。 -/
@[legal_auxiliary "第197条庭审申请三输出结构"]
structure Art197ApplicationOutcome where
  courtMustDecideNewEvidenceApp : FactStatus
  courtMustDecideExpertAssistantApp : FactStatus
  expertRulesApplyToAssistant : FactStatus
  deriving DecidableEq, Repr

/-- 第197条第1–4款：申请通知新证人、调取新物证、重新鉴定勘验、申请有专门知识的人出庭及准用鉴定人规定。 -/
@[legal_model] def art197EvidenceAndExpertApplications :
    LegalModel (Art197ApplicationFacts → Art197ApplicationOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 197, "1"⟩, "法庭审理过程中，当事人和辩护人、诉讼代理人有权申请通知新的证人到庭，调取新的物证，申请重新鉴定或者勘验。"⟩
    "当事人和辩护人、诉讼代理人可申请新证人/物证/重新鉴定勘验；公诉人及各方可申请有专门知识的人就鉴定意见发表意见；法庭须作出是否同意决定；有专门知识的人出庭准用鉴定人规定。"
    "限法庭审理过程中提出；是否同意由法庭实质审查，本模型核验程序回应义务与准用规则。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 197, "2"⟩, "公诉人、当事人和辩护人、诉讼代理人可以申请法庭通知有专门知识的人出庭，就鉴定人作出的鉴定意见提出意见。"⟩ "第2款有专门知识的人出庭申请。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 197, "3"⟩, "法庭对于上述申请，应当作出是否同意的决定。"⟩ "第3款法庭决定义务。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 197, "4"⟩, "第二款规定的有专门知识的人出庭，适用鉴定人的有关规定。"⟩ "第4款准用鉴定人规定。"])
    (externalFacts := ["处于庭审过程中、当事人/辩护人/代理人提出新证据或重鉴申请、各方提出有专门知识人申请、有专门知识人出庭。"])
    (fun f =>
      ⟨f.duringTrial.and f.partyOrCounselAppliedNewEvidence,
       f.duringTrial.and f.anySideAppliedExpertAssistant,
       f.expertAssistantAttending⟩)

/-- 第197条全称充要刻画。 -/
theorem art197_evidence_applications_iff (f : Art197ApplicationFacts) :
    ((art197EvidenceAndExpertApplications.expected f).courtMustDecideNewEvidenceApp = .established ↔
      f.duringTrial = .established ∧ f.partyOrCounselAppliedNewEvidence = .established) ∧
    ((art197EvidenceAndExpertApplications.expected f).courtMustDecideNewEvidenceApp = .negated ↔
      f.duringTrial = .negated ∨ f.partyOrCounselAppliedNewEvidence = .negated) ∧
    ((art197EvidenceAndExpertApplications.expected f).courtMustDecideExpertAssistantApp = .established ↔
      f.duringTrial = .established ∧ f.anySideAppliedExpertAssistant = .established) ∧
    ((art197EvidenceAndExpertApplications.expected f).courtMustDecideExpertAssistantApp = .negated ↔
      f.duringTrial = .negated ∨ f.anySideAppliedExpertAssistant = .negated) ∧
    ((art197EvidenceAndExpertApplications.expected f).expertRulesApplyToAssistant = .established ↔
      f.expertAssistantAttending = .established) ∧
    ((art197EvidenceAndExpertApplications.expected f).expertRulesApplyToAssistant = .negated ↔
      f.expertAssistantAttending = .negated) := by
  simp [art197EvidenceAndExpertApplications, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第198条定罪量刑事实调查辩论与被告人最后陈述输入。 -/
@[legal_model] structure Art198DebateAndFinalStatementFacts where
  convictionAndSentencingInvestigatedDebated : FactStatus
  presidingJudgePermittedDebate : FactStatus
  debateDeclaredClosed : FactStatus
  deriving DecidableEq, Repr

/-- 第198条三项输出：定罪量刑调查辩论义务完备、各方发表意见与互相辩论许可成立、被告人最后陈述权利触发。 -/
@[legal_auxiliary "第198条法庭辩论与最后陈述三输出结构"]
structure Art198DebateAndFinalStatementOutcome where
  convictionSentencingReviewCompliant : FactStatus
  mutualDebatePermitted : FactStatus
  defendantFinalStatementRightUnlocked : FactStatus
  deriving DecidableEq, Repr

/-- 第198条第1–3款：定罪量刑事实证据均应调查辩论、经审判长许可互相辩论、辩论终结后被告人享有最后陈述权。 -/
@[legal_model] def art198DebateAndFinalStatement :
    LegalModel (Art198DebateAndFinalStatementFacts → Art198DebateAndFinalStatementOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 198, "1"⟩, "法庭审理过程中，对与定罪、量刑有关的事实、证据都应当进行调查、辩论。"⟩
    "定罪与量刑相关事实证据均须经法庭调查和辩论；经审判长许可方可发表意见并互相辩论；审判长宣布辩论终结后触发被告人最后陈述权。"
    "最后陈述权属不可剥夺程序权利，简易与速裁程序仍明文保留（第219、224条）。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 198, "2"⟩, "经审判长许可，公诉人、当事人和辩护人、诉讼代理人可以对证据和案件情况发表意见并且可以互相辩论。"⟩ "第2款经许可互相辩论。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 198, "3"⟩, "审判长在宣布辩论终结后，被告人有最后陈述的权利。"⟩ "第3款被告人最后陈述权。"])
    (externalFacts := ["定罪量刑事实证据已调查辩论、审判长许可辩论、审判长宣布辩论终结。"])
    (fun f => ⟨f.convictionAndSentencingInvestigatedDebated, f.presidingJudgePermittedDebate, f.debateDeclaredClosed⟩)

/-- 第198条全称充要刻画。 -/
theorem art198_debate_final_statement_iff (f : Art198DebateAndFinalStatementFacts) :
    ((art198DebateAndFinalStatement.expected f).convictionSentencingReviewCompliant = .established ↔
      f.convictionAndSentencingInvestigatedDebated = .established) ∧
    ((art198DebateAndFinalStatement.expected f).convictionSentencingReviewCompliant = .negated ↔
      f.convictionAndSentencingInvestigatedDebated = .negated) ∧
    ((art198DebateAndFinalStatement.expected f).mutualDebatePermitted = .established ↔
      f.presidingJudgePermittedDebate = .established) ∧
    ((art198DebateAndFinalStatement.expected f).mutualDebatePermitted = .negated ↔
      f.presidingJudgePermittedDebate = .negated) ∧
    ((art198DebateAndFinalStatement.expected f).defendantFinalStatementRightUnlocked = .established ↔
      f.debateDeclaredClosed = .established) ∧
    ((art198DebateAndFinalStatement.expected f).defendantFinalStatementRightUnlocked = .negated ↔
      f.debateDeclaredClosed = .negated) := by
  simp [art198DebateAndFinalStatement]

/-- 第199条违反法庭秩序制裁输入（罚款金额单位为整数“分”，`100000` 分 = 1000 元）。 -/
@[legal_model] structure Art199CourtOrderFacts where
  violatedCourtOrder : FactStatus
  refusedToStopAfterWarning : FactStatus
  seriousCircumstance : FactStatus
  presidentApproved : FactStatus
  fineFen : Option Nat
  detentionDays : Option Nat
  constitutesCrime : FactStatus
  deriving DecidableEq, Repr

/-- 第199条五项输出：警告制止、强行带出法庭、1000元（100000分）以下罚款合限、15日以下拘留合限、构成犯罪追刑责。 -/
@[legal_auxiliary "第199条法庭秩序制裁五输出结构"]
structure Art199CourtOrderOutcome where
  mustWarnAndStop : FactStatus
  mayForciblyRemove : FactStatus
  fineWithin1000YuanAuthorized : FactStatus
  detentionWithin15DaysAuthorized : FactStatus
  mustPursueCriminalLiability : FactStatus
  deriving DecidableEq, Repr

/-- 第199条第1、2款：违反法庭秩序警告制止、强行带出、经院长批准一千元（100000分）以下罚款或十五日以下拘留（复议不停止执行）及构成犯罪追究刑责。 -/
@[legal_model] def art199CourtOrderSanction :
    LegalModel (Art199CourtOrderFacts → Art199CourtOrderOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 199, "1"⟩, "在法庭审判过程中，如果诉讼参与人或者旁听人员违反法庭秩序，审判长应当警告制止。对不听制止的，可以强行带出法庭；情节严重的，处以一千元以下的罚款或者十五日以下的拘留。罚款、拘留必须经院长批准。被处罚人对罚款、拘留的决定不服的，可以向上一级人民法院申请复议。复议期间不停止执行。"⟩
    "违反法庭秩序须警告制止；不听制止可强行带出；情节严重且经院长批准方可处以1000元（100000分，含本数）以下罚款或15日（含本数）以下拘留；严重扰乱秩序构成犯罪的依法追究刑事责任。"
    "金额统一以整数分表示（1000元 = 100000分），避免浮点误差；复议期间不停止执行。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 199, "2"⟩, "对聚众哄闹、冲击法庭或者侮辱、诽谤、威胁、殴打司法工作人员或者诉讼参与人，严重扰乱法庭秩序，构成犯罪的，依法追究刑事责任。"⟩
        "第199条第2款严重扰乱法庭秩序构成犯罪追刑责。"])
    (externalFacts := ["违反法庭秩序、不听制止、情节严重、院长批准、罚款数额（分）、拘留日数、构成犯罪。"])
    (fun f =>
      let remove := f.violatedCourtOrder.and f.refusedToStopAfterWarning
      let severe := f.violatedCourtOrder.and (f.seriousCircumstance.and f.presidentApproved)
      ⟨f.violatedCourtOrder,
       remove,
       severe.and (withinLimit 100000 f.fineFen),
       severe.and (withinLimit 15 f.detentionDays),
       f.constitutesCrime⟩)

/-- 第199条全称充要刻画（锁定一千元 = `100000` 分与十五日精确端点）。 -/
theorem art199_court_order_sanction_iff (f : Art199CourtOrderFacts) :
    ((art199CourtOrderSanction.expected f).mustWarnAndStop = .established ↔
      f.violatedCourtOrder = .established) ∧
    ((art199CourtOrderSanction.expected f).mustWarnAndStop = .negated ↔
      f.violatedCourtOrder = .negated) ∧
    ((art199CourtOrderSanction.expected f).mayForciblyRemove = .established ↔
      f.violatedCourtOrder = .established ∧ f.refusedToStopAfterWarning = .established) ∧
    ((art199CourtOrderSanction.expected f).mayForciblyRemove = .negated ↔
      f.violatedCourtOrder = .negated ∨ f.refusedToStopAfterWarning = .negated) ∧
    ((art199CourtOrderSanction.expected f).fineWithin1000YuanAuthorized = .established ↔
      f.violatedCourtOrder = .established ∧ f.seriousCircumstance = .established ∧
      f.presidentApproved = .established ∧ ∃ fen, f.fineFen = some fen ∧ fen ≤ 100000) ∧
    ((art199CourtOrderSanction.expected f).fineWithin1000YuanAuthorized = .negated ↔
      f.violatedCourtOrder = .negated ∨ f.seriousCircumstance = .negated ∨
      f.presidentApproved = .negated ∨ ∃ fen, f.fineFen = some fen ∧ 100000 < fen) ∧
    ((art199CourtOrderSanction.expected f).detentionWithin15DaysAuthorized = .established ↔
      f.violatedCourtOrder = .established ∧ f.seriousCircumstance = .established ∧
      f.presidentApproved = .established ∧ ∃ d, f.detentionDays = some d ∧ d ≤ 15) ∧
    ((art199CourtOrderSanction.expected f).detentionWithin15DaysAuthorized = .negated ↔
      f.violatedCourtOrder = .negated ∨ f.seriousCircumstance = .negated ∨
      f.presidentApproved = .negated ∨ ∃ d, f.detentionDays = some d ∧ 15 < d) ∧
    ((art199CourtOrderSanction.expected f).mustPursueCriminalLiability = .established ↔
      f.constitutesCrime = .established) ∧
    ((art199CourtOrderSanction.expected f).mustPursueCriminalLiability = .negated ↔
      f.constitutesCrime = .negated) := by
  simp [art199CourtOrderSanction, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    withinLimit_eq_established_iff, withinLimit_eq_negated_iff, and_assoc, or_assoc]

/-! ## 第200–203条：一审判决种类、认罪认罚量刑采纳五项例外、公开宣判送达与署名 -/

/-- 第200条明列的三类第一审判决。 -/
@[legal_model, legal_non_action] inductive Art200JudgmentKind where
  | guilty
  | notGuiltyByLaw
  | notGuiltyInsufficientEvidence
  deriving DecidableEq, Repr

/-- 第200条第一审判决类型清单。 -/
@[legal_model] def art200JudgmentKinds : LegalModel (List Art200JudgmentKind) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 200, "1"⟩, "在被告人最后陈述后，审判长宣布休庭，合议庭进行评议，根据已经查明的事实、证据和有关的法律规定，分别作出以下判决："⟩
    "一审评议后依法分别作出有罪判决、依法无罪判决及证据不足指控犯罪不能成立的无罪判决三类判决。"
    "明确区分依法认定无罪与存疑无罪两类无罪判决。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 200, "1.1"⟩, "（一）案件事实清楚，证据确实、充分，依据法律认定被告人有罪的，应当作出有罪判决；"⟩ "第一项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 200, "1.2"⟩, "（二）依据法律认定被告人无罪的，应当作出无罪判决；"⟩ "第二项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 200, "1.3"⟩, "（三）证据不足，不能认定被告人有罪的，应当作出证据不足、指控的犯罪不能成立的无罪判决。"⟩ "第三项。"])
    [.guilty, .notGuiltyByLaw, .notGuiltyInsufficientEvidence]

/-- 第200条判决类型词项映射。 -/
@[legal_model] def art200JudgmentKindTerms :
    LegalModel.EnumerationMapping art200JudgmentKinds :=
  art200JudgmentKinds.mapAtoms [
    ("有罪判决", .guilty),
    ("无罪判决", .notGuiltyByLaw),
    ("证据不足、指控的犯罪不能成立的无罪判决", .notGuiltyInsufficientEvidence)
  ]

/-- 第200条第一审判决分流输入。 -/
@[legal_model] structure Art200JudgmentFacts where
  factsClear : FactStatus
  evidenceReliableSufficient : FactStatus
  guiltyUnderLaw : FactStatus
  innocentUnderLaw : FactStatus
  evidenceInsufficientForGuilt : FactStatus
  deriving DecidableEq, Repr

/-- 第200条：分别核验三类法定判决各自触发条件。 -/
@[legal_model] def art200JudgmentClassification :
    LegalModel (Art200JudgmentFacts → Art200JudgmentKind → FactStatus) :=
  LegalModel.literal
    art200JudgmentKinds.reading.source
    "有罪判决须同时具备事实清楚、证据确实充分且依法认定有罪；依法无罪与证据不足无罪分别按各自法定条件触发。"
    "各分支独立保留三态，不将证据不足静默归并到事实清楚。"
    (externalFacts := ["案件事实清楚、证据确实充分、依法认定有罪、依法认定无罪、证据不足不能认定有罪。"])
    (fun f k =>
      match k with
      | .guilty => f.factsClear.and (f.evidenceReliableSufficient.and f.guiltyUnderLaw)
      | .notGuiltyByLaw => f.innocentUnderLaw
      | .notGuiltyInsufficientEvidence => f.evidenceInsufficientForGuilt)

/-- 第200条全称充要刻画。 -/
theorem art200_judgment_classification_iff (f : Art200JudgmentFacts) :
    (art200JudgmentClassification.expected f .guilty = .established ↔
      f.factsClear = .established ∧ f.evidenceReliableSufficient = .established ∧
      f.guiltyUnderLaw = .established) ∧
    (art200JudgmentClassification.expected f .guilty = .negated ↔
      f.factsClear = .negated ∨ f.evidenceReliableSufficient = .negated ∨
      f.guiltyUnderLaw = .negated) ∧
    (art200JudgmentClassification.expected f .notGuiltyByLaw = .established ↔
      f.innocentUnderLaw = .established) ∧
    (art200JudgmentClassification.expected f .notGuiltyByLaw = .negated ↔
      f.innocentUnderLaw = .negated) ∧
    (art200JudgmentClassification.expected f .notGuiltyInsufficientEvidence = .established ↔
      f.evidenceInsufficientForGuilt = .established) ∧
    (art200JudgmentClassification.expected f .notGuiltyInsufficientEvidence = .negated ↔
      f.evidenceInsufficientForGuilt = .negated) := by
  simp [art200JudgmentClassification, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第201条第1款明列的不采纳认罪认罚指控罪名和量刑建议的五项例外。 -/
@[legal_model, legal_non_action] inductive Art201PleaException where
  | noCrimeOrNoCriminalLiability
  | againstDefendantsWill
  | deniesAccusedCriminalFacts
  | chargeMismatchAtTrial
  | otherFairTrialImpact
  deriving DecidableEq, Repr

/-- 第201条第1款不采纳量刑建议五项例外清单。 -/
@[legal_model] def art201PleaExceptions : LegalModel (List Art201PleaException) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 201, "1"⟩, "对于认罪认罚案件，人民法院依法作出判决时，一般应当采纳人民检察院指控的罪名和量刑建议，但有下列情形的除外："⟩
    "认罪认罚案件无五项例外之一时一般应当采纳指控罪名与量刑建议；出现任一例外即排除一般采纳约束。"
    "量刑建议明显不当的调整程序由第2款独立衔接。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 201, "1.1"⟩, "（一）被告人的行为不构成犯罪或者不应当追究其刑事责任的；"⟩ "第一项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 201, "1.2"⟩, "（二）被告人违背意愿认罪认罚的；"⟩ "第二项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 201, "1.3"⟩, "（三）被告人否认指控的犯罪事实的；"⟩ "第三项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 201, "1.4"⟩, "（四）起诉指控的罪名与审理认定的罪名不一致的；"⟩ "第四项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 201, "1.5"⟩, "（五）其他可能影响公正审判的情形。"⟩ "第五项。"])
    [.noCrimeOrNoCriminalLiability, .againstDefendantsWill, .deniesAccusedCriminalFacts,
     .chargeMismatchAtTrial, .otherFairTrialImpact]

/-- 第201条第1款五项例外词项映射。 -/
@[legal_model] def art201PleaExceptionTerms :
    LegalModel.EnumerationMapping art201PleaExceptions :=
  art201PleaExceptions.mapAtoms [
    ("被告人的行为不构成犯罪或者不应当追究其刑事责任的", .noCrimeOrNoCriminalLiability),
    ("被告人违背意愿认罪认罚的", .againstDefendantsWill),
    ("被告人否认指控的犯罪事实的", .deniesAccusedCriminalFacts),
    ("起诉指控的罪名与审理认定的罪名不一致的", .chargeMismatchAtTrial),
    ("其他可能影响公正审判的情形", .otherFairTrialImpact)
  ]

/-- 第201条认罪认罚采纳与量刑建议调整输入。 -/
@[legal_model] structure Art201PleaAdoptionFacts where
  isPleaLeniencyCase : FactStatus
  exceptionHolds : Art201PleaException → FactStatus
  sentencingRecManifestlyImproper : FactStatus
  defendantOrDefenseObjected : FactStatus
  procuratorateAdjusted : FactStatus
  adjustedStillManifestlyImproper : FactStatus

/-- 第201条三项输出：一般应当采纳指控罪名与量刑建议、检察院可以调整量刑建议、人民法院应当依法直接作出判决。 -/
@[legal_auxiliary "第201条认罪认罚采纳与调整三输出结构"]
structure Art201PleaAdoptionOutcome where
  generallyShouldAdopt : FactStatus
  procuratorateMayAdjust : FactStatus
  courtMustRenderLawfulJudgmentIndependently : FactStatus
  deriving DecidableEq, Repr

/-- 第201条第1、2款：认罪认罚一般采纳原则、五项例外、检察院调整量刑建议及不调整或调整后仍明显不当由法院依法判决。 -/
@[legal_model] def art201PleaSentencingAdoption :
    LegalModel (Art201PleaAdoptionFacts → Art201PleaAdoptionOutcome) :=
  LegalModel.literal
    art201PleaExceptions.reading.source
    "认罪认罚案件且五项例外全部否定时一般应当采纳；量刑建议明显不当或被告人辩护人提出异议时检察院可调整；检察院不调整或调整后仍明显不当的，法院须依法作出判决。"
    "五项例外任一待证时，一般采纳输出保留未决，不静默假设无例外。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 201, "2"⟩, "人民法院经审理认为量刑建议明显不当，或者被告人、辩护人对量刑建议提出异议的，人民检察院可以调整量刑建议。人民检察院不调整量刑建议或者调整量刑建议后仍然明显不当的，人民法院应当依法作出判决。"⟩
        "第201条第2款量刑建议调整与法院依法判决。"])
    (externalFacts := ["认罪认罚案件、五项例外、量刑建议明显不当、被告人或辩护人异议、检察院是否调整、调整后是否仍明显不当。"])
    (fun f =>
      let anyEx := anyStatus (art201PleaExceptions.expected.map f.exceptionHolds)
      let adopt := f.isPleaLeniencyCase.and anyEx.not
      let canAdjust := f.isPleaLeniencyCase.and (f.sentencingRecManifestlyImproper.or f.defendantOrDefenseObjected)
      let courtDirect := canAdjust.and (f.procuratorateAdjusted.not.or f.adjustedStillManifestlyImproper)
      ⟨adopt, canAdjust, courtDirect⟩)

/-- 第201条全称充要刻画。 -/
theorem art201_plea_adoption_iff (f : Art201PleaAdoptionFacts) :
    ((art201PleaSentencingAdoption.expected f).generallyShouldAdopt = .established ↔
      f.isPleaLeniencyCase = .established ∧
      f.exceptionHolds .noCrimeOrNoCriminalLiability = .negated ∧
      f.exceptionHolds .againstDefendantsWill = .negated ∧
      f.exceptionHolds .deniesAccusedCriminalFacts = .negated ∧
      f.exceptionHolds .chargeMismatchAtTrial = .negated ∧
      f.exceptionHolds .otherFairTrialImpact = .negated) ∧
    ((art201PleaSentencingAdoption.expected f).generallyShouldAdopt = .negated ↔
      f.isPleaLeniencyCase = .negated ∨
      f.exceptionHolds .noCrimeOrNoCriminalLiability = .established ∨
      f.exceptionHolds .againstDefendantsWill = .established ∨
      f.exceptionHolds .deniesAccusedCriminalFacts = .established ∨
      f.exceptionHolds .chargeMismatchAtTrial = .established ∨
      f.exceptionHolds .otherFairTrialImpact = .established) ∧
    ((art201PleaSentencingAdoption.expected f).procuratorateMayAdjust = .established ↔
      f.isPleaLeniencyCase = .established ∧
      (f.sentencingRecManifestlyImproper = .established ∨ f.defendantOrDefenseObjected = .established)) ∧
    ((art201PleaSentencingAdoption.expected f).procuratorateMayAdjust = .negated ↔
      f.isPleaLeniencyCase = .negated ∨
      (f.sentencingRecManifestlyImproper = .negated ∧ f.defendantOrDefenseObjected = .negated)) ∧
    ((art201PleaSentencingAdoption.expected f).courtMustRenderLawfulJudgmentIndependently = .established ↔
      f.isPleaLeniencyCase = .established ∧
      (f.sentencingRecManifestlyImproper = .established ∨ f.defendantOrDefenseObjected = .established) ∧
      (f.procuratorateAdjusted = .negated ∨ f.adjustedStillManifestlyImproper = .established)) ∧
    ((art201PleaSentencingAdoption.expected f).courtMustRenderLawfulJudgmentIndependently = .negated ↔
      f.isPleaLeniencyCase = .negated ∨
      (f.sentencingRecManifestlyImproper = .negated ∧ f.defendantOrDefenseObjected = .negated) ∨
      (f.procuratorateAdjusted = .established ∧ f.adjustedStillManifestlyImproper = .negated)) := by
  simp [art201PleaSentencingAdoption, art201PleaExceptions, anyStatus,
    FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff, and_assoc, or_assoc]

/-- 第202条宣判公开与判决书送达期限输入。 -/
@[legal_model] structure Art202PronouncementDeliveryFacts where
  pronouncedPublicly : FactStatus
  pronouncedInCourtImmediately : FactStatus
  daysToServePartiesAndProcuratorate : Option Nat
  servedImmediatelyAfterScheduledPronouncement : FactStatus
  servedCounselSimultaneously : FactStatus
  deriving DecidableEq, Repr

/-- 第202条三项输出：公开宣判合规、当庭宣判五日内或定期宣判立即送达合规、同时送达辩护人及诉讼代理人合规。 -/
@[legal_auxiliary "第202条宣判与送达三输出结构"]
structure Art202PronouncementDeliveryOutcome where
  publicPronouncementCompliant : FactStatus
  deliveryTimingCompliant : FactStatus
  counselSimultaneousServiceCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第202条第1、2款：宣告判决一律公开；当庭宣判五日内送达、定期宣判立即送达，并同时送达辩护人、诉讼代理人。 -/
@[legal_model] def art202PronouncementAndDelivery :
    LegalModel (Art202PronouncementDeliveryFacts → Art202PronouncementDeliveryOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 202, "1"⟩, "宣告判决，一律公开进行。"⟩
    "即使不公开审理的案件，宣告判决亦一律公开；当庭宣判须在5日内（≤5日）送达，定期宣判须宣判后立即送达，并均须同时送达辩护人、诉讼代理人。"
    "当庭宣判与定期宣判两条路径以 `pronouncedInCourtImmediately` 区分并保留三态。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 202, "2"⟩, "当庭宣告判决的，应当在五日以内将判决书送达当事人和提起公诉的人民检察院；定期宣告判决的，应当在宣告后立即将判决书送达当事人和提起公诉的人民检察院。判决书应当同时送达辩护人、诉讼代理人。"⟩
        "第202条第2款当庭/定期宣判送达期限与辩护人同步送达。"])
    (externalFacts := ["公开宣判、是否当庭宣判、当庭宣判后送达日数、定期宣判后立即送达、同时送达辩护人及诉讼代理人。"])
    (fun f =>
      let timing :=
        (f.pronouncedInCourtImmediately.and (withinLimit 5 f.daysToServePartiesAndProcuratorate)).or
          (f.pronouncedInCourtImmediately.not.and f.servedImmediatelyAfterScheduledPronouncement)
      ⟨f.pronouncedPublicly, timing, f.servedCounselSimultaneously⟩)

/-- 第202条全称充要刻画。 -/
theorem art202_pronouncement_delivery_iff (f : Art202PronouncementDeliveryFacts) :
    ((art202PronouncementAndDelivery.expected f).publicPronouncementCompliant = .established ↔
      f.pronouncedPublicly = .established) ∧
    ((art202PronouncementAndDelivery.expected f).publicPronouncementCompliant = .negated ↔
      f.pronouncedPublicly = .negated) ∧
    ((art202PronouncementAndDelivery.expected f).deliveryTimingCompliant = .established ↔
      (f.pronouncedInCourtImmediately = .established ∧ ∃ d, f.daysToServePartiesAndProcuratorate = some d ∧ d ≤ 5) ∨
      (f.pronouncedInCourtImmediately = .negated ∧ f.servedImmediatelyAfterScheduledPronouncement = .established)) ∧
    ((art202PronouncementAndDelivery.expected f).deliveryTimingCompliant = .negated ↔
      (f.pronouncedInCourtImmediately = .negated ∨ ∃ d, f.daysToServePartiesAndProcuratorate = some d ∧ 5 < d) ∧
      (f.pronouncedInCourtImmediately = .established ∨ f.servedImmediatelyAfterScheduledPronouncement = .negated)) ∧
    ((art202PronouncementAndDelivery.expected f).counselSimultaneousServiceCompliant = .established ↔
      f.servedCounselSimultaneously = .established) ∧
    ((art202PronouncementAndDelivery.expected f).counselSimultaneousServiceCompliant = .negated ↔
      f.servedCounselSimultaneously = .negated) := by
  simp [art202PronouncementAndDelivery, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff,
    withinLimit_eq_established_iff, withinLimit_eq_negated_iff]

/-- 第203条判决书形式要件输入。 -/
@[legal_model] structure Art203JudgmentFormFacts where
  signedByJudges : FactStatus
  signedByClerk : FactStatus
  statesAppealDeadline : FactStatus
  statesAppellateCourt : FactStatus
  deriving DecidableEq, Repr

/-- 第203条：判决书应当由审判人员和书记员署名，并且写明上诉的期限和上诉的法院。 -/
@[legal_model] def art203JudgmentFormValid :
    LegalModel (Art203JudgmentFormFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 203, "1"⟩, "判决书应当由审判人员和书记员署名，并且写明上诉的期限和上诉的法院。"⟩
    "审判人员署名、书记员署名、载明上诉期限与载明上诉法院四要件全部成立时判决书形式完备。"
    "终审判决书是否写明上诉期限另按第244条终审属性区分。"
    (externalFacts := ["审判人员署名、书记员署名、写明上诉期限、写明上诉法院。"])
    (fun f => f.signedByJudges.and (f.signedByClerk.and (f.statesAppealDeadline.and f.statesAppellateCourt)))

/-- 第203条全称充要刻画。 -/
theorem art203_judgment_form_iff (f : Art203JudgmentFormFacts) :
    (art203JudgmentFormValid.expected f = .established ↔
      f.signedByJudges = .established ∧ f.signedByClerk = .established ∧
      f.statesAppealDeadline = .established ∧ f.statesAppellateCourt = .established) ∧
    (art203JudgmentFormValid.expected f = .negated ↔
      f.signedByJudges = .negated ∨ f.signedByClerk = .negated ∨
      f.statesAppealDeadline = .negated ∨ f.statesAppellateCourt = .negated) := by
  simp [art203JudgmentFormValid, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-! ## 第204–207条：延期审理、庭审补侦一个月、中止审理与法庭笔录 -/

/-- 第204条明列的延期审理三项事由。 -/
@[legal_model, legal_non_action] inductive Art204AdjournmentGround where
  | needNewWitnessEvidenceOrReappraisal
  | prosecutorRequestsSupplementaryInvestigation
  | recusalApplicationPreventsTrial
  deriving DecidableEq, Repr

/-- 第204条延期审理事由清单。 -/
@[legal_model] def art204AdjournmentGrounds : LegalModel (List Art204AdjournmentGround) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 204, "1"⟩, "在法庭审判过程中，遇有下列情形之一，影响审判进行的，可以延期审理："⟩
    "满足三项法定事由之一且影响审判进行时可以延期审理。"
    "限法庭审判过程中发生。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 204, "1.1"⟩, "（一）需要通知新的证人到庭，调取新的物证，重新鉴定或者勘验的；"⟩ "第一项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 204, "1.2"⟩, "（二）检察人员发现提起公诉的案件需要补充侦查，提出建议的；"⟩ "第二项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 204, "1.3"⟩, "（三）由于申请回避而不能进行审判的。"⟩ "第三项。"])
    [.needNewWitnessEvidenceOrReappraisal, .prosecutorRequestsSupplementaryInvestigation,
     .recusalApplicationPreventsTrial]

/-- 第204条延期审理事由词项映射。 -/
@[legal_model] def art204AdjournmentGroundTerms :
    LegalModel.EnumerationMapping art204AdjournmentGrounds :=
  art204AdjournmentGrounds.mapAtoms [
    ("需要通知新的证人到庭，调取新的物证，重新鉴定或者勘验的", .needNewWitnessEvidenceOrReappraisal),
    ("检察人员发现提起公诉的案件需要补充侦查，提出建议的", .prosecutorRequestsSupplementaryInvestigation),
    ("由于申请回避而不能进行审判的", .recusalApplicationPreventsTrial)
  ]

/-- 第204条：庭审中具有三项事由之一且影响审判进行的，可以延期审理。 -/
@[legal_model] def art204AdjournmentEligible :
    LegalModel (FactStatus → FactStatus → (Art204AdjournmentGround → FactStatus) → FactStatus) :=
  LegalModel.literal
    art204AdjournmentGrounds.reading.source
    "须同时满足处于庭审过程、影响审判进行且三项事由至少一项成立。"
    "三项事由全部否定时否定，任一待证且无成立项时保留未决。"
    (externalFacts := ["处于法庭审判过程、影响审判进行、三项延期审理事由。"])
    (fun duringTrial impactsTrial groundHolds =>
      duringTrial.and (impactsTrial.and (anyStatus (art204AdjournmentGrounds.expected.map groundHolds))))

/-- 第204条全称充要刻画。 -/
theorem art204_adjournment_iff (d i : FactStatus) (g : Art204AdjournmentGround → FactStatus) :
    (art204AdjournmentEligible.expected d i g = .established ↔
      d = .established ∧ i = .established ∧
      (g .needNewWitnessEvidenceOrReappraisal = .established ∨
       g .prosecutorRequestsSupplementaryInvestigation = .established ∨
       g .recusalApplicationPreventsTrial = .established)) ∧
    (art204AdjournmentEligible.expected d i g = .negated ↔
      d = .negated ∨ i = .negated ∨
      (g .needNewWitnessEvidenceOrReappraisal = .negated ∧
       g .prosecutorRequestsSupplementaryInvestigation = .negated ∧
       g .recusalApplicationPreventsTrial = .negated)) := by
  simp [art204AdjournmentEligible, art204AdjournmentGrounds, anyStatus,
    FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 第205条庭审延期补充侦查精确一个月输入。 -/
@[legal_model] structure Art205TrialSupplementFacts where
  adjournedUnderArt204Item2 : FactStatus
  startDate : Ymd
  completionDate : Ymd
  startRule : StartRule := .excludeStartDay
  policy : HolidayPolicy := .noRollover
  schedule : DaySchedule := calendarOnlySchedule

/-- 第205条：依第204条第2项延期审理的案件，人民检察院应当在一个月以内补充侦查完毕（精确公历 `PeriodSpec.months 1`）。 -/
@[legal_model] def art205TrialSupplementOneMonth :
    LegalModel (Art205TrialSupplementFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 205, "1"⟩, "依照本法第二百零四条第二项的规定延期审理的案件，人民检察院应当在一个月以内补充侦查完毕。"⟩
    "依第204条第2项延期审理的庭审补侦须在精确公历一个月以内完成。"
    "补侦完毕移送法院后审理期限重算见第208条第3款。"
    (externalFacts := ["依第204条第2项延期审理、补侦起算日、补侦完毕日。"])
    (fun f =>
      f.adjournedUnderArt204Item2.and
        (withinCalendarPeriod f.startDate f.completionDate (.months 1) f.startRule f.policy f.schedule))

/-- 第205条全称充要刻画。 -/
theorem art205_trial_supplement_one_month_iff (f : Art205TrialSupplementFacts) :
    (art205TrialSupplementOneMonth.expected f = .established ↔
      f.adjournedUnderArt204Item2 = .established ∧
      ∃ endDay,
        exactPeriodEnd f.startDate (.months 1) f.startRule f.policy f.schedule = .determined endDay ∧
        f.startDate.valid = true ∧ f.completionDate.valid = true ∧ endDay.valid = true ∧
        f.startDate.toOrdinal ≤ f.completionDate.toOrdinal ∧
        f.completionDate.toOrdinal ≤ endDay.toOrdinal) ∧
    (art205TrialSupplementOneMonth.expected f = .negated ↔
      f.adjournedUnderArt204Item2 = .negated ∨
      ∃ endDay,
        exactPeriodEnd f.startDate (.months 1) f.startRule f.policy f.schedule = .determined endDay ∧
        f.startDate.valid = true ∧ f.completionDate.valid = true ∧ endDay.valid = true ∧
        f.startDate.toOrdinal ≤ f.completionDate.toOrdinal ∧
        endDay.toOrdinal < f.completionDate.toOrdinal) := by
  simp [art205TrialSupplementOneMonth, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    withinCalendarPeriod_eq_established_iff, withinCalendarPeriod_eq_negated_iff]

/-- 第206条第1款明列的中止审理四项事由。 -/
@[legal_model, legal_non_action] inductive Art206SuspensionGround where
  | defendantSeriousIllnessUnableToAttend
  | defendantAbsconded
  | privateProsecutorSeriousIllnessNoAgent
  | forceMajeureReason
  deriving DecidableEq, Repr

/-- 第206条中止审理四项事由清单。 -/
@[legal_model] def art206SuspensionGrounds : LegalModel (List Art206SuspensionGround) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 206, "1"⟩, "在审判过程中，有下列情形之一，致使案件在较长时间内无法继续审理的，可以中止审理："⟩
    "四项法定事由之一致使案件在较长时间内无法继续审理时可以中止审理；原因消失后应当恢复审理，中止期间不计入审理期限。"
    "严重疾病中止超六个月可申请缺席审理见第296条。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 206, "1.1"⟩, "（一）被告人患有严重疾病，无法出庭的；"⟩ "第一项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 206, "1.2"⟩, "（二）被告人脱逃的；"⟩ "第二项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 206, "1.3"⟩, "（三）自诉人患有严重疾病，无法出庭，未委托诉讼代理人出庭的；"⟩ "第三项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 206, "1.4"⟩, "（四）由于不能抗拒的原因。"⟩ "第四项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 206, "2"⟩, "中止审理的原因消失后，应当恢复审理。中止审理的期间不计入审理期限。"⟩ "第2款恢复审理与期间扣除。"])
    [.defendantSeriousIllnessUnableToAttend, .defendantAbsconded,
     .privateProsecutorSeriousIllnessNoAgent, .forceMajeureReason]

/-- 第206条中止审理事由词项映射。 -/
@[legal_model] def art206SuspensionGroundTerms :
    LegalModel.EnumerationMapping art206SuspensionGrounds :=
  art206SuspensionGrounds.mapAtoms [
    ("被告人患有严重疾病，无法出庭的", .defendantSeriousIllnessUnableToAttend),
    ("被告人脱逃的", .defendantAbsconded),
    ("自诉人患有严重疾病，无法出庭，未委托诉讼代理人出庭的", .privateProsecutorSeriousIllnessNoAgent),
    ("由于不能抗拒的原因", .forceMajeureReason)
  ]

/-- 第206条中止与恢复审理输入。 -/
@[legal_model] structure Art206SuspensionFacts where
  duringTrial : FactStatus
  unableToContinueLongTime : FactStatus
  groundHolds : Art206SuspensionGround → FactStatus
  suspensionReasonDisappeared : FactStatus
  currentlySuspended : FactStatus

/-- 第206条三项输出：可以中止审理、应当恢复审理、中止期间不计入审理期限。 -/
@[legal_auxiliary "第206条中止审理三输出结构"]
structure Art206SuspensionOutcome where
  maySuspendTrial : FactStatus
  mustResumeTrial : FactStatus
  suspensionExcludedFromTrialPeriod : FactStatus
  deriving DecidableEq, Repr

/-- 第206条第1、2款：中止审理条件、原因消失恢复审理及中止期间不计入审理期限。 -/
@[legal_model] def art206TrialSuspension :
    LegalModel (Art206SuspensionFacts → Art206SuspensionOutcome) :=
  LegalModel.literal
    art206SuspensionGrounds.reading.source
    "审理过程中具有四项事由之一且致使较长时间无法继续审理的可以中止审理；中止后原因消失须恢复审理，且中止期间不计入审理期限。"
    "独立核验中止资格与已中止后的恢复、扣除效果。"
    (externalFacts := ["处于审判过程、较长时间无法继续审理、四项中止事由、当前处于中止状态、中止原因已消失。"])
    (fun f =>
      let maySusp := f.duringTrial.and
        (f.unableToContinueLongTime.and (anyStatus (art206SuspensionGrounds.expected.map f.groundHolds)))
      ⟨maySusp, f.currentlySuspended.and f.suspensionReasonDisappeared, f.currentlySuspended⟩)

/-- 第206条全称充要刻画。 -/
theorem art206_trial_suspension_iff (f : Art206SuspensionFacts) :
    ((art206TrialSuspension.expected f).maySuspendTrial = .established ↔
      f.duringTrial = .established ∧ f.unableToContinueLongTime = .established ∧
      (f.groundHolds .defendantSeriousIllnessUnableToAttend = .established ∨
       f.groundHolds .defendantAbsconded = .established ∨
       f.groundHolds .privateProsecutorSeriousIllnessNoAgent = .established ∨
       f.groundHolds .forceMajeureReason = .established)) ∧
    ((art206TrialSuspension.expected f).maySuspendTrial = .negated ↔
      f.duringTrial = .negated ∨ f.unableToContinueLongTime = .negated ∨
      (f.groundHolds .defendantSeriousIllnessUnableToAttend = .negated ∧
       f.groundHolds .defendantAbsconded = .negated ∧
       f.groundHolds .privateProsecutorSeriousIllnessNoAgent = .negated ∧
       f.groundHolds .forceMajeureReason = .negated)) ∧
    ((art206TrialSuspension.expected f).mustResumeTrial = .established ↔
      f.currentlySuspended = .established ∧ f.suspensionReasonDisappeared = .established) ∧
    ((art206TrialSuspension.expected f).mustResumeTrial = .negated ↔
      f.currentlySuspended = .negated ∨ f.suspensionReasonDisappeared = .negated) ∧
    ((art206TrialSuspension.expected f).suspensionExcludedFromTrialPeriod = .established ↔
      f.currentlySuspended = .established) ∧
    ((art206TrialSuspension.expected f).suspensionExcludedFromTrialPeriod = .negated ↔
      f.currentlySuspended = .negated) := by
  simp [art206TrialSuspension, art206SuspensionGrounds, anyStatus,
    FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 第207条法庭笔录签名与当事人补正权输入。 -/
@[legal_model] structure Art207TranscriptFacts where
  writtenByClerkReviewedAndSigned : FactStatus
  witnessPortionReadAndSigned : FactStatus
  partyReadOrReadAloud : FactStatus
  partyClaimsOmissionOrError : FactStatus
  partyConfirmedAccurateAndSigned : FactStatus
  deriving DecidableEq, Repr

/-- 第207条三项输出：法庭笔录制作签名合规、证人证言笔录核对签名合规、当事人可请求补充或改正。 -/
@[legal_auxiliary "第207条法庭笔录三输出结构"]
structure Art207TranscriptOutcome where
  mainTranscriptSignedCompliant : FactStatus
  witnessAndPartySignatureCompliant : FactStatus
  partyMayRequestCorrection : FactStatus
  deriving DecidableEq, Repr

/-- 第207条第1–3款：书记员笔录及审判长审阅签名、证人证言核对签名、当事人阅读宣读及请求补充改正。 -/
@[legal_model] def art207TrialTranscript :
    LegalModel (Art207TranscriptFacts → Art207TranscriptOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 207, "1"⟩, "法庭审判的全部活动，应当由书记员写成笔录，经审判长审阅后，由审判长和书记员签名。"⟩
    "笔录须书记员制作并经审判长审阅后双方签名；证人与当事人须经宣读或阅读无误后签名盖章；当事人认为有遗漏或差错有权请求补充或改正。"
    "当事人发现遗漏差错时请求补正权独立于最终无误签字状态。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 207, "2"⟩, "法庭笔录中的证人证言部分，应当当庭宣读或者交给证人阅读。证人在承认没有错误后，应当签名或者盖章。"⟩ "第2款证人核对签名。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 207, "3"⟩, "法庭笔录应当交给当事人阅读或者向他宣读。当事人认为记载有遗漏或者差错的，可以请求补充或者改正。当事人承认没有错误后，应当签名或者盖章。"⟩
        "第3款当事人阅读补正与签名。"])
    (externalFacts := ["书记员成笔录且审判长审阅并双方签名、证人核对无误签名盖章、交付当事人阅读或宣读、当事人认为有遗漏差错、当事人确认无误签名盖章。"])
    (fun f =>
      ⟨f.writtenByClerkReviewedAndSigned,
       f.witnessPortionReadAndSigned.and (f.partyReadOrReadAloud.and f.partyConfirmedAccurateAndSigned),
       f.partyReadOrReadAloud.and f.partyClaimsOmissionOrError⟩)

/-- 第207条全称充要刻画。 -/
theorem art207_trial_transcript_iff (f : Art207TranscriptFacts) :
    ((art207TrialTranscript.expected f).mainTranscriptSignedCompliant = .established ↔
      f.writtenByClerkReviewedAndSigned = .established) ∧
    ((art207TrialTranscript.expected f).mainTranscriptSignedCompliant = .negated ↔
      f.writtenByClerkReviewedAndSigned = .negated) ∧
    ((art207TrialTranscript.expected f).witnessAndPartySignatureCompliant = .established ↔
      f.witnessPortionReadAndSigned = .established ∧ f.partyReadOrReadAloud = .established ∧
      f.partyConfirmedAccurateAndSigned = .established) ∧
    ((art207TrialTranscript.expected f).witnessAndPartySignatureCompliant = .negated ↔
      f.witnessPortionReadAndSigned = .negated ∨ f.partyReadOrReadAloud = .negated ∨
      f.partyConfirmedAccurateAndSigned = .negated) ∧
    ((art207TrialTranscript.expected f).partyMayRequestCorrection = .established ↔
      f.partyReadOrReadAloud = .established ∧ f.partyClaimsOmissionOrError = .established) ∧
    ((art207TrialTranscript.expected f).partyMayRequestCorrection = .negated ↔
      f.partyReadOrReadAloud = .negated ∨ f.partyClaimsOmissionOrError = .negated) := by
  simp [art207TrialTranscript, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-! ## 第208–209条：一审公诉审理期限（精确公历及双候选读法）与检察院审判程序监督 -/

/-- 第208条一审公诉案件审理期限输入（复用 `TimePeriod` 精确二个月、三个月与延长后六个月公历计算）。 -/
@[legal_model] structure Art208TrialDeadlineFacts where
  acceptanceDate : Ymd
  verdictDate : Ymd
  deathCivilOrArt158Case : FactStatus
  superiorCourtApprovedThreeMonths : FactStatus
  specialCircumstanceSpcApproved : FactStatus
  jurisdictionChanged : FactStatus
  procuratorateSupplementedAndReturned : FactStatus
  startRule : StartRule := .excludeStartDay
  policy : HolidayPolicy := .noRollover
  schedule : DaySchedule := calendarOnlySchedule

/-- 第208条五项输出：二个月基准期内、三个月至迟上限内、三类特殊案件经上级法院批准延长三个月（共六个月）内、最高院特别批准、改变管辖或补侦完毕重算。 -/
@[legal_auxiliary "第208条一审审理期限五输出结构"]
structure Art208TrialDeadlineOutcome where
  withinTwoMonthBenchmark : FactStatus
  withinThreeMonthOuterCap : FactStatus
  withinSuperiorApprovedSixMonths : FactStatus
  spcSpecialExtensionAuthorized : FactStatus
  recalculatesTrialPeriod : FactStatus
  deriving DecidableEq, Repr

/-- 第208条第1–3款：受理后二个月以内宣判、至迟不得超过三个月；死刑/附民/第158条案件经上一级法院批准延长三个月，特殊情况报最高院批准；改变管辖或补侦完毕移送后重算。 -/
@[legal_model] def art208FirstInstanceDeadlines :
    LegalModel (Art208TrialDeadlineFacts → Art208TrialDeadlineOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 208, "1"⟩, "人民法院审理公诉案件，应当在受理后二个月以内宣判，至迟不得超过三个月。对于可能判处死刑的案件或者附带民事诉讼的案件，以及有本法第一百五十八条规定情形之一的，经上一级人民法院批准，可以延长三个月；因特殊情况还需要延长的，报请最高人民法院批准。"⟩
    "一审公诉案件分别精确核验二个月基准期（`PeriodSpec.months 2`）、三个月至迟上限（`PeriodSpec.months 3`）及法定三类案件经上一级法院批准延长三个月后的六个月上限（`PeriodSpec.months 6`）；改变管辖或检察院补充侦查完毕移送后重算审理期限。"
    "对普通案件落入二个月后至三个月内区间的“应当二个月以内，至迟不得超过三个月”程序门槛，另设两项 `.unverified` 候选解释并列呈现。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 208, "2"⟩, "人民法院改变管辖的案件，从改变后的人民法院收到案件之日起计算审理期限。"⟩ "第2款改变管辖重算。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 208, "3"⟩, "人民检察院补充侦查的案件，补充侦查完毕移送人民法院后，人民法院重新计算审理期限。"⟩ "第3款补侦完毕重算。"])
    (externalFacts := ["受理日（或改变管辖收案日/补侦移送日）、宣判日、属可能判处死刑/附民/第158条案件、上一级法院批准延长三个月、特殊情况最高院批准、改变管辖、补侦完毕移送。"])
    (fun f =>
      let m2 := withinCalendarPeriod f.acceptanceDate f.verdictDate (.months 2) f.startRule f.policy f.schedule
      let m3 := withinCalendarPeriod f.acceptanceDate f.verdictDate (.months 3) f.startRule f.policy f.schedule
      let m6 := (f.deathCivilOrArt158Case.and f.superiorCourtApprovedThreeMonths).and
        (withinCalendarPeriod f.acceptanceDate f.verdictDate (.months 6) f.startRule f.policy f.schedule)
      let spc := (f.deathCivilOrArt158Case.and f.superiorCourtApprovedThreeMonths).and f.specialCircumstanceSpcApproved
      ⟨m2, m3, m6, spc, f.jurisdictionChanged.or f.procuratorateSupplementedAndReturned⟩)

/-- 第208条全称充要刻画。 -/
theorem art208_first_instance_deadlines_iff (f : Art208TrialDeadlineFacts) :
    ((art208FirstInstanceDeadlines.expected f).withinTwoMonthBenchmark = .established ↔
      ∃ endDay,
        exactPeriodEnd f.acceptanceDate (.months 2) f.startRule f.policy f.schedule = .determined endDay ∧
        f.acceptanceDate.valid = true ∧ f.verdictDate.valid = true ∧ endDay.valid = true ∧
        f.acceptanceDate.toOrdinal ≤ f.verdictDate.toOrdinal ∧ f.verdictDate.toOrdinal ≤ endDay.toOrdinal) ∧
    ((art208FirstInstanceDeadlines.expected f).withinTwoMonthBenchmark = .negated ↔
      ∃ endDay,
        exactPeriodEnd f.acceptanceDate (.months 2) f.startRule f.policy f.schedule = .determined endDay ∧
        f.acceptanceDate.valid = true ∧ f.verdictDate.valid = true ∧ endDay.valid = true ∧
        f.acceptanceDate.toOrdinal ≤ f.verdictDate.toOrdinal ∧ endDay.toOrdinal < f.verdictDate.toOrdinal) ∧
    ((art208FirstInstanceDeadlines.expected f).withinThreeMonthOuterCap = .established ↔
      ∃ endDay,
        exactPeriodEnd f.acceptanceDate (.months 3) f.startRule f.policy f.schedule = .determined endDay ∧
        f.acceptanceDate.valid = true ∧ f.verdictDate.valid = true ∧ endDay.valid = true ∧
        f.acceptanceDate.toOrdinal ≤ f.verdictDate.toOrdinal ∧ f.verdictDate.toOrdinal ≤ endDay.toOrdinal) ∧
    ((art208FirstInstanceDeadlines.expected f).withinThreeMonthOuterCap = .negated ↔
      ∃ endDay,
        exactPeriodEnd f.acceptanceDate (.months 3) f.startRule f.policy f.schedule = .determined endDay ∧
        f.acceptanceDate.valid = true ∧ f.verdictDate.valid = true ∧ endDay.valid = true ∧
        f.acceptanceDate.toOrdinal ≤ f.verdictDate.toOrdinal ∧ endDay.toOrdinal < f.verdictDate.toOrdinal) ∧
    ((art208FirstInstanceDeadlines.expected f).withinSuperiorApprovedSixMonths = .established ↔
      f.deathCivilOrArt158Case = .established ∧ f.superiorCourtApprovedThreeMonths = .established ∧
      ∃ endDay,
        exactPeriodEnd f.acceptanceDate (.months 6) f.startRule f.policy f.schedule = .determined endDay ∧
        f.acceptanceDate.valid = true ∧ f.verdictDate.valid = true ∧ endDay.valid = true ∧
        f.acceptanceDate.toOrdinal ≤ f.verdictDate.toOrdinal ∧ f.verdictDate.toOrdinal ≤ endDay.toOrdinal) ∧
    ((art208FirstInstanceDeadlines.expected f).withinSuperiorApprovedSixMonths = .negated ↔
      f.deathCivilOrArt158Case = .negated ∨ f.superiorCourtApprovedThreeMonths = .negated ∨
      ∃ endDay,
        exactPeriodEnd f.acceptanceDate (.months 6) f.startRule f.policy f.schedule = .determined endDay ∧
        f.acceptanceDate.valid = true ∧ f.verdictDate.valid = true ∧ endDay.valid = true ∧
        f.acceptanceDate.toOrdinal ≤ f.verdictDate.toOrdinal ∧ endDay.toOrdinal < f.verdictDate.toOrdinal) ∧
    ((art208FirstInstanceDeadlines.expected f).spcSpecialExtensionAuthorized = .established ↔
      f.deathCivilOrArt158Case = .established ∧ f.superiorCourtApprovedThreeMonths = .established ∧
      f.specialCircumstanceSpcApproved = .established) ∧
    ((art208FirstInstanceDeadlines.expected f).spcSpecialExtensionAuthorized = .negated ↔
      f.deathCivilOrArt158Case = .negated ∨ f.superiorCourtApprovedThreeMonths = .negated ∨
      f.specialCircumstanceSpcApproved = .negated) ∧
    ((art208FirstInstanceDeadlines.expected f).recalculatesTrialPeriod = .established ↔
      f.jurisdictionChanged = .established ∨ f.procuratorateSupplementedAndReturned = .established) ∧
    ((art208FirstInstanceDeadlines.expected f).recalculatesTrialPeriod = .negated ↔
      f.jurisdictionChanged = .negated ∧ f.procuratorateSupplementedAndReturned = .negated) := by
  simp [art208FirstInstanceDeadlines, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff,
    withinCalendarPeriod_eq_established_iff, withinCalendarPeriod_eq_negated_iff,
    and_assoc, or_assoc]

/-- 第208条普通公诉案件二个月与三个月间双候选读法对照输入。 -/
@[legal_model] structure Art208OrdinaryCapCase where
  acceptanceDate : Ymd
  verdictDate : Ymd
  deriving DecidableEq, Repr

/-- 第208条双候选读法并行结果。 -/
@[legal_auxiliary "第208条普通案件二个月与三个月界限双候选读法输出结构"]
structure Art208DualOrdinaryCapResult where
  timelyUnderStrictTwoMonths : Option Bool
  timelyUnderOuterThreeMonths : Option Bool
  deriving DecidableEq, Repr

/-- 第208条普通案件“应当在受理后二个月以内宣判，至迟不得超过三个月”双读法并行计算。 -/
@[legal_model] def art208OrdinaryCapDualEval :
    LegalModel (Art208OrdinaryCapCase → Art208DualOrdinaryCapResult) :=
  LegalModel.literal
    art208FirstInstanceDeadlines.reading.source
    "法条正文对普通公诉案件同时表述“应当在受理后二个月以内宣判，至迟不得超过三个月”，未明示超过二个月未超三个月是否须另行批准；并行计算严格二个月口径与至迟三个月口径，均标为 `.unverified` 待法学复核。"
    "限非死刑、非附民且非第158条情形的普通公诉案件，无节假日顺延基线。"
    (methods := [.literal, .systematic])
    (fun c =>
      let evalSpec (s : PeriodSpec) : Option Bool :=
        match exactPeriodEnd c.acceptanceDate s .excludeStartDay .noRollover calendarOnlySchedule with
        | .determined endDay =>
          match ymdLe? c.acceptanceDate c.verdictDate, ymdLe? c.verdictDate endDay with
          | some true, some ok => some ok
          | _, _ => none
        | .unknown _ => none
      ⟨evalSpec (.months 2), evalSpec (.months 3)⟩)

/-- 候选解释一：严格以“应当在受理后二个月以内宣判”为普通无特别理由案件法定审限。 -/
@[legal_model] def art208StrictTwoMonthCandidate :
    Interpretation.Candidate Art208OrdinaryCapCase where
  id := "cn_09_001-art208-strict-two-months"
  provisionId := "cn_09_001:2018-10-26:208.1"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "《刑事诉讼法》第208条第1款（严格二个月常规审限口径）"
             scopeNote := "仅限法典正文分析，未纳入法院内部审批细则，待法学复核。" }
  status := .unverified
  applies := fun c => c.acceptanceDate.valid = true ∧ c.verdictDate.valid = true
  holds := fun c => (art208OrdinaryCapDualEval.expected c).timelyUnderStrictTwoMonths = some true

/-- 候选解释二：以“至迟不得超过三个月”为普通公诉案件一审对外法定审限硬上限。 -/
@[legal_model] def art208OuterThreeMonthCandidate :
    Interpretation.Candidate Art208OrdinaryCapCase where
  id := "cn_09_001-art208-outer-three-months"
  provisionId := "cn_09_001:2018-10-26:208.1"
  methods := [.literal, .systematic]
  basis := { kind := .statutoryText
             sourceTitle := "《刑事诉讼法》第208条第1款（至迟三个月硬上限口径）"
             scopeNote := "仅限法典正文分析，未纳入法院内部审批细则，待法学复核。" }
  status := .unverified
  applies := fun c => c.acceptanceDate.valid = true ∧ c.verdictDate.valid = true
  holds := fun c => (art208OrdinaryCapDualEval.expected c).timelyUnderOuterThreeMonths = some true

/-- 第208条双候选解释并列容器。 -/
@[legal_model] structure Art208CandidatePair where
  strictTwoMonths : Interpretation.Candidate Art208OrdinaryCapCase
  outerThreeMonths : Interpretation.Candidate Art208OrdinaryCapCase

/-- 第208条双候选解释直接绑定。 -/
@[legal_model] def art208OrdinaryCapCandidates : LegalModel Art208CandidatePair :=
  LegalModel.literal
    art208FirstInstanceDeadlines.reading.source
    "将第208条第1款普通案件二个月与三个月两项未核验候选读法并列绑定于本法源。"
    "两项候选均保持 `.unverified`，交由法学复核者结合《刑诉法解释》评判。"
    (methods := [.literal, .systematic])
    ⟨art208StrictTwoMonthCandidate, art208OuterThreeMonthCandidate⟩

/-- 第208条双候选读法全称精确分歧域与非重言三态见证（双成立、分歧、双否定）。 -/
theorem art208_ordinary_cap_dual_disagreement_iff (c : Art208OrdinaryCapCase)
    (e2 e3 : Ymd)
    (h2 : exactPeriodEnd c.acceptanceDate (.months 2) .excludeStartDay .noRollover calendarOnlySchedule = .determined e2)
    (h3 : exactPeriodEnd c.acceptanceDate (.months 3) .excludeStartDay .noRollover calendarOnlySchedule = .determined e3)
    (hva : c.acceptanceDate.valid = true) (hvv : c.verdictDate.valid = true)
    (hv2 : e2.valid = true) (hv3 : e3.valid = true)
    (hord : c.acceptanceDate.toOrdinal ≤ c.verdictDate.toOrdinal) :
    (art208OuterThreeMonthCandidate.holds c ∧ ¬ art208StrictTwoMonthCandidate.holds c) ↔
      (e2.toOrdinal < c.verdictDate.toOrdinal ∧ c.verdictDate.toOrdinal ≤ e3.toOrdinal) := by
  unfold art208OuterThreeMonthCandidate art208StrictTwoMonthCandidate art208OrdinaryCapDualEval
  simp only [literal_expected, h2, h3, ymdLe?, hva, hvv, hv2, hv3, Bool.and_self, ↓reduceIte,
    hord, decide_true, Option.some.injEq, decide_eq_true_eq]
  constructor
  · rintro ⟨h3le, hn2le⟩
    exact ⟨Nat.lt_of_not_le hn2le, h3le⟩
  · rintro ⟨h2lt, h3le⟩
    exact ⟨h3le, Nat.not_le.mpr h2lt⟩

/-- 第208条非重言见证：2024-01-31 受理时，二个月精确届满 2024-03-31、三个月精确届满 2024-04-30；
2024-03-31 双成立，2024-04-15 严格分歧（`DisagreeOn`），2024-05-01 双否定。 -/
theorem art208_dual_candidates_witness :
    DisagreeOn
      (fun c => c.acceptanceDate.valid = true ∧ c.verdictDate.valid = true)
      art208StrictTwoMonthCandidate.holds
      art208OuterThreeMonthCandidate.holds ∧
    (art208OrdinaryCapDualEval.expected ⟨⟨2024, 1, 31⟩, ⟨2024, 3, 31⟩⟩ = ⟨some true, some true⟩) ∧
    (art208OrdinaryCapDualEval.expected ⟨⟨2024, 1, 31⟩, ⟨2024, 4, 15⟩⟩ = ⟨some false, some true⟩) ∧
    (art208OrdinaryCapDualEval.expected ⟨⟨2024, 1, 31⟩, ⟨2024, 5, 1⟩⟩ = ⟨some false, some false⟩) := by
  refine ⟨⟨⟨⟨2024, 1, 31⟩, ⟨2024, 4, 15⟩⟩, by decide,
    Or.inr ⟨by simp [art208OuterThreeMonthCandidate]; decide,
            by simp [art208StrictTwoMonthCandidate]; decide⟩⟩,
    by decide, by decide, by decide⟩

/-- 第209条：人民检察院发现人民法院审理案件违反法律规定的诉讼程序，有权向人民法院提出纠正意见。 -/
@[legal_model] def art209ProcuratorialTrialSupervision :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 209, "1"⟩, "人民检察院发现人民法院审理案件违反法律规定的诉讼程序，有权向人民法院提出纠正意见。"⟩
    "人民检察院发现法院审理违反法定诉讼程序即享有向人民法院提出纠正意见的监督权。"
    "限诉讼程序违法监督，不直接替代二审抗诉或审判监督程序抗诉。"
    (externalFacts := ["人民法院处于审理案件活动、发现违反法律规定的诉讼程序。"])
    (fun courtTrialActivity proceduralViolationFound =>
      courtTrialActivity.and proceduralViolationFound)

/-- 第209条全称充要刻画。 -/
theorem art209_trial_supervision_iff (t v : FactStatus) :
    (art209ProcuratorialTrialSupervision.expected t v = .established ↔
      t = .established ∧ v = .established) ∧
    (art209ProcuratorialTrialSupervision.expected t v = .negated ↔
      t = .negated ∨ v = .negated) := by
  simp [art209ProcuratorialTrialSupervision, FactStatus.and_eq_established_iff, and_eq_negated_iff]

end CnLaw.Semantics.Procedural.CriminalProcedurePart2.FirstInstanceTrialAndJudgment
