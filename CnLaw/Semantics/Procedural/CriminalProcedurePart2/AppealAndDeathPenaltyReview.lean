import CnLaw.Semantics.Procedural.CriminalProcedurePart2.Common

/-!
# 《中华人民共和国刑事诉讼法》二审衔接、财物处置与死刑复核程序（第229、231–232、235–236、239–242、244–251条）

- 官方法源：《中华人民共和国刑事诉讼法》（2018年10月26日修正施行，`cn_09_001`）。
- 覆盖范围：
  1. 第三编第三章第二审程序中未登记条款（第229、231、232、235、236、239、240、241、242、244、245条，共 11 条；
     严格避开在途社区 PR 涵盖的第227、228、230、233、234、237、238、243条，零条号重叠）；
  2. 第三编第四章死刑复核程序全部 6 条（第246–251条）。
  合计 17 条。
- 建模要点：
  1. 第229、231条五日/三日法定流转时限；
  2. 第235条检察院二审阅卷精确一个月（`PeriodSpec.months 1`）及不计入审限；
  3. 第236条二审三类裁判分流及第2款“事实不清发回重审以一次为限”禁止再发回铁律；
  4. 第245条涉案财物及孳息保管移送、被害人合法财产返还、赃款赃物上缴国库及司法人员违法追责；
  5. 第246–251条最高院死刑核准专属权、中院/高院逐级报核路径、高院死缓核准、三人合议庭、讯问被告人及最高检通报。
-/

namespace CnLaw.Semantics.Procedural.CriminalProcedurePart2.AppealAndDeathPenaltyReview

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.TimePeriod CnLaw.LegalModel
open CnLaw.Semantics.Procedural.CriminalProcedurePart2.Common

/-! ## 第二审程序未登记条款（第229、231–232、235–236、239–242、244–245条） -/

/-- 第229条被害人请求抗诉与检察院五日答复输入。 -/
@[legal_model] structure Art229VictimProtestRequestFacts where
  dissatisfiedWithLocalFirstJudgment : FactStatus
  daysSinceJudgmentReceipt : Option Nat
  daysForProcuratorateDecisionReply : Option Nat
  deriving DecidableEq, Repr

/-- 第229条双输出：被害人五日内请求抗诉合限、检察院五日内决定并答复合限。 -/
@[legal_auxiliary "第229条请求抗诉与五日答复双输出结构"]
structure Art229VictimProtestRequestOutcome where
  victimRequestWithin5Days : FactStatus
  procuratorateReplyWithin5Days : FactStatus
  deriving DecidableEq, Repr

/-- 第229条：被害人及其法定代理人不服地方一审判决，自收到判决书后五日以内有权请求检察院抗诉；检察院收到请求后五日以内决定并答复。 -/
@[legal_model] def art229VictimProtestRequest :
    LegalModel (Art229VictimProtestRequestFacts → Art229VictimProtestRequestOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 229, "1"⟩, "被害人及其法定代理人不服地方各级人民法院第一审的判决的，自收到判决书后五日以内，有权请求人民检察院提出抗诉。人民检察院自收到被害人及其法定代理人的请求后五日以内，应当作出是否抗诉的决定并且答复请求人。"⟩
    "被害人方请求抗诉须不服地方一审判决且在收到判决书后5日以内（≤5日）；检察院收到请求后须在5日以内（≤5日）作出是否抗诉决定并答复。"
    "仅限地方各级人民法院第一审判决，最高人民法院一审判决终审不适用。"
    (externalFacts := ["不服地方一审判决、收到判决书后日数、检察院收到请求后决定答复日数。"])
    (fun f =>
      let req := f.dissatisfiedWithLocalFirstJudgment.and (withinLimit 5 f.daysSinceJudgmentReceipt)
      ⟨req, withinLimit 5 f.daysForProcuratorateDecisionReply⟩)

/-- 第229条全称充要刻画。 -/
theorem art229_victim_protest_request_iff (f : Art229VictimProtestRequestFacts) :
    ((art229VictimProtestRequest.expected f).victimRequestWithin5Days = .established ↔
      f.dissatisfiedWithLocalFirstJudgment = .established ∧
      ∃ d, f.daysSinceJudgmentReceipt = some d ∧ d ≤ 5) ∧
    ((art229VictimProtestRequest.expected f).victimRequestWithin5Days = .negated ↔
      f.dissatisfiedWithLocalFirstJudgment = .negated ∨
      ∃ d, f.daysSinceJudgmentReceipt = some d ∧ 5 < d) ∧
    ((art229VictimProtestRequest.expected f).procuratorateReplyWithin5Days = .established ↔
      ∃ d, f.daysForProcuratorateDecisionReply = some d ∧ d ≤ 5) ∧
    ((art229VictimProtestRequest.expected f).procuratorateReplyWithin5Days = .negated ↔
      ∃ d, f.daysForProcuratorateDecisionReply = some d ∧ 5 < d) := by
  simp [art229VictimProtestRequest, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    withinLimit_eq_established_iff, withinLimit_eq_negated_iff]

/-- 第231条上诉状三日移送与送交输入。 -/
@[legal_model] structure Art231AppealForwardingFacts where
  filedViaOriginalCourt : FactStatus
  originalCourtTransferDays : Option Nat
  directToSecondCourtForwardDays : Option Nat
  deriving DecidableEq, Repr

/-- 第231条双输出：经原审法院上诉三日内移送并送副本合限、直接向二审法院上诉三日内交原审法院送副本合限。 -/
@[legal_auxiliary "第231条上诉状三日移送双输出结构"]
structure Art231AppealForwardingOutcome where
  viaOriginalWithin3Days : FactStatus
  directToSecondWithin3Days : FactStatus
  deriving DecidableEq, Repr

/-- 第231条第1、2款：经原审法院或直接向二审法院提出上诉的，均须在三日以内完成移送或转交送达。 -/
@[legal_model] def art231AppealForwarding :
    LegalModel (Art231AppealForwardingFacts → Art231AppealForwardingOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 231, "1"⟩, "被告人、自诉人、附带民事诉讼的原告人和被告人通过原审人民法院提出上诉的，原审人民法院应当在三日以内将上诉状连同案卷、证据移送上一级人民法院，同时将上诉状副本送交同级人民检察院和对方当事人。"⟩
    "经原审法院提出上诉由原审法院3日内移送上一级法院并送交副本；直接向二审法院上诉由二审法院3日内交原审法院送交副本。"
    "两项路径由 `filedViaOriginalCourt` 区分，互不混淆。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 231, "2"⟩, "被告人、自诉人、附带民事诉讼的原告人和被告人直接向第二审人民法院提出上诉的，第二审人民法院应当在三日以内将上诉状交原审人民法院送交同级人民检察院和对方当事人。"⟩
        "第231条第2款直接向二审法院上诉三日转交。"])
    (externalFacts := ["是否通过原审法院提出、原审法院移送日数、二审法院转交日数。"])
    (fun f =>
      ⟨f.filedViaOriginalCourt.and (withinLimit 3 f.originalCourtTransferDays),
       f.filedViaOriginalCourt.not.and (withinLimit 3 f.directToSecondCourtForwardDays)⟩)

/-- 第231条全称充要刻画。 -/
theorem art231_appeal_forwarding_iff (f : Art231AppealForwardingFacts) :
    ((art231AppealForwarding.expected f).viaOriginalWithin3Days = .established ↔
      f.filedViaOriginalCourt = .established ∧ ∃ d, f.originalCourtTransferDays = some d ∧ d ≤ 3) ∧
    ((art231AppealForwarding.expected f).viaOriginalWithin3Days = .negated ↔
      f.filedViaOriginalCourt = .negated ∨ ∃ d, f.originalCourtTransferDays = some d ∧ 3 < d) ∧
    ((art231AppealForwarding.expected f).directToSecondWithin3Days = .established ↔
      f.filedViaOriginalCourt = .negated ∧ ∃ d, f.directToSecondCourtForwardDays = some d ∧ d ≤ 3) ∧
    ((art231AppealForwarding.expected f).directToSecondWithin3Days = .negated ↔
      f.filedViaOriginalCourt = .established ∨ ∃ d, f.directToSecondCourtForwardDays = some d ∧ 3 < d) := by
  simp [art231AppealForwarding, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff,
    withinLimit_eq_established_iff, withinLimit_eq_negated_iff]

/-- 第232条抗诉书移送与上级检察院撤回抗诉输入。 -/
@[legal_model] structure Art232ProtestTransferFacts where
  protestViaOriginalCourt : FactStatus
  copiedSuperiorProcuratorate : FactStatus
  originalCourtTransferredAndServed : FactStatus
  superiorDeemsProtestImproper : FactStatus
  deriving DecidableEq, Repr

/-- 第232条双输出：抗诉提出与移送程序合规、上级检察院可向同级法院撤回抗诉并通知下级检察院。 -/
@[legal_auxiliary "第232条抗诉移送与撤回双输出结构"]
structure Art232ProtestTransferOutcome where
  protestFilingAndTransferCompliant : FactStatus
  superiorMayWithdrawAndNotifyLower : FactStatus
  deriving DecidableEq, Repr

/-- 第232条第1、2款：地方检察院抗诉经原审法院提出并抄送上级检察院，原审法院移送案卷证据并送交副本；上级检察院认为不当可撤回并通知下级。 -/
@[legal_model] def art232ProtestTransferAndWithdrawal :
    LegalModel (Art232ProtestTransferFacts → Art232ProtestTransferOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 232, "1"⟩, "地方各级人民检察院对同级人民法院第一审判决、裁定的抗诉，应当通过原审人民法院提出抗诉书，并且将抗诉书抄送上一级人民检察院。原审人民法院应当将抗诉书连同案卷、证据移送上一级人民法院，并且将抗诉书副本送交当事人。"⟩
    "地方抗诉须经原审法院提出、抄送上一级检察院并由原审法院移送案卷证据及副本；上一级检察院认为抗诉不当可向同级法院撤回并通知下级检察院。"
    "限地方各级人民检察院对同级法院一审裁判的抗诉。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 232, "2"⟩, "上级人民检察院如果认为抗诉不当，可以向同级人民法院撤回抗诉，并且通知下级人民检察院。"⟩
        "第232条第2款上级检察院撤回抗诉。"])
    (externalFacts := ["经原审法院提出抗诉书、抄送上一级检察院、原审法院移送案卷证据并送交当事人副本、上级检察院认为抗诉不当。"])
    (fun f =>
      ⟨f.protestViaOriginalCourt.and (f.copiedSuperiorProcuratorate.and f.originalCourtTransferredAndServed),
       f.superiorDeemsProtestImproper⟩)

/-- 第232条全称充要刻画。 -/
theorem art232_protest_transfer_iff (f : Art232ProtestTransferFacts) :
    ((art232ProtestTransferAndWithdrawal.expected f).protestFilingAndTransferCompliant = .established ↔
      f.protestViaOriginalCourt = .established ∧ f.copiedSuperiorProcuratorate = .established ∧
      f.originalCourtTransferredAndServed = .established) ∧
    ((art232ProtestTransferAndWithdrawal.expected f).protestFilingAndTransferCompliant = .negated ↔
      f.protestViaOriginalCourt = .negated ∨ f.copiedSuperiorProcuratorate = .negated ∨
      f.originalCourtTransferredAndServed = .negated) ∧
    ((art232ProtestTransferAndWithdrawal.expected f).superiorMayWithdrawAndNotifyLower = .established ↔
      f.superiorDeemsProtestImproper = .established) ∧
    ((art232ProtestTransferAndWithdrawal.expected f).superiorMayWithdrawAndNotifyLower = .negated ↔
      f.superiorDeemsProtestImproper = .negated) := by
  simp [art232ProtestTransferAndWithdrawal, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第235条二审检察院出庭与一个月阅卷输入。 -/
@[legal_model] structure Art235SecondInstanceProsecutorFacts where
  isProtestCase : FactStatus
  isOpenCourtPublicProsecutionAppeal : FactStatus
  noticeDate : Ymd
  reviewFinishDate : Ymd
  startRule : StartRule := .excludeStartDay
  policy : HolidayPolicy := .noRollover
  schedule : DaySchedule := calendarOnlySchedule

/-- 第235条三项输出：同级检察院应当派员出庭、一个月内阅卷完毕合限、阅卷时间不计入审理期限。 -/
@[legal_auxiliary "第235条二审检察出庭与阅卷三输出结构"]
structure Art235SecondInstanceProsecutorOutcome where
  sameLevelProcuratorateMustAppear : FactStatus
  dossierReviewWithinOneMonth : FactStatus
  reviewTimeExcludedFromTrialPeriod : FactStatus
  deriving DecidableEq, Repr

/-- 第235条：抗诉案件或二审开庭审理的公诉案件，同级检察院须派员出庭，在一个月内阅卷完毕，阅卷时间不计入审理期限。 -/
@[legal_model] def art235SecondInstanceProsecutor :
    LegalModel (Art235SecondInstanceProsecutorFacts → Art235SecondInstanceProsecutorOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 235, "1"⟩, "人民检察院提出抗诉的案件或者第二审人民法院开庭审理的公诉案件，同级人民检察院都应当派员出席法庭。第二审人民法院应当在决定开庭审理后及时通知人民检察院查阅案卷。人民检察院应当在一个月以内查阅完毕。人民检察院查阅案卷的时间不计入审理期限。"⟩
    "抗诉案件或二审开庭审理的公诉案件均触发同级检察院出庭义务；阅卷期限为精确公历一个月（`PeriodSpec.months 1`），且阅卷期间不计入二审审限。"
    "限抗诉案件或开庭审理的公诉二审案件。"
    (externalFacts := ["检察院抗诉案件、二审开庭审理的公诉案件、通知阅卷日与阅卷完毕日。"])
    (fun f =>
      let trig := f.isProtestCase.or f.isOpenCourtPublicProsecutionAppeal
      ⟨trig,
       withinCalendarPeriod f.noticeDate f.reviewFinishDate (.months 1) f.startRule f.policy f.schedule,
       trig⟩)

/-- 第235条全称充要刻画。 -/
theorem art235_second_instance_prosecutor_iff (f : Art235SecondInstanceProsecutorFacts) :
    ((art235SecondInstanceProsecutor.expected f).sameLevelProcuratorateMustAppear = .established ↔
      f.isProtestCase = .established ∨ f.isOpenCourtPublicProsecutionAppeal = .established) ∧
    ((art235SecondInstanceProsecutor.expected f).sameLevelProcuratorateMustAppear = .negated ↔
      f.isProtestCase = .negated ∧ f.isOpenCourtPublicProsecutionAppeal = .negated) ∧
    ((art235SecondInstanceProsecutor.expected f).dossierReviewWithinOneMonth = .established ↔
      ∃ endDay,
        exactPeriodEnd f.noticeDate (.months 1) f.startRule f.policy f.schedule = .determined endDay ∧
        f.noticeDate.valid = true ∧ f.reviewFinishDate.valid = true ∧ endDay.valid = true ∧
        f.noticeDate.toOrdinal ≤ f.reviewFinishDate.toOrdinal ∧
        f.reviewFinishDate.toOrdinal ≤ endDay.toOrdinal) ∧
    ((art235SecondInstanceProsecutor.expected f).dossierReviewWithinOneMonth = .negated ↔
      ∃ endDay,
        exactPeriodEnd f.noticeDate (.months 1) f.startRule f.policy f.schedule = .determined endDay ∧
        f.noticeDate.valid = true ∧ f.reviewFinishDate.valid = true ∧ endDay.valid = true ∧
        f.noticeDate.toOrdinal ≤ f.reviewFinishDate.toOrdinal ∧
        endDay.toOrdinal < f.reviewFinishDate.toOrdinal) ∧
    ((art235SecondInstanceProsecutor.expected f).reviewTimeExcludedFromTrialPeriod = .established ↔
      f.isProtestCase = .established ∨ f.isOpenCourtPublicProsecutionAppeal = .established) ∧
    ((art235SecondInstanceProsecutor.expected f).reviewTimeExcludedFromTrialPeriod = .negated ↔
      f.isProtestCase = .negated ∧ f.isOpenCourtPublicProsecutionAppeal = .negated) := by
  simp [art235SecondInstanceProsecutor, or_eq_established_iff, FactStatus.or_eq_negated_iff,
    withinCalendarPeriod_eq_established_iff, withinCalendarPeriod_eq_negated_iff]

/-- 第236条第1款明列的二审裁判三种处理方式。 -/
@[legal_model, legal_non_action] inductive Art236AppealDisposition where
  | affirmOriginalJudgment
  | reviseForLawOrSentenceError
  | reviseOrRemandForUnclearFacts
  deriving DecidableEq, Repr

/-- 第236条第1款二审裁判方式清单。 -/
@[legal_model] def art236AppealDispositions : LegalModel (List Art236AppealDisposition) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 236, "1"⟩, "第二审人民法院对不服第一审判决的上诉、抗诉案件，经过审理后，应当按照下列情形分别处理："⟩
    "二审依事实、法律、量刑审查结果分别驳回维持、改判，或查清事实改判/撤销原判发回重审；第2款禁止依第3项发回重审后再次发回。"
    "因程序违法发回重审另见第238条（未在本模块重复登记）。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 236, "1.1"⟩, "（一）原判决认定事实和适用法律正确、量刑适当的，应当裁定驳回上诉或者抗诉，维持原判；"⟩ "第一项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 236, "1.2"⟩, "（二）原判决认定事实没有错误，但适用法律有错误，或者量刑不当的，应当改判；"⟩ "第二项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 236, "1.3"⟩, "（三）原判决事实不清楚或者证据不足的，可以在查清事实后改判；也可以裁定撤销原判，发回原审人民法院重新审判。"⟩ "第三项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 236, "2"⟩, "原审人民法院对于依照前款第三项规定发回重新审判的案件作出判决后，被告人提出上诉或者人民检察院提出抗诉的，第二审人民法院应当依法作出判决或者裁定，不得再发回原审人民法院重新审判。"⟩
        "第2款禁止二次因事实不清发回重审。"])
    [.affirmOriginalJudgment, .reviseForLawOrSentenceError, .reviseOrRemandForUnclearFacts]

/-- 第236条二审裁判方式词项映射。 -/
@[legal_model] def art236AppealDispositionTerms :
    LegalModel.EnumerationMapping art236AppealDispositions :=
  art236AppealDispositions.mapAtoms [
    ("裁定驳回上诉或者抗诉，维持原判", .affirmOriginalJudgment),
    ("应当改判", .reviseForLawOrSentenceError),
    ("可以在查清事实后改判；也可以裁定撤销原判，发回原审人民法院重新审判", .reviseOrRemandForUnclearFacts)
  ]

/-- 第236条二审审理后处理与禁止二次发回输入。 -/
@[legal_model] structure Art236DispositionFacts where
  factsCorrect : FactStatus
  lawCorrect : FactStatus
  sentenceAppropriate : FactStatus
  factsUnclearOrEvidenceInsufficient : FactStatus
  alreadyRemandedOnceUnderItem3 : FactStatus
  deriving DecidableEq, Repr

/-- 第236条四项输出：维持原判、直接改判、可撤销发回重审（排除已因第3项发回过一次）、必须直接裁判不得再发回。 -/
@[legal_auxiliary "第236条二审分流与禁止再发回四输出结构"]
structure Art236DispositionOutcome where
  mustAffirm : FactStatus
  mustReviseForLawOrSentence : FactStatus
  mayRemandUnderItem3 : FactStatus
  remandBarredMustDecideDirectly : FactStatus
  deriving DecidableEq, Repr

/-- 第236条第1、2款：二审维持/改判/发回重审分流及禁止就事实不清二次发回重审。 -/
@[legal_model] def art236SecondInstanceDisposition :
    LegalModel (Art236DispositionFacts → Art236DispositionOutcome) :=
  LegalModel.literal
    art236AppealDispositions.reading.source
    "事实法律正确且量刑适当须维持原判；事实无误而适用法律错误或量刑不当须改判；事实不清或证据不足可查清改判或发回重审，但若已依第3项发回重审过一次则严格禁止再发回，二审法院必须直接依法裁判。"
    "精确锁定第2款“不得再发回”硬约束。"
    (externalFacts := ["原判认定事实正确、适用法律正确、量刑适当、事实不清或证据不足、此前已依第1款第3项发回重审过一次。"])
    (fun f =>
      ⟨f.factsCorrect.and (f.lawCorrect.and f.sentenceAppropriate),
       f.factsCorrect.and (f.lawCorrect.not.or f.sentenceAppropriate.not),
       f.factsUnclearOrEvidenceInsufficient.and f.alreadyRemandedOnceUnderItem3.not,
       f.alreadyRemandedOnceUnderItem3⟩)

/-- 第236条全称充要刻画。 -/
theorem art236_second_instance_disposition_iff (f : Art236DispositionFacts) :
    ((art236SecondInstanceDisposition.expected f).mustAffirm = .established ↔
      f.factsCorrect = .established ∧ f.lawCorrect = .established ∧ f.sentenceAppropriate = .established) ∧
    ((art236SecondInstanceDisposition.expected f).mustAffirm = .negated ↔
      f.factsCorrect = .negated ∨ f.lawCorrect = .negated ∨ f.sentenceAppropriate = .negated) ∧
    ((art236SecondInstanceDisposition.expected f).mustReviseForLawOrSentence = .established ↔
      f.factsCorrect = .established ∧ (f.lawCorrect = .negated ∨ f.sentenceAppropriate = .negated)) ∧
    ((art236SecondInstanceDisposition.expected f).mustReviseForLawOrSentence = .negated ↔
      f.factsCorrect = .negated ∨ (f.lawCorrect = .established ∧ f.sentenceAppropriate = .established)) ∧
    ((art236SecondInstanceDisposition.expected f).mayRemandUnderItem3 = .established ↔
      f.factsUnclearOrEvidenceInsufficient = .established ∧ f.alreadyRemandedOnceUnderItem3 = .negated) ∧
    ((art236SecondInstanceDisposition.expected f).mayRemandUnderItem3 = .negated ↔
      f.factsUnclearOrEvidenceInsufficient = .negated ∨ f.alreadyRemandedOnceUnderItem3 = .established) ∧
    ((art236SecondInstanceDisposition.expected f).remandBarredMustDecideDirectly = .established ↔
      f.alreadyRemandedOnceUnderItem3 = .established) ∧
    ((art236SecondInstanceDisposition.expected f).remandBarredMustDecideDirectly = .negated ↔
      f.alreadyRemandedOnceUnderItem3 = .negated) := by
  simp [art236SecondInstanceDisposition, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-- 第239条：发回重审须另行组成合议庭依一审程序审判，重审判决仍可上诉、抗诉。 -/
@[legal_model] def art239RemandNewPanel :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 239, "1"⟩, "原审人民法院对于发回重新审判的案件，应当另行组成合议庭，依照第一审程序进行审判。对于重新审判后的判决，依照本法第二百二十七条、第二百二十八条、第二百二十九条的规定可以上诉、抗诉。"⟩
    "发回重审案件须另行组成合议庭按一审程序审理（合规判定），且重审判决依法重新开放上诉、抗诉权。"
    "限二审发回原审重审案件。"
    (externalFacts := ["属于发回重审案件、已另行组成合议庭并依一审程序审判。"])
    (fun isRemanded newPanelFirstInstance => (isRemanded.not.or newPanelFirstInstance, isRemanded))

/-- 第239条全称充要刻画。 -/
theorem art239_remand_new_panel_iff (r n : FactStatus) :
    ((art239RemandNewPanel.expected r n).1 = .established ↔ r = .negated ∨ n = .established) ∧
    ((art239RemandNewPanel.expected r n).1 = .negated ↔ r = .established ∧ n = .negated) ∧
    ((art239RemandNewPanel.expected r n).2 = .established ↔ r = .established) ∧
    ((art239RemandNewPanel.expected r n).2 = .negated ↔ r = .negated) := by
  simp [art239RemandNewPanel, or_eq_established_iff, FactStatus.or_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-- 第240条：对不服第一审裁定的上诉或者抗诉，参照第236、238、239条用裁定驳回或者撤销、变更原裁定。 -/
@[legal_model] def art240RulingAppealDisposition :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 240, "1"⟩, "第二审人民法院对不服第一审裁定的上诉或者抗诉，经过审查后，应当参照本法第二百三十六条、第二百三十八条和第二百三十九条的规定，分别情形用裁定驳回上诉、抗诉，或者撤销、变更原裁定。"⟩
    "对一审裁定的上诉抗诉一律采用裁定形式处理：原裁定正确则驳回，确有错误或程序违法则撤销或变更。"
    "形式限于裁定，不适用判决书形式。"
    (externalFacts := ["不服一审裁定提起上诉抗诉、原裁定认定事实与适用法律及程序无误。"])
    (fun isRulingAppeal originalRulingCorrect =>
      (isRulingAppeal.and originalRulingCorrect, isRulingAppeal.and originalRulingCorrect.not))

/-- 第240条全称充要刻画。 -/
theorem art240_ruling_appeal_iff (a c : FactStatus) :
    ((art240RulingAppealDisposition.expected a c).1 = .established ↔
      a = .established ∧ c = .established) ∧
    ((art240RulingAppealDisposition.expected a c).1 = .negated ↔
      a = .negated ∨ c = .negated) ∧
    ((art240RulingAppealDisposition.expected a c).2 = .established ↔
      a = .established ∧ c = .negated) ∧
    ((art240RulingAppealDisposition.expected a c).2 = .negated ↔
      a = .negated ∨ c = .established) := by
  simp [art240RulingAppealDisposition, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-- 第241条：二审发回原审重审案件，原审法院从收到发回案件之日起重新计算审理期限。 -/
@[legal_model] def art241RemandRecalculateClock :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 241, "1"⟩, "第二审人民法院发回原审人民法院重新审判的案件，原审人民法院从收到发回的案件之日起，重新计算审理期限。"⟩
    "二审发回重审且原审法院收到发回案件时，自收到之日起重新计算一审审理期限。"
    "具体审理期限长度衔接第208条或第212条。"
    (externalFacts := ["二审已发回原审重审、原审法院已收到发回案件。"])
    (fun remanded originalReceived => remanded.and originalReceived)

/-- 第241条全称充要刻画。 -/
theorem art241_remand_recalculate_iff (r o : FactStatus) :
    (art241RemandRecalculateClock.expected r o = .established ↔ r = .established ∧ o = .established) ∧
    (art241RemandRecalculateClock.expected r o = .negated ↔ r = .negated ∨ o = .negated) := by
  simp [art241RemandRecalculateClock, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第242条：二审审判上诉或者抗诉案件的程序，除本章已有规定外，参照第一审程序进行。 -/
@[legal_model] def art242SecondInstanceFallbackToFirst :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 242, "1"⟩, "第二审人民法院审判上诉或者抗诉案件的程序，除本章已有规定的以外，参照第一审程序的规定进行。"⟩
    "二审程序未作特别规定的事项，参照一审程序执行；本章已有特别规定者优先适用本章规定。"
    "严格保留特别规定优先于参照适用的法理顺位。"
    (externalFacts := ["处于二审上诉或抗诉程序、第二审程序本章已有特别规定。"])
    (fun inSecondInstance hasChapter3SpecialRule => inSecondInstance.and hasChapter3SpecialRule.not)

/-- 第242条全称充要刻画。 -/
theorem art242_second_fallback_iff (s h : FactStatus) :
    (art242SecondInstanceFallbackToFirst.expected s h = .established ↔
      s = .established ∧ h = .negated) ∧
    (art242SecondInstanceFallbackToFirst.expected s h = .negated ↔
      s = .negated ∨ h = .established) := by
  simp [art242SecondInstanceFallbackToFirst, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-- 第244条：第二审的判决、裁定和最高人民法院的判决、裁定，都是终审的判决、裁定。 -/
@[legal_model] def art244FinalityOfDecision :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 244, "1"⟩, "第二审的判决、裁定和最高人民法院的判决、裁定，都是终审的判决、裁定。"⟩
    "属于第二审裁判或最高人民法院裁判二者之一即为终审裁判，依法不得再行普通上诉或抗诉。"
    "终审裁判仍可通过第252条以下审判监督程序救济。"
    (externalFacts := ["属于第二审判决裁定、属于最高人民法院判决裁定。"])
    (fun isSecondInstance isSpcDecision => isSecondInstance.or isSpcDecision)

/-- 第244条全称充要刻画。 -/
theorem art244_finality_iff (s p : FactStatus) :
    (art244FinalityOfDecision.expected s p = .established ↔ s = .established ∨ p = .established) ∧
    (art244FinalityOfDecision.expected s p = .negated ↔ s = .negated ∧ p = .negated) := by
  simp [art244FinalityOfDecision, or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 第245条涉案财物及其孳息保管、返还、上缴国库与违法追责输入。 -/
@[legal_model] structure Art245SeizedPropertyFacts where
  propertySeizedOrFrozen : FactStatus
  isVictimLawfulProperty : FactStatus
  isContrabandOrPerishable : FactStatus
  judgmentEffective : FactStatus
  isIllicitProceedsOrFruits : FactStatus
  officerEmbezzledOrMisappropriated : FactStatus
  officerActConstitutesCrime : FactStatus
  deriving DecidableEq, Repr

/-- 第245条五项输出：应当及时返还被害人、依国家规定处理违禁/不宜保存物品、生效后上缴国库（排除返还被害人）、司法人员追刑责、不构成犯罪给予处分。 -/
@[legal_auxiliary "第245条涉案财物处置与追责五输出结构"]
structure Art245SeizedPropertyOutcome where
  mustReturnToVictimPromptly : FactStatus
  mustDisposePerStateRules : FactStatus
  mustTurnOverToStateTreasury : FactStatus
  officerCriminalLiability : FactStatus
  officerDisciplinarySanction : FactStatus
  deriving DecidableEq, Repr

/-- 第245条第1–5款：涉案财物及孳息保管移送、返还被害人、违禁/易损处理、生效后赃款赃物上缴国库（除返还被害人外）及贪污挪用私自处理追责。 -/
@[legal_model] def art245SeizedPropertyDisposal :
    LegalModel (Art245SeizedPropertyFacts → Art245SeizedPropertyOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 245, "4"⟩, "人民法院作出的判决生效以后，有关机关应当根据判决对查封、扣押、冻结的财物及其孳息进行处理。对查封、扣押、冻结的赃款赃物及其孳息，除依法返还被害人的以外，一律上缴国库。"⟩
    "被害人合法财产须及时返还；违禁品或不宜长期保存物品依国家规定处理；判决生效后赃款赃物及其孳息除返还被害人外一律上缴国库；司法工作人员贪污挪用私自处理的，构成犯罪追刑责、不构成犯罪给处分。"
    "精准区分被害人合法财产返还优先于上缴国库。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 245, "1"⟩, "公安机关、人民检察院和人民法院对查封、扣押、冻结的犯罪嫌疑人、被告人的财物及其孳息，应当妥善保管，以供核查，并制作清单，随案移送。任何单位和个人不得挪用或者自行处理。对被害人的合法财产，应当及时返还。对违禁品或者不宜长期保存的物品，应当依照国家有关规定处理。"⟩ "第1款保管、返还与违禁品处理。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 245, "2"⟩, "对作为证据使用的实物应当随案移送，对不宜移送的，应当将其清单、照片或者其他证明文件随案移送。"⟩ "第2款证据实物移送。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 245, "3"⟩, "人民法院作出的判决，应当对查封、扣押、冻结的财物及其孳息作出处理。"⟩ "第3款判决一并处理。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 245, "5"⟩, "司法工作人员贪污、挪用或者私自处理查封、扣押、冻结的财物及其孳息的，依法追究刑事责任；不构成犯罪的，给予处分。"⟩ "第5款司法工作人员责任。"])
    (externalFacts := ["涉案财物查封扣押冻结、属被害人合法财产、属违禁品或不宜长期保存、判决已生效、属赃款赃物及其孳息、司法人员贪污挪用私自处理、构成犯罪。"])
    (fun f =>
      ⟨f.propertySeizedOrFrozen.and f.isVictimLawfulProperty,
       f.propertySeizedOrFrozen.and f.isContrabandOrPerishable,
       f.propertySeizedOrFrozen.and
         (f.judgmentEffective.and (f.isIllicitProceedsOrFruits.and f.isVictimLawfulProperty.not)),
       f.officerEmbezzledOrMisappropriated.and f.officerActConstitutesCrime,
       f.officerEmbezzledOrMisappropriated.and f.officerActConstitutesCrime.not⟩)

/-- 第245条全称充要刻画。 -/
theorem art245_seized_property_iff (f : Art245SeizedPropertyFacts) :
    ((art245SeizedPropertyDisposal.expected f).mustReturnToVictimPromptly = .established ↔
      f.propertySeizedOrFrozen = .established ∧ f.isVictimLawfulProperty = .established) ∧
    ((art245SeizedPropertyDisposal.expected f).mustReturnToVictimPromptly = .negated ↔
      f.propertySeizedOrFrozen = .negated ∨ f.isVictimLawfulProperty = .negated) ∧
    ((art245SeizedPropertyDisposal.expected f).mustDisposePerStateRules = .established ↔
      f.propertySeizedOrFrozen = .established ∧ f.isContrabandOrPerishable = .established) ∧
    ((art245SeizedPropertyDisposal.expected f).mustDisposePerStateRules = .negated ↔
      f.propertySeizedOrFrozen = .negated ∨ f.isContrabandOrPerishable = .negated) ∧
    ((art245SeizedPropertyDisposal.expected f).mustTurnOverToStateTreasury = .established ↔
      f.propertySeizedOrFrozen = .established ∧ f.judgmentEffective = .established ∧
      f.isIllicitProceedsOrFruits = .established ∧ f.isVictimLawfulProperty = .negated) ∧
    ((art245SeizedPropertyDisposal.expected f).mustTurnOverToStateTreasury = .negated ↔
      f.propertySeizedOrFrozen = .negated ∨ f.judgmentEffective = .negated ∨
      f.isIllicitProceedsOrFruits = .negated ∨ f.isVictimLawfulProperty = .established) ∧
    ((art245SeizedPropertyDisposal.expected f).officerCriminalLiability = .established ↔
      f.officerEmbezzledOrMisappropriated = .established ∧ f.officerActConstitutesCrime = .established) ∧
    ((art245SeizedPropertyDisposal.expected f).officerCriminalLiability = .negated ↔
      f.officerEmbezzledOrMisappropriated = .negated ∨ f.officerActConstitutesCrime = .negated) ∧
    ((art245SeizedPropertyDisposal.expected f).officerDisciplinarySanction = .established ↔
      f.officerEmbezzledOrMisappropriated = .established ∧ f.officerActConstitutesCrime = .negated) ∧
    ((art245SeizedPropertyDisposal.expected f).officerDisciplinarySanction = .negated ↔
      f.officerEmbezzledOrMisappropriated = .negated ∨ f.officerActConstitutesCrime = .established) := by
  simp [art245SeizedPropertyDisposal, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-! ## 第246–251条：死刑复核程序 -/

/-- 第246条：死刑由最高人民法院核准。 -/
@[legal_model] def art246SpcDeathApproval :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 246, "1"⟩, "死刑由最高人民法院核准。"⟩
    "判处死刑立即执行的案件须经最高人民法院核准方可生效执行（死缓核准另见第248条）。"
    "最高人民法院一审或二审判处死刑亦体现终审与核准合一，下级法院判处死刑一律须报最高院核准。"
    (externalFacts := ["判处死刑立即执行、经最高人民法院核准。"])
    (fun isDeathImmediate spcApproved => isDeathImmediate.not.or spcApproved)

/-- 第246条全称充要刻画。 -/
theorem art246_spc_death_approval_iff (d a : FactStatus) :
    (art246SpcDeathApproval.expected d a = .established ↔ d = .negated ∨ a = .established) ∧
    (art246SpcDeathApproval.expected d a = .negated ↔ d = .established ∧ a = .negated) := by
  simp [art246SpcDeathApproval, or_eq_established_iff, FactStatus.or_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-- 第247条死刑逐级复核报请路径输入。 -/
@[legal_model] structure Art247DeathReviewPathFacts where
  intermediateFirstNoAppeal : FactStatus
  highCourtAgreesDeath : FactStatus
  highFirstNoAppealOrSecondDeath : FactStatus
  deriving DecidableEq, Repr

/-- 第247条三项输出：高院复核同意后报请最高院核准、高院不同意可提审或发回重审、高院一审不上诉或二审死刑直接报请最高院核准。 -/
@[legal_auxiliary "第247条死刑报核路径三输出结构"]
structure Art247DeathReviewPathOutcome where
  submitViaHighCourtToSpc : FactStatus
  highCourtMayBringUpOrRemand : FactStatus
  highCourtSubmitDirectlyToSpc : FactStatus
  deriving DecidableEq, Repr

/-- 第247条第1、2款：中院一审死刑不上诉经高院复核报最高院（不同意可提审或发回），高院一审不上诉及二审死刑报最高院核准。 -/
@[legal_model] def art247DeathReviewPaths :
    LegalModel (Art247DeathReviewPathFacts → Art247DeathReviewPathOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 247, "1"⟩, "中级人民法院判处死刑的第一审案件，被告人不上诉的，应当由高级人民法院复核后，报请最高人民法院核准。高级人民法院不同意判处死刑的，可以提审或者发回重新审判。"⟩
    "中院一审死刑不上诉须先经高院复核，同意则报最高院，不同意则提审或发回重审；高院一审不上诉或二审判处死刑的，直接报最高院核准。"
    "两款分列三条路径。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 247, "2"⟩, "高级人民法院判处死刑的第一审案件被告人不上诉的，和判处死刑的第二审案件，都应当报请最高人民法院核准。"⟩
        "第247条第2款高院死刑报最高院核准。"])
    (externalFacts := ["中院一审死刑不上诉、高院复核同意判处死刑、高院一审死刑不上诉或二审判处死刑。"])
    (fun f =>
      ⟨f.intermediateFirstNoAppeal.and f.highCourtAgreesDeath,
       f.intermediateFirstNoAppeal.and f.highCourtAgreesDeath.not,
       f.highFirstNoAppealOrSecondDeath⟩)

/-- 第247条全称充要刻画。 -/
theorem art247_death_review_paths_iff (f : Art247DeathReviewPathFacts) :
    ((art247DeathReviewPaths.expected f).submitViaHighCourtToSpc = .established ↔
      f.intermediateFirstNoAppeal = .established ∧ f.highCourtAgreesDeath = .established) ∧
    ((art247DeathReviewPaths.expected f).submitViaHighCourtToSpc = .negated ↔
      f.intermediateFirstNoAppeal = .negated ∨ f.highCourtAgreesDeath = .negated) ∧
    ((art247DeathReviewPaths.expected f).highCourtMayBringUpOrRemand = .established ↔
      f.intermediateFirstNoAppeal = .established ∧ f.highCourtAgreesDeath = .negated) ∧
    ((art247DeathReviewPaths.expected f).highCourtMayBringUpOrRemand = .negated ↔
      f.intermediateFirstNoAppeal = .negated ∨ f.highCourtAgreesDeath = .established) ∧
    ((art247DeathReviewPaths.expected f).highCourtSubmitDirectlyToSpc = .established ↔
      f.highFirstNoAppealOrSecondDeath = .established) ∧
    ((art247DeathReviewPaths.expected f).highCourtSubmitDirectlyToSpc = .negated ↔
      f.highFirstNoAppealOrSecondDeath = .negated) := by
  simp [art247DeathReviewPaths, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-- 第248条：中级人民法院判处死刑缓期二年执行的案件，由高级人民法院核准。 -/
@[legal_model] def art248ReprieveApprovalByHighCourt :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 248, "1"⟩, "中级人民法院判处死刑缓期二年执行的案件，由高级人民法院核准。"⟩
    "中院判处死刑缓期二年执行的案件须由高级人民法院核准。"
    "限中级人民法院判处死缓情形。"
    (externalFacts := ["中级人民法院判处死刑缓期二年执行、高级人民法院核准。"])
    (fun isIntermReprieve highApproved => isIntermReprieve.not.or highApproved)

/-- 第248条全称充要刻画。 -/
theorem art248_reprieve_approval_iff (r a : FactStatus) :
    (art248ReprieveApprovalByHighCourt.expected r a = .established ↔ r = .negated ∨ a = .established) ∧
    (art248ReprieveApprovalByHighCourt.expected r a = .negated ↔ r = .established ∧ a = .negated) := by
  simp [art248ReprieveApprovalByHighCourt, or_eq_established_iff, FactStatus.or_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-- 第249条：最高院复核死刑、高院复核死缓均应当由审判员三人组成合议庭进行。 -/
@[legal_model] def art249DeathReviewPanelValid :
    LegalModel (FactStatus → Option Nat → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 249, "1"⟩, "最高人民法院复核死刑案件，高级人民法院复核死刑缓期执行的案件，应当由审判员三人组成合议庭进行。"⟩
    "死刑及死缓复核合议庭必须纯由审判员组成且人数精确等于3人，不得由人民陪审员参加或变更人数。"
    "人数缺省时保留未决。"
    (externalFacts := ["合议庭成员全部为审判员、合议庭人数。"])
    (fun allJudges memberCount =>
      allJudges.and (match memberCount with
        | none => .undetermined
        | some n => FactStatus.ofBool (decide (n == 3))))

/-- 第249条全称充要刻画。 -/
theorem art249_death_review_panel_iff (j : FactStatus) (m : Option Nat) :
    (art249DeathReviewPanelValid.expected j m = .established ↔
      j = .established ∧ m = some 3) ∧
    (art249DeathReviewPanelValid.expected j m = .negated ↔
      j = .negated ∨ ∃ n, m = some n ∧ n ≠ 3) := by
  cases m with
  | none =>
    simp [art249DeathReviewPanelValid, FactStatus.and_eq_established_iff, and_eq_negated_iff]
  | some n =>
    by_cases h : n = 3
    · subst h
      simp [art249DeathReviewPanelValid, FactStatus.and_eq_established_iff, and_eq_negated_iff,
        FactStatus.ofBool]
    · simp [art249DeathReviewPanelValid, FactStatus.and_eq_established_iff, and_eq_negated_iff,
        FactStatus.ofBool, h]

/-- 第250条明列的最高院复核死刑裁判路径。 -/
@[legal_model, legal_non_action] inductive Art250ReviewRuling where
  | approveDeathPenalty
  | disapproveAndRemand
  | disapproveAndRevise
  deriving DecidableEq, Repr

/-- 第250条最高院死刑复核裁定清单。 -/
@[legal_model] def art250ReviewRulings : LegalModel (List Art250ReviewRuling) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 250, "1"⟩, "最高人民法院复核死刑案件，应当作出核准或者不核准死刑的裁定。对于不核准死刑的，最高人民法院可以发回重新审判或者予以改判。"⟩
    "最高院复核死刑作出核准裁定或不核准裁定，不核准时可以发回重审或直接改判。"
    "不核准时的两种处理路径均属法定授权。"
    [.approveDeathPenalty, .disapproveAndRemand, .disapproveAndRevise]

/-- 第250条复核裁定词项映射。 -/
@[legal_model] def art250ReviewRulingTerms :
    LegalModel.EnumerationMapping art250ReviewRulings :=
  art250ReviewRulings.mapAtoms [
    ("核准", .approveDeathPenalty),
    ("发回重新审判", .disapproveAndRemand),
    ("予以改判", .disapproveAndRevise)
  ]

/-- 第250条：核准与不核准（发回或改判）分流核验。 -/
@[legal_model] def art250DeathReviewDisposition :
    LegalModel (FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    art250ReviewRulings.reading.source
    "决定核准的作出核准死刑裁定；决定不核准的触发发回重新审判或予以改判权限。"
    "死刑是否核准的实体判断由最高院合议庭审查确定。"
    (externalFacts := ["最高人民法院决定核准死刑。"])
    (fun spcApproves => (spcApproves, spcApproves.not))

/-- 第250条全称充要刻画。 -/
theorem art250_death_review_disposition_iff (a : FactStatus) :
    ((art250DeathReviewDisposition.expected a).1 = .established ↔ a = .established) ∧
    ((art250DeathReviewDisposition.expected a).1 = .negated ↔ a = .negated) ∧
    ((art250DeathReviewDisposition.expected a).2 = .established ↔ a = .negated) ∧
    ((art250DeathReviewDisposition.expected a).2 = .negated ↔ a = .established) := by
  simp [art250DeathReviewDisposition, not_eq_established_iff, not_eq_negated_iff]

/-- 第251条死刑复核讯问、辩护律师意见与最高检通报输入。 -/
@[legal_model] structure Art251DeathReviewProcedureFacts where
  interrogatedDefendant : FactStatus
  defenseLawyerRequested : FactStatus
  heardDefenseLawyerOpinion : FactStatus
  notifiedSppOfResult : FactStatus
  deriving DecidableEq, Repr

/-- 第251条三项输出：讯问被告人义务合规、辩护律师提出要求时听取意见合规、通报最高检结果合规。 -/
@[legal_auxiliary "第251条死刑复核程序三输出结构"]
structure Art251DeathReviewProcedureOutcome where
  interrogationCompliant : FactStatus
  defenseHearingCompliant : FactStatus
  sppNotificationCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第251条第1、2款：最高院复核死刑须讯问被告人、律师提出要求的须听取意见；最高检可提意见，最高院须通报复核结果。 -/
@[legal_model] def art251DeathReviewProcedure :
    LegalModel (Art251DeathReviewProcedureFacts → Art251DeathReviewProcedureOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 251, "1"⟩, "最高人民法院复核死刑案件，应当讯问被告人，辩护律师提出要求的，应当听取辩护律师的意见。"⟩
    "最高院复核死刑必经讯问被告人；辩护律师提出要求的必听取意见；复核结果必须通报最高人民检察院。"
    "辩护律师未提出要求时不触发强制听取违背，但讯问与通报结果恒为强制义务。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 251, "2"⟩, "在复核死刑案件过程中，最高人民检察院可以向最高人民法院提出意见。最高人民法院应当将死刑复核结果通报最高人民检察院。"⟩
        "第251条第2款最高检提意见与结果通报。"])
    (externalFacts := ["已讯问被告人、辩护律师提出听取要求、已听取辩护律师意见、已将复核结果通报最高检。"])
    (fun f =>
      ⟨f.interrogatedDefendant,
       f.defenseLawyerRequested.not.or f.heardDefenseLawyerOpinion,
       f.notifiedSppOfResult⟩)

/-- 第251条全称充要刻画。 -/
theorem art251_death_review_procedure_iff (f : Art251DeathReviewProcedureFacts) :
    ((art251DeathReviewProcedure.expected f).interrogationCompliant = .established ↔
      f.interrogatedDefendant = .established) ∧
    ((art251DeathReviewProcedure.expected f).interrogationCompliant = .negated ↔
      f.interrogatedDefendant = .negated) ∧
    ((art251DeathReviewProcedure.expected f).defenseHearingCompliant = .established ↔
      f.defenseLawyerRequested = .negated ∨ f.heardDefenseLawyerOpinion = .established) ∧
    ((art251DeathReviewProcedure.expected f).defenseHearingCompliant = .negated ↔
      f.defenseLawyerRequested = .established ∧ f.heardDefenseLawyerOpinion = .negated) ∧
    ((art251DeathReviewProcedure.expected f).sppNotificationCompliant = .established ↔
      f.notifiedSppOfResult = .established) ∧
    ((art251DeathReviewProcedure.expected f).sppNotificationCompliant = .negated ↔
      f.notifiedSppOfResult = .negated) := by
  simp [art251DeathReviewProcedure, or_eq_established_iff, FactStatus.or_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

end CnLaw.Semantics.Procedural.CriminalProcedurePart2.AppealAndDeathPenaltyReview
