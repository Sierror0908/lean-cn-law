import CnLaw.Semantics.Procedural.CriminalProcedurePart2.Common

/-!
# 《中华人民共和国刑事诉讼法》自诉、简易与速裁程序（第210–226条）

- 官方法源：《中华人民共和国刑事诉讼法》（2018年10月26日修正施行，`cn_09_001`）。
- 覆盖范围：第三编第二章第二节自诉案件（第210–213条）、第三节简易程序（第214–221条）及
  第四节速裁程序（第222–226条），共 17 条。
- 建模要点：
  1. 第210–213条自诉三类受案范围、不适用调解例外（第210条第3项）、未羁押精确六个月审限（`PeriodSpec.months 6`）与反诉；
  2. 第214–219、221条简易程序适用要件、四项禁止情形、超三年必须合议庭、最后陈述不可剥夺与转普通程序；
  3. 第220条二十日审限与“一个半月”精确公历双候选解释（`一个月+15日` vs `45日`）全称分歧域与三态见证；
  4. 第222–226条速裁程序三年以下独任条件、六项禁止情形、当庭宣判、十日/十五日审限及四项转换触发情形。
-/

namespace CnLaw.Semantics.Procedural.CriminalProcedurePart2.PrivateSummaryAndExpedited

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.TimePeriod CnLaw.LegalModel CnLaw.Interpretation
open CnLaw.Semantics.Procedural.CriminalProcedurePart2.Common

/-! ## 第210–213条：自诉案件范围、审查受理、调解期限与反诉 -/

/-- 第210条明列的三类自诉案件范围。 -/
@[legal_model, legal_non_action] inductive Art210PrivateCaseCategory where
  | complaintOnlyOffense
  | minorWithVictimEvidence
  | publicToPrivateRefusalCase
  deriving DecidableEq, Repr

/-- 第210条自诉案件范围清单。 -/
@[legal_model] def art210PrivateCaseCategories : LegalModel (List Art210PrivateCaseCategory) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 210, "1"⟩, "自诉案件包括下列案件："⟩
    "自诉案件包括告诉才处理、被害人有证据证明的轻微刑事案件及公诉转自诉三类。"
    "第3项公诉转自诉案件在第212条明确排除调解。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 210, "1.1"⟩, "（一）告诉才处理的案件；"⟩ "第一项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 210, "1.2"⟩, "（二）被害人有证据证明的轻微刑事案件；"⟩ "第二项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 210, "1.3"⟩, "（三）被害人有证据证明对被告人侵犯自己人身、财产权利的行为应当依法追究刑事责任，而公安机关或者人民检察院不予追究被告人刑事责任的案件。"⟩ "第三项。"])
    [.complaintOnlyOffense, .minorWithVictimEvidence, .publicToPrivateRefusalCase]

/-- 第210条自诉范围词项映射。 -/
@[legal_model] def art210PrivateCaseCategoryTerms :
    LegalModel.EnumerationMapping art210PrivateCaseCategories :=
  art210PrivateCaseCategories.mapAtoms [
    ("告诉才处理的案件", .complaintOnlyOffense),
    ("被害人有证据证明的轻微刑事案件", .minorWithVictimEvidence),
    ("被害人有证据证明对被告人侵犯自己人身、财产权利的行为应当依法追究刑事责任，而公安机关或者人民检察院不予追究被告人刑事责任的案件",
      .publicToPrivateRefusalCase)
  ]

/-- 第210条：案件是否属于三类自诉案件之一。 -/
@[legal_model] def art210InPrivateProsecutionScope :
    LegalModel ((Art210PrivateCaseCategory → FactStatus) → FactStatus) :=
  LegalModel.literal
    art210PrivateCaseCategories.reading.source
    "三类自诉案件情形满足其一即纳入自诉受案范围。"
    "各类别具体构成要件按刑法及证据事实由外部输入。"
    (externalFacts := ["案件分别是否符合第210条三项自诉类别。"])
    (fun holds => anyStatus (art210PrivateCaseCategories.expected.map holds))

/-- 第210条全称充要刻画。 -/
theorem art210_private_scope_iff (h : Art210PrivateCaseCategory → FactStatus) :
    (art210InPrivateProsecutionScope.expected h = .established ↔
      h .complaintOnlyOffense = .established ∨ h .minorWithVictimEvidence = .established ∨
      h .publicToPrivateRefusalCase = .established) ∧
    (art210InPrivateProsecutionScope.expected h = .negated ↔
      h .complaintOnlyOffense = .negated ∧ h .minorWithVictimEvidence = .negated ∧
      h .publicToPrivateRefusalCase = .negated) := by
  simp [art210InPrivateProsecutionScope, art210PrivateCaseCategories, anyStatus,
    or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 第211条自诉案件审查处理与按撤诉处理输入。 -/
@[legal_model] structure Art211PrivateReviewFacts where
  factsClear : FactStatus
  sufficientEvidence : FactStatus
  lacksEvidenceOfCrime : FactStatus
  cannotSupplyAdditionalEvidence : FactStatus
  twiceLawfullySummonedNoJustifiableAbsence : FactStatus
  leftCourtMidTrialWithoutPermission : FactStatus
  judgeDoubtsEvidenceNeedsVerification : FactStatus
  deriving DecidableEq, Repr

/-- 第211条四项输出：应当开庭审判、应当说服撤回或裁定驳回、按撤诉处理、准用第196条调查核实证据。 -/
@[legal_auxiliary "第211条自诉审查处理四输出结构"]
structure Art211PrivateReviewOutcome where
  mustOpenTrial : FactStatus
  mustPersuadeWithdrawOrDismiss : FactStatus
  deemedWithdrawn : FactStatus
  appliesArt196Verification : FactStatus
  deriving DecidableEq, Repr

/-- 第211条第1–3款：自诉审查开庭、缺乏罪证说服撤回或驳回、两次传唤无故不到庭或中途退庭按撤诉处理及准用第196条核实证据。 -/
@[legal_model] def art211PrivateCaseReview :
    LegalModel (Art211PrivateReviewFacts → Art211PrivateReviewOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 211, "1"⟩, "人民法院对于自诉案件进行审查后，按照下列情形分别处理："⟩
    "事实清楚且有足够证据应当开庭；缺乏罪证且提不出补充证据应当说服撤回或裁定驳回；经两次依法传唤无正当理由拒不到庭或未经许可中途退庭按撤诉处理；庭审中对证据有疑问准用第196条核实。"
    "各项分流独立保留三态。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 211, "1.1"⟩, "（一）犯罪事实清楚，有足够证据的案件，应当开庭审判；"⟩ "第1款第1项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 211, "1.2"⟩, "（二）缺乏罪证的自诉案件，如果自诉人提不出补充证据，应当说服自诉人撤回自诉，或者裁定驳回。"⟩ "第1款第2项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 211, "2"⟩, "自诉人经两次依法传唤，无正当理由拒不到庭的，或者未经法庭许可中途退庭的，按撤诉处理。"⟩ "第2款按撤诉处理。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 211, "3"⟩, "法庭审理过程中，审判人员对证据有疑问，需要调查核实的，适用本法第一百九十六条的规定。"⟩ "第3款准用第196条。"])
    (externalFacts := ["犯罪事实清楚、有足够证据、缺乏罪证、提不出补充证据、两次依法传唤无正当理由不到庭、未经许可中途退庭、对证据有疑问需核实。"])
    (fun f =>
      ⟨f.factsClear.and f.sufficientEvidence,
       f.lacksEvidenceOfCrime.and f.cannotSupplyAdditionalEvidence,
       f.twiceLawfullySummonedNoJustifiableAbsence.or f.leftCourtMidTrialWithoutPermission,
       f.judgeDoubtsEvidenceNeedsVerification⟩)

/-- 第211条全称充要刻画。 -/
theorem art211_private_review_iff (f : Art211PrivateReviewFacts) :
    ((art211PrivateCaseReview.expected f).mustOpenTrial = .established ↔
      f.factsClear = .established ∧ f.sufficientEvidence = .established) ∧
    ((art211PrivateCaseReview.expected f).mustOpenTrial = .negated ↔
      f.factsClear = .negated ∨ f.sufficientEvidence = .negated) ∧
    ((art211PrivateCaseReview.expected f).mustPersuadeWithdrawOrDismiss = .established ↔
      f.lacksEvidenceOfCrime = .established ∧ f.cannotSupplyAdditionalEvidence = .established) ∧
    ((art211PrivateCaseReview.expected f).mustPersuadeWithdrawOrDismiss = .negated ↔
      f.lacksEvidenceOfCrime = .negated ∨ f.cannotSupplyAdditionalEvidence = .negated) ∧
    ((art211PrivateCaseReview.expected f).deemedWithdrawn = .established ↔
      f.twiceLawfullySummonedNoJustifiableAbsence = .established ∨
      f.leftCourtMidTrialWithoutPermission = .established) ∧
    ((art211PrivateCaseReview.expected f).deemedWithdrawn = .negated ↔
      f.twiceLawfullySummonedNoJustifiableAbsence = .negated ∧
      f.leftCourtMidTrialWithoutPermission = .negated) ∧
    ((art211PrivateCaseReview.expected f).appliesArt196Verification = .established ↔
      f.judgeDoubtsEvidenceNeedsVerification = .established) ∧
    ((art211PrivateCaseReview.expected f).appliesArt196Verification = .negated ↔
      f.judgeDoubtsEvidenceNeedsVerification = .negated) := by
  simp [art211PrivateCaseReview, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 第212条自诉调解、和解撤诉与审理期限输入（未羁押精确六个月复用 `TimePeriod`）。 -/
@[legal_model] structure Art212PrivateMediationDeadlineFacts where
  isPrivateCase : FactStatus
  isArt210Item3Case : FactStatus
  beforeJudgmentPronounced : FactStatus
  defendantDetained : FactStatus
  acceptanceDate : Ymd
  verdictDate : Ymd
  startRule : StartRule := .excludeStartDay
  policy : HolidayPolicy := .noRollover
  schedule : DaySchedule := calendarOnlySchedule

/-- 第212条四项输出：法院可以进行调解、自诉人可自行和解或撤回自诉、羁押案适用第208条第1-2款、未羁押案精确六个月内宣判。 -/
@[legal_auxiliary "第212条自诉调解与审限四输出结构"]
structure Art212PrivateMediationDeadlineOutcome where
  courtMayMediate : FactStatus
  maySettleOrWithdraw : FactStatus
  appliesArt208DetainedDeadlines : FactStatus
  withinSixMonthsUndetained : FactStatus
  deriving DecidableEq, Repr

/-- 第212条第1、2款：自诉调解（排除第210条第3项）、宣判前和解撤回、被羁押适用第208条第1-2款、未被羁押精确六个月内宣判。 -/
@[legal_model] def art212PrivateMediationAndDeadlines :
    LegalModel (Art212PrivateMediationDeadlineFacts → Art212PrivateMediationDeadlineOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 212, "1"⟩, "人民法院对自诉案件，可以进行调解；自诉人在宣告判决前，可以同被告人自行和解或者撤回自诉。本法第二百一十条第三项规定的案件不适用调解。"⟩
    "第210条第3项公诉转自诉案件明确排除法院调解，但不排除宣判前自行和解或撤回自诉；被告人未被羁押的自诉案件审限为受理后精确公历六个月。"
    "被羁押自诉案件适用第208条第1、2款（不包含第208条第3款公诉补侦重算）。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 212, "2"⟩, "人民法院审理自诉案件的期限，被告人被羁押的，适用本法第二百零八条第一款、第二款的规定；未被羁押的，应当在受理后六个月以内宣判。"⟩
        "第212条第2款自诉审理期限。"])
    (externalFacts := ["属于自诉案件、属于第210条第3项案件、处于宣判前、被告人被羁押、受理日与宣判日。"])
    (fun f =>
      ⟨f.isPrivateCase.and f.isArt210Item3Case.not,
       f.isPrivateCase.and f.beforeJudgmentPronounced,
       f.isPrivateCase.and f.defendantDetained,
       (f.isPrivateCase.and f.defendantDetained.not).and
         (withinCalendarPeriod f.acceptanceDate f.verdictDate (.months 6) f.startRule f.policy f.schedule)⟩)

/-- 第212条全称充要刻画。 -/
theorem art212_private_mediation_deadlines_iff (f : Art212PrivateMediationDeadlineFacts) :
    ((art212PrivateMediationAndDeadlines.expected f).courtMayMediate = .established ↔
      f.isPrivateCase = .established ∧ f.isArt210Item3Case = .negated) ∧
    ((art212PrivateMediationAndDeadlines.expected f).courtMayMediate = .negated ↔
      f.isPrivateCase = .negated ∨ f.isArt210Item3Case = .established) ∧
    ((art212PrivateMediationAndDeadlines.expected f).maySettleOrWithdraw = .established ↔
      f.isPrivateCase = .established ∧ f.beforeJudgmentPronounced = .established) ∧
    ((art212PrivateMediationAndDeadlines.expected f).maySettleOrWithdraw = .negated ↔
      f.isPrivateCase = .negated ∨ f.beforeJudgmentPronounced = .negated) ∧
    ((art212PrivateMediationAndDeadlines.expected f).appliesArt208DetainedDeadlines = .established ↔
      f.isPrivateCase = .established ∧ f.defendantDetained = .established) ∧
    ((art212PrivateMediationAndDeadlines.expected f).appliesArt208DetainedDeadlines = .negated ↔
      f.isPrivateCase = .negated ∨ f.defendantDetained = .negated) ∧
    ((art212PrivateMediationAndDeadlines.expected f).withinSixMonthsUndetained = .established ↔
      f.isPrivateCase = .established ∧ f.defendantDetained = .negated ∧
      ∃ endDay,
        exactPeriodEnd f.acceptanceDate (.months 6) f.startRule f.policy f.schedule = .determined endDay ∧
        f.acceptanceDate.valid = true ∧ f.verdictDate.valid = true ∧ endDay.valid = true ∧
        f.acceptanceDate.toOrdinal ≤ f.verdictDate.toOrdinal ∧ f.verdictDate.toOrdinal ≤ endDay.toOrdinal) ∧
    ((art212PrivateMediationAndDeadlines.expected f).withinSixMonthsUndetained = .negated ↔
      f.isPrivateCase = .negated ∨ f.defendantDetained = .established ∨
      ∃ endDay,
        exactPeriodEnd f.acceptanceDate (.months 6) f.startRule f.policy f.schedule = .determined endDay ∧
        f.acceptanceDate.valid = true ∧ f.verdictDate.valid = true ∧ endDay.valid = true ∧
        f.acceptanceDate.toOrdinal ≤ f.verdictDate.toOrdinal ∧ endDay.toOrdinal < f.verdictDate.toOrdinal) := by
  simp [art212PrivateMediationAndDeadlines, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff,
    withinCalendarPeriod_eq_established_iff, withinCalendarPeriod_eq_negated_iff,
    and_assoc, or_assoc]

/-- 第213条：自诉案件被告人在诉讼过程中可以对自诉人提起反诉，反诉适用自诉规定。 -/
@[legal_model] def art213Counterclaim :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 213, "1"⟩, "自诉案件的被告人在诉讼过程中，可以对自诉人提起反诉。反诉适用自诉的规定。"⟩
    "自诉案件被告人在诉讼过程中可提起反诉，反诉程序全面适用自诉规定。"
    "具体反诉标的关联性由配套司法解释核定，本模型核验程序资格与准用后果。"
    (externalFacts := ["属于自诉案件、处于诉讼过程中。"])
    (fun isPrivateCase duringLitigation =>
      let ok := isPrivateCase.and duringLitigation
      (ok, ok))

/-- 第213条全称充要刻画。 -/
theorem art213_counterclaim_iff (p l : FactStatus) :
    ((art213Counterclaim.expected p l).1 = .established ↔ p = .established ∧ l = .established) ∧
    ((art213Counterclaim.expected p l).1 = .negated ↔ p = .negated ∨ l = .negated) ∧
    ((art213Counterclaim.expected p l).2 = .established ↔ p = .established ∧ l = .established) ∧
    ((art213Counterclaim.expected p l).2 = .negated ↔ p = .negated ∨ l = .negated) := by
  simp [art213Counterclaim, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-! ## 第214–221条：简易程序条件、排除情形、审判组织、审限与程序转换 -/

/-- 第215条明列的不适用简易程序的四项情形。 -/
@[legal_model, legal_non_action] inductive Art215SummaryExclusion where
  | blindDeafMuteOrPartialMentalCapacity
  | majorSocialImpact
  | coDefendantDisputesOrObjects
  | otherUnsuitableForSummary
  deriving DecidableEq, Repr

/-- 第215条不适用简易程序四项情形清单。 -/
@[legal_model] def art215SummaryExclusions : LegalModel (List Art215SummaryExclusion) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 215, "1"⟩, "有下列情形之一的，不适用简易程序："⟩
    "存在四项排除情形之一的，依法绝对排除简易程序适用。"
    "与第214条正面三条件联立核验。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 215, "1.1"⟩, "（一）被告人是盲、聋、哑人，或者是尚未完全丧失辨认或者控制自己行为能力的精神病人的；"⟩ "第一项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 215, "1.2"⟩, "（二）有重大社会影响的；"⟩ "第二项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 215, "1.3"⟩, "（三）共同犯罪案件中部分被告人不认罪或者对适用简易程序有异议的；"⟩ "第三项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 215, "1.4"⟩, "（四）其他不宜适用简易程序审理的。"⟩ "第四项。"])
    [.blindDeafMuteOrPartialMentalCapacity, .majorSocialImpact,
     .coDefendantDisputesOrObjects, .otherUnsuitableForSummary]

/-- 第215条四项排除词项映射。 -/
@[legal_model] def art215SummaryExclusionTerms :
    LegalModel.EnumerationMapping art215SummaryExclusions :=
  art215SummaryExclusions.mapAtoms [
    ("被告人是盲、聋、哑人，或者是尚未完全丧失辨认或者控制自己行为能力的精神病人的",
      .blindDeafMuteOrPartialMentalCapacity),
    ("有重大社会影响的", .majorSocialImpact),
    ("共同犯罪案件中部分被告人不认罪或者对适用简易程序有异议的", .coDefendantDisputesOrObjects),
    ("其他不宜适用简易程序审理的", .otherUnsuitableForSummary)
  ]

/-- 第214–215条简易程序准入联立核验输入。 -/
@[legal_model] structure Art214And215SummaryEligibilityFacts where
  basicCourtJurisdiction : FactStatus
  factsClearEvidenceSufficient : FactStatus
  defendantConfessesNoFactObjection : FactStatus
  defendantNoSummaryObjection : FactStatus
  exclusionHolds : Art215SummaryExclusion → FactStatus

/-- 第214–215条三项输出：正面要件成立、触发排除情形、综合可适用简易程序。 -/
@[legal_auxiliary "第214与215条简易程序准入三输出结构"]
structure Art214And215SummaryEligibilityOutcome where
  art214PositiveConditionsMet : FactStatus
  art215Excluded : FactStatus
  summaryProcedureEligible : FactStatus
  deriving DecidableEq, Repr

/-- 第214–215条：基层法院管辖、事实清楚证据充分、认罪无异议、同意适用简易程序，且排除第215条四项禁止情形。 -/
@[legal_model] def art214And215SummaryEligibility :
    LegalModel (Art214And215SummaryEligibilityFacts → Art214And215SummaryEligibilityOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 214, "1"⟩, "基层人民法院管辖的案件，符合下列条件的，可以适用简易程序审判："⟩
    "第214条基层管辖及三项正面条件全部成立，且第215条四项排除情形全部否定时，方可适用简易程序。"
    "检察院提起公诉时可以建议适用简易程序见第214条第2款。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 214, "1.1"⟩, "（一）案件事实清楚、证据充分的；"⟩ "第214条第1款第1项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 214, "1.2"⟩, "（二）被告人承认自己所犯罪行，对指控的犯罪事实没有异议的；"⟩ "第214条第1款第2项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 214, "1.3"⟩, "（三）被告人对适用简易程序没有异议的。"⟩ "第214条第1款第3项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 214, "2"⟩, "人民检察院在提起公诉的时候，可以建议人民法院适用简易程序。"⟩ "第214条第2款检察建议。",
      .related art215SummaryExclusions.reading.source "第215条四项禁止适用情形。"])
    (externalFacts := ["基层法院管辖、事实清楚证据充分、认罪且对事实无异议、对适用简易程序无异议、第215条四项排除情形。"])
    (fun f =>
      let pos := f.basicCourtJurisdiction.and
        (f.factsClearEvidenceSufficient.and
          (f.defendantConfessesNoFactObjection.and f.defendantNoSummaryObjection))
      let excl := anyStatus (art215SummaryExclusions.expected.map f.exclusionHolds)
      ⟨pos, excl, pos.and excl.not⟩)

/-- 第214与215条全称充要刻画。 -/
theorem art214_215_summary_eligibility_iff (f : Art214And215SummaryEligibilityFacts) :
    ((art214And215SummaryEligibility.expected f).art214PositiveConditionsMet = .established ↔
      f.basicCourtJurisdiction = .established ∧ f.factsClearEvidenceSufficient = .established ∧
      f.defendantConfessesNoFactObjection = .established ∧ f.defendantNoSummaryObjection = .established) ∧
    ((art214And215SummaryEligibility.expected f).art214PositiveConditionsMet = .negated ↔
      f.basicCourtJurisdiction = .negated ∨ f.factsClearEvidenceSufficient = .negated ∨
      f.defendantConfessesNoFactObjection = .negated ∨ f.defendantNoSummaryObjection = .negated) ∧
    ((art214And215SummaryEligibility.expected f).art215Excluded = .established ↔
      f.exclusionHolds .blindDeafMuteOrPartialMentalCapacity = .established ∨
      f.exclusionHolds .majorSocialImpact = .established ∨
      f.exclusionHolds .coDefendantDisputesOrObjects = .established ∨
      f.exclusionHolds .otherUnsuitableForSummary = .established) ∧
    ((art214And215SummaryEligibility.expected f).art215Excluded = .negated ↔
      f.exclusionHolds .blindDeafMuteOrPartialMentalCapacity = .negated ∧
      f.exclusionHolds .majorSocialImpact = .negated ∧
      f.exclusionHolds .coDefendantDisputesOrObjects = .negated ∧
      f.exclusionHolds .otherUnsuitableForSummary = .negated) ∧
    ((art214And215SummaryEligibility.expected f).summaryProcedureEligible = .established ↔
      f.basicCourtJurisdiction = .established ∧ f.factsClearEvidenceSufficient = .established ∧
      f.defendantConfessesNoFactObjection = .established ∧ f.defendantNoSummaryObjection = .established ∧
      f.exclusionHolds .blindDeafMuteOrPartialMentalCapacity = .negated ∧
      f.exclusionHolds .majorSocialImpact = .negated ∧
      f.exclusionHolds .coDefendantDisputesOrObjects = .negated ∧
      f.exclusionHolds .otherUnsuitableForSummary = .negated) ∧
    ((art214And215SummaryEligibility.expected f).summaryProcedureEligible = .negated ↔
      f.basicCourtJurisdiction = .negated ∨ f.factsClearEvidenceSufficient = .negated ∨
      f.defendantConfessesNoFactObjection = .negated ∨ f.defendantNoSummaryObjection = .negated ∨
      f.exclusionHolds .blindDeafMuteOrPartialMentalCapacity = .established ∨
      f.exclusionHolds .majorSocialImpact = .established ∨
      f.exclusionHolds .coDefendantDisputesOrObjects = .established ∨
      f.exclusionHolds .otherUnsuitableForSummary = .established) := by
  simp [art214And215SummaryEligibility, art215SummaryExclusions, anyStatus,
    FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff, and_assoc, or_assoc]

/-- 第215条不适用简易程序四项排除情形独立全称充要刻画。 -/
theorem art215_summary_exclusions_iff (f : Art214And215SummaryEligibilityFacts) :
    ((art214And215SummaryEligibility.expected f).art215Excluded = .established ↔
      f.exclusionHolds .blindDeafMuteOrPartialMentalCapacity = .established ∨
      f.exclusionHolds .majorSocialImpact = .established ∨
      f.exclusionHolds .coDefendantDisputesOrObjects = .established ∨
      f.exclusionHolds .otherUnsuitableForSummary = .established) ∧
    ((art214And215SummaryEligibility.expected f).art215Excluded = .negated ↔
      f.exclusionHolds .blindDeafMuteOrPartialMentalCapacity = .negated ∧
      f.exclusionHolds .majorSocialImpact = .negated ∧
      f.exclusionHolds .coDefendantDisputesOrObjects = .negated ∧
      f.exclusionHolds .otherUnsuitableForSummary = .negated) :=
  ⟨(art214_215_summary_eligibility_iff f).2.2.1, (art214_215_summary_eligibility_iff f).2.2.2.1⟩

/-- 第216条简易程序审判组织与公诉人出庭输入（可能判处有期徒刑月数以 `36` 个月 = 3 年为界）。 -/
@[legal_model] structure Art216SummaryPanelFacts where
  possibleImprisonmentMonths : Option Nat
  usedSoleJudge : FactStatus
  usedCollegialPanel : FactStatus
  isPublicProsecution : FactStatus
  prosecutorAppeared : FactStatus
  deriving DecidableEq, Repr

/-- 第216条三项输出：允许独任审判（≤3年）、必须组成合议庭（>3年）、公诉简易程序检察院派员出庭合规。 -/
@[legal_auxiliary "第216条简易程序审判组织与出庭三输出结构"]
structure Art216SummaryPanelOutcome where
  soleJudgePermitted : FactStatus
  panelCompositionCompliant : FactStatus
  prosecutorAttendanceCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第216条第1、2款：可能判处三年有期徒刑以下（≤36月）可合议庭或独任，超过三年（>36月）应当合议庭；公诉简易案件检察院应当派员出庭。 -/
@[legal_model] def art216SummaryPanelAndAttendance :
    LegalModel (Art216SummaryPanelFacts → Art216SummaryPanelOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 216, "1"⟩, "适用简易程序审理案件，对可能判处三年有期徒刑以下刑罚的，可以组成合议庭进行审判，也可以由审判员一人独任审判；对可能判处的有期徒刑超过三年的，应当组成合议庭进行审判。"⟩
    "三年以下（≤36个月，含本数）合议庭或独任均合法；超过三年（>36个月）必须组成合议庭，不得独任；简易公诉案件人民检察院应当派员出庭。"
    "更轻刑种（拘役、管制、单处罚金等）传入月数 `some 0` 处理。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 216, "2"⟩, "适用简易程序审理公诉案件，人民检察院应当派员出席法庭。"⟩ "第2款公诉简易出庭义务。"])
    (externalFacts := ["可能判处有期徒刑月数、采用独任审判、采用合议庭、属公诉案件、检察院派员出庭。"])
    (fun f =>
      let le3y := withinLimit 36 f.possibleImprisonmentMonths
      let comp := f.usedCollegialPanel.or (le3y.and f.usedSoleJudge)
      ⟨le3y, comp, f.isPublicProsecution.not.or f.prosecutorAppeared⟩)

/-- 第216条全称充要刻画。 -/
theorem art216_summary_panel_iff (f : Art216SummaryPanelFacts) :
    ((art216SummaryPanelAndAttendance.expected f).soleJudgePermitted = .established ↔
      ∃ m, f.possibleImprisonmentMonths = some m ∧ m ≤ 36) ∧
    ((art216SummaryPanelAndAttendance.expected f).soleJudgePermitted = .negated ↔
      ∃ m, f.possibleImprisonmentMonths = some m ∧ 36 < m) ∧
    ((art216SummaryPanelAndAttendance.expected f).panelCompositionCompliant = .established ↔
      f.usedCollegialPanel = .established ∨
      ((∃ m, f.possibleImprisonmentMonths = some m ∧ m ≤ 36) ∧ f.usedSoleJudge = .established)) ∧
    ((art216SummaryPanelAndAttendance.expected f).panelCompositionCompliant = .negated ↔
      f.usedCollegialPanel = .negated ∧
      ((∃ m, f.possibleImprisonmentMonths = some m ∧ 36 < m) ∨ f.usedSoleJudge = .negated)) ∧
    ((art216SummaryPanelAndAttendance.expected f).prosecutorAttendanceCompliant = .established ↔
      f.isPublicProsecution = .negated ∨ f.prosecutorAppeared = .established) ∧
    ((art216SummaryPanelAndAttendance.expected f).prosecutorAttendanceCompliant = .negated ↔
      f.isPublicProsecution = .established ∧ f.prosecutorAppeared = .negated) := by
  simp [art216SummaryPanelAndAttendance, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff,
    withinLimit_eq_established_iff, withinLimit_eq_negated_iff]

/-- 第217条简易程序询问、告知与确认同意输入。 -/
@[legal_model] structure Art217SummaryConfirmationFacts where
  askedOpinionOnFacts : FactStatus
  notifiedSummaryLawRules : FactStatus
  confirmedDefendantConsent : FactStatus
  deriving DecidableEq, Repr

/-- 第217条：简易程序审理应当询问被告人对指控事实的意见、告知法律规定并确认其是否同意适用简易程序。 -/
@[legal_model] def art217SummaryConfirmation :
    LegalModel (Art217SummaryConfirmationFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 217, "1"⟩, "适用简易程序审理案件，审判人员应当询问被告人对指控的犯罪事实的意见，告知被告人适用简易程序审理的法律规定，确认被告人是否同意适用简易程序审理。"⟩
    "询问事实意见、告知法律规定、确认是否同意三项法定庭审核验环节全部完成方属合规。"
    "限简易程序审理案件。"
    (externalFacts := ["询问被告人对指控事实的意见、告知简易程序法律规定、确认被告人是否同意。"])
    (fun f => f.askedOpinionOnFacts.and (f.notifiedSummaryLawRules.and f.confirmedDefendantConsent))

/-- 第217条全称充要刻画。 -/
theorem art217_summary_confirmation_iff (f : Art217SummaryConfirmationFacts) :
    (art217SummaryConfirmation.expected f = .established ↔
      f.askedOpinionOnFacts = .established ∧ f.notifiedSummaryLawRules = .established ∧
      f.confirmedDefendantConsent = .established) ∧
    (art217SummaryConfirmation.expected f = .negated ↔
      f.askedOpinionOnFacts = .negated ∨ f.notifiedSummaryLawRules = .negated ∨
      f.confirmedDefendantConsent = .negated) := by
  simp [art217SummaryConfirmation, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第218条：简易程序经审判人员许可，被告人及其辩护人可以同公诉人、自诉人及其诉讼代理人互相辩论。 -/
@[legal_model] def art218SummaryDebatePermitted :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 218, "1"⟩, "适用简易程序审理案件，经审判人员许可，被告人及其辩护人可以同公诉人、自诉人及其诉讼代理人互相辩论。"⟩
    "简易程序虽简化辩论环节，经审判人员许可控辩双方仍可互相辩论。"
    "限简易程序审理中。"
    (externalFacts := ["适用简易程序、经审判人员许可。"])
    (fun inSummary judgePermitted => inSummary.and judgePermitted)

/-- 第218条全称充要刻画。 -/
theorem art218_summary_debate_iff (s p : FactStatus) :
    (art218SummaryDebatePermitted.expected s p = .established ↔ s = .established ∧ p = .established) ∧
    (art218SummaryDebatePermitted.expected s p = .negated ↔ s = .negated ∨ p = .negated) := by
  simp [art218SummaryDebatePermitted, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第219条：简易程序不受第一节送达/讯问/举证/辩论限制，但宣判前应当听取被告人最后陈述意见。 -/
@[legal_model] def art219SummarySimplificationAndFinalStatement :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 219, "1"⟩, "适用简易程序审理案件，不受本章第一节关于送达期限、讯问被告人、询问证人、鉴定人、出示证据、法庭辩论程序规定的限制。但在判决宣告前应当听取被告人的最后陈述意见。"⟩
    "适用简易程序触发普通程序送达与庭审步骤豁免，但宣判前听取被告人最后陈述意见仍为刚性底线义务。"
    "两项法律效果分列输出，不得以简化程序免除最后陈述。"
    (externalFacts := ["适用简易程序、宣判前已听取被告人最后陈述意见。"])
    (fun inSummary heardFinalStatement => (inSummary, inSummary.not.or heardFinalStatement))

/-- 第219条全称充要刻画。 -/
theorem art219_summary_final_statement_iff (s h : FactStatus) :
    ((art219SummarySimplificationAndFinalStatement.expected s h).1 = .established ↔ s = .established) ∧
    ((art219SummarySimplificationAndFinalStatement.expected s h).1 = .negated ↔ s = .negated) ∧
    ((art219SummarySimplificationAndFinalStatement.expected s h).2 = .established ↔
      s = .negated ∨ h = .established) ∧
    ((art219SummarySimplificationAndFinalStatement.expected s h).2 = .negated ↔
      s = .established ∧ h = .negated) := by
  simp [art219SummarySimplificationAndFinalStatement, or_eq_established_iff,
    FactStatus.or_eq_negated_iff, not_eq_established_iff, not_eq_negated_iff]

/-- 第220条简易程序审限计算：“一个月加十五日”精确公历届满日。 -/
@[legal_auxiliary "第220条“一个半月”候选读法一（精确公历一个月再加十五日）到期日计算"]
def oneMonthPlus15DaysEnd (startDate : Ymd)
    (rule : StartRule := .excludeStartDay)
    (policy : HolidayPolicy := .noRollover)
    (sched : DaySchedule := calendarOnlySchedule) : TimeOutcome Ymd :=
  match exactPeriodEnd startDate (.months 1) rule .noRollover sched with
  | .determined m1 => exactPeriodEnd m1 (.days 15) .excludeStartDay policy sched
  | .unknown r => .unknown r

/-- 第220条简易程序审限核验输入。 -/
@[legal_model] structure Art220SummaryDeadlineFacts where
  acceptanceDate : Ymd
  conclusionDate : Ymd
  possibleImprisonmentOver3Years : FactStatus
  startRule : StartRule := .excludeStartDay
  policy : HolidayPolicy := .noRollover
  schedule : DaySchedule := calendarOnlySchedule

/-- 第220条双输出：20日基本审限合限、超三年延长至“一个半月”（按精确1个月+15日基线）合限。 -/
@[legal_auxiliary "第220条简易程序审限双输出结构"]
structure Art220SummaryDeadlineOutcome where
  withinRegular20Days : FactStatus
  withinOver3YearsOneMonthPlus15Days : FactStatus
  deriving DecidableEq, Repr

/-- 第220条：简易程序受理后二十日以内审结，可能判处有期徒刑超过三年的可以延长至一个半月。 -/
@[legal_model] def art220SummaryDeadlines :
    LegalModel (Art220SummaryDeadlineFacts → Art220SummaryDeadlineOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 220, "1"⟩, "适用简易程序审理案件，人民法院应当在受理后二十日以内审结；对可能判处的有期徒刑超过三年的，可以延长至一个半月。"⟩
    "一般简易程序审限为受理后精确20日；可能判处有期徒刑超过3年的可延长至一个半月，法条未明示半个月按15日顺延抑或整段按45日计算，本模型同时设立双候选解释对比。"
    "超三年分档基线采用精确一个月再加15日，与45日口径的分歧见 `art220HalfMonthCandidates`。"
    (externalFacts := ["受理日、审结日、可能判处有期徒刑超过三年。"])
    (fun f =>
      let d20 := withinCalendarPeriod f.acceptanceDate f.conclusionDate (.days 20) f.startRule f.policy f.schedule
      let extWindow : FactStatus :=
        match oneMonthPlus15DaysEnd f.acceptanceDate f.startRule f.policy f.schedule with
        | .determined endDay =>
          match ymdLe? f.acceptanceDate f.conclusionDate, ymdLe? f.conclusionDate endDay with
          | some true, some ok => FactStatus.ofBool ok
          | _, _ => .undetermined
        | .unknown _ => .undetermined
      ⟨d20, f.possibleImprisonmentOver3Years.and extWindow⟩)

/-- 第220条20日审限全称充要刻画。 -/
theorem art220_summary_20_days_iff (f : Art220SummaryDeadlineFacts) :
    ((art220SummaryDeadlines.expected f).withinRegular20Days = .established ↔
      ∃ endDay,
        exactPeriodEnd f.acceptanceDate (.days 20) f.startRule f.policy f.schedule = .determined endDay ∧
        f.acceptanceDate.valid = true ∧ f.conclusionDate.valid = true ∧ endDay.valid = true ∧
        f.acceptanceDate.toOrdinal ≤ f.conclusionDate.toOrdinal ∧
        f.conclusionDate.toOrdinal ≤ endDay.toOrdinal) ∧
    ((art220SummaryDeadlines.expected f).withinRegular20Days = .negated ↔
      ∃ endDay,
        exactPeriodEnd f.acceptanceDate (.days 20) f.startRule f.policy f.schedule = .determined endDay ∧
        f.acceptanceDate.valid = true ∧ f.conclusionDate.valid = true ∧ endDay.valid = true ∧
        f.acceptanceDate.toOrdinal ≤ f.conclusionDate.toOrdinal ∧
        endDay.toOrdinal < f.conclusionDate.toOrdinal) := by
  simp [art220SummaryDeadlines, withinCalendarPeriod_eq_established_iff,
    withinCalendarPeriod_eq_negated_iff]

/-- 第220条“一个半月”双候选解释对照场景。 -/
@[legal_model] structure Art220HalfMonthCase where
  acceptanceDate : Ymd
  conclusionDate : Ymd
  deriving DecidableEq, Repr

/-- 第220条“一个半月”双候选读法并行输出。 -/
@[legal_auxiliary "第220条一个半月双候选读法输出结构"]
structure Art220HalfMonthDualResult where
  timelyIfOneMonthPlus15Days : Option Bool
  timelyIfFortyFiveDays : Option Bool
  deriving DecidableEq, Repr

/-- 第220条“一个半月”并行核验：对照“1个公历月+15日”与“45日”两项未核验候选读法。 -/
@[legal_model] def art220HalfMonthDualEval :
    LegalModel (Art220HalfMonthCase → Art220HalfMonthDualResult) :=
  LegalModel.literal
    art220SummaryDeadlines.reading.source
    "法条原文表述为“一个半月”而未写明“四十五日”，在大小月与闰月下，“1个公历月+15日”与“45日”会产生双向±1日分歧；并行输出两项未核验候选读法交法学复核。"
    "无节假日顺延基线，不自动选边。"
    (methods := [.literal, .systematic])
    (fun c =>
      let checkEnd (res : TimeOutcome Ymd) : Option Bool :=
        match res with
        | .determined endDay =>
          match ymdLe? c.acceptanceDate c.conclusionDate, ymdLe? c.conclusionDate endDay with
          | some true, some ok => some ok
          | _, _ => none
        | .unknown _ => none
      ⟨checkEnd (oneMonthPlus15DaysEnd c.acceptanceDate .excludeStartDay .noRollover calendarOnlySchedule),
       checkEnd (exactPeriodEnd c.acceptanceDate (.days 45) .excludeStartDay .noRollover calendarOnlySchedule)⟩)

/-- 候选解释一：“一个半月”按精确1个公历月加15日计算。 -/
@[legal_model] def art220OneMonthPlus15Candidate :
    Interpretation.Candidate Art220HalfMonthCase where
  id := "cn_09_001-art220-one-month-plus-15d"
  provisionId := "cn_09_001:2018-10-26:220.1"
  methods := [.literal, .systematic]
  basis := { kind := .statutoryText
             sourceTitle := "《刑事诉讼法》第220条（1个公历月+15日口径）"
             scopeNote := "法典正文未明示“半月”折算规则，待法学复核。" }
  status := .unverified
  applies := fun c => c.acceptanceDate.valid = true ∧ c.conclusionDate.valid = true
  holds := fun c => (art220HalfMonthDualEval.expected c).timelyIfOneMonthPlus15Days = some true

/-- 候选解释二：“一个半月”按固定45日计算。 -/
@[legal_model] def art220FortyFiveDaysCandidate :
    Interpretation.Candidate Art220HalfMonthCase where
  id := "cn_09_001-art220-forty-five-days"
  provisionId := "cn_09_001:2018-10-26:220.1"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "《刑事诉讼法》第220条（固定45日口径）"
             scopeNote := "法典正文未明示“一个半月”等于45日，待法学复核。" }
  status := .unverified
  applies := fun c => c.acceptanceDate.valid = true ∧ c.conclusionDate.valid = true
  holds := fun c => (art220HalfMonthDualEval.expected c).timelyIfFortyFiveDays = some true

/-- 第220条双候选容器与绑定。 -/
@[legal_model] structure Art220HalfMonthCandidatePair where
  oneMonthPlus15Days : Interpretation.Candidate Art220HalfMonthCase
  fortyFiveDays : Interpretation.Candidate Art220HalfMonthCase

@[legal_model] def art220HalfMonthCandidates : LegalModel Art220HalfMonthCandidatePair :=
  LegalModel.literal
    art220SummaryDeadlines.reading.source
    "将第220条“一个半月”两项未核验候选读法并列绑定于本法源。"
    "均保持 `.unverified` 状态，不自动选边。"
    (methods := [.literal, .systematic])
    ⟨art220OneMonthPlus15Candidate, art220FortyFiveDaysCandidate⟩

/-- 第220条“一个半月”全称分歧域定理与双向见证（1月起算46日>45日、闰2月起算44日<45日、4月起算均为45日一致）。 -/
theorem art220_half_month_disagreement_iff (c : Art220HalfMonthCase) (e1 e2 : Ymd)
    (h1 : oneMonthPlus15DaysEnd c.acceptanceDate .excludeStartDay .noRollover calendarOnlySchedule = .determined e1)
    (h2 : exactPeriodEnd c.acceptanceDate (.days 45) .excludeStartDay .noRollover calendarOnlySchedule = .determined e2)
    (hva : c.acceptanceDate.valid = true) (hvc : c.conclusionDate.valid = true)
    (hv1 : e1.valid = true) (hv2 : e2.valid = true)
    (hord : c.acceptanceDate.toOrdinal ≤ c.conclusionDate.toOrdinal) :
    ((art220OneMonthPlus15Candidate.holds c ∧ ¬ art220FortyFiveDaysCandidate.holds c) ∨
     (art220FortyFiveDaysCandidate.holds c ∧ ¬ art220OneMonthPlus15Candidate.holds c)) ↔
      ((e2.toOrdinal < c.conclusionDate.toOrdinal ∧ c.conclusionDate.toOrdinal ≤ e1.toOrdinal) ∨
       (e1.toOrdinal < c.conclusionDate.toOrdinal ∧ c.conclusionDate.toOrdinal ≤ e2.toOrdinal)) := by
  unfold art220OneMonthPlus15Candidate art220FortyFiveDaysCandidate art220HalfMonthDualEval
  simp only [literal_expected, h1, h2, ymdLe?, hva, hvc, hv1, hv2, Bool.and_self, ↓reduceIte,
    hord, decide_true, Option.some.injEq, decide_eq_true_eq]
  constructor
  · rintro (⟨hle1, hnle2⟩ | ⟨hle2, hnle1⟩)
    · exact Or.inl ⟨Nat.lt_of_not_le hnle2, hle1⟩
    · exact Or.inr ⟨Nat.lt_of_not_le hnle1, hle2⟩
  · rintro (⟨hlt2, hle1⟩ | ⟨hlt1, hle2⟩)
    · exact Or.inl ⟨hle1, Nat.not_le.mpr hlt2⟩
    · exact Or.inr ⟨hle2, Nat.not_le.mpr hlt1⟩

/-- 第220条双向分歧与一致见证：2024-01-01→02-16（月+15胜），2024-02-01→03-17（45日胜），2024-04-01→05-16（双成立）。 -/
theorem art220_half_month_bidirectional_witness :
    DisagreeOn
      (fun c => c.acceptanceDate.valid = true ∧ c.conclusionDate.valid = true)
      art220OneMonthPlus15Candidate.holds
      art220FortyFiveDaysCandidate.holds ∧
    (art220HalfMonthDualEval.expected ⟨⟨2024, 1, 1⟩, ⟨2024, 2, 16⟩⟩ = ⟨some true, some false⟩) ∧
    (art220HalfMonthDualEval.expected ⟨⟨2024, 2, 1⟩, ⟨2024, 3, 17⟩⟩ = ⟨some false, some true⟩) ∧
    (art220HalfMonthDualEval.expected ⟨⟨2024, 4, 1⟩, ⟨2024, 5, 16⟩⟩ = ⟨some true, some true⟩) := by
  refine ⟨⟨⟨⟨2024, 1, 1⟩, ⟨2024, 2, 16⟩⟩, by decide,
    Or.inl ⟨by simp [art220OneMonthPlus15Candidate]; decide,
            by simp [art220FortyFiveDaysCandidate]; decide⟩⟩,
    by decide, by decide, by decide⟩

/-- 第221条：简易程序审理过程中发现不宜适用简易程序的，应当按第一节公诉或第二节自诉程序重新审理。 -/
@[legal_model] def art221SummaryConversion :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 221, "1"⟩, "人民法院在审理过程中，发现不宜适用简易程序的，应当按照本章第一节或者第二节的规定重新审理。"⟩
    "简易程序审理中发现不宜继续适用时，必须转为普通公诉或自诉程序重新审理。"
    "转换后须依对应普通程序重行审理。"
    (externalFacts := ["正在适用简易程序审理、发现不宜适用简易程序。"])
    (fun inSummary foundUnsuitable => inSummary.and foundUnsuitable)

/-- 第221条全称充要刻画。 -/
theorem art221_summary_conversion_iff (s u : FactStatus) :
    (art221SummaryConversion.expected s u = .established ↔ s = .established ∧ u = .established) ∧
    (art221SummaryConversion.expected s u = .negated ↔ s = .negated ∨ u = .negated) := by
  simp [art221SummaryConversion, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-! ## 第222–226条：速裁程序条件、六项排除、庭审简化、十日/十五日审限与程序转换 -/

/-- 第223条明列的不适用速裁程序的六项情形。 -/
@[legal_model, legal_non_action] inductive Art223ExpeditedExclusion where
  | blindDeafMuteOrPartialMentalCapacity
  | minorDefendant
  | majorSocialImpact
  | coDefendantObjects
  | civilCompensationUnsettled
  | otherUnsuitableForExpedited
  deriving DecidableEq, Repr

/-- 第223条不适用速裁程序六项情形清单。 -/
@[legal_model] def art223ExpeditedExclusions : LegalModel (List Art223ExpeditedExclusion) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 223, "1"⟩, "有下列情形之一的，不适用速裁程序："⟩
    "存在六项排除情形之一的（含未成年人、附民赔偿未达成调解或和解协议等），绝对排除速裁程序。"
    "与第222条正面要件联立核验。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 223, "1.1"⟩, "（一）被告人是盲、聋、哑人，或者是尚未完全丧失辨认或者控制自己行为能力的精神病人的；"⟩ "第一项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 223, "1.2"⟩, "（二）被告人是未成年人的；"⟩ "第二项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 223, "1.3"⟩, "（三）案件有重大社会影响的；"⟩ "第三项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 223, "1.4"⟩, "（四）共同犯罪案件中部分被告人对指控的犯罪事实、罪名、量刑建议或者适用速裁程序有异议的；"⟩ "第四项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 223, "1.5"⟩, "（五）被告人与被害人或者其法定代理人没有就附带民事诉讼赔偿等事项达成调解或者和解协议的；"⟩ "第五项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 223, "1.6"⟩, "（六）其他不宜适用速裁程序审理的。"⟩ "第六项。"])
    [.blindDeafMuteOrPartialMentalCapacity, .minorDefendant, .majorSocialImpact,
     .coDefendantObjects, .civilCompensationUnsettled, .otherUnsuitableForExpedited]

/-- 第223条六项排除词项映射。 -/
@[legal_model] def art223ExpeditedExclusionTerms :
    LegalModel.EnumerationMapping art223ExpeditedExclusions :=
  art223ExpeditedExclusions.mapAtoms [
    ("被告人是盲、聋、哑人，或者是尚未完全丧失辨认或者控制自己行为能力的精神病人的",
      .blindDeafMuteOrPartialMentalCapacity),
    ("被告人是未成年人的", .minorDefendant),
    ("案件有重大社会影响的", .majorSocialImpact),
    ("共同犯罪案件中部分被告人对指控的犯罪事实、罪名、量刑建议或者适用速裁程序有异议的", .coDefendantObjects),
    ("被告人与被害人或者其法定代理人没有就附带民事诉讼赔偿等事项达成调解或者和解协议的",
      .civilCompensationUnsettled),
    ("其他不宜适用速裁程序审理的", .otherUnsuitableForExpedited)
  ]

/-- 第222–223条速裁程序准入联立核验输入。 -/
@[legal_model] structure Art222And223ExpeditedEligibilityFacts where
  basicCourtJurisdiction : FactStatus
  possibleImprisonmentMonths : Option Nat
  factsClearEvidenceReliableSufficient : FactStatus
  pleaLeniencyAndAgreesExpedited : FactStatus
  exclusionHolds : Art223ExpeditedExclusion → FactStatus

/-- 第222–223条三项输出：第222条正面要件成立、触发第223条排除、综合可适用速裁独任审判。 -/
@[legal_auxiliary "第222与223条速裁程序准入三输出结构"]
structure Art222And223ExpeditedEligibilityOutcome where
  art222PositiveConditionsMet : FactStatus
  art223Excluded : FactStatus
  expeditedSoleJudgeEligible : FactStatus
  deriving DecidableEq, Repr

/-- 第222–223条：基层管辖、可能判处三年有期徒刑以下（≤36月）、事实清楚证据确实充分、认罪认罚并同意速裁，且无第223条六项排除情形。 -/
@[legal_model] def art222And223ExpeditedEligibility :
    LegalModel (Art222And223ExpeditedEligibilityFacts → Art222And223ExpeditedEligibilityOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 222, "1"⟩, "基层人民法院管辖的可能判处三年有期徒刑以下刑罚的案件，案件事实清楚，证据确实、充分，被告人认罪认罚并同意适用速裁程序的，可以适用速裁程序，由审判员一人独任审判。"⟩
    "速裁程序须满足基层管辖、可能判处3年以下（≤36月）、事实清楚证据确实充分、认罪认罚并同意速裁，且全部六项第223条排除情形均被否定；适用速裁由审判员一人独任审判。"
    "检察院提起公诉时可以建议适用速裁见第222条第2款。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 222, "2"⟩, "人民检察院在提起公诉的时候，可以建议人民法院适用速裁程序。"⟩ "第222条第2款检察建议。",
      .related art223ExpeditedExclusions.reading.source "第223条六项禁止适用情形。"])
    (externalFacts := ["基层法院管辖、可能判处有期徒刑月数、事实清楚证据确实充分、认罪认罚并同意速裁、第223条六项排除情形。"])
    (fun f =>
      let pos := f.basicCourtJurisdiction.and
        ((withinLimit 36 f.possibleImprisonmentMonths).and
          (f.factsClearEvidenceReliableSufficient.and f.pleaLeniencyAndAgreesExpedited))
      let excl := anyStatus (art223ExpeditedExclusions.expected.map f.exclusionHolds)
      ⟨pos, excl, pos.and excl.not⟩)

/-- 第222与223条全称充要刻画。 -/
theorem art222_223_expedited_eligibility_iff (f : Art222And223ExpeditedEligibilityFacts) :
    ((art222And223ExpeditedEligibility.expected f).art222PositiveConditionsMet = .established ↔
      f.basicCourtJurisdiction = .established ∧
      (∃ m, f.possibleImprisonmentMonths = some m ∧ m ≤ 36) ∧
      f.factsClearEvidenceReliableSufficient = .established ∧
      f.pleaLeniencyAndAgreesExpedited = .established) ∧
    ((art222And223ExpeditedEligibility.expected f).art222PositiveConditionsMet = .negated ↔
      f.basicCourtJurisdiction = .negated ∨
      (∃ m, f.possibleImprisonmentMonths = some m ∧ 36 < m) ∨
      f.factsClearEvidenceReliableSufficient = .negated ∨
      f.pleaLeniencyAndAgreesExpedited = .negated) ∧
    ((art222And223ExpeditedEligibility.expected f).art223Excluded = .established ↔
      f.exclusionHolds .blindDeafMuteOrPartialMentalCapacity = .established ∨
      f.exclusionHolds .minorDefendant = .established ∨
      f.exclusionHolds .majorSocialImpact = .established ∨
      f.exclusionHolds .coDefendantObjects = .established ∨
      f.exclusionHolds .civilCompensationUnsettled = .established ∨
      f.exclusionHolds .otherUnsuitableForExpedited = .established) ∧
    ((art222And223ExpeditedEligibility.expected f).art223Excluded = .negated ↔
      f.exclusionHolds .blindDeafMuteOrPartialMentalCapacity = .negated ∧
      f.exclusionHolds .minorDefendant = .negated ∧
      f.exclusionHolds .majorSocialImpact = .negated ∧
      f.exclusionHolds .coDefendantObjects = .negated ∧
      f.exclusionHolds .civilCompensationUnsettled = .negated ∧
      f.exclusionHolds .otherUnsuitableForExpedited = .negated) ∧
    ((art222And223ExpeditedEligibility.expected f).expeditedSoleJudgeEligible = .established ↔
      f.basicCourtJurisdiction = .established ∧
      (∃ m, f.possibleImprisonmentMonths = some m ∧ m ≤ 36) ∧
      f.factsClearEvidenceReliableSufficient = .established ∧
      f.pleaLeniencyAndAgreesExpedited = .established ∧
      f.exclusionHolds .blindDeafMuteOrPartialMentalCapacity = .negated ∧
      f.exclusionHolds .minorDefendant = .negated ∧
      f.exclusionHolds .majorSocialImpact = .negated ∧
      f.exclusionHolds .coDefendantObjects = .negated ∧
      f.exclusionHolds .civilCompensationUnsettled = .negated ∧
      f.exclusionHolds .otherUnsuitableForExpedited = .negated) ∧
    ((art222And223ExpeditedEligibility.expected f).expeditedSoleJudgeEligible = .negated ↔
      f.basicCourtJurisdiction = .negated ∨
      (∃ m, f.possibleImprisonmentMonths = some m ∧ 36 < m) ∨
      f.factsClearEvidenceReliableSufficient = .negated ∨
      f.pleaLeniencyAndAgreesExpedited = .negated ∨
      f.exclusionHolds .blindDeafMuteOrPartialMentalCapacity = .established ∨
      f.exclusionHolds .minorDefendant = .established ∨
      f.exclusionHolds .majorSocialImpact = .established ∨
      f.exclusionHolds .coDefendantObjects = .established ∨
      f.exclusionHolds .civilCompensationUnsettled = .established ∨
      f.exclusionHolds .otherUnsuitableForExpedited = .established) := by
  simp [art222And223ExpeditedEligibility, art223ExpeditedExclusions, anyStatus,
    FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff,
    withinLimit_eq_established_iff, withinLimit_eq_negated_iff, and_assoc, or_assoc]

/-- 第223条不适用速裁程序六项排除情形独立全称充要刻画。 -/
theorem art223_expedited_exclusions_iff (f : Art222And223ExpeditedEligibilityFacts) :
    ((art222And223ExpeditedEligibility.expected f).art223Excluded = .established ↔
      f.exclusionHolds .blindDeafMuteOrPartialMentalCapacity = .established ∨
      f.exclusionHolds .minorDefendant = .established ∨
      f.exclusionHolds .majorSocialImpact = .established ∨
      f.exclusionHolds .coDefendantObjects = .established ∨
      f.exclusionHolds .civilCompensationUnsettled = .established ∨
      f.exclusionHolds .otherUnsuitableForExpedited = .established) ∧
    ((art222And223ExpeditedEligibility.expected f).art223Excluded = .negated ↔
      f.exclusionHolds .blindDeafMuteOrPartialMentalCapacity = .negated ∧
      f.exclusionHolds .minorDefendant = .negated ∧
      f.exclusionHolds .majorSocialImpact = .negated ∧
      f.exclusionHolds .coDefendantObjects = .negated ∧
      f.exclusionHolds .civilCompensationUnsettled = .negated ∧
      f.exclusionHolds .otherUnsuitableForExpedited = .negated) :=
  ⟨(art222_223_expedited_eligibility_iff f).2.2.1, (art222_223_expedited_eligibility_iff f).2.2.2.1⟩

/-- 第224条速裁程序审理底线与当庭宣判输入。 -/
@[legal_model] structure Art224ExpeditedHearingFacts where
  inExpeditedProcedure : FactStatus
  heardDefenseOpinion : FactStatus
  heardDefendantFinalStatement : FactStatus
  pronouncedInCourtImmediately : FactStatus
  deriving DecidableEq, Repr

/-- 第224条双输出：听取辩护人意见与最后陈述底线合规、应当当庭宣判合规。 -/
@[legal_auxiliary "第224条速裁底线与当庭宣判双输出结构"]
structure Art224ExpeditedHearingOutcome where
  preVerdictHearingFloorCompliant : FactStatus
  immediatePronouncementCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第224条第1、2款：速裁不受送达期限限制、一般不进行法庭调查辩论，但宣判前应当听取辩护人意见和被告人最后陈述，并应当当庭宣判。 -/
@[legal_model] def art224ExpeditedHearingFloor :
    LegalModel (Art224ExpeditedHearingFacts → Art224ExpeditedHearingOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 224, "1"⟩, "适用速裁程序审理案件，不受本章第一节规定的送达期限的限制，一般不进行法庭调查、法庭辩论，但在判决宣告前应当听取辩护人的意见和被告人的最后陈述意见。"⟩
    "速裁程序虽简化调查辩论，仍强制要求宣判前听取辩护人意见和被告人最后陈述，并强制当庭宣判。"
    "两项刚性义务分列输出。"
    (supporting := [.related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 224, "2"⟩, "适用速裁程序审理案件，应当当庭宣判。"⟩ "第2款当庭宣判。"])
    (externalFacts := ["适用速裁程序、听取辩护人意见、听取被告人最后陈述、当庭宣判。"])
    (fun f =>
      ⟨f.inExpeditedProcedure.not.or (f.heardDefenseOpinion.and f.heardDefendantFinalStatement),
       f.inExpeditedProcedure.not.or f.pronouncedInCourtImmediately⟩)

/-- 第224条全称充要刻画。 -/
theorem art224_expedited_hearing_iff (f : Art224ExpeditedHearingFacts) :
    ((art224ExpeditedHearingFloor.expected f).preVerdictHearingFloorCompliant = .established ↔
      f.inExpeditedProcedure = .negated ∨
      (f.heardDefenseOpinion = .established ∧ f.heardDefendantFinalStatement = .established)) ∧
    ((art224ExpeditedHearingFloor.expected f).preVerdictHearingFloorCompliant = .negated ↔
      f.inExpeditedProcedure = .established ∧
      (f.heardDefenseOpinion = .negated ∨ f.heardDefendantFinalStatement = .negated)) ∧
    ((art224ExpeditedHearingFloor.expected f).immediatePronouncementCompliant = .established ↔
      f.inExpeditedProcedure = .negated ∨ f.pronouncedInCourtImmediately = .established) ∧
    ((art224ExpeditedHearingFloor.expected f).immediatePronouncementCompliant = .negated ↔
      f.inExpeditedProcedure = .established ∧ f.pronouncedInCourtImmediately = .negated) := by
  simp [art224ExpeditedHearingFloor, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-- 第225条速裁程序审限输入（10日基本、可能判处有期徒刑超过1年即 >12个月可延至15日）。 -/
@[legal_model] structure Art225ExpeditedDeadlineFacts where
  acceptanceDate : Ymd
  conclusionDate : Ymd
  possibleImprisonmentMonths : Option Nat
  startRule : StartRule := .excludeStartDay
  policy : HolidayPolicy := .noRollover
  schedule : DaySchedule := calendarOnlySchedule

/-- 第225条双输出：10日基本审限合限、超过一年（>12月）延长至15日合限。 -/
@[legal_auxiliary "第225条速裁审限双输出结构"]
structure Art225ExpeditedDeadlineOutcome where
  withinRegular10Days : FactStatus
  withinOver1Year15Days : FactStatus
  deriving DecidableEq, Repr

/-- 第225条：速裁程序受理后十日以内审结；可能判处有期徒刑超过一年的可以延长至十五日。 -/
@[legal_model] def art225ExpeditedDeadlines :
    LegalModel (Art225ExpeditedDeadlineFacts → Art225ExpeditedDeadlineOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 225, "1"⟩, "适用速裁程序审理案件，人民法院应当在受理后十日以内审结；对可能判处的有期徒刑超过一年的，可以延长至十五日。"⟩
    "速裁程序一般为10日；可能判处有期徒刑严格超过1年（>12个月，12个月整不满足“超过一年”）方可延长至15日。"
    "使用精确 `TimePeriod` 计算10日与15日到期日。"
    (externalFacts := ["受理日、审结日、可能判处有期徒刑月数。"])
    (fun f =>
      ⟨withinCalendarPeriod f.acceptanceDate f.conclusionDate (.days 10) f.startRule f.policy f.schedule,
       (strictlyOver 12 f.possibleImprisonmentMonths).and
         (withinCalendarPeriod f.acceptanceDate f.conclusionDate (.days 15) f.startRule f.policy f.schedule)⟩)

/-- 第225条全称充要刻画。 -/
theorem art225_expedited_deadlines_iff (f : Art225ExpeditedDeadlineFacts) :
    ((art225ExpeditedDeadlines.expected f).withinRegular10Days = .established ↔
      ∃ endDay,
        exactPeriodEnd f.acceptanceDate (.days 10) f.startRule f.policy f.schedule = .determined endDay ∧
        f.acceptanceDate.valid = true ∧ f.conclusionDate.valid = true ∧ endDay.valid = true ∧
        f.acceptanceDate.toOrdinal ≤ f.conclusionDate.toOrdinal ∧
        f.conclusionDate.toOrdinal ≤ endDay.toOrdinal) ∧
    ((art225ExpeditedDeadlines.expected f).withinRegular10Days = .negated ↔
      ∃ endDay,
        exactPeriodEnd f.acceptanceDate (.days 10) f.startRule f.policy f.schedule = .determined endDay ∧
        f.acceptanceDate.valid = true ∧ f.conclusionDate.valid = true ∧ endDay.valid = true ∧
        f.acceptanceDate.toOrdinal ≤ f.conclusionDate.toOrdinal ∧
        endDay.toOrdinal < f.conclusionDate.toOrdinal) ∧
    ((art225ExpeditedDeadlines.expected f).withinOver1Year15Days = .established ↔
      (∃ m, f.possibleImprisonmentMonths = some m ∧ 12 < m) ∧
      ∃ endDay,
        exactPeriodEnd f.acceptanceDate (.days 15) f.startRule f.policy f.schedule = .determined endDay ∧
        f.acceptanceDate.valid = true ∧ f.conclusionDate.valid = true ∧ endDay.valid = true ∧
        f.acceptanceDate.toOrdinal ≤ f.conclusionDate.toOrdinal ∧
        f.conclusionDate.toOrdinal ≤ endDay.toOrdinal) ∧
    ((art225ExpeditedDeadlines.expected f).withinOver1Year15Days = .negated ↔
      (∃ m, f.possibleImprisonmentMonths = some m ∧ m ≤ 12) ∨
      ∃ endDay,
        exactPeriodEnd f.acceptanceDate (.days 15) f.startRule f.policy f.schedule = .determined endDay ∧
        f.acceptanceDate.valid = true ∧ f.conclusionDate.valid = true ∧ endDay.valid = true ∧
        f.acceptanceDate.toOrdinal ≤ f.conclusionDate.toOrdinal ∧
        endDay.toOrdinal < f.conclusionDate.toOrdinal) := by
  simp [art225ExpeditedDeadlines, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    strictlyOver_eq_established_iff, strictlyOver_eq_negated_iff,
    withinCalendarPeriod_eq_established_iff, withinCalendarPeriod_eq_negated_iff]

/-- 第226条明列的速裁程序强制转普通或简易程序的四项情形。 -/
@[legal_model, legal_non_action] inductive Art226ConversionTrigger where
  | noCrimeOrNoCriminalLiability
  | involuntaryPleaLeniency
  | deniesAccusedCriminalFacts
  | otherUnsuitableForExpedited
  deriving DecidableEq, Repr

/-- 第226条速裁程序转换触发情形清单。 -/
@[legal_model] def art226ConversionTriggers : LegalModel (List Art226ConversionTrigger) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 226, "1"⟩, "人民法院在审理过程中，发现有被告人的行为不构成犯罪或者不应当追究其刑事责任、被告人违背意愿认罪认罚、被告人否认指控的犯罪事实或者其他不宜适用速裁程序审理的情形的，应当按照本章第一节或者第三节的规定重新审理。"⟩
    "速裁审理中发现四项情形之一的，必须转为普通程序或简易程序重新审理。"
    "限速裁程序审理过程中。"
    [.noCrimeOrNoCriminalLiability, .involuntaryPleaLeniency,
     .deniesAccusedCriminalFacts, .otherUnsuitableForExpedited]

/-- 第226条四项转换情形词项映射。 -/
@[legal_model] def art226ConversionTriggerTerms :
    LegalModel.EnumerationMapping art226ConversionTriggers :=
  art226ConversionTriggers.mapAtoms [
    ("被告人的行为不构成犯罪或者不应当追究其刑事责任", .noCrimeOrNoCriminalLiability),
    ("被告人违背意愿认罪认罚", .involuntaryPleaLeniency),
    ("被告人否认指控的犯罪事实", .deniesAccusedCriminalFacts),
    ("其他不宜适用速裁程序审理的情形", .otherUnsuitableForExpedited)
  ]

/-- 第226条：速裁审理中出现四项情形之一应当转换重审。 -/
@[legal_model] def art226ExpeditedConversion :
    LegalModel (FactStatus → (Art226ConversionTrigger → FactStatus) → FactStatus) :=
  LegalModel.literal
    art226ConversionTriggers.reading.source
    "正在速裁审理且四项转换情形至少一项成立时，应当按普通程序或简易程序重新审理。"
    "全部四项情形否定时无需因本条转换。"
    (externalFacts := ["正在速裁程序审理、四项转换情形。"])
    (fun inExpedited triggerHolds =>
      inExpedited.and (anyStatus (art226ConversionTriggers.expected.map triggerHolds)))

/-- 第226条全称充要刻画。 -/
theorem art226_expedited_conversion_iff (e : FactStatus) (t : Art226ConversionTrigger → FactStatus) :
    (art226ExpeditedConversion.expected e t = .established ↔
      e = .established ∧
      (t .noCrimeOrNoCriminalLiability = .established ∨
       t .involuntaryPleaLeniency = .established ∨
       t .deniesAccusedCriminalFacts = .established ∨
       t .otherUnsuitableForExpedited = .established)) ∧
    (art226ExpeditedConversion.expected e t = .negated ↔
      e = .negated ∨
      (t .noCrimeOrNoCriminalLiability = .negated ∧
       t .involuntaryPleaLeniency = .negated ∧
       t .deniesAccusedCriminalFacts = .negated ∧
       t .otherUnsuitableForExpedited = .negated)) := by
  simp [art226ExpeditedConversion, art226ConversionTriggers, anyStatus,
    FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff]

end CnLaw.Semantics.Procedural.CriminalProcedurePart2.PrivateSummaryAndExpedited
