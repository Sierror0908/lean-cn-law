import CnLaw.Semantics.Procedural.CriminalProcedurePart2.Common

/-!
# 《中华人民共和国刑事诉讼法》缺席审判、违法所得没收、强制医疗与附则（第291–308条）

- 官方法源：《中华人民共和国刑事诉讼法》（2018年10月26日修正施行，`cn_09_001`）。
- 覆盖范围：第五编第三章缺席审判程序（第291–297条）、第四章违法所得没收程序（第298–301条）、
  第五章强制医疗程序（第302–307条）及附则（第308条），共 18 条。
- 建模要点：
  1. 第291–297条外逃缺席审判两类罪名通道（贪污贿赂 vs 最高检核准的严重危害国家安全/恐怖活动）、
     强制法律援助、辩护人经同意上诉、到案异议必重审、重病中止超精确六个月（`PeriodSpec.months 6`）及死亡无罪/再审缺席审判；
  2. 第298–301条通缉满精确一年（`PeriodSpec.years 1`）或死亡违法所得没收、精确六个月公告期
     （含起算日排除/包含双候选解释及分歧域定理）、被害人返还优先于没收、到案终止与错误赔偿；
  3. 第302–307条强制医疗实体四要件、法院专属决定权与公安临时保护性约束、强制法律帮助、精确一个月决定期（`PeriodSpec.months 1`）、
     定期评估解除及检察监督；
  4. 第308条军队保卫部门、中国海警局、监狱三类专门侦查管辖权及准用本法。
-/

namespace CnLaw.Semantics.Procedural.CriminalProcedurePart2.AbsentiaConfiscationAndMedical

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.TimePeriod CnLaw.LegalModel CnLaw.Interpretation
open CnLaw.Semantics.Procedural.CriminalProcedurePart2.Common

/-! ## 第291–297条：缺席审判程序 -/

/-- 第291条外逃缺席审判适用与开庭输入。 -/
@[legal_model] structure Art291AbsentiaScopeFacts where
  isGraftOrBribery : FactStatus
  isSevereNatSecOrTerrorism : FactStatus
  needsTimelyTrial : FactStatus
  sppApproved : FactStatus
  defendantAbroad : FactStatus
  transferredFactsClearEvidenceSufficientLiability : FactStatus
  indictmentHasClearAccusedFacts : FactStatus
  intermediateCourtCollegialPanel : FactStatus
  deriving DecidableEq, Repr

/-- 第291条三项输出：检察院可提起缺席公诉、法院应当决定开庭审判、管辖与中院合议庭合规。 -/
@[legal_auxiliary "第291条缺席审判准入三输出结构"]
structure Art291AbsentiaScopeOutcome where
  procuratorateMayIndictInAbsentia : FactStatus
  courtMustOpenAbsentiaTrial : FactStatus
  jurisdictionAndPanelCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第291条第1、2款：贪污贿赂或经最高检核准的严重危害国家安全/恐怖活动犯罪被告人在境外缺席公诉、开庭及中级人民法院合议庭管辖。 -/
@[legal_model] def art291AbsentiaScope :
    LegalModel (Art291AbsentiaScopeFacts → Art291AbsentiaScopeOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 291, "1"⟩, "对于贪污贿赂犯罪案件，以及需要及时进行审判，经最高人民检察院核准的严重危害国家安全犯罪、恐怖活动犯罪案件，犯罪嫌疑人、被告人在境外，监察机关、公安机关移送起诉，人民检察院认为犯罪事实已经查清，证据确实、充分，依法应当追究刑事责任的，可以向人民法院提起公诉。人民法院进行审查后，对于起诉书中有明确的指控犯罪事实，符合缺席审判程序适用条件的，应当决定开庭审判。"⟩
    "贪污贿赂案件不须最高检核准，严重危害国家安全或恐怖活动案件须同时满足需要及时审判与最高检核准；叠加被告人在境外与查清追责要件可提起缺席公诉；起诉书有明确指控事实且符合条件时中级法院合议庭应当开庭。"
    "严格区分两类罪名对最高检核准要件的不同要求。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 291, "2"⟩, "前款案件，由犯罪地、被告人离境前居住地或者最高人民法院指定的中级人民法院组成合议庭进行审理。"⟩ "第2款中院合议庭管辖。"])
    (externalFacts := ["贪污贿赂犯罪、严重危害国家安全或恐怖活动犯罪、需要及时审判、最高检核准、被告人在境外、移送且事实清楚证据确实充分应追责、起诉书明确指控事实、由法定中院组成合议庭。"])
    (fun f =>
      let crimeQual := f.isGraftOrBribery.or
        (f.isSevereNatSecOrTerrorism.and (f.needsTimelyTrial.and f.sppApproved))
      let indict := crimeQual.and (f.defendantAbroad.and f.transferredFactsClearEvidenceSufficientLiability)
      let openT := indict.and f.indictmentHasClearAccusedFacts
      ⟨indict, openT, openT.and f.intermediateCourtCollegialPanel⟩)

/-- 第291条全称充要刻画。 -/
theorem art291_absentia_scope_iff (f : Art291AbsentiaScopeFacts) :
    ((art291AbsentiaScope.expected f).procuratorateMayIndictInAbsentia = .established ↔
      (f.isGraftOrBribery = .established ∨
        (f.isSevereNatSecOrTerrorism = .established ∧ f.needsTimelyTrial = .established ∧
          f.sppApproved = .established)) ∧
      f.defendantAbroad = .established ∧
      f.transferredFactsClearEvidenceSufficientLiability = .established) ∧
    ((art291AbsentiaScope.expected f).procuratorateMayIndictInAbsentia = .negated ↔
      (f.isGraftOrBribery = .negated ∧
        (f.isSevereNatSecOrTerrorism = .negated ∨ f.needsTimelyTrial = .negated ∨
          f.sppApproved = .negated)) ∨
      f.defendantAbroad = .negated ∨
      f.transferredFactsClearEvidenceSufficientLiability = .negated) ∧
    ((art291AbsentiaScope.expected f).courtMustOpenAbsentiaTrial = .established ↔
      (f.isGraftOrBribery = .established ∨
        (f.isSevereNatSecOrTerrorism = .established ∧ f.needsTimelyTrial = .established ∧
          f.sppApproved = .established)) ∧
      f.defendantAbroad = .established ∧
      f.transferredFactsClearEvidenceSufficientLiability = .established ∧
      f.indictmentHasClearAccusedFacts = .established) ∧
    ((art291AbsentiaScope.expected f).courtMustOpenAbsentiaTrial = .negated ↔
      (f.isGraftOrBribery = .negated ∧
        (f.isSevereNatSecOrTerrorism = .negated ∨ f.needsTimelyTrial = .negated ∨
          f.sppApproved = .negated)) ∨
      f.defendantAbroad = .negated ∨
      f.transferredFactsClearEvidenceSufficientLiability = .negated ∨
      f.indictmentHasClearAccusedFacts = .negated) ∧
    ((art291AbsentiaScope.expected f).jurisdictionAndPanelCompliant = .established ↔
      (f.isGraftOrBribery = .established ∨
        (f.isSevereNatSecOrTerrorism = .established ∧ f.needsTimelyTrial = .established ∧
          f.sppApproved = .established)) ∧
      f.defendantAbroad = .established ∧
      f.transferredFactsClearEvidenceSufficientLiability = .established ∧
      f.indictmentHasClearAccusedFacts = .established ∧
      f.intermediateCourtCollegialPanel = .established) ∧
    ((art291AbsentiaScope.expected f).jurisdictionAndPanelCompliant = .negated ↔
      (f.isGraftOrBribery = .negated ∧
        (f.isSevereNatSecOrTerrorism = .negated ∨ f.needsTimelyTrial = .negated ∨
          f.sppApproved = .negated)) ∨
      f.defendantAbroad = .negated ∨
      f.transferredFactsClearEvidenceSufficientLiability = .negated ∨
      f.indictmentHasClearAccusedFacts = .negated ∨
      f.intermediateCourtCollegialPanel = .negated) := by
  simp [art291AbsentiaScope, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff, and_assoc, or_assoc]

/-- 第292条：依法送达传票和起诉书副本后被告人未按要求到案的，应当开庭审理、依法判决并处理违法所得及涉案财产。 -/
@[legal_model] def art292AbsentiaServiceAndTrial :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 292, "1"⟩, "人民法院应当通过有关国际条约规定的或者外交途径提出的司法协助方式，或者被告人所在地法律允许的其他方式，将传票和人民检察院的起诉书副本送达被告人。传票和起诉书副本送达后，被告人未按要求到案的，人民法院应当开庭审理，依法作出判决，并对违法所得及其他涉案财产作出处理。"⟩
    "传票与起诉书副本依法有效送达且被告人未按要求到案时，法院应当开庭缺席审理、判决并一并处理涉案财产。"
    "未完成有效送达前不得缺席开庭判决。"
    (externalFacts := ["传票和起诉书副本已通过条约/外交/所在地法允许方式送达、被告人未按要求到案。"])
    (fun lawfullyServed failedToAppear => lawfullyServed.and failedToAppear)

/-- 第292条全称充要刻画。 -/
theorem art292_absentia_service_iff (s f : FactStatus) :
    (art292AbsentiaServiceAndTrial.expected s f = .established ↔ s = .established ∧ f = .established) ∧
    (art292AbsentiaServiceAndTrial.expected s f = .negated ↔ s = .negated ∨ f = .negated) := by
  simp [art292AbsentiaServiceAndTrial, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第293条：缺席审判被告人及其近亲属未委托辩护人时，人民法院应当通知法律援助机构指派律师提供辩护。 -/
@[legal_model] def art293AbsentiaMandatoryLegalAid :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 293, "1"⟩, "人民法院缺席审判案件，被告人有权委托辩护人，被告人的近亲属可以代为委托辩护人。被告人及其近亲属没有委托辩护人的，人民法院应当通知法律援助机构指派律师为其提供辩护。"⟩
    "缺席审判案件被告人本人及近亲属均未委托辩护人时，法院负有通知法律援助机构指派律师辩护的强制义务。"
    "保障缺席被告人必有辩护人。"
    (externalFacts := ["属于缺席审判案件、被告人委托辩护人、近亲属代为委托辩护人。"])
    (fun isAbsentia defendantRetained relativeRetained =>
      isAbsentia.and (defendantRetained.not.and relativeRetained.not))

/-- 第293条全称充要刻画。 -/
theorem art293_absentia_legal_aid_iff (a d r : FactStatus) :
    (art293AbsentiaMandatoryLegalAid.expected a d r = .established ↔
      a = .established ∧ d = .negated ∧ r = .negated) ∧
    (art293AbsentiaMandatoryLegalAid.expected a d r = .negated ↔
      a = .negated ∨ d = .established ∨ r = .established) := by
  simp [art293AbsentiaMandatoryLegalAid, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-- 第294条缺席判决送达与上诉抗诉输入。 -/
@[legal_model] structure Art294AbsentiaAppealFacts where
  judgmentServedOnAllThree : FactStatus
  defendantOrRelativeDissatisfied : FactStatus
  defendantOrRelativeConsentedCounselAppeal : FactStatus
  procuratorateFindsError : FactStatus
  deriving DecidableEq, Repr

/-- 第294条四项输出：三方送达合规、被告人或近亲属独立上诉权、辩护人经同意上诉权、检察院确有错误应当抗诉。 -/
@[legal_auxiliary "第294条缺席判决上诉抗诉四输出结构"]
structure Art294AbsentiaAppealOutcome where
  serviceCompliant : FactStatus
  defendantOrRelativeMayAppeal : FactStatus
  defenseCounselMayAppeal : FactStatus
  procuratorateMustProtest : FactStatus
  deriving DecidableEq, Repr

/-- 第294条第1、2款：缺席判决送达被告人、近亲属、辩护人；被告人或近亲属可上诉，辩护人须经被告人或近亲属同意方可上诉；检察院认为确有错误应当抗诉。 -/
@[legal_model] def art294AbsentiaAppealAndProtest :
    LegalModel (Art294AbsentiaAppealFacts → Art294AbsentiaAppealOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 294, "1"⟩, "人民法院应当将判决书送达被告人及其近亲属、辩护人。被告人或者其近亲属不服判决的，有权向上一级人民法院上诉。辩护人经被告人或者其近亲属同意，可以提出上诉。"⟩
    "判决书须送达被告人、近亲属与辩护人三方；被告人或近亲属不服可独立上诉；辩护人上诉须以被告人或近亲属同意为前提；检察院认为判决确有错误负有向上一级法院抗诉义务。"
    "准确锁定近亲属独立上诉权与辩护人同意前置要件。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 294, "2"⟩, "人民检察院认为人民法院的判决确有错误的，应当向上一级人民法院提出抗诉。"⟩ "第2款检察院抗诉义务。"])
    (externalFacts := ["判决书已送达三方、被告人或近亲属不服、被告人或近亲属同意辩护人上诉、检察院认为判决确有错误。"])
    (fun f =>
      ⟨f.judgmentServedOnAllThree,
       f.defendantOrRelativeDissatisfied,
       f.defendantOrRelativeConsentedCounselAppeal,
       f.procuratorateFindsError⟩)

/-- 第294条全称充要刻画。 -/
theorem art294_absentia_appeal_iff (f : Art294AbsentiaAppealFacts) :
    ((art294AbsentiaAppealAndProtest.expected f).serviceCompliant = .established ↔
      f.judgmentServedOnAllThree = .established) ∧
    ((art294AbsentiaAppealAndProtest.expected f).serviceCompliant = .negated ↔
      f.judgmentServedOnAllThree = .negated) ∧
    ((art294AbsentiaAppealAndProtest.expected f).defendantOrRelativeMayAppeal = .established ↔
      f.defendantOrRelativeDissatisfied = .established) ∧
    ((art294AbsentiaAppealAndProtest.expected f).defendantOrRelativeMayAppeal = .negated ↔
      f.defendantOrRelativeDissatisfied = .negated) ∧
    ((art294AbsentiaAppealAndProtest.expected f).defenseCounselMayAppeal = .established ↔
      f.defendantOrRelativeConsentedCounselAppeal = .established) ∧
    ((art294AbsentiaAppealAndProtest.expected f).defenseCounselMayAppeal = .negated ↔
      f.defendantOrRelativeConsentedCounselAppeal = .negated) ∧
    ((art294AbsentiaAppealAndProtest.expected f).procuratorateMustProtest = .established ↔
      f.procuratorateFindsError = .established) ∧
    ((art294AbsentiaAppealAndProtest.expected f).procuratorateMustProtest = .negated ↔
      f.procuratorateFindsError = .negated) := by
  simp [art294AbsentiaAppealAndProtest]

/-- 第295条缺席被告人到案重审与财产错误赔偿输入。 -/
@[legal_model] structure Art295AbsentiaAppearanceFacts where
  appearedDuringTrial : FactStatus
  appearedAfterEffectiveDecision : FactStatus
  convictObjectedToDecision : FactStatus
  propertyDisposalErroneous : FactStatus
  deriving DecidableEq, Repr

/-- 第295条四项输出：审理中到案必须重新审理、生效后到案交付执行并告知异议权、罪犯提出异议必须重新审理、财产处理确有错误应当返还赔偿。 -/
@[legal_auxiliary "第295条到案重审与财产赔偿四输出结构"]
structure Art295AbsentiaAppearanceOutcome where
  mustRetryDuringTrial : FactStatus
  mustExecuteAndNotifyObjectionRight : FactStatus
  mustRetryUponObjection : FactStatus
  mustReturnAndCompensateProperty : FactStatus
  deriving DecidableEq, Repr

/-- 第295条第1–3款：审理中投案或被抓获重审；生效后到案交付执行并告知异议权，提异议即重审；财产处理确有错误返还赔偿。 -/
@[legal_model] def art295AbsentiaAppearanceAndRedress :
    LegalModel (Art295AbsentiaAppearanceFacts → Art295AbsentiaAppearanceOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 295, "1"⟩, "在审理过程中，被告人自动投案或者被抓获的，人民法院应当重新审理。"⟩
    "审理中投案或被抓获立即触发重新审理；生效后到案交付执行并告知异议权，罪犯提出异议无条件触发重新审理；生效裁判财产处理确有错误的须返还赔偿。"
    "准确区分审理中到案与判决生效后到案两条重审路径。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 295, "2"⟩, "罪犯在判决、裁定发生法律效力后到案的，人民法院应当将罪犯交付执行刑罚。交付执行刑，人民法院应当告知罪犯有权对判决、裁定提出异议。罪犯对判决、裁定提出异议的，人民法院应当重新审理。"⟩ "第2款生效后到案告知异议与重审。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 295, "3"⟩, "依照生效判决、裁定对罪犯的财产进行的处理确有错误的，应当予以返还、赔偿。"⟩ "第3款财产返还赔偿。"])
    (externalFacts := ["审理过程中自动投案或被抓获、裁判生效后到案、罪犯对生效裁判提出异议、财产处理确有错误。"])
    (fun f =>
      ⟨f.appearedDuringTrial,
       f.appearedAfterEffectiveDecision,
       f.appearedAfterEffectiveDecision.and f.convictObjectedToDecision,
       f.propertyDisposalErroneous⟩)

/-- 第295条全称充要刻画。 -/
theorem art295_absentia_appearance_iff (f : Art295AbsentiaAppearanceFacts) :
    ((art295AbsentiaAppearanceAndRedress.expected f).mustRetryDuringTrial = .established ↔
      f.appearedDuringTrial = .established) ∧
    ((art295AbsentiaAppearanceAndRedress.expected f).mustRetryDuringTrial = .negated ↔
      f.appearedDuringTrial = .negated) ∧
    ((art295AbsentiaAppearanceAndRedress.expected f).mustExecuteAndNotifyObjectionRight = .established ↔
      f.appearedAfterEffectiveDecision = .established) ∧
    ((art295AbsentiaAppearanceAndRedress.expected f).mustExecuteAndNotifyObjectionRight = .negated ↔
      f.appearedAfterEffectiveDecision = .negated) ∧
    ((art295AbsentiaAppearanceAndRedress.expected f).mustRetryUponObjection = .established ↔
      f.appearedAfterEffectiveDecision = .established ∧ f.convictObjectedToDecision = .established) ∧
    ((art295AbsentiaAppearanceAndRedress.expected f).mustRetryUponObjection = .negated ↔
      f.appearedAfterEffectiveDecision = .negated ∨ f.convictObjectedToDecision = .negated) ∧
    ((art295AbsentiaAppearanceAndRedress.expected f).mustReturnAndCompensateProperty = .established ↔
      f.propertyDisposalErroneous = .established) ∧
    ((art295AbsentiaAppearanceAndRedress.expected f).mustReturnAndCompensateProperty = .negated ↔
      f.propertyDisposalErroneous = .negated) := by
  simp [art295AbsentiaAppearanceAndRedress, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第296条重病中止审理超六个月缺席审理输入（复用 `TimePeriod` 精确 `PeriodSpec.months 6`）。 -/
@[legal_model] structure Art296SeriousIllnessAbsentiaFacts where
  suspendedDueToSeriousIllness : FactStatus
  suspensionStartDate : Ymd
  checkDate : Ymd
  stillUnableToAttend : FactStatus
  defendantAndRepOrRelativeAppliedOrConsented : FactStatus
  startRule : StartRule := .excludeStartDay
  policy : HolidayPolicy := .noRollover
  schedule : DaySchedule := calendarOnlySchedule

/-- 第296条：因严重疾病无法出庭中止审理超过精确六个月、仍无法出庭、被告人及其法定代理人/近亲属申请或同意恢复审理的，可以缺席审理判决。 -/
@[legal_model] def art296SeriousIllnessAbsentia :
    LegalModel (Art296SeriousIllnessAbsentiaFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 296, "1"⟩, "因被告人患有严重疾病无法出庭，中止审理超过六个月，被告人仍无法出庭，被告人及其法定代理人、近亲属申请或者同意恢复审理的，人民法院可以在被告人不出庭的情况下缺席审理，依法作出判决。"⟩
    "须同时满足因重病中止审理、中止严格超过精确公历六个月（`afterCalendarPeriod ... (.months 6)`）、仍无法出庭以及被告人方申请或同意恢复审理四要件，方可缺席审理判决。"
    "杜绝180日近似，严格使用精确公历六个月界限。"
    (externalFacts := ["因严重疾病无法出庭中止审理、中止起算日与核查日、仍无法出庭、被告人及其法定代理人近亲属申请或同意恢复审理。"])
    (fun f =>
      f.suspendedDueToSeriousIllness.and
        ((afterCalendarPeriod f.suspensionStartDate f.checkDate (.months 6) f.startRule f.policy f.schedule).and
          (f.stillUnableToAttend.and f.defendantAndRepOrRelativeAppliedOrConsented)))

/-- 第296条全称充要刻画。 -/
theorem art296_serious_illness_absentia_iff (f : Art296SeriousIllnessAbsentiaFacts) :
    (art296SeriousIllnessAbsentia.expected f = .established ↔
      f.suspendedDueToSeriousIllness = .established ∧
      (∃ endDay,
        exactPeriodEnd f.suspensionStartDate (.months 6) f.startRule f.policy f.schedule = .determined endDay ∧
        f.suspensionStartDate.valid = true ∧ f.checkDate.valid = true ∧ endDay.valid = true ∧
        f.suspensionStartDate.toOrdinal ≤ f.checkDate.toOrdinal ∧ endDay.toOrdinal < f.checkDate.toOrdinal) ∧
      f.stillUnableToAttend = .established ∧
      f.defendantAndRepOrRelativeAppliedOrConsented = .established) ∧
    (art296SeriousIllnessAbsentia.expected f = .negated ↔
      f.suspendedDueToSeriousIllness = .negated ∨
      (∃ endDay,
        exactPeriodEnd f.suspensionStartDate (.months 6) f.startRule f.policy f.schedule = .determined endDay ∧
        f.suspensionStartDate.valid = true ∧ f.checkDate.valid = true ∧ endDay.valid = true ∧
        f.suspensionStartDate.toOrdinal ≤ f.checkDate.toOrdinal ∧ f.checkDate.toOrdinal ≤ endDay.toOrdinal) ∨
      f.stillUnableToAttend = .negated ∨
      f.defendantAndRepOrRelativeAppliedOrConsented = .negated) := by
  simp [art296SeriousIllnessAbsentia, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    afterCalendarPeriod_eq_established_iff, afterCalendarPeriod_eq_negated_iff]

/-- 第297条被告人死亡案件终止审理、无罪缺席判决与再审缺席审理输入。 -/
@[legal_model] structure Art297DeceasedDefendantFacts where
  defendantDied : FactStatus
  evidenceProvesInnocence : FactStatus
  inTrialSupervisionRetrial : FactStatus
  deriving DecidableEq, Repr

/-- 第297条三项输出：应当裁定终止审理（无证明无罪证据）、有证据证明无罪经缺席审理确认无罪应当判决、审判监督再审被告人死亡可以缺席审理判决。 -/
@[legal_auxiliary "第297条被告人死亡处理三输出结构"]
structure Art297DeceasedDefendantOutcome where
  mustTerminateTrial : FactStatus
  mustAbsentiaAcquittalJudgment : FactStatus
  mayAbsentiaRetrialInSupervision : FactStatus
  deriving DecidableEq, Repr

/-- 第297条第1、2款：被告人死亡原则裁定终止审理，但有证据证明无罪应缺席审理确认无罪判决；审判监督再审被告人死亡可缺席审理判决。 -/
@[legal_model] def art297DeceasedDefendantAbsentia :
    LegalModel (Art297DeceasedDefendantFacts → Art297DeceasedDefendantOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 297, "1"⟩, "被告人死亡的，人民法院应当裁定终止审理，但有证据证明被告人无罪，人民法院经缺席审理确认无罪的，应当依法作出判决。"⟩
    "一般审理中被告人死亡且无证据证明无罪须裁定终止审理；有证据证明无罪的触发缺席审理确认无罪判决例外；审判监督程序再审被告人死亡的法院可以缺席审理依法判决。"
    "准确保留无罪证明例外与审监再审特例。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 297, "2"⟩, "人民法院按照审判监督程序重新审判的案件，被告人死亡的，人民法院可以缺席审理，依法作出判决。"⟩ "第2款审监再审被告人死亡缺席审理。"])
    (externalFacts := ["被告人死亡、有证据证明被告人无罪、处于审判监督程序重新审判。"])
    (fun f =>
      ⟨f.defendantDied.and f.evidenceProvesInnocence.not,
       f.defendantDied.and f.evidenceProvesInnocence,
       f.defendantDied.and f.inTrialSupervisionRetrial⟩)

/-- 第297条全称充要刻画。 -/
theorem art297_deceased_defendant_iff (f : Art297DeceasedDefendantFacts) :
    ((art297DeceasedDefendantAbsentia.expected f).mustTerminateTrial = .established ↔
      f.defendantDied = .established ∧ f.evidenceProvesInnocence = .negated) ∧
    ((art297DeceasedDefendantAbsentia.expected f).mustTerminateTrial = .negated ↔
      f.defendantDied = .negated ∨ f.evidenceProvesInnocence = .established) ∧
    ((art297DeceasedDefendantAbsentia.expected f).mustAbsentiaAcquittalJudgment = .established ↔
      f.defendantDied = .established ∧ f.evidenceProvesInnocence = .established) ∧
    ((art297DeceasedDefendantAbsentia.expected f).mustAbsentiaAcquittalJudgment = .negated ↔
      f.defendantDied = .negated ∨ f.evidenceProvesInnocence = .negated) ∧
    ((art297DeceasedDefendantAbsentia.expected f).mayAbsentiaRetrialInSupervision = .established ↔
      f.defendantDied = .established ∧ f.inTrialSupervisionRetrial = .established) ∧
    ((art297DeceasedDefendantAbsentia.expected f).mayAbsentiaRetrialInSupervision = .negated ↔
      f.defendantDied = .negated ∨ f.inTrialSupervisionRetrial = .negated) := by
  simp [art297DeceasedDefendantAbsentia, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-! ## 第298–301条：违法所得没收程序 -/

/-- 第298条违法所得没收申请输入（通缉一年后不能到案采用精确 `PeriodSpec.years 1`）。 -/
@[legal_model] structure Art298ConfiscationApplicationFacts where
  isMajorCrime : FactStatus
  absconded : FactStatus
  wantedStartDate : Ymd
  applicationDate : Ymd
  stillNotAppeared : FactStatus
  suspectOrDefendantDied : FactStatus
  shouldConfiscateUnderCriminalLaw : FactStatus
  applicationHasRequiredMaterials : FactStatus
  startRule : StartRule := .excludeStartDay
  policy : HolidayPolicy := .noRollover
  schedule : DaySchedule := calendarOnlySchedule

/-- 第298条双输出：实体启动条件成立（逃匿通缉满一年不到案或死亡）、符合形式材料要件可提出没收违法所得申请。 -/
@[legal_auxiliary "第298条违法所得没收申请双输出结构"]
structure Art298ConfiscationApplicationOutcome where
  substantiveTriggerMet : FactStatus
  validConfiscationApplication : FactStatus
  deriving DecidableEq, Repr

/-- 第298条第1–4款：贪污贿赂、恐怖活动等重大犯罪逃匿通缉精确一年后不到案或死亡，依刑法应追缴违法所得及其他涉案财产的，检察院可提没收申请（含材料列明与必要时查封扣押冻结）。 -/
@[legal_model] def art298ConfiscationApplication :
    LegalModel (Art298ConfiscationApplicationFacts → Art298ConfiscationApplicationOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 298, "1"⟩, "对于贪污贿赂犯罪、恐怖活动犯罪等重大犯罪案件，犯罪嫌疑人、被告人逃匿，在通缉一年后不能到案，或者犯罪嫌疑人、被告人死亡，依照刑法规定应当追缴其违法所得及其他涉案财产的，人民检察院可以向人民法院提出没收违法所得的申请。"⟩
    "重大犯罪案件满足（逃匿且通缉严格超过精确公历一年后仍不能到案，或嫌疑人被告人死亡）且依刑法应当追缴违法所得及其他涉案财产时，检察院可附具法定证据材料与财产清单向法院提出没收申请。"
    "通缉一年严格复用 `PeriodSpec.years 1`，杜绝365日近似。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 298, "2"⟩, "公安机关认为有前款规定情形的，应当写出没收违法所得意见书，移送人民检察院。"⟩ "第2款公安移送意见书。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 298, "3"⟩, "没收违法所得的申请应当提供与犯罪事实、违法所得相关的证据材料，并列明财产的种类、数量、所在地及查封、扣押、冻结的情况。"⟩ "第3款申请材料清单。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 298, "4"⟩, "人民法院在必要的时候，可以查封、扣押、冻结申请没收的财产。"⟩ "第4款法院财产保全。"])
    (externalFacts := ["重大犯罪案件、逃匿、通缉起算日与申请日、仍不到案、嫌疑人被告人死亡、依刑法应追缴违法所得及其他涉案财产、附具法定证据材料与财产清单。"])
    (fun f =>
      let fugitive1y := f.absconded.and
        ((afterCalendarPeriod f.wantedStartDate f.applicationDate (.years 1) f.startRule f.policy f.schedule).and
          f.stillNotAppeared)
      let trig := f.isMajorCrime.and ((fugitive1y.or f.suspectOrDefendantDied).and f.shouldConfiscateUnderCriminalLaw)
      ⟨trig, trig.and f.applicationHasRequiredMaterials⟩)

/-- 第298条全称充要刻画。 -/
theorem art298_confiscation_application_iff (f : Art298ConfiscationApplicationFacts) :
    ((art298ConfiscationApplication.expected f).substantiveTriggerMet = .established ↔
      f.isMajorCrime = .established ∧
      ((f.absconded = .established ∧
        (∃ endDay,
          exactPeriodEnd f.wantedStartDate (.years 1) f.startRule f.policy f.schedule = .determined endDay ∧
          f.wantedStartDate.valid = true ∧ f.applicationDate.valid = true ∧ endDay.valid = true ∧
          f.wantedStartDate.toOrdinal ≤ f.applicationDate.toOrdinal ∧ endDay.toOrdinal < f.applicationDate.toOrdinal) ∧
        f.stillNotAppeared = .established) ∨
        f.suspectOrDefendantDied = .established) ∧
      f.shouldConfiscateUnderCriminalLaw = .established) ∧
    ((art298ConfiscationApplication.expected f).substantiveTriggerMet = .negated ↔
      f.isMajorCrime = .negated ∨
      ((f.absconded = .negated ∨
        (∃ endDay,
          exactPeriodEnd f.wantedStartDate (.years 1) f.startRule f.policy f.schedule = .determined endDay ∧
          f.wantedStartDate.valid = true ∧ f.applicationDate.valid = true ∧ endDay.valid = true ∧
          f.wantedStartDate.toOrdinal ≤ f.applicationDate.toOrdinal ∧ f.applicationDate.toOrdinal ≤ endDay.toOrdinal) ∨
        f.stillNotAppeared = .negated) ∧
        f.suspectOrDefendantDied = .negated) ∨
      f.shouldConfiscateUnderCriminalLaw = .negated) ∧
    ((art298ConfiscationApplication.expected f).validConfiscationApplication = .established ↔
      f.isMajorCrime = .established ∧
      ((f.absconded = .established ∧
        (∃ endDay,
          exactPeriodEnd f.wantedStartDate (.years 1) f.startRule f.policy f.schedule = .determined endDay ∧
          f.wantedStartDate.valid = true ∧ f.applicationDate.valid = true ∧ endDay.valid = true ∧
          f.wantedStartDate.toOrdinal ≤ f.applicationDate.toOrdinal ∧ endDay.toOrdinal < f.applicationDate.toOrdinal) ∧
        f.stillNotAppeared = .established) ∨
        f.suspectOrDefendantDied = .established) ∧
      f.shouldConfiscateUnderCriminalLaw = .established ∧
      f.applicationHasRequiredMaterials = .established) ∧
    ((art298ConfiscationApplication.expected f).validConfiscationApplication = .negated ↔
      f.isMajorCrime = .negated ∨
      ((f.absconded = .negated ∨
        (∃ endDay,
          exactPeriodEnd f.wantedStartDate (.years 1) f.startRule f.policy f.schedule = .determined endDay ∧
          f.wantedStartDate.valid = true ∧ f.applicationDate.valid = true ∧ endDay.valid = true ∧
          f.wantedStartDate.toOrdinal ≤ f.applicationDate.toOrdinal ∧ f.applicationDate.toOrdinal ≤ endDay.toOrdinal) ∨
        f.stillNotAppeared = .negated) ∧
        f.suspectOrDefendantDied = .negated) ∨
      f.shouldConfiscateUnderCriminalLaw = .negated ∨
      f.applicationHasRequiredMaterials = .negated) := by
  simp [art298ConfiscationApplication, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff,
    afterCalendarPeriod_eq_established_iff, afterCalendarPeriod_eq_negated_iff, and_assoc, or_assoc]

/-- 第299条没收违法所得中院合议庭、六个月公告期满开庭输入。 -/
@[legal_model] structure Art299ConfiscationNoticeFacts where
  intermediateCourtCollegialPanel : FactStatus
  noticeDate : Ymd
  trialDate : Ymd
  interestedPartyParticipated : FactStatus
  startRule : StartRule := .excludeStartDay
  policy : HolidayPolicy := .noRollover
  schedule : DaySchedule := calendarOnlySchedule

/-- 第299条双输出：六个月公告期满且由中院合议庭审理合限、利害关系人参加诉讼应当开庭审理。 -/
@[legal_auxiliary "第299条六个月公告期与开庭双输出结构"]
structure Art299ConfiscationNoticeOutcome where
  readyForTrialAfterSixMonthNotice : FactStatus
  mustHoldOpenHearingForInterestedParty : FactStatus
  deriving DecidableEq, Repr

/-- 第299条第1–3款：中院合议庭审理、发出六个月公告（`PeriodSpec.months 6`）、期满后审理及利害关系人参加诉讼应当开庭审理。 -/
@[legal_model] def art299ConfiscationNoticeAndHearing :
    LegalModel (Art299ConfiscationNoticeFacts → Art299ConfiscationNoticeOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 299, "2"⟩, "人民法院受理没收违法所得的申请后，应当发出公告。公告期间为六个月。犯罪嫌疑人、被告人的近亲属和其他利害关系人有权申请参加诉讼，也可以委托诉讼代理人参加诉讼。"⟩
    "受理没收申请由犯罪地或居住地中级法院组成合议庭审理，发出精确公历六个月公告；须在公告期满后方可审理，利害关系人参加诉讼的必须开庭审理。"
    "对六个月公告起算日排除与包含口径另设双候选解释对比。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 299, "1"⟩, "没收违法所得的申请，由犯罪地或者犯罪嫌疑人、被告人居住地的中级人民法院组成合议庭进行审理。"⟩ "第1款中院合议庭管辖。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 299, "3"⟩, "人民法院在公告期满后对没收违法所得的申请进行审理。利害关系人参加诉讼的，人民法院应当开庭审理。"⟩ "第3款期满审理与利害关系人开庭。"])
    (externalFacts := ["中级法院组成合议庭、公告发布日、审理日、利害关系人参加诉讼。"])
    (fun f =>
      let ready := f.intermediateCourtCollegialPanel.and
        (afterCalendarPeriod f.noticeDate f.trialDate (.months 6) f.startRule f.policy f.schedule)
      ⟨ready, ready.and f.interestedPartyParticipated⟩)

/-- 第299条全称充要刻画。 -/
theorem art299_confiscation_notice_iff (f : Art299ConfiscationNoticeFacts) :
    ((art299ConfiscationNoticeAndHearing.expected f).readyForTrialAfterSixMonthNotice = .established ↔
      f.intermediateCourtCollegialPanel = .established ∧
      ∃ endDay,
        exactPeriodEnd f.noticeDate (.months 6) f.startRule f.policy f.schedule = .determined endDay ∧
        f.noticeDate.valid = true ∧ f.trialDate.valid = true ∧ endDay.valid = true ∧
        f.noticeDate.toOrdinal ≤ f.trialDate.toOrdinal ∧ endDay.toOrdinal < f.trialDate.toOrdinal) ∧
    ((art299ConfiscationNoticeAndHearing.expected f).readyForTrialAfterSixMonthNotice = .negated ↔
      f.intermediateCourtCollegialPanel = .negated ∨
      ∃ endDay,
        exactPeriodEnd f.noticeDate (.months 6) f.startRule f.policy f.schedule = .determined endDay ∧
        f.noticeDate.valid = true ∧ f.trialDate.valid = true ∧ endDay.valid = true ∧
        f.noticeDate.toOrdinal ≤ f.trialDate.toOrdinal ∧ f.trialDate.toOrdinal ≤ endDay.toOrdinal) ∧
    ((art299ConfiscationNoticeAndHearing.expected f).mustHoldOpenHearingForInterestedParty = .established ↔
      f.intermediateCourtCollegialPanel = .established ∧
      (∃ endDay,
        exactPeriodEnd f.noticeDate (.months 6) f.startRule f.policy f.schedule = .determined endDay ∧
        f.noticeDate.valid = true ∧ f.trialDate.valid = true ∧ endDay.valid = true ∧
        f.noticeDate.toOrdinal ≤ f.trialDate.toOrdinal ∧ endDay.toOrdinal < f.trialDate.toOrdinal) ∧
      f.interestedPartyParticipated = .established) ∧
    ((art299ConfiscationNoticeAndHearing.expected f).mustHoldOpenHearingForInterestedParty = .negated ↔
      f.intermediateCourtCollegialPanel = .negated ∨
      (∃ endDay,
        exactPeriodEnd f.noticeDate (.months 6) f.startRule f.policy f.schedule = .determined endDay ∧
        f.noticeDate.valid = true ∧ f.trialDate.valid = true ∧ endDay.valid = true ∧
        f.noticeDate.toOrdinal ≤ f.trialDate.toOrdinal ∧ f.trialDate.toOrdinal ≤ endDay.toOrdinal) ∨
      f.interestedPartyParticipated = .negated) := by
  simp [art299ConfiscationNoticeAndHearing, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    afterCalendarPeriod_eq_established_iff, afterCalendarPeriod_eq_negated_iff, and_assoc, or_assoc]

/-- 第299条六个月公告期满日起算日双读法对照输入与并行结果。 -/
@[legal_model] structure Art299NoticeExpiryCase where
  noticeDate : Ymd
  trialDate : Ymd
  deriving DecidableEq, Repr

@[legal_auxiliary "第299条六个月公告期起算日双读法输出结构"]
structure Art299NoticeExpiryDualResult where
  expiredIfExcludeNoticeDay : Option Bool
  expiredIfIncludeNoticeDay : Option Bool
  deriving DecidableEq, Repr

@[legal_model] def art299NoticeExpiryDualEval :
    LegalModel (Art299NoticeExpiryCase → Art299NoticeExpiryDualResult) :=
  LegalModel.literal
    art299ConfiscationNoticeAndHearing.reading.source
    "第299条第2款仅规定“公告期间为六个月”，未明示公告当日是否计入；并行计算排除公告日（体系适用第105条）与包含公告日两项 `.unverified` 候选读法。"
    "两项候选均标为 `.unverified`，交由法学复核者核验。"
    (methods := [.literal, .systematic])
    (fun c =>
      let evalRule (r : StartRule) : Option Bool :=
        match exactPeriodEnd c.noticeDate (.months 6) r .noRollover calendarOnlySchedule with
        | .determined endDay =>
          match ymdLe? c.noticeDate c.trialDate, ymdLt? endDay c.trialDate with
          | some true, some ok => some ok
          | _, _ => none
        | .unknown _ => none
      ⟨evalRule .excludeStartDay, evalRule .includeStartDay⟩)

@[legal_model] def art299ExcludeNoticeDayCandidate :
    Interpretation.Candidate Art299NoticeExpiryCase where
  id := "cn_09_001-art299-exclude-notice-day"
  provisionId := "cn_09_001:2018-10-26:299.2"
  methods := [.systematic]
  basis := { kind := .statutoryText
             sourceTitle := "《刑事诉讼法》第299条第2款与第105条第2款（排除公告当日口径）"
             scopeNote := "待法学复核，不自动选边。" }
  status := .unverified
  applies := fun c => c.noticeDate.valid = true ∧ c.trialDate.valid = true
  holds := fun c => (art299NoticeExpiryDualEval.expected c).expiredIfExcludeNoticeDay = some true

@[legal_model] def art299IncludeNoticeDayCandidate :
    Interpretation.Candidate Art299NoticeExpiryCase where
  id := "cn_09_001-art299-include-notice-day"
  provisionId := "cn_09_001:2018-10-26:299.2"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "《刑事诉讼法》第299条第2款（包含公告当日口径）"
             scopeNote := "待法学复核，不自动选边。" }
  status := .unverified
  applies := fun c => c.noticeDate.valid = true ∧ c.trialDate.valid = true
  holds := fun c => (art299NoticeExpiryDualEval.expected c).expiredIfIncludeNoticeDay = some true

@[legal_model] structure Art299NoticeCandidatePair where
  excludeNoticeDay : Interpretation.Candidate Art299NoticeExpiryCase
  includeNoticeDay : Interpretation.Candidate Art299NoticeExpiryCase

@[legal_model] def art299NoticeCandidates : LegalModel Art299NoticeCandidatePair :=
  LegalModel.literal
    art299ConfiscationNoticeAndHearing.reading.source
    "并列绑定第299条六个月公告期排除与包含公告当日两项未核验候选读法。"
    "均保持 `.unverified` 状态。"
    (methods := [.literal, .systematic])
    ⟨art299ExcludeNoticeDayCandidate, art299IncludeNoticeDayCandidate⟩

/-- 第299条六个月公告期满全称分歧域定理与三态见证。 -/
theorem art299_notice_expiry_disagreement_iff (c : Art299NoticeExpiryCase) (eEx eIn : Ymd)
    (hEx : exactPeriodEnd c.noticeDate (.months 6) .excludeStartDay .noRollover calendarOnlySchedule = .determined eEx)
    (hIn : exactPeriodEnd c.noticeDate (.months 6) .includeStartDay .noRollover calendarOnlySchedule = .determined eIn)
    (hvn : c.noticeDate.valid = true) (hvt : c.trialDate.valid = true)
    (hvEx : eEx.valid = true) (hvIn : eIn.valid = true)
    (hord : c.noticeDate.toOrdinal ≤ c.trialDate.toOrdinal) :
    (art299IncludeNoticeDayCandidate.holds c ∧ ¬ art299ExcludeNoticeDayCandidate.holds c) ↔
      (eIn.toOrdinal < c.trialDate.toOrdinal ∧ c.trialDate.toOrdinal ≤ eEx.toOrdinal) := by
  unfold art299IncludeNoticeDayCandidate art299ExcludeNoticeDayCandidate art299NoticeExpiryDualEval
  simp only [literal_expected, hEx, hIn, ymdLe?, ymdLt?, hvn, hvt, hvEx, hvIn, Bool.and_self, ↓reduceIte,
    hord, decide_true, Option.some.injEq, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, hn2⟩
    exact ⟨h1, Nat.le_of_not_lt hn2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, Nat.not_lt.mpr h2⟩

theorem art299_notice_expiry_witness :
    DisagreeOn
      (fun c => c.noticeDate.valid = true ∧ c.trialDate.valid = true)
      art299ExcludeNoticeDayCandidate.holds
      art299IncludeNoticeDayCandidate.holds ∧
    (art299NoticeExpiryDualEval.expected ⟨⟨2024, 3, 1⟩, ⟨2024, 8, 31⟩⟩ = ⟨some false, some false⟩) ∧
    (art299NoticeExpiryDualEval.expected ⟨⟨2024, 3, 1⟩, ⟨2024, 9, 1⟩⟩ = ⟨some false, some true⟩) ∧
    (art299NoticeExpiryDualEval.expected ⟨⟨2024, 3, 1⟩, ⟨2024, 9, 2⟩⟩ = ⟨some true, some true⟩) := by
  refine ⟨⟨⟨⟨2024, 3, 1⟩, ⟨2024, 9, 1⟩⟩, by decide,
    Or.inr ⟨by simp [art299IncludeNoticeDayCandidate]; decide,
            by simp [art299ExcludeNoticeDayCandidate]; decide⟩⟩,
    by decide, by decide, by decide⟩

/-- 第300条没收裁定、被害人返还优先、驳回解封及上诉抗诉输入。 -/
@[legal_model] structure Art300ConfiscationRulingFacts where
  verifiedIllegalGainsOrInvolved : FactStatus
  shouldReturnToVictim : FactStatus
  rulingIssued : FactStatus
  deriving DecidableEq, Repr

/-- 第300条三项输出：应当裁定没收（排除返还被害人）、不属于应追缴财产应当裁定驳回并解除查封扣押冻结、近亲属利害关系人或检察院可上诉抗诉。 -/
@[legal_auxiliary "第300条没收裁定三输出结构"]
structure Art300ConfiscationRulingOutcome where
  mustRuleConfiscate : FactStatus
  mustDismissAndLiftMeasures : FactStatus
  appealOrProtestAvailable : FactStatus
  deriving DecidableEq, Repr

/-- 第300条第1、2款：经查证属违法所得及其他涉案财产除依法返还被害人外裁定没收；不属于的裁定驳回并解除查封扣押冻结；近亲属、利害关系人或检察院可上诉、抗诉。 -/
@[legal_model] def art300ConfiscationRuling :
    LegalModel (Art300ConfiscationRulingFacts → Art300ConfiscationRulingOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 300, "1"⟩, "人民法院经审理，对经查证属于违法所得及其他涉案财产，除依法返还被害人的以外，应当裁定予以没收；对不属于应当追缴的财产的，应当裁定驳回申请，解除查封、扣押、冻结措施。"⟩
    "经查证属违法所得及其他涉案财产且非依法返还被害人的应当裁定没收；不属于应追缴财产的应当裁定驳回并解除保全措施；相关主体及检察院对裁定可提起上诉或抗诉。"
    "准确锁定被害人返还优先于没收。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 300, "2"⟩, "对于人民法院依照前款规定作出的裁定，犯罪嫌疑人、被告人的近亲属和其他利害关系人或者人民检察院可以提出上诉、抗诉。"⟩ "第2款上诉抗诉权。"])
    (externalFacts := ["经查证属违法所得及其他涉案财产、应依法返还被害人、法院已作出裁定。"])
    (fun f =>
      ⟨f.verifiedIllegalGainsOrInvolved.and f.shouldReturnToVictim.not,
       f.verifiedIllegalGainsOrInvolved.not,
       f.rulingIssued⟩)

/-- 第300条全称充要刻画。 -/
theorem art300_confiscation_ruling_iff (f : Art300ConfiscationRulingFacts) :
    ((art300ConfiscationRuling.expected f).mustRuleConfiscate = .established ↔
      f.verifiedIllegalGainsOrInvolved = .established ∧ f.shouldReturnToVictim = .negated) ∧
    ((art300ConfiscationRuling.expected f).mustRuleConfiscate = .negated ↔
      f.verifiedIllegalGainsOrInvolved = .negated ∨ f.shouldReturnToVictim = .established) ∧
    ((art300ConfiscationRuling.expected f).mustDismissAndLiftMeasures = .established ↔
      f.verifiedIllegalGainsOrInvolved = .negated) ∧
    ((art300ConfiscationRuling.expected f).mustDismissAndLiftMeasures = .negated ↔
      f.verifiedIllegalGainsOrInvolved = .established) ∧
    ((art300ConfiscationRuling.expected f).appealOrProtestAvailable = .established ↔
      f.rulingIssued = .established) ∧
    ((art300ConfiscationRuling.expected f).appealOrProtestAvailable = .negated ↔
      f.rulingIssued = .negated) := by
  simp [art300ConfiscationRuling, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-- 第301条：审理中在逃嫌疑人被告人投案或被抓获的应当终止审理；没收财产确有错误的应当返还赔偿。 -/
@[legal_model] def art301ConfiscationTerminationAndRedress :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 301, "1"⟩, "在审理过程中，在逃的犯罪嫌疑人、被告人自动投案或者被抓获的，人民法院应当终止审理。"⟩
    "没收审理中在逃人员自动投案或被抓获即触发终止没收审理义务（转普通刑事程序）；没收财产确有错误的触发返还与国家赔偿义务。"
    "两款义务独立输出。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 301, "2"⟩, "没收犯罪嫌疑人、被告人财产确有错误的，应当予以返还、赔偿。"⟩ "第2款错误没收返还赔偿。"])
    (externalFacts := ["审理中在逃人员自动投案或被抓获、没收财产确有错误。"])
    (fun fugitiveAppearedDuringTrial confiscationErroneous =>
      (fugitiveAppearedDuringTrial, confiscationErroneous))

/-- 第301条全称充要刻画。 -/
theorem art301_confiscation_termination_iff (a e : FactStatus) :
    ((art301ConfiscationTerminationAndRedress.expected a e).1 = .established ↔ a = .established) ∧
    ((art301ConfiscationTerminationAndRedress.expected a e).1 = .negated ↔ a = .negated) ∧
    ((art301ConfiscationTerminationAndRedress.expected a e).2 = .established ↔ e = .established) ∧
    ((art301ConfiscationTerminationAndRedress.expected a e).2 = .negated ↔ e = .negated) := by
  simp [art301ConfiscationTerminationAndRedress]

/-! ## 第302–307条：依法不负刑事责任的精神病人强制医疗程序 -/

/-- 第302条强制医疗实体要件输入。 -/
@[legal_model] structure Art302CompulsoryMedicalFacts where
  committedViolentAct : FactStatus
  endangeredPublicSecurity : FactStatus
  seriouslyEndangeredPersonalSafety : FactStatus
  appraisedNotCriminallyLiableMentalPatient : FactStatus
  continuingDangerToSociety : FactStatus
  deriving DecidableEq, Repr

/-- 第302条：实施暴力行为、危害公共安全或严重危害公民人身安全、经法定程序鉴定依法不负刑事责任的精神病人且有继续危害社会可能的，可以予以强制医疗。 -/
@[legal_model] def art302CompulsoryMedicalEligible :
    LegalModel (Art302CompulsoryMedicalFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 302, "1"⟩, "实施暴力行为，危害公共安全或者严重危害公民人身安全，经法定程序鉴定依法不负刑事责任的精神病人，有继续危害社会可能的，可以予以强制医疗。"⟩
    "须同时具备实施暴力行为、危害公共安全或严重危害公民人身安全、法定程序鉴定依法不负刑责的精神病人及有继续危害社会可能四项核心要件。"
    "限法典正文要件；配套司法解释关于社会危害性达到犯罪程度的要求另见 `CnLaw.Semantics.CompulsoryMedical`。"
    (externalFacts := ["实施暴力行为、危害公共安全、严重危害公民人身安全、经法定程序鉴定依法不负刑事责任精神病人、有继续危害社会可能。"])
    (fun f =>
      f.committedViolentAct.and
        ((f.endangeredPublicSecurity.or f.seriouslyEndangeredPersonalSafety).and
          (f.appraisedNotCriminallyLiableMentalPatient.and f.continuingDangerToSociety)))

/-- 第302条全称充要刻画。 -/
theorem art302_compulsory_medical_iff (f : Art302CompulsoryMedicalFacts) :
    (art302CompulsoryMedicalEligible.expected f = .established ↔
      f.committedViolentAct = .established ∧
      (f.endangeredPublicSecurity = .established ∨ f.seriouslyEndangeredPersonalSafety = .established) ∧
      f.appraisedNotCriminallyLiableMentalPatient = .established ∧
      f.continuingDangerToSociety = .established) ∧
    (art302CompulsoryMedicalEligible.expected f = .negated ↔
      f.committedViolentAct = .negated ∨
      (f.endangeredPublicSecurity = .negated ∧ f.seriouslyEndangeredPersonalSafety = .negated) ∨
      f.appraisedNotCriminallyLiableMentalPatient = .negated ∨
      f.continuingDangerToSociety = .negated) := by
  simp [art302CompulsoryMedicalEligible, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 第303条强制医疗法院专属决定权、公检启动衔接与公安临时保护性约束输入。 -/
@[legal_model] structure Art303MedicalAuthorityFacts where
  meetsMedicalConditions : FactStatus
  decidedByCourt : FactStatus
  violentMentalPatientBeforeCourtDecision : FactStatus
  deriving DecidableEq, Repr

/-- 第303条三项输出：强制医疗决定主体合法（法院专属）、检察院应向法院提申请、法院决定前公安可采取临时保护性约束措施。 -/
@[legal_auxiliary "第303条强制医疗决定权与临时约束三输出结构"]
structure Art303MedicalAuthorityOutcome where
  courtExclusiveDecisionValid : FactStatus
  procuratorateMustApplyToCourt : FactStatus
  policeMayTakeProvisionalRestraint : FactStatus
  deriving DecidableEq, Repr

/-- 第303条第1–3款：强制医疗由法院专属决定，公安移送意见书、检察院申请（或法院审理中直接决定），法院决定前公安对实施暴力行为精神病人可采取临时保护性约束。 -/
@[legal_model] def art303MedicalAuthorityAndRestraint :
    LegalModel (Art303MedicalAuthorityFacts → Art303MedicalAuthorityOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 303, "1"⟩, "根据本章规定对精神病人强制医疗的，由人民法院决定。"⟩
    "强制医疗决定权专属于人民法院，公安或检察机关不得自行决定强制医疗；法院决定前公安对实施暴力行为的精神病人可采取临时保护性约束措施。"
    "清晰区分临时保护性约束权（公安）与正式强制医疗决定权（法院）。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 303, "2"⟩, "公安机关发现精神病人符合强制医疗条件的，应当写出强制医疗意见书，移送人民检察院。对于公安机关移送的或者在审查起诉过程中发现的精神病人符合强制医疗条件的，人民检察院应当向人民法院提出强制医疗的申请。人民法院在审理案件过程中发现被告人符合强制医疗条件的，可以作出强制医疗的决定。"⟩ "第2款移送申请与审理中直接决定。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 303, "3"⟩, "对实施暴力行为的精神病人，在人民法院决定强制医疗前，公安机关可以采取临时的保护性约束措施。"⟩ "第3款公安临时保护性约束。"])
    (externalFacts := ["符合强制医疗条件、由人民法院作出决定、法院决定前实施暴力行为的精神病人。"])
    (fun f =>
      ⟨f.meetsMedicalConditions.and f.decidedByCourt,
       f.meetsMedicalConditions,
       f.violentMentalPatientBeforeCourtDecision⟩)

/-- 第303条全称充要刻画。 -/
theorem art303_medical_authority_iff (f : Art303MedicalAuthorityFacts) :
    ((art303MedicalAuthorityAndRestraint.expected f).courtExclusiveDecisionValid = .established ↔
      f.meetsMedicalConditions = .established ∧ f.decidedByCourt = .established) ∧
    ((art303MedicalAuthorityAndRestraint.expected f).courtExclusiveDecisionValid = .negated ↔
      f.meetsMedicalConditions = .negated ∨ f.decidedByCourt = .negated) ∧
    ((art303MedicalAuthorityAndRestraint.expected f).procuratorateMustApplyToCourt = .established ↔
      f.meetsMedicalConditions = .established) ∧
    ((art303MedicalAuthorityAndRestraint.expected f).procuratorateMustApplyToCourt = .negated ↔
      f.meetsMedicalConditions = .negated) ∧
    ((art303MedicalAuthorityAndRestraint.expected f).policeMayTakeProvisionalRestraint = .established ↔
      f.violentMentalPatientBeforeCourtDecision = .established) ∧
    ((art303MedicalAuthorityAndRestraint.expected f).policeMayTakeProvisionalRestraint = .negated ↔
      f.violentMentalPatientBeforeCourtDecision = .negated) := by
  simp [art303MedicalAuthorityAndRestraint, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第304条强制医疗合议庭审理、法定代理人通知与强制法律帮助输入。 -/
@[legal_model] structure Art304MedicalTrialFacts where
  collegialPanelFormed : FactStatus
  legalRepNotifiedToAttend : FactStatus
  hasRetainedLitigationAgent : FactStatus
  deriving DecidableEq, Repr

/-- 第304条双输出：合议庭与通知法定代理人程序合规、未委托诉讼代理人时法院应当通知法律援助机构指派律师提供法律帮助。 -/
@[legal_auxiliary "第304条强制医疗审理与法援双输出结构"]
structure Art304MedicalTrialOutcome where
  panelAndGuardianNoticeCompliant : FactStatus
  mustAppointLegalAidLawyer : FactStatus
  deriving DecidableEq, Repr

/-- 第304条第1、2款：受理强制医疗申请须组成合议庭，通知法定代理人到场，未委托诉讼代理人的须通知法律援助机构指派律师提供法律帮助。 -/
@[legal_model] def art304MedicalTrialAndLegalAid :
    LegalModel (Art304MedicalTrialFacts → Art304MedicalTrialOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 304, "1"⟩, "人民法院受理强制医疗的申请后，应当组成合议庭进行审理。"⟩
    "强制医疗案件须组成合议庭并通知法定代理人到场；被申请人或被告人未委托诉讼代理人的，法院负有通知法律援助机构指派律师提供法律帮助的强制义务。"
    "两款程序保障分列核验。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 304, "2"⟩, "人民法院审理强制医疗案件，应当通知被申请人或者被告人的法定代理人到场。被申请人或者被告人没有委托诉讼代理人的，人民法院应当通知法律援助机构指派律师为其提供法律帮助。"⟩ "第2款法定代理人通知与法援指派。"])
    (externalFacts := ["组成合议庭、通知法定代理人到场、已委托诉讼代理人。"])
    (fun f => ⟨f.collegialPanelFormed.and f.legalRepNotifiedToAttend, f.hasRetainedLitigationAgent.not⟩)

/-- 第304条全称充要刻画。 -/
theorem art304_medical_trial_iff (f : Art304MedicalTrialFacts) :
    ((art304MedicalTrialAndLegalAid.expected f).panelAndGuardianNoticeCompliant = .established ↔
      f.collegialPanelFormed = .established ∧ f.legalRepNotifiedToAttend = .established) ∧
    ((art304MedicalTrialAndLegalAid.expected f).panelAndGuardianNoticeCompliant = .negated ↔
      f.collegialPanelFormed = .negated ∨ f.legalRepNotifiedToAttend = .negated) ∧
    ((art304MedicalTrialAndLegalAid.expected f).mustAppointLegalAidLawyer = .established ↔
      f.hasRetainedLitigationAgent = .negated) ∧
    ((art304MedicalTrialAndLegalAid.expected f).mustAppointLegalAidLawyer = .negated ↔
      f.hasRetainedLitigationAgent = .established) := by
  simp [art304MedicalTrialAndLegalAid, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-- 第305条强制医疗一个月决定期限与向上一级法院复议输入（复用 `TimePeriod` 精确 `PeriodSpec.months 1`）。 -/
@[legal_model] structure Art305MedicalDecisionFacts where
  meetsMedicalConditions : FactStatus
  acceptanceDate : Ymd
  decisionDate : Ymd
  qualifiedPartyDissatisfied : FactStatus
  startRule : StartRule := .excludeStartDay
  policy : HolidayPolicy := .noRollover
  schedule : DaySchedule := calendarOnlySchedule

/-- 第305条双输出：符合条件且在一个月内作出强制医疗决定合限、适格主体不服可向上一级人民法院申请复议。 -/
@[legal_auxiliary "第305条强制医疗决定期与复议双输出结构"]
structure Art305MedicalDecisionOutcome where
  decisionWithinOneMonthCompliant : FactStatus
  mayApplySuperiorReconsideration : FactStatus
  deriving DecidableEq, Repr

/-- 第305条第1、2款：符合条件在一个月以内作出强制医疗决定；被决定强制医疗人、被害人及其法定代理人、近亲属不服可向上一级法院申请复议。 -/
@[legal_model] def art305MedicalDecisionAndReconsideration :
    LegalModel (Art305MedicalDecisionFacts → Art305MedicalDecisionOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 305, "1"⟩, "人民法院经审理，对于被申请人或者被告人符合强制医疗条件的，应当在一个月以内作出强制医疗的决定。"⟩
    "符合强制医疗条件须在受理后精确公历一个月（`PeriodSpec.months 1`）内作出决定；被决定强制医疗人、被害人及其法定代理人、近亲属不服有权向上一级法院申请复议。"
    "采用精确公历月运算。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 305, "2"⟩, "被决定强制医疗的人、被害人及其法定代理人、近亲属对强制医疗决定不服的，可以向上一级人民法院申请复议。"⟩ "第2款向上一级法院复议。"])
    (externalFacts := ["符合强制医疗条件、受理日与决定日、适格主体对决定不服。"])
    (fun f =>
      ⟨f.meetsMedicalConditions.and
         (withinCalendarPeriod f.acceptanceDate f.decisionDate (.months 1) f.startRule f.policy f.schedule),
       f.qualifiedPartyDissatisfied⟩)

/-- 第305条全称充要刻画。 -/
theorem art305_medical_decision_iff (f : Art305MedicalDecisionFacts) :
    ((art305MedicalDecisionAndReconsideration.expected f).decisionWithinOneMonthCompliant = .established ↔
      f.meetsMedicalConditions = .established ∧
      ∃ endDay,
        exactPeriodEnd f.acceptanceDate (.months 1) f.startRule f.policy f.schedule = .determined endDay ∧
        f.acceptanceDate.valid = true ∧ f.decisionDate.valid = true ∧ endDay.valid = true ∧
        f.acceptanceDate.toOrdinal ≤ f.decisionDate.toOrdinal ∧ f.decisionDate.toOrdinal ≤ endDay.toOrdinal) ∧
    ((art305MedicalDecisionAndReconsideration.expected f).decisionWithinOneMonthCompliant = .negated ↔
      f.meetsMedicalConditions = .negated ∨
      ∃ endDay,
        exactPeriodEnd f.acceptanceDate (.months 1) f.startRule f.policy f.schedule = .determined endDay ∧
        f.acceptanceDate.valid = true ∧ f.decisionDate.valid = true ∧ endDay.valid = true ∧
        f.acceptanceDate.toOrdinal ≤ f.decisionDate.toOrdinal ∧ endDay.toOrdinal < f.decisionDate.toOrdinal) ∧
    ((art305MedicalDecisionAndReconsideration.expected f).mayApplySuperiorReconsideration = .established ↔
      f.qualifiedPartyDissatisfied = .established) ∧
    ((art305MedicalDecisionAndReconsideration.expected f).mayApplySuperiorReconsideration = .negated ↔
      f.qualifiedPartyDissatisfied = .negated) := by
  simp [art305MedicalDecisionAndReconsideration, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    withinCalendarPeriod_eq_established_iff, withinCalendarPeriod_eq_negated_iff]

/-- 第306条强制医疗定期评估解除意见与本人近亲属申请解除输入。 -/
@[legal_model] structure Art306MedicalReleaseFacts where
  underCompulsoryMedical : FactStatus
  noLongerPersonalDanger : FactStatus
  noLongerNeedsCompulsoryMedical : FactStatus
  deriving DecidableEq, Repr

/-- 第306条双输出：医疗机构应当及时提出解除意见报决定法院批准、被强制医疗人及其近亲属有权申请解除。 -/
@[legal_auxiliary "第306条强制医疗解除双输出结构"]
structure Art306MedicalReleaseOutcome where
  facilityMustProposeReleaseForCourtApproval : FactStatus
  subjectAndRelativesMayApplyForRelease : FactStatus
  deriving DecidableEq, Repr

/-- 第306条第1、2款：医疗机构定期诊断评估、已不具人身危险性不需继续强制医疗应及时提解除意见报原决定法院批准；本人及其近亲属有权申请解除。 -/
@[legal_model] def art306MedicalRelease :
    LegalModel (Art306MedicalReleaseFacts → Art306MedicalReleaseOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 306, "1"⟩, "强制医疗机构应当定期对被强制医疗的人进行诊断评估。对于已不具有人身危险性，不需要继续强制医疗的，应当及时提出解除意见，报决定强制医疗的人民法院批准。"⟩
    "经定期评估已不具人身危险性且不需继续强制医疗时，医疗机构负有及时提出解除意见报决定法院批准义务；在强制医疗期间本人及近亲属独立享有申请解除权。"
    "机构提请解除义务与个人申请解除权双轨并列。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 306, "2"⟩, "被强制医疗的人及其近亲属有权申请解除强制医疗。"⟩ "第2款本人及近亲属申请解除权。"])
    (externalFacts := ["正在接受强制医疗、已不具有人身危险性、不需要继续强制医疗。"])
    (fun f =>
      ⟨f.underCompulsoryMedical.and (f.noLongerPersonalDanger.and f.noLongerNeedsCompulsoryMedical),
       f.underCompulsoryMedical⟩)

/-- 第306条全称充要刻画。 -/
theorem art306_medical_release_iff (f : Art306MedicalReleaseFacts) :
    ((art306MedicalRelease.expected f).facilityMustProposeReleaseForCourtApproval = .established ↔
      f.underCompulsoryMedical = .established ∧ f.noLongerPersonalDanger = .established ∧
      f.noLongerNeedsCompulsoryMedical = .established) ∧
    ((art306MedicalRelease.expected f).facilityMustProposeReleaseForCourtApproval = .negated ↔
      f.underCompulsoryMedical = .negated ∨ f.noLongerPersonalDanger = .negated ∨
      f.noLongerNeedsCompulsoryMedical = .negated) ∧
    ((art306MedicalRelease.expected f).subjectAndRelativesMayApplyForRelease = .established ↔
      f.underCompulsoryMedical = .established) ∧
    ((art306MedicalRelease.expected f).subjectAndRelativesMayApplyForRelease = .negated ↔
      f.underCompulsoryMedical = .negated) := by
  simp [art306MedicalRelease, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第307条：人民检察院对强制医疗的决定和执行实行监督。 -/
@[legal_model] def art307MedicalProcuratorialSupervision :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 307, "1"⟩, "人民检察院对强制医疗的决定和执行实行监督。"⟩
    "强制医疗的决定环节与执行环节均全面受人民检察院法律监督。"
    "覆盖决定与执行两阶段。"
    (externalFacts := ["处于强制医疗决定程序、处于强制医疗执行程序。"])
    (fun inDecisionStage inExecutionStage => inDecisionStage.or inExecutionStage)

/-- 第307条全称充要刻画。 -/
theorem art307_medical_supervision_iff (d e : FactStatus) :
    (art307MedicalProcuratorialSupervision.expected d e = .established ↔ d = .established ∨ e = .established) ∧
    (art307MedicalProcuratorialSupervision.expected d e = .negated ↔ d = .negated ∧ e = .negated) := by
  simp [art307MedicalProcuratorialSupervision, or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-! ## 附则（第308条）：专门机关侦查管辖权 -/

/-- 第308条明列的三类专门刑事侦查机关。 -/
@[legal_model, legal_non_action] inductive Art308SpecialInvestigationOrgan where
  | militarySecurityDept
  | chinaCoastGuard
  | prisonOrgan
  deriving DecidableEq, Repr

/-- 第308条三类专门侦查机关清单。 -/
@[legal_model] def art308SpecialOrgans : LegalModel (List Art308SpecialInvestigationOrgan) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 308, "4"⟩, "军队保卫部门、中国海警局、监狱办理刑事案件，适用本法的有关规定。"⟩
    "军队保卫部门、中国海警局、监狱分别对军队内部、海上维权执法及监狱内罪犯犯罪刑事案件行使侦查权，并统一适用本法有关规定。"
    "三类专门侦查管辖互不替代，须按案件场景分别核定。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 308, "1"⟩, "军队保卫部门对军队内部发生的刑事案件行使侦查权。"⟩ "第1款军队保卫部门。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 308, "2"⟩, "中国海警局履行海上维权执法职责，对海上发生的刑事案件行使侦查权。"⟩ "第2款中国海警局。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 308, "3"⟩, "对罪犯在监狱内犯罪的案件由监狱进行侦查。"⟩ "第3款监狱。"])
    [.militarySecurityDept, .chinaCoastGuard, .prisonOrgan]

/-- 第308条专门侦查机关词项映射。 -/
@[legal_model] def art308SpecialOrganTerms :
    LegalModel.EnumerationMapping art308SpecialOrgans :=
  art308SpecialOrgans.mapAtoms [
    ("军队保卫部门", .militarySecurityDept),
    ("中国海警局", .chinaCoastGuard),
    ("监狱", .prisonOrgan)
  ]

/-- 第308条专门侦查管辖输入。 -/
@[legal_model] structure Art308JurisdictionFacts where
  internalMilitaryCrime : FactStatus
  maritimeCrimeDuringCoastGuardDuty : FactStatus
  convictCrimeInsidePrison : FactStatus
  deriving DecidableEq, Repr

/-- 第308条：按三类专门机关分别核验侦查管辖权与本法准用。 -/
@[legal_model] def art308SpecialInvestigationJurisdiction :
    LegalModel (Art308JurisdictionFacts → Art308SpecialInvestigationOrgan → FactStatus) :=
  LegalModel.literal
    art308SpecialOrgans.reading.source
    "军队内部刑事案件归军队保卫部门侦查；海上维权执法职责内海上刑事案件归中国海警局侦查；罪犯在监狱内犯罪案件归监狱侦查，均适用本法有关规定。"
    "严格一一对应三类专门管辖场景。"
    (externalFacts := ["军队内部发生的刑事案件、履行海上维权执法职责中海上发生的刑事案件、罪犯在监狱内犯罪的案件。"])
    (fun f organ =>
      match organ with
      | .militarySecurityDept => f.internalMilitaryCrime
      | .chinaCoastGuard => f.maritimeCrimeDuringCoastGuardDuty
      | .prisonOrgan => f.convictCrimeInsidePrison)

/-- 第308条全称充要刻画。 -/
theorem art308_special_jurisdiction_iff (f : Art308JurisdictionFacts) :
    (art308SpecialInvestigationJurisdiction.expected f .militarySecurityDept = .established ↔
      f.internalMilitaryCrime = .established) ∧
    (art308SpecialInvestigationJurisdiction.expected f .militarySecurityDept = .negated ↔
      f.internalMilitaryCrime = .negated) ∧
    (art308SpecialInvestigationJurisdiction.expected f .chinaCoastGuard = .established ↔
      f.maritimeCrimeDuringCoastGuardDuty = .established) ∧
    (art308SpecialInvestigationJurisdiction.expected f .chinaCoastGuard = .negated ↔
      f.maritimeCrimeDuringCoastGuardDuty = .negated) ∧
    (art308SpecialInvestigationJurisdiction.expected f .prisonOrgan = .established ↔
      f.convictCrimeInsidePrison = .established) ∧
    (art308SpecialInvestigationJurisdiction.expected f .prisonOrgan = .negated ↔
      f.convictCrimeInsidePrison = .negated) := by
  simp [art308SpecialInvestigationJurisdiction]

end CnLaw.Semantics.Procedural.CriminalProcedurePart2.AbsentiaConfiscationAndMedical
