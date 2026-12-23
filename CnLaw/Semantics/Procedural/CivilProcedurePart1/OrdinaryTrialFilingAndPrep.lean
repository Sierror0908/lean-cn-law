import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Procedural.CivilProcedurePart1.GeneralPrinciples

/-!
# 《中华人民共和国民事诉讼法》第十二章第一节起诉和受理、第二节审理前的准备（第122—125、127、129、131—136条）

- 官方法源：《中华人民共和国民事诉讼法》（2023年修正，2024年1月1日施行，`cn_09_003`）。
- 覆盖范围：
  - 第十二章 第一节 起诉和受理（第122—125、127、129条；第126、128、130条已由既有模块 `CivilProcedure.OrdinaryTrial` 覆盖，本文件不重复建模或登记）；
  - 第十二章 第二节 审理前的准备（第131—136条）。
- 共计 12 条；第127条第7项六个月禁诉冷却期、第131条三日告知合议/审判人员期限与第134条三十日委托调查期限均复用 `CnLaw.TimePeriod.computePeriodEnd` 精确公历运算。
-/

namespace CnLaw.Semantics.Procedural.CivilProcedurePart1.OrdinaryTrialFilingAndPrep

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.TimePeriod
open CnLaw.Semantics.Procedural.CivilProcedurePart1.GeneralPrinciples

/-! ## 第一节 起诉和受理（第122—125、127、129条；第126、128、130条由既有模块覆盖） -/

/-- 第122条明列的起诉四项法定条件。 -/
@[legal_model, legal_non_action] inductive Art122FilingCondition where
  | plaintiffDirectlyInterested
  | definiteDefendant
  | specificClaimFactsAndReasons
  | withinCivilScopeAndCourtJurisdiction
  deriving DecidableEq, Repr

/-- 第122条起诉条件清单。 -/
@[legal_model] def art122Conditions : LegalModel (List Art122FilingCondition) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 122, "1"⟩,
      "起诉必须符合下列条件：\n\n（一）原告是与本案有直接利害关系的公民、法人和其他组织；\n\n（二）有明确的被告；\n\n（三）有具体的诉讼请求和事实、理由；\n\n（四）属于人民法院受理民事诉讼的范围和受诉人民法院管辖。"⟩)
    "提起民事诉讼必须同时符合直接利害关系原告、明确被告、具体诉讼请求及事实理由、属民诉受案范围且受诉法院管辖四项条件。"
    "四项条件呈严格合取关系，缺一即不符合起诉条件。"
    [.plaintiffDirectlyInterested, .definiteDefendant,
      .specificClaimFactsAndReasons, .withinCivilScopeAndCourtJurisdiction]

/-- 第122条起诉条件原文词项映射。 -/
@[legal_model] def art122ConditionsMapping : LegalModel.EnumerationMapping art122Conditions :=
  art122Conditions.mapAtoms [
    ("原告是与本案有直接利害关系的公民、法人和其他组织", .plaintiffDirectlyInterested),
    ("有明确的被告", .definiteDefendant),
    ("有具体的诉讼请求和事实、理由", .specificClaimFactsAndReasons),
    ("属于人民法院受理民事诉讼的范围和受诉人民法院管辖", .withinCivilScopeAndCourtJurisdiction)
  ]

/-- 第122条核验输入。 -/
@[legal_model] structure Art122Facts where
  conditionMet : Art122FilingCondition → FactStatus

/-- 第122条：四项起诉条件均成立时起诉适格。 -/
@[legal_model] def art122Model : LegalModel (Art122Facts → FactStatus) :=
  art122Conditions.withExpected
    (fun f => FactStatus.all (art122Conditions.expected.map f.conditionMet))
    (conclusion := "四项起诉条件须全部满足，任一项不满足即整体不符合起诉条件。")

/-- 第122条全称充要定理。 -/
theorem art122_filing_conditions_iff (f : Art122Facts) :
    (art122Model.expected f = .established ↔ ∀ c : Art122FilingCondition, f.conditionMet c = .established) ∧
    (art122Model.expected f = .negated ↔ ∃ c : Art122FilingCondition, f.conditionMet c = .negated) := by
  constructor
  · simp only [art122Model, LegalModel.withExpected, art122Conditions, LegalModel.literal,
      factAll_eq_established_iff, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h c; exact h _ ⟨c, by cases c <;> simp, rfl⟩
    · rintro h _ ⟨c, _, rfl⟩; exact h c
  · simp only [art122Model, LegalModel.withExpected, art122Conditions, LegalModel.literal,
      factAll_eq_negated_iff, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨_, ⟨c, _, rfl⟩, hc⟩; exact ⟨c, hc⟩
    · rintro ⟨c, hc⟩; exact ⟨_, ⟨c, by cases c <;> simp, rfl⟩, hc⟩

/-- 第123条核验输入：书面起诉状与副本数，或书写确有困难时口头起诉并记入笔录告知对方。 -/
@[legal_model] structure Art123Facts where
  writtenComplaintSubmitted : FactStatus
  defendantCount : Option Nat
  copiesSubmitted : Option Nat
  genuineDifficultyWritingComplaint : FactStatus
  oralFilingRecordedAndOpposingNotified : FactStatus

/-- 第123条：递交书面起诉状并按被告人数交足副本，或书写确有困难时口头起诉记入笔录并告知对方当事人。 -/
@[legal_model] def art123Model : LegalModel (Art123Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 123, "1"⟩, "起诉应当向人民法院递交起诉状，并按照被告人数提出副本。"⟩)
    "起诉形式须满足递交起诉状且副本数不少于被告人数，或在书写确有困难时以口头起诉记入笔录并告知对方当事人。"
    "被告人数或副本数任一未知（`none`）时书面副本充足性保留 `.undetermined`。"
    (fun f =>
      let copiesSufficient : FactStatus :=
        match f.defendantCount, f.copiesSubmitted with
        | some d, some c => if d ≤ c then .established else .negated
        | _, _ => .undetermined
      let writtenOk := f.writtenComplaintSubmitted.and copiesSufficient
      let oralOk := f.genuineDifficultyWritingComplaint.and f.oralFilingRecordedAndOpposingNotified
      writtenOk.or oralOk)
    (supporting := [.related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 123, "2"⟩,
      "书写起诉状确有困难的，可以口头起诉，由人民法院记入笔录，并告知对方当事人。"⟩)
      "第123条第2款口头起诉替代路径"])
    (externalFacts := ["是否递交书面起诉状、被告人数与提交副本数、书写是否确有困难以及口头起诉笔录与告知状态。"])

/-- 第123条全称充要定理。 -/
theorem art123_complaint_form_and_copies_iff (f : Art123Facts) :
    (art123Model.expected f = .established ↔
      (f.writtenComplaintSubmitted = .established ∧
        ∃ d c, f.defendantCount = some d ∧ f.copiesSubmitted = some c ∧ d ≤ c) ∨
      (f.genuineDifficultyWritingComplaint = .established ∧
        f.oralFilingRecordedAndOpposingNotified = .established)) ∧
    (art123Model.expected f = .negated ↔
      (f.writtenComplaintSubmitted = .negated ∨
        ∃ d c, f.defendantCount = some d ∧ f.copiesSubmitted = some c ∧ c < d) ∧
      (f.genuineDifficultyWritingComplaint = .negated ∨
        f.oralFilingRecordedAndOpposingNotified = .negated)) := by
  cases hd : f.defendantCount <;> cases hc : f.copiesSubmitted
  · simp [art123Model, LegalModel.literal, hd, hc, FactStatus.and_eq_established_iff,
      factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff]
  · simp [art123Model, LegalModel.literal, hd, hc, FactStatus.and_eq_established_iff,
      factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff]
  · simp [art123Model, LegalModel.literal, hd, hc, FactStatus.and_eq_established_iff,
      factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff]
  · rename_i d c
    by_cases hle : d ≤ c
    · have hnotlt : ¬ c < d := Nat.not_lt.mpr hle
      simp [art123Model, LegalModel.literal, hd, hc, hle, hnotlt,
        FactStatus.and_eq_established_iff, factAnd_eq_negated_iff,
        factOr_eq_established_iff, factOr_eq_negated_iff]
    · have hlt : c < d := Nat.lt_of_not_ge hle
      simp [art123Model, LegalModel.literal, hd, hc, hle, hlt,
        FactStatus.and_eq_established_iff, factAnd_eq_negated_iff,
        factOr_eq_established_iff, factOr_eq_negated_iff]

/-- 第124条明列的起诉状四项必备记载事项。 -/
@[legal_model, legal_non_action] inductive Art124ComplaintItem where
  | plaintiffInfo
  | defendantInfo
  | claimFactsAndReasons
  | evidenceAndWitnessInfo
  deriving DecidableEq, Repr

/-- 第124条起诉状必备记载事项清单。 -/
@[legal_model] def art124Items : LegalModel (List Art124ComplaintItem) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 124, "1"⟩,
      "起诉状应当记明下列事项：\n\n（一）原告的姓名、性别、年龄、民族、职业、工作单位、住所、联系方式，法人或者其他组织的名称、住所和法定代表人或者主要负责人的姓名、职务、联系方式；\n\n（二）被告的姓名、性别、工作单位、住所等信息，法人或者其他组织的名称、住所等信息；\n\n（三）诉讼请求和所根据的事实与理由；\n\n（四）证据和证据来源，证人姓名和住所。"⟩)
    "起诉状须完整载明原告信息、被告信息、诉讼请求及事实理由、证据/证据来源及证人姓名住所四项事项。"
    "四项事项呈合取关系。"
    [.plaintiffInfo, .defendantInfo, .claimFactsAndReasons, .evidenceAndWitnessInfo]

/-- 第124条起诉状事项原文词项映射。 -/
@[legal_model] def art124ItemsMapping : LegalModel.EnumerationMapping art124Items :=
  art124Items.mapAtoms [
    ("原告的姓名、性别、年龄、民族、职业、工作单位、住所、联系方式，法人或者其他组织的名称、住所和法定代表人或者主要负责人的姓名、职务、联系方式", .plaintiffInfo),
    ("被告的姓名、性别、工作单位、住所等信息，法人或者其他组织的名称、住所等信息", .defendantInfo),
    ("诉讼请求和所根据的事实与理由", .claimFactsAndReasons),
    ("证据和证据来源，证人姓名和住所", .evidenceAndWitnessInfo)
  ]

/-- 第124条核验输入。 -/
@[legal_model] structure Art124Facts where
  itemRecorded : Art124ComplaintItem → FactStatus

/-- 第124条：起诉状四项必备事项完备性核验。 -/
@[legal_model] def art124Model : LegalModel (Art124Facts → FactStatus) :=
  art124Items.withExpected
    (fun f => FactStatus.all (art124Items.expected.map f.itemRecorded))
    (conclusion := "四项必备记载事项齐备则起诉状形式完备，任一缺失即不完备。")

/-- 第124条全称充要定理。 -/
theorem art124_complaint_contents_iff (f : Art124Facts) :
    (art124Model.expected f = .established ↔ ∀ i : Art124ComplaintItem, f.itemRecorded i = .established) ∧
    (art124Model.expected f = .negated ↔ ∃ i : Art124ComplaintItem, f.itemRecorded i = .negated) := by
  constructor
  · simp only [art124Model, LegalModel.withExpected, art124Items, LegalModel.literal,
      factAll_eq_established_iff, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h i; exact h _ ⟨i, by cases i <;> simp, rfl⟩
    · rintro h _ ⟨i, _, rfl⟩; exact h i
  · simp only [art124Model, LegalModel.withExpected, art124Items, LegalModel.literal,
      factAll_eq_negated_iff, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨_, ⟨i, _, rfl⟩, hi⟩; exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩; exact ⟨_, ⟨i, by cases i <;> simp, rfl⟩, hi⟩

/-- 第125条核验输入：先行调解适宜性与当事人拒绝例外。 -/
@[legal_model] structure Art125Facts where
  civilDisputeFiledAtCourt : FactStatus
  suitableForMediation : FactStatus
  partyRefusedMediation : FactStatus

/-- 第125条：起诉到法院的民事纠纷适宜调解的先行调解，但当事人拒绝调解的除外。 -/
@[legal_model] def art125Model : LegalModel (Art125Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 125, "1"⟩,
      "当事人起诉到人民法院的民事纠纷，适宜调解的，先行调解，但当事人拒绝调解的除外。"⟩)
    "起诉到法院且适宜调解的民事纠纷应当先行调解，但当事人明确拒绝调解的排除先行调解义务。"
    "不得以强制先行调解变相剥夺当事人起诉权。"
    (fun f => f.civilDisputeFiledAtCourt.and (f.suitableForMediation.and f.partyRefusedMediation.not))
    (externalFacts := ["是否起诉至法院的民事纠纷、是否适宜调解以及当事人是否拒绝调解。"])

/-- 第125条全称充要定理。 -/
theorem art125_pre_litigation_mediation_iff (f : Art125Facts) :
    (art125Model.expected f = .established ↔
      f.civilDisputeFiledAtCourt = .established ∧
      f.suitableForMediation = .established ∧
      f.partyRefusedMediation = .negated) ∧
    (art125Model.expected f = .negated ↔
      f.civilDisputeFiledAtCourt = .negated ∨
      f.suitableForMediation = .negated ∨
      f.partyRefusedMediation = .established) := by
  simp only [art125Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factNot_eq_established_iff, factNot_eq_negated_iff, and_self]

/-- 第127条明列的七类起诉分流情形。 -/
@[legal_model, legal_non_action] inductive Art127SpecialFilingCategory where
  | adminLitigationScope
  | validWrittenArbitrationAgreement
  | otherOrganJurisdictionByLaw
  | outsideThisCourtJurisdiction
  | resJudicataExceptWithdrawalRuling
  | statutoryNoSuitPeriodBar
  | divorceOrAdoptionSixMonthBar
  deriving DecidableEq, Repr

/-- 第127条七类起诉分流情形清单。 -/
@[legal_model] def art127Categories : LegalModel (List Art127SpecialFilingCategory) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 127, "1"⟩,
      "人民法院对下列起诉，分别情形，予以处理：\n\n（一）依照行政诉讼法的规定，属于行政诉讼受案范围的，告知原告提起行政诉讼；\n\n（二）依照法律规定，双方当事人达成书面仲裁协议申请仲裁、不得向人民法院起诉的，告知原告向仲裁机构申请仲裁；\n\n（三）依照法律规定，应当由其他机关处理的争议，告知原告向有关机关申请解决；\n\n（四）对不属于本院管辖的案件，告知原告向有管辖权的人民法院起诉；\n\n（五）对判决、裁定、调解书已经发生法律效力的案件，当事人又起诉的，告知原告申请再审，但人民法院准许撤诉的裁定除外；\n\n（六）依照法律规定，在一定期限内不得起诉的案件，在不得起诉的期限内起诉的，不予受理；\n\n（七）判决不准离婚和调解和好的离婚案件，判决、调解维持收养关系的案件，没有新情况、新理由，原告在六个月内又起诉的，不予受理。"⟩)
    "第127条分别就行政诉讼、书面仲裁、其他机关、无本院管辖、既判力（准许撤诉裁定除外）、法定禁诉期及离婚/收养六个月冷却期规定告知或直接不予受理。"
    "第5项明确排除“人民法院准许撤诉的裁定”；第7项六个月冷却期严格复用 `TimePeriod.computePeriodEnd (.months 6)` 精确公历计算，并保留新情况/新理由豁免。"
    [.adminLitigationScope, .validWrittenArbitrationAgreement, .otherOrganJurisdictionByLaw,
      .outsideThisCourtJurisdiction, .resJudicataExceptWithdrawalRuling,
      .statutoryNoSuitPeriodBar, .divorceOrAdoptionSixMonthBar]

/-- 第127条七类情形原文词项映射。 -/
@[legal_model] def art127CategoriesMapping : LegalModel.EnumerationMapping art127Categories :=
  art127Categories.mapAtoms [
    ("依照行政诉讼法的规定，属于行政诉讼受案范围的", .adminLitigationScope),
    ("依照法律规定，双方当事人达成书面仲裁协议申请仲裁、不得向人民法院起诉的", .validWrittenArbitrationAgreement),
    ("依照法律规定，应当由其他机关处理的争议", .otherOrganJurisdictionByLaw),
    ("对不属于本院管辖的案件", .outsideThisCourtJurisdiction),
    ("对判决、裁定、调解书已经发生法律效力的案件，当事人又起诉的", .resJudicataExceptWithdrawalRuling),
    ("依照法律规定，在一定期限内不得起诉的案件，在不得起诉的期限内起诉的", .statutoryNoSuitPeriodBar),
    ("判决不准离婚和调解和好的离婚案件，判决、调解维持收养关系的案件，没有新情况、新理由，原告在六个月内又起诉的", .divorceOrAdoptionSixMonthBar)
  ]

/-- 第127条核验输入：聚焦七类情形触发、第5项准许撤诉裁定例外与第7项精确六个月冷却期及新情况/新理由例外。 -/
@[legal_model] structure Art127Facts where
  isAdminOrArbOrOtherOrganOrNoJurisdiction : FactStatus
  effectiveInstrumentExists : FactStatus
  priorInstrumentWasWithdrawalApprovalRuling : FactStatus
  inStatutoryNoSuitPeriod : FactStatus
  priorDivorceDeniedOrReconciledOrAdoptionMaintained : FactStatus
  samePlaintiffRefiles : FactStatus
  hasNewSituationOrNewReason : FactStatus
  priorEffectiveDate : Ymd
  refilingDate : Ymd
  schedule : DaySchedule

/-- 第127条三轨输出：应告知转其他途径/管辖法院（第1–4项）、应告知申请再审（第5项含撤诉例外）、应当不予受理（第6–7项含精确6个月公历与新情况例外）。 -/
@[legal_model] structure Art127Result where
  informAlternativeForum : FactStatus
  informRetrialApplication : FactStatus
  mustRefuseAcceptance : FactStatus
  deriving DecidableEq, Repr

/-- 第127条：七类起诉分流与第5项撤诉裁定但书、第7项精确公历六个月冷却期判定。 -/
@[legal_model] def art127Model : LegalModel (Art127Facts → Art127Result) :=
  art127Categories.withExpected
    (fun f =>
      let withinSixMonths :=
        match computePeriodEnd f.priorEffectiveDate (.months 6) .excludeStartDay .rolloverToNextWorkday f.schedule with
        | .determined due => optBoolToFact (ymdLe? f.refilingDate due)
        | .unknown _ => .undetermined
      let item7Bar :=
        f.priorDivorceDeniedOrReconciledOrAdoptionMaintained.and
          (f.samePlaintiffRefiles.and (f.hasNewSituationOrNewReason.not.and withinSixMonths))
      { informAlternativeForum := f.isAdminOrArbOrOtherOrganOrNoJurisdiction
        informRetrialApplication :=
          f.effectiveInstrumentExists.and f.priorInstrumentWasWithdrawalApprovalRuling.not
        mustRefuseAcceptance := f.inStatutoryNoSuitPeriod.or item7Bar })
    (conclusion := "第1–4项分流告知；第5项生效裁判再诉告知申请再审但准许撤诉裁定除外；第6项法定禁诉期及第7项原告无新情况新理由在精确公历六个月内再诉离婚/收养不予受理。")

/-- 第127条全称三轨定理：锁定第1–4项、第5项准许撤诉但书与第6–7项精确六个月不予受理规则。 -/
theorem art127_special_filing_dispositions_iff (f : Art127Facts) :
    ((art127Model.expected f).informAlternativeForum = .established ↔
      f.isAdminOrArbOrOtherOrganOrNoJurisdiction = .established) ∧
    ((art127Model.expected f).informAlternativeForum = .negated ↔
      f.isAdminOrArbOrOtherOrganOrNoJurisdiction = .negated) ∧
    ((art127Model.expected f).informRetrialApplication = .established ↔
      f.effectiveInstrumentExists = .established ∧ f.priorInstrumentWasWithdrawalApprovalRuling = .negated) ∧
    ((art127Model.expected f).informRetrialApplication = .negated ↔
      f.effectiveInstrumentExists = .negated ∨ f.priorInstrumentWasWithdrawalApprovalRuling = .established) ∧
    ((art127Model.expected f).mustRefuseAcceptance =
      (f.inStatutoryNoSuitPeriod.or
        (f.priorDivorceDeniedOrReconciledOrAdoptionMaintained.and
          (f.samePlaintiffRefiles.and
            (f.hasNewSituationOrNewReason.not.and
              (match computePeriodEnd f.priorEffectiveDate (.months 6) .excludeStartDay .rolloverToNextWorkday f.schedule with
               | .determined due => optBoolToFact (ymdLe? f.refilingDate due)
               | .unknown _ => .undetermined)))))) := by
  simp only [art127Model, LegalModel.withExpected, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factNot_eq_established_iff, factNot_eq_negated_iff, and_self]

/-- 第127条第7项精确公历六个月冷却期月末截断与新情况豁免见证（2024-08-31 生效：2025-02-28 内不予受理、2025-03-01 期满不受禁、有新情况新理由亦不受禁）。 -/
theorem art127_divorce_six_month_cooling_off_witness :
    (art127Model.expected
      { isAdminOrArbOrOtherOrganOrNoJurisdiction := .negated
        effectiveInstrumentExists := .negated
        priorInstrumentWasWithdrawalApprovalRuling := .negated
        inStatutoryNoSuitPeriod := .negated
        priorDivorceDeniedOrReconciledOrAdoptionMaintained := .established
        samePlaintiffRefiles := .established
        hasNewSituationOrNewReason := .negated
        priorEffectiveDate := ⟨2024, 8, 31⟩
        refilingDate := ⟨2025, 2, 28⟩
        schedule := calendarOnlySchedule }).mustRefuseAcceptance = .established ∧
    (art127Model.expected
      { isAdminOrArbOrOtherOrganOrNoJurisdiction := .negated
        effectiveInstrumentExists := .negated
        priorInstrumentWasWithdrawalApprovalRuling := .negated
        inStatutoryNoSuitPeriod := .negated
        priorDivorceDeniedOrReconciledOrAdoptionMaintained := .established
        samePlaintiffRefiles := .established
        hasNewSituationOrNewReason := .negated
        priorEffectiveDate := ⟨2024, 8, 31⟩
        refilingDate := ⟨2025, 3, 1⟩
        schedule := calendarOnlySchedule }).mustRefuseAcceptance = .negated ∧
    (art127Model.expected
      { isAdminOrArbOrOtherOrganOrNoJurisdiction := .negated
        effectiveInstrumentExists := .negated
        priorInstrumentWasWithdrawalApprovalRuling := .negated
        inStatutoryNoSuitPeriod := .negated
        priorDivorceDeniedOrReconciledOrAdoptionMaintained := .established
        samePlaintiffRefiles := .established
        hasNewSituationOrNewReason := .established
        priorEffectiveDate := ⟨2024, 8, 31⟩
        refilingDate := ⟨2025, 2, 28⟩
        schedule := calendarOnlySchedule }).mustRefuseAcceptance = .negated := by
  decide

/-- 第129条核验输入：决定受理案件后告知诉讼权利义务（书面通知书或口头告知）。 -/
@[legal_model] structure Art129Facts where
  caseAccepted : FactStatus
  informedInAcceptanceAndResponseNotices : FactStatus
  informedOrally : FactStatus

/-- 第129条：对决定受理的案件应当在受理案件通知书和应诉通知书中告知诉讼权利义务，或口头告知。 -/
@[legal_model] def art129Model : LegalModel (Art129Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 129, "1"⟩,
      "人民法院对决定受理的案件，应当在受理案件通知书和应诉通知书中向当事人告知有关的诉讼权利义务，或者口头告知。"⟩)
    "决定受理案件后，法院以受理案件通知书与应诉通知书书面告知或口头告知当事人诉讼权利义务之一，即为履行告知义务。"
    "书面通知与口头告知呈析取关系，二者皆未履行即违背告知义务。"
    (fun f => f.caseAccepted.and (f.informedInAcceptanceAndResponseNotices.or f.informedOrally))
    (externalFacts := ["案件是否决定受理、是否通过受理/应诉通知书书面告知或口头告知当事人诉讼权利义务。"])

/-- 第129条全称充要定理。 -/
theorem art129_rights_notice_on_acceptance_iff (f : Art129Facts) :
    (art129Model.expected f = .established ↔
      f.caseAccepted = .established ∧
      (f.informedInAcceptanceAndResponseNotices = .established ∨ f.informedOrally = .established)) ∧
    (art129Model.expected f = .negated ↔
      f.caseAccepted = .negated ∨
      (f.informedInAcceptanceAndResponseNotices = .negated ∧ f.informedOrally = .negated)) := by
  simp only [art129Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff, and_self]

/-! ## 第二节 审理前的准备（第131—136条） -/

/-- 第131条核验输入：审判人员确定日、告知当事人日与法定休假日历。 -/
@[legal_model] structure Art131Facts where
  judgesDeterminedDate : Ymd
  partyNotifiedDate : Ymd
  schedule : DaySchedule
  partiesNotified : FactStatus

/-- 第131条：审判人员确定后，应当在三日内告知当事人（复用 `TimePeriod.computePeriodEnd (.days 3)`）。 -/
@[legal_model] def art131Model : LegalModel (Art131Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 131, "1"⟩, "审判人员确定后，应当在三日内告知当事人。"⟩)
    "审判人员确定后须在精确三日内（排除确定当日并遵循第85条休假日顺延）告知当事人，以保障第47—48条回避申请权。"
    "日期无效时保留 `.undetermined`。"
    (fun f =>
      let withinThreeDays :=
        match computePeriodEnd f.judgesDeterminedDate (.days 3) .excludeStartDay .rolloverToNextWorkday f.schedule with
        | .determined due => optBoolToFact (ymdLe? f.partyNotifiedDate due)
        | .unknown _ => .undetermined
      f.partiesNotified.and withinThreeDays)
    (externalFacts := ["审判人员确定日期、实际告知当事人日期、法定休假日历及是否完成告知。"])

/-- 第131条全称等式与三日边界见证。 -/
theorem art131_judge_assignment_notice_iff (f : Art131Facts) :
    art131Model.expected f =
      (f.partiesNotified.and
        (match computePeriodEnd f.judgesDeterminedDate (.days 3) .excludeStartDay .rolloverToNextWorkday f.schedule with
         | .determined due => optBoolToFact (ymdLe? f.partyNotifiedDate due)
         | .unknown _ => .undetermined)) := rfl

/-- 第131条三日临界见证：2024-03-01 确定审判人员，2024-03-04 告知按期、2024-03-05 逾期。 -/
theorem art131_three_day_boundaries :
    art131Model.expected ⟨⟨2024, 3, 1⟩, ⟨2024, 3, 4⟩, calendarOnlySchedule, .established⟩ = .established ∧
    art131Model.expected ⟨⟨2024, 3, 1⟩, ⟨2024, 3, 5⟩, calendarOnlySchedule, .established⟩ = .negated := by
  decide

/-- 第132条核验输入：审判人员审核诉讼材料与调查收集必要证据。 -/
@[legal_model] structure Art132Facts where
  litigationMaterialsCarefullyReviewed : FactStatus
  necessaryEvidenceInvestigatedAndCollected : FactStatus

/-- 第132条：审判人员必须认真审核诉讼材料，调查收集必要的证据。 -/
@[legal_model] def art132Model : LegalModel (Art132Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 132, "1"⟩, "审判人员必须认真审核诉讼材料，调查收集必要的证据。"⟩)
    "审理前准备须同时完成认真审核诉讼材料与调查收集必要证据两项职责。"
    "两项职责合取，缺一即准备不充分。"
    (fun f => f.litigationMaterialsCarefullyReviewed.and f.necessaryEvidenceInvestigatedAndCollected)
    (externalFacts := ["审判人员是否认真审核诉讼材料、是否调查收集必要证据。"])

/-- 第132条全称充要定理。 -/
theorem art132_pretrial_review_and_collection_iff (f : Art132Facts) :
    (art132Model.expected f = .established ↔
      f.litigationMaterialsCarefullyReviewed = .established ∧
      f.necessaryEvidenceInvestigatedAndCollected = .established) ∧
    (art132Model.expected f = .negated ↔
      f.litigationMaterialsCarefullyReviewed = .negated ∨
      f.necessaryEvidenceInvestigatedAndCollected = .negated) := by
  simp only [art132Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-- 第133条核验输入：派出调查出示证件、调查笔录校阅及双方签章。 -/
@[legal_model] structure Art133Facts where
  credentialsShownToInvestigatedPerson : FactStatus
  recordReviewedByInvestigatedPerson : FactStatus
  signedOrSealedByBothInvestigatedAndInvestigator : FactStatus

/-- 第133条：派出调查出示证件，调查笔录经被调查人校阅并由双方签名或盖章。 -/
@[legal_model] def art133Model : LegalModel (Art133Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 133, "1"⟩, "人民法院派出人员进行调查时，应当向被调查人出示证件。"⟩)
    "法院派出人员调查须同时满足出示证件、笔录经被调查人校阅以及被调查人与调查人签名或盖章三项程序要件。"
    "三项要件缺一即程序瑕疵。"
    (fun f =>
      f.credentialsShownToInvestigatedPerson.and
        (f.recordReviewedByInvestigatedPerson.and f.signedOrSealedByBothInvestigatedAndInvestigator))
    (supporting := [.related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 133, "2"⟩,
      "调查笔录经被调查人校阅后，由被调查人、调查人签名或者盖章。"⟩)
      "第133条第2款调查笔录校阅与签章"])
    (externalFacts := ["派出人员是否出示证件、笔录是否经被调查人校阅以及双方是否签名或盖章。"])

/-- 第133条全称充要定理。 -/
theorem art133_investigation_credentials_and_record_iff (f : Art133Facts) :
    (art133Model.expected f = .established ↔
      f.credentialsShownToInvestigatedPerson = .established ∧
      f.recordReviewedByInvestigatedPerson = .established ∧
      f.signedOrSealedByBothInvestigatedAndInvestigator = .established) ∧
    (art133Model.expected f = .negated ↔
      f.credentialsShownToInvestigatedPerson = .negated ∨
      f.recordReviewedByInvestigatedPerson = .negated ∨
      f.signedOrSealedByBothInvestigatedAndInvestigator = .negated) := by
  simp only [art133Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-- 第134条核验输入：委托外地法院调查（明确项目要求、收到委托书后三十日内完成或期限内函告）。 -/
@[legal_model] structure Art134Facts where
  clearItemsAndRequirementsStated : FactStatus
  letterReceivedDate : Ymd
  actionDate : Ymd
  schedule : DaySchedule
  investigationCompleted : FactStatus
  unableForReasonAndNotifiedByLetter : FactStatus

/-- 第134条：委托调查提出明确项目要求，受委托法院在三十日内完成调查或于该三十日内函告委托法院。 -/
@[legal_model] def art134Model : LegalModel (Art134Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 134, "3"⟩,
      "受委托人民法院收到委托书后，应当在三十日内完成调查。因故不能完成的，应当在上述期限内函告委托人民法院。"⟩)
    "合法委托调查须提出明确项目和要求，且受委托法院须在收到委托书后精确三十日内完成调查或于同期限内函告不能完成的原因。"
    "三十日委托调查期限严格复用 `TimePeriod.computePeriodEnd (.days 30)`，包含按期完成与按期函告两条合规路径。"
    (fun f =>
      let withinThirtyDays :=
        match computePeriodEnd f.letterReceivedDate (.days 30) .excludeStartDay .rolloverToNextWorkday f.schedule with
        | .determined due => optBoolToFact (ymdLe? f.actionDate due)
        | .unknown _ => .undetermined
      f.clearItemsAndRequirementsStated.and
        (withinThirtyDays.and (f.investigationCompleted.or f.unableForReasonAndNotifiedByLetter)))
    (supporting := [
      .related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 134, "1"⟩, "人民法院在必要时可以委托外地人民法院调查。"⟩)
        "第134条第1款委托外地法院调查",
      .related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 134, "2"⟩, "委托调查，必须提出明确的项目和要求。受委托人民法院可以主动补充调查。"⟩)
        "第134条第2款明确项目要求及受托法院主动补充调查"
    ])
    (externalFacts := ["是否提出明确项目要求、收到委托书日、完成或函告日、休假日历以及是否完成或因故函告。"])

/-- 第134条全称计算等式与三十日边界见证。 -/
theorem art134_entrusted_investigation_iff (f : Art134Facts) :
    art134Model.expected f =
      (f.clearItemsAndRequirementsStated.and
        ((match computePeriodEnd f.letterReceivedDate (.days 30) .excludeStartDay .rolloverToNextWorkday f.schedule with
          | .determined due => optBoolToFact (ymdLe? f.actionDate due)
          | .unknown _ => .undetermined).and
          (f.investigationCompleted.or f.unableForReasonAndNotifiedByLetter))) := rfl

/-- 第134条三十日临界见证：2024-03-01 收到委托书，2024-03-31 函告或完成合规、2024-04-01 逾期。 -/
theorem art134_thirty_day_boundaries :
    art134Model.expected
      ⟨.established, ⟨2024, 3, 1⟩, ⟨2024, 3, 31⟩, calendarOnlySchedule, .negated, .established⟩ = .established ∧
    art134Model.expected
      ⟨.established, ⟨2024, 3, 1⟩, ⟨2024, 4, 1⟩, calendarOnlySchedule, .established, .negated⟩ = .negated := by
  decide

/-- 第135条核验输入：必须共同进行诉讼的当事人未参加诉讼。 -/
@[legal_model] structure Art135Facts where
  isNecessaryCoLitigant : FactStatus
  alreadyJoinedLitigation : FactStatus

/-- 第135条：必须共同进行诉讼的当事人没有参加诉讼的，人民法院应当通知其参加诉讼。 -/
@[legal_model] def art135Model : LegalModel (Art135Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 135, "1"⟩, "必须共同进行诉讼的当事人没有参加诉讼的，人民法院应当通知其参加诉讼。"⟩)
    "凡属必要共同诉讼人且尚未参加诉讼的，触发人民法院应当依职权通知其参加诉讼的强制义务。"
    "已参加诉讼或非必要共同诉讼人不触发本条强制追加通知义务。"
    (fun f => f.isNecessaryCoLitigant.and f.alreadyJoinedLitigation.not)
    (externalFacts := ["该主体是否属必须共同进行诉讼的当事人、是否已经参加本案诉讼。"])

/-- 第135条全称充要定理。 -/
theorem art135_notify_missing_necessary_party_iff (f : Art135Facts) :
    (art135Model.expected f = .established ↔
      f.isNecessaryCoLitigant = .established ∧ f.alreadyJoinedLitigation = .negated) ∧
    (art135Model.expected f = .negated ↔
      f.isNecessaryCoLitigant = .negated ∨ f.alreadyJoinedLitigation = .established) := by
  simp only [art135Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factNot_eq_established_iff, factNot_eq_negated_iff, and_self]

/-- 第136条明列的受理后审理前准备四类分流路径。 -/
@[legal_model, legal_non_action] inductive Art136PrepTrack where
  | convertToPaymentOrderProcedure
  | resolveByPretrialMediation
  | assignSummaryOrOrdinaryProcedure
  | clarifyIssuesViaEvidenceExchange
  deriving DecidableEq, Repr

/-- 第136条审理前分流路径清单。 -/
@[legal_model] def art136Tracks : LegalModel (List Art136PrepTrack) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 136, "1"⟩,
      "人民法院对受理的案件，分别情形，予以处理：\n\n（一）当事人没有争议，符合督促程序规定条件的，可以转入督促程序；\n\n（二）开庭前可以调解的，采取调解方式及时解决纠纷；\n\n（三）根据案件情况，确定适用简易程序或者普通程序；\n\n（四）需要开庭审理的，通过要求当事人交换证据等方式，明确争议焦点。"⟩)
    "法院对受理案件实行繁简分流：无争议且符督促条件可转督促程序；可调解则开庭前调解；确定适用简易或普通程序；需开庭的通过证据交换等方式明确争议焦点。"
    "四条分流路径按各自触发前提独立评估。"
    [.convertToPaymentOrderProcedure, .resolveByPretrialMediation,
      .assignSummaryOrOrdinaryProcedure, .clarifyIssuesViaEvidenceExchange]

/-- 第136条分流路径原文词项映射。 -/
@[legal_model] def art136TracksMapping : LegalModel.EnumerationMapping art136Tracks :=
  art136Tracks.mapAtoms [
    ("当事人没有争议，符合督促程序规定条件的，可以转入督促程序", .convertToPaymentOrderProcedure),
    ("开庭前可以调解的，采取调解方式及时解决纠纷", .resolveByPretrialMediation),
    ("根据案件情况，确定适用简易程序或者普通程序", .assignSummaryOrOrdinaryProcedure),
    ("需要开庭审理的，通过要求当事人交换证据等方式，明确争议焦点", .clarifyIssuesViaEvidenceExchange)
  ]

/-- 第136条核验输入。 -/
@[legal_model] structure Art136Facts where
  noDisputeAndMeetsPaymentOrderConditions : FactStatus
  mediableBeforeHearing : FactStatus
  caseAcceptedForTrackAssignment : FactStatus
  hearingRequired : FactStatus

/-- 第136条四轨输出。 -/
@[legal_model] structure Art136Result where
  mayConvertToPaymentOrder : FactStatus
  pretrialMediationTrack : FactStatus
  assignProcedureTrack : FactStatus
  clarifyIssuesViaExchange : FactStatus
  deriving DecidableEq, Repr

/-- 第136条：受理案件繁简分流与审前准备四项路径判定。 -/
@[legal_model] def art136Model : LegalModel (Art136Facts → Art136Result) :=
  art136Tracks.withExpected
    (fun f =>
      { mayConvertToPaymentOrder :=
          f.caseAcceptedForTrackAssignment.and f.noDisputeAndMeetsPaymentOrderConditions
        pretrialMediationTrack := f.caseAcceptedForTrackAssignment.and f.mediableBeforeHearing
        assignProcedureTrack := f.caseAcceptedForTrackAssignment
        clarifyIssuesViaExchange := f.caseAcceptedForTrackAssignment.and f.hearingRequired })
    (conclusion := "以案件已受理为共同前提，分别触发转入督促程序、庭前调解、繁简程序分流与庭前证据交换明确争议焦点。")

/-- 第136条全称四轨充要定理。 -/
theorem art136_pretrial_case_management_iff (f : Art136Facts) :
    ((art136Model.expected f).mayConvertToPaymentOrder = .established ↔
      f.caseAcceptedForTrackAssignment = .established ∧
      f.noDisputeAndMeetsPaymentOrderConditions = .established) ∧
    ((art136Model.expected f).mayConvertToPaymentOrder = .negated ↔
      f.caseAcceptedForTrackAssignment = .negated ∨
      f.noDisputeAndMeetsPaymentOrderConditions = .negated) ∧
    ((art136Model.expected f).pretrialMediationTrack = .established ↔
      f.caseAcceptedForTrackAssignment = .established ∧ f.mediableBeforeHearing = .established) ∧
    ((art136Model.expected f).pretrialMediationTrack = .negated ↔
      f.caseAcceptedForTrackAssignment = .negated ∨ f.mediableBeforeHearing = .negated) ∧
    ((art136Model.expected f).assignProcedureTrack = .established ↔
      f.caseAcceptedForTrackAssignment = .established) ∧
    ((art136Model.expected f).assignProcedureTrack = .negated ↔
      f.caseAcceptedForTrackAssignment = .negated) ∧
    ((art136Model.expected f).clarifyIssuesViaExchange = .established ↔
      f.caseAcceptedForTrackAssignment = .established ∧ f.hearingRequired = .established) ∧
    ((art136Model.expected f).clarifyIssuesViaExchange = .negated ↔
      f.caseAcceptedForTrackAssignment = .negated ∨ f.hearingRequired = .negated) := by
  simp only [art136Model, LegalModel.withExpected, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

end CnLaw.Semantics.Procedural.CivilProcedurePart1.OrdinaryTrialFilingAndPrep
