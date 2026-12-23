import CnLaw.Semantics.Procedural.CriminalProcedurePart2.Common

/-!
# 《中华人民共和国刑事诉讼法》提起公诉（第169–182条）

- 官方法源：《中华人民共和国刑事诉讼法》（2018年10月26日修正施行，`cn_09_001`）。
- 覆盖范围：第二编第三章提起公诉全部 14 条（第169–182条）。
- 建模要点：
  1. 第170条监委留置衔接拘留10日与特殊延长1–4日全称边界；
  2. 第172条审查起诉一个月/延长十五日、速裁十日/超一年延长至十五日精确公历与改变管辖重算；
  3. 第173、174、176条认罪认罚听取四项意见、具结书三项豁免及量刑建议移送；
  4. 第175条补充侦查精确一个月与二次上限及二次补侦后证据不足应当不起诉；
  5. 第177–182条法定/酌定不起诉、财物解除、公安复议复核、被害人及被不起诉人七日申诉与最高检核准特别不起诉/撤案。
-/

namespace CnLaw.Semantics.Procedural.CriminalProcedurePart2.PublicProsecution

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.TimePeriod CnLaw.LegalModel
open CnLaw.Semantics.Procedural.CriminalProcedurePart2.Common

/-! ## 第169条：公诉专属审查决定权 -/

/-- 第169条：凡需要提起公诉的案件，一律由人民检察院审查决定。 -/
@[legal_model] def art169ExclusiveProsecutionAuthority :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 169, "1"⟩, "凡需要提起公诉的案件，一律由人民检察院审查决定。"⟩
    "凡需要提起公诉的案件须由人民检察院审查决定，其他机关不得替代作出公诉审查决定。"
    "限公诉案件，不排斥第210条自诉案件程序。"
    (externalFacts := ["案件需要提起公诉、由人民检察院审查决定。"])
    (fun needsPublicProsecution decidedByProcuratorate =>
      needsPublicProsecution.and decidedByProcuratorate)

/-- 第169条全称充要刻画。 -/
theorem art169_exclusive_authority_iff (n d : FactStatus) :
    (art169ExclusiveProsecutionAuthority.expected n d = .established ↔
      n = .established ∧ d = .established) ∧
    (art169ExclusiveProsecutionAuthority.expected n d = .negated ↔
      n = .negated ∨ d = .negated) := by
  simp [art169ExclusiveProsecutionAuthority, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-! ## 第170条：监察机关移送起诉案件审查与留置衔接 -/

/-- 第170条监察机关移送起诉案件审查及留置衔接输入。 -/
@[legal_model] structure Art170SupervisoryTransferFacts where
  fromSupervisoryCommission : FactStatus
  needsSupplementaryVerification : FactStatus
  selfSupplementNecessary : FactStatus
  underLiuzhi : FactStatus
  specialCircumstance : FactStatus
  extraDays : Option Nat
  daysAfterDetention : Option Nat
  deriving DecidableEq, Repr

/-- 第170条五项输出：退回监委补查、必要时自行补侦、先行拘留且留置自动解除及期间不计入审查起诉、10日通常期合限、特殊延长1-4日合限。 -/
@[legal_auxiliary "第170条监委移送起诉审查与留置衔接五输出结构"]
structure Art170SupervisoryTransferOutcome where
  mustReturnToSupervisory : FactStatus
  maySelfSupplement : FactStatus
  mustPriorDetainReleaseLiuzhiAndExcludeClock : FactStatus
  withinRegular10Days : FactStatus
  withinSpecialExtendedWindow : FactStatus
  deriving DecidableEq, Repr

/-- 第170条第1、2款：监察机关移送案件退回补充调查、自行补侦、留置衔接先行拘留及10日（特殊延长1-4日）强制措施决定期限。 -/
@[legal_model] def art170SupervisoryTransfer :
    LegalModel (Art170SupervisoryTransferFacts → Art170SupervisoryTransferOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 170, "1"⟩, "人民检察院对于监察机关移送起诉的案件，依照本法和监察法的有关规定进行审查。人民检察院经审查，认为需要补充核实的，应当退回监察机关补充调查，必要时可以自行补充侦查。"⟩
    "监委移送案件需补充核实的应退回监委补充调查，必要时检察院可自行补侦；已采留置措施的须先行拘留（留置自动解除，决定强制措施期间不计入审查起诉期），并于拘留后10日内决定强制措施，特殊情况可延长1至4日。"
    "延长日数或拘留后经过日数缺省时保留未决状态。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 170, "2"⟩, "对于监察机关移送起诉的已采取留置措施的案件，人民检察院应当对犯罪嫌疑人先行拘留，留置措施自动解除。人民检察院应当在拘留后的十日以内作出是否逮捕、取保候审或者监视居住的决定。在特殊情况下，决定的时间可以延长一日至四日。人民检察院决定采取强制措施的期间不计入审查起诉期限。"⟩
        "第170条第2款留置衔接拘留、10日与1-4日延长及期间扣除规则。"])
    (externalFacts := ["监察机关移送起诉、需补充核实、自行补侦必要、已采取留置措施、特殊情况、延长日数、拘留后经过日数。"])
    (fun f =>
      let ret := f.fromSupervisoryCommission.and f.needsSupplementaryVerification
      let selfSup := ret.and f.selfSupplementNecessary
      let liuzhi := f.fromSupervisoryCommission.and f.underLiuzhi
      let reg10 := liuzhi.and (withinLimit 10 f.daysAfterDetention)
      let ext := liuzhi.and (f.specialCircumstance.and
        (match f.extraDays with
         | none => .undetermined
         | some e => (inClosedRange 1 4 (some e)).and (withinLimit (10 + e) f.daysAfterDetention)))
      ⟨ret, selfSup, liuzhi, reg10, ext⟩)

/-- 第170条全称充要刻画。 -/
theorem art170_supervisory_transfer_iff (f : Art170SupervisoryTransferFacts) :
    ((art170SupervisoryTransfer.expected f).mustReturnToSupervisory = .established ↔
      f.fromSupervisoryCommission = .established ∧ f.needsSupplementaryVerification = .established) ∧
    ((art170SupervisoryTransfer.expected f).mustReturnToSupervisory = .negated ↔
      f.fromSupervisoryCommission = .negated ∨ f.needsSupplementaryVerification = .negated) ∧
    ((art170SupervisoryTransfer.expected f).maySelfSupplement = .established ↔
      f.fromSupervisoryCommission = .established ∧ f.needsSupplementaryVerification = .established ∧
      f.selfSupplementNecessary = .established) ∧
    ((art170SupervisoryTransfer.expected f).maySelfSupplement = .negated ↔
      f.fromSupervisoryCommission = .negated ∨ f.needsSupplementaryVerification = .negated ∨
      f.selfSupplementNecessary = .negated) ∧
    ((art170SupervisoryTransfer.expected f).mustPriorDetainReleaseLiuzhiAndExcludeClock = .established ↔
      f.fromSupervisoryCommission = .established ∧ f.underLiuzhi = .established) ∧
    ((art170SupervisoryTransfer.expected f).mustPriorDetainReleaseLiuzhiAndExcludeClock = .negated ↔
      f.fromSupervisoryCommission = .negated ∨ f.underLiuzhi = .negated) ∧
    ((art170SupervisoryTransfer.expected f).withinRegular10Days = .established ↔
      f.fromSupervisoryCommission = .established ∧ f.underLiuzhi = .established ∧
      ∃ d, f.daysAfterDetention = some d ∧ d ≤ 10) ∧
    ((art170SupervisoryTransfer.expected f).withinRegular10Days = .negated ↔
      f.fromSupervisoryCommission = .negated ∨ f.underLiuzhi = .negated ∨
      ∃ d, f.daysAfterDetention = some d ∧ 10 < d) ∧
    ((art170SupervisoryTransfer.expected f).withinSpecialExtendedWindow = .established ↔
      f.fromSupervisoryCommission = .established ∧ f.underLiuzhi = .established ∧
      f.specialCircumstance = .established ∧
      ∃ e, f.extraDays = some e ∧ 1 ≤ e ∧ e ≤ 4 ∧ ∃ d, f.daysAfterDetention = some d ∧ d ≤ 10 + e) ∧
    ((art170SupervisoryTransfer.expected f).withinSpecialExtendedWindow = .negated ↔
      f.fromSupervisoryCommission = .negated ∨ f.underLiuzhi = .negated ∨
      f.specialCircumstance = .negated ∨
      ∃ e, f.extraDays = some e ∧
        ((e < 1 ∨ 4 < e) ∨ ∃ d, f.daysAfterDetention = some d ∧ 10 + e < d)) := by
  cases he : f.extraDays with
  | none =>
    simp [art170SupervisoryTransfer, he, FactStatus.and_eq_established_iff, and_eq_negated_iff,
      withinLimit_eq_established_iff, withinLimit_eq_negated_iff, and_assoc, or_assoc]
  | some e =>
    simp [art170SupervisoryTransfer, he, FactStatus.and_eq_established_iff, and_eq_negated_iff,
      withinLimit_eq_established_iff, withinLimit_eq_negated_iff,
      inClosedRange_eq_established_iff, inClosedRange_eq_negated_iff, and_assoc, or_assoc]

/-! ## 第171条：审查起诉必须查明的五项事项 -/

/-- 第171条明列的审查起诉必须查明的五项内容。 -/
@[legal_model, legal_non_action] inductive Art171ReviewItem where
  | factsEvidenceAndCharge
  | omittedCrimesOrPerpetrators
  | noCriminalLiabilityCheck
  | attachedCivilAction
  | legalityOfInvestigation
  deriving DecidableEq, Repr

/-- 第171条审查必查五项清单。 -/
@[legal_model] def art171ReviewItems : LegalModel (List Art171ReviewItem) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 171, "1"⟩, "人民检察院审查案件的时候，必须查明："⟩
    "人民检察院审查起诉必须逐项查明五项法定内容，缺一不可。"
    "各项是否查明作为独立三态输入，合取全部五项。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 171, "1.1"⟩, "（一）犯罪事实、情节是否清楚，证据是否确实、充分，犯罪性质和罪名的认定是否正确；"⟩ "第一项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 171, "1.2"⟩, "（二）有无遗漏罪行和其他应当追究刑事责任的人；"⟩ "第二项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 171, "1.3"⟩, "（三）是否属于不应追究刑事责任的；"⟩ "第三项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 171, "1.4"⟩, "（四）有无附带民事诉讼；"⟩ "第四项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 171, "1.5"⟩, "（五）侦查活动是否合法。"⟩ "第五项。"])
    [.factsEvidenceAndCharge, .omittedCrimesOrPerpetrators, .noCriminalLiabilityCheck,
     .attachedCivilAction, .legalityOfInvestigation]

/-- 第171条审查必查五项词项映射。 -/
@[legal_model] def art171ReviewItemTerms :
    LegalModel.EnumerationMapping art171ReviewItems :=
  art171ReviewItems.mapAtoms [
    ("犯罪事实、情节是否清楚，证据是否确实、充分，犯罪性质和罪名的认定是否正确", .factsEvidenceAndCharge),
    ("有无遗漏罪行和其他应当追究刑事责任的人", .omittedCrimesOrPerpetrators),
    ("是否属于不应追究刑事责任的", .noCriminalLiabilityCheck),
    ("有无附带民事诉讼", .attachedCivilAction),
    ("侦查活动是否合法", .legalityOfInvestigation)
  ]

/-- 第171条：全部五项必查内容是否均已查明。 -/
@[legal_model] def art171MandatoryReviewComplete :
    LegalModel ((Art171ReviewItem → FactStatus) → FactStatus) :=
  LegalModel.literal
    art171ReviewItems.reading.source
    "五项法定审查事项全部查明时审查完备，任一项未查明即构成否定，任一项待证且其余未否定时保留未决。"
    "核验审查完备性，不替代具体实体起诉或不起诉判断。"
    (externalFacts := ["五项审查内容各自是否已经查明。"])
    (fun verified => FactStatus.all (art171ReviewItems.expected.map verified))

/-- 第171条全称充要刻画。 -/
theorem art171_mandatory_review_iff (v : Art171ReviewItem → FactStatus) :
    (art171MandatoryReviewComplete.expected v = .established ↔
      v .factsEvidenceAndCharge = .established ∧
      v .omittedCrimesOrPerpetrators = .established ∧
      v .noCriminalLiabilityCheck = .established ∧
      v .attachedCivilAction = .established ∧
      v .legalityOfInvestigation = .established) ∧
    (art171MandatoryReviewComplete.expected v = .negated ↔
      v .factsEvidenceAndCharge = .negated ∨
      v .omittedCrimesOrPerpetrators = .negated ∨
      v .noCriminalLiabilityCheck = .negated ∨
      v .attachedCivilAction = .negated ∨
      v .legalityOfInvestigation = .negated) := by
  simp [art171MandatoryReviewComplete, art171ReviewItems, FactStatus.all,
    FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-! ## 第172条：审查起诉期限与改变管辖重算 -/

/-- 第172条审查起诉期限计算输入（复用 `TimePeriod` 精确一个月、十五日与十日计算）。 -/
@[legal_model] structure Art172ReviewDeadlineFacts where
  receiptDate : Ymd
  decisionDate : Ymd
  majorOrComplex : FactStatus
  pleaLeniency : FactStatus
  eligibleForExpedited : FactStatus
  possibleImprisonmentOverOneYear : FactStatus
  jurisdictionChanged : FactStatus
  startRule : StartRule := .excludeStartDay
  policy : HolidayPolicy := .noRollover
  schedule : DaySchedule := calendarOnlySchedule

/-- 第172条五项输出：一般一个月合限、重大复杂延十五日合限、速裁十日合限、速裁超一年延至十五日合限、改变管辖自收到日重算。 -/
@[legal_auxiliary "第172条审查起诉期限五输出结构"]
structure Art172ReviewDeadlineOutcome where
  withinGeneralOneMonth : FactStatus
  withinMajorComplexExtended : FactStatus
  withinExpeditedTenDays : FactStatus
  withinExpeditedOverOneYearFifteenDays : FactStatus
  recalculatedFromNewJurisdictionReceipt : FactStatus
  deriving DecidableEq, Repr

/-- 计算“一个月再延长十五日”的精确公历届满日。 -/
@[legal_auxiliary "第172条一般一个月基础上顺延十五日的精确公历到期日计算"]
def oneMonthPlusFifteenDaysEnd (startDate : Ymd)
    (rule : StartRule := .excludeStartDay)
    (policy : HolidayPolicy := .noRollover)
    (sched : DaySchedule := calendarOnlySchedule) : TimeOutcome Ymd :=
  match exactPeriodEnd startDate (.months 1) rule .noRollover sched with
  | .determined m1 => exactPeriodEnd m1 (.days 15) .excludeStartDay policy sched
  | .unknown r => .unknown r

/-- 第172条第1、2款：审查起诉一般一个月（重大复杂可延十五日）、认罪认罚符合速裁十日（可能判超一年有期徒刑可延至十五日）及改变管辖重算。 -/
@[legal_model] def art172ProsecutionDeadlines :
    LegalModel (Art172ReviewDeadlineFacts → Art172ReviewDeadlineOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 172, "1"⟩, "人民检察院对于监察机关、公安机关移送起诉的案件，应当在一个月以内作出决定，重大、复杂的案件，可以延长十五日；犯罪嫌疑人认罪认罚，符合速裁程序适用条件的，应当在十日以内作出决定，对可能判处的有期徒刑超过一年的，可以延长至十五日。"⟩
    "一般审查起诉期为精确公历一个月，重大复杂案件可在精确一个月基础上延长15日；认罪认罚且符合速裁程序条件的为10日，可能判处有期徒刑超过1年的可延至15日；改变管辖自改变后检察院收到案件之日起重算。"
    "各分档独立输出，不以普通档掩盖速裁特别档要求。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 172, "2"⟩, "人民检察院审查起诉的案件，改变管辖的，从改变后的人民检察院收到案件之日起计算审查起诉期限。"⟩
        "第172条第2款改变管辖重算审查起诉期限规则。"])
    (externalFacts := ["收案日（或改变管辖后收案日）、决定日、重大复杂、认罪认罚、符合速裁条件、可能判处有期徒刑超过一年、发生改变管辖。"])
    (fun f =>
      let m1Ok := withinCalendarPeriod f.receiptDate f.decisionDate (.months 1) f.startRule f.policy f.schedule
      let extWindow : FactStatus :=
        match oneMonthPlusFifteenDaysEnd f.receiptDate f.startRule f.policy f.schedule with
        | .determined endDay =>
          match ymdLe? f.receiptDate f.decisionDate, ymdLe? f.decisionDate endDay with
          | some true, some ok => FactStatus.ofBool ok
          | _, _ => .undetermined
        | .unknown _ => .undetermined
      let mcOk := f.majorOrComplex.and extWindow
      let expBase := f.pleaLeniency.and f.eligibleForExpedited
      let exp10 := expBase.and (withinCalendarPeriod f.receiptDate f.decisionDate (.days 10) f.startRule f.policy f.schedule)
      let exp15 := (expBase.and f.possibleImprisonmentOverOneYear).and
        (withinCalendarPeriod f.receiptDate f.decisionDate (.days 15) f.startRule f.policy f.schedule)
      ⟨m1Ok, mcOk, exp10, exp15, f.jurisdictionChanged⟩)

/-- 第172条精确公历闰月与“一个月+15日”边界验证：2024-01-31 收案，一个月精确届满 2024-02-29（03-01 否定），
重大复杂再延 15 日届满 2024-03-15（03-16 否定）；2024-03-01 收案速裁 10 日届满 03-11，超一年 15 日届满 03-16。 -/
theorem art172_calendar_leap_and_extension :
    (art172ProsecutionDeadlines.expected
      { receiptDate := ⟨2024, 1, 31⟩, decisionDate := ⟨2024, 2, 29⟩,
        majorOrComplex := .established, pleaLeniency := .negated,
        eligibleForExpedited := .negated, possibleImprisonmentOverOneYear := .negated,
        jurisdictionChanged := .negated }).withinGeneralOneMonth = .established ∧
    (art172ProsecutionDeadlines.expected
      { receiptDate := ⟨2024, 1, 31⟩, decisionDate := ⟨2024, 3, 1⟩,
        majorOrComplex := .established, pleaLeniency := .negated,
        eligibleForExpedited := .negated, possibleImprisonmentOverOneYear := .negated,
        jurisdictionChanged := .negated }).withinGeneralOneMonth = .negated ∧
    (art172ProsecutionDeadlines.expected
      { receiptDate := ⟨2024, 1, 31⟩, decisionDate := ⟨2024, 3, 15⟩,
        majorOrComplex := .established, pleaLeniency := .negated,
        eligibleForExpedited := .negated, possibleImprisonmentOverOneYear := .negated,
        jurisdictionChanged := .negated }).withinMajorComplexExtended = .established ∧
    (art172ProsecutionDeadlines.expected
      { receiptDate := ⟨2024, 1, 31⟩, decisionDate := ⟨2024, 3, 16⟩,
        majorOrComplex := .established, pleaLeniency := .negated,
        eligibleForExpedited := .negated, possibleImprisonmentOverOneYear := .negated,
        jurisdictionChanged := .negated }).withinMajorComplexExtended = .negated ∧
    (art172ProsecutionDeadlines.expected
      { receiptDate := ⟨2024, 3, 1⟩, decisionDate := ⟨2024, 3, 11⟩,
        majorOrComplex := .negated, pleaLeniency := .established,
        eligibleForExpedited := .established, possibleImprisonmentOverOneYear := .established,
        jurisdictionChanged := .negated }).withinExpeditedTenDays = .established ∧
    (art172ProsecutionDeadlines.expected
      { receiptDate := ⟨2024, 3, 1⟩, decisionDate := ⟨2024, 3, 16⟩,
        majorOrComplex := .negated, pleaLeniency := .established,
        eligibleForExpedited := .established, possibleImprisonmentOverOneYear := .established,
        jurisdictionChanged := .negated }).withinExpeditedOverOneYearFifteenDays = .established := by
  decide

/-- 第172条全称充要刻画（锁定全部五项输出成立与否定双向条件）。 -/
theorem art172_prosecution_deadlines_iff (f : Art172ReviewDeadlineFacts) :
    ((art172ProsecutionDeadlines.expected f).withinGeneralOneMonth = .established ↔
      ∃ endDay,
        exactPeriodEnd f.receiptDate (.months 1) f.startRule f.policy f.schedule = .determined endDay ∧
        f.receiptDate.valid = true ∧ f.decisionDate.valid = true ∧ endDay.valid = true ∧
        f.receiptDate.toOrdinal ≤ f.decisionDate.toOrdinal ∧ f.decisionDate.toOrdinal ≤ endDay.toOrdinal) ∧
    ((art172ProsecutionDeadlines.expected f).withinGeneralOneMonth = .negated ↔
      ∃ endDay,
        exactPeriodEnd f.receiptDate (.months 1) f.startRule f.policy f.schedule = .determined endDay ∧
        f.receiptDate.valid = true ∧ f.decisionDate.valid = true ∧ endDay.valid = true ∧
        f.receiptDate.toOrdinal ≤ f.decisionDate.toOrdinal ∧ endDay.toOrdinal < f.decisionDate.toOrdinal) ∧
    ((art172ProsecutionDeadlines.expected f).withinExpeditedTenDays = .established ↔
      f.pleaLeniency = .established ∧ f.eligibleForExpedited = .established ∧
      ∃ endDay,
        exactPeriodEnd f.receiptDate (.days 10) f.startRule f.policy f.schedule = .determined endDay ∧
        f.receiptDate.valid = true ∧ f.decisionDate.valid = true ∧ endDay.valid = true ∧
        f.receiptDate.toOrdinal ≤ f.decisionDate.toOrdinal ∧ f.decisionDate.toOrdinal ≤ endDay.toOrdinal) ∧
    ((art172ProsecutionDeadlines.expected f).withinExpeditedTenDays = .negated ↔
      f.pleaLeniency = .negated ∨ f.eligibleForExpedited = .negated ∨
      ∃ endDay,
        exactPeriodEnd f.receiptDate (.days 10) f.startRule f.policy f.schedule = .determined endDay ∧
        f.receiptDate.valid = true ∧ f.decisionDate.valid = true ∧ endDay.valid = true ∧
        f.receiptDate.toOrdinal ≤ f.decisionDate.toOrdinal ∧ endDay.toOrdinal < f.decisionDate.toOrdinal) ∧
    ((art172ProsecutionDeadlines.expected f).withinExpeditedOverOneYearFifteenDays = .established ↔
      f.pleaLeniency = .established ∧ f.eligibleForExpedited = .established ∧
      f.possibleImprisonmentOverOneYear = .established ∧
      ∃ endDay,
        exactPeriodEnd f.receiptDate (.days 15) f.startRule f.policy f.schedule = .determined endDay ∧
        f.receiptDate.valid = true ∧ f.decisionDate.valid = true ∧ endDay.valid = true ∧
        f.receiptDate.toOrdinal ≤ f.decisionDate.toOrdinal ∧ f.decisionDate.toOrdinal ≤ endDay.toOrdinal) ∧
    ((art172ProsecutionDeadlines.expected f).withinExpeditedOverOneYearFifteenDays = .negated ↔
      f.pleaLeniency = .negated ∨ f.eligibleForExpedited = .negated ∨
      f.possibleImprisonmentOverOneYear = .negated ∨
      ∃ endDay,
        exactPeriodEnd f.receiptDate (.days 15) f.startRule f.policy f.schedule = .determined endDay ∧
        f.receiptDate.valid = true ∧ f.decisionDate.valid = true ∧ endDay.valid = true ∧
        f.receiptDate.toOrdinal ≤ f.decisionDate.toOrdinal ∧ endDay.toOrdinal < f.decisionDate.toOrdinal) ∧
    ((art172ProsecutionDeadlines.expected f).recalculatedFromNewJurisdictionReceipt = .established ↔
      f.jurisdictionChanged = .established) ∧
    ((art172ProsecutionDeadlines.expected f).recalculatedFromNewJurisdictionReceipt = .negated ↔
      f.jurisdictionChanged = .negated) := by
  simp [art172ProsecutionDeadlines, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    withinCalendarPeriod_eq_established_iff, withinCalendarPeriod_eq_negated_iff,
    and_assoc, or_assoc]

/-- 第172条重大复杂延长十五日分支全称充要刻画。 -/
theorem art172_major_complex_extension_iff (f : Art172ReviewDeadlineFacts) :
    ((art172ProsecutionDeadlines.expected f).withinMajorComplexExtended = .established ↔
      f.majorOrComplex = .established ∧
      ∃ endDay,
        oneMonthPlusFifteenDaysEnd f.receiptDate f.startRule f.policy f.schedule = .determined endDay ∧
        f.receiptDate.valid = true ∧ f.decisionDate.valid = true ∧ endDay.valid = true ∧
        f.receiptDate.toOrdinal ≤ f.decisionDate.toOrdinal ∧ f.decisionDate.toOrdinal ≤ endDay.toOrdinal) ∧
    ((art172ProsecutionDeadlines.expected f).withinMajorComplexExtended = .negated ↔
      f.majorOrComplex = .negated ∨
      ∃ endDay,
        oneMonthPlusFifteenDaysEnd f.receiptDate f.startRule f.policy f.schedule = .determined endDay ∧
        f.receiptDate.valid = true ∧ f.decisionDate.valid = true ∧ endDay.valid = true ∧
        f.receiptDate.toOrdinal ≤ f.decisionDate.toOrdinal ∧ endDay.toOrdinal < f.decisionDate.toOrdinal) := by
  unfold art172ProsecutionDeadlines
  simp only [literal_expected, FactStatus.and_eq_established_iff, and_eq_negated_iff]
  unfold ymdLe?
  cases hEnd : oneMonthPlusFifteenDaysEnd f.receiptDate f.startRule f.policy f.schedule with
  | unknown _ => simp
  | determined endDay =>
    by_cases hs : f.receiptDate.valid = true <;>
    by_cases ha : f.decisionDate.valid = true <;>
    by_cases he : endDay.valid = true
    · by_cases h1 : f.receiptDate.toOrdinal ≤ f.decisionDate.toOrdinal
      · by_cases h2 : f.decisionDate.toOrdinal ≤ endDay.toOrdinal
        · have h2' : ¬ endDay.toOrdinal < f.decisionDate.toOrdinal := Nat.not_lt.mpr h2
          simp [hs, ha, he, h1, h2, h2', FactStatus.ofBool]
        · have h2' : endDay.toOrdinal < f.decisionDate.toOrdinal := Nat.lt_of_not_le h2
          simp [hs, ha, he, h1, h2, h2', FactStatus.ofBool]
      · simp [hs, ha, he, h1]
    · simp [hs, ha, he]
    · simp [hs, ha, he]
    · simp [hs, ha, he]
    · simp [hs, ha, he]
    · simp [hs, ha, he]
    · simp [hs, ha, he]
    · simp [hs, ha, he]

/-! ## 第173条：讯问、听取意见与认罪认罚值班律师保障 -/

/-- 第173条第2款明列的认罪认罚须听取意见的四项事项。 -/
@[legal_model, legal_non_action] inductive Art173PleaHearingMatter where
  | factsChargeAndLaw
  | leniencyRecommendation
  | trialProcedureSelection
  | otherNecessaryMatters
  deriving DecidableEq, Repr

/-- 第173条第2款认罪认罚听取意见事项清单。 -/
@[legal_model] def art173PleaHearingMatters : LegalModel (List Art173PleaHearingMatter) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 173, "2"⟩, "犯罪嫌疑人认罪认罚的，人民检察院应当告知其享有的诉讼权利和认罪认罚的法律规定，听取犯罪嫌疑人、辩护人或者值班律师、被害人及其诉讼代理人对下列事项的意见，并记录在案："⟩
    "认罪认罚案件须就四项明列事项听取各方意见并记录在案。"
    "具体案件是否涉及被害人等依外部事实分别核定。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 173, "2.1"⟩, "（一）涉嫌的犯罪事实、罪名及适用的法律规定；"⟩ "第一项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 173, "2.2"⟩, "（二）从轻、减轻或者免除处罚等从宽处罚的建议；"⟩ "第二项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 173, "2.3"⟩, "（三）认罪认罚后案件审理适用的程序；"⟩ "第三项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 173, "2.4"⟩, "（四）其他需要听取意见的事项。"⟩ "第四项。"])
    [.factsChargeAndLaw, .leniencyRecommendation, .trialProcedureSelection, .otherNecessaryMatters]

/-- 第173条第2款四项事项词项映射。 -/
@[legal_model] def art173PleaHearingMatterTerms :
    LegalModel.EnumerationMapping art173PleaHearingMatters :=
  art173PleaHearingMatters.mapAtoms [
    ("涉嫌的犯罪事实、罪名及适用的法律规定", .factsChargeAndLaw),
    ("从轻、减轻或者免除处罚等从宽处罚的建议", .leniencyRecommendation),
    ("认罪认罚后案件审理适用的程序", .trialProcedureSelection),
    ("其他需要听取意见的事项", .otherNecessaryMatters)
  ]

/-- 第173条审查起诉讯问听取意见与值班律师便利输入。 -/
@[legal_model] structure Art173HearingFacts where
  interrogatedSuspect : FactStatus
  heardCounselAndVictimRecorded : FactStatus
  writtenOpinionSubmitted : FactStatus
  suspectPleaLeniency : FactStatus
  rightsAndRulesNotified : FactStatus
  pleaMatterHeard : Art173PleaHearingMatter → FactStatus
  hearingDutyLawyer : FactStatus

/-- 第173条四项输出：一般听取程序合规、书面意见附卷、认罪认罚告知与四项听取完备、提前为值班律师提供了解案情便利。 -/
@[legal_auxiliary "第173条听取意见与值班律师便利四输出结构"]
structure Art173HearingOutcome where
  generalHearingCompliant : FactStatus
  mustAttachWrittenOpinion : FactStatus
  pleaHearingCompliant : FactStatus
  mustProvideAdvanceDutyLawyerAccess : FactStatus
  deriving DecidableEq, Repr

/-- 第173条第1–3款：审查起诉讯问、听取各方意见与记录附卷、认罪认罚四项听取及值班律师提前阅卷便利。 -/
@[legal_model] def art173HearingAndDutyLawyer :
    LegalModel (Art173HearingFacts → Art173HearingOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 173, "1"⟩, "人民检察院审查案件，应当讯问犯罪嫌疑人，听取辩护人或者值班律师、被害人及其诉讼代理人的意见，并记录在案。辩护人或者值班律师、被害人及其诉讼代理人提出书面意见的，应当附卷。"⟩
    "一般审查须讯问嫌疑人并听取辩护人/值班律师及被害人方意见记录在案，书面意见须附卷；认罪认罚须告知权利规则并就四项事项听取意见；凡听取值班律师意见均须提前提供必要便利。"
    "三款义务分别建模输出，防止以一般讯问替代认罪认罚告知或值班律师提前便利。"
    (supporting := [
      .related art173PleaHearingMatters.reading.source "第173条第2款认罪认罚告知与四项听取义务。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 173, "3"⟩, "人民检察院依照前两款规定听取值班律师意见的，应当提前为值班律师了解案件有关情况提供必要的便利。"⟩
        "第173条第3款值班律师提前了解案情便利义务。"])
    (externalFacts := ["讯问嫌疑人、听取意见并记录、提交书面意见、认罪认罚、告知权利与规则、四项意见听取、听取值班律师意见。"])
    (fun f =>
      let gen := f.interrogatedSuspect.and f.heardCounselAndVictimRecorded
      let pleaAll := FactStatus.all (art173PleaHearingMatters.expected.map f.pleaMatterHeard)
      let pleaOk := f.suspectPleaLeniency.and (f.rightsAndRulesNotified.and pleaAll)
      ⟨gen, f.writtenOpinionSubmitted, pleaOk, f.hearingDutyLawyer⟩)

/-- 第173条全称充要刻画。 -/
theorem art173_hearing_and_duty_lawyer_iff (f : Art173HearingFacts) :
    ((art173HearingAndDutyLawyer.expected f).generalHearingCompliant = .established ↔
      f.interrogatedSuspect = .established ∧ f.heardCounselAndVictimRecorded = .established) ∧
    ((art173HearingAndDutyLawyer.expected f).generalHearingCompliant = .negated ↔
      f.interrogatedSuspect = .negated ∨ f.heardCounselAndVictimRecorded = .negated) ∧
    ((art173HearingAndDutyLawyer.expected f).mustAttachWrittenOpinion = .established ↔
      f.writtenOpinionSubmitted = .established) ∧
    ((art173HearingAndDutyLawyer.expected f).mustAttachWrittenOpinion = .negated ↔
      f.writtenOpinionSubmitted = .negated) ∧
    ((art173HearingAndDutyLawyer.expected f).pleaHearingCompliant = .established ↔
      f.suspectPleaLeniency = .established ∧ f.rightsAndRulesNotified = .established ∧
      f.pleaMatterHeard .factsChargeAndLaw = .established ∧
      f.pleaMatterHeard .leniencyRecommendation = .established ∧
      f.pleaMatterHeard .trialProcedureSelection = .established ∧
      f.pleaMatterHeard .otherNecessaryMatters = .established) ∧
    ((art173HearingAndDutyLawyer.expected f).pleaHearingCompliant = .negated ↔
      f.suspectPleaLeniency = .negated ∨ f.rightsAndRulesNotified = .negated ∨
      f.pleaMatterHeard .factsChargeAndLaw = .negated ∨
      f.pleaMatterHeard .leniencyRecommendation = .negated ∨
      f.pleaMatterHeard .trialProcedureSelection = .negated ∨
      f.pleaMatterHeard .otherNecessaryMatters = .negated) ∧
    ((art173HearingAndDutyLawyer.expected f).mustProvideAdvanceDutyLawyerAccess = .established ↔
      f.hearingDutyLawyer = .established) ∧
    ((art173HearingAndDutyLawyer.expected f).mustProvideAdvanceDutyLawyerAccess = .negated ↔
      f.hearingDutyLawyer = .negated) := by
  simp [art173HearingAndDutyLawyer, art173PleaHearingMatters, FactStatus.all,
    FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-! ## 第174条：认罪认罚具结书签署与三项豁免情形 -/

/-- 第174条第2款明列的不需要签署认罪认罚具结书的三项情形。 -/
@[legal_model, legal_non_action] inductive Art174RecognizanceExemption where
  | blindDeafMuteOrPartialMentalCapacity
  | minorGuardianOrDefenseObjects
  | otherExemptCircumstance
  deriving DecidableEq, Repr

/-- 第174条第2款具结书豁免情形清单。 -/
@[legal_model] def art174RecognizanceExemptions : LegalModel (List Art174RecognizanceExemption) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 174, "2"⟩, "犯罪嫌疑人认罪认罚，有下列情形之一的，不需要签署认罪认罚具结书："⟩
    "存在盲聋哑人或限制刑事责任能力精神病人、未成年人法定代理人或辩护人有异议、或其他法定豁免情形之一时，不需要签署认罪认罚具结书。"
    "豁免不自动否定从宽评价，但排除强制签署具结书义务。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 174, "2.1"⟩, "（一）犯罪嫌疑人是盲、聋、哑人，或者是尚未完全丧失辨认或者控制自己行为能力的精神病人的；"⟩ "第一项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 174, "2.2"⟩, "（二）未成年犯罪嫌疑人的法定代理人、辩护人对未成年人认罪认罚有异议的；"⟩ "第二项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 174, "2.3"⟩, "（三）其他不需要签署认罪认罚具结书的情形。"⟩ "第三项。"])
    [.blindDeafMuteOrPartialMentalCapacity, .minorGuardianOrDefenseObjects, .otherExemptCircumstance]

/-- 第174条第2款豁免情形词项映射。 -/
@[legal_model] def art174RecognizanceExemptionTerms :
    LegalModel.EnumerationMapping art174RecognizanceExemptions :=
  art174RecognizanceExemptions.mapAtoms [
    ("犯罪嫌疑人是盲、聋、哑人，或者是尚未完全丧失辨认或者控制自己行为能力的精神病人的", .blindDeafMuteOrPartialMentalCapacity),
    ("未成年犯罪嫌疑人的法定代理人、辩护人对未成年人认罪认罚有异议的", .minorGuardianOrDefenseObjects),
    ("其他不需要签署认罪认罚具结书的情形", .otherExemptCircumstance)
  ]

/-- 第174条具结书签署与豁免输入。 -/
@[legal_model] structure Art174RecognizanceFacts where
  voluntaryConfession : FactStatus
  agreesSentencingAndProcedure : FactStatus
  defenseOrDutyLawyerPresent : FactStatus
  exemptionHolds : Art174RecognizanceExemption → FactStatus

/-- 第174条三项输出：触发豁免不需签署、需签署具结书、签署时辩护人或值班律师在场程序合规。 -/
@[legal_auxiliary "第174条具结书签署与豁免三输出结构"]
structure Art174RecognizanceOutcome where
  exemptFromSigning : FactStatus
  signingRequired : FactStatus
  signingWithCounselPresentCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第174条第1、2款：自愿认罪且同意量刑建议与程序适用时，无豁免情形须在辩护人或值班律师在场下签署具结书。 -/
@[legal_model] def art174RecognizanceSigning :
    LegalModel (Art174RecognizanceFacts → Art174RecognizanceOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 174, "1"⟩, "犯罪嫌疑人自愿认罪，同意量刑建议和程序适用的，应当在辩护人或者值班律师在场的情况下签署认罪认罚具结书。"⟩
    "任一豁免事由成立即免除具结书签署；仅当三项豁免全部否定且自愿认罪并同意量刑与程序适用时，方触发具结书签署及律师在场义务。"
    "保持三态：若豁免情形待证，则不强行判定必须签署。"
    (supporting := [.related art174RecognizanceExemptions.reading.source "第174条第2款三项豁免情形。"])
    (externalFacts := ["自愿认罪、同意量刑建议与程序适用、辩护人或值班律师在场、三项豁免情形。"])
    (fun f =>
      let exempt := anyStatus (art174RecognizanceExemptions.expected.map f.exemptionHolds)
      let base := f.voluntaryConfession.and f.agreesSentencingAndProcedure
      let req := base.and exempt.not
      ⟨exempt, req, req.and f.defenseOrDutyLawyerPresent⟩)

/-- 第174条全称充要刻画。 -/
theorem art174_recognizance_signing_iff (f : Art174RecognizanceFacts) :
    ((art174RecognizanceSigning.expected f).exemptFromSigning = .established ↔
      f.exemptionHolds .blindDeafMuteOrPartialMentalCapacity = .established ∨
      f.exemptionHolds .minorGuardianOrDefenseObjects = .established ∨
      f.exemptionHolds .otherExemptCircumstance = .established) ∧
    ((art174RecognizanceSigning.expected f).exemptFromSigning = .negated ↔
      f.exemptionHolds .blindDeafMuteOrPartialMentalCapacity = .negated ∧
      f.exemptionHolds .minorGuardianOrDefenseObjects = .negated ∧
      f.exemptionHolds .otherExemptCircumstance = .negated) ∧
    ((art174RecognizanceSigning.expected f).signingRequired = .established ↔
      f.voluntaryConfession = .established ∧ f.agreesSentencingAndProcedure = .established ∧
      f.exemptionHolds .blindDeafMuteOrPartialMentalCapacity = .negated ∧
      f.exemptionHolds .minorGuardianOrDefenseObjects = .negated ∧
      f.exemptionHolds .otherExemptCircumstance = .negated) ∧
    ((art174RecognizanceSigning.expected f).signingRequired = .negated ↔
      f.voluntaryConfession = .negated ∨ f.agreesSentencingAndProcedure = .negated ∨
      f.exemptionHolds .blindDeafMuteOrPartialMentalCapacity = .established ∨
      f.exemptionHolds .minorGuardianOrDefenseObjects = .established ∨
      f.exemptionHolds .otherExemptCircumstance = .established) ∧
    ((art174RecognizanceSigning.expected f).signingWithCounselPresentCompliant = .established ↔
      f.voluntaryConfession = .established ∧ f.agreesSentencingAndProcedure = .established ∧
      f.exemptionHolds .blindDeafMuteOrPartialMentalCapacity = .negated ∧
      f.exemptionHolds .minorGuardianOrDefenseObjects = .negated ∧
      f.exemptionHolds .otherExemptCircumstance = .negated ∧
      f.defenseOrDutyLawyerPresent = .established) ∧
    ((art174RecognizanceSigning.expected f).signingWithCounselPresentCompliant = .negated ↔
      f.voluntaryConfession = .negated ∨ f.agreesSentencingAndProcedure = .negated ∨
      f.exemptionHolds .blindDeafMuteOrPartialMentalCapacity = .established ∨
      f.exemptionHolds .minorGuardianOrDefenseObjects = .established ∨
      f.exemptionHolds .otherExemptCircumstance = .established ∨
      f.defenseOrDutyLawyerPresent = .negated) := by
  simp [art174RecognizanceSigning, art174RecognizanceExemptions, anyStatus,
    FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff, and_assoc, or_assoc]

/-! ## 第175条：补充侦查（一个月、二次上限）与证据不足不起诉 -/

/-- 第175条补充侦查与证据不足不起诉输入。 -/
@[legal_model] structure Art175SupplementaryFacts where
  suspectedArt56IllegalEvidence : FactStatus
  needsSupplementaryInvestigation : FactStatus
  supplementStartDate : Ymd
  supplementEndDate : Ymd
  supplementRoundCount : Option Nat
  stillInsufficientAfterTwoRounds : FactStatus
  startRule : StartRule := .excludeStartDay
  policy : HolidayPolicy := .noRollover
  schedule : DaySchedule := calendarOnlySchedule

/-- 第175条五项输出：要求合法性说明、可退回/自行补侦、单次一个月内合限、不超过二次上限、二次补侦仍证据不足应当不起诉。 -/
@[legal_auxiliary "第175条补充侦查与证据不足不起诉五输出结构"]
structure Art175SupplementaryOutcome where
  mayRequestLegalityExplanation : FactStatus
  mayOrderOrConductSupplement : FactStatus
  withinOneMonthPerRound : FactStatus
  withinTwoRoundsCap : FactStatus
  mustNonProsecuteInsufficientEvidence : FactStatus
  deriving DecidableEq, Repr

/-- 第175条第1–4款：非法取证说明请求、退回或自行补侦、精确一个月期限、二次为限及二次后仍证据不足应当不起诉。 -/
@[legal_model] def art175SupplementaryInvestigation :
    LegalModel (Art175SupplementaryFacts → Art175SupplementaryOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 175, "3"⟩, "对于补充侦查的案件，应当在一个月以内补充侦查完毕。补充侦查以二次为限。补充侦查完毕移送人民检察院后，人民检察院重新计算审查起诉期限。"⟩
    "单次补充侦查严格采用精确公历一个月（`PeriodSpec.months 1`），累计以二次为限；完成二次补充侦查仍认为证据不足、不符合起诉条件的，人民检察院应当作出不起诉决定。"
    "整合核验第175条四款；第3款补侦完毕移送后重算审查起诉期衔接第172条。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 175, "1"⟩, "人民检察院审查案件，可以要求公安机关提供法庭审判所必需的证据材料；认为可能存在本法第五十六条规定的以非法方法收集证据情形的，可以要求其对证据收集的合法性作出说明。"⟩
        "第175条第1款要求提供证据及说明取证合法性。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 175, "2"⟩, "人民检察院审查案件，对于需要补充侦查的，可以退回公安机关补充侦查，也可以自行侦查。"⟩
        "第175条第2款退回或自行补侦。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 175, "4"⟩, "对于二次补充侦查的案件，人民检察院仍然认为证据不足，不符合起诉条件的，应当作出不起诉的决定。"⟩
        "第175条第4款二次补侦后证据不足应当不起诉。"])
    (externalFacts := ["疑似第56条非法取证、需要补充侦查、补侦起止日期、累计补侦次数、二次补侦后仍证据不足不符合起诉条件。"])
    (fun f =>
      let m1 := withinCalendarPeriod f.supplementStartDate f.supplementEndDate (.months 1) f.startRule f.policy f.schedule
      let cap2 := withinLimit 2 f.supplementRoundCount
      let atTwo := atLeast 2 f.supplementRoundCount
      let mustNP := atTwo.and f.stillInsufficientAfterTwoRounds
      ⟨f.suspectedArt56IllegalEvidence, f.needsSupplementaryInvestigation, m1, cap2, mustNP⟩)

/-- 第175条全称充要刻画。 -/
theorem art175_supplementary_investigation_iff (f : Art175SupplementaryFacts) :
    ((art175SupplementaryInvestigation.expected f).mayRequestLegalityExplanation = .established ↔
      f.suspectedArt56IllegalEvidence = .established) ∧
    ((art175SupplementaryInvestigation.expected f).mayRequestLegalityExplanation = .negated ↔
      f.suspectedArt56IllegalEvidence = .negated) ∧
    ((art175SupplementaryInvestigation.expected f).mayOrderOrConductSupplement = .established ↔
      f.needsSupplementaryInvestigation = .established) ∧
    ((art175SupplementaryInvestigation.expected f).mayOrderOrConductSupplement = .negated ↔
      f.needsSupplementaryInvestigation = .negated) ∧
    ((art175SupplementaryInvestigation.expected f).withinOneMonthPerRound = .established ↔
      ∃ endDay,
        exactPeriodEnd f.supplementStartDate (.months 1) f.startRule f.policy f.schedule = .determined endDay ∧
        f.supplementStartDate.valid = true ∧ f.supplementEndDate.valid = true ∧ endDay.valid = true ∧
        f.supplementStartDate.toOrdinal ≤ f.supplementEndDate.toOrdinal ∧
        f.supplementEndDate.toOrdinal ≤ endDay.toOrdinal) ∧
    ((art175SupplementaryInvestigation.expected f).withinOneMonthPerRound = .negated ↔
      ∃ endDay,
        exactPeriodEnd f.supplementStartDate (.months 1) f.startRule f.policy f.schedule = .determined endDay ∧
        f.supplementStartDate.valid = true ∧ f.supplementEndDate.valid = true ∧ endDay.valid = true ∧
        f.supplementStartDate.toOrdinal ≤ f.supplementEndDate.toOrdinal ∧
        endDay.toOrdinal < f.supplementEndDate.toOrdinal) ∧
    ((art175SupplementaryInvestigation.expected f).withinTwoRoundsCap = .established ↔
      ∃ c, f.supplementRoundCount = some c ∧ c ≤ 2) ∧
    ((art175SupplementaryInvestigation.expected f).withinTwoRoundsCap = .negated ↔
      ∃ c, f.supplementRoundCount = some c ∧ 2 < c) ∧
    ((art175SupplementaryInvestigation.expected f).mustNonProsecuteInsufficientEvidence = .established ↔
      (∃ c, f.supplementRoundCount = some c ∧ 2 ≤ c) ∧ f.stillInsufficientAfterTwoRounds = .established) ∧
    ((art175SupplementaryInvestigation.expected f).mustNonProsecuteInsufficientEvidence = .negated ↔
      (∃ c, f.supplementRoundCount = some c ∧ c < 2) ∨ f.stillInsufficientAfterTwoRounds = .negated) := by
  simp [art175SupplementaryInvestigation, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    withinCalendarPeriod_eq_established_iff, withinCalendarPeriod_eq_negated_iff,
    withinLimit_eq_established_iff, withinLimit_eq_negated_iff,
    atLeast_eq_established_iff, atLeast_eq_negated_iff]

/-! ## 第176条：提起公诉决定与认罪认罚量刑建议 -/

/-- 第176条提起公诉与认罪认罚量刑建议输入。 -/
@[legal_model] structure Art176IndictmentFacts where
  factsClarified : FactStatus
  evidenceReliableSufficient : FactStatus
  shouldBearCriminalLiability : FactStatus
  pleaLeniency : FactStatus
  deriving DecidableEq, Repr

/-- 第176条双输出：应当起诉并移送案卷证据、认罪认罚应当提出量刑建议并随案移送具结书等材料。 -/
@[legal_auxiliary "第176条提起公诉双输出结构"]
structure Art176IndictmentOutcome where
  mustIndictAndTransfer : FactStatus
  mustSubmitSentencingRecommendationAndRecognizance : FactStatus
  deriving DecidableEq, Repr

/-- 第176条第1、2款：事实查清、证据确实充分且依法应追责的应当提起公诉；认罪认罚的应当提出主刑、附加刑、缓刑等量刑建议并随案移送具结书。 -/
@[legal_model] def art176IndictmentDecision :
    LegalModel (Art176IndictmentFacts → Art176IndictmentOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 176, "1"⟩, "人民检察院认为犯罪嫌疑人的犯罪事实已经查清，证据确实、充分，依法应当追究刑事责任的，应当作出起诉决定，按照审判管辖的规定，向人民法院提起公诉，并将案卷材料、证据移送人民法院。"⟩
    "起诉决定须同时具备事实查清、证据确实充分与依法应追责三项要件；在起诉前提下认罪认罚的，须提出量刑建议并随案移送具结书等材料。"
    "具体豁免具结书签署的情形仍依第174条第2款核定。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 176, "2"⟩, "犯罪嫌疑人认罪认罚的，人民检察院应当就主刑、附加刑、是否适用缓刑等提出量刑建议，并随案移送认罪认罚具结书等材料。"⟩
        "第176条第2款量刑建议与具结书随案移送义务。"])
    (externalFacts := ["犯罪事实已查清、证据确实充分、依法应当追究刑事责任、认罪认罚。"])
    (fun f =>
      let indict := f.factsClarified.and (f.evidenceReliableSufficient.and f.shouldBearCriminalLiability)
      ⟨indict, indict.and f.pleaLeniency⟩)

/-- 第176条全称充要刻画。 -/
theorem art176_indictment_decision_iff (f : Art176IndictmentFacts) :
    ((art176IndictmentDecision.expected f).mustIndictAndTransfer = .established ↔
      f.factsClarified = .established ∧ f.evidenceReliableSufficient = .established ∧
      f.shouldBearCriminalLiability = .established) ∧
    ((art176IndictmentDecision.expected f).mustIndictAndTransfer = .negated ↔
      f.factsClarified = .negated ∨ f.evidenceReliableSufficient = .negated ∨
      f.shouldBearCriminalLiability = .negated) ∧
    ((art176IndictmentDecision.expected f).mustSubmitSentencingRecommendationAndRecognizance = .established ↔
      f.factsClarified = .established ∧ f.evidenceReliableSufficient = .established ∧
      f.shouldBearCriminalLiability = .established ∧ f.pleaLeniency = .established) ∧
    ((art176IndictmentDecision.expected f).mustSubmitSentencingRecommendationAndRecognizance = .negated ↔
      f.factsClarified = .negated ∨ f.evidenceReliableSufficient = .negated ∨
      f.shouldBearCriminalLiability = .negated ∨ f.pleaLeniency = .negated) := by
  simp [art176IndictmentDecision, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    and_assoc, or_assoc]

/-! ## 第177–182条：不起诉决定、救济渠道与特别核准不起诉 -/

/-- 第177条法定不起诉、酌定不起诉及附随财物与行政衔接处理输入。 -/
@[legal_model] structure Art177NonProsecutionFacts where
  noCriminalFact : FactStatus
  hasArt16Ground : FactStatus
  minorOffense : FactStatus
  noPunishmentOrExemptUnderCriminalLaw : FactStatus
  nonProsecutionDecided : FactStatus
  needsAdminSanctionOrConfiscation : FactStatus
  deriving DecidableEq, Repr

/-- 第177条四项输出：应当法定不起诉、可以酌定不起诉、应当解除查封扣押冻结、应当提出检察意见移送主管机关。 -/
@[legal_auxiliary "第177条不起诉决定与附随处理四输出结构"]
structure Art177NonProsecutionOutcome where
  mustStatutoryNonProsecute : FactStatus
  mayDiscretionaryNonProsecute : FactStatus
  mustLiftPropertyMeasures : FactStatus
  mustIssueProcuratorialOpinionToAuthority : FactStatus
  deriving DecidableEq, Repr

/-- 第177条第1–3款：法定不起诉、酌定不起诉、财物解除及行政处罚/处分/没收违法所得检察意见移送。 -/
@[legal_model] def art177NonProsecution :
    LegalModel (Art177NonProsecutionFacts → Art177NonProsecutionOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 177, "1"⟩, "犯罪嫌疑人没有犯罪事实，或者有本法第十六条规定的情形之一的，人民检察院应当作出不起诉决定。"⟩
    "没有犯罪事实或具有第16条情形之一触发强制法定不起诉；情节轻微且依刑法不需判刑或免刑触发酌定不起诉；凡决定不起诉须解除查封扣押冻结，需行刑反向衔接处理的须提检察意见并移送主管机关。"
    "严格区分应当不起诉与可以不起诉，不以酌定裁量替代法定强制。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 177, "2"⟩, "对于犯罪情节轻微，依照刑法规定不需要判处刑罚或者免除刑罚的，人民检察院可以作出不起诉决定。"⟩
        "第177条第2款酌定不起诉。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 177, "3"⟩, "人民检察院决定不起诉的案件，应当同时对侦查中查封、扣押、冻结的财物解除查封、扣押、冻结。对被不起诉人需要给予行政处罚、处分或者需要没收其违法所得的，人民检察院应当提出检察意见，移送有关主管机关处理。有关主管机关应当将处理结果及时通知人民检察院。"⟩
        "第177条第3款解除财物措施与检察意见移送。"])
    (externalFacts := ["没有犯罪事实、具有第16条情形、犯罪情节轻微、依刑法不需判刑或免刑、已决定不起诉、需行政处罚/处分/没收违法所得。"])
    (fun f =>
      ⟨f.noCriminalFact.or f.hasArt16Ground,
       f.minorOffense.and f.noPunishmentOrExemptUnderCriminalLaw,
       f.nonProsecutionDecided,
       f.nonProsecutionDecided.and f.needsAdminSanctionOrConfiscation⟩)

/-- 第177条全称充要刻画。 -/
theorem art177_non_prosecution_iff (f : Art177NonProsecutionFacts) :
    ((art177NonProsecution.expected f).mustStatutoryNonProsecute = .established ↔
      f.noCriminalFact = .established ∨ f.hasArt16Ground = .established) ∧
    ((art177NonProsecution.expected f).mustStatutoryNonProsecute = .negated ↔
      f.noCriminalFact = .negated ∧ f.hasArt16Ground = .negated) ∧
    ((art177NonProsecution.expected f).mayDiscretionaryNonProsecute = .established ↔
      f.minorOffense = .established ∧ f.noPunishmentOrExemptUnderCriminalLaw = .established) ∧
    ((art177NonProsecution.expected f).mayDiscretionaryNonProsecute = .negated ↔
      f.minorOffense = .negated ∨ f.noPunishmentOrExemptUnderCriminalLaw = .negated) ∧
    ((art177NonProsecution.expected f).mustLiftPropertyMeasures = .established ↔
      f.nonProsecutionDecided = .established) ∧
    ((art177NonProsecution.expected f).mustLiftPropertyMeasures = .negated ↔
      f.nonProsecutionDecided = .negated) ∧
    ((art177NonProsecution.expected f).mustIssueProcuratorialOpinionToAuthority = .established ↔
      f.nonProsecutionDecided = .established ∧ f.needsAdminSanctionOrConfiscation = .established) ∧
    ((art177NonProsecution.expected f).mustIssueProcuratorialOpinionToAuthority = .negated ↔
      f.nonProsecutionDecided = .negated ∨ f.needsAdminSanctionOrConfiscation = .negated) := by
  simp [art177NonProsecution, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 第178条：不起诉决定的公开宣布、送达与在押立即释放。 -/
@[legal_model] def art178NonProsecutionRelease :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 178, "1"⟩, "不起诉的决定，应当公开宣布，并且将不起诉决定书送达被不起诉人和他的所在单位。如果被不起诉人在押，应当立即释放。"⟩
    "凡作出不起诉决定须公开宣布并送达本人及所在单位；被不起诉人在押的，同步触发立即释放义务。"
    "两项义务分列输出，未在押情形不触发释放义务。"
    (externalFacts := ["作出不起诉决定、被不起诉人在押。"])
    (fun decided inCustody => (decided, decided.and inCustody))

/-- 第178条全称充要刻画。 -/
theorem art178_non_prosecution_release_iff (d c : FactStatus) :
    ((art178NonProsecutionRelease.expected d c).1 = .established ↔ d = .established) ∧
    ((art178NonProsecutionRelease.expected d c).1 = .negated ↔ d = .negated) ∧
    ((art178NonProsecutionRelease.expected d c).2 = .established ↔ d = .established ∧ c = .established) ∧
    ((art178NonProsecutionRelease.expected d c).2 = .negated ↔ d = .negated ∨ c = .negated) := by
  simp [art178NonProsecutionRelease, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第179条公安机关对不起诉决定复议、复核输入。 -/
@[legal_model] structure Art179PoliceRemedyFacts where
  transferredByPolice : FactStatus
  nonProsecutionDecided : FactStatus
  policeBelievesError : FactStatus
  reconsiderationRejected : FactStatus
  deriving DecidableEq, Repr

/-- 第179条三项输出：送达公安机关、公安可要求复议、意见不被接受可向上一级检察院提请复核。 -/
@[legal_auxiliary "第179条公安复议复核三输出结构"]
structure Art179PoliceRemedyOutcome where
  mustServePolice : FactStatus
  policeMayRequestReconsideration : FactStatus
  policeMayRequestSuperiorReview : FactStatus
  deriving DecidableEq, Repr

/-- 第179条：公安机关移送起诉案件决定不起诉的，送达公安机关，公安可要求复议及提请上一级检察院复核。 -/
@[legal_model] def art179PoliceReconsiderationReview :
    LegalModel (Art179PoliceRemedyFacts → Art179PoliceRemedyOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 179, "1"⟩, "对于公安机关移送起诉的案件，人民检察院决定不起诉的，应当将不起诉决定书送达公安机关。公安机关认为不起诉的决定有错误的时候，可以要求复议，如果意见不被接受，可以向上一级人民检察院提请复核。"⟩
    "公安移送案件决定不起诉即须送达公安；公安认为有错误可要求复议；复议意见不被接受方可向上一级检察院提请复核。"
    "明确复议前置顺序，不跳过复议直接认定提请复核权成立。"
    (externalFacts := ["公安机关移送起诉、检察院决定不起诉、公安认为有错误、复议意见不被接受。"])
    (fun f =>
      let serve := f.transferredByPolice.and f.nonProsecutionDecided
      let recons := serve.and f.policeBelievesError
      ⟨serve, recons, recons.and f.reconsiderationRejected⟩)

/-- 第179条全称充要刻画。 -/
theorem art179_police_remedy_iff (f : Art179PoliceRemedyFacts) :
    ((art179PoliceReconsiderationReview.expected f).mustServePolice = .established ↔
      f.transferredByPolice = .established ∧ f.nonProsecutionDecided = .established) ∧
    ((art179PoliceReconsiderationReview.expected f).mustServePolice = .negated ↔
      f.transferredByPolice = .negated ∨ f.nonProsecutionDecided = .negated) ∧
    ((art179PoliceReconsiderationReview.expected f).policeMayRequestReconsideration = .established ↔
      f.transferredByPolice = .established ∧ f.nonProsecutionDecided = .established ∧
      f.policeBelievesError = .established) ∧
    ((art179PoliceReconsiderationReview.expected f).policeMayRequestReconsideration = .negated ↔
      f.transferredByPolice = .negated ∨ f.nonProsecutionDecided = .negated ∨
      f.policeBelievesError = .negated) ∧
    ((art179PoliceReconsiderationReview.expected f).policeMayRequestSuperiorReview = .established ↔
      f.transferredByPolice = .established ∧ f.nonProsecutionDecided = .established ∧
      f.policeBelievesError = .established ∧ f.reconsiderationRejected = .established) ∧
    ((art179PoliceReconsiderationReview.expected f).policeMayRequestSuperiorReview = .negated ↔
      f.transferredByPolice = .negated ∨ f.nonProsecutionDecided = .negated ∨
      f.policeBelievesError = .negated ∨ f.reconsiderationRejected = .negated) := by
  simp [art179PoliceReconsiderationReview, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    and_assoc, or_assoc]

/-- 第180条被害人对不起诉决定申诉及直接起诉输入。 -/
@[legal_model] structure Art180VictimRemedyFacts where
  hasVictim : FactStatus
  nonProsecutionDecided : FactStatus
  victimDissatisfied : FactStatus
  daysSinceReceipt : Option Nat
  superiorUpheldNonProsecution : FactStatus
  courtAcceptedVictimSuit : FactStatus
  deriving DecidableEq, Repr

/-- 第180条四项输出：送达被害人、七日内向上一级检察院申诉、向法院起诉（维持后起诉或不经申诉直接起诉）、法院受理后检察院移送材料。 -/
@[legal_auxiliary "第180条被害人救济四输出结构"]
structure Art180VictimRemedyOutcome where
  mustServeVictim : FactStatus
  mayPetitionSuperiorWithin7Days : FactStatus
  maySueInCourt : FactStatus
  mustTransferMaterialsToCourt : FactStatus
  deriving DecidableEq, Repr

/-- 第180条：有被害人案件不起诉送达、七日内向上一级检察院申诉、维持后起诉或不经申诉直接起诉及法院受理后检察院移送材料。 -/
@[legal_model] def art180VictimRemedy :
    LegalModel (Art180VictimRemedyFacts → Art180VictimRemedyOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 180, "1"⟩, "对于有被害人的案件，决定不起诉的，人民检察院应当将不起诉决定书送达被害人。被害人如果不服，可以自收到决定书后七日以内向上一级人民检察院申诉，请求提起公诉。人民检察院应当将复查决定告知被害人。对人民检察院维持不起诉决定的，被害人可以向人民法院起诉。被害人也可以不经申诉，直接向人民法院起诉。人民法院受理案件后，人民检察院应当将有关案件材料移送人民法院。"⟩
    "七日申诉期含第七日（≤7日）；被害人既可在上级检察院维持不起诉后向法院起诉，亦可不经申诉直接起诉（故起诉权不以先申诉或维持为必要前提）；法院受理后检察院负有移送材料义务。"
    "第180条直接起诉不受七日申诉期截断，但仍须符合第210条第3项等自诉受理条件。"
    (externalFacts := ["有被害人、决定不起诉、被害人不服、收到决定书后经过日数、上级检察院维持不起诉、法院受理起诉。"])
    (fun f =>
      let serve := f.hasVictim.and f.nonProsecutionDecided
      let dis := serve.and f.victimDissatisfied
      let pet := dis.and (withinLimit 7 f.daysSinceReceipt)
      let sue := dis.or (serve.and f.superiorUpheldNonProsecution)
      ⟨serve, pet, sue, serve.and f.courtAcceptedVictimSuit⟩)

/-- 第180条全称充要刻画。 -/
theorem art180_victim_remedy_iff (f : Art180VictimRemedyFacts) :
    ((art180VictimRemedy.expected f).mustServeVictim = .established ↔
      f.hasVictim = .established ∧ f.nonProsecutionDecided = .established) ∧
    ((art180VictimRemedy.expected f).mustServeVictim = .negated ↔
      f.hasVictim = .negated ∨ f.nonProsecutionDecided = .negated) ∧
    ((art180VictimRemedy.expected f).mayPetitionSuperiorWithin7Days = .established ↔
      f.hasVictim = .established ∧ f.nonProsecutionDecided = .established ∧
      f.victimDissatisfied = .established ∧ ∃ d, f.daysSinceReceipt = some d ∧ d ≤ 7) ∧
    ((art180VictimRemedy.expected f).mayPetitionSuperiorWithin7Days = .negated ↔
      f.hasVictim = .negated ∨ f.nonProsecutionDecided = .negated ∨
      f.victimDissatisfied = .negated ∨ ∃ d, f.daysSinceReceipt = some d ∧ 7 < d) ∧
    ((art180VictimRemedy.expected f).maySueInCourt = .established ↔
      (f.hasVictim = .established ∧ f.nonProsecutionDecided = .established ∧ f.victimDissatisfied = .established) ∨
      (f.hasVictim = .established ∧ f.nonProsecutionDecided = .established ∧ f.superiorUpheldNonProsecution = .established)) ∧
    ((art180VictimRemedy.expected f).maySueInCourt = .negated ↔
      (f.hasVictim = .negated ∨ f.nonProsecutionDecided = .negated ∨ f.victimDissatisfied = .negated) ∧
      (f.hasVictim = .negated ∨ f.nonProsecutionDecided = .negated ∨ f.superiorUpheldNonProsecution = .negated)) ∧
    ((art180VictimRemedy.expected f).mustTransferMaterialsToCourt = .established ↔
      f.hasVictim = .established ∧ f.nonProsecutionDecided = .established ∧ f.courtAcceptedVictimSuit = .established) ∧
    ((art180VictimRemedy.expected f).mustTransferMaterialsToCourt = .negated ↔
      f.hasVictim = .negated ∨ f.nonProsecutionDecided = .negated ∨ f.courtAcceptedVictimSuit = .negated) := by
  simp [art180VictimRemedy, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff,
    withinLimit_eq_established_iff, withinLimit_eq_negated_iff, and_assoc, or_assoc]

/-- 第181条被不起诉人对酌定不起诉申诉输入。 -/
@[legal_model] structure Art181SuspectPetitionFacts where
  isArt177Para2Discretionary : FactStatus
  personDissatisfied : FactStatus
  daysSinceReceipt : Option Nat
  deriving DecidableEq, Repr

/-- 第181条：对第177条第2款酌定不起诉不服，被不起诉人可自收到决定书后七日以内向检察院申诉，检察院须作复查决定、通知本人并抄送公安机关。 -/
@[legal_model] def art181SuspectPetition :
    LegalModel (Art181SuspectPetitionFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 181, "1"⟩, "对于人民检察院依照本法第一百七十七条第二款规定作出的不起诉决定，被不起诉人如果不服，可以自收到决定书后七日以内向人民检察院申诉。人民检察院应当作出复查决定，通知被不起诉的人，同时抄送公安机关。"⟩
    "仅针对第177条第2款酌定不起诉决定，被不起诉人不服且自收到决定书起7日以内（含第7日）可向原检察院申诉并触发复查决定、通知本人及抄送公安机关。"
    "法定不起诉与存疑不起诉不适用本条申诉规则。"
    (externalFacts := ["属于第177条第2款酌定不起诉、被不起诉人不服、收到决定书后经过日数。"])
    (fun f =>
      f.isArt177Para2Discretionary.and (f.personDissatisfied.and (withinLimit 7 f.daysSinceReceipt)))

/-- 第181条全称充要刻画。 -/
theorem art181_suspect_petition_iff (f : Art181SuspectPetitionFacts) :
    (art181SuspectPetition.expected f = .established ↔
      f.isArt177Para2Discretionary = .established ∧ f.personDissatisfied = .established ∧
      ∃ d, f.daysSinceReceipt = some d ∧ d ≤ 7) ∧
    (art181SuspectPetition.expected f = .negated ↔
      f.isArt177Para2Discretionary = .negated ∨ f.personDissatisfied = .negated ∨
      ∃ d, f.daysSinceReceipt = some d ∧ 7 < d) := by
  simp [art181SuspectPetition, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    withinLimit_eq_established_iff, withinLimit_eq_negated_iff]

/-- 第182条特别核准撤案或不起诉输入。 -/
@[legal_model] structure Art182ExtraordinaryLeniencyFacts where
  voluntaryTruthfulConfession : FactStatus
  majorMeritoriousService : FactStatus
  majorNationalInterest : FactStatus
  sppApproved : FactStatus
  dispositionMade : FactStatus
  deriving DecidableEq, Repr

/-- 第182条三项输出：实体前提成立、经最高检核准可撤案或全/部分不起诉、作出决定后须及时处理涉案财物及其孳息。 -/
@[legal_auxiliary "第182条特别核准不起诉/撤案三输出结构"]
structure Art182ExtraordinaryLeniencyOutcome where
  substantivePremiseMet : FactStatus
  mayRevokeOrNonProsecuteAllOrPart : FactStatus
  mustDisposeSeizedPropertyAndFruits : FactStatus
  deriving DecidableEq, Repr

/-- 第182条第1、2款：自愿如实供述且有重大立功或涉国家重大利益、经最高检核准的特别撤案/不起诉及财物孳息处理。 -/
@[legal_model] def art182ExtraordinaryLeniency :
    LegalModel (Art182ExtraordinaryLeniencyFacts → Art182ExtraordinaryLeniencyOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 182, "1"⟩, "犯罪嫌疑人自愿如实供述涉嫌犯罪的事实，有重大立功或者案件涉及国家重大利益的，经最高人民检察院核准，公安机关可以撤销案件，人民检察院可以作出不起诉决定，也可以对涉嫌数罪中的一项或者多项不起诉。"⟩
    "自愿如实供述并具有重大立功或涉及国家重大利益构成实体前提；叠加上报最高人民检察院核准方可撤案、全案不起诉或数罪部分不起诉；据此撤案或不起诉的须及时处理查封扣押冻结财物及其孳息。"
    "最高人民检察院核准为不可省略的法定程序要件。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 182, "2"⟩, "根据前款规定不起诉或者撤销案件的，人民检察院、公安机关应当及时对查封、扣押、冻结的财物及其孳息作出处理。"⟩
        "第182条第2款涉案财物及孳息及时处理义务。"])
    (externalFacts := ["自愿如实供述、重大立功、涉及国家重大利益、最高人民检察院核准、已据此作出不起诉或撤案决定。"])
    (fun f =>
      let prem := f.voluntaryTruthfulConfession.and (f.majorMeritoriousService.or f.majorNationalInterest)
      let auth := prem.and f.sppApproved
      ⟨prem, auth, auth.and f.dispositionMade⟩)

/-- 第182条全称充要刻画。 -/
theorem art182_extraordinary_leniency_iff (f : Art182ExtraordinaryLeniencyFacts) :
    ((art182ExtraordinaryLeniency.expected f).substantivePremiseMet = .established ↔
      f.voluntaryTruthfulConfession = .established ∧
      (f.majorMeritoriousService = .established ∨ f.majorNationalInterest = .established)) ∧
    ((art182ExtraordinaryLeniency.expected f).substantivePremiseMet = .negated ↔
      f.voluntaryTruthfulConfession = .negated ∨
      (f.majorMeritoriousService = .negated ∧ f.majorNationalInterest = .negated)) ∧
    ((art182ExtraordinaryLeniency.expected f).mayRevokeOrNonProsecuteAllOrPart = .established ↔
      f.voluntaryTruthfulConfession = .established ∧
      (f.majorMeritoriousService = .established ∨ f.majorNationalInterest = .established) ∧
      f.sppApproved = .established) ∧
    ((art182ExtraordinaryLeniency.expected f).mayRevokeOrNonProsecuteAllOrPart = .negated ↔
      f.voluntaryTruthfulConfession = .negated ∨
      (f.majorMeritoriousService = .negated ∧ f.majorNationalInterest = .negated) ∨
      f.sppApproved = .negated) ∧
    ((art182ExtraordinaryLeniency.expected f).mustDisposeSeizedPropertyAndFruits = .established ↔
      f.voluntaryTruthfulConfession = .established ∧
      (f.majorMeritoriousService = .established ∨ f.majorNationalInterest = .established) ∧
      f.sppApproved = .established ∧ f.dispositionMade = .established) ∧
    ((art182ExtraordinaryLeniency.expected f).mustDisposeSeizedPropertyAndFruits = .negated ↔
      f.voluntaryTruthfulConfession = .negated ∨
      (f.majorMeritoriousService = .negated ∧ f.majorNationalInterest = .negated) ∨
      f.sppApproved = .negated ∨ f.dispositionMade = .negated) := by
  simp [art182ExtraordinaryLeniency, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff, and_assoc, or_assoc]

end CnLaw.Semantics.Procedural.CriminalProcedurePart2.PublicProsecution
