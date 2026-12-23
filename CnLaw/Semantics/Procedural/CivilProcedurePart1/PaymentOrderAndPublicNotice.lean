import CnLaw.Semantics.Procedural.CivilProcedurePart1.Common

/-!
# 《中华人民共和国民事诉讼法》（2023 年修正）第十七章（督促程序）与第十八章（公示催告程序）语义模型

本模块覆盖《中华人民共和国民事诉讼法》（`cn_09_003`，2023-09-01 修正，2024-01-01 施行）第十七章与
第十八章全部 10 条条款（第 225 条至第 234 条）：
- **第十七章（督促程序，第 225–228 条）**：支付令申请条件与管辖、五日通知受理、十五日发出支付令与十五日清偿/异议及逾期可执行、
  异议成立终结督促程序并支付令失效与转入诉讼（申请人不同意起诉除外）；
- **第十八章（公示催告程序，第 229–234 条）**：可背书转让票据被盗/遗失/灭失申请公示催告、同时止付通知/三日公告与不少于六十日公告期、
  止付义务与期间内转让票据权利无效、申报即裁定终结并可起诉、无人申报除权判决及公告起请求支付、正当理由未申报一年公历起诉权。
-/

namespace CnLaw.Semantics.Procedural.CivilProcedurePart2.PaymentOrderAndPublicNotice

open CnLaw CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.Procedural.CivilProcedurePart2

/-! ## 第 225 条：申请支付令条件与申请书内容 -/

/-- 第 225 条：支付令申请要件输入。 -/
@[legal_model] structure Art225Facts where
  claimsMoneyOrSecurities : FactStatus
  filedAtCompetentBasicCourt : FactStatus
  noOtherDebtDisputesBetweenParties : FactStatus
  paymentOrderDeliverableToDebtor : FactStatus
  statesQuantityFactsAndEvidence : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art225PaymentOrderApplication : LegalModel (Art225Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 225) "1-2"
      "债权人请求债务人给付金钱、有价证券，符合下列条件的，可以向有管辖权的基层人民法院申请支付令：\n（一）债权人与债务人没有其他债务纠纷的；\n（二）支付令能够送达债务人的。\n申请书应当写明请求给付金钱或者有价证券的数量和所根据的事实、证据。")
    "申请支付令须同时满足给付金钱或有价证券、向有管辖权基层法院提出、无其他债务纠纷、支付令能够送达债务人以及申请书写明数量与事实证据五项要件。"
    "对给付特定物、行为请求或支付令无法送达（如债务人下落不明）的，不得适用督促程序。"
    (fun f =>
      FactStatus.all [f.claimsMoneyOrSecurities, f.filedAtCompetentBasicCourt,
        f.noOtherDebtDisputesBetweenParties, f.paymentOrderDeliverableToDebtor,
        f.statesQuantityFactsAndEvidence])
    (externalFacts := ["是否请求给付金钱或有价证券", "是否向有管辖权的基层人民法院申请", "双方是否存在其他债务纠纷", "支付令能否送达债务人", "申请书是否写明数量及所根据的事实证据"])

theorem art225_full_tristate_spec (f : Art225Facts) :
    (art225PaymentOrderApplication.expected f = .established ↔
      f.claimsMoneyOrSecurities = .established ∧ f.filedAtCompetentBasicCourt = .established ∧
      f.noOtherDebtDisputesBetweenParties = .established ∧
      f.paymentOrderDeliverableToDebtor = .established ∧
      f.statesQuantityFactsAndEvidence = .established) ∧
    (art225PaymentOrderApplication.expected f = .negated ↔
      f.claimsMoneyOrSecurities = .negated ∨ f.filedAtCompetentBasicCourt = .negated ∨
      f.noOtherDebtDisputesBetweenParties = .negated ∨
      f.paymentOrderDeliverableToDebtor = .negated ∨
      f.statesQuantityFactsAndEvidence = .negated) := by
  simp [art225PaymentOrderApplication, LegalModel.literal,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff]

/-! ## 第 226 条：五日内通知债权人是否受理 -/

/-- 第 226 条：支付令五日受理通知输入。 -/
@[legal_model] structure Art226Facts where
  applicationDate : Ymd
  noticeDate : Ymd
  deriving DecidableEq, Repr

@[legal_model] def art226FiveDayAcceptanceNotice : LegalModel (Art226Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 226) "1"
      "债权人提出申请后，人民法院应当在五日内通知债权人是否受理。")
    "债权人提出支付令申请后，人民法院应当在5日内通知债权人是否受理。"
    "采用精确公历加日（`Ymd.addDays? 5`）。"
    (fun f => withinCalendarDays f.applicationDate f.noticeDate 5)
    (externalFacts := ["债权人提出支付令申请公历日与法院通知是否受理公历日"])

theorem art226_full_tristate_spec (f : Art226Facts) :
    (art226FiveDayAcceptanceNotice.expected f = .established ↔
      f.applicationDate.valid = true ∧ f.noticeDate.valid = true ∧
      f.noticeDate.lt f.applicationDate = false ∧
      ∃ c, f.applicationDate.addDays? 5 = some c ∧ f.noticeDate.le c = true) ∧
    (art226FiveDayAcceptanceNotice.expected f = .negated ↔
      f.applicationDate.valid = true ∧ f.noticeDate.valid = true ∧
      f.noticeDate.lt f.applicationDate = false ∧
      ∃ c, f.applicationDate.addDays? 5 = some c ∧ f.noticeDate.le c = false) := by
  simp [art226FiveDayAcceptanceNotice, LegalModel.literal, withinCalendarDays_spec]

/-! ## 第 227 条：十五日发出支付令、十五日清偿/异议及逾期强制执行 -/

/-- 第 227 条：支付令审查发出与债务人十五日响应输入（连读第 85 条第 2、3 款适用法定休假日历）。 -/
@[legal_model] structure Art227Facts where
  applicationAccepted : FactStatus
  debtRelationClearAndLawful : FactStatus
  acceptanceDate : Ymd
  issuanceDate : Ymd
  paymentOrderReceivedDate : Ymd
  checkDate : Ymd
  holidaySchedule : DaySchedule
  debtorPaid : FactStatus
  debtorFiledWrittenObjection : FactStatus

/-- 第 227 条输出：按期发出支付令、裁定驳回申请、十五日响应期已过及债权人可申请执行。 -/
@[legal_model] structure Art227Outcome where
  issuePaymentOrderTimely : FactStatus
  dismissApplication : FactStatus
  responsePeriodExpired : FactStatus
  creditorEnforcementPermitted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art227PaymentOrderIssuanceAndEnforcement : LegalModel (Art227Facts → Art227Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 227) "1-3"
      "人民法院受理申请后，经审查债权人提供的事实、证据，对债权债务关系明确、合法的，应当在受理之日起十五日内向债务人发出支付令；申请不成立的，裁定予以驳回。\n债务人应当自收到支付令之日起十五日内清偿债务，或者向人民法院提出书面异议。\n债务人在前款规定的期间不提出异议又不履行支付令的，债权人可以向人民法院申请执行。")
    "受理后债权债务关系明确合法的在15日内发出支付令，申请不成立的裁定驳回；债务人自收到支付令起15日内（连读第85条第2、3款排除起算日且末日遇法定休假日顺延至节后首个工作日）既未书面异议又未履行的，债权人可申请执行。"
    "两项15日法定期间均委托 `CnLaw.TimePeriod.computePeriodEnd`（`StartRule.excludeStartDay` + `HolidayPolicy.rolloverToNextWorkday`）；法定休假日历未覆盖或冲突时保持 `.undetermined`，不提前开放申请执行。债务人仅口头异议不阻断支付令生效。"
    (fun f =>
      let issue := FactStatus.all [f.applicationAccepted, f.debtRelationClearAndLawful,
        withinCalendarDaysWithHolidayRollover f.acceptanceDate f.issuanceDate 15 f.holidaySchedule]
      let dismiss := f.applicationAccepted.and f.debtRelationClearAndLawful.not
      let expired := (withinCalendarDaysWithHolidayRollover f.paymentOrderReceivedDate f.checkDate 15 f.holidaySchedule).not
      let enforce := FactStatus.all [f.applicationAccepted, f.debtRelationClearAndLawful,
        expired, f.debtorFiledWrittenObjection.not, f.debtorPaid.not]
      ⟨issue, dismiss, expired, enforce⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 85) "2"
        "期间以时、日、月、年计算。期间开始的时和日，不计算在期间内。")
        "第85条第2款起算日不计入期间规则",
      .related (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 85) "3"
        "期间届满的最后一日是法定休假日的，以法定休假日后的第一日为期间届满的日期。")
        "第85条第3款法定休假日末日顺延规则"
    ])
    (externalFacts := ["申请是否受理", "债权债务关系是否明确合法", "受理日与发出日", "债务人签收日与核查日", "适用法定休假日历", "债务人是否已清偿或提出书面异议"])

theorem art227_full_tristate_spec (f : Art227Facts) :
    ((art227PaymentOrderIssuanceAndEnforcement.expected f).issuePaymentOrderTimely = .established ↔
      f.applicationAccepted = .established ∧ f.debtRelationClearAndLawful = .established ∧
      f.acceptanceDate.valid = true ∧ f.issuanceDate.valid = true ∧
      f.issuanceDate.lt f.acceptanceDate = false ∧
      ∃ c, computePeriodEnd f.acceptanceDate (.days 15) .excludeStartDay .rolloverToNextWorkday f.holidaySchedule = .determined c ∧
        f.issuanceDate.le c = true) ∧
    ((art227PaymentOrderIssuanceAndEnforcement.expected f).issuePaymentOrderTimely = .negated ↔
      f.applicationAccepted = .negated ∨ f.debtRelationClearAndLawful = .negated ∨
      (f.acceptanceDate.valid = true ∧ f.issuanceDate.valid = true ∧
        f.issuanceDate.lt f.acceptanceDate = false ∧
        ∃ c, computePeriodEnd f.acceptanceDate (.days 15) .excludeStartDay .rolloverToNextWorkday f.holidaySchedule = .determined c ∧
          f.issuanceDate.le c = false)) ∧
    ((art227PaymentOrderIssuanceAndEnforcement.expected f).dismissApplication = .established ↔
      f.applicationAccepted = .established ∧ f.debtRelationClearAndLawful = .negated) ∧
    ((art227PaymentOrderIssuanceAndEnforcement.expected f).dismissApplication = .negated ↔
      f.applicationAccepted = .negated ∨ f.debtRelationClearAndLawful = .established) ∧
    ((art227PaymentOrderIssuanceAndEnforcement.expected f).responsePeriodExpired = .established ↔
      f.paymentOrderReceivedDate.valid = true ∧ f.checkDate.valid = true ∧
      f.checkDate.lt f.paymentOrderReceivedDate = false ∧
      ∃ c, computePeriodEnd f.paymentOrderReceivedDate (.days 15) .excludeStartDay .rolloverToNextWorkday f.holidaySchedule = .determined c ∧
        f.checkDate.le c = false) ∧
    ((art227PaymentOrderIssuanceAndEnforcement.expected f).responsePeriodExpired = .negated ↔
      f.paymentOrderReceivedDate.valid = true ∧ f.checkDate.valid = true ∧
      f.checkDate.lt f.paymentOrderReceivedDate = false ∧
      ∃ c, computePeriodEnd f.paymentOrderReceivedDate (.days 15) .excludeStartDay .rolloverToNextWorkday f.holidaySchedule = .determined c ∧
        f.checkDate.le c = true) ∧
    ((art227PaymentOrderIssuanceAndEnforcement.expected f).creditorEnforcementPermitted = .established ↔
      f.applicationAccepted = .established ∧ f.debtRelationClearAndLawful = .established ∧
      (f.paymentOrderReceivedDate.valid = true ∧ f.checkDate.valid = true ∧
        f.checkDate.lt f.paymentOrderReceivedDate = false ∧
        ∃ c, computePeriodEnd f.paymentOrderReceivedDate (.days 15) .excludeStartDay .rolloverToNextWorkday f.holidaySchedule = .determined c ∧
          f.checkDate.le c = false) ∧
      f.debtorFiledWrittenObjection = .negated ∧ f.debtorPaid = .negated) ∧
    ((art227PaymentOrderIssuanceAndEnforcement.expected f).creditorEnforcementPermitted = .negated ↔
      f.applicationAccepted = .negated ∨ f.debtRelationClearAndLawful = .negated ∨
      (f.paymentOrderReceivedDate.valid = true ∧ f.checkDate.valid = true ∧
        f.checkDate.lt f.paymentOrderReceivedDate = false ∧
        ∃ c, computePeriodEnd f.paymentOrderReceivedDate (.days 15) .excludeStartDay .rolloverToNextWorkday f.holidaySchedule = .determined c ∧
          f.checkDate.le c = true) ∨
      f.debtorFiledWrittenObjection = .established ∨ f.debtorPaid = .established) := by
  simp [art227PaymentOrderIssuanceAndEnforcement, LegalModel.literal,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff,
    withinCalendarDaysWithHolidayRollover_spec]

/-- 第 227 条连读第 85 条第 3 款法定休假日顺延边界见证：
2026 年 9 月 16 日签收支付令，原第 15 日为 10 月 1 日；按国务院办公厅 2026 年节假日安排，
10 月 1 日至 7 日放假，依法顺延至 10 月 8 日期满：
1. 10 月 2 日与 10 月 8 日核查均仍在期内，`responsePeriodExpired` 与 `creditorEnforcementPermitted` 均为 `.negated`；
2. 10 月 9 日核查且未清偿、无书面异议时，两项均为 `.established`；
3. 10 月 9 日核查但债务人已在期内提出书面异议时，期满为 `.established` 而 `creditorEnforcementPermitted` 为 `.negated`；
4. 节假日历缺失（全返回 `.unknown`）时两项均保持 `.undetermined`（fail-closed）。 -/
theorem art227_national_day_2026_holiday_rollover_witnesses :
    let sched2026Oct : DaySchedule := ({
      rangeStart := ⟨2026, 9, 1⟩
      rangeEnd := ⟨2026, 10, 31⟩
      statutoryHolidays := [
        ⟨2026, 10, 1⟩, ⟨2026, 10, 2⟩, ⟨2026, 10, 3⟩, ⟨2026, 10, 4⟩,
        ⟨2026, 10, 5⟩, ⟨2026, 10, 6⟩, ⟨2026, 10, 7⟩
      ]
      workingWeekends := []
      weekendsAreHolidays := true
    } : RangeSchedule).classify
    let mkFacts (checkDay : Ymd) (sched : DaySchedule) (objected : FactStatus) : Art227Facts :=
      { applicationAccepted := .established
        debtRelationClearAndLawful := .established
        acceptanceDate := ⟨2026, 9, 10⟩
        issuanceDate := ⟨2026, 9, 15⟩
        paymentOrderReceivedDate := ⟨2026, 9, 16⟩
        checkDate := checkDay
        holidaySchedule := sched
        debtorPaid := .negated
        debtorFiledWrittenObjection := objected }
    let outOct2 := art227PaymentOrderIssuanceAndEnforcement.expected (mkFacts ⟨2026, 10, 2⟩ sched2026Oct .negated)
    let outOct8 := art227PaymentOrderIssuanceAndEnforcement.expected (mkFacts ⟨2026, 10, 8⟩ sched2026Oct .negated)
    let outOct9 := art227PaymentOrderIssuanceAndEnforcement.expected (mkFacts ⟨2026, 10, 9⟩ sched2026Oct .negated)
    let outOct9Obj := art227PaymentOrderIssuanceAndEnforcement.expected (mkFacts ⟨2026, 10, 9⟩ sched2026Oct .established)
    let outUnknown := art227PaymentOrderIssuanceAndEnforcement.expected (mkFacts ⟨2026, 10, 9⟩ (fun _ => .unknown) .negated)
    outOct2.responsePeriodExpired = .negated ∧ outOct2.creditorEnforcementPermitted = .negated ∧
    outOct8.responsePeriodExpired = .negated ∧ outOct8.creditorEnforcementPermitted = .negated ∧
    outOct9.responsePeriodExpired = .established ∧ outOct9.creditorEnforcementPermitted = .established ∧
    outOct9Obj.responsePeriodExpired = .established ∧ outOct9Obj.creditorEnforcementPermitted = .negated ∧
    outUnknown.responsePeriodExpired = .undetermined ∧ outUnknown.creditorEnforcementPermitted = .undetermined := by
  decide

/-! ## 第 228 条：书面异议成立终结督促程序、支付令失效与转入诉讼 -/

/-- 第 228 条：债务人书面异议审查与转入诉讼输入。 -/
@[legal_model] structure Art228Facts where
  writtenObjectionReceived : FactStatus
  objectionMeritorious : FactStatus
  applicantRefusesLitigation : FactStatus
  deriving DecidableEq, Repr

/-- 第 228 条输出：裁定终结督促程序并支付令自行失效、以及自动转入诉讼程序。 -/
@[legal_model] structure Art228Outcome where
  terminateAndVoidPaymentOrder : FactStatus
  convertToLitigation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art228ObjectionTerminationAndConversion : LegalModel (Art228Facts → Art228Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 228) "1-2"
      "人民法院收到债务人提出的书面异议后，经审查，异议成立的，应当裁定终结督促程序，支付令自行失效。\n支付令失效的，转入诉讼程序，但申请支付令的一方当事人不同意提起诉讼的除外。")
    "债务人书面异议经审查成立的，法院须裁定终结督促程序且支付令自行失效；支付令失效后自动转入诉讼程序，但申请支付令一方不同意提起诉讼的除外。"
    "异议仅需书面提出并经审查形式/实质成立，无需审理实体抗辩最终胜败。"
    (fun f =>
      let voided := f.writtenObjectionReceived.and f.objectionMeritorious
      ⟨voided, voided.and f.applicantRefusesLitigation.not⟩)
    (externalFacts := ["是否收到债务人书面异议", "异议经审查是否成立", "申请支付令的一方是否不同意提起诉讼"])

theorem art228_full_tristate_spec (f : Art228Facts) :
    ((art228ObjectionTerminationAndConversion.expected f).terminateAndVoidPaymentOrder = .established ↔
      f.writtenObjectionReceived = .established ∧ f.objectionMeritorious = .established) ∧
    ((art228ObjectionTerminationAndConversion.expected f).terminateAndVoidPaymentOrder = .negated ↔
      f.writtenObjectionReceived = .negated ∨ f.objectionMeritorious = .negated) ∧
    ((art228ObjectionTerminationAndConversion.expected f).convertToLitigation = .established ↔
      (f.writtenObjectionReceived = .established ∧ f.objectionMeritorious = .established) ∧
      f.applicantRefusesLitigation = .negated) ∧
    ((art228ObjectionTerminationAndConversion.expected f).convertToLitigation = .negated ↔
      (f.writtenObjectionReceived = .negated ∨ f.objectionMeritorious = .negated) ∨
      f.applicantRefusesLitigation = .established) := by
  simp [art228ObjectionTerminationAndConversion, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第 229 条：公示催告申请（可背书转让票据被盗/遗失/灭失） -/

/-- 第 229 条明列的三类票据丧失事由。 -/
@[legal_model, legal_non_action] inductive Art229BillLossReason where
  | stolen
  | lost
  | destroyed
  deriving DecidableEq, Repr

@[legal_model] def art229BillLossReasons : LegalModel (List Art229BillLossReason) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 229) "1"
      "按照规定可以背书转让的票据持有人，因票据被盗、遗失或者灭失，可以向票据支付地的基层人民法院申请公示催告。依照法律规定可以申请公示催告的其他事项，适用本章规定。")
    "第229条第1款明列票据持有人申请公示催告的三类丧失事由：被盗、遗失、灭失。"
    "不可背书转让的票据不得适用本条票据公示催告，依法可申请公示催告的其他事项（如公司法记名股票遗失）准用本章。"
    [.stolen, .lost, .destroyed]

@[legal_model] def art229BillLossReasonTerms : LegalModel.EnumerationMapping art229BillLossReasons :=
  art229BillLossReasons.mapAtoms [
    ("被盗", .stolen),
    ("遗失", .lost),
    ("灭失", .destroyed)
  ]

/-- 第 229 条：公示催告申请条件与申请书内容输入。 -/
@[legal_model] structure Art229Facts where
  isEndorsableBillHolder : FactStatus
  lossReasonPresent : Art229BillLossReason → FactStatus
  otherStatutoryPublicNoticeMatter : FactStatus
  filedAtPaymentPlaceBasicCourt : FactStatus
  faceAmountFen : Option Nat
  statesDrawerHolderEndorserReasonsAndFacts : FactStatus

@[legal_model] def art229PublicNoticeApplication : LegalModel (Art229Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 229) "2"
      "申请人应当向人民法院递交申请书，写明票面金额、发票人、持票人、背书人等票据主要内容和申请的理由、事实。")
    "可背书转让票据持有人因票据被盗、遗失或灭失（或依法可公示催告的其他事项）向支付地基层法院提出书面申请并载明票面金额（正整数分）、发票人、持票人、背书人及理由事实的，符合申请条件。"
    "票面金额以精确整数“分”表示并要求严格大于0分，未知时保持未决。"
    (fun f =>
      let billPath := f.isEndorsableBillHolder.and (fsAny (art229BillLossReasons.expected.map f.lossReasonPresent))
      let eligible := billPath.or f.otherStatutoryPublicNoticeMatter
      FactStatus.all [eligible, f.filedAtPaymentPlaceBasicCourt,
        gtNatStatus f.faceAmountFen 0, f.statesDrawerHolderEndorserReasonsAndFacts])
    (supporting := [art229BillLossReasons.asRelatedSupport "第229条第1款票据被盗、遗失、灭失事由。"])
    (externalFacts := ["是否为可背书转让票据持有人及是否发生被盗/遗失/灭失", "是否属于依法可申请公示催告的其他事项", "是否向票据支付地基层法院提交书面申请", "票面金额（整数分）及主要票据内容与理由事实是否写明"])

theorem art229_full_tristate_spec (f : Art229Facts) :
    (art229PublicNoticeApplication.expected f = .established ↔
      ((f.isEndorsableBillHolder = .established ∧
          ∃ r : Art229BillLossReason, f.lossReasonPresent r = .established) ∨
        f.otherStatutoryPublicNoticeMatter = .established) ∧
      f.filedAtPaymentPlaceBasicCourt = .established ∧
      (∃ n, f.faceAmountFen = some n ∧ 0 < n) ∧
      f.statesDrawerHolderEndorserReasonsAndFacts = .established) ∧
    (art229PublicNoticeApplication.expected f = .negated ↔
      ((f.isEndorsableBillHolder = .negated ∨
          ∀ r : Art229BillLossReason, f.lossReasonPresent r = .negated) ∧
        f.otherStatutoryPublicNoticeMatter = .negated) ∨
      f.filedAtPaymentPlaceBasicCourt = .negated ∨
      (∃ n, f.faceAmountFen = some n ∧ n ≤ 0) ∨
      f.statesDrawerHolderEndorserReasonsAndFacts = .negated) := by
  have hmem : ∀ r : Art229BillLossReason, r ∈ art229BillLossReasons.expected := by
    intro r; cases r <;> decide
  have hex : fsAny (art229BillLossReasons.expected.map f.lossReasonPresent) = .established ↔
      ∃ r : Art229BillLossReason, f.lossReasonPresent r = .established := by
    simp only [fs_any_eq_established_iff, List.mem_map]
    exact ⟨fun ⟨_, ⟨r, _, rfl⟩, hr⟩ => ⟨r, hr⟩, fun ⟨r, hr⟩ => ⟨f.lossReasonPresent r, ⟨r, hmem r, rfl⟩, hr⟩⟩
  have hneg : fsAny (art229BillLossReasons.expected.map f.lossReasonPresent) = .negated ↔
      ∀ r : Art229BillLossReason, f.lossReasonPresent r = .negated := by
    simp only [fs_any_eq_negated_iff, List.mem_map]
    exact ⟨fun h r => h (f.lossReasonPresent r) ⟨r, hmem r, rfl⟩,
      fun h _ ⟨r, _, heq⟩ => heq ▸ h r⟩
  simp [art229PublicNoticeApplication, LegalModel.literal, gtNatStatus_spec,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff, hex, hneg]

/-! ## 第 230 条：止付通知、三日内公告及不少于六十日公告期 -/

/-- 第 230 条：受理公示催告后的止付、公告与最低六十日期限输入。 -/
@[legal_model] structure Art230Facts where
  applicationAccepted : FactStatus
  stopPaymentNoticeSentSimultaneously : FactStatus
  acceptanceDate : Ymd
  noticeIssuedDate : Ymd
  noticePeriodDays : Option Nat
  deriving DecidableEq, Repr

/-- 第 230 条输出：同时通知止付合规、三日内公告合规、公告期满六十日底线合规及总体合规。 -/
@[legal_model] structure Art230Outcome where
  stopPaymentSimultaneousOk : FactStatus
  noticeIssuedWithinThreeDays : FactStatus
  noticePeriodAtLeastSixtyDays : FactStatus
  allMeasuresCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art230StopPaymentAndSixtyDayNotice : LegalModel (Art230Facts → Art230Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 230) "1"
      "人民法院决定受理申请，应当同时通知支付人停止支付，并在三日内发出公告，催促利害关系人申报权利。公示催告的期间，由人民法院根据情况决定，但不得少于六十日。")
    "法院决定受理公示催告申请时须同时通知支付人止付、三日内发出公告，且公告期间绝对不得少于60日（≥ 60 日）。"
    "59日公告期违法，60日恰好满足法定最低底线；跨国票据或特殊情况可酌定长于60日。"
    (fun f =>
      let stopOk := f.applicationAccepted.and f.stopPaymentNoticeSentSimultaneously
      let threeD := f.applicationAccepted.and (withinCalendarDays f.acceptanceDate f.noticeIssuedDate 3)
      let min60 := f.applicationAccepted.and (geNatStatus f.noticePeriodDays 60)
      ⟨stopOk, threeD, min60, FactStatus.all [stopOk, threeD, min60]⟩)
    (externalFacts := ["是否已决定受理申请", "是否同时通知支付人止付", "受理日与公告发出日", "法院确定的公示催告期间天数"])

theorem art230_full_tristate_spec (f : Art230Facts) :
    ((art230StopPaymentAndSixtyDayNotice.expected f).stopPaymentSimultaneousOk = .established ↔
      f.applicationAccepted = .established ∧ f.stopPaymentNoticeSentSimultaneously = .established) ∧
    ((art230StopPaymentAndSixtyDayNotice.expected f).stopPaymentSimultaneousOk = .negated ↔
      f.applicationAccepted = .negated ∨ f.stopPaymentNoticeSentSimultaneously = .negated) ∧
    ((art230StopPaymentAndSixtyDayNotice.expected f).noticeIssuedWithinThreeDays = .established ↔
      f.applicationAccepted = .established ∧
      withinCalendarDays f.acceptanceDate f.noticeIssuedDate 3 = .established) ∧
    ((art230StopPaymentAndSixtyDayNotice.expected f).noticeIssuedWithinThreeDays = .negated ↔
      f.applicationAccepted = .negated ∨
      withinCalendarDays f.acceptanceDate f.noticeIssuedDate 3 = .negated) ∧
    ((art230StopPaymentAndSixtyDayNotice.expected f).noticePeriodAtLeastSixtyDays = .established ↔
      f.applicationAccepted = .established ∧ ∃ n, f.noticePeriodDays = some n ∧ 60 ≤ n) ∧
    ((art230StopPaymentAndSixtyDayNotice.expected f).noticePeriodAtLeastSixtyDays = .negated ↔
      f.applicationAccepted = .negated ∨ ∃ n, f.noticePeriodDays = some n ∧ n < 60) ∧
    ((art230StopPaymentAndSixtyDayNotice.expected f).allMeasuresCompliant =
      FactStatus.all [(art230StopPaymentAndSixtyDayNotice.expected f).stopPaymentSimultaneousOk,
        (art230StopPaymentAndSixtyDayNotice.expected f).noticeIssuedWithinThreeDays,
        (art230StopPaymentAndSixtyDayNotice.expected f).noticePeriodAtLeastSixtyDays]) := by
  simp [art230StopPaymentAndSixtyDayNotice, LegalModel.literal, geNatStatus_spec,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 231 条：止付效力持续至程序终结与催告期间转让票据权利无效 -/

/-- 第 231 条：止付义务与期间内转让无效输入。 -/
@[legal_model] structure Art231Facts where
  payerReceivedStopNotice : FactStatus
  procedureTerminated : FactStatus
  duringPublicNoticePeriod : FactStatus
  billRightsTransferred : FactStatus
  deriving DecidableEq, Repr

/-- 第 231 条输出：支付人须继续止付与转让票据权利行为无效。 -/
@[legal_model] structure Art231Outcome where
  payerMustStopPayment : FactStatus
  transferIsVoid : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art231StopPaymentAndVoidTransfer : LegalModel (Art231Facts → Art231Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 231) "1-2"
      "支付人收到人民法院停止支付的通知，应当停止支付，至公示催告程序终结。\n公示催告期间，转让票据权利的行为无效。")
    "支付人收到止付通知后在公示催告程序终结前必须停止支付；公示催告期间内一切转让票据权利的行为均属无效。"
    "程序终结后止付义务自动解除；期间内转让票据权利不发生善意取得或票据法上流转效力。"
    (fun f =>
      ⟨f.payerReceivedStopNotice.and f.procedureTerminated.not,
       f.duringPublicNoticePeriod.and f.billRightsTransferred⟩)
    (externalFacts := ["支付人是否已收到人民法院止付通知", "公示催告程序是否已经终结", "是否处于公示催告期间", "是否发生转让票据权利行为"])

theorem art231_full_tristate_spec (f : Art231Facts) :
    ((art231StopPaymentAndVoidTransfer.expected f).payerMustStopPayment = .established ↔
      f.payerReceivedStopNotice = .established ∧ f.procedureTerminated = .negated) ∧
    ((art231StopPaymentAndVoidTransfer.expected f).payerMustStopPayment = .negated ↔
      f.payerReceivedStopNotice = .negated ∨ f.procedureTerminated = .established) ∧
    ((art231StopPaymentAndVoidTransfer.expected f).transferIsVoid = .established ↔
      f.duringPublicNoticePeriod = .established ∧ f.billRightsTransferred = .established) ∧
    ((art231StopPaymentAndVoidTransfer.expected f).transferIsVoid = .negated ↔
      f.duringPublicNoticePeriod = .negated ∨ f.billRightsTransferred = .negated) := by
  simp [art231StopPaymentAndVoidTransfer, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第 232 条：利害关系人申报权利终结公示催告并可起诉 -/

/-- 第 232 条：利害关系人申报权利输入。 -/
@[legal_model] structure Art232Facts where
  interestedPartyDeclaredDuringPeriod : FactStatus
  deriving DecidableEq, Repr

/-- 第 232 条输出：裁定终结公示催告并通知申请人与支付人、申请人或申报人可起诉。 -/
@[legal_model] structure Art232Outcome where
  terminateAndNotifyRequired : FactStatus
  applicantOrDeclarantMaySue : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art232DeclarationTerminatesProcedure : LegalModel (Art232Facts → Art232Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 232) "1-3"
      "利害关系人应当在公示催告期间向人民法院申报。\n人民法院收到利害关系人的申报后，应当裁定终结公示催告程序，并通知申请人和支付人。\n申请人或者申报人可以向人民法院起诉。")
    "法院收到利害关系人在公示催告期间提出的申报后，应当裁定终结公示催告程序并通知申请人与支付人；申请人或申报人均可另行起诉确认票据权利。"
    "公示催告属非讼程序，一旦出现利害关系人申报权利即转由普通诉讼解决实体归属争议。"
    (fun f => ⟨f.interestedPartyDeclaredDuringPeriod, f.interestedPartyDeclaredDuringPeriod⟩)
    (externalFacts := ["利害关系人是否在公示催告期间向人民法院申报权利"])

theorem art232_full_tristate_spec (f : Art232Facts) :
    ((art232DeclarationTerminatesProcedure.expected f).terminateAndNotifyRequired = .established ↔
      f.interestedPartyDeclaredDuringPeriod = .established) ∧
    ((art232DeclarationTerminatesProcedure.expected f).terminateAndNotifyRequired = .negated ↔
      f.interestedPartyDeclaredDuringPeriod = .negated) ∧
    ((art232DeclarationTerminatesProcedure.expected f).applicantOrDeclarantMaySue =
      (art232DeclarationTerminatesProcedure.expected f).terminateAndNotifyRequired) := by
  simp [art232DeclarationTerminatesProcedure, LegalModel.literal]

/-! ## 第 233 条：无人申报作出除权判决及公告日起请求支付 -/

/-- 第 233 条：除权判决与请求支付权输入。 -/
@[legal_model] structure Art233Facts where
  noticePeriodExpired : FactStatus
  noOneDeclared : FactStatus
  applicantRequestedJudgment : FactStatus
  judgmentAnnounced : FactStatus
  deriving DecidableEq, Repr

/-- 第 233 条输出：应当作出宣告票据无效判决并公告通知支付人、以及自公告日起申请人有权请求支付。 -/
@[legal_model] structure Art233Outcome where
  declareBillVoidJudgmentRequired : FactStatus
  applicantRightToDemandPayment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art233ExclusionJudgment : LegalModel (Art233Facts → Art233Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 233) "1"
      "没有人申报的，人民法院应当根据申请人的申请，作出判决，宣告票据无效。判决应当公告，并通知支付人。自判决公告之日起，申请人有权向支付人请求支付。")
    "公示催告期满无人申报的，法院依申请人申请判决宣告票据无效并公告及通知支付人；自判决公告之日起申请人有权向支付人请求支付。"
    "法院不得无申请依职权直接作出除权判决；判决未公告前请求支付权尚未起算。"
    (fun f =>
      let judg := FactStatus.all [f.noticePeriodExpired, f.noOneDeclared, f.applicantRequestedJudgment]
      ⟨judg, judg.and f.judgmentAnnounced⟩)
    (externalFacts := ["公示催告期间是否已届满", "是否无人申报权利", "申请人是否提出除权判决申请", "除权判决是否已公告"])

theorem art233_full_tristate_spec (f : Art233Facts) :
    ((art233ExclusionJudgment.expected f).declareBillVoidJudgmentRequired = .established ↔
      f.noticePeriodExpired = .established ∧ f.noOneDeclared = .established ∧
      f.applicantRequestedJudgment = .established) ∧
    ((art233ExclusionJudgment.expected f).declareBillVoidJudgmentRequired = .negated ↔
      f.noticePeriodExpired = .negated ∨ f.noOneDeclared = .negated ∨
      f.applicantRequestedJudgment = .negated) ∧
    ((art233ExclusionJudgment.expected f).applicantRightToDemandPayment = .established ↔
      (f.noticePeriodExpired = .established ∧ f.noOneDeclared = .established ∧
        f.applicantRequestedJudgment = .established) ∧
      f.judgmentAnnounced = .established) ∧
    ((art233ExclusionJudgment.expected f).applicantRightToDemandPayment = .negated ↔
      (f.noticePeriodExpired = .negated ∨ f.noOneDeclared = .negated ∨
        f.applicantRequestedJudgment = .negated) ∨
      f.judgmentAnnounced = .negated) := by
  simp [art233ExclusionJudgment, LegalModel.literal,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 234 条：利害关系人因正当理由未申报的一年公历起诉救济 -/

/-- 第 234 条：除权判决后利害关系人一年内起诉输入。 -/
@[legal_model] structure Art234Facts where
  isInterestedParty : FactStatus
  justifiedReasonPreventedPreJudgmentDeclaration : FactStatus
  knownOrOughtToKnowAnnouncementDate : Ymd
  suitDate : Ymd
  filedAtRenderingCourt : FactStatus
  deriving DecidableEq, Repr

/-- 第 234 条输出：一年公历期间内及撤销除权判决之诉总体成立。 -/
@[legal_model] structure Art234Outcome where
  withinOneCalendarYear : FactStatus
  postJudgmentSuitPermitted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art234PostExclusionJudgmentSuit : LegalModel (Art234Facts → Art234Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 234) "1"
      "利害关系人因正当理由不能在判决前向人民法院申报的，自知道或者应当知道判决公告之日起一年内，可以向作出判决的人民法院起诉。")
    "利害关系人因正当理由未能在除权判决前申报的，自知道或应当知道判决公告之日起一个公历年内可向作出判决的原法院起诉。"
    "采用精确公历加年（`Ymd.addYearsClamped? 1`），不以365天近似；专属向作出除权判决的人民法院起诉。"
    (fun f =>
      let within1Y := withinCalendarYears f.knownOrOughtToKnowAnnouncementDate f.suitDate 1
      let ok := FactStatus.all [f.isInterestedParty, f.justifiedReasonPreventedPreJudgmentDeclaration,
        within1Y, f.filedAtRenderingCourt]
      ⟨within1Y, ok⟩)
    (externalFacts := ["原告是否为利害关系人", "是否存在正当理由致判决前不能申报", "知道或应当知道判决公告公历日与起诉日", "是否向作出除权判决的原法院起诉"])

theorem art234_full_tristate_spec (f : Art234Facts) :
    ((art234PostExclusionJudgmentSuit.expected f).withinOneCalendarYear = .established ↔
      f.knownOrOughtToKnowAnnouncementDate.valid = true ∧ f.suitDate.valid = true ∧
      f.suitDate.lt f.knownOrOughtToKnowAnnouncementDate = false ∧
      ∃ c, f.knownOrOughtToKnowAnnouncementDate.addYearsClamped? 1 = some c ∧ f.suitDate.le c = true) ∧
    ((art234PostExclusionJudgmentSuit.expected f).withinOneCalendarYear = .negated ↔
      f.knownOrOughtToKnowAnnouncementDate.valid = true ∧ f.suitDate.valid = true ∧
      f.suitDate.lt f.knownOrOughtToKnowAnnouncementDate = false ∧
      ∃ c, f.knownOrOughtToKnowAnnouncementDate.addYearsClamped? 1 = some c ∧ f.suitDate.le c = false) ∧
    ((art234PostExclusionJudgmentSuit.expected f).postJudgmentSuitPermitted = .established ↔
      f.isInterestedParty = .established ∧
      f.justifiedReasonPreventedPreJudgmentDeclaration = .established ∧
      (art234PostExclusionJudgmentSuit.expected f).withinOneCalendarYear = .established ∧
      f.filedAtRenderingCourt = .established) ∧
    ((art234PostExclusionJudgmentSuit.expected f).postJudgmentSuitPermitted = .negated ↔
      f.isInterestedParty = .negated ∨
      f.justifiedReasonPreventedPreJudgmentDeclaration = .negated ∨
      (art234PostExclusionJudgmentSuit.expected f).withinOneCalendarYear = .negated ∨
      f.filedAtRenderingCourt = .negated) := by
  simp [art234PostExclusionJudgmentSuit, LegalModel.literal, withinCalendarYears_spec,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff]

/-! ## 匿名临界回归样例 -/

example : (art230StopPaymentAndSixtyDayNotice.expected
    ⟨.established, .established, ⟨2024, 3, 1⟩, ⟨2024, 3, 4⟩, some 60⟩).allMeasuresCompliant = .established := by decide
example : (art230StopPaymentAndSixtyDayNotice.expected
    ⟨.established, .established, ⟨2024, 3, 1⟩, ⟨2024, 3, 4⟩, some 59⟩).noticePeriodAtLeastSixtyDays = .negated := by decide
example : (art234PostExclusionJudgmentSuit.expected
    ⟨.established, .established, ⟨2024, 2, 29⟩, ⟨2025, 2, 28⟩, .established⟩).postJudgmentSuitPermitted = .established := by decide
example : (art234PostExclusionJudgmentSuit.expected
    ⟨.established, .established, ⟨2024, 2, 29⟩, ⟨2025, 3, 1⟩, .established⟩).postJudgmentSuitPermitted = .negated := by decide

end CnLaw.Semantics.Procedural.CivilProcedurePart2.PaymentOrderAndPublicNotice
