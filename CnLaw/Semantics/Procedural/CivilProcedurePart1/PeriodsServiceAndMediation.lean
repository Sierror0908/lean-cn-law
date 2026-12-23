import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Procedural.CivilProcedurePart1.GeneralPrinciples

/-!
# 《中华人民共和国民事诉讼法》第七章期间、送达与第八章调解（第85—102条）

- 官方法源：《中华人民共和国民事诉讼法》（2023年修正，2024年1月1日施行，`cn_09_003`）。
- 覆盖范围：
  - 第七章 第一节 期间（第85—86条）：法定期间/指定期间、起算时日不计、法定休假日顺延至次日、在途时间扣除与期满前交邮不过期、障碍消除后十日内申请顺延；
  - 第七章 第二节 送达（第87—95条）：送达回证、直接送达与代收人签收、留置送达双路径、电子送达及纸质文书请求权、委托/邮寄送达、军人/监所/强制性教育机构转交送达、公告送达三十日及起算日双候选读法分歧证明；
  - 第八章 调解（第96—102条）：自愿事实清楚调解、独任/合议主持与简便通知、邀请协助、双方自愿与内容合法底线、调解书签收生效、四类可不制作调解书案件笔录签章生效、调解未成或送达前反悔及时判决。
- 共计 18 条；第85、86、95条复用 `CnLaw.TimePeriod.computePeriodEnd` 精确公历运算，第95条并列两项 `.unverified` 候选解释并证出非空分歧域。
-/

namespace CnLaw.Semantics.Procedural.CivilProcedurePart1.PeriodsServiceAndMediation

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.TimePeriod CnLaw.Interpretation
open CnLaw.Semantics.Procedural.CivilProcedurePart1.GeneralPrinciples

/-! ## 第七章 第一节 期间（第85—86条） -/

/-- 第85条第1款明列的两类诉讼期间来源。 -/
@[legal_model, legal_non_action] inductive Art85PeriodSource where
  | statutoryPeriod
  | courtDesignatedPeriod
  deriving DecidableEq, Repr

/-- 第85条期间类别清单。 -/
@[legal_model] def art85PeriodSources : LegalModel (List Art85PeriodSource) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 85, "1"⟩, "期间包括法定期间和人民法院指定的期间。"⟩)
    "民事诉讼期间涵盖法定期间与人民法院指定期间两类，统一适用第85条第2至4款计期、休假日顺延与交邮规则。"
    "两类期间均服从相同的起算日排除、休假日顺延与在途扣除规则。"
    [.statutoryPeriod, .courtDesignatedPeriod]

/-- 第85条期间类别原文词项映射。 -/
@[legal_model] def art85PeriodSourcesMapping :
    LegalModel.EnumerationMapping art85PeriodSources :=
  art85PeriodSources.mapAtoms [
    ("法定期间", .statutoryPeriod),
    ("人民法院指定的期间", .courtDesignatedPeriod)
  ]

/-- 第85条核验输入：起算日、期间规格、法定休假日历、实际交付/交邮日及是否按期满前交邮寄出。 -/
@[legal_model] structure Art85Facts where
  source : Art85PeriodSource
  startDate : Ymd
  spec : PeriodSpec
  schedule : DaySchedule
  submissionOrPostmarkDate : Ymd
  mailedBeforeExpiration : FactStatus

/-- 第85条双轨输出：精确公历届满日（起算日不计+休假日顺延至节后首工作日）、是否在期满前送达或交邮不过期。 -/
@[legal_model] structure Art85Result where
  computedDueDate : TimeOutcome Ymd
  timelyOrNotExpired : FactStatus
  deriving DecidableEq, Repr

/-- 第85条：期间开始之日不计入、末日为法定休假日顺延至节后首工作日、期满前交邮不算过期。 -/
@[legal_model] def art85Model : LegalModel (Art85Facts → Art85Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 85, "2"⟩,
      "期间以时、日、月、年计算。期间开始的时和日，不计算在期间内。"⟩)
    "期间按精确公历计算且不计入开始之日；最后一日遇法定休假日自动顺延至节后首个工作日；诉讼文书在期满前交邮的不算过期。"
    "委托 `TimePeriod.computePeriodEnd`（`StartRule.excludeStartDay` + `HolidayPolicy.rolloverToNextWorkday`）；日期无效或日历未定保留未决。"
    (fun f =>
      let due := computePeriodEnd f.startDate f.spec .excludeStartDay .rolloverToNextWorkday f.schedule
      let onTime :=
        match due with
        | .determined d => optBoolToFact (ymdLe? f.submissionOrPostmarkDate d)
        | .unknown _ => .undetermined
      { computedDueDate := due
        timelyOrNotExpired := onTime.or f.mailedBeforeExpiration })
    (supporting := [
      .related art85PeriodSources.reading.source "第85条第1款法定期间与指定期间",
      .related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 85, "3"⟩,
        "期间届满的最后一日是法定休假日的，以法定休假日后的第一日为期间届满的日期。"⟩)
        "第85条第3款法定休假日顺延规则",
      .related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 85, "4"⟩,
        "期间不包括在途时间，诉讼文书在期满前交邮的，不算过期。"⟩)
        "第85条第4款在途时间扣除与期满前交邮不过期"
    ])
    (externalFacts := ["起算日、期间规格、适用法定休假日历、提交/交邮日期及是否于期满前交邮。"])

/-- 第85条全称计算等式与期满前交邮不过期定理。 -/
theorem art85_period_computation_iff (f : Art85Facts) :
    (art85Model.expected f).computedDueDate =
      computePeriodEnd f.startDate f.spec .excludeStartDay .rolloverToNextWorkday f.schedule ∧
    ((art85Model.expected f).timelyOrNotExpired = .established ↔
      (match computePeriodEnd f.startDate f.spec .excludeStartDay .rolloverToNextWorkday f.schedule with
       | .determined d => optBoolToFact (ymdLe? f.submissionOrPostmarkDate d)
       | .unknown _ => .undetermined) = .established ∨
      f.mailedBeforeExpiration = .established) ∧
    ((art85Model.expected f).timelyOrNotExpired = .negated ↔
      (match computePeriodEnd f.startDate f.spec .excludeStartDay .rolloverToNextWorkday f.schedule with
       | .determined d => optBoolToFact (ymdLe? f.submissionOrPostmarkDate d)
       | .unknown _ => .undetermined) = .negated ∧
      f.mailedBeforeExpiration = .negated) := by
  simp only [art85Model, LegalModel.literal, factOr_eq_established_iff,
    factOr_eq_negated_iff, and_self]

/-- 第85条法定休假日顺延具体边界见证：2024-04-26 起算 5 日原届满日 2024-05-01（休假），顺延至 2024-05-02。 -/
theorem art85_holiday_rollover_witness :
    let laborDayOff : DaySchedule := fun d =>
      if d = ⟨2024, 5, 1⟩ then .statutoryHoliday else .workday
    (art85Model.expected
      { source := .statutoryPeriod
        startDate := ⟨2024, 4, 26⟩
        spec := .days 5
        schedule := laborDayOff
        submissionOrPostmarkDate := ⟨2024, 5, 2⟩
        mailedBeforeExpiration := .negated }).computedDueDate = .determined ⟨2024, 5, 2⟩ ∧
    (art85Model.expected
      { source := .statutoryPeriod
        startDate := ⟨2024, 4, 26⟩
        spec := .days 5
        schedule := laborDayOff
        submissionOrPostmarkDate := ⟨2024, 5, 2⟩
        mailedBeforeExpiration := .negated }).timelyOrNotExpired = .established ∧
    (art85Model.expected
      { source := .statutoryPeriod
        startDate := ⟨2024, 4, 26⟩
        spec := .days 5
        schedule := laborDayOff
        submissionOrPostmarkDate := ⟨2024, 5, 3⟩
        mailedBeforeExpiration := .negated }).timelyOrNotExpired = .negated := by
  decide

/-- 第86条核验输入：因不可抗拒事由或其他正当理由耽误期限及障碍消除后十日内申请顺延。 -/
@[legal_model] structure Art86Facts where
  irresistibleCause : FactStatus
  otherJustifiableReason : FactStatus
  missedDeadlineDueToObstacle : FactStatus
  obstacleRemovedDate : Ymd
  applicationDate : Ymd
  schedule : DaySchedule
  courtApprovedExtension : FactStatus

/-- 第86条双轨输出：十日内申请顺延资格成立、经法院准许顺延生效。 -/
@[legal_model] structure Art86Result where
  extensionApplicationTimelyAndEligible : FactStatus
  extensionGranted : FactStatus
  deriving DecidableEq, Repr

/-- 第86条：因不可抗拒事由或其他正当理由耽误期限，在障碍消除后十日内可申请顺延，是否准许由法院决定。 -/
@[legal_model] def art86Model : LegalModel (Art86Facts → Art86Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 86, "1"⟩,
      "当事人因不可抗拒的事由或者其他正当理由耽误期限的，在障碍消除后的十日内，可以申请顺延期限，是否准许，由人民法院决定。"⟩)
    "因不可抗拒事由或其他正当理由耽误期限的，在障碍消除后精确十日内具备申请顺延资格；最终顺延生效须经人民法院决定准许。"
    "十日窗口委托 `TimePeriod.computePeriodEnd (.days 10)` 按第85条排除起算日与休假日顺延规则精确计算。"
    (fun f =>
      let withinTenDays :=
        match computePeriodEnd f.obstacleRemovedDate (.days 10) .excludeStartDay .rolloverToNextWorkday f.schedule with
        | .determined due => optBoolToFact (ymdLe? f.applicationDate due)
        | .unknown _ => .undetermined
      let eligible :=
        (f.irresistibleCause.or f.otherJustifiableReason).and
          (f.missedDeadlineDueToObstacle.and withinTenDays)
      { extensionApplicationTimelyAndEligible := eligible
        extensionGranted := eligible.and f.courtApprovedExtension })
    (externalFacts := ["是否因不可抗拒事由或其他正当理由耽误期限、障碍消除日、申请日、法定休假日历及法院是否准许。"])

/-- 第86条全称双轨定理及十日精确边界见证。 -/
theorem art86_extension_application_iff (f : Art86Facts) :
    (art86Model.expected f).extensionApplicationTimelyAndEligible =
      ((f.irresistibleCause.or f.otherJustifiableReason).and
        (f.missedDeadlineDueToObstacle.and
          (match computePeriodEnd f.obstacleRemovedDate (.days 10) .excludeStartDay .rolloverToNextWorkday f.schedule with
           | .determined due => optBoolToFact (ymdLe? f.applicationDate due)
           | .unknown _ => .undetermined))) ∧
    ((art86Model.expected f).extensionGranted = .established ↔
      (art86Model.expected f).extensionApplicationTimelyAndEligible = .established ∧
      f.courtApprovedExtension = .established) ∧
    ((art86Model.expected f).extensionGranted = .negated ↔
      (art86Model.expected f).extensionApplicationTimelyAndEligible = .negated ∨
      f.courtApprovedExtension = .negated) := by
  simp only [art86Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-- 第86条十日窗口边界见证：2024-03-01 障碍消除，2024-03-11 申请按期、2024-03-12 逾期。 -/
theorem art86_ten_day_window_boundaries :
    (art86Model.expected
      { irresistibleCause := .established
        otherJustifiableReason := .negated
        missedDeadlineDueToObstacle := .established
        obstacleRemovedDate := ⟨2024, 3, 1⟩
        applicationDate := ⟨2024, 3, 11⟩
        schedule := calendarOnlySchedule
        courtApprovedExtension := .established }).extensionGranted = .established ∧
    (art86Model.expected
      { irresistibleCause := .established
        otherJustifiableReason := .negated
        missedDeadlineDueToObstacle := .established
        obstacleRemovedDate := ⟨2024, 3, 1⟩
        applicationDate := ⟨2024, 3, 12⟩
        schedule := calendarOnlySchedule
        courtApprovedExtension := .established }).extensionApplicationTimelyAndEligible = .negated := by
  decide

/-! ## 第七章 第二节 送达（第87—95条） -/

/-- 第87条核验输入：送达回证、收到日期记载及受送达人签名或盖章。 -/
@[legal_model] structure Art87Facts where
  serviceReceiptPresent : FactStatus
  receiptDateRecorded : FactStatus
  recipientSignedOrSealed : FactStatus

/-- 第87条：送达诉讼文书必须有送达回证，受送达人记明收到日期并签名或盖章。 -/
@[legal_model] def art87Model : LegalModel (Art87Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 87, "1"⟩,
      "送达诉讼文书必须有送达回证，由受送达人在送达回证上记明收到日期，签名或者盖章。"⟩)
    "有效签收送达须具备送达回证、记明收到日期及受送达人签名或盖章三项要件，以签收日期为送达日期。"
    "留置送达、电子送达、公告送达等特殊送达日期规则分别由第89、90、95条规范。"
    (fun f => f.serviceReceiptPresent.and (f.receiptDateRecorded.and f.recipientSignedOrSealed))
    (supporting := [.related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 87, "2"⟩, "受送达人在送达回证上的签收日期为送达日期。"⟩)
      "第87条第2款签收日期为送达日期"])
    (externalFacts := ["是否有送达回证、是否记明收到日期以及受送达人是否签名或盖章。"])

/-- 第87条全称充要定理。 -/
theorem art87_service_receipt_iff (f : Art87Facts) :
    (art87Model.expected f = .established ↔
      f.serviceReceiptPresent = .established ∧
      f.receiptDateRecorded = .established ∧
      f.recipientSignedOrSealed = .established) ∧
    (art87Model.expected f = .negated ↔
      f.serviceReceiptPresent = .negated ∨
      f.receiptDateRecorded = .negated ∨
      f.recipientSignedOrSealed = .negated) := by
  simp only [art87Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-- 第88条明列的直接送达及法定代收人签收主体类别。 -/
@[legal_model, legal_non_action] inductive Art88DirectServiceRecipient where
  | recipientSelf
  | cohabitingAdultFamilyMember
  | legalRepOrPrincipalOrMailHandler
  | litigationAgent
  | designatedReceiver
  deriving DecidableEq, Repr

/-- 第88条直接送达签收主体清单。 -/
@[legal_model] def art88Recipients : LegalModel (List Art88DirectServiceRecipient) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 88, "1"⟩,
      "送达诉讼文书，应当直接送交受送达人。受送达人是公民的，本人不在交他的同住成年家属签收；受送达人是法人或者其他组织的，应当由法人的法定代表人、其他组织的主要负责人或者该法人、组织负责收件的人签收；受送达人有诉讼代理人的，可以送交其代理人签收；受送达人已向人民法院指定代收人的，送交代收人签收。"⟩)
    "直接送达区分受送达人本人、本人不在时的同住成年家属、法人/其他组织法定代表人/主要负责人/收件人、诉讼代理人及指定代收人五类适格签收主体。"
    "第88条第2款明确该等代收人在送达回证上签收的日期即为送达日期。"
    [.recipientSelf, .cohabitingAdultFamilyMember, .legalRepOrPrincipalOrMailHandler,
      .litigationAgent, .designatedReceiver]

/-- 第88条签收主体原文词项映射。 -/
@[legal_model] def art88RecipientsMapping : LegalModel.EnumerationMapping art88Recipients :=
  art88Recipients.mapAtoms [
    ("受送达人", .recipientSelf),
    ("同住成年家属", .cohabitingAdultFamilyMember),
    ("法人的法定代表人、其他组织的主要负责人或者该法人、组织负责收件的人", .legalRepOrPrincipalOrMailHandler),
    ("代理人", .litigationAgent),
    ("代收人", .designatedReceiver)
  ]

/-- 第88条核验输入。 -/
@[legal_model] structure Art88Facts where
  recipientKind : Art88DirectServiceRecipient
  citizenAbsentForFamilySubstitute : FactStatus
  signedOnServiceReceipt : FactStatus

/-- 第88条：直接送达及代收人签收效力判定（公民同住成年家属代收以本人不在为前提）。 -/
@[legal_model] def art88Model : LegalModel (Art88Facts → FactStatus) :=
  art88Recipients.withExpected
    (fun f =>
      match f.recipientKind with
      | .cohabitingAdultFamilyMember =>
          f.citizenAbsentForFamilySubstitute.and f.signedOnServiceReceipt
      | .recipientSelf | .legalRepOrPrincipalOrMailHandler | .litigationAgent | .designatedReceiver =>
          f.signedOnServiceReceipt)
    (conclusion := "公民同住成年家属代收须满足本人不在且在送达回证上签收；其余四类适格主体在送达回证上签收即完成直接送达。")

/-- 第88条全称分类充要定理。 -/
theorem art88_direct_service_iff (f : Art88Facts) :
    (art88Model.expected f = .established ↔
      match f.recipientKind with
      | .cohabitingAdultFamilyMember =>
          f.citizenAbsentForFamilySubstitute = .established ∧ f.signedOnServiceReceipt = .established
      | _ => f.signedOnServiceReceipt = .established) ∧
    (art88Model.expected f = .negated ↔
      match f.recipientKind with
      | .cohabitingAdultFamilyMember =>
          f.citizenAbsentForFamilySubstitute = .negated ∨ f.signedOnServiceReceipt = .negated
      | _ => f.signedOnServiceReceipt = .negated) := by
  cases hk : f.recipientKind <;>
    simp only [art88Model, LegalModel.withExpected, hk, FactStatus.and_eq_established_iff,
      factAnd_eq_negated_iff, and_self]

/-- 第89条核验输入：留置送达双合法路径（见证人签章留置 vs 拍照/录像留置）。 -/
@[legal_model] structure Art89Facts where
  recipientOrAdultFamilyRefused : FactStatus
  leftAtRecipientsDomicile : FactStatus
  witnessInvitedAndReceiptSignedByServerAndWitness : FactStatus
  processRecordedByPhotoOrVideo : FactStatus

/-- 第89条：拒收诉讼文书时经见证人签章留置或拍照录像记录留置，即视为送达。 -/
@[legal_model] def art89Model : LegalModel (Art89Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 89, "1"⟩,
      "受送达人或者他的同住成年家属拒绝接收诉讼文书的，送达人可以邀请有关基层组织或者所在单位的代表到场，说明情况，在送达回证上记明拒收事由和日期，由送达人、见证人签名或者盖章，把诉讼文书留在受送达人的住所；也可以把诉讼文书留在受送达人的住所，并采用拍照、录像等方式记录送达过程，即视为送达。"⟩)
    "存在拒收且将文书留在受送达人住所，同时完成见证人到场签章记录或拍照录像记录过程之一，即视为送达。"
    "两项留证方式呈析取关系，但拒收与留置住所为共同前置要件。"
    (fun f =>
      f.recipientOrAdultFamilyRefused.and
        (f.leftAtRecipientsDomicile.and
          (f.witnessInvitedAndReceiptSignedByServerAndWitness.or f.processRecordedByPhotoOrVideo)))
    (externalFacts := ["是否拒收、文书是否留在受送达人住所、是否经见证人签章记明或采用拍照录像记录送达过程。"])

/-- 第89条全称充要定理。 -/
theorem art89_leaving_service_iff (f : Art89Facts) :
    (art89Model.expected f = .established ↔
      f.recipientOrAdultFamilyRefused = .established ∧
      f.leftAtRecipientsDomicile = .established ∧
      (f.witnessInvitedAndReceiptSignedByServerAndWitness = .established ∨
       f.processRecordedByPhotoOrVideo = .established)) ∧
    (art89Model.expected f = .negated ↔
      f.recipientOrAdultFamilyRefused = .negated ∨
      f.leftAtRecipientsDomicile = .negated ∨
      (f.witnessInvitedAndReceiptSignedByServerAndWitness = .negated ∧
       f.processRecordedByPhotoOrVideo = .negated)) := by
  simp only [art89Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff, and_self]

/-- 第90条核验输入：电子送达（须同意且可确认收悉；三大裁判文书受送达人请求纸质件法院应当提供）。 -/
@[legal_model] structure Art90Facts where
  recipientConsented : FactStatus
  electronicChannelConfirmsReceipt : FactStatus
  arrivedAtSpecificSystem : FactStatus
  isJudgmentRulingOrMediationStatement : FactStatus
  recipientRequestedPaperCopy : FactStatus

/-- 第90条双轨输出：电子送达有效完成、法院应当提供纸质裁判文书。 -/
@[legal_model] structure Art90Result where
  electronicServiceValid : FactStatus
  courtMustProvidePaperCopy : FactStatus
  deriving DecidableEq, Repr

/-- 第90条：经同意以可确认收悉的电子方式送达（以到达特定系统之日为送达日），并保障三大文书纸质件请求权。 -/
@[legal_model] def art90Model : LegalModel (Art90Facts → Art90Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 90, "1"⟩,
      "经受送达人同意，人民法院可以采用能够确认其收悉的电子方式送达诉讼文书。通过电子方式送达的判决书、裁定书、调解书，受送达人提出需要纸质文书的，人民法院应当提供。"⟩)
    "电子送达须经受送达人同意、采用可确认收悉方式并到达受送达人特定系统；电子送达判决书、裁定书、调解书且受送达人请求纸质文书时，法院应当提供。"
    "2021年修正后三大裁判文书已允许电子送达，但配套保留受送达人的纸质文书请求权。"
    (fun f =>
      let valid := f.recipientConsented.and (f.electronicChannelConfirmsReceipt.and f.arrivedAtSpecificSystem)
      { electronicServiceValid := valid
        courtMustProvidePaperCopy :=
          valid.and (f.isJudgmentRulingOrMediationStatement.and f.recipientRequestedPaperCopy) })
    (supporting := [.related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 90, "2"⟩,
      "采用前款方式送达的，以送达信息到达受送达人特定系统的日期为送达日期。"⟩)
      "第90条第2款电子送达生效日期"])
    (externalFacts := ["受送达人同意状态、电子渠道可确认收悉性、到达特定系统状态、文书类型及是否提出纸质文书请求。"])

/-- 第90条全称双轨充要定理。 -/
theorem art90_electronic_service_iff (f : Art90Facts) :
    ((art90Model.expected f).electronicServiceValid = .established ↔
      f.recipientConsented = .established ∧
      f.electronicChannelConfirmsReceipt = .established ∧
      f.arrivedAtSpecificSystem = .established) ∧
    ((art90Model.expected f).electronicServiceValid = .negated ↔
      f.recipientConsented = .negated ∨
      f.electronicChannelConfirmsReceipt = .negated ∨
      f.arrivedAtSpecificSystem = .negated) ∧
    ((art90Model.expected f).courtMustProvidePaperCopy = .established ↔
      f.recipientConsented = .established ∧
      f.electronicChannelConfirmsReceipt = .established ∧
      f.arrivedAtSpecificSystem = .established ∧
      f.isJudgmentRulingOrMediationStatement = .established ∧
      f.recipientRequestedPaperCopy = .established) ∧
    ((art90Model.expected f).courtMustProvidePaperCopy = .negated ↔
      f.recipientConsented = .negated ∨
      f.electronicChannelConfirmsReceipt = .negated ∨
      f.arrivedAtSpecificSystem = .negated ∨
      f.isJudgmentRulingOrMediationStatement = .negated ∨
      f.recipientRequestedPaperCopy = .negated) := by
  simp only [art90Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_assoc, or_assoc, and_self]

/-- 第91条核验输入：直接送达有困难时的委托送达与邮寄送达。 -/
@[legal_model] structure Art91Facts where
  directServiceDifficult : FactStatus
  entrustedToOtherCourt : FactStatus
  servedByPostWithReceiptDate : FactStatus

/-- 第91条：直接送达有困难时可委托其他法院代为送达或邮寄送达（以回执注明收件日为送达日）。 -/
@[legal_model] def art91Model : LegalModel (Art91Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 91, "1"⟩,
      "直接送达诉讼文书有困难的，可以委托其他人民法院代为送达，或者邮寄送达。邮寄送达的，以回执上注明的收件日期为送达日期。"⟩)
    "直接送达确有困难时，采用委托其他法院代为送达或邮寄送达（凭回执注明收件日）之一即为合法送达方式。"
    "两项替代方式呈析取关系，均以直接送达有困难为前提。"
    (fun f => f.directServiceDifficult.and (f.entrustedToOtherCourt.or f.servedByPostWithReceiptDate))
    (externalFacts := ["直接送达是否有困难、是否委托其他法院代为送达或完成邮寄送达回执签收。"])

/-- 第91条全称充要定理。 -/
theorem art91_entrusted_and_postal_service_iff (f : Art91Facts) :
    (art91Model.expected f = .established ↔
      f.directServiceDifficult = .established ∧
      (f.entrustedToOtherCourt = .established ∨ f.servedByPostWithReceiptDate = .established)) ∧
    (art91Model.expected f = .negated ↔
      f.directServiceDifficult = .negated ∨
      (f.entrustedToOtherCourt = .negated ∧ f.servedByPostWithReceiptDate = .negated)) := by
  simp only [art91Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff, and_self]

/-- 第92条核验输入：军人转交送达。 -/
@[legal_model] structure Art92Facts where
  recipientIsMilitaryPersonnel : FactStatus
  forwardedViaRegimentOrAbovePoliticalOrgan : FactStatus

/-- 第92条：受送达人是军人的，通过其所在部队团以上单位的政治机关转交。 -/
@[legal_model] def art92Model : LegalModel (Art92Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 92, "1"⟩, "受送达人是军人的，通过其所在部队团以上单位的政治机关转交。"⟩)
    "向军人送达诉讼文书须通过其所在部队团以上单位的政治机关转交。"
    "转交后的立即交签义务及送达日期适用第94条。"
    (fun f => f.recipientIsMilitaryPersonnel.and f.forwardedViaRegimentOrAbovePoliticalOrgan)
    (externalFacts := ["受送达人是否为军人、是否通过所在部队团以上单位政治机关转交。"])

/-- 第92条全称充要定理。 -/
theorem art92_military_service_iff (f : Art92Facts) :
    (art92Model.expected f = .established ↔
      f.recipientIsMilitaryPersonnel = .established ∧
      f.forwardedViaRegimentOrAbovePoliticalOrgan = .established) ∧
    (art92Model.expected f = .negated ↔
      f.recipientIsMilitaryPersonnel = .negated ∨
      f.forwardedViaRegimentOrAbovePoliticalOrgan = .negated) := by
  simp only [art92Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-- 第93条核验输入：被监禁人或被采取强制性教育措施人的转交送达。 -/
@[legal_model] structure Art93Facts where
  recipientImprisoned : FactStatus
  forwardedViaPrisonOrDetentionHouse : FactStatus
  recipientUnderCompulsoryEducation : FactStatus
  forwardedViaCompulsoryEducationInstitution : FactStatus

/-- 第93条双轨输出：被监禁人经监所转交合规、强制性教育措施人员经机构转交合规。 -/
@[legal_model] structure Art93Result where
  imprisonedForwardingValid : FactStatus
  compulsoryEducationForwardingValid : FactStatus
  deriving DecidableEq, Repr

/-- 第93条：被监禁的通过所在监所转交；被采取强制性教育措施的通过所在强制性教育机构转交。 -/
@[legal_model] def art93Model : LegalModel (Art93Facts → Art93Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 93, "1"⟩, "受送达人被监禁的，通过其所在监所转交。"⟩)
    "被监禁人须经所在监所转交，被采取强制性教育措施人须经所在强制性教育机构转交。"
    "两款分轨刻画，均衔接第94条签收日期规则。"
    (fun f =>
      { imprisonedForwardingValid := f.recipientImprisoned.and f.forwardedViaPrisonOrDetentionHouse
        compulsoryEducationForwardingValid :=
          f.recipientUnderCompulsoryEducation.and f.forwardedViaCompulsoryEducationInstitution })
    (supporting := [.related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 93, "2"⟩,
      "受送达人被采取强制性教育措施的，通过其所在强制性教育机构转交。"⟩)
      "第93条第2款强制性教育机构转交送达"])
    (externalFacts := ["受送达人是否被监禁或采取强制性教育措施及是否通过对应法定机构转交。"])

/-- 第93条全称双轨充要定理。 -/
theorem art93_custodial_forwarding_service_iff (f : Art93Facts) :
    ((art93Model.expected f).imprisonedForwardingValid = .established ↔
      f.recipientImprisoned = .established ∧ f.forwardedViaPrisonOrDetentionHouse = .established) ∧
    ((art93Model.expected f).imprisonedForwardingValid = .negated ↔
      f.recipientImprisoned = .negated ∨ f.forwardedViaPrisonOrDetentionHouse = .negated) ∧
    ((art93Model.expected f).compulsoryEducationForwardingValid = .established ↔
      f.recipientUnderCompulsoryEducation = .established ∧
      f.forwardedViaCompulsoryEducationInstitution = .established) ∧
    ((art93Model.expected f).compulsoryEducationForwardingValid = .negated ↔
      f.recipientUnderCompulsoryEducation = .negated ∨
      f.forwardedViaCompulsoryEducationInstitution = .negated) := by
  simp only [art93Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-- 第94条核验输入：代为转交机关/单位收到后立即交受送达人签收。 -/
@[legal_model] structure Art94Facts where
  forwardingOrganReceivedDocument : FactStatus
  immediatelyHandedToRecipient : FactStatus
  recipientSignedOnServiceReceipt : FactStatus

/-- 第94条：代为转交机关单位必须立即交受送达人签收，以在送达回证上的签收日期为送达日期。 -/
@[legal_model] def art94Model : LegalModel (Art94Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 94, "1"⟩,
      "代为转交的机关、单位收到诉讼文书后，必须立即交受送达人签收，以在送达回证上的签收日期，为送达日期。"⟩)
    "转交送达须由代为转交机关/单位收文后立即交受送达人并在送达回证上签收，以该签收日为送达日期。"
    "统一适用于第92、93条转交送达情形。"
    (fun f =>
      f.forwardingOrganReceivedDocument.and
        (f.immediatelyHandedToRecipient.and f.recipientSignedOnServiceReceipt))
    (externalFacts := ["转交机关单位是否收文、是否立即转交受送达人以及受送达人是否在送达回证上签收。"])

/-- 第94条全称充要定理。 -/
theorem art94_forwarding_delivery_iff (f : Art94Facts) :
    (art94Model.expected f = .established ↔
      f.forwardingOrganReceivedDocument = .established ∧
      f.immediatelyHandedToRecipient = .established ∧
      f.recipientSignedOnServiceReceipt = .established) ∧
    (art94Model.expected f = .negated ↔
      f.forwardingOrganReceivedDocument = .negated ∨
      f.immediatelyHandedToRecipient = .negated ∨
      f.recipientSignedOnServiceReceipt = .negated) := by
  simp only [art94Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-! ### 第95条：公告送达（三十日与起算日双候选解释分歧证明） -/

/-- 第95条核验输入：公告送达前置条件、案卷记录义务及发出公告日与核验日。 -/
@[legal_model] structure Art95Facts where
  recipientWhereaboutsUnknown : FactStatus
  otherServiceMethodsImpossible : FactStatus
  reasonAndProcessRecordedInFile : FactStatus
  announcementDate : Ymd
  checkDate : Ymd
  schedule : DaySchedule

/-- 第95条双轨输出：公告送达前提与案卷记录合规、按第85条第2款（排除发出当日）满30日视为送达。 -/
@[legal_model] structure Art95Result where
  announcementPrerequisiteAndRecordValid : FactStatus
  deemedServedExcludeStartDay : FactStatus
  deriving DecidableEq, Repr

/-- 第95条：下落不明或本节其他方式无法送达时公告送达，案卷须记明原因和经过；自发出公告之日起经过三十日视为送达。 -/
@[legal_model] def art95Model : LegalModel (Art95Facts → Art95Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 95, "1"⟩,
      "受送达人下落不明，或者用本节规定的其他方式无法送达的，公告送达。自发出公告之日起，经过三十日，即视为送达。"⟩)
    "公告送达须满足下落不明或其他法定送达方式均无法送达且案卷记明原因经过；满30日即视为送达（主基准按第85条第2款排除发出当日计算，并在下方并列包含当日候选读法供法学复核）。"
    "2021年修正已将公告送达期由六十日缩短为三十日。"
    (fun f =>
      let prereq :=
        (f.recipientWhereaboutsUnknown.or f.otherServiceMethodsImpossible).and
          f.reasonAndProcessRecordedInFile
      let reached30 :=
        match computePeriodEnd f.announcementDate (.days 30) .excludeStartDay .noRollover f.schedule with
        | .determined due => optBoolToFact (ymdLe? due f.checkDate)
        | .unknown _ => .undetermined
      { announcementPrerequisiteAndRecordValid := prereq
        deemedServedExcludeStartDay := prereq.and reached30 })
    (supporting := [
      .related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 95, "2"⟩, "公告送达，应当在案卷中记明原因和经过。"⟩)
        "第95条第2款案卷记明原因与经过",
      .related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 85, "2"⟩, "期间以时、日、月、年计算。期间开始的时和日，不计算在期间内。"⟩)
        "第85条第2款起算日不计入一般规则"
    ])
    (externalFacts := ["受送达人是否下落不明或无法以其他方式送达、案卷是否记明原因经过、发出公告日与核验日。"])

/-- 第95条全称前提与主基准定理。 -/
theorem art95_public_announcement_service_iff (f : Art95Facts) :
    ((art95Model.expected f).announcementPrerequisiteAndRecordValid = .established ↔
      (f.recipientWhereaboutsUnknown = .established ∨ f.otherServiceMethodsImpossible = .established) ∧
      f.reasonAndProcessRecordedInFile = .established) ∧
    ((art95Model.expected f).announcementPrerequisiteAndRecordValid = .negated ↔
      (f.recipientWhereaboutsUnknown = .negated ∧ f.otherServiceMethodsImpossible = .negated) ∨
      f.reasonAndProcessRecordedInFile = .negated) ∧
    ((art95Model.expected f).deemedServedExcludeStartDay =
      (((f.recipientWhereaboutsUnknown.or f.otherServiceMethodsImpossible).and
          f.reasonAndProcessRecordedInFile).and
        (match computePeriodEnd f.announcementDate (.days 30) .excludeStartDay .noRollover f.schedule with
         | .determined due => optBoolToFact (ymdLe? due f.checkDate)
         | .unknown _ => .undetermined))) := by
  simp only [art95Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff, and_self]

/-- 第95条公告送达三十日起算日双候选读法对照场景。 -/
@[legal_model] structure Art95StartDayCase where
  announcementDate : Ymd
  checkDate : Ymd
  deriving DecidableEq, Repr

/-- 第95条双候选读法并行结果结构（非条文明列，属模型对照输出）。 -/
@[legal_auxiliary "第95条公告送达起算日双候选读法并行输出结构"]
structure Art95DualStartDayResult where
  servedIfExcludeStartDay : Option Bool
  servedIfIncludeStartDay : Option Bool
  deriving DecidableEq, Repr

/-- 第95条起算日双候选并行求值：在无休假日顺延基线上对照排除发出当日（体系衔接第85条第2款）与包含发出当日（字面“自发出公告之日起”）。 -/
@[legal_model] def art95StartDayDualEval : LegalModel (Art95StartDayCase → Art95DualStartDayResult) :=
  LegalModel.literal
    art95Model.reading.source
    "第95条原文“自发出公告之日起，经过三十日，即视为送达”与第85条第2款“期间开始的时和日，不计算在期间内”并存时，并行刻画排除发出当日与包含发出当日两种读法。"
    "两项候选均标为 `.unverified` 留交法学复核，不自动择边。"
    (methods := [.literal, .systematic])
    (fun c =>
      let check (rule : StartRule) : Option Bool :=
        match computePeriodEnd c.announcementDate (.days 30) rule .noRollover calendarOnlySchedule with
        | .determined due => ymdLe? due c.checkDate
        | .unknown _ => none
      { servedIfExcludeStartDay := check .excludeStartDay
        servedIfIncludeStartDay := check .includeStartDay })

/-- 第95条候选解释对容器。 -/
@[legal_auxiliary "第95条双候选解释并行容器"]
structure Art95StartDayCandidatePair where
  excludeStartDay : Candidate Art95StartDayCase
  includeStartDay : Candidate Art95StartDayCase

/-- 第95条公告送达起算日两项 `.unverified` 候选解释（非重言对照）。 -/
@[legal_model] def art95StartDayCandidates : LegalModel Art95StartDayCandidatePair :=
  art95StartDayDualEval.withExpected
    { excludeStartDay :=
        { id := "cn_09_003_art95_exclude_start_day"
          provisionId := "cn_09_003#art95_1"
          methods := [.systematic]
          basis :=
            { kind := .statutoryText
              sourceTitle := "中华人民共和国民事诉讼法第85条第2款、第95条第1款"
              effectiveDate := some 20240101
              scopeNote := "体系适用第85条第2款，发出公告当日不计入30日公告期间。" }
          status := .unverified
          applies := fun c => c.announcementDate.valid = true ∧ c.checkDate.valid = true
          holds := fun c => (art95StartDayDualEval.expected c).servedIfExcludeStartDay = some true }
      includeStartDay :=
        { id := "cn_09_003_art95_include_start_day"
          provisionId := "cn_09_003#art95_1"
          methods := [.literal]
          basis :=
            { kind := .statutoryText
              sourceTitle := "中华人民共和国民事诉讼法第95条第1款"
              effectiveDate := some 20240101
              scopeNote := "字面解释“自发出公告之日起，经过三十日”，包含发出当日计满30日。" }
          status := .unverified
          applies := fun c => c.announcementDate.valid = true ∧ c.checkDate.valid = true
          holds := fun c => (art95StartDayDualEval.expected c).servedIfIncludeStartDay = some true } }
    (conclusion := "并列封装排除发出当日与包含发出当日两项 `.unverified` 候选读法。")

/-- 第95条全称精确分歧域定理：对任意有效发出日与核验日，两项候选精确当且仅当核验日恰落在包含起算日届满日（即发出日后第29日，恰小于排除起算日第30日）时发生分歧。 -/
theorem art95_start_day_disagreement_domain_iff (c : Art95StartDayCase)
    (ha : c.announcementDate.valid = true) (hc : c.checkDate.valid = true) :
    (art95StartDayCandidates.expected.excludeStartDay.holds c ↔
      c.announcementDate.toOrdinal + 30 ≤ c.checkDate.toOrdinal) ∧
    (art95StartDayCandidates.expected.includeStartDay.holds c ↔
      c.announcementDate.toOrdinal + 29 ≤ c.checkDate.toOrdinal) ∧
    ((art95StartDayCandidates.expected.excludeStartDay.holds c ∧
        ¬ art95StartDayCandidates.expected.includeStartDay.holds c) ∨
     (art95StartDayCandidates.expected.includeStartDay.holds c ∧
        ¬ art95StartDayCandidates.expected.excludeStartDay.holds c) ↔
      c.checkDate.toOrdinal = c.announcementDate.toOrdinal + 29) := by
  obtain ⟨dEx, hdEx⟩ := ofOrdinal?_pos_exists (n := c.announcementDate.toOrdinal + 30) (by omega)
  obtain ⟨hExOrd, hExVal⟩ := toOrdinal_ofOrdinal?_eq hdEx
  obtain ⟨dIn, hdIn⟩ := ofOrdinal?_pos_exists (n := c.announcementDate.toOrdinal + 29) (by omega)
  obtain ⟨hInOrd, hInVal⟩ := toOrdinal_ofOrdinal?_eq hdIn
  have hEx : art95StartDayCandidates.expected.excludeStartDay.holds c ↔
      c.announcementDate.toOrdinal + 30 ≤ c.checkDate.toOrdinal := by
    simp only [art95StartDayCandidates, LegalModel.withExpected, art95StartDayDualEval,
      LegalModel.literal, computePeriodEnd, computeRawPeriodEnd, ha, Bool.not_true,
      Bool.false_eq_true, ite_false, Ymd.addDays?, ite_true, show (29 + 1) = 30 by decide,
      hdEx, ymdLe?, hc, hExVal, hExOrd, Bool.and_self, Option.some.injEq, decide_eq_true_eq]
  have hIn : art95StartDayCandidates.expected.includeStartDay.holds c ↔
      c.announcementDate.toOrdinal + 29 ≤ c.checkDate.toOrdinal := by
    simp only [art95StartDayCandidates, LegalModel.withExpected, art95StartDayDualEval,
      LegalModel.literal, computePeriodEnd, computeRawPeriodEnd, ha, Bool.not_true,
      Bool.false_eq_true, ite_false, Ymd.addDays?, ite_true,
      hdIn, ymdLe?, hc, hInVal, hInOrd, Bool.and_self, Option.some.injEq, decide_eq_true_eq]
  refine ⟨hEx, hIn, ?_⟩
  rw [hEx, hIn]
  omega

/-- 第95条非重言三点分歧见证：2024-03-01 发出公告，2024-03-29 双否定、2024-03-30 发生分歧、2024-03-31 双成立，且两候选均保持 `.unverified`。 -/
theorem art95_start_day_candidates_non_tautological_witness :
    let w : Art95StartDayCase := ⟨⟨2024, 3, 1⟩, ⟨2024, 3, 30⟩⟩
    Interpretation.DisagreeOn
      (fun c => c.announcementDate.valid = true ∧ c.checkDate.valid = true)
      art95StartDayCandidates.expected.excludeStartDay.holds
      art95StartDayCandidates.expected.includeStartDay.holds ∧
    art95StartDayDualEval.expected ⟨⟨2024, 3, 1⟩, ⟨2024, 3, 29⟩⟩ = ⟨some false, some false⟩ ∧
    art95StartDayDualEval.expected w = ⟨some false, some true⟩ ∧
    art95StartDayDualEval.expected ⟨⟨2024, 3, 1⟩, ⟨2024, 3, 31⟩⟩ = ⟨some true, some true⟩ ∧
    art95StartDayCandidates.expected.excludeStartDay.status = .unverified ∧
    art95StartDayCandidates.expected.includeStartDay.status = .unverified := by
  have hw : art95StartDayDualEval.expected ⟨⟨2024, 3, 1⟩, ⟨2024, 3, 30⟩⟩ = ⟨some false, some true⟩ := by
    decide
  refine ⟨⟨⟨⟨2024, 3, 1⟩, ⟨2024, 3, 30⟩⟩, by decide, Or.inr ⟨?_, ?_⟩⟩,
    by decide, hw, by decide, rfl, rfl⟩
  · change (art95StartDayDualEval.expected ⟨⟨2024, 3, 1⟩, ⟨2024, 3, 30⟩⟩).servedIfIncludeStartDay = some true
    rw [hw]
  · change (art95StartDayDualEval.expected ⟨⟨2024, 3, 1⟩, ⟨2024, 3, 30⟩⟩).servedIfExcludeStartDay ≠ some true
    rw [hw]
    decide

/-! ## 第八章 调解（第96—102条） -/

/-- 第96条核验输入：当事人自愿、事实清楚、分清是非。 -/
@[legal_model] structure Art96Facts where
  partiesVoluntary : FactStatus
  factsClear : FactStatus
  rightAndWrongDistinguished : FactStatus

/-- 第96条：根据当事人自愿原则，在事实清楚的基础上分清是非进行调解。 -/
@[legal_model] def art96Model : LegalModel (Art96Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 96, "1"⟩,
      "人民法院审理民事案件，根据当事人自愿的原则，在事实清楚的基础上，分清是非，进行调解。"⟩)
    "法院调解须同时满足当事人自愿、事实清楚及分清是非三项原则要件。"
    "三项要件缺一即不符合第96条规范要求。"
    (fun f => f.partiesVoluntary.and (f.factsClear.and f.rightAndWrongDistinguished))
    (externalFacts := ["当事人是否自愿、案件事实是否清楚以及是否分清是非。"])

/-- 第96条全称充要定理。 -/
theorem art96_mediation_principles_iff (f : Art96Facts) :
    (art96Model.expected f = .established ↔
      f.partiesVoluntary = .established ∧
      f.factsClear = .established ∧
      f.rightAndWrongDistinguished = .established) ∧
    (art96Model.expected f = .negated ↔
      f.partiesVoluntary = .negated ∨
      f.factsClear = .negated ∨
      f.rightAndWrongDistinguished = .negated) := by
  simp only [art96Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-- 第97条核验输入：调解主持主体与简便方式通知。 -/
@[legal_model] structure Art97Facts where
  presidedBySingleJudge : FactStatus
  presidedByCollegialPanel : FactStatus
  inMediationProceeding : FactStatus

/-- 第97条双轨输出：调解主持主体适格、允许使用简便方式通知当事人与证人到庭。 -/
@[legal_model] structure Art97Result where
  presidingBodyValid : FactStatus
  simplifiedSummonsPermitted : FactStatus
  deriving DecidableEq, Repr

/-- 第97条：审判员一人或合议庭主持调解，并可用简便方式通知当事人、证人到庭。 -/
@[legal_model] def art97Model : LegalModel (Art97Facts → Art97Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 97, "1"⟩,
      "人民法院进行调解，可以由审判员一人主持，也可以由合议庭主持，并尽可能就地进行。"⟩)
    "调解可由审判员一人或合议庭主持，且进行调解时允许采用简便方式通知当事人、证人到庭。"
    "两款分轨刻画主持主体适格性与简便通知许可。"
    (fun f =>
      { presidingBodyValid := f.presidedBySingleJudge.or f.presidedByCollegialPanel
        simplifiedSummonsPermitted := f.inMediationProceeding })
    (supporting := [.related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 97, "2"⟩,
      "人民法院进行调解，可以用简便方式通知当事人、证人到庭。"⟩)
      "第97条第2款简便方式通知当事人、证人到庭"])
    (externalFacts := ["是否由审判员一人或合议庭主持以及是否处于法院调解程序。"])

/-- 第97条全称双轨充要定理。 -/
theorem art97_mediation_presiding_and_notice_iff (f : Art97Facts) :
    ((art97Model.expected f).presidingBodyValid = .established ↔
      f.presidedBySingleJudge = .established ∨ f.presidedByCollegialPanel = .established) ∧
    ((art97Model.expected f).presidingBodyValid = .negated ↔
      f.presidedBySingleJudge = .negated ∧ f.presidedByCollegialPanel = .negated) ∧
    ((art97Model.expected f).simplifiedSummonsPermitted = .established ↔
      f.inMediationProceeding = .established) ∧
    ((art97Model.expected f).simplifiedSummonsPermitted = .negated ↔
      f.inMediationProceeding = .negated) := by
  simp only [art97Model, LegalModel.literal, factOr_eq_established_iff,
    factOr_eq_negated_iff, and_self]

/-- 第98条核验输入：法院邀请有关单位和个人协助调解及受邀方协助义务。 -/
@[legal_model] structure Art98Facts where
  courtInvitedUnitOrIndividual : FactStatus
  invitedPartyAssisted : FactStatus

/-- 第98条：被法院邀请协助调解的有关单位和个人应当协助人民法院进行调解。 -/
@[legal_model] def art98Model : LegalModel (Art98Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 98, "1"⟩,
      "人民法院进行调解，可以邀请有关单位和个人协助。被邀请的单位和个人，应当协助人民法院进行调解。"⟩)
    "经法院邀请协助调解的有关单位和个人履行协助义务即为合规；受邀拒不协助构成违背本条义务。"
    "未受邀请时不触发本条协助义务（本条针对受邀协助合规核验）。"
    (fun f => f.courtInvitedUnitOrIndividual.and f.invitedPartyAssisted)
    (externalFacts := ["法院是否发出协助调解邀请、被邀请单位或个人是否履行协助义务。"])

/-- 第98条全称充要定理。 -/
theorem art98_mediation_assistance_iff (f : Art98Facts) :
    (art98Model.expected f = .established ↔
      f.courtInvitedUnitOrIndividual = .established ∧ f.invitedPartyAssisted = .established) ∧
    (art98Model.expected f = .negated ↔
      f.courtInvitedUnitOrIndividual = .negated ∨ f.invitedPartyAssisted = .negated) := by
  simp only [art98Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-- 第99条核验输入：调解协议双方自愿、无强迫及内容不违法。 -/
@[legal_model] structure Art99Facts where
  bothPartiesVoluntary : FactStatus
  coercionUsed : FactStatus
  contentViolatesLaw : FactStatus

/-- 第99条：调解达成协议必须双方自愿、不得强迫，且协议内容不得违反法律规定。 -/
@[legal_model] def art99Model : LegalModel (Art99Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 99, "1"⟩,
      "调解达成协议，必须双方自愿，不得强迫。调解协议的内容不得违反法律规定。"⟩)
    "合法有效的调解协议同时要求双方自愿、不存在强迫且协议内容不违反法律规定。"
    "三项条件任一不满足即破坏调解协议效力前提。"
    (fun f => f.bothPartiesVoluntary.and (f.coercionUsed.not.and f.contentViolatesLaw.not))
    (externalFacts := ["是否双方自愿、是否存在强迫及调解协议内容是否违反法律规定。"])

/-- 第99条全称充要定理。 -/
theorem art99_mediation_agreement_validity_iff (f : Art99Facts) :
    (art99Model.expected f = .established ↔
      f.bothPartiesVoluntary = .established ∧
      f.coercionUsed = .negated ∧
      f.contentViolatesLaw = .negated) ∧
    (art99Model.expected f = .negated ↔
      f.bothPartiesVoluntary = .negated ∨
      f.coercionUsed = .established ∨
      f.contentViolatesLaw = .established) := by
  simp only [art99Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factNot_eq_established_iff, factNot_eq_negated_iff, and_self]

/-- 第100条核验输入：调解书内容完备、签章及双方当事人都签收。 -/
@[legal_model] structure Art100Facts where
  statesClaimFactsAndResult : FactStatus
  signedByJudgeAndClerkWithCourtSeal : FactStatus
  plaintiffSignedReceipt : FactStatus
  defendantSignedReceipt : FactStatus

/-- 第100条：调解书形式完备并经双方当事人共同签收后，即具有法律效力。 -/
@[legal_model] def art100Model : LegalModel (Art100Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 100, "3"⟩, "调解书经双方当事人签收后，即具有法律效力。"⟩)
    "调解书须写明诉讼请求、案件事实与调解结果，由审判人员和书记员署名并加盖法院印章，且经原被告双方均签收后才发生法律效力。"
    "仅一方签收而另一方拒签或反悔时不产生调解书效力，转入第102条及时判决。"
    (fun f =>
      f.statesClaimFactsAndResult.and
        (f.signedByJudgeAndClerkWithCourtSeal.and
          (f.plaintiffSignedReceipt.and f.defendantSignedReceipt)))
    (supporting := [
      .related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 100, "1"⟩,
        "调解达成协议，人民法院应当制作调解书。调解书应当写明诉讼请求、案件的事实和调解结果。"⟩)
        "第100条第1款调解书必备记载",
      .related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 100, "2"⟩,
        "调解书由审判人员、书记员署名，加盖人民法院印章，送达双方当事人。"⟩)
        "第100条第2款署名盖章与送达"
    ])
    (externalFacts := ["调解书内容记载、审判人员与书记员署名及院印、原告签收与被告签收状态。"])

/-- 第100条全称充要定理。 -/
theorem art100_mediation_statement_effect_iff (f : Art100Facts) :
    (art100Model.expected f = .established ↔
      f.statesClaimFactsAndResult = .established ∧
      f.signedByJudgeAndClerkWithCourtSeal = .established ∧
      f.plaintiffSignedReceipt = .established ∧
      f.defendantSignedReceipt = .established) ∧
    (art100Model.expected f = .negated ↔
      f.statesClaimFactsAndResult = .negated ∨
      f.signedByJudgeAndClerkWithCourtSeal = .negated ∨
      f.plaintiffSignedReceipt = .negated ∨
      f.defendantSignedReceipt = .negated) := by
  simp only [art100Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-- 第101条第1款明列的四类可不制作调解书的调解案件。 -/
@[legal_model, legal_non_action] inductive Art101ExemptMediationCase where
  | divorceReconciled
  | adoptionMaintained
  | immediatePerformanceCapable
  | otherNoStatementNeeded
  deriving DecidableEq, Repr

/-- 第101条可不制作调解书案件类型清单。 -/
@[legal_model] def art101ExemptCases : LegalModel (List Art101ExemptMediationCase) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 101, "1"⟩,
      "下列案件调解达成协议，人民法院可以不制作调解书：\n\n（一）调解和好的离婚案件；\n\n（二）调解维持收养关系的案件；\n\n（三）能够即时履行的案件；\n\n（四）其他不需要制作调解书的案件。"⟩)
    "四类调解案件可不制作调解书，但须将协议记入笔录并由双方当事人、审判人员、书记员签名或盖章后方具有法律效力。"
    "第4项保留“其他不需要制作调解书的案件”开放兜底。"
    [.divorceReconciled, .adoptionMaintained, .immediatePerformanceCapable, .otherNoStatementNeeded]

/-- 第101条豁免制作调解书类别原文词项映射。 -/
@[legal_model] def art101ExemptCasesMapping :
    LegalModel.EnumerationMapping art101ExemptCases :=
  art101ExemptCases.mapAtoms [
    ("调解和好的离婚案件", .divorceReconciled),
    ("调解维持收养关系的案件", .adoptionMaintained),
    ("能够即时履行的案件", .immediatePerformanceCapable),
    ("其他不需要制作调解书的案件", .otherNoStatementNeeded)
  ]

/-- 第101条核验输入。 -/
@[legal_model] structure Art101Facts where
  exemptCaseMet : Art101ExemptMediationCase → FactStatus
  recordedInMinutes : FactStatus
  signedOrSealedByBothPartiesJudgeAndClerk : FactStatus

/-- 第101条双轨输出：可免制作调解书、笔录调解协议发生法律效力。 -/
@[legal_model] structure Art101Result where
  mayOmitMediationStatement : FactStatus
  minutesAgreementEffective : FactStatus
  deriving DecidableEq, Repr

/-- 第101条：四类可不制作调解书案件及其记入笔录签章生效规则。 -/
@[legal_model] def art101Model : LegalModel (Art101Facts → Art101Result) :=
  art101ExemptCases.withExpected
    (fun f =>
      let exempt := factAny (art101ExemptCases.expected.map f.exemptCaseMet)
      { mayOmitMediationStatement := exempt
        minutesAgreementEffective :=
          exempt.and (f.recordedInMinutes.and f.signedOrSealedByBothPartiesJudgeAndClerk) })
    (conclusion := "符合四类情形之一可不制作调解书；该类协议记入笔录并由双方当事人、审判人员、书记员签章后即发生法律效力。")

/-- 第101条全称双轨充要定理。 -/
theorem art101_mediation_without_statement_iff (f : Art101Facts) :
    ((art101Model.expected f).mayOmitMediationStatement = .established ↔
      ∃ c : Art101ExemptMediationCase, f.exemptCaseMet c = .established) ∧
    ((art101Model.expected f).mayOmitMediationStatement = .negated ↔
      ∀ c : Art101ExemptMediationCase, f.exemptCaseMet c = .negated) ∧
    ((art101Model.expected f).minutesAgreementEffective = .established ↔
      (∃ c : Art101ExemptMediationCase, f.exemptCaseMet c = .established) ∧
      f.recordedInMinutes = .established ∧
      f.signedOrSealedByBothPartiesJudgeAndClerk = .established) ∧
    ((art101Model.expected f).minutesAgreementEffective = .negated ↔
      (∀ c : Art101ExemptMediationCase, f.exemptCaseMet c = .negated) ∨
      f.recordedInMinutes = .negated ∨
      f.signedOrSealedByBothPartiesJudgeAndClerk = .negated) := by
  have hEst :
      factAny (art101ExemptCases.expected.map f.exemptCaseMet) = .established ↔
      ∃ c : Art101ExemptMediationCase, f.exemptCaseMet c = .established := by
    simp only [art101ExemptCases, LegalModel.literal, factAny_eq_established_iff,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨_, ⟨c, _, rfl⟩, hc⟩; exact ⟨c, hc⟩
    · rintro ⟨c, hc⟩; exact ⟨_, ⟨c, by cases c <;> simp, rfl⟩, hc⟩
  have hNeg :
      factAny (art101ExemptCases.expected.map f.exemptCaseMet) = .negated ↔
      ∀ c : Art101ExemptMediationCase, f.exemptCaseMet c = .negated := by
    simp only [art101ExemptCases, LegalModel.literal, factAny_eq_negated_iff,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h c; exact h _ ⟨c, by cases c <;> simp, rfl⟩
    · rintro h _ ⟨c, _, rfl⟩; exact h c
  simp only [art101Model, LegalModel.withExpected, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, hEst, hNeg, and_self]

/-- 第102条核验输入：调解未达成协议或调解书送达前一方反悔。 -/
@[legal_model] structure Art102Facts where
  noMediationAgreementReached : FactStatus
  partyRepudiatedBeforeService : FactStatus

/-- 第102条：调解未达成协议或者调解书送达前一方反悔的，人民法院应当及时判决。 -/
@[legal_model] def art102Model : LegalModel (Art102Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 102, "1"⟩,
      "调解未达成协议或者调解书送达前一方反悔的，人民法院应当及时判决。"⟩)
    "凡调解未达成协议，或在调解书送达双方签收前任一方反悔的，均触发法院及时判决义务。"
    "两项触发事由呈析取关系，任一成立即转入判决程序。"
    (fun f => f.noMediationAgreementReached.or f.partyRepudiatedBeforeService)
    (externalFacts := ["是否未达成调解协议、是否在调解书送达前发生一方反悔。"])

/-- 第102条全称充要定理。 -/
theorem art102_mediation_failure_timely_judgment_iff (f : Art102Facts) :
    (art102Model.expected f = .established ↔
      f.noMediationAgreementReached = .established ∨ f.partyRepudiatedBeforeService = .established) ∧
    (art102Model.expected f = .negated ↔
      f.noMediationAgreementReached = .negated ∧ f.partyRepudiatedBeforeService = .negated) := by
  simp only [art102Model, LegalModel.literal, factOr_eq_established_iff,
    factOr_eq_negated_iff, and_self]

end CnLaw.Semantics.Procedural.CivilProcedurePart1.PeriodsServiceAndMediation
