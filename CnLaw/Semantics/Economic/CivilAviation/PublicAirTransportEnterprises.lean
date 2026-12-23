import CnLaw.Semantics.Economic.CivilAviation.Part1Common

/-!
# 《中华人民共和国民用航空法》第六章第一、二节：公共航空运输与公共航空运输企业（第 98–114 条）

本模块基于 2025 年 12 月 27 日修订通过、2026 年 7 月 1 日施行的《中华人民共和国民用航空法》（`cn_05_024`），
对第六章第一节一般规定（第 98–101 条）及第二节公共航空运输企业（第 102–114 条）全部 17 条进行纯内核建模与证明：
- 第 98–101 条：公共航空运输营利定义（含邮件）与第六章适用范围（含免费运输、**明确排除邮件运输**、多式联运仅及航空段）精确对照、国内与国际航空运输互补二分、连续承运人单一不可分割运输；
- 第 102–105 条：双证准入（经营许可证 + 运行合格证）、经营许可证六项条件（含精确整数分实缴注册资本：客运/行李 `60000000000` 分即人民币 6 亿元，货运/邮件 `40000000000` 分即人民币 4 亿元，并以 `.unverified` 双候选解释并列呈现客货兼营企业“从高取 6 亿元”与“累计取 10 亿元”两项读法及其精确分歧域 `[60000000000, 100000000000)`）、运行合格证四项条件，以及第 105 条复用 `CnLaw.Kernel.TimePeriod` 精确公历 6 个月/12 个月审批期限与不予批准书面说明理由义务；
- 第 106–114 条：定期航班航线审批与公布班期时刻、收费项目与国内/国际运价分流、不定期运输审批与不得影响航班正常经营、绝对禁运物品与作战军火审批、危险品许可与目录、旅客/行李/货物安检红线、国际检查检疫与禁入出过境通知、优先运输邮件、以及责任保险或相应财务担保。
-/

namespace CnLaw.Semantics.Economic.CivilAviation.PublicAirTransportEnterprises

open CnLaw CnLaw.LawSource CnLaw.Organization CnLaw.TimePeriod CnLaw.Interpretation
open CnLaw.Semantics.Economic.CivilAviation.Part1Common

/-! ## 第九十八条至第一百零一条：公共航空运输定义、本章适用范围与国内/国际界分 -/

/-- 第九十八条明列的四类公共航空运输运送对象。 -/
@[legal_model, legal_non_action] inductive Art98TransportObject where
  | passenger
  | baggage
  | mail
  | cargo
  deriving DecidableEq, Repr

/-- 第九十八条：四类运送对象范围模型。 -/
@[legal_model] def art98TransportObjectsModel : LegalModel (List Art98TransportObject) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 98, "1"⟩
      "公共航空运输，是指以营利为目的，使用国务院民用航空主管部门规定的民用航空器运送旅客、行李、邮件或者货物的民用航空活动。")
    "公共航空运输涵盖以营利为目的、使用规定民用航空器运送旅客、行李、邮件或货物四类对象。"
    "与第九十九条第二款本章不适用于邮件运输形成精确界分。"
    [.passenger, .baggage, .mail, .cargo]

/-- 第九十八条四类运送对象词项映射。 -/
@[legal_model] def art98TransportObjectsMapping :
    LegalModel.EnumerationMapping art98TransportObjectsModel :=
  art98TransportObjectsModel.mapAtoms
    [("旅客", .passenger), ("行李", .baggage), ("邮件", .mail), ("货物", .cargo)]

/-- 第九十八条：判定一项民用航空活动是否构成公共航空运输。 -/
@[legal_model] def art98PublicAirTransportDefModel :
    LegalModel (FactStatus → FactStatus → (Art98TransportObject → FactStatus) → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 98, "1"⟩
      "公共航空运输，是指以营利为目的，使用国务院民用航空主管部门规定的民用航空器运送旅客、行李、邮件或者货物的民用航空活动。")
    "同时满足以营利为目的、使用民航主管部门规定民用航空器及运送旅客/行李/邮件/货物之一，即构成公共航空运输。"
    "三要件合取，运送对象四择其一。"
    (fun forProfit usesRegulatedCivilAircraft carriesObject =>
      forProfit.and
        (usesRegulatedCivilAircraft.and
          (anyOf (art98TransportObjectsModel.expected.map carriesObject))))
    (externalFacts := ["是否以营利为目的、是否使用民航主管部门规定的民用航空器、是否运送旅客/行李/邮件/货物。"])

/-- 第九十八条：公共航空运输界定全称充要条件。 -/
theorem art98_public_air_transport_def_iff (prof ac : FactStatus)
    (obj : Art98TransportObject → FactStatus) :
    (art98PublicAirTransportDefModel.expected prof ac obj = .established ↔
      prof = .established ∧ ac = .established ∧
      (obj .passenger = .established ∨ obj .baggage = .established ∨
       obj .mail = .established ∨ obj .cargo = .established)) ∧
    (art98PublicAirTransportDefModel.expected prof ac obj = .negated ↔
      prof = .negated ∨ ac = .negated ∨
      (obj .passenger = .negated ∧ obj .baggage = .negated ∧
       obj .mail = .negated ∧ obj .cargo = .negated)) := by
  simp [art98PublicAirTransportDefModel, art98TransportObjectsModel, LegalModel.literal, anyOf,
    and_est_iff, and_neg_iff, or_est_iff, or_neg_iff]

/-- 第九十九条第一至三款：第六章适用范围（单一航空运输及多式联运航空段均适用、排除多式联运非航空段、
涵盖免费运输、绝对排除邮件运输）。
参数依次为：运送对象、是否公共航空运输企业经营、是否使用民用航空器、是否免费运输、
是否属于多式联运方式、在多式联运中是否属于航空运输部分。返回（是否适用第六章规定）。 -/
@[legal_model] def art99Chapter6ScopeModel :
    LegalModel (Art98TransportObject → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 99, "1"⟩
      "本章适用于公共航空运输企业使用民用航空器经营的旅客、行李或者货物的运输，包括免费运输。")
    "第六章适用于公共航空运输企业使用民用航空器经营的旅客、行李或货物运输（不论是否免费），明确不适用于邮件运输；单一航空运输直接适用本章，多式联运中仅其中的航空运输部分适用本章、非航空运输段不适用本章。"
    "以 `isMultimodalTransport.not.or isAirTransportLeg` 显性区分单一航空运输（`isMultimodalTransport = .negated`）、多式联运航空段（双 `.established`）与多式联运非航空段（`.established` 与 `.negated`）；是否免费不改变适用性；邮件运输一律返回 `.negated`。"
    (fun obj operatedByPublicAirCarrier usesCivilAircraft isFreeCarriage
         isMultimodalTransport isAirTransportLeg =>
      let _ := isFreeCarriage
      match obj with
      | .mail => .negated
      | .passenger | .baggage | .cargo =>
        let airSegmentApplicable := isMultimodalTransport.not.or isAirTransportLeg
        operatedByPublicAirCarrier.and (usesCivilAircraft.and airSegmentApplicable))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 99, "2"⟩ "本章不适用于使用民用航空器办理的邮件运输。")
        "第二款：本章明确排除邮件运输。",
       .related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 99, "3"⟩ "对多式联运方式的运输，本章规定适用于其中的航空运输部分。")
        "第三款：多式联运仅航空运输部分适用本章。"])
    (externalFacts := ["运送对象类别、是否公共航空运输企业经营、是否使用民用航空器、是否免费运输、是否属多式联运方式、在多式联运中是否属航空运输部分。"])

/-- 第九十九条：第六章适用范围（单一航空运输、多式联运航空/非航空段、免费运输无关性与邮件绝对排除）全称充要条件。 -/
theorem art99_chapter6_scope_iff (obj : Art98TransportObject)
    (car ac free mm airLeg : FactStatus) :
    (art99Chapter6ScopeModel.expected obj car ac free mm airLeg = .established ↔
      obj ≠ .mail ∧ car = .established ∧ ac = .established ∧
      (mm = .negated ∨ airLeg = .established)) ∧
    (art99Chapter6ScopeModel.expected obj car ac free mm airLeg = .negated ↔
      obj = .mail ∨ car = .negated ∨ ac = .negated ∨
      (mm = .established ∧ airLeg = .negated)) := by
  cases obj <;>
    simp [art99Chapter6ScopeModel, LegalModel.literal, and_est_iff, and_neg_iff,
      or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第九十九条单一航空运输与多式联运分流、免费无关性及邮件排除回归定理。 -/
theorem art99_single_mode_and_multimodal_regression :
    (∀ obj car ac f₁ f₂ mm airLeg,
      art99Chapter6ScopeModel.expected obj car ac f₁ mm airLeg =
      art99Chapter6ScopeModel.expected obj car ac f₂ mm airLeg) ∧
    (∀ car ac free mm airLeg,
      art99Chapter6ScopeModel.expected .mail car ac free mm airLeg = .negated) ∧
    -- 单一航空运输（普通付费与免费客运，非多式联运，不论末项为否或待核均适用第六章）
    art99Chapter6ScopeModel.expected .passenger .established .established .negated .negated .negated = .established ∧
    art99Chapter6ScopeModel.expected .passenger .established .established .established .negated .negated = .established ∧
    art99Chapter6ScopeModel.expected .passenger .established .established .negated .negated .undetermined = .established ∧
    -- 多式联运：航空段适用、非航空段不适用、航段属性待核保持待核
    art99Chapter6ScopeModel.expected .passenger .established .established .negated .established .established = .established ∧
    art99Chapter6ScopeModel.expected .passenger .established .established .negated .established .negated = .negated ∧
    art99Chapter6ScopeModel.expected .passenger .established .established .negated .established .undetermined = .undetermined := by
  refine ⟨fun obj car ac f₁ f₂ mm airLeg => ?_, fun car ac free mm airLeg => rfl,
    by decide, by decide, by decide, by decide, by decide, by decide⟩
  cases obj <;> rfl

/-- 第一百条第一、二款：国内航空运输与国际航空运输精确互补判定。
输入：（出发地在境内，约定经停地均在境内，目的地在境内，是否存在运输间断或转运）。
返回（属于国内航空运输，属于国际航空运输）。 -/
@[legal_model] def art100DomesticVsInternationalModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 100, "1"⟩
      "本法所称国内航空运输，是指根据当事人订立的航空运输合同，运输的出发地点、约定的经停地点和目的地点均在中华人民共和国境内的运输。")
    "依航空运输合同，出发地、约定经停地与目的地均在境内为国内航空运输；三者之一不在境内即为国际航空运输（无论有无间断或转运）。"
    "两项输出严格互补，运输间断或转运不影响国内/国际定性。"
    (fun departureInPrc agreedStoppingPlacesInPrc destinationInPrc hasInterruptionOrTransshipment =>
      let _ := hasInterruptionOrTransshipment
      let isDomestic :=
        departureInPrc.and (agreedStoppingPlacesInPrc.and destinationInPrc)
      (isDomestic, isDomestic.not))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 100, "2"⟩
        "本法所称国际航空运输，是指根据当事人订立的航空运输合同，无论运输有无间断或者有无转运，运输的出发地点、目的地点或者约定的经停地点之一不在中华人民共和国境内的运输。")
        "第二款：出发地、目的地或约定经停地之一不在境内即构成国际航空运输。"])
    (externalFacts := ["合同约定出发地是否在中国境内、约定经停地是否均在中国境内、目的地是否在中国境内、有无间断或转运。"])

/-- 第一百条：国内与国际航空运输严格互补及间断转运无关性全称充要条件。 -/
theorem art100_domestic_vs_international_iff (dep stop dst intr : FactStatus) :
    ((art100DomesticVsInternationalModel.expected dep stop dst intr).1 = .established ↔
      dep = .established ∧ stop = .established ∧ dst = .established) ∧
    ((art100DomesticVsInternationalModel.expected dep stop dst intr).1 = .negated ↔
      dep = .negated ∨ stop = .negated ∨ dst = .negated) ∧
    ((art100DomesticVsInternationalModel.expected dep stop dst intr).2 = .established ↔
      dep = .negated ∨ stop = .negated ∨ dst = .negated) ∧
    ((art100DomesticVsInternationalModel.expected dep stop dst intr).2 = .negated ↔
      dep = .established ∧ stop = .established ∧ dst = .established) := by
  simp [art100DomesticVsInternationalModel, LegalModel.literal, and_est_iff, and_neg_iff,
    not_est_iff, not_neg_iff]

/-- 第一百零一条：连续承运人单一业务活动视为一项不可分割运输。 -/
@[legal_model] def art101SuccessiveCarriersModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 101, "1"⟩
      "航空运输合同各方认为几个连续的航空运输承运人办理的运输是一项单一业务活动的，无论其形式是以一个合同订立或者数个合同订立，应当视为一项不可分割的运输。")
    "由数个连续承运人办理且合同各方合意视为单一业务活动的，不论以一个或数个合同订立，均视为一项不可分割的运输。"
    "合同形式数量不影响不可分割运输认定。"
    (fun performedBySuccessiveCarriers partiesRegardAsSingleOperation singleContractForm =>
      let _ := singleContractForm
      performedBySuccessiveCarriers.and partiesRegardAsSingleOperation)
    (externalFacts := ["是否由几个连续的航空运输承运人办理、合同各方是否认为系单一业务活动、是否以一个或数个合同订立。"])

/-- 第一百零一条：连续承运人不可分割运输全称充要条件。 -/
theorem art101_successive_carriers_iff (succ singleOp form : FactStatus) :
    (art101SuccessiveCarriersModel.expected succ singleOp form = .established ↔
      succ = .established ∧ singleOp = .established) ∧
    (art101SuccessiveCarriersModel.expected succ singleOp form = .negated ↔
      succ = .negated ∨ singleOp = .negated) := by
  simp [art101SuccessiveCarriersModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-! ## 第一百零二条至第一百零五条：双证准入、六亿元/四亿元实缴资本双候选分歧与精确公历审批期限 -/

/-- 第一百零二条：企业从事公共航空运输双证准入（公共航空运输企业经营许可证 + 运行合格证）。 -/
@[legal_model] def art102DualLicenseEntryModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 102, "1"⟩
      "企业从事公共航空运输，应当向国务院民用航空主管部门申请取得公共航空运输企业经营许可证和运行合格证。")
    "企业从事公共航空运输必须同时取得国务院民航主管部门颁发的经营许可证与运行合格证，缺一不可。"
    "非从事公共航空运输企业不触发本条。"
    (fun engagedInPublicAirTransport holdsBusinessLicense holdsAoc =>
      engagedInPublicAirTransport.not.or (holdsBusinessLicense.and holdsAoc))
    (externalFacts := ["企业是否从事公共航空运输、是否取得经营许可证、是否取得运行合格证。"])

/-- 第一百零二条：双证准入全称充要条件。 -/
theorem art102_dual_license_entry_iff (eng biz aoc : FactStatus) :
    (art102DualLicenseEntryModel.expected eng biz aoc = .established ↔
      eng = .negated ∨ (biz = .established ∧ aoc = .established)) ∧
    (art102DualLicenseEntryModel.expected eng biz aoc = .negated ↔
      eng = .established ∧ (biz = .negated ∨ aoc = .negated)) := by
  simp [art102DualLicenseEntryModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第一百零三条第（四）项实缴注册资本最低门槛（精确整数分 `Nat`）：
- 旅客、行李运输业务：人民币 6 亿元 = `60000000000` 分；
- 货物、邮件运输业务：人民币 4 亿元 = `40000000000` 分。 -/
@[legal_auxiliary "第一百零三条第（四）项客运及行李运输实缴注册资本 6 亿元整数分常量"]
def art103PassengerMinCapitalFen : Nat := 60000000000

/-- 第一百零三条第（四）项货运及邮件运输实缴注册资本 4 亿元整数分常量。 -/
@[legal_auxiliary "第一百零三条第（四）项货运及邮件运输实缴注册资本 4 亿元整数分常量"]
def art103CargoMinCapitalFen : Nat := 40000000000

/-- 第一百零三条第（四）项法定明列的两类公共航空运输业务。 -/
@[legal_model, legal_non_action] inductive Art103BusinessLine where
  | passengerAndBaggage
  | cargoAndMail
  deriving DecidableEq, Repr

/-- 第一百零三条第（四）项：两类法定资本门槛业务范围模型。 -/
@[legal_model] def art103BusinessLinesModel : LegalModel (List Art103BusinessLine) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 103, "1"⟩
      "取得公共航空运输企业经营许可证，应当具备下列条件：\n\n（一）在中国境内设立的企业法人，且法定代表人为中国公民；\n\n（二）有与其申请经营活动相适应的民用航空器和航空人员；\n\n（三）控股股东及实际控制人具有良好的财务状况和诚信记录，最近三年无重大违法违规记录；\n\n（四）从事旅客、行李运输业务的，实缴注册资本不低于人民币六亿元，从事货物、邮件运输业务的，实缴注册资本不低于人民币四亿元；\n\n（五）高级管理人员具备相应的专业知识、管理经验和能力；\n\n（六）完成国务院民用航空主管部门规定的筹建程序。")
    "列明旅客、行李运输业务（不低于 6 亿元）与货物、邮件运输业务（不低于 4 亿元）两类法定业务线。"
    "两类业务同时申请时的兼营实缴资本门槛存在“从高取 6 亿元”与“累计取 10 亿元”两项未核验候选解释，见下方双候选对照。"
    [.passengerAndBaggage, .cargoAndMail]

/-- 第一百零三条第（四）项两类业务词项映射。 -/
@[legal_model] def art103BusinessLinesMapping :
    LegalModel.EnumerationMapping art103BusinessLinesModel :=
  art103BusinessLinesModel.mapAtoms
    [("从事旅客、行李运输业务的", .passengerAndBaggage),
     ("从事货物、邮件运输业务的", .cargoAndMail)]

/-- 第一百零三条第（四）项客货兼营实缴资本门槛模式（用于显性对照两项未核验候选解释）。 -/
@[legal_auxiliary "第一百零三条第（四）项客货兼营资本门槛候选解释模式枚举"]
inductive Art103MixedCapitalMode where
  | higherThresholdOnly
  | cumulativeThreshold
  deriving DecidableEq, Repr

/-- 第一百零三条：经营许可证六项法定条件事实输入。 -/
@[legal_model] structure Art103LicenseFacts where
  appliesForPassengerBaggage : Bool
  appliesForCargoMail : Bool
  prcEnterpriseLegalPerson : FactStatus
  legalRepIsPrcCitizen : FactStatus
  adequateAircraftAndPersonnel : FactStatus
  controllersGoodFinanceAndCredit : FactStatus
  controllersCleanLast3Years : FactStatus
  paidInCapitalFen : Option Nat
  seniorMgmtQualified : FactStatus
  preparatoryProcedureCompleted : FactStatus

/-- 第一百零三条：依给定兼营资本门槛模式与申请业务线计算最低实缴注册资本（整数分）。 -/
@[legal_auxiliary "第一百零三条第（四）项最低实缴注册资本门槛整数分计算辅助函数"]
def art103RequiredCapitalFen (mode : Art103MixedCapitalMode)
    (forPax forCargo : Bool) : Nat :=
  match forPax, forCargo with
  | true, false => art103PassengerMinCapitalFen
  | false, true => art103CargoMinCapitalFen
  | true, true =>
    match mode with
    | .higherThresholdOnly => art103PassengerMinCapitalFen
    | .cumulativeThreshold => art103PassengerMinCapitalFen + art103CargoMinCapitalFen
  | false, false => 0

/-- 第一百零三条第一款（一）至（六）项：公共航空运输企业经营许可证全部六项条件判定。
返回（第（四）项实缴注册资本达标，全部六项条件齐备可获发经营许可证）。 -/
@[legal_model] def art103BusinessLicenseModel :
    LegalModel (Art103MixedCapitalMode → Art103LicenseFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 103, "1"⟩
      "取得公共航空运输企业经营许可证，应当具备下列条件：\n\n（一）在中国境内设立的企业法人，且法定代表人为中国公民；\n\n（二）有与其申请经营活动相适应的民用航空器和航空人员；\n\n（三）控股股东及实际控制人具有良好的财务状况和诚信记录，最近三年无重大违法违规记录；\n\n（四）从事旅客、行李运输业务的，实缴注册资本不低于人民币六亿元，从事货物、邮件运输业务的，实缴注册资本不低于人民币四亿元；\n\n（五）高级管理人员具备相应的专业知识、管理经验和能力；\n\n（六）完成国务院民用航空主管部门规定的筹建程序。")
    "取得经营许可证须同时具备主体与法定代表人国籍、适配航空器与人员、控股股东/实控人财务诚信与近三年无重大违法违规、精确整数分实缴注册资本门槛、高管任职能力以及完成筹建程序全部六项条件。"
    "客货兼营资本门槛通过 `Art103MixedCapitalMode` 显性参数化，不以隐性假设遮蔽正文解释分歧。"
    (fun mode f =>
      let hasBiz := FactStatus.ofBool (f.appliesForPassengerBaggage || f.appliesForCargoMail)
      let req := art103RequiredCapitalFen mode f.appliesForPassengerBaggage f.appliesForCargoMail
      let capOk := hasBiz.and (atLeastLimit req f.paidInCapitalFen)
      let allSix :=
        f.prcEnterpriseLegalPerson.and
          (f.legalRepIsPrcCitizen.and
            (f.adequateAircraftAndPersonnel.and
              (f.controllersGoodFinanceAndCredit.and
                (f.controllersCleanLast3Years.and
                  (capOk.and (f.seniorMgmtQualified.and f.preparatoryProcedureCompleted))))))
      (capOk, allSix))
    (externalFacts := ["申请经营客运/行李与货运/邮件业务组合、境内企业法人与法定代表人中国国籍、适配航空器与人员、控股股东/实控人财务诚信及近三年无重大违法违规、实缴注册资本整数分、高管能力、筹建程序完成情况。"])

/-- 第一百零三条：经营许可证六项条件与实缴注册资本双输出全称充要条件。 -/
theorem art103_business_license_iff (mode : Art103MixedCapitalMode) (f : Art103LicenseFacts) :
    let req := art103RequiredCapitalFen mode f.appliesForPassengerBaggage f.appliesForCargoMail
    ((art103BusinessLicenseModel.expected mode f).1 = .established ↔
      (f.appliesForPassengerBaggage = true ∨ f.appliesForCargoMail = true) ∧
      ∃ cap, f.paidInCapitalFen = some cap ∧ req ≤ cap) ∧
    ((art103BusinessLicenseModel.expected mode f).1 = .negated ↔
      (f.appliesForPassengerBaggage = false ∧ f.appliesForCargoMail = false) ∨
      ∃ cap, f.paidInCapitalFen = some cap ∧ cap < req) ∧
    ((art103BusinessLicenseModel.expected mode f).2 = .established ↔
      f.prcEnterpriseLegalPerson = .established ∧
      f.legalRepIsPrcCitizen = .established ∧
      f.adequateAircraftAndPersonnel = .established ∧
      f.controllersGoodFinanceAndCredit = .established ∧
      f.controllersCleanLast3Years = .established ∧
      (f.appliesForPassengerBaggage = true ∨ f.appliesForCargoMail = true) ∧
      (∃ cap, f.paidInCapitalFen = some cap ∧ req ≤ cap) ∧
      f.seniorMgmtQualified = .established ∧
      f.preparatoryProcedureCompleted = .established) ∧
    ((art103BusinessLicenseModel.expected mode f).2 = .negated ↔
      f.prcEnterpriseLegalPerson = .negated ∨
      f.legalRepIsPrcCitizen = .negated ∨
      f.adequateAircraftAndPersonnel = .negated ∨
      f.controllersGoodFinanceAndCredit = .negated ∨
      f.controllersCleanLast3Years = .negated ∨
      (f.appliesForPassengerBaggage = false ∧ f.appliesForCargoMail = false) ∨
      (∃ cap, f.paidInCapitalFen = some cap ∧ cap < req) ∨
      f.seniorMgmtQualified = .negated ∨
      f.preparatoryProcedureCompleted = .negated) := by
  simp [art103BusinessLicenseModel, LegalModel.literal, and_est_iff, and_neg_iff,
    ofBool_est_iff, ofBool_neg_iff, atLeastLimit_est_iff, atLeastLimit_neg_iff,
    and_assoc, or_assoc]

/-- 第一百零三条第（四）项客货兼营资本门槛对照情形。 -/
@[legal_model] structure Art103CapitalCase where
  appliesForPassengerBaggage : Bool
  appliesForCargoMail : Bool
  paidInCapitalFen : Nat
  deriving DecidableEq, Repr

/-- 第一百零三条第（四）项：在给定兼营解释模式下检验实缴注册资本是否达标（直接绑定主法源）。 -/
@[legal_model] def art103CapitalThresholdCheckModel :
    LegalModel (Art103MixedCapitalMode → Art103CapitalCase → Bool) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 103, "1"⟩
      "取得公共航空运输企业经营许可证，应当具备下列条件：\n\n（一）在中国境内设立的企业法人，且法定代表人为中国公民；\n\n（二）有与其申请经营活动相适应的民用航空器和航空人员；\n\n（三）控股股东及实际控制人具有良好的财务状况和诚信记录，最近三年无重大违法违规记录；\n\n（四）从事旅客、行李运输业务的，实缴注册资本不低于人民币六亿元，从事货物、邮件运输业务的，实缴注册资本不低于人民币四亿元；\n\n（五）高级管理人员具备相应的专业知识、管理经验和能力；\n\n（六）完成国务院民用航空主管部门规定的筹建程序。")
    "检验申请人实缴注册资本（整数分）在给定兼营解释模式下是否达到第（四）项最低门槛。"
    "至少申请一项业务且实缴资本达到对应门槛返回 `true`。"
    (fun mode c =>
      (c.appliesForPassengerBaggage || c.appliesForCargoMail) &&
      decide (art103RequiredCapitalFen mode c.appliesForPassengerBaggage c.appliesForCargoMail ≤ c.paidInCapitalFen))
    (externalFacts := ["申请业务线组合与实缴注册资本整数分。"])

/-- 候选解释甲（未核验）：客货兼营企业实缴注册资本“从高不累计”，达人民币 6 亿元（`60000000000` 分）即符合第（四）项。 -/
@[legal_auxiliary "第一百零三条第（四）项客货兼营实缴资本从高取 6 亿元的未核验候选解释"]
def art103MixedHigherOnlyCandidate : Candidate Art103CapitalCase where
  id := "cav_art103_mixed_higher_600m_only"
  provisionId := "cn_05_024#103.1"
  methods := [.systematic, .purposive]
  basis := {
    kind := .statutoryText
    sourceTitle := "《中华人民共和国民用航空法》（2026-07-01）第一百零三条第（四）项（客货兼营从高取 6 亿元门槛读法）"
    effectiveDate := some 20260701
    scopeNote := "适用于申请同时经营客运/行李与货运/邮件业务的公共航空运输企业实缴注册资本核验。"
  }
  status := .unverified
  applies := fun c => c.appliesForPassengerBaggage = true ∨ c.appliesForCargoMail = true
  holds := fun c => art103CapitalThresholdCheckModel.expected .higherThresholdOnly c = true

/-- 候选解释乙（未核验）：客货兼营企业实缴注册资本“两项业务分别累加”，须达人民币 10 亿元（`100000000000` 分）。 -/
@[legal_auxiliary "第一百零三条第（四）项客货兼营实缴资本累计取 10 亿元的未核验候选解释"]
def art103MixedCumulativeCandidate : Candidate Art103CapitalCase where
  id := "cav_art103_mixed_cumulative_1000m"
  provisionId := "cn_05_024#103.1"
  methods := [.literal]
  basis := {
    kind := .statutoryText
    sourceTitle := "《中华人民共和国民用航空法》（2026-07-01）第一百零三条第（四）项（客货兼营两项门槛累加至 10 亿元读法）"
    effectiveDate := some 20260701
    scopeNote := "适用于申请同时经营客运/行李与货运/邮件业务的公共航空运输企业实缴注册资本核验。"
  }
  status := .unverified
  applies := fun c => c.appliesForPassengerBaggage = true ∨ c.appliesForCargoMail = true
  holds := fun c => art103CapitalThresholdCheckModel.expected .cumulativeThreshold c = true

/-- 第一百零三条第（四）项：两项候选解释的精确全称分歧域充要条件。
在单营客运或单营货运情形下两项读法完全等价；二者分歧当且仅当同时申请客运/行李与货运/邮件两项业务，
且实缴注册资本满足 `60000000000 ≤ paidInCapitalFen < 100000000000`（人民币 6 亿元以上但不足 10 亿元）。 -/
theorem art103_mixed_capital_candidates_disagreement_iff (c : Art103CapitalCase) :
    ((art103MixedHigherOnlyCandidate.holds c ∧ ¬ art103MixedCumulativeCandidate.holds c) ∨
     (art103MixedCumulativeCandidate.holds c ∧ ¬ art103MixedHigherOnlyCandidate.holds c)) ↔
      (c.appliesForPassengerBaggage = true ∧ c.appliesForCargoMail = true ∧
       60000000000 ≤ c.paidInCapitalFen ∧ c.paidInCapitalFen < 100000000000) := by
  cases hp : c.appliesForPassengerBaggage <;> cases hc : c.appliesForCargoMail <;>
    simp [art103MixedHigherOnlyCandidate, art103MixedCumulativeCandidate,
      art103CapitalThresholdCheckModel, LegalModel.literal,
      art103RequiredCapitalFen, art103PassengerMinCapitalFen, art103CargoMinCapitalFen, hp, hc] <;>
    omega

/-- 第一百零三条第（四）项：非重言见证（5 亿元双不达标、8 亿元分歧、10 亿元双达标）。 -/
theorem art103_mixed_capital_candidates_witness :
    art103MixedHigherOnlyCandidate.status = .unverified ∧
    art103MixedCumulativeCandidate.status = .unverified ∧
    art103CapitalThresholdCheckModel.expected .higherThresholdOnly ⟨true, true, 50000000000⟩ = false ∧
    art103CapitalThresholdCheckModel.expected .cumulativeThreshold ⟨true, true, 50000000000⟩ = false ∧
    art103CapitalThresholdCheckModel.expected .higherThresholdOnly ⟨true, true, 80000000000⟩ = true ∧
    art103CapitalThresholdCheckModel.expected .cumulativeThreshold ⟨true, true, 80000000000⟩ = false ∧
    art103CapitalThresholdCheckModel.expected .higherThresholdOnly ⟨true, true, 100000000000⟩ = true ∧
    art103CapitalThresholdCheckModel.expected .cumulativeThreshold ⟨true, true, 100000000000⟩ = true ∧
    DisagreeOn (fun c => c.appliesForPassengerBaggage = true ∨ c.appliesForCargoMail = true)
      art103MixedHigherOnlyCandidate.holds art103MixedCumulativeCandidate.holds := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  refine ⟨⟨true, true, 80000000000⟩, Or.inl rfl, Or.inl ?_⟩
  simp [art103MixedHigherOnlyCandidate, art103MixedCumulativeCandidate]
  decide

/-- 第一百零四条第一、二款：公共航空运输运行合格证（AOC）四项条件与按运行许可实施运行。
返回（符合取得运行合格证全部四项条件，实际运行符合运行许可规定）。 -/
@[legal_model] def art104AocConditionsModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 104, "1"⟩
      "取得公共航空运输运行合格证，应当具备下列条件：\n\n（一）有实施安全运行所必需的具有相应资格的管理人员、航空人员等专业人员；\n\n（二）有符合安全运行要求的民用航空器及其他设备、设施和航空活动场所；\n\n（三）配备实施安全运行所需的手册和其他资料；\n\n（四）建立包括组织机构、工作流程和规范在内的必要的安全运行管理体系。")
    "取得运行合格证须具备合格专业人员、符合安全要求的航空器与设施场所、安全运行手册资料及安全运行管理体系四项条件；获证企业须按运行许可规定实施运行。"
    "两项输出区分发证四要件与获证后依许可运行义务。"
    (fun qualifiedStaff safeAircraftAndFacilities manualsAndDocs safetyMgmtSystem operatesPerPermit =>
      (qualifiedStaff.and (safeAircraftAndFacilities.and (manualsAndDocs.and safetyMgmtSystem)),
       operatesPerPermit))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 104, "2"⟩ "公共航空运输企业应当按照运行许可的规定实施运行。")
        "第二款：企业须按运行许可规定实施运行。"])
    (externalFacts := ["是否具备相应资格专业人员、是否具备安全运行航空器设备设施场所、是否配备手册资料、是否建立安全运行管理体系、是否按运行许可规定实施运行。"])

/-- 第一百零四条：运行合格证四要件与依许可运行双输出全称充要条件。 -/
theorem art104_aoc_conditions_iff (st fac man sms op : FactStatus) :
    ((art104AocConditionsModel.expected st fac man sms op).1 = .established ↔
      st = .established ∧ fac = .established ∧ man = .established ∧ sms = .established) ∧
    ((art104AocConditionsModel.expected st fac man sms op).1 = .negated ↔
      st = .negated ∨ fac = .negated ∨ man = .negated ∨ sms = .negated) ∧
    ((art104AocConditionsModel.expected st fac man sms op).2 = .established ↔ op = .established) ∧
    ((art104AocConditionsModel.expected st fac man sms op).2 = .negated ↔ op = .negated) := by
  simp [art104AocConditionsModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第一百零五条明列的两类公共航空运输行政许可审批期限对象。 -/
@[legal_model, legal_non_action] inductive Art105PermitApplicationKind where
  | businessLicense
  | airOperatorCertificate
  deriving DecidableEq, Repr

/-- 第一百零五条：两类行政许可审批期限范围模型。 -/
@[legal_model] def art105PermitKindsModel : LegalModel (List Art105PermitApplicationKind) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 105, "1"⟩
      "国务院民用航空主管部门应当自受理公共航空运输企业经营许可证申请之日起六个月内、受理公共航空运输运行合格证申请之日起十二个月内作出批准或者不予批准的决定。决定批准的，颁发相应许可证件；不予批准的，书面告知申请人并说明理由。")
    "经营许可证审批期限为自受理之日起 6 个公历月，运行合格证审批期限为自受理之日起 12 个公历月。"
    "直接复用 `CnLaw.Kernel.TimePeriod.computePeriodEnd` 计算精确公历月期限，杜绝 180/365 天近似。"
    [.businessLicense, .airOperatorCertificate]

/-- 第一百零五条两类许可词项映射。 -/
@[legal_model] def art105PermitKindsMapping :
    LegalModel.EnumerationMapping art105PermitKindsModel :=
  art105PermitKindsModel.mapAtoms
    [("公共航空运输企业经营许可证", .businessLicense),
     ("公共航空运输运行合格证", .airOperatorCertificate)]

/-- 第一百零五条：精确公历计算经营许可证（6 个月）与运行合格证（12 个月）审批截止日（复用 `TimePeriod.computePeriodEnd`）。 -/
@[legal_model] def art105DecisionDeadlineModel :
    LegalModel (Art105PermitApplicationKind → Ymd → StartRule → TimeOutcome Ymd) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 105, "1"⟩
      "国务院民用航空主管部门应当自受理公共航空运输企业经营许可证申请之日起六个月内、受理公共航空运输运行合格证申请之日起十二个月内作出批准或者不予批准的决定。决定批准的，颁发相应许可证件；不予批准的，书面告知申请人并说明理由。")
    "按公历 6 个月（经营许可证）和 12 个月（运行合格证）精确计算审批期限届满日，自动处理闰年与月末截断。"
    "开放 `StartRule` 参数以忠实呈现起算日排除/包含区别，失败关闭处理非法日期。"
    (fun kind acceptedDate startRule =>
      let spec : PeriodSpec :=
        match kind with
        | .businessLicense => .months 6
        | .airOperatorCertificate => .months 12
      computePeriodEnd acceptedDate spec startRule .noRollover (fun _ => .workday))
    (externalFacts := ["申请许可证类别、受理申请公历日期、起算日计入规则。"])

/-- 第一百零五条：决定结果后续程序（批准须颁证，不予批准须书面告知并说明理由）。 -/
@[legal_model] def art105DecisionOutcomeModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 105, "1"⟩
      "国务院民用航空主管部门应当自受理公共航空运输企业经营许可证申请之日起六个月内、受理公共航空运输运行合格证申请之日起十二个月内作出批准或者不予批准的决定。决定批准的，颁发相应许可证件；不予批准的，书面告知申请人并说明理由。")
    "批准决定对应颁发相应许可证件义务，不予批准决定对应书面告知申请人并说明理由双重义务。"
    "基于强克莱尼三值逻辑（不预设排中律），当批准与否（decisionApproved）未决时，除批准与不予批准双支后续义务均已确定否定而致整体否定外，结果保持未决（.undetermined）。"
    (fun decisionApproved licenseIssued writtenNoticeGiven reasonsExplained =>
      let approvedBranch := decisionApproved.and licenseIssued
      let deniedBranch := decisionApproved.not.and (writtenNoticeGiven.and reasonsExplained)
      approvedBranch.or deniedBranch)
    (externalFacts := ["是否决定批准、是否颁发相应许可证件、是否书面告知申请人、是否说明理由。"])

/-- 第一百零五条：审批后续程序全称充要条件、经营许可证 6 个月/运行合格证 12 个月全称精确公历公式及闰年月末截断验证。 -/
theorem art105_decision_and_calendar_spec (app iss notc reas : FactStatus) :
    (art105DecisionOutcomeModel.expected app iss notc reas = .established ↔
      (app = .established ∧ iss = .established) ∨
      (app = .negated ∧ notc = .established ∧ reas = .established)) ∧
    (art105DecisionOutcomeModel.expected app iss notc reas = .negated ↔
      (app = .negated ∨ iss = .negated) ∧
      (app = .established ∨ notc = .negated ∨ reas = .negated)) ∧
    (∀ (d : Ymd) (sr : StartRule),
      art105DecisionDeadlineModel.expected .businessLicense d sr =
        computePeriodEnd d (.months 6) sr .noRollover (fun _ => .workday)) ∧
    (∀ (d : Ymd) (sr : StartRule),
      art105DecisionDeadlineModel.expected .airOperatorCertificate d sr =
        computePeriodEnd d (.months 12) sr .noRollover (fun _ => .workday)) ∧
    art105DecisionDeadlineModel.expected .businessLicense ⟨2027, 8, 31⟩ .excludeStartDay = .determined ⟨2028, 2, 29⟩ ∧
    art105DecisionDeadlineModel.expected .businessLicense ⟨2026, 8, 31⟩ .excludeStartDay = .determined ⟨2027, 2, 28⟩ ∧
    art105DecisionDeadlineModel.expected .airOperatorCertificate ⟨2028, 2, 29⟩ .excludeStartDay = .determined ⟨2029, 2, 28⟩ ∧
    art105DecisionDeadlineModel.expected .businessLicense ⟨2026, 7, 1⟩ .includeStartDay = .determined ⟨2026, 12, 31⟩ := by
  refine ⟨?_, ?_, fun _ _ => rfl, fun _ _ => rfl, by decide, by decide, by decide, by decide⟩
  · simp [art105DecisionOutcomeModel, LegalModel.literal, and_est_iff, or_est_iff, not_est_iff]
  · simp [art105DecisionOutcomeModel, LegalModel.literal, and_neg_iff, or_neg_iff, not_neg_iff]

/-! ## 第一百零六条至第一百一十四条：航线运价、不定期运输、禁运危品安检、口岸邮件与责任保险 -/

/-- 第一百零六条第一、二款：定期航班航线新开/暂停/终止报批与班期时刻公布义务。
返回（航线新开暂停终止审批合规，定期航班班期时刻公布合规）。 -/
@[legal_model] def art106ScheduledRoutesModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 106, "1"⟩
      "公共航空运输企业申请经营定期航班运输（以下简称航班运输）的航线，暂停、终止经营的航线，应当报经国务院民用航空主管部门批准。")
    "公共航空运输企业新开、暂停或终止定期航班航线均须报经国务院民航主管部门批准；经营定期航班运输须公布班期时刻。"
    "两项输出分别锁定航线变更报批与班期时刻公开。"
    (fun routeOpenSuspendOrTerminate approvedByCaac operatingScheduledFlights schedulePublished =>
      (routeOpenSuspendOrTerminate.not.or approvedByCaac,
       operatingScheduledFlights.not.or schedulePublished))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 106, "2"⟩ "公共航空运输企业经营航班运输，应当公布班期时刻。")
        "第二款：经营定期航班运输须公布班期时刻。"])
    (externalFacts := ["是否申请经营或暂停/终止定期航班航线、是否报经民航主管部门批准、是否经营航班运输、是否公布班期时刻。"])

/-- 第一百零六条：定期航班航线审批与班期时刻公布双输出全称充要条件。 -/
theorem art106_scheduled_routes_iff (chg app ops pub : FactStatus) :
    ((art106ScheduledRoutesModel.expected chg app ops pub).1 = .established ↔
      chg = .negated ∨ app = .established) ∧
    ((art106ScheduledRoutesModel.expected chg app ops pub).1 = .negated ↔
      chg = .established ∧ app = .negated) ∧
    ((art106ScheduledRoutesModel.expected chg app ops pub).2 = .established ↔
      ops = .negated ∨ pub = .established) ∧
    ((art106ScheduledRoutesModel.expected chg app ops pub).2 = .negated ↔
      ops = .established ∧ pub = .negated) := by
  simp [art106ScheduledRoutesModel, LegalModel.literal, or_est_iff, or_neg_iff,
    not_est_iff, not_neg_iff]

/-- 第一百零七条第一至三款：营业收费项目、国内运价管理办法与国际运价双轨定价判定。
返回（营业收费项目确定合规，国内运价管理办法合规，国际运价定价依据合规）。 -/
@[legal_model] def art107TariffsAndFeesModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 107, "1"⟩ "公共航空运输企业的营业收费项目，由国务院民用航空主管部门确定。")
    "营业收费项目由民航主管部门确定；国内运价管理办法由民航主管部门会同国务院价格主管部门制定并报国务院批准；国际运价有双边政府协定协议的依协定执行，无协定协议的参照国际市场价格确定。"
    "国际运价严格区分“存在政府间协定/协议”与“无协定/协议”两条排他路径。"
    (fun feeItemsSetByCaac domTariffDraftedByCaacAndPricing domTariffApprovedBySc
         bilateralGovAgreementExists followsBilateralAgreement followsIntlMarketPrice =>
      let intlTrack :=
        (bilateralGovAgreementExists.and followsBilateralAgreement).or
          (bilateralGovAgreementExists.not.and followsIntlMarketPrice)
      (feeItemsSetByCaac,
       domTariffDraftedByCaacAndPricing.and domTariffApprovedBySc,
       intlTrack))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 107, "2"⟩
        "国内航空运输的运价管理办法，由国务院民用航空主管部门会同国务院价格主管部门制定，报国务院批准后执行。")
        "第二款：国内运价管理办法制定主体与国务院批准程序。",
       .related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 107, "3"⟩
        "国际航空运输运价的制定按照中华人民共和国政府与外国政府签订的协定、协议的规定执行；没有协定、协议的，参照国际航空运输市场价格确定。")
        "第三款：国际运价协定优先、无协定参照国际市场价格。"])
    (externalFacts := ["营业收费项目是否由民航主管部门确定、国内运价办法是否会同价格主管部门制定并报国务院批准、是否存在双边政府协定协议、是否按协定或参照国际市场价格执行。"])

/-- 第一百零七条：收费项目、国内运价与国际运价三输出全称充要条件。 -/
theorem art107_tariffs_and_fees_iff (fee dr app agr folA folM : FactStatus) :
    ((art107TariffsAndFeesModel.expected fee dr app agr folA folM).1 = .established ↔ fee = .established) ∧
    ((art107TariffsAndFeesModel.expected fee dr app agr folA folM).1 = .negated ↔ fee = .negated) ∧
    ((art107TariffsAndFeesModel.expected fee dr app agr folA folM).2.1 = .established ↔
      dr = .established ∧ app = .established) ∧
    ((art107TariffsAndFeesModel.expected fee dr app agr folA folM).2.1 = .negated ↔
      dr = .negated ∨ app = .negated) ∧
    ((art107TariffsAndFeesModel.expected fee dr app agr folA folM).2.2 = .established ↔
      (agr = .established ∧ folA = .established) ∨ (agr = .negated ∧ folM = .established)) ∧
    ((art107TariffsAndFeesModel.expected fee dr app agr folA folM).2.2 = .negated ↔
      (agr = .negated ∨ folA = .negated) ∧ (agr = .established ∨ folM = .negated)) := by
  simp [art107TariffsAndFeesModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第一百零八条：不定期运输审批与不得影响航班运输正常经营双要件。 -/
@[legal_model] def art108NonScheduledTransportModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 108, "1"⟩
      "公共航空运输企业从事不定期运输，应当经国务院民用航空主管部门批准，并不得影响航班运输的正常经营。")
    "从事不定期运输必须经国务院民航主管部门批准，且不得影响定期航班运输的正常经营。"
    "两项限制同时满足方为合规。"
    (fun engagedInNonScheduled approvedByCaac impairsScheduledFlights =>
      engagedInNonScheduled.not.or (approvedByCaac.and impairsScheduledFlights.not))
    (externalFacts := ["是否从事不定期运输、是否经国务院民航主管部门批准、是否影响航班运输正常经营。"])

/-- 第一百零八条：不定期运输双要件全称充要条件。 -/
theorem art108_non_scheduled_transport_iff (eng app imp : FactStatus) :
    (art108NonScheduledTransportModel.expected eng app imp = .established ↔
      eng = .negated ∨ (app = .established ∧ imp = .negated)) ∧
    (art108NonScheduledTransportModel.expected eng app imp = .negated ↔
      eng = .established ∧ (app = .negated ∨ imp = .established)) := by
  simp [art108NonScheduledTransportModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第一百零九条第一、二款：绝对禁运物品红线与作战军火/作战物资特批运输规则。
返回（不违反法定禁运物品红线，不违反作战军火物资审批禁令，整体运输合规）。 -/
@[legal_model] def art109ProhibitedAndMilitaryCargoModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 109, "1"⟩ "公共航空运输企业不得运输法律、行政法规禁止运输的物品。")
    "法律、行政法规禁止运输的物品绝对不得运输；作战军火、作战物资未经国务院民航主管部门批准不得运输。"
    "严格区分无例外绝对禁运与附审批条件的作战军火物资运输。"
    (fun carriesStatutorilyProhibitedGoods carriesMilitaryArmsOrSupplies approvedByCaacForMilitary =>
      let noProhibited := carriesStatutorilyProhibitedGoods.not
      let militaryOk := carriesMilitaryArmsOrSupplies.not.or approvedByCaacForMilitary
      (noProhibited, militaryOk, noProhibited.and militaryOk))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 109, "2"⟩
        "公共航空运输企业未经国务院民用航空主管部门批准，不得运输作战军火、作战物资。")
        "第二款：作战军火、作战物资未经民航主管部门批准不得运输。"])
    (externalFacts := ["是否运输法律行政法规禁止运输物品、是否运输作战军火或作战物资、是否经国务院民航主管部门批准。"])

/-- 第一百零九条：绝对禁运与作战军火审批三输出全称充要条件。 -/
theorem art109_prohibited_and_military_cargo_iff (proh mil app : FactStatus) :
    ((art109ProhibitedAndMilitaryCargoModel.expected proh mil app).1 = .established ↔ proh = .negated) ∧
    ((art109ProhibitedAndMilitaryCargoModel.expected proh mil app).1 = .negated ↔ proh = .established) ∧
    ((art109ProhibitedAndMilitaryCargoModel.expected proh mil app).2.1 = .established ↔
      mil = .negated ∨ app = .established) ∧
    ((art109ProhibitedAndMilitaryCargoModel.expected proh mil app).2.1 = .negated ↔
      mil = .established ∧ app = .negated) ∧
    ((art109ProhibitedAndMilitaryCargoModel.expected proh mil app).2.2 = .established ↔
      proh = .negated ∧ (mil = .negated ∨ app = .established)) ∧
    ((art109ProhibitedAndMilitaryCargoModel.expected proh mil app).2.2 = .negated ↔
      proh = .established ∨ (mil = .established ∧ app = .negated)) := by
  simp [art109ProhibitedAndMilitaryCargoModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第一百一十条第一、二款：危险品航空运输合规与危险品目录公布。 -/
@[legal_model] def art110DangerousGoodsTransportModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 110, "1"⟩ "公共航空运输企业从事危险品运输，应当遵守国家有关规定，并取得危险品航空运输许可。")
    "从事危险品航空运输须同时遵守国家有关规定并取得危险品航空运输许可；危险品目录由国务院民航主管部门规定并公布。"
    "两项输出区分企业运输许可合规与主管部门目录公布。"
    (fun carriesDangerousGoods compliesNationalRules holdsDgPermit catalogIssuedAndPublishedByCaac =>
      (carriesDangerousGoods.not.or (compliesNationalRules.and holdsDgPermit),
       catalogIssuedAndPublishedByCaac))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 110, "2"⟩ "航空运输危险品目录由国务院民用航空主管部门规定并公布。")
        "第二款：航空运输危险品目录由民航主管部门规定并公布。"])
    (externalFacts := ["是否从事危险品运输、是否遵守国家有关规定、是否取得危险品航空运输许可、目录是否由民航主管部门规定公布。"])

/-- 第一百一十条：危险品运输许可与目录公布双输出全称充要条件。 -/
theorem art110_dangerous_goods_transport_iff (dg rules perm cat : FactStatus) :
    ((art110DangerousGoodsTransportModel.expected dg rules perm cat).1 = .established ↔
      dg = .negated ∨ (rules = .established ∧ perm = .established)) ∧
    ((art110DangerousGoodsTransportModel.expected dg rules perm cat).1 = .negated ↔
      dg = .established ∧ (rules = .negated ∨ perm = .negated)) ∧
    ((art110DangerousGoodsTransportModel.expected dg rules perm cat).2 = .established ↔ cat = .established) ∧
    ((art110DangerousGoodsTransportModel.expected dg rules perm cat).2 = .negated ↔ cat = .negated) := by
  simp [art110DangerousGoodsTransportModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第一百一十一条第一、二款：旅客、行李与货物三类安检准入红线。
返回（旅客安检准入合规，行李安检准入合规，货物安检或安全措施合规）。 -/
@[legal_model] def art111SecurityScreeningModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 111, "1"⟩
      "公共航空运输企业不得运输拒绝接受安全检查的旅客，不得违反国家有关规定运输未经安全检查的行李。")
    "拒绝接受安全检查的旅客一律不得承运；未经安全检查的行李不得违反国家规定承运；承运货物须按民航主管部门规定进行安检或采取其他保证安全的措施。"
    "准确保留第一款旅客绝对禁运与行李“违反国家有关规定”限定，以及第二款货物“安检或者其他保证安全措施”二择其一。"
    (fun passengerRefusedScreening baggageUnscreenedUnlawfully
         carriesCargo cargoScreenedPerCaac cargoOtherSafetyMeasuresPerCaac =>
      (passengerRefusedScreening.not,
       baggageUnscreenedUnlawfully.not,
       carriesCargo.not.or (cargoScreenedPerCaac.or cargoOtherSafetyMeasuresPerCaac)))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 111, "2"⟩
        "公共航空运输企业应当按照国务院民用航空主管部门的规定，对承运的货物进行安全检查或者采取其他保证安全的措施。")
        "第二款：货物按规定安检或采取其他保证安全措施。"])
    (externalFacts := ["旅客是否拒绝接受安检、是否违反国家规定运输未经安检行李、是否承运货物、货物是否按规定安检或采取其他保证安全措施。"])

/-- 第一百一十一条：旅客、行李、货物安检红线三输出全称充要条件。 -/
theorem art111_security_screening_iff (paxRef bagUnl cargo scr oth : FactStatus) :
    ((art111SecurityScreeningModel.expected paxRef bagUnl cargo scr oth).1 = .established ↔
      paxRef = .negated) ∧
    ((art111SecurityScreeningModel.expected paxRef bagUnl cargo scr oth).1 = .negated ↔
      paxRef = .established) ∧
    ((art111SecurityScreeningModel.expected paxRef bagUnl cargo scr oth).2.1 = .established ↔
      bagUnl = .negated) ∧
    ((art111SecurityScreeningModel.expected paxRef bagUnl cargo scr oth).2.1 = .negated ↔
      bagUnl = .established) ∧
    ((art111SecurityScreeningModel.expected paxRef bagUnl cargo scr oth).2.2 = .established ↔
      cargo = .negated ∨ scr = .established ∨ oth = .established) ∧
    ((art111SecurityScreeningModel.expected paxRef bagUnl cargo scr oth).2.2 = .negated ↔
      cargo = .established ∧ scr = .negated ∧ oth = .negated) := by
  simp [art111SecurityScreeningModel, LegalModel.literal,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第一百一十二条第一、二款：国际航空运输口岸检查检疫接受义务与禁入出过境通知义务。
返回（接受检查检疫及避免不必要延误合规，主管部门依法禁入出过境时通知企业合规）。 -/
@[legal_model] def art112InternationalBorderInspectionModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 112, "1"⟩
      "公共航空运输企业从事国际航空运输的民用航空器及其所载人员、行李、货物应当接受移民管理、海关等主管部门依法实施的检查、检疫；检查、检疫应当避免不必要的延误。")
    "从事国际航空运输的航空器及所载人、行李、货物须接受移民管理、海关等依法检查检疫并避免不必要延误；主管部门依法禁止出入境或过境的应当通知公共航空运输企业。"
    "两项输出区分检查检疫配合与禁运通知义务。"
    (fun isIntlTransport acceptedLawfulInspection avoidedUnnecessaryDelay
         entryExitTransitProhibited carrierNotifiedByAuthority =>
      (isIntlTransport.not.or (acceptedLawfulInspection.and avoidedUnnecessaryDelay),
       entryExitTransitProhibited.not.or carrierNotifiedByAuthority))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 112, "2"⟩
        "有关主管部门依法禁止人员、行李和货物入境、出境或者过境的，应当通知公共航空运输企业。")
        "第二款：依法禁止人、行李或货物入出过境时应当通知公共航空运输企业。"])
    (externalFacts := ["是否从事国际航空运输、是否接受依法检查检疫、是否避免不必要延误、是否依法禁止入出过境、是否通知公共航空运输企业。"])

/-- 第一百一十二条：国际检查检疫与禁入出过境通知双输出全称充要条件。 -/
theorem art112_international_border_inspection_iff (intl acc nodel proh notf : FactStatus) :
    ((art112InternationalBorderInspectionModel.expected intl acc nodel proh notf).1 = .established ↔
      intl = .negated ∨ (acc = .established ∧ nodel = .established)) ∧
    ((art112InternationalBorderInspectionModel.expected intl acc nodel proh notf).1 = .negated ↔
      intl = .established ∧ (acc = .negated ∨ nodel = .negated)) ∧
    ((art112InternationalBorderInspectionModel.expected intl acc nodel proh notf).2 = .established ↔
      proh = .negated ∨ notf = .established) ∧
    ((art112InternationalBorderInspectionModel.expected intl acc nodel proh notf).2 = .negated ↔
      proh = .established ∧ notf = .negated) := by
  simp [art112InternationalBorderInspectionModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第一百一十三条：公共航空运输企业依法优先运输邮件义务。 -/
@[legal_model] def art113MailPriorityModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 113, "1"⟩ "公共航空运输企业应当依照有关法律、行政法规的规定优先运输邮件。")
    "公共航空运输企业须依照有关法律、行政法规的规定对邮件给予运输优先权。"
    "无邮件待运时不触发优先运输义务。"
    (fun hasMailTenderedPerLaw prioritizedMailTransport =>
      hasMailTenderedPerLaw.not.or prioritizedMailTransport)
    (externalFacts := ["是否存在依法交付运输的邮件、公共航空运输企业是否给予优先运输。"])

/-- 第一百一十三条：邮件优先运输义务全称充要条件。 -/
theorem art113_mail_priority_iff (mail prio : FactStatus) :
    (art113MailPriorityModel.expected mail prio = .established ↔
      mail = .negated ∨ prio = .established) ∧
    (art113MailPriorityModel.expected mail prio = .negated ↔
      mail = .established ∧ prio = .negated) := by
  simp [art113MailPriorityModel, LegalModel.literal, or_est_iff, or_neg_iff,
    not_est_iff, not_neg_iff]

/-- 第一百一十四条明列的责任保险或财务担保必须覆盖的四类法定赔偿责任风险。 -/
@[legal_model, legal_non_action] inductive Art114LiabilityCoverageRisk where
  | passengerLiability
  | baggageLiability
  | cargoLiability
  | thirdPartyLiability
  deriving DecidableEq, Repr

/-- 第一百一十四条：四类强制保险/财务担保覆盖风险范围模型。 -/
@[legal_model] def art114CoverageRisksModel : LegalModel (List Art114LiabilityCoverageRisk) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 114, "1"⟩
      "公共航空运输企业应当就所从事的公共航空运输的旅客、行李、货物以及可能对第三人承担的赔偿责任依法投保责任保险或者取得相应的财务担保。")
    "列明责任保险或相应财务担保须覆盖旅客、行李、货物及第三人四类法定赔偿责任。"
    "每项责任均允许通过投保责任保险或者取得相应财务担保二择其一满足。"
    [.passengerLiability, .baggageLiability, .cargoLiability, .thirdPartyLiability]

/-- 第一百一十四条四类赔偿责任词项映射。 -/
@[legal_model] def art114CoverageRisksMapping :
    LegalModel.EnumerationMapping art114CoverageRisksModel :=
  art114CoverageRisksModel.mapAtoms
    [("旅客", .passengerLiability), ("行李", .baggageLiability),
     ("货物", .cargoLiability), ("第三人", .thirdPartyLiability)]

/-- 第一百一十四条：责任保险或相应财务担保覆盖合规判定。 -/
@[legal_model] def art114LiabilityInsuranceOrGuaranteeModel :
    LegalModel ((Art114LiabilityCoverageRisk → FactStatus) →
      (Art114LiabilityCoverageRisk → FactStatus) → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 114, "1"⟩
      "公共航空运输企业应当就所从事的公共航空运输的旅客、行李、货物以及可能对第三人承担的赔偿责任依法投保责任保险或者取得相应的财务担保。")
    "对旅客、行李、货物及第三人四类赔偿责任，企业均须分别投保责任保险或取得相应财务担保。"
    "四类风险全部满足方为合规；任一风险既无责任保险又无财务担保即否定。"
    (fun insured guaranteed =>
      allOf (art114CoverageRisksModel.expected.map fun r => (insured r).or (guaranteed r)))
    (externalFacts := ["对旅客、行李、货物及第三人赔偿责任是否分别依法投保责任保险或取得相应财务担保。"])

/-- 第一百一十四条：四类责任保险或财务担保全覆盖全称充要条件。 -/
theorem art114_liability_insurance_or_guarantee_iff
    (ins guar : Art114LiabilityCoverageRisk → FactStatus) :
    (art114LiabilityInsuranceOrGuaranteeModel.expected ins guar = .established ↔
      (ins .passengerLiability = .established ∨ guar .passengerLiability = .established) ∧
      (ins .baggageLiability = .established ∨ guar .baggageLiability = .established) ∧
      (ins .cargoLiability = .established ∨ guar .cargoLiability = .established) ∧
      (ins .thirdPartyLiability = .established ∨ guar .thirdPartyLiability = .established)) ∧
    (art114LiabilityInsuranceOrGuaranteeModel.expected ins guar = .negated ↔
      (ins .passengerLiability = .negated ∧ guar .passengerLiability = .negated) ∨
      (ins .baggageLiability = .negated ∧ guar .baggageLiability = .negated) ∨
      (ins .cargoLiability = .negated ∧ guar .cargoLiability = .negated) ∨
      (ins .thirdPartyLiability = .negated ∧ guar .thirdPartyLiability = .negated)) := by
  simp [art114LiabilityInsuranceOrGuaranteeModel, art114CoverageRisksModel, LegalModel.literal,
    allOf, and_est_iff, and_neg_iff, or_est_iff, or_neg_iff]

end CnLaw.Semantics.Economic.CivilAviation.PublicAirTransportEnterprises
