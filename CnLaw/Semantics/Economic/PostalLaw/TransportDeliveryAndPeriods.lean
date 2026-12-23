import CnLaw.Semantics.Economic.PostalLaw.Editions
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国邮政法》第三章（下：第 27–38 条）与第四章 邮政资费（第 39–44 条）

版本：2015-04-24 第二次修正，同日施行（`cn_05_006`）。
涵盖条文：第 27、28、29、30、31、32、33、34、35、36、37、38、39、40、41、42、43、44 条（共 18 条）。

## 阅读导航
- 第 27–31 条：普遍服务优先运输与装卸通道、邮政专用标志车船通行停放豁免与禁止挪用、海运免分摊共同海损、国际邮件海关监管与进出境检疫；
- 第 32–34 条：三种投递方式、无法投递又无法退回信件的**精确公历六个月**销毁期间（`TimePeriod`）、邮政汇款 **60 日兑领 + 双路径精确公历一年**上缴国库期间（`TimePeriod`）；
- 第 35–38 条：邮件秘密与用户信息保密、依法安全检查配合保密、七类禁寄内容枚举、五类妨害邮政行为枚举；
- 第 39–44 条：政府指导价/定价与市场调节价分流、资费听取意见与成本报送、邮资凭证六类枚举与禁止伪造仿印、三类邮票发行备案/审定/选题图案审查、邮资凭证禁兑现金及**提前九十日公告 + 精确公历一年换领**（`TimePeriod`）、四类不得使用邮资凭证。
-/

namespace CnLaw.Semantics.Economic.PostalLaw.TransportDeliveryAndPeriods
open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.Semantics.Economic.PostalLaw

@[legal_auxiliary "公历日历期间计算使用的无节假日顺延常量日程"]
private def rawCalendarSchedule : DaySchedule := fun _ => .workday

/-! ## 第三章（下）：运输、投递、期间、保密与禁令（第 27–38 条） -/

/-- 第 27 条：提供邮政普遍服务的邮政企业交运邮件的优先运输及装卸通道保障。 -/
@[legal_model] def priorityTransportAndAccess :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 27) "1"
        "对提供邮政普遍服务的邮政企业交运的邮件，铁路、公路、水路、航空等运输企业应当优先安排运输，车站、港口、机场应当安排装卸场所和出入通道。"
     methods := [.literal]
     conclusion := "属于提供普遍服务的邮政企业交运邮件时，第一分量核验运输企业优先安排运输，第二分量核验车站/港口/机场安排装卸场所与出入通道。"
     scopeNote := "仅限提供邮政普遍服务的邮政企业交运邮件，不自动扩展至快递企业（第59条未准用本条）。"
     externalFacts := ["普遍服务邮政企业交运属性、优先安排运输事实、装卸场所安排事实、出入通道安排事实。"] },
   fun isUniversalPostalMail priorityTransport loadingArea accessChannel =>
     if isUniversalPostalMail = .established then
       (priorityTransport, loadingArea.and accessChannel)
     else (.undetermined, .undetermined)⟩

theorem priorityTransport_iff (u p l a : FactStatus) :
    (priorityTransportAndAccess.expected u p l a).1 = .established ∧
    (priorityTransportAndAccess.expected u p l a).2 = .established ↔
      u = .established ∧ p = .established ∧ l = .established ∧ a = .established := by
  cases u <;> cases p <;> cases l <;> cases a <;> decide

/-- 第 28 条带有邮政专用标志车船的优先放行、禁行/禁停豁免及禁止挪用核验输入。 -/
@[legal_model] structure MarkedVehicleInput where
  hasPostalMark : FactStatus
  /-- 是否正在运递邮件。 -/
  carryingMail : FactStatus
  /-- 确需通过禁行路段或确需在禁停地点停车。 -/
  genuinelyNecessary : FactStatus
  /-- 经公安机关交通管理部门同意。 -/
  trafficPoliceConsent : FactStatus
  /-- 在确保安全的前提下。 -/
  safetyEnsured : FactStatus
  /-- 邮政企业利用该车船从事邮件运递以外的经营性活动。 -/
  nonMailCommercialUse : FactStatus
  /-- 邮政企业以出租等方式允许其他单位或个人使用该车船。 -/
  leasedOrPermittedToOthers : FactStatus

/-- 第 28 条第 1–3 款：输出 `(禁行/禁停通行停放豁免成立, 触犯第3款企业禁令)`。 -/
@[legal_model] def markedVehicleRule :
    LegalModel (MarkedVehicleInput → FactStatus × FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 28) "2"
        "带有邮政专用标志的车辆运递邮件，确需通过公安机关交通管理部门划定的禁行路段或者确需在禁止停车的地点停车的，经公安机关交通管理部门同意，在确保安全的前提下，可以通行或者停车。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨postalLawFamily.source .amended2015 (.ordinary 28) "1"
         "带有邮政专用标志的车船进出港口、通过渡口时，应当优先放行。", .relatedProvision, "进出港口、渡口优先放行。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 28) "3"
         "邮政企业不得利用带有邮政专用标志的车船从事邮件运递以外的经营性活动，不得以出租等方式允许其他单位或者个人使用带有邮政专用标志的车船。", .relatedProvision, "企业禁令限于“经营性”非运递活动及出租出借，区别于第69条第2款从业人员一切非运递活动。"⟩]
     conclusion := "通行/停车豁免须同时具备专用标志、运递邮件、确需、交管部门同意及确保安全五要件；企业从事非运递经营性活动或出租允许他人使用即触犯第3款禁令。"
     scopeNote := "第3款仅规制邮政企业经营性挪用或出租出借；从业人员从事非经营性邮件运递以外活动由第69条第2款另行规制。"
     externalFacts := ["专用标志、运递邮件状态、确需程度、交管部门同意、安全前提、非运递经营性使用及出租出借事实。"] },
   fun x =>
     (FactStatus.all [x.hasPostalMark, x.carryingMail, x.genuinelyNecessary,
        x.trafficPoliceConsent, x.safetyEnsured],
      x.hasPostalMark.and (x.nonMailCommercialUse.or x.leasedOrPermittedToOthers))⟩

theorem markedVehicle_exemption_requires_consent_and_safety (x : MarkedVehicleInput) :
    (markedVehicleRule.expected x).1 = .established ↔
      x.hasPostalMark = .established ∧ x.carryingMail = .established ∧
      x.genuinelyNecessary = .established ∧ x.trafficPoliceConsent = .established ∧
      x.safetyEnsured = .established := by
  simp [markedVehicleRule, FactStatus.all, fs_and_established]

theorem markedVehicle_nonCommercial_enterprise_use_outside_art28_3 (c n t s : FactStatus) :
    (markedVehicleRule.expected ⟨.established, c, n, t, s, .negated, .negated⟩).2 = .negated := rfl

/-- 第 29 条：邮件通过海上运输时，不参与分摊共同海损。 -/
@[legal_model] def maritimeGeneralAverageExemption :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 29) "1"
        "邮件通过海上运输时，不参与分摊共同海损。"
     methods := [.literal]
     conclusion := "凡属邮政企业寄递之邮件且通过海上运输时，法定免于参与分摊共同海损。"
     scopeNote := "第59条未将本条准用于快件；非海上运输或非邮件物品之共同海损分摊另依《海商法》核定。"
     externalFacts := ["是否属本法所称邮件、是否处于海上运输过程。"] },
   fun isMail bySeaTransport => isMail.and bySeaTransport⟩

theorem maritime_mail_exempt_iff (m s : FactStatus) :
    maritimeGeneralAverageExemption.expected m s = .established ↔
      m = .established ∧ s = .established := by
  simp [maritimeGeneralAverageExemption, fs_and_established]

/-- 第 30 条：海关依照《中华人民共和国海关法》对国际邮袋、邮件集装箱和国际邮递物品实施监管。 -/
@[legal_model] def customsInternationalSupervision :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 30) "1"
        "海关依照《中华人民共和国海关法》的规定，对进出境的国际邮袋、邮件集装箱和国际邮递物品实施监管。"
     methods := [.literal]
     conclusion := "进出境的国际邮袋、邮件集装箱或国际邮递物品均落入海关依《海关法》监管范围。"
     scopeNote := "仅判定是否落入第30条海关监管触发条件，具体查验征税程序另见《海关法》。"
     externalFacts := ["进出境属性及对象是否属国际邮袋、邮件集装箱或国际邮递物品。"] },
   fun isCrossBorder isMailBag isMailContainer isIntlPostalItem =>
     isCrossBorder.and (isMailBag.or (isMailContainer.or isIntlPostalItem))⟩

theorem customsSupervision_iff (cb b c i : FactStatus) :
    customsInternationalSupervision.expected cb b c i = .established ↔
      cb = .established ∧ (b = .established ∨ c = .established ∨ i = .established) := by
  simp [customsInternationalSupervision, fs_and_established, fs_or_established]

/-- 第 31 条：进出境邮件的检疫由进出境检验检疫机构依法实施。 -/
@[legal_model] def entryExitMailQuarantine :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 31) "1"
        "进出境邮件的检疫，由进出境检验检疫机构依法实施。"
     methods := [.literal]
     conclusion := "进出境邮件须接受法定进出境检验检疫机构依法实施的检疫。"
     scopeNote := "2018年国务院机构改革将出入境检验检疫管理职责划入海关总署，实务中由海关依法承接；模型忠实保留2015年条文法定检疫触发条件。"
     externalFacts := ["是否属进出境邮件、是否经法定检疫机构依法实施检疫。"] },
   fun isCrossBorderMail lawfullyQuarantined =>
     if isCrossBorderMail = .established then lawfullyQuarantined else .undetermined⟩

theorem quarantine_iff (cb q : FactStatus) :
    entryExitMailQuarantine.expected cb q = .established ↔
      cb = .established ∧ q = .established := by
  simp [entryExitMailQuarantine, fs_guarded_established]

/-- 第 32 条第 1 款三种法定投递方式。 -/
@[legal_model, legal_non_action] inductive DeliveryMode where
  | byAddress
  | userPickup
  | agreedOther
  deriving DecidableEq, Repr

@[legal_model] def deliveryModes : LegalModel (List DeliveryMode) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 32) "1"
        "邮政企业采取按址投递、用户领取或者与用户协商的其他方式投递邮件。"
     methods := [.literal]
     supporting := [
       ⟨postalLawFamily.source .amended2015 (.ordinary 32) "2"
         "机关、企业事业单位、住宅小区管理单位等应当为邮政企业投递邮件提供便利。单位用户地址变更的，应当及时通知邮政企业。", .relatedProvision, "投递便利提供与单位用户地址变更及时通知义务。"⟩]
     conclusion := "邮政企业可采取按址投递、用户领取或与用户协商的其他方式投递，相关管理单位须提供投递便利，单位用户地址变更须及时通知。"
     scopeNote := "协商方式须实际经用户合意，不得由企业单方强制替代。" },
   [.byAddress, .userPickup, .agreedOther]⟩

@[legal_model] def deliveryModeTerms : LegalModel.EnumerationMapping deliveryModes :=
  { entries := [
      ("按址投递", [.byAddress]),
      ("用户领取", [.userPickup]),
      ("与用户协商的其他方式", [.agreedOther])] }

@[legal_model] def deliveryFacilitationCheck :
    LegalModel (Option DeliveryMode → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := deliveryModes.reading.source
     methods := [.literal, .systematic]
     supporting := deliveryModes.reading.supporting
     conclusion := "选定法定投递方式且相关管理单位提供便利，并在单位用户地址变更时及时通知，即满足第32条协作要求。"
     scopeNote := "未发生地址变更时，通知要件自然满足；投递方式不明时保持未定。"
     externalFacts := ["投递方式、相关管理单位提供便利事实、单位用户是否发生地址变更及是否及时通知。"] },
   fun mode facilitated addressChanged timelyNotified =>
     match mode with
     | none => .undetermined
     | some _ => facilitated.and (addressChanged.not.or timelyNotified)⟩

theorem deliveryFacilitation_iff (m : DeliveryMode) (f c n : FactStatus) :
    deliveryFacilitationCheck.expected (some m) f c n = .established ↔
      f = .established ∧ (c = .negated ∨ n = .established) := by
  simp [deliveryFacilitationCheck, fs_and_established, fs_or_established, fs_not_established]

/-! ### 第 33 条：无法投递与无法退回信件的精确公历六个月销毁规则（`TimePeriod`） -/

/-- 第 33 条第 2 款无法投递且无法退回邮件的三类分流输入。 -/
@[legal_model] structure UndeliverableMailInput where
  /-- 确属无法投递。 -/
  undeliverable : FactStatus
  /-- 确属无法退回寄件人。 -/
  unreturnable : FactStatus
  /-- 邮件是否为信件。 -/
  isLetter : FactStatus
  /-- 是否为进境国际邮递物品。 -/
  isInboundIntlItem : FactStatus
  /-- 邮政企业确认无法退回之日（公历日期）。 -/
  confirmUnreturnableDate : Ymd
  /-- 拟销毁检查之日（公历日期）。 -/
  checkDate : Ymd
  /-- 是否持续无人认领。 -/
  unclaimed : FactStatus
  /-- 是否在邮政管理部门监督下实施销毁。 -/
  underRegulatorSupervision : FactStatus

/-- 第 33 条第 1–2 款：
- 第一分量：是否可依法在监督下销毁无法投递又无法退回的信件（须严格**超过**公历六个月，即 `expiry.lt checkDate`）；
- 第二分量：非信件之进境国际邮递物品是否移交海关依法处理。 -/
@[legal_model] def undeliverableMailDisposition :
    LegalModel (UndeliverableMailInput → TimeOutcome (FactStatus × FactStatus)) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 33) "2"
        "无法投递又无法退回的信件，自邮政企业确认无法退回之日起超过六个月无人认领的，由邮政企业在邮政管理部门的监督下销毁。无法投递又无法退回的其他邮件，按照国务院邮政管理部门的规定处理；其中无法投递又无法退回的进境国际邮递物品，由海关依照《中华人民共和国海关法》的规定处理。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨postalLawFamily.source .amended2015 (.ordinary 33) "1"
         "邮政企业对无法投递的邮件，应当退回寄件人。", .relatedProvision, "一般无法投递邮件须先行退回寄件人。"⟩]
     conclusion := "信件须先确认无法投递且无法退回，自确认之日起严格超过公历六个月无人认领，方可在邮政管理部门监督下销毁；满六个月当日尚未“超过”，不得提前销毁。无法退回的进境国际邮递物品交由海关依《海关法》处理。"
     scopeNote := "采用公历六个月精确算历（月末无对应日时顺延截断至目标月最后一日），绝不以固定日数近似。本条未由第59条准用于快件。"
     assumptions := ["六个月按《民法典》第201–202条对应公历日规则（不含起算当日，`StartRule.excludeStartDay`、`HolidayPolicy.noRollover`）计算。"]
     externalFacts := ["无法投递、无法退回、信件/进境属性、确认日期、检查日期、无人认领及邮政管理部门监督事实。"] },
   fun x =>
     if !x.confirmUnreturnableDate.valid || !x.checkDate.valid then .unknown .invalidDate
     else if x.checkDate.lt x.confirmUnreturnableDate then .unknown .chronologyViolation
     else
       match computePeriodEnd x.confirmUnreturnableDate (.months 6) .excludeStartDay .noRollover rawCalendarSchedule with
       | .unknown r => .unknown r
       | .determined sixMonthEnd =>
         let base := x.undeliverable.and x.unreturnable
         let strictlyOverSixMonths := FactStatus.ofBool (sixMonthEnd.lt x.checkDate)
         let canDestroyLetter :=
           FactStatus.all [base, x.isLetter, strictlyOverSixMonths, x.unclaimed, x.underRegulatorSupervision]
         let customsRoute := base.and (x.isLetter.not.and x.isInboundIntlItem)
         .determined (canDestroyLetter, customsRoute)⟩

/-- 第 33 条精确公历六个月边界定理：2024-08-31 确认无法退回，满 6 个月为 2025-02-28（跨 181 日），
2025-02-28 当日尚未“超过六个月”不得销毁，2025-03-01 起满足期间要件。 -/
theorem art33_six_month_strict_boundary_and_clamping :
    let baseInput (d : Ymd) : UndeliverableMailInput :=
      ⟨.established, .established, .established, .negated,
       ⟨2024, 8, 31⟩, d, .established, .established⟩
    undeliverableMailDisposition.expected (baseInput ⟨2025, 2, 28⟩) = .determined (.negated, .negated) ∧
    undeliverableMailDisposition.expected (baseInput ⟨2025, 3, 1⟩) = .determined (.established, .negated) := by
  decide

/-! ### 第 34 条：邮政汇款 60 日兑领与双路径公历一年上缴国库（`TimePeriod`） -/

/-- 第 34 条邮政汇款兑领与上缴国库核验输入。 -/
@[legal_model] structure RemittanceEscheatInput where
  /-- 收款人收到汇款通知之日。 -/
  payeeNoticeDate : Ymd
  /-- 兑领/检查日期。 -/
  actionDate : Ymd
  /-- 收款人是否持有效身份证件。 -/
  payeeHasValidId : FactStatus
  /-- 收款人是否已在 60 日内兑领。 -/
  payeeCollected : FactStatus
  /-- 逾期退回阶段：是否属于一年内无法退回汇款人（路径一）。 -/
  unreturnableToRemitter : FactStatus
  /-- 汇款人收到退汇通知之日（若已送达退汇通知，用于路径二）。 -/
  remitterReturnNoticeDate : Option Ymd
  /-- 汇款人是否已领取退汇。 -/
  remitterClaimed : FactStatus

/-- 第 34 条第 1–2 款输出结构。 -/
@[legal_model] structure RemittanceStatus where
  /-- 收款人于 `actionDate` 能否凭有效证件兑领。 -/
  payeeCanCollect : FactStatus
  /-- 是否因收款人逾期未兑领而触发退回汇款人义务。 -/
  mustReturnToRemitter : FactStatus
  /-- 是否触发上缴国库（路径一或路径二满公历一年）。 -/
  escheatToTreasury : FactStatus

@[legal_model] def remittanceCollectionAndEscheat :
    LegalModel (RemittanceEscheatInput → TimeOutcome RemittanceStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 34) "2"
        "收款人逾期未兑领的汇款，由邮政企业退回汇款人。自兑领汇款期限届满之日起一年内无法退回汇款人，或者汇款人自收到退汇通知之日起一年内未领取的汇款，由邮政企业上缴国库。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨postalLawFamily.source .amended2015 (.ordinary 34) "1"
         "邮政汇款的收款人应当自收到汇款通知之日起六十日内，凭有效身份证件到邮政企业兑领汇款。", .relatedProvision, "收款人六十日兑领期限及有效身份证件要求。"⟩]
     conclusion := "收款人自收到汇款通知起六十日内凭有效身份证件兑领；逾期未兑领须退回汇款人；自兑领期满起满公历一年无法退回，或汇款人自收到退汇通知起满公历一年未领取的，上缴国库。"
     scopeNote := "六十日按精确日历天数计算，两个“一年内”均采用公历一年算历（闰年366日），杜绝固定365日提前上缴国库误差。"
     assumptions := ["“六十日内”“一年内”不含起算当日，满期次日起构成逾期未退回或逾期未领取。"]
     externalFacts := ["汇款通知日、检查日、有效证件、收款人兑领状态、无法退回事实、退汇通知送达日及汇款人领取状态。"] },
   fun x =>
     if !x.payeeNoticeDate.valid || !x.actionDate.valid then .unknown .invalidDate
     else if x.actionDate.lt x.payeeNoticeDate then .unknown .chronologyViolation
     else
       match computePeriodEnd x.payeeNoticeDate (.days 60) .excludeStartDay .noRollover rawCalendarSchedule with
       | .unknown r => .unknown r
       | .determined collectEnd =>
         match computePeriodEnd collectEnd (.years 1) .excludeStartDay .noRollover rawCalendarSchedule with
         | .unknown r => .unknown r
         | .determined pathAEnd =>
           let within60 := FactStatus.ofBool (x.actionDate.le collectEnd)
           let past60 := FactStatus.ofBool (collectEnd.lt x.actionDate)
           let canCollect := within60.and x.payeeHasValidId
           let overdueUncollected := past60.and x.payeeCollected.not
           let pathA := overdueUncollected.and
             (x.unreturnableToRemitter.and (FactStatus.ofBool (pathAEnd.lt x.actionDate)))
           match x.remitterReturnNoticeDate with
           | none =>
             .determined ⟨canCollect, overdueUncollected, pathA⟩
           | some retNotice =>
             if !retNotice.valid then .unknown .invalidDate
             else if retNotice.lt collectEnd then .unknown .chronologyViolation
             else
               match computePeriodEnd retNotice (.years 1) .excludeStartDay .noRollover rawCalendarSchedule with
               | .unknown r => .unknown r
               | .determined pathBEnd =>
                 let pathB := overdueUncollected.and
                   (x.remitterClaimed.not.and (FactStatus.ofBool (pathBEnd.lt x.actionDate)))
                 .determined ⟨canCollect, overdueUncollected, pathA.or pathB⟩⟩

/-- 第 34 条闰年公历一年精度定理：汇款通知日 2023-01-01，60 日兑领期满为 2023-03-02；
跨越 2024 闰年的一周年届满日为 2024-03-02（共 366 天）。2024-03-01（第 365 天）与 2024-03-02 当日均不得上缴国库，
2024-03-03 起方可触发上缴国库。 -/
theorem art34_leap_year_escheat_boundary :
    let mkCase (d : Ymd) : RemittanceEscheatInput :=
      ⟨⟨2023, 1, 1⟩, d, .established, .negated, .established, none, .negated⟩
    (remittanceCollectionAndEscheat.expected (mkCase ⟨2024, 3, 1⟩)).map (·.escheatToTreasury) = .determined .negated ∧
    (remittanceCollectionAndEscheat.expected (mkCase ⟨2024, 3, 2⟩)).map (·.escheatToTreasury) = .determined .negated ∧
    (remittanceCollectionAndEscheat.expected (mkCase ⟨2024, 3, 3⟩)).map (·.escheatToTreasury) = .determined .established := by
  decide

/-- 第 35 条：严禁私自开拆、隐匿、毁弃他人邮件，以及邮政企业及从业人员不得泄露用户服务信息（第 59 条亦准用于快递企业与快件）。 -/
@[legal_model] def mailSecrecyAndDataProtection :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 35) "1"
        "任何单位和个人不得私自开拆、隐匿、毁弃他人邮件。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨postalLawFamily.source .amended2015 (.ordinary 35) "2"
         "除法律另有规定外，邮政企业及其从业人员不得向任何单位或者个人泄露用户使用邮政服务的信息。", .relatedProvision, "企业及从业人员用户信息保密义务，以法律另有规定为例外。"⟩]
     conclusion := "第一分量核验是否触犯私自开拆、隐匿或毁弃他人邮件禁令；第二分量核验企业或从业人员是否在无法律另有规定依据下泄露用户服务信息。"
     scopeNote := "经第59条第1款适用于快件，第2款适用于快递企业及从业人员；法律责任衔接第71条与第76条。"
     externalFacts := ["私自开拆、隐匿、毁弃行为事实，以及泄露用户服务信息与是否存在法律另有规定依据。"] },
   fun opened concealed destroyed disclosedInfo otherStatutoryBasis =>
     (opened.or (concealed.or destroyed), disclosedInfo.and otherStatutoryBasis.not)⟩

theorem art35_breach_iff (o c d l b : FactStatus) :
    ((mailSecrecyAndDataProtection.expected o c d l b).1 = .established ↔
      o = .established ∨ c = .established ∨ d = .established) ∧
    ((mailSecrecyAndDataProtection.expected o c d l b).2 = .established ↔
      l = .established ∧ b = .negated) := by
  simp [mailSecrecyAndDataProtection, fs_or_established, fs_and_established, fs_not_established]

/-- 第 36 条：国家安全或追查刑事犯罪法定检查/扣留/调取信息时的配合与保密义务（经第 59 条亦准用于快递企业与快件）。 -/
@[legal_model] structure LawfulInspectionCoopInput where
  nationalSecurityOrCrime : FactStatus
  authorizedOrgan : FactStatus
  lawfulProcedure : FactStatus
  enterpriseCooperated : FactStatus
  keptConfidential : FactStatus

@[legal_model] def lawfulInspectionCooperation :
    LegalModel (LawfulInspectionCoopInput → FactStatus × FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 36) "1"
        "因国家安全或者追查刑事犯罪的需要，公安机关、国家安全机关或者检察机关可以依法检查、扣留有关邮件，并可以要求邮政企业提供相关用户使用邮政服务的信息。邮政企业和有关单位应当配合，并对有关情况予以保密。"
     methods := [.literal]
     conclusion := "第一分量核验检查、扣留或调取用户信息要求是否合法触发；第二分量核验在合法触发时企业及有关单位是否同时履行配合与保密两项义务。"
     scopeNote := "机关范围限于公安、国安、检察三类法定机关（与第3条一致）；配合与保密缺一不可。"
     externalFacts := ["国安或刑事侦查需要、三机关身份、依法程序、企业配合及保密履行情况。"] },
   fun x =>
     let validRequest := FactStatus.all [x.nationalSecurityOrCrime, x.authorizedOrgan, x.lawfulProcedure]
     (validRequest,
      if validRequest = .established then x.enterpriseCooperated.and x.keptConfidential
      else .undetermined)⟩

theorem art36_coop_requires_both (c k : FactStatus) :
    (lawfulInspectionCooperation.expected ⟨.established, .established, .established, c, k⟩).2 = .established ↔
      c = .established ∧ k = .established := by
  simp [lawfulInspectionCooperation, FactStatus.all, fs_and_established]

/-- 第 37 条明列的七类禁止利用邮件（及经第 59 条准用的快件）寄递的违法内容。 -/
@[legal_model, legal_non_action] inductive ProhibitedContentKind where
  | subversionOrSecession
  | stateSecrets
  | socialDisruptionRumors
  | ethnicHatred
  | cultOrSuperstition
  | obscenityGamblingTerrorAbetting
  | otherProhibitedByLawOrAdminReg
  deriving DecidableEq, Repr

@[legal_model] def prohibitedContentKinds : LegalModel (List ProhibitedContentKind) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 37) "1"
        "任何单位和个人不得利用邮件寄递含有下列内容的物品："
     methods := [.literal]
     supporting := [
       ⟨postalLawFamily.source .amended2015 (.ordinary 37) "1.1" "（一）煽动颠覆国家政权、推翻社会主义制度或者分裂国家、破坏国家统一，危害国家安全的；", .relatedProvision, "第1项。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 37) "1.2" "（二）泄露国家秘密的；", .relatedProvision, "第2项。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 37) "1.3" "（三）散布谣言扰乱社会秩序，破坏社会稳定的；", .relatedProvision, "第3项。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 37) "1.4" "（四）煽动民族仇恨、民族歧视，破坏民族团结的；", .relatedProvision, "第4项。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 37) "1.5" "（五）宣扬邪教或者迷信的；", .relatedProvision, "第5项。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 37) "1.6" "（六）散布淫秽、赌博、恐怖信息或者教唆犯罪的；", .relatedProvision, "第6项。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 37) "1.7" "（七）法律、行政法规禁止的其他内容。", .relatedProvision, "第7项兜底。"⟩]
     conclusion := "第37条并列禁止七类违法内容通过邮件寄递（经第59条亦适用于快件）。"
     scopeNote := "第7项限定于“法律、行政法规禁止”，低于行政法规的规范性文件不得直接据此扩张本条禁令。" },
   [.subversionOrSecession, .stateSecrets, .socialDisruptionRumors, .ethnicHatred,
    .cultOrSuperstition, .obscenityGamblingTerrorAbetting, .otherProhibitedByLawOrAdminReg]⟩

@[legal_model] def prohibitedContentKindTerms : LegalModel.EnumerationMapping prohibitedContentKinds :=
  { entries := [
      ("煽动颠覆国家政权、推翻社会主义制度或者分裂国家、破坏国家统一，危害国家安全的", [.subversionOrSecession]),
      ("泄露国家秘密的", [.stateSecrets]),
      ("散布谣言扰乱社会秩序，破坏社会稳定的", [.socialDisruptionRumors]),
      ("煽动民族仇恨、民族歧视，破坏民族团结的", [.ethnicHatred]),
      ("宣扬邪教或者迷信的", [.cultOrSuperstition]),
      ("散布淫秽、赌博、恐怖信息或者教唆犯罪的", [.obscenityGamblingTerrorAbetting]),
      ("法律、行政法规禁止的其他内容", [.otherProhibitedByLawOrAdminReg])] }

theorem prohibitedContentKinds_complete (k : ProhibitedContentKind) :
    k ∈ prohibitedContentKinds.expected := by
  cases k <;> decide

/-- 第 38 条明列的五类禁止妨害邮政业务正常秩序的行为。 -/
@[legal_model, legal_non_action] inductive ProhibitedInterferenceAct where
  | disruptOutletOrder
  | obstructEmployeeDelivery
  | interceptOrBoardMarkedVehicle
  | impersonatePostalNameOrMark
  | forgeOrResellExclusiveSupplies
  deriving DecidableEq, Repr

@[legal_model] def prohibitedInterferenceActs : LegalModel (List ProhibitedInterferenceAct) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 38) "1"
        "任何单位和个人不得有下列行为："
     methods := [.literal]
     supporting := [
       ⟨postalLawFamily.source .amended2015 (.ordinary 38) "1.1" "（一）扰乱邮政营业场所正常秩序；", .relatedProvision, "第1项，衔接第80条第3项。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 38) "1.2" "（二）阻碍邮政企业从业人员投递邮件；", .relatedProvision, "第2项，第八章第79/80条未单列对应项。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 38) "1.3" "（三）非法拦截、强登、扒乘带有邮政专用标志的车辆；", .relatedProvision, "第3项，衔接第80条第4项。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 38) "1.4" "（四）冒用邮政企业名义或者邮政专用标志；", .relatedProvision, "第4项，衔接第79条。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 38) "1.5" "（五）伪造邮政专用品或者倒卖伪造的邮政专用品。", .relatedProvision, "第5项，衔接第79条。"⟩]
     conclusion := "第38条禁止五类妨害邮政秩序与冒用伪造行为；其中第2项在第八章第79、80条中未设专门罚则对应项（跨条对照见 CrossArticleAnalysis）。"
     scopeNote := "对第38条各行为是否落入第八章专门罚则，须与第79、80条逐项对照核验，严禁擅自补齐未明文列举的罚则。" },
   [.disruptOutletOrder, .obstructEmployeeDelivery, .interceptOrBoardMarkedVehicle,
    .impersonatePostalNameOrMark, .forgeOrResellExclusiveSupplies]⟩

@[legal_model] def prohibitedInterferenceActTerms :
    LegalModel.EnumerationMapping prohibitedInterferenceActs :=
  { entries := [
      ("扰乱邮政营业场所正常秩序", [.disruptOutletOrder]),
      ("阻碍邮政企业从业人员投递邮件", [.obstructEmployeeDelivery]),
      ("非法拦截、强登、扒乘带有邮政专用标志的车辆", [.interceptOrBoardMarkedVehicle]),
      ("冒用邮政企业名义或者邮政专用标志", [.impersonatePostalNameOrMark]),
      ("伪造邮政专用品或者倒卖伪造的邮政专用品", [.forgeOrResellExclusiveSupplies])] }

theorem prohibitedInterferenceActs_complete (a : ProhibitedInterferenceAct) :
    a ∈ prohibitedInterferenceActs.expected := by
  cases a <;> decide

/-! ## 第四章 邮政资费（第 39–44 条） -/

/-- 第 39 条：政府指导价/政府定价（中央定价目录，三部委共同制定）与市场调节价（企业自主确定）二元分流。 -/
@[legal_model] def postalTariffRegime :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 39) "1"
        "实行政府指导价或者政府定价的邮政业务范围，以中央政府定价目录为依据，具体资费标准由国务院价格主管部门会同国务院财政部门、国务院邮政管理部门制定。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨postalLawFamily.source .amended2015 (.ordinary 39) "2"
         "邮政企业的其他业务资费实行市场调节价，资费标准由邮政企业自主确定。", .relatedProvision, "目录外其他业务实行市场调节价。"⟩]
     conclusion := "列入中央政府定价目录的业务须由价格、财政、邮政三部门会同制定资费；目录外其他业务实行市场调节价，由邮政企业自主确定。"
     scopeNote := "返回 `(政府定价路径合规, 市场调节价路径适用)`，两条路径互斥。"
     externalFacts := ["是否列入中央政府定价目录、三部委是否会同制定、企业是否按市场调节价自主确定。"] },
   fun inCentralCatalogue setJointlyByThreeDepts setAutonomously _ =>
     (inCentralCatalogue.and setJointlyByThreeDepts,
      inCentralCatalogue.not.and setAutonomously)⟩

theorem tariffRegime_exclusive (c j a d : FactStatus)
    (h : (postalTariffRegime.expected c j a d).1 = .established) :
    (postalTariffRegime.expected c j a d).2 = .negated := by
  simp only [postalTariffRegime, fs_and_established] at h
  simp [postalTariffRegime, h.1, fs_and_negated, fs_not_negated]

/-- 第 40 条：资费制定听取多方意见义务与邮政企业报送准确完备成本数据义务。 -/
@[legal_model] def tariffHearingAndCostData :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 40) "1"
        "国务院有关部门制定邮政业务资费标准，应当听取邮政企业、用户和其他有关方面的意见。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨postalLawFamily.source .amended2015 (.ordinary 40) "2"
         "邮政企业应当根据国务院价格主管部门、国务院财政部门和国务院邮政管理部门的要求，提供准确、完备的业务成本数据和其他有关资料。", .relatedProvision, "成本数据须同时准确且完备。"⟩]
     conclusion := "第一分量核验制定资费时是否听取邮政企业、用户及其他有关方面意见；第二分量核验企业依要求提交的成本数据是否同时准确且完备。"
     scopeNote := "两款义务分属制定机关与邮政企业，分别独立核验。"
     externalFacts := ["听取邮政企业、用户及其他方面意见事实，以及所提交业务成本数据的准确性与完备性。"] },
   fun heardEnterprise heardUsers heardOthers costAccurate costComplete =>
     (FactStatus.all [heardEnterprise, heardUsers, heardOthers],
      costAccurate.and costComplete)⟩

theorem art40_costData_iff (e u o a c : FactStatus) :
    (tariffHearingAndCostData.expected e u o a c).2 = .established ↔
      a = .established ∧ c = .established := by
  simp [tariffHearingAndCostData, fs_and_established]

/-- 第 41 条第 2 款明列的六类邮资凭证（开放列举“等”另行说明）。 -/
@[legal_model, legal_non_action] inductive PostageVoucherKind where
  | postageStamp
  | frankingImpression
  | stampedEnvelope
  | stampedPostcard
  | stampedAerogramme
  | stampedLettercard
  deriving DecidableEq, Repr

@[legal_model] def postageVoucherKinds : LegalModel (List PostageVoucherKind) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 41) "2"
        "邮资凭证包括邮票、邮资符志、邮资信封、邮资明信片、邮资邮简、邮资信卡等。"
     methods := [.literal]
     supporting := [
       ⟨postalLawFamily.source .amended2015 (.ordinary 41) "1"
         "邮件资费的交付，以邮资凭证、证明邮资已付的戳记以及有关业务单据等表示。", .relatedProvision, "邮资交付表示形式。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 41) "3"
         "任何单位和个人不得伪造邮资凭证或者倒卖伪造的邮资凭证，不得擅自仿印邮票和邮资图案。", .relatedProvision, "两类禁止行为：伪造倒卖与擅自仿印。"⟩]
     conclusion := "第41条第2款明列六类邮资凭证（含“等”字开放尾标），第3款并列禁止伪造/倒卖伪造邮资凭证以及擅自仿印邮票和邮资图案。"
     scopeNote := "第3款前段衔接第80条第2项治安处罚，后段“擅自仿印邮票和邮资图案”在本法第八章无专门罚则对应项（见 CrossArticleAnalysis）。" },
   [.postageStamp, .frankingImpression, .stampedEnvelope,
    .stampedPostcard, .stampedAerogramme, .stampedLettercard]⟩

@[legal_model] def postageVoucherKindTerms : LegalModel.EnumerationMapping postageVoucherKinds :=
  { entries := [
      ("邮票", [.postageStamp]),
      ("邮资符志", [.frankingImpression]),
      ("邮资信封", [.stampedEnvelope]),
      ("邮资明信片", [.stampedPostcard]),
      ("邮资邮简", [.stampedAerogramme]),
      ("邮资信卡", [.stampedLettercard])] }

@[legal_model] def postageVoucherProhibition :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 41) "3"
        "任何单位和个人不得伪造邮资凭证或者倒卖伪造的邮资凭证，不得擅自仿印邮票和邮资图案。"
     methods := [.literal]
     conclusion := "第一分量核验是否触犯伪造或倒卖伪造邮资凭证禁令（衔接第80条第2项）；第二分量核验是否触犯擅自仿印邮票和邮资图案禁令。"
     scopeNote := "两类禁令相互独立，便于与第80条第2项罚则覆盖范围作精确对照。"
     externalFacts := ["伪造邮资凭证、倒卖伪造邮资凭证及未经批准擅自仿印邮票/邮资图案事实。"] },
   fun forged resoldForged unauthorizedImitation =>
     (forged.or resoldForged, unauthorizedImitation)⟩

theorem art41_prohibitions_iff (f r i : FactStatus) :
    ((postageVoucherProhibition.expected f r i).1 = .established ↔ f = .established ∨ r = .established) ∧
    ((postageVoucherProhibition.expected f r i).2 = .established ↔ i = .established) := by
  simp [postageVoucherProhibition, fs_or_established]

/-- 第 42 条三类邮票发行分级审批/备案制度。 -/
@[legal_model, legal_non_action] inductive StampCategory where
  | definitive
  | commemorative
  | special
  deriving DecidableEq, Repr

@[legal_model] def stampCategories : LegalModel (List StampCategory) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 42) "1"
        "普通邮票发行数量由邮政企业按照市场需要确定，报国务院邮政管理部门备案；纪念邮票和特种邮票发行计划由邮政企业根据市场需要提出，报国务院邮政管理部门审定。国务院邮政管理部门负责纪念邮票的选题和图案审查。"
     methods := [.literal]
     supporting := [
       ⟨postalLawFamily.source .amended2015 (.ordinary 42) "2"
         "邮政管理部门依法对邮票的印制、销售实施监督。", .relatedProvision, "印制与销售全过程监管。"⟩]
     conclusion := "普通邮票实行数量备案，特种邮票实行发行计划审定，纪念邮票实行发行计划审定并叠加选题与图案审查。"
     scopeNote := "三类邮票审批强度严格递进，不将特种邮票与纪念邮票的选题图案审查混为一谈。" },
   [.definitive, .commemorative, .special]⟩

@[legal_model] def stampCategoryTerms : LegalModel.EnumerationMapping stampCategories :=
  { entries := [
      ("普通邮票", [.definitive]),
      ("纪念邮票", [.commemorative]),
      ("特种邮票", [.special])] }

@[legal_model] def stampIssuanceCheck :
    LegalModel (StampCategory → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := stampCategories.reading.source
     methods := [.literal]
     supporting := stampCategories.reading.supporting
     conclusion := "普通邮票核验备案；特种邮票核验发行计划审定；纪念邮票须同时核验发行计划审定、选题审查与图案审查。"
     scopeNote := "均以国务院邮政管理部门为对应备案/审定/审查主体。"
     externalFacts := ["邮票类别、发行数量备案、发行计划审定、纪念邮票选题审查及图案审查事实。"] },
   fun cat filed planApproved topicReviewed designReviewed =>
     match cat with
     | .definitive => filed
     | .special => planApproved
     | .commemorative => FactStatus.all [planApproved, topicReviewed, designReviewed]⟩

theorem commemorative_stricter_than_special (f p t d : FactStatus) :
    stampIssuanceCheck.expected .commemorative f p t d = .established →
    stampIssuanceCheck.expected .special f p t d = .established := by
  simp [stampIssuanceCheck, FactStatus.all, fs_and_established]
  intro hp _ _
  exact hp

/-! ### 第 43 条：邮资凭证禁兑现金、停止使用提前 90 日公告与公历一年换领（`TimePeriod`） -/

/-- 第 43 条第 2 款停止使用邮资凭证与持有人换领核验输入。 -/
@[legal_model] structure VoucherDiscontinuationInput where
  /-- 经国务院邮政管理部门批准。 -/
  nationalDeptApproved : FactStatus
  /-- 公告并停止销售之日。 -/
  announceDate : Ymd
  /-- 预定停止使用之日（须距公告日不少于九十日）。 -/
  stopUseDate : Ymd
  /-- 公告当日是否已停止销售。 -/
  salesCeased : FactStatus
  /-- 持有人请求换取等值邮资凭证之日。 -/
  exchangeRequestDate : Ymd

/-- 第 43 条第 1–2 款：
- 第一分量：停用程序是否合法（获批 ∧ 停售 ∧ 公告日在停用日九十日前）；
- 第二分量：持有人在 `exchangeRequestDate` 是否有权换取等值邮资凭证（自公告日起公历一年内，且第 1 款禁止要求兑换现金）。 -/
@[legal_model] def voucherDiscontinuationRule :
    LegalModel (VoucherDiscontinuationInput → TimeOutcome (FactStatus × FactStatus)) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 43) "2"
        "停止使用邮资凭证，应当经国务院邮政管理部门批准，并在停止使用九十日前予以公告，停止销售。邮资凭证持有人可以自公告之日起一年内，向邮政企业换取等值的邮资凭证。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨postalLawFamily.source .amended2015 (.ordinary 43) "1"
         "邮资凭证售出后，邮资凭证持有人不得要求邮政企业兑换现金。", .relatedProvision, "售出后一律不得要求兑换现金，停用时亦仅可换取等值邮资凭证。"⟩]
     conclusion := "停用须获国务院邮政管理部门批准、停止销售且在停止使用九十日前公告（含恰好提前90日）；持有人自公告日起公历一年内有权换取等值邮资凭证，不得要求兑现。"
     scopeNote := "九十日系条文直写日数（`PeriodSpec.days 90`），一年换领期采用公历一年精确算历（`PeriodSpec.years 1`），不以固定天数近似。"
     externalFacts := ["国务院邮政管理部门批准、停售状态、公告日、停用日及持有人换领申请日。"] },
   fun x =>
     if !x.announceDate.valid || !x.stopUseDate.valid || !x.exchangeRequestDate.valid then
       .unknown .invalidDate
     else if x.stopUseDate.lt x.announceDate || x.exchangeRequestDate.lt x.announceDate then
       .unknown .chronologyViolation
     else
       match computePeriodEnd x.announceDate (.days 90) .excludeStartDay .noRollover rawCalendarSchedule,
             computePeriodEnd x.announceDate (.years 1) .excludeStartDay .noRollover rawCalendarSchedule with
       | .determined minStopDate, .determined exchangeEnd =>
         let noticeSufficient := FactStatus.ofBool (minStopDate.le x.stopUseDate)
         let procedureValid := FactStatus.all [x.nationalDeptApproved, x.salesCeased, noticeSufficient]
         let canExchange := procedureValid.and (FactStatus.ofBool (x.exchangeRequestDate.le exchangeEnd))
         .determined (procedureValid, canExchange)
       | .unknown r, _ => .unknown r
       | _, .unknown r => .unknown r⟩

/-- 第 43 条 90 日提前公告边界与闰年 1 年换领边界定理。 -/
theorem art43_notice_90_and_exchange_one_year_edges :
    -- 2023-06-01 公告，+90 日 = 2023-08-30；停用日定在 2023-08-29（仅89日）程序违法，定在 2023-08-30 合法；
    -- 跨 2024 闰年的一周年换领截止日为 2024-06-01（共 366 日），2024-06-01 可换领，2024-06-02 逾期。
    voucherDiscontinuationRule.expected
      ⟨.established, ⟨2023, 6, 1⟩, ⟨2023, 8, 29⟩, .established, ⟨2023, 9, 1⟩⟩ =
      .determined (.negated, .negated) ∧
    voucherDiscontinuationRule.expected
      ⟨.established, ⟨2023, 6, 1⟩, ⟨2023, 8, 30⟩, .established, ⟨2024, 6, 1⟩⟩ =
      .determined (.established, .established) ∧
    voucherDiscontinuationRule.expected
      ⟨.established, ⟨2023, 6, 1⟩, ⟨2023, 8, 30⟩, .established, ⟨2024, 6, 2⟩⟩ =
      .determined (.established, .negated) := by
  decide

/-- 第 44 条明列的四类不得使用的邮资凭证（第 1 款三项 + 第 2 款剪下邮资图案）。 -/
@[legal_model, legal_non_action] inductive UnusableVoucherGround where
  | approvedDiscontinued
  | cancelledOrCrossedOut
  | damagedOrFadedIllegible
  | cutOutFromStationery
  deriving DecidableEq, Repr

@[legal_model] def unusableVoucherGrounds : LegalModel (List UnusableVoucherGround) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 44) "1"
        "下列邮资凭证不得使用："
     methods := [.literal]
     supporting := [
       ⟨postalLawFamily.source .amended2015 (.ordinary 44) "1.1" "（一）经国务院邮政管理部门批准停止使用的；", .relatedProvision, "第1款第1项。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 44) "1.2" "（二）盖销或者划销的；", .relatedProvision, "第1款第2项。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 44) "1.3" "（三）污损、残缺或者褪色、变色，难以辨认的。", .relatedProvision, "第1款第3项，须达“难以辨认”程度。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 44) "2"
         "从邮资信封、邮资明信片、邮资邮简、邮资信卡上剪下的邮资图案，不得作为邮资凭证使用。", .relatedProvision, "第2款剪下邮资图案禁令。"⟩]
     conclusion := "命中四类法定情形之一即不得作为邮资凭证使用；第1款第3项要求同时达到“难以辨认”标准。"
     scopeNote := "轻微污损但仍清晰可辨不落入第1款第3项。" },
   [.approvedDiscontinued, .cancelledOrCrossedOut, .damagedOrFadedIllegible, .cutOutFromStationery]⟩

@[legal_model] def unusableVoucherGroundTerms :
    LegalModel.EnumerationMapping unusableVoucherGrounds :=
  { entries := [
      ("经国务院邮政管理部门批准停止使用的", [.approvedDiscontinued]),
      ("盖销或者划销的", [.cancelledOrCrossedOut]),
      ("污损、残缺或者褪色、变色，难以辨认的", [.damagedOrFadedIllegible]),
      ("剪下的邮资图案", [.cutOutFromStationery])] }

@[legal_model] def postageVoucherUsableCheck :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := unusableVoucherGrounds.reading.source
     methods := [.literal, .systematic]
     supporting := unusableVoucherGrounds.reading.supporting
     conclusion := "四项禁止事由均否定方可使用；第3项须同时具备污损/残缺/褪色/变色与难以辨认两要件。"
     scopeNote := "仅判定是否因第44条被禁止使用，不代替真伪鉴定（伪造另由第41条第3款禁止）。"
     externalFacts := ["是否批准停用、是否盖销/划销、是否污损残缺褪色变色、是否难以辨认、是否系剪下邮资图案。"] },
   fun discontinued cancelled flawed illegible cutOut =>
     let barred := discontinued.or (cancelled.or ((flawed.and illegible).or cutOut))
     barred.not⟩

theorem art44_flawed_but_legible_still_usable :
    postageVoucherUsableCheck.expected .negated .negated .established .negated .negated = .established ∧
    postageVoucherUsableCheck.expected .negated .negated .established .established .negated = .negated := by
  decide

/-- 对任意五项事实三态，全称刻画第 44 条邮资凭证可用性判定（含肯定与否定充要条件）。 -/
theorem art44_voucher_usable_tri_state_iff (d c f i cut : FactStatus) :
    (postageVoucherUsableCheck.expected d c f i cut = .established ↔
      d = .negated ∧ c = .negated ∧ (f = .negated ∨ i = .negated) ∧ cut = .negated) ∧
    (postageVoucherUsableCheck.expected d c f i cut = .negated ↔
      d = .established ∨ c = .established ∨ (f = .established ∧ i = .established) ∨ cut = .established) := by
  cases d <;> cases c <;> cases f <;> cases i <;> cases cut <;> decide

/-! ## 三态否定与完整刻画补充定理 -/

theorem priorityTransport_tristate_iff (u p l a : FactStatus) :
    ((priorityTransportAndAccess.expected u p l a).1 = .established ↔
      u = .established ∧ p = .established) ∧
    ((priorityTransportAndAccess.expected u p l a).1 = .negated ↔
      u = .established ∧ p = .negated) ∧
    ((priorityTransportAndAccess.expected u p l a).2 = .established ↔
      u = .established ∧ l = .established ∧ a = .established) ∧
    ((priorityTransportAndAccess.expected u p l a).2 = .negated ↔
      u = .established ∧ (l = .negated ∨ a = .negated)) := by
  cases u <;>
    simp [priorityTransportAndAccess, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_negated_iff]

theorem markedVehicle_tristate_iff (x : MarkedVehicleInput) :
    ((markedVehicleRule.expected x).1 = .negated ↔
      x.hasPostalMark = .negated ∨
      x.carryingMail = .negated ∨
      x.genuinelyNecessary = .negated ∨
      x.trafficPoliceConsent = .negated ∨
      x.safetyEnsured = .negated) ∧
    ((markedVehicleRule.expected x).2 = .established ↔
      x.hasPostalMark = .established ∧
      (x.nonMailCommercialUse = .established ∨ x.leasedOrPermittedToOthers = .established)) ∧
    ((markedVehicleRule.expected x).2 = .negated ↔
      x.hasPostalMark = .negated ∨
      (x.nonMailCommercialUse = .negated ∧ x.leasedOrPermittedToOthers = .negated)) := by
  simp [markedVehicleRule, FactStatus.all, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff]

theorem maritime_mail_exempt_negated_iff (m s : FactStatus) :
    maritimeGeneralAverageExemption.expected m s = .negated ↔
      m = .negated ∨ s = .negated := by
  simp [maritimeGeneralAverageExemption, FactStatus.and_eq_negated_iff]

theorem customsSupervision_negated_iff (cb b c i : FactStatus) :
    customsInternationalSupervision.expected cb b c i = .negated ↔
      cb = .negated ∨ (b = .negated ∧ c = .negated ∧ i = .negated) := by
  simp [customsInternationalSupervision, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff]

theorem quarantine_negated_iff (cb q : FactStatus) :
    entryExitMailQuarantine.expected cb q = .negated ↔
      cb = .established ∧ q = .negated := by
  cases cb <;> cases q <;> decide

theorem deliveryFacilitation_tristate_iff (m : Option DeliveryMode) (f c n : FactStatus) :
    (deliveryFacilitationCheck.expected m f c n = .established ↔
      m.isSome = true ∧ f = .established ∧ (c = .negated ∨ n = .established)) ∧
    (deliveryFacilitationCheck.expected m f c n = .negated ↔
      m.isSome = true ∧ (f = .negated ∨ (c = .established ∧ n = .negated))) := by
  cases m <;>
    simp [deliveryFacilitationCheck, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_negated_iff, FactStatus.or_eq_established_iff,
      FactStatus.or_eq_negated_iff, FactStatus.not_eq_established_iff,
      FactStatus.not_eq_negated_iff]

theorem art35_breach_negated_iff (o c d l b : FactStatus) :
    ((mailSecrecyAndDataProtection.expected o c d l b).1 = .negated ↔
      o = .negated ∧ c = .negated ∧ d = .negated) ∧
    ((mailSecrecyAndDataProtection.expected o c d l b).2 = .negated ↔
      l = .negated ∨ b = .established) := by
  simp [mailSecrecyAndDataProtection, FactStatus.or_eq_negated_iff,
    FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art36_coop_tristate_iff (x : LawfulInspectionCoopInput) :
    ((lawfulInspectionCooperation.expected x).1 = .established ↔
      x.nationalSecurityOrCrime = .established ∧
      x.authorizedOrgan = .established ∧
      x.lawfulProcedure = .established) ∧
    ((lawfulInspectionCooperation.expected x).1 = .negated ↔
      x.nationalSecurityOrCrime = .negated ∨
      x.authorizedOrgan = .negated ∨
      x.lawfulProcedure = .negated) ∧
    ((lawfulInspectionCooperation.expected x).2 = .established ↔
      x.nationalSecurityOrCrime = .established ∧
      x.authorizedOrgan = .established ∧
      x.lawfulProcedure = .established ∧
      x.enterpriseCooperated = .established ∧
      x.keptConfidential = .established) ∧
    ((lawfulInspectionCooperation.expected x).2 = .negated ↔
      x.nationalSecurityOrCrime = .established ∧
      x.authorizedOrgan = .established ∧
      x.lawfulProcedure = .established ∧
      (x.enterpriseCooperated = .negated ∨ x.keptConfidential = .negated)) := by
  have h1 : FactStatus.all [x.nationalSecurityOrCrime, x.authorizedOrgan, x.lawfulProcedure] =
      .established ↔
      x.nationalSecurityOrCrime = .established ∧
      x.authorizedOrgan = .established ∧
      x.lawfulProcedure = .established := by
    simp [FactStatus.all, FactStatus.and_eq_established_iff]
  refine ⟨h1, ?_, ?_, ?_⟩
  · simp [lawfulInspectionCooperation, FactStatus.all, FactStatus.and_eq_negated_iff]
  · simp only [lawfulInspectionCooperation]
    split
    · rename_i hv
      rw [h1] at hv
      simp [hv, FactStatus.and_eq_established_iff]
    · rename_i hv
      rw [h1] at hv
      simp only [reduceCtorEq, false_iff, not_and]
      intro hns ho hl
      exact absurd ⟨hns, ho, hl⟩ hv
  · simp only [lawfulInspectionCooperation]
    split
    · rename_i hv
      rw [h1] at hv
      simp [hv, FactStatus.and_eq_negated_iff]
    · rename_i hv
      rw [h1] at hv
      simp only [reduceCtorEq, false_iff, not_and]
      intro hns ho hl
      exact absurd ⟨hns, ho, hl⟩ hv

theorem tariffRegime_tristate_iff (c j a d : FactStatus) :
    ((postalTariffRegime.expected c j a d).1 = .established ↔
      c = .established ∧ j = .established) ∧
    ((postalTariffRegime.expected c j a d).1 = .negated ↔
      c = .negated ∨ j = .negated) ∧
    ((postalTariffRegime.expected c j a d).2 = .established ↔
      c = .negated ∧ a = .established) ∧
    ((postalTariffRegime.expected c j a d).2 = .negated ↔
      c = .established ∨ a = .negated) := by
  simp [postalTariffRegime, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff]

theorem art40_hearing_and_costData_tristate_iff (e u o a c : FactStatus) :
    ((tariffHearingAndCostData.expected e u o a c).1 = .established ↔
      e = .established ∧ u = .established ∧ o = .established) ∧
    ((tariffHearingAndCostData.expected e u o a c).1 = .negated ↔
      e = .negated ∨ u = .negated ∨ o = .negated) ∧
    ((tariffHearingAndCostData.expected e u o a c).2 = .negated ↔
      a = .negated ∨ c = .negated) := by
  simp [tariffHearingAndCostData, FactStatus.all, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem art41_prohibitions_negated_iff (f r i : FactStatus) :
    ((postageVoucherProhibition.expected f r i).1 = .negated ↔
      f = .negated ∧ r = .negated) ∧
    ((postageVoucherProhibition.expected f r i).2 = .negated ↔
      i = .negated) := by
  simp [postageVoucherProhibition, FactStatus.or_eq_negated_iff]

theorem art42_stamp_issuance_tristate_iff (cat : StampCategory) (f p t d : FactStatus) :
    (stampIssuanceCheck.expected cat f p t d = .established ↔
      match cat with
      | .definitive => f = .established
      | .special => p = .established
      | .commemorative => p = .established ∧ t = .established ∧ d = .established) ∧
    (stampIssuanceCheck.expected cat f p t d = .negated ↔
      match cat with
      | .definitive => f = .negated
      | .special => p = .negated
      | .commemorative => p = .negated ∨ t = .negated ∨ d = .negated) := by
  cases cat <;>
    simp [stampIssuanceCheck, FactStatus.all, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_negated_iff]

end CnLaw.Semantics.Economic.PostalLaw.TransportDeliveryAndPeriods
