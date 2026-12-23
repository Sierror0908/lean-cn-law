import CnLaw.Semantics.Economic.CivilAviation.Part2Common

/-!
# 《中华人民共和国民用航空法》第六章第六节旅客权益保护与第七章通用航空（第152–162条）

- 官方法源：《中华人民共和国民用航空法》（2025年12月27日修订，2026年7月1日起施行，`cn_05_024`）。
- 覆盖范围：第六章第六节旅客权益保护（第152–156条）与第七章通用航空（第157–162条）全部 **11 条**。
- 建模要点：
  1. 第152–156条：公共航空运输企业与运输机场运营人服务质量与培训义务、运输总条件公平公布告知七项必载内容与民航主管部门备案、航班延误/取消通告与服务及大面积延误机场疏散、个人信息保护四类主体、投诉受理与反馈；
  2. 第157–162条：通用航空法定界定、经营性通用航空运营许可四项条件（含定期载客实缴注册资本不低于人民币三千万元 `3_000_000_000` 分）与非经营性备案、书面合同义务及**紧急情况应急救援飞行除外**、安全与生态环境保护、第三人责任险及定期运输附加客货责任险/财务担保、定期运输叠加遵守第六章。
-/

namespace CnLaw.Semantics.Economic.CivilAviation.PassengerRightsAndGeneralAviation

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.TimePeriod CnLaw.LegalModel
open CnLaw.Semantics.Economic.CivilAviation.Part2Common

/-! ## 第152–156条：旅客权益保护 -/

/-- 第152条：公共航空运输企业与运输机场运营人须采取有效措施提高服务质量并加强职工教育培训。 -/
@[legal_model] def art152ServiceQualityAndTraining :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 152, "1"⟩, "公共航空运输企业、运输机场运营人应当以保证飞行安全和航班正常，提供良好服务为准则，采取有效措施，提高运输服务质量。"⟩
    "公共航空运输企业与运输机场运营人负有双项义务：采取有效措施保证安全、正常与服务质量，并加强职工教育培训与履职服务。"
    "两项义务独立核验，缺一即不完全合规。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 152, "2"⟩, "公共航空运输企业、运输机场运营人应当加强教育培训，要求本企业职工严格履行职责，以文明礼貌、热情周到的服务态度，认真做好旅客运输的各项服务工作。"⟩ "第2款职工教育培训与服务职责。"])
    (externalFacts := ["属于公共航空运输企业或运输机场运营人、已采取有效服务质量提升措施、已加强职工教育培训与文明履职管理。"])
    (fun isSubject qualityMeasures trainingAndService =>
      (isSubject.and qualityMeasures, isSubject.and trainingAndService))

/-- 第152条全称充要刻画。 -/
theorem art152_service_quality_training_iff (s q t : FactStatus) :
    ((art152ServiceQualityAndTraining.expected s q t).1 = .established ↔ s = .established ∧ q = .established) ∧
    ((art152ServiceQualityAndTraining.expected s q t).1 = .negated ↔ s = .negated ∨ q = .negated) ∧
    ((art152ServiceQualityAndTraining.expected s q t).2 = .established ↔ s = .established ∧ t = .established) ∧
    ((art152ServiceQualityAndTraining.expected s q t).2 = .negated ↔ s = .negated ∨ t = .negated) := by
  simp [art152ServiceQualityAndTraining, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第153条第2款明列的运输总条件应当包括的七项旅客权益保护内容。 -/
@[legal_model, legal_non_action] inductive Art153GeneralConditionTopic where
  | ticketSales
  | refundAndChange
  | boarding
  | baggageTransport
  | irregularFlightHandling
  | passengerService
  | complaints
  deriving DecidableEq, Repr

/-- 第153条第2款七项必载内容清单。 -/
@[legal_model] def art153MandatoryTopics : LegalModel (List Art153GeneralConditionTopic) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 153, "2"⟩, "运输总条件等格式条款是民用航空运输合同的组成部分，应当包括客票销售、退票与变更、乘机、行李运输、不正常航班处置、旅客服务和投诉等旅客权益保护相关内容。"⟩
    "运输总条件须完整涵盖客票销售、退票与变更、乘机、行李运输、不正常航班处置、旅客服务和投诉七类核心事项。"
    "不因“等”字删减七项明列必载内容。"
    [.ticketSales, .refundAndChange, .boarding, .baggageTransport,
     .irregularFlightHandling, .passengerService, .complaints]

/-- 第153条七项内容词项映射。 -/
@[legal_model] def art153MandatoryTopicTerms :
    LegalModel.EnumerationMapping art153MandatoryTopics :=
  art153MandatoryTopics.mapAtoms [
    ("客票销售", .ticketSales),
    ("退票与变更", .refundAndChange),
    ("乘机", .boarding),
    ("行李运输", .baggageTransport),
    ("不正常航班处置", .irregularFlightHandling),
    ("旅客服务", .passengerService),
    ("投诉", .complaints)
  ]

/-- 第153条核验输入。 -/
@[legal_model] structure Art153ConditionsFacts where
  fairRightsAndObligations : FactStatus
  published : FactStatus
  explicitlyNotifiedAtTicketing : FactStatus
  topicIncluded : Art153GeneralConditionTopic → FactStatus
  filedWithCaac : FactStatus

/-- 第153条第1–3款：运输总条件等格式条款须公平拟定、公布、售票明确告知、完整覆盖七项必载内容并报国务院民用航空主管部门备案。 -/
@[legal_model] def art153GeneralConditionsCompliance :
    LegalModel (Art153ConditionsFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 153, "1"⟩, "公共航空运输企业制定运输总条件等格式条款，应当遵循公平原则确定当事人之间的权利和义务，予以公布，并在售票等环节中明确告知旅客。"⟩
    "公共航空运输企业运输总条件合规须同时满足公平原则、公开发布、售票等环节明确告知、完备七项必载内容及报民航主管部门备案。"
    "违反本条可衔接第251条第1款第2项法律责任。"
    (supporting := [
      .related art153MandatoryTopics.reading.source "第2款合同组成部分与七项必载内容。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 153, "3"⟩, "运输总条件等格式条款应当报国务院民用航空主管部门备案。"⟩ "第3款报民航主管部门备案。"])
    (externalFacts := ["遵循公平原则、已公布、售票环节明确告知、七项内容完备性、已报民航主管部门备案。"])
    (fun f =>
      f.fairRightsAndObligations.and
        (f.published.and
          (f.explicitlyNotifiedAtTicketing.and
            ((FactStatus.all (art153MandatoryTopics.expected.map f.topicIncluded)).and
              f.filedWithCaac))))

/-- 第153条全称充要刻画。 -/
theorem art153_general_conditions_iff (f : Art153ConditionsFacts) :
    (art153GeneralConditionsCompliance.expected f = .established ↔
      f.fairRightsAndObligations = .established ∧ f.published = .established ∧
      f.explicitlyNotifiedAtTicketing = .established ∧
      (∀ t ∈ art153MandatoryTopics.expected, f.topicIncluded t = .established) ∧
      f.filedWithCaac = .established) ∧
    (art153GeneralConditionsCompliance.expected f = .negated ↔
      f.fairRightsAndObligations = .negated ∨ f.published = .negated ∨
      f.explicitlyNotifiedAtTicketing = .negated ∨
      (∃ t ∈ art153MandatoryTopics.expected, f.topicIncluded t = .negated) ∨
      f.filedWithCaac = .negated) := by
  simp [art153GeneralConditionsCompliance, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    FactStatus.all_eq_established_iff, all_eq_negated_iff]

/-- 第154条航班延误与取消应对输入。 -/
@[legal_model] structure Art154DelayHandlingFacts where
  proactiveMaintenanceAndCapacity : FactStatus
  flightDelayedOrCancelled : FactStatus
  timelyAccurateNoticeAndReason : FactStatus
  rebookingMealsLodgingProvided : FactStatus
  isMassFlightDelay : FactStatus
  isTransportAirportOperator : FactStatus
  airportCoordinatedEvacuation : FactStatus

/-- 第154条三输出：事前预防达标、延误取消后信息通告与旅客服务达标、大面积延误时运输机场运营人协调疏散达标。 -/
@[legal_auxiliary "第154条航班延误处置三输出结构"]
structure Art154DelayHandlingOutcome where
  preventionComplied : FactStatus
  delayServiceComplied : FactStatus
  massDelayEvacuationComplied : FactStatus
  deriving DecidableEq, Repr

/-- 第154条第1–3款：合理安排运力维护设施、延误取消时及时准确通告并做好客票变更与食宿安排、大面积延误时运输机场运营人协调疏散旅客。 -/
@[legal_model] def art154FlightDelayDuties :
    LegalModel (Art154DelayHandlingFacts → Art154DelayHandlingOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 154, "2"⟩, "航班延误或者取消的，公共航空运输企业、运输机场运营人应当按照国家有关规定及时、准确发布信息通告，告知旅客延误或者取消原因以及航班动态，并按照规定和合同约定做好客票变更、食宿安排等旅客服务工作。"⟩
    "航班延误或取消触发信息通告与客票变更/食宿等旅客服务义务；发生大面积延误时，运输机场运营人另须加强组织协调及时疏散旅客；日常须合理调配运力维护设备。"
    "未发生延误或大面积延误时，对应触发项输出 `.negated`（表示该条件触发型义务未激活）。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 154, "1"⟩, "公共航空运输企业、运输机场运营人应当合理安排运力、调配资源，加强对设施设备的检查和维护，减少因自身原因导致的航班延误或者取消。"⟩ "第1款运力资源调配与设施检查维护。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 154, "3"⟩, "发生大面积航班延误时，运输机场运营人应当加强组织协调，及时疏散旅客。"⟩ "第3款大面积延误运输机场运营人协调疏散。"])
    (externalFacts := ["运力与设施维护达标、发生航班延误或取消、及时准确发布通告原因与动态、做好变更与食宿服务、发生大面积延误、运输机场运营人身份、及时协调疏散。"])
    (fun f =>
      ⟨f.proactiveMaintenanceAndCapacity,
       f.flightDelayedOrCancelled.and
         (f.timelyAccurateNoticeAndReason.and f.rebookingMealsLodgingProvided),
       f.isMassFlightDelay.and
         (f.isTransportAirportOperator.and f.airportCoordinatedEvacuation)⟩)

/-- 第154条全称充要刻画。 -/
theorem art154_flight_delay_duties_iff (f : Art154DelayHandlingFacts) :
    ((art154FlightDelayDuties.expected f).preventionComplied = .established ↔
      f.proactiveMaintenanceAndCapacity = .established) ∧
    ((art154FlightDelayDuties.expected f).preventionComplied = .negated ↔
      f.proactiveMaintenanceAndCapacity = .negated) ∧
    ((art154FlightDelayDuties.expected f).delayServiceComplied = .established ↔
      f.flightDelayedOrCancelled = .established ∧
      f.timelyAccurateNoticeAndReason = .established ∧
      f.rebookingMealsLodgingProvided = .established) ∧
    ((art154FlightDelayDuties.expected f).delayServiceComplied = .negated ↔
      f.flightDelayedOrCancelled = .negated ∨
      f.timelyAccurateNoticeAndReason = .negated ∨
      f.rebookingMealsLodgingProvided = .negated) ∧
    ((art154FlightDelayDuties.expected f).massDelayEvacuationComplied = .established ↔
      f.isMassFlightDelay = .established ∧
      f.isTransportAirportOperator = .established ∧
      f.airportCoordinatedEvacuation = .established) ∧
    ((art154FlightDelayDuties.expected f).massDelayEvacuationComplied = .negated ↔
      f.isMassFlightDelay = .negated ∨
      f.isTransportAirportOperator = .negated ∨
      f.airportCoordinatedEvacuation = .negated) := by
  simp [art154FlightDelayDuties, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第155条明列负有个人信息保护义务的四类民航运输服务单位（含开放兜底）。 -/
@[legal_model, legal_non_action] inductive Art155PersonalInfoObligor where
  | publicAirTransportEnterprise
  | airSalesAgent
  | airSalesOnlinePlatformOperator
  | aviationInformationEnterprise
  | otherAviationServiceUnit
  deriving DecidableEq, Repr

/-- 第155条负有个人信息保护义务的主体范围清单。 -/
@[legal_model] def art155Obligors : LegalModel (List Art155PersonalInfoObligor) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 155, "1"⟩, "公共航空运输企业、航空销售代理人、航空销售网络平台经营者、航空信息企业等参与民用航空运输服务的单位应当按照个人信息保护有关法律、行政法规的规定，履行个人信息保护义务。"⟩
    "四类明列单位及其他参与民用航空运输服务的单位均负有法定个人信息保护义务。"
    "保留“等参与民用航空运输服务的单位”为开放类别，不虚构外延。"
    [.publicAirTransportEnterprise, .airSalesAgent, .airSalesOnlinePlatformOperator,
     .aviationInformationEnterprise, .otherAviationServiceUnit]

/-- 第155条主体词项映射。 -/
@[legal_model] def art155ObligorTerms :
    LegalModel.EnumerationMapping art155Obligors :=
  art155Obligors.mapAtoms [
    ("公共航空运输企业", .publicAirTransportEnterprise),
    ("航空销售代理人", .airSalesAgent),
    ("航空销售网络平台经营者", .airSalesOnlinePlatformOperator),
    ("航空信息企业", .aviationInformationEnterprise),
    ("等参与民用航空运输服务的单位", .otherAviationServiceUnit)
  ]

/-- 第155条：参与民用航空运输服务的单位依法履行个人信息保护义务。 -/
@[legal_model] def art155PersonalInfoProtection :
    LegalModel ((Art155PersonalInfoObligor → FactStatus) → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    art155Obligors.reading.source
    "属于第155条所列任一主体类别且实际参与民用航空运输服务的单位，应当遵守个人信息保护法律、行政法规履行保护义务。"
    "具体个人信息处理合法性要件转致《个人信息保护法》等相关规范。"
    (externalFacts := ["五类法定主体身份逐项核定状态、实际参与民用航空运输服务、符合个人信息保护法律行政法规要求。"])
    (fun obligorMatch participatesInService compliesWithPipl =>
      (anyStatus (art155Obligors.expected.map obligorMatch)).and
        (participatesInService.and compliesWithPipl))

/-- 第155条全称充要刻画。 -/
theorem art155_personal_info_protection_iff (u : Art155PersonalInfoObligor → FactStatus) (p c : FactStatus) :
    (art155PersonalInfoProtection.expected u p c = .established ↔
      (∃ k ∈ art155Obligors.expected, u k = .established) ∧ p = .established ∧ c = .established) ∧
    (art155PersonalInfoProtection.expected u p c = .negated ↔
      (∀ k ∈ art155Obligors.expected, u k = .negated) ∨ p = .negated ∨ c = .negated) := by
  simp [art155PersonalInfoProtection, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    anyStatus_eq_established_iff, anyStatus_eq_negated_iff]

/-- 第156条明列的三类旅客投诉受理义务主体。 -/
@[legal_model, legal_non_action] inductive Art156ComplaintObligor where
  | publicAirTransportEnterprise
  | transportAirportOperator
  | airSalesOnlinePlatformOperator
  deriving DecidableEq, Repr

/-- 第156条投诉受理主体清单。 -/
@[legal_model] def art156ComplaintObligors : LegalModel (List Art156ComplaintObligor) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 156, "1"⟩, "公共航空运输企业、运输机场运营人、航空销售网络平台经营者应当以适当方式向社会公布投诉受理方式等信息，按照国务院民用航空主管部门的规定及时受理、处理投诉，并及时向投诉人反馈相关情况。"⟩
    "三类主体均须履行公布投诉渠道、及时受理处理、及时反馈三项义务。"
    "注意与第155条相比，本条仅列三类主体，不含一般销售代理人及航空信息企业。"
    [.publicAirTransportEnterprise, .transportAirportOperator, .airSalesOnlinePlatformOperator]

/-- 第156条投诉主体词项映射。 -/
@[legal_model] def art156ComplaintObligorTerms :
    LegalModel.EnumerationMapping art156ComplaintObligors :=
  art156ComplaintObligors.mapAtoms [
    ("公共航空运输企业", .publicAirTransportEnterprise),
    ("运输机场运营人", .transportAirportOperator),
    ("航空销售网络平台经营者", .airSalesOnlinePlatformOperator)
  ]

/-- 第156条：三类主体公布投诉受理方式、及时受理处理并及时反馈投诉人。 -/
@[legal_model] def art156ComplaintHandlingCompliance :
    LegalModel ((Art156ComplaintObligor → FactStatus) → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    art156ComplaintObligors.reading.source
    "属于第156条三类投诉受理义务主体之一，须同时完成渠道向社会公布、按民航主管部门规定及时受理处理、及时向投诉人反馈。"
    "违反本条可衔接第251条第1款第4项（含第2款机场运营人）法律责任。"
    (externalFacts := ["三类主体身份逐项核定状态、已公布投诉受理方式、按规定及时受理处理、及时向投诉人反馈。"])
    (fun obligorMatch publishedChannel handledTimely feedbackTimely =>
      (anyStatus (art156ComplaintObligors.expected.map obligorMatch)).and
        (publishedChannel.and (handledTimely.and feedbackTimely)))

/-- 第156条全称充要刻画。 -/
theorem art156_complaint_handling_iff (u : Art156ComplaintObligor → FactStatus) (p h fb : FactStatus) :
    (art156ComplaintHandlingCompliance.expected u p h fb = .established ↔
      (∃ k ∈ art156ComplaintObligors.expected, u k = .established) ∧
      p = .established ∧ h = .established ∧ fb = .established) ∧
    (art156ComplaintHandlingCompliance.expected u p h fb = .negated ↔
      (∀ k ∈ art156ComplaintObligors.expected, u k = .negated) ∨
      p = .negated ∨ h = .negated ∨ fb = .negated) := by
  simp [art156ComplaintHandlingCompliance, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    anyStatus_eq_established_iff, anyStatus_eq_negated_iff]

/-! ## 第157–162条：通用航空准入、合同、安全环保、保险与分类管理 -/

/-- 第157条：通用航空是指使用民用航空器从事公共航空运输以外的民用航空活动。 -/
@[legal_model] def art157GeneralAviationDefinition :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 157, "1"⟩, "通用航空，是指使用民用航空器从事公共航空运输以外的民用航空活动。"⟩
    "同时满足使用民用航空器、属于民用航空活动、且不属于公共航空运输三要件的，构成通用航空。"
    "排除国家航空器活动及公共航空运输活动。"
    (externalFacts := ["使用民用航空器、属于民用航空活动、是否属于公共航空运输。"])
    (fun usesCivilAircraft isCivilAviationActivity isPublicAirTransport =>
      usesCivilAircraft.and (isCivilAviationActivity.and isPublicAirTransport.not))

/-- 第157条全称充要刻画。 -/
theorem art157_general_aviation_def_iff (a c p : FactStatus) :
    (art157GeneralAviationDefinition.expected a c p = .established ↔
      a = .established ∧ c = .established ∧ p = .negated) ∧
    (art157GeneralAviationDefinition.expected a c p = .negated ↔
      a = .negated ∨ c = .negated ∨ p = .established) := by
  simp [art157GeneralAviationDefinition, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-- 第158条通用航空准入与备案输入（注册资本以整数分为单位；人民币三千万元 = `3_000_000_000` 分）。 -/
@[legal_model] structure Art158GeneralAviationEntryFacts where
  isCommercial : FactStatus
  isPrcEnterpriseLegalPerson : FactStatus
  legalRepresentativeIsChineseCitizen : FactStatus
  hasQualifiedAircraftStaffFacilitiesSiteManuals : FactStatus
  isScheduledPassengerTransport : FactStatus
  paidInRegisteredCapitalFen : Option Nat
  hasSoundSafetyManagementSystem : FactStatus
  meetsOtherStatutoryConditions : FactStatus
  holdsOperatingPermitAndWithinScope : FactStatus
  filedRecordalWithCaac : FactStatus

/-- 第158条三输出：满足经营性许可法定四条件、经营性运营合规、非经营性备案合规。 -/
@[legal_auxiliary "第158条通用航空准入三输出结构"]
structure Art158GeneralAviationEntryOutcome where
  meetsPermitEligibility : FactStatus
  commercialOperationCompliant : FactStatus
  nonCommercialRecordalCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第158条第1–3款：经营性通用航空运营许可四要件（定期载客实缴注册资本不低于人民币三千万元 = `3_000_000_000` 分）、在许可范围内运营、非经营性通用航空向民航主管部门备案。 -/
@[legal_model] def art158GeneralAviationEntry :
    LegalModel (Art158GeneralAviationEntryFacts → Art158GeneralAviationEntryOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 158, "1"⟩, "从事经营性通用航空活动的，应当具备下列条件，并向国务院民用航空主管部门申请取得通用航空运营许可证："⟩
    "经营性通用航空须同时具备中国境内企业法人且法定代表人为中国公民、合格航空器/人员/设施/场地/手册（定期载客还须实缴注册资本 ≥ 30,000,000 元即 3,000,000,000 分）、健全安全管理制度及其他法定条件，取得许可证并在许可范围内运营；非经营性通用航空须向民航主管部门备案。"
    "非定期载客经营性通用航空不受三千万元实缴资本下限约束。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 158, "1.1"⟩, "（一）在中国境内设立的企业法人，且法定代表人为中国公民；"⟩ "第1款第1项主体与法定代表人国籍条件。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 158, "1.2"⟩, "（二）有与所从事通用航空活动相适应的、符合安全运营要求的民用航空器、人员、设施设备、运营场地、手册和其他资料；从事通用航空定期载客运输的，实缴注册资本不低于人民币三千万元；"⟩ "第1款第2项能力与三千万元实缴注册资本门槛。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 158, "1.3"⟩, "（三）有健全的保障安全运营的管理制度；"⟩ "第1款第3项安全管理制度。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 158, "1.4"⟩, "（四）法律、行政法规规定的其他条件。"⟩ "第1款第4项其他法定条件。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 158, "2"⟩, "取得通用航空运营许可证的企业，应当在运营许可规定的范围内开展运营。"⟩ "第2款许可范围内运营。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 158, "3"⟩, "从事非经营性通用航空活动的，应当向国务院民用航空主管部门备案。"⟩ "第3款非经营性备案。"])
    (externalFacts := ["经营性或非经营性、境内企业法人、法定代表人中国公民、安全运营要素、是否定期载客运输、实缴注册资本（分）、健全安全制度、其他法定条件、持证且未超范围、已备案。"])
    (fun f =>
      let capitalOk := f.isScheduledPassengerTransport.not.or
        (atLeast 3000000000 f.paidInRegisteredCapitalFen)
      let eligible :=
        f.isCommercial.and
          (f.isPrcEnterpriseLegalPerson.and
            (f.legalRepresentativeIsChineseCitizen.and
              (f.hasQualifiedAircraftStaffFacilitiesSiteManuals.and
                (capitalOk.and
                  (f.hasSoundSafetyManagementSystem.and f.meetsOtherStatutoryConditions)))))
      let commercialOk := eligible.and f.holdsOperatingPermitAndWithinScope
      let nonCommercialOk := f.isCommercial.not.and f.filedRecordalWithCaac
      ⟨eligible, commercialOk, nonCommercialOk⟩)

/-- 第158条全称充要刻画（锁定三千万元 = `3_000_000_000` 分精确边界）。 -/
theorem art158_general_aviation_entry_iff (f : Art158GeneralAviationEntryFacts) :
    ((art158GeneralAviationEntry.expected f).meetsPermitEligibility = .established ↔
      f.isCommercial = .established ∧
      f.isPrcEnterpriseLegalPerson = .established ∧
      f.legalRepresentativeIsChineseCitizen = .established ∧
      f.hasQualifiedAircraftStaffFacilitiesSiteManuals = .established ∧
      (f.isScheduledPassengerTransport = .negated ∨
        ∃ cap, f.paidInRegisteredCapitalFen = some cap ∧ 3000000000 ≤ cap) ∧
      f.hasSoundSafetyManagementSystem = .established ∧
      f.meetsOtherStatutoryConditions = .established) ∧
    ((art158GeneralAviationEntry.expected f).meetsPermitEligibility = .negated ↔
      f.isCommercial = .negated ∨
      f.isPrcEnterpriseLegalPerson = .negated ∨
      f.legalRepresentativeIsChineseCitizen = .negated ∨
      f.hasQualifiedAircraftStaffFacilitiesSiteManuals = .negated ∨
      (f.isScheduledPassengerTransport = .established ∧
        ∃ cap, f.paidInRegisteredCapitalFen = some cap ∧ cap < 3000000000) ∨
      f.hasSoundSafetyManagementSystem = .negated ∨
      f.meetsOtherStatutoryConditions = .negated) ∧
    ((art158GeneralAviationEntry.expected f).commercialOperationCompliant = .established ↔
      f.isCommercial = .established ∧
      f.isPrcEnterpriseLegalPerson = .established ∧
      f.legalRepresentativeIsChineseCitizen = .established ∧
      f.hasQualifiedAircraftStaffFacilitiesSiteManuals = .established ∧
      (f.isScheduledPassengerTransport = .negated ∨
        ∃ cap, f.paidInRegisteredCapitalFen = some cap ∧ 3000000000 ≤ cap) ∧
      f.hasSoundSafetyManagementSystem = .established ∧
      f.meetsOtherStatutoryConditions = .established ∧
      f.holdsOperatingPermitAndWithinScope = .established) ∧
    ((art158GeneralAviationEntry.expected f).commercialOperationCompliant = .negated ↔
      f.isCommercial = .negated ∨
      f.isPrcEnterpriseLegalPerson = .negated ∨
      f.legalRepresentativeIsChineseCitizen = .negated ∨
      f.hasQualifiedAircraftStaffFacilitiesSiteManuals = .negated ∨
      (f.isScheduledPassengerTransport = .established ∧
        ∃ cap, f.paidInRegisteredCapitalFen = some cap ∧ cap < 3000000000) ∨
      f.hasSoundSafetyManagementSystem = .negated ∨
      f.meetsOtherStatutoryConditions = .negated ∨
      f.holdsOperatingPermitAndWithinScope = .negated) ∧
    ((art158GeneralAviationEntry.expected f).nonCommercialRecordalCompliant = .established ↔
      f.isCommercial = .negated ∧ f.filedRecordalWithCaac = .established) ∧
    ((art158GeneralAviationEntry.expected f).nonCommercialRecordalCompliant = .negated ↔
      f.isCommercial = .established ∨ f.filedRecordalWithCaac = .negated) := by
  simp [art158GeneralAviationEntry, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff, not_eq_established_iff,
    not_eq_negated_iff, atLeast_eq_established_iff, atLeast_eq_negated_iff, and_assoc, or_assoc]

/-- 第159条：经营性通用航空应当订立书面合同，但紧急情况下的应急救援飞行除外。 -/
@[legal_model] def art159WrittenContractRequirement :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 159, "1"⟩, "通用航空企业从事经营性通用航空活动，应当与用户订立书面合同，但是紧急情况下的应急救援飞行除外。"⟩
    "经营性通用航空活动除紧急情况下的应急救援飞行外均须与用户订立书面合同；紧急应急救援飞行免除书面合同要求。"
    "第一输出为是否触发书面合同强制要求，第二输出为形式合规（紧急救援豁免或已签书面合同）。"
    (externalFacts := ["通用航空企业从事经营性通用航空活动、属于紧急情况下的应急救援飞行、已与用户订立书面合同。"])
    (fun isCommercialGa isUrgentEmergencyRescue hasWrittenContract =>
      let required := isCommercialGa.and isUrgentEmergencyRescue.not
      let compliant := isCommercialGa.and (isUrgentEmergencyRescue.or hasWrittenContract)
      (required, compliant))

/-- 第159条全称充要刻画。 -/
theorem art159_written_contract_iff (c e w : FactStatus) :
    ((art159WrittenContractRequirement.expected c e w).1 = .established ↔
      c = .established ∧ e = .negated) ∧
    ((art159WrittenContractRequirement.expected c e w).1 = .negated ↔
      c = .negated ∨ e = .established) ∧
    ((art159WrittenContractRequirement.expected c e w).2 = .established ↔
      c = .established ∧ (e = .established ∨ w = .established)) ∧
    ((art159WrittenContractRequirement.expected c e w).2 = .negated ↔
      c = .negated ∨ (e = .negated ∧ w = .negated)) := by
  simp [art159WrittenContractRequirement, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff, not_eq_established_iff, not_eq_negated_iff]

/-- 第160条：组织实施通用航空飞行须采取有效措施保障飞行安全、保护环境生态并防止对环境/居民/作物/牲畜等造成损害。 -/
@[legal_model] def art160FlightSafetyAndEcologyDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 160, "1"⟩, "组织实施通用航空飞行时，应当采取有效措施，保证飞行安全，保护环境和生态平衡，防止对环境、居民、作物或者牲畜等造成损害。"⟩
    "组织实施通用航空飞行须同步落实飞行安全保障、环境生态保护及防止对环境、居民、作物、牲畜等造成损害三项措施。"
    "损害赔偿责任另依第十章及民法典核定。"
    (externalFacts := ["组织实施通用航空飞行、保证飞行安全措施到位、保护环境与生态平衡、防止对环境居民作物牲畜等造成损害。"])
    (fun isGaFlight safetyMeasures ecologyProtection harmPrevention =>
      isGaFlight.and (safetyMeasures.and (ecologyProtection.and harmPrevention)))

/-- 第160条全称充要刻画。 -/
theorem art160_flight_safety_ecology_iff (g s e h : FactStatus) :
    (art160FlightSafetyAndEcologyDuty.expected g s e h = .established ↔
      g = .established ∧ s = .established ∧ e = .established ∧ h = .established) ∧
    (art160FlightSafetyAndEcologyDuty.expected g s e h = .negated ↔
      g = .negated ∨ s = .negated ∨ e = .negated ∨ h = .negated) := by
  simp [art160FlightSafetyAndEcologyDuty, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第161条第1–2款：从事通用航空活动应当投保第三人责任险；从事通用航空定期运输的还须就旅客、行李、货物责任投保责任保险或取得相应财务担保。 -/
@[legal_model] def art161GeneralAviationInsurance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 161, "1"⟩, "从事通用航空活动的，应当投保第三人责任险。"⟩
    "所有通用航空活动均须投保第三人责任险；从事通用航空定期运输的，还须就旅客、行李、货物赔偿责任依法投保责任保险或者取得相应财务担保。"
    "注意第1款对一般通用航空仅明文要求投保第三人责任险，第2款对定期运输的客货责任允许保险或财务担保择一。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 161, "2"⟩, "从事通用航空定期运输的，还应当就所从事的定期运输的旅客、行李、货物承担的赔偿责任依法投保责任保险或者取得相应的财务担保。"⟩ "第2款定期运输附加责任保险或财务担保。"])
    (externalFacts := ["从事通用航空活动、已投保第三人责任险、从事通用航空定期运输、已就客货责任投保责任保险、已取得相应财务担保。"])
    (fun isGa hasThirdPartyIns isScheduledGa hasPassengerCargoIns hasFinancialGuarantee =>
      let baseIns := isGa.and hasThirdPartyIns
      let scheduledExtra := isScheduledGa.not.or (hasPassengerCargoIns.or hasFinancialGuarantee)
      (baseIns, baseIns.and scheduledExtra))

/-- 第161条全称充要刻画。 -/
theorem art161_general_aviation_insurance_iff (g t s pc fg : FactStatus) :
    ((art161GeneralAviationInsurance.expected g t s pc fg).1 = .established ↔
      g = .established ∧ t = .established) ∧
    ((art161GeneralAviationInsurance.expected g t s pc fg).1 = .negated ↔
      g = .negated ∨ t = .negated) ∧
    ((art161GeneralAviationInsurance.expected g t s pc fg).2 = .established ↔
      g = .established ∧ t = .established ∧
      (s = .negated ∨ pc = .established ∨ fg = .established)) ∧
    ((art161GeneralAviationInsurance.expected g t s pc fg).2 = .negated ↔
      g = .negated ∨ t = .negated ∨
      (s = .established ∧ pc = .negated ∧ fg = .negated)) := by
  simp [art161GeneralAviationInsurance, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff, not_eq_established_iff,
    not_eq_negated_iff, and_assoc, or_assoc]

/-- 第162条第1–2款：从事通用航空定期运输须叠加遵守第六章公共航空运输有关规定；通用航空按业务类型分类管理。 -/
@[legal_model] def art162ScheduledGaAndClassification :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 162, "1"⟩, "从事通用航空定期运输的，还应当遵守本法第六章关于公共航空运输的有关规定。"⟩
    "从事通用航空定期运输须额外遵守第六章公共航空运输规定；全部通用航空活动依民航主管部门分类管理办法接受管理。"
    "第一输出为定期运输叠加遵守第六章合规，第二输出为按业务类型分类管理合规。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 162, "2"⟩, "通用航空活动根据业务类型实施分类管理，具体办法由国务院民用航空主管部门制定。"⟩ "第2款按业务类型实施分类管理。"])
    (externalFacts := ["从事通用航空定期运输、遵守第六章公共航空运输规定、遵守民航主管部门分类管理办法。"])
    (fun isScheduledGa compliesChapterSix compliesClassifiedRules =>
      (isScheduledGa.not.or compliesChapterSix, compliesClassifiedRules))

/-- 第162条全称充要刻画。 -/
theorem art162_scheduled_ga_classification_iff (s c6 cl : FactStatus) :
    ((art162ScheduledGaAndClassification.expected s c6 cl).1 = .established ↔
      s = .negated ∨ c6 = .established) ∧
    ((art162ScheduledGaAndClassification.expected s c6 cl).1 = .negated ↔
      s = .established ∧ c6 = .negated) ∧
    ((art162ScheduledGaAndClassification.expected s c6 cl).2 = .established ↔ cl = .established) ∧
    ((art162ScheduledGaAndClassification.expected s c6 cl).2 = .negated ↔ cl = .negated) := by
  simp [art162ScheduledGaAndClassification, or_eq_established_iff, FactStatus.or_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

end CnLaw.Semantics.Economic.CivilAviation.PassengerRightsAndGeneralAviation
