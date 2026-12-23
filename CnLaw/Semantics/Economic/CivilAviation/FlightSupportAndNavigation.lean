import CnLaw.Semantics.Economic.CivilAviation.Part1Common

/-!
# 《中华人民共和国民用航空法》第五章第三节：飞行保障（第 86–97 条）

本模块基于 2025 年 12 月 27 日修订通过、2026 年 7 月 1 日施行的《中华人民共和国民用航空法》（`cn_05_024`），
对第五章第三节飞行保障全部 12 条（第 86–97 条）进行纯内核三态建模与全称双向性质证明：
- 第 86–89 条：三类空中交通服务（空管服务、飞行情报服务、告警服务）及法定目的、偏离航路迷失航向迅速纠偏义务、空管员值勤时限与酒精药物受损禁岗令、实时掌握飞行动态责任主体；
- 第 90 条：通信/导航/监视/气象设备四层准入梯度（国标规范 → CNS 设备型号许可证 → CNS 开放运行条件 + 导航设备额外开放运行许可 → 需飞行校验的 CNS 经校验合格方可开放运行）；
- 第 91–94 条：空域自然障碍物航图标明 vs 人工障碍物障碍灯标志、**距离航路边界 30 公里（`30000` 米）精确分界**（30 公里以内禁建靶场及影响安全设施、平射轻武器靶场除外；30 公里以外对空发射场须获批且发射方向不得与航路交叉）、机场净空区外高大建筑障碍灯标志、可能影响飞行安全活动审批及安全措施；
- 第 95–97 条：民航无线电专用频率保护与有害干扰未排除前强制停用义务、通信企业优先传输与气象主管机构资料供给、空中交通服务设施使用费和服务费。
-/

namespace CnLaw.Semantics.Economic.CivilAviation.FlightSupportAndNavigation

open CnLaw CnLaw.LawSource CnLaw.Organization
open CnLaw.Semantics.Economic.CivilAviation.Part1Common

/-! ## 第八十六条至第八十九条：空中交通服务、航路纠偏、空管员值勤与飞行动态监控 -/

/-- 第八十六条第一款明列的三类空中交通服务。 -/
@[legal_model, legal_non_action] inductive Art86AtsServiceKind where
  | airTrafficControl
  | flightInformation
  | alerting
  deriving DecidableEq, Repr

/-- 第八十六条：三类空中交通服务范围模型。 -/
@[legal_model] def art86AtsServicesModel : LegalModel (List Art86AtsServiceKind) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 86, "1"⟩
      "空中交通管制单位应当按照分工为飞行中的航空器提供空中交通服务，包括空中交通管制服务、飞行情报服务和告警服务。")
    "空中交通服务涵盖空中交通管制服务（防相撞、维秩序、提效率）、飞行情报服务（安全有效飞行情报建议）与告警服务（搜寻援救通知协助）三项。"
    "三类服务按分工为飞行中航空器提供。"
    [.airTrafficControl, .flightInformation, .alerting]

/-- 第八十六条三类空中交通服务词项映射。 -/
@[legal_model] def art86AtsServicesMapping :
    LegalModel.EnumerationMapping art86AtsServicesModel :=
  art86AtsServicesModel.mapAtoms
    [("空中交通管制服务", .airTrafficControl),
     ("飞行情报服务", .flightInformation),
     ("告警服务", .alerting)]

/-- 第八十六条第一至四款：按分工向飞行中航空器提供三类空中交通服务合规判定。 -/
@[legal_model] def art86AirTrafficServiceModel :
    LegalModel (FactStatus → (Art86AtsServiceKind → FactStatus) → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 86, "1"⟩
      "空中交通管制单位应当按照分工为飞行中的航空器提供空中交通服务，包括空中交通管制服务、飞行情报服务和告警服务。")
    "针对飞行中的航空器，空管单位按分工须完整保障空中交通管制、飞行情报与告警三项服务及其法定目的。"
    "三类服务合取核验；无飞行中航空器时不触发。"
    (fun aircraftInFlight serviceProvided =>
      aircraftInFlight.not.or (allOf (art86AtsServicesModel.expected.map serviceProvided)))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 86, "2"⟩
        "提供空中交通管制服务，旨在防止民用航空器同其他航空器或者障碍物体相撞，维持空中交通秩序，提高通行效率。")
        "第二款：空中交通管制服务法定目的。",
       .related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 86, "3"⟩
        "提供飞行情报服务，旨在提供有助于安全和有效地实施飞行的情报和建议。")
        "第三款：飞行情报服务法定目的。",
       .related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 86, "4"⟩
        "提供告警服务，旨在当民用航空器需要搜寻援救时，通知有关部门，并根据要求协助进行搜寻援救。")
        "第四款：告警服务法定目的。"])
    (externalFacts := ["航空器是否处于飞行中、三类空中交通服务是否按分工及法定目的提供。"])

/-- 第八十六条：三类空中交通服务提供全称充要条件。 -/
theorem art86_air_traffic_service_iff (fl : FactStatus) (s : Art86AtsServiceKind → FactStatus) :
    (art86AirTrafficServiceModel.expected fl s = .established ↔
      fl = .negated ∨
      (s .airTrafficControl = .established ∧ s .flightInformation = .established ∧ s .alerting = .established)) ∧
    (art86AirTrafficServiceModel.expected fl s = .negated ↔
      fl = .established ∧
      (s .airTrafficControl = .negated ∨ s .flightInformation = .negated ∨ s .alerting = .negated)) := by
  simp [art86AirTrafficServiceModel, art86AtsServicesModel, LegalModel.literal, allOf,
    and_est_iff, and_neg_iff, or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第八十七条：发现偏离指定航路或迷失航向时的迅速纠偏义务。 -/
@[legal_model] def art87DeviationRecoveryModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 87, "1"⟩
      "空中交通管制单位发现民用航空器偏离指定航路、迷失航向时，应当迅速采取一切必要措施，使其回归航路。")
    "空管单位发现民用航空器偏离指定航路或迷失航向时，应当迅速采取一切必要措施使其回归航路。"
    "偏离航路或迷失航向任一情形出现即触发迅速采取必要纠偏措施义务。"
    (fun deviatedFromRoute lostCourse promptlyTookAllNecessaryMeasures =>
      (deviatedFromRoute.or lostCourse).not.or promptlyTookAllNecessaryMeasures)
    (externalFacts := ["是否发现偏离指定航路、是否发现迷失航向、是否迅速采取一切必要措施使其回归航路。"])

/-- 第八十七条：航路偏离与迷航纠偏全称充要条件。 -/
theorem art87_deviation_recovery_iff (dev lost meas : FactStatus) :
    (art87DeviationRecoveryModel.expected dev lost meas = .established ↔
      (dev = .negated ∧ lost = .negated) ∨ meas = .established) ∧
    (art87DeviationRecoveryModel.expected dev lost meas = .negated ↔
      (dev = .established ∨ lost = .established) ∧ meas = .negated) := by
  simp [art87DeviationRecoveryModel, LegalModel.literal,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第八十八条第一、二款：空中交通管制员值勤时限与受酒精麻醉剂药物损及能力禁岗令。
返回（值勤时间未超时限，不触犯受损禁岗令，可依法从事空中交通管制工作）。 -/
@[legal_model] def art88AtcControllerDutyModel :
    LegalModel (Option Nat → Option Nat → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 88, "1"⟩ "空中交通管制员值勤时间不得超过国务院民用航空主管部门规定的时限。")
    "空管员值勤时间不得超过规定时限，且受酒精类饮料、麻醉剂或其他药物影响损及工作能力的不得从事空管工作。"
    "实际值勤时长或法定上限未知时保留未决，受损禁岗令要求受影响与损及工作能力并存。"
    (fun actualDutyMinutes maxDutyMinutes affectedByAlcoholOrDrugs workCapacityImpaired =>
      let withinDutyLimit :=
        match actualDutyMinutes, maxDutyMinutes with
        | some a, some m => FactStatus.ofBool (decide (a ≤ m))
        | _, _ => .undetermined
      let notImpairedBarred := (affectedByAlcoholOrDrugs.and workCapacityImpaired).not
      (withinDutyLimit, notImpairedBarred, withinDutyLimit.and notImpairedBarred))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 88, "2"⟩
        "空中交通管制员受到酒精类饮料、麻醉剂或者其他药物的影响，损及工作能力的，不得进行空中交通管制工作。")
        "第二款：受酒精、麻醉剂或其他药物影响损及工作能力的不得从事空管工作。"])
    (externalFacts := ["空管员实际值勤分钟数、民航主管部门规定上限分钟数、是否受酒精麻醉剂药物影响、是否损及工作能力。"])

/-- 第八十八条：空管员值勤时限与受损禁岗三输出全称充要条件。 -/
theorem art88_atc_controller_duty_iff (act maxD : Option Nat) (aff imp : FactStatus) :
    ((art88AtcControllerDutyModel.expected act maxD aff imp).1 = .established ↔
      ∃ a m, act = some a ∧ maxD = some m ∧ a ≤ m) ∧
    ((art88AtcControllerDutyModel.expected act maxD aff imp).1 = .negated ↔
      ∃ a m, act = some a ∧ maxD = some m ∧ m < a) ∧
    ((art88AtcControllerDutyModel.expected act maxD aff imp).2.1 = .established ↔
      aff = .negated ∨ imp = .negated) ∧
    ((art88AtcControllerDutyModel.expected act maxD aff imp).2.1 = .negated ↔
      aff = .established ∧ imp = .established) ∧
    ((art88AtcControllerDutyModel.expected act maxD aff imp).2.2 = .established ↔
      (∃ a m, act = some a ∧ maxD = some m ∧ a ≤ m) ∧
      (aff = .negated ∨ imp = .negated)) ∧
    ((art88AtcControllerDutyModel.expected act maxD aff imp).2.2 = .negated ↔
      (∃ a m, act = some a ∧ maxD = some m ∧ m < a) ∨
      (aff = .established ∧ imp = .established)) := by
  cases act with
  | none =>
    cases maxD <;>
      simp [art88AtcControllerDutyModel, LegalModel.literal, and_est_iff, and_neg_iff,
        not_est_iff, not_neg_iff]
  | some a =>
    cases maxD with
    | none =>
      simp [art88AtcControllerDutyModel, LegalModel.literal, and_est_iff, and_neg_iff,
        not_est_iff, not_neg_iff]
    | some m =>
      by_cases h : a ≤ m
      · have hlt : ¬ m < a := Nat.not_lt.mpr h
        simp [art88AtcControllerDutyModel, LegalModel.literal, FactStatus.ofBool,
          and_est_iff, and_neg_iff, not_est_iff, not_neg_iff, h, hlt]
      · have hlt : m < a := Nat.lt_of_not_ge h
        simp [art88AtcControllerDutyModel, LegalModel.literal, FactStatus.ofBool,
          and_est_iff, and_neg_iff, not_est_iff, not_neg_iff, h, hlt]

/-- 第八十九条：三类法定主体实时掌握民用航空器飞行动态义务。 -/
@[legal_model] def art89RealTimeTrackingModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 89, "1"⟩
      "空中交通管制单位、公共航空运输企业、从事定期运输的通用航空企业等单位应当采取有效措施，实时掌握民用航空器飞行动态，保障民用航空活动安全。")
    "空管单位、公共航空运输企业或从事定期运输的通用航空企业等须采取有效措施实时掌握航空器飞行动态。"
    "三类显式列举主体任一身份成立即触发实时掌握动态义务。"
    (fun isAtcUnit isPublicAirCarrier isScheduledGaEnterprise tracksRealTimeWithEffectiveMeasures =>
      (isAtcUnit.or (isPublicAirCarrier.or isScheduledGaEnterprise)).not.or
        tracksRealTimeWithEffectiveMeasures)
    (externalFacts := ["是否空管单位、是否公共航空运输企业、是否从事定期运输的通用航空企业、是否采取有效措施实时掌握飞行动态。"])

/-- 第八十九条：实时掌握飞行动态义务全称充要条件。 -/
theorem art89_real_time_tracking_iff (atc pub ga trk : FactStatus) :
    (art89RealTimeTrackingModel.expected atc pub ga trk = .established ↔
      (atc = .negated ∧ pub = .negated ∧ ga = .negated) ∨ trk = .established) ∧
    (art89RealTimeTrackingModel.expected atc pub ga trk = .negated ↔
      (atc = .established ∨ pub = .established ∨ ga = .established) ∧ trk = .negated) := by
  simp [art89RealTimeTrackingModel, LegalModel.literal,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-! ## 第九十条至第九十四条：通导监气设备四层许可、障碍物标识与 30 公里航路保护红线 -/

/-- 第九十条明列的四类空域通信、导航、监视、气象设备。 -/
@[legal_model, legal_non_action] inductive Art90AirspaceEquipmentKind where
  | communication
  | navigation
  | surveillance
  | meteorological
  deriving DecidableEq, Repr

/-- 第九十条：四类空域保障设备范围模型。 -/
@[legal_model] def art90EquipmentKindsModel : LegalModel (List Art90AirspaceEquipmentKind) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 90, "1"⟩ "空域内应当设置必要的符合国家规定标准和技术规范的通信、导航、监视、气象设备。")
    "列明通信、导航、监视、气象四类设备；其中通导监三类须取设备型号许可证并满足开放运行条件，导航设备还须额外取得开放运行许可，按规定须飞行校验验证的通导监设备须经校验合格方可开放运行。"
    "精确呈现四类设备差异化监管梯度，不把气象设备误纳入通导监型号许可或把通信/监视误加导航专有开放许可。"
    [.communication, .navigation, .surveillance, .meteorological]

/-- 第九十条四类设备词项映射。 -/
@[legal_model] def art90EquipmentKindsMapping :
    LegalModel.EnumerationMapping art90EquipmentKindsModel :=
  art90EquipmentKindsModel.mapAtoms
    [("通信", .communication), ("导航", .navigation),
     ("监视", .surveillance), ("气象", .meteorological)]

/-- 第九十条：设备开放运行合规核查事实。 -/
@[legal_model] structure Art90EquipmentFacts where
  kind : Art90AirspaceEquipmentKind
  meetsNationalStandards : FactStatus
  holdsTypeLicense : FactStatus
  usedForCivilAts : FactStatus
  meetsOpenOperationConditions : FactStatus
  holdsNavOpenOperationPermit : FactStatus
  requiresFlightInspection : FactStatus
  passedFlightInspection : FactStatus

/-- 第九十条第一至四款：四类设备差异化全链路开放运行合规判定。 -/
@[legal_model] def art90EquipmentOpenOperationModel :
    LegalModel (Art90EquipmentFacts → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 90, "1"⟩ "空域内应当设置必要的符合国家规定标准和技术规范的通信、导航、监视、气象设备。")
    "四类设备均须符合国标规范；通导监三类须取得设备型号许可证，用于民航 ATS 时须满足开放运行条件，其中导航设备须额外取得开放运行许可；按规定须飞行校验的通导监设备须经校验合格方可开放运行。"
    "单函数精准实现四款阶梯要求。"
    (fun f =>
      match f.kind with
      | .meteorological => f.meetsNationalStandards
      | .communication | .surveillance =>
        let atsOk := f.usedForCivilAts.not.or f.meetsOpenOperationConditions
        let inspectOk := f.requiresFlightInspection.not.or f.passedFlightInspection
        f.meetsNationalStandards.and (f.holdsTypeLicense.and (atsOk.and inspectOk))
      | .navigation =>
        let atsOk :=
          f.usedForCivilAts.not.or
            (f.meetsOpenOperationConditions.and f.holdsNavOpenOperationPermit)
        let inspectOk := f.requiresFlightInspection.not.or f.passedFlightInspection
        f.meetsNationalStandards.and (f.holdsTypeLicense.and (atsOk.and inspectOk)))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 90, "2"⟩
        "通信、导航、监视设备应当取得国务院民用航空主管部门颁发的设备型号许可证，具体目录由国务院民用航空主管部门制定。")
        "第二款：通导监设备型号许可证。",
       .related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 90, "3"⟩
        "通信、导航、监视设备用于民用航空空中交通服务，应当满足开放运行条件；导航设备用于民用航空空中交通服务，还应当向国务院民用航空主管部门申请取得开放运行许可。")
        "第三款：通导监开放运行条件及导航设备额外开放运行许可。",
       .related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 90, "4"⟩
        "按照国务院民用航空主管部门的规定需要进行飞行校验验证的通信、导航、监视设备，应当经飞行校验验证合格后，方可开放运行。")
        "第四款：通导监设备飞行校验验证合格前置门槛。"])
    (externalFacts := ["设备类别、国标符合性、型号许可证、是否用于民航 ATS、开放运行条件、导航开放运行许可、是否需飞行校验及是否通过校验。"])

/-- 第九十条：四类设备四层许可梯度全称充要条件。 -/
theorem art90_equipment_open_operation_iff (f : Art90EquipmentFacts) :
    (art90EquipmentOpenOperationModel.expected f = .established ↔
      f.meetsNationalStandards = .established ∧
      (match f.kind with
       | .meteorological => True
       | .communication | .surveillance =>
         f.holdsTypeLicense = .established ∧
         (f.usedForCivilAts = .negated ∨ f.meetsOpenOperationConditions = .established) ∧
         (f.requiresFlightInspection = .negated ∨ f.passedFlightInspection = .established)
       | .navigation =>
         f.holdsTypeLicense = .established ∧
         (f.usedForCivilAts = .negated ∨
           (f.meetsOpenOperationConditions = .established ∧ f.holdsNavOpenOperationPermit = .established)) ∧
         (f.requiresFlightInspection = .negated ∨ f.passedFlightInspection = .established))) ∧
    (art90EquipmentOpenOperationModel.expected f = .negated ↔
      f.meetsNationalStandards = .negated ∨
      (match f.kind with
       | .meteorological => False
       | .communication | .surveillance =>
         f.holdsTypeLicense = .negated ∨
         (f.usedForCivilAts = .established ∧ f.meetsOpenOperationConditions = .negated) ∨
         (f.requiresFlightInspection = .established ∧ f.passedFlightInspection = .negated)
       | .navigation =>
         f.holdsTypeLicense = .negated ∨
         (f.usedForCivilAts = .established ∧
           (f.meetsOpenOperationConditions = .negated ∨ f.holdsNavOpenOperationPermit = .negated)) ∨
         (f.requiresFlightInspection = .established ∧ f.passedFlightInspection = .negated))) := by
  cases h : f.kind <;>
    simp [art90EquipmentOpenOperationModel, LegalModel.literal, h,
      and_est_iff, and_neg_iff, or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第九十一条：空域内影响飞行安全的自然障碍物（航图标明）与人工障碍物（障碍灯和标志并保正常）二分规则。 -/
@[legal_model, legal_non_action] inductive Art91ObstacleKind where
  | naturalObstacle
  | artificialObstacle
  deriving DecidableEq, Repr

/-- 第九十一条：空域障碍物二类范围模型。 -/
@[legal_model] def art91ObstacleKindsModel : LegalModel (List Art91ObstacleKind) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 91, "1"⟩
      "空域内影响飞行安全的自然障碍物体，应当在航图上标明；空域内影响飞行安全的人工障碍物体，应当设置航空障碍灯和标志，并使其保持正常状态。")
    "空域内影响飞行安全的自然障碍物须在航图标明，人工障碍物须设置航空障碍灯和标志并保持正常状态。"
    "两类障碍物对应不同的法定义务内容。"
    [.naturalObstacle, .artificialObstacle]

/-- 第九十一条障碍物类别词项映射。 -/
@[legal_model] def art91ObstacleKindsMapping :
    LegalModel.EnumerationMapping art91ObstacleKindsModel :=
  art91ObstacleKindsModel.mapAtoms
    [("自然障碍物体", .naturalObstacle), ("人工障碍物体", .artificialObstacle)]

/-- 第九十一条：空域障碍物标明与障碍灯标志合规判定。 -/
@[legal_model] def art91AirspaceObstaclesModel :
    LegalModel (Art91ObstacleKind → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 91, "1"⟩
      "空域内影响飞行安全的自然障碍物体，应当在航图上标明；空域内影响飞行安全的人工障碍物体，应当设置航空障碍灯和标志，并使其保持正常状态。")
    "影响飞行安全的自然障碍物须在航图标明；人工障碍物须同时设置航空障碍灯与标志且保持正常状态。"
    "不影响飞行安全的物体不触发本条义务。"
    (fun kind affectsFlightSafety markedOnChart lightsAndSignsInstalled keptInNormalCondition =>
      let duty :=
        match kind with
        | .naturalObstacle => markedOnChart
        | .artificialObstacle => lightsAndSignsInstalled.and keptInNormalCondition
      affectsFlightSafety.not.or duty)
    (externalFacts := ["障碍物自然/人工属性、是否影响飞行安全、是否航图标明、是否设置航空障碍灯和标志、是否保持正常状态。"])

/-- 第九十一条：自然与人工障碍物差异化义务全称充要条件。 -/
theorem art91_airspace_obstacles_iff (k : Art91ObstacleKind) (aff chrt lgt norm : FactStatus) :
    (art91AirspaceObstaclesModel.expected k aff chrt lgt norm = .established ↔
      aff = .negated ∨
      (match k with
       | .naturalObstacle => chrt = .established
       | .artificialObstacle => lgt = .established ∧ norm = .established)) ∧
    (art91AirspaceObstaclesModel.expected k aff chrt lgt norm = .negated ↔
      aff = .established ∧
      (match k with
       | .naturalObstacle => chrt = .negated
       | .artificialObstacle => lgt = .negated ∨ norm = .negated)) := by
  cases k <;>
    simp [art91AirspaceObstaclesModel, LegalModel.literal, and_est_iff, and_neg_iff,
      or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第九十二条第一、二款：距航路边界 30 公里（`30000` 米）精确距离分界规则。
- 距离 `≤ 30000` 米地带内：禁止修建靶场和其他可能影响飞行安全设施，**平射轻武器靶场除外**；
- 距离 `> 30000` 米地带外：修建固定或临时对空发射场须获国家批准且**发射方向不得与航路交叉**。
返回（落入 30 公里以内禁建带，30 公里以内禁建合规，30 公里以外对空发射场合规）。 -/
@[legal_model] def art92AirwayBufferZoneModel :
    LegalModel (Option Nat → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 92, "1"⟩
      "在距离航路边界三十公里以内的地带，禁止修建靶场和其他可能影响飞行安全的设施；但是，平射轻武器靶场除外。")
    "以距航路边界 30000 米（30 公里）为精确闭区间界线：30000 米及以内禁止修建靶场及影响飞行安全设施（仅平射轻武器靶场豁免）；严格大于 30000 米地带外修建固定或临时对空发射场须获国家规定批准且发射方向不得与航路交叉。"
    "两款地带精确互补覆盖全体自然数米数，零间隙、零重叠，距离未知保留未决。"
    (fun distanceMeters isRangeOrSafetyFacility isFlatTrajectorySmallArmsRange
         isAntiAirLaunchSite approvedByNationalRules launchDirectionCrossesAirway =>
      let within30km := withinLimit 30000 distanceMeters
      let outside30km := greaterThanLimit 30000 distanceMeters
      let innerZoneOk :=
        (within30km.and isRangeOrSafetyFacility).not.or isFlatTrajectorySmallArmsRange
      let outerZoneOk :=
        (outside30km.and isAntiAirLaunchSite).not.or
          (approvedByNationalRules.and launchDirectionCrossesAirway.not)
      (within30km, innerZoneOk, outerZoneOk))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 92, "2"⟩
        "在前款规定地带以外修建固定的或者临时性对空发射场，应当按照国家有关规定获得批准；对空发射场的发射方向，不得与航路交叉。")
        "第二款：30 公里地带以外修建对空发射场的批准与发射方向不交叉航路硬约束。"])
    (externalFacts := ["距航路边界米数（30公里=30000米）、是否修建靶场或影响安全设施、是否平射轻武器靶场、是否修建固定/临时对空发射场、是否获批、发射方向是否与航路交叉。"])

/-- 第九十二条：30000 米精确分界、平射轻武器靶场豁免与外带对空发射场三输出全称充要条件。 -/
theorem art92_airway_buffer_zone_iff (d : Option Nat) (fac flat launch app cross : FactStatus) :
    ((art92AirwayBufferZoneModel.expected d fac flat launch app cross).1 = .established ↔
      ∃ m, d = some m ∧ m ≤ 30000) ∧
    ((art92AirwayBufferZoneModel.expected d fac flat launch app cross).1 = .negated ↔
      ∃ m, d = some m ∧ 30000 < m) ∧
    ((art92AirwayBufferZoneModel.expected d fac flat launch app cross).2.1 = .established ↔
      (∃ m, d = some m ∧ 30000 < m) ∨ fac = .negated ∨ flat = .established) ∧
    ((art92AirwayBufferZoneModel.expected d fac flat launch app cross).2.1 = .negated ↔
      (∃ m, d = some m ∧ m ≤ 30000) ∧ fac = .established ∧ flat = .negated) ∧
    ((art92AirwayBufferZoneModel.expected d fac flat launch app cross).2.2 = .established ↔
      (∃ m, d = some m ∧ m ≤ 30000) ∨ launch = .negated ∨
      (app = .established ∧ cross = .negated)) ∧
    ((art92AirwayBufferZoneModel.expected d fac flat launch app cross).2.2 = .negated ↔
      (∃ m, d = some m ∧ 30000 < m) ∧ launch = .established ∧
      (app = .negated ∨ cross = .established)) := by
  simp [art92AirwayBufferZoneModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff,
    withinLimit_est_iff, withinLimit_neg_iff, greaterThanLimit_est_iff, greaterThanLimit_neg_iff,
    and_assoc, or_assoc]

/-- 第九十三条：民用机场及其净空保护区域外高大建筑物/设施障碍灯与标志义务。 -/
@[legal_model] def art93OffAirportTallStructuresModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 93, "1"⟩
      "在依法划定的民用机场及其净空保护区域外，对可能影响飞行安全的高大建筑物或者设施，应当按照国家有关规定设置航空障碍灯和标志，并使其保持正常状态。")
    "机场及其净空保护区域外可能影响飞行安全的高大建筑或设施，须依法设置航空障碍灯和标志并保持正常状态。"
    "机场及净空保护区内适用第五十六条，区外适用本条。"
    (fun outsideAirportClearanceZone tallAndMayAffectSafety lightsAndSignsSet keptNormal =>
      (outsideAirportClearanceZone.and tallAndMayAffectSafety).not.or
        (lightsAndSignsSet.and keptNormal))
    (externalFacts := ["是否位于机场及其净空保护区域外、是否可能影响飞行安全的高大建筑物或设施、是否按规定设置障碍灯和标志、是否保持正常状态。"])

/-- 第九十三条：区外高大建筑障碍灯标志全称充要条件。 -/
theorem art93_off_airport_tall_structures_iff (out tall set norm : FactStatus) :
    (art93OffAirportTallStructuresModel.expected out tall set norm = .established ↔
      (out = .negated ∨ tall = .negated) ∨ (set = .established ∧ norm = .established)) ∧
    (art93OffAirportTallStructuresModel.expected out tall set norm = .negated ↔
      out = .established ∧ tall = .established ∧ (set = .negated ∨ norm = .negated)) := by
  simp [art93OffAirportTallStructuresModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff, and_assoc, or_assoc]

/-- 第九十四条：任何可能影响飞行安全的活动须获批准并采取安全措施方可进行。 -/
@[legal_model] def art94SafetyAffectingActivityModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 94, "1"⟩ "任何可能影响飞行安全的活动，应当依法获得批准，并采取确保飞行安全的必要措施，方可进行。")
    "可能影响飞行安全的活动须同时满足依法获得批准与采取确保飞行安全的必要措施两项前置条件方可开展。"
    "不影响飞行安全的活动不触发本条前置限制。"
    (fun mayAffectFlightSafety lawfullyApproved safetyMeasuresTaken =>
      mayAffectFlightSafety.not.or (lawfullyApproved.and safetyMeasuresTaken))
    (externalFacts := ["活动是否可能影响飞行安全、是否依法获得批准、是否采取确保飞行安全的必要措施。"])

/-- 第九十四条：可能影响飞行安全活动双前置全称充要条件。 -/
theorem art94_safety_affecting_activity_iff (aff app meas : FactStatus) :
    (art94SafetyAffectingActivityModel.expected aff app meas = .established ↔
      aff = .negated ∨ (app = .established ∧ meas = .established)) ∧
    (art94SafetyAffectingActivityModel.expected aff app meas = .negated ↔
      aff = .established ∧ (app = .negated ∨ meas = .negated)) := by
  simp [art94SafetyAffectingActivityModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-! ## 第九十五条至第九十七条：民航无线电专用频率保护、通信气象保障与空管服务收费 -/

/-- 第九十五条第一至三款：民航无线电专用频率禁止妨碍、有害干扰迅速排除与未排除前强制停用义务。
返回（行为不违反禁妨碍与未排除停用义务，无线电管理机构触发要求迅速排除干扰处置职责）。 -/
@[legal_model] def art95AviationRadioFrequencyModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 95, "2"⟩
      "任何单位或者个人使用的无线电台（站）和其他仪器、装置，不得妨碍民用航空无线电专用频率的正常使用。对民用航空无线电专用频率造成有害干扰的，有关单位或者个人应当迅速排除干扰；未排除干扰前，应当停止使用该无线电台（站）或者其他仪器、装置。")
    "禁止妨碍民航无线电专用频率正常使用；造成有害干扰的必须迅速排除，且在干扰排除前必须停止使用该台（站）或仪器装置；无线电管理机构监测发现有害干扰应当要求迅速处置。"
    "干扰尚未排除时若继续使用即构成直接违法。"
    (fun obstructsNormalUse causesHarmfulInterference interferenceEliminated useStoppedUntilEliminated =>
      let userCompliance :=
        obstructsNormalUse.not.and
          (causesHarmfulInterference.not.or (interferenceEliminated.or useStoppedUntilEliminated))
      (userCompliance, causesHarmfulInterference))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 95, "1"⟩
        "国务院民用航空主管部门应当依法对民用航空无线电台（站）和分配给民用航空系统使用的专用频率实施管理，并制定相关管理规定。")
        "第一款：民航主管部门依法管理民航无线电台（站）与专用频率。",
       .related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 95, "3"⟩
        "无线电管理机构应当加强监测，发现民用航空无线电专用频率受到有害干扰的，应当要求有关单位或者个人迅速采取排除干扰等处置措施。")
        "第三款：无线电管理机构监测与要求处置职责。"])
    (externalFacts := ["是否妨碍民航无线电专用频率正常使用、是否造成有害干扰、是否已迅速排除干扰、未排除前是否停止使用。"])

/-- 第九十五条：民航专用频率保护与干扰强制停用双输出全称充要条件。 -/
theorem art95_aviation_radio_frequency_iff (obs harm elim stop : FactStatus) :
    ((art95AviationRadioFrequencyModel.expected obs harm elim stop).1 = .established ↔
      obs = .negated ∧ (harm = .negated ∨ elim = .established ∨ stop = .established)) ∧
    ((art95AviationRadioFrequencyModel.expected obs harm elim stop).1 = .negated ↔
      obs = .established ∨ (harm = .established ∧ elim = .negated ∧ stop = .negated)) ∧
    ((art95AviationRadioFrequencyModel.expected obs harm elim stop).2 = .established ↔
      harm = .established) ∧
    ((art95AviationRadioFrequencyModel.expected obs harm elim stop).2 = .negated ↔
      harm = .negated) := by
  simp [art95AviationRadioFrequencyModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第九十六条第一、二款：信息通信企业优先服务义务与国务院气象主管机构资料预报供给义务。
返回（电信传输优先保障合规，气象资料和预报产品供给合规）。 -/
@[legal_model] def art96TelecomAndWeatherSupportModel :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 96, "1"⟩ "信息通信企业应当对民用航空电信传输优先提供服务。")
    "信息通信企业须优先保障民用航空电信传输服务；国务院气象主管机构须向民航气象机构提供必要气象资料与预报产品。"
    "两项输出分别核验通信优先与气象资料预报供给义务。"
    (fun telecomPriorityProvided weatherDataAndForecastProvided =>
      (telecomPriorityProvided, weatherDataAndForecastProvided))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 96, "2"⟩ "国务院气象主管机构应当向民用航空气象机构提供必要的气象资料和预报产品。")
        "第二款：国务院气象主管机构提供必要气象资料和预报产品。"])
    (externalFacts := ["信息通信企业是否对民航电信传输优先提供服务、国务院气象主管机构是否提供必要气象资料和预报产品。"])

/-- 第九十六条：通信优先与气象供给双输出全称充要条件。 -/
theorem art96_telecom_and_weather_support_iff (tel wea : FactStatus) :
    ((art96TelecomAndWeatherSupportModel.expected tel wea).1 = .established ↔ tel = .established) ∧
    ((art96TelecomAndWeatherSupportModel.expected tel wea).1 = .negated ↔ tel = .negated) ∧
    ((art96TelecomAndWeatherSupportModel.expected tel wea).2 = .established ↔ wea = .established) ∧
    ((art96TelecomAndWeatherSupportModel.expected tel wea).2 = .negated ↔ wea = .negated) := by
  simp [art96TelecomAndWeatherSupportModel, LegalModel.literal]

/-- 第九十七条：使用空中交通服务设施缴纳使用费、服务费及标准制定主体合规判定。
返回（缴费合规，收费标准制定主体适格）。 -/
@[legal_model] def art97AtsFacilityFeesModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 97, "1"⟩
      "民用航空器使用空中交通服务设施应当缴纳使用费、服务费；使用费、服务费的收费标准，由国务院民用航空主管部门制定。")
    "民用航空器使用空中交通服务设施须缴纳使用费与服务费，收费标准由国务院民用航空主管部门制定。"
    "未使用空中交通服务设施时不触发缴费义务。"
    (fun usedAtsFacilities paidUsageFee paidServiceFee standardSetByCaac =>
      (usedAtsFacilities.not.or (paidUsageFee.and paidServiceFee), standardSetByCaac))
    (externalFacts := ["是否使用空中交通服务设施、是否缴纳使用费、是否缴纳服务费、收费标准是否由国务院民航主管部门制定。"])

/-- 第九十七条：空管服务设施收费双输出全称充要条件。 -/
theorem art97_ats_facility_fees_iff (used ufee sfee std : FactStatus) :
    ((art97AtsFacilityFeesModel.expected used ufee sfee std).1 = .established ↔
      used = .negated ∨ (ufee = .established ∧ sfee = .established)) ∧
    ((art97AtsFacilityFeesModel.expected used ufee sfee std).1 = .negated ↔
      used = .established ∧ (ufee = .negated ∨ sfee = .negated)) ∧
    ((art97AtsFacilityFeesModel.expected used ufee sfee std).2 = .established ↔ std = .established) ∧
    ((art97AtsFacilityFeesModel.expected used ufee sfee std).2 = .negated ↔ std = .negated) := by
  simp [art97AtsFacilityFeesModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

end CnLaw.Semantics.Economic.CivilAviation.FlightSupportAndNavigation
