import CnLaw.Semantics.Administrative.MaritimeTraffic.Common

/-!
# 《中华人民共和国海上交通安全法》第三章（海上交通条件和航行保障）

覆盖《中华人民共和国海上交通安全法》（`cn_04_005`，2021年4月29日修订，2021年9月1日起施行）
第18至32条全部15条实质规则，包括海上交通资源规划、六类功能区划定与军事禁航区决策分工、海洋/海岸工程防撞与专用航标、
海上交通支持服务系统保护、无线电管理与岸基转接、助航标志、障碍物报告、航行警告与通告、安全信息服务、强制与自愿引航、
引航员安全与船长不免责原则以及船舶港口保安等级。
-/

namespace CnLaw.Semantics.Administrative.MaritimeTrafficSafetyDisjoint.TrafficConditionsAndSupport

open CnLaw CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.Administrative.MaritimeTrafficSafetyDisjoint

/-! ## 第18条：海上交通资源规划与国土空间规划衔接 -/

/-- 第18条：海上交通资源统筹规划及与国土空间规划一致性要件。 -/
@[legal_model] structure Art18Facts where
  plannedByStateCouncilTransportDept : FactStatus
  promotesRationalAndEffectiveUse : FactStatus
  conformsToTerritorialSpatialPlan : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art18TrafficResourcePlanning : LegalModel (Art18Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 18) "1"
      "国务院交通运输主管部门统筹规划和管理海上交通资源，促进海上交通资源的合理开发和有效利用。")
    "海上交通资源规划须由国务院交通运输主管部门统筹组织、促进合理有效利用，且须符合国土空间规划。"
    "缺国土空间规划符合性即不符合第18条第2款强制衔接要求。"
    (supporting := [.related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 18) "2"
      "海上交通资源规划应当符合国土空间规划。")
      "第18条第2款国土空间规划符合性要求。"])
    (fun f => fsAnd3 f.plannedByStateCouncilTransportDept f.promotesRationalAndEffectiveUse
      f.conformsToTerritorialSpatialPlan)
    (externalFacts := ["规划编制主体、资源合理利用评估及与国土空间规划衔接核查事实"])

theorem art18_resource_planning_full_spec (f : Art18Facts) :
    (art18TrafficResourcePlanning.expected f = .established ↔
      f.plannedByStateCouncilTransportDept = .established ∧
      f.promotesRationalAndEffectiveUse = .established ∧
      f.conformsToTerritorialSpatialPlan = .established) ∧
    (art18TrafficResourcePlanning.expected f = .negated ↔
      f.plannedByStateCouncilTransportDept = .negated ∨
      f.promotesRationalAndEffectiveUse = .negated ∨
      f.conformsToTerritorialSpatialPlan = .negated) := by
  simp [art18TrafficResourcePlanning, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-! ## 第19条：六类海上交通功能区域划定、跨部门征求意见与军事禁航区分工 -/

/-- 第19条第1款明列的六类海上交通功能区域。 -/
@[legal_model, legal_non_action] inductive MaritimeFunctionalZone where
  | shipsRouteingArea
  | shipReportingArea
  | trafficControlArea
  | noNavigationZone
  | safetyOperationZone
  | offshoreAnchorage
  deriving DecidableEq, Repr

@[legal_model] def art19FunctionalZones : LegalModel (List MaritimeFunctionalZone) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 19) "1"
      "海事管理机构根据海域的自然状况、海上交通状况以及海上交通安全管理的需要，划定、调整并及时公布船舶定线区、船舶报告区、交通管制区、禁航区、安全作业区和港外锚地等海上交通功能区域。")
    "第19条第1款列举船舶定线区、船舶报告区、交通管制区、禁航区、安全作业区与港外锚地六类典型海上交通功能区域。"
    "对军用船舶行动可能造成影响时还须依第119条第2款事先征求有关军事机关意见。"
    [.shipsRouteingArea, .shipReportingArea, .trafficControlArea, .noNavigationZone, .safetyOperationZone, .offshoreAnchorage]

@[legal_model] def art19FunctionalZoneTerms : LegalModel.EnumerationMapping art19FunctionalZones :=
  art19FunctionalZones.mapAtoms [
    ("船舶定线区", .shipsRouteingArea),
    ("船舶报告区", .shipReportingArea),
    ("交通管制区", .trafficControlArea),
    ("禁航区", .noNavigationZone),
    ("安全作业区", .safetyOperationZone),
    ("港外锚地", .offshoreAnchorage)
  ]

/-- 第19条：功能区划定程序、三类跨部门必征意见及军事禁航区决策公布要件。 -/
@[legal_model] structure Art19Facts where
  zoneKind : MaritimeFunctionalZone
  affectsOtherSeaZonesOrActivities : FactStatus
  consultedFisheryEcoNaturalResources : FactStatus
  forMilitaryNeed : FactStatus
  decidedByMilitaryOrgan : FactStatus
  publishedByMaritimeAdmin : FactStatus
  deriving DecidableEq, Repr

/-- 第19条双输出：`(须征求渔业/生态/自然资源等部门意见, 划定调整程序合规)`。 -/
@[legal_model] structure Art19Outcome where
  interDeptConsultationRequired : FactStatus
  designationProcedureCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art19FunctionalZoneDesignation : LegalModel (Art19Facts → Art19Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 19) "2"
      "海事管理机构划定或者调整船舶定线区、港外锚地以及对其他海洋功能区域或者用海活动造成影响的安全作业区，应当征求渔业渔政、生态环境、自然资源等有关部门的意见。为了军事需要划定、调整禁航区的，由负责划定、调整禁航区的军事机关作出决定，海事管理机构予以公布。")
    "划定或调整船舶定线区、港外锚地或影响他类海洋功能区/用海活动的安全作业区须征求渔业渔政、生态环境、自然资源等部门意见；军事需要禁航区由军事机关决定、海事管理机构公布。"
    "非军事禁航区或一般报告区/管制区仍由海事管理机构及时公布。"
    (supporting := [.related art19FunctionalZones.reading.source "第19条第1款海事管理机构划定调整并及时公布六类功能区。"])
    (fun f =>
      let consultReq : FactStatus :=
        match f.zoneKind with
        | .shipsRouteingArea => .established
        | .offshoreAnchorage => .established
        | .safetyOperationZone => f.affectsOtherSeaZonesOrActivities
        | .shipReportingArea | .trafficControlArea | .noNavigationZone => .negated
      let militaryNoNav :=
        match f.zoneKind with
        | .noNavigationZone => f.forMilitaryNeed
        | _ => .negated
      let consultOk := consultReq.not.or f.consultedFisheryEcoNaturalResources
      let militaryOk := militaryNoNav.not.or f.decidedByMilitaryOrgan
      ⟨consultReq, fsAnd3 f.publishedByMaritimeAdmin consultOk militaryOk⟩)
    (externalFacts := ["功能区域类型、是否影响其他用海活动、是否征求三部门意见、是否军事需要及决定与公布事实"])

theorem art19_functional_zones_full_spec (f : Art19Facts) :
    ((art19FunctionalZoneDesignation.expected f).interDeptConsultationRequired = .established ↔
      f.zoneKind = .shipsRouteingArea ∨ f.zoneKind = .offshoreAnchorage ∨
      (f.zoneKind = .safetyOperationZone ∧ f.affectsOtherSeaZonesOrActivities = .established)) ∧
    ((art19FunctionalZoneDesignation.expected f).interDeptConsultationRequired = .negated ↔
      f.zoneKind = .shipReportingArea ∨ f.zoneKind = .trafficControlArea ∨
      f.zoneKind = .noNavigationZone ∨
      (f.zoneKind = .safetyOperationZone ∧ f.affectsOtherSeaZonesOrActivities = .negated)) ∧
    ((art19FunctionalZoneDesignation.expected f).designationProcedureCompliant = .established ↔
      f.publishedByMaritimeAdmin = .established ∧
      ((f.zoneKind = .shipReportingArea ∨ f.zoneKind = .trafficControlArea ∨
        f.zoneKind = .noNavigationZone ∨
        (f.zoneKind = .safetyOperationZone ∧ f.affectsOtherSeaZonesOrActivities = .negated)) ∨
       f.consultedFisheryEcoNaturalResources = .established) ∧
      ((f.zoneKind ≠ .noNavigationZone ∨ f.forMilitaryNeed = .negated) ∨
       f.decidedByMilitaryOrgan = .established)) ∧
    ((art19FunctionalZoneDesignation.expected f).designationProcedureCompliant = .negated ↔
      f.publishedByMaritimeAdmin = .negated ∨
      ((f.zoneKind = .shipsRouteingArea ∨ f.zoneKind = .offshoreAnchorage ∨
        (f.zoneKind = .safetyOperationZone ∧ f.affectsOtherSeaZonesOrActivities = .established)) ∧
       f.consultedFisheryEcoNaturalResources = .negated) ∨
      ((f.zoneKind = .noNavigationZone ∧ f.forMilitaryNeed = .established) ∧
       f.decidedByMilitaryOrgan = .negated)) := by
  cases hk : f.zoneKind <;>
    simp [art19FunctionalZoneDesignation, LegalModel.literal, hk, fsAnd3_est, fsAnd3_neg,
      fs_or_eq_established_iff, fs_or_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第20条：海洋工程与海岸工程防撞设施及专用航标 -/

/-- 第20条：影响海上交通安全的海洋/海岸工程防撞与专用航标义务要件。 -/
@[legal_model] structure Art20Facts where
  isMarineOrCoastalEngineering : FactStatus
  affectsMaritimeTrafficSafety : FactStatus
  equippedAntiCollisionFacilities : FactStatus
  installedDedicatedNavAids : FactStatus
  deriving DecidableEq, Repr

/-- 第20条双输出：`(触发防撞设施与专用航标配置义务, 已全面履行配置义务)`。 -/
@[legal_model] structure Art20Outcome where
  safeguardDutyTriggered : FactStatus
  safeguardDutyComplied : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art20EngineeringAntiCollision : LegalModel (Art20Facts → Art20Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 20) "1"
      "建设海洋工程、海岸工程影响海上交通安全的，应当根据情况配备防止船舶碰撞的设施、设备并设置专用航标。")
    "建设海洋工程或海岸工程影响海上交通安全时，应当配备防止船舶碰撞的设施设备并设置专用航标。"
    "未按规定配置之行政处罚见第100条第1项。"
    (fun f =>
      let trig := f.isMarineOrCoastalEngineering.and f.affectsMaritimeTrafficSafety
      ⟨trig, fsAnd3 trig f.equippedAntiCollisionFacilities f.installedDedicatedNavAids⟩)
    (externalFacts := ["是否属海洋/海岸工程建设、是否影响海上交通安全及防撞设施与专用航标配置事实"])

theorem art20_engineering_anticollision_full_spec (f : Art20Facts) :
    ((art20EngineeringAntiCollision.expected f).safeguardDutyTriggered = .established ↔
      f.isMarineOrCoastalEngineering = .established ∧ f.affectsMaritimeTrafficSafety = .established) ∧
    ((art20EngineeringAntiCollision.expected f).safeguardDutyTriggered = .negated ↔
      f.isMarineOrCoastalEngineering = .negated ∨ f.affectsMaritimeTrafficSafety = .negated) ∧
    ((art20EngineeringAntiCollision.expected f).safeguardDutyComplied = .established ↔
      f.isMarineOrCoastalEngineering = .established ∧ f.affectsMaritimeTrafficSafety = .established ∧
      f.equippedAntiCollisionFacilities = .established ∧ f.installedDedicatedNavAids = .established) ∧
    ((art20EngineeringAntiCollision.expected f).safeguardDutyComplied = .negated ↔
      f.isMarineOrCoastalEngineering = .negated ∨ f.affectsMaritimeTrafficSafety = .negated ∨
      f.equippedAntiCollisionFacilities = .negated ∨ f.installedDedicatedNavAids = .negated) := by
  simp [art20EngineeringAntiCollision, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    fs_and_eq_established_iff, fs_and_eq_negated_iff, and_assoc, or_assoc]

/-! ## 第21条：海上交通支持服务系统建设 -/

/-- 第21条明列的五类海上交通支持服务系统能力。 -/
@[legal_model, legal_non_action] inductive SupportServiceCapability where
  | positioning
  | navigation
  | timing
  | communication
  | remoteMonitoring
  deriving DecidableEq, Repr

@[legal_model] def art21SupportCapabilities : LegalModel (List SupportServiceCapability) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 21) "1"
      "国家建立完善船舶定位、导航、授时、通信和远程监测等海上交通支持服务系统，为船舶、海上设施提供信息服务。")
    "第21条列举定位、导航、授时、通信和远程监测五项海上交通支持服务系统功能。"
    "对系统的保护禁止与建设协商见第22条。"
    [.positioning, .navigation, .timing, .communication, .remoteMonitoring]

@[legal_model] def art21SupportCapabilityTerms : LegalModel.EnumerationMapping art21SupportCapabilities :=
  art21SupportCapabilities.mapAtoms [
    ("定位", .positioning),
    ("导航", .navigation),
    ("授时", .timing),
    ("通信", .communication),
    ("远程监测", .remoteMonitoring)
  ]

/-- 第21条：支持服务系统建立完善与信息服务提供要件。 -/
@[legal_model] structure Art21Facts where
  systemEstablishedAndImproved : FactStatus
  providesInfoToVesselsOrFacilities : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art21SupportServiceSystem : LegalModel (Art21Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 21) "1"
      "国家建立完善船舶定位、导航、授时、通信和远程监测等海上交通支持服务系统，为船舶、海上设施提供信息服务。")
    "海上交通支持服务系统履职须同时具备系统建立完善与面向船舶或海上设施提供信息服务两项要件。"
    "信息服务具体播发职责另见第29条。"
    (fun f => f.systemEstablishedAndImproved.and f.providesInfoToVesselsOrFacilities)
    (externalFacts := ["支持服务系统建设完善情况及对船舶与海上设施的信息服务提供事实"])

theorem art21_support_system_full_spec (f : Art21Facts) :
    (art21SupportServiceSystem.expected f = .established ↔
      f.systemEstablishedAndImproved = .established ∧
      f.providesInfoToVesselsOrFacilities = .established) ∧
    (art21SupportServiceSystem.expected f = .negated ↔
      f.systemEstablishedAndImproved = .negated ∨
      f.providesInfoToVesselsOrFacilities = .negated) := by
  simp [art21SupportServiceSystem, LegalModel.literal, fs_and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第22条：支持服务系统禁止损坏与建设使用协商义务 -/

/-- 第22条：禁止损坏妨碍效能及可能影响正常使用时的协商妥善安排要件。 -/
@[legal_model] structure Art22Facts where
  damagesSupportSystem : FactStatus
  impairsSystemEffectiveness : FactStatus
  constructionOrFacilityMayAffectNormalUse : FactStatus
  consultedSystemMgmtAndMadeProperArrangement : FactStatus
  deriving DecidableEq, Repr

/-- 第22条双输出：`(违反禁止损坏或妨碍效能禁令, 建设使用协商义务履行合规)`。 -/
@[legal_model] structure Art22Outcome where
  prohibitedInterferenceBreached : FactStatus
  consultationArrangementCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art22SupportSystemProtection : LegalModel (Art22Facts → Art22Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 22) "1"
      "任何单位、个人不得损坏海上交通支持服务系统或者妨碍其工作效能。建设建筑物、构筑物，使用设施设备可能影响海上交通支持服务系统正常使用的，建设单位、所有人或者使用人应当与相关海上交通支持服务系统的管理单位协商，作出妥善安排。")
    "第22条禁止损坏支持服务系统或妨碍其效能，并对可能影响系统正常使用的建设与设备使用设定与系统管理单位协商作出妥善安排之义务。"
    "损坏或妨碍系统工作效能的法律责任见第100条第2项。"
    (fun f =>
      ⟨f.damagesSupportSystem.or f.impairsSystemEffectiveness,
       f.constructionOrFacilityMayAffectNormalUse.not.or f.consultedSystemMgmtAndMadeProperArrangement⟩)
    (externalFacts := ["是否损坏系统或妨碍效能、是否可能影响正常使用及是否协商妥善安排"])

theorem art22_support_protection_full_spec (f : Art22Facts) :
    ((art22SupportSystemProtection.expected f).prohibitedInterferenceBreached = .established ↔
      f.damagesSupportSystem = .established ∨ f.impairsSystemEffectiveness = .established) ∧
    ((art22SupportSystemProtection.expected f).prohibitedInterferenceBreached = .negated ↔
      f.damagesSupportSystem = .negated ∧ f.impairsSystemEffectiveness = .negated) ∧
    ((art22SupportSystemProtection.expected f).consultationArrangementCompliant = .established ↔
      f.constructionOrFacilityMayAffectNormalUse = .negated ∨
      f.consultedSystemMgmtAndMadeProperArrangement = .established) ∧
    ((art22SupportSystemProtection.expected f).consultationArrangementCompliant = .negated ↔
      f.constructionOrFacilityMayAffectNormalUse = .established ∧
      f.consultedSystemMgmtAndMadeProperArrangement = .negated) := by
  simp [art22SupportSystemProtection, LegalModel.literal, fs_or_eq_established_iff,
    fs_or_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第23条：海上无线电布局、执照识别码核发与监测维护 -/

/-- 第23条：国务院交通运输主管部门海上无线电管理与协同维护电波秩序要件。 -/
@[legal_model] structure Art23Facts where
  ensuresLayoutCoverageAndSitePlanning : FactStatus
  issuesVesselRadioLicenseAndIdCode : FactStatus
  buildsAndMonitorsMaritimeRadioSignals : FactStatus
  jointlyWithNationalRadioAuthority : FactStatus
  deriving DecidableEq, Repr

/-- 第23条双输出：`(无线电设施布局规划与执照识别码核发履职, 会同国家无线电管理机构维护电波秩序履职)`。 -/
@[legal_model] structure Art23Outcome where
  layoutAndLicensingDutyMet : FactStatus
  monitoringAndOrderDutyMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art23MaritimeRadioAdministration : LegalModel (Art23Facts → Art23Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 23) "1"
      "国务院交通运输主管部门应当采取必要的措施，保障海上交通安全无线电通信设施的合理布局和有效覆盖，规划本系统（行业）海上无线电台（站）的建设布局和台址，核发船舶制式无线电台执照及电台识别码。")
    "第23条分别明确国务院交通运输主管部门负责海上无线电设施布局规划与船舶制式电台执照识别码核发，并组织无线电监测会同国家无线电管理机构维护海上电波秩序。"
    "渔业无线电监督管理另按第118条第3款由渔业渔政主管部门负责。"
    (supporting := [.related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 23) "2"
      "国务院交通运输主管部门组织本系统（行业）的海上无线电监测系统建设并对其无线电信号实施监测，会同国家无线电管理机构维护海上无线电波秩序。")
      "第23条第2款监测系统建设及会同国家无线电管理机构维护电波秩序。"])
    (fun f =>
      ⟨f.ensuresLayoutCoverageAndSitePlanning.and f.issuesVesselRadioLicenseAndIdCode,
       f.buildsAndMonitorsMaritimeRadioSignals.and f.jointlyWithNationalRadioAuthority⟩)
    (externalFacts := ["无线电布局规划、执照识别码核发、监测运行及与国家无线电管理机构协同事实"])

theorem art23_radio_admin_full_spec (f : Art23Facts) :
    ((art23MaritimeRadioAdministration.expected f).layoutAndLicensingDutyMet = .established ↔
      f.ensuresLayoutCoverageAndSitePlanning = .established ∧
      f.issuesVesselRadioLicenseAndIdCode = .established) ∧
    ((art23MaritimeRadioAdministration.expected f).layoutAndLicensingDutyMet = .negated ↔
      f.ensuresLayoutCoverageAndSitePlanning = .negated ∨
      f.issuesVesselRadioLicenseAndIdCode = .negated) ∧
    ((art23MaritimeRadioAdministration.expected f).monitoringAndOrderDutyMet = .established ↔
      f.buildsAndMonitorsMaritimeRadioSignals = .established ∧
      f.jointlyWithNationalRadioAuthority = .established) ∧
    ((art23MaritimeRadioAdministration.expected f).monitoringAndOrderDutyMet = .negated ↔
      f.buildsAndMonitorsMaritimeRadioSignals = .negated ∨
      f.jointlyWithNationalRadioAuthority = .negated) := by
  simp [art23MaritimeRadioAdministration, LegalModel.literal, fs_and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第24条：境内岸基转接、安全通信频道值守与识别码规范 -/

/-- 第24条：船舶岸基无线电转接、频道值守禁聊无关内容与识别码合规要件。 -/
@[legal_model] structure Art24Facts where
  needsShoreBasedRelayInPrcWaters : FactStatus
  relayedViaLawfulDomesticCoastOrSatGateway : FactStatus
  maintainsSafetyChannelWatchAndUnobstructed : FactStatus
  transmitsUnrelatedContentOnSafetyFreq : FactStatus
  violatesRadioIdCodeRulesAffectingSarId : FactStatus
  deriving DecidableEq, Repr

/-- 第24条三输出：`(境内岸基/卫星关口站转接合规, 频道值守且未交流无关内容合规, 违反电台识别码禁令影响搜救识别)`。 -/
@[legal_model] structure Art24Outcome where
  shoreRelayCompliant : FactStatus
  safetyChannelWatchCompliant : FactStatus
  radioIdCodeBreached : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art24RadioCommunicationRules : LegalModel (Art24Facts → Art24Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 24) "1"
      "船舶在中华人民共和国管辖海域内通信需要使用岸基无线电台（站）转接的，应当通过依法设置的境内海岸无线电台（站）或者卫星关口站进行转接。")
    "第24条三款依次要求境内岸基/卫星关口站转接、保持安全通信频道值守畅通且禁止交流无关内容、禁止违规使用无线电台识别码影响海上搜救身份识别。"
    "违反第2、3款行为之法律责任见第101条。"
    (supporting := [
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 24) "2"
        "承担无线电通信任务的船员和岸基无线电台（站）的工作人员应当遵守海上无线电通信规则，保持海上交通安全通信频道的值守和畅通，不得使用海上交通安全通信频率交流与海上交通安全无关的内容。")
        "第24条第2款频道值守与禁止占用交流无关内容。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 24) "3"
        "任何单位、个人不得违反国家有关规定使用无线电台识别码，影响海上搜救的身份识别。")
        "第24条第3款禁止违规使用无线电台识别码。"
    ])
    (fun f =>
      ⟨f.needsShoreBasedRelayInPrcWaters.not.or f.relayedViaLawfulDomesticCoastOrSatGateway,
       f.maintainsSafetyChannelWatchAndUnobstructed.and f.transmitsUnrelatedContentOnSafetyFreq.not,
       f.violatesRadioIdCodeRulesAffectingSarId⟩)
    (externalFacts := ["是否需岸基转接及转接站合法性、安全频道值守与内容、识别码使用合规事实"])

theorem art24_radio_rules_full_spec (f : Art24Facts) :
    ((art24RadioCommunicationRules.expected f).shoreRelayCompliant = .established ↔
      f.needsShoreBasedRelayInPrcWaters = .negated ∨
      f.relayedViaLawfulDomesticCoastOrSatGateway = .established) ∧
    ((art24RadioCommunicationRules.expected f).shoreRelayCompliant = .negated ↔
      f.needsShoreBasedRelayInPrcWaters = .established ∧
      f.relayedViaLawfulDomesticCoastOrSatGateway = .negated) ∧
    ((art24RadioCommunicationRules.expected f).safetyChannelWatchCompliant = .established ↔
      f.maintainsSafetyChannelWatchAndUnobstructed = .established ∧
      f.transmitsUnrelatedContentOnSafetyFreq = .negated) ∧
    ((art24RadioCommunicationRules.expected f).safetyChannelWatchCompliant = .negated ↔
      f.maintainsSafetyChannelWatchAndUnobstructed = .negated ∨
      f.transmitsUnrelatedContentOnSafetyFreq = .established) ∧
    ((art24RadioCommunicationRules.expected f).radioIdCodeBreached = .established ↔
      f.violatesRadioIdCodeRulesAffectingSarId = .established) ∧
    ((art24RadioCommunicationRules.expected f).radioIdCodeBreached = .negated ↔
      f.violatesRadioIdCodeRulesAffectingSarId = .negated) := by
  simp [art24RadioCommunicationRules, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第25条：天文、气象、海洋环境信息预报播发 -/

/-- 第25条：航海天文、世界时、海洋气象、海浪、海流、潮汐、冰情预报播发要件。 -/
@[legal_model] structure Art25Facts where
  isAstroMeteoOrMarineUnit : FactStatus
  timelyForecastsBroadcastsAndProvidesInfo : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art25MarineEnvForecastDuty : LegalModel (Art25Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 25) "1"
      "天文、气象、海洋等有关单位应当及时预报、播发和提供航海天文、世界时、海洋气象、海浪、海流、潮汐、冰情等信息。")
    "天文、气象、海洋等有关单位应当及时预报、播发和提供法定航海环境信息。"
    "海事管理机构播发海上交通安全信息另见第29条。"
    (fun f => f.isAstroMeteoOrMarineUnit.and f.timelyForecastsBroadcastsAndProvidesInfo)
    (externalFacts := ["单位类别及航海天文气象水文信息及时预报播发提供事实"])

theorem art25_marine_forecast_full_spec (f : Art25Facts) :
    (art25MarineEnvForecastDuty.expected f = .established ↔
      f.isAstroMeteoOrMarineUnit = .established ∧ f.timelyForecastsBroadcastsAndProvidesInfo = .established) ∧
    (art25MarineEnvForecastDuty.expected f = .negated ↔
      f.isAstroMeteoOrMarineUnit = .negated ∨ f.timelyForecastsBroadcastsAndProvidesInfo = .negated) := by
  simp [art25MarineEnvForecastDuty, LegalModel.literal, fs_and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第26条：公用航标、专用航标同意、临时航标定点与维护恢复 -/

/-- 第26条：专用航标变动同意、临时航标定点与航标巡查维护及受损恢复要件。 -/
@[legal_model] structure Art26Facts where
  altersDedicatedNavAid : FactStatus
  approvedByMaritimeAdmin : FactStatus
  setsTemporaryNavAid : FactStatus
  matchesMaritimeAdminDesignatedPoint : FactStatus
  navAidDisplacedDamagedOrLost : FactStatus
  timelyRestoredByMaintainerOrOwner : FactStatus
  meetsStandardsAndRegularlyMaintained : FactStatus
  deriving DecidableEq, Repr

/-- 第26条三输出：`(专用航标设置变动合规, 临时航标设置合规, 维护保养与位移损毁恢复合规)`。 -/
@[legal_model] structure Art26Outcome where
  dedicatedNavAidCompliant : FactStatus
  temporaryNavAidCompliant : FactStatus
  maintenanceAndRestorationCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art26NavigationalAidsRegime : LegalModel (Art26Facts → Art26Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 26) "1"
      "国务院交通运输主管部门统一布局、建设和管理公用航标。海洋工程、海岸工程的建设单位、所有人或者经营人需要设置、撤除专用航标，移动专用航标位置或者改变航标灯光、功率等的，应当报经海事管理机构同意。需要设置临时航标的，应当符合海事管理机构确定的航标设置点。")
    "第26条要求专用航标设置撤除移位改变灯光功率须经海事管理机构同意、临时航标须符合海事管理机构确定设置点、航标建设维护须符合强制标准技术规范且发生位移损坏灭失时及时恢复。"
    "未经同意变动专用航标或临时航标不符设置点之责任见第100条第3项；自然资源部门用地用海用岛保障见第2款。"
    (supporting := [
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 26) "2"
        "自然资源主管部门依法保障航标设施和装置的用地、用海、用岛，并依法为其办理有关手续。")
        "第26条第2款自然资源部门用地用海用岛保障。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 26) "3"
        "航标的建设、维护、保养应当符合有关强制性标准和技术规范的要求。航标维护单位和专用航标的所有人应当对航标进行巡查和维护保养，保证航标处于良好适用状态。航标发生位移、损坏、灭失的，航标维护单位或者专用航标的所有人应当及时予以恢复。")
        "第26条第3款巡查维护保养与位移损毁灭失及时恢复义务。"
    ])
    (fun f =>
      ⟨f.altersDedicatedNavAid.not.or f.approvedByMaritimeAdmin,
       f.setsTemporaryNavAid.not.or f.matchesMaritimeAdminDesignatedPoint,
       f.meetsStandardsAndRegularlyMaintained.and
         (f.navAidDisplacedDamagedOrLost.not.or f.timelyRestoredByMaintainerOrOwner)⟩)
    (externalFacts := ["专用/临时航标变动事实、海事同意或定点情况、维护合规及损毁恢复事实"])

theorem art26_nav_aids_full_spec (f : Art26Facts) :
    ((art26NavigationalAidsRegime.expected f).dedicatedNavAidCompliant = .established ↔
      f.altersDedicatedNavAid = .negated ∨ f.approvedByMaritimeAdmin = .established) ∧
    ((art26NavigationalAidsRegime.expected f).dedicatedNavAidCompliant = .negated ↔
      f.altersDedicatedNavAid = .established ∧ f.approvedByMaritimeAdmin = .negated) ∧
    ((art26NavigationalAidsRegime.expected f).temporaryNavAidCompliant = .established ↔
      f.setsTemporaryNavAid = .negated ∨ f.matchesMaritimeAdminDesignatedPoint = .established) ∧
    ((art26NavigationalAidsRegime.expected f).temporaryNavAidCompliant = .negated ↔
      f.setsTemporaryNavAid = .established ∧ f.matchesMaritimeAdminDesignatedPoint = .negated) ∧
    ((art26NavigationalAidsRegime.expected f).maintenanceAndRestorationCompliant = .established ↔
      f.meetsStandardsAndRegularlyMaintained = .established ∧
      (f.navAidDisplacedDamagedOrLost = .negated ∨ f.timelyRestoredByMaintainerOrOwner = .established)) ∧
    ((art26NavigationalAidsRegime.expected f).maintenanceAndRestorationCompliant = .negated ↔
      f.meetsStandardsAndRegularlyMaintained = .negated ∨
      (f.navAidDisplacedDamagedOrLost = .established ∧ f.timelyRestoredByMaintainerOrOwner = .negated)) := by
  simp [art26NavigationalAidsRegime, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第27条：助航异常与碍航物立即报告及跨部门通报 -/

/-- 第27条：发现三类航行障碍异常情形的立即报告与海事管理机构通报要件。 -/
@[legal_model] structure Art27Facts where
  foundNavAidOrFacilityAbnormal : FactStatus
  foundSunkenFloatingStrandedObstruction : FactStatus
  foundOtherAbnormalObstruction : FactStatus
  involvesWaterwayAuthorityOrDedicatedAid : FactStatus
  deriving DecidableEq, Repr

/-- 第27条双输出：`(发现人须立即向海事管理机构报告, 海事管理机构须及时通报航道管理机构或专用航标所有人)`。 -/
@[legal_model] structure Art27Outcome where
  immediateReportDuty : FactStatus
  msaForwardNotificationDuty : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art27HazardReportingAndForwarding : LegalModel (Art27Facts → Art27Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 27) "1"
      "任何单位、个人发现下列情形之一的，应当立即向海事管理机构报告；涉及航道管理机构职责或者专用航标的，海事管理机构应当及时通报航道管理机构或者专用航标的所有人：")
    "任何单位或个人发现助航标志/设施位移损毁灭失、碍航物或其他妨碍安全异常情形之一，即负立即向海事管理机构报告义务；涉航道管理机构职责或专用航标时海事管理机构须及时通报。"
    "碍航物所有人/经营人/管理人自身的设标、报告与打捞清除义务另见第51条。"
    (supporting := [
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 27) "1.1" "（一）助航标志或者导航设施位移、损坏、灭失；") "第27条第1项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 27) "1.2" "（二）有妨碍海上交通安全的沉没物、漂浮物、搁浅物或者其他碍航物；") "第27条第2项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 27) "1.3" "（三）其他妨碍海上交通安全的异常情况。") "第27条第3项。"
    ])
    (fun f =>
      let anyHazard := fsOr3 f.foundNavAidOrFacilityAbnormal f.foundSunkenFloatingStrandedObstruction
        f.foundOtherAbnormalObstruction
      ⟨anyHazard, anyHazard.and f.involvesWaterwayAuthorityOrDedicatedAid⟩)
    (externalFacts := ["是否发现三类法定异常或碍航情形及是否涉及航道管理机构或专用航标"])

theorem art27_hazard_reporting_full_spec (f : Art27Facts) :
    ((art27HazardReportingAndForwarding.expected f).immediateReportDuty = .established ↔
      f.foundNavAidOrFacilityAbnormal = .established ∨
      f.foundSunkenFloatingStrandedObstruction = .established ∨
      f.foundOtherAbnormalObstruction = .established) ∧
    ((art27HazardReportingAndForwarding.expected f).immediateReportDuty = .negated ↔
      f.foundNavAidOrFacilityAbnormal = .negated ∧
      f.foundSunkenFloatingStrandedObstruction = .negated ∧
      f.foundOtherAbnormalObstruction = .negated) ∧
    ((art27HazardReportingAndForwarding.expected f).msaForwardNotificationDuty = .established ↔
      (f.foundNavAidOrFacilityAbnormal = .established ∨
       f.foundSunkenFloatingStrandedObstruction = .established ∨
       f.foundOtherAbnormalObstruction = .established) ∧
      f.involvesWaterwayAuthorityOrDedicatedAid = .established) ∧
    ((art27HazardReportingAndForwarding.expected f).msaForwardNotificationDuty = .negated ↔
      (f.foundNavAidOrFacilityAbnormal = .negated ∧
       f.foundSunkenFloatingStrandedObstruction = .negated ∧
       f.foundOtherAbnormalObstruction = .negated) ∨
      f.involvesWaterwayAuthorityOrDedicatedAid = .negated) := by
  simp [art27HazardReportingAndForwarding, LegalModel.literal, fsOr3_est, fsOr3_neg,
    fs_and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第28条：航行警告与航行通告区分发布及通报海军航海保证部门 -/

/-- 第28条：紧迫危险发航行警告、其他影响发航行通告及向海军航海保证部门通报要件。 -/
@[legal_model] structure Art28Facts where
  isUrgentAndDangerous : FactStatus
  otherTrafficSafetyImpact : FactStatus
  shipsRouteingDesignatedOrAdjusted : FactStatus
  deriving DecidableEq, Repr

/-- 第28条三输出：`(应发布航行警告, 应发布航行通告, 应通报海军航海保证部门并提供资料)`。 -/
@[legal_model] structure Art28Outcome where
  navigationalWarningRequired : FactStatus
  navigationalNoticeRequired : FactStatus
  notifyNavyHydrographicDept : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art28NavWarningsAndNotices : LegalModel (Art28Facts → Art28Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 28) "1"
      "海事管理机构应当依据海上交通安全管理的需要，就具有紧迫性、危险性的情况发布航行警告，就其他影响海上交通安全的情况发布航行通告。")
    "第28条区分具有紧迫性、危险性情况（发布航行警告）与其他影响海上交通安全情况（发布航行通告），并要求将航行警告、航行通告及船舶定线区划定调整通报海军航海保证部门。"
    "船长开航前了解航行警告与航行通告的义务衔接第34条第1款。"
    (supporting := [.related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 28) "2"
      "海事管理机构应当将航行警告、航行通告，以及船舶定线区的划定、调整情况通报海军航海保证部门，并及时提供有关资料。")
      "第28条第2款向海军航海保证部门通报义务。"])
    (fun f =>
      let warn := f.isUrgentAndDangerous
      let notice := f.isUrgentAndDangerous.not.and f.otherTrafficSafetyImpact
      let notifyNavy := fsOr3 warn notice f.shipsRouteingDesignatedOrAdjusted
      ⟨warn, notice, notifyNavy⟩)
    (externalFacts := ["情形是否具紧迫危险性、是否属其他影响安全情形及是否涉船舶定线区划定调整"])

theorem art28_warnings_notices_full_spec (f : Art28Facts) :
    ((art28NavWarningsAndNotices.expected f).navigationalWarningRequired = .established ↔
      f.isUrgentAndDangerous = .established) ∧
    ((art28NavWarningsAndNotices.expected f).navigationalWarningRequired = .negated ↔
      f.isUrgentAndDangerous = .negated) ∧
    ((art28NavWarningsAndNotices.expected f).navigationalNoticeRequired = .established ↔
      f.isUrgentAndDangerous = .negated ∧ f.otherTrafficSafetyImpact = .established) ∧
    ((art28NavWarningsAndNotices.expected f).navigationalNoticeRequired = .negated ↔
      f.isUrgentAndDangerous = .established ∨ f.otherTrafficSafetyImpact = .negated) ∧
    ((art28NavWarningsAndNotices.expected f).notifyNavyHydrographicDept = .established ↔
      f.isUrgentAndDangerous = .established ∨
      (f.isUrgentAndDangerous = .negated ∧ f.otherTrafficSafetyImpact = .established) ∨
      f.shipsRouteingDesignatedOrAdjusted = .established) ∧
    ((art28NavWarningsAndNotices.expected f).notifyNavyHydrographicDept = .negated ↔
      f.isUrgentAndDangerous = .negated ∧
      (f.isUrgentAndDangerous = .established ∨ f.otherTrafficSafetyImpact = .negated) ∧
      f.shipsRouteingDesignatedOrAdjusted = .negated) := by
  simp [art28NavWarningsAndNotices, LegalModel.literal, fsOr3_est, fsOr3_neg,
    fs_and_eq_established_iff, fs_and_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第29条：海上交通安全信息播发与重点水域依申请安全信息服务 -/

/-- 第29条：一般播发义务与定线区/交通管制区/通航密集区依申请安全信息服务要件。 -/
@[legal_model] structure Art29Facts where
  hasSafetyInfoToBroadcast : FactStatus
  inRouteingControlOrDenseArea : FactStatus
  requestedSafetyInfoService : FactStatus
  deriving DecidableEq, Repr

/-- 第29条双输出：`(应及时播发海上交通安全信息, 应根据请求提供相应安全信息服务)`。 -/
@[legal_model] structure Art29Outcome where
  timelyBroadcastDuty : FactStatus
  onRequestInfoServiceDuty : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art29SafetyInfoService : LegalModel (Art29Facts → Art29Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 29) "1"
      "海事管理机构应当及时向船舶、海上设施播发海上交通安全信息。")
    "第29条第1款确立一般海上交通安全信息及时播发义务；第2款对定线区、交通管制区或通航船舶密集区域内船舶、海上设施依请求提供相应安全信息服务。"
    "未在三类重点区域或未提出请求时不触发第2款依申请服务义务。"
    (supporting := [.related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 29) "2"
      "船舶、海上设施在定线区、交通管制区或者通航船舶密集的区域航行、停泊、作业时，海事管理机构应当根据其请求提供相应的安全信息服务。")
      "第29条第2款三类重点水域依请求安全信息服务。"])
    (fun f =>
      ⟨f.hasSafetyInfoToBroadcast, f.inRouteingControlOrDenseArea.and f.requestedSafetyInfoService⟩)
    (externalFacts := ["是否存在待播发安全信息、船舶设施是否位于三类重点区域及是否提出请求"])

theorem art29_safety_info_full_spec (f : Art29Facts) :
    ((art29SafetyInfoService.expected f).timelyBroadcastDuty = .established ↔
      f.hasSafetyInfoToBroadcast = .established) ∧
    ((art29SafetyInfoService.expected f).timelyBroadcastDuty = .negated ↔
      f.hasSafetyInfoToBroadcast = .negated) ∧
    ((art29SafetyInfoService.expected f).onRequestInfoServiceDuty = .established ↔
      f.inRouteingControlOrDenseArea = .established ∧ f.requestedSafetyInfoService = .established) ∧
    ((art29SafetyInfoService.expected f).onRequestInfoServiceDuty = .negated ↔
      f.inRouteingControlOrDenseArea = .negated ∨ f.requestedSafetyInfoService = .negated) := by
  simp [art29SafetyInfoService, LegalModel.literal, fs_and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第30条：四类强制引航（含外籍船国务院批准免除但书）与自愿申请引航 -/

/-- 第30条：引航区内强制引航四类船舶及免除但书、自愿引航服务要件。 -/
@[legal_model] structure Art30Facts where
  inPilotageZoneOperating : FactStatus
  isForeignFlagVessel : FactStatus
  exemptedByTransportDeptWithStateCouncilApproval : FactStatus
  isNuclearRadioactiveOrVlcc : FactStatus
  isHazardousBulkLpgOrChemicalVessel : FactStatus
  isNearChannelDimensionLimitVessel : FactStatus
  voluntarilyAppliedForPilotage : FactStatus
  deriving DecidableEq, Repr

/-- 第30条双输出：`(须强制申请引航, 引航机构负提供引航服务义务)`。 -/
@[legal_model] structure Art30Outcome where
  mandatoryPilotageRequired : FactStatus
  pilotOrgMustProvideService : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art30PilotageMandateAndVoluntary : LegalModel (Art30Facts → Art30Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 30) "1"
      "下列船舶在国务院交通运输主管部门划定的引航区内航行、停泊或者移泊的，应当向引航机构申请引航：")
    "引航区内航行、停泊或移泊的未获免除外国籍船舶、核动力/载运放射性物质/超大型油轮、危及港口安全之散装液化气/危险化学品船或尺度接近航道限值船舶须强制引航；船舶自愿申请引航的引航机构亦应当提供服务。"
    "未依法申请引航之行政处罚见第102条第1款。"
    (supporting := [
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 30) "1.1"
        "（一）外国籍船舶，但国务院交通运输主管部门经报国务院批准后规定可以免除的除外；") "第30条第1款第1项及免除但书。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 30) "1.2"
        "（二）核动力船舶、载运放射性物质的船舶、超大型油轮；") "第30条第1款第2项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 30) "1.3"
        "（三）可能危及港口安全的散装液化气船、散装危险化学品船；") "第30条第1款第3项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 30) "1.4"
        "（四）长、宽、高接近相应航道通航条件限值的船舶。") "第30条第1款第4项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 30) "3"
        "船舶自愿申请引航的，引航机构应当提供引航服务。") "第30条第3款自愿引航保障。"
    ])
    (fun f =>
      let foreignNonExempt := f.isForeignFlagVessel.and f.exemptedByTransportDeptWithStateCouncilApproval.not
      let anyCat := fsOr4 foreignNonExempt f.isNuclearRadioactiveOrVlcc
        f.isHazardousBulkLpgOrChemicalVessel f.isNearChannelDimensionLimitVessel
      let mand := f.inPilotageZoneOperating.and anyCat
      ⟨mand, mand.or f.voluntarilyAppliedForPilotage⟩)
    (externalFacts := ["是否处于引航区、船籍与国务院批准免除状态、特殊船型/尺度标准及是否自愿申请"])

theorem art30_pilotage_full_spec (f : Art30Facts) :
    ((art30PilotageMandateAndVoluntary.expected f).mandatoryPilotageRequired = .established ↔
      f.inPilotageZoneOperating = .established ∧
      ((f.isForeignFlagVessel = .established ∧
        f.exemptedByTransportDeptWithStateCouncilApproval = .negated) ∨
       f.isNuclearRadioactiveOrVlcc = .established ∨
       f.isHazardousBulkLpgOrChemicalVessel = .established ∨
       f.isNearChannelDimensionLimitVessel = .established)) ∧
    ((art30PilotageMandateAndVoluntary.expected f).mandatoryPilotageRequired = .negated ↔
      f.inPilotageZoneOperating = .negated ∨
      ((f.isForeignFlagVessel = .negated ∨
        f.exemptedByTransportDeptWithStateCouncilApproval = .established) ∧
       f.isNuclearRadioactiveOrVlcc = .negated ∧
       f.isHazardousBulkLpgOrChemicalVessel = .negated ∧
       f.isNearChannelDimensionLimitVessel = .negated)) ∧
    ((art30PilotageMandateAndVoluntary.expected f).pilotOrgMustProvideService = .established ↔
      (f.inPilotageZoneOperating = .established ∧
       ((f.isForeignFlagVessel = .established ∧
         f.exemptedByTransportDeptWithStateCouncilApproval = .negated) ∨
        f.isNuclearRadioactiveOrVlcc = .established ∨
        f.isHazardousBulkLpgOrChemicalVessel = .established ∨
        f.isNearChannelDimensionLimitVessel = .established)) ∨
      f.voluntarilyAppliedForPilotage = .established) ∧
    ((art30PilotageMandateAndVoluntary.expected f).pilotOrgMustProvideService = .negated ↔
      (f.inPilotageZoneOperating = .negated ∨
       ((f.isForeignFlagVessel = .negated ∨
         f.exemptedByTransportDeptWithStateCouncilApproval = .established) ∧
        f.isNuclearRadioactiveOrVlcc = .negated ∧
        f.isHazardousBulkLpgOrChemicalVessel = .negated ∧
        f.isNearChannelDimensionLimitVessel = .negated)) ∧
      f.voluntarilyAppliedForPilotage = .negated) := by
  simp [art30PilotageMandateAndVoluntary, LegalModel.literal, fsOr4_est, fsOr4_neg,
    fs_and_eq_established_iff, fs_and_eq_negated_iff, fs_or_eq_established_iff,
    fs_or_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第31条：引航派遣、登离安全保障与船长指挥管理不免责原则 -/

/-- 第31条：引航派遣、登离装置安全及引航期间船长责任不解除要件。 -/
@[legal_model] structure Art31Facts where
  pilotOrgTimelyDispatchedQualifiedPilot : FactStatus
  pilotBoardedAtPrescribedWatersSafely : FactStatus
  vesselProvidedCompliantBoardingGearAndSafety : FactStatus
  underPilotage : FactStatus
  deriving DecidableEq, Repr

/-- 第31条双输出：`(引航作业双向安全合规, 船长指挥和管理船舶责任依然存续)`。 -/
@[legal_model] structure Art31Outcome where
  pilotageExecutionCompliant : FactStatus
  masterCommandResponsibilityRetained : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art31PilotageExecutionAndMasterDuty : LegalModel (Art31Facts → Art31Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 31) "3"
      "引航员引领船舶时，不解除船长指挥和管理船舶的责任。")
    "引航机构及时派遣适格引航员、引航员规定水域登离且安全谨慎执行、被引领船舶配备合格登离装置并保障引航员安全；引航员引领时恒不解除船长指挥和管理船舶的责任。"
    "引航机构派遣过失造成船舶损失及擅自提供引航服务之法律责任见第102条第2、3款。"
    (supporting := [
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 31) "1"
        "引航机构应当及时派遣具有相应能力、经验的引航员为船舶提供引航服务。") "第31条第1款及时派遣适格引航员。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 31) "2"
        "引航员应当根据引航机构的指派，在规定的水域登离被引领船舶，安全谨慎地执行船舶引航任务。被引领船舶应当配备符合规定的登离装置，并保障引航员在登离船舶及在船上引航期间的安全。")
        "第31条第2款规定水域登离与被引领船舶安全保障义务。"
    ])
    (fun f =>
      ⟨fsAnd3 f.pilotOrgTimelyDispatchedQualifiedPilot f.pilotBoardedAtPrescribedWatersSafely
         f.vesselProvidedCompliantBoardingGearAndSafety,
       f.underPilotage⟩)
    (externalFacts := ["引航派遣适格性、规定水域登离执行、船舶登离装置安全及是否处于引航状态"])

theorem art31_pilotage_execution_full_spec (f : Art31Facts) :
    ((art31PilotageExecutionAndMasterDuty.expected f).pilotageExecutionCompliant = .established ↔
      f.pilotOrgTimelyDispatchedQualifiedPilot = .established ∧
      f.pilotBoardedAtPrescribedWatersSafely = .established ∧
      f.vesselProvidedCompliantBoardingGearAndSafety = .established) ∧
    ((art31PilotageExecutionAndMasterDuty.expected f).pilotageExecutionCompliant = .negated ↔
      f.pilotOrgTimelyDispatchedQualifiedPilot = .negated ∨
      f.pilotBoardedAtPrescribedWatersSafely = .negated ∨
      f.vesselProvidedCompliantBoardingGearAndSafety = .negated) ∧
    ((art31PilotageExecutionAndMasterDuty.expected f).masterCommandResponsibilityRetained = .established ↔
      f.underPilotage = .established) ∧
    ((art31PilotageExecutionAndMasterDuty.expected f).masterCommandResponsibilityRetained = .negated ↔
      f.underPilotage = .negated) := by
  simp [art31PilotageExecutionAndMasterDuty, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-! ## 第32条：保安等级确定发布与船舶、海上设施、港口响应措施 -/

/-- 第32条：保安等级发布与相应保安措施落实要件。 -/
@[legal_model] structure Art32Facts where
  securityLevelPublishedByTransportDept : FactStatus
  isVesselFacilityOrPort : FactStatus
  implementedCorrespondingSecurityMeasures : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art32SecurityLevelResponse : LegalModel (Art32Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 32) "1"
      "国务院交通运输主管部门根据船舶、海上设施和港口面临的保安威胁情形，确定并及时发布保安等级。船舶、海上设施和港口应当根据保安等级采取相应的保安措施。")
    "国务院交通运输主管部门确定并发布保安等级后，船舶、海上设施和港口须采取与该保安等级相应的保安措施方属合规。"
    "中国籍国际航行船舶日常保安制度与演练见第12条。"
    (fun f => fsAnd3 f.securityLevelPublishedByTransportDept f.isVesselFacilityOrPort
      f.implementedCorrespondingSecurityMeasures)
    (externalFacts := ["保安等级发布状态、对象归属及相应保安措施落实事实"])

theorem art32_security_level_full_spec (f : Art32Facts) :
    (art32SecurityLevelResponse.expected f = .established ↔
      f.securityLevelPublishedByTransportDept = .established ∧
      f.isVesselFacilityOrPort = .established ∧
      f.implementedCorrespondingSecurityMeasures = .established) ∧
    (art32SecurityLevelResponse.expected f = .negated ↔
      f.securityLevelPublishedByTransportDept = .negated ∨
      f.isVesselFacilityOrPort = .negated ∨
      f.implementedCorrespondingSecurityMeasures = .negated) := by
  simp [art32SecurityLevelResponse, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

end CnLaw.Semantics.Administrative.MaritimeTrafficSafetyDisjoint.TrafficConditionsAndSupport
