import CnLaw.Semantics.Economic.CivilAviation.Part1Common

/-!
# 《中华人民共和国民用航空法》第四章第一节：民用机场一般规定（第 52–64 条）

本模块基于 2025 年 12 月 27 日修订通过、2026 年 7 月 1 日施行的《中华人民共和国民用航空法》（`cn_05_024`），
对第四章第一节民用机场一般规定全部 13 条（第 52–64 条）进行纯内核三态建模与全称双向性质证明：
- 第 52–55 条：民用机场定义、运输机场与通用机场二分、军民合用与临时起降场地特别适用、规划建设运行原则、国土空间规划与噪声禁限建区、新建扩建项目建设公告双渠道发布；
- 第 56–57 条：净空保护区域划定公布与七类禁止行为、电磁环境保护区域划定公布与五类禁止行为；
- 第 58–59 条：以项目建设公告发布时点为界分——公告前既有障碍物催告清除且**应当依法补偿或补救**，公告后违法新建种植设置障碍物行政决定催告**依法代履行**且**损失及代履行费用由违法者承担**；
- 第 60–64 条：运营人秩序安全义务、机场及周边无人机管制空域与探测反制设备按权限程序使用、机场时刻在容量范围内公开公平公正配置、使用费/服务费缴纳、废弃或改作他用报批手续。
-/

namespace CnLaw.Semantics.Economic.CivilAviation.CivilAirportsGeneral

open CnLaw CnLaw.LawSource CnLaw.Organization
open CnLaw.Semantics.Economic.CivilAviation.Part1Common

/-! ## 第五十二条至第五十五条：民用机场分类、国土空间规划与项目建设公告 -/

/-- 第五十二条第二款明列的民用机场两类基本分类。 -/
@[legal_model, legal_non_action] inductive Art52CivilAirportCategory where
  | transportAirport
  | generalAirport
  deriving DecidableEq, Repr

/-- 第五十二条第二款：民用机场分类范围模型。 -/
@[legal_model] def art52AirportCategoriesModel : LegalModel (List Art52CivilAirportCategory) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 52, "2"⟩
      "民用机场分为公共航空运输机场（以下简称运输机场）和通用航空机场（以下简称通用机场）。")
    "民用机场法定二分为运输机场（公共航空运输机场）和通用机场（通用航空机场）。"
    "军民合用机场另由国务院、中央军事委员会制定管理办法；临时起降场地按国家有关规定执行。"
    [.transportAirport, .generalAirport]

/-- 第五十二条第二款民用机场分类词项映射。 -/
@[legal_model] def art52AirportCategoriesMapping :
    LegalModel.EnumerationMapping art52AirportCategoriesModel :=
  art52AirportCategoriesModel.mapAtoms
    [("公共航空运输机场（以下简称运输机场）", .transportAirport),
     ("通用航空机场（以下简称通用机场）", .generalAirport)]

/-- 第五十二条第一至四款：民用机场界定与军民合用/临时起降场地分流。
返回（属于本法一般民用机场，适用国务院与中央军委军民合用管理办法，适用临时起降场地国家规定）。 -/
@[legal_model] def art52AirportScopeModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 52, "1"⟩
      "本法所称民用机场，是指供民用航空器起飞、降落、滑行、停放以及进行其他活动使用的划定区域，包括附属的建筑物、装置和设施。")
    "供民用航空器起降滑行停放等活动的划定区域及附属设施构成民用机场；军民合用机场与临时起降场地分别分流至特别管理办法及国家规定。"
    "三项输出清晰界分一般民用机场、军民合用机场与临时起降场地。"
    (fun designatedCivilOpsArea isJointMilitaryCivil isTemporaryLandingSite =>
      (designatedCivilOpsArea.and (isJointMilitaryCivil.not.and isTemporaryLandingSite.not),
       isJointMilitaryCivil,
       isTemporaryLandingSite))
    (supporting :=
      [.related art52AirportCategoriesModel.reading.source "第二款：运输机场与通用机场二分。",
       .related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 52, "3"⟩ "军民合用机场由国务院、中央军事委员会另行制定管理办法。")
        "第三款：军民合用机场由国务院、中央军委另定管理办法。",
       .related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 52, "4"⟩ "临时起降场地的使用和管理，按照国家有关规定执行。")
        "第四款：临时起降场地按国家有关规定执行。"])
    (externalFacts := ["是否供民用航空器起降滑行停放等划定区域及附属设施、是否军民合用机场、是否临时起降场地。"])

/-- 第五十二条：民用机场界定与特别场地分流三输出全称充要条件。 -/
theorem art52_airport_scope_iff (area joint temp : FactStatus) :
    ((art52AirportScopeModel.expected area joint temp).1 = .established ↔
      area = .established ∧ joint = .negated ∧ temp = .negated) ∧
    ((art52AirportScopeModel.expected area joint temp).1 = .negated ↔
      area = .negated ∨ joint = .established ∨ temp = .established) ∧
    ((art52AirportScopeModel.expected area joint temp).2.1 = .established ↔ joint = .established) ∧
    ((art52AirportScopeModel.expected area joint temp).2.1 = .negated ↔ joint = .negated) ∧
    ((art52AirportScopeModel.expected area joint temp).2.2 = .established ↔ temp = .established) ∧
    ((art52AirportScopeModel.expected area joint temp).2.2 = .negated ↔ temp = .negated) := by
  simp [art52AirportScopeModel, LegalModel.literal, and_est_iff, and_neg_iff,
    not_est_iff, not_neg_iff]

/-- 第五十三条：民用机场规划建设运行四项基本原则合规判定。 -/
@[legal_model] def art53AirportPrinciplesModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 53, "1"⟩
      "民用机场的规划、建设和运行应当统筹安排、合理布局，依法落实国防要求，提高安全水平和运行效率，促进民用航空发展与生态环境保护相协调。")
    "民用机场规划建设运行须同时满足统筹合理布局、依法落实国防要求、提升安全效率以及与生态环境保护协调四项原则。"
    "四要件并列合取。"
    (fun coordinatedLayout defenseRequirementsMet safetyAndEfficiency ecoCoordination =>
      coordinatedLayout.and (defenseRequirementsMet.and (safetyAndEfficiency.and ecoCoordination)))
    (externalFacts := ["是否统筹安排合理布局、是否依法落实国防要求、是否提高安全水平和运行效率、是否与生态环境保护协调。"])

/-- 第五十三条：规划建设运行四原则全称充要条件。 -/
theorem art53_airport_principles_iff (lay defReq eff eco : FactStatus) :
    (art53AirportPrinciplesModel.expected lay defReq eff eco = .established ↔
      lay = .established ∧ defReq = .established ∧ eff = .established ∧ eco = .established) ∧
    (art53AirportPrinciplesModel.expected lay defReq eff eco = .negated ↔
      lay = .negated ∨ defReq = .negated ∨ eff = .negated ∨ eco = .negated) := by
  simp [art53AirportPrinciplesModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第五十四条：县级以上地方政府国土空间规划统筹、周边规划控制与噪声禁限建区划定。 -/
@[legal_model] def art54SpatialPlanningAndNoiseZonesModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 54, "1"⟩
      "县级以上地方人民政府应当将本行政区域内民用机场场址和总体规划纳入本级国土空间规划统筹安排，并根据机场运行安全、国防要求以及生态环境保护的需要，依法对周边区域实行规划控制，依法划定噪声敏感建筑物禁止建设区域和限制建设区域。")
    "县级以上地方政府须将民用机场场址和总体规划纳入本级国土空间规划，对周边实行规划控制，并依法划定噪声敏感建筑物禁止建设区域和限制建设区域。"
    "四项法定空间管控义务须同步履行。"
    (fun includedInSpatialPlan surroundingPlanningControl noiseProhibitedZoneDesignated noiseRestrictedZoneDesignated =>
      includedInSpatialPlan.and
        (surroundingPlanningControl.and (noiseProhibitedZoneDesignated.and noiseRestrictedZoneDesignated)))
    (externalFacts := ["是否将场址和总体规划纳入国土空间规划、是否对周边实行规划控制、是否划定噪声敏感建筑物禁建区、是否划定限建区。"])

/-- 第五十四条：国土空间规划与噪声禁限建区全称充要条件。 -/
theorem art54_spatial_planning_and_noise_zones_iff (sp ctrl prohib restr : FactStatus) :
    (art54SpatialPlanningAndNoiseZonesModel.expected sp ctrl prohib restr = .established ↔
      sp = .established ∧ ctrl = .established ∧ prohib = .established ∧ restr = .established) ∧
    (art54SpatialPlanningAndNoiseZonesModel.expected sp ctrl prohib restr = .negated ↔
      sp = .negated ∨ ctrl = .negated ∨ prohib = .negated ∨ restr = .negated) := by
  simp [art54SpatialPlanningAndNoiseZonesModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第五十五条第一、二款：新建扩建民用机场项目建设公告主体与双渠道发布合规判定。 -/
@[legal_model] def art55ProjectAnnouncementModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 55, "1"⟩
      "新建、扩建民用机场，应当由民用机场所在地县级以上地方人民政府发布项目建设公告。")
    "新建、扩建民用机场须由所在地县级以上地方政府发布项目建设公告，且应当同时在当地主要媒体发布并在拟新建、扩建机场周围地区张贴。"
    "单靠媒体发布而未周围张贴，或反之，均不满足第二款双渠道公示要求。"
    (fun isNewOrExpanded issuedByCountyOrAboveGov publishedInLocalMainMedia postedAroundSite =>
      isNewOrExpanded.not.or
        (issuedByCountyOrAboveGov.and (publishedInLocalMainMedia.and postedAroundSite)))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 55, "2"⟩
        "前款规定的公告应当在当地主要媒体上发布，并在拟新建、扩建机场周围地区张贴。")
        "第二款：主要媒体发布与周围地区张贴双渠道公示。"])
    (externalFacts := ["是否新建或扩建民用机场、是否由所在地县级以上地方政府发布、是否在当地主要媒体发布、是否在拟建扩建机场周围张贴。"])

/-- 第五十五条：项目建设公告主体与双渠道公示全称充要条件。 -/
theorem art55_project_announcement_iff (ne gov med post : FactStatus) :
    (art55ProjectAnnouncementModel.expected ne gov med post = .established ↔
      ne = .negated ∨ (gov = .established ∧ med = .established ∧ post = .established)) ∧
    (art55ProjectAnnouncementModel.expected ne gov med post = .negated ↔
      ne = .established ∧ (gov = .negated ∨ med = .negated ∨ post = .negated)) := by
  simp [art55ProjectAnnouncementModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-! ## 第五十六条至第五十九条：净空保护区、电磁环境保护区与公告前后障碍物处置界分 -/

/-- 第五十六条第二款明列的七类妨碍民用机场净空保护禁止行为。 -/
@[legal_model, legal_non_action] inductive Art56ClearanceProhibitedAct where
  | firingRangeOrExplosivesDepot
  | structureViolatingClearance
  | lightsLasersSignsAffectingVisualAids
  | plantsAffectingFlightOrNavAids
  | birdsBalloonsOrAirborneObjects
  | massiveSmokeDustFlameExhaust
  | otherStatutorilyProhibitedAct
  deriving DecidableEq, Repr

/-- 第五十六条第二款：七类净空禁止行为范围模型。 -/
@[legal_model] def art56ProhibitedActsModel : LegalModel (List Art56ClearanceProhibitedAct) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 56, "2"⟩
      "禁止在依法划定的民用机场范围内和民用机场净空保护区域内从事下列妨碍民用机场净空保护的行为：\n\n（一）修建靶场、强烈爆炸物仓库等影响飞行安全的建筑物或者其他设施；\n\n（二）修建不符合机场净空要求的建筑物或者设施；\n\n（三）设置影响机场目视助航设施使用的灯光、激光、标志或者物体；\n\n（四）种植影响飞行安全或者影响机场助航设施使用的植物；\n\n（五）放飞影响飞行安全的鸟类，升放无人驾驶的自由气球、系留气球或者其他升空物体；\n\n（六）排放大量烟雾、粉尘、火焰、废气等影响飞行安全的物质；\n\n（七）法律、行政法规禁止的其他行为。")
    "完整列明依法划定的民用机场范围内和净空保护区域内禁止实施的七类妨碍净空保护行为。"
    "任一行为在划定区域内实施即构成违法。"
    [.firingRangeOrExplosivesDepot, .structureViolatingClearance,
     .lightsLasersSignsAffectingVisualAids, .plantsAffectingFlightOrNavAids,
     .birdsBalloonsOrAirborneObjects, .massiveSmokeDustFlameExhaust,
     .otherStatutorilyProhibitedAct]

/-- 第五十六条第二款七类净空禁止行为词项映射。 -/
@[legal_model] def art56ProhibitedActsMapping :
    LegalModel.EnumerationMapping art56ProhibitedActsModel :=
  art56ProhibitedActsModel.mapAtoms
    [("修建靶场、强烈爆炸物仓库等影响飞行安全的建筑物或者其他设施", .firingRangeOrExplosivesDepot),
     ("修建不符合机场净空要求的建筑物或者设施", .structureViolatingClearance),
     ("设置影响机场目视助航设施使用的灯光、激光、标志或者物体", .lightsLasersSignsAffectingVisualAids),
     ("种植影响飞行安全或者影响机场助航设施使用的植物", .plantsAffectingFlightOrNavAids),
     ("放飞影响飞行安全的鸟类，升放无人驾驶的自由气球、系留气球或者其他升空物体", .birdsBalloonsOrAirborneObjects),
     ("排放大量烟雾、粉尘、火焰、废气等影响飞行安全的物质", .massiveSmokeDustFlameExhaust),
     ("法律、行政法规禁止的其他行为", .otherStatutorilyProhibitedAct)]

/-- 第五十六条第一、二款：净空保护区域划定公布与七类行为合规判定。
返回（净空保护区域划定公布程序合规，行为不违反净空保护禁令）。 -/
@[legal_model] def art56ClearanceProtectionModel :
    LegalModel (FactStatus → FactStatus → FactStatus →
      (Art56ClearanceProhibitedAct → FactStatus) → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 56, "1"⟩
      "民用机场所在地有关地方人民政府应当会同地区民用航空管理机构，按照国家有关规定划定民用机场净空保护区域，并向社会公布。")
    "所在地有关地方政府须会同地区民航管理机构依法划定净空保护区域并向社会公布；在机场范围内及净空保护区域内禁止实施七类妨碍净空行为。"
    "区域外不触发本条第二款禁令，区域内任一禁止行为成立即否定合规。"
    (fun jointlyDesignatedByGovAndRegionalCaac publiclyAnnounced withinAirportOrClearanceZone committedAct =>
      let anyForbidden := anyOf (art56ProhibitedActsModel.expected.map committedAct)
      (jointlyDesignatedByGovAndRegionalCaac.and publiclyAnnounced,
       withinAirportOrClearanceZone.not.or anyForbidden.not))
    (supporting :=
      [.related art56ProhibitedActsModel.reading.source "第二款：七类妨碍净空保护禁止行为。"])
    (externalFacts := ["是否由有关地方政府会同地区民航管理机构划定、是否向社会公布、行为地是否在机场或净空保护区内、是否实施七类禁止行为。"])

/-- 第五十六条：净空保护区划定公布与七类禁令双输出全称充要条件。 -/
theorem art56_clearance_protection_iff (desig pub inZone : FactStatus)
    (act : Art56ClearanceProhibitedAct → FactStatus) :
    ((art56ClearanceProtectionModel.expected desig pub inZone act).1 = .established ↔
      desig = .established ∧ pub = .established) ∧
    ((art56ClearanceProtectionModel.expected desig pub inZone act).1 = .negated ↔
      desig = .negated ∨ pub = .negated) ∧
    ((art56ClearanceProtectionModel.expected desig pub inZone act).2 = .established ↔
      inZone = .negated ∨
      (act .firingRangeOrExplosivesDepot = .negated ∧
       act .structureViolatingClearance = .negated ∧
       act .lightsLasersSignsAffectingVisualAids = .negated ∧
       act .plantsAffectingFlightOrNavAids = .negated ∧
       act .birdsBalloonsOrAirborneObjects = .negated ∧
       act .massiveSmokeDustFlameExhaust = .negated ∧
       act .otherStatutorilyProhibitedAct = .negated)) ∧
    ((art56ClearanceProtectionModel.expected desig pub inZone act).2 = .negated ↔
      inZone = .established ∧
      (act .firingRangeOrExplosivesDepot = .established ∨
       act .structureViolatingClearance = .established ∨
       act .lightsLasersSignsAffectingVisualAids = .established ∨
       act .plantsAffectingFlightOrNavAids = .established ∨
       act .birdsBalloonsOrAirborneObjects = .established ∨
       act .massiveSmokeDustFlameExhaust = .established ∨
       act .otherStatutorilyProhibitedAct = .established)) := by
  simp [art56ClearanceProtectionModel, art56ProhibitedActsModel, LegalModel.literal, anyOf,
    and_est_iff, and_neg_iff, or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第五十七条第二款明列的五类影响民用机场电磁环境禁止行为。 -/
@[legal_model, legal_non_action] inductive Art57ElectromagneticProhibitedAct where
  | unapprovedRadioStation
  | interferingEquipmentOrDevice
  | interferingRailwayPowerOrMetalFacility
  | earthworkAlteringTerrainForRadioPropagation
  | otherStatutorilyProhibitedAct
  deriving DecidableEq, Repr

/-- 第五十七条第二款：五类电磁环境禁止行为范围模型。 -/
@[legal_model] def art57ProhibitedActsModel : LegalModel (List Art57ElectromagneticProhibitedAct) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 57, "2"⟩
      "禁止在依法划定的民用机场电磁环境保护区域内从事下列影响民用机场电磁环境的行为：\n\n（一）未经批准设置、使用无线电台（站）；\n\n（二）设置、使用影响民用航空无线电台（站）使用的设备、仪器、装置；\n\n（三）修建、设置影响民用航空无线电台（站）使用的铁路、公路、堤坝、电力设施、架空金属线、金属堆积物等建筑物或者其他设施；\n\n（四）开展影响民用航空无线电信号传播的掘土、采砂、采石等改变地形地貌的活动；\n\n（五）法律、行政法规禁止的其他行为。")
    "完整列明依法划定的民用机场电磁环境保护区域内禁止实施的五类行为。"
    "任一禁止行为在电磁环境保护区内实施即构成违法。"
    [.unapprovedRadioStation, .interferingEquipmentOrDevice,
     .interferingRailwayPowerOrMetalFacility, .earthworkAlteringTerrainForRadioPropagation,
     .otherStatutorilyProhibitedAct]

/-- 第五十七条第二款五类电磁环境禁止行为词项映射。 -/
@[legal_model] def art57ProhibitedActsMapping :
    LegalModel.EnumerationMapping art57ProhibitedActsModel :=
  art57ProhibitedActsModel.mapAtoms
    [("未经批准设置、使用无线电台（站）", .unapprovedRadioStation),
     ("设置、使用影响民用航空无线电台（站）使用的设备、仪器、装置", .interferingEquipmentOrDevice),
     ("修建、设置影响民用航空无线电台（站）使用的铁路、公路、堤坝、电力设施、架空金属线、金属堆积物等建筑物或者其他设施", .interferingRailwayPowerOrMetalFacility),
     ("开展影响民用航空无线电信号传播的掘土、采砂、采石等改变地形地貌的活动", .earthworkAlteringTerrainForRadioPropagation),
     ("法律、行政法规禁止的其他行为", .otherStatutorilyProhibitedAct)]

/-- 第五十七条第一、二款：电磁环境保护区划定公布与五类行为合规判定。
返回（电磁环境保护区划定公布程序合规，行为不违反电磁环境保护禁令）。 -/
@[legal_model] def art57ElectromagneticProtectionModel :
    LegalModel (FactStatus → FactStatus → FactStatus →
      (Art57ElectromagneticProhibitedAct → FactStatus) → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 57, "1"⟩
      "民用机场所在地地方无线电管理机构应当会同地区民用航空管理机构，按照国家无线电管理的有关规定和标准划定民用机场电磁环境保护区域，并向社会公布。")
    "地方无线电管理机构须会同地区民航管理机构按国家无线电管理规定和标准划定电磁环境保护区并向社会公布；区内禁止实施五类影响电磁环境行为。"
    "两项输出分别核验划定公布程序与区内行为禁令。"
    (fun jointlyDesignatedByRadioAndRegionalCaac publiclyAnnounced withinEmZone committedAct =>
      let anyForbidden := anyOf (art57ProhibitedActsModel.expected.map committedAct)
      (jointlyDesignatedByRadioAndRegionalCaac.and publiclyAnnounced,
       withinEmZone.not.or anyForbidden.not))
    (supporting :=
      [.related art57ProhibitedActsModel.reading.source "第二款：五类影响电磁环境禁止行为。"])
    (externalFacts := ["是否由地方无线电管理机构会同地区民航管理机构划定、是否向社会公布、行为地是否在电磁环境保护区内、是否实施五类禁止行为。"])

/-- 第五十七条：电磁环境保护区划定公布与五类禁令双输出全称充要条件。 -/
theorem art57_electromagnetic_protection_iff (desig pub inZone : FactStatus)
    (act : Art57ElectromagneticProhibitedAct → FactStatus) :
    ((art57ElectromagneticProtectionModel.expected desig pub inZone act).1 = .established ↔
      desig = .established ∧ pub = .established) ∧
    ((art57ElectromagneticProtectionModel.expected desig pub inZone act).1 = .negated ↔
      desig = .negated ∨ pub = .negated) ∧
    ((art57ElectromagneticProtectionModel.expected desig pub inZone act).2 = .established ↔
      inZone = .negated ∨
      (act .unapprovedRadioStation = .negated ∧
       act .interferingEquipmentOrDevice = .negated ∧
       act .interferingRailwayPowerOrMetalFacility = .negated ∧
       act .earthworkAlteringTerrainForRadioPropagation = .negated ∧
       act .otherStatutorilyProhibitedAct = .negated)) ∧
    ((art57ElectromagneticProtectionModel.expected desig pub inZone act).2 = .negated ↔
      inZone = .established ∧
      (act .unapprovedRadioStation = .established ∨
       act .interferingEquipmentOrDevice = .established ∨
       act .interferingRailwayPowerOrMetalFacility = .established ∨
       act .earthworkAlteringTerrainForRadioPropagation = .established ∨
       act .otherStatutorilyProhibitedAct = .established)) := by
  simp [art57ElectromagneticProtectionModel, art57ProhibitedActsModel, LegalModel.literal, anyOf,
    and_est_iff, and_neg_iff, or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第五十八条：项目建设公告发布前既有障碍物的限期清除、催告强制清除与依法补偿/补救规则。
返回（应当限期清除，县级以上地方政府有权依法清除，应当依法给予补偿或补救措施）。 -/
@[legal_model] def art58PreAnnouncementObstacleModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 58, "1"⟩
      "民用机场项目建设公告发布前，在依法划定的民用机场范围内和民用机场净空保护区域、电磁环境保护区域内存在的可能影响飞行安全的建筑物、构筑物、树木、照明设施、无线电台（站）和其他障碍物体，应当在规定的期限内清除；当事人逾期未清除，经催告仍不清除的，由机场所在地县级以上地方人民政府依法予以清除。对由此造成的损失，应当依法给予补偿或者采取其他补救措施。")
    "公告发布前已存在且落入保护区内可能影响飞行安全的障碍物，应当限期清除；逾期未清除且经催告仍不清除的，由县级以上地方政府依法清除；由此造成损失的应当依法给予补偿或采取其他补救措施。"
    "与第五十九条公告后违法障碍物形成鲜明补偿/自担费用分水岭。"
    (fun existedBeforeAnnouncement inProtectedZonesAndMayAffectSafety
         overdueUncleaned urgedStillUncleaned lossCausedByClearance =>
      let dutyToClear := existedBeforeAnnouncement.and inProtectedZonesAndMayAffectSafety
      let govClearPower := dutyToClear.and (overdueUncleaned.and urgedStillUncleaned)
      let compensationDuty := dutyToClear.and lossCausedByClearance
      (dutyToClear, govClearPower, compensationDuty))
    (externalFacts := ["障碍物是否在项目建设公告发布前已存在、是否在划定机场/净空/电磁保护区内且可能影响飞行安全、是否逾期未清除、经催告是否仍不清除、清除是否造成损失。"])

/-- 第五十八条：公告前障碍物清除、催告强清与依法补偿三输出全称充要条件。 -/
theorem art58_pre_announcement_obstacle_iff (pre inZ over urge loss : FactStatus) :
    ((art58PreAnnouncementObstacleModel.expected pre inZ over urge loss).1 = .established ↔
      pre = .established ∧ inZ = .established) ∧
    ((art58PreAnnouncementObstacleModel.expected pre inZ over urge loss).1 = .negated ↔
      pre = .negated ∨ inZ = .negated) ∧
    ((art58PreAnnouncementObstacleModel.expected pre inZ over urge loss).2.1 = .established ↔
      pre = .established ∧ inZ = .established ∧ over = .established ∧ urge = .established) ∧
    ((art58PreAnnouncementObstacleModel.expected pre inZ over urge loss).2.1 = .negated ↔
      pre = .negated ∨ inZ = .negated ∨ over = .negated ∨ urge = .negated) ∧
    ((art58PreAnnouncementObstacleModel.expected pre inZ over urge loss).2.2 = .established ↔
      pre = .established ∧ inZ = .established ∧ loss = .established) ∧
    ((art58PreAnnouncementObstacleModel.expected pre inZ over urge loss).2.2 = .negated ↔
      pre = .negated ∨ inZ = .negated ∨ loss = .negated) := by
  simp [art58PreAnnouncementObstacleModel, LegalModel.literal, and_est_iff, and_neg_iff,
    and_assoc, or_assoc]

/-- 第五十九条：项目建设公告发布后违法新建种植设置障碍物的行政决定、催告代履行与违法者承担损失及费用规则。
返回（县级以上地方政府作出限期排除妨碍恢复原状行政决定，依法代履行条件成就，损失及代履行费用由违法者承担）。 -/
@[legal_model] def art59PostAnnouncementObstacleModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 59, "1"⟩
      "民用机场项目建设公告发布后，任何单位或者个人违反本法和有关法规的规定，在依法划定的民用机场范围内和民用机场净空保护区域、电磁环境保护区域内修建、种植或者设置可能影响飞行安全的障碍物体的，由机场所在地县级以上地方人民政府作出要求当事人在规定期限内履行排除妨碍、恢复原状等义务的行政决定，当事人逾期不履行，经催告仍不履行的，由机场所在地县级以上地方人民政府依法代履行。障碍物体造成的损失以及代履行的费用，由修建、种植或者设置该障碍物体的单位或者个人承担。")
    "公告发布后违法在保护区内修建、种植或设置可能影响飞行安全障碍物的，县级以上地方政府作出限期排除妨碍恢复原状决定；逾期且经催告仍不履行的依法代履行；障碍物造成的损失和代履行费用全部由违法单位或个人承担。"
    "与第五十八条公告前补偿机制严格对称互斥。"
    (fun builtAfterAnnouncement unlawfulInProtectedZonesAndMayAffectSafety
         adminOrderIssued overdueNonCompliance urgedStillNonCompliant =>
      let violation := builtAfterAnnouncement.and unlawfulInProtectedZonesAndMayAffectSafety
      let substitutePerf :=
        violation.and (adminOrderIssued.and (overdueNonCompliance.and urgedStillNonCompliant))
      let violatorBearsLossAndCost := violation
      (violation, substitutePerf, violatorBearsLossAndCost))
    (externalFacts := ["是否在公告发布后修建种植设置、是否违法且落入保护区可能影响飞行安全、是否已作出限期履行行政决定、是否逾期不履行、经催告是否仍不履行。"])

/-- 第五十九条：公告后违法障碍物行政决定、代履行与违法者担责三输出全称充要条件。 -/
theorem art59_post_announcement_obstacle_iff (post unl ord over urge : FactStatus) :
    ((art59PostAnnouncementObstacleModel.expected post unl ord over urge).1 = .established ↔
      post = .established ∧ unl = .established) ∧
    ((art59PostAnnouncementObstacleModel.expected post unl ord over urge).1 = .negated ↔
      post = .negated ∨ unl = .negated) ∧
    ((art59PostAnnouncementObstacleModel.expected post unl ord over urge).2.1 = .established ↔
      post = .established ∧ unl = .established ∧ ord = .established ∧
      over = .established ∧ urge = .established) ∧
    ((art59PostAnnouncementObstacleModel.expected post unl ord over urge).2.1 = .negated ↔
      post = .negated ∨ unl = .negated ∨ ord = .negated ∨
      over = .negated ∨ urge = .negated) ∧
    ((art59PostAnnouncementObstacleModel.expected post unl ord over urge).2.2 =
      (art59PostAnnouncementObstacleModel.expected post unl ord over urge).1) := by
  simp [art59PostAnnouncementObstacleModel, LegalModel.literal, and_est_iff, and_neg_iff,
    and_assoc, or_assoc]

/-! ## 第六十条至第六十四条：机场运营安全、无人机反制、时刻配置、收费与废弃报批 -/

/-- 第六十条：民用机场运营人设施设置与运营安全秩序保障合规判定。 -/
@[legal_model] def art60AirportOperatorSafetyModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 60, "1"⟩
      "民用机场运营人应当按照国务院民用航空主管部门的规定，设置必要设施、采取适当措施，维护民用机场运营秩序、保障民用机场运营安全。")
    "民用机场运营人须按民航主管部门规定设置必要设施并采取适当措施，以维护运营秩序与保障运营安全。"
    "三项合规要素并列合取。"
    (fun compliesCaacRules necessaryFacilitiesInstalled appropriateMeasuresTaken =>
      compliesCaacRules.and (necessaryFacilitiesInstalled.and appropriateMeasuresTaken))
    (externalFacts := ["是否按照国务院民航主管部门规定、是否设置必要设施、是否采取适当措施维护秩序与安全。"])

/-- 第六十条：机场运营人安全秩序义务全称充要条件。 -/
theorem art60_airport_operator_safety_iff (rules fac meas : FactStatus) :
    (art60AirportOperatorSafetyModel.expected rules fac meas = .established ↔
      rules = .established ∧ fac = .established ∧ meas = .established) ∧
    (art60AirportOperatorSafetyModel.expected rules fac meas = .negated ↔
      rules = .negated ∨ fac = .negated ∨ meas = .negated) := by
  simp [art60AirportOperatorSafetyModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第六十一条第一、二款：机场及周边无人机管制空域划定公布与探测反制设备合法使用判定。
返回（无人机管制空域划定公布合规，探测反制设备配备与权限程序使用合规）。 -/
@[legal_model] def art61AirportUavCountermeasuresModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 61, "1"⟩
      "国家在民用机场以及周边一定范围的区域依法划定无人驾驶航空器管制空域，并向社会公布。")
    "机场及周边须依法划定并公布无人机管制空域；机场须具备防范处置能力、依法配备探测反制设备，且仅能在有关机关监督指导下严格按规定权限和程序使用。"
    "两项输出区分空域划定公布与机场侧探测反制设备合法使用。"
    (fun uavControlZoneDesignated zonePubliclyAnnounced hasPreventionCapability
         detectionCounterEquipEquipped underAuthoritySupervision withinAuthorityAndProcedure =>
      (uavControlZoneDesignated.and zonePubliclyAnnounced,
       hasPreventionCapability.and
         (detectionCounterEquipEquipped.and (underAuthoritySupervision.and withinAuthorityAndProcedure))))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 61, "2"⟩
        "民用机场应当具备相应的对无人驾驶航空器的防范和处置能力，依法配备必要的探测、反制设备，在有关机关的监督和指导下严格按照规定的权限和程序使用。")
        "第二款：机场无人机防范处置能力与探测反制设备受监督按权限程序使用。"])
    (externalFacts := ["是否依法划定无人机管制空域、是否向社会公布、机场是否具备防范处置能力、是否依法配备必要探测反制设备、是否在有关机关监督指导下使用、是否严格按规定权限和程序使用。"])

/-- 第六十一条：机场无人机管制空域与反制设备合法使用双输出全称充要条件。 -/
theorem art61_airport_uav_countermeasures_iff (des pub cap eq sup proc : FactStatus) :
    ((art61AirportUavCountermeasuresModel.expected des pub cap eq sup proc).1 = .established ↔
      des = .established ∧ pub = .established) ∧
    ((art61AirportUavCountermeasuresModel.expected des pub cap eq sup proc).1 = .negated ↔
      des = .negated ∨ pub = .negated) ∧
    ((art61AirportUavCountermeasuresModel.expected des pub cap eq sup proc).2 = .established ↔
      cap = .established ∧ eq = .established ∧ sup = .established ∧ proc = .established) ∧
    ((art61AirportUavCountermeasuresModel.expected des pub cap eq sup proc).2 = .negated ↔
      cap = .negated ∨ eq = .negated ∨ sup = .negated ∨ proc = .negated) := by
  simp [art61AirportUavCountermeasuresModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第六十二条：民用机场时刻在机场容量范围内公开、公平、公正配置合规判定。
输入：（公开原则，公平原则，公正原则，已配置时刻数，机场核定容量上限）。 -/
@[legal_model] def art62AirportSlotAllocationModel :
    LegalModel (FactStatus → FactStatus → FactStatus → Option Nat → Option Nat → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 62, "1"⟩
      "民用航空器在民用机场运行的时刻应当按照公开、公平、公正的原则，在机场容量范围内协调配置。具体管理办法由国务院民用航空主管部门制定。")
    "机场时刻协调配置须同时遵守公开、公平、公正三原则，且配置时刻总量不得超过机场容量上限。"
    "已配置时刻数或机场容量上限任一未核定时保留 `.undetermined`。"
    (fun openPrinciple fairPrinciple impartialPrinciple allocatedSlots airportCapacity =>
      let withinCapacity :=
        match allocatedSlots, airportCapacity with
        | some alloc, some cap => FactStatus.ofBool (decide (alloc ≤ cap))
        | _, _ => .undetermined
      openPrinciple.and (fairPrinciple.and (impartialPrinciple.and withinCapacity)))
    (externalFacts := ["是否遵循公开、公平、公正原则、拟配置运行时刻数、机场核定容量上限。"])

/-- 第六十二条：机场时刻三原则与容量硬上界全称充要条件。 -/
theorem art62_airport_slot_allocation_iff (op fr imp : FactStatus) (alloc cap : Option Nat) :
    (art62AirportSlotAllocationModel.expected op fr imp alloc cap = .established ↔
      op = .established ∧ fr = .established ∧ imp = .established ∧
      ∃ a c, alloc = some a ∧ cap = some c ∧ a ≤ c) ∧
    (art62AirportSlotAllocationModel.expected op fr imp alloc cap = .negated ↔
      op = .negated ∨ fr = .negated ∨ imp = .negated ∨
      ∃ a c, alloc = some a ∧ cap = some c ∧ c < a) := by
  cases alloc with
  | none =>
    cases cap <;>
      simp [art62AirportSlotAllocationModel, LegalModel.literal, and_est_iff, and_neg_iff]
  | some a =>
    cases cap with
    | none =>
      simp [art62AirportSlotAllocationModel, LegalModel.literal, and_est_iff, and_neg_iff]
    | some c =>
      by_cases h : a ≤ c
      · have hlt : ¬ c < a := Nat.not_lt.mpr h
        simp [art62AirportSlotAllocationModel, LegalModel.literal, FactStatus.ofBool,
          and_est_iff, and_neg_iff, h, hlt]
      · have hlt : c < a := Nat.lt_of_not_ge h
        simp [art62AirportSlotAllocationModel, LegalModel.literal, FactStatus.ofBool,
          and_est_iff, and_neg_iff, h, hlt]

/-- 第六十三条：使用民用机场及其助航设施缴纳使用费、服务费及标准制定权合规判定。
返回（航空器缴费合规，收费标准制定主体适格）。 -/
@[legal_model] def art63AirportFeesModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 63, "1"⟩
      "民用航空器使用民用机场及其助航设施，应当缴纳使用费、服务费；使用费、服务费的收费标准，由国务院民用航空主管部门制定。")
    "民用航空器使用民用机场及助航设施须缴纳使用费和服务费，收费标准由国务院民用航空主管部门制定。"
    "未使用机场及助航设施不触发缴费义务。"
    (fun usedAirportOrNavAids paidUsageFee paidServiceFee standardSetByCaac =>
      (usedAirportOrNavAids.not.or (paidUsageFee.and paidServiceFee), standardSetByCaac))
    (externalFacts := ["是否使用民用机场及助航设施、是否缴纳使用费、是否缴纳服务费、收费标准是否由国务院民航主管部门制定。"])

/-- 第六十三条：机场使用费服务费与收费标准主体双输出全称充要条件。 -/
theorem art63_airport_fees_iff (used ufee sfee std : FactStatus) :
    ((art63AirportFeesModel.expected used ufee sfee std).1 = .established ↔
      used = .negated ∨ (ufee = .established ∧ sfee = .established)) ∧
    ((art63AirportFeesModel.expected used ufee sfee std).1 = .negated ↔
      used = .established ∧ (ufee = .negated ∨ sfee = .negated)) ∧
    ((art63AirportFeesModel.expected used ufee sfee std).2 = .established ↔ std = .established) ∧
    ((art63AirportFeesModel.expected used ufee sfee std).2 = .negated ↔ std = .negated) := by
  simp [art63AirportFeesModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第六十四条：民用机场废弃或改作他用报批合规判定。 -/
@[legal_model] def art64AirportAbandonmentOrConversionModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 64, "1"⟩ "民用机场废弃或者改作他用，应当按照国家有关规定办理报批手续。")
    "民用机场废弃或改作他用均须按照国家有关规定办理报批手续。"
    "两类变更情形任一发生即触发报批前置义务。"
    (fun abandoned convertedToOtherUse approvalCompleted =>
      (abandoned.or convertedToOtherUse).not.or approvalCompleted)
    (externalFacts := ["民用机场是否拟废弃、是否拟改作他用、是否按国家有关规定办结报批手续。"])

/-- 第六十四条：民用机场废弃或改作他用报批全称充要条件。 -/
theorem art64_airport_abandonment_or_conversion_iff (ab conv app : FactStatus) :
    (art64AirportAbandonmentOrConversionModel.expected ab conv app = .established ↔
      (ab = .negated ∧ conv = .negated) ∨ app = .established) ∧
    (art64AirportAbandonmentOrConversionModel.expected ab conv app = .negated ↔
      (ab = .established ∨ conv = .established) ∧ app = .negated) := by
  simp [art64AirportAbandonmentOrConversionModel, LegalModel.literal,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

end CnLaw.Semantics.Economic.CivilAviation.CivilAirportsGeneral
