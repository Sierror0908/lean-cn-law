import CnLaw.Semantics.Social.HazardousChemicals.Common

/-!
# 《中华人民共和国危险化学品安全法》第六章 运输安全（不含第 71 条：第 64–70、72–84 条）

本模块基于 2025 年 12 月 27 日通过、2026 年 5 月 1 日施行的《中华人民共和国危险化学品安全法》
（`cn_06_030`）官方原文，严格避开主分支已登记的第 71 条，对第六章其余全部 20 条（第 64–70、72–84 条）
进行纯内核三态建模、精确整分钟连续驾驶/休息时间与核定载质量边界验算及全称双向性质证明。

## 规则覆盖与关键边界
- 第 64–67 条：道路/水路危险货物运输双轨法规遵守；市场监管登记与道路/水路许可备案、持证承运独占、禁止车辆挂靠、专职安全管理人员与妥善处理按普通货物运输例外；六类运输从业人员资格认定与装卸/集装箱装箱现场指挥监控及装箱证明书；安全防护器材、槽罐封口与溢流泄压装置、六类人员应急处置熟悉度。
- 第 68–70、72 条：道路不得超载（精确同口径 `loadedMass ≤ ratedLoad`）、安全技术检验、警示标志不得遮挡拆除、卫星定位监控装置不得拆除关闭屏蔽篡改；押运员全程监控、精确连续驾驶时间硬限（日间 `≤ 240` 分钟、夜间 `≤ 120` 分钟、每次停车休息 `≥ 20` 分钟）及剧毒易制爆较长时间停车向当地公安机关报告；限制通行区域未经公安批准禁入；途中丢失被盗被抢流散泄漏立即警示采取措施报公安及公安向四部门通报。
- 第 73–81 条：海事安全运输条件确定及不明时技术评估海事确认；禁止内河封闭水域运输剧毒化学品及禁止内河水域运输国家禁止内河运输危化品；内河分类管理；适装证书、船舶应急预案器材、船舶污染损害责任保险/财务担保及随船副本；内河包装规范与单船限量；内河码头泊位饮用水取水口安全距离及验收合格投用；进出港报海事、装卸过驳报港口行政管理、过通航建筑物提前报运行单位转报交通；专用警示标志信号与依法申请引航；饮用水水源与自然保护地保护协调。
- 第 82–84 条：托运清单（电子或纸质）、说明书、包装标签、抑制剂稳定剂添加告知与装货人充装前查验；严禁普通货物夹带匿报谎报、严禁交寄及邮件快件夹带匿报谎报、严禁邮政快递企业收寄与执法开拆取样查验权；铁路航空运输专门法转致。
-/

namespace CnLaw.Semantics.Social.HazardousChemicals.TransportSafety

open CnLaw CnLaw.LawSource CnLaw.Organization
open CnLaw.Semantics.Social.HazardousChemicals.Common

/-! ## 第六十四条至第七十条、第七十二条：道路水路资质、装卸、车辆与连续驾驶硬限 -/

/-- 第六十四条：通过道路、水路运输按危险货物管理的危化品须遵守本法与道路水路危险货物运输安全规定。 -/
@[legal_model] def art64RoadWaterwayLawComplianceModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 64, "1"⟩
      "通过道路、水路运输按照危险货物管理的危险化学品，应当遵守本法和有关法律、行政法规、国务院交通运输主管部门关于危险货物道路、水路运输安全的规定。")
    "通过道路或水路运输按危险货物管理的危化品时，须同时遵守本法及有关道路、水路危险货物运输安全法律法规与国务院交通部门规定。"
    "非道路水路危险货物运输不触发本条规范。"
    (fun isRoadOrWaterwayDangerousGoods compliesThisLaw compliesTransportRegs =>
      isRoadOrWaterwayDangerousGoods.not.or (compliesThisLaw.and compliesTransportRegs))
    (externalFacts := ["是否通过道路或水路运输按危险货物管理的危化品、是否遵守本法、是否遵守道路水路危险货物运输安全规定。"])

/-- 第六十四条：道路水路危险货物运输合规全称充要条件。 -/
theorem art64_road_waterway_law_compliance_iff (rw c1 c2 : FactStatus) :
    (art64RoadWaterwayLawComplianceModel.expected rw c1 c2 = .established ↔
      rw = .negated ∨ (c1 = .established ∧ c2 = .established)) ∧
    (art64RoadWaterwayLawComplianceModel.expected rw c1 c2 = .negated ↔
      rw = .established ∧ (c1 = .negated ∨ c2 = .negated)) := by
  simp [art64RoadWaterwayLawComplianceModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第六十五条：道路水路承运许可备案、托运人择选持证承运人、严禁车辆挂靠经营、配备专职安全管理人员
及经妥善处理可按普通货物管理运输的例外。 -/
@[legal_model] structure CarrierLicensingFacts where
  treatedAsOrdinaryCargoException : FactStatus
  carrierSamrAndPermitOrFiling : FactStatus
  shipperEntrustedLicensedCarrier : FactStatus
  vehicleAffiliatedOperation : FactStatus
  hasFullTimeSafetyManager : FactStatus

/-- 第六十五条：若落入第 4 款经妥善处理按普通货物管理运输的例外，则按普通货物运输；
否则须同时满足承运人登记许可/备案、托运人委托持证企业、无挂靠经营且企业配备专职安全管理人员。 -/
@[legal_model] def art65CarrierLicensingAndNoAffiliationModel :
    LegalModel (CarrierLicensingFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 65, "2"⟩
      "通过道路、水路运输危险化学品，应当由依法取得相应许可或者办理备案手续的运输企业承运，其他单位和个人不得承运。托运人应当委托依法取得相应许可或者办理备案手续的运输企业承运，不得委托其他单位和个人承运。其他单位和个人的危险化学品运输车辆不得挂靠经营。")
    "除第 4 款经妥善处理可按普通货物运输外，道路水路运输须由持证/备案运输企业承运、托运人不得委托无证单位个人、严禁车辆挂靠经营，且企业须配备专职安全生产管理人员。"
    "输出二元组分别核验（1）承运与托运主体合法及反挂靠合规；（2）运输企业专职安全生产管理人员配备合规。"
    (fun f =>
      let transportOk := f.treatedAsOrdinaryCargoException.or
        (f.carrierSamrAndPermitOrFiling.and
          (f.shipperEntrustedLicensedCarrier.and f.vehicleAffiliatedOperation.not))
      let mgrOk := f.treatedAsOrdinaryCargoException.or f.hasFullTimeSafetyManager
      (transportOk, mgrOk))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 65, "1"⟩
        "从事危险化学品道路运输、水路运输的，应当向市场监督管理部门办理登记手续，并分别依照有关道路运输、水路运输的法律、行政法规的规定，取得危险货物道路运输许可、相应危险货物水路运输许可或者办理备案手续。")
        "第一款：市场监管登记与道路水路危险货物许可或备案。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 65, "3"⟩ "危险化学品道路运输企业、水路运输企业应当配备专职安全生产管理人员。")
        "第三款：配备专职安全生产管理人员。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 65, "4"⟩
        "经妥善处理后可以按照普通货物管理的危险化学品按照普通货物运输，具体办法由国务院交通运输主管部门制定。")
        "第四款：经妥善处理可按普通货物管理的危化品按普通货物运输例外。"])
    (externalFacts := ["是否属妥善处理后按普通货物运输例外、承运企业是否办结市场监管登记与运输许可/备案、托运人是否委托合法承运企业、是否存在车辆挂靠经营、是否配专职安全管理人员。"])

/-- 第六十五条：持证承运反挂靠与专职安全管理人员双输出全称充要条件。 -/
theorem art65_carrier_licensing_and_no_affiliation_iff (f : CarrierLicensingFacts) :
    ((art65CarrierLicensingAndNoAffiliationModel.expected f).1 = .established ↔
      f.treatedAsOrdinaryCargoException = .established ∨
      (f.carrierSamrAndPermitOrFiling = .established ∧
       f.shipperEntrustedLicensedCarrier = .established ∧
       f.vehicleAffiliatedOperation = .negated)) ∧
    ((art65CarrierLicensingAndNoAffiliationModel.expected f).1 = .negated ↔
      f.treatedAsOrdinaryCargoException = .negated ∧
      (f.carrierSamrAndPermitOrFiling = .negated ∨
       f.shipperEntrustedLicensedCarrier = .negated ∨
       f.vehicleAffiliatedOperation = .established)) ∧
    ((art65CarrierLicensingAndNoAffiliationModel.expected f).2 = .established ↔
      f.treatedAsOrdinaryCargoException = .established ∨ f.hasFullTimeSafetyManager = .established) ∧
    ((art65CarrierLicensingAndNoAffiliationModel.expected f).2 = .negated ↔
      f.treatedAsOrdinaryCargoException = .negated ∧ f.hasFullTimeSafetyManager = .negated) := by
  simp [art65CarrierLicensingAndNoAffiliationModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第六十六条：六类运输人员从业资格、装卸作业规程与现场指挥监控、水路集装箱装箱检查员指挥积载隔离及签署装箱证明书。 -/
@[legal_model] structure TransportQualificationAndLoadingFacts where
  sixRoleQualificationHeld : FactStatus
  loadingFollowsStdAndSupervised : FactStatus
  isWaterwayContainerPacking : FactStatus
  inspectorSupervisedAndStowageSegregated : FactStatus
  packingCertificateSigned : FactStatus

/-- 第六十六条：输出三元组核验（1）六类人员从业资格；（2）装卸作业规范与装卸管理人员现场指挥监控；
（3）水路集装箱装箱检查员指挥监控、积载隔离规范及签署装箱证明书。 -/
@[legal_model] def art66PersonnelQualAndLoadingModel :
    LegalModel (TransportQualificationAndLoadingFacts → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 66, "1"⟩
      "危险化学品道路运输企业、水路运输企业的驾驶人员、船员、装卸管理人员、押运人员、申报人员、集装箱装箱现场检查员应当经交通运输主管部门考核合格，取得从业资格。具体办法由国务院交通运输主管部门制定。")
    "驾驶人员、船员、装卸管理人员、押运人员、申报人员、集装箱装箱现场检查员须经交通部门考核取得从业资格；装卸作业须遵规并在装卸管理人员现场指挥或监控下进行；水路集装箱装箱须在现场检查员指挥或监控下符合积载隔离规范并签署装箱证明书。"
    "三项输出严格分离资质、一般装卸与水路集装箱装箱专项要求。"
    (fun f =>
      let containerOk := f.isWaterwayContainerPacking.not.or
        (f.inspectorSupervisedAndStowageSegregated.and f.packingCertificateSigned)
      (f.sixRoleQualificationHeld, f.loadingFollowsStdAndSupervised, containerOk))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 66, "2"⟩
        "危险化学品的装卸作业应当遵守安全作业标准、规程和制度，并在装卸管理人员的现场指挥或者监控下进行。水路运输危险化学品的集装箱装箱作业应当在集装箱装箱现场检查员的指挥或者监控下进行，并符合积载、隔离的规范和要求；装箱作业完毕后，集装箱装箱现场检查员应当签署装箱证明书。")
        "第二款：装卸作业指挥监控与水路集装箱装箱积载隔离及签署装箱证明书。"])
    (externalFacts := ["六类岗位从业人员是否考核取证、装卸是否合规并受现场指挥监控、是否属水路集装箱装箱、是否受检查员监控且符合积载隔离并签署装箱证明书。"])

/-- 第六十六条：六类人员资格、装卸监督及水路集装箱装箱三输出全称充要条件。 -/
theorem art66_personnel_qual_and_loading_iff (f : TransportQualificationAndLoadingFacts) :
    let r := art66PersonnelQualAndLoadingModel.expected f
    (r.1 = .established ↔ f.sixRoleQualificationHeld = .established) ∧
    (r.1 = .negated ↔ f.sixRoleQualificationHeld = .negated) ∧
    (r.2.1 = .established ↔ f.loadingFollowsStdAndSupervised = .established) ∧
    (r.2.1 = .negated ↔ f.loadingFollowsStdAndSupervised = .negated) ∧
    (r.2.2 = .established ↔
      f.isWaterwayContainerPacking = .negated ∨
      (f.inspectorSupervisedAndStowageSegregated = .established ∧
       f.packingCertificateSigned = .established)) ∧
    (r.2.2 = .negated ↔
      f.isWaterwayContainerPacking = .established ∧
      (f.inspectorSupervisedAndStowageSegregated = .negated ∨
       f.packingCertificateSigned = .negated)) := by
  simp [art66PersonnelQualAndLoadingModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第六十七条：运输安全防护与应急器材、槽罐容器严密封口与溢流泄压装置、六类人员熟悉危险特性与应急处置。 -/
@[legal_model] def art67TransportProtectionAndTankModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 67, "2"⟩
      "用于运输危险化学品的槽罐以及其他容器应当封口严密，能够防止危险化学品在运输过程中因温度、湿度或者压力的变化发生渗漏、洒漏；槽罐以及其他容器的溢流和泄压装置应当设置准确、启闭灵活。")
    "运输危化品须采取安全防护措施并配备应急救援器材物资、保证槽罐容器封口严密且溢流泄压装置准确灵活、确保六类人员熟悉危险特性及应急处置方法。"
    "三款要求合取判定运输防护与容器人员完备性。"
    (fun protectiveMeasuresAndGear tankSealedAndValvesAccurate crewFamiliarWithHazardsAndEmergency =>
      protectiveMeasuresAndGear.and (tankSealedAndValvesAccurate.and crewFamiliarWithHazardsAndEmergency))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 67, "1"⟩
        "运输危险化学品，应当根据危险化学品的危险特性采取相应的安全防护措施，并配备必要的防护用品和应急救援器材、装备、设备和物资。")
        "第一款：针对危险特性采取安全防护措施并配备应急救援器材物资。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 67, "3"⟩
        "运输危险化学品，驾驶人员、船员、装卸管理人员、押运人员、申报人员、集装箱装箱现场检查员应当熟悉所运输的危险化学品的危险特性及其包装物、容器的使用要求，掌握出现危险情况时的应急处置方法。")
        "第三款：六类人员熟悉危险特性、包装容器使用要求与应急处置方法。"])
    (externalFacts := ["是否采取防护并配备应急物资、槽罐容器是否封口严密且溢流泄压装置准确灵活、六类人员是否熟悉特性及应急处置。"])

/-- 第六十七条：防护器材、槽罐封口阀件与人员熟悉度全称充要条件。 -/
theorem art67_transport_protection_and_tank_iff (p t c : FactStatus) :
    (art67TransportProtectionAndTankModel.expected p t c = .established ↔
      p = .established ∧ t = .established ∧ c = .established) ∧
    (art67TransportProtectionAndTankModel.expected p t c = .negated ↔
      p = .negated ∨ t = .negated ∨ c = .negated) := by
  simp [art67TransportProtectionAndTankModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第六十八条：道路运输核定载质量不超载（精确同口径 `loaded ≤ rated`）、车辆安全技术检验、
警示标志完好不遮挡、卫星定位监控装置正常运行且禁拆除关闭屏蔽篡改。 -/
@[legal_model] structure RoadVehicleComplianceFacts where
  /-- 同单位整数 `(实际装载质量, 车辆核定载质量)`；缺失或不可比传 `none`。 -/
  loadAndRatedMass : Option (Nat × Nat)
  vehicleStdAndPeriodicInspected : FactStatus
  warningSignVisibleAndIntact : FactStatus
  gpsInstalledWorkingAndUntampered : FactStatus

/-- 第六十八条：输出二元组（1）不超载精确核验；（2）车辆技术检验、警示标志及卫星定位反篡改合规。 -/
@[legal_model] def art68RoadVehicleComplianceModel :
    LegalModel (RoadVehicleComplianceFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 68, "1"⟩ "通过道路运输危险化学品，应当按照运输车辆的核定载质量装载危险化学品，不得超载。")
    "道路运输须严格不超载（实际装载质量不超过核定载质量），车辆符合国标安全技术条件并定期检验，悬挂喷涂国标警示标志且不得遮挡拆除，安装卫星定位监控装置并保证正常运行且不得拆除关闭屏蔽删除篡改数据。"
    "装质量与核定载质量采用精确整数对比较（`loaded ≤ rated`），缺失保留 `.undetermined`。"
    (fun f =>
      (pairLe f.loadAndRatedMass,
       f.vehicleStdAndPeriodicInspected.and
         (f.warningSignVisibleAndIntact.and f.gpsInstalledWorkingAndUntampered)))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 68, "2"⟩ "危险化学品运输车辆应当符合国家标准要求的安全技术条件，并按照国家有关规定定期进行安全技术检验。")
        "第二款：车辆安全技术条件与定期检验。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 68, "3"⟩ "危险化学品运输车辆应当悬挂或者喷涂符合国家标准要求的警示标志，不得遮挡、拆除。")
        "第三款：悬挂喷涂国标警示标志且不得遮挡拆除。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 68, "4"⟩
        "危险化学品运输车辆应当安装符合国家标准、行业标准要求的卫星定位监控装置并确保处于良好运行状态，不得拆除、关闭或者采取屏蔽信号等方式影响其正常运行，不得删除、篡改监控数据。")
        "第四款：卫星定位监控装置正常运行与严禁拆除屏蔽篡改数据。"])
    (externalFacts := ["同单位实际装载质量与核定载质量、车辆安全技术检验、警示标志状态、卫星定位监控装置运行与数据完整性。"])

/-- 第六十八条：道路装载限量与车检标志定位合规双输出全称充要条件。 -/
theorem art68_road_vehicle_compliance_iff (f : RoadVehicleComplianceFacts) :
    ((art68RoadVehicleComplianceModel.expected f).1 = .established ↔
      ∃ loaded rated, f.loadAndRatedMass = some (loaded, rated) ∧ loaded ≤ rated) ∧
    ((art68RoadVehicleComplianceModel.expected f).1 = .negated ↔
      ∃ loaded rated, f.loadAndRatedMass = some (loaded, rated) ∧ rated < loaded) ∧
    ((art68RoadVehicleComplianceModel.expected f).2 = .established ↔
      f.vehicleStdAndPeriodicInspected = .established ∧
      f.warningSignVisibleAndIntact = .established ∧
      f.gpsInstalledWorkingAndUntampered = .established) ∧
    ((art68RoadVehicleComplianceModel.expected f).2 = .negated ↔
      f.vehicleStdAndPeriodicInspected = .negated ∨
      f.warningSignVisibleAndIntact = .negated ∨
      f.gpsInstalledWorkingAndUntampered = .negated) := by
  simp [art68RoadVehicleComplianceModel, LegalModel.literal, and_est_iff, and_neg_iff,
    pairLe_est_iff, pairLe_neg_iff]

/-- 第六十九条：押运员配备与监控、企业实时监控纠违、驾驶人精确整分钟连续驾驶/休息时间硬限
（日间 `≤ 240` 分钟、夜间 `≤ 120` 分钟、每次停车休息 `≥ 20` 分钟）及途中停车防范与剧毒易制爆较长停车报公安。 -/
@[legal_model] structure RoadEscortAndDrivingFacts where
  escortEquippedAndMonitoring : FactStatus
  enterpriseRealtimeMonitoring : FactStatus
  isNighttime : Bool
  /-- 连续驾驶时长（精确整数分钟）；未知传 `none`。 -/
  continuousDrivingMinutes : Option Nat
  /-- 每次停车休息时长（精确整数分钟）；未知传 `none`。 -/
  restStopMinutes : Option Nat
  parkingStopped : FactStatus
  parkingSafetyMeasuresTaken : FactStatus
  isToxicOrPrecursorLongStop : FactStatus
  reportedStopToLocalPolice : FactStatus

/-- 第六十九条：输出三元组核验（1）押运配备及企业实时监控纠违；（2）驾驶人连续驾驶时间与停车休息时长精确整分钟合规；
（3）途中停车安全防范及剧毒/易制爆较长时间停车向当地公安机关报告合规。 -/
@[legal_model] def art69EscortAndDrivingLimitsModel :
    LegalModel (RoadEscortAndDrivingFacts → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 69, "2"⟩
      "危险化学品道路运输企业应当对运输车辆、驾驶人员的作业状态进行实时监控、管理，及时纠正超速行驶、疲劳驾驶、不按规定线路行驶等违法违规驾驶行为，实现安全监测、监控和预警。运输危险化学品车辆的驾驶人员应当严格遵守道路交通安全法律法规，日间连续驾驶时间不得超过四小时，夜间连续驾驶时间不得超过二小时，每次停车休息时间不少于二十分钟。")
    "道路运输须配备押运员监控、企业实时监控纠违；驾驶人日间连续驾驶不得超过 4 小时（240 分钟）、夜间不得超过 2 小时（120 分钟）、每次停车休息不少于 20 分钟；途中停车须采取防范措施，运输剧毒或易制爆需较长时间停车的须向当地公安机关报告。"
    "精确以整数分钟刻画 4 小时=240 分钟、2 小时=120 分钟与 20 分钟闭区间边界，缺测时保留 `.undetermined`。"
    (fun f =>
      let escortAndMon := f.escortEquippedAndMonitoring.and f.enterpriseRealtimeMonitoring
      let driveCap := if f.isNighttime then 120 else 240
      let drivingOk := (withinLimit driveCap f.continuousDrivingMinutes).and
        (atLeastLimit 20 f.restStopMinutes)
      let parkingOk := f.parkingStopped.not.or
        (f.parkingSafetyMeasuresTaken.and
          (f.isToxicOrPrecursorLongStop.not.or f.reportedStopToLocalPolice))
      (escortAndMon, drivingOk, parkingOk))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 69, "1"⟩
        "通过道路运输危险化学品，应当按照要求配备押运人员，并保证所运输的危险化学品处于押运人员的监控之下。具体办法由国务院交通运输主管部门会同有关部门制定。")
        "第一款：配备押运人员并保持全程监控。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 69, "3"⟩
        "运输危险化学品途中需要停车的，驾驶人员、押运人员应当采取相应的安全防范措施；运输剧毒化学品或者易制爆危险化学品因住宿或者发生影响正常运输的情况，需要较长时间停车的，还应当向当地公安机关报告。")
        "第三款：途中停车防范措施及剧毒易制爆较长时间停车向当地公安机关报告。"])
    (externalFacts := ["押运配备监控、企业实时监控纠违、是否夜间、连续驾驶分钟数、每次停车休息分钟数、途中是否停车及防范、是否剧毒/易制爆较长停车及报公安。"])

/-- 第六十九条：押运监控、精确日夜间连续驾驶/休息时长及途中停车报案三输出全称充要条件。 -/
theorem art69_escort_and_driving_limits_iff (f : RoadEscortAndDrivingFacts) :
    let r := art69EscortAndDrivingLimitsModel.expected f
    let cap := if f.isNighttime then 120 else 240
    (r.1 = .established ↔
      f.escortEquippedAndMonitoring = .established ∧ f.enterpriseRealtimeMonitoring = .established) ∧
    (r.1 = .negated ↔
      f.escortEquippedAndMonitoring = .negated ∨ f.enterpriseRealtimeMonitoring = .negated) ∧
    (r.2.1 = .established ↔
      (∃ d, f.continuousDrivingMinutes = some d ∧ d ≤ cap) ∧
      (∃ s, f.restStopMinutes = some s ∧ 20 ≤ s)) ∧
    (r.2.1 = .negated ↔
      (∃ d, f.continuousDrivingMinutes = some d ∧ cap < d) ∨
      (∃ s, f.restStopMinutes = some s ∧ s < 20)) ∧
    (r.2.2 = .established ↔
      f.parkingStopped = .negated ∨
      (f.parkingSafetyMeasuresTaken = .established ∧
       (f.isToxicOrPrecursorLongStop = .negated ∨ f.reportedStopToLocalPolice = .established))) ∧
    (r.2.2 = .negated ↔
      f.parkingStopped = .established ∧
      (f.parkingSafetyMeasuresTaken = .negated ∨
       (f.isToxicOrPrecursorLongStop = .established ∧ f.reportedStopToLocalPolice = .negated))) := by
  simp [art69EscortAndDrivingLimitsModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff,
    withinLimit_est_iff, withinLimit_neg_iff, atLeastLimit_est_iff, atLeastLimit_neg_iff]

/-- 第七十条：未经公安机关批准，危险化学品运输车辆不得进入限行区域；县级公安机关划定限行区并设明显标志。 -/
@[legal_model] def art70RestrictedZoneEntryModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 70, "1"⟩
      "未经公安机关批准，运输危险化学品的车辆不得进入危险化学品运输车辆限制通行的区域。危险化学品运输车辆限制通行的区域由县级人民政府公安机关划定或者会同有关部门划定，并设置明显的标志。")
    "进入危化品运输车辆限制通行区域须经公安机关批准；限行区域由县级公安机关划定或会同有关部门划定并设明显标志。"
    "输出二元组分别核验（1）车辆通行合规性；（2）限行区划定及设标合规性。"
    (fun enteredRestrictedZone policeApproved zoneDesignatedAndMarked =>
      (enteredRestrictedZone.not.or policeApproved, zoneDesignatedAndMarked))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 70, "2"⟩ "运输危险化学品的车辆进入危险化学品运输车辆限制通行区域许可管理按照国务院公安部门的规定执行。")
        "第二款：限行区域许可管理按国务院公安部门规定执行。"])
    (externalFacts := ["车辆是否进入限行区域、是否取得公安机关批准、限行区域是否经县级公安机关划定并设明显标志。"])

/-- 第七十条：限行区禁入许可与划定设标双输出全称充要条件。 -/
theorem art70_restricted_zone_entry_iff (ent app mk : FactStatus) :
    ((art70RestrictedZoneEntryModel.expected ent app mk).1 = .established ↔
      ent = .negated ∨ app = .established) ∧
    ((art70RestrictedZoneEntryModel.expected ent app mk).1 = .negated ↔
      ent = .established ∧ app = .negated) ∧
    ((art70RestrictedZoneEntryModel.expected ent app mk).2 = .established ↔ mk = .established) ∧
    ((art70RestrictedZoneEntryModel.expected ent app mk).2 = .negated ↔ mk = .negated) := by
  simp [art70RestrictedZoneEntryModel, LegalModel.literal,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第七十二条：剧毒、易制爆道路运输途中丢失被盗被抢流散泄漏时，驾驶人押运人立即警示防护并报当地公安，
公安机关立即向交通、应急、生态环境、卫健四部门通报。 -/
@[legal_model] def art72RoadIncidentResponseModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 72, "1"⟩
      "剧毒化学品、易制爆危险化学品在道路运输途中丢失、被盗、被抢或者出现流散、泄漏等情况的，驾驶人员、押运人员应当立即采取相应的警示措施和安全措施，并向当地公安机关报告。公安机关接到报告后，应当根据实际情况立即向交通运输、应急管理、生态环境、卫生健康部门通报。有关部门应当采取必要的应急处置措施。")
    "剧毒或易制爆危化品在道路运输途中发生丢失、被盗、被抢、流散或泄漏时，驾驶人与押运人须立即采取警示和安全措施并向当地公安报告，公安接报后立即向四部门通报并启动应急处置。"
    "两项输出分别核验（1）驾驶人押运人当场应急报案合规；（2）公安及有关部门跨部门通报处置合规。"
    (fun incidentOccurred crewWarnedAndSecured crewReportedPolice policeNotifiedFourDepts =>
      (incidentOccurred.not.or (crewWarnedAndSecured.and crewReportedPolice),
       (incidentOccurred.and crewReportedPolice).not.or policeNotifiedFourDepts))
    (externalFacts := ["是否发生剧毒/易制爆道路运输丢失被盗被抢流散泄漏、驾押人员是否立即警示防护并报当地公安、公安是否立即向交通/应急/生态/卫健四部门通报。"])

/-- 第七十二条：道路运输突发事件现场报案与跨部门通报双输出全称充要条件。 -/
theorem art72_road_incident_response_iff (inc ws rep notif : FactStatus) :
    ((art72RoadIncidentResponseModel.expected inc ws rep notif).1 = .established ↔
      inc = .negated ∨ (ws = .established ∧ rep = .established)) ∧
    ((art72RoadIncidentResponseModel.expected inc ws rep notif).1 = .negated ↔
      inc = .established ∧ (ws = .negated ∨ rep = .negated)) ∧
    ((art72RoadIncidentResponseModel.expected inc ws rep notif).2 = .established ↔
      inc = .negated ∨ rep = .negated ∨ notif = .established) ∧
    ((art72RoadIncidentResponseModel.expected inc ws rep notif).2 = .negated ↔
      inc = .established ∧ rep = .established ∧ notif = .negated) := by
  simp [art72RoadIncidentResponseModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff, and_assoc, or_assoc]

/-! ## 第七十三条至第八十一条：水路与内河危险化学品运输专章规则 -/

/-- 第七十三条：船舶安全运输条件不明确时，货物所有人或代理人须委托技术机构评估并经海事管理机构确认后方可交付船运。 -/
@[legal_model] def art73VesselSafetyConditionsModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 73, "2"⟩
      "拟交付船舶运输的化学品的安全运输条件不明确的，货物所有人或者代理人应当委托相关技术机构进行评估，明确相关安全运输条件并经海事管理机构确认后，方可交付船舶运输。")
    "拟交付船舶运输的化学品安全运输条件不明确时，未经技术机构评估明确并经海事管理机构确认的，不得交付船舶运输。"
    "条件已明确时直接满足前置条件；不明确时须叠加评估与海事确认。"
    (fun conditionsUnclear techEvaluated msaConfirmed =>
      conditionsUnclear.not.or (techEvaluated.and msaConfirmed))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 73, "1"⟩ "海事管理机构应当根据危险化学品的种类和危险特性，确定船舶运输危险化学品的安全运输条件。")
        "第一款：海事管理机构确定船舶运输危险化学品安全运输条件。"])
    (externalFacts := ["化学品安全运输条件是否不明确、是否委托技术机构评估明确、是否经海事管理机构确认。"])

/-- 第七十三条：船舶安全运输条件不明前置评估确认全称充要条件。 -/
theorem art73_vessel_safety_conditions_iff (unc eval conf : FactStatus) :
    (art73VesselSafetyConditionsModel.expected unc eval conf = .established ↔
      unc = .negated ∨ (eval = .established ∧ conf = .established)) ∧
    (art73VesselSafetyConditionsModel.expected unc eval conf = .negated ↔
      unc = .established ∧ (eval = .negated ∨ conf = .negated)) := by
  simp [art73VesselSafetyConditionsModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第七十四条：禁止通过内河封闭水域运输剧毒化学品，禁止通过内河水域运输国家规定禁止内河运输的危险化学品。 -/
@[legal_model] def art74InlandWaterwayProhibitionModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 74, "1"⟩ "禁止通过内河封闭水域运输剧毒化学品。")
    "第一款绝对禁止通过内河封闭水域运输剧毒化学品；第二款绝对禁止通过任何内河水域运输国家禁止通过内河运输目录内的危险化学品。"
    "两项输出分别刻画第一款内河封闭水域剧毒运输禁令违规与第二款国家禁止内河运输目录违规。"
    (fun inClosedInlandWaters isToxic inInlandWaters isStateBannedForInland =>
      (inClosedInlandWaters.and isToxic, inInlandWaters.and isStateBannedForInland))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 74, "2"⟩
        "禁止通过内河水域运输国家规定禁止通过内河运输的危险化学品。禁止通过内河运输的危险化学品的范围，由国务院交通运输主管部门会同生态环境、应急管理、工业和信息化部门，根据危险化学品的危险特性、危险化学品对人体和水环境的危害程度以及消除危害后果的难易程度等因素规定并公布。")
        "第二款：禁止通过内河水域运输国家禁止内河运输的危险化学品及其四部门目录机制。"])
    (externalFacts := ["是否通过内河封闭水域运输、是否属剧毒化学品、是否通过内河水域运输、是否列入国家禁止内河运输范围。"])

/-- 第七十四条：内河封闭水域剧毒禁运与禁止内河运输目录双输出全称充要条件。 -/
theorem art74_inland_waterway_prohibition_iff (cl tox inl ban : FactStatus) :
    ((art74InlandWaterwayProhibitionModel.expected cl tox inl ban).1 = .established ↔
      cl = .established ∧ tox = .established) ∧
    ((art74InlandWaterwayProhibitionModel.expected cl tox inl ban).1 = .negated ↔
      cl = .negated ∨ tox = .negated) ∧
    ((art74InlandWaterwayProhibitionModel.expected cl tox inl ban).2 = .established ↔
      inl = .established ∧ ban = .established) ∧
    ((art74InlandWaterwayProhibitionModel.expected cl tox inl ban).2 = .negated ↔
      inl = .negated ∨ ban = .negated) := by
  simp [art74InlandWaterwayProhibitionModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第七十五条：国务院交通运输主管部门对非第 74 条禁运的内河危化品运输实行分类管理并监督实施。 -/
@[legal_model] def art75InlandClassificationModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 75, "1"⟩
      "国务院交通运输主管部门应当根据危险化学品的危险特性，对通过内河运输本法第七十四条规定以外的危险化学品（以下简称通过内河运输危险化学品）实行分类管理，对各类危险化学品的运输方式、包装规范和安全防护措施等分别作出规定并监督实施。")
    "对非第 74 条禁止类的内河危化品运输，须遵循国务院交通运输主管部门按危险特性制定的分类运输方式、包装规范与安全防护措施。"
    "两项要素合取评估内河分类运输合规。"
    (fun notProhibitedUnderArt74 compliesClassifiedRules =>
      notProhibitedUnderArt74.and compliesClassifiedRules)
    (externalFacts := ["是否不属于第 74 条禁止内河运输品类、是否符合国务院交通运输主管部门分类运输方式包装规范与防护措施规定。"])

/-- 第七十五条：内河危化品分类管理合规全称充要条件。 -/
theorem art75_inland_classification_iff (np comp : FactStatus) :
    (art75InlandClassificationModel.expected np comp = .established ↔
      np = .established ∧ comp = .established) ∧
    (art75InlandClassificationModel.expected np comp = .negated ↔
      np = .negated ∨ comp = .negated) := by
  simp [art75InlandClassificationModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第七十六条：内河运输须使用取得危险货物适装证书的船舶、配齐船舶应急预案及器材物资，
并取得船舶污染损害责任保险证书或财务担保证明且副本随船携带。 -/
@[legal_model] def art76InlandVesselFitnessAndInsuranceModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 76, "1"⟩
      "通过内河运输危险化学品，应当使用依法取得危险货物适装证书的运输船舶。水路运输企业应当针对所运输的危险化学品的危险特性，制定运输船舶危险化学品事故应急救援预案，并为运输船舶配备充足、有效的应急救援器材、装备、设备和物资。")
    "通过内河运输危险化学品须使用持危险货物适装证书的船舶并配齐应急预案器材，且船舶所有人或经营人须取得污染损害责任保险证书或财务担保证明并随船携带副本。"
    "输出二元组分别核验（1）适装证书与船舶应急预案器材；（2）污染责任保险/财务担保及副本随船携带。"
    (fun holdsFitnessCert hasEmergencyPlanAndGear hasPollutionInsuranceOrGuarantee copyCarriedOnboard =>
      (holdsFitnessCert.and hasEmergencyPlanAndGear,
       hasPollutionInsuranceOrGuarantee.and copyCarriedOnboard))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 76, "2"⟩
        "通过内河运输危险化学品的船舶，其所有人或者经营人应当取得船舶污染损害责任保险证书或者财务担保证明。船舶污染损害责任保险证书或者财务担保证明的副本应当随船携带。")
        "第二款：船舶污染损害责任保险证书或财务担保证明及副本随船携带。"])
    (externalFacts := ["是否取得危险货物适装证书、是否制定船舶应急预案并配足有效应急器材、是否取得污染责任保险证书或财务担保证明、副本是否随船携带。"])

/-- 第七十六条：内河船舶适装应急与污染保险随船副本双输出全称充要条件。 -/
theorem art76_inland_vessel_fitness_and_insurance_iff (fit em ins cp : FactStatus) :
    ((art76InlandVesselFitnessAndInsuranceModel.expected fit em ins cp).1 = .established ↔
      fit = .established ∧ em = .established) ∧
    ((art76InlandVesselFitnessAndInsuranceModel.expected fit em ins cp).1 = .negated ↔
      fit = .negated ∨ em = .negated) ∧
    ((art76InlandVesselFitnessAndInsuranceModel.expected fit em ins cp).2 = .established ↔
      ins = .established ∧ cp = .established) ∧
    ((art76InlandVesselFitnessAndInsuranceModel.expected fit em ins cp).2 = .negated ↔
      ins = .negated ∨ cp = .negated) := by
  simp [art76InlandVesselFitnessAndInsuranceModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第七十七条：内河运输包装规范与单船运输危化品数量限制（同口径精确整数对 `actualQty ≤ singleVesselCap`）。 -/
@[legal_model] def art77InlandPackagingAndVesselCapModel :
    LegalModel (FactStatus → FactStatus → Option (Nat × Nat) → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 77, "1"⟩
      "通过内河运输危险化学品，危险化学品包装物的材质、型式、强度以及包装方法应当符合水路运输相关包装规范的要求。国务院交通运输主管部门对单船运输的危险化学品数量有限制性规定的，承运人应当按照规定安排运输数量。")
    "内河运输危化品包装须符合水路运输包装规范；存在国务院交通部门单船数量限制的，承运数量不得超过单船限额。"
    "单船数量比较采用精确整数对 `pairLe`，无单船限量规定时不触发超限。"
    (fun waterwayPkgCompliant hasSingleVesselLimit qtyAndCap =>
      waterwayPkgCompliant.and (hasSingleVesselLimit.not.or (pairLe qtyAndCap)))
    (externalFacts := ["包装是否符合水路运输包装规范、是否存在单船限量规定、同口径单船实际运输量与限量值。"])

/-- 第七十七条：内河包装与单船数量上限全称充要条件。 -/
theorem art77_inland_packaging_and_vessel_cap_iff
    (pkg lim : FactStatus) (qc : Option (Nat × Nat)) :
    (art77InlandPackagingAndVesselCapModel.expected pkg lim qc = .established ↔
      pkg = .established ∧
      (lim = .negated ∨ ∃ q cap, qc = some (q, cap) ∧ q ≤ cap)) ∧
    (art77InlandPackagingAndVesselCapModel.expected pkg lim qc = .negated ↔
      pkg = .negated ∨
      (lim = .established ∧ ∃ q cap, qc = some (q, cap) ∧ cap < q)) := by
  simp [art77InlandPackagingAndVesselCapModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff, pairLe_est_iff, pairLe_neg_iff]

/-- 第七十八条：内河危化品码头泊位安全规范、与饮用水取水口安全距离、应急预案器材及验收合格投用。 -/
@[legal_model] def art78InlandDockAndBerthModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 78, "1"⟩
      "用于危险化学品运输作业的内河码头、泊位应当符合国家有关安全规范，与饮用水取水口保持国家规定的安全距离。有关管理单位应当制定码头、泊位危险化学品事故应急预案，并为码头、泊位配备充足、有效的应急救援器材、装备、设备和物资。")
    "内河危化品码头泊位须符合安全规范、与饮用水取水口保持法定安全距离、配齐应急预案器材物资，且须经国家规定验收合格后方可投入使用。"
    "两项输出分别核验（1）码头泊位规范距离与应急预案器材；（2）验收合格投用前置门禁。"
    (fun safetyStdAndWaterIntakeDist emergencyPlanAndGear acceptancePassed putIntoUse =>
      (safetyStdAndWaterIntakeDist.and emergencyPlanAndGear,
       putIntoUse.not.or acceptancePassed))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 78, "2"⟩ "用于危险化学品运输作业的内河码头、泊位，按照国家有关规定验收合格后方可投入使用。")
        "第二款：验收合格后方可投入使用。"])
    (externalFacts := ["内河码头泊位是否合标并与饮用水取水口保持安全距离、是否配齐应急预案器材、是否验收合格、是否已投入使用。"])

/-- 第七十八条：内河码头泊位安全距离应急及验收投用双输出全称充要条件。 -/
theorem art78_inland_dock_and_berth_iff (sd em acc use : FactStatus) :
    ((art78InlandDockAndBerthModel.expected sd em acc use).1 = .established ↔
      sd = .established ∧ em = .established) ∧
    ((art78InlandDockAndBerthModel.expected sd em acc use).1 = .negated ↔
      sd = .negated ∨ em = .negated) ∧
    ((art78InlandDockAndBerthModel.expected sd em acc use).2 = .established ↔
      use = .negated ∨ acc = .established) ∧
    ((art78InlandDockAndBerthModel.expected sd em acc use).2 = .negated ↔
      use = .established ∧ acc = .negated) := by
  simp [art78InlandDockAndBerthModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第七十九条：内河危化品三类作业报告与审批分工（进出港报海事同意、装卸过驳报港口行政管理同意、
过通航建筑物提前报运行单位转报交通并接受管理）。 -/
@[legal_model] structure InlandPortReportingFacts where
  isPortEntryOrExit : FactStatus
  reportedAndApprovedByMsa : FactStatus
  isPortLoadingOrLightering : FactStatus
  reportedAndApprovedByPortAdmin : FactStatus
  passesNavigationStructure : FactStatus
  reportedAheadAndObeyedTransport : FactStatus

/-- 第七十九条：三项输出严格分离进出港海事报批、装卸过驳港口行政管理报批与过通航建筑物提前报告及服从交通管理。 -/
@[legal_model] def art79InlandPortReportingModel :
    LegalModel (InlandPortReportingFacts → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 79, "1"⟩
      "船舶载运危险化学品进出内河港口，应当依照法律、行政法规的规定向海事管理机构报告。海事管理机构接到报告后，应当在国务院交通运输主管部门规定的时间内作出是否同意的决定，通知报告人，同时通报港口行政管理部门。")
    "进出内河港口须报海事管理机构同意，港内微调装卸过驳须报港口行政管理部门同意，通过通航建筑物须符合安全要求提前报运行单位并接受交通运输主管部门管理。"
    "三类作业分别对应不同法定受理与监管部门，防止进出港与装卸过驳机关混用。"
    (fun f =>
      (f.isPortEntryOrExit.not.or f.reportedAndApprovedByMsa,
       f.isPortLoadingOrLightering.not.or f.reportedAndApprovedByPortAdmin,
       f.passesNavigationStructure.not.or f.reportedAheadAndObeyedTransport))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 79, "2"⟩
        "在内河港口内进行危险化学品的装卸、过驳作业，应当将危险化学品的名称、危险特性、包装和作业的时间、地点等事项报告港口行政管理部门。港口行政管理部门接到报告后，应当在国务院交通运输主管部门规定的时间内作出是否同意的决定，通知报告人，同时通报海事管理机构。")
        "第二款：港内装卸过驳向港口行政管理部门报告同意并通报海事。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 79, "3"⟩
        "载运危险化学品的船舶在内河航行，通过通航建筑物的，应当符合通航建筑物安全管理有关要求，并提前向通航建筑物运行单位报告。运行单位应当及时转报交通运输主管部门。载运危险化学品的船舶通过通航建筑物时，应当接受交通运输主管部门的管理。")
        "第三款：通过通航建筑物提前报告并接受交通运输主管部门管理。"])
    (externalFacts := ["是否进出内河港口及报海事同意、是否港内装卸过驳及报港口行政管理同意、是否通过通航建筑物及提前报告与服从交通管理。"])

/-- 第七十九条：内河进出港、装卸过驳与过通航建筑物三输出全称充要条件。 -/
theorem art79_inland_port_reporting_iff (f : InlandPortReportingFacts) :
    let r := art79InlandPortReportingModel.expected f
    (r.1 = .established ↔ f.isPortEntryOrExit = .negated ∨ f.reportedAndApprovedByMsa = .established) ∧
    (r.1 = .negated ↔ f.isPortEntryOrExit = .established ∧ f.reportedAndApprovedByMsa = .negated) ∧
    (r.2.1 = .established ↔ f.isPortLoadingOrLightering = .negated ∨ f.reportedAndApprovedByPortAdmin = .established) ∧
    (r.2.1 = .negated ↔ f.isPortLoadingOrLightering = .established ∧ f.reportedAndApprovedByPortAdmin = .negated) ∧
    (r.2.2 = .established ↔ f.passesNavigationStructure = .negated ∨ f.reportedAheadAndObeyedTransport = .established) ∧
    (r.2.2 = .negated ↔ f.passesNavigationStructure = .established ∧ f.reportedAheadAndObeyedTransport = .negated) := by
  simp [art79InlandPortReportingModel, LegalModel.literal,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第八十条：内河载运危化品船舶航行装卸停泊悬挂专用警示标志、显示专用信号，及依法需引航时申请引航。 -/
@[legal_model] def art80VesselSignalsAndPilotageModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 80, "1"⟩ "载运危险化学品的船舶在内河航行、装卸或者停泊，应当悬挂专用的警示标志，按照规定显示专用信号。")
    "内河载运危化品船舶须悬挂专用警示标志并按规定显示专用信号；依法需要引航的，必须申请引航。"
    "两项输出分别核验（1）专用标志与专用信号；（2）法定引航申请合规。"
    (fun specialSignDisplayed specialSignalShown pilotageRequired pilotageApplied =>
      (specialSignDisplayed.and specialSignalShown,
       pilotageRequired.not.or pilotageApplied))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 80, "2"⟩ "载运危险化学品的船舶在内河航行，依照法律、行政法规以及国务院交通运输主管部门的规定需要引航的，应当申请引航。")
        "第二款：依法需要引航的应当申请引航。"])
    (externalFacts := ["是否悬挂专用警示标志、是否按规定显示专用信号、依法是否需要引航、是否申请引航。"])

/-- 第八十条：船舶专用标志信号与引航申请双输出全称充要条件。 -/
theorem art80_vessel_signals_and_pilotage_iff (sg sn pr pa : FactStatus) :
    ((art80VesselSignalsAndPilotageModel.expected sg sn pr pa).1 = .established ↔
      sg = .established ∧ sn = .established) ∧
    ((art80VesselSignalsAndPilotageModel.expected sg sn pr pa).1 = .negated ↔
      sg = .negated ∨ sn = .negated) ∧
    ((art80VesselSignalsAndPilotageModel.expected sg sn pr pa).2 = .established ↔
      pr = .negated ∨ pa = .established) ∧
    ((art80VesselSignalsAndPilotageModel.expected sg sn pr pa).2 = .negated ↔
      pr = .established ∧ pa = .negated) := by
  simp [art80VesselSignalsAndPilotageModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第八十一条：内河载运危化品船舶遵守饮用水水源与自然保护地保护规定，及内河航道规划协调。 -/
@[legal_model] def art81WaterSourceAndReserveProtectionModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 81, "1"⟩
      "载运危险化学品的船舶在内河航行，应当遵守法律、行政法规和国家其他有关饮用水水源和自然保护地保护的规定。内河航道发展规划应当与依法经批准的饮用水水源保护区划定方案和自然保护地总体规划相协调。")
    "内河危化品航行须遵守饮用水水源与自然保护地保护规定，且内河航道发展规划须与水源保护区划定方案及自然保护地总体规划相协调。"
    "两项义务合取刻画生态红线航行与规划协调合规。"
    (fun vesselObeysProtectionRules waterwayPlanCoordinated =>
      vesselObeysProtectionRules.and waterwayPlanCoordinated)
    (externalFacts := ["船舶航行是否遵守饮用水水源和自然保护地保护规定、内河航道发展规划是否与保护区划定方案和自然保护地总体规划协调。"])

/-- 第八十一条：水源与自然保护地保护及航道规划协调全称充要条件。 -/
theorem art81_water_source_and_reserve_protection_iff (ob co : FactStatus) :
    (art81WaterSourceAndReserveProtectionModel.expected ob co = .established ↔
      ob = .established ∧ co = .established) ∧
    (art81WaterSourceAndReserveProtectionModel.expected ob co = .negated ↔
      ob = .negated ∨ co = .negated) := by
  simp [art81WaterSourceAndReserveProtectionModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-! ## 第八十二条至第八十四条：托运查验、反夹带反寄递与铁路航空转致 -/

/-- 第八十二条：托运人提交电子或纸质托运清单、说明书、妥善包装与标签随时可查、抑制剂稳定剂添加告知，
以及装货人充装装载前查验责任与标准作业。 -/
@[legal_model] structure ConsignmentAndLoaderFacts where
  consignmentListAndSdsSubmitted : FactStatus
  properPkgAndCheckableLabel : FactStatus
  requiresInhibitorOrStabilizer : FactStatus
  addedAndNotifiedCarrier : FactStatus
  loaderCheckedAndLoadedPerStd : FactStatus

/-- 第八十二条：输出二元组核验（1）托运人清单/说明书/包装标签及抑制剂稳定剂义务；（2）装货人充装前查验及标准作业义务。 -/
@[legal_model] def art82ConsignmentAndLoaderDutyModel :
    LegalModel (ConsignmentAndLoaderFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 82, "1"⟩
      "托运危险化学品，托运人应当向承运人提交电子或者纸质的危险货物托运清单，说明所托运的危险化学品的种类、数量、危险特性以及发生危险情况的应急处置措施，提供化学品安全技术说明书，并按照国家有关规定对所托运的危险化学品妥善包装，在危险化学品包装上粘贴、印刷或者拴挂与包装内危险化学品相符的化学品安全标签，并保证随时可查。")
    "托运人须提交电子或纸质托运清单及说明书、妥善包装并粘贴印刷拴挂随时可查的相符标签，需要添加抑制剂或稳定剂的须按规定添加并告知承运人；装货人充装装载前须履行查验责任并按标准作业。"
    "两项输出严格分离托运人责任与装货人充装前查验责任。"
    (fun f =>
      let shipperOk := f.consignmentListAndSdsSubmitted.and
        (f.properPkgAndCheckableLabel.and
          (f.requiresInhibitorOrStabilizer.not.or f.addedAndNotifiedCarrier))
      (shipperOk, f.loaderCheckedAndLoadedPerStd))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 82, "2"⟩ "运输危险化学品需要添加抑制剂或者稳定剂的，托运人应当按照规定添加，并将有关情况告知承运人。")
        "第二款：需要添加抑制剂或稳定剂的按规定添加并告知承运人。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 82, "3"⟩ "装货人应当在充装或者装载危险化学品前履行查验责任，并按照标准要求进行充装、装载作业。")
        "第三款：装货人充装或装载前查验与标准作业责任。"])
    (externalFacts := ["是否提交电子/纸质托运清单及说明书、包装与标签是否随时可查、是否需添加抑制剂/稳定剂及添加告知、装货人是否事前查验并按标准充装装载。"])

/-- 第八十二条：托运人全套单证包装稳定剂义务与装货人查验义务双输出全称充要条件。 -/
theorem art82_consignment_and_loader_duty_iff (f : ConsignmentAndLoaderFacts) :
    ((art82ConsignmentAndLoaderDutyModel.expected f).1 = .established ↔
      f.consignmentListAndSdsSubmitted = .established ∧
      f.properPkgAndCheckableLabel = .established ∧
      (f.requiresInhibitorOrStabilizer = .negated ∨ f.addedAndNotifiedCarrier = .established)) ∧
    ((art82ConsignmentAndLoaderDutyModel.expected f).1 = .negated ↔
      f.consignmentListAndSdsSubmitted = .negated ∨
      f.properPkgAndCheckableLabel = .negated ∨
      (f.requiresInhibitorOrStabilizer = .established ∧ f.addedAndNotifiedCarrier = .negated)) ∧
    ((art82ConsignmentAndLoaderDutyModel.expected f).2 = .established ↔
      f.loaderCheckedAndLoadedPerStd = .established) ∧
    ((art82ConsignmentAndLoaderDutyModel.expected f).2 = .negated ↔
      f.loaderCheckedAndLoadedPerStd = .negated) := by
  simp [art82ConsignmentAndLoaderDutyModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第八十三条：严禁普通货物夹带/匿报/谎报危化品托运、严禁交寄或在邮件快件中夹带匿报谎报危化品、
严禁邮政快递企业收寄危化品，及涉嫌违规定时交通/邮政部门依法开拆取样查验权。 -/
@[legal_model] def art83AntiConcealmentAndPostalBanModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 83, "2"⟩
      "任何单位和个人不得交寄危险化学品或者在邮件、快件内夹带危险化学品，不得将危险化学品匿报或者谎报为普通物品交寄。邮政企业、快递企业不得收寄危险化学品。")
    "严禁在普通货物托运中夹带、匿报、谎报危化品，严禁任何单位个人交寄或在邮件快件中夹带匿报谎报危化品及邮政快递企业收寄危化品；对涉嫌违反第 1、2 款的，交通或邮政部门有权依法开拆并取样检验。"
    "三输出分别刻画（1）第一款托运夹带匿报谎报违规；（2）第二款交寄或收寄危化品违规；（3）第三款涉嫌违法触发开拆取样查验权。"
    (fun freightConcealOrMisdeclare mailDepositOrConceal postalOrExpressAccepted suspectedP1OrP2 =>
      (freightConcealOrMisdeclare,
       mailDepositOrConceal.or postalOrExpressAccepted,
       suspectedP1OrP2))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 83, "1"⟩ "托运人不得在托运的普通货物中夹带危险化学品，不得将危险化学品匿报或者谎报为普通货物托运。")
        "第一款：禁止托运普通货物夹带匿报谎报危险化学品。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 83, "3"⟩ "对涉嫌违反本条第一款、第二款规定的，交通运输主管部门、邮政管理部门可以依法开拆，并通过取样检验等多种方式开展查验。")
        "第三款：交通与邮政部门依法开拆取样检验查验权。"])
    (externalFacts := ["是否托运夹带匿报谎报、是否交寄或邮件快件夹带匿报谎报、邮政快递企业是否收寄、是否涉嫌违反第 1 或第 2 款。"])

/-- 第八十三条：反夹带匿报、反寄递收寄及依法开拆查验三输出全称充要条件。 -/
theorem art83_anti_concealment_and_postal_ban_iff (fr ml acc susp : FactStatus) :
    let r := art83AntiConcealmentAndPostalBanModel.expected fr ml acc susp
    (r.1 = .established ↔ fr = .established) ∧
    (r.1 = .negated ↔ fr = .negated) ∧
    (r.2.1 = .established ↔ ml = .established ∨ acc = .established) ∧
    (r.2.1 = .negated ↔ ml = .negated ∧ acc = .negated) ∧
    (r.2.2 = .established ↔ susp = .established) ∧
    (r.2.2 = .negated ↔ susp = .negated) := by
  simp [art83AntiConcealmentAndPostalBanModel, LegalModel.literal, or_est_iff, or_neg_iff]

/-- 第八十四条：铁路、航空运输危险化学品安全管理转致有关铁路、航空运输法律法规规章。 -/
@[legal_model] def art84RailAndAirCrossReferenceModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 84, "1"⟩ "通过铁路、航空运输危险化学品的安全管理，依照有关铁路、航空运输的法律、行政法规、规章的规定执行。")
    "属于通过铁路或航空运输危险化学品的，分流依照有关铁路、航空运输法律、行政法规和规章执行。"
    "析取判定是否落入铁路或航空专门运输法转致范围。"
    (fun isRailTransport isAirTransport => isRailTransport.or isAirTransport)
    (externalFacts := ["危险化学品运输方式是否属于铁路运输或航空运输。"])

/-- 第八十四条：铁路航空专门法转致全称充要条件。 -/
theorem art84_rail_and_air_cross_reference_iff (rail air : FactStatus) :
    (art84RailAndAirCrossReferenceModel.expected rail air = .established ↔
      rail = .established ∨ air = .established) ∧
    (art84RailAndAirCrossReferenceModel.expected rail air = .negated ↔
      rail = .negated ∧ air = .negated) := by
  simp [art84RailAndAirCrossReferenceModel, LegalModel.literal, or_est_iff, or_neg_iff]

end CnLaw.Semantics.Social.HazardousChemicals.TransportSafety
