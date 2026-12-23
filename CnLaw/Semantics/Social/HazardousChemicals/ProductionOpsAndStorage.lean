import CnLaw.Semantics.Social.HazardousChemicals.Common

/-!
# 《中华人民共和国危险化学品安全法》第三章 生产和储存安全（下：第 34–45 条）

本模块基于 2025 年 12 月 27 日通过、2026 年 5 月 1 日施行的《中华人民共和国危险化学品安全法》
（`cn_06_030`）官方原文，对第三章后半段（第 34–45 条）——安全风险分级管控与淘汰工艺禁止、过程安全管理、
自控系统与监测预警互联、作业场所安全设施维护警示标志、通信报警与禁止关闭破坏篡改、每三年精确公历安全评价及港区双轨备案、
剧毒与易制爆流向记录防盗报案治安保卫、专用储存与双人收发保管及三年记录保存、出入库核查与剧毒储存备案、
储存场所技防物防定期检测、研发三阶段试验硬门槛及转产停产解散处置备案——进行纯内核三态建模与全称双向性质证明。
-/

namespace CnLaw.Semantics.Social.HazardousChemicals.ProductionOpsAndStorage

open CnLaw CnLaw.LawSource CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.Social.HazardousChemicals.Common

/-! ## 第三十四条至第三十九条：风险分级、过程安全、自控预警、场所设施与三年安全评价 -/

/-- 第三十四条：安全风险分级管控、工艺原料变更重新辨识评估及禁止使用国家明令淘汰或禁止的工艺技术设施设备。 -/
@[legal_model] def art34RiskControlAndBannedTechModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 34, "1"⟩
      "生产、储存危险化学品的企业应当建立安全风险分级管控制度，开展安全风险辨识评估，按照安全风险分级采取相应的管控措施。")
    "生产、储存危化品企业须建立并实施安全风险分级管控，工艺设施设备原料变更时须重新辨识评估，且绝对禁止使用国家明令淘汰或禁止使用的危及生产安全的工艺、技术、设施、设备。"
    "两项输出分别核验（1）分级管控及变更重评合规；（2）未使用明令淘汰或禁止技术设备合规。"
    (fun gradedControlActive changeOccurred reassessedAfterChange usesEliminatedOrBannedTech =>
      (gradedControlActive.and (changeOccurred.not.or reassessedAfterChange),
       usesEliminatedOrBannedTech.not))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 34, "2"⟩ "生产、储存危险化学品的企业的工艺、设施、设备、原料等发生变更时应当重新进行安全风险辨识评估。")
        "第二款：工艺设施设备原料变更时重新辨识评估。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 34, "3"⟩
        "生产、储存危险化学品的企业不得使用国家明令淘汰或者禁止使用的危及生产安全的工艺、技术、设施、设备，具体目录由国务院应急管理部门会同有关部门制定并公布。")
        "第三款：禁止使用国家明令淘汰或禁止的工艺技术设施设备。"])
    (externalFacts := ["是否建立并执行分级管控制度、是否发生工艺设施设备原料变更、变更后是否重评、是否使用国家明令淘汰或禁止工艺技术设施设备。"])

/-- 第三十四条：风险分级管控与禁止淘汰工艺双输出全称充要条件。 -/
theorem art34_risk_control_and_banned_tech_iff (ctrl chg reas ban : FactStatus) :
    ((art34RiskControlAndBannedTechModel.expected ctrl chg reas ban).1 = .established ↔
      ctrl = .established ∧ (chg = .negated ∨ reas = .established)) ∧
    ((art34RiskControlAndBannedTechModel.expected ctrl chg reas ban).1 = .negated ↔
      ctrl = .negated ∨ (chg = .established ∧ reas = .negated)) ∧
    ((art34RiskControlAndBannedTechModel.expected ctrl chg reas ban).2 = .established ↔
      ban = .negated) ∧
    ((art34RiskControlAndBannedTechModel.expected ctrl chg reas ban).2 = .negated ↔
      ban = .established) := by
  simp [art34RiskControlAndBannedTechModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第三十五条：全环节过程安全管理制度（含工艺操作、特殊作业、设备管理、储存条件、开停车检维修、变更）与责任人岗位操作规程。 -/
@[legal_model] def art35ProcessSafetyManagementModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 35, "1"⟩
      "生产、储存危险化学品的企业应当建立包括工艺操作、特殊作业、设备管理、储存条件、开停车和检维修、变更等全部生产作业环节在内的过程安全管理制度，明确责任人、岗位职责和操作规程，并组织有效实施。")
    "企业须建立覆盖全部生产作业环节的过程安全管理制度，明确责任人、岗位职责和操作规程，并组织有效实施。"
    "三项要素合取刻画过程安全管理制度完备与落地。"
    (fun fullLifecycleSystemDefined rolesAndProceduresClear effectivelyImplemented =>
      fullLifecycleSystemDefined.and (rolesAndProceduresClear.and effectivelyImplemented))
    (externalFacts := ["是否建立涵盖全部六大环节的过程安全管理制度、是否明确责任人岗位职责与操作规程、是否组织有效实施。"])

/-- 第三十五条：过程安全管理三要素全称充要条件。 -/
theorem art35_process_safety_management_iff (sys roles impl : FactStatus) :
    (art35ProcessSafetyManagementModel.expected sys roles impl = .established ↔
      sys = .established ∧ roles = .established ∧ impl = .established) ∧
    (art35ProcessSafetyManagementModel.expected sys roles impl = .negated ↔
      sys = .negated ∨ roles = .negated ∨ impl = .negated) := by
  simp [art35ProcessSafetyManagementModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第三十六条：自动控制系统、安全仪表系统装备及安全风险监测预警系统与政府部门互联互通。 -/
@[legal_model] def art36AutoControlAndWarningModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 36, "1"⟩
      "生产、储存危险化学品的企业应当按照国家标准或者行业标准装备自动控制系统和安全仪表系统，建立安全风险监测预警系统，并与政府有关部门实现互联互通。")
    "生产、储存危化品企业须按国标/行标装备自动控制系统与安全仪表系统，建立安全风险监测预警系统，且与政府有关部门实现互联互通。"
    "三项硬件与联网要件合取评估。"
    (fun autoControlAndSisEquipped warningSystemBuilt interconnectedWithGovt =>
      autoControlAndSisEquipped.and (warningSystemBuilt.and interconnectedWithGovt))
    (externalFacts := ["是否按国标或行标装备自控系统与安全仪表系统、是否建立安全风险监测预警系统、是否与政府有关部门互联互通。"])

/-- 第三十六条：自控仪表与监测预警互联三要件全称充要条件。 -/
theorem art36_auto_control_and_warning_iff (sis warn inter : FactStatus) :
    (art36AutoControlAndWarningModel.expected sis warn inter = .established ↔
      sis = .established ∧ warn = .established ∧ inter = .established) ∧
    (art36AutoControlAndWarningModel.expected sis warn inter = .negated ↔
      sis = .negated ∨ warn = .negated ∨ inter = .negated) := by
  simp [art36AutoControlAndWarningModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第三十七条：作业场所安全设施设备配置、经常性维护保养及明显安全警示标志。 -/
@[legal_model] def art37WorkplaceFacilitiesAndSignsModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 37, "1"⟩
      "生产、储存危险化学品的单位，应当根据其生产、储存的危险化学品的种类和危险特性，在作业场所设置相应的监测、监控、通风、防晒、调温、防火、灭火、防爆、泄压、防毒、中和、防潮、防雷、防静电、防腐、防泄漏以及防护围堤或者隔离操作等安全设施、设备，并按照国家标准、行业标准或者国家有关规定对安全设施、设备进行经常性维护、保养，保证安全设施、设备的正常使用。")
    "生产、储存危化品单位须按种类与危险特性设置相应安全设施设备并经常性维护保养保证正常使用，同时在作业场所和安全设施设备上设置明显安全警示标志。"
    "两项输出分别核验（1）安全设施设备配置及维护保养；（2）明显安全警示标志设置。"
    (fun facilitiesInstalledAndMaintained normalUseGuaranteed obviousSignsPosted =>
      (facilitiesInstalledAndMaintained.and normalUseGuaranteed, obviousSignsPosted))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 37, "2"⟩ "生产、储存危险化学品的单位，应当在其作业场所和安全设施、设备上设置明显的安全警示标志。")
        "第二款：作业场所和安全设施设备设置明显安全警示标志。"])
    (externalFacts := ["是否依危险特性配置并维护保养安全设施设备、是否保证正常使用、是否在作业场所及设施设备上设置明显安全警示标志。"])

/-- 第三十七条：安全设施维护与警示标志双输出全称充要条件。 -/
theorem art37_workplace_facilities_and_signs_iff (inst norm sign : FactStatus) :
    ((art37WorkplaceFacilitiesAndSignsModel.expected inst norm sign).1 = .established ↔
      inst = .established ∧ norm = .established) ∧
    ((art37WorkplaceFacilitiesAndSignsModel.expected inst norm sign).1 = .negated ↔
      inst = .negated ∨ norm = .negated) ∧
    ((art37WorkplaceFacilitiesAndSignsModel.expected inst norm sign).2 = .established ↔
      sign = .established) ∧
    ((art37WorkplaceFacilitiesAndSignsModel.expected inst norm sign).2 = .negated ↔
      sign = .negated) := by
  simp [art37WorkplaceFacilitiesAndSignsModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第三十八条：通信报警装置处于适用状态，且严禁关闭、破坏、妨碍监控报警防护救生设施设备或篡改隐瞒销毁数据。 -/
@[legal_model] def art38AlarmAndAntiTamperingModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 38, "2"⟩
      "生产、储存危险化学品的单位，不得关闭、破坏直接关系生产安全的监控、报警、防护、救生设施、设备，或者以其他任何方式影响其正常使用，不得篡改、隐瞒、销毁其相关数据、信息。")
    "作业场所须设置处于适用状态的通信报警装置；严禁任何关闭、破坏、影响监控报警防护救生设施正常使用以及篡改、隐瞒、销毁相关数据信息的行为。"
    "两项输出分别核验（1）通信报警装置设置及适用状态；（2）未发生破坏设施或篡改销毁数据行为。"
    (fun alarmReady disabledOrImpairedDevice tamperedOrDestroyedData =>
      (alarmReady, disabledOrImpairedDevice.not.and tamperedOrDestroyedData.not))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 38, "1"⟩ "生产、储存危险化学品的单位，应当在其作业场所设置通信、报警装置，并保证处于适用状态。")
        "第一款：作业场所设置通信报警装置并保证处于适用状态。"])
    (externalFacts := ["通信报警装置是否设置并处于适用状态、是否关闭破坏或影响监控报警防护救生设施设备、是否篡改隐瞒销毁相关数据信息。"])

/-- 第三十八条：通信报警适用与反破坏反篡改双输出全称充要条件。 -/
theorem art38_alarm_and_anti_tampering_iff (al dis tamp : FactStatus) :
    ((art38AlarmAndAntiTamperingModel.expected al dis tamp).1 = .established ↔ al = .established) ∧
    ((art38AlarmAndAntiTamperingModel.expected al dis tamp).1 = .negated ↔ al = .negated) ∧
    ((art38AlarmAndAntiTamperingModel.expected al dis tamp).2 = .established ↔
      dis = .negated ∧ tamp = .negated) ∧
    ((art38AlarmAndAntiTamperingModel.expected al dis tamp).2 = .negated ↔
      dis = .established ∨ tamp = .established) := by
  simp [art38AlarmAndAntiTamperingModel, LegalModel.literal, and_est_iff, and_neg_iff,
    not_est_iff, not_neg_iff]

/-- 第三十九条：每三年精确公历周期安全评价、整改方案结论与社会公开，及港区内外双轨备案。 -/
@[legal_model] structure PeriodicEvalFacts where
  prevEvalDay : Ymd
  nextEvalDay : Ymd
  qualifiedAgencyAndRectificationIncluded : FactStatus
  disclosedToPublic : FactStatus
  inPortStorageOrLoading : FactStatus
  filedWithCountyEm : FactStatus
  filedWithPortAdmin : FactStatus

/-- 第三十九条：非港区企业须报所在地县级应急管理部门备案；港区储存装卸企业可按规定报港口行政管理部门或者县级应急管理部门备案。 -/
@[legal_model] def art39PeriodicSafetyEvaluationModel :
    LegalModel (PeriodicEvalFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 39, "1"⟩
      "生产、储存危险化学品的企业，应当委托具备国家规定的资质条件的机构，对本企业的安全生产条件每三年进行一次安全评价，提出安全评价报告。安全评价报告的内容应当包括对安全生产条件存在的问题进行整改的方案和整改完成后的结论性意见。安全评价报告应当按照规定向社会公开。")
    "生产、储存企业须每三年委托具资质机构进行一次安全评价（含整改方案及完成结论）并按规定公开；一般企业报县级应急管理部门备案，港区内储存装卸企业按规定报港口行政管理部门或县级应急管理部门备案。"
    "三年周期采用 `withinExactYears 3`（精确公历，拒绝 1095 日近似）；两项输出分别核验评价公开合规与双轨备案合规。"
    (fun f =>
      let evalOk := (withinExactYears 3 f.prevEvalDay f.nextEvalDay).and
        (f.qualifiedAgencyAndRectificationIncluded.and f.disclosedToPublic)
      let filingOk :=
        (f.inPortStorageOrLoading.not.and f.filedWithCountyEm).or
          (f.inPortStorageOrLoading.and (f.filedWithPortAdmin.or f.filedWithCountyEm))
      (evalOk, filingOk))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 39, "2"⟩
        "生产、储存危险化学品的企业，应当将安全评价报告以及整改方案的落实情况报所在地县级人民政府应急管理部门备案。")
        "第二款：一般企业向所在地县级应急管理部门备案。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 39, "3"⟩
        "在港区内储存、装卸危险化学品的企业，应当依照本条第一款要求进行安全评价，安全评价报告以及整改方案的落实情况按照规定报港口行政管理部门或者所在地县级人民政府应急管理部门备案。")
        "第三款：港区内储存装卸企业报港口行政管理部门或县级应急管理部门备案。"])
    (externalFacts := ["上次与本次安全评价日期、评价机构资质及整改结论完整性、是否公开、是否属港区储存装卸企业、向县级应急管理部门或港口行政管理部门备案情况。"])

/-- 第三十九条：精确公历三年安全评价与港区内外双轨备案全称充要条件。 -/
theorem art39_periodic_safety_evaluation_iff (f : PeriodicEvalFacts) :
    let r := art39PeriodicSafetyEvaluationModel.expected f
    (r.1 = .established ↔
      f.prevEvalDay.valid = true ∧ f.nextEvalDay.valid = true ∧
      f.nextEvalDay.lt f.prevEvalDay = false ∧
      (∃ due, f.prevEvalDay.addYearsClamped? 3 = some due ∧ f.nextEvalDay.le due = true) ∧
      f.qualifiedAgencyAndRectificationIncluded = .established ∧
      f.disclosedToPublic = .established) ∧
    (r.1 = .negated ↔
      (f.prevEvalDay.valid = true ∧ f.nextEvalDay.valid = true ∧
       f.nextEvalDay.lt f.prevEvalDay = false ∧
       ∃ due, f.prevEvalDay.addYearsClamped? 3 = some due ∧ f.nextEvalDay.le due = false) ∨
      f.qualifiedAgencyAndRectificationIncluded = .negated ∨
      f.disclosedToPublic = .negated) ∧
    (r.2 = .established ↔
      (f.inPortStorageOrLoading = .negated ∧ f.filedWithCountyEm = .established) ∨
      (f.inPortStorageOrLoading = .established ∧
       (f.filedWithPortAdmin = .established ∨ f.filedWithCountyEm = .established))) ∧
    (r.2 = .negated ↔
      (f.inPortStorageOrLoading = .established ∨ f.filedWithCountyEm = .negated) ∧
      (f.inPortStorageOrLoading = .negated ∨
       (f.filedWithPortAdmin = .negated ∧ f.filedWithCountyEm = .negated))) := by
  simp [art39PeriodicSafetyEvaluationModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff,
    withinExactYears_est_iff, withinExactYears_neg_iff, and_assoc]

/-! ## 第四十条至第四十五条：剧毒易制爆治安、专用储存双人保管、研发试验与停产处置 -/

/-- 第四十条：剧毒化学品及易制爆危险化学品品种数量流向如实记录、丢失被盗立即报案及治安保卫机构专职人员备案。 -/
@[legal_model] structure ToxicPrecursorSecurityFacts where
  isToxicOrPrecursor : FactStatus
  truthfulRecordAndAntiTheft : FactStatus
  lossOrTheftOccurred : FactStatus
  reportedImmediatelyToPolice : FactStatus
  securityOrgAndGuardsFiled : FactStatus

/-- 第四十条：输出（1）如实记录防盗及丢失被盗立即向当地公安机关报告合规；（2）治安保卫机构与专职保卫人员配备备案合规。 -/
@[legal_model] def art40ToxicPrecursorSecurityModel :
    LegalModel (ToxicPrecursorSecurityFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 40, "1"⟩
      "生产、储存剧毒化学品或者国务院公安部门规定的可用于制造爆炸物品的危险化学品（以下简称易制爆危险化学品）的单位，应当如实记录其生产、储存的剧毒化学品、易制爆危险化学品的品种、数量、流向，并采取必要的安全防范措施，防止剧毒化学品、易制爆危险化学品丢失或者被盗；发现剧毒化学品、易制爆危险化学品丢失或者被盗的，应当立即向当地公安机关报告；公安机关应当根据实际情况及时通报应急管理等有关部门。")
    "生产、储存剧毒或易制爆危险化学品的单位须如实记录品种数量流向并防盗防丢，发生丢失被盗立即向当地公安机关报告，且设置治安保卫机构、配备专职治安保卫人员并报公安机关备案。"
    "两项输出分别核验第一款记录报案合规与第二款治安保卫机构备案合规（注意第 52 条仅将第一款转致使用单位）。"
    (fun f =>
      let recReportOk := f.isToxicOrPrecursor.not.or
        (f.truthfulRecordAndAntiTheft.and
          (f.lossOrTheftOccurred.not.or f.reportedImmediatelyToPolice))
      let secOrgOk := f.isToxicOrPrecursor.not.or f.securityOrgAndGuardsFiled
      (recReportOk, secOrgOk))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 40, "2"⟩
        "生产、储存剧毒化学品、易制爆危险化学品的单位，应当设置治安保卫机构，配备专职治安保卫人员，并依法报公安机关备案。")
        "第二款：设置治安保卫机构、配备专职治安保卫人员并报公安机关备案。"])
    (externalFacts := ["是否涉及剧毒或易制爆危化品、是否如实记录并防盗、是否发生丢失被盗及立即报案、是否设治安保卫机构配专职人员并备案。"])

/-- 第四十条：剧毒易制爆记录报案与治安保卫双输出全称充要条件。 -/
theorem art40_toxic_precursor_security_iff (f : ToxicPrecursorSecurityFacts) :
    ((art40ToxicPrecursorSecurityModel.expected f).1 = .established ↔
      f.isToxicOrPrecursor = .negated ∨
      (f.truthfulRecordAndAntiTheft = .established ∧
       (f.lossOrTheftOccurred = .negated ∨ f.reportedImmediatelyToPolice = .established))) ∧
    ((art40ToxicPrecursorSecurityModel.expected f).1 = .negated ↔
      f.isToxicOrPrecursor = .established ∧
      (f.truthfulRecordAndAntiTheft = .negated ∨
       (f.lossOrTheftOccurred = .established ∧ f.reportedImmediatelyToPolice = .negated))) ∧
    ((art40ToxicPrecursorSecurityModel.expected f).2 = .established ↔
      f.isToxicOrPrecursor = .negated ∨ f.securityOrgAndGuardsFiled = .established) ∧
    ((art40ToxicPrecursorSecurityModel.expected f).2 = .negated ↔
      f.isToxicOrPrecursor = .established ∧ f.securityOrgAndGuardsFiled = .negated) := by
  simp [art40ToxicPrecursorSecurityModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第四十一条：专用储存场所专人管理、储存方式数量合标，以及剧毒化学品与构成重大危险源的其他危化品
单独存放、双人收发双人保管且收发记录精确公历保存不少于三年。 -/
@[legal_model] structure DedicatedStorageFacts where
  inDedicatedPlaceWithKeeper : FactStatus
  methodAndQtyMeetsStd : FactStatus
  isToxicOrMajorHazard : FactStatus
  storedSeparately : FactStatus
  dualReceiptAndCustody : FactStatus
  logRecordDay : Ymd
  logDiscardDay : Ymd

/-- 第四十一条：输出（1）一般专用储存及方式数量合标；（2）剧毒化学品及重大危险源危化品单独存放、双人收发保管与三年记录保存合规。 -/
@[legal_model] def art41DedicatedStorageAndDualCustodyModel :
    LegalModel (DedicatedStorageFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 41, "1"⟩
      "危险化学品应当储存在专用仓库、专用场地或者专用储存室、储存专柜（以下统称专用储存场所）内，并由专人负责管理；剧毒化学品以及储存数量构成重大危险源的其他危险化学品，应当在专用储存场所内单独存放，实行双人收发、双人保管制度，收发记录的保存期限不得少于三年。")
    "一般危险化学品须存入专用储存场所并设专人管理且符合储存方式数量标准；剧毒化学品与构成重大危险源的其他危化品还须单独存放、实行双人收发双人保管且收发记录保存不少于精确公历三年。"
    "三年记录保存期采用 `retainedAtLeastYears 3`（精确公历，杜绝 1095 日近似）。"
    (fun f =>
      let basicOk := f.inDedicatedPlaceWithKeeper.and f.methodAndQtyMeetsStd
      let dualOk := f.isToxicOrMajorHazard.not.or
        (f.storedSeparately.and
          (f.dualReceiptAndCustody.and (retainedAtLeastYears 3 f.logRecordDay f.logDiscardDay)))
      (basicOk, dualOk))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 41, "2"⟩ "危险化学品的储存方式、方法以及储存数量应当符合国家标准或者国家有关规定。")
        "第二款：储存方式、方法及储存数量符合国家标准或规定。"])
    (externalFacts := ["是否存于专用储存场所并设专人管理、储存方式数量是否合标、是否属剧毒或重大危险源、是否单独存放与双人收发保管、收发记录日期与销毁日期。"])

/-- 第四十一条：专用储存与剧毒/重大危险源双人保管三年记录双输出全称充要条件。 -/
theorem art41_dedicated_storage_and_dual_custody_iff (f : DedicatedStorageFacts) :
    let r := art41DedicatedStorageAndDualCustodyModel.expected f
    (r.1 = .established ↔
      f.inDedicatedPlaceWithKeeper = .established ∧ f.methodAndQtyMeetsStd = .established) ∧
    (r.1 = .negated ↔
      f.inDedicatedPlaceWithKeeper = .negated ∨ f.methodAndQtyMeetsStd = .negated) ∧
    (r.2 = .established ↔
      f.isToxicOrMajorHazard = .negated ∨
      (f.storedSeparately = .established ∧ f.dualReceiptAndCustody = .established ∧
       f.logRecordDay.valid = true ∧ f.logDiscardDay.valid = true ∧
       f.logDiscardDay.lt f.logRecordDay = false ∧
       ∃ minEnd, f.logRecordDay.addYearsClamped? 3 = some minEnd ∧
         minEnd.le f.logDiscardDay = true)) ∧
    (r.2 = .negated ↔
      f.isToxicOrMajorHazard = .established ∧
      (f.storedSeparately = .negated ∨ f.dualReceiptAndCustody = .negated ∨
       (f.logRecordDay.valid = true ∧ f.logDiscardDay.valid = true ∧
        f.logDiscardDay.lt f.logRecordDay = false ∧
        ∃ minEnd, f.logRecordDay.addYearsClamped? 3 = some minEnd ∧
          minEnd.le f.logDiscardDay = false))) := by
  simp [art41DedicatedStorageAndDualCustodyModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff,
    retainedAtLeastYears_est_iff, retainedAtLeastYears_neg_iff]

/-- 第四十二条：出入库核查登记制度，及剧毒化学品储存单位向应急管理（港区内向港口行政管理）、消防救援和公安机关三方备案。 -/
@[legal_model] def art42InventoryAndToxicFilingModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 42, "2"⟩
      "剧毒化学品储存单位应当将剧毒化学品的储存数量、储存地点以及管理人员的情况，报所在地县级人民政府应急管理部门、消防救援机构和公安机关备案；在港区内储存的，报港口行政管理部门、消防救援机构和公安机关备案。")
    "储存危险化学品单位须建立出入库核查登记制度；储存剧毒化学品的还须按港区内外分别向应急管理部门或港口行政管理部门，并同步向消防救援机构与公安机关备案。"
    "两项输出分别核验（1）出入库核查登记制度；（2）剧毒化学品储存港区双轨三方备案。"
    (fun inventoryRegBuilt storesToxic inPortArea filedNonPortTriad filedPortTriad =>
      let filingOk := storesToxic.not.or
        ((inPortArea.not.and filedNonPortTriad).or (inPortArea.and filedPortTriad))
      (inventoryRegBuilt, filingOk))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 42, "1"⟩ "储存危险化学品的单位应当建立危险化学品出入库核查、登记制度。")
        "第一款：建立危险化学品出入库核查、登记制度。"])
    (externalFacts := ["是否建立出入库核查登记制度、是否储存剧毒化学品、是否在港区内储存、是否向相应三方机关备案。"])

/-- 第四十二条：出入库核查登记与剧毒储存三方备案双输出全称充要条件。 -/
theorem art42_inventory_and_toxic_filing_iff (inv tox port np p : FactStatus) :
    ((art42InventoryAndToxicFilingModel.expected inv tox port np p).1 = .established ↔
      inv = .established) ∧
    ((art42InventoryAndToxicFilingModel.expected inv tox port np p).1 = .negated ↔
      inv = .negated) ∧
    ((art42InventoryAndToxicFilingModel.expected inv tox port np p).2 = .established ↔
      tox = .negated ∨ (port = .negated ∧ np = .established) ∨ (port = .established ∧ p = .established)) ∧
    ((art42InventoryAndToxicFilingModel.expected inv tox port np p).2 = .negated ↔
      tox = .established ∧ (port = .established ∨ np = .negated) ∧ (port = .negated ∨ p = .negated)) := by
  simp [art42InventoryAndToxicFilingModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第四十三条：专用储存场所标准标志、剧毒易制爆物防技防设施、安全设施定期检测检验及不合格停止使用维修更换。 -/
@[legal_model] structure StorageFacilityInspectionFacts where
  meetsStdAndMarked : FactStatus
  storesToxicOrPrecursor : FactStatus
  hasPhysicalAndTechSecurity : FactStatus
  periodicallyTested : FactStatus
  testFailed : FactStatus
  stoppedAndRepairedOrReplaced : FactStatus

/-- 第四十三条：输出（1）储存场所达标设标与剧毒易制爆物防技防合规；（2）安全设施定期检测检验及不合格停用维修更换合规。 -/
@[legal_model] def art43StorageFacilitySecurityAndTestModel :
    LegalModel (StorageFacilityInspectionFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 43, "1"⟩
      "危险化学品专用储存场所应当符合国家标准、行业标准的要求，并设置明显的标志。储存剧毒化学品、易制爆危险化学品的专用储存场所，应当按照国家有关规定设置相应的实体防范、技术防范设施。")
    "专用储存场所须达标设标，储存剧毒/易制爆危化品还须配置实体防范与技术防范设施；安全设施设备须定期检测检验，不合格的须停止使用并按规定维修更换。"
    "两项输出分别核验场所建设安防合规与设备定期检维修合规。"
    (fun f =>
      let placeOk := f.meetsStdAndMarked.and
        (f.storesToxicOrPrecursor.not.or f.hasPhysicalAndTechSecurity)
      let testOk := f.periodicallyTested.and
        (f.testFailed.not.or f.stoppedAndRepairedOrReplaced)
      (placeOk, testOk))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 43, "2"⟩
        "储存危险化学品的单位应当对其危险化学品专用储存场所的安全设施、设备定期进行检测、检验；检测、检验不合格的，应当停止使用，并按照规定予以维修或者更换。")
        "第二款：安全设施设备定期检测检验及不合格停止使用并维修更换。"])
    (externalFacts := ["专用储存场所是否达标设标、是否储存剧毒或易制爆危化品、是否设实体与技术防范设施、是否定期检测检验、是否不合格及已停用维修更换。"])

/-- 第四十三条：储存场所安防与定期检测停用双输出全称充要条件。 -/
theorem art43_storage_facility_security_and_test_iff (f : StorageFacilityInspectionFacts) :
    ((art43StorageFacilitySecurityAndTestModel.expected f).1 = .established ↔
      f.meetsStdAndMarked = .established ∧
      (f.storesToxicOrPrecursor = .negated ∨ f.hasPhysicalAndTechSecurity = .established)) ∧
    ((art43StorageFacilitySecurityAndTestModel.expected f).1 = .negated ↔
      f.meetsStdAndMarked = .negated ∨
      (f.storesToxicOrPrecursor = .established ∧ f.hasPhysicalAndTechSecurity = .negated)) ∧
    ((art43StorageFacilitySecurityAndTestModel.expected f).2 = .established ↔
      f.periodicallyTested = .established ∧
      (f.testFailed = .negated ∨ f.stoppedAndRepairedOrReplaced = .established)) ∧
    ((art43StorageFacilitySecurityAndTestModel.expected f).2 = .negated ↔
      f.periodicallyTested = .negated ∨
      (f.testFailed = .established ∧ f.stoppedAndRepairedOrReplaced = .negated)) := by
  simp [art43StorageFacilitySecurityAndTestModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第四十四条：新工艺新技术工业化生产须经小试、中试、工业化试验三阶段硬门槛，及技术转让提供安全论证报告与技术指导。 -/
@[legal_model] structure RdScaleupFacts where
  putIntoIndustrialProd : FactStatus
  passedSmallScaleTrial : FactStatus
  passedPilotTrial : FactStatus
  passedIndustrialTrial : FactStatus
  transferredNewTech : FactStatus
  providedSafetyReportAndGuidance : FactStatus

/-- 第四十四条：小试、中试、工业化试验三阶段缺一不可；转让新工艺新技术须提供安全论证报告、相关资料并进行技术指导。 -/
@[legal_model] def art44RdTrialGateAndTransferModel :
    LegalModel (RdScaleupFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 44, "1"⟩
      "研制开发单位进行危险化学品新工艺、新技术、新产品开发，应当加强研制开发过程的安全管理，确保研制开发过程安全，不得将未经小试、中试、工业化试验的新工艺、新技术直接用于工业化生产。")
    "研制开发新工艺新技术直接投入工业化生产前，必须依次完成小试、中试、工业化试验；转让新工艺新技术时必须提供安全论证报告及相关资料并进行技术指导。"
    "两项输出分别核验（1）三阶段试验放行门禁合规；（2）新工艺新技术转让资料与指导合规。"
    (fun f =>
      let scaleupOk := f.putIntoIndustrialProd.not.or
        (f.passedSmallScaleTrial.and (f.passedPilotTrial.and f.passedIndustrialTrial))
      let transferOk := f.transferredNewTech.not.or f.providedSafetyReportAndGuidance
      (scaleupOk, transferOk))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 44, "2"⟩
        "研制开发单位转让危险化学品新工艺、新技术时，应当提供新工艺、新技术的安全论证报告及相关资料，并进行技术指导。")
        "第二款：转让新工艺新技术须提供安全论证报告及相关资料并进行技术指导。"])
    (externalFacts := ["是否投入工业化生产、是否完成小试/中试/工业化试验、是否转让新工艺新技术、是否提供安全论证报告资料及技术指导。"])

/-- 第四十四条：小试中试工业化试验三阶段门禁与技术转让双输出全称充要条件。 -/
theorem art44_rd_trial_gate_and_transfer_iff (f : RdScaleupFacts) :
    ((art44RdTrialGateAndTransferModel.expected f).1 = .established ↔
      f.putIntoIndustrialProd = .negated ∨
      (f.passedSmallScaleTrial = .established ∧ f.passedPilotTrial = .established ∧
       f.passedIndustrialTrial = .established)) ∧
    ((art44RdTrialGateAndTransferModel.expected f).1 = .negated ↔
      f.putIntoIndustrialProd = .established ∧
      (f.passedSmallScaleTrial = .negated ∨ f.passedPilotTrial = .negated ∨
       f.passedIndustrialTrial = .negated)) ∧
    ((art44RdTrialGateAndTransferModel.expected f).2 = .established ↔
      f.transferredNewTech = .negated ∨ f.providedSafetyReportAndGuidance = .established) ∧
    ((art44RdTrialGateAndTransferModel.expected f).2 = .negated ↔
      f.transferredNewTech = .established ∧ f.providedSafetyReportAndGuidance = .negated) := by
  simp [art44RdTrialGateAndTransferModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第四十五条：整体或部分转产、停产、停业、解散时的装置设施库存妥善处置、严禁丢弃、五部门备案与责令立即处置。 -/
@[legal_model] structure ClosureDisposalFacts where
  hasPartialOrFullClosure : FactStatus
  timelyProperDisposal : FactStatus
  abandonedHazchem : FactStatus
  planFiledWithFiveAgencies : FactStatus

/-- 第四十五条：输出三元组（1）未丢弃且及时妥善处置合规；（2）处置方案向县级应急管理、工信、生态环境、公安、消防五部门备案合规；
（3）触发应急管理部门责令立即处置。 -/
@[legal_model] def art45ClosureDisposalModel :
    LegalModel (ClosureDisposalFacts → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 45, "1"⟩
      "生产、储存危险化学品的单位整体或者部分转产、停产、停业、解散的，应当采取有效措施，及时、妥善处置其危险化学品生产装置、储存设施以及库存的危险化学品，不得丢弃危险化学品；处置方案应当报所在地县级人民政府应急管理、工业和信息化、生态环境部门和公安机关、消防救援机构备案。应急管理部门应当会同生态环境主管部门和公安机关、消防救援机构对处置情况进行监督检查，发现未按照规定处置的，应当责令其立即处置。")
    "整体或部分转产、停产、停业、解散时，须及时妥善处置装置设施及库存且严禁丢弃，处置方案报县级五部门备案；未按规定处置的，应急管理部门应当责令立即处置。"
    "明确涵盖整体与部分转产停产停业解散；三输出分别刻画处置合规、五部门备案合规与责令立即处置触发。"
    (fun f =>
      let disposalOk := f.hasPartialOrFullClosure.not.or
        (f.timelyProperDisposal.and f.abandonedHazchem.not)
      let filingOk := f.hasPartialOrFullClosure.not.or f.planFiledWithFiveAgencies
      let orderImmediate := f.hasPartialOrFullClosure.and
        (f.timelyProperDisposal.not.or f.abandonedHazchem)
      (disposalOk, filingOk, orderImmediate))
    (externalFacts := ["是否整体或部分转产停产停业解散、是否及时妥善处置装置设施库存、是否丢弃危化品、处置方案是否向县级五部门备案。"])

/-- 第四十五条：关停解散处置、五部门备案及责令立即处置三输出全称充要条件。 -/
theorem art45_closure_disposal_iff (f : ClosureDisposalFacts) :
    let r := art45ClosureDisposalModel.expected f
    (r.1 = .established ↔
      f.hasPartialOrFullClosure = .negated ∨
      (f.timelyProperDisposal = .established ∧ f.abandonedHazchem = .negated)) ∧
    (r.1 = .negated ↔
      f.hasPartialOrFullClosure = .established ∧
      (f.timelyProperDisposal = .negated ∨ f.abandonedHazchem = .established)) ∧
    (r.2.1 = .established ↔
      f.hasPartialOrFullClosure = .negated ∨ f.planFiledWithFiveAgencies = .established) ∧
    (r.2.1 = .negated ↔
      f.hasPartialOrFullClosure = .established ∧ f.planFiledWithFiveAgencies = .negated) ∧
    (r.2.2 = .established ↔
      f.hasPartialOrFullClosure = .established ∧
      (f.timelyProperDisposal = .negated ∨ f.abandonedHazchem = .established)) ∧
    (r.2.2 = .negated ↔
      f.hasPartialOrFullClosure = .negated ∨
      (f.timelyProperDisposal = .established ∧ f.abandonedHazchem = .negated)) := by
  simp [art45ClosureDisposalModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

end CnLaw.Semantics.Social.HazardousChemicals.ProductionOpsAndStorage
