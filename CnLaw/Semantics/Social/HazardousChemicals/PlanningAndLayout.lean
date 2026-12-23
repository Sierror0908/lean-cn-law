import CnLaw.Semantics.Social.HazardousChemicals.Common

/-!
# 《中华人民共和国危险化学品安全法》第二章 规划布局（第 16–22 条）

本模块基于 2025 年 12 月 27 日通过、2026 年 5 月 1 日施行的《中华人民共和国危险化学品安全法》
（`cn_06_030`）官方原文，对第二章规划布局全部 7 条进行纯内核三态建模、精确公历三年评估周期验算与全称双向性质证明。

## 规则覆盖与关键边界
- 第 16–17 条：行业统筹规划布局与地方国土空间专门区域规划；省级人民政府或其授权部门对化工园区的认定公布、定期复核、安全风险等级评估论证以及园区动态监管与风险监测预警。
- 第 18 条：新建、扩建危险化学品生产建设项目强制进园（附配套装置项目与国家规定其他项目两项例外）；非化工企业禁止入园（附为化工企业提供配套服务企业例外）。
- 第 19 条：化工园区至少每三年开展一次整体性安全风险评估（直接调用 `CnLaw.Kernel.TimePeriod` 精确公历三年计算，杜绝 1095 日近似）及品种/数量/布局等变化触及风险控制条件调整时的及时重新评估与应急预案修订。
- 第 20–21 条：化工园区安全距离、周边规划安全控制线拟定与设区市级确定入规、控制线内土地开发严格管控；县级以上地方政府对涉危化品物流园区、集中停车区及高速服务区加油加气站的规划。
- 第 22 条：危化品生产装置或构成重大危险源的储存设施与九类敏感目标的安全距离（含依法许可危化品装卸码头的例外）、已建不符设施设区市级应急管理部门限期整改与本级政府决定转产停产搬迁关闭、重大危险源储存设施选址避开地震活动断层及洪灾/地质灾害/森林草原火灾易发区。
-/

namespace CnLaw.Semantics.Social.HazardousChemicals.PlanningAndLayout

open CnLaw CnLaw.LawSource CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.Social.HazardousChemicals.Common

/-! ## 第十六条至第十八条：规划布局、化工园区认定与进园准入 -/

/-- 第十六条：国家统筹规划布局与地方国土空间规划专门区域。 -/
@[legal_model] def art16SpatialPlanningModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 16, "3"⟩
      "地方人民政府组织编制国土空间规划时，应当根据本地区的实际情况，按照确保安全的原则，规划适当区域（包括化工园区）专门用于危险化学品的生产、储存。")
    "危险化学品生产、储存布局须兼顾国务院行业规划统筹与地方国土空间规划按确保安全原则划定专门区域（含化工园区）。"
    "两项前置条件合取表征规划布局制度合规。"
    (fun centralIndustryPlanCompliant localDedicatedZonePlanned =>
      centralIndustryPlanCompliant.and localDedicatedZonePlanned)
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 16, "1"⟩ "国家对危险化学品的生产、储存实行统筹规划、合理布局。")
        "第一款：统筹规划、合理布局总原则。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 16, "2"⟩
        "国务院工业和信息化主管部门以及国务院其他有关部门依照各自职责，负责危险化学品生产、储存的行业规划和布局。")
        "第二款：国务院工信及有关部门行业规划职责。"])
    (externalFacts := ["是否符合国务院行业规划布局、地方国土空间规划是否按确保安全原则划定专门生产储存区域。"])

/-- 第十六条：行业规划与地方专门区域规划合取全称充要条件。 -/
theorem art16_spatial_planning_iff (c l : FactStatus) :
    (art16SpatialPlanningModel.expected c l = .established ↔
      c = .established ∧ l = .established) ∧
    (art16SpatialPlanningModel.expected c l = .negated ↔
      c = .negated ∨ l = .negated) := by
  simp [art16SpatialPlanningModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第十七条：化工园区省级认定复核、安全风险等级评估及园区动态监管预警。 -/
@[legal_model] def art17ChemicalParkDesignationModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 17, "1"⟩ "化工园区应当由省、自治区、直辖市人民政府或者其授权的部门认定公布并定期复核。")
    "化工园区须经省级人民政府或其授权部门认定公布并定期复核，同时开展安全风险等级评估论证并落实管控措施；园区须对进出危险化学品实行动态监管并对园内企业、重点场所、重大危险源和基础设施实施风险监测预警。"
    "输出二元组分别核验（1）省级认定复核与风险等级评估管控；（2）园区日常动态监管与监测预警。"
    (fun provincialDesignatedAndReviewed riskGradedAndControlled dynamicMonitorAndWarn =>
      (provincialDesignatedAndReviewed.and riskGradedAndControlled, dynamicMonitorAndWarn))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 17, "2"⟩
        "省、自治区、直辖市人民政府应当合理建设化工园区，组织开展化工园区的安全风险等级评估、论证，建立并落实管控措施。")
        "第二款：省级政府安全风险等级评估论证与管控措施。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 17, "3"⟩
        "化工园区应当对进出园区的所有危险化学品实行动态监管，对园区内企业、重点场所、重大危险源、基础设施实施风险监测预警。")
        "第三款：园区进出危化品动态监管与园内监测预警。"])
    (externalFacts := ["是否经省级政府或其授权部门认定公布并定期复核、是否开展风险等级评估论证并落实管控、园区是否实行进出动态监管与风险监测预警。"])

/-- 第十七条：化工园区省级认定与动态监管双输出全称充要条件。 -/
theorem art17_chemical_park_designation_iff (p r d : FactStatus) :
    ((art17ChemicalParkDesignationModel.expected p r d).1 = .established ↔
      p = .established ∧ r = .established) ∧
    ((art17ChemicalParkDesignationModel.expected p r d).1 = .negated ↔
      p = .negated ∨ r = .negated) ∧
    ((art17ChemicalParkDesignationModel.expected p r d).2 = .established ↔
      d = .established) ∧
    ((art17ChemicalParkDesignationModel.expected p r d).2 = .negated ↔
      d = .negated) := by
  simp [art17ChemicalParkDesignationModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第十八条：新建扩建危化品生产项目进园规则与非化工企业入园禁令（含三项法定例外）。 -/
@[legal_model] structure ParkEntryFacts where
  isNewOrExpandedProdProject : FactStatus
  locatedInChemicalPark : FactStatus
  isSupportingOtherIndustryUnit : FactStatus
  isOtherStatePrescribedProject : FactStatus
  isNonChemicalEnterprise : FactStatus
  providesSupportingServiceToChem : FactStatus

/-- 第十八条：新建扩建危化品生产项目原则必须进入化工园区，但与其他行业生产装置配套建设或符合国家规定的其他项目除外；
非化工企业禁止进入化工园区，但为化工企业提供配套服务的企业除外。 -/
@[legal_model] def art18ParkEntryModel :
    LegalModel (ParkEntryFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 18, "1"⟩
      "新建、扩建危险化学品生产建设项目应当进入化工园区，与其他行业生产装置配套建设的项目和符合国家规定的其他项目除外。")
    "新建、扩建危化品生产建设项目须进入化工园区，除非属于与其他行业生产装置配套建设项目或符合国家规定的其他项目；非化工企业进入化工园区须属于为化工企业提供配套服务的企业，否则禁止入园。"
    "输出二元组分别核验（1）第一款生产建设项目进园合规性；（2）第二款入园企业主体适格性。"
    (fun f =>
      let projOk :=
        f.isNewOrExpandedProdProject.not.or
          (f.locatedInChemicalPark.or
            (f.isSupportingOtherIndustryUnit.or f.isOtherStatePrescribedProject))
      let entOk :=
        f.locatedInChemicalPark.not.or
          (f.isNonChemicalEnterprise.not.or f.providesSupportingServiceToChem)
      (projOk, entOk))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 18, "2"⟩ "除为化工企业提供配套服务的企业外，非化工企业禁止进入化工园区。")
        "第二款：非化工企业禁止入园及配套服务企业例外。"])
    (externalFacts := ["是否属新建或扩建危化品生产项目、是否位于化工园区、是否属配套装置项目或国家规定其他项目、是否属非化工企业、是否为化工企业提供配套服务。"])

/-- 第十八条：进园强制要求与非化工企业入园禁令双输出全称充要条件。 -/
theorem art18_park_entry_iff (f : ParkEntryFacts) :
    ((art18ParkEntryModel.expected f).1 = .established ↔
      f.isNewOrExpandedProdProject = .negated ∨
      f.locatedInChemicalPark = .established ∨
      f.isSupportingOtherIndustryUnit = .established ∨
      f.isOtherStatePrescribedProject = .established) ∧
    ((art18ParkEntryModel.expected f).1 = .negated ↔
      f.isNewOrExpandedProdProject = .established ∧
      f.locatedInChemicalPark = .negated ∧
      f.isSupportingOtherIndustryUnit = .negated ∧
      f.isOtherStatePrescribedProject = .negated) ∧
    ((art18ParkEntryModel.expected f).2 = .established ↔
      f.locatedInChemicalPark = .negated ∨
      f.isNonChemicalEnterprise = .negated ∨
      f.providesSupportingServiceToChem = .established) ∧
    ((art18ParkEntryModel.expected f).2 = .negated ↔
      f.locatedInChemicalPark = .established ∧
      f.isNonChemicalEnterprise = .established ∧
      f.providesSupportingServiceToChem = .negated) := by
  simp [art18ParkEntryModel, LegalModel.literal,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-! ## 第十九条至第二十二条：整体性风险评估、安全控制线、运输规划与敏感目标安全距离 -/

/-- 第十九条：化工园区每三年精确公历周期整体性安全风险评估及重大变更触发重评与预案修订。 -/
@[legal_model] def art19ParkRiskAssessmentModel :
    LegalModel (Ymd → Ymd → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 19, "1"⟩
      "化工园区应当至少每三年开展一次整体性安全风险评估，提出消除、降低、管控安全风险的对策措施并有效实施。")
    "化工园区须至少每三年开展一次整体性安全风险评估并有效实施对策措施；当园区及危化品品种、数量、布局变化依法需调整风险控制条件时，须及时重新评估并修订相关应急预案。"
    "定期评估周期直接采用 `TimePeriod.Ymd.addYearsClamped? 3` 精确公历三年运算（含闰年 2 月 29 日截断至 2 月 28 日），日期非法或倒置保留 `.undetermined`。"
    (fun prevAssessmentDay nextAssessmentDay measuresImplemented
         changeRequiresAdjustment reassessedAndRevised =>
      let periodicOk := (withinExactYears 3 prevAssessmentDay nextAssessmentDay).and measuresImplemented
      let changeOk := changeRequiresAdjustment.not.or reassessedAndRevised
      (periodicOk, changeOk))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 19, "2"⟩
        "当化工园区及危险化学品品种、数量、布局等发生变化，按照国家有关规定需要调整化工园区风险控制条件时，应当及时组织重新开展化工园区整体性安全风险评估，并修订相关应急预案。")
        "第二款：变化触发重新开展整体性安全风险评估并修订应急预案。"])
    (externalFacts := ["上次整体性安全风险评估日期、本次评估日期、风险管控对策措施是否有效实施、是否发生需调整风险控制条件的变化、是否及时重评并修订应急预案。"])

/-- 第十九条：精确公历三年定期评估与变更触发重评双输出全称充要条件。 -/
theorem art19_park_risk_assessment_iff
    (prev next : Ymd) (meas chg rev : FactStatus) :
    ((art19ParkRiskAssessmentModel.expected prev next meas chg rev).1 = .established ↔
      prev.valid = true ∧ next.valid = true ∧ next.lt prev = false ∧
      (∃ due, prev.addYearsClamped? 3 = some due ∧ next.le due = true) ∧
      meas = .established) ∧
    ((art19ParkRiskAssessmentModel.expected prev next meas chg rev).1 = .negated ↔
      (prev.valid = true ∧ next.valid = true ∧ next.lt prev = false ∧
       ∃ due, prev.addYearsClamped? 3 = some due ∧ next.le due = false) ∨
      meas = .negated) ∧
    ((art19ParkRiskAssessmentModel.expected prev next meas chg rev).2 = .established ↔
      chg = .negated ∨ rev = .established) ∧
    ((art19ParkRiskAssessmentModel.expected prev next meas chg rev).2 = .negated ↔
      chg = .established ∧ rev = .negated) := by
  simp [art19ParkRiskAssessmentModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff,
    withinExactYears_est_iff, withinExactYears_neg_iff, and_assoc]

/-- 第十九条精确公历闰年边界见证：2028-02-29 评估后三年精确截断至 2031-02-28，2031-03-01 即超期。 -/
theorem art19_three_year_leap_boundary :
    (art19ParkRiskAssessmentModel.expected ⟨2028, 2, 29⟩ ⟨2031, 2, 28⟩ .established .negated .undetermined).1 = .established ∧
    (art19ParkRiskAssessmentModel.expected ⟨2028, 2, 29⟩ ⟨2031, 3, 1⟩ .established .negated .undetermined).1 = .negated := by
  decide

/-- 第二十条：化工园区安全距离、周边规划安全控制线确定入规及控制线内建设项目管控。 -/
@[legal_model] def art20SafetyControlLineModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 20, "2"⟩
      "化工园区应当依照相关法律、法规规定和国家标准要求，拟定化工园区周边规划安全控制线，并报送化工园区所在地设区的市级人民政府或者其授权的部门确定后，按照程序纳入当地国土空间规划。")
    "化工园区须与城市建成区、人员密集场所、重要设施、敏感目标保持法定安全距离，拟定周边规划安全控制线报设区市级政府或其授权部门确定并纳入国土空间规划；控制线内建设项目须满足安全风险控制要求。"
    "输出二元组分别核验（1）园区安全距离及控制线划定入规合规；（2）控制线范围内建设项目风险控制合规。"
    (fun distanceCompliant lineApprovedAndIncorporated inControlLine meetsRiskControl =>
      (distanceCompliant.and lineApprovedAndIncorporated,
       inControlLine.not.or meetsRiskControl))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 20, "1"⟩
        "化工园区与城市建成区、人员密集场所、重要设施、敏感目标等应当保持符合相关法律、法规规定和国家标准要求的安全距离。")
        "第一款：化工园区与敏感目标安全距离。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 20, "3"⟩
        "化工园区所在地设区的市级和县级人民政府自然资源主管部门应当严格控制化工园区周边规划安全控制线内的土地开发利用，规划安全控制线范围内的建设项目应当满足安全风险控制要求。")
        "第三款：自然资源主管部门严控控制线内土地开发利用及项目安全风险控制。"])
    (externalFacts := ["园区与敏感目标安全距离是否合规、安全控制线是否报设区市级确定并入规、建设项目是否位于安全控制线内、是否满足安全风险控制要求。"])

/-- 第二十条：安全控制线入规与线内项目风险控制双输出全称充要条件。 -/
theorem art20_safety_control_line_iff (dist inc inLine risk : FactStatus) :
    ((art20SafetyControlLineModel.expected dist inc inLine risk).1 = .established ↔
      dist = .established ∧ inc = .established) ∧
    ((art20SafetyControlLineModel.expected dist inc inLine risk).1 = .negated ↔
      dist = .negated ∨ inc = .negated) ∧
    ((art20SafetyControlLineModel.expected dist inc inLine risk).2 = .established ↔
      inLine = .negated ∨ risk = .established) ∧
    ((art20SafetyControlLineModel.expected dist inc inLine risk).2 = .negated ↔
      inLine = .established ∧ risk = .negated) := by
  simp [art20SafetyControlLineModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第二十一条：县级以上地方人民政府对涉危化品物流园区、集中停车区及高速服务区加油加气站规划职责。 -/
@[legal_model] def art21TransportInfrastructurePlanningModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 21, "1"⟩
      "县级以上地方人民政府应当加强危险化学品运输安全保障，对涉及危险化学品储存、装卸、运输的物流园区、集中停车区域，以及高速公路服务区的加油站、加气站等进行规划。")
    "县级以上地方人民政府须将涉危化品储存装卸运输物流园区、集中停车区域及高速服务区加油加气站纳入规划保障。"
    "两项规划要素合取核验地方运输安全基础设施规划职责。"
    (fun logisticsAndParkingPlanned serviceAreaFuelStationsPlanned =>
      logisticsAndParkingPlanned.and serviceAreaFuelStationsPlanned)
    (externalFacts := ["是否对涉危化品物流园区和集中停车区域进行规划、是否对高速公路服务区加油站和加气站等进行规划。"])

/-- 第二十一条：运输基础设施规划合取全称充要条件。 -/
theorem art21_transport_infrastructure_planning_iff (lp sf : FactStatus) :
    (art21TransportInfrastructurePlanningModel.expected lp sf = .established ↔
      lp = .established ∧ sf = .established) ∧
    (art21TransportInfrastructurePlanningModel.expected lp sf = .negated ↔
      lp = .negated ∨ sf = .negated) := by
  simp [art21TransportInfrastructurePlanningModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第二十二条：生产装置及重大危险源储存设施与九类敏感目标安全距离、已建整改及选址避险规则。 -/
@[legal_model] structure SensitiveDistanceFacts where
  isProdUnitOrMajorHazardStorage : FactStatus
  isMajorHazardStorage : FactStatus
  withinAnyNineProtectedTargets : FactStatus
  isLicensedHazchemDockException : FactStatus
  distanceMeetsStateRule : FactStatus
  isExistingFacility : FactStatus
  needsConvertStopRelocateClose : FactStatus
  avoidsSeismicFloodGeoFireZone : FactStatus

/-- 第二十二条：核验（1）第一款安全距离合规（依法经许可从事危化品装卸的码头不触发第（四）项码头距离冲突）；
（2）第二款已建不符设施触发设区市级应急管理部门限期整改；
（3）第二款需转产/停产/搬迁/关闭时须由设区市级本级人民政府决定；
（4）第三款构成重大危险源的储存设施选址避开地震活动断层及洪灾/地质/森林草原火灾易发区。 -/
@[legal_model] def art22SensitiveDistanceAndSitingModel :
    LegalModel (SensitiveDistanceFacts → FactStatus × FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 22, "1"⟩
      "危险化学品生产装置或者储存数量构成重大危险源的危险化学品储存设施，与下列场所、设施、区域的安全距离应当符合国家有关规定：")
    "危化品生产装置或重大危险源储存设施与九类敏感目标须保持法定安全距离（依法许可危化品装卸码头除外）；已建不符者由设区市级应急管理部门监督限期整改，需转产停产搬迁关闭者由本级人民政府决定；重大危险源储存设施选址须避开地震断层及灾害易发区。"
    "四元组分别刻画（1）安全距离合规；（2）触发限期整改；（3）触发本级政府决定转产停产搬迁关闭；（4）重大危险源储存设施避险选址合规。"
    (fun f =>
      let subjectToTarget := f.isProdUnitOrMajorHazardStorage.and
        (f.withinAnyNineProtectedTargets.and f.isLicensedHazchemDockException.not)
      let distOk := subjectToTarget.not.or f.distanceMeetsStateRule
      let nonCompliantExisting := subjectToTarget.and (f.distanceMeetsStateRule.not.and f.isExistingFacility)
      let govtClosureDecision := nonCompliantExisting.and f.needsConvertStopRelocateClose
      let sitingOk := f.isMajorHazardStorage.not.or f.avoidsSeismicFloodGeoFireZone
      (distOk, nonCompliantExisting, govtClosureDecision, sitingOk))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 22, "1.1"⟩ "（一）居住区以及商业中心、公园等人员密集场所；")
        "第一款第一项：居住区与人员密集场所。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 22, "1.2"⟩ "（二）学校、医院、影剧院、体育场馆等公共设施；")
        "第一款第二项：学校医院等公共设施。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 22, "1.3"⟩ "（三）饮用水水源、水厂以及饮用水水源保护区；")
        "第一款第三项：饮用水水源及保护区。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 22, "1.4"⟩
        "（四）车站、码头（依法经许可从事危险化学品装卸作业的除外）、机场以及通信干线、通信枢纽、铁路线路、道路交通干线、水路交通干线、地铁风亭以及地铁站出入口；")
        "第一款第四项：交通通信设施及许可危化品装卸码头例外。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 22, "1.5"⟩
        "（五）生态保护红线、自然保护地、永久基本农田、基本草原、种质资源库（场、区、圃）、畜禽规模化养殖场、渔业水域以及种子、种畜禽、水产苗种生产基地；")
        "第一款第五项：生态保护与农林牧渔重点区。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 22, "1.6"⟩ "（六）河流、湖泊、水库、海洋、重要调水输水线路、蓄滞洪区；")
        "第一款第六项：水体与重要调水蓄滞洪区。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 22, "1.7"⟩ "（七）军事禁区、军事管理区以及有关军事设施；")
        "第一款第七项：军事禁区与军事设施。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 22, "1.8"⟩ "（八）核设施；")
        "第一款第八项：核设施。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 22, "1.9"⟩ "（九）法律、行政法规规定的其他场所、设施、区域。")
        "第一款第九项：法定其他敏感目标。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 22, "2"⟩
        "已建的危险化学品生产装置或者储存数量构成重大危险源的危险化学品储存设施不符合前款规定的，由所在地设区的市级人民政府应急管理部门会同有关部门监督其所属单位在规定期限内进行整改；需要转产、停产、搬迁、关闭的，由本级人民政府决定并组织实施。")
        "第二款：已建不符设施设区市级应急管理部门限期整改与本级政府决定转产停产搬迁关闭。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 22, "3"⟩
        "储存数量构成重大危险源的危险化学品储存设施的选址，应当避开地震活动断层和容易发生洪灾、地质灾害、森林草原火灾的区域。")
        "第三款：重大危险源储存设施选址避险要求。"])
    (externalFacts := ["是否属危化品生产装置或重大危险源储存设施、是否毗邻九类敏感目标、是否属依法许可危化品装卸码头例外、安全距离是否符合国家规定、是否已建、是否需转产停产搬迁关闭、选址是否避开地震断层与灾害易发区。"])

/-- 第二十二条：安全距离、已建整改、政府决定关停搬迁及避险选址四输出全称充要条件。 -/
theorem art22_sensitive_distance_and_siting_iff (f : SensitiveDistanceFacts) :
    let r := art22SensitiveDistanceAndSitingModel.expected f
    (r.1 = .established ↔
      f.isProdUnitOrMajorHazardStorage = .negated ∨
      f.withinAnyNineProtectedTargets = .negated ∨
      f.isLicensedHazchemDockException = .established ∨
      f.distanceMeetsStateRule = .established) ∧
    (r.1 = .negated ↔
      f.isProdUnitOrMajorHazardStorage = .established ∧
      f.withinAnyNineProtectedTargets = .established ∧
      f.isLicensedHazchemDockException = .negated ∧
      f.distanceMeetsStateRule = .negated) ∧
    (r.2.1 = .established ↔
      f.isProdUnitOrMajorHazardStorage = .established ∧
      f.withinAnyNineProtectedTargets = .established ∧
      f.isLicensedHazchemDockException = .negated ∧
      f.distanceMeetsStateRule = .negated ∧
      f.isExistingFacility = .established) ∧
    (r.2.1 = .negated ↔
      f.isProdUnitOrMajorHazardStorage = .negated ∨
      f.withinAnyNineProtectedTargets = .negated ∨
      f.isLicensedHazchemDockException = .established ∨
      f.distanceMeetsStateRule = .established ∨
      f.isExistingFacility = .negated) ∧
    (r.2.2.1 = .established ↔
      r.2.1 = .established ∧ f.needsConvertStopRelocateClose = .established) ∧
    (r.2.2.1 = .negated ↔
      r.2.1 = .negated ∨ f.needsConvertStopRelocateClose = .negated) ∧
    (r.2.2.2 = .established ↔
      f.isMajorHazardStorage = .negated ∨ f.avoidsSeismicFloodGeoFireZone = .established) ∧
    (r.2.2.2 = .negated ↔
      f.isMajorHazardStorage = .established ∧ f.avoidsSeismicFloodGeoFireZone = .negated) := by
  simp [art22SensitiveDistanceAndSitingModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff, and_assoc, or_assoc]

end CnLaw.Semantics.Social.HazardousChemicals.PlanningAndLayout
