import CnLaw.Semantics.Ecology.YellowRiver.Common

/-!
# 《中华人民共和国黄河保护法》第一章 总则（未认领 18 条）

本模块形式化《中华人民共和国黄河保护法》（`cn_07_022`，2022 年 10 月 30 日通过，2023 年 4 月 1 日施行）
第一章总则全部 18 条未认领条文：第 1 至 12 条、第 14 至 19 条（第 13 条应急调度沿用 `main` 既有
`CnLaw.Semantics.Ecology.YellowRiver.WaterControl`，本模块不重复建模或登记）。

核心建模内容：
1. **适用范围与九省区流域界定**（第 1–3 条）：以 `YellowRiverProvince` 精确枚举九省区（青海、四川、甘肃、
   宁夏、内蒙古、山西、陕西、河南、山东）及其干流、支流、湖泊集水区域相关县级行政区域，区分本法优先适用与
   未作规定时衔接其他有关法律；
2. **治理体制与协同机制**（第 4–7 条）：黄河流域统筹协调机制、省级协调机制、国务院有关部门分工、
   黄河水利委员会（流域管理机构）与流域生态环境监督管理机构、县级以上地方政府及省际河湖长联席会议、
   多部门标准体系；
3. **水资源刚性约束、节水与防洪体系**（第 8–10 条）：“四水四定”刚性约束、三领域节水与防汛抗旱防凌联动；
4. **五部门基础调查公布、监测预警、专家咨询与信息共享**（第 11–12、14–15 条）：
   精确区分自然资源、野生动物、生态环境、林草（荒漠化沙化）与水行政（水土流失）五条调查公布法定路径；
5. **科技创新、黄河文化、宣传舆论监督与社会参与表彰**（第 16–19 条）。

全部外部事实采用三态 `FactStatus`，全量公开定理覆盖全部输出字段的 `.established` 与 `.negated` 充要刻画，
确保未核定事实严格保持 `.undetermined`。
-/

namespace CnLaw.Semantics.Ecology.YellowRiverProtectionDisjoint.GeneralAndGovernance

open CnLaw CnLaw.Organization CnLaw.LegalModel
open CnLaw.Semantics.Ecology.YellowRiverProtectionDisjoint

/-! ## 第 1 条：立法目的与综合目标契合 -/

@[legal_model] structure Art1Facts where
  protectsBasinEcology : FactStatus
  ensuresYellowRiverSafety : FactStatus
  promotesEfficientWaterUse : FactStatus
  advancesQualityDevelopment : FactStatus
  preservesYellowRiverCulture : FactStatus
  deriving DecidableEq

@[legal_model] structure Art1Result where
  alignsWithStatutoryPurpose : FactStatus
  deriving DecidableEq

/-- 第 1 条：加强黄河流域生态环境保护、保障黄河安澜、推进水资源节约集约利用、推动高质量发展与保护传承弘扬黄河文化五项立法目的。 -/
@[legal_model] def art1LegislativePurpose : LegalModel (Art1Facts → Art1Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 1 "1"
      "为了加强黄河流域生态环境保护，保障黄河安澜，推进水资源节约集约利用，推动高质量发展，保护传承弘扬黄河文化，实现人与自然和谐共生、中华民族永续发展，制定本法。")
    "立法目的统摄生态环境保护、黄河安澜、水资源节约集约利用、高质量发展与黄河文化保护传承弘扬五个维度。"
    "仅用于检验政策或活动是否同时契合五项立法目的；不直接创设具体行政处罚。"
    (fun f =>
      { alignsWithStatutoryPurpose := FactStatus.all
          [f.protectsBasinEcology, f.ensuresYellowRiverSafety, f.promotesEfficientWaterUse,
           f.advancesQualityDevelopment, f.preservesYellowRiverCulture] })
    (externalFacts := ["待评活动或政策对五项法定立法目标的契合状态。"])

theorem art1_legislative_purpose_iff (f : Art1Facts) :
    ((art1LegislativePurpose.expected f).alignsWithStatutoryPurpose = .established ↔
      f.protectsBasinEcology = .established ∧ f.ensuresYellowRiverSafety = .established ∧
      f.promotesEfficientWaterUse = .established ∧ f.advancesQualityDevelopment = .established ∧
      f.preservesYellowRiverCulture = .established) ∧
    ((art1LegislativePurpose.expected f).alignsWithStatutoryPurpose = .negated ↔
      f.protectsBasinEcology = .negated ∨ f.ensuresYellowRiverSafety = .negated ∨
      f.promotesEfficientWaterUse = .negated ∨ f.advancesQualityDevelopment = .negated ∨
      f.preservesYellowRiverCulture = .negated) := by
  simp [art1LegislativePurpose, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 2 条：本法适用范围与九省区流域集水区界定 -/

/-- 第 2 条第 2 款明列的黄河流域九省、自治区。 -/
@[legal_model, legal_non_action] inductive YellowRiverProvince where
  | qinghai | sichuan | gansu | ningxia | innerMongolia
  | shanxi | shaanxi | henan | shandong
  deriving DecidableEq

@[legal_model] def art2BasinProvinces : LegalModel (List YellowRiverProvince) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 2 "2"
      "本法所称黄河流域，是指黄河干流、支流和湖泊的集水区域所涉及的青海省、四川省、甘肃省、宁夏回族自治区、内蒙古自治区、山西省、陕西省、河南省、山东省的相关县级行政区域。")
    "本法所称黄河流域限定于干流、支流和湖泊集水区域涉及的九省、自治区相关县级行政区域。"
    "仅列出九省区主体范围；具体县级行政区域须位于集水区域内，不自动包含九省区非集水区供水县。"
    [.qinghai, .sichuan, .gansu, .ningxia, .innerMongolia, .shanxi, .shaanxi, .henan, .shandong]

@[legal_model] def art2BasinProvinceTerms : LegalModel.EnumerationMapping art2BasinProvinces :=
  art2BasinProvinces.mapAtoms
    [("青海省", .qinghai), ("四川省", .sichuan), ("甘肃省", .gansu),
     ("宁夏回族自治区", .ningxia), ("内蒙古自治区", .innerMongolia),
     ("山西省", .shanxi), ("陕西省", .shaanxi), ("河南省", .henan), ("山东省", .shandong)]

@[legal_model] structure Art2Facts where
  province : Option YellowRiverProvince
  inCatchmentCounty : FactStatus
  isEcoProtectionOrQualityActivity : FactStatus
  thisLawHasSpecificProvision : FactStatus
  deriving DecidableEq

@[legal_model] structure Art2Result where
  withinYellowRiverBasin : FactStatus
  thisLawDirectlyApplies : FactStatus
  otherRelevantLawsApply : FactStatus
  deriving DecidableEq

/-- 第 2 条：流域地理范围界定、本法直接适用与未作规定时衔接其他有关法律。 -/
@[legal_model] def art2ScopeAndFallback : LegalModel (Art2Facts → Art2Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 2 "1"
      "黄河流域生态保护和高质量发展各类活动，适用本法；本法未作规定的，适用其他有关法律的规定。")
    "位于九省区集水区域相关县级行政区域内的生态保护和高质量发展活动适用本法；本法未作规定的，适用其他有关法律。"
    "区分法定黄河流域集水区与第 52、53 条另行扩及的流域外黄河供水区。"
    (fun f =>
      let inProvince : FactStatus := match f.province with
        | some p => FactStatus.ofBool (decide (p ∈ art2BasinProvinces.expected))
        | none => .undetermined
      let inBasin := inProvince.and f.inCatchmentCounty
      let governed := inBasin.and f.isEcoProtectionOrQualityActivity
      { withinYellowRiverBasin := inBasin
        thisLawDirectlyApplies := governed.and f.thisLawHasSpecificProvision
        otherRelevantLawsApply := governed.and f.thisLawHasSpecificProvision.not })
    (supporting := [.related art2BasinProvinces.reading.source "第 2 条第 2 款界定黄河流域九省区集水区域范围"])
    (externalFacts := ["所在省级行政区、是否属于干流/支流/湖泊集水区域相关县级行政区域、活动性质及本法有无具体规定。"])

theorem art2_scope_and_fallback_iff (f : Art2Facts) :
    ((art2ScopeAndFallback.expected f).withinYellowRiverBasin = .established ↔
      f.province.isSome = true ∧ f.inCatchmentCounty = .established) ∧
    ((art2ScopeAndFallback.expected f).withinYellowRiverBasin = .negated ↔
      f.inCatchmentCounty = .negated) ∧
    ((art2ScopeAndFallback.expected f).thisLawDirectlyApplies = .established ↔
      f.province.isSome = true ∧ f.inCatchmentCounty = .established ∧
      f.isEcoProtectionOrQualityActivity = .established ∧ f.thisLawHasSpecificProvision = .established) ∧
    ((art2ScopeAndFallback.expected f).thisLawDirectlyApplies = .negated ↔
      f.inCatchmentCounty = .negated ∨ f.isEcoProtectionOrQualityActivity = .negated ∨
      f.thisLawHasSpecificProvision = .negated) ∧
    ((art2ScopeAndFallback.expected f).otherRelevantLawsApply = .established ↔
      f.province.isSome = true ∧ f.inCatchmentCounty = .established ∧
      f.isEcoProtectionOrQualityActivity = .established ∧ f.thisLawHasSpecificProvision = .negated) ∧
    ((art2ScopeAndFallback.expected f).otherRelevantLawsApply = .negated ↔
      f.inCatchmentCounty = .negated ∨ f.isEcoProtectionOrQualityActivity = .negated ∨
      f.thisLawHasSpecificProvision = .established) := by
  cases hp : f.province with
  | none =>
    simp [art2ScopeAndFallback, LegalModel.literal, hp, FactStatus.and_eq_established_iff,
      fs_and_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff, or_assoc]
  | some p =>
    have hmem : p ∈ art2BasinProvinces.expected := by cases p <;> decide
    simp [art2ScopeAndFallback, LegalModel.literal, hp, hmem, FactStatus.ofBool,
      FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
      fs_not_eq_established_iff, fs_not_eq_negated_iff, and_assoc, or_assoc]

/-! ## 第 3 条：基本原则 -/

@[legal_model] structure Art3Facts where
  upholdsPartyLeadership : FactStatus
  prioritizesProtectionAndGovernance : FactStatus
  strengthensPollutionPrevention : FactStatus
  appliesEcoFirstAndGreenDev : FactStatus
  plansByWaterCapacityAndSaving : FactStatus
  adaptsLocallyAndClassifiesMeasures : FactStatus
  coordinatesSystematically : FactStatus
  deriving DecidableEq

@[legal_model] structure Art3Result where
  principlesSatisfied : FactStatus
  deriving DecidableEq

/-- 第 3 条：坚持党的领导、重在保护要在治理、加强污染防治及四项十六字基本原则。 -/
@[legal_model] def art3GuidingPrinciples : LegalModel (Art3Facts → Art3Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 3 "1"
      "黄河流域生态保护和高质量发展，坚持中国共产党的领导，落实重在保护、要在治理的要求，加强污染防治，贯彻生态优先、绿色发展，量水而行、节水为重，因地制宜、分类施策，统筹谋划、协同推进的原则。")
    "黄河流域生态保护和高质量发展须同时落实党的领导、重在保护要在治理、污染防治及四项基本原则。"
    "一般性原则规范，需结合具体章节制度核验。"
    (fun f =>
      { principlesSatisfied := FactStatus.all
          [f.upholdsPartyLeadership, f.prioritizesProtectionAndGovernance,
           f.strengthensPollutionPrevention, f.appliesEcoFirstAndGreenDev,
           f.plansByWaterCapacityAndSaving, f.adaptsLocallyAndClassifiesMeasures,
           f.coordinatesSystematically] })
    (externalFacts := ["七项法定基本原则的落实核查状态。"])

theorem art3_guiding_principles_iff (f : Art3Facts) :
    ((art3GuidingPrinciples.expected f).principlesSatisfied = .established ↔
      f.upholdsPartyLeadership = .established ∧ f.prioritizesProtectionAndGovernance = .established ∧
      f.strengthensPollutionPrevention = .established ∧ f.appliesEcoFirstAndGreenDev = .established ∧
      f.plansByWaterCapacityAndSaving = .established ∧ f.adaptsLocallyAndClassifiesMeasures = .established ∧
      f.coordinatesSystematically = .established) ∧
    ((art3GuidingPrinciples.expected f).principlesSatisfied = .negated ↔
      f.upholdsPartyLeadership = .negated ∨ f.prioritizesProtectionAndGovernance = .negated ∨
      f.strengthensPollutionPrevention = .negated ∨ f.appliesEcoFirstAndGreenDev = .negated ∨
      f.plansByWaterCapacityAndSaving = .negated ∨ f.adaptsLocallyAndClassifiesMeasures = .negated ∨
      f.coordinatesSystematically = .negated) := by
  simp [art3GuidingPrinciples, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 4 条：流域统筹协调机制与省级协调机制 -/

@[legal_model] structure Art4Facts where
  isMajorPolicyPlanOrProject : FactStatus
  /-- 是否属“跨地区跨部门重大事项”（已含重大性综合外核，普通跨界例行联络为 `.negated`，重大性待查为 `.undetermined`）。 -/
  isCrossRegionOrCrossDeptMatter : FactStatus
  involvesImportantWorkImplementation : FactStatus
  reviewedOrCoordinatedByMechanism : FactStatus
  inspectedByMechanism : FactStatus
  isBasinProvinceOrAutonomousRegion : FactStatus
  provincialNeedEstablished : FactStatus
  deriving DecidableEq

@[legal_model] structure Art4Result where
  centralCoordinationDutyTriggered : FactStatus
  centralCoordinationCompliant : FactStatus
  provincialMechanismPermitted : FactStatus
  deriving DecidableEq

/-- 第 4 条：国家黄河流域统筹协调机制的审议协调督促职责，及省级协调机制的裁量设立权。 -/
@[legal_model] def art4CoordinationMechanism : LegalModel (Art4Facts → Art4Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 4 "1"
      "国家建立黄河流域生态保护和高质量发展统筹协调机制（以下简称黄河流域统筹协调机制），全面指导、统筹协调黄河流域生态保护和高质量发展工作，审议黄河流域重大政策、重大规划、重大项目等，协调跨地区跨部门重大事项，督促检查相关重要工作的落实情况。")
    "重大政策规划项目或跨地区跨部门重大事项触发统筹协调机制审议协调，重要工作落实触发督促检查；省级协调机制属依需设立权限。"
    "区分国家层面强制统筹机制与第 2 款省级“可以根据需要”的授权性规范。"
    (fun f =>
      let coreNeed := f.isMajorPolicyPlanOrProject.or f.isCrossRegionOrCrossDeptMatter
      let dutyTriggered := coreNeed.or f.involvesImportantWorkImplementation
      { centralCoordinationDutyTriggered := dutyTriggered
        centralCoordinationCompliant :=
          (fsImplies coreNeed f.reviewedOrCoordinatedByMechanism).and
          (fsImplies f.involvesImportantWorkImplementation f.inspectedByMechanism)
        provincialMechanismPermitted :=
          f.isBasinProvinceOrAutonomousRegion.and f.provincialNeedEstablished })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 4 "2"
        "黄河流域省、自治区可以根据需要，建立省级协调机制，组织、协调推进本行政区域黄河流域生态保护和高质量发展工作。")
      "第 4 条第 2 款省级协调机制按需设立权限"])
    (externalFacts := ["事项重大性及跨区跨部门属性、是否已经审议协调或督促检查、省级主体资格与实际需要。"])

theorem art4_coordination_mechanism_iff (f : Art4Facts) :
    ((art4CoordinationMechanism.expected f).centralCoordinationDutyTriggered = .established ↔
      f.isMajorPolicyPlanOrProject = .established ∨ f.isCrossRegionOrCrossDeptMatter = .established ∨
      f.involvesImportantWorkImplementation = .established) ∧
    ((art4CoordinationMechanism.expected f).centralCoordinationDutyTriggered = .negated ↔
      f.isMajorPolicyPlanOrProject = .negated ∧ f.isCrossRegionOrCrossDeptMatter = .negated ∧
      f.involvesImportantWorkImplementation = .negated) ∧
    ((art4CoordinationMechanism.expected f).centralCoordinationCompliant = .established ↔
      ((f.isMajorPolicyPlanOrProject = .negated ∧ f.isCrossRegionOrCrossDeptMatter = .negated) ∨
        f.reviewedOrCoordinatedByMechanism = .established) ∧
      (f.involvesImportantWorkImplementation = .negated ∨ f.inspectedByMechanism = .established)) ∧
    ((art4CoordinationMechanism.expected f).centralCoordinationCompliant = .negated ↔
      ((f.isMajorPolicyPlanOrProject = .established ∨ f.isCrossRegionOrCrossDeptMatter = .established) ∧
        f.reviewedOrCoordinatedByMechanism = .negated) ∨
      (f.involvesImportantWorkImplementation = .established ∧ f.inspectedByMechanism = .negated)) ∧
    ((art4CoordinationMechanism.expected f).provincialMechanismPermitted = .established ↔
      f.isBasinProvinceOrAutonomousRegion = .established ∧ f.provincialNeedEstablished = .established) ∧
    ((art4CoordinationMechanism.expected f).provincialMechanismPermitted = .negated ↔
      f.isBasinProvinceOrAutonomousRegion = .negated ∨ f.provincialNeedEstablished = .negated) := by
  simp [art4CoordinationMechanism, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    fs_implies_eq_established_iff, fs_implies_eq_negated_iff, and_assoc, or_assoc]

/-! ## 第 5 条：国务院部门、流域管理机构与流域生态环境监督管理机构职责分工 -/

@[legal_model] structure Art5Facts where
  stateCouncilDeptWithinMandate : FactStatus
  isBasinWaterSupervisionMatter : FactStatus
  supportsCoordinationMechanism : FactStatus
  isBasinEcoSupervisionMatter : FactStatus
  deriving DecidableEq

@[legal_model] structure Art5Result where
  stateCouncilDeptCompetent : FactStatus
  yellowRiverConservancyCompetent : FactStatus
  basinEcoSupervisionCompetent : FactStatus
  deriving DecidableEq

/-- 第 5 条：国务院有关部门、黄河水利委员会（黄河流域管理机构）及黄河流域生态环境监督管理机构三轨职权分工。 -/
@[legal_model] def art5CentralAndBasinAgencies : LegalModel (Art5Facts → Art5Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 5 "2"
      "国务院水行政主管部门黄河水利委员会（以下简称黄河流域管理机构）及其所属管理机构，依法行使流域水行政监督管理职责，为黄河流域统筹协调机制相关工作提供支撑保障。")
    "国务院有关部门按分工履职，黄河水利委员会及其所属机构行使流域水行政监管并提供统筹支撑，流域生态环境监督管理机构行使流域生态环境监管。"
    "明确法定简称对应主体，不替代具体行政许可或处罚条文的权限分配。"
    (fun f =>
      { stateCouncilDeptCompetent := f.stateCouncilDeptWithinMandate
        yellowRiverConservancyCompetent :=
          f.isBasinWaterSupervisionMatter.or f.supportsCoordinationMechanism
        basinEcoSupervisionCompetent := f.isBasinEcoSupervisionMatter })
    (supporting :=
      [.related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 5 "1"
          "国务院有关部门按照职责分工，负责黄河流域生态保护和高质量发展相关工作。")
          "第 5 条第 1 款国务院有关部门分工",
       .related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 5 "3"
          "国务院生态环境主管部门黄河流域生态环境监督管理机构（以下简称黄河流域生态环境监督管理机构）依法开展流域生态环境监督管理相关工作。")
          "第 5 条第 3 款流域生态环境监督管理机构职责"])
    (externalFacts := ["事项归属国务院部门职责、流域水行政监管/统筹支撑或流域生态环境监管的核定状态。"])

theorem art5_central_and_basin_agencies_iff (f : Art5Facts) :
    ((art5CentralAndBasinAgencies.expected f).stateCouncilDeptCompetent = .established ↔
      f.stateCouncilDeptWithinMandate = .established) ∧
    ((art5CentralAndBasinAgencies.expected f).stateCouncilDeptCompetent = .negated ↔
      f.stateCouncilDeptWithinMandate = .negated) ∧
    ((art5CentralAndBasinAgencies.expected f).yellowRiverConservancyCompetent = .established ↔
      f.isBasinWaterSupervisionMatter = .established ∨ f.supportsCoordinationMechanism = .established) ∧
    ((art5CentralAndBasinAgencies.expected f).yellowRiverConservancyCompetent = .negated ↔
      f.isBasinWaterSupervisionMatter = .negated ∧ f.supportsCoordinationMechanism = .negated) ∧
    ((art5CentralAndBasinAgencies.expected f).basinEcoSupervisionCompetent = .established ↔
      f.isBasinEcoSupervisionMatter = .established) ∧
    ((art5CentralAndBasinAgencies.expected f).basinEcoSupervisionCompetent = .negated ↔
      f.isBasinEcoSupervisionMatter = .negated) := by
  simp [art5CentralAndBasinAgencies, LegalModel.literal,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-! ## 第 6 条：地方政府属地责任、区域立法规划执法协作与省际河湖长制 -/

@[legal_model] structure Art6Facts where
  isCountyOrAboveBasinGov : FactStatus
  withinOwnJurisdiction : FactStatus
  deptWithinDivision : FactStatus
  localCollaborationNeeded : FactStatus
  isRiverLakeManagementMatter : FactStatus
  deriving DecidableEq

@[legal_model] structure Art6Result where
  localGovPrimaryDuty : FactStatus
  localDeptDuty : FactStatus
  interLocalCollaborationPermitted : FactStatus
  riverLakeChiefDuty : FactStatus
  deriving DecidableEq

/-- 第 6 条：县级以上地方政府及部门属地职责、跨地方立法规划执法协作及省际河湖长联席会议与河湖长制。 -/
@[legal_model] def art6LocalGovAndRiverLakeChiefs : LegalModel (Art6Facts → Art6Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 6 "1"
      "黄河流域县级以上地方人民政府负责本行政区域黄河流域生态保护和高质量发展工作。")
    "流域县级以上地方政府及有关部门分别负责本行政区域工作；相关地方可按需开展立法、规划、执法协作；河湖长负责河湖管护。"
    "区分法定属地责任（第 1、2 款）、按需区域协作（第 3 款）与河湖长管护职责（第 4 款）。"
    (fun f =>
      { localGovPrimaryDuty := f.isCountyOrAboveBasinGov.and f.withinOwnJurisdiction
        localDeptDuty := FactStatus.all [f.isCountyOrAboveBasinGov, f.withinOwnJurisdiction, f.deptWithinDivision]
        interLocalCollaborationPermitted := f.localCollaborationNeeded
        riverLakeChiefDuty := f.isRiverLakeManagementMatter })
    (supporting :=
      [.related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 6 "2"
          "黄河流域县级以上地方人民政府有关部门按照职责分工，负责本行政区域黄河流域生态保护和高质量发展相关工作。")
          "第 6 条第 2 款地方部门职责分工",
       .related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 6 "3"
          "黄河流域相关地方根据需要在地方性法规和地方政府规章制定、规划编制、监督执法等方面加强协作，协同推进黄河流域生态保护和高质量发展。")
          "第 6 条第 3 款地方协同协作",
       .related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 6 "4"
          "黄河流域建立省际河湖长联席会议制度。各级河湖长负责河道、湖泊管理和保护相关工作。")
          "第 6 条第 4 款省际河湖长联席会议与河湖长职责"])
    (externalFacts := ["地方政府层级及辖区归属、部门分工、地方协作需求及是否涉河道湖泊管理保护。"])

theorem art6_local_gov_and_river_lake_chiefs_iff (f : Art6Facts) :
    ((art6LocalGovAndRiverLakeChiefs.expected f).localGovPrimaryDuty = .established ↔
      f.isCountyOrAboveBasinGov = .established ∧ f.withinOwnJurisdiction = .established) ∧
    ((art6LocalGovAndRiverLakeChiefs.expected f).localGovPrimaryDuty = .negated ↔
      f.isCountyOrAboveBasinGov = .negated ∨ f.withinOwnJurisdiction = .negated) ∧
    ((art6LocalGovAndRiverLakeChiefs.expected f).localDeptDuty = .established ↔
      f.isCountyOrAboveBasinGov = .established ∧ f.withinOwnJurisdiction = .established ∧
      f.deptWithinDivision = .established) ∧
    ((art6LocalGovAndRiverLakeChiefs.expected f).localDeptDuty = .negated ↔
      f.isCountyOrAboveBasinGov = .negated ∨ f.withinOwnJurisdiction = .negated ∨
      f.deptWithinDivision = .negated) ∧
    ((art6LocalGovAndRiverLakeChiefs.expected f).interLocalCollaborationPermitted = .established ↔
      f.localCollaborationNeeded = .established) ∧
    ((art6LocalGovAndRiverLakeChiefs.expected f).interLocalCollaborationPermitted = .negated ↔
      f.localCollaborationNeeded = .negated) ∧
    ((art6LocalGovAndRiverLakeChiefs.expected f).riverLakeChiefDuty = .established ↔
      f.isRiverLakeManagementMatter = .established) ∧
    ((art6LocalGovAndRiverLakeChiefs.expected f).riverLakeChiefDuty = .negated ↔
      f.isRiverLakeManagementMatter = .negated) := by
  simp [art6LocalGovAndRiverLakeChiefs, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 7 条：黄河流域标准体系建设 -/

@[legal_model] structure Art7Facts where
  isCompetentStateCouncilDept : FactStatus
  isListedStandardDomain : FactStatus
  standardSystemEstablishedAndSound : FactStatus
  deriving DecidableEq

@[legal_model] structure Art7Result where
  standardSettingDutyTriggered : FactStatus
  standardSystemCompliant : FactStatus
  deriving DecidableEq

/-- 第 7 条：国务院十类主管部门按职责分工建立健全黄河流域十类专业标准体系。 -/
@[legal_model] def art7StandardSystem : LegalModel (Art7Facts → Art7Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 7 "1"
      "国务院水行政、生态环境、自然资源、住房和城乡建设、农业农村、发展改革、应急管理、林业和草原、文化和旅游、标准化等主管部门按照职责分工，建立健全黄河流域水资源节约集约利用、水沙调控、防汛抗旱、水土保持、水文、水环境质量和污染物排放、生态保护与修复、自然资源调查监测评价、生物多样性保护、文化遗产保护等标准体系。")
    "国务院水行政等十类主管部门按分工对水资源节约集约利用、水沙调控等流域标准领域负有建标健全义务。"
    "不替代具体强制性用水定额（第 52 条）或水环境/排放标准（第 73、74 条）的制定程序。"
    (fun f =>
      let trig := f.isCompetentStateCouncilDept.and f.isListedStandardDomain
      { standardSettingDutyTriggered := trig
        standardSystemCompliant := fsImplies trig f.standardSystemEstablishedAndSound })
    (externalFacts := ["部门职权范围、是否属于流域标准领域及标准体系健全状态。"])

theorem art7_standard_system_iff (f : Art7Facts) :
    ((art7StandardSystem.expected f).standardSettingDutyTriggered = .established ↔
      f.isCompetentStateCouncilDept = .established ∧ f.isListedStandardDomain = .established) ∧
    ((art7StandardSystem.expected f).standardSettingDutyTriggered = .negated ↔
      f.isCompetentStateCouncilDept = .negated ∨ f.isListedStandardDomain = .negated) ∧
    ((art7StandardSystem.expected f).standardSystemCompliant = .established ↔
      f.isCompetentStateCouncilDept = .negated ∨ f.isListedStandardDomain = .negated ∨
      f.standardSystemEstablishedAndSound = .established) ∧
    ((art7StandardSystem.expected f).standardSystemCompliant = .negated ↔
      f.isCompetentStateCouncilDept = .established ∧ f.isListedStandardDomain = .established ∧
      f.standardSystemEstablishedAndSound = .negated) := by
  simp [art7StandardSystem, LegalModel.literal, FactStatus.and_eq_established_iff,
    fs_and_eq_negated_iff, fs_implies_eq_established_iff, fs_implies_eq_negated_iff,
    and_assoc, or_assoc]

/-! ## 第 8 条：水资源刚性约束制度（“四水四定”） -/

@[legal_model] structure Art8Facts where
  inYellowRiverBasin : FactStatus
  citySizedByWater : FactStatus
  landSizedByWater : FactStatus
  populationSizedByWater : FactStatus
  industrySizedByWater : FactStatus
  localGovImplementsPerNationalRules : FactStatus
  deriving DecidableEq

@[legal_model] structure Art8Result where
  rigidConstraintSatisfied : FactStatus
  localImplementationCompliant : FactStatus
  deriving DecidableEq

/-- 第 8 条：以水定城、以水定地、以水定人、以水定产水资源刚性约束制度及地方组织实施。 -/
@[legal_model] def art8RigidWaterConstraint : LegalModel (Art8Facts → Art8Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 8 "1"
      "国家在黄河流域实行水资源刚性约束制度，坚持以水定城、以水定地、以水定人、以水定产，优化国土空间开发保护格局，促进人口和城市科学合理布局，构建与水资源承载能力相适应的现代产业体系。")
    "黄河流域须全面落实以水定城、定地、定人、定产四项刚性约束，流域县级以上地方政府按国家规定组织实施。"
    "第 8 条确立刚性约束总要求；具体控制指标由第 24、48、49、51、52 条细化。"
    (fun f =>
      let fourMatches := FactStatus.all
        [f.citySizedByWater, f.landSizedByWater, f.populationSizedByWater, f.industrySizedByWater]
      { rigidConstraintSatisfied := fsImplies f.inYellowRiverBasin fourMatches
        localImplementationCompliant := fsImplies f.inYellowRiverBasin f.localGovImplementsPerNationalRules })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 8 "2"
        "黄河流域县级以上地方人民政府按照国家有关规定，在本行政区域组织实施水资源刚性约束制度。")
      "第 8 条第 2 款地方组织实施义务"])
    (externalFacts := ["是否在黄河流域、四水四定匹配状态及地方政府按国家规定实施情况。"])

theorem art8_rigid_water_constraint_iff (f : Art8Facts) :
    ((art8RigidWaterConstraint.expected f).rigidConstraintSatisfied = .established ↔
      f.inYellowRiverBasin = .negated ∨
      (f.citySizedByWater = .established ∧ f.landSizedByWater = .established ∧
       f.populationSizedByWater = .established ∧ f.industrySizedByWater = .established)) ∧
    ((art8RigidWaterConstraint.expected f).rigidConstraintSatisfied = .negated ↔
      f.inYellowRiverBasin = .established ∧
      (f.citySizedByWater = .negated ∨ f.landSizedByWater = .negated ∨
       f.populationSizedByWater = .negated ∨ f.industrySizedByWater = .negated)) ∧
    ((art8RigidWaterConstraint.expected f).localImplementationCompliant = .established ↔
      f.inYellowRiverBasin = .negated ∨ f.localGovImplementsPerNationalRules = .established) ∧
    ((art8RigidWaterConstraint.expected f).localImplementationCompliant = .negated ↔
      f.inYellowRiverBasin = .established ∧ f.localGovImplementsPerNationalRules = .negated) := by
  simp [art8RigidWaterConstraint, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_implies_eq_established_iff, fs_implies_eq_negated_iff]

/-! ## 第 9 条：三领域节水与节水型社会建设 -/

@[legal_model] structure Art9Facts where
  agricultureWaterEfficiencyEnhanced : FactStatus
  industryWaterSavingAndEmissionCut : FactStatus
  urbanWaterLossReduced : FactStatus
  advancedSavingTechPromoted : FactStatus
  deriving DecidableEq

@[legal_model] structure Art9Result where
  waterSavingSocietyAligned : FactStatus
  deriving DecidableEq

/-- 第 9 条：农业节水增效、工业节水减排、城镇节水降损及先进节水技术推广。 -/
@[legal_model] def art9WaterSavingSociety : LegalModel (Art9Facts → Art9Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 9 "1"
      "国家在黄河流域强化农业节水增效、工业节水减排和城镇节水降损措施，鼓励、推广使用先进节水技术，加快形成节水型生产、生活方式，有效实现水资源节约集约利用，推进节水型社会建设。")
    "农业、工业、城镇三领域节水措施与先进节水技术推广共同构成流域节水型社会建设要求。"
    "总则性要求；具体深层地下水禁令与强制定额分见第 52、55 条。"
    (fun f =>
      { waterSavingSocietyAligned := FactStatus.all
          [f.agricultureWaterEfficiencyEnhanced, f.industryWaterSavingAndEmissionCut,
           f.urbanWaterLossReduced, f.advancedSavingTechPromoted] })
    (externalFacts := ["农业、工业、城镇节水措施及先进节水技术推广落实情况。"])

theorem art9_water_saving_society_iff (f : Art9Facts) :
    ((art9WaterSavingSociety.expected f).waterSavingSocietyAligned = .established ↔
      f.agricultureWaterEfficiencyEnhanced = .established ∧
      f.industryWaterSavingAndEmissionCut = .established ∧
      f.urbanWaterLossReduced = .established ∧ f.advancedSavingTechPromoted = .established) ∧
    ((art9WaterSavingSociety.expected f).waterSavingSocietyAligned = .negated ↔
      f.agricultureWaterEfficiencyEnhanced = .negated ∨
      f.industryWaterSavingAndEmissionCut = .negated ∨
      f.urbanWaterLossReduced = .negated ∨ f.advancedSavingTechPromoted = .negated) := by
  simp [art9WaterSavingSociety, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 10 条：干支流防洪体系统筹与上中下游防汛抗旱防凌联动 -/

@[legal_model] structure Art10Facts where
  mainAndTributaryFloodSystemCoordinated : FactStatus
  basinAndInterBasinSynergyMaintained : FactStatus
  upperMiddleLowerLinkageActive : FactStatus
  timelyAssessmentConducted : FactStatus
  deriving DecidableEq

@[legal_model] structure Art10Result where
  floodDefenseSystemCompliant : FactStatus
  deriving DecidableEq

/-- 第 10 条：统筹干支流防洪体系、流域间协同、上中下游防汛抗旱防凌联动与适时评估。 -/
@[legal_model] def art10FloodDefenseSystem : LegalModel (Art10Facts → Art10Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 10 "1"
      "国家统筹黄河干支流防洪体系建设，加强流域及流域间防洪体系协同，推进黄河上中下游防汛抗旱、防凌联动，构建科学高效的综合性防洪减灾体系，并适时组织评估，有效提升黄河流域防治洪涝等灾害的能力。")
    "干支流统筹、流域及流域间协同、上中下游防汛抗旱防凌联动与适时评估共同构成综合性防洪减灾体系要求。"
    "总则性体系要求；具体调度审批权限见第 60 至 65 条。"
    (fun f =>
      { floodDefenseSystemCompliant := FactStatus.all
          [f.mainAndTributaryFloodSystemCoordinated, f.basinAndInterBasinSynergyMaintained,
           f.upperMiddleLowerLinkageActive, f.timelyAssessmentConducted] })
    (externalFacts := ["防洪体系统筹、协同、三段联动与评估落实情况。"])

theorem art10_flood_defense_system_iff (f : Art10Facts) :
    ((art10FloodDefenseSystem.expected f).floodDefenseSystemCompliant = .established ↔
      f.mainAndTributaryFloodSystemCoordinated = .established ∧
      f.basinAndInterBasinSynergyMaintained = .established ∧
      f.upperMiddleLowerLinkageActive = .established ∧
      f.timelyAssessmentConducted = .established) ∧
    ((art10FloodDefenseSystem.expected f).floodDefenseSystemCompliant = .negated ↔
      f.mainAndTributaryFloodSystemCoordinated = .negated ∨
      f.basinAndInterBasinSynergyMaintained = .negated ∨
      f.upperMiddleLowerLinkageActive = .negated ∨
      f.timelyAssessmentConducted = .negated) := by
  simp [art10FloodDefenseSystem, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 11 条：五条中央专项调查评估与社会公布义务 -/

/-- 第 11 条五款分别对应的五项法定调查监测评估类型。 -/
@[legal_model, legal_non_action] inductive BaselineSurveyTrack where
  | naturalResources
  | wildlifeHabitat
  | ecologicalStatus
  | desertificationSandification
  | soilWaterErosion
  deriving DecidableEq

@[legal_model] def art11SurveyTracks : LegalModel (List BaselineSurveyTrack) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 11 "1"
      "国务院自然资源主管部门应当会同国务院有关部门定期组织开展黄河流域土地、矿产、水流、森林、草原、湿地等自然资源状况调查，建立资源基础数据库，开展资源环境承载能力评价，并向社会公布黄河流域自然资源状况。")
    "第 11 条五款分别配置自然资源、野生动物、生态状况、荒漠化沙化与水土流失五项法定调查监测及公开职责。"
    "各款主管部门、会同要求与建库建档要求不同，不得混同。"
    [.naturalResources, .wildlifeHabitat, .ecologicalStatus, .desertificationSandification, .soilWaterErosion]
    (supporting :=
      [.related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 11 "2"
          "国务院野生动物保护主管部门应当定期组织开展黄河流域野生动物及其栖息地状况普查，或者根据需要组织开展专项调查，建立野生动物资源档案，并向社会公布黄河流域野生动物资源状况。")
          "第 11 条第 2 款野生动物普查与档案公布",
       .related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 11 "3"
          "国务院生态环境主管部门应当定期组织开展黄河流域生态状况评估，并向社会公布黄河流域生态状况。")
          "第 11 条第 3 款生态状况定期评估与公布",
       .related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 11 "4"
          "国务院林业和草原主管部门应当会同国务院有关部门组织开展黄河流域土地荒漠化、沙化调查监测，并定期向社会公布调查监测结果。")
          "第 11 条第 4 款荒漠化沙化调查监测与公布",
       .related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 11 "5"
          "国务院水行政主管部门应当组织开展黄河流域水土流失调查监测，并定期向社会公布调查监测结果。")
          "第 11 条第 5 款水土流失调查监测与公布"])

@[legal_model] def art11SurveyTrackTerms : LegalModel.EnumerationMapping art11SurveyTracks :=
  art11SurveyTracks.mapAtoms
    [("自然资源状况调查", .naturalResources),
     ("野生动物及其栖息地状况普查", .wildlifeHabitat),
     ("生态状况评估", .ecologicalStatus),
     ("土地荒漠化、沙化调查监测", .desertificationSandification),
     ("水土流失调查监测", .soilWaterErosion)]

@[legal_model] structure Art11Facts where
  track : Option BaselineSurveyTrack
  leadAuthorityCorrect : FactStatus
  jointDeptCoordinated : FactStatus
  surveyOrAssessmentConducted : FactStatus
  databaseOrArchiveAndEvalCompleted : FactStatus
  publiclyDisclosed : FactStatus
  deriving DecidableEq

@[legal_model] structure Art11Result where
  surveyDutyCompliant : FactStatus
  jointCoordinationRequired : FactStatus
  deriving DecidableEq

/-- 第 11 条：五款差异化调查监测与公开义务核验（第 1、4 款要求“会同国务院有关部门”，第 1 款建库并评承载力，第 2 款建档案，全五款均须向社会公布）。 -/
@[legal_model] def art11BaselineSurveys : LegalModel (Art11Facts → Art11Result) :=
  LegalModel.literal
    art11SurveyTracks.reading.source
    "五类调查监测均须由对应法定主管部门组织并向社会公布；其中自然资源（第 1 款）与荒漠化沙化（第 4 款）明确要求会同国务院有关部门，第 1 款另须建库及评价承载能力，第 2 款另须建立野生动物资源档案。"
    "精确刻画五款之间会同与建库建档义务的结构差异。"
    (fun f =>
      match f.track with
      | none => { surveyDutyCompliant := .undetermined, jointCoordinationRequired := .undetermined }
      | some .naturalResources =>
        { surveyDutyCompliant := FactStatus.all
            [f.leadAuthorityCorrect, f.jointDeptCoordinated, f.surveyOrAssessmentConducted,
             f.databaseOrArchiveAndEvalCompleted, f.publiclyDisclosed]
          jointCoordinationRequired := .established }
      | some .wildlifeHabitat =>
        { surveyDutyCompliant := FactStatus.all
            [f.leadAuthorityCorrect, f.surveyOrAssessmentConducted,
             f.databaseOrArchiveAndEvalCompleted, f.publiclyDisclosed]
          jointCoordinationRequired := .negated }
      | some .ecologicalStatus =>
        { surveyDutyCompliant := FactStatus.all
            [f.leadAuthorityCorrect, f.surveyOrAssessmentConducted, f.publiclyDisclosed]
          jointCoordinationRequired := .negated }
      | some .desertificationSandification =>
        { surveyDutyCompliant := FactStatus.all
            [f.leadAuthorityCorrect, f.jointDeptCoordinated, f.surveyOrAssessmentConducted,
             f.publiclyDisclosed]
          jointCoordinationRequired := .established }
      | some .soilWaterErosion =>
        { surveyDutyCompliant := FactStatus.all
            [f.leadAuthorityCorrect, f.surveyOrAssessmentConducted, f.publiclyDisclosed]
          jointCoordinationRequired := .negated })
    (supporting := art11SurveyTracks.reading.supporting)
    (externalFacts := ["调查类别、牵头主管部门身份、是否会同有关部门、调查/评估及建库建档与社会公布情况。"])

theorem art11_baseline_surveys_iff (f : Art11Facts) :
    ((art11BaselineSurveys.expected f).jointCoordinationRequired = .established ↔
      f.track = some .naturalResources ∨ f.track = some .desertificationSandification) ∧
    ((art11BaselineSurveys.expected f).jointCoordinationRequired = .negated ↔
      f.track = some .wildlifeHabitat ∨ f.track = some .ecologicalStatus ∨
      f.track = some .soilWaterErosion) ∧
    ((art11BaselineSurveys.expected f).surveyDutyCompliant = .established ↔
      (f.track = some .naturalResources ∧ f.leadAuthorityCorrect = .established ∧
        f.jointDeptCoordinated = .established ∧ f.surveyOrAssessmentConducted = .established ∧
        f.databaseOrArchiveAndEvalCompleted = .established ∧ f.publiclyDisclosed = .established) ∨
      (f.track = some .wildlifeHabitat ∧ f.leadAuthorityCorrect = .established ∧
        f.surveyOrAssessmentConducted = .established ∧
        f.databaseOrArchiveAndEvalCompleted = .established ∧ f.publiclyDisclosed = .established) ∨
      (f.track = some .ecologicalStatus ∧ f.leadAuthorityCorrect = .established ∧
        f.surveyOrAssessmentConducted = .established ∧ f.publiclyDisclosed = .established) ∨
      (f.track = some .desertificationSandification ∧ f.leadAuthorityCorrect = .established ∧
        f.jointDeptCoordinated = .established ∧ f.surveyOrAssessmentConducted = .established ∧
        f.publiclyDisclosed = .established) ∨
      (f.track = some .soilWaterErosion ∧ f.leadAuthorityCorrect = .established ∧
        f.surveyOrAssessmentConducted = .established ∧ f.publiclyDisclosed = .established)) ∧
    ((art11BaselineSurveys.expected f).surveyDutyCompliant = .negated ↔
      (f.track = some .naturalResources ∧ (f.leadAuthorityCorrect = .negated ∨
        f.jointDeptCoordinated = .negated ∨ f.surveyOrAssessmentConducted = .negated ∨
        f.databaseOrArchiveAndEvalCompleted = .negated ∨ f.publiclyDisclosed = .negated)) ∨
      (f.track = some .wildlifeHabitat ∧ (f.leadAuthorityCorrect = .negated ∨
        f.surveyOrAssessmentConducted = .negated ∨
        f.databaseOrArchiveAndEvalCompleted = .negated ∨ f.publiclyDisclosed = .negated)) ∨
      (f.track = some .ecologicalStatus ∧ (f.leadAuthorityCorrect = .negated ∨
        f.surveyOrAssessmentConducted = .negated ∨ f.publiclyDisclosed = .negated)) ∨
      (f.track = some .desertificationSandification ∧ (f.leadAuthorityCorrect = .negated ∨
        f.jointDeptCoordinated = .negated ∨ f.surveyOrAssessmentConducted = .negated ∨
        f.publiclyDisclosed = .negated)) ∨
      (f.track = some .soilWaterErosion ∧ (f.leadAuthorityCorrect = .negated ∨
        f.surveyOrAssessmentConducted = .negated ∨ f.publiclyDisclosed = .negated))) := by
  cases ht : f.track with
  | none => simp [art11BaselineSurveys, LegalModel.literal, ht]
  | some t =>
    cases t <;> simp [art11BaselineSurveys, LegalModel.literal, ht, FactStatus.all,
      FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 12 条：流域监测网络体系与生态环境风险报告预警机制 -/

@[legal_model] structure Art12Facts where
  buildsOnExistingStationsAndProjects : FactStatus
  monitoringNetworkSound : FactStatus
  riskReportingAndWarningSound : FactStatus
  deriving DecidableEq

@[legal_model] structure Art12Result where
  monitoringNetworkCompliant : FactStatus
  riskWarningMechanismCompliant : FactStatus
  deriving DecidableEq

/-- 第 12 条：基于已有台站和监测项目健全流域监测网络，并按职责分工健全生态环境风险报告和预警机制。 -/
@[legal_model] def art12MonitoringAndRiskWarning : LegalModel (Art12Facts → Art12Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 12 "1"
      "黄河流域统筹协调机制统筹协调国务院有关部门和黄河流域省级人民政府，在已经建立的台站和监测项目基础上，健全黄河流域生态环境、自然资源、水文、泥沙、荒漠化和沙化、水土保持、自然灾害、气象等监测网络体系。")
    "监测网络应在已有台站和监测项目基础上统筹健全，并同步完善生态环境风险报告和预警机制。"
    "第 13 条应急调度已于既有模块建模，此处仅核监测网络与风险预警。"
    (fun f =>
      { monitoringNetworkCompliant :=
          f.buildsOnExistingStationsAndProjects.and f.monitoringNetworkSound
        riskWarningMechanismCompliant := f.riskReportingAndWarningSound })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 12 "2"
        "国务院有关部门和黄河流域县级以上地方人民政府及其有关部门按照职责分工，健全完善生态环境风险报告和预警机制。")
      "第 12 条第 2 款生态环境风险报告和预警机制"])
    (externalFacts := ["是否依托已有台站项目、监测网络健全状态及风险报告预警机制完善状态。"])

theorem art12_monitoring_and_risk_warning_iff (f : Art12Facts) :
    ((art12MonitoringAndRiskWarning.expected f).monitoringNetworkCompliant = .established ↔
      f.buildsOnExistingStationsAndProjects = .established ∧ f.monitoringNetworkSound = .established) ∧
    ((art12MonitoringAndRiskWarning.expected f).monitoringNetworkCompliant = .negated ↔
      f.buildsOnExistingStationsAndProjects = .negated ∨ f.monitoringNetworkSound = .negated) ∧
    ((art12MonitoringAndRiskWarning.expected f).riskWarningMechanismCompliant = .established ↔
      f.riskReportingAndWarningSound = .established) ∧
    ((art12MonitoringAndRiskWarning.expected f).riskWarningMechanismCompliant = .negated ↔
      f.riskReportingAndWarningSound = .negated) := by
  simp [art12MonitoringAndRiskWarning, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 14 条：专家咨询委员会与生态系统影响第三方评估 -/

@[legal_model] structure Art14Facts where
  expertCommitteeEstablished : FactStatus
  majorPolicyPlanProjectOrTechMatter : FactStatus
  expertAdviceProvided : FactStatus
  isProjectInfraOrIndustryPlan : FactStatus
  thirdPartyEcoImpactEvaluated : FactStatus
  deriving DecidableEq

@[legal_model] structure Art14Result where
  expertConsultationCompliant : FactStatus
  thirdPartyEvaluationCompliant : FactStatus
  deriving DecidableEq

/-- 第 14 条：统筹协调机制设立专家咨询委员会提供专业咨询；有关部门与省级政府组织开展生态系统影响第三方评估论证。 -/
@[legal_model] def art14ExpertConsultationAndThirdPartyEval : LegalModel (Art14Facts → Art14Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 14 "1"
      "黄河流域统筹协调机制设立黄河流域生态保护和高质量发展专家咨询委员会，对黄河流域重大政策、重大规划、重大项目和重大科技问题等提供专业咨询。")
    "专家咨询委员会须对重大政策、规划、项目和科技问题提供专业咨询；建设项目、重要基础设施与产业布局规划须组织第三方生态影响评估论证。"
    "专业咨询与第三方评估为决策支撑程序，不替代法定审批决定。"
    (fun f =>
      { expertConsultationCompliant :=
          f.expertCommitteeEstablished.and (fsImplies f.majorPolicyPlanProjectOrTechMatter f.expertAdviceProvided)
        thirdPartyEvaluationCompliant :=
          fsImplies f.isProjectInfraOrIndustryPlan f.thirdPartyEcoImpactEvaluated })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 14 "2"
        "国务院有关部门和黄河流域省级人民政府及其有关部门按照职责分工，组织开展黄河流域建设项目、重要基础设施和产业布局相关规划等对黄河流域生态系统影响的第三方评估、分析、论证等工作。")
      "第 14 条第 2 款生态系统影响第三方评估、分析、论证"])
    (externalFacts := ["专家咨询委员会设立与咨询情况、是否属三类对象及第三方评估落实情况。"])

theorem art14_expert_consultation_and_third_party_eval_iff (f : Art14Facts) :
    ((art14ExpertConsultationAndThirdPartyEval.expected f).expertConsultationCompliant = .established ↔
      f.expertCommitteeEstablished = .established ∧
      (f.majorPolicyPlanProjectOrTechMatter = .negated ∨ f.expertAdviceProvided = .established)) ∧
    ((art14ExpertConsultationAndThirdPartyEval.expected f).expertConsultationCompliant = .negated ↔
      f.expertCommitteeEstablished = .negated ∨
      (f.majorPolicyPlanProjectOrTechMatter = .established ∧ f.expertAdviceProvided = .negated)) ∧
    ((art14ExpertConsultationAndThirdPartyEval.expected f).thirdPartyEvaluationCompliant = .established ↔
      f.isProjectInfraOrIndustryPlan = .negated ∨ f.thirdPartyEcoImpactEvaluated = .established) ∧
    ((art14ExpertConsultationAndThirdPartyEval.expected f).thirdPartyEvaluationCompliant = .negated ↔
      f.isProjectInfraOrIndustryPlan = .established ∧ f.thirdPartyEcoImpactEvaluated = .negated) := by
  simp [art14ExpertConsultationAndThirdPartyEval, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_implies_eq_established_iff, fs_implies_eq_negated_iff]

/-! ## 第 15 条：智慧黄河信息共享平台与部门省级信息共享义务 -/

@[legal_model] structure Art15Facts where
  smartPlatformEstablished : FactStatus
  holdsStatutoryBasinInfo : FactStatus
  sharedPerNationalRules : FactStatus
  deriving DecidableEq

@[legal_model] structure Art15Result where
  platformDutyCompliant : FactStatus
  agencySharingDutyCompliant : FactStatus
  deriving DecidableEq

/-- 第 15 条：建立智慧黄河信息共享平台，并要求国务院有关部门与流域省级政府及其有关部门依法共享五类信息。 -/
@[legal_model] def art15SmartYellowRiverInfoSharing : LegalModel (Art15Facts → Art15Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 15 "1"
      "黄河流域统筹协调机制统筹协调国务院有关部门和黄河流域省级人民政府，建立健全黄河流域信息共享系统，组织建立智慧黄河信息共享平台，提高科学化水平。国务院有关部门和黄河流域省级人民政府及其有关部门应当按照国家有关规定，共享黄河流域生态环境、自然资源、水土保持、防洪安全以及管理执法等信息。")
    "统筹机制须建立智慧黄河信息共享平台，国务院部门与省级政府及其部门掌握法定五类流域信息时应当按国家规定共享。"
    "信息共享须符合国家保密与数据安全等有关规定。"
    (fun f =>
      { platformDutyCompliant := f.smartPlatformEstablished
        agencySharingDutyCompliant := fsImplies f.holdsStatutoryBasinInfo f.sharedPerNationalRules })
    (externalFacts := ["平台建设状态、主体是否掌握流域五类信息及按国家规定共享状态。"])

theorem art15_smart_info_sharing_iff (f : Art15Facts) :
    ((art15SmartYellowRiverInfoSharing.expected f).platformDutyCompliant = .established ↔
      f.smartPlatformEstablished = .established) ∧
    ((art15SmartYellowRiverInfoSharing.expected f).platformDutyCompliant = .negated ↔
      f.smartPlatformEstablished = .negated) ∧
    ((art15SmartYellowRiverInfoSharing.expected f).agencySharingDutyCompliant = .established ↔
      f.holdsStatutoryBasinInfo = .negated ∨ f.sharedPerNationalRules = .established) ∧
    ((art15SmartYellowRiverInfoSharing.expected f).agencySharingDutyCompliant = .negated ↔
      f.holdsStatutoryBasinInfo = .established ∧ f.sharedPerNationalRules = .negated) := by
  simp [art15SmartYellowRiverInfoSharing, LegalModel.literal,
    fs_implies_eq_established_iff, fs_implies_eq_negated_iff]

/-! ## 第 16–19 条：科技支撑、文化弘扬、宣传舆论监督与社会参与表彰 -/

@[legal_model] structure Art16Facts where
  isPriorityBasinResearchDomain : FactStatus
  promotesCollaborativeInnovationAndTechApp : FactStatus
  deriving DecidableEq

@[legal_model] structure Art16Result where
  /-- 第 16 条鼓励支持的重大科技问题研究政策维度（独立分项评价，不以具备协同创新或推广应用价值为前置资格）。 -/
  majorResearchPolicyAligned : FactStatus
  /-- 第 16 条协同创新与先进适用技术推广应用政策维度（独立分项评价）。 -/
  collabInnovationAndTechAppPolicyAligned : FactStatus
  deriving DecidableEq

/-- 第 16 条：分项评价国家鼓励支持重大科技问题研究、加强协同创新与推广应用先进适用技术的促进型政策目标。 -/
@[legal_model] def art16SciTechInnovationSupport : LegalModel (Art16Facts → Art16Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 16 "1"
      "国家鼓励、支持开展黄河流域生态保护与修复、水资源节约集约利用、水沙运动与调控、防沙治沙、泥沙综合利用、河流动力与河床演变、水土保持、水文、气候、污染防治等方面的重大科技问题研究，加强协同创新，推动关键性技术研究，推广应用先进适用技术，提升科技创新支撑能力。")
    "本条属促进型政策条款，分项评价重大科技问题研究与协同创新/成果推广应用两项政策维度，不将协同推广设为独立基础研究获国家鼓励的前置资格门槛。"
    "促进型条款，不创设强制科研资助给付请求权，亦不对单一科研项目施加必须同时满足全部政策维度的资格限制。"
    (fun f =>
      { majorResearchPolicyAligned := f.isPriorityBasinResearchDomain
        collabInnovationAndTechAppPolicyAligned := f.promotesCollaborativeInnovationAndTechApp })
    (externalFacts := ["科研课题是否属法定重大科技问题领域、以及是否涉及协同创新或先进适用技术推广应用（分项外核）。"])

theorem art16_scitech_support_iff (f : Art16Facts) :
    ((art16SciTechInnovationSupport.expected f).majorResearchPolicyAligned = .established ↔
      f.isPriorityBasinResearchDomain = .established) ∧
    ((art16SciTechInnovationSupport.expected f).majorResearchPolicyAligned = .negated ↔
      f.isPriorityBasinResearchDomain = .negated) ∧
    ((art16SciTechInnovationSupport.expected f).collabInnovationAndTechAppPolicyAligned = .established ↔
      f.promotesCollaborativeInnovationAndTechApp = .established) ∧
    ((art16SciTechInnovationSupport.expected f).collabInnovationAndTechAppPolicyAligned = .negated ↔
      f.promotesCollaborativeInnovationAndTechApp = .negated) := by
  simp [art16SciTechInnovationSupport, LegalModel.literal]

@[legal_model] structure Art17Facts where
  systematicallyProtectsHeritage : FactStatus
  researchesCulturalLineageAndValue : FactStatus
  forgesSharedNationalIdentity : FactStatus
  deriving DecidableEq

@[legal_model] structure Art17Result where
  culturalProtectionAligned : FactStatus
  deriving DecidableEq

/-- 第 17 条：系统保护黄河文化遗产、研究脉络阐发内涵价值、铸牢中华民族共同体意识。 -/
@[legal_model] def art17YellowRiverCulturePrinciple : LegalModel (Art17Facts → Art17Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 17 "1"
      "国家加强黄河文化保护传承弘扬，系统保护黄河文化遗产，研究黄河文化发展脉络，阐发黄河文化精神内涵和时代价值，铸牢中华民族共同体意识。")
    "黄河文化保护传承弘扬须统筹文化遗产系统保护、脉络价值研究阐发与铸牢中华民族共同体意识。"
    "总则性文化原则；具体规划、名录、文化公园与文旅融合规范见第八章第 91 至 99 条。"
    (fun f =>
      { culturalProtectionAligned := FactStatus.all
          [f.systematicallyProtectsHeritage, f.researchesCulturalLineageAndValue,
           f.forgesSharedNationalIdentity] })
    (externalFacts := ["文化遗产保护、研究阐发与共同体意识落实状态。"])

theorem art17_culture_principle_iff (f : Art17Facts) :
    ((art17YellowRiverCulturePrinciple.expected f).culturalProtectionAligned = .established ↔
      f.systematicallyProtectsHeritage = .established ∧
      f.researchesCulturalLineageAndValue = .established ∧
      f.forgesSharedNationalIdentity = .established) ∧
    ((art17YellowRiverCulturePrinciple.expected f).culturalProtectionAligned = .negated ↔
      f.systematicallyProtectsHeritage = .negated ∨
      f.researchesCulturalLineageAndValue = .negated ∨
      f.forgesSharedNationalIdentity = .negated) := by
  simp [art17YellowRiverCulturePrinciple, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

@[legal_model] structure Art18Facts where
  govStrengthensPublicityAndEducation : FactStatus
  mediaConductsPublicityReporting : FactStatus
  mediaSupervisesViolationsLawfully : FactStatus
  deriving DecidableEq

@[legal_model] structure Art18Result where
  govPublicityDutyCompliant : FactStatus
  mediaDutyCompliant : FactStatus
  deriving DecidableEq

/-- 第 18 条：政府及有关部门宣传教育义务与新闻媒体宣传报道、依法舆论监督义务。 -/
@[legal_model] def art18PublicityAndMediaSupervision : LegalModel (Art18Facts → Art18Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 18 "1"
      "国务院有关部门和黄河流域县级以上地方人民政府及其有关部门应当加强黄河流域生态保护和高质量发展的宣传教育。")
    "政府部门负宣传教育义务，新闻媒体负多形式宣传报道与依法开展违法行为舆论监督两项义务。"
    "新闻媒体舆论监督须遵守依法原则。"
    (fun f =>
      { govPublicityDutyCompliant := f.govStrengthensPublicityAndEducation
        mediaDutyCompliant :=
          f.mediaConductsPublicityReporting.and f.mediaSupervisesViolationsLawfully })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 18 "2"
        "新闻媒体应当采取多种形式开展黄河流域生态保护和高质量发展的宣传报道，并依法对违法行为进行舆论监督。")
      "第 18 条第 2 款新闻媒体宣传报道与依法舆论监督"])
    (externalFacts := ["政府宣传教育落实状态、媒体宣传报道与依法舆论监督情况。"])

theorem art18_publicity_and_media_iff (f : Art18Facts) :
    ((art18PublicityAndMediaSupervision.expected f).govPublicityDutyCompliant = .established ↔
      f.govStrengthensPublicityAndEducation = .established) ∧
    ((art18PublicityAndMediaSupervision.expected f).govPublicityDutyCompliant = .negated ↔
      f.govStrengthensPublicityAndEducation = .negated) ∧
    ((art18PublicityAndMediaSupervision.expected f).mediaDutyCompliant = .established ↔
      f.mediaConductsPublicityReporting = .established ∧
      f.mediaSupervisesViolationsLawfully = .established) ∧
    ((art18PublicityAndMediaSupervision.expected f).mediaDutyCompliant = .negated ↔
      f.mediaConductsPublicityReporting = .negated ∨
      f.mediaSupervisesViolationsLawfully = .negated) := by
  simp [art18PublicityAndMediaSupervision, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

@[legal_model] structure Art19Facts where
  participatesInBasinProtectionActivity : FactStatus
  madeOutstandingContribution : FactStatus
  meetsNationalAwardRules : FactStatus
  deriving DecidableEq

@[legal_model] structure Art19Result where
  participationEncouraged : FactStatus
  commendationAndAwardEligible : FactStatus
  deriving DecidableEq

/-- 第 19 条：鼓励支持单位和个人参与，并对做出突出贡献者按国家有关规定予以表彰奖励。 -/
@[legal_model] def art19PublicParticipationAndAwards : LegalModel (Art19Facts → Art19Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 19 "1"
      "国家鼓励、支持单位和个人参与黄河流域生态保护和高质量发展相关活动。")
    "参与相关活动的单位和个人受国家鼓励支持；做出突出贡献且符合国家有关规定的，应予以表彰和奖励。"
    "表彰奖励的具体标准与程序适用国家有关规定。"
    (fun f =>
      { participationEncouraged := f.participatesInBasinProtectionActivity
        commendationAndAwardEligible := FactStatus.all
          [f.participatesInBasinProtectionActivity, f.madeOutstandingContribution,
           f.meetsNationalAwardRules] })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 19 "2"
        "对在黄河流域生态保护和高质量发展工作中做出突出贡献的单位和个人，按照国家有关规定予以表彰和奖励。")
      "第 19 条第 2 款突出贡献表彰和奖励"])
    (externalFacts := ["参与状态、是否构成突出贡献及是否符合国家表彰奖励规定。"])

theorem art19_participation_and_awards_iff (f : Art19Facts) :
    ((art19PublicParticipationAndAwards.expected f).participationEncouraged = .established ↔
      f.participatesInBasinProtectionActivity = .established) ∧
    ((art19PublicParticipationAndAwards.expected f).participationEncouraged = .negated ↔
      f.participatesInBasinProtectionActivity = .negated) ∧
    ((art19PublicParticipationAndAwards.expected f).commendationAndAwardEligible = .established ↔
      f.participatesInBasinProtectionActivity = .established ∧
      f.madeOutstandingContribution = .established ∧ f.meetsNationalAwardRules = .established) ∧
    ((art19PublicParticipationAndAwards.expected f).commendationAndAwardEligible = .negated ↔
      f.participatesInBasinProtectionActivity = .negated ∨
      f.madeOutstandingContribution = .negated ∨ f.meetsNationalAwardRules = .negated) := by
  simp [art19PublicParticipationAndAwards, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

end CnLaw.Semantics.Ecology.YellowRiverProtectionDisjoint.GeneralAndGovernance
