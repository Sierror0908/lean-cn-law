import CnLaw.Semantics.Ecology.YellowRiver.Common

/-!
# 《中华人民共和国黄河保护法》第二章 规划与管控（未认领 8 条）

本模块形式化《中华人民共和国黄河保护法》（`cn_07_022`，2023 年 4 月 1 日施行）
第二章规划与管控全部 8 条未认领条文：第 20 至 25 条、第 27 至 28 条（第 26 条岸线管控与化工/尾矿库禁令
沿用 `main` 既有 `CnLaw.Semantics.Ecology.YellowRiver.WaterControl`，本模块不重复建模或登记）。

核心建模内容：
1. **三层规划体系与核心规划编制报批**（第 20–23 条）：国家发展规划统领、空间规划基础、专项与区域规划支撑；
   国民经济和社会发展规划纳入与国务院批准；国土空间规划“三区三线”与专项规划衔接；流域水规划“三统一”原则；
2. **规划水资源论证刚性否决闸门**（第 24 条）：涉水资源开发利用的专项规划及开发区/新区规划，未经论证或
   不符合水资源强制性约束控制指标的，规划审批机关不得批准；
3. **国土空间用途管制、永久基本农田与人造水景观管控**（第 25 条）：规划许可、未经国务院批准不得占用
   永久基本农田、禁止擅自占耕地作非农业建设、严控耕地转其他农用地及严控新建人工湖/人工湿地人造水景观；
4. **水电开发科学论证与小水电整改退出**（第 27 条）及**控制性水工程统一调度**（第 28 条）。
-/

namespace CnLaw.Semantics.Ecology.YellowRiverProtectionDisjoint.PlanningAndControl

open CnLaw CnLaw.Organization CnLaw.LegalModel
open CnLaw.Semantics.Ecology.YellowRiverProtectionDisjoint

/-! ## 第 20 条：黄河流域规划体系三层架构 -/

@[legal_model] structure Art20Facts where
  ledByNationalDevPlan : FactStatus
  groundedInSpatialPlan : FactStatus
  supportedBySpecialAndRegionalPlans : FactStatus
  deriving DecidableEq

@[legal_model] structure Art20Result where
  planningHierarchyCompliant : FactStatus
  deriving DecidableEq

/-- 第 20 条：以国家发展规划为统领、空间规划为基础、专项规划和区域规划为支撑的规划体系。 -/
@[legal_model] def art20PlanningHierarchy : LegalModel (Art20Facts → Art20Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 20 "1"
      "国家建立以国家发展规划为统领，以空间规划为基础，以专项规划、区域规划为支撑的黄河流域规划体系，发挥规划对推进黄河流域生态保护和高质量发展的引领、指导和约束作用。")
    "流域规划体系须同时具备国家发展规划统领、空间规划基础与专项/区域规划支撑三个层级关系。"
    "体系定位规范，具体编制与批准程序由第 21 至 24 条分项规定。"
    (fun f =>
      { planningHierarchyCompliant := FactStatus.all
          [f.ledByNationalDevPlan, f.groundedInSpatialPlan, f.supportedBySpecialAndRegionalPlans] })
    (externalFacts := ["具体规划与三层规划体系的层级衔接状态。"])

theorem art20_planning_hierarchy_iff (f : Art20Facts) :
    ((art20PlanningHierarchy.expected f).planningHierarchyCompliant = .established ↔
      f.ledByNationalDevPlan = .established ∧ f.groundedInSpatialPlan = .established ∧
      f.supportedBySpecialAndRegionalPlans = .established) ∧
    ((art20PlanningHierarchy.expected f).planningHierarchyCompliant = .negated ↔
      f.ledByNationalDevPlan = .negated ∨ f.groundedInSpatialPlan = .negated ∨
      f.supportedBySpecialAndRegionalPlans = .negated) := by
  simp [art20PlanningHierarchy, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 21 条：纳入国民经济和社会发展规划与流域发展规划报批 -/

@[legal_model] structure Art21Facts where
  incorporatedIntoEconSocialPlan : FactStatus
  draftedByNdrcWithDepts : FactStatus
  approvedByStateCouncil : FactStatus
  deriving DecidableEq

@[legal_model] structure Art21Result where
  planIncorporationCompliant : FactStatus
  basinPlanValidToImplement : FactStatus
  deriving DecidableEq

/-- 第 21 条：纳入国民经济和社会发展规划，以及黄河流域生态保护和高质量发展规划经国务院批准后实施。 -/
@[legal_model] def art21BasinDevelopmentPlan : LegalModel (Art21Facts → Art21Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 21 "2"
      "国务院发展改革部门应当会同国务院有关部门编制黄河流域生态保护和高质量发展规划，报国务院批准后实施。")
    "国务院和流域县级以上地方政府须将流域工作纳入经济社会发展规划；流域专项总体规划须经发展改革部门会同有关部门编制并报国务院批准后方可实施。"
    "未获国务院批准不得进入实施阶段。"
    (fun f =>
      { planIncorporationCompliant := f.incorporatedIntoEconSocialPlan
        basinPlanValidToImplement := f.draftedByNdrcWithDepts.and f.approvedByStateCouncil })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 21 "1"
        "国务院和黄河流域县级以上地方人民政府应当将黄河流域生态保护和高质量发展工作纳入国民经济和社会发展规划。")
      "第 21 条第 1 款纳入国民经济和社会发展规划义务"])
    (externalFacts := ["纳入状态、会同编制情况及国务院批准状态。"])

theorem art21_basin_development_plan_iff (f : Art21Facts) :
    ((art21BasinDevelopmentPlan.expected f).planIncorporationCompliant = .established ↔
      f.incorporatedIntoEconSocialPlan = .established) ∧
    ((art21BasinDevelopmentPlan.expected f).planIncorporationCompliant = .negated ↔
      f.incorporatedIntoEconSocialPlan = .negated) ∧
    ((art21BasinDevelopmentPlan.expected f).basinPlanValidToImplement = .established ↔
      f.draftedByNdrcWithDepts = .established ∧ f.approvedByStateCouncil = .established) ∧
    ((art21BasinDevelopmentPlan.expected f).basinPlanValidToImplement = .negated ↔
      f.draftedByNdrcWithDepts = .negated ∨ f.approvedByStateCouncil = .negated) := by
  simp [art21BasinDevelopmentPlan, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 22 条：黄河流域国土空间规划（三线划定与专项衔接） -/

@[legal_model] structure Art22Facts where
  /-- 第 1 款：是否由国务院自然资源主管部门会同国务院有关部门组织编制。 -/
  jointlyDraftedByNaturalResourcesAndDepts : FactStatus
  delineatedPermanentFarmland : FactStatus
  delineatedEcoRedline : FactStatus
  delineatedUrbanDevBoundary : FactStatus
  approvedByStateCouncil : FactStatus
  involvesBasinSpatialUse : FactStatus
  specialPlanAlignedWithSpatialPlan : FactStatus
  localSpatialPlanApprovedPerProcedure : FactStatus
  deriving DecidableEq

@[legal_model] structure Art22Result where
  basinSpatialPlanCompliant : FactStatus
  specialPlanAlignmentCompliant : FactStatus
  localSpatialPlanCompliant : FactStatus
  deriving DecidableEq

/-- 第 22 条：国务院自然资源主管部门会同有关部门组织编制、划定永久基本农田、生态保护红线、城镇开发边界报国务院批准，涉空间利用专项规划相衔接，地方国土空间规划按程序报批。 -/
@[legal_model] def art22TerritorialSpatialPlan : LegalModel (Art22Facts → Art22Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 22 "1"
      "国务院自然资源主管部门应当会同国务院有关部门组织编制黄河流域国土空间规划，科学有序统筹安排黄河流域农业、生态、城镇等功能空间，划定永久基本农田、生态保护红线、城镇开发边界，优化国土空间结构和布局，统领黄河流域国土空间利用任务，报国务院批准后实施。涉及黄河流域国土空间利用的专项规划应当与黄河流域国土空间规划相衔接。")
    "流域国土空间规划须由国务院自然资源主管部门会同国务院有关部门组织编制、完整划定三条控制线并报国务院批准；涉流域国土空间利用的专项规划须与之衔接；地方规划须按规定程序报批。"
    "法定会同编制主体、三条控制线与国务院批准均不可或缺。"
    (fun f =>
      { basinSpatialPlanCompliant := FactStatus.all
          [f.jointlyDraftedByNaturalResourcesAndDepts, f.delineatedPermanentFarmland,
           f.delineatedEcoRedline, f.delineatedUrbanDevBoundary, f.approvedByStateCouncil]
        specialPlanAlignmentCompliant :=
          fsImplies f.involvesBasinSpatialUse f.specialPlanAlignedWithSpatialPlan
        localSpatialPlanCompliant := f.localSpatialPlanApprovedPerProcedure })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 22 "2"
        "黄河流域县级以上地方人民政府组织编制本行政区域的国土空间规划，按照规定的程序报经批准后实施。")
      "第 22 条第 2 款地方国土空间规划报批"])
    (externalFacts := ["国务院自然资源主管部门是否会同有关部门组织编制、三线划定情况、国务院批准状态、专项规划涉空间利用属性及衔接情况、地方规划报批状态。"])

theorem art22_territorial_spatial_plan_iff (f : Art22Facts) :
    ((art22TerritorialSpatialPlan.expected f).basinSpatialPlanCompliant = .established ↔
      f.jointlyDraftedByNaturalResourcesAndDepts = .established ∧
      f.delineatedPermanentFarmland = .established ∧ f.delineatedEcoRedline = .established ∧
      f.delineatedUrbanDevBoundary = .established ∧ f.approvedByStateCouncil = .established) ∧
    ((art22TerritorialSpatialPlan.expected f).basinSpatialPlanCompliant = .negated ↔
      f.jointlyDraftedByNaturalResourcesAndDepts = .negated ∨
      f.delineatedPermanentFarmland = .negated ∨ f.delineatedEcoRedline = .negated ∨
      f.delineatedUrbanDevBoundary = .negated ∨ f.approvedByStateCouncil = .negated) ∧
    ((art22TerritorialSpatialPlan.expected f).specialPlanAlignmentCompliant = .established ↔
      f.involvesBasinSpatialUse = .negated ∨ f.specialPlanAlignedWithSpatialPlan = .established) ∧
    ((art22TerritorialSpatialPlan.expected f).specialPlanAlignmentCompliant = .negated ↔
      f.involvesBasinSpatialUse = .established ∧ f.specialPlanAlignedWithSpatialPlan = .negated) ∧
    ((art22TerritorialSpatialPlan.expected f).localSpatialPlanCompliant = .established ↔
      f.localSpatialPlanApprovedPerProcedure = .established) ∧
    ((art22TerritorialSpatialPlan.expected f).localSpatialPlanCompliant = .negated ↔
      f.localSpatialPlanApprovedPerProcedure = .negated) := by
  simp [art22TerritorialSpatialPlan, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_implies_eq_established_iff, fs_implies_eq_negated_iff]

/-! ## 第 23 条：流域综合/水资源/防洪规划“三统一”原则与生态环境保护规划 -/

@[legal_model] structure Art23Facts where
  waterDeptJointlyDraftedWithProvinces : FactStatus
  followsUnifiedPlanning : FactStatus
  followsUnifiedManagement : FactStatus
  followsUnifiedDispatch : FactStatus
  ecoPlanFollowsRelevantLaws : FactStatus
  deriving DecidableEq

@[legal_model] structure Art23Result where
  waterPlansCompliant : FactStatus
  ecoPlanCompliant : FactStatus
  deriving DecidableEq

/-- 第 23 条：国务院水行政主管部门会同有关部门和省级政府按统一规划、统一管理、统一调度原则编制综合规划、水资源规划、防洪规划。 -/
@[legal_model] def art23WaterAndEcoPlans : LegalModel (Art23Facts → Art23Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 23 "1"
      "国务院水行政主管部门应当会同国务院有关部门和黄河流域省级人民政府，按照统一规划、统一管理、统一调度的原则，依法编制黄河流域综合规划、水资源规划、防洪规划等，对节约、保护、开发、利用水资源和防治水害作出部署。")
    "流域水规划须由水行政主管部门会同有关部门及省级政府编制并遵循统一规划、统一管理、统一调度三原则；生态环境保护规划依法编制。"
    "区分第 1 款水行政牵头规划与第 2 款依其他环保法律法规编制规划。"
    (fun f =>
      { waterPlansCompliant := FactStatus.all
          [f.waterDeptJointlyDraftedWithProvinces, f.followsUnifiedPlanning,
           f.followsUnifiedManagement, f.followsUnifiedDispatch]
        ecoPlanCompliant := f.ecoPlanFollowsRelevantLaws })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 23 "2"
        "黄河流域生态环境保护等规划依照有关法律、行政法规的规定编制。")
      "第 23 条第 2 款生态环境保护等规划编制依据"])
    (externalFacts := ["牵头会同编制情况、三统一原则遵守状态及生态环境保护规划依法编制情况。"])

theorem art23_water_and_eco_plans_iff (f : Art23Facts) :
    ((art23WaterAndEcoPlans.expected f).waterPlansCompliant = .established ↔
      f.waterDeptJointlyDraftedWithProvinces = .established ∧ f.followsUnifiedPlanning = .established ∧
      f.followsUnifiedManagement = .established ∧ f.followsUnifiedDispatch = .established) ∧
    ((art23WaterAndEcoPlans.expected f).waterPlansCompliant = .negated ↔
      f.waterDeptJointlyDraftedWithProvinces = .negated ∨ f.followsUnifiedPlanning = .negated ∨
      f.followsUnifiedManagement = .negated ∨ f.followsUnifiedDispatch = .negated) ∧
    ((art23WaterAndEcoPlans.expected f).ecoPlanCompliant = .established ↔
      f.ecoPlanFollowsRelevantLaws = .established) ∧
    ((art23WaterAndEcoPlans.expected f).ecoPlanCompliant = .negated ↔
      f.ecoPlanFollowsRelevantLaws = .negated) := by
  simp [art23WaterAndEcoPlans, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 24 条：规划水资源论证刚性否决闸门 -/

@[legal_model] structure Art24Facts where
  isMacroPlanOrMajorPolicy : FactStatus
  fitsWaterAndFloodRequirements : FactStatus
  macroScientificallyDemonstrated : FactStatus
  isSpecialOrDevZonePlan : FactStatus
  involvesWaterDevOrUtilization : FactStatus
  waterResourceDemoCompleted : FactStatus
  meetsMandatoryWaterConstraints : FactStatus
  deriving DecidableEq

@[legal_model] structure Art24Result where
  macroPlanCompliant : FactStatus
  waterDemoRequired : FactStatus
  approvalProhibited : FactStatus
  approvalGateCleared : FactStatus
  deriving DecidableEq

/-- 第 24 条：宏观规划及重大产业政策须与水资源和防洪要求相适应并科学论证；涉水专项规划和开发区/新区规划未经水资源论证或不符合强制性约束控制指标的，不得批准。 -/
@[legal_model] def art24PlanWaterDemonstration : LegalModel (Art24Facts → Art24Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 24 "2"
      "黄河流域工业、农业、畜牧业、林草业、能源、交通运输、旅游、自然资源开发等专项规划和开发区、新区规划等，涉及水资源开发利用的，应当进行规划水资源论证。未经论证或者经论证不符合水资源强制性约束控制指标的，规划审批机关不得批准该规划。")
    "涉水专项规划和开发区/新区规划必须完成规划水资源论证且符合强制性约束控制指标，任一缺失即触发法定不得批准禁令。"
    "通过本条审批闸门仅表示不触犯本款禁止批准规则，不等于自动应当批准规划。"
    (fun f =>
      let demoReq := f.isSpecialOrDevZonePlan.and f.involvesWaterDevOrUtilization
      let demoPass := f.waterResourceDemoCompleted.and f.meetsMandatoryWaterConstraints
      { macroPlanCompliant :=
          fsImplies f.isMacroPlanOrMajorPolicy
            (f.fitsWaterAndFloodRequirements.and f.macroScientificallyDemonstrated)
        waterDemoRequired := demoReq
        approvalProhibited := demoReq.and demoPass.not
        approvalGateCleared := fsImplies demoReq demoPass })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 24 "1"
        "国民经济和社会发展规划、国土空间总体规划的编制以及重大产业政策的制定，应当与黄河流域水资源条件和防洪要求相适应，并进行科学论证。")
      "第 24 条第 1 款宏观规划与重大产业政策适配及科学论证"])
    (externalFacts := ["规划类型、是否涉及水资源开发利用、规划水资源论证完成情况及强制性约束指标符合性。"])

theorem art24_plan_water_demonstration_iff (f : Art24Facts) :
    ((art24PlanWaterDemonstration.expected f).macroPlanCompliant = .established ↔
      f.isMacroPlanOrMajorPolicy = .negated ∨
      (f.fitsWaterAndFloodRequirements = .established ∧ f.macroScientificallyDemonstrated = .established)) ∧
    ((art24PlanWaterDemonstration.expected f).macroPlanCompliant = .negated ↔
      f.isMacroPlanOrMajorPolicy = .established ∧
      (f.fitsWaterAndFloodRequirements = .negated ∨ f.macroScientificallyDemonstrated = .negated)) ∧
    ((art24PlanWaterDemonstration.expected f).waterDemoRequired = .established ↔
      f.isSpecialOrDevZonePlan = .established ∧ f.involvesWaterDevOrUtilization = .established) ∧
    ((art24PlanWaterDemonstration.expected f).waterDemoRequired = .negated ↔
      f.isSpecialOrDevZonePlan = .negated ∨ f.involvesWaterDevOrUtilization = .negated) ∧
    ((art24PlanWaterDemonstration.expected f).approvalProhibited = .established ↔
      f.isSpecialOrDevZonePlan = .established ∧ f.involvesWaterDevOrUtilization = .established ∧
      (f.waterResourceDemoCompleted = .negated ∨ f.meetsMandatoryWaterConstraints = .negated)) ∧
    ((art24PlanWaterDemonstration.expected f).approvalProhibited = .negated ↔
      f.isSpecialOrDevZonePlan = .negated ∨ f.involvesWaterDevOrUtilization = .negated ∨
      (f.waterResourceDemoCompleted = .established ∧ f.meetsMandatoryWaterConstraints = .established)) ∧
    ((art24PlanWaterDemonstration.expected f).approvalGateCleared = .established ↔
      f.isSpecialOrDevZonePlan = .negated ∨ f.involvesWaterDevOrUtilization = .negated ∨
      (f.waterResourceDemoCompleted = .established ∧ f.meetsMandatoryWaterConstraints = .established)) ∧
    ((art24PlanWaterDemonstration.expected f).approvalGateCleared = .negated ↔
      f.isSpecialOrDevZonePlan = .established ∧ f.involvesWaterDevOrUtilization = .established ∧
      (f.waterResourceDemoCompleted = .negated ∨ f.meetsMandatoryWaterConstraints = .negated)) := by
  simp [art24PlanWaterDemonstration, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff,
    fs_implies_eq_established_iff, fs_implies_eq_negated_iff, and_assoc, or_assoc]

/-- 第 24 条第 2 款反例性边界：涉水专项规划即使符合强制约束指标，未经规划水资源论证仍触发不得批准禁令；反之经论证但不达标同样触发禁令。 -/
theorem art24_missing_demo_or_constraint_bars_approval (m w d : FactStatus) :
    (art24PlanWaterDemonstration.expected
      { isMacroPlanOrMajorPolicy := m, fitsWaterAndFloodRequirements := w,
        macroScientificallyDemonstrated := d, isSpecialOrDevZonePlan := .established,
        involvesWaterDevOrUtilization := .established, waterResourceDemoCompleted := .negated,
        meetsMandatoryWaterConstraints := .established }).approvalProhibited = .established ∧
    (art24PlanWaterDemonstration.expected
      { isMacroPlanOrMajorPolicy := m, fitsWaterAndFloodRequirements := w,
        macroScientificallyDemonstrated := d, isSpecialOrDevZonePlan := .established,
        involvesWaterDevOrUtilization := .established, waterResourceDemoCompleted := .established,
        meetsMandatoryWaterConstraints := .negated }).approvalProhibited = .established := by
  simp [art24PlanWaterDemonstration, LegalModel.literal, FactStatus.and, FactStatus.not]

/-! ## 第 25 条：国土空间用途管制、永久基本农田禁令与人造水景观严控 -/

@[legal_model] structure Art25Facts where
  meetsSpatialUseControl : FactStatus
  obtainedPlanningPermit : FactStatus
  occupiesPermanentBasicFarmland : FactStatus
  followsNationalRules : FactStatus
  approvedByStateCouncil : FactStatus
  occupiesArableLandForNonAg : FactStatus
  authorizedForNonAgUse : FactStatus
  convertsArableToOtherAgLand : FactStatus
  buildsNewArtificialWaterLandscape : FactStatus
  deriving DecidableEq

@[legal_model] structure Art25Result where
  spatialActivityCompliant : FactStatus
  permanentFarmlandOccupationProhibited : FactStatus
  nonAgArableOccupationProhibited : FactStatus
  strictControlTriggered : FactStatus
  deriving DecidableEq

/-- 第 25 条：用途管制与规划许可、永久基本农田占用禁止、擅自占用耕地非农建设禁止、耕地转其他农用地及新建人造水景观严控。 -/
@[legal_model] def art25SpatialUseControl : LegalModel (Art25Facts → Art25Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 25 "3"
      "禁止违反国家有关规定、未经国务院批准，占用永久基本农田。禁止擅自占用耕地进行非农业建设，严格控制耕地转为林地、草地、园地等其他农用地。")
    "国土空间开发须符合用途管制并获规划许可；占用永久基本农田须同时符合国家有关规定且经国务院批准；禁止擅自占耕地非农建设；耕地转林草园地及新建人工湖/人工湿地人造水景观须严格控制。"
    "将第 3 款两项绝对禁令与两项严格控制分别建模，避免混淆禁止与严控。"
    (fun f =>
      { spatialActivityCompliant := f.meetsSpatialUseControl.and f.obtainedPlanningPermit
        permanentFarmlandOccupationProhibited :=
          f.occupiesPermanentBasicFarmland.and (f.followsNationalRules.and f.approvedByStateCouncil).not
        nonAgArableOccupationProhibited :=
          f.occupiesArableLandForNonAg.and f.authorizedForNonAgUse.not
        strictControlTriggered :=
          f.convertsArableToOtherAgLand.or f.buildsNewArtificialWaterLandscape })
    (supporting :=
      [.related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 25 "1"
          "国家对黄河流域国土空间严格实行用途管制。黄河流域县级以上地方人民政府自然资源主管部门依据国土空间规划，对本行政区域黄河流域国土空间实行分区、分类用途管制。")
          "第 25 条第 1 款分区分类用途管制",
       .related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 25 "2"
          "黄河流域国土空间开发利用活动应当符合国土空间用途管制要求，并依法取得规划许可。")
          "第 25 条第 2 款规划许可要求",
       .related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 25 "4"
          "黄河流域县级以上地方人民政府应当严格控制黄河流域以人工湖、人工湿地等形式新建人造水景观，黄河流域统筹协调机制应当组织有关部门加强监督管理。")
          "第 25 条第 4 款新建人造水景观严控"])
    (externalFacts := ["用途管制与规划许可、永久基本农田占用及国务院批准情况、耕地非农占用授权及转类/人造水景观状态。"])

theorem art25_spatial_use_control_iff (f : Art25Facts) :
    ((art25SpatialUseControl.expected f).spatialActivityCompliant = .established ↔
      f.meetsSpatialUseControl = .established ∧ f.obtainedPlanningPermit = .established) ∧
    ((art25SpatialUseControl.expected f).spatialActivityCompliant = .negated ↔
      f.meetsSpatialUseControl = .negated ∨ f.obtainedPlanningPermit = .negated) ∧
    ((art25SpatialUseControl.expected f).permanentFarmlandOccupationProhibited = .established ↔
      f.occupiesPermanentBasicFarmland = .established ∧
      (f.followsNationalRules = .negated ∨ f.approvedByStateCouncil = .negated)) ∧
    ((art25SpatialUseControl.expected f).permanentFarmlandOccupationProhibited = .negated ↔
      f.occupiesPermanentBasicFarmland = .negated ∨
      (f.followsNationalRules = .established ∧ f.approvedByStateCouncil = .established)) ∧
    ((art25SpatialUseControl.expected f).nonAgArableOccupationProhibited = .established ↔
      f.occupiesArableLandForNonAg = .established ∧ f.authorizedForNonAgUse = .negated) ∧
    ((art25SpatialUseControl.expected f).nonAgArableOccupationProhibited = .negated ↔
      f.occupiesArableLandForNonAg = .negated ∨ f.authorizedForNonAgUse = .established) ∧
    ((art25SpatialUseControl.expected f).strictControlTriggered = .established ↔
      f.convertsArableToOtherAgLand = .established ∨ f.buildsNewArtificialWaterLandscape = .established) ∧
    ((art25SpatialUseControl.expected f).strictControlTriggered = .negated ↔
      f.convertsArableToOtherAgLand = .negated ∧ f.buildsNewArtificialWaterLandscape = .negated) := by
  simp [art25SpatialUseControl, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第 27 条：水电开发论证与已建小水电整改退出 -/

@[legal_model] structure Art27Facts where
  isHydropowerDevelopment : FactStatus
  scientificallyDemonstrated : FactStatus
  meetsNationalDevPlan : FactStatus
  meetsBasinComprehensivePlan : FactStatus
  meetsEcoProtectionRequirements : FactStatus
  isExistingSmallHydropower : FactStatus
  rectifiedOrPhasedOut : FactStatus
  deriving DecidableEq

@[legal_model] structure Art27Result where
  hydropowerDevCompliant : FactStatus
  smallHydroRemediationTriggered : FactStatus
  smallHydroRemediationCompliant : FactStatus
  deriving DecidableEq

/-- 第 27 条：黄河流域水电开发须科学论证并符合三项规划生态要求；不符合生态保护要求的已建小水电须分类整改或逐步退出。 -/
@[legal_model] def art27HydropowerAndSmallHydro : LegalModel (Art27Facts → Art27Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 27 "1"
      "黄河流域水电开发，应当进行科学论证，符合国家发展规划、流域综合规划和生态保护要求。对黄河流域已建小水电工程，不符合生态保护要求的，县级以上地方人民政府应当组织分类整改或者采取措施逐步退出。")
    "水电开发须同时满足科学论证、国家发展规划、流域综合规划及生态保护要求；已建小水电不符合生态保护要求的，触发县级以上地方政府组织分类整改或逐步退出的强制义务。"
    "对已建小水电而言，整改与逐步退出为法定择一合规履行方式。"
    (fun f =>
      let devReq := FactStatus.all
        [f.scientificallyDemonstrated, f.meetsNationalDevPlan,
         f.meetsBasinComprehensivePlan, f.meetsEcoProtectionRequirements]
      let smallTrig := f.isExistingSmallHydropower.and f.meetsEcoProtectionRequirements.not
      { hydropowerDevCompliant := fsImplies f.isHydropowerDevelopment devReq
        smallHydroRemediationTriggered := smallTrig
        smallHydroRemediationCompliant := fsImplies smallTrig f.rectifiedOrPhasedOut })
    (externalFacts := ["水电开发属性、科学论证与规划生态合规性、已建小水电身份及整改退出落实情况。"])

theorem art27_hydropower_and_small_hydro_iff (f : Art27Facts) :
    ((art27HydropowerAndSmallHydro.expected f).hydropowerDevCompliant = .established ↔
      f.isHydropowerDevelopment = .negated ∨
      (f.scientificallyDemonstrated = .established ∧ f.meetsNationalDevPlan = .established ∧
       f.meetsBasinComprehensivePlan = .established ∧ f.meetsEcoProtectionRequirements = .established)) ∧
    ((art27HydropowerAndSmallHydro.expected f).hydropowerDevCompliant = .negated ↔
      f.isHydropowerDevelopment = .established ∧
      (f.scientificallyDemonstrated = .negated ∨ f.meetsNationalDevPlan = .negated ∨
       f.meetsBasinComprehensivePlan = .negated ∨ f.meetsEcoProtectionRequirements = .negated)) ∧
    ((art27HydropowerAndSmallHydro.expected f).smallHydroRemediationTriggered = .established ↔
      f.isExistingSmallHydropower = .established ∧ f.meetsEcoProtectionRequirements = .negated) ∧
    ((art27HydropowerAndSmallHydro.expected f).smallHydroRemediationTriggered = .negated ↔
      f.isExistingSmallHydropower = .negated ∨ f.meetsEcoProtectionRequirements = .established) ∧
    ((art27HydropowerAndSmallHydro.expected f).smallHydroRemediationCompliant = .established ↔
      f.isExistingSmallHydropower = .negated ∨ f.meetsEcoProtectionRequirements = .established ∨
      f.rectifiedOrPhasedOut = .established) ∧
    ((art27HydropowerAndSmallHydro.expected f).smallHydroRemediationCompliant = .negated ↔
      f.isExistingSmallHydropower = .established ∧ f.meetsEcoProtectionRequirements = .negated ∧
      f.rectifiedOrPhasedOut = .negated) := by
  simp [art27HydropowerAndSmallHydro, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff,
    fs_implies_eq_established_iff, fs_implies_eq_negated_iff, and_assoc, or_assoc]

/-! ## 第 28 条：控制性水工程综合调度体系与统一调度 -/

@[legal_model] structure Art28Facts where
  isControllingWaterProject : FactStatus
  coordinatesFloodAndSiltReduction : FactStatus
  coordinatesUrbanRuralSupply : FactStatus
  coordinatesEcoProtection : FactStatus
  coordinatesIrrigation : FactStatus
  coordinatesHydropower : FactStatus
  dispatchedUnifiedlyByBasinAuthority : FactStatus
  deriving DecidableEq

@[legal_model] structure Art28Result where
  unifiedDispatchRequired : FactStatus
  unifiedDispatchCompliant : FactStatus
  deriving DecidableEq

/-- 第 28 条：黄河流域管理机构统筹五项目标，对黄河干支流控制性水工程实施统一调度。 -/
@[legal_model] def art28ControllingWaterProjectDispatch : LegalModel (Art28Facts → Art28Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 28 "1"
      "黄河流域管理机构统筹防洪减淤、城乡供水、生态保护、灌溉用水、水力发电等目标，建立水资源、水沙、防洪防凌综合调度体系，实施黄河干支流控制性水工程统一调度，保障流域水安全，发挥水资源综合效益。")
    "属于黄河干支流控制性水工程的，须由黄河流域管理机构统筹五项目标实施统一调度。"
    "具体水沙调度指令及不执行罚则另见第 62 条与开放社区 PR 所涉第 117 条。"
    (fun f =>
      let fiveGoals := FactStatus.all
        [f.coordinatesFloodAndSiltReduction, f.coordinatesUrbanRuralSupply,
         f.coordinatesEcoProtection, f.coordinatesIrrigation, f.coordinatesHydropower]
      { unifiedDispatchRequired := f.isControllingWaterProject
        unifiedDispatchCompliant :=
          fsImplies f.isControllingWaterProject
            (fiveGoals.and f.dispatchedUnifiedlyByBasinAuthority) })
    (externalFacts := ["是否属干支流控制性水工程、五项统筹目标落实状态及流域机构统一调度执行状态。"])

theorem art28_controlling_water_project_dispatch_iff (f : Art28Facts) :
    ((art28ControllingWaterProjectDispatch.expected f).unifiedDispatchRequired = .established ↔
      f.isControllingWaterProject = .established) ∧
    ((art28ControllingWaterProjectDispatch.expected f).unifiedDispatchRequired = .negated ↔
      f.isControllingWaterProject = .negated) ∧
    ((art28ControllingWaterProjectDispatch.expected f).unifiedDispatchCompliant = .established ↔
      f.isControllingWaterProject = .negated ∨
      (f.coordinatesFloodAndSiltReduction = .established ∧
       f.coordinatesUrbanRuralSupply = .established ∧
       f.coordinatesEcoProtection = .established ∧
       f.coordinatesIrrigation = .established ∧
       f.coordinatesHydropower = .established ∧
       f.dispatchedUnifiedlyByBasinAuthority = .established)) ∧
    ((art28ControllingWaterProjectDispatch.expected f).unifiedDispatchCompliant = .negated ↔
      f.isControllingWaterProject = .established ∧
      (f.coordinatesFloodAndSiltReduction = .negated ∨
       f.coordinatesUrbanRuralSupply = .negated ∨
       f.coordinatesEcoProtection = .negated ∨
       f.coordinatesIrrigation = .negated ∨
       f.coordinatesHydropower = .negated ∨
       f.dispatchedUnifiedlyByBasinAuthority = .negated)) := by
  simp [art28ControllingWaterProjectDispatch, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_implies_eq_established_iff, fs_implies_eq_negated_iff, and_assoc, or_assoc]

end CnLaw.Semantics.Ecology.YellowRiverProtectionDisjoint.PlanningAndControl
