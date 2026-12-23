import CnLaw.Semantics.Ecology.YellowRiver.Common

/-!
# 《中华人民共和国黄河保护法》第五章 水沙调控与防洪安全（全章 12 条）

本模块形式化《中华人民共和国黄河保护法》（`cn_07_022`，2023 年 4 月 1 日施行）
第五章水沙调控与防洪安全全部 12 条条文：第 60 至 71 条（全部为未认领条文）。

核心建模内容与法学发现：
1. **水沙调控与防洪工程及统一调度**（第 60–62 条）：骨干水库水沙调控体系名录、水沙统一调度方案与
   水库管理单位刚性执行义务（对应罚则见社区在途 PR 所涉第 117 条）；
2. **三级洪水防御与调度审批备案体系、防凌调度与防汛指挥**（第 63–65 条）：精确区分国务院批准的黄河
   防御洪水方案、国务院水行政部门批准并抄送两部门的干流/重要支流调度方案，以及地方编制备案的其他支流方案；
3. **黄河滩区管控四禁令、生产堤双轨拆除义务与受淹补偿分离**（第 66 条）：
   证明既有生产堤无论是否影响防洪安全均不存在永久保留分支（影响防洪安全须及时拆除，其他生产堤须逐步拆除），
   且第 4 款受淹补偿限于自然行洪、蓄滞洪水等导致受淹造成损失；
4. **河道湖泊禁令与跨穿临河工程等效替代例外**（第 67–68 条）；
5. **河道采砂许可与禁采区/禁采期绝对优先**（第 69 条）；
6. **七座骨干水库库区管理 vs 五座水库网箱/围网/拦河拉网养殖禁令非对称**（第 70 条）：
   明列七座骨干水库（龙羊峡、刘家峡、三门峡、小浪底、故县、陆浑、河口村）与三类禁止养殖方式，
   证出龙羊峡与刘家峡水库位于第 1 款骨干库区管理范围却落于第 2 款明列五库禁养名单之外的跨款非对称；
7. **城市防洪排涝统筹与定期应急演练**（第 71 条）。
-/

namespace CnLaw.Semantics.Ecology.YellowRiverProtectionDisjoint.SedimentAndFloodControl

open CnLaw CnLaw.Organization CnLaw.LegalModel
open CnLaw.Semantics.Ecology.YellowRiverProtectionDisjoint

/-! ## 第 60–62 条：水沙调控工程体系与水沙统一调度 -/

@[legal_model] structure Art60Facts where
  builtPerBasinAndFloodPlans : FactStatus
  monitoringForecastAndSurveySound : FactStatus
  dredgingAndWarpingImplemented : FactStatus
  mainChannelAndFloodSafetyMaintained : FactStatus
  deriving DecidableEq

@[legal_model] structure Art60Result where
  sedimentFloodSystemCompliant : FactStatus
  deriving DecidableEq

/-- 第 60 条：依据流域综合规划和防洪规划建设水沙调控与防洪减灾体系，强化监测观测与清淤放淤，塑造主槽保障防洪安全。 -/
@[legal_model] def art60SedimentAndFloodSystem : LegalModel (Art60Facts → Art60Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 60 "1"
      "国家依据黄河流域综合规划、防洪规划，在黄河流域组织建设水沙调控和防洪减灾工程体系，完善水沙调控和防洪防凌调度机制，加强水文和气象监测预报预警、水沙观测和河势调查，实施重点水库和河段清淤疏浚、滩区放淤，提高河道行洪输沙能力，塑造河道主槽，维持河势稳定，保障防洪安全。")
    "水沙调控与防洪减灾体系建设须同时落实规划依据、监测预警调查、清淤放淤及主槽河势防洪安全保障。"
    "统筹性工程与调度建设规范。"
    (fun f =>
      { sedimentFloodSystemCompliant := FactStatus.all
          [f.builtPerBasinAndFloodPlans, f.monitoringForecastAndSurveySound,
           f.dredgingAndWarpingImplemented, f.mainChannelAndFloodSafetyMaintained] })
    (externalFacts := ["规划依据、监测预警观测、清淤放淤及河道行洪输沙保障落实状态。"])

theorem art60_sediment_and_flood_system_iff (f : Art60Facts) :
    ((art60SedimentAndFloodSystem.expected f).sedimentFloodSystemCompliant = .established ↔
      f.builtPerBasinAndFloodPlans = .established ∧ f.monitoringForecastAndSurveySound = .established ∧
      f.dredgingAndWarpingImplemented = .established ∧ f.mainChannelAndFloodSafetyMaintained = .established) ∧
    ((art60SedimentAndFloodSystem.expected f).sedimentFloodSystemCompliant = .negated ↔
      f.builtPerBasinAndFloodPlans = .negated ∨ f.monitoringForecastAndSurveySound = .negated ∨
      f.dredgingAndWarpingImplemented = .negated ∨ f.mainChannelAndFloodSafetyMaintained = .negated) := by
  simp [art60SedimentAndFloodSystem, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

@[legal_model] structure Art61Facts where
  backboneDirectoryIssuedByWaterDept : FactStatus
  jointWaterSedimentAndUtilizationApplied : FactStatus
  floodProjectsAndHazardControlBuilt : FactStatus
  operationMaintenanceSafeAndStable : FactStatus
  deriving DecidableEq

@[legal_model] structure Art61Result where
  backboneSystemAndMaintenanceCompliant : FactStatus
  deriving DecidableEq

/-- 第 61 条：骨干水库水沙调控体系与名录、标准化堤防与病险水库除险加固及运行管护。 -/
@[legal_model] def art61BackboneReservoirsAndDikes : LegalModel (Art61Facts → Art61Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 61 "1"
      "国家完善以骨干水库等重大水工程为主的水沙调控体系，采取联合调水调沙、泥沙综合处理利用等措施，提高拦沙输沙能力。纳入水沙调控体系的工程名录由国务院水行政主管部门制定。")
    "水沙调控体系须涵盖国务院水行政部门制定工程名录、联合调水调沙及泥沙利用、防洪工程建设除险与安全运行管护。"
    "涵括第 61 条全部三款分工。"
    (fun f =>
      { backboneSystemAndMaintenanceCompliant := FactStatus.all
          [f.backboneDirectoryIssuedByWaterDept, f.jointWaterSedimentAndUtilizationApplied,
           f.floodProjectsAndHazardControlBuilt, f.operationMaintenanceSafeAndStable] })
    (supporting :=
      [.related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 61 "2"
          "国务院有关部门和黄河流域省级人民政府应当加强黄河干支流控制性水工程、标准化堤防、控制引导河水流向工程等防洪工程体系建设和管理，实施病险水库除险加固和山洪、泥石流灾害防治。")
          "第 61 条第 2 款防洪工程体系与病险水库除险",
       .related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 61 "3"
          "黄河流域管理机构及其所属管理机构和黄河流域县级以上地方人民政府应当加强防洪工程的运行管护，保障工程安全稳定运行。")
          "第 61 条第 3 款防洪工程运行管护"])
    (externalFacts := ["名录制定、联合调水调沙、防洪工程除险加固及运行管护落实状态。"])

theorem art61_backbone_reservoirs_and_dikes_iff (f : Art61Facts) :
    ((art61BackboneReservoirsAndDikes.expected f).backboneSystemAndMaintenanceCompliant = .established ↔
      f.backboneDirectoryIssuedByWaterDept = .established ∧
      f.jointWaterSedimentAndUtilizationApplied = .established ∧
      f.floodProjectsAndHazardControlBuilt = .established ∧
      f.operationMaintenanceSafeAndStable = .established) ∧
    ((art61BackboneReservoirsAndDikes.expected f).backboneSystemAndMaintenanceCompliant = .negated ↔
      f.backboneDirectoryIssuedByWaterDept = .negated ∨
      f.jointWaterSedimentAndUtilizationApplied = .negated ∨
      f.floodProjectsAndHazardControlBuilt = .negated ∨
      f.operationMaintenanceSafeAndStable = .negated) := by
  simp [art61BackboneReservoirsAndDikes, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

@[legal_model] structure Art62Facts where
  planIssuedWithIndicatorsAndWindow : FactStatus
  aquaticImpactMinimized : FactStatus
  dispatchOrderIssued : FactStatus
  executedByLocalGovAndReservoirUnit : FactStatus
  deriving DecidableEq

@[legal_model] structure Art62Result where
  basinDispatchPlanCompliant : FactStatus
  dispatchExecutionCompliant : FactStatus
  deriving DecidableEq

/-- 第 62 条：水沙统一调度方案、减少水生生物栖息地影响义务及地方政府/水库管理单位执行调度指令义务。 -/
@[legal_model] def art62UnifiedWaterSedimentDispatch : LegalModel (Art62Facts → Art62Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 62 "1"
      "国家实行黄河流域水沙统一调度制度。黄河流域管理机构应当组织实施黄河干支流水库群统一调度，编制水沙调控方案，确定重点水库水沙调控运用指标、运用方式、调控起止时间，下达调度指令。水沙调控应当采取措施尽量减少对水生生物及其栖息地的影响。")
    "流域管理机构编案下令须兼顾减少水生生物栖息地影响；指令一经下达，地方政府、水库主管部门和管理单位必须执行。"
    "水库管理单位拒不执行指令的罚则见社区在途 PR 所涉第 117 条，此处仅核行为与执行规范。"
    (fun f =>
      { basinDispatchPlanCompliant :=
          f.planIssuedWithIndicatorsAndWindow.and f.aquaticImpactMinimized
        dispatchExecutionCompliant :=
          fsImplies f.dispatchOrderIssued f.executedByLocalGovAndReservoirUnit })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 62 "2"
        "黄河流域县级以上地方人民政府、水库主管部门和管理单位应当执行黄河流域管理机构的调度指令。")
      "第 62 条第 2 款调度指令刚性执行义务"])
    (externalFacts := ["调控方案要素、生态减损措施、指令下达及地方/水库执行状态。"])

theorem art62_unified_water_sediment_dispatch_iff (f : Art62Facts) :
    ((art62UnifiedWaterSedimentDispatch.expected f).basinDispatchPlanCompliant = .established ↔
      f.planIssuedWithIndicatorsAndWindow = .established ∧ f.aquaticImpactMinimized = .established) ∧
    ((art62UnifiedWaterSedimentDispatch.expected f).basinDispatchPlanCompliant = .negated ↔
      f.planIssuedWithIndicatorsAndWindow = .negated ∨ f.aquaticImpactMinimized = .negated) ∧
    ((art62UnifiedWaterSedimentDispatch.expected f).dispatchExecutionCompliant = .established ↔
      f.dispatchOrderIssued = .negated ∨ f.executedByLocalGovAndReservoirUnit = .established) ∧
    ((art62UnifiedWaterSedimentDispatch.expected f).dispatchExecutionCompliant = .negated ↔
      f.dispatchOrderIssued = .established ∧ f.executedByLocalGovAndReservoirUnit = .negated) := by
  simp [art62UnifiedWaterSedimentDispatch, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_implies_eq_established_iff, fs_implies_eq_negated_iff]

/-! ## 第 63–65 条：三级洪水方案审批备案、防凌调度与防汛指挥机构 -/

/-- 第 63 条三款区分的三级洪水方案类别。 -/
@[legal_model, legal_non_action] inductive FloodPlanTier where
  | basinFloodDefensePlan
  | mainstemAndMajorTributaryDispatchPlan
  | otherTributaryAndProjectDispatchPlan
  deriving DecidableEq

@[legal_model] def art63FloodPlanTiers : LegalModel (List FloodPlanTier) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 63 "1"
      "国务院水行政主管部门组织编制黄河防御洪水方案，经国家防汛抗旱指挥机构审核后，报国务院批准。")
    "第 63 条三款对黄河防御洪水方案、干流及重要支流/重要水工程洪水调度方案、其他支流/水工程洪水调度方案分别配置不同审批与抄送/备案路径。"
    "三类方案的批准主体与抄送/备案义务严格分立，不可混用。"
    [.basinFloodDefensePlan, .mainstemAndMajorTributaryDispatchPlan, .otherTributaryAndProjectDispatchPlan]
    (supporting :=
      [.related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 63 "2"
          "黄河流域管理机构应当会同黄河流域省级人民政府根据批准的黄河防御洪水方案，编制黄河干流和重要支流、重要水工程的洪水调度方案，报国务院水行政主管部门批准并抄送国家防汛抗旱指挥机构和国务院应急管理部门，按照职责组织实施。")
          "第 63 条第 2 款干流及重要支流/水工程洪水调度方案审批抄送",
       .related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 63 "3"
          "黄河流域县级以上地方人民政府组织编制和实施黄河其他支流、水工程的洪水调度方案，并报上一级人民政府防汛抗旱指挥机构和有关主管部门备案。")
          "第 63 条第 3 款其他支流及水工程洪水调度方案备案"])

@[legal_model] def art63FloodPlanTierTerms : LegalModel.EnumerationMapping art63FloodPlanTiers :=
  art63FloodPlanTiers.mapAtoms
    [("黄河防御洪水方案", .basinFloodDefensePlan),
     ("黄河干流和重要支流、重要水工程的洪水调度方案", .mainstemAndMajorTributaryDispatchPlan),
     ("黄河其他支流、水工程的洪水调度方案", .otherTributaryAndProjectDispatchPlan)]

@[legal_model] structure Art63Facts where
  tier : Option FloodPlanTier
  draftedByCompetentAuthority : FactStatus
  reviewedByNationalFloodHq : FactStatus
  approvedByStateCouncil : FactStatus
  approvedByStateCouncilWaterDept : FactStatus
  copiedToNationalFloodHqAndEmergencyDept : FactStatus
  filedWithUpperFloodHqAndDept : FactStatus
  deriving DecidableEq

@[legal_model] structure Art63Result where
  floodPlanProcedureValid : FactStatus
  deriving DecidableEq

/-- 第 63 条：三级洪水防御与调度方案审批、抄送与备案程序核验。 -/
@[legal_model] def art63FloodDefenseAndDispatchPlans : LegalModel (Art63Facts → Art63Result) :=
  LegalModel.literal
    art63FloodPlanTiers.reading.source
    "防御洪水方案须国家防总审核+国务院批准；干流及重要支流调度方案须国务院水行政部门批准并抄送国家防总和应急管理部；其他支流调度方案须报上一级防指和有关主管部门备案。"
    "方案类型未知时保持 `.undetermined`。"
    (fun f =>
      match f.tier with
      | none => { floodPlanProcedureValid := .undetermined }
      | some .basinFloodDefensePlan =>
        { floodPlanProcedureValid := FactStatus.all
            [f.draftedByCompetentAuthority, f.reviewedByNationalFloodHq, f.approvedByStateCouncil] }
      | some .mainstemAndMajorTributaryDispatchPlan =>
        { floodPlanProcedureValid := FactStatus.all
            [f.draftedByCompetentAuthority, f.approvedByStateCouncilWaterDept,
             f.copiedToNationalFloodHqAndEmergencyDept] }
      | some .otherTributaryAndProjectDispatchPlan =>
        { floodPlanProcedureValid :=
            f.draftedByCompetentAuthority.and f.filedWithUpperFloodHqAndDept })
    (supporting := art63FloodPlanTiers.reading.supporting)
    (externalFacts := ["方案分级、编制主体、审核批准及抄送备案完成状态。"])

theorem art63_flood_defense_and_dispatch_plans_iff (f : Art63Facts) :
    ((art63FloodDefenseAndDispatchPlans.expected f).floodPlanProcedureValid = .established ↔
      (f.tier = some .basinFloodDefensePlan ∧ f.draftedByCompetentAuthority = .established ∧
        f.reviewedByNationalFloodHq = .established ∧ f.approvedByStateCouncil = .established) ∨
      (f.tier = some .mainstemAndMajorTributaryDispatchPlan ∧ f.draftedByCompetentAuthority = .established ∧
        f.approvedByStateCouncilWaterDept = .established ∧
        f.copiedToNationalFloodHqAndEmergencyDept = .established) ∨
      (f.tier = some .otherTributaryAndProjectDispatchPlan ∧ f.draftedByCompetentAuthority = .established ∧
        f.filedWithUpperFloodHqAndDept = .established)) ∧
    ((art63FloodDefenseAndDispatchPlans.expected f).floodPlanProcedureValid = .negated ↔
      (f.tier = some .basinFloodDefensePlan ∧ (f.draftedByCompetentAuthority = .negated ∨
        f.reviewedByNationalFloodHq = .negated ∨ f.approvedByStateCouncil = .negated)) ∨
      (f.tier = some .mainstemAndMajorTributaryDispatchPlan ∧ (f.draftedByCompetentAuthority = .negated ∨
        f.approvedByStateCouncilWaterDept = .negated ∨
        f.copiedToNationalFloodHqAndEmergencyDept = .negated)) ∨
      (f.tier = some .otherTributaryAndProjectDispatchPlan ∧ (f.draftedByCompetentAuthority = .negated ∨
        f.filedWithUpperFloodHqAndDept = .negated))) := by
  cases ht : f.tier with
  | none => simp [art63FloodDefenseAndDispatchPlans, LegalModel.literal, ht]
  | some t =>
    cases t <;> simp [art63FloodDefenseAndDispatchPlans, LegalModel.literal, ht, FactStatus.all,
      FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

@[legal_model] structure Art64Facts where
  annualIceFloodPlanIssued : FactStatus
  filedWithStateCouncilWaterDept : FactStatus
  localGovHasIceFloodTask : FactStatus
  includedInLocalFloodPlan : FactStatus
  deriving DecidableEq

@[legal_model] structure Art64Result where
  basinIceFloodPlanCompliant : FactStatus
  localIceFloodPlanCompliant : FactStatus
  deriving DecidableEq

/-- 第 64 条：年度防凌调度方案制定备案及有防凌任务的地方政府将防凌纳入本行政区域防洪规划。 -/
@[legal_model] def art64IceFloodDefense : LegalModel (Art64Facts → Art64Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 64 "1"
      "黄河流域管理机构制定年度防凌调度方案，报国务院水行政主管部门备案，按照职责组织实施。")
    "流域管理机构须制定年度防凌调度方案并报国务院水行政主管部门备案；有防凌任务的县级以上地方政府须将防御凌汛纳入本行政区域防洪规划。"
    "无防凌任务的县级以上地方政府不触发第 2 款纳入义务。"
    (fun f =>
      { basinIceFloodPlanCompliant :=
          f.annualIceFloodPlanIssued.and f.filedWithStateCouncilWaterDept
        localIceFloodPlanCompliant :=
          fsImplies f.localGovHasIceFloodTask f.includedInLocalFloodPlan })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 64 "2"
        "黄河流域有防凌任务的县级以上地方人民政府应当把防御凌汛纳入本行政区域的防洪规划。")
      "第 64 条第 2 款地方防凌纳入防洪规划"])
    (externalFacts := ["年度防凌方案制定备案、地方政府防凌任务属性及纳入防洪规划状态。"])

theorem art64_ice_flood_defense_iff (f : Art64Facts) :
    ((art64IceFloodDefense.expected f).basinIceFloodPlanCompliant = .established ↔
      f.annualIceFloodPlanIssued = .established ∧ f.filedWithStateCouncilWaterDept = .established) ∧
    ((art64IceFloodDefense.expected f).basinIceFloodPlanCompliant = .negated ↔
      f.annualIceFloodPlanIssued = .negated ∨ f.filedWithStateCouncilWaterDept = .negated) ∧
    ((art64IceFloodDefense.expected f).localIceFloodPlanCompliant = .established ↔
      f.localGovHasIceFloodTask = .negated ∨ f.includedInLocalFloodPlan = .established) ∧
    ((art64IceFloodDefense.expected f).localIceFloodPlanCompliant = .negated ↔
      f.localGovHasIceFloodTask = .established ∧ f.includedInLocalFloodPlan = .negated) := by
  simp [art64IceFloodDefense, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_implies_eq_established_iff, fs_implies_eq_negated_iff]

@[legal_model] structure Art65Facts where
  isBasinFloodOrDroughtCommandMatter : FactStatus
  officeLocatedInBasinAuthority : FactStatus
  deriving DecidableEq

@[legal_model] structure Art65Result where
  yellowRiverFloodHqCompetent : FactStatus
  officeArrangementCompliant : FactStatus
  deriving DecidableEq

/-- 第 65 条：黄河防汛抗旱指挥机构指挥职责及办事机构设在黄河流域管理机构。 -/
@[legal_model] def art65FloodControlHeadquarters : LegalModel (Art65Facts → Art65Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 65 "1"
      "黄河防汛抗旱指挥机构负责指挥黄河流域防汛抗旱工作，其办事机构设在黄河流域管理机构，承担黄河防汛抗旱指挥机构的日常工作。")
    "黄河防汛抗旱指挥机构负责流域防汛抗旱指挥，其日常办事机构法定设于黄河流域管理机构。"
    "明确流域级防汛指挥机构与办事机构设置。"
    (fun f =>
      { yellowRiverFloodHqCompetent := f.isBasinFloodOrDroughtCommandMatter
        officeArrangementCompliant := f.officeLocatedInBasinAuthority })
    (externalFacts := ["是否属黄河流域防汛抗旱指挥事项及办事机构设置状态。"])

theorem art65_flood_control_headquarters_iff (f : Art65Facts) :
    ((art65FloodControlHeadquarters.expected f).yellowRiverFloodHqCompetent = .established ↔
      f.isBasinFloodOrDroughtCommandMatter = .established) ∧
    ((art65FloodControlHeadquarters.expected f).yellowRiverFloodHqCompetent = .negated ↔
      f.isBasinFloodOrDroughtCommandMatter = .negated) ∧
    ((art65FloodControlHeadquarters.expected f).officeArrangementCompliant = .established ↔
      f.officeLocatedInBasinAuthority = .established) ∧
    ((art65FloodControlHeadquarters.expected f).officeArrangementCompliant = .negated ↔
      f.officeLocatedInBasinAuthority = .negated) := by
  simp [art65FloodControlHeadquarters, LegalModel.literal]

/-! ## 第 66 条：黄河滩区管控四禁令、生产堤双轨拆除与行洪受淹补偿 -/

@[legal_model] structure Art66Facts where
  inYellowRiverFloodplain : FactStatus
  newUrbanLandOrVillageOrExpansion : FactStatus
  newPermanentBasicFarmland : FactStatus
  existingFarmlandAffectsFloodSafety : FactStatus
  newReclamationOrNewProductionDike : FactStatus
  hasExistingProductionDike : FactStatus
  existingProductionDikeAffectsFloodSafety : FactStatus
  sufferedInundationLossFromFloodConveyanceOrDetention : FactStatus
  deriving DecidableEq

@[legal_model] structure Art66Result where
  newOrExpandedDevelopmentProhibited : FactStatus
  existingFarmlandGradualExitRequired : FactStatus
  productionDikePromptDemolitionRequired : FactStatus
  productionDikeGradualDemolitionRequired : FactStatus
  floodInundationCompensationTriggered : FactStatus
  deriving DecidableEq

/-- 第 66 条：黄河滩区严禁新建扩建城镇村镇、新划基本农田、新开垦荒地和新建生产堤；既有影响防洪基本农田逐步退出；既有生产堤分轨及时拆除与逐步拆除；自然行洪蓄滞受淹损失补偿。 -/
@[legal_model] def art66FloodplainControlAndCompensation : LegalModel (Art66Facts → Art66Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 66 "3"
      "在黄河滩区内，不得新规划城镇建设用地、设立新的村镇，已经规划和设立的，不得扩大范围；不得新划定永久基本农田，已经划定为永久基本农田、影响防洪安全的，应当逐步退出；不得新开垦荒地、新建生产堤，已建生产堤影响防洪安全的应当及时拆除，其他生产堤应当逐步拆除。")
    "滩区内四类新增/扩建行为绝对禁止；既有生产堤无永久保留分支——影响防洪安全须及时拆除，其他生产堤须逐步拆除；第 4 款法定补偿专门面向自然行洪、蓄滞洪水等导致的受淹损失。"
    "精确刻画第 3 款四项禁令、双轨拆除义务与第 4 款受淹补偿的触发边界。"
    (fun f =>
      let anyNewProhibited := fsAny
        [f.newUrbanLandOrVillageOrExpansion, f.newPermanentBasicFarmland,
         f.newReclamationOrNewProductionDike]
      { newOrExpandedDevelopmentProhibited := f.inYellowRiverFloodplain.and anyNewProhibited
        existingFarmlandGradualExitRequired :=
          f.inYellowRiverFloodplain.and f.existingFarmlandAffectsFloodSafety
        productionDikePromptDemolitionRequired := FactStatus.all
          [f.inYellowRiverFloodplain, f.hasExistingProductionDike,
           f.existingProductionDikeAffectsFloodSafety]
        productionDikeGradualDemolitionRequired := FactStatus.all
          [f.inYellowRiverFloodplain, f.hasExistingProductionDike,
           f.existingProductionDikeAffectsFloodSafety.not]
        floodInundationCompensationTriggered :=
          f.inYellowRiverFloodplain.and f.sufferedInundationLossFromFloodConveyanceOrDetention })
    (supporting :=
      [.related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 66 "1"
          "黄河流域管理机构应当会同黄河流域省级人民政府依据黄河流域防洪规划，制定黄河滩区名录，报国务院水行政主管部门批准。黄河流域省级人民政府应当有序安排滩区居民迁建，严格控制向滩区迁入常住人口，实施滩区综合提升治理工程。")
          "第 66 条第 1 款黄河滩区名录与迁建控人口",
       .related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 66 "2"
          "黄河滩区土地利用、基础设施建设和生态保护与修复应当满足河道行洪需要，发挥滩区滞洪、沉沙功能。")
          "第 66 条第 2 款滩区滞洪沉沙功能",
       .related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 66 "4"
          "因黄河滩区自然行洪、蓄滞洪水等导致受淹造成损失的，按照国家有关规定予以补偿。")
          "第 66 条第 4 款自然行洪蓄滞受淹损失补偿"])
    (externalFacts := ["是否位于法定黄河滩区、四类新增/扩建行为、既有农田/生产堤防洪安全影响及是否因自然行洪蓄滞受淹受损。"])

theorem art66_floodplain_control_and_compensation_iff (f : Art66Facts) :
    ((art66FloodplainControlAndCompensation.expected f).newOrExpandedDevelopmentProhibited = .established ↔
      f.inYellowRiverFloodplain = .established ∧
      (f.newUrbanLandOrVillageOrExpansion = .established ∨
       f.newPermanentBasicFarmland = .established ∨
       f.newReclamationOrNewProductionDike = .established)) ∧
    ((art66FloodplainControlAndCompensation.expected f).newOrExpandedDevelopmentProhibited = .negated ↔
      f.inYellowRiverFloodplain = .negated ∨
      (f.newUrbanLandOrVillageOrExpansion = .negated ∧
       f.newPermanentBasicFarmland = .negated ∧
       f.newReclamationOrNewProductionDike = .negated)) ∧
    ((art66FloodplainControlAndCompensation.expected f).existingFarmlandGradualExitRequired = .established ↔
      f.inYellowRiverFloodplain = .established ∧ f.existingFarmlandAffectsFloodSafety = .established) ∧
    ((art66FloodplainControlAndCompensation.expected f).existingFarmlandGradualExitRequired = .negated ↔
      f.inYellowRiverFloodplain = .negated ∨ f.existingFarmlandAffectsFloodSafety = .negated) ∧
    ((art66FloodplainControlAndCompensation.expected f).productionDikePromptDemolitionRequired = .established ↔
      f.inYellowRiverFloodplain = .established ∧ f.hasExistingProductionDike = .established ∧
      f.existingProductionDikeAffectsFloodSafety = .established) ∧
    ((art66FloodplainControlAndCompensation.expected f).productionDikePromptDemolitionRequired = .negated ↔
      f.inYellowRiverFloodplain = .negated ∨ f.hasExistingProductionDike = .negated ∨
      f.existingProductionDikeAffectsFloodSafety = .negated) ∧
    ((art66FloodplainControlAndCompensation.expected f).productionDikeGradualDemolitionRequired = .established ↔
      f.inYellowRiverFloodplain = .established ∧ f.hasExistingProductionDike = .established ∧
      f.existingProductionDikeAffectsFloodSafety = .negated) ∧
    ((art66FloodplainControlAndCompensation.expected f).productionDikeGradualDemolitionRequired = .negated ↔
      f.inYellowRiverFloodplain = .negated ∨ f.hasExistingProductionDike = .negated ∨
      f.existingProductionDikeAffectsFloodSafety = .established) ∧
    ((art66FloodplainControlAndCompensation.expected f).floodInundationCompensationTriggered = .established ↔
      f.inYellowRiverFloodplain = .established ∧
      f.sufferedInundationLossFromFloodConveyanceOrDetention = .established) ∧
    ((art66FloodplainControlAndCompensation.expected f).floodInundationCompensationTriggered = .negated ↔
      f.inYellowRiverFloodplain = .negated ∨
      f.sufferedInundationLossFromFloodConveyanceOrDetention = .negated) := by
  simp [art66FloodplainControlAndCompensation, LegalModel.literal, FactStatus.all, fsAny,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- **第 66 条结构特征定理**：滩区内已建生产堤无论影响或不影响防洪安全，均必然落入及时拆除或逐步拆除之一（无永久保留分支），且单纯拆堤不自动触发第 4 款自然行洪受淹补偿。 -/
theorem art66_production_dike_dual_demolition_and_compensation_separation
    (u fa fm nr : FactStatus) :
    let baseAffecting : Art66Facts :=
      ⟨.established, u, fa, fm, nr, .established, .established, .negated⟩
    let baseNonAffecting : Art66Facts :=
      ⟨.established, u, fa, fm, nr, .established, .negated, .negated⟩
    (art66FloodplainControlAndCompensation.expected baseAffecting).productionDikePromptDemolitionRequired = .established ∧
    (art66FloodplainControlAndCompensation.expected baseAffecting).productionDikeGradualDemolitionRequired = .negated ∧
    (art66FloodplainControlAndCompensation.expected baseNonAffecting).productionDikePromptDemolitionRequired = .negated ∧
    (art66FloodplainControlAndCompensation.expected baseNonAffecting).productionDikeGradualDemolitionRequired = .established ∧
    (art66FloodplainControlAndCompensation.expected baseAffecting).floodInundationCompensationTriggered = .negated := by
  simp [art66FloodplainControlAndCompensation, LegalModel.literal, FactStatus.all,
    FactStatus.and, FactStatus.not]

/-! ## 第 67–69 条：河湖管控与跨穿临河工程等效替代、河道整治与采砂许可禁采区期 -/

@[legal_model] structure Art67Facts where
  inRiverOrLakeManagementScope : FactStatus
  obstructsFloodOrHarmsDikeOrRiverRegime : FactStatus
  illegallyUsesOrOccupiesWaterOrShoreline : FactStatus
  isCrossUnderDikeOrRiversideProject : FactStatus
  meetsFloodControlStandards : FactStatus
  threatensDikeRegimeOrChangesUse : FactStatus
  reducesFloodCapacityOrWaterArea : FactStatus
  reductionTrulyUnavoidable : FactStatus
  equivalentReplacementOrRemedyBuiltSimultaneously : FactStatus
  deriving DecidableEq

@[legal_model] structure Art67Result where
  generalRiverLakeActProhibited : FactStatus
  crossRiverProjectCompliant : FactStatus
  deriving DecidableEq

/-- 第 67 条：河道湖泊管理范围内禁建妨碍行洪构筑物及违法占用水域岸线；跨/穿/穿堤/临河工程防洪要求与“确实无法避免 + 同时建设等效替代或功能补救”窄例外。 -/
@[legal_model] def art67RiverLakeManagementAndCrossings : LegalModel (Art67Facts → Art67Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 67 "2"
      "建设跨河、穿河、穿堤、临河的工程设施，应当符合防洪标准等要求，不得威胁堤防安全、影响河势稳定、擅自改变水域和滩地用途、降低行洪和调蓄能力、缩小水域面积；确实无法避免降低行洪和调蓄能力、缩小水域面积的，应当同时建设等效替代工程或者采取其他功能补救措施。")
    "跨/穿/穿堤/临河工程须符合防洪标准且不得威胁堤防安全、影响河势稳定或擅改用途（不可豁免）；仅降低行洪调蓄能力或缩小水域面积在“确实无法避免”且“同时建设等效替代工程或者采取其他功能补救措施”时允许通过。"
    "威胁堤防安全、影响河势稳定与擅自改变水域滩地用途不适用等效替代例外；相应罚则见社区在途 PR 所涉第 118 条。"
    (fun f =>
      let capacityOk :=
        fsImplies f.reducesFloodCapacityOrWaterArea
          (f.reductionTrulyUnavoidable.and f.equivalentReplacementOrRemedyBuiltSimultaneously)
      let projectOk := FactStatus.all
        [f.meetsFloodControlStandards, f.threatensDikeRegimeOrChangesUse.not, capacityOk]
      { generalRiverLakeActProhibited :=
          f.inRiverOrLakeManagementScope.and
            (f.obstructsFloodOrHarmsDikeOrRiverRegime.or f.illegallyUsesOrOccupiesWaterOrShoreline)
        crossRiverProjectCompliant :=
          fsImplies f.isCrossUnderDikeOrRiversideProject projectOk })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 67 "1"
        "国家加强黄河流域河道、湖泊管理和保护。禁止在河道、湖泊管理范围内建设妨碍行洪的建筑物、构筑物以及从事影响河势稳定、危害河岸堤防安全和其他妨碍河道行洪的活动。禁止违法利用、占用河道、湖泊水域和岸线。河道、湖泊管理范围由黄河流域管理机构和有关县级以上地方人民政府依法科学划定并公布。")
      "第 67 条第 1 款河道湖泊管理范围禁令"])
    (externalFacts := ["河湖管理范围、妨碍行洪或违法占用行为、工程类型、防洪标准、不可豁免危害及等效替代同步建设状态。"])

theorem art67_river_lake_management_and_crossings_iff (f : Art67Facts) :
    ((art67RiverLakeManagementAndCrossings.expected f).generalRiverLakeActProhibited = .established ↔
      f.inRiverOrLakeManagementScope = .established ∧
      (f.obstructsFloodOrHarmsDikeOrRiverRegime = .established ∨
       f.illegallyUsesOrOccupiesWaterOrShoreline = .established)) ∧
    ((art67RiverLakeManagementAndCrossings.expected f).generalRiverLakeActProhibited = .negated ↔
      f.inRiverOrLakeManagementScope = .negated ∨
      (f.obstructsFloodOrHarmsDikeOrRiverRegime = .negated ∧
       f.illegallyUsesOrOccupiesWaterOrShoreline = .negated)) ∧
    ((art67RiverLakeManagementAndCrossings.expected f).crossRiverProjectCompliant = .established ↔
      f.isCrossUnderDikeOrRiversideProject = .negated ∨
      (f.meetsFloodControlStandards = .established ∧
       f.threatensDikeRegimeOrChangesUse = .negated ∧
       (f.reducesFloodCapacityOrWaterArea = .negated ∨
        (f.reductionTrulyUnavoidable = .established ∧
         f.equivalentReplacementOrRemedyBuiltSimultaneously = .established)))) ∧
    ((art67RiverLakeManagementAndCrossings.expected f).crossRiverProjectCompliant = .negated ↔
      f.isCrossUnderDikeOrRiversideProject = .established ∧
      (f.meetsFloodControlStandards = .negated ∨
       f.threatensDikeRegimeOrChangesUse = .established ∨
       (f.reducesFloodCapacityOrWaterArea = .established ∧
        (f.reductionTrulyUnavoidable = .negated ∨
         f.equivalentReplacementOrRemedyBuiltSimultaneously = .negated)))) := by
  simp [art67RiverLakeManagementAndCrossings, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff,
    fs_implies_eq_established_iff, fs_implies_eq_negated_iff]

@[legal_model] structure Art68Facts where
  suspendedAndWanderingChannelGoverned : FactStatus
  riverRegimeAndFlowPathAndFloodSecured : FactStatus
  greenEcoCorridorBuilt : FactStatus
  deriving DecidableEq

@[legal_model] structure Art68Result where
  channelGovernanceCompliant : FactStatus
  greenCorridorPremiseSatisfied : FactStatus
  deriving DecidableEq

/-- 第 68 条：河道清障疏浚与悬河/游荡性河道整治，以及以稳定河势、规范流路、保障行洪能力为前提建设绿色生态走廊。 -/
@[legal_model] def art68ChannelGovernanceAndGreenCorridor : LegalModel (Art68Facts → Art68Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 68 "2"
      "国家支持黄河流域有关地方人民政府以稳定河势、规范流路、保障行洪能力为前提，统筹河道岸线保护修复、退耕还湿，建设集防洪、生态保护等功能于一体的绿色生态走廊。")
    "建设河道绿色生态走廊须以稳定河势、规范流路、保障行洪能力为法定前提。"
    "将防洪河势安全确立为生态走廊建设前置条件。"
    (fun f =>
      { channelGovernanceCompliant := f.suspendedAndWanderingChannelGoverned
        greenCorridorPremiseSatisfied :=
          fsImplies f.greenEcoCorridorBuilt f.riverRegimeAndFlowPathAndFloodSecured })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 68 "1"
        "黄河流域河道治理，应当因地制宜采取河道清障、清淤疏浚、岸坡整治、堤防加固、水源涵养与水土保持、河湖管护等治理措施，加强悬河和游荡性河道整治，增强河道、湖泊、水库防御洪水能力。")
      "第 68 条第 1 款悬河与游荡性河道整治"])
    (externalFacts := ["悬河游荡性河道整治、绿色生态走廊建设及三项防洪前提满足状态。"])

theorem art68_channel_governance_and_green_corridor_iff (f : Art68Facts) :
    ((art68ChannelGovernanceAndGreenCorridor.expected f).channelGovernanceCompliant = .established ↔
      f.suspendedAndWanderingChannelGoverned = .established) ∧
    ((art68ChannelGovernanceAndGreenCorridor.expected f).channelGovernanceCompliant = .negated ↔
      f.suspendedAndWanderingChannelGoverned = .negated) ∧
    ((art68ChannelGovernanceAndGreenCorridor.expected f).greenCorridorPremiseSatisfied = .established ↔
      f.greenEcoCorridorBuilt = .negated ∨ f.riverRegimeAndFlowPathAndFloodSecured = .established) ∧
    ((art68ChannelGovernanceAndGreenCorridor.expected f).greenCorridorPremiseSatisfied = .negated ↔
      f.greenEcoCorridorBuilt = .established ∧ f.riverRegimeAndFlowPathAndFloodSecured = .negated) := by
  simp [art68ChannelGovernanceAndGreenCorridor, LegalModel.literal,
    fs_implies_eq_established_iff, fs_implies_eq_negated_iff]

@[legal_model] structure Art69Facts where
  conductsRiverSandMining : FactStatus
  holdsLawfulSandMiningPermit : FactStatus
  inProhibitedSandMiningZone : FactStatus
  duringProhibitedSandMiningPeriod : FactStatus
  deriving DecidableEq

@[legal_model] structure Art69Result where
  sandMiningProhibited : FactStatus
  sandMiningLawful : FactStatus
  deriving DecidableEq

/-- 第 69 条：河道采砂规划和许可制度，及禁采区和禁采期绝对禁止采砂（持证不得突破禁采区或禁采期）。 -/
@[legal_model] def art69RiverSandMiningPermitAndBan : LegalModel (Art69Facts → Art69Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 69 "2"
      "黄河流域管理机构和黄河流域县级以上地方人民政府依法划定禁采区，规定禁采期，并向社会公布。禁止在黄河流域禁采区和禁采期从事河道采砂活动。")
    "河道采砂须同时满足依法取得采砂许可、不在禁采区且不在禁采期三项条件；无证或落入禁采区/禁采期任一情形即触发禁止。"
    "第 2 款禁采区/禁采期禁令优先于一般采砂许可。"
    (fun f =>
      let zoneOrPeriodBan := f.inProhibitedSandMiningZone.or f.duringProhibitedSandMiningPeriod
      let lawfulCond := FactStatus.all
        [f.holdsLawfulSandMiningPermit, f.inProhibitedSandMiningZone.not,
         f.duringProhibitedSandMiningPeriod.not]
      { sandMiningProhibited :=
          f.conductsRiverSandMining.and (f.holdsLawfulSandMiningPermit.not.or zoneOrPeriodBan)
        sandMiningLawful := fsImplies f.conductsRiverSandMining lawfulCond })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 69 "1"
        "国家实行黄河流域河道采砂规划和许可制度。黄河流域河道采砂应当依法取得采砂许可。")
      "第 69 条第 1 款河道采砂许可制度"])
    (externalFacts := ["是否从事河道采砂、是否持有效采砂许可及是否处于已公布禁采区或禁采期。"])

theorem art69_river_sand_mining_permit_and_ban_iff (f : Art69Facts) :
    ((art69RiverSandMiningPermitAndBan.expected f).sandMiningProhibited = .established ↔
      f.conductsRiverSandMining = .established ∧
      (f.holdsLawfulSandMiningPermit = .negated ∨
       f.inProhibitedSandMiningZone = .established ∨
       f.duringProhibitedSandMiningPeriod = .established)) ∧
    ((art69RiverSandMiningPermitAndBan.expected f).sandMiningProhibited = .negated ↔
      f.conductsRiverSandMining = .negated ∨
      (f.holdsLawfulSandMiningPermit = .established ∧
       f.inProhibitedSandMiningZone = .negated ∧
       f.duringProhibitedSandMiningPeriod = .negated)) ∧
    ((art69RiverSandMiningPermitAndBan.expected f).sandMiningLawful = .established ↔
      f.conductsRiverSandMining = .negated ∨
      (f.holdsLawfulSandMiningPermit = .established ∧
       f.inProhibitedSandMiningZone = .negated ∧
       f.duringProhibitedSandMiningPeriod = .negated)) ∧
    ((art69RiverSandMiningPermitAndBan.expected f).sandMiningLawful = .negated ↔
      f.conductsRiverSandMining = .established ∧
      (f.holdsLawfulSandMiningPermit = .negated ∨
       f.inProhibitedSandMiningZone = .established ∨
       f.duringProhibitedSandMiningPeriod = .established)) := by
  simp [art69RiverSandMiningPermitAndBan, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff,
    fs_implies_eq_established_iff, fs_implies_eq_negated_iff]

/-! ## 第 70 条：七座骨干水库库区管理 vs 五座水库网箱/围网/拦河拉网养殖禁令非对称 -/

/-- 第 70 条第 1 款明列的七座干支流骨干水库。 -/
@[legal_model, legal_non_action] inductive BackboneReservoir where
  | longyangxia | liujiaxia | sanmenxia | xiaolangdi | guxian | luhun | hekoucun
  deriving DecidableEq

@[legal_model] def art70BackboneReservoirs : LegalModel (List BackboneReservoir) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 70 "1"
      "国务院有关部门应当会同黄河流域省级人民政府加强对龙羊峡、刘家峡、三门峡、小浪底、故县、陆浑、河口村等干支流骨干水库库区的管理，科学调控水库水位，加强库区水土保持、生态保护和地质灾害防治工作。")
    "第 70 条第 1 款明列七座干支流骨干水库库区管理对象，而第 2 款网箱/围网/拦河拉网禁养名单仅列后五座（未列龙羊峡、刘家峡）。"
    "精确保持两款列举差异，不擅自将第 2 款禁养范围扩展至龙羊峡、刘家峡。"
    [.longyangxia, .liujiaxia, .sanmenxia, .xiaolangdi, .guxian, .luhun, .hekoucun]

@[legal_model] def art70BackboneReservoirTerms :
    LegalModel.EnumerationMapping art70BackboneReservoirs :=
  art70BackboneReservoirs.mapAtoms
    [("龙羊峡", .longyangxia), ("刘家峡", .liujiaxia), ("三门峡", .sanmenxia),
     ("小浪底", .xiaolangdi), ("故县", .guxian), ("陆浑", .luhun), ("河口村", .hekoucun)]

/-- 第 70 条第 2 款明列禁止的三类库区养殖方式。 -/
@[legal_model, legal_non_action] inductive ReservoirAquacultureBanMethod where
  | cage | enclosureNet | riverBlockingNet
  deriving DecidableEq

@[legal_model] def art70ProhibitedAquacultureMethods :
    LegalModel (List ReservoirAquacultureBanMethod) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 70 "2"
      "在三门峡、小浪底、故县、陆浑、河口村水库库区养殖，应当满足水沙调控和防洪要求，禁止采用网箱、围网和拦河拉网方式养殖。")
    "第 70 条第 2 款明文禁止在五座指定水库库区采用网箱、围网和拦河拉网方式养殖。"
    "对应行政处罚见社区在途 PR 所涉第 112 条第 3 款。"
    [.cage, .enclosureNet, .riverBlockingNet]

@[legal_model] def art70ProhibitedAquacultureMethodTerms :
    LegalModel.EnumerationMapping art70ProhibitedAquacultureMethods :=
  art70ProhibitedAquacultureMethods.mapAtoms
    [("网箱", .cage), ("围网", .enclosureNet), ("拦河拉网", .riverBlockingNet)]

@[legal_model] structure Art70Facts where
  reservoir : Option BackboneReservoir
  aquacultureConducted : FactStatus
  meetsSedimentAndFloodRequirements : FactStatus
  usesBannedMethod : ReservoirAquacultureBanMethod → FactStatus

@[legal_model] structure Art70Result where
  inParagraph1SevenReservoirManagement : FactStatus
  inParagraph2FiveReservoirScope : FactStatus
  aquacultureMethodProhibitedByP2 : FactStatus
  p2AquacultureCompliant : FactStatus
  deriving DecidableEq

/-- 第 70 条：七座骨干水库库区管理与五座指定水库库区养殖防洪要求及网箱/围网/拦河拉网禁令。 -/
@[legal_model] def art70BackboneReservoirManagementAndAquaculture :
    LegalModel (Art70Facts → Art70Result) :=
  LegalModel.literal
    art70ProhibitedAquacultureMethods.reading.source
    "七座明列水库均纳入第 1 款库区管理；仅三门峡、小浪底、故县、陆浑、河口村五座水库库区受第 2 款网箱/围网/拦河拉网明确禁令及防洪调控养殖要件约束。"
    "上游龙羊峡、刘家峡水库养殖须另查地方性法规或水源保护规范，不落入本条第 2 款明文五库禁令。"
    (fun f =>
      let inP1 : FactStatus := match f.reservoir with
        | none => .undetermined
        | some _ => .established
      let inP2 : FactStatus := match f.reservoir with
        | none => .undetermined
        | some .longyangxia | some .liujiaxia => .negated
        | some .sanmenxia | some .xiaolangdi | some .guxian | some .luhun | some .hekoucun => .established
      let anyBanned := fsAny (art70ProhibitedAquacultureMethods.expected.map f.usesBannedMethod)
      let p2Act := inP2.and f.aquacultureConducted
      { inParagraph1SevenReservoirManagement := inP1
        inParagraph2FiveReservoirScope := inP2
        aquacultureMethodProhibitedByP2 := p2Act.and anyBanned
        p2AquacultureCompliant :=
          fsImplies p2Act (f.meetsSedimentAndFloodRequirements.and anyBanned.not) })
    (supporting := [.related art70BackboneReservoirs.reading.source "第 70 条第 1 款七座干支流骨干水库库区管理"])
    (externalFacts := ["所涉骨干水库名称、是否开展养殖、是否满足水沙调控和防洪要求及三类禁用网具使用状态。"])

theorem art70_backbone_reservoir_and_aquaculture_iff (f : Art70Facts) :
    ((art70BackboneReservoirManagementAndAquaculture.expected f).inParagraph1SevenReservoirManagement = .established ↔
      f.reservoir.isSome = true) ∧
    ((art70BackboneReservoirManagementAndAquaculture.expected f).inParagraph1SevenReservoirManagement = .negated ↔
      False) ∧
    ((art70BackboneReservoirManagementAndAquaculture.expected f).inParagraph2FiveReservoirScope = .established ↔
      f.reservoir = some .sanmenxia ∨ f.reservoir = some .xiaolangdi ∨
      f.reservoir = some .guxian ∨ f.reservoir = some .luhun ∨ f.reservoir = some .hekoucun) ∧
    ((art70BackboneReservoirManagementAndAquaculture.expected f).inParagraph2FiveReservoirScope = .negated ↔
      f.reservoir = some .longyangxia ∨ f.reservoir = some .liujiaxia) ∧
    ((art70BackboneReservoirManagementAndAquaculture.expected f).aquacultureMethodProhibitedByP2 = .established ↔
      (f.reservoir = some .sanmenxia ∨ f.reservoir = some .xiaolangdi ∨
       f.reservoir = some .guxian ∨ f.reservoir = some .luhun ∨ f.reservoir = some .hekoucun) ∧
      f.aquacultureConducted = .established ∧
      (f.usesBannedMethod .cage = .established ∨
       f.usesBannedMethod .enclosureNet = .established ∨
       f.usesBannedMethod .riverBlockingNet = .established)) ∧
    ((art70BackboneReservoirManagementAndAquaculture.expected f).aquacultureMethodProhibitedByP2 = .negated ↔
      f.reservoir = some .longyangxia ∨ f.reservoir = some .liujiaxia ∨
      f.aquacultureConducted = .negated ∨
      (f.usesBannedMethod .cage = .negated ∧
       f.usesBannedMethod .enclosureNet = .negated ∧
       f.usesBannedMethod .riverBlockingNet = .negated)) ∧
    ((art70BackboneReservoirManagementAndAquaculture.expected f).p2AquacultureCompliant = .established ↔
      f.reservoir = some .longyangxia ∨ f.reservoir = some .liujiaxia ∨
      f.aquacultureConducted = .negated ∨
      (f.meetsSedimentAndFloodRequirements = .established ∧
       f.usesBannedMethod .cage = .negated ∧
       f.usesBannedMethod .enclosureNet = .negated ∧
       f.usesBannedMethod .riverBlockingNet = .negated)) ∧
    ((art70BackboneReservoirManagementAndAquaculture.expected f).p2AquacultureCompliant = .negated ↔
      (f.reservoir = some .sanmenxia ∨ f.reservoir = some .xiaolangdi ∨
       f.reservoir = some .guxian ∨ f.reservoir = some .luhun ∨ f.reservoir = some .hekoucun) ∧
      f.aquacultureConducted = .established ∧
      (f.meetsSedimentAndFloodRequirements = .negated ∨
       f.usesBannedMethod .cage = .established ∨
       f.usesBannedMethod .enclosureNet = .established ∨
       f.usesBannedMethod .riverBlockingNet = .established)) := by
  cases hr : f.reservoir with
  | none =>
    simp [art70BackboneReservoirManagementAndAquaculture, art70ProhibitedAquacultureMethods,
      LegalModel.literal, hr, fsAny, FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
      fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
      fs_not_eq_established_iff, fs_not_eq_negated_iff,
      fs_implies_eq_established_iff, fs_implies_eq_negated_iff]
  | some r =>
    cases r <;> simp [art70BackboneReservoirManagementAndAquaculture, art70ProhibitedAquacultureMethods,
      LegalModel.literal, hr, fsAny, FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
      fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
      fs_not_eq_established_iff, fs_not_eq_negated_iff,
      fs_implies_eq_established_iff, fs_implies_eq_negated_iff]

/-- **第 70 条跨款七库 vs 五库非对称定理**：龙羊峡与刘家峡水库均属第 1 款明列骨干水库管理范围，却均落于第 2 款五库网箱/围网/拦河拉网养殖禁令范围之外，与三门峡等五库形成显性法条边界非对称。 -/
theorem art70_seven_vs_five_reservoir_aquaculture_asymmetry (m : FactStatus) :
    let cageFn : ReservoirAquacultureBanMethod → FactStatus := fun _ => .established
    (art70BackboneReservoirManagementAndAquaculture.expected ⟨some .longyangxia, .established, m, cageFn⟩).inParagraph1SevenReservoirManagement = .established ∧
    (art70BackboneReservoirManagementAndAquaculture.expected ⟨some .longyangxia, .established, m, cageFn⟩).aquacultureMethodProhibitedByP2 = .negated ∧
    (art70BackboneReservoirManagementAndAquaculture.expected ⟨some .liujiaxia, .established, m, cageFn⟩).inParagraph1SevenReservoirManagement = .established ∧
    (art70BackboneReservoirManagementAndAquaculture.expected ⟨some .liujiaxia, .established, m, cageFn⟩).aquacultureMethodProhibitedByP2 = .negated ∧
    (art70BackboneReservoirManagementAndAquaculture.expected ⟨some .xiaolangdi, .established, m, cageFn⟩).aquacultureMethodProhibitedByP2 = .established := by
  simp [art70BackboneReservoirManagementAndAquaculture, art70ProhibitedAquacultureMethods,
    LegalModel.literal, fsAny, FactStatus.and, FactStatus.or]

/-! ## 第 71 条：城市防洪排涝统筹与定期应急演练 -/

@[legal_model] structure Art71Facts where
  urbanFloodAndDrainageCoordinated : FactStatus
  monitoringWarningAndDisasterSystemSound : FactStatus
  publicityAndPeriodicDrillsConducted : FactStatus
  deriving DecidableEq

@[legal_model] structure Art71Result where
  urbanFloodDefenseCompliant : FactStatus
  deriving DecidableEq

/-- 第 71 条：黄河流域城市人民政府统筹防洪排涝、健全监测预警与防灾减灾体系、定期组织应急演练。 -/
@[legal_model] def art71UrbanFloodAndDrainage : LegalModel (Art71Facts → Art71Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 71 "1"
      "黄河流域城市人民政府应当统筹城市防洪和排涝工作，加强城市防洪排涝设施建设和管理，完善城市洪涝灾害监测预警机制，健全城市防灾减灾体系，提升城市洪涝灾害防御和应对能力。")
    "流域城市政府须同时落实防洪排涝设施统筹、监测预警防灾体系与定期组织应急演练三项义务。"
    "涵括第 71 条第 1、2 款城市政府职责。"
    (fun f =>
      { urbanFloodDefenseCompliant := FactStatus.all
          [f.urbanFloodAndDrainageCoordinated, f.monitoringWarningAndDisasterSystemSound,
           f.publicityAndPeriodicDrillsConducted] })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 71 "2"
        "黄河流域城市人民政府及其有关部门应当加强洪涝灾害防御宣传教育和社会动员，定期组织开展应急演练，增强社会防范意识。")
      "第 71 条第 2 款洪涝防御宣传动员与定期应急演练"])
    (externalFacts := ["城市防洪排涝统筹、监测预警体系及定期应急演练落实状态。"])

theorem art71_urban_flood_and_drainage_iff (f : Art71Facts) :
    ((art71UrbanFloodAndDrainage.expected f).urbanFloodDefenseCompliant = .established ↔
      f.urbanFloodAndDrainageCoordinated = .established ∧
      f.monitoringWarningAndDisasterSystemSound = .established ∧
      f.publicityAndPeriodicDrillsConducted = .established) ∧
    ((art71UrbanFloodAndDrainage.expected f).urbanFloodDefenseCompliant = .negated ↔
      f.urbanFloodAndDrainageCoordinated = .negated ∨
      f.monitoringWarningAndDisasterSystemSound = .negated ∨
      f.publicityAndPeriodicDrillsConducted = .negated) := by
  simp [art71UrbanFloodAndDrainage, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

end CnLaw.Semantics.Ecology.YellowRiverProtectionDisjoint.SedimentAndFloodControl
