import CnLaw.Semantics.Ecology.YellowRiver.Common

/-!
# 《中华人民共和国黄河保护法》第三章 生态保护与修复（全章 16 条）

本模块形式化《中华人民共和国黄河保护法》（`cn_07_022`，2023 年 4 月 1 日施行）
第三章生态保护与修复全部 16 条条文：第 29 至 44 条（全部为未认领条文）。

核心建模内容与法学发现：
1. **源头保护与上游特定河湖禁令**（第 29–30 条）：山水林田湖草沙一体化系统治理；明列上游约古宗列曲、
   扎陵湖、鄂陵湖、玛多河湖群四类河湖管理范围内禁止采矿、采砂、渔猎；
2. **公益林补水与 25 度陡坡地开垦禁令及省级收严衔接**（第 31–32 条）：精确整数建模二十五度以上禁垦
   阈值与省级“小于二十五度”单向收严（省级不得放宽高于 25°），并列呈现第 32 条第 2 款关于县级
   “划定并公布”是否构成禁令适用前置要件的双候选解释（`.unverified`）及精确分歧域定理；
3. **水土流失治理、淤地坝保护与脆弱区生产建设例外双读法**（第 33–35 条）：淤地坝禁止损坏与擅自占用；
   并列呈现第 35 条第 1 款“确因国家发展战略和国计民生需要”合取 vs 析取双候选解释（`.unverified`）
   及精确分歧域定理；
4. **入海河口备用流路、两级生态流量指标、自然保护地与生物多样性**（第 36–42 条）：严禁侵占刁口河等
   备用入海流路；干流/重要支流与一般河流生态流量两级审批备案分工；禁止开放水域养殖投放外来物种；
   区分禁渔期生产性捕捞禁令与全时段绝对禁止电鱼/毒鱼/炸鱼；
5. **地下水超采治理与土地复垦义务主体分轨**（第 43–44 条）：明确生产建设者复垦义务与历史遗留/自然灾害
   损毁土地由县级以上地方政府组织复垦的兜底边界。
-/

namespace CnLaw.Semantics.Ecology.YellowRiverProtectionDisjoint.EcologicalProtection

open CnLaw CnLaw.Organization CnLaw.LegalModel CnLaw.Interpretation
open CnLaw.Semantics.Ecology.YellowRiverProtectionDisjoint

/-! ## 第 29 条：山水林田湖草沙一体化系统治理与生态修复规划 -/

@[legal_model] structure Art29Facts where
  integratedProtectionApplied : FactStatus
  naturalRecoveryPrioritized : FactStatus
  combinedWithArtificialRestoration : FactStatus
  spatialEcoRestorationPlanDrafted : FactStatus
  majorRestorationProjectsImplemented : FactStatus
  deriving DecidableEq

@[legal_model] structure Art29Result where
  systemGovernanceCompliant : FactStatus
  nationalRestorationPlanCompliant : FactStatus
  deriving DecidableEq

/-- 第 29 条：山水林田湖草沙一体化保护修复、自然恢复为主与人工修复相结合，及国土空间生态修复规划编制实施。 -/
@[legal_model] def art29IntegratedEcoRestoration : LegalModel (Art29Facts → Art29Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 29 "1"
      "国家加强黄河流域生态保护与修复，坚持山水林田湖草沙一体化保护与修复，实行自然恢复为主、自然恢复与人工修复相结合的系统治理。")
    "系统治理须同时体现一体化保护修复、自然恢复为主及自然恢复与人工修复相结合；自然资源主管部门须会同有关部门编规划并实施重大工程。"
    "确立生态修复基本路径与规划职责。"
    (fun f =>
      { systemGovernanceCompliant := FactStatus.all
          [f.integratedProtectionApplied, f.naturalRecoveryPrioritized,
           f.combinedWithArtificialRestoration]
        nationalRestorationPlanCompliant :=
          f.spatialEcoRestorationPlanDrafted.and f.majorRestorationProjectsImplemented })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 29 "2"
        "国务院自然资源主管部门应当会同国务院有关部门编制黄河流域国土空间生态修复规划，组织实施重大生态修复工程，统筹推进黄河流域生态保护与修复工作。")
      "第 29 条第 2 款黄河流域国土空间生态修复规划与重大工程"])
    (externalFacts := ["一体化保护、自然恢复与人工修复结合状态及规划与重大工程落实情况。"])

theorem art29_integrated_eco_restoration_iff (f : Art29Facts) :
    ((art29IntegratedEcoRestoration.expected f).systemGovernanceCompliant = .established ↔
      f.integratedProtectionApplied = .established ∧ f.naturalRecoveryPrioritized = .established ∧
      f.combinedWithArtificialRestoration = .established) ∧
    ((art29IntegratedEcoRestoration.expected f).systemGovernanceCompliant = .negated ↔
      f.integratedProtectionApplied = .negated ∨ f.naturalRecoveryPrioritized = .negated ∨
      f.combinedWithArtificialRestoration = .negated) ∧
    ((art29IntegratedEcoRestoration.expected f).nationalRestorationPlanCompliant = .established ↔
      f.spatialEcoRestorationPlanDrafted = .established ∧ f.majorRestorationProjectsImplemented = .established) ∧
    ((art29IntegratedEcoRestoration.expected f).nationalRestorationPlanCompliant = .negated ↔
      f.spatialEcoRestorationPlanDrafted = .negated ∨ f.majorRestorationProjectsImplemented = .negated) := by
  simp [art29IntegratedEcoRestoration, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 30 条：水源涵养区保护与上游特定河湖禁采禁猎 -/

/-- 第 30 条第 2 款明列的黄河上游特定保护河湖。 -/
@[legal_model, legal_non_action] inductive UpstreamProtectedWater where
  | yueguzongliequ | zhalingLake | elingLake | maduoLakes
  deriving DecidableEq

@[legal_model] def art30UpstreamWaters : LegalModel (List UpstreamProtectedWater) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 30 "2"
      "禁止在黄河上游约古宗列曲、扎陵湖、鄂陵湖、玛多河湖群等河道、湖泊管理范围内从事采矿、采砂、渔猎等活动，维持河道、湖泊天然状态。")
    "第 30 条第 2 款明列四处上游河湖，且以“等”字保持开放列举，未尽其他河湖另行核定。"
    "仅明列四处上游重点河湖；其他同类河湖通过 `inOtherListedUpstreamScope` 另核。"
    [.yueguzongliequ, .zhalingLake, .elingLake, .maduoLakes]

@[legal_model] def art30UpstreamWaterTerms : LegalModel.EnumerationMapping art30UpstreamWaters :=
  art30UpstreamWaters.mapAtoms
    [("约古宗列曲", .yueguzongliequ), ("扎陵湖", .zhalingLake),
     ("鄂陵湖", .elingLake), ("玛多河湖群", .maduoLakes)]

/-- 第 30 条第 2 款明列禁止的三类活动。 -/
@[legal_model, legal_non_action] inductive UpstreamProhibitedActivity where
  | mining | sandMining | fishingHunting
  deriving DecidableEq

@[legal_model] def art30ProhibitedActivities : LegalModel (List UpstreamProhibitedActivity) :=
  LegalModel.literal
    art30UpstreamWaters.reading.source
    "上游特定河湖管理范围内明文禁止采矿、采砂、渔猎等活动。"
    "明列三类活动，其他同等破坏天然状态的活动由 `otherDestructiveActivity` 另核。"
    [.mining, .sandMining, .fishingHunting]

@[legal_model] def art30ProhibitedActivityTerms :
    LegalModel.EnumerationMapping art30ProhibitedActivities :=
  art30ProhibitedActivities.mapAtoms
    [("采矿", .mining), ("采砂", .sandMining), ("渔猎", .fishingHunting)]

@[legal_model] structure Art30Facts where
  inNamedUpstreamWaterScope : UpstreamProtectedWater → FactStatus
  inOtherUpstreamWaterScope : FactStatus
  activityOccurs : UpstreamProhibitedActivity → FactStatus
  otherProhibitedActivity : FactStatus
  sourceConservationStrengthened : FactStatus

@[legal_model] structure Art30Result where
  activityProhibited : FactStatus
  sourceConservationCompliant : FactStatus
  deriving DecidableEq

/-- 第 30 条：水源涵养区保护及黄河上游特定河湖管理范围内采矿、采砂、渔猎等活动禁令。 -/
@[legal_model] def art30WaterSourceConservation : LegalModel (Art30Facts → Art30Result) :=
  LegalModel.literal
    art30UpstreamWaters.reading.source
    "在约古宗列曲、扎陵湖、鄂陵湖、玛多河湖群等河道湖泊管理范围内从事采矿、采砂、渔猎等活动即触发本款禁令。"
    "开放列举保留 `inOtherUpstreamWaterScope` 与 `otherProhibitedActivity` 三态核定入口。"
    (fun f =>
      let inScope := fsAny
        ((art30UpstreamWaters.expected.map f.inNamedUpstreamWaterScope) ++ [f.inOtherUpstreamWaterScope])
      let badAct := fsAny
        ((art30ProhibitedActivities.expected.map f.activityOccurs) ++ [f.otherProhibitedActivity])
      { activityProhibited := inScope.and badAct
        sourceConservationCompliant := f.sourceConservationStrengthened })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 30 "1"
        "国家加强对黄河水源涵养区的保护，加大对黄河干流和支流源头、水源涵养区的雪山冰川、高原冻土、高寒草甸、草原、湿地、荒漠、泉域等的保护力度。")
      "第 30 条第 1 款黄河水源涵养区保护力度要求"])
    (externalFacts := ["是否处于上游特定河湖管理范围、是否从事采矿/采砂/渔猎等活动及水源涵养区保护情况。"])

theorem art30_water_source_conservation_iff (f : Art30Facts) :
    ((art30WaterSourceConservation.expected f).activityProhibited = .established ↔
      (f.inNamedUpstreamWaterScope .yueguzongliequ = .established ∨
       f.inNamedUpstreamWaterScope .zhalingLake = .established ∨
       f.inNamedUpstreamWaterScope .elingLake = .established ∨
       f.inNamedUpstreamWaterScope .maduoLakes = .established ∨
       f.inOtherUpstreamWaterScope = .established) ∧
      (f.activityOccurs .mining = .established ∨
       f.activityOccurs .sandMining = .established ∨
       f.activityOccurs .fishingHunting = .established ∨
       f.otherProhibitedActivity = .established)) ∧
    ((art30WaterSourceConservation.expected f).activityProhibited = .negated ↔
      (f.inNamedUpstreamWaterScope .yueguzongliequ = .negated ∧
       f.inNamedUpstreamWaterScope .zhalingLake = .negated ∧
       f.inNamedUpstreamWaterScope .elingLake = .negated ∧
       f.inNamedUpstreamWaterScope .maduoLakes = .negated ∧
       f.inOtherUpstreamWaterScope = .negated) ∨
      (f.activityOccurs .mining = .negated ∧
       f.activityOccurs .sandMining = .negated ∧
       f.activityOccurs .fishingHunting = .negated ∧
       f.otherProhibitedActivity = .negated)) ∧
    ((art30WaterSourceConservation.expected f).sourceConservationCompliant = .established ↔
      f.sourceConservationStrengthened = .established) ∧
    ((art30WaterSourceConservation.expected f).sourceConservationCompliant = .negated ↔
      f.sourceConservationStrengthened = .negated) := by
  simp [art30WaterSourceConservation, art30UpstreamWaters, art30ProhibitedActivities,
    LegalModel.literal, fsAny, FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-! ## 第 31 条：公益林划定、水资源承载力内补水与重点区防沙治沙修复 -/

@[legal_model] structure Art31Facts where
  isImportantOrFragileEcoZone : FactStatus
  publicWelfareForestDelineatedAndManaged : FactStatus
  needsSupplementalIrrigation : FactStatus
  withinWaterCarryingCapacity : FactStatus
  localDesertificationAndRestorationDone : FactStatus
  deriving DecidableEq

@[legal_model] structure Art31Result where
  publicWelfareForestCompliant : FactStatus
  supplementalIrrigationPermitted : FactStatus
  regionalRestorationCompliant : FactStatus
  deriving DecidableEq

/-- 第 31 条：重要生态功能区/生态脆弱区公益林划定严管、补水须在水资源承载能力范围内，以及重点区域防沙治沙修复。 -/
@[legal_model] def art31ForestWetlandAndDesertification : LegalModel (Art31Facts → Art31Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 31 "1"
      "国务院和黄河流域省级人民政府应当依法在重要生态功能区域、生态脆弱区域划定公益林，实施严格管护；需要补充灌溉的，在水资源承载能力范围内合理安排灌溉用水。")
    "重要生态功能区或生态脆弱区须依法划定公益林并严格管护；公益林补充灌溉须受水资源承载能力约束；地方政府须落实防沙治沙与重点区修复。"
    "补充灌溉须以水资源承载能力为硬性边界。"
    (fun f =>
      { publicWelfareForestCompliant :=
          fsImplies f.isImportantOrFragileEcoZone f.publicWelfareForestDelineatedAndManaged
        supplementalIrrigationPermitted :=
          f.needsSupplementalIrrigation.and f.withinWaterCarryingCapacity
        regionalRestorationCompliant := f.localDesertificationAndRestorationDone })
    (supporting :=
      [.related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 31 "2"
          "国务院林业和草原主管部门应当会同国务院有关部门、黄河流域省级人民政府，加强对黄河流域重要生态功能区域天然林、湿地、草原保护与修复和荒漠化、沙化土地治理工作的指导。")
          "第 31 条第 2 款国务院林草部门指导职责",
       .related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 31 "3"
          "黄河流域县级以上地方人民政府应当采取防护林建设、禁牧封育、锁边防风固沙工程、沙化土地封禁保护、鼠害防治等措施，加强黄河流域重要生态功能区域天然林、湿地、草原保护与修复，开展规模化防沙治沙，科学治理荒漠化、沙化土地，在河套平原区、内蒙古高原湖泊萎缩退化区、黄土高原土地沙化区、汾渭平原区等重点区域实施生态修复工程。")
          "第 31 条第 3 款重点区域生态修复与防沙治沙"])
    (externalFacts := ["区域属性、公益林划定管护状态、补水需求与水资源承载力及地方防沙治沙落实情况。"])

theorem art31_forest_wetland_and_desertification_iff (f : Art31Facts) :
    ((art31ForestWetlandAndDesertification.expected f).publicWelfareForestCompliant = .established ↔
      f.isImportantOrFragileEcoZone = .negated ∨ f.publicWelfareForestDelineatedAndManaged = .established) ∧
    ((art31ForestWetlandAndDesertification.expected f).publicWelfareForestCompliant = .negated ↔
      f.isImportantOrFragileEcoZone = .established ∧ f.publicWelfareForestDelineatedAndManaged = .negated) ∧
    ((art31ForestWetlandAndDesertification.expected f).supplementalIrrigationPermitted = .established ↔
      f.needsSupplementalIrrigation = .established ∧ f.withinWaterCarryingCapacity = .established) ∧
    ((art31ForestWetlandAndDesertification.expected f).supplementalIrrigationPermitted = .negated ↔
      f.needsSupplementalIrrigation = .negated ∨ f.withinWaterCarryingCapacity = .negated) ∧
    ((art31ForestWetlandAndDesertification.expected f).regionalRestorationCompliant = .established ↔
      f.localDesertificationAndRestorationDone = .established) ∧
    ((art31ForestWetlandAndDesertification.expected f).regionalRestorationCompliant = .negated ↔
      f.localDesertificationAndRestorationDone = .negated) := by
  simp [art31ForestWetlandAndDesertification, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_implies_eq_established_iff, fs_implies_eq_negated_iff]

/-! ## 第 32 条：重点区水土流失防治与 25 度陡坡地开垦禁令（含省级收严与县级划定双读法） -/

@[legal_model] structure Art32Facts where
  /-- 实际坡度（整数度，`none` 表示未实测）。 -/
  slopeDegrees : Option Nat
  /-- 省级政府另行规定的禁止开垦坡度（法定仅可小于 25°；`none` 表示未另行规定）。 -/
  provincialLimitDegrees : Option Nat
  /-- 是否拟开垦种植农作物。 -/
  reclaimingForCrops : FactStatus
  /-- 是否位于所在地县级政府已划定并公布的禁止开垦陡坡地范围内。 -/
  inCountyDelimitedPublishedZone : FactStatus
  /-- 水土流失重点区生物与工程措施落实状态。 -/
  bioAndEngineeringMeasuresTaken : FactStatus
  deriving DecidableEq

@[legal_model] structure Art32Result where
  /-- 有效禁止开垦坡度阈值（省级规定 `< 25` 时采省级更严阈值，否则守住法定 `25°` 底线）。 -/
  effectiveSlopeThreshold : Nat
  /-- 省级另行规定是否合法有效（`some p` 且 `p < 25` 为 `.established`，`p ≥ 25` 为 `.negated`，`none` 为 `.negated` 表示未设省级收严）。 -/
  provincialStricterLimitValid : FactStatus
  /-- 读法一（法定坡度直生效）：只要开垦种植农作物且坡度达到有效阈值即触发禁止。 -/
  reclamationProhibitedDirect : FactStatus
  /-- 读法二（县级划定公布前置）：须同时落入县级政府划定并公布的禁垦范围才触发禁止。 -/
  reclamationProhibitedWithCountyDelimitation : FactStatus
  /-- 第 1 款水土流失防治措施合规状态。 -/
  erosionPreventionCompliant : FactStatus
  deriving DecidableEq

/-- 第 32 条：重点区水土流失防治及二十五度以上陡坡地开垦禁令、省级小于二十五度单向收严及县级划定公布双读法。 -/
@[legal_model] def art32SteepSlopeReclamationBan : LegalModel (Art32Facts → Art32Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 32 "2"
      "禁止在二十五度以上陡坡地开垦种植农作物。黄河流域省级人民政府根据本行政区域的实际情况，可以规定小于二十五度的禁止开垦坡度。禁止开垦的陡坡地范围由所在地县级人民政府划定并公布。")
    "全国法定禁垦底线为二十五度以上（含二十五度）；省级人民政府仅可规定严格小于二十五度的更严禁垦坡度，不得突破二十五度底线放宽；县级政府划定并公布范围是否构成禁令直接适用的前置要件，并列呈现两种读法供法学复核。"
    "精确整数坡度度数模型，区分 24°/25° 边界及省级单向收严边界；行政处罚另见社区在途 PR 所涉第 110 条第 1 款。"
    (fun f =>
      let effThreshold : Nat := match f.provincialLimitDegrees with
        | some p => if p < 25 then p else 25
        | none => 25
      let provValid : FactStatus := match f.provincialLimitDegrees with
        | some p => FactStatus.ofBool (decide (p < 25))
        | none => .negated
      let reachesSlope := geNatStatus f.slopeDegrees effThreshold
      let directBan := f.reclaimingForCrops.and reachesSlope
      { effectiveSlopeThreshold := effThreshold
        provincialStricterLimitValid := provValid
        reclamationProhibitedDirect := directBan
        reclamationProhibitedWithCountyDelimitation :=
          directBan.and f.inCountyDelimitedPublishedZone
        erosionPreventionCompliant := f.bioAndEngineeringMeasuresTaken })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 32 "1"
        "国家加强对黄河流域子午岭—六盘山、秦岭北麓、贺兰山、白于山、陇中等水土流失重点预防区、治理区和渭河、洮河、汾河、伊洛河等重要支流源头区的水土流失防治。水土流失防治应当根据实际情况，科学采取生物措施和工程措施。")
      "第 32 条第 1 款重点区水土流失生物与工程措施"])
    (externalFacts := ["地块实测坡度（度）、省级政府是否规定更严禁垦坡度、是否开垦种植农作物、县级政府划定公布状态。"])

/-- 第 32 条第 2 款双候选解释（均标 `.unverified`）：`true` 为法定坡度直生效读法，`false` 为须经县级划定公布前置读法。 -/
@[legal_model] def art32SlopeBanCandidate :
    LegalModel (Bool → Interpretation.Candidate Art32Facts) :=
  LegalModel.literal
    art32SteepSlopeReclamationBan.reading.source
    "并列记录第 32 条第 2 款关于县级划定公布是否为禁垦适用前置要件的两种合理解释，均保持未核验状态。"
    "仅反映同一事实输入下两种读法对禁令触发的差异，不替代法学专家定性。"
    (fun direct =>
      { id := if direct then "yriv.art32.direct_statutory_slope" else "yriv.art32.requires_county_delimitation"
        provisionId := "cn_07_022#art32.2"
        methods := [.literal, .systematic]
        basis :=
          { kind := .statutoryText
            sourceTitle := "中华人民共和国黄河保护法第三十二条第二款"
            scopeNote := if direct then
              "按前两句法定坡度直接触发禁令，末句县级划定公布系行政公示便民职责"
            else
              "按三句体系衔接，须落入县级政府划定并公布的禁止开垦陡坡地范围方触发执法禁令" }
        status := .unverified
        applies := fun f =>
          let r := art32SteepSlopeReclamationBan.expected f
          if direct then r.reclamationProhibitedDirect ≠ .undetermined
          else r.reclamationProhibitedWithCountyDelimitation ≠ .undetermined
        holds := fun f =>
          let r := art32SteepSlopeReclamationBan.expected f
          if direct then r.reclamationProhibitedDirect = .established
          else r.reclamationProhibitedWithCountyDelimitation = .established })

theorem art32_steep_slope_reclamation_ban_iff (f : Art32Facts) :
    ((art32SteepSlopeReclamationBan.expected f).effectiveSlopeThreshold =
      match f.provincialLimitDegrees with
      | some p => if p < 25 then p else 25
      | none => 25) ∧
    ((art32SteepSlopeReclamationBan.expected f).provincialStricterLimitValid = .established ↔
      ∃ p, f.provincialLimitDegrees = some p ∧ p < 25) ∧
    ((art32SteepSlopeReclamationBan.expected f).provincialStricterLimitValid = .negated ↔
      f.provincialLimitDegrees = none ∨ ∃ p, f.provincialLimitDegrees = some p ∧ 25 ≤ p) ∧
    ((art32SteepSlopeReclamationBan.expected f).reclamationProhibitedDirect = .established ↔
      f.reclaimingForCrops = .established ∧
      ∃ s, f.slopeDegrees = some s ∧
        (art32SteepSlopeReclamationBan.expected f).effectiveSlopeThreshold ≤ s) ∧
    ((art32SteepSlopeReclamationBan.expected f).reclamationProhibitedDirect = .negated ↔
      f.reclaimingForCrops = .negated ∨
      ∃ s, f.slopeDegrees = some s ∧
        s < (art32SteepSlopeReclamationBan.expected f).effectiveSlopeThreshold) ∧
    ((art32SteepSlopeReclamationBan.expected f).reclamationProhibitedWithCountyDelimitation = .established ↔
      f.reclaimingForCrops = .established ∧
      (∃ s, f.slopeDegrees = some s ∧
        (art32SteepSlopeReclamationBan.expected f).effectiveSlopeThreshold ≤ s) ∧
      f.inCountyDelimitedPublishedZone = .established) ∧
    ((art32SteepSlopeReclamationBan.expected f).reclamationProhibitedWithCountyDelimitation = .negated ↔
      f.reclaimingForCrops = .negated ∨
      (∃ s, f.slopeDegrees = some s ∧
        s < (art32SteepSlopeReclamationBan.expected f).effectiveSlopeThreshold) ∨
      f.inCountyDelimitedPublishedZone = .negated) ∧
    ((art32SteepSlopeReclamationBan.expected f).erosionPreventionCompliant = .established ↔
      f.bioAndEngineeringMeasuresTaken = .established) ∧
    ((art32SteepSlopeReclamationBan.expected f).erosionPreventionCompliant = .negated ↔
      f.bioAndEngineeringMeasuresTaken = .negated) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · cases hp : f.provincialLimitDegrees with
    | none => simp [art32SteepSlopeReclamationBan, LegalModel.literal, hp]
    | some p =>
      simp [art32SteepSlopeReclamationBan, LegalModel.literal, hp, fs_ofBool_eq_established_iff]
  · cases hp : f.provincialLimitDegrees with
    | none => simp [art32SteepSlopeReclamationBan, LegalModel.literal, hp]
    | some p =>
      simp [art32SteepSlopeReclamationBan, LegalModel.literal, hp, fs_ofBool_eq_negated_iff]
  · simp [art32SteepSlopeReclamationBan, LegalModel.literal, geNatStatus_spec,
      FactStatus.and_eq_established_iff, fs_and_eq_negated_iff, and_assoc, or_assoc]

/-- 第 32 条第 2 款精确数值边界定理：全国 24° 不禁、25° 即禁；省级 20° 将阈值收严至 20°；省级 30° 无效且无法放宽 25° 法定底线。 -/
theorem art32_twenty_five_degree_and_provincial_boundaries (c z b : FactStatus) :
    (art32SteepSlopeReclamationBan.expected ⟨some 24, none, .established, z, b⟩).reclamationProhibitedDirect = .negated ∧
    (art32SteepSlopeReclamationBan.expected ⟨some 25, none, .established, z, b⟩).reclamationProhibitedDirect = .established ∧
    (art32SteepSlopeReclamationBan.expected ⟨some 20, some 20, .established, z, b⟩).reclamationProhibitedDirect = .established ∧
    (art32SteepSlopeReclamationBan.expected ⟨some 19, some 20, .established, z, b⟩).reclamationProhibitedDirect = .negated ∧
    (art32SteepSlopeReclamationBan.expected ⟨some 25, some 30, .established, z, b⟩).provincialStricterLimitValid = .negated ∧
    (art32SteepSlopeReclamationBan.expected ⟨some 25, some 30, .established, z, b⟩).effectiveSlopeThreshold = 25 ∧
    (art32SteepSlopeReclamationBan.expected ⟨some 25, some 30, .established, z, b⟩).reclamationProhibitedDirect = .established ∧
    (art32SteepSlopeReclamationBan.expected ⟨none, none, c, z, b⟩).reclamationProhibitedDirect =
      (if c = .negated then .negated else .undetermined) := by
  cases c <;> simp [art32SteepSlopeReclamationBan, LegalModel.literal, geNatStatus,
    FactStatus.ofBool, FactStatus.and]

/-- 第 32 条第 2 款双候选精确分歧域与单向蕴含定理：
1. 绑定双候选 `applies` / `holds` 与 `art32SteepSlopeReclamationBan` 业务输出分量；
2. 证出双适用时“县级划定前置读法成立必蕴含法定坡度直生效读法成立”（排除反向分歧）；
3. 证出双适用且两候选结论异值（无方向对称分歧），当且仅当正在开垦农作物、实测坡度达到有效阈值，但尚未落入县级政府划定并公布的禁垦范围。 -/
theorem art32_slope_ban_exact_disagreement_domain (f : Art32Facts) :
    (((art32SlopeBanCandidate.expected true).applies f ↔
        (art32SteepSlopeReclamationBan.expected f).reclamationProhibitedDirect ≠ .undetermined) ∧
     ((art32SlopeBanCandidate.expected false).applies f ↔
        (art32SteepSlopeReclamationBan.expected f).reclamationProhibitedWithCountyDelimitation ≠ .undetermined) ∧
     ((art32SlopeBanCandidate.expected true).holds f ↔
        (art32SteepSlopeReclamationBan.expected f).reclamationProhibitedDirect = .established) ∧
     ((art32SlopeBanCandidate.expected false).holds f ↔
        (art32SteepSlopeReclamationBan.expected f).reclamationProhibitedWithCountyDelimitation = .established)) ∧
    (((art32SlopeBanCandidate.expected true).applies f ∧
      (art32SlopeBanCandidate.expected false).applies f →
      (art32SlopeBanCandidate.expected false).holds f →
      (art32SlopeBanCandidate.expected true).holds f)) ∧
    (((art32SlopeBanCandidate.expected true).applies f ∧
      (art32SlopeBanCandidate.expected false).applies f ∧
      ¬ ((art32SlopeBanCandidate.expected true).holds f ↔
         (art32SlopeBanCandidate.expected false).holds f)) ↔
      (f.reclaimingForCrops = .established ∧
       (∃ s, f.slopeDegrees = some s ∧
         (art32SteepSlopeReclamationBan.expected f).effectiveSlopeThreshold ≤ s) ∧
       f.inCountyDelimitedPublishedZone = .negated)) := by
  have hspec := art32_steep_slope_reclamation_ban_iff f
  have hMono :
      (art32SlopeBanCandidate.expected false).holds f →
      (art32SlopeBanCandidate.expected true).holds f := by
    intro hHoldF
    have hW : (art32SteepSlopeReclamationBan.expected f).reclamationProhibitedWithCountyDelimitation = .established := by
      simpa [art32SlopeBanCandidate, LegalModel.literal] using hHoldF
    rcases hspec.2.2.2.2.2.1.mp hW with ⟨hCrop, hSlope, _⟩
    have hD : (art32SteepSlopeReclamationBan.expected f).reclamationProhibitedDirect = .established :=
      hspec.2.2.2.1.mpr ⟨hCrop, hSlope⟩
    simpa [art32SlopeBanCandidate, LegalModel.literal] using hD
  refine ⟨⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩, fun _ hF => hMono hF, ?_⟩
  constructor
  · rintro ⟨_, hAppF, hNeq⟩
    have hHoldT : (art32SlopeBanCandidate.expected true).holds f := by
      by_cases ht : (art32SlopeBanCandidate.expected true).holds f
      · exact ht
      · exfalso
        apply hNeq
        exact ⟨fun h => absurd h ht, fun hf => absurd (hMono hf) ht⟩
    have hNotHoldF : ¬ (art32SlopeBanCandidate.expected false).holds f := by
      intro hf
      exact hNeq ⟨fun _ => hf, fun _ => hHoldT⟩
    have hD : (art32SteepSlopeReclamationBan.expected f).reclamationProhibitedDirect = .established := by
      simpa [art32SlopeBanCandidate, LegalModel.literal] using hHoldT
    have hD' := hspec.2.2.2.1.mp hD
    have hWNeUndet : (art32SteepSlopeReclamationBan.expected f).reclamationProhibitedWithCountyDelimitation ≠ .undetermined := by
      simpa [art32SlopeBanCandidate, LegalModel.literal] using hAppF
    have hWNeEst : (art32SteepSlopeReclamationBan.expected f).reclamationProhibitedWithCountyDelimitation ≠ .established := by
      simpa [art32SlopeBanCandidate, LegalModel.literal] using hNotHoldF
    have hWNeg : (art32SteepSlopeReclamationBan.expected f).reclamationProhibitedWithCountyDelimitation = .negated := by
      cases h : (art32SteepSlopeReclamationBan.expected f).reclamationProhibitedWithCountyDelimitation
      · exact absurd h hWNeEst
      · rfl
      · exact absurd h hWNeUndet
    have hZ : f.inCountyDelimitedPublishedZone = .negated := by
      cases hz : f.inCountyDelimitedPublishedZone
      · have hEst := hspec.2.2.2.2.2.1.mpr ⟨hD'.1, hD'.2, hz⟩
        rw [hEst] at hWNeg; cases hWNeg
      · rfl
      · have hEq : (art32SteepSlopeReclamationBan.expected f).reclamationProhibitedWithCountyDelimitation =
            (art32SteepSlopeReclamationBan.expected f).reclamationProhibitedDirect.and f.inCountyDelimitedPublishedZone := rfl
        rw [hEq, hD, hz] at hWNeg
        cases hWNeg
    exact ⟨hD'.1, hD'.2, hZ⟩
  · rintro ⟨hCrop, hSlope, hZoneNeg⟩
    have hD : (art32SteepSlopeReclamationBan.expected f).reclamationProhibitedDirect = .established :=
      hspec.2.2.2.1.mpr ⟨hCrop, hSlope⟩
    have hW : (art32SteepSlopeReclamationBan.expected f).reclamationProhibitedWithCountyDelimitation = .negated :=
      hspec.2.2.2.2.2.2.1.mpr (Or.inr (Or.inr hZoneNeg))
    simp [art32SlopeBanCandidate, LegalModel.literal, hD, hW]

/-! ## 第 33 条：多沙粗沙等脆弱区治理与上中游整沟治理 -/

@[legal_model] structure Art33Facts where
  fragileZoneAssessedAndGoverned : FactStatus
  localKeySoilConservationDone : FactStatus
  isUpperMiddleGullyGovernance : FactStatus
  gullyFollowsSixPrinciples : FactStatus
  deriving DecidableEq

@[legal_model] structure Art33Result where
  fragileZoneDutyCompliant : FactStatus
  localSoilConservationCompliant : FactStatus
  gullyGovernanceCompliant : FactStatus
  deriving DecidableEq

/-- 第 33 条：砒砂岩区、多沙粗沙区等生态脆弱区重点防治，小流域/塬面治理，以及上中游整沟治理六原则。 -/
@[legal_model] def art33FragileErosionAndGullyGovernance : LegalModel (Art33Facts → Art33Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 33 "1"
      "国务院水行政主管部门应当会同国务院有关部门加强黄河流域砒砂岩区、多沙粗沙区、水蚀风蚀交错区和沙漠入河区等生态脆弱区域保护和治理，开展土壤侵蚀和水土流失状况评估，实施重点防治工程。")
    "中央水行政主管部门统筹脆弱区评估防治，县级以上地方政府推进小流域与多沙粗沙区重点工程，上中游整沟治理须遵循规划先行、系统修复等原则。"
    "涵盖第 33 条三款分工。"
    (fun f =>
      { fragileZoneDutyCompliant := f.fragileZoneAssessedAndGoverned
        localSoilConservationCompliant := f.localKeySoilConservationDone
        gullyGovernanceCompliant :=
          fsImplies f.isUpperMiddleGullyGovernance f.gullyFollowsSixPrinciples })
    (supporting :=
      [.related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 33 "2"
          "黄河流域县级以上地方人民政府应当组织推进小流域综合治理、坡耕地综合整治、黄土高原塬面治理保护、适地植被建设等水土保持重点工程，采取塬面、沟头、沟坡、沟道防护等措施，加强多沙粗沙区治理，开展生态清洁流域建设。")
          "第 33 条第 2 款地方小流域及塬面水土保持工程",
       .related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 33 "3"
          "国家支持在黄河流域上中游开展整沟治理。整沟治理应当坚持规划先行、系统修复、整体保护、因地制宜、综合治理、一体推进。")
          "第 33 条第 3 款上中游整沟治理原则"])
    (externalFacts := ["脆弱区评估防治、地方重点工程与整沟治理六原则落实状态。"])

theorem art33_fragile_erosion_and_gully_iff (f : Art33Facts) :
    ((art33FragileErosionAndGullyGovernance.expected f).fragileZoneDutyCompliant = .established ↔
      f.fragileZoneAssessedAndGoverned = .established) ∧
    ((art33FragileErosionAndGullyGovernance.expected f).fragileZoneDutyCompliant = .negated ↔
      f.fragileZoneAssessedAndGoverned = .negated) ∧
    ((art33FragileErosionAndGullyGovernance.expected f).localSoilConservationCompliant = .established ↔
      f.localKeySoilConservationDone = .established) ∧
    ((art33FragileErosionAndGullyGovernance.expected f).localSoilConservationCompliant = .negated ↔
      f.localKeySoilConservationDone = .negated) ∧
    ((art33FragileErosionAndGullyGovernance.expected f).gullyGovernanceCompliant = .established ↔
      f.isUpperMiddleGullyGovernance = .negated ∨ f.gullyFollowsSixPrinciples = .established) ∧
    ((art33FragileErosionAndGullyGovernance.expected f).gullyGovernanceCompliant = .negated ↔
      f.isUpperMiddleGullyGovernance = .established ∧ f.gullyFollowsSixPrinciples = .negated) := by
  simp [art33FragileErosionAndGullyGovernance, LegalModel.literal,
    fs_implies_eq_established_iff, fs_implies_eq_negated_iff]

/-! ## 第 34 条：淤地坝建设管护安全运行与禁止损坏擅自占用 -/

@[legal_model] structure Art34Facts where
  damStandardsAndSafetySystemSound : FactStatus
  includedInLocalFloodResponsibility : FactStatus
  damagesCheckDam : FactStatus
  occupiesCheckDamWithoutAuth : FactStatus
  deriving DecidableEq

@[legal_model] structure Art34Result where
  checkDamManagementCompliant : FactStatus
  checkDamActProhibited : FactStatus
  deriving DecidableEq

/-- 第 34 条：淤地坝标准安全运行、纳入地方防汛责任体系，以及禁止损坏、擅自占用淤地坝。 -/
@[legal_model] def art34CheckDamProtection : LegalModel (Art34Facts → Art34Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 34 "3"
      "禁止损坏、擅自占用淤地坝。")
    "损坏或擅自占用淤地坝任一行为即触犯第 3 款禁令；同时须健全建设养护标准并将防汛纳入地方防汛责任体系。"
    "相应行政处罚见社区在途 PR 所涉第 110 条第 2 款，此处不重复建模罚则。"
    (fun f =>
      { checkDamManagementCompliant :=
          f.damStandardsAndSafetySystemSound.and f.includedInLocalFloodResponsibility
        checkDamActProhibited := f.damagesCheckDam.or f.occupiesCheckDamWithoutAuth })
    (supporting :=
      [.related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 34 "1"
          "国务院水行政主管部门应当会同国务院有关部门制定淤地坝建设、养护标准或者技术规范，健全淤地坝建设、管理、安全运行制度。")
          "第 34 条第 1 款淤地坝标准规范",
       .related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 34 "2"
          "黄河流域县级以上地方人民政府应当因地制宜组织开展淤地坝建设，加快病险淤地坝除险加固和老旧淤地坝提升改造，建设安全监测和预警设施，将淤地坝工程防汛纳入地方防汛责任体系，落实管护责任，提高养护水平，减少下游河道淤积。")
          "第 34 条第 2 款地方淤地坝除险加固与防汛责任"])
    (externalFacts := ["标准制度状态、纳入防汛责任体系状态及是否存在损坏或擅自占用淤地坝行为。"])

theorem art34_check_dam_protection_iff (f : Art34Facts) :
    ((art34CheckDamProtection.expected f).checkDamManagementCompliant = .established ↔
      f.damStandardsAndSafetySystemSound = .established ∧
      f.includedInLocalFloodResponsibility = .established) ∧
    ((art34CheckDamProtection.expected f).checkDamManagementCompliant = .negated ↔
      f.damStandardsAndSafetySystemSound = .negated ∨
      f.includedInLocalFloodResponsibility = .negated) ∧
    ((art34CheckDamProtection.expected f).checkDamActProhibited = .established ↔
      f.damagesCheckDam = .established ∨ f.occupiesCheckDamWithoutAuth = .established) ∧
    ((art34CheckDamProtection.expected f).checkDamActProhibited = .negated ↔
      f.damagesCheckDam = .negated ∧ f.occupiesCheckDamWithoutAuth = .negated) := by
  simp [art34CheckDamProtection, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-! ## 第 35 条：脆弱区生产建设禁令、例外双读法（国家发展战略与国计民生）及水土保持方案治理 -/

@[legal_model] structure Art35Facts where
  inSevereErosionOrFragileZone : FactStatus
  mayCauseSoilErosion : FactStatus
  neededForNationalDevStrategy : FactStatus
  neededForNationalLivelihood : FactStatus
  scientificallyDemonstrated : FactStatus
  lawfullyApproved : FactStatus
  soilConservationPlanApprovedAndExecuted : FactStatus
  causedSoilErosion : FactStatus
  remediatedToNationalStandards : FactStatus
  deriving DecidableEq

@[legal_model] structure Art35Result where
  /-- 合取读法下例外是否成立（须同时因国家发展战略 AND 国计民生需要，并完成科学论证和依法审批）。 -/
  exceptionPermittedConjunctive : FactStatus
  /-- 析取读法下例外是否成立（因国家发展战略 OR 国计民生需要之一，并完成科学论证和依法审批）。 -/
  exceptionPermittedDisjunctive : FactStatus
  /-- 合取读法下项目是否被禁止。 -/
  projectProhibitedConjunctive : FactStatus
  /-- 析取读法下项目是否被禁止。 -/
  projectProhibitedDisjunctive : FactStatus
  /-- 第 2 款水土保持方案编制执行合规状态。 -/
  conservationPlanCompliant : FactStatus
  /-- 第 3 款造成水土流失按国标治理合规状态。 -/
  erosionRemediationCompliant : FactStatus
  deriving DecidableEq

/-- 第 35 条：水土流失严重/生态脆弱区禁止可能致流失生产建设活动；并列建模“国家发展战略和国计民生需要”合取与析取双读法；同步核验水土保持方案与国标治理。 -/
@[legal_model] def art35FragileZoneConstructionAndRemediation : LegalModel (Art35Facts → Art35Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 35 "1"
      "禁止在黄河流域水土流失严重、生态脆弱区域开展可能造成水土流失的生产建设活动。确因国家发展战略和国计民生需要建设的，应当进行科学论证，并依法办理审批手续。")
    "脆弱区可能造成水土流失的生产建设活动原则禁止；例外情形须经科学论证和依法审批，且“国家发展战略和国计民生需要”存在合取（兼备）与析取（具备其一）两种待核读法，并列呈现供法学复核。"
    "第 2、3 款方案执行与治理义务独立于第 1 款例外审查。"
    (fun f =>
      let zoneRisk := f.inSevereErosionOrFragileZone.and f.mayCauseSoilErosion
      let procOk := f.scientificallyDemonstrated.and f.lawfullyApproved
      let exConj := FactStatus.all [f.neededForNationalDevStrategy, f.neededForNationalLivelihood, procOk]
      let exDisj := (f.neededForNationalDevStrategy.or f.neededForNationalLivelihood).and procOk
      { exceptionPermittedConjunctive := exConj
        exceptionPermittedDisjunctive := exDisj
        projectProhibitedConjunctive := zoneRisk.and exConj.not
        projectProhibitedDisjunctive := zoneRisk.and exDisj.not
        conservationPlanCompliant := f.soilConservationPlanApprovedAndExecuted
        erosionRemediationCompliant :=
          fsImplies f.causedSoilErosion f.remediatedToNationalStandards })
    (supporting :=
      [.related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 35 "2"
          "生产建设单位应当依法编制并严格执行经批准的水土保持方案。")
          "第 35 条第 2 款水土保持方案编制执行义务",
       .related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 35 "3"
          "从事生产建设活动造成水土流失的，应当按照国家规定的水土流失防治相关标准进行治理。")
          "第 35 条第 3 款造成水土流失按国标治理义务"])
    (externalFacts := ["区域脆弱性、水土流失风险、国家发展战略与国计民生需要、科学论证审批、水土保持方案及治理达标情况。"])

/-- 第 35 条第 1 款双候选解释（均标 `.unverified`）：`true` 为“国家发展战略和国计民生”合取读法，`false` 为析取读法。 -/
@[legal_model] def art35ExceptionCandidate :
    LegalModel (Bool → Interpretation.Candidate Art35Facts) :=
  LegalModel.literal
    art35FragileZoneConstructionAndRemediation.reading.source
    "并列记录第 35 条第 1 款“确因国家发展战略和国计民生需要”的合取与析取两种读法，保持未核验状态。"
    "两候选衡量同一建设活动是否被第 35 条第 1 款禁止，不预设采纳结论。"
    (fun conjunctive =>
      { id := if conjunctive then "yriv.art35.exception_both_required" else "yriv.art35.exception_either_sufficient"
        provisionId := "cn_07_022#art35.1"
        methods := [.literal, .systematic]
        basis :=
          { kind := .statutoryText
            sourceTitle := "中华人民共和国黄河保护法第三十五条第一款"
            scopeNote := if conjunctive then
              "严格从严限缩例外：须同时满足国家发展战略与国计民生两项需要"
            else
              "按并列类别理解：确因国家发展战略需要或国计民生需要之一即满足目的要件" }
        status := .unverified
        applies := fun f =>
          let r := art35FragileZoneConstructionAndRemediation.expected f
          if conjunctive then r.projectProhibitedConjunctive ≠ .undetermined
          else r.projectProhibitedDisjunctive ≠ .undetermined
        holds := fun f =>
          let r := art35FragileZoneConstructionAndRemediation.expected f
          if conjunctive then r.projectProhibitedConjunctive = .established
          else r.projectProhibitedDisjunctive = .established })

theorem art35_fragile_zone_construction_iff (f : Art35Facts) :
    ((art35FragileZoneConstructionAndRemediation.expected f).projectProhibitedConjunctive = .established ↔
      f.inSevereErosionOrFragileZone = .established ∧ f.mayCauseSoilErosion = .established ∧
      (f.neededForNationalDevStrategy = .negated ∨ f.neededForNationalLivelihood = .negated ∨
       f.scientificallyDemonstrated = .negated ∨ f.lawfullyApproved = .negated)) ∧
    ((art35FragileZoneConstructionAndRemediation.expected f).projectProhibitedConjunctive = .negated ↔
      f.inSevereErosionOrFragileZone = .negated ∨ f.mayCauseSoilErosion = .negated ∨
      (f.neededForNationalDevStrategy = .established ∧ f.neededForNationalLivelihood = .established ∧
       f.scientificallyDemonstrated = .established ∧ f.lawfullyApproved = .established)) ∧
    ((art35FragileZoneConstructionAndRemediation.expected f).projectProhibitedDisjunctive = .established ↔
      f.inSevereErosionOrFragileZone = .established ∧ f.mayCauseSoilErosion = .established ∧
      ((f.neededForNationalDevStrategy = .negated ∧ f.neededForNationalLivelihood = .negated) ∨
       f.scientificallyDemonstrated = .negated ∨ f.lawfullyApproved = .negated)) ∧
    ((art35FragileZoneConstructionAndRemediation.expected f).projectProhibitedDisjunctive = .negated ↔
      f.inSevereErosionOrFragileZone = .negated ∨ f.mayCauseSoilErosion = .negated ∨
      ((f.neededForNationalDevStrategy = .established ∨ f.neededForNationalLivelihood = .established) ∧
       f.scientificallyDemonstrated = .established ∧ f.lawfullyApproved = .established)) ∧
    ((art35FragileZoneConstructionAndRemediation.expected f).exceptionPermittedConjunctive = .established ↔
      f.neededForNationalDevStrategy = .established ∧ f.neededForNationalLivelihood = .established ∧
      f.scientificallyDemonstrated = .established ∧ f.lawfullyApproved = .established) ∧
    ((art35FragileZoneConstructionAndRemediation.expected f).exceptionPermittedConjunctive = .negated ↔
      f.neededForNationalDevStrategy = .negated ∨ f.neededForNationalLivelihood = .negated ∨
      f.scientificallyDemonstrated = .negated ∨ f.lawfullyApproved = .negated) ∧
    ((art35FragileZoneConstructionAndRemediation.expected f).exceptionPermittedDisjunctive = .established ↔
      (f.neededForNationalDevStrategy = .established ∨ f.neededForNationalLivelihood = .established) ∧
      f.scientificallyDemonstrated = .established ∧ f.lawfullyApproved = .established) ∧
    ((art35FragileZoneConstructionAndRemediation.expected f).exceptionPermittedDisjunctive = .negated ↔
      (f.neededForNationalDevStrategy = .negated ∧ f.neededForNationalLivelihood = .negated) ∨
      f.scientificallyDemonstrated = .negated ∨ f.lawfullyApproved = .negated) ∧
    ((art35FragileZoneConstructionAndRemediation.expected f).conservationPlanCompliant = .established ↔
      f.soilConservationPlanApprovedAndExecuted = .established) ∧
    ((art35FragileZoneConstructionAndRemediation.expected f).conservationPlanCompliant = .negated ↔
      f.soilConservationPlanApprovedAndExecuted = .negated) ∧
    ((art35FragileZoneConstructionAndRemediation.expected f).erosionRemediationCompliant = .established ↔
      f.causedSoilErosion = .negated ∨ f.remediatedToNationalStandards = .established) ∧
    ((art35FragileZoneConstructionAndRemediation.expected f).erosionRemediationCompliant = .negated ↔
      f.causedSoilErosion = .established ∧ f.remediatedToNationalStandards = .negated) := by
  simp [art35FragileZoneConstructionAndRemediation, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff,
    fs_implies_eq_established_iff, fs_implies_eq_negated_iff, and_assoc, or_assoc]

/-- 第 35 条第 1 款双候选精确分歧域与单向蕴含定理：
1. 绑定双候选 `applies` / `holds` 与 `art35FragileZoneConstructionAndRemediation` 业务输出分量；
2. 证出双适用时“析取例外读法下仍判禁止必蕴含合取例外读法下判禁止”（排除反向分歧）；
3. 证出双适用且两读法结论异值（无方向对称一禁一不禁），当且仅当位于脆弱区且可能致水土流失、已完成科学论证与依法审批，且国家发展战略与国计民生两项需要恰好成立其一、否定另一。 -/
theorem art35_exception_exact_disagreement_domain (f : Art35Facts) :
    (((art35ExceptionCandidate.expected true).applies f ↔
        (art35FragileZoneConstructionAndRemediation.expected f).projectProhibitedConjunctive ≠ .undetermined) ∧
     ((art35ExceptionCandidate.expected false).applies f ↔
        (art35FragileZoneConstructionAndRemediation.expected f).projectProhibitedDisjunctive ≠ .undetermined) ∧
     ((art35ExceptionCandidate.expected true).holds f ↔
        (art35FragileZoneConstructionAndRemediation.expected f).projectProhibitedConjunctive = .established) ∧
     ((art35ExceptionCandidate.expected false).holds f ↔
        (art35FragileZoneConstructionAndRemediation.expected f).projectProhibitedDisjunctive = .established)) ∧
    (((art35ExceptionCandidate.expected true).applies f ∧
      (art35ExceptionCandidate.expected false).applies f →
      (art35ExceptionCandidate.expected false).holds f →
      (art35ExceptionCandidate.expected true).holds f)) ∧
    (((art35ExceptionCandidate.expected true).applies f ∧
      (art35ExceptionCandidate.expected false).applies f ∧
      ¬ ((art35ExceptionCandidate.expected true).holds f ↔
         (art35ExceptionCandidate.expected false).holds f)) ↔
      (f.inSevereErosionOrFragileZone = .established ∧
       f.mayCauseSoilErosion = .established ∧
       f.scientificallyDemonstrated = .established ∧
       f.lawfullyApproved = .established ∧
       ((f.neededForNationalDevStrategy = .established ∧ f.neededForNationalLivelihood = .negated) ∨
        (f.neededForNationalDevStrategy = .negated ∧ f.neededForNationalLivelihood = .established)))) := by
  have hspec := art35_fragile_zone_construction_iff f
  have hMono :
      (art35ExceptionCandidate.expected false).holds f →
      (art35ExceptionCandidate.expected true).holds f := by
    intro hHoldF
    have hD : (art35FragileZoneConstructionAndRemediation.expected f).projectProhibitedDisjunctive = .established := by
      simpa [art35ExceptionCandidate, LegalModel.literal] using hHoldF
    rcases hspec.2.2.1.mp hD with ⟨hz, he, hBad⟩
    have hC : (art35FragileZoneConstructionAndRemediation.expected f).projectProhibitedConjunctive = .established := by
      apply hspec.1.mpr
      refine ⟨hz, he, ?_⟩
      rcases hBad with ⟨hsNeg, _⟩ | hdNeg | haNeg
      · exact Or.inl hsNeg
      · exact Or.inr (Or.inr (Or.inl hdNeg))
      · exact Or.inr (Or.inr (Or.inr haNeg))
    simpa [art35ExceptionCandidate, LegalModel.literal] using hC
  refine ⟨⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩, fun _ hF => hMono hF, ?_⟩
  constructor
  · rintro ⟨_, hAppF, hNeq⟩
    have hHoldT : (art35ExceptionCandidate.expected true).holds f := by
      by_cases ht : (art35ExceptionCandidate.expected true).holds f
      · exact ht
      · exfalso
        apply hNeq
        exact ⟨fun h => absurd h ht, fun hf => absurd (hMono hf) ht⟩
    have hNotHoldF : ¬ (art35ExceptionCandidate.expected false).holds f := by
      intro hf
      exact hNeq ⟨fun _ => hf, fun _ => hHoldT⟩
    have hC : (art35FragileZoneConstructionAndRemediation.expected f).projectProhibitedConjunctive = .established := by
      simpa [art35ExceptionCandidate, LegalModel.literal] using hHoldT
    have hDNeUndet : (art35FragileZoneConstructionAndRemediation.expected f).projectProhibitedDisjunctive ≠ .undetermined := by
      simpa [art35ExceptionCandidate, LegalModel.literal] using hAppF
    have hDNeEst : (art35FragileZoneConstructionAndRemediation.expected f).projectProhibitedDisjunctive ≠ .established := by
      simpa [art35ExceptionCandidate, LegalModel.literal] using hNotHoldF
    have hDNeg : (art35FragileZoneConstructionAndRemediation.expected f).projectProhibitedDisjunctive = .negated := by
      cases h : (art35FragileZoneConstructionAndRemediation.expected f).projectProhibitedDisjunctive
      · exact absurd h hDNeEst
      · rfl
      · exact absurd h hDNeUndet
    rcases hspec.1.mp hC with ⟨hz, he, hBad⟩
    rcases hspec.2.2.2.1.mp hDNeg with hzNeg | heNeg | ⟨hNeedOr, hd, ha⟩
    · rw [hz] at hzNeg; cases hzNeg
    · rw [he] at heNeg; cases heNeg
    · refine ⟨hz, he, hd, ha, ?_⟩
      rcases hBad with hsNeg | hlNeg | hdNeg | haNeg
      · rcases hNeedOr with hsEst | hlEst
        · rw [hsNeg] at hsEst; cases hsEst
        · exact Or.inr ⟨hsNeg, hlEst⟩
      · rcases hNeedOr with hsEst | hlEst
        · exact Or.inl ⟨hsEst, hlNeg⟩
        · rw [hlNeg] at hlEst; cases hlEst
      · rw [hd] at hdNeg; cases hdNeg
      · rw [ha] at haNeg; cases haNeg
  · rintro ⟨hz, he, hd, ha, hXor⟩
    have hC : (art35FragileZoneConstructionAndRemediation.expected f).projectProhibitedConjunctive = .established := by
      apply hspec.1.mpr
      rcases hXor with ⟨_, hlNeg⟩ | ⟨hsNeg, _⟩
      · exact ⟨hz, he, Or.inr (Or.inl hlNeg)⟩
      · exact ⟨hz, he, Or.inl hsNeg⟩
    have hD : (art35FragileZoneConstructionAndRemediation.expected f).projectProhibitedDisjunctive = .negated := by
      apply hspec.2.2.2.1.mpr
      rcases hXor with ⟨hsEst, _⟩ | ⟨_, hlEst⟩
      · exact Or.inr (Or.inr ⟨Or.inl hsEst, hd, ha⟩)
      · exact Or.inr (Or.inr ⟨Or.inr hlEst, hd, ha⟩)
    simp [art35ExceptionCandidate, LegalModel.literal, hC, hD]

/-! ## 第 36 条：黄河入海河口整治、湿地修复与禁止侵占备用入海流路 -/

@[legal_model] structure Art36Facts where
  estuaryPlanAndEcoWaterSupplyDone : FactStatus
  deltaWetlandRestorationDone : FactStatus
  encroachesStandbyEstuaryChannel : FactStatus
  deriving DecidableEq

@[legal_model] structure Art36Result where
  estuaryGovernanceCompliant : FactStatus
  standbyChannelEncroachmentProhibited : FactStatus
  deriving DecidableEq

/-- 第 36 条：黄河入海河口整治规划、清水沟/刁口河生态补水、黄河三角洲湿地保护修复及禁止侵占刁口河等备用入海流路。 -/
@[legal_model] def art36EstuaryAndStandbyChannel : LegalModel (Art36Facts → Art36Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 36 "3"
      "禁止侵占刁口河等黄河备用入海流路。")
    "任何侵占刁口河等黄河备用入海流路的行为均触犯第 3 款绝对禁令；中央部门与山东省政府负有河口整治、生态补水及三角洲湿地修复职责。"
    "侵占备用入海流路行政处罚见社区在途 PR 所涉第 118 条第 4 项。"
    (fun f =>
      { estuaryGovernanceCompliant :=
          f.estuaryPlanAndEcoWaterSupplyDone.and f.deltaWetlandRestorationDone
        standbyChannelEncroachmentProhibited := f.encroachesStandbyEstuaryChannel })
    (supporting :=
      [.related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 36 "1"
          "国务院水行政主管部门应当会同国务院有关部门和山东省人民政府，编制并实施黄河入海河口整治规划，合理布局黄河入海流路，加强河口治理，保障入海河道畅通和河口防洪防凌安全，实施清水沟、刁口河生态补水，维护河口生态功能。")
          "第 36 条第 1 款入海河口整治规划与生态补水",
       .related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 36 "2"
          "国务院自然资源、林业和草原主管部门应当会同国务院有关部门和山东省人民政府，组织开展黄河三角洲湿地生态保护与修复，有序推进退塘还河、退耕还湿、退田还滩，加强外来入侵物种防治，减少油气开采、围垦养殖、港口航运等活动对河口生态系统的影响。")
          "第 36 条第 2 款黄河三角洲湿地保护与修复"])
    (externalFacts := ["河口整治与补水、三角洲湿地修复落实状态及是否侵占刁口河等备用入海流路。"])

theorem art36_estuary_and_standby_channel_iff (f : Art36Facts) :
    ((art36EstuaryAndStandbyChannel.expected f).estuaryGovernanceCompliant = .established ↔
      f.estuaryPlanAndEcoWaterSupplyDone = .established ∧ f.deltaWetlandRestorationDone = .established) ∧
    ((art36EstuaryAndStandbyChannel.expected f).estuaryGovernanceCompliant = .negated ↔
      f.estuaryPlanAndEcoWaterSupplyDone = .negated ∨ f.deltaWetlandRestorationDone = .negated) ∧
    ((art36EstuaryAndStandbyChannel.expected f).standbyChannelEncroachmentProhibited = .established ↔
      f.encroachesStandbyEstuaryChannel = .established) ∧
    ((art36EstuaryAndStandbyChannel.expected f).standbyChannelEncroachmentProhibited = .negated ↔
      f.encroachesStandbyEstuaryChannel = .negated) := by
  simp [art36EstuaryAndStandbyChannel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 37 条：两级生态流量/水位指标确定、双备案与日常调度纳入 -/

/-- 第 37 条第 1、3 款区分的三类河湖水体层级（区分第 1 款中央/省级指标确定权限与第 3 款仅及干流及重要支流水工程的适用范围）。 -/
@[legal_model, legal_non_action] inductive EcoFlowWaterTier where
  | mainstemOrMajorTributary
  | majorLake
  | otherRiverOrLake
  deriving DecidableEq

@[legal_model] def art37WaterTiers : LegalModel (List EcoFlowWaterTier) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 37 "1"
      "国务院水行政主管部门确定黄河干流、重要支流控制断面生态流量和重要湖泊生态水位的管控指标，应当征求并研究国务院生态环境、自然资源等主管部门的意见。黄河流域省级人民政府水行政主管部门确定其他河流生态流量和其他湖泊生态水位的管控指标，应当征求并研究同级人民政府生态环境、自然资源等主管部门的意见，报黄河流域管理机构、黄河流域生态环境监督管理机构备案。确定生态流量和生态水位的管控指标，应当进行科学论证，综合考虑水资源条件、气候状况、生态环境保护要求、生活生产用水状况等因素。")
    "干流、重要支流及重要湖泊生态流量水位管控指标由国务院水行政主管部门确定，其他河流与湖泊由省级水行政主管部门确定并双报流域管理机构和流域生态环境监督管理机构备案。"
    "两级指标确定均须征求并研究同级生态环境、自然资源等部门意见并进行科学论证；第 3 款日常运行调度规程纳入义务仅适用于黄河干流、重要支流水工程，不含仅位于重要湖泊的工程。"
    [.mainstemOrMajorTributary, .majorLake, .otherRiverOrLake]

@[legal_model] def art37WaterTierTerms : LegalModel.EnumerationMapping art37WaterTiers :=
  art37WaterTiers.mapAtoms
    [("黄河干流、重要支流控制断面生态流量", .mainstemOrMajorTributary),
     ("重要湖泊生态水位", .majorLake),
     ("其他河流生态流量和其他湖泊生态水位", .otherRiverOrLake)]

@[legal_model] structure Art37Facts where
  tier : Option EcoFlowWaterTier
  competentWaterDeptDetermined : FactStatus
  consultedEcoAndNaturalResources : FactStatus
  scientificallyDemonstrated : FactStatus
  filedWithBasinWaterAuthority : FactStatus
  filedWithBasinEcoSupervision : FactStatus
  guaranteePlanImplemented : FactStatus
  ecoDispatchInDailySchedule : FactStatus
  deriving DecidableEq

@[legal_model] structure Art37Result where
  /-- 第 1 款指标确定程序合规（独立于第 2 款保障实施方案实施状态）。 -/
  indicatorSettingCompliant : FactStatus
  /-- 第 1 款其他河流湖泊双备案义务是否触发。 -/
  dualBasinFilingRequired : FactStatus
  /-- 第 2 款生态流量和生态水位保障实施方案编制实施合规状态。 -/
  guaranteePlanCompliant : FactStatus
  /-- 第 3 款日常运行调度规程纳入义务是否适用（仅限黄河干流、重要支流水工程，不含仅位于重要湖泊或其他河湖的工程）。 -/
  dailyEcoDispatchDutyApplicable : FactStatus
  /-- 第 3 款日常运行调度规程纳入合规状态（仅适用工程未纳入时为否；仅重要湖泊或其他河湖不触发第 3 款违反）。 -/
  dailyEcoDispatchCompliant : FactStatus
  deriving DecidableEq

/-- 第 37 条：分立建模第 1 款两级生态流量水位指标确定与双备案、第 2 款保障实施方案编制实施、以及第 3 款仅限干流与重要支流水工程之日常调度纳入义务。 -/
@[legal_model] def art37EcoFlowAndDailyDispatch : LegalModel (Art37Facts → Art37Result) :=
  LegalModel.literal
    art37WaterTiers.reading.source
    "第 1 款指标确定程序（其他河流湖泊另须双报黄河流域管理机构与流域生态环境监督管理机构备案）、第 2 款保障实施方案实施与第 3 款日常调度规程纳入三款分立；第 3 款仅约束黄河干流、重要支流水工程，不将仅位于重要湖泊的工程纳入第 3 款违反范围。"
    "第 3 款对应罚则（第 111 条第 1 款）亦限于干流、重要支流水工程，已于 main 固定罚款模块登记，本模型仅核行为规范。"
    (fun f =>
      let indicatorBase := FactStatus.all
        [f.competentWaterDeptDetermined, f.consultedEcoAndNaturalResources,
         f.scientificallyDemonstrated]
      match f.tier with
      | none =>
        { indicatorSettingCompliant := .undetermined
          dualBasinFilingRequired := .undetermined
          guaranteePlanCompliant := f.guaranteePlanImplemented
          dailyEcoDispatchDutyApplicable := .undetermined
          dailyEcoDispatchCompliant := .undetermined }
      | some .mainstemOrMajorTributary =>
        { indicatorSettingCompliant := indicatorBase
          dualBasinFilingRequired := .negated
          guaranteePlanCompliant := f.guaranteePlanImplemented
          dailyEcoDispatchDutyApplicable := .established
          dailyEcoDispatchCompliant := f.ecoDispatchInDailySchedule }
      | some .majorLake =>
        { indicatorSettingCompliant := indicatorBase
          dualBasinFilingRequired := .negated
          guaranteePlanCompliant := f.guaranteePlanImplemented
          dailyEcoDispatchDutyApplicable := .negated
          dailyEcoDispatchCompliant := .established }
      | some .otherRiverOrLake =>
        { indicatorSettingCompliant := FactStatus.all
            [indicatorBase, f.filedWithBasinWaterAuthority, f.filedWithBasinEcoSupervision]
          dualBasinFilingRequired := .established
          guaranteePlanCompliant := f.guaranteePlanImplemented
          dailyEcoDispatchDutyApplicable := .negated
          dailyEcoDispatchCompliant := .established })
    (supporting :=
      [.related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 37 "2"
          "黄河流域管理机构和黄河流域省级人民政府水行政主管部门按照职责分工，组织编制和实施生态流量和生态水位保障实施方案。")
          "第 37 条第 2 款生态流量水位保障实施方案",
       .related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 37 "3"
          "黄河干流、重要支流水工程应当将生态用水调度纳入日常运行调度规程。")
          "第 37 条第 3 款干流及重要支流水工程生态用水纳入日常调度规程"])
    (externalFacts := ["水体类别（干流/重要支流、仅重要湖泊、其他河湖）、第 1 款指标确定主体/征询/科学论证及双备案状态、第 2 款保障方案实施状态、第 3 款日常调度规程纳入状态。"])

theorem art37_eco_flow_and_daily_dispatch_iff (f : Art37Facts) :
    ((art37EcoFlowAndDailyDispatch.expected f).dualBasinFilingRequired = .established ↔
      f.tier = some .otherRiverOrLake) ∧
    ((art37EcoFlowAndDailyDispatch.expected f).dualBasinFilingRequired = .negated ↔
      f.tier = some .mainstemOrMajorTributary ∨ f.tier = some .majorLake) ∧
    ((art37EcoFlowAndDailyDispatch.expected f).indicatorSettingCompliant = .established ↔
      ((f.tier = some .mainstemOrMajorTributary ∨ f.tier = some .majorLake) ∧
        f.competentWaterDeptDetermined = .established ∧
        f.consultedEcoAndNaturalResources = .established ∧
        f.scientificallyDemonstrated = .established) ∨
      (f.tier = some .otherRiverOrLake ∧
        f.competentWaterDeptDetermined = .established ∧
        f.consultedEcoAndNaturalResources = .established ∧
        f.scientificallyDemonstrated = .established ∧
        f.filedWithBasinWaterAuthority = .established ∧
        f.filedWithBasinEcoSupervision = .established)) ∧
    ((art37EcoFlowAndDailyDispatch.expected f).indicatorSettingCompliant = .negated ↔
      ((f.tier = some .mainstemOrMajorTributary ∨ f.tier = some .majorLake) ∧
        (f.competentWaterDeptDetermined = .negated ∨
         f.consultedEcoAndNaturalResources = .negated ∨
         f.scientificallyDemonstrated = .negated)) ∨
      (f.tier = some .otherRiverOrLake ∧
        (f.competentWaterDeptDetermined = .negated ∨
         f.consultedEcoAndNaturalResources = .negated ∨
         f.scientificallyDemonstrated = .negated ∨
         f.filedWithBasinWaterAuthority = .negated ∨
         f.filedWithBasinEcoSupervision = .negated))) ∧
    ((art37EcoFlowAndDailyDispatch.expected f).guaranteePlanCompliant = .established ↔
      f.guaranteePlanImplemented = .established) ∧
    ((art37EcoFlowAndDailyDispatch.expected f).guaranteePlanCompliant = .negated ↔
      f.guaranteePlanImplemented = .negated) ∧
    ((art37EcoFlowAndDailyDispatch.expected f).dailyEcoDispatchDutyApplicable = .established ↔
      f.tier = some .mainstemOrMajorTributary) ∧
    ((art37EcoFlowAndDailyDispatch.expected f).dailyEcoDispatchDutyApplicable = .negated ↔
      f.tier = some .majorLake ∨ f.tier = some .otherRiverOrLake) ∧
    ((art37EcoFlowAndDailyDispatch.expected f).dailyEcoDispatchCompliant = .established ↔
      (f.tier = some .mainstemOrMajorTributary ∧ f.ecoDispatchInDailySchedule = .established) ∨
      f.tier = some .majorLake ∨ f.tier = some .otherRiverOrLake) ∧
    ((art37EcoFlowAndDailyDispatch.expected f).dailyEcoDispatchCompliant = .negated ↔
      f.tier = some .mainstemOrMajorTributary ∧ f.ecoDispatchInDailySchedule = .negated) := by
  cases ht : f.tier with
  | none => simp [art37EcoFlowAndDailyDispatch, LegalModel.literal, ht]
  | some t =>
    cases t <;> simp [art37EcoFlowAndDailyDispatch, LegalModel.literal, ht, FactStatus.all,
      FactStatus.and_eq_established_iff, fs_and_eq_negated_iff, and_assoc, or_assoc]

/-- 第 37 条水体工程范围与分款独立性定理：对任意仅位于重要湖泊的工程，即使未纳入日常运行调度规程亦不触发第 3 款违反
（与干流/重要支流水工程未纳入即触发违反形成对照）；且第 2 款保障方案未实施不反向否定第 1 款已依法完成的指标确定。 -/
theorem art37_major_lake_not_bound_by_p3_and_p1_p2_separated
    (det con dem fb fe gp1 gp2 disp : FactStatus) :
    (art37EcoFlowAndDailyDispatch.expected
      ⟨some .majorLake, det, con, dem, fb, fe, gp1, disp⟩).dailyEcoDispatchDutyApplicable = .negated ∧
    (art37EcoFlowAndDailyDispatch.expected
      ⟨some .majorLake, det, con, dem, fb, fe, gp1, .negated⟩).dailyEcoDispatchCompliant = .established ∧
    (art37EcoFlowAndDailyDispatch.expected
      ⟨some .mainstemOrMajorTributary, det, con, dem, fb, fe, gp1, .negated⟩).dailyEcoDispatchCompliant = .negated ∧
    (art37EcoFlowAndDailyDispatch.expected
      ⟨some .majorLake, det, con, dem, fb, fe, gp1, disp⟩).indicatorSettingCompliant =
    (art37EcoFlowAndDailyDispatch.expected
      ⟨some .majorLake, det, con, dem, fb, fe, gp2, disp⟩).indicatorSettingCompliant := by
  simp [art37EcoFlowAndDailyDispatch, LegalModel.literal]

/-! ## 第 38–42 条：自然保护地与防洪兼容、濒危抢救修复、水生生物完整性、外来物种禁令与禁渔禁捕 -/

@[legal_model] structure Art38Facts where
  inKeyEcoOrSensitiveArea : FactStatus
  protectedAreaLawfullyEstablished : FactStatus
  overlapsRiverLakeScope : FactStatus
  meetsFloodControlAndProjectAccess : FactStatus
  deriving DecidableEq

@[legal_model] structure Art38Result where
  protectedAreaSetupCompliant : FactStatus
  floodCompatibilityCompliant : FactStatus
  deriving DecidableEq

/-- 第 38 条：依法设立国家公园/自然保护区/自然公园，涉河道湖泊管理范围的须满足防洪要求并保障防洪工程建管。 -/
@[legal_model] def art38ProtectedAreasAndFloodCompat : LegalModel (Art38Facts → Art38Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 38 "2"
      "自然保护地建设、管理涉及河道、湖泊管理范围的，应当统筹考虑河道、湖泊保护需要，满足防洪要求，并保障防洪工程建设和管理活动的开展。")
    "自然保护地涉及河道湖泊管理范围时，不得排斥防洪要求及防洪工程建设和管理活动。"
    "协调自然保护地与河湖防洪安全之间的制度冲突。"
    (fun f =>
      { protectedAreaSetupCompliant :=
          fsImplies f.inKeyEcoOrSensitiveArea f.protectedAreaLawfullyEstablished
        floodCompatibilityCompliant :=
          fsImplies f.overlapsRiverLakeScope f.meetsFloodControlAndProjectAccess })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 38 "1"
        "国家统筹黄河流域自然保护地体系建设。国务院和黄河流域省级人民政府在黄河流域重要典型生态系统的完整分布区、生态环境敏感区以及珍贵濒危野生动植物天然集中分布区和重要栖息地、重要自然遗迹分布区等区域，依法设立国家公园、自然保护区、自然公园等自然保护地。")
      "第 38 条第 1 款自然保护地设立范围"])
    (externalFacts := ["区域属性、自然保护地设立状态、是否涉河湖管理范围及防洪兼容保障状态。"])

theorem art38_protected_areas_and_flood_compat_iff (f : Art38Facts) :
    ((art38ProtectedAreasAndFloodCompat.expected f).protectedAreaSetupCompliant = .established ↔
      f.inKeyEcoOrSensitiveArea = .negated ∨ f.protectedAreaLawfullyEstablished = .established) ∧
    ((art38ProtectedAreasAndFloodCompat.expected f).protectedAreaSetupCompliant = .negated ↔
      f.inKeyEcoOrSensitiveArea = .established ∧ f.protectedAreaLawfullyEstablished = .negated) ∧
    ((art38ProtectedAreasAndFloodCompat.expected f).floodCompatibilityCompliant = .established ↔
      f.overlapsRiverLakeScope = .negated ∨ f.meetsFloodControlAndProjectAccess = .established) ∧
    ((art38ProtectedAreasAndFloodCompat.expected f).floodCompatibilityCompliant = .negated ↔
      f.overlapsRiverLakeScope = .established ∧ f.meetsFloodControlAndProjectAccess = .negated) := by
  simp [art38ProtectedAreasAndFloodCompat, LegalModel.literal,
    fs_implies_eq_established_iff, fs_implies_eq_negated_iff]

@[legal_model] structure Art39Facts where
  isCriticallyEndangeredOrDamagedHabitat : FactStatus
  rescueRestorationAndGeneBankDone : FactStatus
  biodiversityPeriodicAssessmentDone : FactStatus
  deriving DecidableEq

@[legal_model] structure Art39Result where
  rescueRestorationCompliant : FactStatus
  biodiversityAssessmentCompliant : FactStatus
  deriving DecidableEq

/-- 第 39 条：数量急剧下降/极度濒危野生动植物及严重破坏栖息地抢救性修复、迁地保护与基因库建设，及生物多样性定期评估。 -/
@[legal_model] def art39EndangeredRescueAndBiodiversity : LegalModel (Art39Facts → Art39Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 39 "1"
      "国务院林业和草原、农业农村主管部门应当会同国务院有关部门和黄河流域省级人民政府按照职责分工，对黄河流域数量急剧下降或者极度濒危的野生动植物和受到严重破坏的栖息地、天然集中分布区、破碎化的典型生态系统开展保护与修复，修建迁地保护设施，建立野生动植物遗传资源基因库，进行抢救性修复。")
    "涉数量急剧下降/极度濒危物种或严重破坏栖息地、破碎化生态系统时触发抢救性修复义务，并须定期评估生物受威胁与多样性恢复成效。"
    "覆盖林草、农业农村与生态环境部门的协同保护评估职责。"
    (fun f =>
      { rescueRestorationCompliant :=
          fsImplies f.isCriticallyEndangeredOrDamagedHabitat f.rescueRestorationAndGeneBankDone
        biodiversityAssessmentCompliant := f.biodiversityPeriodicAssessmentDone })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 39 "2"
        "国务院生态环境主管部门和黄河流域县级以上地方人民政府组织开展黄河流域生物多样性保护管理，定期评估生物受威胁状况以及生物多样性恢复成效。")
      "第 39 条第 2 款生物多样性保护管理与定期评估"])
    (externalFacts := ["物种/栖息地受危程度、抢救性修复落实状态及生物多样性定期评估状态。"])

theorem art39_endangered_rescue_and_biodiversity_iff (f : Art39Facts) :
    ((art39EndangeredRescueAndBiodiversity.expected f).rescueRestorationCompliant = .established ↔
      f.isCriticallyEndangeredOrDamagedHabitat = .negated ∨
      f.rescueRestorationAndGeneBankDone = .established) ∧
    ((art39EndangeredRescueAndBiodiversity.expected f).rescueRestorationCompliant = .negated ↔
      f.isCriticallyEndangeredOrDamagedHabitat = .established ∧
      f.rescueRestorationAndGeneBankDone = .negated) ∧
    ((art39EndangeredRescueAndBiodiversity.expected f).biodiversityAssessmentCompliant = .established ↔
      f.biodiversityPeriodicAssessmentDone = .established) ∧
    ((art39EndangeredRescueAndBiodiversity.expected f).biodiversityAssessmentCompliant = .negated ↔
      f.biodiversityPeriodicAssessmentDone = .negated) := by
  simp [art39EndangeredRescueAndBiodiversity, LegalModel.literal,
    fs_implies_eq_established_iff, fs_implies_eq_negated_iff]

@[legal_model] structure Art40Facts where
  integrityIndexSystemBuilt : FactStatus
  usedInOverallEcoAssessment : FactStatus
  alignedWithWaterEnvQualityStandards : FactStatus
  deriving DecidableEq

@[legal_model] structure Art40Result where
  aquaticIntegritySystemCompliant : FactStatus
  deriving DecidableEq

/-- 第 40 条：建立黄河流域水生生物完整性指数评价体系，作为生态系统总体状况评估重要依据并与水环境质量标准相衔接。 -/
@[legal_model] def art40AquaticBiologicalIntegrity : LegalModel (Art40Facts → Art40Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 40 "1"
      "国务院农业农村主管部门应当会同国务院有关部门和黄河流域省级人民政府，建立黄河流域水生生物完整性指数评价体系，组织开展黄河流域水生生物完整性评价，并将评价结果作为评估黄河流域生态系统总体状况的重要依据。黄河流域水生生物完整性指数应当与黄河流域水环境质量标准相衔接。")
    "水生生物完整性指数须同时满足建立评价、纳入总体生态评估重要依据以及与水环境质量标准衔接三项要求。"
    "衔接第 73 条黄河流域水环境质量标准。"
    (fun f =>
      { aquaticIntegritySystemCompliant := FactStatus.all
          [f.integrityIndexSystemBuilt, f.usedInOverallEcoAssessment,
           f.alignedWithWaterEnvQualityStandards] })
    (externalFacts := ["评价体系建立状态、作为重要依据使用状态及与水环境质量标准衔接状态。"])

theorem art40_aquatic_biological_integrity_iff (f : Art40Facts) :
    ((art40AquaticBiologicalIntegrity.expected f).aquaticIntegritySystemCompliant = .established ↔
      f.integrityIndexSystemBuilt = .established ∧ f.usedInOverallEcoAssessment = .established ∧
      f.alignedWithWaterEnvQualityStandards = .established) ∧
    ((art40AquaticBiologicalIntegrity.expected f).aquaticIntegritySystemCompliant = .negated ↔
      f.integrityIndexSystemBuilt = .negated ∨ f.usedInOverallEcoAssessment = .negated ∨
      f.alignedWithWaterEnvQualityStandards = .negated) := by
  simp [art40AquaticBiologicalIntegrity, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

@[legal_model] structure Art41Facts where
  inBasinOpenWaters : FactStatus
  farmsOrReleasesSpecies : FactStatus
  isAlienOrNonNativeGermplasm : FactStatus
  germplasmAndBreedingSupported : FactStatus
  deriving DecidableEq

@[legal_model] structure Art41Result where
  alienSpeciesReleaseProhibited : FactStatus
  germplasmProtectionAligned : FactStatus
  deriving DecidableEq

/-- 第 41 条：水产种质资源与珍贵濒危物种保护，以及禁止在黄河流域开放水域养殖、投放外来物种和其他非本地物种种质资源。 -/
@[legal_model] def art41GermplasmAndAlienSpeciesBan : LegalModel (Art41Facts → Art41Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 41 "2"
      "禁止在黄河流域开放水域养殖、投放外来物种和其他非本地物种种质资源。")
    "在黄河流域开放水域从事养殖或投放行为，且对象为外来物种或其他非本地物种种质资源的，触发绝对禁令。"
    "封闭非开放水域养殖不在本款直接禁令范围内，另受其他渔业生物安全法规约束；处罚见社区在途 PR 所涉第 112 条第 2 款。"
    (fun f =>
      { alienSpeciesReleaseProhibited := FactStatus.all
          [f.inBasinOpenWaters, f.farmsOrReleasesSpecies, f.isAlienOrNonNativeGermplasm]
        germplasmProtectionAligned := f.germplasmAndBreedingSupported })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 41 "1"
        "国家保护黄河流域水产种质资源和珍贵濒危物种，支持开展水产种质资源保护区、国家重点保护野生动物人工繁育基地建设。")
      "第 41 条第 1 款水产种质资源保护与繁育基地建设"])
    (externalFacts := ["水域是否属开放水域、养殖/投放行为及物种非本地属性。"])

theorem art41_germplasm_and_alien_species_ban_iff (f : Art41Facts) :
    ((art41GermplasmAndAlienSpeciesBan.expected f).alienSpeciesReleaseProhibited = .established ↔
      f.inBasinOpenWaters = .established ∧ f.farmsOrReleasesSpecies = .established ∧
      f.isAlienOrNonNativeGermplasm = .established) ∧
    ((art41GermplasmAndAlienSpeciesBan.expected f).alienSpeciesReleaseProhibited = .negated ↔
      f.inBasinOpenWaters = .negated ∨ f.farmsOrReleasesSpecies = .negated ∨
      f.isAlienOrNonNativeGermplasm = .negated) ∧
    ((art41GermplasmAndAlienSpeciesBan.expected f).germplasmProtectionAligned = .established ↔
      f.germplasmAndBreedingSupported = .established) ∧
    ((art41GermplasmAndAlienSpeciesBan.expected f).germplasmProtectionAligned = .negated ↔
      f.germplasmAndBreedingSupported = .negated) := by
  simp [art41GermplasmAndAlienSpeciesBan, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

@[legal_model] structure Art42Facts where
  projectObstructsMigration : FactStatus
  ecologicalMitigationTaken : FactStatus
  inKeyWaters : FactStatus
  duringClosedFishingSeason : FactStatus
  isProductiveNaturalFishing : FactStatus
  fishermenLivelihoodGuaranteed : FactStatus
  usesElectricPoisonOrExplosive : FactStatus
  deriving DecidableEq

@[legal_model] structure Art42Result where
  migrationMitigationCompliant : FactStatus
  closedSeasonFishingProhibited : FactStatus
  destructiveFishingProhibited : FactStatus
  fishermenSupportCompliant : FactStatus
  deriving DecidableEq

/-- 第 42 条：涉水工程鱼类洄游阻隔补救、重点水域禁渔期禁止天然渔业资源生产性捕捞、渔民生活保障，以及全时段禁止电鱼毒鱼炸鱼。 -/
@[legal_model] def art42AquaticHabitatsAndFishingBans : LegalModel (Art42Facts → Art42Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 42 "2"
      "国家实行黄河流域重点水域禁渔期制度，禁渔期内禁止在黄河流域重点水域从事天然渔业资源生产性捕捞，具体办法由国务院农业农村主管部门制定。黄河流域县级以上地方人民政府应当按照国家有关规定做好禁渔期渔民的生活保障工作。")
    "禁渔期禁令限定于重点水域禁渔期内的天然渔业资源生产性捕捞；第 3 款电鱼、毒鱼、炸鱼等破坏性捕捞不受禁渔期限制，全时段绝对禁止。"
    "精确分离第 2 款时空限定禁令与第 3 款绝对禁令；处罚见社区在途 PR 所涉第 112 条第 1 款。"
    (fun f =>
      { migrationMitigationCompliant :=
          fsImplies f.projectObstructsMigration f.ecologicalMitigationTaken
        closedSeasonFishingProhibited := FactStatus.all
          [f.inKeyWaters, f.duringClosedFishingSeason, f.isProductiveNaturalFishing]
        destructiveFishingProhibited := f.usesElectricPoisonOrExplosive
        fishermenSupportCompliant :=
          fsImplies f.duringClosedFishingSeason f.fishermenLivelihoodGuaranteed })
    (supporting :=
      [.related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 42 "1"
          "国家加强黄河流域水生生物产卵场、索饵场、越冬场、洄游通道等重要栖息地的生态保护与修复。对鱼类等水生生物洄游产生阻隔的涉水工程应当结合实际采取建设过鱼设施、河湖连通、增殖放流、人工繁育等多种措施，满足水生生物的生态需求。")
          "第 42 条第 1 款洄游阻隔补救措施",
       .related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 42 "3"
          "禁止电鱼、毒鱼、炸鱼等破坏渔业资源和水域生态的捕捞行为。")
          "第 42 条第 3 款绝对禁止电鱼毒鱼炸鱼"])
    (externalFacts := ["工程阻隔性、补救措施、重点水域、禁渔期、生产性捕捞性质、渔民保障及电毒炸捕捞行为。"])

theorem art42_aquatic_habitats_and_fishing_bans_iff (f : Art42Facts) :
    ((art42AquaticHabitatsAndFishingBans.expected f).migrationMitigationCompliant = .established ↔
      f.projectObstructsMigration = .negated ∨ f.ecologicalMitigationTaken = .established) ∧
    ((art42AquaticHabitatsAndFishingBans.expected f).migrationMitigationCompliant = .negated ↔
      f.projectObstructsMigration = .established ∧ f.ecologicalMitigationTaken = .negated) ∧
    ((art42AquaticHabitatsAndFishingBans.expected f).closedSeasonFishingProhibited = .established ↔
      f.inKeyWaters = .established ∧ f.duringClosedFishingSeason = .established ∧
      f.isProductiveNaturalFishing = .established) ∧
    ((art42AquaticHabitatsAndFishingBans.expected f).closedSeasonFishingProhibited = .negated ↔
      f.inKeyWaters = .negated ∨ f.duringClosedFishingSeason = .negated ∨
      f.isProductiveNaturalFishing = .negated) ∧
    ((art42AquaticHabitatsAndFishingBans.expected f).destructiveFishingProhibited = .established ↔
      f.usesElectricPoisonOrExplosive = .established) ∧
    ((art42AquaticHabitatsAndFishingBans.expected f).destructiveFishingProhibited = .negated ↔
      f.usesElectricPoisonOrExplosive = .negated) ∧
    ((art42AquaticHabitatsAndFishingBans.expected f).fishermenSupportCompliant = .established ↔
      f.duringClosedFishingSeason = .negated ∨ f.fishermenLivelihoodGuaranteed = .established) ∧
    ((art42AquaticHabitatsAndFishingBans.expected f).fishermenSupportCompliant = .negated ↔
      f.duringClosedFishingSeason = .established ∧ f.fishermenLivelihoodGuaranteed = .negated) := by
  simp [art42AquaticHabitatsAndFishingBans, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_implies_eq_established_iff, fs_implies_eq_negated_iff]

/-- 第 42 条边界分离定理：非禁渔期且非重点水域下，电鱼/毒鱼/炸鱼仍触发第 3 款绝对禁令而不触发第 2 款禁渔期禁令。 -/
theorem art42_destructive_fishing_banned_outside_closed_season (o m p g : FactStatus) :
    let res := art42AquaticHabitatsAndFishingBans.expected
      { projectObstructsMigration := o, ecologicalMitigationTaken := m,
        inKeyWaters := .negated, duringClosedFishingSeason := .negated,
        isProductiveNaturalFishing := p, fishermenLivelihoodGuaranteed := g,
        usesElectricPoisonOrExplosive := .established }
    res.closedSeasonFishingProhibited = .negated ∧
    res.destructiveFishingProhibited = .established := by
  simp [art42AquaticHabitatsAndFishingBans, LegalModel.literal, FactStatus.all, FactStatus.and]

/-! ## 第 43–44 条：地下水超采区治理方案与土地复垦/矿山修复责任分轨 -/

@[legal_model] structure Art43Facts where
  overExploitedZonesDelineatedAndPublished : FactStatus
  provincialPlanDraftedByWaterAndPeers : FactStatus
  approvedByProvincialGov : FactStatus
  filedWithStateCouncilWaterDept : FactStatus
  deriving DecidableEq

@[legal_model] structure Art43Result where
  nationalDelimitationCompliant : FactStatus
  provincialGovernancePlanCompliant : FactStatus
  deriving DecidableEq

/-- 第 43 条：国务院水行政会同自然资源部门划定公布地下水超采区；省级水行政会同有关部门编方案经省政府批准报国务院水行政主管部门备案。 -/
@[legal_model] def art43GroundwaterOverExploitation : LegalModel (Art43Facts → Art43Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 43 "2"
      "黄河流域省级人民政府水行政主管部门应当会同本级人民政府有关部门编制本行政区域地下水超采综合治理方案，经省级人民政府批准后，报国务院水行政主管部门备案。")
    "地下水超采综合治理方案须同时满足会同编制、省级政府批准及报国务院水行政主管部门备案三要件。"
    "与第 48 条第 2 款（可报国务院水行政部门“或者黄河流域管理机构”备案）不同，本条备案对象仅指向国务院水行政主管部门。"
    (fun f =>
      { nationalDelimitationCompliant := f.overExploitedZonesDelineatedAndPublished
        provincialGovernancePlanCompliant := FactStatus.all
          [f.provincialPlanDraftedByWaterAndPeers, f.approvedByProvincialGov,
           f.filedWithStateCouncilWaterDept] })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 43 "1"
        "国务院水行政主管部门应当会同国务院自然资源主管部门组织划定并公布黄河流域地下水超采区。")
      "第 43 条第 1 款地下水超采区划定并公布"])
    (externalFacts := ["超采区划定公布状态、省级治理方案会同编制、省政府批准及国务院水行政备案情况。"])

theorem art43_groundwater_over_exploitation_iff (f : Art43Facts) :
    ((art43GroundwaterOverExploitation.expected f).nationalDelimitationCompliant = .established ↔
      f.overExploitedZonesDelineatedAndPublished = .established) ∧
    ((art43GroundwaterOverExploitation.expected f).nationalDelimitationCompliant = .negated ↔
      f.overExploitedZonesDelineatedAndPublished = .negated) ∧
    ((art43GroundwaterOverExploitation.expected f).provincialGovernancePlanCompliant = .established ↔
      f.provincialPlanDraftedByWaterAndPeers = .established ∧
      f.approvedByProvincialGov = .established ∧
      f.filedWithStateCouncilWaterDept = .established) ∧
    ((art43GroundwaterOverExploitation.expected f).provincialGovernancePlanCompliant = .negated ↔
      f.provincialPlanDraftedByWaterAndPeers = .negated ∨
      f.approvedByProvincialGov = .negated ∨
      f.filedWithStateCouncilWaterDept = .negated) := by
  simp [art43GroundwaterOverExploitation, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

@[legal_model] structure Art44Facts where
  damagedByProductionOrConstruction : FactStatus
  obligorUnidentifiableDueToHistory : FactStatus
  damagedByNaturalDisaster : FactStatus
  degradedFarmlandRestored : FactStatus
  miningHolderSupervisedAndLegacyRestored : FactStatus
  deriving DecidableEq

@[legal_model] structure Art44Result where
  producerReclamationDuty : FactStatus
  localGovFallbackReclamationDuty : FactStatus
  farmlandAndMineRestorationCompliant : FactStatus
  deriving DecidableEq

/-- 第 44 条：退化农用地修复、生产建设者复垦义务、历史无法确定义务人或自然灾害损毁土地由县级以上地方政府兜底组织复垦，及矿山监管与历史遗留矿山修复。 -/
@[legal_model] def art44LandReclamationAndMineRestoration : LegalModel (Art44Facts → Art44Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 44 "2"
      "黄河流域生产建设活动损毁的土地，由生产建设者负责复垦。因历史原因无法确定土地复垦义务人以及因自然灾害损毁的土地，由黄河流域县级以上地方人民政府负责组织复垦。")
    "生产建设损毁且义务人可确定时由生产建设者负责复垦；因历史原因无法确定义务人或因自然灾害损毁时，转由县级以上地方政府组织复垦。"
    "精确分轨生产建设者主体责任与地方政府兜底复垦责任。"
    (fun f =>
      { producerReclamationDuty :=
          f.damagedByProductionOrConstruction.and f.obligorUnidentifiableDueToHistory.not
        localGovFallbackReclamationDuty :=
          f.obligorUnidentifiableDueToHistory.or f.damagedByNaturalDisaster
        farmlandAndMineRestorationCompliant :=
          f.degradedFarmlandRestored.and f.miningHolderSupervisedAndLegacyRestored })
    (supporting :=
      [.related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 44 "1"
          "黄河流域县级以上地方人民政府应当组织开展退化农用地生态修复，实施农田综合整治。")
          "第 44 条第 1 款退化农用地生态修复",
       .related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 44 "3"
          "黄河流域县级以上地方人民政府应当加强对矿山的监督管理，督促采矿权人履行矿山污染防治和生态修复责任，并因地制宜采取消除地质灾害隐患、土地复垦、恢复植被、防治污染等措施，组织开展历史遗留矿山生态修复工作。")
          "第 44 条第 3 款矿山监管与历史遗留矿山修复"])
    (externalFacts := ["土地损毁原因、历史义务人可确定性、退化农田及矿山生态修复落实状态。"])

theorem art44_land_reclamation_and_mine_restoration_iff (f : Art44Facts) :
    ((art44LandReclamationAndMineRestoration.expected f).producerReclamationDuty = .established ↔
      f.damagedByProductionOrConstruction = .established ∧
      f.obligorUnidentifiableDueToHistory = .negated) ∧
    ((art44LandReclamationAndMineRestoration.expected f).producerReclamationDuty = .negated ↔
      f.damagedByProductionOrConstruction = .negated ∨
      f.obligorUnidentifiableDueToHistory = .established) ∧
    ((art44LandReclamationAndMineRestoration.expected f).localGovFallbackReclamationDuty = .established ↔
      f.obligorUnidentifiableDueToHistory = .established ∨ f.damagedByNaturalDisaster = .established) ∧
    ((art44LandReclamationAndMineRestoration.expected f).localGovFallbackReclamationDuty = .negated ↔
      f.obligorUnidentifiableDueToHistory = .negated ∧ f.damagedByNaturalDisaster = .negated) ∧
    ((art44LandReclamationAndMineRestoration.expected f).farmlandAndMineRestorationCompliant = .established ↔
      f.degradedFarmlandRestored = .established ∧
      f.miningHolderSupervisedAndLegacyRestored = .established) ∧
    ((art44LandReclamationAndMineRestoration.expected f).farmlandAndMineRestorationCompliant = .negated ↔
      f.degradedFarmlandRestored = .negated ∨
      f.miningHolderSupervisedAndLegacyRestored = .negated) := by
  simp [art44LandReclamationAndMineRestoration, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

end CnLaw.Semantics.Ecology.YellowRiverProtectionDisjoint.EcologicalProtection
