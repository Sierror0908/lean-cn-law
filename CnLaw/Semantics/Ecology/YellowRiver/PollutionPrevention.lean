import CnLaw.Semantics.Ecology.YellowRiver.Common

/-!
# 《中华人民共和国黄河保护法》第六章 污染防治（全章 10 条）

本模块形式化《中华人民共和国黄河保护法》（`cn_07_022`，2023 年 4 月 1 日施行）
第六章污染防治全部 10 条条文：第 72 至 81 条（全部为未认领条文）。

核心建模内容与跨款法学边界：
1. **源头综合治理与两级水环境质量/排放标准**（第 72–74 条）：流域与省级更严/补充水环境质量标准；
   明列第 74 条第 2 款三项强制制定严于国家标准的地方水污染物排放标准触发情形（`Art74StricterTrigger`）；
2. **重点水污染物总量控制与不达标水功能区限期达标削减**（第 75 条）；
3. **排污口审批、涉防洪供水水行政征求意见与不达标区民生例外非豁免边界**（第 76 条）：
   证明即使排污口属城乡污水集中处理设施等重要民生工程而豁免第 2 款严控禁限，
   仍须取得第 1 款生态环境批准并在可能影响防洪/供水/堤防/河势时征求水行政部门意见；
4. **沿河湖地下水重点污染源排查、重点排污单位自动监测联网及非常规天然气压裂液处置禁令**（第 77–78 条）；
5. **土壤污染防治与固体废物非法转移倾倒联防联控、有毒有害化学物质与新污染物管控、农业面源污染防治**（第 79–81 条）。
-/

namespace CnLaw.Semantics.Ecology.YellowRiverProtectionDisjoint.PollutionPrevention

open CnLaw CnLaw.Organization CnLaw.LegalModel
open CnLaw.Semantics.Ecology.YellowRiverProtectionDisjoint

/-! ## 第 72–74 条：污染综合治理、水环境质量标准与地方水污染物排放标准 -/

@[legal_model] structure Art72Facts where
  agNonPointPollutionGoverned : FactStatus
  industrialPollutionGoverned : FactStatus
  urbanRuralDomesticPollutionGoverned : FactStatus
  keyRiverLakeRemediationAdvanced : FactStatus
  deriving DecidableEq

@[legal_model] structure Art72Result where
  integratedPollutionGovernanceCompliant : FactStatus
  deriving DecidableEq

/-- 第 72 条：农业面源污染、工业污染、城乡生活污染综合治理、系统治理、源头治理与重点河湖整治。 -/
@[legal_model] def art72IntegratedPollutionControl : LegalModel (Art72Facts → Art72Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 72 "1"
      "国家加强黄河流域农业面源污染、工业污染、城乡生活污染等的综合治理、系统治理、源头治理，推进重点河湖环境综合整治。")
    "农业面源、工业与城乡生活三类污染源头治理及重点河湖综合整治共同构成污染防治总要求。"
    "总括性污染防治规范，具体标准与排污口规则见第 73 至 81 条。"
    (fun f =>
      { integratedPollutionGovernanceCompliant := FactStatus.all
          [f.agNonPointPollutionGoverned, f.industrialPollutionGoverned,
           f.urbanRuralDomesticPollutionGoverned, f.keyRiverLakeRemediationAdvanced] })
    (externalFacts := ["三类污染治理及重点河湖综合整治落实状态。"])

theorem art72_integrated_pollution_control_iff (f : Art72Facts) :
    ((art72IntegratedPollutionControl.expected f).integratedPollutionGovernanceCompliant = .established ↔
      f.agNonPointPollutionGoverned = .established ∧ f.industrialPollutionGoverned = .established ∧
      f.urbanRuralDomesticPollutionGoverned = .established ∧ f.keyRiverLakeRemediationAdvanced = .established) ∧
    ((art72IntegratedPollutionControl.expected f).integratedPollutionGovernanceCompliant = .negated ↔
      f.agNonPointPollutionGoverned = .negated ∨ f.industrialPollutionGoverned = .negated ∨
      f.urbanRuralDomesticPollutionGoverned = .negated ∨ f.keyRiverLakeRemediationAdvanced = .negated) := by
  simp [art72IntegratedPollutionControl, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

@[legal_model] structure Art73Facts where
  isSupplementalOrStricterThanNational : FactStatus
  consultedDeptsAndProvinces : FactStatus
  provincialStandardStricterThanBasin : FactStatus
  filedWithStateCouncilEcoDept : FactStatus
  deriving DecidableEq

@[legal_model] structure Art73Result where
  basinQualityStandardValid : FactStatus
  provincialQualityStandardValid : FactStatus
  deriving DecidableEq

/-- 第 73 条：流域水环境质量标准补充或加严（须征求意见）及省级更严地方水环境质量标准报国务院生态环境部门备案。 -/
@[legal_model] def art73WaterEnvQualityStandards : LegalModel (Art73Facts → Art73Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 73 "1"
      "国务院生态环境主管部门制定黄河流域水环境质量标准，对国家水环境质量标准中未作规定的项目，可以作出补充规定；对国家水环境质量标准中已经规定的项目，可以作出更加严格的规定。制定黄河流域水环境质量标准应当征求国务院有关部门和有关省级人民政府的意见。")
    "流域标准须属补充或更严规定并征求有关部门及省级政府意见；省级地方水环境质量标准须严于流域标准并报国务院生态环境部门备案。"
    "均属单向补充或加严授权，不得低于上位水环境质量标准。"
    (fun f =>
      { basinQualityStandardValid :=
          f.isSupplementalOrStricterThanNational.and f.consultedDeptsAndProvinces
        provincialQualityStandardValid :=
          f.provincialStandardStricterThanBasin.and f.filedWithStateCouncilEcoDept })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 73 "2"
        "黄河流域省级人民政府可以制定严于黄河流域水环境质量标准的地方水环境质量标准，报国务院生态环境主管部门备案。")
      "第 73 条第 2 款省级更严水环境质量标准备案"])
    (externalFacts := ["补充/更严属性、征求意见状态及省级标准严于流域标准与备案状态。"])

theorem art73_water_env_quality_standards_iff (f : Art73Facts) :
    ((art73WaterEnvQualityStandards.expected f).basinQualityStandardValid = .established ↔
      f.isSupplementalOrStricterThanNational = .established ∧ f.consultedDeptsAndProvinces = .established) ∧
    ((art73WaterEnvQualityStandards.expected f).basinQualityStandardValid = .negated ↔
      f.isSupplementalOrStricterThanNational = .negated ∨ f.consultedDeptsAndProvinces = .negated) ∧
    ((art73WaterEnvQualityStandards.expected f).provincialQualityStandardValid = .established ↔
      f.provincialStandardStricterThanBasin = .established ∧ f.filedWithStateCouncilEcoDept = .established) ∧
    ((art73WaterEnvQualityStandards.expected f).provincialQualityStandardValid = .negated ↔
      f.provincialStandardStricterThanBasin = .negated ∨ f.filedWithStateCouncilEcoDept = .negated) := by
  simp [art73WaterEnvQualityStandards, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-- 第 74 条第 2 款明列的三项应当制定严于国家标准的地方水污染物排放标准触发情形。 -/
@[legal_model, legal_non_action] inductive Art74StricterTrigger where
  | denseIndustryProminentWaterIssues
  | existingStandardsInsufficientForQuality
  | complexEnvCannotApplyUnifiedStandard
  deriving DecidableEq

@[legal_model] def art74StricterTriggers : LegalModel (List Art74StricterTrigger) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 74 "2"
      "有下列情形之一的，黄河流域省级人民政府应当制定严于国家水污染物排放标准的地方水污染物排放标准，报国务院生态环境主管部门备案：\n（一）产业密集、水环境问题突出；\n（二）现有水污染物排放标准不能满足黄河流域水环境质量要求；\n（三）流域或者区域水环境形势复杂，无法适用统一的水污染物排放标准。")
    "具备三项法定情形之一时，省级人民政府负有强制制定更严地方水污染物排放标准并备案的法定义务（区别于第 73 条第 2 款的“可以”）。"
    "明确区分第 73 条“可以”授权与第 74 条“应当”强制义务。"
    [.denseIndustryProminentWaterIssues, .existingStandardsInsufficientForQuality,
     .complexEnvCannotApplyUnifiedStandard]

@[legal_model] def art74StricterTriggerTerms :
    LegalModel.EnumerationMapping art74StricterTriggers :=
  art74StricterTriggers.mapAtoms
    [("产业密集、水环境问题突出", .denseIndustryProminentWaterIssues),
     ("现有水污染物排放标准不能满足黄河流域水环境质量要求", .existingStandardsInsufficientForQuality),
     ("流域或者区域水环境形势复杂，无法适用统一的水污染物排放标准", .complexEnvCannotApplyUnifiedStandard)]

@[legal_model] structure Art74Facts where
  characteristicNoNationalOrStateRequired : FactStatus
  supplementalStandardIssuedAndFiled : FactStatus
  triggerOccurs : Art74StricterTrigger → FactStatus
  stricterStandardIssuedAndFiled : FactStatus

@[legal_model] structure Art74Result where
  supplementalStandardDutyCompliant : FactStatus
  stricterStandardMandatoryTriggered : FactStatus
  stricterStandardDutyCompliant : FactStatus
  deriving DecidableEq

/-- 第 74 条：特色产业/特有污染物补充排放标准义务，及三项法定情形下强制制定严于国家标准的地方水污染物排放标准并备案义务。 -/
@[legal_model] def art74LocalDischargeStandards : LegalModel (Art74Facts → Art74Result) :=
  LegalModel.literal
    art74StricterTriggers.reading.source
    "无国家标准之特色产业/特有污染物或国家明确要求情形触发补充制定备案义务；具备第 2 款三项情形之一触发强制制定严于国家标准并备案义务。"
    "两款均为“应当”型强制标准制定规范。"
    (fun f =>
      let anyTrig := fsAny (art74StricterTriggers.expected.map f.triggerOccurs)
      { supplementalStandardDutyCompliant :=
          fsImplies f.characteristicNoNationalOrStateRequired f.supplementalStandardIssuedAndFiled
        stricterStandardMandatoryTriggered := anyTrig
        stricterStandardDutyCompliant := fsImplies anyTrig f.stricterStandardIssuedAndFiled })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 74 "1"
        "对没有国家水污染物排放标准的特色产业、特有污染物，以及国家有明确要求的特定水污染源或者水污染物，黄河流域省级人民政府应当补充制定地方水污染物排放标准，报国务院生态环境主管部门备案。")
      "第 74 条第 1 款补充地方水污染物排放标准强制义务"])
    (externalFacts := ["补充标准触发前提、三项加严触发情形及制定备案完成状态。"])

theorem art74_local_discharge_standards_iff (f : Art74Facts) :
    ((art74LocalDischargeStandards.expected f).supplementalStandardDutyCompliant = .established ↔
      f.characteristicNoNationalOrStateRequired = .negated ∨
      f.supplementalStandardIssuedAndFiled = .established) ∧
    ((art74LocalDischargeStandards.expected f).supplementalStandardDutyCompliant = .negated ↔
      f.characteristicNoNationalOrStateRequired = .established ∧
      f.supplementalStandardIssuedAndFiled = .negated) ∧
    ((art74LocalDischargeStandards.expected f).stricterStandardMandatoryTriggered = .established ↔
      f.triggerOccurs .denseIndustryProminentWaterIssues = .established ∨
      f.triggerOccurs .existingStandardsInsufficientForQuality = .established ∨
      f.triggerOccurs .complexEnvCannotApplyUnifiedStandard = .established) ∧
    ((art74LocalDischargeStandards.expected f).stricterStandardMandatoryTriggered = .negated ↔
      f.triggerOccurs .denseIndustryProminentWaterIssues = .negated ∧
      f.triggerOccurs .existingStandardsInsufficientForQuality = .negated ∧
      f.triggerOccurs .complexEnvCannotApplyUnifiedStandard = .negated) ∧
    ((art74LocalDischargeStandards.expected f).stricterStandardDutyCompliant = .established ↔
      (f.triggerOccurs .denseIndustryProminentWaterIssues = .negated ∧
       f.triggerOccurs .existingStandardsInsufficientForQuality = .negated ∧
       f.triggerOccurs .complexEnvCannotApplyUnifiedStandard = .negated) ∨
      f.stricterStandardIssuedAndFiled = .established) ∧
    ((art74LocalDischargeStandards.expected f).stricterStandardDutyCompliant = .negated ↔
      (f.triggerOccurs .denseIndustryProminentWaterIssues = .established ∨
       f.triggerOccurs .existingStandardsInsufficientForQuality = .established ∨
       f.triggerOccurs .complexEnvCannotApplyUnifiedStandard = .established) ∧
      f.stricterStandardIssuedAndFiled = .negated) := by
  simp [art74LocalDischargeStandards, art74StricterTriggers, LegalModel.literal, fsAny,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    fs_implies_eq_established_iff, fs_implies_eq_negated_iff]

/-! ## 第 75–76 条：总量削减达标、排污口审批征询与不达标区民生例外非豁免 -/

@[legal_model] structure Art75Facts where
  provincialTotalCapSet : FactStatus
  waterFunctionZoneNonCompliant : FactStatus
  stricterReductionToMeetDeadlineApplied : FactStatus
  dischargingUnitTakesTotalControlMeasures : FactStatus
  envInfraAndBlackOdorousEliminationDone : FactStatus
  deriving DecidableEq

@[legal_model] structure Art75Result where
  nonCompliantReductionDutyCompliant : FactStatus
  totalControlAndInfraCompliant : FactStatus
  deriving DecidableEq

/-- 第 75 条：重点水污染物排放总量控制指标、不达标水功能区更严格削减限期达标、排污单位总量控制措施及环境基础设施与黑臭水体消除。 -/
@[legal_model] def art75TotalPollutantControlAndInfra : LegalModel (Art75Facts → Art75Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 75 "1"
      "国务院生态环境主管部门根据水环境质量改善目标和水污染防治要求，确定黄河流域各省级行政区域重点水污染物排放总量控制指标。黄河流域水环境质量不达标的水功能区，省级人民政府生态环境主管部门应当实施更加严格的水污染物排放总量削减措施，限期实现水环境质量达标。排放水污染物的企业事业单位应当按照要求，采取水污染物排放总量控制措施。")
    "水功能区水环境质量不达标即触发更严格总量削减与限期达标义务；同时须落实省级总量指标、排污单位总量控制与城乡污水固废设施建设。"
    "完整覆盖第 75 条两款义务。"
    (fun f =>
      { nonCompliantReductionDutyCompliant :=
          fsImplies f.waterFunctionZoneNonCompliant f.stricterReductionToMeetDeadlineApplied
        totalControlAndInfraCompliant := FactStatus.all
          [f.provincialTotalCapSet, f.dischargingUnitTakesTotalControlMeasures,
           f.envInfraAndBlackOdorousEliminationDone] })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 75 "2"
        "黄河流域县级以上地方人民政府应当加强和统筹污水、固体废物收集处理处置等环境基础设施建设，保障设施正常运行，因地制宜推进农村厕所改造、生活垃圾处理和污水治理，消除黑臭水体。")
      "第 75 条第 2 款环境基础设施与黑臭水体消除"])
    (externalFacts := ["总量指标确定、水功能区达标状况、更严削减措施、单位总量控制与环境基础设施落实状态。"])

theorem art75_total_pollutant_control_and_infra_iff (f : Art75Facts) :
    ((art75TotalPollutantControlAndInfra.expected f).nonCompliantReductionDutyCompliant = .established ↔
      f.waterFunctionZoneNonCompliant = .negated ∨
      f.stricterReductionToMeetDeadlineApplied = .established) ∧
    ((art75TotalPollutantControlAndInfra.expected f).nonCompliantReductionDutyCompliant = .negated ↔
      f.waterFunctionZoneNonCompliant = .established ∧
      f.stricterReductionToMeetDeadlineApplied = .negated) ∧
    ((art75TotalPollutantControlAndInfra.expected f).totalControlAndInfraCompliant = .established ↔
      f.provincialTotalCapSet = .established ∧
      f.dischargingUnitTakesTotalControlMeasures = .established ∧
      f.envInfraAndBlackOdorousEliminationDone = .established) ∧
    ((art75TotalPollutantControlAndInfra.expected f).totalControlAndInfraCompliant = .negated ↔
      f.provincialTotalCapSet = .negated ∨
      f.dischargingUnitTakesTotalControlMeasures = .negated ∨
      f.envInfraAndBlackOdorousEliminationDone = .negated) := by
  simp [art75TotalPollutantControlAndInfra, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_implies_eq_established_iff, fs_implies_eq_negated_iff]

@[legal_model] structure Art76Facts where
  newModifiedOrExpandedOutlet : FactStatus
  approvedByCompetentEcoAuthority : FactStatus
  mayAffectFloodSupplyDikeOrRegime : FactStatus
  waterAuthorityOpinionConsulted : FactStatus
  inNonCompliantWaterFunctionZone : FactStatus
  isUrbanRuralSewageOrMajorLivelihoodOutlet : FactStatus
  localOutletInspectionAndClassificationDone : FactStatus
  deriving DecidableEq

@[legal_model] structure Art76Result where
  p1ApprovalAndConsultationCompliant : FactStatus
  p2StrictControlTriggered : FactStatus
  p3InspectionCompliant : FactStatus
  deriving DecidableEq

/-- 第 76 条：河湖排污口新改扩审批与涉防洪供水水行政征询、不达标水功能区排污口严控（城乡污水集中处理等重要民生工程除外）及地方排查整治。 -/
@[legal_model] def art76DischargeOutlets : LegalModel (Art76Facts → Art76Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 76 "1"
      "在黄河流域河道、湖泊新设、改设或者扩大排污口，应当报经有管辖权的生态环境主管部门或者黄河流域生态环境监督管理机构批准。新设、改设或者扩大可能影响防洪、供水、堤防安全、河势稳定的排污口的，审批时应当征求县级以上地方人民政府水行政主管部门或者黄河流域管理机构的意见。")
    "凡新改扩排污口均须经生态环境主管部门或流域生态环境监督管理机构批准，可能影响防洪/供水/堤防/河势时须征求水行政部门或流域管理机构意见；不达标区严控规则单独豁免城乡污水集中处理等重要民生工程排污口，但该豁免不免除第 1 款批准与征询。"
    "精确隔离第 1 款程序要件与第 2 款不达标区实体严控例外。"
    (fun f =>
      let p1Req := f.approvedByCompetentEcoAuthority.and
        (fsImplies f.mayAffectFloodSupplyDikeOrRegime f.waterAuthorityOpinionConsulted)
      { p1ApprovalAndConsultationCompliant := fsImplies f.newModifiedOrExpandedOutlet p1Req
        p2StrictControlTriggered := FactStatus.all
          [f.newModifiedOrExpandedOutlet, f.inNonCompliantWaterFunctionZone,
           f.isUrbanRuralSewageOrMajorLivelihoodOutlet.not]
        p3InspectionCompliant := f.localOutletInspectionAndClassificationDone })
    (supporting :=
      [.related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 76 "2"
          "黄河流域水环境质量不达标的水功能区，除城乡污水集中处理设施等重要民生工程的排污口外，应当严格控制新设、改设或者扩大排污口。")
          "第 76 条第 2 款不达标水功能区排污口严控及重要民生工程例外",
       .related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 76 "3"
          "黄河流域县级以上地方人民政府应当对本行政区域河道、湖泊的排污口组织开展排查整治，明确责任主体，实施分类管理。")
          "第 76 条第 3 款排污口排查整治与分类管理"])
    (externalFacts := ["新改扩属性、生态环境批准、防洪供水影响与水行政征询、水功能区达标性及民生工程性质。"])

theorem art76_discharge_outlets_iff (f : Art76Facts) :
    ((art76DischargeOutlets.expected f).p1ApprovalAndConsultationCompliant = .established ↔
      f.newModifiedOrExpandedOutlet = .negated ∨
      (f.approvedByCompetentEcoAuthority = .established ∧
       (f.mayAffectFloodSupplyDikeOrRegime = .negated ∨
        f.waterAuthorityOpinionConsulted = .established))) ∧
    ((art76DischargeOutlets.expected f).p1ApprovalAndConsultationCompliant = .negated ↔
      f.newModifiedOrExpandedOutlet = .established ∧
      (f.approvedByCompetentEcoAuthority = .negated ∨
       (f.mayAffectFloodSupplyDikeOrRegime = .established ∧
        f.waterAuthorityOpinionConsulted = .negated))) ∧
    ((art76DischargeOutlets.expected f).p2StrictControlTriggered = .established ↔
      f.newModifiedOrExpandedOutlet = .established ∧
      f.inNonCompliantWaterFunctionZone = .established ∧
      f.isUrbanRuralSewageOrMajorLivelihoodOutlet = .negated) ∧
    ((art76DischargeOutlets.expected f).p2StrictControlTriggered = .negated ↔
      f.newModifiedOrExpandedOutlet = .negated ∨
      f.inNonCompliantWaterFunctionZone = .negated ∨
      f.isUrbanRuralSewageOrMajorLivelihoodOutlet = .established) ∧
    ((art76DischargeOutlets.expected f).p3InspectionCompliant = .established ↔
      f.localOutletInspectionAndClassificationDone = .established) ∧
    ((art76DischargeOutlets.expected f).p3InspectionCompliant = .negated ↔
      f.localOutletInspectionAndClassificationDone = .negated) := by
  simp [art76DischargeOutlets, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff,
    fs_implies_eq_established_iff, fs_implies_eq_negated_iff]

/-- **第 76 条跨款非豁免定理**：不达标水功能区内重要民生工程排污口虽不触发第 2 款严控，但未经第 1 款批准或涉防洪供水未征求水行政部门意见时，第 1 款程序合规仍确定为 `.negated`。 -/
theorem art76_livelihood_exception_does_not_waive_p1_approval_and_water_consultation (i : FactStatus) :
    let noApproval : Art76Facts :=
      ⟨.established, .negated, .negated, .established, .established, .established, i⟩
    let noWaterConsult : Art76Facts :=
      ⟨.established, .established, .established, .negated, .established, .established, i⟩
    (art76DischargeOutlets.expected noApproval).p2StrictControlTriggered = .negated ∧
    (art76DischargeOutlets.expected noApproval).p1ApprovalAndConsultationCompliant = .negated ∧
    (art76DischargeOutlets.expected noWaterConsult).p2StrictControlTriggered = .negated ∧
    (art76DischargeOutlets.expected noWaterConsult).p1ApprovalAndConsultationCompliant = .negated := by
  simp [art76DischargeOutlets, LegalModel.literal, FactStatus.all, FactStatus.and,
    FactStatus.not, fsImplies, FactStatus.or]

/-! ## 第 77–81 条：地下水污染防治、非常规气处置、土壤固废联防、新污染物与农业面源污染 -/

@[legal_model] structure Art77Facts where
  riskSurveyAndRemediationDone : FactStatus
  isKeyGroundwaterPollutingUnit : FactStatus
  autoMonitoringInstalled : FactStatus
  networkedWithEcoAuthority : FactStatus
  monitoringOperatingNormally : FactStatus
  deriving DecidableEq

@[legal_model] structure Art77Result where
  groundwaterRiskControlCompliant : FactStatus
  keyUnitAutoMonitoringCompliant : FactStatus
  deriving DecidableEq

/-- 第 77 条：沿河湖地下水重点污染源排查整治，及地下水污染防治重点排污单位自动监测安装联网与正常运行三要件。 -/
@[legal_model] def art77GroundwaterKeyPollutionSources : LegalModel (Art77Facts → Art77Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 77 "2"
      "黄河流域设区的市级以上地方人民政府生态环境主管部门商本级人民政府有关部门，制定并发布地下水污染防治重点排污单位名录。地下水污染防治重点排污单位应当依法安装水污染物排放自动监测设备，与生态环境主管部门的监控设备联网，并保证监测设备正常运行。")
    "列入地下水污染防治重点排污单位名录的单位，须同时满足安装自动监测设备、与生态环境主管部门联网及保证正常运行三要件。"
    "同时覆盖第 1 款沿河湖垃圾填埋场、尾矿库、化工园区等重点源调查评估与整治。"
    (fun f =>
      let monOk := FactStatus.all
        [f.autoMonitoringInstalled, f.networkedWithEcoAuthority, f.monitoringOperatingNormally]
      { groundwaterRiskControlCompliant := f.riskSurveyAndRemediationDone
        keyUnitAutoMonitoringCompliant := fsImplies f.isKeyGroundwaterPollutingUnit monOk })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 77 "1"
        "黄河流域县级以上地方人民政府应当对沿河道、湖泊的垃圾填埋场、加油站、储油库、矿山、尾矿库、危险废物处置场、化工园区和化工项目等地下水重点污染源及周边地下水环境风险隐患组织开展调查评估，采取风险防范和整治措施。")
      "第 77 条第 1 款沿河湖地下水重点污染源风险隐患排查整治"])
    (externalFacts := ["沿河湖隐患排查整治、重点排污单位名录身份及自动监测安装联网正常运行状态。"])

theorem art77_groundwater_key_pollution_sources_iff (f : Art77Facts) :
    ((art77GroundwaterKeyPollutionSources.expected f).groundwaterRiskControlCompliant = .established ↔
      f.riskSurveyAndRemediationDone = .established) ∧
    ((art77GroundwaterKeyPollutionSources.expected f).groundwaterRiskControlCompliant = .negated ↔
      f.riskSurveyAndRemediationDone = .negated) ∧
    ((art77GroundwaterKeyPollutionSources.expected f).keyUnitAutoMonitoringCompliant = .established ↔
      f.isKeyGroundwaterPollutingUnit = .negated ∨
      (f.autoMonitoringInstalled = .established ∧ f.networkedWithEcoAuthority = .established ∧
       f.monitoringOperatingNormally = .established)) ∧
    ((art77GroundwaterKeyPollutionSources.expected f).keyUnitAutoMonitoringCompliant = .negated ↔
      f.isKeyGroundwaterPollutingUnit = .established ∧
      (f.autoMonitoringInstalled = .negated ∨ f.networkedWithEcoAuthority = .negated ∨
       f.monitoringOperatingNormally = .negated)) := by
  simp [art77GroundwaterKeyPollutionSources, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_implies_eq_established_iff, fs_implies_eq_negated_iff]

@[legal_model] structure Art78Facts where
  provincialKeyZonesDelineated : FactStatus
  developsUnconventionalNaturalGas : FactStatus
  fracturingAndProducedWaterTreated : FactStatus
  pollutesSoilOrGroundwater : FactStatus
  deriving DecidableEq

@[legal_model] structure Art78Result where
  keyZoneManagementCompliant : FactStatus
  unconventionalGasDisposalCompliant : FactStatus
  deriving DecidableEq

/-- 第 78 条：省级划定地下水污染防治重点区；开发煤层气、致密气等非常规天然气须处理处置压裂液和采出水且不得污染土壤和地下水。 -/
@[legal_model] def art78GroundwaterKeyZonesAndUnconventionalGas : LegalModel (Art78Facts → Art78Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 78 "2"
      "黄河流域县级以上地方人民政府应当加强油气开采区等地下水污染防治监督管理。在黄河流域开发煤层气、致密气等非常规天然气的，应当对其产生的压裂液、采出水进行处理处置，不得污染土壤和地下水。")
    "开发煤层气、致密气等非常规天然气须同时履行压裂液/采出水处理处置义务且不得造成土壤或地下水污染。"
    "同步涵盖第 1 款省级划定地下水污染防治重点区。"
    (fun f =>
      { keyZoneManagementCompliant := f.provincialKeyZonesDelineated
        unconventionalGasDisposalCompliant :=
          fsImplies f.developsUnconventionalNaturalGas
            (f.fracturingAndProducedWaterTreated.and f.pollutesSoilOrGroundwater.not) })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 78 "1"
        "黄河流域省级人民政府生态环境主管部门应当会同本级人民政府水行政、自然资源等主管部门，根据本行政区域地下水污染防治需要，划定地下水污染防治重点区，明确环境准入、隐患排查、风险管控等管理要求。")
      "第 78 条第 1 款地下水污染防治重点区划定"])
    (externalFacts := ["重点区划定状态、非常规天然气开发属性、压裂液/采出水处理处置及土壤地下水污染事实。"])

theorem art78_groundwater_key_zones_and_unconventional_gas_iff (f : Art78Facts) :
    ((art78GroundwaterKeyZonesAndUnconventionalGas.expected f).keyZoneManagementCompliant = .established ↔
      f.provincialKeyZonesDelineated = .established) ∧
    ((art78GroundwaterKeyZonesAndUnconventionalGas.expected f).keyZoneManagementCompliant = .negated ↔
      f.provincialKeyZonesDelineated = .negated) ∧
    ((art78GroundwaterKeyZonesAndUnconventionalGas.expected f).unconventionalGasDisposalCompliant = .established ↔
      f.developsUnconventionalNaturalGas = .negated ∨
      (f.fracturingAndProducedWaterTreated = .established ∧ f.pollutesSoilOrGroundwater = .negated)) ∧
    ((art78GroundwaterKeyZonesAndUnconventionalGas.expected f).unconventionalGasDisposalCompliant = .negated ↔
      f.developsUnconventionalNaturalGas = .established ∧
      (f.fracturingAndProducedWaterTreated = .negated ∨ f.pollutesSoilOrGroundwater = .established)) := by
  simp [art78GroundwaterKeyZonesAndUnconventionalGas, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff,
    fs_implies_eq_established_iff, fs_implies_eq_negated_iff]

@[legal_model] structure Art79Facts where
  newSoilPollutionPrevented : FactStatus
  classifiedSoilRiskControlAndRepairDone : FactStatus
  illegalSolidWasteJointPreventionActive : FactStatus
  deriving DecidableEq

@[legal_model] structure Art79Result where
  soilAndSolidWasteControlCompliant : FactStatus
  deriving DecidableEq

/-- 第 79 条：土壤生态环境保护（防止新增污染、分类风控修复）及固体废物非法转移倾倒联防联控。 -/
@[legal_model] def art79SoilAndSolidWasteControl : LegalModel (Art79Facts → Art79Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 79 "1"
      "黄河流域县级以上地方人民政府应当加强黄河流域土壤生态环境保护，防止新增土壤污染，因地制宜分类推进土壤污染风险管控与修复。")
    "地方政府须同步落实防止新增土壤污染、分类风控修复及固废非法转移倾倒联防联控。"
    "涵括第 79 条两款地方政府义务。"
    (fun f =>
      { soilAndSolidWasteControlCompliant := FactStatus.all
          [f.newSoilPollutionPrevented, f.classifiedSoilRiskControlAndRepairDone,
           f.illegalSolidWasteJointPreventionActive] })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 79 "2"
        "黄河流域县级以上地方人民政府应当加强黄河流域固体废物污染环境防治，组织开展固体废物非法转移和倾倒的联防联控。")
      "第 79 条第 2 款固体废物非法转移和倾倒联防联控"])
    (externalFacts := ["新增土壤污染防范、分类修复及固废非法转移倾倒联防联控落实状态。"])

theorem art79_soil_and_solid_waste_control_iff (f : Art79Facts) :
    ((art79SoilAndSolidWasteControl.expected f).soilAndSolidWasteControlCompliant = .established ↔
      f.newSoilPollutionPrevented = .established ∧
      f.classifiedSoilRiskControlAndRepairDone = .established ∧
      f.illegalSolidWasteJointPreventionActive = .established) ∧
    ((art79SoilAndSolidWasteControl.expected f).soilAndSolidWasteControlCompliant = .negated ↔
      f.newSoilPollutionPrevented = .negated ∨
      f.classifiedSoilRiskControlAndRepairDone = .negated ∨
      f.illegalSolidWasteJointPreventionActive = .negated) := by
  simp [art79SoilAndSolidWasteControl, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

@[legal_model] structure Art80Facts where
  toxicChemicalsPeriodicallySurveyed : FactStatus
  jointHealthRiskAssessmentAndControlDone : FactStatus
  emergingPollutantsControlled : FactStatus
  deriving DecidableEq

@[legal_model] structure Art80Result where
  toxicAndEmergingPollutantsCompliant : FactStatus
  deriving DecidableEq

/-- 第 80 条：大气/水体/土壤/生物有毒有害化学物质定期调查监测、会同卫生健康部门风险评估管控，及持久性有机污染物等新污染物管控治理。 -/
@[legal_model] def art80ToxicChemicalsAndEmergingPollutants : LegalModel (Art80Facts → Art80Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 80 "1"
      "国务院生态环境主管部门应当在黄河流域定期组织开展大气、水体、土壤、生物中有毒有害化学物质调查监测，并会同国务院卫生健康等主管部门开展黄河流域有毒有害化学物质环境风险评估与管控。")
    "有毒有害化学物质须定期开展四介质调查监测并会同卫生健康等部门评估管控，同步加强持久性有机污染物等新污染物管控治理。"
    "涵括第 80 条两款义务。"
    (fun f =>
      { toxicAndEmergingPollutantsCompliant := FactStatus.all
          [f.toxicChemicalsPeriodicallySurveyed, f.jointHealthRiskAssessmentAndControlDone,
           f.emergingPollutantsControlled] })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 80 "2"
        "国务院生态环境等主管部门和黄河流域县级以上地方人民政府及其有关部门应当加强对持久性有机污染物等新污染物的管控、治理。")
      "第 80 条第 2 款持久性有机污染物等新污染物管控治理"])
    (externalFacts := ["定期调查监测、卫生健康协同风评管控及新污染物治理落实状态。"])

theorem art80_toxic_chemicals_and_emerging_pollutants_iff (f : Art80Facts) :
    ((art80ToxicChemicalsAndEmergingPollutants.expected f).toxicAndEmergingPollutantsCompliant = .established ↔
      f.toxicChemicalsPeriodicallySurveyed = .established ∧
      f.jointHealthRiskAssessmentAndControlDone = .established ∧
      f.emergingPollutantsControlled = .established) ∧
    ((art80ToxicChemicalsAndEmergingPollutants.expected f).toxicAndEmergingPollutantsCompliant = .negated ↔
      f.toxicChemicalsPeriodicallySurveyed = .negated ∨
      f.jointHealthRiskAssessmentAndControlDone = .negated ∨
      f.emergingPollutantsControlled = .negated) := by
  simp [art80ToxicChemicalsAndEmergingPollutants, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

@[legal_model] structure Art81Facts where
  govControlsInputsAndReturnWaterRecycling : FactStatus
  isAgOperator : FactStatus
  scientificInputUseAndWasteDisposal : FactStatus
  strawUtilizedAndBreedingPollutionControlled : FactStatus
  deriving DecidableEq

@[legal_model] structure Art81Result where
  govAgPollutionControlCompliant : FactStatus
  agOperatorDutyCompliant : FactStatus
  deriving DecidableEq

/-- 第 81 条：政府农药化肥总量控制与灌区农田退水循环利用，及农业生产经营者科学用药施肥、包装农膜处置、秸秆综合利用与养殖污染防治。 -/
@[legal_model] def art81AgriculturalPollutionControl : LegalModel (Art81Facts → Art81Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 81 "2"
      "黄河流域农业生产经营者应当科学合理使用农药、化肥、兽药等农业投入品，科学处理、处置农业投入品包装废弃物、农用薄膜等农业废弃物，综合利用农作物秸秆，加强畜禽、水产养殖污染防治。")
    "农业生产经营者须同步履行科学合理使用投入品与废弃物处置、秸秆综合利用及畜禽水产养殖污染防治义务；地方政府负总量控制与农田退水循环利用监管职责。"
    "区分第 1 款政府监管指导义务与第 2 款农业生产经营者法定义务。"
    (fun f =>
      { govAgPollutionControlCompliant := f.govControlsInputsAndReturnWaterRecycling
        agOperatorDutyCompliant :=
          fsImplies f.isAgOperator
            (f.scientificInputUseAndWasteDisposal.and f.strawUtilizedAndBreedingPollutionControlled) })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 81 "1"
        "黄河流域县级以上地方人民政府及其有关部门应当加强农药、化肥等农业投入品使用总量控制、使用指导和技术服务，推广病虫害绿色防控等先进适用技术，实施灌区农田退水循环利用，加强对农业污染源的监测预警。")
      "第 81 条第 1 款农业投入品总量控制与农田退水循环利用"])
    (externalFacts := ["政府农业面源治理落实状态、农业生产经营者身份及四项经营者义务履行状态。"])

theorem art81_agricultural_pollution_control_iff (f : Art81Facts) :
    ((art81AgriculturalPollutionControl.expected f).govAgPollutionControlCompliant = .established ↔
      f.govControlsInputsAndReturnWaterRecycling = .established) ∧
    ((art81AgriculturalPollutionControl.expected f).govAgPollutionControlCompliant = .negated ↔
      f.govControlsInputsAndReturnWaterRecycling = .negated) ∧
    ((art81AgriculturalPollutionControl.expected f).agOperatorDutyCompliant = .established ↔
      f.isAgOperator = .negated ∨
      (f.scientificInputUseAndWasteDisposal = .established ∧
       f.strawUtilizedAndBreedingPollutionControlled = .established)) ∧
    ((art81AgriculturalPollutionControl.expected f).agOperatorDutyCompliant = .negated ↔
      f.isAgOperator = .established ∧
      (f.scientificInputUseAndWasteDisposal = .negated ∨
       f.strawUtilizedAndBreedingPollutionControlled = .negated)) := by
  simp [art81AgriculturalPollutionControl, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_implies_eq_established_iff, fs_implies_eq_negated_iff]

end CnLaw.Semantics.Ecology.YellowRiverProtectionDisjoint.PollutionPrevention
