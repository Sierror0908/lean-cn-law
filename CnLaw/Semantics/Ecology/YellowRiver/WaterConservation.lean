import CnLaw.Semantics.Ecology.YellowRiver.Common
import CnLaw.Semantics.Ecology.YellowRiver.GeneralAndGovernance

/-!
# 《中华人民共和国黄河保护法》第四章 水资源节约集约利用（未认领 9 条）

本模块形式化《中华人民共和国黄河保护法》（`cn_07_022`，2023 年 4 月 1 日施行）
第四章水资源节约集约利用全部 9 条未认领条文：第 45、47、48、52、53、56、57、58、59 条
（第 46、49、50、51、54、55 条沿用 `main` 既有 `WaterControl` 与 `Irrigation` 模块，
本模块不重复建模或登记）。

核心建模内容与跨条法学发现：
1. **用水顺位与水资源统一调度**（第 45、47 条）：优先满足城乡居民生活用水、保障基本生态用水、统筹生产用水；
   总量控制、断面流量控制、分级管理、分级负责及动态调整；
2. **两级地下水总量与水位控制指标**（第 48 条）：省级总量指标由中央确定，市县总量与水位指标经省政府批准后
   报国务院水行政主管部门或者黄河流域管理机构备案；
3. **强制性用水定额、在线计量规模阈值与跨条地域扩张不对称**（第 52–53 条）：
   - 精确整数比较 `used ≤ quota` vs `used > quota`（超定额触发限期节水技术改造义务）；
   - 精确整数比较 `intake ≥ scale`（达到取水规模以上含本数，触发安装合格在线计量设施并联网传输义务）；
   - **跨条地域范围不对称证明**（`art2_art52_art53_external_water_supply_zone_asymmetry`）：
     位于九省区集水区域以外但属于“其他黄河供水区相关县级行政区域”的用水/取水单位，虽不落入第 2 条第 2 款
     “黄河流域”法定定义，仍受第 52 条第 3 款强制用水定额与第 53 条第 2 款在线计量义务约束；
4. **分类水价、水效标识、两级饮用水水源地、跨流域调水双区统筹及非常规水优先利用**（第 56–59 条）。
-/

namespace CnLaw.Semantics.Ecology.YellowRiverProtectionDisjoint.WaterConservation

open CnLaw CnLaw.Organization CnLaw.LegalModel
open CnLaw.Semantics.Ecology.YellowRiverProtectionDisjoint
open CnLaw.Semantics.Ecology.YellowRiverProtectionDisjoint.GeneralAndGovernance

/-! ## 第 45 条：水资源利用顺位（先生活、保生态、统筹生产） -/

@[legal_model] structure Art45Facts where
  urbanRuralDomesticPrioritized : FactStatus
  basicEcologicalWaterGuaranteed : FactStatus
  productionWaterCoordinated : FactStatus
  savingAndIntensiveUseApplied : FactStatus
  deriving DecidableEq

@[legal_model] structure Art45Result where
  allocationPriorityCompliant : FactStatus
  deriving DecidableEq

/-- 第 45 条：节水优先、优先满足城乡居民生活用水、保障基本生态用水、统筹生产用水。 -/
@[legal_model] def art45WaterAllocationPriority : LegalModel (Art45Facts → Art45Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 45 "1"
      "黄河流域水资源利用，应当坚持节水优先、统筹兼顾、集约使用、精打细算，优先满足城乡居民生活用水，保障基本生态用水，统筹生产用水。")
    "流域水资源利用须同时落实节水集约、优先满足城乡居民生活用水、保障基本生态用水与统筹生产用水。"
    "法定用水顺位总原则，具体指标分配见第 46、49 条。"
    (fun f =>
      { allocationPriorityCompliant := FactStatus.all
          [f.urbanRuralDomesticPrioritized, f.basicEcologicalWaterGuaranteed,
           f.productionWaterCoordinated, f.savingAndIntensiveUseApplied] })
    (externalFacts := ["生活优先、基本生态保障、生产统筹与节水集约落实状态。"])

theorem art45_water_allocation_priority_iff (f : Art45Facts) :
    ((art45WaterAllocationPriority.expected f).allocationPriorityCompliant = .established ↔
      f.urbanRuralDomesticPrioritized = .established ∧
      f.basicEcologicalWaterGuaranteed = .established ∧
      f.productionWaterCoordinated = .established ∧
      f.savingAndIntensiveUseApplied = .established) ∧
    ((art45WaterAllocationPriority.expected f).allocationPriorityCompliant = .negated ↔
      f.urbanRuralDomesticPrioritized = .negated ∨
      f.basicEcologicalWaterGuaranteed = .negated ∨
      f.productionWaterCoordinated = .negated ∨
      f.savingAndIntensiveUseApplied = .negated) := by
  simp [art45WaterAllocationPriority, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 47 条：水资源统一调度四原则与动态调整 -/

@[legal_model] structure Art47Facts where
  totalVolumeControlled : FactStatus
  sectionFlowControlled : FactStatus
  tieredManagementAndResponsibility : FactStatus
  dynamicallyAdjustedByWaterConditions : FactStatus
  stateCouncilWaterDeptSupervises : FactStatus
  deriving DecidableEq

@[legal_model] structure Art47Result where
  unifiedWaterDispatchCompliant : FactStatus
  deriving DecidableEq

/-- 第 47 条：国家实行黄河流域水资源统一调度，遵循总量控制、断面流量控制、分级管理、分级负责原则并动态调整。 -/
@[legal_model] def art47UnifiedWaterDispatch : LegalModel (Art47Facts → Art47Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 47 "1"
      "国家对黄河流域水资源实行统一调度，遵循总量控制、断面流量控制、分级管理、分级负责的原则，根据水情变化进行动态调整。")
    "流域水资源统一调度须同时落实四项法定原则、水情动态调整及国务院水行政主管部门组织实施与监督管理。"
    "配套行政法规《黄河水量调度条例》具体计划审批程序不在此混入。"
    (fun f =>
      { unifiedWaterDispatchCompliant := FactStatus.all
          [f.totalVolumeControlled, f.sectionFlowControlled,
           f.tieredManagementAndResponsibility, f.dynamicallyAdjustedByWaterConditions,
           f.stateCouncilWaterDeptSupervises] })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 47 "2"
        "国务院水行政主管部门依法组织黄河流域水资源统一调度的实施和监督管理。")
      "第 47 条第 2 款国务院水行政主管部门统一调度监管职责"])
    (externalFacts := ["四项原则、动态调整及国务院水行政部门组织监管落实状态。"])

theorem art47_unified_water_dispatch_iff (f : Art47Facts) :
    ((art47UnifiedWaterDispatch.expected f).unifiedWaterDispatchCompliant = .established ↔
      f.totalVolumeControlled = .established ∧ f.sectionFlowControlled = .established ∧
      f.tieredManagementAndResponsibility = .established ∧
      f.dynamicallyAdjustedByWaterConditions = .established ∧
      f.stateCouncilWaterDeptSupervises = .established) ∧
    ((art47UnifiedWaterDispatch.expected f).unifiedWaterDispatchCompliant = .negated ↔
      f.totalVolumeControlled = .negated ∨ f.sectionFlowControlled = .negated ∨
      f.tieredManagementAndResponsibility = .negated ∨
      f.dynamicallyAdjustedByWaterConditions = .negated ∨
      f.stateCouncilWaterDeptSupervises = .negated) := by
  simp [art47UnifiedWaterDispatch, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 48 条：两级地下水取水总量与水位控制指标 -/

@[legal_model] structure Art48Facts where
  provincialCapJointlySetByCentralDepts : FactStatus
  subProvincialCapAndLevelDrafted : FactStatus
  approvedByProvincialGov : FactStatus
  filedWithStateCouncilWaterDept : FactStatus
  filedWithBasinWaterAuthority : FactStatus
  deriving DecidableEq

@[legal_model] structure Art48Result where
  provincialGroundwaterCapCompliant : FactStatus
  municipalCountyIndicatorsCompliant : FactStatus
  deriving DecidableEq

/-- 第 48 条：国务院水行政会同自然资源部门定省级地下水总量指标；省级水行政会同有关部门定市县总量和水位指标，经省政府批准报国务院水行政部门或者流域管理机构备案。 -/
@[legal_model] def art48GroundwaterControlIndicators : LegalModel (Art48Facts → Art48Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 48 "2"
      "黄河流域省级人民政府水行政主管部门应当会同本级人民政府有关部门，根据本行政区域地下水取水总量控制指标，制定设区的市、县级行政区域地下水取水总量控制指标和地下水水位控制指标，经省级人民政府批准后，报国务院水行政主管部门或者黄河流域管理机构备案。")
    "市县级地下水总量与水位控制指标须经省级政府批准，并择一报国务院水行政主管部门或黄河流域管理机构备案。"
    "本款备案路径为“或者”（择一即可），区别于第 37 条第 1 款双备案与第 43 条第 2 款单一报国务院水行政部门备案。"
    (fun f =>
      { provincialGroundwaterCapCompliant := f.provincialCapJointlySetByCentralDepts
        municipalCountyIndicatorsCompliant := FactStatus.all
          [f.subProvincialCapAndLevelDrafted, f.approvedByProvincialGov,
           f.filedWithStateCouncilWaterDept.or f.filedWithBasinWaterAuthority] })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 48 "1"
        "国务院水行政主管部门应当会同国务院自然资源主管部门制定黄河流域省级行政区域地下水取水总量控制指标。")
      "第 48 条第 1 款省级地下水取水总量控制指标制定"])
    (externalFacts := ["中央省级总量指标制定、市县双指标制定、省级批准及两备选机关备案情况。"])

theorem art48_groundwater_control_indicators_iff (f : Art48Facts) :
    ((art48GroundwaterControlIndicators.expected f).provincialGroundwaterCapCompliant = .established ↔
      f.provincialCapJointlySetByCentralDepts = .established) ∧
    ((art48GroundwaterControlIndicators.expected f).provincialGroundwaterCapCompliant = .negated ↔
      f.provincialCapJointlySetByCentralDepts = .negated) ∧
    ((art48GroundwaterControlIndicators.expected f).municipalCountyIndicatorsCompliant = .established ↔
      f.subProvincialCapAndLevelDrafted = .established ∧
      f.approvedByProvincialGov = .established ∧
      (f.filedWithStateCouncilWaterDept = .established ∨ f.filedWithBasinWaterAuthority = .established)) ∧
    ((art48GroundwaterControlIndicators.expected f).municipalCountyIndicatorsCompliant = .negated ↔
      f.subProvincialCapAndLevelDrafted = .negated ∨
      f.approvedByProvincialGov = .negated ∨
      (f.filedWithStateCouncilWaterDept = .negated ∧ f.filedWithBasinWaterAuthority = .negated)) := by
  simp [art48GroundwaterControlIndicators, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-! ## 第 52 条：强制性用水定额与超定额限期节水技术改造（含供水区地域扩张） -/

@[legal_model] structure Art52Facts where
  inYellowRiverBasin : FactStatus
  inOtherYellowRiverSupplyZoneCounty : FactStatus
  /-- 同口径整数 `(实际用水量, 适用强制性用水定额)`；`none` 表示尚未核定。 -/
  usageAndMandatoryQuota : Option (Nat × Nat)
  techRetrofitCompletedOnTime : FactStatus
  /-- 第 1 款：国家制定强制性用水定额是否已依法征求各方意见并按《标准化法》执行。 -/
  nationalQuotaConsultedAllParties : FactStatus
  /-- 第 2 款：国家用水定额是否已就该项目作出规定（`.established` 为已有国标须检验更严，`.negated` 为国标未作规定可补充制定）。 -/
  nationalQuotaSpecifiedForItem : FactStatus
  /-- 第 2 款：省级政府是否按照深度节水控水要求制定地方用水定额。 -/
  provincialDeepConservationBasis : FactStatus
  /-- 第 2 款：已有国家用水定额时，地方定额是否严格严于国家用水定额。 -/
  localQuotaStricterThanNational : FactStatus
  deriving DecidableEq

@[legal_model] structure Art52Result where
  coveredByMandatoryQuotaZone : FactStatus
  exceedsMandatoryQuota : FactStatus
  techRetrofitDutyTriggered : FactStatus
  /-- 第 3 款超定额后限期节水技术改造补救义务的履行状态（仅评价是否未超额或已按期完成技改补救，不将补救完成解读为从未超额；第 114 条区分超额与逾期未改）。 -/
  techRetrofitRemedyCompliant : FactStatus
  /-- 第 1 款国家强制性用水定额制定程序（征求意见与《标准化法》执行）合规状态，独立于第 2 款地方定额授权。 -/
  nationalQuotaProcedureCompliant : FactStatus
  /-- 第 2 款省级地方用水定额授权状态（国家未规定时依深度节水控水要求即可补充制定，已有国标时须严格严于国家定额，不系于第 1 款国家征询状态）。 -/
  localQuotaAuthorized : FactStatus
  deriving DecidableEq

/-- 第 52 条：分立建模第 1 款国家强制性用水定额制定程序、第 2 款省级更严或补充地方定额授权，以及第 3 款流域及流域外其他黄河供水区县级区域用水单位超定额限期节水技术改造义务。 -/
@[legal_model] def art52MandatoryWaterQuota : LegalModel (Art52Facts → Art52Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 52 "3"
      "黄河流域以及黄河流经省、自治区其他黄河供水区相关县级行政区域的用水单位，应当严格执行强制性用水定额；超过强制性用水定额的，应当限期实施节水技术改造。")
    "本款适用地域显式扩及流域外黄河流经省区其他黄河供水区相关县级行政区域；用水量严格大于强制性定额（`quota < used`）即触发限期节水技术改造义务，恰好等于定额不触发超定额改造；第 1 款国家定额制定程序与第 2 款省级收严/补缺地方定额授权分立评价。"
    "`techRetrofitRemedyCompliant` 仅刻画超定额限期技改补救履行，不将按期技改等同于从未超额；逾期未实施改造的罚则见社区在途 PR 所涉第 114 条，此处不重复建模罚则。"
    (fun f =>
      let inZone := f.inYellowRiverBasin.or f.inOtherYellowRiverSupplyZoneCounty
      let exceeds := gtPairNatStatus f.usageAndMandatoryQuota
      let trig := inZone.and exceeds
      let localSubstantive := fsImplies f.nationalQuotaSpecifiedForItem f.localQuotaStricterThanNational
      { coveredByMandatoryQuotaZone := inZone
        exceedsMandatoryQuota := exceeds
        techRetrofitDutyTriggered := trig
        techRetrofitRemedyCompliant := fsImplies trig f.techRetrofitCompletedOnTime
        nationalQuotaProcedureCompliant := f.nationalQuotaConsultedAllParties
        localQuotaAuthorized := f.provincialDeepConservationBasis.and localSubstantive })
    (supporting :=
      [.related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 52 "1"
          "国家在黄河流域实行强制性用水定额管理制度。国务院水行政、标准化主管部门应当会同国务院发展改革部门组织制定黄河流域高耗水工业和服务业强制性用水定额。制定强制性用水定额应当征求国务院有关部门、黄河流域省级人民政府、企业事业单位和社会公众等方面的意见，并依照《中华人民共和国标准化法》的有关规定执行。")
          "第 52 条第 1 款国家强制性用水定额制定程序",
       .related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 52 "2"
          "黄河流域省级人民政府按照深度节水控水要求，可以制定严于国家用水定额的地方用水定额；国家用水定额未作规定的，可以补充制定地方用水定额。")
          "第 52 条第 2 款地方更严或补充用水定额授权"])
    (externalFacts := ["所在区域属流域或供水区、同口径实际用水量与强制定额、限期改造履行状态、第 1 款国家定额征询程序状态、国家是否已有该项定额、省级深度节水控水要求及地方定额是否严于国标。"])

theorem art52_mandatory_water_quota_iff (f : Art52Facts) :
    ((art52MandatoryWaterQuota.expected f).coveredByMandatoryQuotaZone = .established ↔
      f.inYellowRiverBasin = .established ∨ f.inOtherYellowRiverSupplyZoneCounty = .established) ∧
    ((art52MandatoryWaterQuota.expected f).coveredByMandatoryQuotaZone = .negated ↔
      f.inYellowRiverBasin = .negated ∧ f.inOtherYellowRiverSupplyZoneCounty = .negated) ∧
    ((art52MandatoryWaterQuota.expected f).exceedsMandatoryQuota = .established ↔
      ∃ u q, f.usageAndMandatoryQuota = some (u, q) ∧ q < u) ∧
    ((art52MandatoryWaterQuota.expected f).exceedsMandatoryQuota = .negated ↔
      ∃ u q, f.usageAndMandatoryQuota = some (u, q) ∧ u ≤ q) ∧
    ((art52MandatoryWaterQuota.expected f).techRetrofitDutyTriggered = .established ↔
      (f.inYellowRiverBasin = .established ∨ f.inOtherYellowRiverSupplyZoneCounty = .established) ∧
      ∃ u q, f.usageAndMandatoryQuota = some (u, q) ∧ q < u) ∧
    ((art52MandatoryWaterQuota.expected f).techRetrofitDutyTriggered = .negated ↔
      (f.inYellowRiverBasin = .negated ∧ f.inOtherYellowRiverSupplyZoneCounty = .negated) ∨
      ∃ u q, f.usageAndMandatoryQuota = some (u, q) ∧ u ≤ q) ∧
    ((art52MandatoryWaterQuota.expected f).techRetrofitRemedyCompliant = .established ↔
      (f.inYellowRiverBasin = .negated ∧ f.inOtherYellowRiverSupplyZoneCounty = .negated) ∨
      (∃ u q, f.usageAndMandatoryQuota = some (u, q) ∧ u ≤ q) ∨
      f.techRetrofitCompletedOnTime = .established) ∧
    ((art52MandatoryWaterQuota.expected f).techRetrofitRemedyCompliant = .negated ↔
      (f.inYellowRiverBasin = .established ∨ f.inOtherYellowRiverSupplyZoneCounty = .established) ∧
      (∃ u q, f.usageAndMandatoryQuota = some (u, q) ∧ q < u) ∧
      f.techRetrofitCompletedOnTime = .negated) ∧
    ((art52MandatoryWaterQuota.expected f).nationalQuotaProcedureCompliant = .established ↔
      f.nationalQuotaConsultedAllParties = .established) ∧
    ((art52MandatoryWaterQuota.expected f).nationalQuotaProcedureCompliant = .negated ↔
      f.nationalQuotaConsultedAllParties = .negated) ∧
    ((art52MandatoryWaterQuota.expected f).localQuotaAuthorized = .established ↔
      f.provincialDeepConservationBasis = .established ∧
      (f.nationalQuotaSpecifiedForItem = .negated ∨ f.localQuotaStricterThanNational = .established)) ∧
    ((art52MandatoryWaterQuota.expected f).localQuotaAuthorized = .negated ↔
      f.provincialDeepConservationBasis = .negated ∨
      (f.nationalQuotaSpecifiedForItem = .established ∧ f.localQuotaStricterThanNational = .negated)) := by
  simp [art52MandatoryWaterQuota, LegalModel.literal, gtPairNatStatus_spec,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    fs_implies_eq_established_iff, fs_implies_eq_negated_iff, and_assoc, or_assoc]

/-- 第 52 条第 1、2 款主体程序隔离定理：对任意第 1 款国家定额征询状态 `n`，省级在国家未作规定时依深度节水控水要求补充制定地方定额的授权恒成立；
在国家已有定额时，地方定额授权恒取决于是否严格严于国标，不随国家征询状态 `n` 改变。 -/
theorem art52_local_quota_independent_of_national_consultation
    (b s t n stricter : FactStatus) (u : Option (Nat × Nat)) :
    (art52MandatoryWaterQuota.expected ⟨b, s, u, t, n, .negated, .established, stricter⟩).localQuotaAuthorized = .established ∧
    (art52MandatoryWaterQuota.expected ⟨b, s, u, t, n, .established, .established, stricter⟩).localQuotaAuthorized = stricter := by
  cases stricter <;>
    simp [art52MandatoryWaterQuota, LegalModel.literal, fsImplies, FactStatus.not, FactStatus.or, FactStatus.and]

/-- 第 52 条第 3 款精确边界定理：恰好等于定额 `q` 不触发改造，超出 1 个单位 `q + 1` 即触发限期节水技术改造。 -/
theorem art52_quota_exact_edges (q : Nat) (t n ns p l : FactStatus) :
    (art52MandatoryWaterQuota.expected ⟨.established, .negated, some (q, q), t, n, ns, p, l⟩).techRetrofitDutyTriggered = .negated ∧
    (art52MandatoryWaterQuota.expected ⟨.established, .negated, some (q + 1, q), t, n, ns, p, l⟩).techRetrofitDutyTriggered = .established := by
  have h1 : ¬ q < q := by omega
  have h2 : q < q + 1 := by omega
  simp [art52MandatoryWaterQuota, LegalModel.literal, gtPairNatStatus, h1, h2,
    FactStatus.ofBool, FactStatus.or, FactStatus.and]

/-! ## 第 53 条：核定取水量符合定额与取水规模以上在线计量联网传输义务 -/

@[legal_model] structure Art53Facts where
  inYellowRiverBasin : FactStatus
  inOtherYellowRiverSupplyZoneCounty : FactStatus
  verifiedVolumeMeetsQuota : FactStatus
  /-- 同口径整数 `(取水量, 取水规模标准)`；`none` 表示尚未核定。 -/
  intakeAndScaleThreshold : Option (Nat × Nat)
  qualifiedMeterInstalled : FactStatus
  meterOperatingNormally : FactStatus
  dataTransmittedToAuthority : FactStatus
  deriving DecidableEq

@[legal_model] structure Art53Result where
  volumeVerificationCompliant : FactStatus
  onlineMeteringRequired : FactStatus
  onlineMeteringCompliant : FactStatus
  deriving DecidableEq

/-- 第 53 条：水行政主管部门与流域管理机构核定取水量须符合用水定额；达到取水规模以上（含本数）单位须安装合格在线计量设施、保证正常运行并联网传输数据。 -/
@[legal_model] def art53QuotaVerificationAndOnlineMetering : LegalModel (Art53Facts → Art53Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 53 "2"
      "黄河流域以及黄河流经省、自治区其他黄河供水区相关县级行政区域取水量达到取水规模以上的单位，应当安装合格的在线计量设施，保证设施正常运行，并将计量数据传输至有管理权限的水行政主管部门或者黄河流域管理机构。取水规模标准由国务院水行政主管部门制定。")
    "流域及流域外其他黄河供水区县级区域内取水量达到或超过取水规模标准（`scale ≤ intake`）的单位，须同时履行安装合格设施、正常运行与联网传输三项义务。"
    "未安装或运行不正常的罚则见社区在途 PR 所涉第 115 条，此处不重复建模罚则。"
    (fun f =>
      let inZone := f.inYellowRiverBasin.or f.inOtherYellowRiverSupplyZoneCounty
      let reachesScale := gePairNatStatus f.intakeAndScaleThreshold
      let req := inZone.and reachesScale
      let meterOk := FactStatus.all
        [f.qualifiedMeterInstalled, f.meterOperatingNormally, f.dataTransmittedToAuthority]
      { volumeVerificationCompliant := fsImplies inZone f.verifiedVolumeMeetsQuota
        onlineMeteringRequired := req
        onlineMeteringCompliant := fsImplies req meterOk })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 53 "1"
        "黄河流域以及黄河流经省、自治区其他黄河供水区相关县级行政区域的县级以上地方人民政府水行政主管部门和黄河流域管理机构核定取水单位的取水量，应当符合用水定额的要求。")
      "第 53 条第 1 款核定取水量符合用水定额"])
    (externalFacts := ["区域属性、核定取水量定额符合性、同口径取水量与规模标准、在线计量安装运行及传输状态。"])

theorem art53_quota_verification_and_online_metering_iff (f : Art53Facts) :
    ((art53QuotaVerificationAndOnlineMetering.expected f).volumeVerificationCompliant = .established ↔
      (f.inYellowRiverBasin = .negated ∧ f.inOtherYellowRiverSupplyZoneCounty = .negated) ∨
      f.verifiedVolumeMeetsQuota = .established) ∧
    ((art53QuotaVerificationAndOnlineMetering.expected f).volumeVerificationCompliant = .negated ↔
      (f.inYellowRiverBasin = .established ∨ f.inOtherYellowRiverSupplyZoneCounty = .established) ∧
      f.verifiedVolumeMeetsQuota = .negated) ∧
    ((art53QuotaVerificationAndOnlineMetering.expected f).onlineMeteringRequired = .established ↔
      (f.inYellowRiverBasin = .established ∨ f.inOtherYellowRiverSupplyZoneCounty = .established) ∧
      ∃ a s, f.intakeAndScaleThreshold = some (a, s) ∧ s ≤ a) ∧
    ((art53QuotaVerificationAndOnlineMetering.expected f).onlineMeteringRequired = .negated ↔
      (f.inYellowRiverBasin = .negated ∧ f.inOtherYellowRiverSupplyZoneCounty = .negated) ∨
      ∃ a s, f.intakeAndScaleThreshold = some (a, s) ∧ a < s) ∧
    ((art53QuotaVerificationAndOnlineMetering.expected f).onlineMeteringCompliant = .established ↔
      (f.inYellowRiverBasin = .negated ∧ f.inOtherYellowRiverSupplyZoneCounty = .negated) ∨
      (∃ a s, f.intakeAndScaleThreshold = some (a, s) ∧ a < s) ∨
      (f.qualifiedMeterInstalled = .established ∧ f.meterOperatingNormally = .established ∧
       f.dataTransmittedToAuthority = .established)) ∧
    ((art53QuotaVerificationAndOnlineMetering.expected f).onlineMeteringCompliant = .negated ↔
      (f.inYellowRiverBasin = .established ∨ f.inOtherYellowRiverSupplyZoneCounty = .established) ∧
      (∃ a s, f.intakeAndScaleThreshold = some (a, s) ∧ s ≤ a) ∧
      (f.qualifiedMeterInstalled = .negated ∨ f.meterOperatingNormally = .negated ∨
       f.dataTransmittedToAuthority = .negated)) := by
  simp [art53QuotaVerificationAndOnlineMetering, LegalModel.literal, FactStatus.all,
    gePairNatStatus_spec, FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    fs_implies_eq_established_iff, fs_implies_eq_negated_iff, and_assoc, or_assoc]

/-- 第 53 条第 2 款精确边界定理：“达到取水规模以上”含本数——`s - 1` 不触发，`s` 及 `s + 1` 均触发在线计量义务。 -/
theorem art53_scale_threshold_exact_edges (s : Nat) (v i o d : FactStatus) :
    (art53QuotaVerificationAndOnlineMetering.expected ⟨.established, .negated, v, some (s, s + 1), i, o, d⟩).onlineMeteringRequired = .negated ∧
    (art53QuotaVerificationAndOnlineMetering.expected ⟨.established, .negated, v, some (s, s), i, o, d⟩).onlineMeteringRequired = .established ∧
    (art53QuotaVerificationAndOnlineMetering.expected ⟨.established, .negated, v, some (s + 1, s), i, o, d⟩).onlineMeteringRequired = .established := by
  have h1 : ¬ s + 1 ≤ s := by omega
  have h3 : s ≤ s + 1 := by omega
  simp [art53QuotaVerificationAndOnlineMetering, LegalModel.literal, gePairNatStatus,
    h1, h3, FactStatus.ofBool, FactStatus.or, FactStatus.and]

/-- **跨条地域范围不对称定理（第 2 条第 2 款 vs 第 52 条第 3 款、第 53 条第 2 款）**：
位于黄河九省区非集水区域但属“其他黄河供水区相关县级行政区域”的用水/取水单位，不落入第 2 条第 2 款
“黄河流域”法定地理定义（`withinYellowRiverBasin = .negated`），却仍受第 52 条第 3 款超定额强制改造与
第 53 条第 2 款达到规模在线计量义务约束。 -/
theorem art2_art52_art53_external_water_supply_zone_asymmetry
    (p : YellowRiverProvince) (q s : Nat) :
    (art2ScopeAndFallback.expected
      { province := some p, inCatchmentCounty := .negated,
        isEcoProtectionOrQualityActivity := .established,
        thisLawHasSpecificProvision := .established }).withinYellowRiverBasin = .negated ∧
    (art52MandatoryWaterQuota.expected
      { inYellowRiverBasin := .negated, inOtherYellowRiverSupplyZoneCounty := .established,
        usageAndMandatoryQuota := some (q + 1, q), techRetrofitCompletedOnTime := .negated,
        nationalQuotaConsultedAllParties := .established,
        nationalQuotaSpecifiedForItem := .established,
        provincialDeepConservationBasis := .established,
        localQuotaStricterThanNational := .established }).techRetrofitDutyTriggered = .established ∧
    (art53QuotaVerificationAndOnlineMetering.expected
      { inYellowRiverBasin := .negated, inOtherYellowRiverSupplyZoneCounty := .established,
        verifiedVolumeMeetsQuota := .established, intakeAndScaleThreshold := some (s, s),
        qualifiedMeterInstalled := .negated, meterOperatingNormally := .negated,
        dataTransmittedToAuthority := .negated }).onlineMeteringRequired = .established := by
  have hmem : p ∈ art2BasinProvinces.expected := by cases p <;> decide
  have hq : q < q + 1 := by omega
  simp [art2ScopeAndFallback, art52MandatoryWaterQuota, art53QuotaVerificationAndOnlineMetering,
    LegalModel.literal, hmem, hq, gtPairNatStatus, gePairNatStatus,
    FactStatus.ofBool, FactStatus.and, FactStatus.or]

/-! ## 第 56 条：分类水价体系与水效标识限期淘汰 -/

/-- 第 56 条第 1 款明列的四类分类水价对象。 -/
@[legal_model, legal_non_action] inductive WaterPricingCategory where
  | urbanOrQualifiedRuralDomestic
  | highWaterIndustryOrService
  | nonResidentialOverQuota
  | agriculturalWater
  deriving DecidableEq

@[legal_model] def art56PricingCategories : LegalModel (List WaterPricingCategory) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 56 "1"
      "国家在黄河流域建立促进节约用水的水价体系。城镇居民生活用水和具备条件的农村居民生活用水实行阶梯水价，高耗水工业和服务业水价实行高额累进加价，非居民用水水价实行超定额累进加价，推进农业水价综合改革。")
    "第 56 条第 1 款按四类用水主体配置差异化水价制度：居民阶梯水价、高耗水工服高额累进加价、非居民超定额累进加价与农业水价综合改革。"
    "农村居民生活用水适用阶梯水价以“具备条件”为法定限定。"
    [.urbanOrQualifiedRuralDomestic, .highWaterIndustryOrService,
     .nonResidentialOverQuota, .agriculturalWater]

@[legal_model] def art56PricingCategoryTerms : LegalModel.EnumerationMapping art56PricingCategories :=
  art56PricingCategories.mapAtoms
    [("城镇居民生活用水和具备条件的农村居民生活用水", .urbanOrQualifiedRuralDomestic),
     ("高耗水工业和服务业水价", .highWaterIndustryOrService),
     ("非居民用水水价", .nonResidentialOverQuota),
     ("农业水价综合改革", .agriculturalWater)]

@[legal_model] structure Art56Facts where
  category : Option WaterPricingCategory
  applicablePricingMechanismApplied : FactStatus
  isHighSavingPotentialProduct : FactStatus
  /-- 第 2 款：用水产品是否同时满足“使用面广”要件（与节水潜力大合取触发水效标识管理）。 -/
  isWidelyUsedProduct : FactStatus
  waterEfficiencyLabelApplied : FactStatus
  isLowWaterEfficiencyProduct : FactStatus
  phasedOutWithinDeadline : FactStatus
  deriving DecidableEq

@[legal_model] structure Art56Result where
  waterPricingCompliant : FactStatus
  waterEfficiencyLabelingCompliant : FactStatus
  lowEfficiencyPhaseOutCompliant : FactStatus
  deriving DecidableEq

/-- 第 56 条：分类水价体系落实及节水潜力大且使用面广用水产品的水效标识管理、低水效产品限期淘汰。 -/
@[legal_model] def art56WaterPricingAndEfficiencyLabel : LegalModel (Art56Facts → Art56Result) :=
  LegalModel.literal
    art56PricingCategories.reading.source
    "各类用水主体须按对应分类水价机制计价；同时满足节水潜力大且使用面广的用水产品须实施水效标识管理（仅潜力大而不广用者不触发标识违反，广用性未知且未标识保持待核）；低水效等级产品须限期淘汰。"
    "具体加价幅度由价格主管与水行政部门按权限制定。"
    (fun f =>
      let pricingOk := match f.category with
        | none => .undetermined
        | some _ => f.applicablePricingMechanismApplied
      let labelingScope := f.isHighSavingPotentialProduct.and f.isWidelyUsedProduct
      { waterPricingCompliant := pricingOk
        waterEfficiencyLabelingCompliant :=
          fsImplies labelingScope f.waterEfficiencyLabelApplied
        lowEfficiencyPhaseOutCompliant :=
          fsImplies f.isLowWaterEfficiencyProduct f.phasedOutWithinDeadline })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 56 "2"
        "国家在黄河流域对节水潜力大、使用面广的用水产品实行水效标识管理，限期淘汰水效等级较低的用水产品，培育合同节水等节水市场。")
      "第 56 条第 2 款水效标识管理与低水效产品限期淘汰"])
    (externalFacts := ["用水分类及对应水价执行状态、产品节水潜力大与使用面广两项事实及水效标识状态、低水效产品淘汰执行状态。"])

theorem art56_water_pricing_and_efficiency_label_iff (f : Art56Facts) :
    ((art56WaterPricingAndEfficiencyLabel.expected f).waterPricingCompliant = .established ↔
      f.category.isSome = true ∧ f.applicablePricingMechanismApplied = .established) ∧
    ((art56WaterPricingAndEfficiencyLabel.expected f).waterPricingCompliant = .negated ↔
      f.category.isSome = true ∧ f.applicablePricingMechanismApplied = .negated) ∧
    ((art56WaterPricingAndEfficiencyLabel.expected f).waterEfficiencyLabelingCompliant = .established ↔
      f.isHighSavingPotentialProduct = .negated ∨ f.isWidelyUsedProduct = .negated ∨
      f.waterEfficiencyLabelApplied = .established) ∧
    ((art56WaterPricingAndEfficiencyLabel.expected f).waterEfficiencyLabelingCompliant = .negated ↔
      f.isHighSavingPotentialProduct = .established ∧ f.isWidelyUsedProduct = .established ∧
      f.waterEfficiencyLabelApplied = .negated) ∧
    ((art56WaterPricingAndEfficiencyLabel.expected f).lowEfficiencyPhaseOutCompliant = .established ↔
      f.isLowWaterEfficiencyProduct = .negated ∨ f.phasedOutWithinDeadline = .established) ∧
    ((art56WaterPricingAndEfficiencyLabel.expected f).lowEfficiencyPhaseOutCompliant = .negated ↔
      f.isLowWaterEfficiencyProduct = .established ∧ f.phasedOutWithinDeadline = .negated) := by
  cases hc : f.category with
  | none =>
    simp [art56WaterPricingAndEfficiencyLabel, LegalModel.literal, hc,
      FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
      fs_implies_eq_established_iff, fs_implies_eq_negated_iff, and_assoc, or_assoc]
  | some c =>
    simp [art56WaterPricingAndEfficiencyLabel, LegalModel.literal, hc,
      FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
      fs_implies_eq_established_iff, fs_implies_eq_negated_iff, and_assoc, or_assoc]

/-! ## 第 57–59 条：两级饮用水水源保护、跨流域调水双区统筹与非常规水优先利用 -/

@[legal_model] structure Art57Facts where
  isMajorDrinkingWaterSource : FactStatus
  listedByCompetentAuthority : FactStatus
  protectionZoneDelineatedByProvince : FactStatus
  intakeLayoutAndEmergencySourceBuilt : FactStatus
  deriving DecidableEq

@[legal_model] structure Art57Result where
  drinkingWaterSourceCompliant : FactStatus
  deriving DecidableEq

/-- 第 57 条：两级饮用水水源地名录制定、省级划定饮用水水源保护区及取水口合理布局与应急备用水源建设。 -/
@[legal_model] def art57DrinkingWaterSources : LegalModel (Art57Facts → Art57Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 57 "1"
      "国务院水行政主管部门应当会同国务院有关部门制定黄河流域重要饮用水水源地名录。黄河流域省级人民政府水行政主管部门应当会同本级人民政府有关部门制定本行政区域的其他饮用水水源地名录。")
    "重要与一般饮用水水源地分别由中央与省级水行政部门会同有关部门列明，由省级政府划定保护区，并由县级以上地方政府完善取水口布局与应急备用水源。"
    "同步涵盖第 1 款两级名录与第 2 款保护区及应急备用水源。"
    (fun f =>
      { drinkingWaterSourceCompliant := FactStatus.all
          [f.isMajorDrinkingWaterSource.or f.isMajorDrinkingWaterSource.not,
           f.listedByCompetentAuthority, f.protectionZoneDelineatedByProvince,
           f.intakeLayoutAndEmergencySourceBuilt] })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 57 "2"
        "黄河流域省级人民政府组织划定饮用水水源保护区，加强饮用水水源保护，保障饮用水安全。黄河流域县级以上地方人民政府及其有关部门应当合理布局饮用水水源取水口，加强饮用水应急水源、备用水源建设。")
      "第 57 条第 2 款饮用水水源保护区与应急备用水源建设"])
    (externalFacts := ["是否属重要水源地（定名录权限）、入录情况、保护区划定与应急备用水源建设状态。"])

theorem art57_drinking_water_sources_iff (f : Art57Facts) :
    ((art57DrinkingWaterSources.expected f).drinkingWaterSourceCompliant = .established ↔
      (f.isMajorDrinkingWaterSource = .established ∨ f.isMajorDrinkingWaterSource = .negated) ∧
      f.listedByCompetentAuthority = .established ∧
      f.protectionZoneDelineatedByProvince = .established ∧
      f.intakeLayoutAndEmergencySourceBuilt = .established) ∧
    ((art57DrinkingWaterSources.expected f).drinkingWaterSourceCompliant = .negated ↔
      f.listedByCompetentAuthority = .negated ∨
      f.protectionZoneDelineatedByProvince = .negated ∨
      f.intakeLayoutAndEmergencySourceBuilt = .negated) := by
  cases hm : f.isMajorDrinkingWaterSource <;>
    simp [art57DrinkingWaterSources, LegalModel.literal, hm, FactStatus.all,
      FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
      FactStatus.or, FactStatus.not]

@[legal_model] structure Art58Facts where
  donorSupplyAndEcoSecurityCoordinated : FactStatus
  recipientSupplyAndEcoSecurityCoordinated : FactStatus
  scientificallyDemonstratedAndPlanned : FactStatus
  regionalAllocationProjectsImplemented : FactStatus
  deriving DecidableEq

@[legal_model] structure Art58Result where
  interBasinTransferCompliant : FactStatus
  regionalAllocationCompliant : FactStatus
  deriving DecidableEq

/-- 第 58 条：跨流域调水和重大水源工程统筹调出区和调入区供水安全与生态安全，及地方区域水资源配置工程建设。 -/
@[legal_model] def art58InterBasinWaterTransfer : LegalModel (Art58Facts → Art58Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 58 "1"
      "国家综合考虑黄河流域水资源条件、经济社会发展需要和生态环境保护要求，统筹调出区和调入区供水安全和生态安全，科学论证、规划和建设跨流域调水和重大水源工程，加快构建国家水网，优化水资源配置，提高水资源承载能力。")
    "跨流域调水与重大水源工程须同时统筹调出区和调入区的供水安全与生态安全，并经科学论证和规划建设。"
    "单独保障调入区而忽视调出区安全即不符合本款统筹要件。"
    (fun f =>
      { interBasinTransferCompliant := FactStatus.all
          [f.donorSupplyAndEcoSecurityCoordinated, f.recipientSupplyAndEcoSecurityCoordinated,
           f.scientificallyDemonstratedAndPlanned]
        regionalAllocationCompliant := f.regionalAllocationProjectsImplemented })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 58 "2"
        "黄河流域县级以上地方人民政府应当组织实施区域水资源配置工程建设，提高城乡供水保障程度。")
      "第 58 条第 2 款区域水资源配置工程建设"])
    (externalFacts := ["调出区与调入区双安全统筹状态、科学论证规划状态及地方配置工程建设情况。"])

theorem art58_inter_basin_water_transfer_iff (f : Art58Facts) :
    ((art58InterBasinWaterTransfer.expected f).interBasinTransferCompliant = .established ↔
      f.donorSupplyAndEcoSecurityCoordinated = .established ∧
      f.recipientSupplyAndEcoSecurityCoordinated = .established ∧
      f.scientificallyDemonstratedAndPlanned = .established) ∧
    ((art58InterBasinWaterTransfer.expected f).interBasinTransferCompliant = .negated ↔
      f.donorSupplyAndEcoSecurityCoordinated = .negated ∨
      f.recipientSupplyAndEcoSecurityCoordinated = .negated ∨
      f.scientificallyDemonstratedAndPlanned = .negated) ∧
    ((art58InterBasinWaterTransfer.expected f).regionalAllocationCompliant = .established ↔
      f.regionalAllocationProjectsImplemented = .established) ∧
    ((art58InterBasinWaterTransfer.expected f).regionalAllocationCompliant = .negated ↔
      f.regionalAllocationProjectsImplemented = .negated) := by
  simp [art58InterBasinWaterTransfer, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

@[legal_model] structure Art59Facts where
  sewageResourceUtilizationPromoted : FactStatus
  unconventionalWaterInUnifiedAllocation : FactStatus
  isLandscapingIndustryOrConstructionUse : FactStatus
  qualifiedReclaimedWaterAvailable : FactStatus
  prioritizesQualifiedReclaimedWater : FactStatus
  deriving DecidableEq

@[legal_model] structure Art59Result where
  unconventionalWaterAllocationCompliant : FactStatus
  reclaimedWaterPriorityTriggered : FactStatus
  reclaimedWaterPriorityCompliant : FactStatus
  deriving DecidableEq

/-- 第 59 条：污水资源化利用、非常规水纳入统一配置，以及景观绿化、工业生产、建筑施工用水优先使用符合要求的再生水。 -/
@[legal_model] def art59UnconventionalAndReclaimedWater : LegalModel (Art59Facts → Art59Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 59 "2"
      "黄河流域县级以上地方人民政府应当将再生水、雨水、苦咸水、矿井水等非常规水纳入水资源统一配置，提高非常规水利用比例。景观绿化、工业生产、建筑施工等用水，应当优先使用符合要求的再生水。")
    "非常规水须纳入统一配置；属景观绿化、工业生产或建筑施工等用水且存在符合要求的再生水时，触发优先使用义务。"
    "优先使用再生水以再生水“符合要求”为法定前提。"
    (fun f =>
      let trig := f.isLandscapingIndustryOrConstructionUse.and f.qualifiedReclaimedWaterAvailable
      { unconventionalWaterAllocationCompliant :=
          f.sewageResourceUtilizationPromoted.and f.unconventionalWaterInUnifiedAllocation
        reclaimedWaterPriorityTriggered := trig
        reclaimedWaterPriorityCompliant := fsImplies trig f.prioritizesQualifiedReclaimedWater })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 59 "1"
        "黄河流域县级以上地方人民政府应当推进污水资源化利用，国家对相关设施建设予以支持。")
      "第 59 条第 1 款推进污水资源化利用"])
    (externalFacts := ["污水资源化推进、非常规水统一配置、用水用途类别及合格再生水可用与优先使用状态。"])

theorem art59_unconventional_and_reclaimed_water_iff (f : Art59Facts) :
    ((art59UnconventionalAndReclaimedWater.expected f).unconventionalWaterAllocationCompliant = .established ↔
      f.sewageResourceUtilizationPromoted = .established ∧
      f.unconventionalWaterInUnifiedAllocation = .established) ∧
    ((art59UnconventionalAndReclaimedWater.expected f).unconventionalWaterAllocationCompliant = .negated ↔
      f.sewageResourceUtilizationPromoted = .negated ∨
      f.unconventionalWaterInUnifiedAllocation = .negated) ∧
    ((art59UnconventionalAndReclaimedWater.expected f).reclaimedWaterPriorityTriggered = .established ↔
      f.isLandscapingIndustryOrConstructionUse = .established ∧
      f.qualifiedReclaimedWaterAvailable = .established) ∧
    ((art59UnconventionalAndReclaimedWater.expected f).reclaimedWaterPriorityTriggered = .negated ↔
      f.isLandscapingIndustryOrConstructionUse = .negated ∨
      f.qualifiedReclaimedWaterAvailable = .negated) ∧
    ((art59UnconventionalAndReclaimedWater.expected f).reclaimedWaterPriorityCompliant = .established ↔
      f.isLandscapingIndustryOrConstructionUse = .negated ∨
      f.qualifiedReclaimedWaterAvailable = .negated ∨
      f.prioritizesQualifiedReclaimedWater = .established) ∧
    ((art59UnconventionalAndReclaimedWater.expected f).reclaimedWaterPriorityCompliant = .negated ↔
      f.isLandscapingIndustryOrConstructionUse = .established ∧
      f.qualifiedReclaimedWaterAvailable = .established ∧
      f.prioritizesQualifiedReclaimedWater = .negated) := by
  simp [art59UnconventionalAndReclaimedWater, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_implies_eq_established_iff, fs_implies_eq_negated_iff, and_assoc, or_assoc]

end CnLaw.Semantics.Ecology.YellowRiverProtectionDisjoint.WaterConservation
