import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation

/-!
# 中华人民共和国水法（2016-07-02 修正）——水资源配置和节约使用（第44至52、54、55条）

法源与版本：采用 2016 年 7 月 2 日修正施行文本（全国法律目录 `cn_07_007`）。
注：第53条第1款已由既有模块 `CnLaw.Semantics.Ecology.Water.Facilities` 覆盖，本模块不重复其模型。
本模块覆盖第五章其余全部 11 条：
- 第44条：全国/跨省与地方水中长期供求规划分级制订审批及编制原则；
- 第45条：流域水量分配方案与旱情紧急水量调度预案分级制订批准、强制执行及边界河流项目批准；
- 第46条：年度水量分配方案与调度计划统一调度、地方服从及重要江河湖泊纳入国家年度计划；
- 第47条：总量控制与定额管理结合、省级行业用水定额审核公布备案及地方年度用水计划；
- 第48条：直接取用水资源的取水许可与水资源费义务、家庭生活及零星畜禽饮用少量取水除外，
  以及与第7条农村集体水塘水库除外之跨条衔接分歧证明；
- 第49条：计量用水、按批准计划用水及超定额累进加价精确整数比较；
- 第50–52、54条：农业节水防渗、工业循环用水与淘汰名录限期停止义务、城市节水器具与再生水、改善城乡饮用水条件；
- 第55条：水工程供水水费缴纳、四项定价原则及省级以上价格与水行政部门定价权限。

共同口径：水量与限额均以同口径非负整数表示，避免浮点误差；三值事实沿用 `FactStatus`。
-/

namespace CnLaw.Semantics.Ecology.WaterLaw.AllocationAndConservation
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值逻辑析取成立的通用等价式，不承载法条判断"]
private theorem or_est (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定成立的通用等价式，不承载法条判断"]
private theorem not_est (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-! ## 第44条：水中长期供求规划分级审批 -/

/-- 第44条第1款区分的两级水中长期供求规划。 -/
@[legal_model, legal_non_action] inductive SupplyDemandPlanTier where
  | nationalOrCrossProvincial
  | localCountyOrAbove
  deriving DecidableEq, Repr

@[legal_model] def art44PlanTiers : LegalModel (List SupplyDemandPlanTier) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 44) "1"
        "国务院发展计划主管部门和国务院水行政主管部门负责全国水资源的宏观调配。全国的和跨省、自治区、直辖市的水中长期供求规划，由国务院水行政主管部门会同有关部门制订，经国务院发展计划主管部门审查批准后执行。地方的水中长期供求规划，由县级以上地方人民政府水行政主管部门会同同级有关部门依据上一级水中长期供求规划和本地区的实际情况制订，经本级人民政府发展计划主管部门审查批准后执行。"
     methods := [.literal]
     conclusion := "水中长期供求规划区分全国/跨省与县级以上地方两级，分别由对应水行政部门会同有关部门制订并经同级发展计划主管部门审查批准。"
     scopeNote := "条文沿用「发展计划主管部门」称谓，现行机构对应关系属外部核定事实。"
     externalFacts := ["规划层级、是否依据上位规划（地方级）及制订与审查批准状态。"] },
   [.nationalOrCrossProvincial, .localCountyOrAbove]⟩

@[legal_model] def art44PlanTierTerms : LegalModel.EnumerationMapping art44PlanTiers :=
  { entries := [("全国的和跨省、自治区、直辖市的水中长期供求规划", [.nationalOrCrossProvincial]),
                ("地方的水中长期供求规划", [.localCountyOrAbove])] }

@[legal_model] def art44SupplyDemandPlan :
    LegalModel (Option SupplyDemandPlanTier → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art44PlanTiers.reading.source
     supporting := [⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 44) "2"
                       "水中长期供求规划应当依据水的供求现状、国民经济和社会发展规划、流域规划、区域规划，按照水资源供需协调、综合平衡、保护生态、厉行节约、合理开源的原则制定。",
                     .relatedProvision, "第44条第2款规定水中长期供求规划编制依据与五项原则。"⟩]
     methods := [.literal]
     conclusion := "地方水中长期供求规划须额外依据上一级规划与本地区实际，两级规划均须符合第2款依据原则并经对应发展计划主管部门审查批准。"
     scopeNote := "层级未明时保持未定。"
     externalFacts := ["层级、水行政部门会同制订、依据上一级规划、符合第2款原则及发展计划部门审查批准。"] },
   fun tier draftedByWater followsSuperiorPlan followsPrinciples approvedByPlanDept =>
     match tier with
     | some .nationalOrCrossProvincial =>
         FactStatus.all [draftedByWater, followsPrinciples, approvedByPlanDept]
     | some .localCountyOrAbove =>
         FactStatus.all [draftedByWater, followsSuperiorPlan, followsPrinciples, approvedByPlanDept]
     | none => .undetermined⟩

theorem art44_local_plan_requires_superior_plan (d s p a : FactStatus) :
    art44SupplyDemandPlan.expected (some .localCountyOrAbove) d s p a = .established ↔
      d = .established ∧ s = .established ∧ p = .established ∧ a = .established := by
  simp [art44SupplyDemandPlan, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 第44条全称分派等式：锁定全国/跨省、地方县级以上及层级未明三类分支的精确三态输出。 -/
theorem art44_supply_demand_plan_eq (d s p a : FactStatus) :
    art44SupplyDemandPlan.expected (some .nationalOrCrossProvincial) d s p a =
      FactStatus.all [d, p, a] ∧
    art44SupplyDemandPlan.expected (some .localCountyOrAbove) d s p a =
      FactStatus.all [d, s, p, a] ∧
    art44SupplyDemandPlan.expected none d s p a = .undetermined :=
  ⟨rfl, rfl, rfl⟩

/-! ## 第45、46条：流域水量分配方案、旱情调度预案、边界河流项目与年度调度 -/

@[legal_model] structure Art45AllocationFacts where
  isCrossProvincial : FactStatus
  draftedByBasinWithProvinces : FactStatus
  approvedByStateCouncilOrAuth : FactStatus
  draftedByCommonSuperiorWaterWithLocals : FactStatus
  approvedByCommonSuperiorGov : FactStatus
  onBoundaryRiver : FactStatus
  conformsToAllocationPlan : FactStatus
  boundaryProjectApprovedBySuperiorOrBasin : FactStatus
  deriving DecidableEq, Repr

/-- 返回 `(水量分配方案/旱情预案批准合规, 边界河流开发利用项目合规)`。 -/
@[legal_model] def art45AllocationAndBoundary :
    LegalModel (Art45AllocationFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 45) "2"
        "跨省、自治区、直辖市的水量分配方案和旱情紧急情况下的水量调度预案，由流域管理机构商有关省、自治区、直辖市人民政府制订，报国务院或者其授权的部门批准后执行。其他跨行政区域的水量分配方案和旱情紧急情况下的水量调度预案，由共同的上一级人民政府水行政主管部门商有关地方人民政府制订，报本级人民政府批准后执行。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 45) "1"
                       "调蓄径流和分配水量，应当依据流域规划和水中长期供求规划，以流域为单元制定水量分配方案。",
                     .relatedProvision, "第45条第1款确立以流域为单元制定水量分配方案。"⟩,
                    ⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 45) "3"
                       "水量分配方案和旱情紧急情况下的水量调度预案经批准后，有关地方人民政府必须执行。",
                     .relatedProvision, "第45条第3款规定批准后有关地方政府必须执行。"⟩,
                    ⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 45) "4"
                       "在不同行政区域之间的边界河流上建设水资源开发、利用项目，应当符合该流域经批准的水量分配方案，由有关县级以上地方人民政府报共同的上一级人民政府水行政主管部门或者有关流域管理机构批准。",
                     .relatedProvision, "第45条第4款规定边界河流开发利用项目的方案相符性与共同上级/流域批准。"⟩]
     conclusion := "跨省方案预案由流域机构商省级政府制订并报国务院或其授权部门批准；省内跨区方案预案由共同上级水行政部门商地方政府制订并报本级政府批准；边界河流项目须符合流域分配方案并报共同上级水行政部门或流域机构批准。"
     scopeNote := "拒不执行批准后的水量分配方案与调度预案衔接第75条第（一）项。"
     externalFacts := ["是否跨省、制订与批准路径、是否位于边界河流、方案相符性与边界项目批准。"] },
   fun f =>
     let planOk := match f.isCrossProvincial with
       | .established => f.draftedByBasinWithProvinces.and f.approvedByStateCouncilOrAuth
       | .negated => f.draftedByCommonSuperiorWaterWithLocals.and f.approvedByCommonSuperiorGov
       | .undetermined => .undetermined
     let boundaryOk := f.onBoundaryRiver.not.or
       (f.conformsToAllocationPlan.and f.boundaryProjectApprovedBySuperiorOrBasin)
     (planOk, boundaryOk)⟩

theorem art45_boundary_project_iff (f : Art45AllocationFacts) :
    (art45AllocationAndBoundary.expected f).2 = .established ↔
      f.onBoundaryRiver = .negated ∨
      (f.conformsToAllocationPlan = .established ∧
       f.boundaryProjectApprovedBySuperiorOrBasin = .established) := by
  simp only [art45AllocationAndBoundary, or_est, not_est, FactStatus.and_eq_established_iff]

/-- 第45条双分量全称等式：独立锁定第2款水量分配/旱情预案路径分派及第4款边界河流项目合规分量。 -/
theorem art45_allocation_plan_eq (f : Art45AllocationFacts) :
    (art45AllocationAndBoundary.expected f).1 =
      (match f.isCrossProvincial with
       | .established => f.draftedByBasinWithProvinces.and f.approvedByStateCouncilOrAuth
       | .negated => f.draftedByCommonSuperiorWaterWithLocals.and f.approvedByCommonSuperiorGov
       | .undetermined => .undetermined) ∧
    (art45AllocationAndBoundary.expected f).2 =
      f.onBoundaryRiver.not.or
        (f.conformsToAllocationPlan.and f.boundaryProjectApprovedBySuperiorOrBasin) :=
  ⟨rfl, rfl⟩

@[legal_model] def art46AnnualDispatch :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 46) "1"
        "县级以上地方人民政府水行政主管部门或者流域管理机构应当根据批准的水量分配方案和年度预测来水量，制定年度水量分配方案和调度计划，实施水量统一调度；有关地方人民政府必须服从。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 46) "2"
                       "国家确定的重要江河、湖泊的年度水量分配方案，应当纳入国家的国民经济和社会发展年度计划。",
                     .relatedProvision, "第46条第2款规定国家确定重要江河湖泊年度水量分配方案纳入国家年度计划。"⟩]
     conclusion := "年度水量分配方案和调度计划须依据批准的水量分配方案和年度预测来水量制定，地方政府必须服从统一调度；重要江河湖泊年度方案须纳入国家年度计划。"
     scopeNote := "拒不服从水量统一调度衔接第75条第（二）项。"
     externalFacts := ["是否依据分配方案与年度预测来水量、地方是否服从统一调度、是否国家重要江河湖泊及是否纳入国家年度计划。"] },
   fun basedOnPlanAndForecast localObeys isImportantBasin includedInNationalPlan =>
     (basedOnPlanAndForecast.and localObeys,
      isImportantBasin.not.or includedInNationalPlan)⟩

theorem art46_dispatch_iff (b o i n : FactStatus) :
    ((art46AnnualDispatch.expected b o i n).1 = .established ↔
      b = .established ∧ o = .established) ∧
    ((art46AnnualDispatch.expected b o i n).2 = .established ↔
      i = .negated ∨ n = .established) := by
  simp [art46AnnualDispatch, FactStatus.and_eq_established_iff, or_est, not_est]

/-! ## 第47条：用水总量控制与定额管理 -/

@[legal_model] structure Art47QuotaFacts where
  draftedByProvincialSectorDept : FactStatus
  approvedByProvincialWaterAndQualityDepts : FactStatus
  publishedByProvincialGov : FactStatus
  filedWithNationalWaterAndQualityDepts : FactStatus
  annualPlanJointlyDrafted : FactStatus
  annualUsage : Option (Nat × Nat)
  deriving DecidableEq, Repr

/-- 返回 `(第2款省级行业定额程序合规, 第3款年度用水总量控制合规)`。 -/
@[legal_model] def art47TotalAndQuotaControl :
    LegalModel (Art47QuotaFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 47) "2"
        "省、自治区、直辖市人民政府有关行业主管部门应当制订本行政区域内行业用水定额，报同级水行政主管部门和质量监督检验行政主管部门审核同意后，由省、自治区、直辖市人民政府公布，并报国务院水行政主管部门和国务院质量监督检验行政主管部门备案。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 47) "1"
                       "国家对用水实行总量控制和定额管理相结合的制度。",
                     .relatedProvision, "第47条第1款确立总量控制和定额管理相结合制度。"⟩,
                    ⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 47) "3"
                       "县级以上地方人民政府发展计划主管部门会同同级水行政主管部门，根据用水定额、经济技术条件以及水量分配方案确定的可供本行政区域使用的水量，制定年度用水计划，对本行政区域内的年度用水实行总量控制。",
                     .relatedProvision, "第47条第3款规定年度用水计划与总量控制。"⟩]
     conclusion := "省级行业用水定额须经制订、同级水行政与质监部门审核同意、省级政府公布并报国务院两部门备案；地方年度用水须在联合制定的总量控制指标以内（含等于上限）。"
     scopeNote := "年度实际用水量与控制指标缺失时保留未定；质量监督检验部门现行机构承继属外部核定事实。"
     externalFacts := ["定额四环节履行情况、年度用水计划联合制定及同口径实际用水量与控制指标。"] },
   fun f =>
     let quotaOk := FactStatus.all
       [f.draftedByProvincialSectorDept, f.approvedByProvincialWaterAndQualityDepts,
        f.publishedByProvincialGov, f.filedWithNationalWaterAndQualityDepts]
     let withinCap := match f.annualUsage with
       | some (used, cap) => FactStatus.ofBool (decide (used ≤ cap))
       | none => .undetermined
     (quotaOk, f.annualPlanJointlyDrafted.and withinCap)⟩

theorem art47_total_control_edges (k : Nat) :
    (art47TotalAndQuotaControl.expected ⟨.established, .established, .established, .established,
      .established, some (k, k)⟩).2 = .established ∧
    (art47TotalAndQuotaControl.expected ⟨.established, .established, .established, .established,
      .established, some (k + 1, k)⟩).2 = .negated ∧
    (art47TotalAndQuotaControl.expected ⟨.established, .established, .established, .established,
      .established, none⟩).2 = .undetermined := by
  have h2 : ¬ (k + 1 ≤ k) := by omega
  simp [art47TotalAndQuotaControl, h2, FactStatus.ofBool, FactStatus.and]

/-- 第47条双分量全称等式：同时锁定第2款省级行业定额四环节程序合规与第3款年度用水总量控制精确比较。 -/
theorem art47_total_and_quota_eq (f : Art47QuotaFacts) :
    (art47TotalAndQuotaControl.expected f).1 =
      FactStatus.all
        [f.draftedByProvincialSectorDept, f.approvedByProvincialWaterAndQualityDepts,
         f.publishedByProvincialGov, f.filedWithNationalWaterAndQualityDepts] ∧
    (art47TotalAndQuotaControl.expected f).2 =
      f.annualPlanJointlyDrafted.and
        (match f.annualUsage with
         | some (used, cap) => FactStatus.ofBool (decide (used ≤ cap))
         | none => .undetermined) :=
  ⟨rfl, rfl⟩

/-! ## 第48条：直接取水许可、水资源费及与第7条除外的跨条衔接 -/

/-- 第48条第1款明列的三类直接取水水源。 -/
@[legal_model, legal_non_action] inductive DirectWaterSource where
  | river
  | lake
  | groundwater
  deriving DecidableEq, Repr

@[legal_model] def art48DirectSources : LegalModel (List DirectWaterSource) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 48) "1"
        "直接从江河、湖泊或者地下取用水资源的单位和个人，应当按照国家取水许可制度和水资源有偿使用制度的规定，向水行政主管部门或者流域管理机构申请领取取水许可证，并缴纳水资源费，取得取水权。但是，家庭生活和零星散养、圈养畜禽饮用等少量取水的除外。"
     methods := [.literal]
     conclusion := "直接取水对象涵盖江河、湖泊与地下水三类自然水源。"
     scopeNote := "使用水工程供应的水依第55条缴纳水费，不直接落入本条。"
     externalFacts := ["取水水源是否属江河、湖泊或地下水。"] },
   [.river, .lake, .groundwater]⟩

@[legal_model] def art48DirectSourceTerms : LegalModel.EnumerationMapping art48DirectSources :=
  { entries := [("江河", [.river]), ("湖泊", [.lake]), ("地下", [.groundwater])] }

@[legal_model] structure Art48WithdrawalFacts where
  directFromSource : DirectWaterSource → FactStatus
  householdOrSmallLivestockMinorUse : FactStatus
  /-- 第7条但书要件：农村集体经济组织及其成员使用本集体水塘、水库中的水。 -/
  art7CollectivePondReservoirUse : FactStatus
  hasWithdrawalPermit : FactStatus
  paidWaterResourceFee : FactStatus

/-- `includeArt7Exemption = false` 仅按第48条第1款自身但书判断；`true` 体系合并第7条农村集体水塘水库但书。
返回 `(须申领许可证并缴水资源费, 合法取得取水权或免证合规)`。 -/
@[legal_model] def art48WithdrawalPermit :
    LegalModel (Bool → Art48WithdrawalFacts → FactStatus × FactStatus) :=
  ⟨{ source := art48DirectSources.reading.source
     supporting := [⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 48) "2"
                       "实施取水许可制度和征收管理水资源费的具体办法，由国务院规定。",
                     .relatedProvision, "第48条第2款授权国务院规定实施办法。"⟩,
                    ⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 7) "1"
                       "国家对水资源依法实行取水许可制度和有偿使用制度。但是，农村集体经济组织及其成员使用本集体经济组织的水塘、水库中的水的除外。国务院水行政主管部门负责全国取水许可制度和水资源有偿使用制度的组织实施。",
                     .relatedProvision, "第7条另设农村集体水塘水库用水除外，第48条未明文重复。"⟩]
     methods := [.literal, .systematic]
     conclusion := "直接从江河湖泊地下取水原则上须申领取水许可证并缴纳水资源费；家庭生活和零星散养圈养畜禽饮用等少量取水除外。体系解释尚须并计第7条农村集体水塘水库除外。"
     scopeNote := "通过布尔参数与对应候选解释对照孤立适用第48条与体系合并第7条两种口径，供衔接第69条处罚审查；两读法产生分歧以农村集体河道拦蓄水库被认定属直接江河取水为外部前提（若属独立塘库且三类直接自然水源均否，两读法不分歧），相关认定待法学复核。"
     externalFacts := ["直接取水水源、是否属少量生活畜禽饮用、是否属第7条集体水塘水库用水、持证及缴费状态。"] },
   fun includeArt7 f =>
     let direct := ((f.directFromSource .river).or (f.directFromSource .lake)).or
       (f.directFromSource .groundwater)
     let exempt := if includeArt7 then
       f.householdOrSmallLivestockMinorUse.or f.art7CollectivePondReservoirUse
     else f.householdOrSmallLivestockMinorUse
     let requiresPermit := direct.and exempt.not
     let compliant := requiresPermit.not.or (f.hasWithdrawalPermit.and f.paidWaterResourceFee)
     (requiresPermit, compliant)⟩

@[legal_model] def art48ExemptionCandidate :
    LegalModel (Bool → Interpretation.Candidate Art48WithdrawalFacts) :=
  ⟨{ source := art48DirectSources.reading.source
     supporting := art48WithdrawalPermit.reading.supporting
     methods := [.literal, .systematic]
     conclusion := "对照仅按第48条第1款自身但书与体系并入第7条农村集体水塘水库但书两项候选解释。"
     scopeNote := "均标记 unverified，交由法学复核；分歧见证以河道拦蓄水库被认定属直接江河取水为外部前提，且须结合《取水许可和水资源费征收管理条例》第4条第（一）项综合判断。" },
   fun includeArt7 => {
     id := if includeArt7 then "water-art48-with-art7-exemption" else "water-art48-isolated-literal"
     provisionId := "cn_07_007#art48.1"
     methods := if includeArt7 then [.systematic] else [.literal]
     basis := {
       kind := .statutoryText
       sourceTitle := if includeArt7 then "《中华人民共和国水法》第7条、第48条第1款体系并读（2016-07-02修正文本）"
                      else "《中华人民共和国水法》第48条第1款孤立字面读法（2016-07-02修正文本）"
       scopeNote := "农村集体河道拦蓄水库取水在满足直接江河取水假设下的许可义务衔接"
     }
     status := .unverified
     applies := fun f =>
       f.directFromSource .river = .established ∨
       f.directFromSource .lake = .established ∨
       f.directFromSource .groundwater = .established
     holds := fun f => (art48WithdrawalPermit.expected includeArt7 f).1 = .established }⟩

/-- 第7条与第48条但书未互引：在外部认定农村集体河道拦蓄水库属直接江河取水前提下，
农村集体成员从该水库取水灌溉（非家庭生活少量用水）时，孤立读第48条与体系合并第7条得出相反的取水许可义务结论。 -/
theorem art48_art7_exemption_divergence :
    let f : Art48WithdrawalFacts :=
      ⟨fun s => if s = .river then .established else .negated,
       .negated, .established, .negated, .negated⟩
    (art48WithdrawalPermit.expected false f).1 = .established ∧
    (art48WithdrawalPermit.expected true f).1 = .negated := by
  decide

/-- 第48条双分量全称等式、候选分歧及普通独立塘库无分歧对照：
1. 对任意布尔参数与输入事实锁定第1分量许可缴费义务与第2分量合规性（消除合规分量恒真退化）；
2. 在河道拦蓄水库属直接江河取水前提下证成两项候选解释分歧；
3. 当普通独立塘库三类直接自然水源均否时，两读法一致返回 `(.negated, .established)`，不产生分歧。 -/
theorem art48_withdrawal_permit_eq (includeArt7 : Bool) (f : Art48WithdrawalFacts) :
    let direct := ((f.directFromSource .river).or (f.directFromSource .lake)).or
      (f.directFromSource .groundwater)
    let exempt := if includeArt7 then
      f.householdOrSmallLivestockMinorUse.or f.art7CollectivePondReservoirUse
    else f.householdOrSmallLivestockMinorUse
    let requiresPermit := direct.and exempt.not
    art48WithdrawalPermit.expected includeArt7 f =
      (requiresPermit, requiresPermit.not.or (f.hasWithdrawalPermit.and f.paidWaterResourceFee)) ∧
    art48WithdrawalPermit.expected false
      ⟨fun _ => .negated, .negated, .established, .negated, .negated⟩ =
        (.negated, .established) ∧
    art48WithdrawalPermit.expected true
      ⟨fun _ => .negated, .negated, .established, .negated, .negated⟩ =
        (.negated, .established) ∧
    (art48ExemptionCandidate.expected false).isCurrent = false ∧
    (art48ExemptionCandidate.expected true).isCurrent = false ∧
    Interpretation.DisagreeOn
      (fun x : Art48WithdrawalFacts =>
        x.directFromSource .river = .established ∨
        x.directFromSource .lake = .established ∨
        x.directFromSource .groundwater = .established)
      (art48ExemptionCandidate.expected false).holds
      (art48ExemptionCandidate.expected true).holds := by
  let w : Art48WithdrawalFacts :=
    ⟨fun s => if s = .river then .established else .negated,
     .negated, .established, .negated, .negated⟩
  refine ⟨rfl, by decide, by decide, rfl, rfl, ⟨w, Or.inl rfl, Or.inl ⟨?_, ?_⟩⟩⟩
  · simp [art48ExemptionCandidate, art48WithdrawalPermit, w, FactStatus.and, FactStatus.or, FactStatus.not]
  · simp [art48ExemptionCandidate, art48WithdrawalPermit, w, FactStatus.and, FactStatus.or, FactStatus.not]

/-! ## 第49至52、54、55条：计量与超定额累进加价、三产业节水、饮水改善与水工程水费 -/

@[legal_model] structure Art49MeteringFacts where
  metered : FactStatus
  usageAndApprovedPlan : Option (Nat × Nat)
  usageAndQuota : Option (Nat × Nat)
  deriving DecidableEq, Repr

/-- 返回 `(计量与按批准计划用水合规, 触发超定额累进加价)`。 -/
@[legal_model] def art49MeteringAndSurcharge :
    LegalModel (Art49MeteringFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 49) "1"
        "用水应当计量，并按照批准的用水计划用水。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 49) "2"
                       "用水实行计量收费和超定额累进加价制度。",
                     .relatedProvision, "第49条第2款规定计量收费和超定额累进加价制度。"⟩]
     conclusion := "用水须计量且不超过批准计划（含等于计划量）；实际用水严格大于定额时触发超定额累进加价。"
     scopeNote := "精确整数比较；等于定额不触发超定额加价，超出 1 个最小计量单位即触发。"
     externalFacts := ["是否计量、同口径实际用水量与批准计划量、同口径实际用水量与定额。"] },
   fun f =>
     let planOk := match f.usageAndApprovedPlan with
       | some (used, plan) => FactStatus.ofBool (decide (used ≤ plan))
       | none => .undetermined
     let surcharge := match f.usageAndQuota with
       | some (used, quota) => FactStatus.ofBool (decide (quota < used))
       | none => .undetermined
     (f.metered.and planOk, surcharge)⟩

theorem art49_surcharge_edges (q : Nat) :
    (art49MeteringAndSurcharge.expected ⟨.established, some (q, q), some (q, q)⟩) =
      (.established, .negated) ∧
    (art49MeteringAndSurcharge.expected ⟨.established, some (q + 1, q), some (q + 1, q)⟩) =
      (.negated, .established) := by
  have hlt : q < q + 1 := Nat.lt_succ_self q
  have hnlt : ¬ (q < q) := Nat.lt_irrefl q
  have hnle : ¬ (q + 1 ≤ q) := by omega
  simp [art49MeteringAndSurcharge, hlt, hnlt, hnle, FactStatus.ofBool, FactStatus.and]

/-- 第49条双分量全称等式：对任意计量状态、计划用水量与定额水量（含缺失）精确锁定计划合规与超定额加价触发。 -/
theorem art49_metering_and_surcharge_eq (f : Art49MeteringFacts) :
    (art49MeteringAndSurcharge.expected f).1 =
      f.metered.and
        (match f.usageAndApprovedPlan with
         | some (used, plan) => FactStatus.ofBool (decide (used ≤ plan))
         | none => .undetermined) ∧
    (art49MeteringAndSurcharge.expected f).2 =
      (match f.usageAndQuota with
       | some (used, quota) => FactStatus.ofBool (decide (quota < used))
       | none => .undetermined) :=
  ⟨rfl, rfl⟩

@[legal_model] def art50AgriculturalSaving :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 50) "1"
        "各级人民政府应当推行节水灌溉方式和节水技术，对农业蓄水、输水工程采取必要的防渗漏措施，提高农业用水效率。"
     methods := [.literal]
     conclusion := "各级人民政府须推行节水灌溉方式与技术，对农业蓄水输水工程采取必要防渗漏措施，并提高农业用水效率。"
     scopeNote := "必要防渗漏措施及农业用水效率提升之技术尺度属外部核定事实。"
     externalFacts := ["是否推行节水灌溉方式与技术、是否对农业蓄水输水工程采取必要防渗漏措施、是否提高农业用水效率。"] },
   fun promotesIrrigationTech adoptsSeepageControl improvesEfficiency =>
     FactStatus.all [promotesIrrigationTech, adoptsSeepageControl, improvesEfficiency]⟩

theorem art50_agricultural_saving_iff (p s e : FactStatus) :
    art50AgriculturalSaving.expected p s e = .established ↔
      p = .established ∧ s = .established ∧ e = .established := by
  simp [art50AgriculturalSaving, FactStatus.all, FactStatus.and_eq_established_iff]

@[legal_model] structure Art51IndustrialFacts where
  industrialWaterUse : FactStatus
  adoptsAdvancedRecycling : FactStatus
  listedInPhaseOutCatalogue : FactStatus
  pastPrescribedStopDeadline : FactStatus
  stillProducingSellingOrUsingInBusiness : FactStatus
  deriving DecidableEq, Repr

/-- 返回 `(第1款工业循环节水合规, 第2款逾期仍生产销售或经营性使用淘汰名录违法)`。 -/
@[legal_model] def art51IndustrialAndPhaseOut :
    LegalModel (Art51IndustrialFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 51) "2"
        "国家逐步淘汰落后的、耗水量高的工艺、设备和产品，具体名录由国务院经济综合主管部门会同国务院水行政主管部门和有关部门制定并公布。生产者、销售者或者生产经营中的使用者应当在规定的时间内停止生产、销售或者使用列入名录的工艺、设备和产品。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 51) "1"
                       "工业用水应当采用先进技术、工艺和设备，增加循环用水次数，提高水的重复利用率。",
                     .relatedProvision, "第51条第1款规定工业用水循环利用义务。"⟩]
     conclusion := "工业用水须采用先进技术设备并提高重复利用率；列入国家淘汰名录的工艺设备产品在规定期限届满后仍生产、销售或在生产经营中使用的构成违法（衔接第68条）。"
     scopeNote := "使用者限定于「生产经营中的使用者」，非生产经营性的个人家庭存量使用不在本款停止义务字面范围内。"
     externalFacts := ["是否工业用水、是否列入淘汰名录、是否届满规定停止时间及是否仍在生产销售或生产经营中使用。"] },
   fun f =>
     (f.industrialWaterUse.not.or f.adoptsAdvancedRecycling,
      FactStatus.all [f.listedInPhaseOutCatalogue, f.pastPrescribedStopDeadline,
        f.stillProducingSellingOrUsingInBusiness])⟩

theorem art51_phaseout_violation_iff (f : Art51IndustrialFacts) :
    (art51IndustrialAndPhaseOut.expected f).2 = .established ↔
      f.listedInPhaseOutCatalogue = .established ∧
      f.pastPrescribedStopDeadline = .established ∧
      f.stillProducingSellingOrUsingInBusiness = .established := by
  simp [art51IndustrialAndPhaseOut, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 第51条双分量全称等式：同时锁定第1款工业循环节水合规与第2款淘汰名录逾期违规分量。 -/
theorem art51_industrial_and_phaseout_eq (f : Art51IndustrialFacts) :
    (art51IndustrialAndPhaseOut.expected f).1 =
      f.industrialWaterUse.not.or f.adoptsAdvancedRecycling ∧
    (art51IndustrialAndPhaseOut.expected f).2 =
      FactStatus.all [f.listedInPhaseOutCatalogue, f.pastPrescribedStopDeadline,
        f.stillProducingSellingOrUsingInBusiness] :=
  ⟨rfl, rfl⟩

/-- 依次接收 `isCityGov`（是否属城市人民政府）及推广节水型生活用水器具、降低城市供水管网漏失率、
加强城市污水集中处理、鼓励使用再生水四项措施履行状态。 -/
@[legal_model] def art52UrbanSaving :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 52) "1"
        "城市人民政府应当因地制宜采取有效措施，推广节水型生活用水器具，降低城市供水管网漏失率，提高生活用水效率；加强城市污水集中处理，鼓励使用再生水，提高污水再生利用率。"
     methods := [.literal]
     conclusion := "城市人民政府负有推广节水器具、降低管网漏失率、加强污水集中处理及鼓励再生水利用四项义务。"
     scopeNote := "仅限城市人民政府；非城市人民政府或主体未明时不适用本条义务评价，返回未定。"
     externalFacts := ["是否属城市人民政府，以及推广节水器具、降低管网漏失率、加强城市污水集中处理、鼓励使用再生水四项措施履行状态。"] },
   fun isCityGov promotesAppliances reducesLeakage strengthensSewageTreatment promotesReclaimedWater =>
     if isCityGov = .established then
       FactStatus.all
         [promotesAppliances, reducesLeakage, strengthensSewageTreatment, promotesReclaimedWater]
     else .undetermined⟩

/-- 第52条域外主体全称等式：对任意四项措施状态，非城市人民政府（`.negated`）或主体未明（`.undetermined`）均精确返回 `.undetermined`。 -/
theorem art52_urban_saving_out_of_scope_eq (c a l s r : FactStatus) (hc : c ≠ .established) :
    art52UrbanSaving.expected c a l s r = .undetermined := by
  simp [art52UrbanSaving, hc]

/-- 第52条域内主体全称等式：对城市人民政府（`.established`）及任意四项措施状态，输出精确等于四项措施三态合取。 -/
theorem art52_urban_saving_in_scope_eq (a l s r : FactStatus) :
    art52UrbanSaving.expected .established a l s r = FactStatus.all [a, l, s, r] := rfl

theorem art52_urban_saving_iff (c a l s r : FactStatus) :
    (art52UrbanSaving.expected c a l s r = .established ↔
      c = .established ∧ a = .established ∧ l = .established ∧
      s = .established ∧ r = .established) ∧
    art52UrbanSaving.expected .established .established .established .negated .established =
      .negated ∧
    art52UrbanSaving.expected .undetermined .established .established .established .established =
      .undetermined ∧
    art52UrbanSaving.expected .negated .established .established .established .established =
      .undetermined := by
  refine ⟨?_, by decide, by decide, by decide⟩
  cases c <;> simp [art52UrbanSaving, FactStatus.all, FactStatus.and_eq_established_iff]

@[legal_model] def art54DrinkingWaterImprovement :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 54) "1"
        "各级人民政府应当积极采取措施，改善城乡居民的饮用水条件。"
     methods := [.literal]
     conclusion := "各级人民政府均负有积极采取措施改善城乡居民饮用水条件的法定义务。"
     scopeNote := "不替代第33条省级划定饮用水水源保护区的专门职责。"
     externalFacts := ["主体是否为各级人民政府及是否积极采取改善城乡居民饮用水条件措施。"] },
   fun isPeoplesGov activeMeasuresTaken => isPeoplesGov.and activeMeasuresTaken⟩

theorem art54_improvement_iff (g m : FactStatus) :
    art54DrinkingWaterImprovement.expected g m = .established ↔
      g = .established ∧ m = .established :=
  FactStatus.and_eq_established_iff g m

/-- 第55条明列的四项供水价格确定原则。 -/
@[legal_model, legal_non_action] inductive WaterPricingPrinciple where
  | costRecovery
  | reasonableReturn
  | qualityBasedPricing
  | fairBurden
  deriving DecidableEq, Repr

@[legal_model] def art55PricingPrinciples : LegalModel (List WaterPricingPrinciple) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 55) "1"
        "使用水工程供应的水，应当按照国家规定向供水单位缴纳水费。供水价格应当按照补偿成本、合理收益、优质优价、公平负担的原则确定。具体办法由省级以上人民政府价格主管部门会同同级水行政主管部门或者其他供水行政主管部门依据职权制定。"
     methods := [.literal]
     conclusion := "使用水工程供应的水须依法缴纳水费；供水价格须遵循补偿成本、合理收益、优质优价、公平负担四项原则，由省级以上价格与水行政/供水主管部门制定具体办法。"
     scopeNote := "水工程供水的水费区别于第48条直接取水的水资源费。"
     externalFacts := ["是否使用水工程供水、是否按规定缴费、四项定价原则及制定主体是否省级以上联同制定。"] },
   [.costRecovery, .reasonableReturn, .qualityBasedPricing, .fairBurden]⟩

@[legal_model] def art55PricingPrincipleTerms :
    LegalModel.EnumerationMapping art55PricingPrinciples :=
  { entries := [("补偿成本", [.costRecovery]), ("合理收益", [.reasonableReturn]),
                ("优质优价", [.qualityBasedPricing]), ("公平负担", [.fairBurden])] }

/-- 返回 `(水费缴纳义务触发, 定价办法四原则与权限合规)`。 -/
@[legal_model] def art55WaterFeeAndPricing :
    LegalModel (FactStatus → FactStatus → (WaterPricingPrinciple → FactStatus) → FactStatus × FactStatus) :=
  ⟨{ source := art55PricingPrinciples.reading.source
     methods := [.literal]
     conclusion := "使用水工程供水即触发向供水单位缴费义务；定价办法须由省级以上法定部门依职权联合制定且满足全部四项定价原则。"
     scopeNote := "具体水价标准属外部规章核定事项。"
     externalFacts := ["是否使用水工程供水、省级以上部门联合制定情况及四项定价原则落实情况。"] },
   fun usesProjectWater jointProvincialOrAbovePricing principleMet =>
     (usesProjectWater,
      jointProvincialOrAbovePricing.and
        (FactStatus.all (art55PricingPrinciples.expected.map principleMet)))⟩

theorem art55_water_fee_and_pricing_iff (u j : FactStatus) (p : WaterPricingPrinciple → FactStatus) :
    (art55WaterFeeAndPricing.expected u j p).1 = u ∧
    ((art55WaterFeeAndPricing.expected u j p).2 = .established ↔
      j = .established ∧
      p .costRecovery = .established ∧ p .reasonableReturn = .established ∧
      p .qualityBasedPricing = .established ∧ p .fairBurden = .established) := by
  exact ⟨rfl, by simp [art55WaterFeeAndPricing, art55PricingPrinciples, FactStatus.all,
    FactStatus.and_eq_established_iff]⟩

/-! ## 匿名回归核验 -/

example :
    (art51IndustrialAndPhaseOut.expected ⟨.established, .established, .established, .negated, .established⟩).2 = .negated ∧
    (art51IndustrialAndPhaseOut.expected ⟨.established, .established, .established, .established, .established⟩).2 = .established := by
  decide

/-! ## 三态否定与完整刻画补充定理 -/

theorem art46_dispatch_negated_iff (b o i n : FactStatus) :
    ((art46AnnualDispatch.expected b o i n).1 = .negated ↔ b = .negated ∨ o = .negated) ∧
    ((art46AnnualDispatch.expected b o i n).2 = .negated ↔ i = .established ∧ n = .negated) := by
  simp [art46AnnualDispatch, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff]

theorem art50_agricultural_saving_negated_iff (p s e : FactStatus) :
    art50AgriculturalSaving.expected p s e = .negated ↔
      p = .negated ∨ s = .negated ∨ e = .negated := by
  simp [art50AgriculturalSaving, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem art54_improvement_negated_iff (g m : FactStatus) :
    art54DrinkingWaterImprovement.expected g m = .negated ↔ g = .negated ∨ m = .negated := by
  simp [art54DrinkingWaterImprovement, FactStatus.and_eq_negated_iff]

theorem art55_water_fee_and_pricing_negated_iff (u j : FactStatus)
    (p : WaterPricingPrinciple → FactStatus) :
    (art55WaterFeeAndPricing.expected u j p).1 = u ∧
    ((art55WaterFeeAndPricing.expected u j p).2 = .negated ↔
      j = .negated ∨
      p .costRecovery = .negated ∨
      p .reasonableReturn = .negated ∨
      p .qualityBasedPricing = .negated ∨
      p .fairBurden = .negated) := by
  refine ⟨rfl, ?_⟩
  simp [art55WaterFeeAndPricing, art55PricingPrinciples, FactStatus.all,
    FactStatus.and_eq_negated_iff]

end CnLaw.Semantics.Ecology.WaterLaw.AllocationAndConservation
