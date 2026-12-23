import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation

/-!
# 中华人民共和国水法（2016-07-02 修正）——水资源、水域和水工程的保护（第32至43条）

法源与版本：采用 2016 年 7 月 2 日修正施行文本（全国法律目录 `cn_07_007`）。
本模块覆盖第四章全部 12 条：
- 第32条：水功能区划分级拟定/审核/批准/备案、水域纳污能力核定与限排意见、水质监测报告通报，
  并显式刻画 2018 年国务院机构改革后「环境保护行政主管部门 → 生态环境主管部门」名称承继的
  双候选解释对照（对应账本待复核线索，不擅自改写原文）；
- 第33条：省级政府划定饮用水水源保护区及防枯竭防污染义务；
- 第34条：饮用水水源保护区禁止设排污口、江河湖泊排污口双部门同意与环评审批（含机构改革名称对照）；
- 第35条：工程建设影响农田灌排与供水水源的补救与损失补偿；
- 第36条：地下水超采控制、严重超采区省级批准禁采/限采区、沿海地区开采论证防沉降防海水入侵；
- 第37条：河湖库渠行洪障碍禁令与河道管理范围妨碍行洪建设活动禁令；
- 第38条：涉河桥梁码头管线防洪审查同意及损坏原有水工程费用补偿（含「原有违法工程除外」例外）；
- 第39条：河道采砂许可制度与影响河势/危及堤防安全的禁采区、禁采期公告义务；
- 第40条：围湖造地绝对禁止（及退地还湖）与围垦河道附条件审批例外之不对称规则；
- 第41–43条：水工程设施保护义务、水坝堤防安全除险、国家及地方水工程管理保护范围划定与四类危害活动禁令。

共同口径：采用 `FactStatus` 三值逻辑；候选解释均标记 `.unverified`，交由法学复核，不预判定为立法缺陷。
-/

namespace CnLaw.Semantics.Ecology.WaterLaw.Protection
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值逻辑析取成立的通用等价式，不承载法条判断"]
private theorem or_est (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定成立的通用等价式，不承载法条判断"]
private theorem not_est (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-! ## 第32条：水功能区划、纳污核定、水质监测与机构名称沿革对照 -/

/-- 第32条第1、2款划分的三级水功能区划审批路径。 -/
@[legal_model, legal_non_action] inductive WaterFunctionZoneTier where
  | nationalImportant
  | crossProvincialOther
  | localOther
  deriving DecidableEq, Repr

@[legal_model] def art32ZoneTiers : LegalModel (List WaterFunctionZoneTier) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 32) "1"
        "国务院水行政主管部门会同国务院环境保护行政主管部门、有关部门和有关省、自治区、直辖市人民政府，按照流域综合规划、水资源保护规划和经济社会发展要求，拟定国家确定的重要江河、湖泊的水功能区划，报国务院批准。跨省、自治区、直辖市的其他江河、湖泊的水功能区划，由有关流域管理机构会同江河、湖泊所在地的省、自治区、直辖市人民政府水行政主管部门、环境保护行政主管部门和其他有关部门拟定，分别经有关省、自治区、直辖市人民政府审查提出意见后，由国务院水行政主管部门会同国务院环境保护行政主管部门审核，报国务院或者其授权的部门批准。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 32) "2"
                       "前款规定以外的其他江河、湖泊的水功能区划，由县级以上地方人民政府水行政主管部门会同同级人民政府环境保护行政主管部门和有关部门拟定，报同级人民政府或者其授权的部门批准，并报上一级水行政主管部门和环境保护行政主管部门备案。",
                     .relatedProvision, "第32条第2款规定其他江河湖泊水功能区划的拟定、批准与双线备案。"⟩]
     conclusion := "水功能区划分国家重要江河湖泊、跨省其他江河湖泊、其他地方江河湖泊三级拟定、审核、批准与备案。"
     scopeNote := "条文沿用2016年文本「环境保护行政主管部门」称谓；2018年机构改革后承继关系另由候选解释分别刻画。"
     externalFacts := ["水体级别、跨省属性及各主体拟定、审查、审核、批准、备案情况。"] },
   [.nationalImportant, .crossProvincialOther, .localOther]⟩

@[legal_model] def art32ZoneTierTerms : LegalModel.EnumerationMapping art32ZoneTiers :=
  { entries := [("国家确定的重要江河、湖泊的水功能区划", [.nationalImportant]),
                ("跨省、自治区、直辖市的其他江河、湖泊的水功能区划", [.crossProvincialOther]),
                ("前款规定以外的其他江河、湖泊的水功能区划", [.localOther])] }

@[legal_model] structure Art32ZoneAndMonitorFacts where
  tier : Option WaterFunctionZoneTier
  waterAuthorityParticipated : FactStatus
  /-- 是否由字面「环境保护行政主管部门」名义参与/接收意见通报。 -/
  literalEnvProtectionDeptParticipated : FactStatus
  /-- 是否由2018年国务院机构改革承继的「生态环境主管部门」参与/接收意见通报。 -/
  ecologyEnvSuccessorParticipated : FactStatus
  provincialReviewDone : FactStatus
  approvedByCompetentOrgan : FactStatus
  filedWithSuperiorOrgans : FactStatus
  /-- 第3款主体资格：县级以上人民政府水行政主管部门或者流域管理机构。 -/
  competentForCapacityAssessment : FactStatus
  /-- 第3款：按照水功能区对水质的要求和水体的自然净化能力核定水域纳污能力。 -/
  assimilativeCapacityDetermined : FactStatus
  /-- 第3款：向环境保护/生态环境主管部门提出该水域的限制排污总量意见。 -/
  dischargeLimitOpinionSubmitted : FactStatus
  pollutantOverLimit : FactStatus
  qualityBelowFunctionStandard : FactStatus
  reportedToGovernment : FactStatus
  notifiedEnvAgency : FactStatus
  deriving DecidableEq, Repr

/-- `acceptInstitutionalSuccessor = false` 仅认字面旧称；`true` 承认2018年机构改革承继。
返回 `(第1至2款水功能区划程序合规, 第3款纳污能力核定与限排总量意见合规, 第4款超标/不达标报告与通报合规)`。 -/
@[legal_model] def art32ZoningAndMonitoring :
    LegalModel (Bool → Art32ZoneAndMonitorFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := art32ZoneTiers.reading.source
     supporting := art32ZoneTiers.reading.supporting ++
       [⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 32) "3"
           "县级以上人民政府水行政主管部门或者流域管理机构应当按照水功能区对水质的要求和水体的自然净化能力，核定该水域的纳污能力，向环境保护行政主管部门提出该水域的限制排污总量意见。",
         .relatedProvision, "第32条第3款规定核定纳污能力并向环境保护行政主管部门提出限排总量意见。"⟩,
        ⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 32) "4"
           "县级以上地方人民政府水行政主管部门和流域管理机构应当对水功能区的水质状况进行监测，发现重点污染物排放总量超过控制指标的，或者水功能区的水质未达到水域使用功能对水质的要求的，应当及时报告有关人民政府采取治理措施，并向环境保护行政主管部门通报。",
         .relatedProvision, "第32条第4款规定超标或不达标时向有关政府报告并向环境保护行政主管部门通报。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第1至2款水功能区划须水行政部门与环保/生态环境部门共同拟定并按级别履行审核批准备案；第3款法定机关须核定水域纳污能力并提出限制排污总量意见（独立于日常是否超标）；第4款监测发现超标或不达标时须及时报告政府并通报对应环保/生态环境部门。"
     scopeNote := "2018年国务院机构改革方案同时整合了水功能区划编制与入河排污口设置管理职责，名称承继开关仅刻画条文旧称衔接，不能独自证明现行部委职权划分。"
     externalFacts := ["水体级别、水行政与环保/生态环境部门参与事实、第3款核定纳污能力与提出限排意见事实、超标与不达标监测结果及报告通报状态。"] },
   fun acceptSuccessor f =>
     let envOk := if acceptSuccessor then
       f.literalEnvProtectionDeptParticipated.or f.ecologyEnvSuccessorParticipated
     else
       f.literalEnvProtectionDeptParticipated
     let zoneOk := match f.tier with
       | some .nationalImportant =>
           FactStatus.all [f.waterAuthorityParticipated, envOk, f.approvedByCompetentOrgan]
       | some .crossProvincialOther =>
           FactStatus.all [f.waterAuthorityParticipated, envOk,
             f.provincialReviewDone, f.approvedByCompetentOrgan]
       | some .localOther =>
           FactStatus.all [f.waterAuthorityParticipated, envOk,
             f.approvedByCompetentOrgan, f.filedWithSuperiorOrgans]
       | none => .undetermined
     let capacityOk := f.competentForCapacityAssessment.not.or
       (f.assimilativeCapacityDetermined.and f.dischargeLimitOpinionSubmitted)
     let alertTrigger := f.pollutantOverLimit.or f.qualityBelowFunctionStandard
     let alertOk := alertTrigger.not.or (f.reportedToGovernment.and f.notifiedEnvAgency)
     (zoneOk, capacityOk, alertOk)⟩

@[legal_model] def art32AgencySuccessionCandidate :
    LegalModel (Bool → Interpretation.Candidate Art32ZoneAndMonitorFacts) :=
  ⟨{ source := art32ZoneTiers.reading.source
     supporting := art32ZoneTiers.reading.supporting
     methods := [.literal, .systematic]
     conclusion := "对照第32条「环境保护行政主管部门」按字面机构名称核验与按2018年机构改革职能承继由生态环境主管部门履职两种读法。"
     scopeNote := "两组候选均标 unverified，供法学复核；2018年机构改革同时整合水功能区划与排污口管理职责，本候选仅刻画名称承继分歧，不独自证成现行权限归属。" },
   fun acceptSuccessor => {
     id := if acceptSuccessor then "water-art32-successor-mee" else "water-art32-literal-mep"
     provisionId := "cn_07_007#art32"
     methods := if acceptSuccessor then [.systematic] else [.literal]
     basis := {
       kind := if acceptSuccessor then .adminNormative else .statutoryText
       sourceTitle := if acceptSuccessor then "2018年国务院机构改革方案（组建生态环境部）"
                      else "《中华人民共和国水法》第32条（2016-07-02修正文本）"
       scopeNote := "水功能区划联合拟定与审核中的环保机构名称承继"
     }
     status := .unverified
     applies := fun f => f.tier.isSome
     holds := fun f => (art32ZoningAndMonitoring.expected acceptSuccessor f).1 = .established }⟩

theorem art32_monitoring_alert_iff (s : Bool) (f : Art32ZoneAndMonitorFacts) :
    (art32ZoningAndMonitoring.expected s f).2.2 = .established ↔
      (f.pollutantOverLimit = .negated ∧ f.qualityBelowFunctionStandard = .negated) ∨
      (f.reportedToGovernment = .established ∧ f.notifiedEnvAgency = .established) := by
  have horneg : ∀ a b : FactStatus, a.or b = .negated ↔ a = .negated ∧ b = .negated := by
    intro a b; cases a <;> cases b <;> decide
  simp only [art32ZoningAndMonitoring, or_est, not_est, horneg, FactStatus.and_eq_established_iff]

/-- 第32条三分量全称等式与第3款纳污能力核定独立性对照：
锁定第1至2款区划审批（含机构名称承继开关）、第3款纳污能力核定与限排意见、第4款超标报告通报三项输出；
并在未超标且区划/通报均固定为合规时，证成已核定纳污并提限排意见与两项均未做在第二分量上分别返回 `.established` 与 `.negated`。 -/
theorem art32_zoning_capacity_and_monitoring_eq (s : Bool) (f : Art32ZoneAndMonitorFacts) :
    let envOk := if s then
      f.literalEnvProtectionDeptParticipated.or f.ecologyEnvSuccessorParticipated
    else f.literalEnvProtectionDeptParticipated
    (art32ZoningAndMonitoring.expected s f).1 =
      (match f.tier with
       | some .nationalImportant =>
           FactStatus.all [f.waterAuthorityParticipated, envOk, f.approvedByCompetentOrgan]
       | some .crossProvincialOther =>
           FactStatus.all [f.waterAuthorityParticipated, envOk,
             f.provincialReviewDone, f.approvedByCompetentOrgan]
       | some .localOther =>
           FactStatus.all [f.waterAuthorityParticipated, envOk,
             f.approvedByCompetentOrgan, f.filedWithSuperiorOrgans]
       | none => .undetermined) ∧
    (art32ZoningAndMonitoring.expected s f).2.1 =
      f.competentForCapacityAssessment.not.or
        (f.assimilativeCapacityDetermined.and f.dischargeLimitOpinionSubmitted) ∧
    (art32ZoningAndMonitoring.expected s f).2.2 =
      ((f.pollutantOverLimit.or f.qualityBelowFunctionStandard).not.or
        (f.reportedToGovernment.and f.notifiedEnvAgency)) ∧
    (art32ZoningAndMonitoring.expected true
      ⟨some .nationalImportant, .established, .established, .established,
       .established, .established, .established, .established,
       .established, .established, .negated, .negated, .established, .established⟩).2.1 = .established ∧
    (art32ZoningAndMonitoring.expected true
      ⟨some .nationalImportant, .established, .established, .established,
       .established, .established, .established, .established,
       .negated, .negated, .negated, .negated, .established, .established⟩).2.1 = .negated := by
  exact ⟨rfl, rfl, rfl, by decide, by decide⟩

/-- 2018年机构改革后由生态环境主管部门会同水行政部门拟定水功能区划时，字面旧称读法与职能承继读法产生确定分歧。 -/
theorem art32_agency_name_candidates_disagree :
    (art32AgencySuccessionCandidate.expected false).isCurrent = false ∧
    (art32AgencySuccessionCandidate.expected true).isCurrent = false ∧
    Interpretation.DisagreeOn
      (fun f : Art32ZoneAndMonitorFacts => f.tier.isSome)
      (art32AgencySuccessionCandidate.expected false).holds
      (art32AgencySuccessionCandidate.expected true).holds := by
  let f : Art32ZoneAndMonitorFacts :=
    ⟨some .nationalImportant, .established, .negated, .established,
     .established, .established, .established, .established,
     .established, .established, .negated, .negated, .negated, .negated⟩
  refine ⟨rfl, rfl, ⟨f, rfl, Or.inr ⟨?_, ?_⟩⟩⟩
  · simp [art32AgencySuccessionCandidate, art32ZoningAndMonitoring, f, FactStatus.all, FactStatus.and, FactStatus.or]
  · simp [art32AgencySuccessionCandidate, art32ZoningAndMonitoring, f, FactStatus.all, FactStatus.and]

/-! ## 第33、34条：饮用水水源保护区与排污口审批（含机构名称沿革） -/

@[legal_model] def art33DrinkingWaterZoneDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 33) "1"
        "国家建立饮用水水源保护区制度。省、自治区、直辖市人民政府应当划定饮用水水源保护区，并采取措施，防止水源枯竭和水体污染，保证城乡居民饮用水安全。"
     methods := [.literal]
     conclusion := "省级人民政府负有划定饮用水水源保护区，并采取防枯竭、防污染措施以保障城乡居民饮用水安全的法定职责。"
     scopeNote := "划定主体为省、自治区、直辖市人民政府。"
     externalFacts := ["是否属省级政府、是否划定保护区、是否采取防枯竭和防污染措施。"] },
   fun provincialGov delineated preventsDepletion preventsPollution =>
     if provincialGov = .established then
       FactStatus.all [delineated, preventsDepletion, preventsPollution]
     else .undetermined⟩

theorem art33_zone_duty_iff (p d k q : FactStatus) :
    art33DrinkingWaterZoneDuty.expected p d k q = .established ↔
      p = .established ∧ d = .established ∧ k = .established ∧ q = .established := by
  cases p <;> simp [art33DrinkingWaterZoneDuty, FactStatus.all, FactStatus.and_eq_established_iff]

@[legal_model] structure Art34OutletFacts where
  inDrinkingWaterZone : FactStatus
  settingOutlet : FactStatus
  onRiverOrLake : FactStatus
  newAlterOrExpandOutlet : FactStatus
  waterOrBasinConsent : FactStatus
  literalEnvDeptEiaApproved : FactStatus
  ecologyEnvSuccessorEiaApproved : FactStatus
  deriving DecidableEq, Repr

/-- 返回 `(第1款饮用水水源保护区设排污口违法, 第2款江河湖泊排污口双部门合规)`。 -/
@[legal_model] def art34OutletRules :
    LegalModel (Bool → Art34OutletFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 34) "1"
        "禁止在饮用水水源保护区内设置排污口。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 34) "2"
                       "在江河、湖泊新建、改建或者扩大排污口，应当经过有管辖权的水行政主管部门或者流域管理机构同意，由环境保护行政主管部门负责对该建设项目的环境影响报告书进行审批。",
                     .relatedProvision, "第34条第2款规定江河湖泊新建改建扩大排污口须双部门同意与环评审批。"⟩]
     conclusion := "饮用水水源保护区内绝对禁止设置排污口；一般江河湖泊新建改建或扩大排污口须经水行政部门或流域机构同意并由环保/生态环境部门审批环评报告书。"
     scopeNote := "第67条处罚已由既有模块覆盖；本模型聚焦第34条实体前置要件及机构改革后环评审批主体名称衔接。2018年机构改革方案同时整合入河排污口设置管理职责，名称承继开关不能独自证成现行权限配置。"
     externalFacts := ["是否位于饮用水水源保护区、是否设排污口、是否位于江河湖泊新改扩排污口、水行政/流域同意及环评审批主体。"] },
   fun acceptSuccessor f =>
     let p1Violation := f.inDrinkingWaterZone.and f.settingOutlet
     let eiaOk := if acceptSuccessor then
       f.literalEnvDeptEiaApproved.or f.ecologyEnvSuccessorEiaApproved
     else f.literalEnvDeptEiaApproved
     let p2Ok := (f.onRiverOrLake.and f.newAlterOrExpandOutlet).not.or
       (f.waterOrBasinConsent.and eiaOk)
     (p1Violation, p2Ok)⟩

@[legal_model] def art34OutletAgencyCandidate :
    LegalModel (Bool → Interpretation.Candidate Art34OutletFacts) :=
  ⟨{ source := art34OutletRules.reading.source
     supporting := art34OutletRules.reading.supporting
     methods := [.literal, .systematic]
     conclusion := "对照第34条第2款环评审批机关按字面旧称「环境保护行政主管部门」与按2018年机构改革职能承继由生态环境主管部门履职两种读法。"
     scopeNote := "两组候选均标 unverified，供法学复核；2018年机构改革同时整合入河排污口设置管理职责，本候选仅刻画环评审批机构名称承继分歧，不独自证成现行权限分工。" },
   fun acceptSuccessor => {
     id := if acceptSuccessor then "water-art34-successor-mee" else "water-art34-literal-mep"
     provisionId := "cn_07_007#art34.2"
     methods := if acceptSuccessor then [.systematic] else [.literal]
     basis := {
       kind := if acceptSuccessor then .adminNormative else .statutoryText
       sourceTitle := if acceptSuccessor then "2018年国务院机构改革方案（组建生态环境部）"
                      else "《中华人民共和国水法》第34条第2款（2016-07-02修正文本）"
       scopeNote := "江河湖泊排污口环评审批中的环保机构名称承继"
     }
     status := .unverified
     applies := fun f => f.onRiverOrLake = .established ∧ f.newAlterOrExpandOutlet = .established
     holds := fun f => (art34OutletRules.expected acceptSuccessor f).2 = .established }⟩

theorem art34_outlet_rules_spec (f : Art34OutletFacts) :
    ((art34OutletRules.expected true f).1 = .established ↔
      f.inDrinkingWaterZone = .established ∧ f.settingOutlet = .established) ∧
    ((art34OutletRules.expected false ⟨.negated, .negated, .established, .established,
      .established, .negated, .established⟩).2 = .negated ∧
     (art34OutletRules.expected true ⟨.negated, .negated, .established, .established,
      .established, .negated, .established⟩).2 = .established) := by
  exact ⟨FactStatus.and_eq_established_iff _ _, by decide⟩

/-- 第34条双分量全称等式与双候选解释分歧定理：
独立锁定第1款禁令违法与第2款（含水行政/流域同意与环评审批双要件）完整三态输出，并证成两项候选解释同事实分歧。 -/
theorem art34_outlet_rules_eq (s : Bool) (f : Art34OutletFacts) :
    let eiaOk := if s then
      f.literalEnvDeptEiaApproved.or f.ecologyEnvSuccessorEiaApproved
    else f.literalEnvDeptEiaApproved
    (art34OutletRules.expected s f).1 = f.inDrinkingWaterZone.and f.settingOutlet ∧
    (art34OutletRules.expected s f).2 =
      ((f.onRiverOrLake.and f.newAlterOrExpandOutlet).not.or
        (f.waterOrBasinConsent.and eiaOk)) ∧
    (art34OutletAgencyCandidate.expected false).isCurrent = false ∧
    (art34OutletAgencyCandidate.expected true).isCurrent = false ∧
    Interpretation.DisagreeOn
      (fun x : Art34OutletFacts => x.onRiverOrLake = .established ∧ x.newAlterOrExpandOutlet = .established)
      (art34OutletAgencyCandidate.expected false).holds
      (art34OutletAgencyCandidate.expected true).holds := by
  let w : Art34OutletFacts :=
    ⟨.negated, .negated, .established, .established, .established, .negated, .established⟩
  refine ⟨rfl, rfl, rfl, rfl, ⟨w, ⟨rfl, rfl⟩, Or.inr ⟨?_, ?_⟩⟩⟩
  · simp [art34OutletAgencyCandidate, art34OutletRules, w, FactStatus.and, FactStatus.or, FactStatus.not]
  · simp [art34OutletAgencyCandidate, art34OutletRules, w, FactStatus.and, FactStatus.or, FactStatus.not]

/-! ## 第35、36条：农田灌排影响补偿与地下水超采管控 -/

/-- 依次接收 `construction`（从事工程建设）、`occupiesIrrigation`（占用农业灌溉水源或灌排工程设施）、
`harmsExistingWater`（对原有灌溉用水、供水水源有不利影响）、`causesLoss`（造成损失）四项事实状态，
返回 `(应当采取相应补救措施, 应当依法给予补偿)`。 -/
@[legal_model] def art35IrrigationInterference :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 35) "1"
        "从事工程建设，占用农业灌溉水源、灌排工程设施，或者对原有灌溉用水、供水水源有不利影响的，建设单位应当采取相应的补救措施；造成损失的，依法给予补偿。"
     methods := [.literal]
     conclusion := "从事工程建设且占用农业灌溉水源/灌排设施，或者对原有灌溉、供水水源有不利影响的，建设单位须采取补救措施；造成损失的另须依法补偿。"
     scopeNote := "采取补救措施不以已经发生可计量损失为前提；占用与不利影响两类情形择一成立即可触发补救义务。"
     externalFacts := ["工程建设事实、占用农业灌溉水源或灌排工程设施事实、对原有灌溉用水或供水水源有不利影响事实及造成损失事实。"] },
   fun construction occupiesIrrigation harmsExistingWater causesLoss =>
     let remedy := construction.and (occupiesIrrigation.or harmsExistingWater)
     (remedy, remedy.and causesLoss)⟩

theorem art35_remedy_and_compensation_iff (c o h l : FactStatus) :
    ((art35IrrigationInterference.expected c o h l).1 = .established ↔
      c = .established ∧ (o = .established ∨ h = .established)) ∧
    ((art35IrrigationInterference.expected c o h l).2 = .established ↔
      c = .established ∧ (o = .established ∨ h = .established) ∧ l = .established) ∧
    (art35IrrigationInterference.expected .established .established .negated .negated =
       (.established, .negated) ∧
     art35IrrigationInterference.expected .established .negated .established .established =
       (.established, .established) ∧
     art35IrrigationInterference.expected .established .negated .negated .established =
       (.negated, .negated)) := by
  refine ⟨?_, ?_, by decide⟩
  · simp [art35IrrigationInterference, FactStatus.and_eq_established_iff, or_est]
  · simp [art35IrrigationInterference, FactStatus.and_eq_established_iff, or_est, and_assoc]

@[legal_model] structure Art36GroundwaterFacts where
  isOverdraftArea : FactStatus
  isSevereOverdraftArea : FactStatus
  provincialGovApproved : FactStatus
  isCoastalArea : FactStatus
  scientificDemoDone : FactStatus
  preventsSubsidenceAndSeawaterIntrusion : FactStatus
  deriving DecidableEq, Repr

/-- 依次返回：(县级以上政府严格控制开采义务, 划定禁采/限采区授权要件成立, 沿海开采合规)。 -/
@[legal_model] def art36GroundwaterControl :
    LegalModel (Art36GroundwaterFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 36) "1"
        "在地下水超采地区，县级以上地方人民政府应当采取措施，严格控制开采地下水。在地下水严重超采地区，经省、自治区、直辖市人民政府批准，可以划定地下水禁止开采或者限制开采区。在沿海地区开采地下水，应当经过科学论证，并采取措施，防止地面沉降和海水入侵。"
     methods := [.literal]
     conclusion := "超采区须严格控制开采；严重超采区经省级政府批准方可划定禁采或限采区；沿海地区开采地下水须经科学论证并采取防地面沉降与防海水入侵措施。"
     scopeNote := "划定禁采或限采区为省级批准下的裁量授权（可以），不要求所有超采区均划定禁采区。"
     externalFacts := ["是否超采区、是否严重超采区、是否省级批准、是否沿海地区、科学论证及防沉降防海水入侵措施。"] },
   fun f =>
     (f.isOverdraftArea,
      f.isSevereOverdraftArea.and f.provincialGovApproved,
      f.isCoastalArea.not.or (f.scientificDemoDone.and f.preventsSubsidenceAndSeawaterIntrusion))⟩

theorem art36_groundwater_spec (f : Art36GroundwaterFacts) :
    (art36GroundwaterControl.expected f).1 = f.isOverdraftArea ∧
    ((art36GroundwaterControl.expected f).2.1 = .established ↔
      f.isSevereOverdraftArea = .established ∧ f.provincialGovApproved = .established) ∧
    ((art36GroundwaterControl.expected f).2.2 = .established ↔
      f.isCoastalArea = .negated ∨
      (f.scientificDemoDone = .established ∧ f.preventsSubsidenceAndSeawaterIntrusion = .established)) := by
  simp [art36GroundwaterControl, FactStatus.and_eq_established_iff, or_est, not_est]

/-! ## 第37至40条：行洪禁令、涉河建设补偿例外、采砂与围湖围河不对称规则 -/

@[legal_model] structure Art37FloodwayFacts where
  inWaterway : FactStatus
  dumpedObstacles : FactStatus
  plantedObstructingTreesOrTallCrops : FactStatus
  inRiverManagementScope : FactStatus
  builtObstructingStructure : FactStatus
  endangeredRegimeDikeOrFloodway : FactStatus
  deriving DecidableEq, Repr

/-- 返回 `(第1款水域内阻碍行洪违法, 第2款河道管理范围妨碍行洪建设/活动违法)`。 -/
@[legal_model] def art37FloodwayBans :
    LegalModel (Art37FloodwayFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 37) "1"
        "禁止在江河、湖泊、水库、运河、渠道内弃置、堆放阻碍行洪的物体和种植阻碍行洪的林木及高秆作物。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 37) "2"
                       "禁止在河道管理范围内建设妨碍行洪的建筑物、构筑物以及从事影响河势稳定、危害河岸堤防安全和其他妨碍河道行洪的活动。",
                     .relatedProvision, "第37条第2款规定河道管理范围内禁止妨碍行洪建设及危害河势堤防活动。"⟩]
     conclusion := "在江河湖泊水库运河渠道内弃置堆放阻洪物或种植阻洪林木高秆作物违反第1款；在河道管理范围内建阻洪建构筑物或从事危及河势堤防安全活动违反第2款。"
     scopeNote := "第1款法律责任衔接第66条第（一）项，第2款法律责任衔接第65条第1款。"
     externalFacts := ["是否位于水域或河道管理范围、具体弃置/种植/建设/危害活动事实。"] },
   fun f =>
     (f.inWaterway.and (f.dumpedObstacles.or f.plantedObstructingTreesOrTallCrops),
      f.inRiverManagementScope.and
        (f.builtObstructingStructure.or f.endangeredRegimeDikeOrFloodway))⟩

theorem art37_floodway_bans_iff (f : Art37FloodwayFacts) :
    ((art37FloodwayBans.expected f).1 = .established ↔
      f.inWaterway = .established ∧
      (f.dumpedObstacles = .established ∨ f.plantedObstructingTreesOrTallCrops = .established)) ∧
    ((art37FloodwayBans.expected f).2 = .established ↔
      f.inRiverManagementScope = .established ∧
      (f.builtObstructingStructure = .established ∨ f.endangeredRegimeDikeOrFloodway = .established)) := by
  simp [art37FloodwayBans, FactStatus.and_eq_established_iff, or_est]

@[legal_model] structure Art38RiverWorksFacts where
  buildingInRiverScope : FactStatus
  meetsFloodStandardAndTechReq : FactStatus
  waterAuthorityConsentPerFloodLaw : FactStatus
  impactsOrDamagesExistingFacility : FactStatus
  existingFacilityIsIllegal : FactStatus
  deriving DecidableEq, Repr

/-- 返回 `(第1款涉河建设审查合规, 第2款建设单位负担改扩建费用及损失补偿义务)`。 -/
@[legal_model] def art38RiverWorks :
    LegalModel (Art38RiverWorksFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 38) "1"
        "在河道管理范围内建设桥梁、码头和其他拦河、跨河、临河建筑物、构筑物，铺设跨河管道、电缆，应当符合国家规定的防洪标准和其他有关的技术要求，工程建设方案应当依照防洪法的有关规定报经有关水行政主管部门审查同意。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 38) "2"
                       "因建设前款工程设施，需要扩建、改建、拆除或者损坏原有水工程设施的，建设单位应当负担扩建、改建的费用和损失补偿。但是，原有工程设施属于违法工程的除外。",
                     .relatedProvision, "第38条第2款规定损坏原有水工程设施的费用补偿义务及违法工程但书除外。"⟩]
     conclusion := "涉河建构筑物及跨河管线须符合防洪标准和技术要求并经水行政主管部门依防洪法审查同意；致原有合法水工程扩改拆损的须负担费用并补偿，但原有工程属违法工程的明确免除。"
     scopeNote := "违法工程但书仅免除第38条第2款建设单位补偿义务，不豁免第1款审查同意要求。"
     externalFacts := ["是否涉河工程、防洪与技术合规、审查同意、对原有水工程影响及原有工程是否属违法工程。"] },
   fun f =>
     let p1Ok := f.buildingInRiverScope.not.or
       (f.meetsFloodStandardAndTechReq.and f.waterAuthorityConsentPerFloodLaw)
     let p2Pay := (f.buildingInRiverScope.and f.impactsOrDamagesExistingFacility).and
       f.existingFacilityIsIllegal.not
     (p1Ok, p2Pay)⟩

theorem art38_illegal_facility_carveout (f : Art38RiverWorksFacts) :
    (art38RiverWorks.expected f).2 = .established ↔
      f.buildingInRiverScope = .established ∧
      f.impactsOrDamagesExistingFacility = .established ∧
      f.existingFacilityIsIllegal = .negated := by
  simp only [art38RiverWorks, FactStatus.and_eq_established_iff, not_est, and_assoc]

/-- 第38条双分量全称等式：独立锁定第1款涉河建设防洪标准与审查同意合规以及第2款补偿与违法工程但书除外。 -/
theorem art38_river_works_eq (f : Art38RiverWorksFacts) :
    (art38RiverWorks.expected f).1 =
      f.buildingInRiverScope.not.or
        (f.meetsFloodStandardAndTechReq.and f.waterAuthorityConsentPerFloodLaw) ∧
    (art38RiverWorks.expected f).2 =
      ((f.buildingInRiverScope.and f.impactsOrDamagesExistingFacility).and
        f.existingFacilityIsIllegal.not) :=
  ⟨rfl, rfl⟩

@[legal_model] def art39SandMining :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 39) "1"
        "国家实行河道采砂许可制度。河道采砂许可制度实施办法，由国务院规定。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 39) "2"
                       "在河道管理范围内采砂，影响河势稳定或者危及堤防安全的，有关县级以上人民政府水行政主管部门应当划定禁采区和规定禁采期，并予以公告。",
                     .relatedProvision, "第39条第2款规定影响河势稳定或危及堤防安全时的禁采区、禁采期划定公告义务。"⟩]
     conclusion := "河道采砂须取得采砂许可；在河道管理范围内采砂影响河势稳定或危及堤防安全的，县级以上水行政主管部门须划定禁采区和规定禁采期并公告。"
     scopeNote := "河道采砂违法处罚依第77条由国务院另行规定。"
     externalFacts := ["是否从事河道采砂、是否持许可、是否影响河势稳定、是否危及堤防安全。"] },
   fun sandMining hasPermit affectsRegime endangersDike =>
     (sandMining.not.or hasPermit, sandMining.and (affectsRegime.or endangersDike))⟩

theorem art39_sand_mining_iff (m p r d : FactStatus) :
    ((art39SandMining.expected m p r d).1 = .established ↔ m = .negated ∨ p = .established) ∧
    ((art39SandMining.expected m p r d).2 = .established ↔
      m = .established ∧ (r = .established ∨ d = .established)) := by
  simp [art39SandMining, or_est, not_est, FactStatus.and_eq_established_iff]

@[legal_model] structure Art40ReclamationFacts where
  reclaimingLake : FactStatus
  alreadyReclaimedLake : FactStatus
  reclaimingRiverbed : FactStatus
  genuinelyNecessary : FactStatus
  scientificDemoDone : FactStatus
  provincialOrMinistryWaterConsent : FactStatus
  sameLevelGovApproved : FactStatus
  deriving DecidableEq, Repr

/-- 依次返回：(围湖造地违法, 已围湖退地还湖义务, 围垦河道违法)。 -/
@[legal_model] def art40Reclamation :
    LegalModel (Art40ReclamationFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 40) "1"
        "禁止围湖造地。已经围垦的，应当按照国家规定的防洪标准有计划地退地还湖。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 40) "2"
                       "禁止围垦河道。确需围垦的，应当经过科学论证，经省、自治区、直辖市人民政府水行政主管部门或者国务院水行政主管部门同意后，报本级人民政府批准。",
                     .relatedProvision, "第40条第2款规定禁止围垦河道及确需围垦的四步审批例外。"⟩]
     conclusion := "围湖造地无审批例外，一律禁止且已围垦者应有计划退地还湖；围垦河道原则禁止，仅在确需围垦、经科学论证、经省级或国务院水行政部门同意并报本级人民政府批准全部具备时例外免于违法。"
     scopeNote := "本条严格区分围湖绝对禁令与围垦河道附条件例外，不将河道审批例外扩张至围湖造地。"
     externalFacts := ["是否围湖造地、是否已围垦湖泊、是否围垦河道及四项例外要件核查状态。"] },
   fun f =>
     let riverExemption := FactStatus.all
       [f.genuinelyNecessary, f.scientificDemoDone,
        f.provincialOrMinistryWaterConsent, f.sameLevelGovApproved]
     (f.reclaimingLake, f.alreadyReclaimedLake, f.reclaimingRiverbed.and riverExemption.not)⟩

/-- 围湖造地与围垦河道的不对称性：即便具备全部科学论证与省级/中央批准，围湖造地仍违法而围垦河道可落入法定例外。 -/
theorem art40_lake_vs_riverbed_asymmetry :
    let f : Art40ReclamationFacts :=
      ⟨.established, .negated, .established, .established, .established, .established, .established⟩
    (art40Reclamation.expected f).1 = .established ∧
    (art40Reclamation.expected f).2.2 = .negated := by
  decide

/-- 第40条三分量全称等式：同时锁定围湖造地违法、已围垦湖泊退地还湖义务与围垦河道附条件例外之全部三态输出。 -/
theorem art40_reclamation_eq (f : Art40ReclamationFacts) :
    let riverExemption := FactStatus.all
      [f.genuinelyNecessary, f.scientificDemoDone,
       f.provincialOrMinistryWaterConsent, f.sameLevelGovApproved]
    art40Reclamation.expected f =
      (f.reclaimingLake, f.alreadyReclaimedLake, f.reclaimingRiverbed.and riverExemption.not) :=
  rfl

/-! ## 第41至43条：水工程保护义务、安全除险与保护范围四类禁止活动 -/

/-- 第43条第4款明列在水工程保护范围内禁止的四类危害活动。 -/
@[legal_model, legal_non_action] inductive WaterProjectHazardActivity where
  | blasting
  | wellDrilling
  | quarrying
  | earthBorrowing
  deriving DecidableEq, Repr

@[legal_model] def art43HazardActivities : LegalModel (List WaterProjectHazardActivity) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 43) "4"
        "在水工程保护范围内，禁止从事影响水工程运行和危害水工程安全的爆破、打井、采石、取土等活动。"
     methods := [.literal]
     conclusion := "爆破、打井、采石、取土为第43条第4款明列四类活动，末带“等”字留作开放兜底。"
     scopeNote := "需同时满足位于水工程保护范围内且影响运行或危害安全。"
     externalFacts := ["行为是否位于保护范围内、是否影响运行或危害安全及具体活动类型。"] },
   [.blasting, .wellDrilling, .quarrying, .earthBorrowing]⟩

@[legal_model] def art43HazardActivityTerms :
    LegalModel.EnumerationMapping art43HazardActivities :=
  { entries := [("爆破", [.blasting]), ("打井", [.wellDrilling]),
                ("采石", [.quarrying]), ("取土", [.earthBorrowing])] }

@[legal_model] def art41ProjectProtectionViolation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 41) "1"
        "单位和个人有保护水工程的义务，不得侵占、毁坏堤防、护岸、防汛、水文监测、水文地质监测等工程设施。"
     methods := [.literal]
     conclusion := "侵占或毁坏堤防、护岸、防汛、水文监测、水文地质监测等水工程设施的，违反第41条禁止义务。"
     scopeNote := "相应法律责任衔接第72条第（一）项。"
     externalFacts := ["对象是否属水工程设施、是否存在侵占或毁坏行为。"] },
   fun isWaterFacility encroaches destroys =>
     isWaterFacility.and (encroaches.or destroys)⟩

theorem art41_violation_iff (w e d : FactStatus) :
    art41ProjectProtectionViolation.expected w e d = .established ↔
      w = .established ∧ (e = .established ∨ d = .established) := by
  simp only [art41ProjectProtectionViolation, FactStatus.and_eq_established_iff, or_est]

/-- 第42条返回三元组：`(安全保障义务触发, 限期消除险情义务触发, 县级以上地方政府安全保障与除险义务履行状态)`。
显式区分义务触发与履行合规；后句水行政主管部门之安全监督管理职责不并入本三元组，另标范围。 -/
@[legal_model] def art42SafetyDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 42) "1"
        "县级以上地方人民政府应当采取措施，保障本行政区域内水工程，特别是水坝和堤防的安全，限期消除险情。水行政主管部门应当加强对水工程安全的监督管理。"
     methods := [.literal]
     conclusion := "县级以上地方政府对辖区内水工程负安全保障义务，发现险情时另触发限期消除险情义务；第三项输出专门刻画该地方政府采取措施及除险之履行状态。"
     scopeNote := "第一、二项分别判定安全保障与限期除险义务是否触发，第三项判定地方政府义务履行是否合规；后句水行政主管部门之安全监督管理职责不在本三元组输出范围内，且本模型不编码具体除险期限长度。"
     externalFacts := ["是否属县级以上地方政府管辖水工程、是否发现险情、是否采取保障措施与限期消除险情。"] },
   fun inCountyOrAboveRegion hazardExists safetyMeasuresTaken hazardEliminated =>
     let safetyDutyTriggered := inCountyOrAboveRegion
     let hazardEliminationTriggered := inCountyOrAboveRegion.and hazardExists
     let dutyFulfilled := inCountyOrAboveRegion.and
       (safetyMeasuresTaken.and (hazardExists.not.or hazardEliminated))
     (safetyDutyTriggered, hazardEliminationTriggered, dutyFulfilled)⟩

theorem art42_safety_iff (r h m e : FactStatus) :
    (art42SafetyDuty.expected r h m e).2.2 = .established ↔
      r = .established ∧ m = .established ∧ (h = .negated ∨ e = .established) := by
  simp only [art42SafetyDuty, FactStatus.and_eq_established_iff, or_est, not_est]

/-- 第42条三分量全称等式与触发/履行分离对照：
辖区内工程有险时，采取措施并除险前后两项触发分量均为 `.established`，而第三项履行状态由 `.negated` 切换为 `.established`。 -/
theorem art42_safety_duty_eq (r h m e : FactStatus) :
    art42SafetyDuty.expected r h m e =
      (r, r.and h, r.and (m.and (h.not.or e))) ∧
    art42SafetyDuty.expected .established .established .negated .negated =
      (.established, .established, .negated) ∧
    art42SafetyDuty.expected .established .established .established .established =
      (.established, .established, .established) := by
  exact ⟨rfl, by decide, by decide⟩

@[legal_model] structure Art43ProtectionFacts where
  stateOwnedProject : FactStatus
  managedByMinistryOrBasin : FactStatus
  perimeterDelineatedPerCompetence : FactStatus
  inProtectionPerimeter : FactStatus
  affectsOperationOrSafety : FactStatus
  hazardActivity : WaterProjectHazardActivity → FactStatus
  otherHazardousActivity : FactStatus

/-- 返回 `(第1至3款保护范围划定合规, 第4款保护范围内危害活动违法)`。 -/
@[legal_model] def art43ProtectionRules :
    LegalModel (Art43ProtectionFacts → FactStatus × FactStatus) :=
  ⟨{ source := art43HazardActivities.reading.source
     supporting := [⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 43) "1"
                       "国家对水工程实施保护。国家所有的水工程应当按照国务院的规定划定工程管理和保护范围。",
                     .relatedProvision, "第43条第1款规定国家所有水工程按国务院规定划定范围。"⟩,
                    ⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 43) "2"
                       "国务院水行政主管部门或者流域管理机构管理的水工程，由主管部门或者流域管理机构商有关省、自治区、直辖市人民政府划定工程管理和保护范围。",
                     .relatedProvision, "第43条第2款规定部管或流域管水工程商省级政府划定范围。"⟩,
                    ⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 43) "3"
                       "前款规定以外的其他水工程，应当按照省、自治区、直辖市人民政府的规定，划定工程保护范围和保护职责。",
                     .relatedProvision, "第43条第3款规定其他水工程按省级政府规定划定保护范围和职责。"⟩]
     methods := [.literal]
     conclusion := "水工程须按权属与管理归属依法划定保护范围；在水工程保护范围内从事影响运行和危害安全的爆破、打井、采石、取土等活动均属违法。"
     scopeNote := "第4款法律责任衔接第72条第（二）项；条文「影响水工程运行和危害水工程安全」以 `affectsOperationOrSafety` 合并作为外部核定事实，仅影响运行或仅危害安全可否单独触发违法留待法学复核。"
     externalFacts := ["水工程权属与管理主体、保护范围划定、位置落入范围、影响运行安全及具体活动事实。"] },
   fun f =>
     let anyAct := (art43HazardActivities.expected.map f.hazardActivity).foldr FactStatus.or
       f.otherHazardousActivity
     let p4 := (f.inProtectionPerimeter.and f.affectsOperationOrSafety).and anyAct
     (f.perimeterDelineatedPerCompetence, p4)⟩

theorem art43_protection_violation_iff (f : Art43ProtectionFacts) :
    (art43ProtectionRules.expected f).2 = .established ↔
      f.inProtectionPerimeter = .established ∧
      f.affectsOperationOrSafety = .established ∧
      (f.hazardActivity .blasting = .established ∨
       f.hazardActivity .wellDrilling = .established ∨
       f.hazardActivity .quarrying = .established ∨
       f.hazardActivity .earthBorrowing = .established ∨
       f.otherHazardousActivity = .established) := by
  simp only [art43ProtectionRules, art43HazardActivities, List.map, List.foldr,
    FactStatus.and_eq_established_iff, or_est, and_assoc]

/-- 第43条双分量全称等式：同时锁定第1至3款保护范围划定合规与第4款保护范围内危害活动违法。 -/
theorem art43_protection_rules_eq (f : Art43ProtectionFacts) :
    let anyAct := (art43HazardActivities.expected.map f.hazardActivity).foldr FactStatus.or
      f.otherHazardousActivity
    art43ProtectionRules.expected f =
      (f.perimeterDelineatedPerCompetence,
       (f.inProtectionPerimeter.and f.affectsOperationOrSafety).and anyAct) := rfl

/-! ## 匿名回归核验 -/

example :
    (art38RiverWorks.expected ⟨.established, .established, .established, .established, .established⟩).2 = .negated ∧
    (art38RiverWorks.expected ⟨.established, .established, .established, .established, .negated⟩).2 = .established := by
  decide

/-! ## 三态否定与完整刻画补充定理 -/

theorem art33_zone_duty_negated_iff (p d k q : FactStatus) :
    (art33DrinkingWaterZoneDuty.expected p d k q = .negated ↔
      p = .established ∧ (d = .negated ∨ k = .negated ∨ q = .negated)) ∧
    (p ≠ .established → art33DrinkingWaterZoneDuty.expected p d k q = .undetermined) := by
  constructor
  · cases p <;> simp [art33DrinkingWaterZoneDuty, FactStatus.all, FactStatus.and_eq_negated_iff]
  · intro hne
    simp [art33DrinkingWaterZoneDuty, hne]

theorem art35_remedy_and_compensation_negated_iff (c o h l : FactStatus) :
    ((art35IrrigationInterference.expected c o h l).1 = .negated ↔
      c = .negated ∨ (o = .negated ∧ h = .negated)) ∧
    ((art35IrrigationInterference.expected c o h l).2 = .negated ↔
      c = .negated ∨ (o = .negated ∧ h = .negated) ∨ l = .negated) := by
  simp [art35IrrigationInterference, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    or_assoc]

theorem art36_groundwater_negated_iff (f : Art36GroundwaterFacts) :
    (art36GroundwaterControl.expected f).1 = f.isOverdraftArea ∧
    ((art36GroundwaterControl.expected f).2.1 = .negated ↔
      f.isSevereOverdraftArea = .negated ∨ f.provincialGovApproved = .negated) ∧
    ((art36GroundwaterControl.expected f).2.2 = .negated ↔
      f.isCoastalArea = .established ∧
      (f.scientificDemoDone = .negated ∨ f.preventsSubsidenceAndSeawaterIntrusion = .negated)) := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [art36GroundwaterControl, FactStatus.and_eq_negated_iff]
  · simp [art36GroundwaterControl, FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
      FactStatus.and_eq_negated_iff]

theorem art37_floodway_bans_negated_iff (f : Art37FloodwayFacts) :
    ((art37FloodwayBans.expected f).1 = .negated ↔
      f.inWaterway = .negated ∨
      (f.dumpedObstacles = .negated ∧ f.plantedObstructingTreesOrTallCrops = .negated)) ∧
    ((art37FloodwayBans.expected f).2 = .negated ↔
      f.inRiverManagementScope = .negated ∨
      (f.builtObstructingStructure = .negated ∧ f.endangeredRegimeDikeOrFloodway = .negated)) := by
  simp [art37FloodwayBans, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art39_sand_mining_negated_iff (m p r d : FactStatus) :
    ((art39SandMining.expected m p r d).1 = .negated ↔ m = .established ∧ p = .negated) ∧
    ((art39SandMining.expected m p r d).2 = .negated ↔
      m = .negated ∨ (r = .negated ∧ d = .negated)) := by
  simp [art39SandMining, FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_negated_iff]

theorem art41_violation_negated_iff (w e d : FactStatus) :
    art41ProjectProtectionViolation.expected w e d = .negated ↔
      w = .negated ∨ (e = .negated ∧ d = .negated) := by
  simp [art41ProjectProtectionViolation, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff]

end CnLaw.Semantics.Ecology.WaterLaw.Protection
