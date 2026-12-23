import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.TemporalValidity

/-!
# 中华人民共和国渔业法（2025-12-27 修订，2026-05-01 施行）· 总则管辖、养殖许可、种质记录与养殖责任

官方法源：全国人大常委会 2025-12-27 修订通过、2026-05-01 施行文本
（生态环境部公布版 https://www.mee.gov.cn/ywgz/fgbz/fl/202609/t20260908_1165306.shtml，
与仓库固定镜像 `lexifina/china-law@8cfb75cf` `法律/渔业法` 逐字核对一致，共90条）。

## 建模范围与阅读导航
本模块对《渔业法》第一章总则（第1—14条）、第二章养殖业（第15—29条）、第六章养殖相关法律责任（第65—67条）
以及第七章附则（第87—90条），共计36条未覆盖条款建立纯内核实质语义模型：
1. **第1—14条、第87—90条**：水域/滩涂适用范围与设施养殖延伸（第2、89条）、七项法定术语相对性定义（第87条）、
   分级监督管理与**第7条第3款跨行政区域内陆水域协商/上一级兜底机制**（与第30条第2款跨省捕捞限额缺口形成体系对照）、
   安全生产制度（第10条）、外国人/外国籍渔船入境审批（第13条）、休闲渔业省级办法（第88条）与施行日期界限（第90条，2026-05-01）；
2. **第15—29条**：养殖水域滩涂规划与**第16条第3款禁止养殖区域（港口、航道、海上安全作业区等）**、
   国有水域养殖证核发与四类优先安排对象（第17条）、养殖争议不得破坏生产（第18条）、公益撤回补偿与集体水域征收（第19条）、
   水产新品种审定与**苗种生产许可（自育自用豁免，第22条）**、国内外检疫与转基因安全评价（第23—24条）、
   禁用投入品与尾水达标排放（第26—27条）、**第28条精确自然年“至少保存二年”记录义务**（调用 `CnLaw.Kernel.TimePeriod`，拒绝730天硬编码近似，并显式刻画“水产苗种生产者 + 从事水产养殖的单位”主体范围边界）及外来种/杂交种备案预案防护（第29条）；
3. **第65—67条及反隐藏边界定理**：
   - 第65条第1款未持养殖证强制拆除与**第16条第3款禁养区无法补办养殖证且缺独立本法罚款**之对照；
   - 第65条第2款“无正当理由荒芜满一年”（调用 `CnLaw.Kernel.TimePeriod` 精确公历一年，含闰年检验）吊销养殖证并可处0—5万元罚款；
   - **第66条第1款按水产苗种价值1—10倍必处罚款在“苗种价值 = 0”情形下的零值塌缩反例**；
   - 第66条第2款记录保存罚则（2,000—20,000元必处）与个人养殖户不在第28条主体范围之对照；
   - 第67条外来种/杂交种未备案/无预案（逾期0—5万元）与逃逸风险两档罚款（5—10万元 vs 严重后果10—50万元，共闭端点10万元）及代履行费用追偿。

## 术语作用域与建模边界
- 第87条七项定义（水产种质资源、水产苗种、亲本、渔业船舶证书、开放水域、渔业水域、海洋牧场）严格限定于《渔业法》命名空间。
- 金额统一以整数“分”（`Nat`，1元 = 100分）表示；自然年期限全部经由 `CnLaw.TimePeriod.computePeriodEnd` 精确计算。
-/

namespace CnLaw.Semantics.Ecology.Fisheries.FisheriesGovernanceAndAquaculture
open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.TemporalValidity

/-! ## 第一部分：总则、适用范围、分级监管与附则定义（第1—14、87—90条） -/

/-- 第1条明列的四项立法目标。 -/
@[legal_model, legal_non_action] inductive FisheryPurpose where
  | protectAndUseResources
  | protectProducerRights
  | highQualityDevelopment
  | socialistModernizationAndNeeds
  deriving DecidableEq, Repr

@[legal_model] def art1Purposes : LegalModel (List FisheryPurpose) :=
  ⟨{ source := .inEdition ⟨"cn_07_004", "2026-05-01"⟩ (.ordinary 1) "1"
        "为了加强渔业资源的保护、开发和可持续利用，保障渔业生产者的合法权益，促进渔业高质量发展，适应社会主义现代化建设和人民生活需要，制定本法。"
     methods := [.literal]
     conclusion := "第1条明列加强渔业资源保护开发可持续利用、保障渔业生产者合法权益、促进高质量发展与适应现代化建设和人民生活需要四项目标。"
     scopeNote := "立法目的条款，不直接创设行政处罚或许可条件。" },
   [.protectAndUseResources, .protectProducerRights, .highQualityDevelopment, .socialistModernizationAndNeeds]⟩

@[legal_model] def art1PurposeMapping : LegalModel.EnumerationMapping art1Purposes where
  entries :=
    [("加强渔业资源的保护、开发和可持续利用", [.protectAndUseResources]),
     ("保障渔业生产者的合法权益", [.protectProducerRights]),
     ("促进渔业高质量发展", [.highQualityDevelopment]),
     ("适应社会主义现代化建设和人民生活需要", [.socialistModernizationAndNeeds])]

@[legal_model] def art1Model : LegalModel ((FisheryPurpose → FactStatus) → FactStatus) :=
  ⟨{ source := art1Purposes.reading.source
     methods := [.literal]
     conclusion := "满足第1条任一立法目标即契合本法总则目的指向。"
     scopeNote := "仅作立法目的检验。"
     externalFacts := ["拟评估措施或制度是否契合上述目标。"] },
   fun h => (((h .protectAndUseResources).or (h .protectProducerRights)).or
     (h .highQualityDevelopment)).or (h .socialistModernizationAndNeeds)⟩

theorem art1_purpose_iff (h : FisheryPurpose → FactStatus) :
    art1Model.expected h = .established ↔
      h .protectAndUseResources = .established ∨ h .protectProducerRights = .established ∨
      h .highQualityDevelopment = .established ∨ h .socialistModernizationAndNeeds = .established := by
  change (((h .protectAndUseResources).or (h .protectProducerRights)).or
    (h .highQualityDevelopment)).or (h .socialistModernizationAndNeeds) = .established ↔ _
  cases h .protectAndUseResources <;> cases h .protectProducerRights <;>
    cases h .highQualityDevelopment <;> cases h .socialistModernizationAndNeeds <;> decide

/-- 第2条明列的五类中国管辖水域空间。 -/
@[legal_model, legal_non_action] inductive FisheryWaterDomain where
  | inlandWaters
  | mudflats
  | territorialSea
  | exclusiveEconomicZone
  | otherJurisdictionalSeas
  deriving DecidableEq, Repr

@[legal_model] def art2WaterDomains : LegalModel (List FisheryWaterDomain) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 2) "1"
        "在中华人民共和国内水、滩涂、领海、专属经济区以及中华人民共和国管辖的其他海域从事养殖和捕捞水生动物、水生植物等渔业生产活动，以及渔业资源保护等活动，适用本法。"
     methods := [.literal]
     conclusion := "本法空间范围覆盖内水、滩涂、领海、专属经济区及中国管辖的其他海域。"
     scopeNote := "水域滩涂以外的设施养殖由第89条另行衔接适用。" },
   [.inlandWaters, .mudflats, .territorialSea, .exclusiveEconomicZone, .otherJurisdictionalSeas]⟩

@[legal_model] def art2WaterMapping : LegalModel.EnumerationMapping art2WaterDomains where
  entries :=
    [("内水", [.inlandWaters]),
     ("滩涂", [.mudflats]),
     ("领海", [.territorialSea]),
     ("专属经济区", [.exclusiveEconomicZone]),
     ("中华人民共和国管辖的其他海域", [.otherJurisdictionalSeas])]

@[legal_model] def art2ScopeModel : LegalModel (Option FisheryWaterDomain → FactStatus → FactStatus) :=
  ⟨{ source := art2WaterDomains.reading.source
     methods := [.literal]
     conclusion := "位于五类中国管辖水域滩涂内且从事水生动植物养殖、捕捞或渔业资源保护等活动，即适用本法。"
     scopeNote := "公海及他国管辖海域捕捞另按第32条第3、4款及第71、82条适用本法特别规定。"
     externalFacts := ["活动发生水域归属及是否属渔业生产或渔业资源保护等活动。"] },
   fun domain fisheryActivity =>
     match domain with
     | some _ => fisheryActivity
     | none => .negated⟩

theorem art2_scope_iff (d : Option FisheryWaterDomain) (a : FactStatus) :
    (art2ScopeModel.expected d a = .established ↔ d.isSome = true ∧ a = .established) ∧
    (∀ dom, art2ScopeModel.expected (some dom) a = a) ∧
    art2ScopeModel.expected none a = .negated := by
  refine ⟨?_, fun _ => rfl, rfl⟩
  cases d <;> cases a <;> simp [art2ScopeModel]

/-- 第89条：水域、滩涂以外通过设施养殖等方式从事渔业养殖的适用延伸。 -/
@[legal_model] def art89FacilityAquacultureModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 89) "1"
        "在水域、滩涂以外通过设施养殖等方式进行渔业养殖的，适用本法有关规定。"
     supporting := [⟨art2WaterDomains.reading.source, .relatedProvision, "第2条水域、滩涂基础适用范围。"⟩]
     methods := [.literal, .systematic]
     conclusion := "即使位于第2条所列水域、滩涂之外，凡通过设施养殖等方式从事渔业养殖，仍适用本法有关规定。"
     scopeNote := "仅延伸至“有关规定”（如苗种、投入品、记录、尾水与外来种管理），不自动创设国有水域养殖证义务。"
     externalFacts := ["是否位于水域滩涂以外、是否采用设施养殖等方式开展渔业养殖。"] },
   fun outsideWaters facilityAquaculture => outsideWaters.and facilityAquaculture⟩

theorem art89_facility_aquaculture_iff (o f : FactStatus) :
    art89FacilityAquacultureModel.expected o f = .established ↔ o = .established ∧ f = .established :=
  FactStatus.and_eq_established_iff o f

/-- 第3条、第4条、第5条、第6条：渔业工作指导方针、生产方针、规划纳入与各级主管部门。 -/
@[legal_model, legal_non_action] inductive Art3GuidingDimension where
  | partyLeadership
  | developmentAndSecurity
  | protectionAndSustainableUse
  | quantityAndQuality
  | innovationDriven
  | greenDevelopment
  deriving DecidableEq, Repr

@[legal_model] def art3Dimensions : LegalModel (List Art3GuidingDimension) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 3) "1"
        "渔业工作坚持中国共产党的领导，统筹发展和安全，统筹渔业资源保护与可持续利用，坚持量质并重、创新驱动、绿色发展。"
     methods := [.literal]
     conclusion := "第3条明列坚持中国共产党的领导、统筹发展和安全、统筹渔业资源保护与可持续利用、量质并重、创新驱动、绿色发展六项渔业工作要求。"
     scopeNote := "方针性条款，不直接替代具体行政许可或罚则要件。" },
   [.partyLeadership, .developmentAndSecurity, .protectionAndSustainableUse,
    .quantityAndQuality, .innovationDriven, .greenDevelopment]⟩

@[legal_model] def art3DimensionMapping : LegalModel.EnumerationMapping art3Dimensions where
  entries :=
    [("坚持中国共产党的领导", [.partyLeadership]),
     ("统筹发展和安全", [.developmentAndSecurity]),
     ("统筹渔业资源保护与可持续利用", [.protectionAndSustainableUse]),
     ("量质并重", [.quantityAndQuality]),
     ("创新驱动", [.innovationDriven]),
     ("绿色发展", [.greenDevelopment])]

@[legal_model] def art3PolicyModel : LegalModel ((Art3GuidingDimension → FactStatus) → FactStatus) :=
  ⟨{ source := art3Dimensions.reading.source
     methods := [.literal]
     conclusion := "完整贯彻第3条要求坚持中国共产党的领导及其余五项渔业工作要求全部落实，六项缺一或待核均不得判定为完整贯彻。"
     scopeNote := "仅作政策目标齐备性检验；六项均由外部核实输入。"
     externalFacts := ["坚持中国共产党的领导以及其余五项渔业工作指导维度是否同时落实。"] },
   fun ok => FactStatus.all (art3Dimensions.expected.map ok)⟩

theorem art3_policy_iff (ok : Art3GuidingDimension → FactStatus) :
    (art3PolicyModel.expected ok = .established ↔ ∀ d, ok d = .established) ∧
    art3PolicyModel.expected (fun d => if d = .partyLeadership then .undetermined else .established) = .undetermined ∧
    art3PolicyModel.expected (fun d => if d = .partyLeadership then .negated else .established) = .negated ∧
    art3PolicyModel.expected (fun d => if d = .greenDevelopment then .negated else .established) = .negated := by
  refine ⟨?_, by decide, by decide, by decide⟩
  change FactStatus.all (art3Dimensions.expected.map ok) = .established ↔ _
  simp only [FactStatus.all_eq_established_iff, List.mem_map]
  constructor
  · intro h d; exact h _ ⟨d, by cases d <;> decide, rfl⟩
  · rintro h _ ⟨d, _, rfl⟩; exact h d

/-- 第4条：以养殖为主，养殖、捕捞、加工并举的生产方针。 -/
@[legal_model, legal_non_action] inductive FisherySector where
  | aquaculture
  | capture
  | processing
  deriving DecidableEq, Repr

@[legal_model] def art4Sectors : LegalModel (List FisherySector) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 4) "1"
        "国家对渔业生产实行以养殖为主，养殖、捕捞、加工并举，因地制宜、各有侧重的方针，提高水产品供应保障能力。"
     methods := [.literal]
     conclusion := "第4条确立养殖、捕捞、加工三大并举板块，并以养殖为主。"
     scopeNote := "产业方针条款。" },
   [.aquaculture, .capture, .processing]⟩

@[legal_model] def art4SectorMapping : LegalModel.EnumerationMapping art4Sectors where
  entries := [("养殖", [.aquaculture]), ("捕捞", [.capture]), ("加工", [.processing])]

@[legal_model] def art4IsPrimarySector : LegalModel (FisherySector → Bool) :=
  ⟨{ source := art4Sectors.reading.source
     methods := [.literal]
     conclusion := "在养殖、捕捞、加工三大板块中，国家方针明确以养殖为主。"
     scopeNote := "仅标识第4条“以养殖为主”的主导产业定位。" },
   fun s => s == .aquaculture⟩

theorem art4_primary_sector_iff (s : FisherySector) :
    art4IsPrimarySector.expected s = true ↔ s = .aquaculture := by
  cases s <;> decide

/-- 第5条：县级以上人民政府将渔业发展纳入国民经济和社会发展规划。 -/
@[legal_model] def art5PlanningDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 5) "1"
        "县级以上人民政府应当把渔业发展纳入国民经济和社会发展规划。"
     methods := [.literal]
     conclusion := "县级以上人民政府负有将渔业发展纳入国民经济和社会发展规划的法定义务。"
     scopeNote := "乡镇政府不在本条义务主体之列。"
     externalFacts := ["机关是否属县级以上人民政府、是否将渔业发展纳入国民经济和社会发展规划。"] },
   fun countyPlusGov incorporated => countyPlusGov.and incorporated⟩

theorem art5_planning_duty_iff (g inc : FactStatus) :
    art5PlanningDuty.expected g inc = .established ↔ g = .established ∧ inc = .established :=
  FactStatus.and_eq_established_iff g inc

/-- 第6条：全国与地方各级渔业渔政主管部门的法定主管分工。 -/
@[legal_model, legal_non_action] inductive FisheryCompetenceScope where
  | nationwide
  | localAdministrativeRegion
  deriving DecidableEq, Repr

@[legal_model] def art6Scopes : LegalModel (List FisheryCompetenceScope) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 6) "1"
        "国务院渔业渔政主管部门主管全国的渔业工作。"
     supporting :=
       [⟨art1Purposes.reading.source.atPosition (.ordinary 6) "2"
          "县级以上地方人民政府渔业渔政主管部门主管本行政区域内的渔业工作。",
          .relatedProvision, "第6条第2款县级以上地方主管部门职权范围。"⟩]
     methods := [.literal]
     conclusion := "国务院渔业渔政主管部门主管全国渔业工作，县级以上地方渔业渔政主管部门主管本行政区域渔业工作。"
     scopeNote := "具体海域与跨区域管辖分工见第7条。" },
   [.nationwide, .localAdministrativeRegion]⟩

@[legal_model] def art6ScopeMapping : LegalModel.EnumerationMapping art6Scopes where
  entries :=
    [("全国的渔业工作", [.nationwide]),
     ("本行政区域内的渔业工作", [.localAdministrativeRegion])]

@[legal_model] def art6CompetentModel :
    LegalModel (FisheryCompetenceScope → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art6Scopes.reading.source
     supporting := art6Scopes.reading.supporting
     methods := [.literal]
     conclusion := "全国事务归国务院渔业渔政主管部门，地方行政区域事务归县级以上地方渔业渔政主管部门。"
     scopeNote := "仅核第6条一般主管层级。"
     externalFacts := ["机关是否属国务院渔业渔政主管部门、是否属县级以上地方渔业渔政主管部门。"] },
   fun scope isStateCouncilDept isLocalCountyPlusDept =>
     match scope with
     | .nationwide => isStateCouncilDept
     | .localAdministrativeRegion => isLocalCountyPlusDept⟩

theorem art6_competence_iff (c l : FactStatus) :
    (art6CompetentModel.expected .nationwide c l = .established ↔ c = .established) ∧
    (art6CompetentModel.expected .localAdministrativeRegion c l = .established ↔ l = .established) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- 第7条：海洋渔业、内陆水域渔业及跨行政区域内陆水域的监督管理主体与执法机构。
重要体系对照：第7条第3款明确为跨行政区域江河湖泊水库设有“或者由上一级人民政府渔业渔政主管部门监督管理”的兜底裁决主体。 -/
@[legal_model, legal_non_action] inductive Art7SupervisionAuthority where
  | stateCouncilFisheriesDept
  | adjacentProvincialFisheriesDept
  | localCountyPlusFisheriesDept
  | crossRegionNegotiatedLocalGovs
  | superiorFisheriesDeptFallback
  deriving DecidableEq, Repr

@[legal_model] def art7Authorities : LegalModel (List Art7SupervisionAuthority) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 7) "2"
        "海洋渔业，除国务院划定由国务院渔业渔政主管部门监督管理的海域和特定渔业资源渔场外，由毗邻海域的省、自治区、直辖市人民政府渔业渔政主管部门监督管理。"
     supporting :=
       [⟨art1Purposes.reading.source.atPosition (.ordinary 7) "3"
          "江河、湖泊、水库等水域的渔业，按照行政区划由有关县级以上地方人民政府渔业渔政主管部门监督管理；跨行政区域的，由有关县级以上地方人民政府协商制定管理办法，或者由上一级人民政府渔业渔政主管部门监督管理。",
          .relatedProvision, "第7条第3款内陆水域与跨行政区域兜底管辖。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第7条第2、3款区分国务院划定海域、毗邻省级管辖海域、单一区划内陆水域及跨区划协商/上一级渔业主管部门兜底五类管辖主体。"
     scopeNote := "与第30条第2款跨省重要江河捕捞限额未设上一级裁决机关形成鲜明对比。" },
   [.stateCouncilFisheriesDept, .adjacentProvincialFisheriesDept,
    .localCountyPlusFisheriesDept, .crossRegionNegotiatedLocalGovs, .superiorFisheriesDeptFallback]⟩

@[legal_model] def art7AuthorityMapping : LegalModel.EnumerationMapping art7Authorities where
  entries :=
    [("国务院渔业渔政主管部门", [.stateCouncilFisheriesDept]),
     ("毗邻海域的省、自治区、直辖市人民政府渔业渔政主管部门", [.adjacentProvincialFisheriesDept]),
     ("有关县级以上地方人民政府渔业渔政主管部门", [.localCountyPlusFisheriesDept]),
     ("有关县级以上地方人民政府协商制定管理办法", [.crossRegionNegotiatedLocalGovs]),
     ("上一级人民政府渔业渔政主管部门", [.superiorFisheriesDeptFallback])]

/-- 第7条水域监管场景。 -/
@[legal_model] structure Art7WaterScenario where
  isMarine : Bool
  stateCouncilDesignatedMarine : Bool
  crossAdminRegion : Bool
  localNegotiationSucceeded : Bool
  deriving DecidableEq, Repr

/-- 第7条第2、3款法定监督管理主体解析：即使跨行政区域协商不成，仍恒定存在上一级人民政府渔业渔政主管部门兜底，绝不产生管辖真空。 -/
@[legal_model] def art7ResolveAuthority (s : Art7WaterScenario) : Art7SupervisionAuthority :=
  if s.isMarine then
    if s.stateCouncilDesignatedMarine then .stateCouncilFisheriesDept else .adjacentProvincialFisheriesDept
  else if !s.crossAdminRegion then
    .localCountyPlusFisheriesDept
  else if s.localNegotiationSucceeded then
    .crossRegionNegotiatedLocalGovs
  else
    .superiorFisheriesDeptFallback

@[legal_model] def art7Model : LegalModel (Art7WaterScenario → Art7SupervisionAuthority) :=
  ⟨{ source := art7Authorities.reading.source
     supporting :=
       art7Authorities.reading.supporting ++
       [⟨art1Purposes.reading.source.atPosition (.ordinary 7) "4"
          "渔业执法工作由县级以上人民政府渔业渔政主管部门或者县级以上人民政府明确的执法机构（以下统称渔业执法机构）承担。",
          .relatedProvision, "第7条第4款界定渔业执法机构。"⟩]
     methods := [.literal, .systematic]
     conclusion := "无论海洋还是内陆、单一区划还是跨行政区域且协商破裂，第7条总能解析出明确的法定监督管理主体。"
     scopeNote := "机动渔船底拖网禁渔区线外侧海域及特定渔场由海警机构依第54条实施监督检查。" },
   art7ResolveAuthority⟩

theorem art7_cross_region_deadlock_has_superior_fallback (m d : Bool) :
    art7Model.expected ⟨false, d, true, false⟩ = .superiorFisheriesDeptFallback ∧
    art7Model.expected ⟨true, true, m, false⟩ = .stateCouncilFisheriesDept ∧
    art7Model.expected ⟨true, false, m, false⟩ = .adjacentProvincialFisheriesDept := by
  exact ⟨rfl, rfl, rfl⟩

/-- 第8、9、10、11、12、13、14条：科研、转产扶持、安全生产、行业协会与保险、对外合作、外籍入境审批与表彰奖励。 -/
@[legal_model] def art8SciTechModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 8) "1"
        "国家鼓励、支持渔业科学技术研究开发和成果转化，加强渔业资源与环境监测评估，推广优良水产品种、先进技术和新型设施装备等，提高渔业科学技术水平。"
     methods := [.literal]
     conclusion := "渔业科研支持涵盖研发成果转化与资源环境监测评估。"
     scopeNote := "政策促进规范。"
     externalFacts := ["是否开展渔业科研开发与成果转化、是否开展资源环境监测评估。"] },
   fun researchAndTransfer monitoringEval => researchAndTransfer.or monitoringEval⟩

theorem art8_scitech_iff (r m : FactStatus) :
    art8SciTechModel.expected r m = .established ↔ r = .established ∨ m = .established := by
  cases r <;> cases m <;> decide

@[legal_model] def art9TransitionSupportModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 9) "1"
        "县级以上人民政府应当按照有关规定做好转产转业渔民的就业创业扶持、社会救助等工作，加强职业技能培训，依法维护其社会保障权益。"
     methods := [.literal]
     conclusion := "县级以上人民政府对转产转业渔民负有就业创业扶持/社会救助、职业技能培训与社会保障权益维护三项职责。"
     scopeNote := "仅限转产转业渔民群体。"
     externalFacts := ["就业创业扶持与社会救助、职业技能培训、社会保障权益维护三项落实事实。"] },
   fun employmentAid skillTraining socialSecurity =>
     FactStatus.all [employmentAid, skillTraining, socialSecurity]⟩

theorem art9_transition_support_iff (e t s : FactStatus) :
    art9TransitionSupportModel.expected e t s = .established ↔
      e = .established ∧ t = .established ∧ s = .established := by
  change FactStatus.all [e, t, s] = .established ↔ _
  simp only [FactStatus.all, FactStatus.and_eq_established_iff, and_true]

@[legal_model] def art10SafetyModel : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 10) "1"
        "从事渔业生产的单位应当遵守法律、法规和国家有关规定，建立健全安全生产规章制度，加强安全生产教育、培训和管理，提高安全生产水平。"
     methods := [.literal]
     conclusion := "从事渔业生产的单位须同时遵守法规规定、建立健全安全生产规章制度并加强安全教育培训管理。"
     scopeNote := "条文义务主体明定为“从事渔业生产的单位”，个体渔民另适用相关安全规范。"
     externalFacts := ["是否属渔业生产单位、是否建立健全安全生产规章制度、是否开展安全教育培训管理。"] },
   fun isUnit rulesEstablished trainingManaged =>
     FactStatus.all [isUnit, rulesEstablished, trainingManaged]⟩

theorem art10_safety_iff (u r t : FactStatus) :
    art10SafetyModel.expected u r t = .established ↔
      u = .established ∧ r = .established ∧ t = .established := by
  change FactStatus.all [u, r, t] = .established ↔ _
  simp only [FactStatus.all, FactStatus.and_eq_established_iff, and_true]

/-- 第11条独立核验事实：拆分第1款行业协会（自愿、依法、依章程服务协调自律维权）与第2款渔业保险（国家鼓励政策、属互助或其他渔业保险形式、生产者参与投保）。 -/
@[legal_model] structure Art11Facts where
  voluntarilyFormed : FactStatus
  lawfullyFormed : FactStatus
  servesAndSelfRegulates : FactStatus
  stateEncouragesInsurance : FactStatus
  isMutualOrOtherFisheryInsurance : FactStatus
  producerParticipatesInInsurance : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11AssociationInsuranceModel : LegalModel (Art11Facts → FactStatus × FactStatus) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 11) "1"
        "渔业生产者依法自愿成立行业协会，为其成员提供生产、营销、信息、技术、培训、咨询等方面的服务，发挥协调和自律作用，维护成员和行业的合法权益。"
     supporting :=
       [⟨art1Purposes.reading.source.atPosition (.ordinary 11) "2"
          "国家鼓励发展渔业互助保险等多种形式的渔业保险，增强渔业生产的抗风险能力。",
          .relatedProvision, "第11条第2款渔业互助保险及其他渔业保险。"⟩]
     methods := [.literal]
     conclusion := "首项核查行业协会同时满足自愿成立、依法成立及履行服务协调自律维权职能（区分自愿但不依法与依法自愿）；次项独立核查渔业保险（受国家鼓励、属渔业互助或其他渔业保险且生产者参保）。"
     scopeNote := "两款相互独立：未设立协会不影响参保渔业保险，强迫入会或违法成立均不满足第1款。"
     externalFacts := ["是否自愿成立、是否依法成立、是否开展服务协调自律维权、是否属国家鼓励的渔业互助或其他保险及生产者是否参保。"] },
   fun f =>
     (FactStatus.all [f.voluntarilyFormed, f.lawfullyFormed, f.servesAndSelfRegulates],
      FactStatus.all [f.stateEncouragesInsurance, f.isMutualOrOtherFisheryInsurance, f.producerParticipatesInInsurance])⟩

theorem art11_association_iff (f : Art11Facts) :
    ((art11AssociationInsuranceModel.expected f).1 = .established ↔
      f.voluntarilyFormed = .established ∧ f.lawfullyFormed = .established ∧
      f.servesAndSelfRegulates = .established) ∧
    ((art11AssociationInsuranceModel.expected f).2 = .established ↔
      f.stateEncouragesInsurance = .established ∧ f.isMutualOrOtherFisheryInsurance = .established ∧
      f.producerParticipatesInInsurance = .established) ∧
    (art11AssociationInsuranceModel.expected
      ⟨.established, .negated, .established, .established, .established, .established⟩) =
      (.negated, .established) ∧
    (art11AssociationInsuranceModel.expected
      ⟨.established, .established, .established, .established, .established, .negated⟩) =
      (.established, .negated) := by
  rcases f with ⟨v, l, s, e, m, p⟩
  refine ⟨?_, ?_, rfl, rfl⟩
  · cases v <;> cases l <;> cases s <;> simp [art11AssociationInsuranceModel, FactStatus.all, FactStatus.and]
  · cases e <;> cases m <;> cases p <;> simp [art11AssociationInsuranceModel, FactStatus.all, FactStatus.and]

@[legal_model] def art12InternationalCoopModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 12) "1"
        "国家鼓励渔业对外交流与合作，积极参与国际渔业治理，促进全球渔业资源科学养护和可持续利用。"
     methods := [.literal]
     conclusion := "对外交流合作或参与国际渔业治理并服务全球资源科学养护与可持续利用即符合第12条导向。"
     scopeNote := "国际合作原则规范。"
     externalFacts := ["是否开展对外渔业交流合作或国际治理、是否符合科学养护与可持续利用目标。"] },
   fun exchangeOrGovernance conservationGoal => exchangeOrGovernance.and conservationGoal⟩

theorem art12_coop_iff (e g : FactStatus) :
    art12InternationalCoopModel.expected e g = .established ↔ e = .established ∧ g = .established :=
  FactStatus.and_eq_established_iff e g

/-- 第13条：外国人、外国籍渔业船舶进入中国管辖水域从事渔业生产或资源调查的审批与条约适用规则。 -/
@[legal_model] def art13ForeignEntryModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 13) "1"
        "外国人、外国籍渔业船舶进入中华人民共和国管辖水域，从事渔业生产或者渔业资源调查活动，应当经国务院有关主管部门批准，并遵守本法和中华人民共和国其他有关法律、法规的规定；中华人民共和国缔结或者参加的条约、协定有规定的，按照条约、协定办理。"
     supporting :=
       [⟨art1Purposes.reading.source.atPosition (.ordinary 13) "2"
          "国务院渔业渔政主管部门对外行使渔政渔港监督管理权。",
          .relatedProvision, "第13条第2款对外行使渔政渔港监督管理权主体。"⟩]
     methods := [.literal]
     conclusion := "外国人或外国籍渔船进入中国管辖水域从事渔业生产或资源调查，须经国务院有关主管部门批准、遵守中国法律法规，且有适用条约协定时按条约协定办理。"
     scopeNote := "未经批准擅自进入触发第82条第1款处罚。"
     externalFacts := ["国务院有关主管部门批准文件、中国法律法规遵守情况、是否存在适用条约协定及条约遵守情况。"] },
   fun approved compliesDomestic hasTreaty compliesTreaty =>
     FactStatus.all [approved, compliesDomestic, hasTreaty.not.or compliesTreaty]⟩

theorem art13_foreign_entry_iff (a d ht ct : FactStatus) :
    (art13ForeignEntryModel.expected a d ht ct = .established ↔
      a = .established ∧ d = .established ∧ (ht = .negated ∨ ct = .established)) ∧
    (art13ForeignEntryModel.expected a d ht ct = .negated ↔
      a = .negated ∨ d = .negated ∨ (ht = .established ∧ ct = .negated)) ∧
    (art13ForeignEntryModel.expected a d ht ct = .undetermined ↔
      ¬ (a = .established ∧ d = .established ∧ (ht = .negated ∨ ct = .established)) ∧
      ¬ (a = .negated ∨ d = .negated ∨ (ht = .established ∧ ct = .negated))) := by
  cases a <;> cases d <;> cases ht <;> cases ct <;> decide

@[legal_model] def art14AwardModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 14) "1"
        "对在保护渔业资源、发展渔业生产、进行渔业科学技术研究开发和成果转化，以及传承渔业文化等方面成绩显著的单位和个人，按照国家有关规定给予表彰、奖励。"
     methods := [.literal]
     conclusion := "在保护资源、发展生产、科研转化或传承渔业文化等方面成绩显著且符合国家有关规定者，予以表彰奖励。"
     scopeNote := "奖励程序与等级依国家有关规定。"
     externalFacts := ["是否在上述四领域之一成绩显著、是否符合国家有关表彰奖励规定。"] },
   fun notableAchievement conformsStateRules => notableAchievement.and conformsStateRules⟩

theorem art14_award_iff (n c : FactStatus) :
    art14AwardModel.expected n c = .established ↔ n = .established ∧ c = .established :=
  FactStatus.and_eq_established_iff n c

/-- 第87条明列的七项法定术语及其核心判别结构（严格限定于《渔业法》作用域）。 -/
@[legal_model, legal_non_action] inductive Art87DefinedTerm where
  | aquaticGermplasm
  | aquaticSeedling
  | broodstock
  | fishingVesselCertificates
  | openWaters
  | fisheryWaters
  | marineRanch
  deriving DecidableEq, Repr

@[legal_model] def art87Terms : LegalModel (List Art87DefinedTerm) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 87) "1"
        "本法下列用语的含义：\n（一）水产种质资源，是指具有较高经济价值、遗传育种价值、生态保护价值和科学研究价值，可为捕捞、水产养殖以及其他人类活动所开发利用和科学研究的水生生物资源，包括水产苗种。\n（二）水产苗种，是指可直接用于繁育、增养殖（栽培）生产和科研试验、观赏的水生生物的亲本、稚体、幼体、受精卵、孢子及其遗传育种材料。\n（三）亲本，是指已达性成熟年龄的水生生物个体。\n（四）渔业船舶证书，包括渔业船舶所有权登记证书、国籍证书、检验证书和捕捞许可证。\n（五）开放水域，是指水生生物通过水的自然流通能够到达的水域，包括天然水域和与天然水域连通的人工水域。\n（六）渔业水域，是指鱼虾蟹贝类的产卵场、索饵场、越冬场、洄游通道和鱼虾蟹贝藻类以及其他水生动植物的养殖场。\n（七）海洋牧场，是指在特定海域通过采取投放人工鱼礁等措施，构建的供水生生物繁殖、生长的良好场所。"
     methods := [.literal]
     conclusion := "第87条明确界定本法专属七项核心法律术语，尤其明确“开放水域”含与天然水域连通的人工水域、“渔业船舶证书”包含四证。"
     scopeNote := "遵循法律术语相对性，仅在《渔业法》内有效。" },
   [.aquaticGermplasm, .aquaticSeedling, .broodstock, .fishingVesselCertificates,
    .openWaters, .fisheryWaters, .marineRanch]⟩

@[legal_model] def art87TermMapping : LegalModel.EnumerationMapping art87Terms where
  entries :=
    [("水产种质资源", [.aquaticGermplasm]),
     ("水产苗种", [.aquaticSeedling]),
     ("亲本", [.broodstock]),
     ("渔业船舶证书", [.fishingVesselCertificates]),
     ("开放水域", [.openWaters]),
     ("渔业水域", [.fisheryWaters]),
     ("海洋牧场", [.marineRanch])]

/-- 第87条第5项“开放水域”判定：天然水域，或与天然水域存在水体自然流通连通的人工水域均属开放水域。 -/
@[legal_model] def art87OpenWaterModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 87) "1.5"
        "（五）开放水域，是指水生生物通过水的自然流通能够到达的水域，包括天然水域和与天然水域连通的人工水域。"
     methods := [.literal]
     conclusion := "封闭隔离、与天然水域无水体自然连通的人工池塘不属开放水域；与天然水域连通的人工水域落入第51条与第81条开放水域禁投外来种范围。"
     scopeNote := "限《渔业法》第51、81条所称开放水域。"
     externalFacts := ["是否天然水域、是否与天然水域存在自然水体连通。"] },
   fun isNatural connectedToNatural => isNatural.or connectedToNatural⟩

theorem art87_open_water_iff (n c : FactStatus) :
    art87OpenWaterModel.expected n c = .established ↔ n = .established ∨ c = .established := by
  cases n <;> cases c <;> decide

/-- 第88条：省级根据需要制定休闲渔业管理办法。 -/
@[legal_model] def art88RecreationalRulesModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 88) "1"
        "省、自治区、直辖市根据需要制定休闲渔业管理办法。"
     methods := [.literal]
     conclusion := "休闲渔业管理办法的制定权限归属省、自治区、直辖市（按需制定）。"
     scopeNote := "不直接创设全国统一休闲渔业许可。"
     externalFacts := ["制定主体是否为省级层级、地方是否基于管理需要制定。"] },
   fun isProvincial hasNeed => isProvincial.and hasNeed⟩

theorem art88_recreational_iff (p n : FactStatus) :
    art88RecreationalRulesModel.expected p n = .established ↔ p = .established ∧ n = .established :=
  FactStatus.and_eq_established_iff p n

/-- 第90条：本法自2026年5月1日起施行（`20260501`）。 -/
@[legal_model] def art90InForceOn (d : Day) : Bool :=
  decide (20260501 ≤ d)

@[legal_model] def art90Model : LegalModel (Day → Bool) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 90) "1"
        "本法自2026年5月1日起施行。"
     methods := [.literal]
     conclusion := "2025年修订《渔业法》自2026年5月1日（含当日）起施行，此前尚未施行。"
     scopeNote := "仅反映第90条起算日，不判断旧法时期遗留违法行为之从旧兼从轻适用。"
     assumptions := ["日期采用 YYYYMMDD 整数表示。"] },
   art90InForceOn⟩

theorem art90_effective_day_boundary (d : Day) :
    (art90Model.expected d = true ↔ 20260501 ≤ d) ∧
    art90Model.expected 20260430 = false ∧
    art90Model.expected 20260501 = true := by
  refine ⟨?_, rfl, rfl⟩
  simp [art90Model, art90InForceOn]

/-! ## 第二部分：养殖业规划、养殖证优先权、苗种许可、二年台账与外来种防控（第15—29条） -/

/-- 第15条：鼓励生态友好、深远海与对外养殖合作。 -/
@[legal_model] def art15EcoAquacultureModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 15) "1"
        "国家鼓励单位和个人科学合理利用适于养殖的水域、滩涂发展养殖业，支持资源节约、环境友好、质量安全的养殖模式。"
     supporting :=
       [⟨art1Purposes.reading.source.atPosition (.ordinary 15) "2"
          "国家鼓励在海洋、江河、湖泊、水库等水域依法开展绿色生态增殖养殖，发展深远海养殖，开展对外养殖合作。",
          .relatedProvision, "第15条第2款绿色生态增殖、深远海养殖与对外合作。"⟩]
     methods := [.literal]
     conclusion := "适于养殖水域滩涂上的科学合理、绿色生态或深远海养殖受国家鼓励支持。"
     scopeNote := "须同时遵守第16条禁养区划定与第17条养殖证要求。"
     externalFacts := ["水域滩涂是否适于养殖、养殖模式是否符合资源节约环境友好质量安全要求。"] },
   fun suitableWater greenSafeMode => suitableWater.and greenSafeMode⟩

theorem art15_aquaculture_iff (s g : FactStatus) :
    art15EcoAquacultureModel.expected s g = .established ↔ s = .established ∧ g = .established :=
  FactStatus.and_eq_established_iff s g

/-- 第16条第3款明列的三类禁止养殖区域。 -/
@[legal_model, legal_non_action] inductive ProhibitedAquacultureZone where
  | port
  | fairway
  | offshoreSafetyZone
  | otherStatutoryProhibitedZone
  deriving DecidableEq, Repr

@[legal_model] def art16ProhibitedZones : LegalModel (List ProhibitedAquacultureZone) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 16) "3"
        "禁止在港口、航道、海上安全作业区等法律、行政法规规定的禁止养殖区域开展水产养殖。"
     supporting :=
       [⟨art1Purposes.reading.source.atPosition (.ordinary 16) "2"
          "县级以上地方人民政府应当根据需要组织编制并实施养殖水域滩涂规划，合理划定养殖区、限养区。养殖水域滩涂规划应当符合国土空间规划、流域综合规划，与防洪规划、海上交通资源规划、生态环境保护有关规划等相衔接。",
          .relatedProvision, "第16条第2款养殖水域滩涂规划与上位规划衔接。"⟩]
     methods := [.literal]
     conclusion := "港口、航道、海上安全作业区及其他法定禁养区内绝对禁止开展水产养殖。"
     scopeNote := "与第65条第1款无证养殖补办通道存在体系边界（禁养区无法通过补办养殖证合法化）。" },
   [.port, .fairway, .offshoreSafetyZone, .otherStatutoryProhibitedZone]⟩

@[legal_model] def art16ZoneMapping : LegalModel.EnumerationMapping art16ProhibitedZones where
  entries :=
    [("港口", [.port]),
     ("航道", [.fairway]),
     ("海上安全作业区", [.offshoreSafetyZone]),
     ("法律、行政法规规定的禁止养殖区域", [.otherStatutoryProhibitedZone])]

@[legal_model] def art16AquacultureBanModel :
    LegalModel (Option ProhibitedAquacultureZone → FactStatus → FactStatus) :=
  ⟨{ source := art16ProhibitedZones.reading.source
     supporting := art16ProhibitedZones.reading.supporting
     methods := [.literal]
     conclusion := "一旦落入任一禁养区并开展水产养殖，即违反第16条第3款绝对禁令。"
     scopeNote := "未落入禁养区仍须核查限养区条件与养殖证。"
     externalFacts := ["是否处于禁养区及是否开展水产养殖活动。"] },
   fun zone conductsAquaculture =>
     match zone with
     | some _ => conductsAquaculture
     | none => .negated⟩

theorem art16_prohibited_zone_iff (z : Option ProhibitedAquacultureZone) (c : FactStatus) :
    (art16AquacultureBanModel.expected z c = .established ↔ z.isSome = true ∧ c = .established) ∧
    (∀ zone, art16AquacultureBanModel.expected (some zone) c = c) ∧
    art16AquacultureBanModel.expected none c = .negated := by
  refine ⟨?_, fun _ => rfl, rfl⟩
  cases z <;> cases c <;> simp [art16AquacultureBanModel]

/-- 第17条第2款明列的四类优先核发养殖证的当地渔业生产者情形。 -/
@[legal_model, legal_non_action] inductive AquaculturePriorityGround where
  | primaryLivelihood
  | captureToAquacultureTransition
  | planAdjustmentRelocation
  | otherStatutoryGround
  deriving DecidableEq, Repr

@[legal_model] def art17PriorityGrounds : LegalModel (List AquaculturePriorityGround) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 17) "2"
        "县级以上地方人民政府在核发养殖证时，应当优先安排具有下列情形之一的当地渔业生产者从事养殖生产：\n（一）以水域、滩涂养殖生产为主要生活来源；\n（二）因渔业产业结构调整，由捕捞业转产从事养殖业；\n（三）因养殖水域滩涂规划调整，需要另行安排养殖水域、滩涂从事养殖生产；\n（四）法律、法规规定的其他情形。"
     supporting :=
       [⟨art1Purposes.reading.source.atPosition (.ordinary 17) "1"
          "单位和个人使用国家所有的水域、滩涂从事养殖生产的，应当向县级以上地方人民政府渔业渔政主管部门提出申请，由本级人民政府核发养殖证，合理确定养殖期限，许可其使用该水域、滩涂从事养殖生产。核发养殖证的具体办法由国务院规定。",
          .relatedProvision, "第17条第1款国有水域养殖证申请与本级政府核发程序。"⟩,
        ⟨art1Purposes.reading.source.atPosition (.ordinary 17) "3"
          "集体所有或者国家所有由农村集体经济组织使用的水域、滩涂，可以由个人或者单位依照有关法律、法规的规定承包，从事养殖生产。",
          .relatedProvision, "第17条第3款集体水域承包经营途径。"⟩]
     methods := [.literal]
     conclusion := "第17条第2款列明四项优先安排当地渔业生产者核发养殖证的法定情形。"
     scopeNote := "限于国有水域滩涂养殖证核发，且须属当地渔业生产者。" },
   [.primaryLivelihood, .captureToAquacultureTransition, .planAdjustmentRelocation, .otherStatutoryGround]⟩

@[legal_model] def art17PriorityMapping : LegalModel.EnumerationMapping art17PriorityGrounds where
  entries :=
    [("以水域、滩涂养殖生产为主要生活来源", [.primaryLivelihood]),
     ("由捕捞业转产从事养殖业", [.captureToAquacultureTransition]),
     ("因养殖水域滩涂规划调整，需要另行安排养殖水域、滩涂从事养殖生产", [.planAdjustmentRelocation]),
     ("法律、法规规定的其他情形", [.otherStatutoryGround])]

@[legal_model] def art17PriorityModel :
    LegalModel (FactStatus → (AquaculturePriorityGround → FactStatus) → FactStatus) :=
  ⟨{ source := art17PriorityGrounds.reading.source
     supporting := art17PriorityGrounds.reading.supporting
     methods := [.literal]
     conclusion := "属当地渔业生产者且具备四项法定优先情形之一的，县级以上地方政府核发养殖证时应当优先安排。"
     scopeNote := "仅核法定优先资格，具体顺序竞争规则由国务院养殖证核发办法细化。"
     externalFacts := ["申请人是否属当地渔业生产者、是否具备第17条第2款四项情形之一。"] },
   fun isLocalProducer grounds =>
     isLocalProducer.and
       ((((grounds .primaryLivelihood).or (grounds .captureToAquacultureTransition)).or
         (grounds .planAdjustmentRelocation)).or (grounds .otherStatutoryGround))⟩

theorem art17_priority_iff (loc : FactStatus) (g : AquaculturePriorityGround → FactStatus) :
    art17PriorityModel.expected loc g = .established ↔
      loc = .established ∧
      (g .primaryLivelihood = .established ∨ g .captureToAquacultureTransition = .established ∨
       g .planAdjustmentRelocation = .established ∨ g .otherStatutoryGround = .established) := by
  change loc.and ((((g .primaryLivelihood).or (g .captureToAquacultureTransition)).or
    (g .planAdjustmentRelocation)).or (g .otherStatutoryGround)) = .established ↔ _
  rw [FactStatus.and_eq_established_iff]
  cases loc <;> cases g .primaryLivelihood <;> cases g .captureToAquacultureTransition <;>
    cases g .planAdjustmentRelocation <;> cases g .otherStatutoryGround <;> decide

/-- 第18条：养殖水域滩涂使用争议解决前，任何一方不得破坏养殖生产。 -/
@[legal_model] def art18DisputeStandstillModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 18) "1"
        "单位和个人因使用水域、滩涂从事养殖生产发生争议的，依照有关法律规定处理；争议解决前，任何一方不得破坏养殖生产。"
     methods := [.literal]
     conclusion := "养殖水域滩涂使用争议未解决前，任何一方实施破坏养殖生产行为即违反第18条禁令。"
     scopeNote := "无论该方最终是否享有使用权，争议未决前均不得破坏既有养殖生产。"
     externalFacts := ["水域滩涂使用争议是否处于未解决状态、当事人是否实施破坏养殖生产行为。"] },
   fun disputePending disruptsProduction => disputePending.and disruptsProduction⟩

theorem art18_dispute_standstill_iff (p d : FactStatus) :
    art18DisputeStandstillModel.expected p d = .established ↔ p = .established ∧ d = .established :=
  FactStatus.and_eq_established_iff p d

/-- 第19条：公共利益依法变更或撤回养殖证造成财产损失的公平合理补偿义务。 -/
@[legal_model] def art19CompensationModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 19) "1"
        "县级以上地方人民政府因公共利益需要依法变更或者撤回养殖证，给单位或者个人造成财产损失的，应当给予公平、合理的补偿。"
     supporting :=
       [⟨art1Purposes.reading.source.atPosition (.ordinary 19) "2"
          "征收集体所有的水域、滩涂的，依照有关土地管理的法律、行政法规的规定办理。",
          .relatedProvision, "第19条第2款集体水域滩涂征收转致土地管理法。"⟩]
     methods := [.literal]
     conclusion := "因公共利益依法变更或撤回养殖证且给持证人造成财产损失的，县级以上地方政府应当给予公平、合理补偿。"
     scopeNote := "仅核补偿义务触发要件，不裁量具体补偿计算标准。"
     externalFacts := ["是否因公共利益依法变更或撤回养殖证、是否造成持证人财产损失、主体是否县级以上地方政府。"] },
   fun publicInterestAct causedLoss countyPlusGov =>
     FactStatus.all [publicInterestAct, causedLoss, countyPlusGov]⟩

theorem art19_compensation_iff (p l g : FactStatus) :
    art19CompensationModel.expected p l g = .established ↔
      p = .established ∧ l = .established ∧ g = .established := by
  change FactStatus.all [p, l, g] = .established ↔ _
  simp only [FactStatus.all, FactStatus.and_eq_established_iff, and_true]

/-- 第20、21条：水产品生产基地、重要养殖水域滩涂保护及水产种质资源保种场确定。 -/
@[legal_model] def art20ProtectionBaseModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 20) "1"
        "县级以上地方人民政府应当采取措施，加强对水产品生产基地和重要养殖水域、滩涂的保护。"
     methods := [.literal]
     conclusion := "县级以上地方政府须对水产品生产基地及重要养殖水域滩涂采取保护措施。"
     scopeNote := "属地方政府保护职责条款。"
     externalFacts := ["是否县级以上地方政府、是否采取保护措施。"] },
   fun countyPlusGov measuresTaken => countyPlusGov.and measuresTaken⟩

theorem art20_base_protection_iff (g m : FactStatus) :
    art20ProtectionBaseModel.expected g m = .established ↔ g = .established ∧ m = .established :=
  FactStatus.and_eq_established_iff g m

@[legal_model] def art21GermplasmFarmModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 21) "1"
        "省级以上人民政府渔业渔政主管部门应当根据水产种质资源保护的需要，确定水产种质资源保种场，加强水产原种和优良品种的保护。"
     methods := [.literal]
     conclusion := "确定水产种质资源保种场的法定权限层级为省级以上人民政府渔业渔政主管部门。"
     scopeNote := "市县级部门无权单独确定省级以上法定保种场。"
     externalFacts := ["机关是否省级以上渔业渔政主管部门、是否存在种质资源保护需要。"] },
   fun provincialPlusDept protectionNeed => provincialPlusDept.and protectionNeed⟩

theorem art21_germplasm_farm_iff (d n : FactStatus) :
    art21GermplasmFarmModel.expected d n = .established ↔ d = .established ∧ n = .established :=
  FactStatus.and_eq_established_iff d n

/-- 第22条：水产新品种审定公告推广，及水产苗种生产许可与自育自用豁免。 -/
@[legal_model] structure Art22SeedlingFacts where
  isNewVarietyPromotion : FactStatus
  committeeApproved : FactStatus
  stateCouncilDeptAnnounced : FactStatus
  isSeedlingProduction : FactStatus
  selfBredSelfUsed : FactStatus
  hasCountyPlusSeedlingLicense : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art22Model : LegalModel (Art22SeedlingFacts → FactStatus × FactStatus) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 22) "3"
        "从事水产苗种生产活动，应当取得县级以上地方人民政府渔业渔政主管部门核发的水产苗种生产许可证。但是，渔业生产者自育、自用水产苗种的除外。"
     supporting :=
       [⟨art1Purposes.reading.source.atPosition (.ordinary 22) "2"
          "水产新品种应当经全国水产品种审定委员会审定，由国务院渔业渔政主管部门公告后推广。水产新品种审定办法由国务院渔业渔政主管部门制定。",
          .relatedProvision, "第22条第2款水产新品种审定公告推广。"⟩]
     methods := [.literal, .systematic]
     conclusion := "首项核水产新品种推广须经全国水产品种审定委员会审定并由国务院渔业渔政主管部门公告；次项核水产苗种生产原则上须持县级以上地方渔业主管部门核发之许可证，但渔业生产者自育自用除外。"
     scopeNote := "未持证生产或生产经营未经审定新品种苗种的法律责任见第66条第1款。"
     externalFacts := ["是否推广水产新品种、审定公告情况、是否从事苗种生产、是否自育自用及持证情况。"] },
   fun f =>
     (f.isNewVarietyPromotion.not.or (f.committeeApproved.and f.stateCouncilDeptAnnounced),
      f.isSeedlingProduction.not.or (f.selfBredSelfUsed.or f.hasCountyPlusSeedlingLicense))⟩

theorem art22_seedling_exemption_and_license_iff (f : Art22SeedlingFacts) :
    ((art22Model.expected f).1 = .established ↔
      f.isNewVarietyPromotion = .negated ∨
      (f.committeeApproved = .established ∧ f.stateCouncilDeptAnnounced = .established)) ∧
    ((art22Model.expected f).2 = .established ↔
      f.isSeedlingProduction = .negated ∨
      f.selfBredSelfUsed = .established ∨ f.hasCountyPlusSeedlingLicense = .established) ∧
    (art22Model.expected ⟨.established, .established, .negated, .negated, .negated, .negated⟩).1 = .negated := by
  rcases f with ⟨prom, app, ann, prod, selfB, lic⟩
  refine ⟨?_, ?_, rfl⟩
  · cases prom <;> cases app <;> cases ann <;> simp [art22Model, FactStatus.not, FactStatus.or, FactStatus.and]
  · cases prod <;> cases selfB <;> cases lic <;> simp [art22Model, FactStatus.not, FactStatus.or, FactStatus.and]

/-- 第23、24条：水产苗种国内销售运输检疫、进出口检疫与转基因水产苗种安全性评价。 -/
@[legal_model] def art23QuarantineModel : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 23) "1"
        "销售或者运输水产苗种，应当依照有关动植物检疫的法律、行政法规的规定实施检疫。"
     methods := [.literal]
     conclusion := "销售或运输水产苗种任一情形发生时，须依法实施动植物检疫。"
     scopeNote := "具体检疫程序与违检罚则转致《动物防疫法》《进出境动植物检疫法》等。"
     externalFacts := ["是否销售水产苗种、是否运输水产苗种、是否依法实施检疫。"] },
   fun sold transported quarantined => (sold.or transported).not.or quarantined⟩

theorem art23_quarantine_iff (s t q : FactStatus) (h : s = .established ∨ t = .established) :
    art23QuarantineModel.expected s t q = .established ↔ q = .established := by
  change (s.or t).not.or q = .established ↔ _
  rcases h with rfl | rfl
  · cases t <;> cases q <;> decide
  · cases s <;> cases q <;> decide

@[legal_model] def art24ImportExportGmoModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 24) "1"
        "水产苗种的进口、出口，应当依照有关进出境动植物检疫的法律、行政法规的规定实施检疫，防止病害传入境内和传出境外，加强生态安全风险防控。"
     supporting :=
       [⟨art1Purposes.reading.source.atPosition (.ordinary 24) "2"
          "引进转基因水产苗种，应当按照国务院有关规定进行安全性评价。",
          .relatedProvision, "第24条第2款引进转基因水产苗种安全性评价。"⟩]
     methods := [.literal]
     conclusion := "进出口水产苗种须依法实施进出境检疫；引进转基因水产苗种须另按国务院有关规定进行安全性评价。"
     scopeNote := "种质资源进出口另须核对第42条第3款审批与首次进口生物安全风险评估。"
     externalFacts := ["是否进出口苗种、是否依法检疫、是否引进转基因苗种、是否完成安全性评价。"] },
   fun isImportExport quarantined isGmoIntro gmoEvaluated =>
     (isImportExport.not.or quarantined).and (isGmoIntro.not.or gmoEvaluated)⟩

theorem art24_gmo_and_quarantine_iff (q e : FactStatus) :
    art24ImportExportGmoModel.expected .established q .established e = .established ↔
      q = .established ∧ e = .established := by
  cases q <;> cases e <;> decide

/-- 第25、26、27条：病害防治指导、禁用投入品禁令与养殖尾水排放环保义务。 -/
@[legal_model] def art25GuidanceModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 25) "1"
        "县级以上人民政府渔业渔政主管部门应当加强对养殖生产的技术指导和病害防治工作。"
     methods := [.literal]
     conclusion := "县级以上渔业渔政主管部门负有养殖技术指导和病害防治职责。"
     scopeNote := "行政服务与指导职责条款。"
     externalFacts := ["是否开展技术指导、是否开展病害防治工作。"] },
   fun techGuidance diseaseControl => techGuidance.and diseaseControl⟩

theorem art25_guidance_iff (t d : FactStatus) :
    art25GuidanceModel.expected t d = .established ↔ t = .established ∧ d = .established :=
  FactStatus.and_eq_established_iff t d

@[legal_model, legal_non_action] inductive BannedAquacultureInput where
  | bait
  | feed
  | feedAdditive
  | drug
  | otherToxicHarmful
  deriving DecidableEq, Repr

@[legal_model] def art26BannedInputs : LegalModel (List BannedAquacultureInput) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 26) "1"
        "从事养殖生产、运输、销售等活动，应当遵守本法和有关农产品质量安全、食品安全的法律、法规的规定，不得使用国家禁止使用的饵料、饲料、饲料添加剂、药物或者其他有毒有害物质，保障水产品质量安全。"
     methods := [.literal]
     conclusion := "养殖生产、运输、销售全环节禁止使用国家禁用的饵料、饲料、饲料添加剂、药物或其他有毒有害物质。"
     scopeNote := "违法后果依第80条转致农产品质量安全法、食品安全法等处罚。" },
   [.bait, .feed, .feedAdditive, .drug, .otherToxicHarmful]⟩

@[legal_model] def art26InputMapping : LegalModel.EnumerationMapping art26BannedInputs where
  entries :=
    [("饵料", [.bait]),
     ("饲料", [.feed]),
     ("饲料添加剂", [.feedAdditive]),
     ("药物", [.drug]),
     ("其他有毒有害物质", [.otherToxicHarmful])]

@[legal_model] def art26BreachModel : LegalModel ((BannedAquacultureInput → FactStatus) → FactStatus) :=
  ⟨{ source := art26BannedInputs.reading.source
     methods := [.literal]
     conclusion := "使用上述五类禁用物质中任一种即违反第26条质量安全禁令。"
     scopeNote := "须以国家禁用目录或有毒有害属性外部核定为准。"
     externalFacts := ["各禁用投入品实际使用事实。"] },
   fun used =>
     ((((used .bait).or (used .feed)).or (used .feedAdditive)).or (used .drug)).or (used .otherToxicHarmful)⟩

theorem art26_banned_input_iff (u : BannedAquacultureInput → FactStatus) :
    art26BreachModel.expected u = .established ↔
      u .bait = .established ∨ u .feed = .established ∨ u .feedAdditive = .established ∨
      u .drug = .established ∨ u .otherToxicHarmful = .established := by
  change ((((u .bait).or (u .feed)).or (u .feedAdditive)).or (u .drug)).or (u .otherToxicHarmful) = .established ↔ _
  cases u .bait <;> cases u .feed <;> cases u .feedAdditive <;> cases u .drug <;> cases u .otherToxicHarmful <;> decide

@[legal_model] def art27TailwaterModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 27) "1"
        "从事养殖生产应当保护水域、滩涂生态环境，科学确定养殖密度、规模等，合理投饵、投饲、使用药物，养殖排放尾水应当符合有关污染物排放标准，不得造成水域、滩涂的环境污染、生态破坏。"
     methods := [.literal]
     conclusion := "养殖排放尾水须符合有关污染物排放标准且不得造成水域滩涂环境污染或生态破坏。"
     scopeNote := "造成生态环境破坏或渔业污染事故的处罚转致见第80条。"
     externalFacts := ["尾水排放是否符合污染物排放标准、是否造成水域滩涂污染或生态破坏。"] },
   fun tailwaterCompliant causedPollutionOrDamage =>
     tailwaterCompliant.and causedPollutionOrDamage.not⟩

theorem art27_tailwater_iff (t p : FactStatus) :
    art27TailwaterModel.expected t p = .established ↔ t = .established ∧ p = .negated := by
  cases t <;> cases p <;> decide

/-- 第28条台账义务主体类别（严格区分“水产苗种生产者”、“从事水产养殖的单位”与“个人养殖户”）。 -/
@[legal_model, legal_non_action] inductive Art28RecordActor where
  | seedlingProducer
  | aquacultureUnit
  | individualAquacultureFarmer
  deriving DecidableEq, Repr

attribute [legal_auxiliary "非水产苗种生产者且非单位的个人水产养殖户，用于刻画第28条与第66条第2款法定主体边界"] Art28RecordActor.individualAquacultureFarmer

@[legal_model] def art28ObligatedActors : LegalModel (List Art28RecordActor) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 28) "1"
        "水产苗种生产者、从事水产养殖的单位应当按照国务院渔业渔政主管部门的规定，如实记录水产苗种亲本引种和培育、苗种繁育生产、疫病防控、用药、投入品使用、产品销售等信息，并至少保存二年。"
     methods := [.literal]
     conclusion := "第28条将如实记录并至少保存二年的法定义务主体限定为水产苗种生产者与从事水产养殖的单位，未纳入非苗种生产者的个体养殖户。"
     scopeNote := "遵循文义忠实；个体养殖户可另受农产品质量安全法等一般规制，不自动扩大第28条及第66条第2款射程。" },
   [.seedlingProducer, .aquacultureUnit]⟩

@[legal_model] def art28ActorMapping : LegalModel.EnumerationMapping art28ObligatedActors where
  entries :=
    [("水产苗种生产者", [.seedlingProducer]),
     ("从事水产养殖的单位", [.aquacultureUnit])]

/-- 第28条“至少保存二年”之精确公历期限计算（使用 `CnLaw.Kernel.TimePeriod`，杜绝730天近似）：
返回记录日期 `recordDay` 起满二年之最末必保日（`PeriodSpec.years 2`，不含起算日、不顺延）。 -/
@[legal_model] def art28MinRetentionEndDate (recordDay : Ymd) : TimeOutcome Ymd :=
  computePeriodEnd recordDay (.years 2) .excludeStartDay .noRollover (fun _ => .workday)

/-- 判断主体 `actor` 在基准记录日 `recordDay` 形成台账并实际保存至截止日 `retainedUntil` 时，
是否符合第28条“如实记录并至少保存二年”义务（合规返回 `.established`，未如实记录或早于最末必保日销毁/停存返回 `.negated`，
日期无效或如实记录状态未查明且保存达期时返回 `.undetermined`；不属于本条义务主体的个体养殖户返回 `.established`）。 -/
@[legal_model] def art28RecordCompliant (actor : Art28RecordActor) (truthfullyRecorded : FactStatus)
    (recordDay retainedUntil : Ymd) : FactStatus :=
  if !art28ObligatedActors.expected.contains actor then
    .established
  else
    match art28MinRetentionEndDate recordDay with
    | .unknown _ => .undetermined
    | .determined minEnd =>
      if !retainedUntil.valid then .undetermined
      else truthfullyRecorded.and (FactStatus.ofBool (minEnd.le retainedUntil))

@[legal_model] def art28Model :
    LegalModel (Art28RecordActor → FactStatus → Ymd → Ymd → FactStatus) :=
  ⟨{ source := art28ObligatedActors.reading.source
     methods := [.literal, .systematic]
     conclusion := "水产苗种生产者与从事水产养殖的单位须如实记录信息，并至少保存至公历满二年届满日（含跨越闰年2月29日之精确日历计算）。"
     scopeNote := "起算日依民法典第201条一般规则按公历自然年排除起算日计算；如国务院渔业渔政主管部门另定起算节点，按对应规定输入 `recordDay`。"
     assumptions := ["采用 Kernel.TimePeriod 精确公历自然年（PeriodSpec.years 2），不采用730天固定近似。"]
     externalFacts := ["主体身份、是否如实记录、记录基准日期与实际保存截止日期。"] },
   art28RecordCompliant⟩

/-- 第28条精确公历保存全称边界与闰年算例定理：
1. 全称锁定任意主体、如实记录状态、记录基准日及实际保存截止日与 `computePeriodEnd recordDay (.years 2)` 的比较及无效日期分支；
2. 2026-05-01 起跨 2028 闰年须保存至 2028-05-01（共 731 天），2028-04-30 销毁违规；2026-06-01 起须保存至 2028-06-01，2028-05-31 销毁违规；
3. 注：2024-02-29 例仅作闰日公历计算测试（截齐至 2026-02-28），不据此认定 2026-05-01 新法施行前的违法责任。 -/
theorem art28_two_year_calendar_leap_boundaries (actor : Art28RecordActor)
    (truthful : FactStatus) (recordDay retainedUntil : Ymd) :
    art28Model.expected actor truthful recordDay retainedUntil =
      (if actor = .individualAquacultureFarmer then .established
       else
         match computePeriodEnd recordDay (.years 2) .excludeStartDay .noRollover (fun _ => .workday) with
         | .unknown _ => .undetermined
         | .determined minEnd =>
           if !retainedUntil.valid then .undetermined
           else truthful.and (FactStatus.ofBool (minEnd.le retainedUntil))) ∧
    art28Model.expected .aquacultureUnit .established ⟨2026, 5, 1⟩ ⟨2028, 4, 30⟩ = .negated ∧
    art28Model.expected .aquacultureUnit .established ⟨2026, 5, 1⟩ ⟨2028, 5, 1⟩ = .established ∧
    art28Model.expected .aquacultureUnit .established ⟨2026, 6, 1⟩ ⟨2028, 5, 31⟩ = .negated ∧
    art28Model.expected .aquacultureUnit .established ⟨2026, 6, 1⟩ ⟨2028, 6, 1⟩ = .established ∧
    art28Model.expected .aquacultureUnit .established ⟨2026, 2, 30⟩ ⟨2028, 6, 1⟩ = .undetermined ∧
    art28Model.expected .aquacultureUnit .established ⟨2026, 6, 1⟩ ⟨2028, 2, 30⟩ = .undetermined ∧
    art28Model.expected .seedlingProducer .established ⟨2024, 2, 29⟩ ⟨2026, 2, 27⟩ = .negated ∧
    art28Model.expected .seedlingProducer .established ⟨2024, 2, 29⟩ ⟨2026, 2, 28⟩ = .established ∧
    art28Model.expected .individualAquacultureFarmer .negated ⟨2026, 5, 1⟩ ⟨2026, 5, 2⟩ = .established := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases actor <;> simp [art28Model, art28RecordCompliant, art28ObligatedActors, art28MinRetentionEndDate]

/-- 第29条：养殖水生外来种、杂交种的三项法定义务（备案、应急预案、必要防护措施）。 -/
@[legal_model] def art29AlienBreedingModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 29) "1"
        "养殖水生外来种、杂交种，应当向县级以上地方人民政府渔业渔政主管部门备案，制定应急处置预案，采取必要的防护措施，防止物种逃逸造成生态安全风险。"
     methods := [.literal]
     conclusion := "养殖水生外来种或杂交种须同时履行向县级以上地方渔业主管部门备案、制定应急处置预案和采取必要防逃逸措施三项义务。"
     scopeNote := "违反本条的行政责任见第67条。"
     externalFacts := ["是否养殖水生外来种或杂交种、是否备案、是否制定应急预案、是否采取必要防护措施。"] },
   fun isAlienOrHybrid filed emergencyPlan preventionMeasures =>
     isAlienOrHybrid.not.or (FactStatus.all [filed, emergencyPlan, preventionMeasures])⟩

theorem art29_alien_breeding_iff (f p m : FactStatus) :
    art29AlienBreedingModel.expected .established f p m = .established ↔
      f = .established ∧ p = .established ∧ m = .established := by
  change FactStatus.negated.or (FactStatus.all [f, p, m]) = .established ↔ _
  have h (x : FactStatus) : FactStatus.negated.or x = x := by cases x <;> rfl
  simp only [h, FactStatus.all, FactStatus.and_eq_established_iff, and_true]

/-! ## 第三部分：养殖业法律责任与反隐藏边界证明（第65—67条） -/

/-- 第65条第2款“荒芜满一年”精确公历期限计算（使用 `CnLaw.Kernel.TimePeriod`，拒绝365天近似）。 -/
@[legal_model] def art65OneYearIdleEnd (idleStart : Ymd) : TimeOutcome Ymd :=
  computePeriodEnd idleStart (.years 1) .excludeStartDay .noRollover (fun _ => .workday)

/-- 第65条第1款与第2款结果结构：
- `art65p1ForceDemolish`：未持证使用国有水域养殖且逾期不改正 → 依法强制拆除、代为恢复原状；
- `art65p2RevokeAndFineTriggered`：无正当理由荒芜满一年且责令限期开发后逾期未开发 → 吊销养殖证，可以并处5万元以下罚款；
- `art65p2FineAdmissible`：裁量罚款允许 0 分至 5,000,000 分（1元 = 100分）。 -/
@[legal_model] structure Art65Outcome where
  art65p1ForceDemolish : FactStatus
  art65p2RevokeAndFineTriggered : FactStatus
  art65p2FineAdmissible : Bool
  deriving DecidableEq, Repr

@[legal_model] def art65Model :
    LegalModel (FactStatus → FactStatus → FactStatus → Ymd → Ymd → FactStatus → Nat → Art65Outcome) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 65) "1"
        "未依法取得养殖证擅自在国家所有的水域、滩涂从事养殖生产的，责令限期改正，补办养殖证或者拆除养殖设施并恢复原状；逾期不改正的，依法强制拆除、代为恢复原状，所需费用由违法者承担。"
     supporting :=
       [⟨art1Purposes.reading.source.atPosition (.ordinary 65) "2"
          "使用国家所有的水域、滩涂从事养殖生产，无正当理由使水域、滩涂荒芜满一年的，由发放养殖证的机关责令限期开发利用；逾期未开发利用的，吊销养殖证，可以并处五万元以下的罚款。",
          .relatedProvision, "第65条第2款荒芜满一年吊销养殖证及5万元以下裁量罚款。"⟩,
        ⟨art16ProhibitedZones.reading.source, .relatedProvision, "对照第16条第3款禁止养殖区域无法补办养殖证之边界。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第1款对无证占用国有水域养殖先责令限期补办或拆除，逾期方可强制拆除并追偿费用（且未设独立罚款）；第2款须无正当理由荒芜满公历一年并经责令限期开发逾期未履行，方触发吊销养殖证与0—5000000分裁量罚款。"
     scopeNote := "第16条第3款港口、航道、海上安全作业区等禁养区内养殖无法通过补办养殖证改正，且第六章未单设针对第16条第3款之定额罚款，海事交通法规衔接留待法学复核。"
     assumptions := ["“满一年”采用 Kernel.TimePeriod 公历自然年（PeriodSpec.years 1）；罚款以整数分计，“可以并处五万元以下”含0分。"]
     externalFacts := ["是否无证国有水域养殖、是否逾期不改、是否无正当理由荒芜、荒芜起止日、是否逾期未开发利用。"] },
   fun unlicensedStateWater p1Overdue noJustCause idleStart checkDay p2Overdue fineFen =>
     let reachedOneYear : FactStatus :=
       match art65OneYearIdleEnd idleStart with
       | .unknown _ => .undetermined
       | .determined endDay =>
         if !checkDay.valid then .undetermined
         else FactStatus.ofBool (endDay.le checkDay)
     { art65p1ForceDemolish := unlicensedStateWater.and p1Overdue
       art65p2RevokeAndFineTriggered := FactStatus.all [noJustCause, reachedOneYear, p2Overdue]
       art65p2FineAdmissible := decide (fineFen ≤ 5_000_000) }⟩

/-- 第65条精确公历一年荒芜、全称吊证判定与裁量零元边界定理：
1. 全称将强拆、吊证触发（连接独立 `computePeriodEnd s (.years 1)` 比较、必要事实与无效日期分支）及 0—500 万分罚款区间全部锁定；
2. 跨越 2028 闰年时 2027-05-01 起算满一年为 2028-05-01（366天），2028-04-30 未满；平年 2028-05-01 起算 2029-05-01 满一年；无效日期返回 `.undetermined`。 -/
theorem art65_leap_year_and_fine_boundary :
    (art65Model.expected .negated .negated .established ⟨2027, 5, 1⟩ ⟨2028, 4, 30⟩ .established 0).art65p2RevokeAndFineTriggered = .negated ∧
    (art65Model.expected .negated .negated .established ⟨2027, 5, 1⟩ ⟨2028, 5, 1⟩ .established 0).art65p2RevokeAndFineTriggered = .established ∧
    (art65Model.expected .negated .negated .established ⟨2028, 5, 1⟩ ⟨2029, 5, 1⟩ .established 0).art65p2RevokeAndFineTriggered = .established ∧
    (art65Model.expected .negated .negated .established ⟨2028, 2, 30⟩ ⟨2029, 5, 1⟩ .established 0).art65p2RevokeAndFineTriggered = .undetermined ∧
    (art65Model.expected .negated .negated .established ⟨2028, 5, 1⟩ ⟨2029, 2, 30⟩ .established 0).art65p2RevokeAndFineTriggered = .undetermined ∧
    (art65Model.expected .negated .negated .established ⟨2027, 5, 1⟩ ⟨2028, 5, 1⟩ .established 0).art65p2FineAdmissible = true ∧
    (art65Model.expected .negated .negated .established ⟨2027, 5, 1⟩ ⟨2028, 5, 1⟩ .established 5_000_000).art65p2FineAdmissible = true ∧
    (art65Model.expected .negated .negated .established ⟨2027, 5, 1⟩ ⟨2028, 5, 1⟩ .established 5_000_001).art65p2FineAdmissible = false ∧
    (∀ u p1 nj s c p2 f,
      ((art65Model.expected u p1 nj s c p2 f).art65p1ForceDemolish = .established ↔
        u = .established ∧ p1 = .established) ∧
      (art65Model.expected u p1 nj s c p2 f).art65p2RevokeAndFineTriggered =
        FactStatus.all
          [nj,
           (match computePeriodEnd s (.years 1) .excludeStartDay .noRollover (fun _ => .workday) with
            | .unknown _ => .undetermined
            | .determined endDay =>
              if !c.valid then .undetermined else FactStatus.ofBool (endDay.le c)),
           p2] ∧
      ((art65Model.expected u p1 nj s c p2 f).art65p2FineAdmissible = true ↔ f ≤ 5_000_000)) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro u p1 nj s c p2 f
  exact ⟨FactStatus.and_eq_established_iff u p1, rfl, by simp [art65Model]⟩

/-- 第66条：无证生产苗种或生产经营未经审定新品种（1—10倍苗种价值必处罚款）与未保存记录（逾期2,000—20,000元必处）。 -/
@[legal_model] def art66p1FineAdmissibleFen (seedlingValueFen fineFen : Nat) : Bool :=
  decide (seedlingValueFen ≤ fineFen ∧ fineFen ≤ 10 * seedlingValueFen)

@[legal_model] def art66p2FineAdmissibleFen (fineFen : Nat) : Bool :=
  decide (200_000 ≤ fineFen ∧ fineFen ≤ 2_000_000)

@[legal_model] def art66Model :
    LegalModel (FactStatus → FactStatus → Nat → Nat → Art28RecordActor → FactStatus → Nat →
      (FactStatus × Bool) × (FactStatus × Bool)) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 66) "1"
        "未依法取得水产苗种生产许可证从事水产苗种生产活动或者生产、经营未经审定的水产新品种苗种的，责令停止违法行为，没收水产苗种和违法所得，并处水产苗种价值一倍以上十倍以下的罚款。"
     supporting :=
       [⟨art1Purposes.reading.source.atPosition (.ordinary 66) "2"
          "水产苗种生产者、从事水产养殖的单位未按照规定如实记录并保存相关信息的，责令限期改正；逾期不改正的，处二千元以上二万元以下的罚款。",
          .relatedProvision, "第66条第2款台账记录罚则。"⟩,
        ⟨art28ObligatedActors.reading.source, .relatedProvision, "第28条台账义务主体范围。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第1款仅以“水产苗种价值一倍以上十倍以下”为罚款幅度且未设已核定零值或低值情形下的兜底定额；第2款仅适用于苗种生产者与养殖单位，逾期不改正处200000至2000000分必处罚款。"
     scopeNote := "第1款金额入口仅接收已核定的涉案水产苗种价值（Nat 整数分）；价值尚未核定或无法核定时暂不进入本金额区间判断，不得径行折算为零值。仅在涉案水产苗种经核定价值确为零（如尚未育出成品苗种或已灭失无残值）时，法定一倍至十倍区间塌缩至[0, 0]，揭示缺乏定额兜底之立法技术边界，交由法学复核。"
     assumptions := ["金额以整数分（Nat）精确计算，“以上”“以下”含本数；第1款输入仅限已核定苗种价值，未核值不进入该倍数区间判定。"] },
   fun unlicensedSeedling unapprovedVariety seedlingValueFen p1FineFen actor p2Overdue p2FineFen =>
     let p1Hit := unlicensedSeedling.or unapprovedVariety
     let p2Subject := FactStatus.ofBool (art28ObligatedActors.expected.contains actor)
     ((p1Hit, art66p1FineAdmissibleFen seedlingValueFen p1FineFen),
      (p2Subject.and p2Overdue, art66p2FineAdmissibleFen p2FineFen))⟩

/-- 反隐藏零值塌缩与主体及罚款全称边界定理（第66条）：
1. 第1款对任意已核定苗种价值精确刻画 `[sv, 10 * sv]` 分区间；仅当已核定苗种价值确为 `0` 分时，任意正数罚款（`0 < p1Fine`）均超出“价值十倍以下”法定上限，无定额兜底（未核定价值不进入此金额判定，不视作零值）；
2. 第2款对任意主体与逾期状态三态锁定触发条件（仅苗种生产者与养殖单位触发，个人养殖户一律为 `.negated`），且对任意分值充要锁定 `[200_000, 2_000_000]` 分闭区间。 -/
theorem art66_zero_value_collapse_and_p2_bounds
    (u v : FactStatus) (sv p1Fine : Nat)
    (actor : Art28RecordActor) (p2Overdue : FactStatus) (p2Fine : Nat) :
    ((art66Model.expected u v sv p1Fine actor p2Overdue p2Fine).1.1 = .established ↔
      u = .established ∨ v = .established) ∧
    ((art66Model.expected u v sv p1Fine actor p2Overdue p2Fine).1.2 = true ↔
      sv ≤ p1Fine ∧ p1Fine ≤ 10 * sv) ∧
    (0 < p1Fine → (art66Model.expected u v 0 p1Fine actor p2Overdue p2Fine).1.2 = false) ∧
    ((art66Model.expected u v sv p1Fine actor p2Overdue p2Fine).2.1 = .established ↔
      (actor = .seedlingProducer ∨ actor = .aquacultureUnit) ∧ p2Overdue = .established) ∧
    ((art66Model.expected u v sv p1Fine actor p2Overdue p2Fine).2.1 = .negated ↔
      actor = .individualAquacultureFarmer ∨ p2Overdue = .negated) ∧
    ((art66Model.expected u v sv p1Fine actor p2Overdue p2Fine).2.1 = .undetermined ↔
      (actor = .seedlingProducer ∨ actor = .aquacultureUnit) ∧ p2Overdue = .undetermined) ∧
    ((art66Model.expected u v sv p1Fine actor p2Overdue p2Fine).2.2 = true ↔
      200_000 ≤ p2Fine ∧ p2Fine ≤ 2_000_000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases u <;> cases v <;> simp [art66Model, FactStatus.or]
  · simp [art66Model, art66p1FineAdmissibleFen]
  · intro hPos
    simp only [art66Model, art66p1FineAdmissibleFen, Nat.mul_zero, decide_eq_false_iff_not]
    omega
  · cases actor <;> cases p2Overdue <;>
      simp [art66Model, art28ObligatedActors, FactStatus.ofBool, FactStatus.and]
  · cases actor <;> cases p2Overdue <;>
      simp [art66Model, art28ObligatedActors, FactStatus.ofBool, FactStatus.and]
  · cases actor <;> cases p2Overdue <;>
      simp [art66Model, art28ObligatedActors, FactStatus.ofBool, FactStatus.and]
  · simp [art66Model, art66p2FineAdmissibleFen]

/-- 第67条：养殖水生外来种、杂交种违法三档罚则（逾期未备案/无预案：正额至5万；逃逸风险普通档：5万至10万；严重后果档：10万至50万）。 -/
@[legal_model, legal_non_action] inductive Art67PenaltyTier where
  | overdueFilingOrPlan
  | escapeRiskOrdinary
  | escapeRiskSevere
  deriving DecidableEq, Repr

@[legal_model] def art67Tiers : LegalModel (List Art67PenaltyTier) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 67) "1"
        "养殖水生外来种、杂交种，未向县级以上地方人民政府渔业渔政主管部门备案或者未制定应急处置预案的，责令限期改正；逾期不改正的，处五万元以下的罚款。"
     supporting :=
       [⟨art1Purposes.reading.source.atPosition (.ordinary 67) "2"
          "养殖水生外来种、杂交种，未采取必要的防护措施，致使物种逃逸造成生态安全风险的，责令限期采取补救措施，处五万元以上十万元以下的罚款；造成严重后果的，处十万元以上五十万元以下的罚款。逾期未采取补救措施的，由渔业执法机构代为采取相关措施，所需费用由违法者承担。",
          .relatedProvision, "第67条第2款逃逸风险两档必处罚款与代履行费用承担。"⟩]
     methods := [.literal]
     conclusion := "第67条区分逾期不备案/无预案（正额至5000000分）、逃逸造成生态安全风险（5000000至10000000分）及造成严重后果（10000000至50000000分）三档必处罚款。"
     scopeNote := "10000000分（10万元）为第2款普通档与严重后果档的共同闭端点。" },
   [.overdueFilingOrPlan, .escapeRiskOrdinary, .escapeRiskSevere]⟩

@[legal_model] def art67TierMapping : LegalModel.EnumerationMapping art67Tiers where
  entries :=
    [("处五万元以下的罚款", [.overdueFilingOrPlan]),
     ("处五万元以上十万元以下的罚款", [.escapeRiskOrdinary]),
     ("处十万元以上五十万元以下的罚款", [.escapeRiskSevere])]

@[legal_model] def art67FineAdmissibleFen (tier : Art67PenaltyTier) (fineFen : Nat) : Bool :=
  match tier with
  | .overdueFilingOrPlan => decide (0 < fineFen ∧ fineFen ≤ 5_000_000)
  | .escapeRiskOrdinary => decide (5_000_000 ≤ fineFen ∧ fineFen ≤ 10_000_000)
  | .escapeRiskSevere => decide (10_000_000 ≤ fineFen ∧ fineFen ≤ 50_000_000)

@[legal_model] def art67Model : LegalModel (Art67PenaltyTier → Nat → Bool) :=
  ⟨{ source := art67Tiers.reading.source
     supporting := art67Tiers.reading.supporting
     methods := [.literal, .systematic]
     conclusion := "三档均为必处罚款（不含0分），其中5万元为第1款上限与第2款普通档下限，10万元为第2款普通档上限与严重后果档下限。"
     scopeNote := "不替代第84条转致之行政处罚法减轻或不予处罚事由。"
     assumptions := ["金额以整数分（Nat）计，必处罚款排除0分，“以上/以下”含本数。"] },
   art67FineAdmissibleFen⟩

theorem art67_fine_tier_boundaries :
    art67Model.expected .overdueFilingOrPlan 0 = false ∧
    art67Model.expected .overdueFilingOrPlan 1 = true ∧
    art67Model.expected .overdueFilingOrPlan 5_000_000 = true ∧
    art67Model.expected .overdueFilingOrPlan 5_000_001 = false ∧
    art67Model.expected .escapeRiskOrdinary 4_999_999 = false ∧
    art67Model.expected .escapeRiskOrdinary 5_000_000 = true ∧
    art67Model.expected .escapeRiskOrdinary 10_000_000 = true ∧
    art67Model.expected .escapeRiskSevere 9_999_999 = false ∧
    art67Model.expected .escapeRiskSevere 10_000_000 = true ∧
    art67Model.expected .escapeRiskSevere 50_000_000 = true ∧
    art67Model.expected .escapeRiskSevere 50_000_001 = false ∧
    (∀ (t : Art67PenaltyTier) (f : Nat),
      art67Model.expected t f = true ↔
        match t with
        | .overdueFilingOrPlan => 0 < f ∧ f ≤ 5_000_000
        | .escapeRiskOrdinary => 5_000_000 ≤ f ∧ f ≤ 10_000_000
        | .escapeRiskSevere => 10_000_000 ≤ f ∧ f ≤ 50_000_000) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro t f; cases t <;> simp [art67Model, art67FineAdmissibleFen]

end CnLaw.Semantics.Ecology.Fisheries.FisheriesGovernanceAndAquaculture
