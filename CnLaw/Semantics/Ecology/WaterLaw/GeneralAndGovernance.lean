import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国水法（2016-07-02 修正）——总则与管理体制（第1至13条）

法源与版本：采用 2016 年 7 月 2 日修正施行文本（全国法律目录 `cn_07_007`）。
本模块覆盖第一章总则全部 13 条：
- 第1、2条：立法目的、领域适用范围与地表水/地下水界定；
- 第3条：水资源国家所有权与农村集体经济组织水塘、自建自管水库使用权边界；
- 第4–6条：生活/生产经营/生态环境用水协调、水利基建纳入计划、开发利用权益与保护义务；
- 第7条：取水许可与有偿使用制度及农村集体水塘、水库用水法定除外；
- 第8–11条：节水型三产业、政府与公众节水义务、水源生态保护、科技支持与显著成绩奖励；
- 第12、13条：流域管理与行政区域管理相结合体制及部门职责分工。

共同口径：所有事实输入沿用 `FactStatus`，未查明或存在证据冲突时保持 `.undetermined`，
不将缺证推定为否定或合规。
-/

namespace CnLaw.Semantics.Ecology.WaterLaw.GeneralAndGovernance
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值逻辑析取成立的通用等价式，不承载法条判断"]
private theorem or_est (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定成立的通用等价式，不承载法条判断"]
private theorem not_est (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-! ## 第1条：立法目的与四项核心目标评估 -/

/-- 第1条明列的四项立法目的维度。 -/
@[legal_model, legal_non_action] inductive StatutoryGoal where
  | rationalUseAndProtection
  | floodPrevention
  | sustainableUse
  | socioeconomicNeed
  deriving DecidableEq, Repr

@[legal_model] def art1Goals : LegalModel (List StatutoryGoal) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 1) "1"
        "为了合理开发、利用、节约和保护水资源，防治水害，实现水资源的可持续利用，适应国民经济和社会发展的需要，制定本法。"
     methods := [.literal]
     conclusion := "第1条确立合理开发利用节约保护水资源、防治水害、实现可持续利用、适应国民经济和社会发展需要四项并列立法目标。"
     scopeNote := "仅作立法目的条款的形式化归类，不直接创设具体行政处罚或个体诉讼请求权。"
     externalFacts := ["待评估制度安排或措施对四项目标的实际契合情况。"] },
   [.rationalUseAndProtection, .floodPrevention, .sustainableUse, .socioeconomicNeed]⟩

@[legal_model] def art1GoalTerms : LegalModel.EnumerationMapping art1Goals :=
  { entries := [("合理开发、利用、节约和保护水资源", [.rationalUseAndProtection]),
                ("防治水害", [.floodPrevention]),
                ("实现水资源的可持续利用", [.sustainableUse]),
                ("适应国民经济和社会发展的需要", [.socioeconomicNeed])] }

@[legal_model] def art1PurposeCheck : LegalModel ((StatutoryGoal → FactStatus) → FactStatus) :=
  ⟨{ source := art1Goals.reading.source
     methods := [.literal, .purposive]
     conclusion := "全面契合第1条立法目的需四项维度均获证实，任一维度确定背离即不满足整体目的要求。"
     scopeNote := "仅作立法目的整体一致性核验，不替代具体行为条款的构成要件审查。"
     externalFacts := ["四项立法目标维度的事实评价。"] },
   fun satisfies => FactStatus.all (art1Goals.expected.map satisfies)⟩

theorem art1_purpose_iff (f : StatutoryGoal → FactStatus) :
    art1PurposeCheck.expected f = .established ↔
      f .rationalUseAndProtection = .established ∧
      f .floodPrevention = .established ∧
      f .sustainableUse = .established ∧
      f .socioeconomicNeed = .established := by
  simp [art1PurposeCheck, art1Goals, FactStatus.all, FactStatus.and_eq_established_iff]

/-! ## 第2条：领域适用范围与水资源类别 -/

/-- 第2条第2款明列的两类水资源。 -/
@[legal_model, legal_non_action] inductive WaterResourceKind where
  | surfaceWater
  | groundwater
  deriving DecidableEq, Repr

@[legal_model] def art2WaterKinds : LegalModel (List WaterResourceKind) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 2) "2"
        "本法所称水资源，包括地表水和地下水。"
     methods := [.literal]
     conclusion := "本法所称水资源涵盖地表水与地下水两类；海水的开发利用保护管理依第80条适用有关法律。"
     scopeNote := "仅界定第2条第2款明列类别，不扩张包含第80条另行转致的海水。"
     externalFacts := ["客体水体属于地表水或地下水的自然属性。"] },
   [.surfaceWater, .groundwater]⟩

@[legal_model] def art2WaterKindTerms : LegalModel.EnumerationMapping art2WaterKinds :=
  { entries := [("地表水", [.surfaceWater]), ("地下水", [.groundwater])] }

@[legal_model] structure Art2ScopeFacts where
  inPrcTerritory : FactStatus
  waterKind : WaterResourceKind → FactStatus
  developOrUse : FactStatus
  conserveOrProtect : FactStatus
  manageWater : FactStatus
  preventWaterHazard : FactStatus

@[legal_model] def art2Scope : LegalModel (Art2ScopeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 2) "1"
        "在中华人民共和国领域内开发、利用、节约、保护、管理水资源，防治水害，适用本法。"
     methods := [.literal, .systematic]
     supporting := [⟨art2WaterKinds.reading.source, .relatedProvision,
       "同条第2款界定水资源包括地表水和地下水。"⟩]
     conclusion := "位于中华人民共和国领域内，且涉及地表水或地下水之开发利用节约保护管理活动或防治水害活动，适用本法。"
     scopeNote := "不替代第78条国际条约优先规则与第80、81条关于海水、防洪、水污染防治的专门转致。"
     externalFacts := ["行为发生地是否位于中国领域内、涉及水体属性及具体水事活动类型。"] },
   fun f =>
     let waterObj := (f.waterKind .surfaceWater).or (f.waterKind .groundwater)
     let waterActivity := ((f.developOrUse.or f.conserveOrProtect).or f.manageWater).and waterObj
     f.inPrcTerritory.and (waterActivity.or f.preventWaterHazard)⟩

theorem art2_scope_iff (f : Art2ScopeFacts) :
    art2Scope.expected f = .established ↔
      f.inPrcTerritory = .established ∧
      (((f.developOrUse = .established ∨ f.conserveOrProtect = .established ∨
          f.manageWater = .established) ∧
        (f.waterKind .surfaceWater = .established ∨ f.waterKind .groundwater = .established)) ∨
       f.preventWaterHazard = .established) := by
  simp only [art2Scope, FactStatus.and_eq_established_iff, or_est, or_assoc]

/-! ## 第3条：水资源国家所有权与农村集体水塘水库使用权 -/

/-- 第3条明列归各该农村集体经济组织使用的两类水体。 -/
@[legal_model, legal_non_action] inductive CollectiveWaterBody where
  | collectivePond
  | collectiveBuiltManagedReservoir
  deriving DecidableEq, Repr

@[legal_model] def art3CollectiveBodies : LegalModel (List CollectiveWaterBody) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 3) "1"
        "水资源属于国家所有。水资源的所有权由国务院代表国家行使。农村集体经济组织的水塘和由农村集体经济组织修建管理的水库中的水，归各该农村集体经济组织使用。"
     methods := [.literal]
     conclusion := "所有水资源均归国家所有并由国务院代表行使所有权；农村集体经济组织的水塘及由其修建管理的水库中的水，归各该农村集体经济组织使用。"
     scopeNote := "水库须同时满足由农村集体经济组织修建和管理两项定语，非自建或非自管水库不适用该使用权归属。"
     externalFacts := ["水体是否属于农村集体经济组织水塘，或是否由该组织修建并管理的水库。"] },
   [.collectivePond, .collectiveBuiltManagedReservoir]⟩

@[legal_model] def art3CollectiveBodyTerms : LegalModel.EnumerationMapping art3CollectiveBodies :=
  { entries := [("农村集体经济组织的水塘", [.collectivePond]),
                ("由农村集体经济组织修建管理的水库", [.collectiveBuiltManagedReservoir])] }

@[legal_model] structure Art3OwnershipFacts where
  isWaterResource : FactStatus
  isCollectivePond : FactStatus
  isReservoir : FactStatus
  builtByCollective : FactStatus
  managedByCollective : FactStatus
  deriving DecidableEq, Repr

/-- 依次返回：国家所有权（由国务院代表行使）成立状态、归农村集体经济组织使用状态。 -/
@[legal_model] def art3Ownership : LegalModel (Art3OwnershipFacts → FactStatus × FactStatus) :=
  ⟨{ source := art3CollectiveBodies.reading.source
     methods := [.literal]
     conclusion := "水资源归国家所有；水塘归集体所有或其自建自管水库中的水归该集体使用，不改变国家所有权属性。"
     scopeNote := "仅核定第3条所有权与集体使用权归属，不判断具体水权交易或取水许可申请程序。"
     externalFacts := ["水资源属性、水塘权属、水库修建主体与管理主体事实。"] },
   fun f =>
     let collectiveReservoir := (f.isReservoir.and f.builtByCollective).and f.managedByCollective
     let collectiveUse := f.isWaterResource.and (f.isCollectivePond.or collectiveReservoir)
     (f.isWaterResource, collectiveUse)⟩

theorem art3_ownership_and_collective_use_iff (f : Art3OwnershipFacts) :
    (art3Ownership.expected f).1 = f.isWaterResource ∧
    ((art3Ownership.expected f).2 = .established ↔
      f.isWaterResource = .established ∧
      (f.isCollectivePond = .established ∨
        (f.isReservoir = .established ∧ f.builtByCollective = .established ∧
         f.managedByCollective = .established))) := by
  refine ⟨rfl, ?_⟩
  simp only [art3Ownership, FactStatus.and_eq_established_iff, or_est, and_assoc]

/-- 虽属农村集体修建但并非由其管理的水库（且非水塘），不触发第3条集体使用权归属。 -/
theorem art3_reservoir_requires_both_built_and_managed :
    art3Ownership.expected ⟨.established, .negated, .established, .established, .negated⟩ =
      (.established, .negated) := by
  decide

/-! ## 第4至6条：多用水协调、水利基建计划、开发权益与保护义务 -/

/-- 第4条明列须协调好的三类用水。 -/
@[legal_model, legal_non_action] inductive WaterUseSector where
  | domestic
  | productionBusiness
  | ecologicalEnvironment
  deriving DecidableEq, Repr

@[legal_model] def art4Sectors : LegalModel (List WaterUseSector) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 4) "1"
        "开发、利用、节约、保护水资源和防治水害，应当全面规划、统筹兼顾、标本兼治、综合利用、讲求效益，发挥水资源的多种功能，协调好生活、生产经营和生态环境用水。"
     methods := [.literal]
     conclusion := "水资源开发利用节约保护与防害须统筹协调生活、生产经营和生态环境三类用水。"
     scopeNote := "与第21条城乡居民生活用水优先顺序衔接，本条不单独排定三者先后次序。"
     externalFacts := ["三类用水在具体方案中的协调兼顾情况。"] },
   [.domestic, .productionBusiness, .ecologicalEnvironment]⟩

@[legal_model] def art4SectorTerms : LegalModel.EnumerationMapping art4Sectors :=
  { entries := [("生活", [.domestic]), ("生产经营", [.productionBusiness]),
                ("生态环境用水", [.ecologicalEnvironment])] }

@[legal_model] def art4Coordination :
    LegalModel (FactStatus → (WaterUseSector → FactStatus) → FactStatus) :=
  ⟨{ source := art4Sectors.reading.source
     methods := [.literal]
     conclusion := "进行全面规划与统筹兼顾且三类用水均获协调，方满足第4条基本原则要求。"
     scopeNote := "仅检验原则要素是否齐备，不替代具体规划审批要件。"
     externalFacts := ["是否做到全面规划统筹兼顾、三类用水各自协调状态。"] },
   fun comprehensivePlan sectorBalanced =>
     comprehensivePlan.and (FactStatus.all (art4Sectors.expected.map sectorBalanced))⟩

theorem art4_coordination_iff (p : FactStatus) (s : WaterUseSector → FactStatus) :
    art4Coordination.expected p s = .established ↔
      p = .established ∧ s .domestic = .established ∧
      s .productionBusiness = .established ∧ s .ecologicalEnvironment = .established := by
  simp [art4Coordination, art4Sectors, FactStatus.all, FactStatus.and_eq_established_iff]

@[legal_model] def art5InfrastructureDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 5) "1"
        "县级以上人民政府应当加强水利基础设施建设，并将其纳入本级国民经济和社会发展计划。"
     methods := [.literal]
     conclusion := "县级以上人民政府同时负有加强水利基础设施建设与将其纳入本级国民经济和社会发展计划两项义务。"
     scopeNote := "仅限县级以上人民政府，乡级政府不在本条义务主体之列。"
     externalFacts := ["主体是否为县级以上人民政府、是否加强建设、是否纳入本级国民经济和社会发展计划。"] },
   fun countyOrAbove strengthened includedInPlan =>
     if countyOrAbove = .established then strengthened.and includedInPlan else .undetermined⟩

theorem art5_infrastructure_duty_iff (g s i : FactStatus) :
    art5InfrastructureDuty.expected g s i = .established ↔
      g = .established ∧ s = .established ∧ i = .established := by
  cases g <;> simp [art5InfrastructureDuty, FactStatus.and_eq_established_iff]

/-- 第5条全称三态等式：县级以上政府精确等于加强建设与纳入计划的三态合取（计划未查时保持 `.undetermined` 而非 `.negated`）；非县级以上或主体未明恒返回 `.undetermined`。 -/
theorem art5_infrastructure_duty_eq (g s i : FactStatus) :
    art5InfrastructureDuty.expected .established s i = s.and i ∧
    (g ≠ .established → art5InfrastructureDuty.expected g s i = .undetermined) ∧
    art5InfrastructureDuty.expected .established .established .undetermined = .undetermined := by
  refine ⟨rfl, ?_, by decide⟩
  intro hg
  simp [art5InfrastructureDuty, hg]

/-- 第6条：依次返回合法权益受保护状态与依法保护水资源义务触发状态。 -/
@[legal_model] def art6RightsAndDuty :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 6) "1"
        "国家鼓励单位和个人依法开发、利用水资源，并保护其合法权益。开发、利用水资源的单位和个人有依法保护水资源的义务。"
     methods := [.literal]
     conclusion := "单位和个人依法开发利用水资源时其合法权益受保护；凡开发利用水资源的单位和个人均负有依法保护水资源的义务。"
     scopeNote := "违法开发利用不享有本条合法权益保护，但仍不免除保护水资源之法定义务。"
     externalFacts := ["单位或个人是否从事开发利用水资源活动、该活动是否依法进行。"] },
   fun developsOrUses lawful => (developsOrUses.and lawful, developsOrUses)⟩

theorem art6_rights_and_duty_iff (d l : FactStatus) :
    ((art6RightsAndDuty.expected d l).1 = .established ↔ d = .established ∧ l = .established) ∧
    (art6RightsAndDuty.expected d l).2 = d := by
  exact ⟨FactStatus.and_eq_established_iff d l, rfl⟩

/-! ## 第7条：取水许可、有偿使用制度与农村集体水塘水库除外 -/

@[legal_model] structure Art7SystemFacts where
  usesWaterResource : FactStatus
  isCollectiveOrMember : FactStatus
  fromOwnCollectivePondOrReservoir : FactStatus
  deriving DecidableEq, Repr

/-- 返回 `(适用取水许可与有偿使用制度, 适用第7条但书除外)`。 -/
@[legal_model] def art7PermitAndPaidUse :
    LegalModel (Art7SystemFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 7) "1"
        "国家对水资源依法实行取水许可制度和有偿使用制度。但是，农村集体经济组织及其成员使用本集体经济组织的水塘、水库中的水的除外。国务院水行政主管部门负责全国取水许可制度和水资源有偿使用制度的组织实施。"
     methods := [.literal]
     conclusion := "一般取用水资源须适用取水许可与有偿使用制度；农村集体经济组织及其成员使用本集体水塘、水库中的水明确除外。"
     scopeNote := "仅核第7条但书除外，不替代第48条第1款关于家庭生活及零星散养圈养畜禽饮用少量取水的另行除外。"
     externalFacts := ["是否取用水资源、主体是否为农村集体经济组织或其成员、水源是否为本集体水塘或水库。"] },
   fun f =>
     let exempt := (f.usesWaterResource.and f.isCollectiveOrMember).and
       f.fromOwnCollectivePondOrReservoir
     let subject := f.usesWaterResource.and
       (f.isCollectiveOrMember.and f.fromOwnCollectivePondOrReservoir).not
     (subject, exempt)⟩

theorem art7_permit_and_exemption_iff (f : Art7SystemFacts) :
    ((art7PermitAndPaidUse.expected f).1 = .established ↔
      f.usesWaterResource = .established ∧
      (f.isCollectiveOrMember = .negated ∨ f.fromOwnCollectivePondOrReservoir = .negated)) ∧
    ((art7PermitAndPaidUse.expected f).2 = .established ↔
      f.usesWaterResource = .established ∧
      f.isCollectiveOrMember = .established ∧
      f.fromOwnCollectivePondOrReservoir = .established) := by
  have hneg : ∀ a b : FactStatus, a.and b = .negated ↔ a = .negated ∨ b = .negated := by
    intro a b; cases a <;> cases b <;> decide
  constructor
  · simp only [art7PermitAndPaidUse, FactStatus.and_eq_established_iff, not_est, hneg]
  · simp only [art7PermitAndPaidUse, FactStatus.and_eq_established_iff, and_assoc]

/-! ## 第8至11条：节约用水、水源保护、科技支持与奖励 -/

/-- 第8条第1款明列发展节水型的三大产业部门。 -/
@[legal_model, legal_non_action] inductive WaterSavingSector where
  | industry
  | agriculture
  | service
  deriving DecidableEq, Repr

@[legal_model] def art8Sectors : LegalModel (List WaterSavingSector) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 8) "1"
        "国家厉行节约用水，大力推行节约用水措施，推广节约用水新技术、新工艺，发展节水型工业、农业和服务业，建立节水型社会。"
     methods := [.literal]
     conclusion := "节水型社会建设覆盖工业、农业和服务业三大产业。"
     scopeNote := "仅列明第8条第1款三类节水型产业，不规定各行业具体定额。"
     externalFacts := ["特定领域是否属于工业、农业或服务业。"] },
   [.industry, .agriculture, .service]⟩

@[legal_model] def art8SectorTerms : LegalModel.EnumerationMapping art8Sectors :=
  { entries := [("工业", [.industry]), ("农业", [.agriculture]), ("服务业", [.service])] }

/-- 依次返回：各级政府节水管理及体系建设达标状态、单位和个人节水义务触发状态。 -/
@[legal_model] def art8WaterSavingDuties :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 8) "2"
        "各级人民政府应当采取措施，加强对节约用水的管理，建立节约用水技术开发推广体系，培育和发展节约用水产业。"
     methods := [.literal, .systematic]
     supporting := [⟨art8Sectors.reading.source, .relatedProvision, "第8条第1款确立节水型社会总要求。"⟩,
                    ⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 8) "3"
                       "单位和个人有节约用水的义务。", .relatedProvision,
                     "第8条第3款规定一切单位和个人负节约用水义务。"⟩]
     conclusion := "各级人民政府须履行节水管理、技术推广体系建设及节水产业培育三项职责；任何单位和个人均负节约用水义务。"
     scopeNote := "仅判定法定职责与一般义务，不创设单独罚款条款。"
     externalFacts := ["政府三项节水措施履行状态及主体是否为单位或个人。"] },
   fun mgmt techSystem industrySupport isUnitOrIndividual =>
     (FactStatus.all [mgmt, techSystem, industrySupport], isUnitOrIndividual)⟩

theorem art8_water_saving_iff (m t i u : FactStatus) :
    ((art8WaterSavingDuties.expected m t i u).1 = .established ↔
      m = .established ∧ t = .established ∧ i = .established) ∧
    (art8WaterSavingDuties.expected m t i u).2 = u := by
  exact ⟨by simp [art8WaterSavingDuties, FactStatus.all, FactStatus.and_eq_established_iff], rfl⟩

@[legal_model] def art9EcologicalProtection :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 9) "1"
        "国家保护水资源，采取有效措施，保护植被，植树种草，涵养水源，防治水土流失和水体污染，改善生态环境。"
     methods := [.literal]
     conclusion := "国家保护水资源须采取保护植被、植树种草、涵养水源、防治水土流失和防治水体污染五项措施。"
     scopeNote := "仅核五项生态保护措施齐备状态，不替代水土保持法及水污染防治专门法规范。"
     externalFacts := ["五项水源保护措施的实施情况。"] },
   fun vegetation planting headwater soilErosion waterPollution =>
     FactStatus.all [vegetation, planting, headwater, soilErosion, waterPollution]⟩

theorem art9_ecological_protection_iff (v p h s w : FactStatus) :
    art9EcologicalProtection.expected v p h s w = .established ↔
      v = .established ∧ p = .established ∧ h = .established ∧
      s = .established ∧ w = .established := by
  simp [art9EcologicalProtection, FactStatus.all, FactStatus.and_eq_established_iff]

@[legal_model] def art10ScienceSupport :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 10) "1"
        "国家鼓励和支持开发、利用、节约、保护、管理水资源和防治水害的先进科学技术的研究、推广和应用。"
     methods := [.literal]
     conclusion := "涉及水资源管理或防害的先进科学技术之研究、推广或应用任一环节均属国家鼓励和支持范围。"
     scopeNote := "仅判是否落入第10条鼓励支持范围，不规定具体科研资金标准。"
     externalFacts := ["技术是否属先进水利/水资源科学技术及是否处于研究、推广或应用环节。"] },
   fun advancedWaterTech research promotion application =>
     advancedWaterTech.and ((research.or promotion).or application)⟩

theorem art10_science_support_iff (a r p u : FactStatus) :
    art10ScienceSupport.expected a r p u = .established ↔
      a = .established ∧ (r = .established ∨ p = .established ∨ u = .established) := by
  simp only [art10ScienceSupport, FactStatus.and_eq_established_iff, or_est, or_assoc]

@[legal_model] def art11RewardEligibility :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 11) "1"
        "在开发、利用、节约、保护、管理水资源和防治水害等方面成绩显著的单位和个人，由人民政府给予奖励。"
     methods := [.literal]
     conclusion := "单位或个人在水资源开发利用节约保护管理或防治水害方面成绩显著的，触发人民政府给予奖励规则。"
     scopeNote := "成绩是否显著属外部评定事实，本模型不预设量化门槛。"
     externalFacts := ["主体是否为单位或个人、事迹是否属于法定水事方面及是否成绩显著。"] },
   fun isUnitOrPerson inWaterDomain notableAchievement =>
     FactStatus.all [isUnitOrPerson, inWaterDomain, notableAchievement]⟩

theorem art11_reward_iff (u d a : FactStatus) :
    art11RewardEligibility.expected u d a = .established ↔
      u = .established ∧ d = .established ∧ a = .established := by
  simp [art11RewardEligibility, FactStatus.all, FactStatus.and_eq_established_iff]

/-! ## 第12、13条：流域与行政区域结合管理体制及部门分工 -/

/-- 第12条确立的三级水行政管理主体类别。 -/
@[legal_model, legal_non_action] inductive WaterManagementOrgan where
  | stateCouncilWaterDept
  | basinAuthority
  | localCountyOrAboveWaterDept
  deriving DecidableEq, Repr

@[legal_model] def art12Organs : LegalModel (List WaterManagementOrgan) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 12) "2"
        "国务院水行政主管部门负责全国水资源的统一管理和监督工作。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 12) "1"
                       "国家对水资源实行流域管理与行政区域管理相结合的管理体制。",
                     .relatedProvision, "第12条第1款确立流域管理与行政区域管理相结合体制。"⟩,
                    ⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 12) "3"
                       "国务院水行政主管部门在国家确定的重要江河、湖泊设立的流域管理机构（以下简称流域管理机构），在所管辖的范围内行使法律、行政法规规定的和国务院水行政主管部门授予的水资源管理和监督职责。",
                     .relatedProvision, "第12条第3款规定流域管理机构法定与授权职责。"⟩,
                    ⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 12) "4"
                       "县级以上地方人民政府水行政主管部门按照规定的权限，负责本行政区域内水资源的统一管理和监督工作。",
                     .relatedProvision, "第12条第4款规定县级以上地方水行政主管部门权限。"⟩]
     conclusion := "全国水资源统一管理与监督由国务院水行政主管部门、重要江河湖泊流域管理机构及县级以上地方人民政府水行政主管部门分级分域承担。"
     scopeNote := "各主体具体职权范围须结合第3款法定/授权及第4款规定权限核实，不以机构存在推定越权合法。"
     externalFacts := ["具体机关层级、管辖流域或行政区域、法定或授予职权依据。"] },
   [.stateCouncilWaterDept, .basinAuthority, .localCountyOrAboveWaterDept]⟩

@[legal_model] def art12OrganTerms : LegalModel.EnumerationMapping art12Organs :=
  { entries := [("国务院水行政主管部门", [.stateCouncilWaterDept]),
                ("流域管理机构", [.basinAuthority]),
                ("县级以上地方人民政府水行政主管部门", [.localCountyOrAboveWaterDept])] }

@[legal_model] def art12Competence :
    LegalModel (WaterManagementOrgan → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art12Organs.reading.source
     supporting := art12Organs.reading.supporting
     methods := [.literal, .systematic]
     conclusion := "国务院水行政主管部门享全国统一管辖；流域管理机构限管辖范围内且有法律行政法规规定或国务院水行政部门授权；县级以上地方水行政部门限本行政区域且符合规定权限。"
     scopeNote := "仅核定第12条管辖资格，不解决具体流域机构与地方部门个案管辖争议。"
     externalFacts := ["事项是否在管辖区域/流域内、是否具法定或授权依据、是否符合规定权限。"] },
   fun organ inJurisdiction statutoryOrDelegated withinPrescribedAuthority =>
     match organ with
     | .stateCouncilWaterDept => inJurisdiction
     | .basinAuthority => inJurisdiction.and statutoryOrDelegated
     | .localCountyOrAboveWaterDept => inJurisdiction.and withinPrescribedAuthority⟩

theorem art12_competence_spec (j s a : FactStatus) :
    art12Competence.expected .stateCouncilWaterDept j s a = j ∧
    (art12Competence.expected .basinAuthority j s a = .established ↔
      j = .established ∧ s = .established) ∧
    (art12Competence.expected .localCountyOrAboveWaterDept j s a = .established ↔
      j = .established ∧ a = .established) := by
  exact ⟨rfl, FactStatus.and_eq_established_iff j s, FactStatus.and_eq_established_iff j a⟩

/-- 第12条全称三态等式：对三类水行政管理机关保留完整三态输出。 -/
theorem art12_competence_eq (j s a : FactStatus) :
    art12Competence.expected .stateCouncilWaterDept j s a = j ∧
    art12Competence.expected .basinAuthority j s a = j.and s ∧
    art12Competence.expected .localCountyOrAboveWaterDept j s a = j.and a :=
  ⟨rfl, rfl, rfl⟩

@[legal_model] def art13DepartmentDivision :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 13) "1"
        "国务院有关部门按照职责分工，负责水资源开发、利用、节约和保护的有关工作。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 13) "2"
                       "县级以上地方人民政府有关部门按照职责分工，负责本行政区域内水资源开发、利用、节约和保护的有关工作。",
                     .relatedProvision, "第13条第2款规定县级以上地方人民政府有关部门按职责分工负责本行政区域有关工作。"⟩]
     conclusion := "国务院有关部门及县级以上地方人民政府有关部门在各自职责分工与地域范围内，负责水资源开发利用节约保护有关工作。"
     scopeNote := "职责分工依据另行核定，本条不赋予无分工依据的部门水行政职权。"
     externalFacts := ["机关是否为国务院或县级以上地方政府有关部门、是否在本行政区域（地方部门）及是否属于其职责分工范围。"] },
   fun isCentralDept isLocalCountyDept inLocalRegion withinDivision =>
     let central := isCentralDept.and withinDivision
     let localDept := (isLocalCountyDept.and inLocalRegion).and withinDivision
     central.or localDept⟩

theorem art13_division_iff (c l r d : FactStatus) :
    art13DepartmentDivision.expected c l r d = .established ↔
      (c = .established ∧ d = .established) ∨
      (l = .established ∧ r = .established ∧ d = .established) := by
  simp only [art13DepartmentDivision, or_est, FactStatus.and_eq_established_iff, and_assoc]

/-! ## 匿名回归核验 -/

example :
    art7PermitAndPaidUse.expected ⟨.established, .established, .established⟩ = (.negated, .established) ∧
    art7PermitAndPaidUse.expected ⟨.established, .established, .negated⟩ = (.established, .negated) ∧
    art7PermitAndPaidUse.expected ⟨.established, .negated, .established⟩ = (.established, .negated) := by
  decide

example :
    art12Competence.expected .basinAuthority .established .negated .established = .negated ∧
    art12Competence.expected .localCountyOrAboveWaterDept .established .negated .established = .established := by
  decide

/-! ## 三态否定与完整刻画补充定理 -/

theorem art1_purpose_negated_iff (f : StatutoryGoal → FactStatus) :
    art1PurposeCheck.expected f = .negated ↔
      f .rationalUseAndProtection = .negated ∨
      f .floodPrevention = .negated ∨
      f .sustainableUse = .negated ∨
      f .socioeconomicNeed = .negated := by
  simp [art1PurposeCheck, art1Goals, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem art2_scope_negated_iff (f : Art2ScopeFacts) :
    art2Scope.expected f = .negated ↔
      f.inPrcTerritory = .negated ∨
      (((f.developOrUse = .negated ∧ f.conserveOrProtect = .negated ∧ f.manageWater = .negated) ∨
        (f.waterKind .surfaceWater = .negated ∧ f.waterKind .groundwater = .negated)) ∧
       f.preventWaterHazard = .negated) := by
  simp [art2Scope, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff, and_assoc]

theorem art3_ownership_and_collective_use_negated_iff (f : Art3OwnershipFacts) :
    (art3Ownership.expected f).1 = f.isWaterResource ∧
    ((art3Ownership.expected f).2 = .negated ↔
      f.isWaterResource = .negated ∨
      (f.isCollectivePond = .negated ∧
       (f.isReservoir = .negated ∨ f.builtByCollective = .negated ∨
        f.managedByCollective = .negated))) := by
  refine ⟨rfl, ?_⟩
  simp [art3Ownership, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff, or_assoc]

theorem art4_coordination_negated_iff (p : FactStatus) (s : WaterUseSector → FactStatus) :
    art4Coordination.expected p s = .negated ↔
      p = .negated ∨
      s .domestic = .negated ∨
      s .productionBusiness = .negated ∨
      s .ecologicalEnvironment = .negated := by
  simp [art4Coordination, art4Sectors, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem art6_rights_and_duty_negated_iff (d l : FactStatus) :
    ((art6RightsAndDuty.expected d l).1 = .negated ↔ d = .negated ∨ l = .negated) ∧
    (art6RightsAndDuty.expected d l).2 = d := by
  refine ⟨?_, rfl⟩
  simp [art6RightsAndDuty, FactStatus.and_eq_negated_iff]

theorem art7_permit_and_exemption_negated_iff (f : Art7SystemFacts) :
    ((art7PermitAndPaidUse.expected f).1 = .negated ↔
      f.usesWaterResource = .negated ∨
      (f.isCollectiveOrMember = .established ∧ f.fromOwnCollectivePondOrReservoir = .established)) ∧
    ((art7PermitAndPaidUse.expected f).2 = .negated ↔
      f.usesWaterResource = .negated ∨ f.isCollectiveOrMember = .negated ∨
      f.fromOwnCollectivePondOrReservoir = .negated) := by
  simp [art7PermitAndPaidUse, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff, or_assoc]

theorem art8_water_saving_negated_iff (m t i u : FactStatus) :
    ((art8WaterSavingDuties.expected m t i u).1 = .negated ↔
      m = .negated ∨ t = .negated ∨ i = .negated) ∧
    (art8WaterSavingDuties.expected m t i u).2 = u := by
  refine ⟨?_, rfl⟩
  simp [art8WaterSavingDuties, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem art9_ecological_protection_negated_iff (v p h s w : FactStatus) :
    art9EcologicalProtection.expected v p h s w = .negated ↔
      v = .negated ∨ p = .negated ∨ h = .negated ∨ s = .negated ∨ w = .negated := by
  simp [art9EcologicalProtection, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem art10_science_support_negated_iff (a r p u : FactStatus) :
    art10ScienceSupport.expected a r p u = .negated ↔
      a = .negated ∨ (r = .negated ∧ p = .negated ∧ u = .negated) := by
  simp [art10ScienceSupport, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff, and_assoc]

theorem art11_reward_negated_iff (u d a : FactStatus) :
    art11RewardEligibility.expected u d a = .negated ↔
      u = .negated ∨ d = .negated ∨ a = .negated := by
  simp [art11RewardEligibility, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem art13_division_negated_iff (c l r d : FactStatus) :
    art13DepartmentDivision.expected c l r d = .negated ↔
      (c = .negated ∨ d = .negated) ∧ (l = .negated ∨ r = .negated ∨ d = .negated) := by
  simp [art13DepartmentDivision, FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff,
    or_assoc]

end CnLaw.Semantics.Ecology.WaterLaw.GeneralAndGovernance
