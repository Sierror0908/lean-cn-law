import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.TemporalValidity
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 中华人民共和国海岛保护法（2009-12-26 通过，2010-03-01 施行）· 法律概念边界、规划体系衔接与一般生态保护

官方法源：生态环境部发布文本 https://www.mee.gov.cn/ywgz/fgbz/fl/202303/t20230314_1019567.shtml
（与仓库固定镜像 `lexifina/china-law@8cfb75cf` `法律/海岛保护法` 逐字核对一致）。

## 建模范围与阅读导航
本模块对既有 `PlanningAndWorks.lean` 与 `UninhabitedIslands.lean` 之外的总则、规划体系、一般生态保护与附则条款
（第1—8、11—15、17—23、56—58条，共23条）建立纯内核形式化模型，并按“反隐藏冲突铁律”显性证出规划衔接缺口：
1. **第2、56、57条**：自然陆地形成、高潮/低潮水位与户籍登记地要件，严格证明海岛与低潮高地互斥、人工构筑物排除、有/无居民海岛二分以及低潮高地比照适用规则；
2. **第1、3—7条**：立法目的、保护优先原则、无居民海岛国家所有权（国务院代表行使）、有/无居民海岛监管权限分流、海岛名称确定与标志保护禁令、宣传奖励与举报权；
3. **第8、11—15条**：海岛保护规划报批前征求意见与公布（国家秘密例外）、沿海市县镇专项/县域规划审批备案，以及**第12条可利用无居民海岛保护和利用规划缺失法定审批主体且第13条修改程序仅列第9—11条而遗漏第12条**的纯内核反例与多解释分歧证明（对应全国审计待复核线索 `6caaf589ef4b`）；
4. **第17—23、58条**：植被淡水涵养、科研不得破坏生态边界、物种登记、可再生能源实验基地、海岛保护专项资金三类用途、军事与五类公益设施保护、有居民海岛跨法合规及施行日期边界（2010-03-01）。

## 术语作用域与建模边界
- 本模块所有“海岛”“无居民海岛”“低潮高地”“填海连岛”“临时性利用无居民海岛”等术语均严格限定于《海岛保护法》第2条与第57条，不外推至其他法律。
- 不代替国务院或自然资源部关于海岛名称标志、海岛统计调查公报、专项资金管理及可利用无居民海岛规划审批的具体配套细则。
-/

namespace CnLaw.Semantics.Ecology.IslandProtection.IslandDefinitionsAndPlanning
open CnLaw CnLaw.Organization CnLaw.TemporalValidity
open CnLaw.Semantics.OrganizationAuthority

/-! ## 第一部分：总则原则、法定定义与比照适用（第1—4、56、57条） -/

/-- 第1条明列的四项立法目的。 -/
@[legal_model, legal_non_action] inductive IslandLegislativePurpose where
  | protectEcosystem
  | rationalUtilization
  | safeguardMaritimeRights
  | sustainableDevelopment
  deriving DecidableEq, Repr

@[legal_model] def art1Purposes : LegalModel (List IslandLegislativePurpose) :=
  ⟨{ source := .inEdition ⟨"cn_07_016", "2009-12-26"⟩ (.ordinary 1) "1"
        "为了保护海岛及其周边海域生态系统，合理开发利用海岛自然资源，维护国家海洋权益，促进经济社会可持续发展，制定本法。"
     methods := [.literal]
     conclusion := "第1条明列保护海岛及其周边海域生态系统、合理开发利用海岛自然资源、维护国家海洋权益、促进经济社会可持续发展四项目标。"
     scopeNote := "仅作第1条立法目的之结构化列举，不直接创设个案处罚或审批权限。" },
   [.protectEcosystem, .rationalUtilization, .safeguardMaritimeRights, .sustainableDevelopment]⟩

@[legal_model] def art1PurposeMapping : LegalModel.EnumerationMapping art1Purposes where
  entries :=
    [("保护海岛及其周边海域生态系统", [.protectEcosystem]),
     ("合理开发利用海岛自然资源", [.rationalUtilization]),
     ("维护国家海洋权益", [.safeguardMaritimeRights]),
     ("促进经济社会可持续发展", [.sustainableDevelopment])]

/-- 检验某项海岛保护与管理活动是否至少契合第1条所列立法目的之一。 -/
@[legal_model] def alignsWithArt1Purpose (hits : IslandLegislativePurpose → FactStatus) : FactStatus :=
  match art1Purposes.expected.map hits with
  | [] => .negated
  | x :: xs => xs.foldl FactStatus.or x

@[legal_model] def art1Model : LegalModel ((IslandLegislativePurpose → FactStatus) → FactStatus) :=
  ⟨{ source := art1Purposes.reading.source
     methods := [.literal]
     conclusion := "第1条四项目标以并列方式构成海岛立法的目的体系，满足任一项即具有对应立法目的指向。"
     scopeNote := "仅刻画第1条立法目的对照，不替代具体行政许可要件。"
     externalFacts := ["拟评估行为或措施是否服务于上述四项目标。"] },
   alignsWithArt1Purpose⟩

theorem art1_purpose_iff (h : IslandLegislativePurpose → FactStatus) :
    art1Model.expected h = .established ↔
      h .protectEcosystem = .established ∨ h .rationalUtilization = .established ∨
      h .safeguardMaritimeRights = .established ∨ h .sustainableDevelopment = .established := by
  change (((h .protectEcosystem).or (h .rationalUtilization)).or (h .safeguardMaritimeRights)).or
    (h .sustainableDevelopment) = .established ↔ _
  cases h .protectEcosystem <;> cases h .rationalUtilization <;>
    cases h .safeguardMaritimeRights <;> cases h .sustainableDevelopment <;> decide

/-- 第2条与第57条第2、3项用于区分有居民海岛、无居民海岛与低潮高地的自然地理与户籍事实输入。 -/
@[legal_model] structure MarineFeature where
  belongsToPrc : FactStatus
  naturallyFormed : FactStatus
  surroundedBySea : FactStatus
  aboveLowTide : FactStatus
  aboveHighTide : FactStatus
  hasHouseholdRegistryAddress : FactStatus
  deriving DecidableEq, Repr

/-- 第2条第3款明列的三类海岛保护范围。 -/
@[legal_model, legal_non_action] inductive IslandProtectionDomain where
  | ecosystemProtection
  | uninhabitedResourceProtection
  | specialPurposeProtection
  deriving DecidableEq, Repr

@[legal_model] def art2ProtectionDomains : LegalModel (List IslandProtectionDomain) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 2) "3"
        "本法所称海岛保护，是指海岛及其周边海域生态系统保护，无居民海岛自然资源保护和特殊用途海岛保护。"
     methods := [.literal]
     conclusion := "本法所称海岛保护包含生态系统保护、无居民海岛自然资源保护与特殊用途海岛保护三部分。"
     scopeNote := "仅限定《海岛保护法》语境下“海岛保护”的法定外延。" },
   [.ecosystemProtection, .uninhabitedResourceProtection, .specialPurposeProtection]⟩

@[legal_model] def art2DomainMapping : LegalModel.EnumerationMapping art2ProtectionDomains where
  entries :=
    [("海岛及其周边海域生态系统保护", [.ecosystemProtection]),
     ("无居民海岛自然资源保护", [.uninhabitedResourceProtection]),
     ("特殊用途海岛保护", [.specialPurposeProtection])]

/-- 第2条第2款：是否构成本法意义上的“海岛”（四面环海水、高潮时高于水面、自然形成陆地）。 -/
@[legal_model] def isStatutoryIsland (f : MarineFeature) : FactStatus :=
  FactStatus.all [f.naturallyFormed, f.surroundedBySea, f.aboveHighTide]

/-- 第2条第1款与第2款：从事中华人民共和国所属海岛保护、开发利用及相关管理活动是否落入本法直接适用范围。 -/
@[legal_model] def art2DirectScope (f : MarineFeature) (relevantActivity : FactStatus) : FactStatus :=
  FactStatus.all [f.belongsToPrc, isStatutoryIsland f, relevantActivity]

@[legal_model] def art2Model : LegalModel (MarineFeature → FactStatus → FactStatus) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 2) "1"
        "从事中华人民共和国所属海岛的保护、开发利用及相关管理活动，适用本法。"
     supporting :=
       [⟨art1Purposes.reading.source.atPosition (.ordinary 2) "2"
          "本法所称海岛，是指四面环海水并在高潮时高于水面的自然形成的陆地区域，包括有居民海岛和无居民海岛。",
          .relatedProvision, "第2条第2款界定自然形成、四面环海与高潮时高于水面三项要件。"⟩,
        ⟨art2ProtectionDomains.reading.source, .relatedProvision, "第2条第3款界定海岛保护外延。"⟩]
     methods := [.literal, .systematic]
     conclusion := "仅当对象属中华人民共和国所属、自然形成、四面环海且高潮时高于水面，且涉及保护、开发利用及相关管理活动时，直接适用本法。"
     scopeNote := "人工填海构筑物不满足自然形成要件；低潮高地依第56条另行比照适用。"
     externalFacts := ["对象主权归属、是否自然形成、是否四面环海水、高潮时是否高于水面及活动性质。"] },
   art2DirectScope⟩

/-- 第57条第2项：构成本法“无居民海岛”须满足海岛要件且不属于居民户籍管理的住址登记地。 -/
@[legal_model] def isUninhabitedIsland (f : MarineFeature) : FactStatus :=
  (isStatutoryIsland f).and f.hasHouseholdRegistryAddress.not

/-- 第57条第2项反面：构成本法“有居民海岛”须满足海岛要件且属于居民户籍管理的住址登记地。 -/
@[legal_model] def isInhabitedIsland (f : MarineFeature) : FactStatus :=
  (isStatutoryIsland f).and f.hasHouseholdRegistryAddress

/-- 第57条第3项：构成“低潮高地”须自然形成、四面环海、低潮时高于水面且高潮时没入水中。 -/
@[legal_model] def isLowTideElevation (f : MarineFeature) : FactStatus :=
  FactStatus.all [f.naturallyFormed, f.surroundedBySea, f.aboveLowTide, f.aboveHighTide.not]

/-- 第57条第5项明列的五类临时性利用无居民海岛法定事由。 -/
@[legal_model, legal_non_action] inductive TemporaryUsePurpose where
  | officialBusiness
  | teaching
  | scientificSurvey
  | disasterRelief
  | shelter
  deriving DecidableEq, Repr

@[legal_model] def art57TemporaryUsePurposes : LegalModel (List TemporaryUsePurpose) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 57) "1.5"
        "（五）临时性利用无居民海岛，是指因公务、教学、科学调查、救灾、避险等需要而短期登临、停靠无居民海岛的行为。"
     methods := [.literal]
     conclusion := "第57条第5项明列公务、教学、科学调查、救灾、避险五类临时性利用事由；“等需要”不自动扩张。"
     scopeNote := "仅列明文事由，实际是否属短期登临、停靠仍须外部核实。" },
   [.officialBusiness, .teaching, .scientificSurvey, .disasterRelief, .shelter]⟩

@[legal_model] def art57TempUseMapping : LegalModel.EnumerationMapping art57TemporaryUsePurposes where
  entries :=
    [("公务", [.officialBusiness]),
     ("教学", [.teaching]),
     ("科学调查", [.scientificSurvey]),
     ("救灾", [.disasterRelief]),
     ("避险", [.shelter])]

/-- 第57条全项分类结果：汇总海岛类别、低潮高地身份及临时性利用边界。 -/
@[legal_model] structure Art57Classification where
  inhabited : FactStatus
  uninhabited : FactStatus
  lowTideElevation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art57Model : LegalModel (MarineFeature → Art57Classification) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 57) "1"
        "本法中下列用语的含义：\n（一）海岛及其周边海域生态系统，是指由维持海岛存在的岛体、海岸线、沙滩、植被、淡水和周边海域等生物群落和非生物环境组成的有机复合体。\n（二）无居民海岛，是指不属于居民户籍管理的住址登记地的海岛。\n（三）低潮高地，是指在低潮时四面环海水并高于水面但在高潮时没入水中的自然形成的陆地区域。\n（四）填海连岛，是指通过填海造地等方式将海岛与陆地或者海岛与海岛连接起来的行为。\n（五）临时性利用无居民海岛，是指因公务、教学、科学调查、救灾、避险等需要而短期登临、停靠无居民海岛的行为。"
     supporting :=
       [⟨art1Purposes.reading.source.atPosition (.ordinary 2) "2"
          "本法所称海岛，是指四面环海水并在高潮时高于水面的自然形成的陆地区域，包括有居民海岛和无居民海岛。",
          .relatedProvision, "第2条第2款自然海岛基础定义。"⟩]
     methods := [.literal, .systematic]
     conclusion := "高潮时是否高于水面严格区分海岛与低潮高地；居民户籍管理住址登记地严格区分有居民海岛与无居民海岛。"
     scopeNote := "仅反映《海岛保护法》内部定义体系，不外推至《联合国海洋法公约》或其他单行法。"
     externalFacts := ["自然形成属性、高潮与低潮露出水面状态、居民户籍住址登记状态。"] },
   fun f => ⟨isInhabitedIsland f, isUninhabitedIsland f, isLowTideElevation f⟩⟩

/-- 第56条：低潮高地的保护及相关管理活动比照本法有关规定执行。 -/
@[legal_model] def art56AnalogyScope (f : MarineFeature) (protectionOrMgmtActivity : FactStatus) : FactStatus :=
  FactStatus.all [f.belongsToPrc, isLowTideElevation f, protectionOrMgmtActivity]

@[legal_model] def art56Model : LegalModel (MarineFeature → FactStatus → FactStatus) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 56) "1"
        "低潮高地的保护及相关管理活动，比照本法有关规定执行。"
     supporting :=
       [⟨art1Purposes.reading.source.atPosition (.ordinary 57) "1.3"
          "（三）低潮高地，是指在低潮时四面环海水并高于水面但在高潮时没入水中的自然形成的陆地区域。",
          .relatedProvision, "低潮高地法定定义。"⟩]
     methods := [.literal, .systematic]
     conclusion := "中国管辖下的低潮高地虽不直接构成第2条海岛，但其保护及相关管理活动依第56条比照适用本法有关规定。"
     scopeNote := "“比照有关规定”的具体条款适用范围仍须结合个案性质核定，不直接等同于无居民海岛开发许可。"
     externalFacts := ["对象主权归属、是否满足低潮高地自然条件及活动是否属保护或相关管理活动。"] },
   art56AnalogyScope⟩

theorem art2_direct_scope_iff (f : MarineFeature) (act : FactStatus) :
    art2Model.expected f act = .established ↔
      f.belongsToPrc = .established ∧ f.naturallyFormed = .established ∧
      f.surroundedBySea = .established ∧ f.aboveHighTide = .established ∧
      act = .established := by
  change FactStatus.all [f.belongsToPrc, FactStatus.all [f.naturallyFormed, f.surroundedBySea, f.aboveHighTide], act] = .established ↔ _
  simp only [FactStatus.all, FactStatus.and_eq_established_iff, and_true, and_assoc]

/-- 严格互斥定理：同一自然地物不能同时构成第2条“海岛”与第57条第3项“低潮高地”。 -/
theorem art57_island_and_lowTide_mutually_exclusive (f : MarineFeature) :
    ¬ (isStatutoryIsland f = .established ∧ (art57Model.expected f).lowTideElevation = .established) := by
  intro ⟨h1, h2⟩
  change FactStatus.all [f.naturallyFormed, f.surroundedBySea, f.aboveHighTide] = .established at h1
  change FactStatus.all [f.naturallyFormed, f.surroundedBySea, f.aboveLowTide, f.aboveHighTide.not] = .established at h2
  simp only [FactStatus.all, FactStatus.and_eq_established_iff, and_true] at h1 h2
  rw [h1.2.2] at h2
  exact absurd h2.2.2.2 (by decide)

/-- 人工构筑物排除定理：非自然形成的地物既不构成本法海岛，也不构成低潮高地。 -/
theorem art57_artificial_feature_excluded (f : MarineFeature) (h : f.naturallyFormed = .negated) :
    isStatutoryIsland f = .negated ∧ (art57Model.expected f).lowTideElevation = .negated := by
  change FactStatus.all [f.naturallyFormed, f.surroundedBySea, f.aboveHighTide] = .negated ∧
    FactStatus.all [f.naturallyFormed, f.surroundedBySea, f.aboveLowTide, f.aboveHighTide.not] = .negated
  simp [FactStatus.all, h, FactStatus.and]

/-- 低潮高地比照适用定理：自然形成且低潮露出、高潮没入的中国低潮高地，不直接落入第2条而落入第56条比照适用。 -/
theorem art56_low_tide_elevation_analogy_iff (f : MarineFeature) (act : FactStatus) :
    art56Model.expected f act = .established ↔
      f.belongsToPrc = .established ∧ f.naturallyFormed = .established ∧
      f.surroundedBySea = .established ∧ f.aboveLowTide = .established ∧
      f.aboveHighTide = .negated ∧ act = .established := by
  change FactStatus.all [f.belongsToPrc, FactStatus.all [f.naturallyFormed, f.surroundedBySea, f.aboveLowTide, f.aboveHighTide.not], act] = .established ↔ _
  have hnot : f.aboveHighTide.not = .established ↔ f.aboveHighTide = .negated := by
    cases f.aboveHighTide <;> decide
  simp only [FactStatus.all, FactStatus.and_eq_established_iff, and_true, hnot, and_assoc]

/-- 第3条：四项基本原则与纳入国民经济和社会发展规划的政府职责。 -/
@[legal_model, legal_non_action] inductive IslandPrinciple where
  | scientificPlanning
  | protectionPriority
  | rationalDevelopment
  | sustainableUse
  deriving DecidableEq, Repr

@[legal_model] def art3Principles : LegalModel (List IslandPrinciple) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 3) "1"
        "国家对海岛实行科学规划、保护优先、合理开发、永续利用的原则。"
     methods := [.literal]
     conclusion := "第3条第1款确立科学规划、保护优先、合理开发、永续利用四项海岛保护与利用原则。"
     scopeNote := "原则性规范，具体行政作为须结合第3条第2款及后续章节落实。" },
   [.scientificPlanning, .protectionPriority, .rationalDevelopment, .sustainableUse]⟩

@[legal_model] def art3PrincipleMapping : LegalModel.EnumerationMapping art3Principles where
  entries :=
    [("科学规划", [.scientificPlanning]),
     ("保护优先", [.protectionPriority]),
     ("合理开发", [.rationalDevelopment]),
     ("永续利用", [.sustainableUse])]

@[legal_model] def art3GovDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 3) "2"
        "国务院和沿海地方各级人民政府应当将海岛保护和合理开发利用纳入国民经济和社会发展规划，采取有效措施，加强对海岛的保护和管理，防止海岛及其周边海域生态系统遭受破坏。"
     supporting := [⟨art3Principles.reading.source, .relatedProvision, "第3条第1款四项基本原则。"⟩]
     methods := [.literal]
     conclusion := "国务院和沿海地方各级人民政府须同时落实纳入规划、采取有效保护管理措施与防止生态系统破坏三项职责。"
     scopeNote := "仅核对第3条第2款法定政府职责是否完整落实，不裁量具体措施内容。"
     externalFacts := ["是否纳入国民经济和社会发展规划、是否采取有效保护管理措施、是否有效防止生态系统破坏。"] },
   fun includedInPlan measuresTaken preventsDestruction =>
     FactStatus.all [includedInPlan, measuresTaken, preventsDestruction]⟩

theorem art3_gov_duty_iff (i m p : FactStatus) :
    art3GovDuty.expected i m p = .established ↔
      i = .established ∧ m = .established ∧ p = .established := by
  change FactStatus.all [i, m, p] = .established ↔ _
  simp only [FactStatus.all, FactStatus.and_eq_established_iff, and_true]

/-- 第4条：无居民海岛所有权归属与代表行使主体（国家所有、国务院代表行使）。 -/
@[legal_model, legal_non_action] inductive UninhabitedOwnershipActor where
  | stateCouncil
  | localOrOtherActor
  deriving DecidableEq, Repr

attribute [legal_auxiliary "非国务院的其他主体（如地方政府或企事业单位），用于刻画第4条所有权代表行使边界"] UninhabitedOwnershipActor.localOrOtherActor

@[legal_model] def art4OwnerRep : LegalModel (List UninhabitedOwnershipActor) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 4) "1"
        "无居民海岛属于国家所有，国务院代表国家行使无居民海岛所有权。"
     methods := [.literal]
     conclusion := "无居民海岛归国家所有，仅由国务院代表国家行使所有权。"
     scopeNote := "仅反映所有权代表行使主体，省级政府依第30条第2款享有的是具体开发利用审批权而非所有权主体地位。" },
   [.stateCouncil]⟩

@[legal_model] def art4OwnerRepMapping : LegalModel.EnumerationMapping art4OwnerRep where
  entries := [("国务院", [.stateCouncil])]

@[legal_model, legal_organization_use] def art4OwnerRepRefs : OrganizationReferences art4OwnerRepMapping :=
  ⟨fun | .stateCouncil => some (.organization stateCouncilOrgId) | .localOrOtherActor => none⟩

@[legal_model] def art4OwnershipCheck : LegalModel (FactStatus → UninhabitedOwnershipActor → FactStatus) :=
  ⟨{ source := art4OwnerRep.reading.source
     methods := [.literal]
     conclusion := "确认对象为无居民海岛时，仅国务院可代表国家行使无居民海岛所有权。"
     scopeNote := "限无居民海岛所有权代表行使，不影响依法授权的行政审批。"
     externalFacts := ["海岛是否属无居民海岛、拟行使所有权的主体身份。"] },
   fun uninhabited actor =>
     match actor with
     | .stateCouncil => uninhabited
     | .localOrOtherActor => uninhabited.and .negated⟩

theorem art4_ownership_iff (u : FactStatus) (a : UninhabitedOwnershipActor) :
    art4OwnershipCheck.expected u a = .established ↔ u = .established ∧ a = .stateCouncil := by
  cases a <;> cases u <;> decide

/-! ## 第二部分：监管职责分流、名称标志与公众举报（第5—7条） -/

/-- 第5条监管对象类型（有居民海岛生态保护 vs 无居民海岛保护和开发利用管理）。 -/
@[legal_model, legal_non_action] inductive SupervisionMatter where
  | inhabitedEcosystem
  | uninhabitedManagement
  deriving DecidableEq, Repr

@[legal_model] def art5Matters : LegalModel (List SupervisionMatter) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 5) "1"
        "国务院海洋主管部门和国务院其他有关部门依照法律和国务院规定的职责分工，负责全国有居民海岛及其周边海域生态保护工作。沿海县级以上地方人民政府海洋主管部门和其他有关部门按照各自的职责，负责本行政区域内有居民海岛及其周边海域生态保护工作。"
     supporting :=
       [⟨art1Purposes.reading.source.atPosition (.ordinary 5) "2"
          "国务院海洋主管部门负责全国无居民海岛保护和开发利用的管理工作。沿海县级以上地方人民政府海洋主管部门负责本行政区域内无居民海岛保护和开发利用管理的有关工作。",
          .relatedProvision, "第5条第2款单列无居民海岛由海洋主管部门负责。"⟩]
     methods := [.literal, .systematic]
     conclusion := "有居民海岛生态保护由海洋主管部门与其他有关部门分工负责；无居民海岛保护和开发利用管理由海洋主管部门专责。"
     scopeNote := "仅区分海洋主管部门与其他有关部门在两类海岛上的职责配置，不细化沿海县级以上地方各部门内部三定分工。" },
   [.inhabitedEcosystem, .uninhabitedManagement]⟩

@[legal_model] def art5MatterMapping : LegalModel.EnumerationMapping art5Matters where
  entries :=
    [("有居民海岛及其周边海域生态保护工作", [.inhabitedEcosystem]),
     ("无居民海岛保护和开发利用的管理工作", [.uninhabitedManagement])]

/-- 第5条监管机关类型（海洋主管部门 vs 其他有关部门）。 -/
@[legal_model, legal_non_action] inductive Art5AgencyKind where
  | marineDepartment
  | otherRelevantDepartment
  deriving DecidableEq, Repr

@[legal_model] def art5AgencyKinds : LegalModel (List Art5AgencyKind) :=
  ⟨{ source := art5Matters.reading.source
     methods := [.literal]
     conclusion := "第5条第1款并列海洋主管部门和其他有关部门。"
     scopeNote := "限第5条职责分工比较。" },
   [.marineDepartment, .otherRelevantDepartment]⟩

@[legal_model] def art5AgencyMapping : LegalModel.EnumerationMapping art5AgencyKinds where
  entries :=
    [("海洋主管部门", [.marineDepartment]),
     ("其他有关部门", [.otherRelevantDepartment])]

/-- 第5条：不同部门在两类海岛事务上是否具备法定职责入口（须为国务院或沿海县级以上地方层级）。 -/
@[legal_model] def art5Competence (matter : SupervisionMatter) (agency : Art5AgencyKind)
    (centralOrCoastalCountyPlus : FactStatus) : FactStatus :=
  match matter, agency with
  | .inhabitedEcosystem, _ => centralOrCoastalCountyPlus
  | .uninhabitedManagement, .marineDepartment => centralOrCoastalCountyPlus
  | .uninhabitedManagement, .otherRelevantDepartment => .negated

@[legal_model] def art5Model : LegalModel (SupervisionMatter → Art5AgencyKind → FactStatus → FactStatus) :=
  ⟨{ source := art5Matters.reading.source
     supporting := art5Matters.reading.supporting
     methods := [.literal, .systematic]
     conclusion := "其他有关部门依分工参与有居民海岛生态保护，但无居民海岛保护和开发利用的管理权归属海洋主管部门。"
     scopeNote := "仅判定第5条主干分工，不排除环保、军事等特别法下的协同职责。"
     externalFacts := ["监管机关是否属国务院级或沿海县级以上地方层级。"] },
   art5Competence⟩

theorem art5_uninhabited_exclusive_to_marine (a : Art5AgencyKind) (lvl : FactStatus) :
    art5Model.expected .uninhabitedManagement a lvl = .established ↔
      a = .marineDepartment ∧ lvl = .established := by
  cases a <;> cases lvl <;> decide

/-- 第6条：海岛名称确定发布、名称标志设置及损毁/擅自移动海岛名称标志禁令。 -/
@[legal_model] structure IslandNameSignFacts where
  namedByPlaceNameAgency : FactStatus
  namedByStateCouncilMarine : FactStatus
  followsStateCouncilRules : FactStatus
  requiresSign : FactStatus
  signSetByCoastalCountyPlus : FactStatus
  damagedSign : FactStatus
  movedSignUnauthorized : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art6Status where
  namingValid : FactStatus
  signDutyMet : FactStatus
  signBanViolated : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6Model : LegalModel (IslandNameSignFacts → Art6Status) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 6) "1"
        "海岛的名称，由国家地名管理机构和国务院海洋主管部门按照国务院有关规定确定和发布。"
     supporting :=
       [⟨art1Purposes.reading.source.atPosition (.ordinary 6) "2"
          "沿海县级以上地方人民政府应当按照国家规定，在需要设置海岛名称标志的海岛设置海岛名称标志。",
          .relatedProvision, "第6条第2款设置海岛名称标志义务。"⟩,
        ⟨art1Purposes.reading.source.atPosition (.ordinary 6) "3"
          "禁止损毁或者擅自移动海岛名称标志。",
          .relatedProvision, "第6条第3款海岛名称标志禁止损毁或擅自移动义务。"⟩]
     methods := [.literal, .systematic]
     conclusion := "海岛名称须由国家地名管理机构与国务院海洋主管部门共同按规定确定发布；需要设标的海岛由沿海县级以上地方政府设标；损毁或擅自移动海岛名称标志任一即触及第6条第3款禁令。"
     scopeNote := "仅核第6条行为规范，第6条第3款与第五章罚则的对照见特殊保护与法律责任模块。"
     externalFacts := ["联合确定发布情况、是否需设标、设标机关层级及是否实施损毁或擅自移动。"] },
   fun f =>
     { namingValid := FactStatus.all [f.namedByPlaceNameAgency, f.namedByStateCouncilMarine, f.followsStateCouncilRules]
       signDutyMet := f.requiresSign.not.or f.signSetByCoastalCountyPlus
       signBanViolated := f.damagedSign.or f.movedSignUnauthorized }⟩

theorem art6_sign_ban_iff (f : IslandNameSignFacts) :
    (art6Model.expected f).signBanViolated = .established ↔
      f.damagedSign = .established ∨ f.movedSignUnauthorized = .established := by
  change f.damagedSign.or f.movedSignUnauthorized = .established ↔ _
  cases f.damagedSign <;> cases f.movedSignUnauthorized <;> decide

theorem art6_naming_requires_joint_determination (f : IslandNameSignFacts) :
    (art6Model.expected f).namingValid = .established ↔
      f.namedByPlaceNameAgency = .established ∧
      f.namedByStateCouncilMarine = .established ∧
      f.followsStateCouncilRules = .established := by
  change FactStatus.all [f.namedByPlaceNameAgency, f.namedByStateCouncilMarine, f.followsStateCouncilRules] = .established ↔ _
  simp only [FactStatus.all, FactStatus.and_eq_established_iff, and_true]

/-- 第7条：宣传教育、显著成绩奖励、普遍守法义务与违法行为举报权。 -/
@[legal_model] def art7ReportingAndReward :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 7) "2"
        "任何单位和个人都有遵守海岛保护法律的义务，并有权向海洋主管部门或者其他有关部门举报违反海岛保护法律、破坏海岛生态的行为。"
     supporting :=
       [⟨art1Purposes.reading.source.atPosition (.ordinary 7) "1"
          "国务院和沿海地方各级人民政府应当加强对海岛保护的宣传教育工作，增强公民的海岛保护意识，并对在海岛保护以及有关科学研究工作中做出显著成绩的单位和个人予以奖励。",
          .relatedProvision, "第7条第1款宣传教育与奖励职责。"⟩]
     methods := [.literal]
     conclusion := "存在违反海岛保护法律或破坏海岛生态行为时，任何单位和个人均享有向海洋主管部门或其他有关部门举报的权利；作出显著成绩的单位和个人具备获奖励资格。"
     scopeNote := "首项为举报权触发，次项为奖励对象条件；具体奖励标准与举报核查程序另由配套规范确定。"
     externalFacts := ["是否存在违法或生态破坏行为、举报接收机关是否属海洋主管部门或其他有关部门、是否作出显著成绩。"] },
   fun violationOrDamage validRecipient notableAchievement =>
     (violationOrDamage.and validRecipient, notableAchievement)⟩

theorem art7_report_right_iff (v r a : FactStatus) :
    (art7ReportingAndReward.expected v r a).1 = .established ↔
      v = .established ∧ r = .established :=
  FactStatus.and_eq_established_iff v r

/-! ## 第三部分：规划公布程序、市县规划及第12—13条审批/修改程序缺口（第8、11—15条） -/

/-- 第8条第3款：海岛保护规划报批前须征求专家和公众意见，批准后须及时公布（涉及国家秘密除外）。 -/
@[legal_model] def art8Procedure :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 8) "3"
        "海岛保护规划报送审批前，应当征求有关专家和公众的意见，经批准后应当及时向社会公布。但是，涉及国家秘密的除外。"
     supporting :=
       [⟨art1Purposes.reading.source.atPosition (.ordinary 8) "1"
          "国家实行海岛保护规划制度。海岛保护规划是从事海岛保护、利用活动的依据。",
          .relatedProvision, "第8条第1款确立规划依据地位。"⟩]
     methods := [.literal]
     conclusion := "规划须在报批前同时征求专家与公众意见；经批准后，除涉及国家秘密外须及时向社会公布。"
     scopeNote := "国家秘密例外作用于“向社会公布”环节，不免除法定审批要求；具体定密依据《保守国家秘密法》。"
     externalFacts := ["报批前是否征求专家意见、是否征求公众意见、是否经批准、是否涉及国家秘密、是否及时公布。"] },
   fun consultedExperts consultedPublic approved stateSecret published =>
     FactStatus.all [consultedExperts, consultedPublic, approved, stateSecret.or published]⟩

theorem art8_procedure_iff (e p a s pub : FactStatus) :
    art8Procedure.expected e p a s pub = .established ↔
      e = .established ∧ p = .established ∧ a = .established ∧
      (s = .established ∨ pub = .established) := by
  change FactStatus.all [e, p, a, s.or pub] = .established ↔ _
  have hor : s.or pub = .established ↔ s = .established ∨ pub = .established := by
    cases s <;> cases pub <;> decide
  simp only [FactStatus.all, FactStatus.and_eq_established_iff, and_true, hor]

/-- 第11条：沿海市镇海岛保护专项规划与县域海岛保护规划的合规及审批备案要件。 -/
@[legal_model] structure Art11CountyPlanFacts where
  conformsNationalPlan : FactStatus
  conformsProvincialPlan : FactStatus
  approvedByProvincialGov : FactStatus
  filedWithStateCouncilMarine : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art11SpecialPlanFacts where
  conformsNationalPlan : FactStatus
  conformsProvincialPlan : FactStatus
  consultedSuperiorMarineDept : FactStatus
  incorporatedIntoMasterPlan : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11CountyPlanModel : LegalModel (Art11CountyPlanFacts → FactStatus) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 11) "4"
        "县域海岛保护规划报省、自治区人民政府审批，并报国务院海洋主管部门备案。"
     supporting :=
       [⟨art1Purposes.reading.source.atPosition (.ordinary 11) "1"
          "省、自治区人民政府根据实际情况，可以要求本行政区域内的沿海城市、县、镇人民政府组织编制海岛保护专项规划，并纳入城市总体规划、镇总体规划；可以要求沿海县人民政府组织编制县域海岛保护规划。",
          .relatedProvision, "第11条第1款县域规划编制触发。"⟩,
        ⟨art1Purposes.reading.source.atPosition (.ordinary 11) "2"
          "沿海城市、镇海岛保护专项规划和县域海岛保护规划，应当符合全国海岛保护规划和省域海岛保护规划。",
          .relatedProvision, "第11条第2款上位规划一致性要求。"⟩]
     methods := [.literal, .systematic]
     conclusion := "县域海岛保护规划须同时符合全国规划和省域规划，报省、自治区人民政府审批，并报国务院海洋主管部门备案。"
     scopeNote := "仅核县域海岛保护规划的上位衔接、审批与备案四项要件。"
     externalFacts := ["上位规划符合性、省级政府审批文件、国务院海洋主管部门备案记录。"] },
   fun f => FactStatus.all [f.conformsNationalPlan, f.conformsProvincialPlan,
     f.approvedByProvincialGov, f.filedWithStateCouncilMarine]⟩

@[legal_model] def art11SpecialPlanModel : LegalModel (Art11SpecialPlanFacts → FactStatus) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 11) "3"
        "编制沿海城市、镇海岛保护专项规划，应当征求上一级人民政府海洋主管部门的意见。"
     supporting :=
       [⟨art1Purposes.reading.source.atPosition (.ordinary 11) "1"
          "省、自治区人民政府根据实际情况，可以要求本行政区域内的沿海城市、县、镇人民政府组织编制海岛保护专项规划，并纳入城市总体规划、镇总体规划；可以要求沿海县人民政府组织编制县域海岛保护规划。",
          .relatedProvision, "第11条第1款纳入总体规划要求。"⟩,
        ⟨art1Purposes.reading.source.atPosition (.ordinary 11) "2"
          "沿海城市、镇海岛保护专项规划和县域海岛保护规划，应当符合全国海岛保护规划和省域海岛保护规划。",
          .relatedProvision, "第11条第2款上位规划一致性要求。"⟩]
     methods := [.literal, .systematic]
     conclusion := "沿海市镇海岛保护专项规划须符合全国和省域规划、征求上一级海洋主管部门意见并纳入城市或镇总体规划。"
     scopeNote := "仅核沿海市镇专项规划四项要件，不替代城乡规划审批全流程。"
     externalFacts := ["上位规划符合性、上一级海洋主管部门意见及纳入总体规划事实。"] },
   fun f => FactStatus.all [f.conformsNationalPlan, f.conformsProvincialPlan,
     f.consultedSuperiorMarineDept, f.incorporatedIntoMasterPlan]⟩

theorem art11_county_plan_iff (f : Art11CountyPlanFacts) :
    art11CountyPlanModel.expected f = .established ↔
      f.conformsNationalPlan = .established ∧ f.conformsProvincialPlan = .established ∧
      f.approvedByProvincialGov = .established ∧ f.filedWithStateCouncilMarine = .established := by
  change FactStatus.all [f.conformsNationalPlan, f.conformsProvincialPlan,
    f.approvedByProvincialGov, f.filedWithStateCouncilMarine] = .established ↔ _
  simp only [FactStatus.all, FactStatus.and_eq_established_iff, and_true]

theorem art11_special_plan_iff (f : Art11SpecialPlanFacts) :
    art11SpecialPlanModel.expected f = .established ↔
      f.conformsNationalPlan = .established ∧ f.conformsProvincialPlan = .established ∧
      f.consultedSuperiorMarineDept = .established ∧ f.incorporatedIntoMasterPlan = .established := by
  change FactStatus.all [f.conformsNationalPlan, f.conformsProvincialPlan,
    f.consultedSuperiorMarineDept, f.incorporatedIntoMasterPlan] = .established ↔ _
  simp only [FactStatus.all, FactStatus.and_eq_established_iff, and_true]

/-! ### 反隐藏边界与多解释分歧证明：第12条可利用无居民海岛保护和利用规划审批与第13条修改程序衔接缺口（`6caaf589ef4b`） -/

/-- 第二章第9—12条明列的海岛保护规划类型。 -/
@[legal_model, legal_non_action] inductive IslandPlanKind where
  | nationalArt9
  | provincialArt10
  | municipalSpecialArt10
  | countyOrTownArt11
  | exploitableUninhabitedArt12
  deriving DecidableEq, Repr

@[legal_model] def chapter2PlanKinds : LegalModel (List IslandPlanKind) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 12) "1"
        "沿海县级人民政府可以组织编制全国海岛保护规划确定的可利用无居民海岛的保护和利用规划。"
     supporting :=
       [⟨art1Purposes.reading.source.atPosition (.ordinary 9) "1"
          "国务院海洋主管部门会同本级人民政府有关部门、军事机关，依据国民经济和社会发展规划、全国海洋功能区划，组织编制全国海岛保护规划，报国务院审批。",
          .relatedProvision, "第9条全国海岛保护规划。"⟩,
        ⟨art1Purposes.reading.source.atPosition (.ordinary 10) "1"
          "沿海省、自治区人民政府海洋主管部门会同本级人民政府有关部门、军事机关，依据全国海岛保护规划、省域城镇体系规划和省、自治区土地利用总体规划，组织编制省域海岛保护规划，报省、自治区人民政府审批，并报国务院备案。",
          .relatedProvision, "第10条第1款省域海岛保护规划。"⟩,
        ⟨art1Purposes.reading.source.atPosition (.ordinary 10) "2"
          "沿海直辖市人民政府组织编制的城市总体规划，应当包括本行政区域内海岛保护专项规划。",
          .relatedProvision, "第10条第2款直辖市海岛保护专项规划。"⟩,
        ⟨art1Purposes.reading.source.atPosition (.ordinary 11) "4"
          "县域海岛保护规划报省、自治区人民政府审批，并报国务院海洋主管部门备案。",
          .relatedProvision, "第11条县域海岛保护规划。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第二章共设全国规划、省域规划、直辖市专项规划、市县镇规划及第12条可利用无居民海岛保护和利用规划五类规划。"
     scopeNote := "用于对照第12条是否规定审批机关以及第13条修改程序的法定索引范围。" },
   [.nationalArt9, .provincialArt10, .municipalSpecialArt10, .countyOrTownArt11, .exploitableUninhabitedArt12]⟩

@[legal_model] def chapter2PlanMapping : LegalModel.EnumerationMapping chapter2PlanKinds where
  entries :=
    [("全国海岛保护规划", [.nationalArt9]),
     ("省域海岛保护规划", [.provincialArt10]),
     ("海岛保护专项规划", [.municipalSpecialArt10]),
     ("县域海岛保护规划", [.countyOrTownArt11]),
     ("可利用无居民海岛的保护和利用规划", [.exploitableUninhabitedArt12])]

/-- 第12条单条文本是否明确指定可利用无居民海岛保护和利用规划的审批主体：
第9条指定国务院，第10条指定省、自治区人民政府或直辖市总规审批路径，第11条指定省、自治区人民政府或市镇总规路径，
第12条仅授权沿海县级人民政府“可以组织编制”，未明定审批主体（返回 `none`）。 -/
@[legal_model] def expressApprovalArticleInChapter2 : IslandPlanKind → Option Nat
  | .nationalArt9 => some 9
  | .provincialArt10 => some 10
  | .municipalSpecialArt10 => some 10
  | .countyOrTownArt11 => some 11
  | .exploitableUninhabitedArt12 => none

/-- 第13条明文列举的修改审批程序条号映射：仅指第9、10、11条，未列第12条。 -/
@[legal_model] def art13ExpressAmendmentArticle : IslandPlanKind → Option Nat
  | .nationalArt9 => some 9
  | .provincialArt10 => some 10
  | .municipalSpecialArt10 => some 10
  | .countyOrTownArt11 => some 11
  | .exploitableUninhabitedArt12 => none

@[legal_model] def art12ApprovalModel : LegalModel (IslandPlanKind → Option Nat) :=
  ⟨{ source := chapter2PlanKinds.reading.source
     supporting := chapter2PlanKinds.reading.supporting
     methods := [.literal, .systematic]
     conclusion := "第12条仅规定沿海县级人民政府可以组织编制可利用无居民海岛的保护和利用规划，未在本条明定审批机关与备案程序。"
     scopeNote := "仅忠实反映《海岛保护法》第9—12条正文，不否定配套规章或地方实施办法另行细化审批程序的可能。" },
   expressApprovalArticleInChapter2⟩

@[legal_model] def art13AmendmentModel : LegalModel (IslandPlanKind → Option Nat) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 13) "1"
        "修改海岛保护规划，应当依照本法第九条、第十条、第十一条规定的审批程序报经批准。"
     supporting :=
       [⟨chapter2PlanKinds.reading.source, .relatedProvision, "第12条可利用无居民海岛保护和利用规划未被第13条援引。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第13条修改程序明确且穷尽式援引第9、10、11条，未将第12条可利用无居民海岛保护和利用规划纳入援引清单。"
     scopeNote := "揭示第12条与第13条的文本衔接缺口；该缺口属待补规范空白（interpretiveGap）还是第13条有意限缩于宏观保护规划，留待法学复核。" },
   art13ExpressAmendmentArticle⟩

/-- 第13条双竞争解释对照模型：
- `.1`（文义缺口读法）：仅第9、10、11条所列四类规划具备法定修改审批程序，第12条规划无对应修改程序；
- `.2`（类推/县域并轨读法）：实务将第12条规划并轨参照第11条县域规划或配套规章办理，从而五类规划均有可援用程序。 -/
@[legal_model] def art13DualReadingsModel : LegalModel (IslandPlanKind → Bool × Bool) :=
  ⟨{ source := art13AmendmentModel.reading.source
     supporting := art13AmendmentModel.reading.supporting
     methods := [.literal, .systematic, .purposive]
     conclusion := "并列呈现第13条文义缺口读法（`.1`）与参照第11条并轨类推读法（`.2`），二者在第12条可利用无居民海岛保护和利用规划上给出相反结论。"
     scopeNote := "竞争读法并列对照，均未经有权解释最终裁定，交由法学复核。" },
   fun k =>
     ((art13AmendmentModel.expected k).isSome,
      match art13AmendmentModel.expected k with
      | some _ => true
      | none => (art12ApprovalModel.expected k).isNone)⟩

/-- 候选解释列表：对照第12条规划在文义读法与并轨类推读法下的分歧。 -/
@[legal_auxiliary "将第13条两个已绑定竞争读法组装为 Kernel.Interpretation.Candidate 列表以证分歧"]
def art13CandidateReadings : List (Interpretation.Candidate IslandPlanKind) :=
  [ { id := "island-art13-literal-omission"
      provisionId := "cn_07_016#art13"
      methods := [.literal, .systematic]
      basis := { kind := .statutoryText, sourceTitle := "《海岛保护法》第12、13条", effectiveDate := some 20100301 }
      status := .admissibleOpen
      applies := fun _ => True
      holds := fun k => (art13DualReadingsModel.expected k).1 = true },
    { id := "island-art13-analogized-art11"
      provisionId := "cn_07_016#art13"
      methods := [.purposive, .systematic]
      basis := { kind := .doctrinalOpinion, sourceTitle := "参照第11条或配套规章并轨办理之解释假设", effectiveDate := some 20100301 }
      status := .admissibleOpen
      applies := fun _ => True
      holds := fun k => (art13DualReadingsModel.expected k).2 = true } ]

/-- 反隐藏缺口定理（对应全国审计线索 `6caaf589ef4b`）：
第12条可利用无居民海岛保护和利用规划在《海岛保护法》第二章内既无第12条明文审批主体，
亦落空于第13条仅列第9、10、11条的修改程序清单；其余四类规划均同时具备明文审批与修改条号。 -/
theorem art12_art13_plan_approval_and_amendment_gap :
    art12ApprovalModel.expected .exploitableUninhabitedArt12 = none ∧
    art13AmendmentModel.expected .exploitableUninhabitedArt12 = none ∧
    art13AmendmentModel.expected .nationalArt9 = some 9 ∧
    art13AmendmentModel.expected .provincialArt10 = some 10 ∧
    art13AmendmentModel.expected .countyOrTownArt11 = some 11 := by
  decide

/-- 多解释分歧定理：就第12条规划是否存在本法内法定修改程序，文义读法与并轨类推读法给出严格相反结论。 -/
theorem art12_art13_readings_disagree :
    Interpretation.DisagreeOn (fun _ : IslandPlanKind => True)
      (fun k => (art13DualReadingsModel.expected k).1 = true)
      (fun k => (art13DualReadingsModel.expected k).2 = true) := by
  refine ⟨.exploitableUninhabitedArt12, trivial, Or.inr ⟨rfl, by decide⟩⟩

/-- 第14条：海岛综合统计调查计划（会同拟定、依法批准、组织实施、发布公报）。 -/
@[legal_model] def art14StatisticsModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 14) "1"
        "国家建立完善海岛统计调查制度。国务院海洋主管部门会同有关部门拟定海岛综合统计调查计划，依法经批准后组织实施，并发布海岛统计调查公报。"
     methods := [.literal]
     conclusion := "海岛综合统计调查须经国务院海洋主管部门会同有关部门拟定、依法获批、组织实施并发布公报。"
     scopeNote := "限第14条四步闭环要件，不核统计口径细节。"
     externalFacts := ["会同拟定计划、依法批准、组织实施及发布公报四项事实。"] },
   fun drafted approved executed published =>
     FactStatus.all [drafted, approved, executed, published]⟩

theorem art14_statistics_iff (d a e p : FactStatus) :
    art14StatisticsModel.expected d a e p = .established ↔
      d = .established ∧ a = .established ∧ e = .established ∧ p = .established := by
  change FactStatus.all [d, a, e, p] = .established ↔ _
  simp only [FactStatus.all, FactStatus.and_eq_established_iff, and_true]

/-- 第15条：海岛管理信息系统、自然资源调查评估与保护利用监视监测。 -/
@[legal_model] def art15MonitoringModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 15) "1"
        "国家建立海岛管理信息系统，开展海岛自然资源的调查评估，对海岛的保护与利用等状况实施监视、监测。"
     methods := [.literal]
     conclusion := "信息系统建设、自然资源调查评估与保护利用监视监测构成第15条三项并行制度要素。"
     scopeNote := "制度履职核验，不替代具体技术监测标准。"
     externalFacts := ["信息系统建成情况、调查评估开展情况及监视监测实施情况。"] },
   fun infoSystem resourceEval surveillance =>
     FactStatus.all [infoSystem, resourceEval, surveillance]⟩

theorem art15_monitoring_iff (i r s : FactStatus) :
    art15MonitoringModel.expected i r s = .established ↔
      i = .established ∧ r = .established ∧ s = .established := by
  change FactStatus.all [i, r, s] = .established ↔ _
  simp only [FactStatus.all, FactStatus.and_eq_established_iff, and_true]

/-! ## 第四部分：海岛一般生态保护、专项资金与公共设施保护（第17—23、58条） -/

/-- 第17条：海岛植被淡水涵养与有居民海岛三类供水工程支持。 -/
@[legal_model, legal_non_action] inductive FreshwaterFacility where
  | storage
  | desalination
  | externalDiversion
  deriving DecidableEq, Repr

@[legal_model] def art17Facilities : LegalModel (List FreshwaterFacility) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 17) "1"
        "国家保护海岛植被，促进海岛淡水资源的涵养；支持有居民海岛淡水储存、海水淡化和岛外淡水引入工程设施的建设。"
     methods := [.literal]
     conclusion := "国家明确支持有居民海岛淡水储存、海水淡化与岛外淡水引入三类工程设施建设。"
     scopeNote := "仅限有居民海岛供水工程支持范围，不代表豁免环保或用地审批。" },
   [.storage, .desalination, .externalDiversion]⟩

@[legal_model] def art17FacilityMapping : LegalModel.EnumerationMapping art17Facilities where
  entries :=
    [("淡水储存", [.storage]),
     ("海水淡化", [.desalination]),
     ("岛外淡水引入", [.externalDiversion])]

@[legal_model] def art17SupportEligible : LegalModel (FactStatus → FreshwaterFacility → FactStatus) :=
  ⟨{ source := art17Facilities.reading.source
     methods := [.literal]
     conclusion := "仅当对象为有居民海岛时，上述三类淡水工程设施落入第17条后半句法定支持范围。"
     scopeNote := "无居民海岛适用第三节专项规范，不自动落入本句支持对象。"
     externalFacts := ["海岛是否属有居民海岛。"] },
   fun inhabited _ => inhabited⟩

theorem art17_support_iff (i : FactStatus) (fac : FreshwaterFacility) :
    art17SupportEligible.expected i fac = .established ↔ i = .established := by
  rfl

/-- 第18条：海岛科学研究活动的底线禁令（不得造成海岛及其周边海域生态系统破坏）。 -/
@[legal_model] def art18ResearchLawful : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 18) "1"
        "国家支持利用海岛开展科学研究活动。在海岛从事科学研究活动不得造成海岛及其周边海域生态系统破坏。"
     methods := [.literal]
     conclusion := "开展海岛科学研究须同时属于科研活动且未造成海岛及其周边海域生态系统破坏。"
     scopeNote := "在无居民海岛采集样本仍须另核第29条审批要件。"
     externalFacts := ["是否属科研活动、是否造成海岛及其周边海域生态系统破坏。"] },
   fun isResearch causesEcosystemDestruction => isResearch.and causesEcosystemDestruction.not⟩

theorem art18_research_iff (r d : FactStatus) :
    art18ResearchLawful.expected r d = .established ↔ r = .established ∧ d = .negated := by
  cases r <;> cases d <;> decide

/-- 第19条：海岛物种登记与依法保护管理。 -/
@[legal_model] def art19SpeciesModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 19) "1"
        "国家开展海岛物种登记，依法保护和管理海岛生物物种。"
     methods := [.literal]
     conclusion := "第19条要求同时开展海岛物种登记并依法实施生物物种保护与管理。"
     scopeNote := "涉国家重点保护野生动植物另须核对对应专门法。"
     externalFacts := ["是否纳入物种登记、是否依法实施保护管理。"] },
   fun registered protectedAndManaged => registered.and protectedAndManaged⟩

theorem art19_species_iff (r p : FactStatus) :
    art19SpeciesModel.expected r p = .established ↔ r = .established ∧ p = .established :=
  FactStatus.and_eq_established_iff r p

/-- 第20条：海岛可再生能源开发利用、生态建设等实验基地支持。 -/
@[legal_model, legal_non_action] inductive PilotBaseKind where
  | renewableEnergy
  | ecologicalConstruction
  deriving DecidableEq, Repr

@[legal_model] def art20PilotKinds : LegalModel (List PilotBaseKind) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 20) "1"
        "国家支持在海岛建立可再生能源开发利用、生态建设等实验基地。"
     methods := [.literal]
     conclusion := "第20条明列可再生能源开发利用与生态建设两类实验基地；“等实验基地”不自动扩张。"
     scopeNote := "仅限明列两类实验基地，选址与施工仍受规划和生态红线约束。" },
   [.renewableEnergy, .ecologicalConstruction]⟩

@[legal_model] def art20PilotMapping : LegalModel.EnumerationMapping art20PilotKinds where
  entries :=
    [("可再生能源开发利用", [.renewableEnergy]),
     ("生态建设", [.ecologicalConstruction])]

@[legal_model] def art20Model : LegalModel (FactStatus → PilotBaseKind → FactStatus) :=
  ⟨{ source := art20PilotKinds.reading.source
     methods := [.literal]
     conclusion := "在海岛建设明列两类实验基地且符合法定范围时落入第20条支持范围。"
     scopeNote := "不替代第24—30条具体用地、用岛或环评许可。"
     externalFacts := ["项目是否位于本法所称海岛且属于可再生能源开发利用或生态建设实验基地。"] },
   fun onIsland _ => onIsland⟩

theorem art20_pilot_iff (o : FactStatus) (k : PilotBaseKind) :
    art20Model.expected o k = .established ↔ o = .established := by
  rfl

/-- 第21条：海岛保护专项资金的三项法定用途（专款专用边界）。 -/
@[legal_model, legal_non_action] inductive SpecialFundUse where
  | islandProtection
  | ecologicalRestoration
  | scientificResearch
  | unrelatedCommercialUse
  deriving DecidableEq, Repr

attribute [legal_auxiliary "非第21条明列三项用途的其他商业或无关支出，用于刻画专项资金用途限制边界"] SpecialFundUse.unrelatedCommercialUse

@[legal_model] def art21FundUses : LegalModel (List SpecialFundUse) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 21) "1"
        "国家安排海岛保护专项资金，用于海岛的保护、生态修复和科学研究活动。"
     methods := [.literal]
     conclusion := "第21条限定海岛保护专项资金用于海岛保护、生态修复与科学研究活动三类用途。"
     scopeNote := "不自动扩展至一般经营性开发项目。" },
   [.islandProtection, .ecologicalRestoration, .scientificResearch]⟩

@[legal_model] def art21FundUseMapping : LegalModel.EnumerationMapping art21FundUses where
  entries :=
    [("海岛的保护", [.islandProtection]),
     ("生态修复", [.ecologicalRestoration]),
     ("科学研究活动", [.scientificResearch])]

@[legal_model] def art21FundEligible (u : SpecialFundUse) : Bool :=
  art21FundUses.expected.contains u

@[legal_model] def art21Model : LegalModel (SpecialFundUse → Bool) :=
  ⟨{ source := art21FundUses.reading.source
     methods := [.literal]
     conclusion := "仅属于海岛保护、生态修复或科学研究活动三类法定用途之一，方符合第21条专项资金用途。"
     scopeNote := "仅核用途合法性，不代替财政预算审批与绩效管理。" },
   art21FundEligible⟩

theorem art21_fund_use_iff (u : SpecialFundUse) :
    art21Model.expected u = true ↔
      u = .islandProtection ∨ u = .ecologicalRestoration ∨ u = .scientificResearch := by
  cases u <;> decide

/-- 第22条第2款明列的五类海岛公益设施。 -/
@[legal_model, legal_non_action] inductive PublicWelfareFacility where
  | navigationAids
  | surveying
  | meteorologicalObservation
  | marineMonitoring
  | seismicMonitoring
  deriving DecidableEq, Repr

@[legal_model] def art22PublicFacilities : LegalModel (List PublicWelfareFacility) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 22) "2"
        "国家保护依法设置在海岛的助航导航、测量、气象观测、海洋监测和地震监测等公益设施，禁止损毁或者擅自移动，妨碍其正常使用。"
     methods := [.literal]
     conclusion := "第22条第2款明列助航导航、测量、气象观测、海洋监测、地震监测五类依法设置的公益设施。"
     scopeNote := "“等公益设施”不从“等”字自动扩张，须依配套依据核定。" },
   [.navigationAids, .surveying, .meteorologicalObservation, .marineMonitoring, .seismicMonitoring]⟩

@[legal_model] def art22FacilityMapping : LegalModel.EnumerationMapping art22PublicFacilities where
  entries :=
    [("助航导航", [.navigationAids]),
     ("测量", [.surveying]),
     ("气象观测", [.meteorologicalObservation]),
     ("海洋监测", [.marineMonitoring]),
     ("地震监测", [.seismicMonitoring])]

/-- 第22条第1款与第2款：破坏危害军事设施，或损毁/擅自移动依法设置的公益设施（含妨碍正常使用）。 -/
@[legal_model] def art22ProtectionModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 22) "1"
        "国家保护设置在海岛的军事设施，禁止破坏、危害军事设施的行为。"
     supporting := [⟨art22PublicFacilities.reading.source, .relatedProvision, "第22条第2款公益设施保护禁令。"⟩]
     methods := [.literal]
     conclusion := "对军事设施禁止破坏、危害；对依法设置的五类公益设施禁止损毁、擅自移动或妨碍正常使用。"
     scopeNote := "仅判第22条行为禁令触发，罚则转致见第52条模型；公益设施未依法设置时不直接落入第2款保护对象。"
     externalFacts := ["破坏或危害军事设施事实、公益设施依法设置事实、损毁或擅自移动事实、妨碍正常使用事实。"] },
   fun harmMilitary lawfulPublic damagedOrMoved impairsUse =>
     (harmMilitary, lawfulPublic.and (damagedOrMoved.or impairsUse))⟩

theorem art22_protection_iff (m l d u : FactStatus) :
    ((art22ProtectionModel.expected m l d u).1 = .established ↔ m = .established) ∧
    ((art22ProtectionModel.expected m l d u).2 = .established ↔
      l = .established ∧ (d = .established ∨ u = .established)) := by
  constructor
  · rfl
  · change l.and (d.or u) = .established ↔ _
    cases l <;> cases d <;> cases u <;> decide

/-- 第23条明列有居民海岛开发建设须遵守的六大关联法律领域。 -/
@[legal_model, legal_non_action] inductive InhabitedComplianceDomain where
  | urbanRuralPlanning
  | environmentalProtection
  | landAdministration
  | seaAreaUse
  | waterResources
  | forestProtection
  deriving DecidableEq, Repr

@[legal_model] def art23Domains : LegalModel (List InhabitedComplianceDomain) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 23) "1"
        "有居民海岛的开发、建设应当遵守有关城乡规划、环境保护、土地管理、海域使用管理、水资源和森林保护等法律、法规的规定，保护海岛及其周边海域生态系统。"
     methods := [.literal]
     conclusion := "有居民海岛开发建设须遵守城乡规划、环境保护、土地管理、海域使用管理、水资源与森林保护等六类明列法律法规并保护生态系统。"
     scopeNote := "仅核明列六类合规与生态保护的合取要求，“等法律、法规”另须结合具体项目核查。" },
   [.urbanRuralPlanning, .environmentalProtection, .landAdministration,
    .seaAreaUse, .waterResources, .forestProtection]⟩

@[legal_model] def art23DomainMapping : LegalModel.EnumerationMapping art23Domains where
  entries :=
    [("城乡规划", [.urbanRuralPlanning]),
     ("环境保护", [.environmentalProtection]),
     ("土地管理", [.landAdministration]),
     ("海域使用管理", [.seaAreaUse]),
     ("水资源", [.waterResources]),
     ("森林保护", [.forestProtection])]

@[legal_model] def art23ComplianceModel :
    LegalModel (FactStatus → (InhabitedComplianceDomain → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := art23Domains.reading.source
     methods := [.literal]
     conclusion := "有居民海岛开发建设须逐项符合六类明列法律法规且落实海岛及其周边海域生态系统保护要求。"
     scopeNote := "任一领域违规即否定整体第23条合规状态。"
     externalFacts := ["是否属有居民海岛开发建设、六类法律法规合规情况及生态保护履行情况。"] },
   fun inhabitedDev domainOk ecoProtected =>
     inhabitedDev.and ((FactStatus.all (art23Domains.expected.map domainOk)).and ecoProtected)⟩

theorem art23_compliance_iff (i e : FactStatus) (d : InhabitedComplianceDomain → FactStatus) :
    art23ComplianceModel.expected i d e = .established ↔
      i = .established ∧ (∀ dom, d dom = .established) ∧ e = .established := by
  change i.and ((FactStatus.all (art23Domains.expected.map d)).and e) = .established ↔ _
  simp only [FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff, List.mem_map]
  constructor
  · rintro ⟨hi, hd, he⟩
    refine ⟨hi, fun dom => hd _ ⟨dom, by cases dom <;> decide, rfl⟩, he⟩
  · rintro ⟨hi, hd, he⟩
    refine ⟨hi, fun _ ⟨dom, _, hEq⟩ => hEq ▸ hd dom, he⟩

/-- 第58条：本法施行日期界限（2010年3月1日，`20100301`）。 -/
@[legal_model] def art58InForceOn (queryDay : Day) : Bool :=
  decide (20100301 ≤ queryDay)

@[legal_model] def art58Model : LegalModel (Day → Bool) :=
  ⟨{ source := art1Purposes.reading.source.atPosition (.ordinary 58) "1"
        "本法自2010年3月1日起施行。"
     methods := [.literal]
     conclusion := "本法自2010年3月1日（含当日）起施行，之前日期尚未施行。"
     scopeNote := "仅刻画第58条字面施行起算日，不判断具体历史事件之溯及力或后续修法废止事件。"
     assumptions := ["日期采用 Kernel.TemporalValidity.Day（YYYYMMDD 整数）精确表达。"] },
   art58InForceOn⟩

theorem art58_effective_day_boundary (d : Day) :
    (art58Model.expected d = true ↔ 20100301 ≤ d) ∧
    art58Model.expected 20100228 = false ∧
    art58Model.expected 20100301 = true := by
  refine ⟨?_, rfl, rfl⟩
  simp [art58Model, art58InForceOn]

/-! ## 匿名边界与定位回归 -/

example :
    let naturalIsland : MarineFeature :=
      ⟨.established, .established, .established, .established, .established, .negated⟩
    let lowTide : MarineFeature :=
      ⟨.established, .established, .established, .established, .negated, .negated⟩
    let artificial : MarineFeature :=
      ⟨.established, .negated, .established, .established, .established, .negated⟩
    art2Model.expected naturalIsland .established = .established ∧
    (art57Model.expected naturalIsland).uninhabited = .established ∧
    art2Model.expected lowTide .established = .negated ∧
    art56Model.expected lowTide .established = .established ∧
    art2Model.expected artificial .established = .negated ∧
    art56Model.expected artificial .established = .negated := by
  decide

example :
    art21Model.expected .islandProtection = true ∧
    art21Model.expected .ecologicalRestoration = true ∧
    art21Model.expected .scientificResearch = true ∧
    art21Model.expected .unrelatedCommercialUse = false ∧
    art8Procedure.expected .established .established .established .established .negated = .established ∧
    art8Procedure.expected .established .established .established .negated .negated = .negated := by
  decide

end CnLaw.Semantics.Ecology.IslandProtection.IslandDefinitionsAndPlanning
