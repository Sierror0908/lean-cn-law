import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Ecology.EcologyCodeBook1.Common

/-!
# 《中华人民共和国生态环境法典》第一编总则：基本规定与监督管理体制（第1至23条）

- **正式法名**：《中华人民共和国生态环境法典》（全国目录 `cn_07_001`）
- **版本与施行**：2026年3月12日第十四届全国人民代表大会第四次会议通过（中华人民共和国主席令第七十号），
  自2026年8月15日起施行；逐字核对固定镜像 `lexifina/china-law@8cfb75cfc5/法律/生态环境法典`（第1至23条）。
- **已建模条款**：
  1. 第一章 基本规定（第1至15条）：立法目的与宪法依据、生态环境法定外延、域内与域外双重适用边界、
     生态文明理念与最严格法治、基本国策与降碳减污扩绿增长协同、六项基本原则、普遍保护义务、
     各级政府与地方海域属地负责、生产经营者五重义务与损害担责、公民绿色低碳义务、
     安全前提下的数字与人工智能技术应用、四类主体宣教与舆论监督、显著成绩表彰奖励、
     国际条约履约与合作、全国生态日（8月15日）精确公历日期判定；
  2. 第二章第一节 监督管理体制和工作机制（第16至23条）：县级以上政府统筹督促、
     生态环境/自然资源/其他部门与军队三轨监管体制、生态环境保护责任清单、
     省市县乡四级河湖长制与林长制、县级以上地方协调联动、跨行政区域重点与非重点双轨协调、
     生态安全四项能力体系、信息共享平台与动态更新义务。
- **共用口径与边界**：
  - 全部外部事实均采用三态 `FactStatus`（`established` / `negated` / `undetermined`），
    未查明事实绝不塌缩为否定；每条主规则均给出覆盖全体输出字段的全称成立与否定充要刻画定理。
  - 第15条“每年8月15日”通过 `CnLaw.Kernel.TimePeriod.Ymd.valid` 核验公历合法性，非法日期失败关闭返回 `.undetermined`。
-/

namespace CnLaw.Semantics.Ecology.EcologyCodeBook1.GeneralAndGovernance

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.LegalModel
open CnLaw.Semantics.Ecology.EcologyCodeBook1

/-! ## 第一章 基本规定（第1至15条） -/

/-- 第1条：立法宪法依据与法定核心目标核对要件。 -/
@[legal_model] structure Art1Facts where
  groundedInConstitution : FactStatus
  protectsEcologyAndPreventsPollution : FactStatus
  safeguardsHealthAndEcoRights : FactStatus
  maintainsEcoSecurityAndGreenDev : FactStatus
  deriving DecidableEq, Repr

/-- 第1条：规范或制度是否同时满足宪法依据与本法基本立法目的。 -/
@[legal_model] def art1LegislativePurpose : LegalModel (Art1Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 1) "1"
      "为了保护生态环境，防治污染和其他公害，保障公众健康和生态环境权益，维护生态安全，推动绿色低碳发展，建设生态文明，全面推进美丽中国建设，加快推进人与自然和谐共生的现代化，实现中华民族永续发展，根据宪法，制定本法。")
    "第1条确立本法以宪法为依据，并集成生态环境保护、污染防治、公众健康与权益保障、生态安全及绿色低碳发展目标。"
    "仅刻画总则目的与合宪性校验要件，不替代具体条文的实体构成要件。"
    (fun f => fsAnd4 f.groundedInConstitution f.protectsEcologyAndPreventsPollution
      f.safeguardsHealthAndEcoRights f.maintainsEcoSecurityAndGreenDev)
    (externalFacts := ["相关制度或措施是否具宪法依据并服务于第1条法定目标"])

theorem art1_purpose_full_spec (f : Art1Facts) :
    (art1LegislativePurpose.expected f = .established ↔
      f.groundedInConstitution = .established ∧
      f.protectsEcologyAndPreventsPollution = .established ∧
      f.safeguardsHealthAndEcoRights = .established ∧
      f.maintainsEcoSecurityAndGreenDev = .established) ∧
    (art1LegislativePurpose.expected f = .negated ↔
      f.groundedInConstitution = .negated ∨
      f.protectsEcologyAndPreventsPollution = .negated ∨
      f.safeguardsHealthAndEcoRights = .negated ∨
      f.maintainsEcoSecurityAndGreenDev = .negated) := by
  simp [art1LegislativePurpose, LegalModel.literal, fsAnd4_est, fsAnd4_neg]

/-- 第2条明列的生态环境组成空间与自然因素类别（含“等”开放兜底）。 -/
@[legal_model, legal_non_action] inductive EcoElementCategory where
  | atmosphere | water | ocean | land | mineral | forest | mountain | grassland
  | wetland | glacier | plateau | desert | wildlife | naturalHeritage
  | culturalHeritage | natureReserve | urbanAndRural | otherNaturalFactor
  deriving DecidableEq, Repr

@[legal_model] def art2EcoElementList : LegalModel (List EcoElementCategory) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 2) "1"
      "本法所称生态环境，是指影响人类生存和发展以及生态系统功能的各种天然的和经过人工改造的自然空间、自然因素及其相互联系与作用的总体，包括大气、水、海洋、土地、矿藏、森林、山岭、草原、湿地、冰川、高原、荒漠、野生生物、自然遗迹、人文遗迹、自然保护地、城市和乡村等。")
    "第2条以“天然的与经过人工改造的自然空间、自然因素及其相互联系与作用的总体”界定生态环境，并开放列举十八类具体要素（含兜底）。"
    "兜底项 `otherNaturalFactor` 仅标示原文“等”之开放结构，具体对象仍须核验是否影响人类生存发展或生态系统功能。"
    [.atmosphere, .water, .ocean, .land, .mineral, .forest, .mountain, .grassland,
     .wetland, .glacier, .plateau, .desert, .wildlife, .naturalHeritage,
     .culturalHeritage, .natureReserve, .urbanAndRural, .otherNaturalFactor]

@[legal_model] def art2EcoElementTerms : LegalModel.EnumerationMapping art2EcoElementList :=
  art2EcoElementList.mapAtoms [
    ("大气", .atmosphere),
    ("水", .water),
    ("海洋", .ocean),
    ("土地", .land),
    ("矿藏", .mineral),
    ("森林", .forest),
    ("山岭", .mountain),
    ("草原", .grassland),
    ("湿地", .wetland),
    ("冰川", .glacier),
    ("高原", .plateau),
    ("荒漠", .desert),
    ("野生生物", .wildlife),
    ("自然遗迹", .naturalHeritage),
    ("人文遗迹", .culturalHeritage),
    ("自然保护地", .natureReserve),
    ("城市和乡村", .urbanAndRural),
    ("等", .otherNaturalFactor)
  ]

/-- 第2条：具体对象是否落入本法“生态环境”定义要件。 -/
@[legal_model] structure Art2Facts where
  category : EcoElementCategory
  isNaturalOrModifiedSpaceOrFactor : FactStatus
  affectsHumanSurvivalOrEcosystemFunction : FactStatus
  deriving DecidableEq, Repr

/-- 第2条：列举要素或兜底自然因素只要系天然或人工改造自然空间/因素且影响人类生存发展或生态系统功能，即属本法所称生态环境。 -/
@[legal_model] def art2EcologyDefinition : LegalModel (Art2Facts → FactStatus) :=
  art2EcoElementList.withExpected
    (fun f =>
      let listed := match f.category with
        | .otherNaturalFactor => f.isNaturalOrModifiedSpaceOrFactor
        | _ => .established
      listed.and f.affectsHumanSurvivalOrEcosystemFunction)
    "对已明列的自然空间与因素，须结合其影响人类生存和发展或生态系统功能认定；对兜底类别须额外核实其属天然或人工改造自然空间或因素。"
    "仅界定第2条总则外延，不取代各分编关于特定资源或污染物的专门定义。"

theorem art2_definition_full_spec (f : Art2Facts) :
    (art2EcologyDefinition.expected f = .established ↔
      (f.category ≠ .otherNaturalFactor ∨ f.isNaturalOrModifiedSpaceOrFactor = .established) ∧
      f.affectsHumanSurvivalOrEcosystemFunction = .established) ∧
    (art2EcologyDefinition.expected f = .negated ↔
      (f.category = .otherNaturalFactor ∧ f.isNaturalOrModifiedSpaceOrFactor = .negated) ∨
      f.affectsHumanSurvivalOrEcosystemFunction = .negated) := by
  cases hcat : f.category <;>
    simp [hcat, art2EcologyDefinition, LegalModel.withExpected, fs_and_eq_established_iff,
      fs_and_eq_negated_iff]

/-- 第3条：域内适用与域外效果适用要件。 -/
@[legal_model] structure Art3Facts where
  inPrcTerritoryOrAdminSea : FactStatus
  isEcoProtectionActivity : FactStatus
  outsidePrcTerritoryAndAdminSea : FactStatus
  causesOrMayCauseDomesticPollutionOrDamage : FactStatus
  deriving DecidableEq, Repr

/-- 第3条双轨适用判定结果：`(域内活动适用本法, 域外危害活动适用本法相关规定, 任一路径适用)`。 -/
@[legal_model] structure Art3Outcome where
  domesticApplies : FactStatus
  extraterritorialApplies : FactStatus
  anyApplies : FactStatus
  deriving DecidableEq, Repr

/-- 第3条：第1款域内活动适用与第2款域外造成或可能造成境内污染破坏适用。 -/
@[legal_model] def art3TerritorialScope : LegalModel (Art3Facts → Art3Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 3) "1"
      "中华人民共和国领域和中华人民共和国管辖的其他海域内的污染防治、生态保护、绿色低碳发展等生态环境保护相关活动，适用本法。")
    "第3条区分域内生态环境保护相关活动全面适用（第1款）与域外造成或可能造成境内污染破坏适用相关规定（第2款）两条独立路径。"
    "仅刻画空间适用边界，具体涉外管辖与救济程序受国际条约及第55条等相关条款约束。"
    (supporting := [
      .related
        (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 3) "2"
          "在中华人民共和国领域和中华人民共和国管辖的其他海域以外，造成或者可能造成中华人民共和国领域和中华人民共和国管辖的其他海域环境污染、生态破坏的，适用本法相关规定。")
        "第3条第2款确立域外效果原则适用边界。"
    ])
    (externalFacts := ["活动发生地是否在中华人民共和国领域或管辖海域内外", "活动是否属生态环境保护相关活动", "域外行为是否造成或可能造成境内环境污染或生态破坏"])
    (fun f =>
      let dom := f.inPrcTerritoryOrAdminSea.and f.isEcoProtectionActivity
      let ext := f.outsidePrcTerritoryAndAdminSea.and f.causesOrMayCauseDomesticPollutionOrDamage
      ⟨dom, ext, dom.or ext⟩)

theorem art3_territorial_scope_full_spec (f : Art3Facts) :
    ((art3TerritorialScope.expected f).domesticApplies = .established ↔
      f.inPrcTerritoryOrAdminSea = .established ∧ f.isEcoProtectionActivity = .established) ∧
    ((art3TerritorialScope.expected f).domesticApplies = .negated ↔
      f.inPrcTerritoryOrAdminSea = .negated ∨ f.isEcoProtectionActivity = .negated) ∧
    ((art3TerritorialScope.expected f).extraterritorialApplies = .established ↔
      f.outsidePrcTerritoryAndAdminSea = .established ∧
      f.causesOrMayCauseDomesticPollutionOrDamage = .established) ∧
    ((art3TerritorialScope.expected f).extraterritorialApplies = .negated ↔
      f.outsidePrcTerritoryAndAdminSea = .negated ∨
      f.causesOrMayCauseDomesticPollutionOrDamage = .negated) ∧
    ((art3TerritorialScope.expected f).anyApplies = .established ↔
      (f.inPrcTerritoryOrAdminSea = .established ∧ f.isEcoProtectionActivity = .established) ∨
      (f.outsidePrcTerritoryAndAdminSea = .established ∧
       f.causesOrMayCauseDomesticPollutionOrDamage = .established)) ∧
    ((art3TerritorialScope.expected f).anyApplies = .negated ↔
      (f.inPrcTerritoryOrAdminSea = .negated ∨ f.isEcoProtectionActivity = .negated) ∧
      (f.outsidePrcTerritoryAndAdminSea = .negated ∨
       f.causesOrMayCauseDomesticPollutionOrDamage = .negated)) := by
  simp [art3TerritorialScope, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff]

/-- 第4条：生态文明治理指导思想与最严格法治保护核对要件。 -/
@[legal_model] structure Art4Facts where
  upholdsPartyLeadership : FactStatus
  upholdsRespectAdaptProtectNature : FactStatus
  implementsGreenMountainsMechanism : FactStatus
  enforcesStrictestRuleOfLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art4GuidingFramework : LegalModel (Art4Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 4) "1"
      "生态环境保护坚持中国共产党的领导，贯彻习近平生态文明思想，树立尊重自然、顺应自然、保护自然的生态文明理念，坚持良好生态环境是最普惠的民生福祉，完善落实绿水青山就是金山银山理念的体制机制，坚持用最严格制度最严密法治保护生态环境。")
    "第4条规定生态环境保护在领导体制、生态文明理念、转化机制与最严格法治保障四方面的根本遵循。"
    "属指导原则与制度建设基准，不单独创设具体行政处罚。"
    (fun f => fsAnd4 f.upholdsPartyLeadership f.upholdsRespectAdaptProtectNature
      f.implementsGreenMountainsMechanism f.enforcesStrictestRuleOfLaw)
    (externalFacts := ["治理制度是否落实党的领导、生态文明理念、价值转化机制与最严格法治要求"])

theorem art4_guiding_framework_full_spec (f : Art4Facts) :
    (art4GuidingFramework.expected f = .established ↔
      f.upholdsPartyLeadership = .established ∧
      f.upholdsRespectAdaptProtectNature = .established ∧
      f.implementsGreenMountainsMechanism = .established ∧
      f.enforcesStrictestRuleOfLaw = .established) ∧
    (art4GuidingFramework.expected f = .negated ↔
      f.upholdsPartyLeadership = .negated ∨
      f.upholdsRespectAdaptProtectNature = .negated ∨
      f.implementsGreenMountainsMechanism = .negated ∨
      f.enforcesStrictestRuleOfLaw = .negated) := by
  simp [art4GuidingFramework, LegalModel.literal, fsAnd4_est, fsAnd4_neg]

/-- 第5条：基本国策与协同推进政策要件。 -/
@[legal_model] structure Art5Facts where
  conservesResources : FactStatus
  protectsEcology : FactStatus
  coordinatesCarbonPollutionGreenGrowth : FactStatus
  advancesEcoPriorityAndLowCarbon : FactStatus
  deriving DecidableEq, Repr

/-- 第5条双输出：`(符合基本国策要求, 符合协同推进经济技术政策要求)`。 -/
@[legal_model] structure Art5Outcome where
  basicPolicyMet : FactStatus
  coordinatedPolicyMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5BasicNationalPolicy : LegalModel (Art5Facts → Art5Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 5) "1" "节约资源和保护生态环境是国家的基本国策。")
    "第5条第1款确立节约资源与保护生态环境双重基本国策，第2款要求经济技术政策统筹协同推进降碳、减污、扩绿、增长与绿色低碳发展。"
    "刻画宏观国策与政策统筹一致性，不替代具体产业准入审批。"
    (supporting := [
      .related
        (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 5) "2"
          "国家采取有利于保护生态环境、促进人与自然和谐共生的经济、技术等政策措施，统筹产业结构调整、污染防治、生态保护、应对气候变化，协同推进降碳、减污、扩绿、增长，推进生态优先、节约集约和绿色低碳发展。")
        "第5条第2款规定政策协同目标。"
    ])
    (fun f =>
      ⟨f.conservesResources.and f.protectsEcology,
       f.coordinatesCarbonPollutionGreenGrowth.and f.advancesEcoPriorityAndLowCarbon⟩)
    (externalFacts := ["政策措施是否兼顾节约资源与保护生态环境并统筹降碳减污扩绿增长"])

theorem art5_basic_policy_full_spec (f : Art5Facts) :
    ((art5BasicNationalPolicy.expected f).basicPolicyMet = .established ↔
      f.conservesResources = .established ∧ f.protectsEcology = .established) ∧
    ((art5BasicNationalPolicy.expected f).basicPolicyMet = .negated ↔
      f.conservesResources = .negated ∨ f.protectsEcology = .negated) ∧
    ((art5BasicNationalPolicy.expected f).coordinatedPolicyMet = .established ↔
      f.coordinatesCarbonPollutionGreenGrowth = .established ∧
      f.advancesEcoPriorityAndLowCarbon = .established) ∧
    ((art5BasicNationalPolicy.expected f).coordinatedPolicyMet = .negated ↔
      f.coordinatesCarbonPollutionGreenGrowth = .negated ∨
      f.advancesEcoPriorityAndLowCarbon = .negated) := by
  simp [art5BasicNationalPolicy, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第6条明列的六项生态环境保护基本原则。 -/
@[legal_model, legal_non_action] inductive EcoPrinciple where
  | preventionFirst
  | systematicGovernance
  | ecologyPriority
  | greenDevelopment
  | publicParticipation
  | damageAccountability
  deriving DecidableEq, Repr

@[legal_model] def art6Principles : LegalModel (List EcoPrinciple) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 6) "1"
      "生态环境保护坚持预防为主、系统治理、生态优先、绿色发展、公众参与、损害担责的原则。")
    "第6条明列预防为主、系统治理、生态优先、绿色发展、公众参与、损害担责六项并列基本原则。"
    "六项原则须整体遵循，任一原则被实质违反即不满足全原则遵循。"
    [.preventionFirst, .systematicGovernance, .ecologyPriority,
     .greenDevelopment, .publicParticipation, .damageAccountability]

@[legal_model] def art6PrincipleTerms : LegalModel.EnumerationMapping art6Principles :=
  art6Principles.mapAtoms [
    ("预防为主", .preventionFirst),
    ("系统治理", .systematicGovernance),
    ("生态优先", .ecologyPriority),
    ("绿色发展", .greenDevelopment),
    ("公众参与", .publicParticipation),
    ("损害担责", .damageAccountability)
  ]

/-- 第6条：六项基本原则逐项遵循评估输入。 -/
@[legal_model] structure Art6Facts where
  preventionFirst : FactStatus
  systematicGovernance : FactStatus
  ecologyPriority : FactStatus
  greenDevelopment : FactStatus
  publicParticipation : FactStatus
  damageAccountability : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6PrincipleCompliance : LegalModel (Art6Facts → FactStatus) :=
  art6Principles.withExpected
    (fun f => fsAnd6 f.preventionFirst f.systematicGovernance f.ecologyPriority
      f.greenDevelopment f.publicParticipation f.damageAccountability)
    "生态环境保护制度与措施同时符合六项原则时成立，任一项被否定即不成立。"
    "不替代具体侵权或行政违法责任构成。"

theorem art6_principles_full_spec (f : Art6Facts) :
    (art6PrincipleCompliance.expected f = .established ↔
      f.preventionFirst = .established ∧ f.systematicGovernance = .established ∧
      f.ecologyPriority = .established ∧ f.greenDevelopment = .established ∧
      f.publicParticipation = .established ∧ f.damageAccountability = .established) ∧
    (art6PrincipleCompliance.expected f = .negated ↔
      f.preventionFirst = .negated ∨ f.systematicGovernance = .negated ∨
      f.ecologyPriority = .negated ∨ f.greenDevelopment = .negated ∨
      f.publicParticipation = .negated ∨ f.damageAccountability = .negated) := by
  simp [art6PrincipleCompliance, LegalModel.withExpected, fsAnd6_est, fsAnd6_neg]

/-- 第7条：普遍主体保护义务输入要件。 -/
@[legal_model] structure Art7Facts where
  isUnitOrIndividual : FactStatus
  fulfillsEcoProtectionDuty : FactStatus
  deriving DecidableEq, Repr

/-- 第7条双输出：`(负有法定保护义务, 已履行保护义务)`。 -/
@[legal_model] structure Art7Outcome where
  dutyApplies : FactStatus
  dutyFulfilled : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art7UniversalDuty : LegalModel (Art7Facts → Art7Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 7) "1" "任何单位和个人都有保护生态环境的义务。")
    "第7条对任何单位和个人无例外课以保护生态环境的普遍法定义务。"
    "仅刻画普遍义务适用与履行核对，具体罚则由法律责任编另行规定。"
    (fun f => ⟨f.isUnitOrIndividual, f.isUnitOrIndividual.and f.fulfillsEcoProtectionDuty⟩)
    (externalFacts := ["对象是否属于单位或个人", "是否履行保护生态环境义务"])

theorem art7_universal_duty_full_spec (f : Art7Facts) :
    ((art7UniversalDuty.expected f).dutyApplies = .established ↔
      f.isUnitOrIndividual = .established) ∧
    ((art7UniversalDuty.expected f).dutyApplies = .negated ↔
      f.isUnitOrIndividual = .negated) ∧
    ((art7UniversalDuty.expected f).dutyFulfilled = .established ↔
      f.isUnitOrIndividual = .established ∧ f.fulfillsEcoProtectionDuty = .established) ∧
    ((art7UniversalDuty.expected f).dutyFulfilled = .negated ↔
      f.isUnitOrIndividual = .negated ∨ f.fulfillsEcoProtectionDuty = .negated) := by
  simp [art7UniversalDuty, LegalModel.literal, fs_and_eq_established_iff, fs_and_eq_negated_iff]

/-- 第8条：各级政府与地方政府属地（含管理海域）职责核对要件。 -/
@[legal_model] structure Art8Facts where
  isPeopleGovernment : FactStatus
  isLocalGovernment : FactStatus
  balancesDevelopmentAndProtection : FactStatus
  takesEffectiveMeasuresByTarget : FactStatus
  coversAdminAreaAndManagedSea : FactStatus
  deriving DecidableEq, Repr

/-- 第8条双输出：`(履行第1款各级政府改善质量义务, 履行第2款地方政府属地与海域负责义务)`。 -/
@[legal_model] structure Art8Outcome where
  generalGovDutyMet : FactStatus
  localJurisdictionDutyMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art8GovernmentResponsibility : LegalModel (Art8Facts → Art8Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 8) "1"
      "各级人民政府应当加强生态环境保护工作，正确处理高质量发展和高水平保护的关系，根据生态环境保护目标和治理任务，采取有效措施，改善生态环境质量。")
    "第8条第1款要求各级人民政府依目标任务采取有效措施改善质量，第2款明确地方各级人民政府须同时对本行政区域及其管理的海域负责。"
    "区分一般政府职责与地方政府属地/海域质量责任，不替代目标考核问责程序。"
    (supporting := [
      .related
        (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 8) "2" "地方各级人民政府应当对本行政区域及其管理的海域的生态环境保护工作和生态环境质量负责。")
        "第8条第2款明示地方政府兼负行政区域与管理海域责任。"
    ])
    (fun f =>
      let gen := fsAnd3 f.isPeopleGovernment f.balancesDevelopmentAndProtection f.takesEffectiveMeasuresByTarget
      let loc := fsAnd3 f.isPeopleGovernment f.isLocalGovernment f.coversAdminAreaAndManagedSea
      ⟨gen, loc⟩)
    (externalFacts := ["主体是否为各级或地方人民政府", "是否按目标任务采取有效措施并覆盖行政区域及管理海域"])

theorem art8_government_responsibility_full_spec (f : Art8Facts) :
    ((art8GovernmentResponsibility.expected f).generalGovDutyMet = .established ↔
      f.isPeopleGovernment = .established ∧
      f.balancesDevelopmentAndProtection = .established ∧
      f.takesEffectiveMeasuresByTarget = .established) ∧
    ((art8GovernmentResponsibility.expected f).generalGovDutyMet = .negated ↔
      f.isPeopleGovernment = .negated ∨
      f.balancesDevelopmentAndProtection = .negated ∨
      f.takesEffectiveMeasuresByTarget = .negated) ∧
    ((art8GovernmentResponsibility.expected f).localJurisdictionDutyMet = .established ↔
      f.isPeopleGovernment = .established ∧
      f.isLocalGovernment = .established ∧
      f.coversAdminAreaAndManagedSea = .established) ∧
    ((art8GovernmentResponsibility.expected f).localJurisdictionDutyMet = .negated ↔
      f.isPeopleGovernment = .negated ∨
      f.isLocalGovernment = .negated ∨
      f.coversAdminAreaAndManagedSea = .negated) := by
  simp [art8GovernmentResponsibility, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-- 第9条：企业事业单位和其他生产经营者义务与损害担责要件。 -/
@[legal_model] structure Art9Facts where
  isOperator : FactStatus
  preventsReducesPollutionAndDamage : FactStatus
  conservesResourcesIntensively : FactStatus
  controlsGhgAndGreenLowCarbon : FactStatus
  causedEcoDamage : FactStatus
  deriving DecidableEq, Repr

/-- 第9条双输出：`(日常预防与低碳合规, 依法承担损害责任触发)`。 -/
@[legal_model] structure Art9Outcome where
  preventiveDutiesMet : FactStatus
  damageLiabilityTriggered : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art9OperatorDuties : LegalModel (Art9Facts → Art9Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 9) "1"
      "企业事业单位和其他生产经营者应当采取有效措施，防止、减少环境污染和生态破坏，节约集约利用资源，控制温室气体排放，履行绿色低碳发展义务，并对所造成的损害依法承担责任。")
    "第9条并行确立生产经营者防治污染破坏、节约集约用能、控排低碳三组预防义务，以及造成损害时的依法担责触发条件。"
    "仅刻画行为合规与担责触发，具体赔偿数额与行政处罚依分编与民法典认定。"
    (fun f =>
      ⟨fsAnd4 f.isOperator f.preventsReducesPollutionAndDamage
         f.conservesResourcesIntensively f.controlsGhgAndGreenLowCarbon,
       f.isOperator.and f.causedEcoDamage⟩)
    (externalFacts := ["主体是否为企业事业单位或其他生产经营者", "各项预防控排措施及是否造成生态环境损害"])

theorem art9_operator_duties_full_spec (f : Art9Facts) :
    ((art9OperatorDuties.expected f).preventiveDutiesMet = .established ↔
      f.isOperator = .established ∧ f.preventsReducesPollutionAndDamage = .established ∧
      f.conservesResourcesIntensively = .established ∧ f.controlsGhgAndGreenLowCarbon = .established) ∧
    ((art9OperatorDuties.expected f).preventiveDutiesMet = .negated ↔
      f.isOperator = .negated ∨ f.preventsReducesPollutionAndDamage = .negated ∨
      f.conservesResourcesIntensively = .negated ∨ f.controlsGhgAndGreenLowCarbon = .negated) ∧
    ((art9OperatorDuties.expected f).damageLiabilityTriggered = .established ↔
      f.isOperator = .established ∧ f.causedEcoDamage = .established) ∧
    ((art9OperatorDuties.expected f).damageLiabilityTriggered = .negated ↔
      f.isOperator = .negated ∨ f.causedEcoDamage = .negated) := by
  simp [art9OperatorDuties, LegalModel.literal, fsAnd4_est, fsAnd4_neg,
    fs_and_eq_established_iff, fs_and_eq_negated_iff]

/-- 第10条：公民生态环境保护行为要件。 -/
@[legal_model] structure Art10Facts where
  isCitizen : FactStatus
  adoptsGreenLowCarbonLifestyle : FactStatus
  compliesWithEcoLaws : FactStatus
  cooperatesWithEcoMeasures : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art10CitizenDuty : LegalModel (Art10Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 10) "1"
      "公民应当增强生态环境保护意识，采取简约适度、绿色低碳的生活方式，自觉履行生态环境保护义务，遵守生态环境法律法规，配合实施生态环境保护措施。")
    "第10条规定公民在生活方式、守法与配合实施保护措施三方面的综合行为义务。"
    "属行为规范准则，不直接创设对生活方式的行政强制。"
    (fun f => fsAnd4 f.isCitizen f.adoptsGreenLowCarbonLifestyle
      f.compliesWithEcoLaws f.cooperatesWithEcoMeasures)
    (externalFacts := ["公民身份及其绿色低碳生活、守法与配合措施事实"])

theorem art10_citizen_duty_full_spec (f : Art10Facts) :
    (art10CitizenDuty.expected f = .established ↔
      f.isCitizen = .established ∧ f.adoptsGreenLowCarbonLifestyle = .established ∧
      f.compliesWithEcoLaws = .established ∧ f.cooperatesWithEcoMeasures = .established) ∧
    (art10CitizenDuty.expected f = .negated ↔
      f.isCitizen = .negated ∨ f.adoptsGreenLowCarbonLifestyle = .negated ∨
      f.compliesWithEcoLaws = .negated ∨ f.cooperatesWithEcoMeasures = .negated) := by
  simp [art10CitizenDuty, LegalModel.literal, fsAnd4_est, fsAnd4_neg]

/-- 第11条：生态科技支撑及“确保安全前提下”数字/人工智能技术应用要件。 -/
@[legal_model] structure Art11Facts where
  supportsEcoSciTechAndTalent : FactStatus
  usesInfoDigitalOrAiTech : FactStatus
  safetyEnsured : FactStatus
  deriving DecidableEq, Repr

/-- 第11条双输出：`(科技支撑与人才培养合规, 信息/数字/AI技术应用满足法定安全前提)`。 -/
@[legal_model] structure Art11Outcome where
  sciTechSupportMet : FactStatus
  digitalAiDeploymentPermitted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11SciTechAndAiSafety : LegalModel (Art11Facts → Art11Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 11) "1"
      "国家支持生态环境科学技术研究、开发和应用，加强生态环境保护工作的科技支撑和人才培养，在确保安全前提下促进信息技术、数字技术、人工智能技术等的应用，提高生态环境保护的科学技术水平。")
    "第11条将“确保安全”设定为促进信息技术、数字技术与人工智能技术在生态环境保护领域应用的明示前提条件。"
    "不界定具体数据安全或算法备案技术标准，仅锁定法定安全前置条件。"
    (fun f =>
      ⟨f.supportsEcoSciTechAndTalent,
       f.usesInfoDigitalOrAiTech.and f.safetyEnsured⟩)
    (externalFacts := ["是否涉及信息/数字/人工智能技术应用", "安全前提是否已获保障"])

theorem art11_scitech_ai_safety_full_spec (f : Art11Facts) :
    ((art11SciTechAndAiSafety.expected f).sciTechSupportMet = .established ↔
      f.supportsEcoSciTechAndTalent = .established) ∧
    ((art11SciTechAndAiSafety.expected f).sciTechSupportMet = .negated ↔
      f.supportsEcoSciTechAndTalent = .negated) ∧
    ((art11SciTechAndAiSafety.expected f).digitalAiDeploymentPermitted = .established ↔
      f.usesInfoDigitalOrAiTech = .established ∧ f.safetyEnsured = .established) ∧
    ((art11SciTechAndAiSafety.expected f).digitalAiDeploymentPermitted = .negated ↔
      f.usesInfoDigitalOrAiTech = .negated ∨ f.safetyEnsured = .negated) := by
  simp [art11SciTechAndAiSafety, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第12条：政府、教育、新闻媒体与社会力量四类宣教主体要件。 -/
@[legal_model] structure Art12Facts where
  govCarriesOutPublicityAndRuleOfLawEdu : FactStatus
  schoolIntegratesEcoIntoCurriculum : FactStatus
  mediaPublicizesAndSupervisesViolations : FactStatus
  grassrootsOrVolunteerConductsPublicity : FactStatus
  deriving DecidableEq, Repr

/-- 第12条四轨输出：`(政府宣教合规, 学校教育合规, 媒体宣教与舆论监督合规, 社会基层志愿宣传受鼓励)`。 -/
@[legal_model] structure Art12Outcome where
  govPublicityMet : FactStatus
  schoolEduMet : FactStatus
  mediaSupervisionMet : FactStatus
  socialVoluntaryEncouraged : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art12PublicityAndEducation : LegalModel (Art12Facts → Art12Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 12) "1"
      "各级人民政府及其有关部门应当加强生态环境保护宣传和普及工作，开展生态环境法治宣传教育，弘扬生态文化，增强公众的生态环境保护意识和法治素养。")
    "第12条分四款依次规定政府宣教义务、教育部门与学校纳入课程义务、新闻媒体宣教及违法行为舆论监督义务、以及国家对基层自治组织/社会组织/志愿者的鼓励。"
    "区分强制性“应当”主体（第1至3款）与倡导性“鼓励”主体（第4款）。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 12) "2" "教育行政部门、学校应当将生态环境法律法规和生态环境保护知识纳入学校教育内容，培养学生的生态环境保护意识和法治素养。") "第12条第2款学校教育义务。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 12) "3" "新闻媒体应当开展生态环境法律法规和生态环境保护知识的宣传，对生态环境违法行为进行舆论监督。") "第12条第3款新闻媒体义务。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 12) "4" "国家鼓励基层群众性自治组织、社会组织、生态环境保护志愿者等开展生态环境法律法规和生态环境保护知识的宣传，营造保护生态环境、建设生态文明的良好风气。") "第12条第4款社会志愿鼓励。"
    ])
    (fun f =>
      ⟨f.govCarriesOutPublicityAndRuleOfLawEdu,
       f.schoolIntegratesEcoIntoCurriculum,
       f.mediaPublicizesAndSupervisesViolations,
       f.grassrootsOrVolunteerConductsPublicity⟩)
    (externalFacts := ["四类主体开展生态环境法治宣传、课程纳入及舆论监督的客观事实"])

theorem art12_publicity_education_full_spec (f : Art12Facts) :
    ((art12PublicityAndEducation.expected f).govPublicityMet = .established ↔
      f.govCarriesOutPublicityAndRuleOfLawEdu = .established) ∧
    ((art12PublicityAndEducation.expected f).govPublicityMet = .negated ↔
      f.govCarriesOutPublicityAndRuleOfLawEdu = .negated) ∧
    ((art12PublicityAndEducation.expected f).schoolEduMet = .established ↔
      f.schoolIntegratesEcoIntoCurriculum = .established) ∧
    ((art12PublicityAndEducation.expected f).schoolEduMet = .negated ↔
      f.schoolIntegratesEcoIntoCurriculum = .negated) ∧
    ((art12PublicityAndEducation.expected f).mediaSupervisionMet = .established ↔
      f.mediaPublicizesAndSupervisesViolations = .established) ∧
    ((art12PublicityAndEducation.expected f).mediaSupervisionMet = .negated ↔
      f.mediaPublicizesAndSupervisesViolations = .negated) ∧
    ((art12PublicityAndEducation.expected f).socialVoluntaryEncouraged = .established ↔
      f.grassrootsOrVolunteerConductsPublicity = .established) ∧
    ((art12PublicityAndEducation.expected f).socialVoluntaryEncouraged = .negated ↔
      f.grassrootsOrVolunteerConductsPublicity = .negated) := by
  simp [art12PublicityAndEducation, LegalModel.literal]

/-- 第13条：表彰奖励资格要件。 -/
@[legal_model] structure Art13Facts where
  isUnitOrIndividual : FactStatus
  madeOutstandingAchievementInEcoProtection : FactStatus
  conformsToNationalRewardRules : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art13CommendationAndReward : LegalModel (Art13Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 13) "1" "对在生态环境保护工作中做出显著成绩的单位和个人，按照国家规定给予表彰和奖励。")
    "单位或个人在生态环境保护工作中做出显著成绩并符合国家表彰奖励规定的，依法给予表彰和奖励。"
    "不替代表彰评审机关的具体等级与奖金标准认定。"
    (fun f => fsAnd3 f.isUnitOrIndividual f.madeOutstandingAchievementInEcoProtection
      f.conformsToNationalRewardRules)
    (externalFacts := ["是否取得显著成绩以及是否符合国家表彰奖励程序规定"])

theorem art13_commendation_full_spec (f : Art13Facts) :
    (art13CommendationAndReward.expected f = .established ↔
      f.isUnitOrIndividual = .established ∧
      f.madeOutstandingAchievementInEcoProtection = .established ∧
      f.conformsToNationalRewardRules = .established) ∧
    (art13CommendationAndReward.expected f = .negated ↔
      f.isUnitOrIndividual = .negated ∨
      f.madeOutstandingAchievementInEcoProtection = .negated ∨
      f.conformsToNationalRewardRules = .negated) := by
  simp [art13CommendationAndReward, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-- 第14条：生态环境国际条约履约与国际合作要件。 -/
@[legal_model] structure Art14Facts where
  treatyConcludedOrAccededByPrc : FactStatus
  obligationInForceUnderTreaty : FactStatus
  engagesInIntlCooperationAndRulemaking : FactStatus
  deriving DecidableEq, Repr

/-- 第14条双输出：`(触发国际条约履约义务, 符合国际交流与规则参与导向)`。 -/
@[legal_model] structure Art14Outcome where
  treatyPerformanceRequired : FactStatus
  intlCooperationAligned : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art14InternationalCooperation : LegalModel (Art14Facts → Art14Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 14) "1"
      "国家加强生态环境领域的国际合作，履行中华人民共和国缔结或者参加的国际条约规定的义务，支持生态环境保护国际交流与合作，积极参与生态环境国际规则的研究与制定，积极阐释中国特色生态环境法治理念、主张和成功实践，推动构建公平合理、合作共赢的全球环境治理体系。")
    "中华人民共和国缔结或者参加且规定具体义务的国际条约触发国家履约义务，未缔结或未参加的条约不经本条自动产生履约义务。"
    "不判断具体条约保留条款或国内转化程序。"
    (fun f => ⟨f.treatyConcludedOrAccededByPrc.and f.obligationInForceUnderTreaty,
      f.engagesInIntlCooperationAndRulemaking⟩)
    (externalFacts := ["条约是否经中华人民共和国缔结或参加", "相关条约义务是否生效"])

theorem art14_intl_cooperation_full_spec (f : Art14Facts) :
    ((art14InternationalCooperation.expected f).treatyPerformanceRequired = .established ↔
      f.treatyConcludedOrAccededByPrc = .established ∧ f.obligationInForceUnderTreaty = .established) ∧
    ((art14InternationalCooperation.expected f).treatyPerformanceRequired = .negated ↔
      f.treatyConcludedOrAccededByPrc = .negated ∨ f.obligationInForceUnderTreaty = .negated) ∧
    ((art14InternationalCooperation.expected f).intlCooperationAligned = .established ↔
      f.engagesInIntlCooperationAndRulemaking = .established) ∧
    ((art14InternationalCooperation.expected f).intlCooperationAligned = .negated ↔
      f.engagesInIntlCooperationAndRulemaking = .negated) := by
  simp [art14InternationalCooperation, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第15条：全国生态日（每年8月15日）精确公历判定；非法公历日期失败关闭返回 `.undetermined`。 -/
@[legal_model] def art15NationalEcologyDay : LegalModel (Ymd → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 15) "1" "每年8月15日为全国生态日。国家通过多种形式开展生态文明宣传教育活动。")
    "任意有效公历日期当且仅当月份为8且日为15时为全国生态日；非法日期保持未定。"
    "严格依 `TimePeriod.Ymd.valid` 检验合法公历日期，与本法第1242条施行日（2026年8月15日）同日。"
    (fun d =>
      if d.valid then
        FactStatus.ofBool (decide (d.month = 8 ∧ d.day = 15))
      else
        .undetermined)
    (externalFacts := ["待核定公历日期的年、月、日"])

theorem art15_national_ecology_day_full_spec (d : Ymd) :
    (art15NationalEcologyDay.expected d = .established ↔
      d.valid = true ∧ d.month = 8 ∧ d.day = 15) ∧
    (art15NationalEcologyDay.expected d = .negated ↔
      d.valid = true ∧ ¬ (d.month = 8 ∧ d.day = 15)) ∧
    art15NationalEcologyDay.expected ⟨2026, 8, 15⟩ = .established ∧
    art15NationalEcologyDay.expected ⟨2026, 8, 14⟩ = .negated ∧
    art15NationalEcologyDay.expected ⟨2026, 8, 16⟩ = .negated ∧
    art15NationalEcologyDay.expected ⟨2026, 2, 30⟩ = .undetermined := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide⟩
  · unfold art15NationalEcologyDay LegalModel.literal
    by_cases hv : d.valid = true
    · by_cases hm : d.month = 8 ∧ d.day = 15 <;> simp [hv, hm, FactStatus.ofBool]
    · simp [hv]
  · unfold art15NationalEcologyDay LegalModel.literal
    by_cases hv : d.valid = true
    · by_cases hm : d.month = 8 ∧ d.day = 15 <;> simp [hv, hm, FactStatus.ofBool]
    · simp [hv]

/-! ## 第二章 监督管理 · 第一节 监督管理体制和工作机制（第16至23条） -/

/-- 第16条：县级以上人民政府组织、协调、督促有关部门依法履职要件。 -/
@[legal_model] structure Art16Facts where
  isCountyOrAboveGov : FactStatus
  organizesCoordinatesSupervisesDepts : FactStatus
  deriving DecidableEq, Repr

/-- 第16条双输出：`(负有统筹督促法定职责, 已依法履行统筹督促职责)`。 -/
@[legal_model] structure Art16Outcome where
  dutyApplies : FactStatus
  dutyFulfilled : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art16CountyAboveCoordination : LegalModel (Art16Facts → Art16Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 16) "1" "县级以上人民政府应当组织、协调、督促有关部门依法履行生态环境保护监督管理职责。")
    "县级以上人民政府负有组织、协调、督促有关部门依法履行生态环境保护监管职责的义务，乡级人民政府不落入本条主体范围。"
    "仅刻画政府层级准入与履职核对，具体部门职权分工由第17条、第18条界定。"
    (fun f => ⟨f.isCountyOrAboveGov, f.isCountyOrAboveGov.and f.organizesCoordinatesSupervisesDepts⟩)
    (externalFacts := ["政府层级是否为县级以上", "是否实际组织协调督促有关部门履职"])

theorem art16_county_above_coordination_full_spec (f : Art16Facts) :
    ((art16CountyAboveCoordination.expected f).dutyApplies = .established ↔
      f.isCountyOrAboveGov = .established) ∧
    ((art16CountyAboveCoordination.expected f).dutyApplies = .negated ↔
      f.isCountyOrAboveGov = .negated) ∧
    ((art16CountyAboveCoordination.expected f).dutyFulfilled = .established ↔
      f.isCountyOrAboveGov = .established ∧ f.organizesCoordinatesSupervisesDepts = .established) ∧
    ((art16CountyAboveCoordination.expected f).dutyFulfilled = .negated ↔
      f.isCountyOrAboveGov = .negated ∨ f.organizesCoordinatesSupervisesDepts = .negated) := by
  simp [art16CountyAboveCoordination, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第17条第1款国务院生态环境主管部门“五个统一”职能类别。 -/
@[legal_model, legal_non_action] inductive EcologyUnifiedFunction where
  | unifiedSupervision
  | unifiedPolicyPlanStandard
  | unifiedMonitoringAssessment
  | unifiedEnforcement
  | unifiedInspectionAccountability
  deriving DecidableEq, Repr

@[legal_model] def art17EcologyUnifiedFunctions : LegalModel (List EcologyUnifiedFunction) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 17) "1"
      "国务院生态环境主管部门在其职责范围内对全国生态环境保护工作实施统一监督管理，统一政策规划标准制定，统一监测评估，统一监督执法，统一督察问责。地方人民政府生态环境主管部门在其职责范围内对本行政区域生态环境保护工作实施统一监督管理。")
    "第17条第1款明确国务院生态环境主管部门在全国范围内实行统一监督管理及四项配套统一职能。"
    "地方生态环境主管部门仅限于本行政区域及其职责范围内。"
    [.unifiedSupervision, .unifiedPolicyPlanStandard, .unifiedMonitoringAssessment,
     .unifiedEnforcement, .unifiedInspectionAccountability]

@[legal_model] def art17EcologyUnifiedTerms :
    LegalModel.EnumerationMapping art17EcologyUnifiedFunctions :=
  art17EcologyUnifiedFunctions.mapAtoms [
    ("统一监督管理", .unifiedSupervision),
    ("统一政策规划标准制定", .unifiedPolicyPlanStandard),
    ("统一监测评估", .unifiedMonitoringAssessment),
    ("统一监督执法", .unifiedEnforcement),
    ("统一督察问责", .unifiedInspectionAccountability)
  ]

/-- 第17条：三轨监管体制权限核对要件。 -/
@[legal_model] structure Art17Facts where
  isEcologyDeptInScope : FactStatus
  isNaturalResourcesDeptInScope : FactStatus
  hasStateCouncilOwnerAuth : FactStatus
  isSectoralOrMilitaryEcoDeptInScope : FactStatus
  deriving DecidableEq, Repr

/-- 第17条三轨输出：`(生态环境部门统一监管权, 自然资源部门资源资产所有者与用途管制修复权, 有关部门及军队生态部门分责监管权)`。 -/
@[legal_model] structure Art17Outcome where
  ecologyUnifiedSupervision : FactStatus
  naturalResourcesUnifiedOwnerAndControl : FactStatus
  sectoralOrMilitarySupervision : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17SupervisionRegime : LegalModel (Art17Facts → Art17Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 17) "2"
      "国务院自然资源主管部门在其职责范围内对全国自然资源开发利用和保护工作实施监督管理，根据国务院授权统一履行全民所有自然资源资产所有者职责，统一履行所有国土空间用途管制和生态的保护与修复职责。地方人民政府自然资源主管部门在其职责范围内对本行政区域自然资源开发利用和保护，以及国土空间开发保护工作实施监督管理。")
    "第17条确立生态环境部门统一监管、自然资源部门（凭国务院授权统一履行全民所有自然资源资产所有者职责及用途管制修复）监管、以及县级以上发展改革等有关部门与军队生态环境保护部门各自职责监管三轨体制。"
    "自然资源资产所有者职责之统一履行以国务院授权为前提。"
    (supporting := [
      .related art17EcologyUnifiedFunctions.reading.source "第17条第1款生态环境部门统一监管职能。",
      .related
        (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 17) "3"
          "县级以上人民政府发展改革、工业和信息化、住房城乡建设、交通运输、水行政、农业农村、林业草原等有关部门和军队生态环境保护部门在各自职责范围内对生态环境保护工作实施监督管理。")
        "第17条第3款其他有关部门与军队生态部门监管权。"
    ])
    (fun f =>
      ⟨f.isEcologyDeptInScope,
       f.isNaturalResourcesDeptInScope.and f.hasStateCouncilOwnerAuth,
       f.isSectoralOrMilitaryEcoDeptInScope⟩)
    (externalFacts := ["主体所属部门及其法定职责范围", "国务院对自然资源资产所有者职责之授权事实"])

theorem art17_supervision_regime_full_spec (f : Art17Facts) :
    ((art17SupervisionRegime.expected f).ecologyUnifiedSupervision = .established ↔
      f.isEcologyDeptInScope = .established) ∧
    ((art17SupervisionRegime.expected f).ecologyUnifiedSupervision = .negated ↔
      f.isEcologyDeptInScope = .negated) ∧
    ((art17SupervisionRegime.expected f).naturalResourcesUnifiedOwnerAndControl = .established ↔
      f.isNaturalResourcesDeptInScope = .established ∧ f.hasStateCouncilOwnerAuth = .established) ∧
    ((art17SupervisionRegime.expected f).naturalResourcesUnifiedOwnerAndControl = .negated ↔
      f.isNaturalResourcesDeptInScope = .negated ∨ f.hasStateCouncilOwnerAuth = .negated) ∧
    ((art17SupervisionRegime.expected f).sectoralOrMilitarySupervision = .established ↔
      f.isSectoralOrMilitaryEcoDeptInScope = .established) ∧
    ((art17SupervisionRegime.expected f).sectoralOrMilitarySupervision = .negated ↔
      f.isSectoralOrMilitaryEcoDeptInScope = .negated) := by
  simp [art17SupervisionRegime, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第18条：生态环境保护责任清单制度核对要件。 -/
@[legal_model] structure Art18Facts where
  listEstablished : FactStatus
  clarifiesStateCouncilDepts : FactStatus
  clarifiesLocalGovDepts : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art18ResponsibilityList : LegalModel (Art18Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 18) "1"
      "国家建立健全生态环境保护责任清单制度，明确国务院有关部门和地方人民政府有关部门的生态环境保护监督管理职责。")
    "生态环境保护责任清单制度须同时覆盖国务院有关部门与地方人民政府有关部门的监管职责界定。"
    "仅刻画制度完备要件，不替代具体三定方案或地方权责清单内容。"
    (fun f => fsAnd3 f.listEstablished f.clarifiesStateCouncilDepts f.clarifiesLocalGovDepts)
    (externalFacts := ["责任清单是否已建立并同时明确中央与地方有关部门职责"])

theorem art18_responsibility_list_full_spec (f : Art18Facts) :
    (art18ResponsibilityList.expected f = .established ↔
      f.listEstablished = .established ∧
      f.clarifiesStateCouncilDepts = .established ∧
      f.clarifiesLocalGovDepts = .established) ∧
    (art18ResponsibilityList.expected f = .negated ↔
      f.listEstablished = .negated ∨
      f.clarifiesStateCouncilDepts = .negated ∨
      f.clarifiesLocalGovDepts = .negated) := by
  simp [art18ResponsibilityList, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-- 第19条明列的实行河湖长制、林长制的四级行政层级。 -/
@[legal_model, legal_non_action] inductive ChiefAdminTier where
  | province | city | county | township
  deriving DecidableEq, Repr

@[legal_model] def art19ChiefAdminTiers : LegalModel (List ChiefAdminTier) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 19) "1"
      "省、市、县、乡依法建立健全河湖长制、林长制。各级河湖长负责本行政区域江河湖泊管理和保护相关工作；各级林长负责本行政区域森林草原资源保护发展相关工作。")
    "第19条明确省、市、县、乡四级均须依法建立健全河湖长制与林长制。"
    "四级行政层级须按各自行政区域分别履职。"
    [.province, .city, .county, .township]

@[legal_model] def art19ChiefAdminTierTerms : LegalModel.EnumerationMapping art19ChiefAdminTiers :=
  art19ChiefAdminTiers.mapAtoms [
    ("省", .province),
    ("市", .city),
    ("县", .county),
    ("乡", .township)
  ]

/-- 第19条：河湖长制与林长制分责要件。 -/
@[legal_model] structure Art19Facts where
  tier : ChiefAdminTier
  inOwnAdminArea : FactStatus
  isRiverLakeChief : FactStatus
  isForestChief : FactStatus
  deriving DecidableEq, Repr

/-- 第19条双输出：`(负责江河湖泊管理保护, 负责森林草原资源保护发展)`。 -/
@[legal_model] structure Art19Outcome where
  riverLakeDuty : FactStatus
  forestGrasslandDuty : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art19ChiefSystems : LegalModel (Art19Facts → Art19Outcome) :=
  art19ChiefAdminTiers.withExpected
    (fun f =>
      ⟨f.inOwnAdminArea.and f.isRiverLakeChief,
       f.inOwnAdminArea.and f.isForestChief⟩)
    "省、市、县、乡各级河湖长仅对本行政区域江河湖泊负管理保护职责，各级林长仅对本行政区域森林草原资源负保护发展职责。"
    "两种长制职责各自独立，不互相等同。"

theorem art19_chief_systems_full_spec (f : Art19Facts) :
    ((art19ChiefSystems.expected f).riverLakeDuty = .established ↔
      f.inOwnAdminArea = .established ∧ f.isRiverLakeChief = .established) ∧
    ((art19ChiefSystems.expected f).riverLakeDuty = .negated ↔
      f.inOwnAdminArea = .negated ∨ f.isRiverLakeChief = .negated) ∧
    ((art19ChiefSystems.expected f).forestGrasslandDuty = .established ↔
      f.inOwnAdminArea = .established ∧ f.isForestChief = .established) ∧
    ((art19ChiefSystems.expected f).forestGrasslandDuty = .negated ↔
      f.inOwnAdminArea = .negated ∨ f.isForestChief = .negated) := by
  simp [art19ChiefSystems, LegalModel.withExpected, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第20条：县级以上地方人民政府协调联动机制要件。 -/
@[legal_model] structure Art20Facts where
  isCountyOrAboveLocalGov : FactStatus
  actualNeedExists : FactStatus
  interDeptCoordinationActive : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art20LocalCoordination : LegalModel (Art20Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 20) "1"
      "县级以上地方人民政府根据实际需要建立生态环境保护工作协调联动机制，加强部门协同配合，推进本行政区域生态环境保护工作。")
    "县级以上地方人民政府依实际需要建立并运行跨部门生态环境保护协调联动机制。"
    "属授权结合实际需要建立的机制，乡级政府不在本条主体范围。"
    (fun f => fsAnd3 f.isCountyOrAboveLocalGov f.actualNeedExists f.interDeptCoordinationActive)
    (externalFacts := ["是否属县级以上地方人民政府", "是否存在实际需要及部门协同运行情况"])

theorem art20_local_coordination_full_spec (f : Art20Facts) :
    (art20LocalCoordination.expected f = .established ↔
      f.isCountyOrAboveLocalGov = .established ∧
      f.actualNeedExists = .established ∧
      f.interDeptCoordinationActive = .established) ∧
    (art20LocalCoordination.expected f = .negated ↔
      f.isCountyOrAboveLocalGov = .negated ∨
      f.actualNeedExists = .negated ∨
      f.interDeptCoordinationActive = .negated) := by
  simp [art20LocalCoordination, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-- 第21条第1款重点跨区域联合保护的“四个统一”机制要素。 -/
@[legal_model, legal_non_action] inductive CrossRegionUnifiedMeasure where
  | unifiedPlanning
  | unifiedStandard
  | unifiedMonitoring
  | unifiedProtectionMeasures
  deriving DecidableEq, Repr

@[legal_model] def art21UnifiedMeasures : LegalModel (List CrossRegionUnifiedMeasure) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 21) "1"
      "国家建立健全跨行政区域的重点区域、流域、海域生态环境联合保护协调机制，实行统一规划、统一标准、统一监测、统一保护措施。")
    "第21条第1款对跨行政区域的重点区域、流域、海域规定“统一规划、统一标准、统一监测、统一保护措施”四项联合保护要求。"
    "非重点跨行政区域转由第2款上级协调或地方协商处理。"
    [.unifiedPlanning, .unifiedStandard, .unifiedMonitoring, .unifiedProtectionMeasures]

@[legal_model] def art21UnifiedMeasureTerms : LegalModel.EnumerationMapping art21UnifiedMeasures :=
  art21UnifiedMeasures.mapAtoms [
    ("统一规划", .unifiedPlanning),
    ("统一标准", .unifiedStandard),
    ("统一监测", .unifiedMonitoring),
    ("统一保护措施", .unifiedProtectionMeasures)
  ]

/-- 第21条：重点与非重点跨行政区域生态环境保护双轨要件。 -/
@[legal_model] structure Art21Facts where
  isCrossAdminRegion : FactStatus
  isKeyRegionBasinOrSea : FactStatus
  fourUnifiedMeasuresImplemented : FactStatus
  superiorGovCoordinates : FactStatus
  localGovsConsult : FactStatus
  deriving DecidableEq, Repr

/-- 第21条双轨输出：`(重点区域四统一联合机制合规, 非重点跨区上级协调或地方协商路径成立)`。 -/
@[legal_model] structure Art21Outcome where
  keyJointMechanismMet : FactStatus
  nonKeyResolutionMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art21CrossRegionProtection : LegalModel (Art21Facts → Art21Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 21) "2" "前款规定以外的跨行政区域的生态环境保护，由上级人民政府协调解决，或者由有关地方人民政府协商解决。")
    "跨行政区域生态环境保护依是否属重点区域/流域/海域分为两轨：重点跨区须落实四项统一联合保护，非重点跨区由上级人民政府协调或者有关地方人民政府协商解决。"
    "两轨以 `isKeyRegionBasinOrSea` 严格分流，避免将非重点区域强套国家四统一机制。"
    (supporting := [.related art21UnifiedMeasures.reading.source "第21条第1款重点跨区域四统一联合保护机制。"])
    (fun f =>
      let keyTrack := fsAnd3 f.isCrossAdminRegion f.isKeyRegionBasinOrSea f.fourUnifiedMeasuresImplemented
      let nonKeyTrack := fsAnd3 f.isCrossAdminRegion f.isKeyRegionBasinOrSea.not
        (f.superiorGovCoordinates.or f.localGovsConsult)
      ⟨keyTrack, nonKeyTrack⟩)
    (externalFacts := ["是否跨行政区域及是否属重点区域/流域/海域", "四统一落实及上级协调/地方协商事实"])

theorem art21_cross_region_full_spec (f : Art21Facts) :
    ((art21CrossRegionProtection.expected f).keyJointMechanismMet = .established ↔
      f.isCrossAdminRegion = .established ∧
      f.isKeyRegionBasinOrSea = .established ∧
      f.fourUnifiedMeasuresImplemented = .established) ∧
    ((art21CrossRegionProtection.expected f).keyJointMechanismMet = .negated ↔
      f.isCrossAdminRegion = .negated ∨
      f.isKeyRegionBasinOrSea = .negated ∨
      f.fourUnifiedMeasuresImplemented = .negated) ∧
    ((art21CrossRegionProtection.expected f).nonKeyResolutionMet = .established ↔
      f.isCrossAdminRegion = .established ∧
      f.isKeyRegionBasinOrSea = .negated ∧
      (f.superiorGovCoordinates = .established ∨ f.localGovsConsult = .established)) ∧
    ((art21CrossRegionProtection.expected f).nonKeyResolutionMet = .negated ↔
      f.isCrossAdminRegion = .negated ∨
      f.isKeyRegionBasinOrSea = .established ∨
      (f.superiorGovCoordinates = .negated ∧ f.localGovsConsult = .negated)) := by
  simp [art21CrossRegionProtection, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    fs_not_eq_established_iff, fs_not_eq_negated_iff,
    fs_or_eq_established_iff, fs_or_eq_negated_iff]

/-- 第22条：生态安全工作协调机制四项核心能力要件。 -/
@[legal_model] structure Art22Facts where
  riskAssessmentCapacity : FactStatus
  monitoringWarningCapacity : FactStatus
  emergencyResponseCapacity : FactStatus
  disposalCapacity : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art22EcoSecurityMechanism : LegalModel (Art22Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 22) "1"
      "国家完善生态安全工作协调机制，采取有效措施提升生态安全风险研判评估、监测预警、应急应对和处置能力，形成全域联动、立体高效的生态安全防护体系，统筹推进生态安全工作。")
    "生态安全防护体系要求同时具备风险研判评估、监测预警、应急应对与处置四项能力。"
    "不替代具体国家安全审查或突发事件应急分级。"
    (fun f => fsAnd4 f.riskAssessmentCapacity f.monitoringWarningCapacity
      f.emergencyResponseCapacity f.disposalCapacity)
    (externalFacts := ["生态安全风险研判、监测预警、应急应对与处置四项能力建设事实"])

theorem art22_eco_security_full_spec (f : Art22Facts) :
    (art22EcoSecurityMechanism.expected f = .established ↔
      f.riskAssessmentCapacity = .established ∧
      f.monitoringWarningCapacity = .established ∧
      f.emergencyResponseCapacity = .established ∧
      f.disposalCapacity = .established) ∧
    (art22EcoSecurityMechanism.expected f = .negated ↔
      f.riskAssessmentCapacity = .negated ∨
      f.monitoringWarningCapacity = .negated ∨
      f.emergencyResponseCapacity = .negated ∨
      f.disposalCapacity = .negated) := by
  simp [art22EcoSecurityMechanism, LegalModel.literal, fsAnd4_est, fsAnd4_neg]

/-- 第23条：生态环境信息共享平台与部门动态更新要件。 -/
@[legal_model] structure Art23Facts where
  isCountyOrAboveGov : FactStatus
  platformConstructed : FactStatus
  deptTimelyUploads : FactStatus
  deptDynamicallyUpdates : FactStatus
  deriving DecidableEq, Repr

/-- 第23条双输出：`(县级以上政府平台建设合规, 有关部门及时上传且动态更新合规)`。 -/
@[legal_model] structure Art23Outcome where
  platformDutyMet : FactStatus
  deptUploadUpdateMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art23InfoSharing : LegalModel (Art23Facts → Art23Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 23) "2"
      "县级以上人民政府应当推进生态环境信息共享平台建设，有关部门应当及时组织上传生态环境信息并动态更新。")
    "第23条并行课以县级以上人民政府共享平台建设义务与有关部门“及时上传”且“动态更新”双重信息维护义务。"
    "涉密信息公开边界另受法定保密规则约束。"
    (supporting := [
      .related
        (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 23) "1" "国家建立健全生态环境信息共享机制，提升信息共享能力，加强生态环境信息共享。")
        "第23条第1款确立国家信息共享机制。"
    ])
    (fun f =>
      ⟨f.isCountyOrAboveGov.and f.platformConstructed,
       f.deptTimelyUploads.and f.deptDynamicallyUpdates⟩)
    (externalFacts := ["政府层级及平台建设情况", "有关部门上传及时性与动态更新情况"])

theorem art23_info_sharing_full_spec (f : Art23Facts) :
    ((art23InfoSharing.expected f).platformDutyMet = .established ↔
      f.isCountyOrAboveGov = .established ∧ f.platformConstructed = .established) ∧
    ((art23InfoSharing.expected f).platformDutyMet = .negated ↔
      f.isCountyOrAboveGov = .negated ∨ f.platformConstructed = .negated) ∧
    ((art23InfoSharing.expected f).deptUploadUpdateMet = .established ↔
      f.deptTimelyUploads = .established ∧ f.deptDynamicallyUpdates = .established) ∧
    ((art23InfoSharing.expected f).deptUploadUpdateMet = .negated ↔
      f.deptTimelyUploads = .negated ∨ f.deptDynamicallyUpdates = .negated) := by
  simp [art23InfoSharing, LegalModel.literal, fs_and_eq_established_iff, fs_and_eq_negated_iff]

end CnLaw.Semantics.Ecology.EcologyCodeBook1.GeneralAndGovernance
