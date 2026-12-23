import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国反间谍法》总则与安全防范（第1至22条）

2023-04-26 修订，2023-07-01 施行（全国目录 `cn_08_002`）。
原文逐字核对自全国人大公布的有效文本与仓库固定镜像 `法律/反间谍法`。

本模块建模第一章总则（第1至11条）与第二章安全防范（第12至22条）：
1. 间谍行为六项法定情形与第三国间谍活动域外适用（第4、10条），以及立法目的、基本原则与人权合法权益保障（第1至3条）；
2. 反间谍协调机制、国家安全机关主管职权、公民与组织协助保密与保护奖励（第5至9条），及执法信息用途限定与五类保密义务（第11条）；
3. 单位主体责任与分级防范、宣传教育、非法获取持有国家秘密与专用间谍器材禁令、举报移送与保密（第12至16条）；
4. 反间谍安全防范重点单位的制度、脱密期监管、物理防范与技术防范四重义务（第17至20条）；
5. 安全控制区域划定、规划征求意见、建设项目国家安全许可与技术防范检查检测审批（第21、22条）。

所有事实判断均采用三值 `FactStatus`，未核实事实时保持 `.undetermined`，不作个案事实认定。
-/

namespace CnLaw.Semantics.Criminal.CounterEspionageAndOrganizedCrime.CounterEspionageScopeAndPrevention
open CnLaw Organization Shared.ActionVocabulary

@[legal_auxiliary "三值判断的适用域保护，主体或前提未核实时保持未决"]
def inScope (domain result : FactStatus) : FactStatus :=
  match domain with
  | .established => result
  | _ => .undetermined

@[legal_auxiliary "三值析取成立的等价展开，供各条规则定理证明复用"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立的等价展开，供各条规则定理证明复用"]
private theorem negative (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-! ## 第一章 总则（第1至11条） -/

/-- 第1至3条：立法目的、基本原则与依法进行及人权合法权益保障核验要素。 -/
@[legal_model] structure GeneralPrinciplesFact where
  strengthenWork : FactStatus
  preventStopPunishEspionage : FactStatus
  safeguardSecurityAndPeople : FactStatus
  partyAndOverallSecurityView : FactStatus
  openSecretSpecializedMass : FactStatus
  activeDefenseLawfulPunishment : FactStatus
  conductedLawfully : FactStatus
  respectHumanRights : FactStatus
  protectLawfulRights : FactStatus

@[legal_model] def legislativePurpose : LegalModel (GeneralPrinciplesFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 1, "1"⟩,
        "为了加强反间谍工作，防范、制止和惩治间谍行为，维护国家安全，保护人民利益，根据宪法，制定本法。"⟩
     methods := [.literal]
     conclusion := "第1条确立加强反间谍工作、防范制止惩治间谍行为及维护国家安全、保护人民利益的立法目的。"
     scopeNote := "仅核对措施目的与本条四项法定目标的一致性，不独立创设强制职权。"
     externalFacts := ["行为与加强反间谍工作、防范制止惩治间谍行为、维护国家安全、保护人民利益的关联事实。"] },
   fun f => FactStatus.all [f.strengthenWork, f.preventStopPunishEspionage, f.safeguardSecurityAndPeople]⟩

@[legal_model] def workPrinciples : LegalModel (GeneralPrinciplesFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 2, "1"⟩,
        "反间谍工作坚持党中央集中统一领导，坚持总体国家安全观，坚持公开工作与秘密工作相结合、专门工作与群众路线相结合，坚持积极防御、依法惩治、标本兼治，筑牢国家安全人民防线。"⟩
     methods := [.literal]
     conclusion := "反间谍工作遵循统一领导、总体国家安全观、公开与秘密及专门与群众路线结合、积极防御依法惩治标本兼治原则。"
     scopeNote := "用于评价工作机制与指导原则的符合性，不替代具体程序授权。"
     externalFacts := ["机制与总体国家安全观、专门工作与群众路线结合及积极防御原则的符合事实。"] },
   fun f => FactStatus.all [f.partyAndOverallSecurityView, f.openSecretSpecializedMass, f.activeDefenseLawfulPunishment]⟩

@[legal_model] def legalityAndRightsGuardrail : LegalModel (GeneralPrinciplesFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 3, "1"⟩,
        "反间谍工作应当依法进行，尊重和保障人权，保障个人和组织的合法权益。"⟩
     methods := [.literal]
     conclusion := "依法进行、尊重和保障人权、保障个人和组织合法权益三项约束并列必具。"
     scopeNote := "任一约束遭否定即不满足本条基本保障底线。"
     externalFacts := ["是否依法进行、是否尊重和保障人权、是否保障个人和组织合法权益。"] },
   fun f => FactStatus.all [f.conductedLawfully, f.respectHumanRights, f.protectLawfulRights]⟩

theorem art1_purpose_iff (f : GeneralPrinciplesFact) :
    legislativePurpose.expected f = .established ↔
      f.strengthenWork = .established ∧ f.preventStopPunishEspionage = .established ∧
      f.safeguardSecurityAndPeople = .established := by
  simp [legislativePurpose, FactStatus.all, FactStatus.and_eq_established_iff]

theorem art2_principles_iff (f : GeneralPrinciplesFact) :
    workPrinciples.expected f = .established ↔
      f.partyAndOverallSecurityView = .established ∧ f.openSecretSpecializedMass = .established ∧
      f.activeDefenseLawfulPunishment = .established := by
  simp [workPrinciples, FactStatus.all, FactStatus.and_eq_established_iff]

theorem art3_legality_rights_iff (f : GeneralPrinciplesFact) :
    legalityAndRightsGuardrail.expected f = .established ↔
      f.conductedLawfully = .established ∧ f.respectHumanRights = .established ∧
      f.protectLawfulRights = .established := by
  simp [legalityAndRightsGuardrail, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 第4条第1款：间谍行为的六项法定类别。 -/
@[legal_model, legal_non_action] inductive EspionageCategory where
  | spyOrgHarmActivity
  | joinAcceptDefect
  | otherForeignSecretOrDefection
  | cyberAttackCriticalTargets
  | directEnemyTarget
  | otherEspionage
  deriving DecidableEq

@[legal_model] def espionageCategories : LegalModel (List EspionageCategory) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 4, "1"⟩,
        "本法所称间谍行为，是指下列行为：\n（一）间谍组织及其代理人实施或者指使、资助他人实施，或者境内外机构、组织、个人与其相勾结实施的危害中华人民共和国国家安全的活动；\n（二）参加间谍组织或者接受间谍组织及其代理人的任务，或者投靠间谍组织及其代理人；\n（三）间谍组织及其代理人以外的其他境外机构、组织、个人实施或者指使、资助他人实施，或者境内机构、组织、个人与其相勾结实施的窃取、刺探、收买、非法提供国家秘密、情报以及其他关系国家安全和利益的文件、数据、资料、物品，或者策动、引诱、胁迫、收买国家工作人员叛变的活动；\n（四）间谍组织及其代理人实施或者指使、资助他人实施，或者境内外机构、组织、个人与其相勾结实施针对国家机关、涉密单位或者关键信息基础设施等的网络攻击、侵入、干扰、控制、破坏等活动；\n（五）为敌人指示攻击目标；\n（六）进行其他间谍活动。"⟩
     methods := [.literal]
     conclusion := "第4条第1款以六项列举界定间谍行为，第（六）项为开放兜底类别。"
     scopeNote := "仅列举法定类别，个案是否构成须按各项具体要件分别核定。" },
   [.spyOrgHarmActivity, .joinAcceptDefect, .otherForeignSecretOrDefection,
    .cyberAttackCriticalTargets, .directEnemyTarget, .otherEspionage]⟩

@[legal_model] def espionageCategoriesMapping : LegalModel.EnumerationMapping espionageCategories :=
  { entries := [
      ("危害中华人民共和国国家安全的活动", [.spyOrgHarmActivity]),
      ("参加间谍组织", [.joinAcceptDefect]),
      ("国家工作人员叛变的活动", [.otherForeignSecretOrDefection]),
      ("网络攻击", [.cyberAttackCriticalTargets]),
      ("为敌人指示攻击目标", [.directEnemyTarget]),
      ("其他间谍活动", [.otherEspionage])] }

/-- 第4条第1款第（三）项的窃密与情报对象类别。 -/
@[legal_model, legal_non_action] inductive SensitiveAssetKind where
  | stateSecret | intelligence | otherSecurityFile | otherSecurityData
  | otherSecurityMaterial | otherSecurityItem
  deriving DecidableEq

@[legal_model] def sensitiveAssets : LegalModel (List SensitiveAssetKind) :=
  ⟨{ source := espionageCategories.reading.source
     methods := [.literal]
     conclusion := "第4条第1款第（三）项除国家秘密、情报外，还涵盖其他关系国家安全和利益的文件、数据、资料、物品。"
     scopeNote := "是否关系国家安全和利益须外部核定，不因形式属文件数据即自动落入。" },
   [.stateSecret, .intelligence, .otherSecurityFile, .otherSecurityData,
    .otherSecurityMaterial, .otherSecurityItem]⟩

@[legal_model] def sensitiveAssetsMapping : LegalModel.EnumerationMapping sensitiveAssets :=
  { entries := [
      ("国家秘密", [.stateSecret]),
      ("情报", [.intelligence]),
      ("文件", [.otherSecurityFile]),
      ("数据", [.otherSecurityData]),
      ("资料", [.otherSecurityMaterial]),
      ("物品", [.otherSecurityItem])] }

/-- 第4条第1款与第2款：间谍行为认定与第三国间谍活动适用核验事实。 -/
@[legal_model] structure EspionageConductFact where
  byCategory : EspionageCategory → FactStatus
  spyOrgOrAgentActor : FactStatus
  inPrcTerritory : FactStatus
  usesPrcCitizenOrgOrCondition : FactStatus
  targetsThirdCountry : FactStatus
  endangersPrcSecurity : FactStatus

@[legal_model] def isEspionageAct : LegalModel (EspionageConductFact → FactStatus) :=
  ⟨{ source := espionageCategories.reading.source
     methods := [.literal]
     conclusion := "满足第4条第1款六项法定行为之一的，构成本法所称间谍行为。"
     scopeNote := "各项内部的主体勾结、指使资助或针对目标等要件须由外部逐项核定后输入对应项。"
     externalFacts := ["行为是否分别满足第4条第1款第（一）至（六）项的构成要件。"] },
   fun f =>
     (f.byCategory .spyOrgHarmActivity).or
       ((f.byCategory .joinAcceptDefect).or
         ((f.byCategory .otherForeignSecretOrDefection).or
           ((f.byCategory .cyberAttackCriticalTargets).or
             ((f.byCategory .directEnemyTarget).or (f.byCategory .otherEspionage)))))⟩

@[legal_model] def thirdCountryEspionageApplies : LegalModel (EspionageConductFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 4, "2"⟩,
        "间谍组织及其代理人在中华人民共和国领域内，或者利用中华人民共和国的公民、组织或者其他条件，从事针对第三国的间谍活动，危害中华人民共和国国家安全的，适用本法。"⟩
     methods := [.literal]
     conclusion := "针对第三国的间谍活动适用本法，须同时满足主体为间谍组织及其代理人、存在领域内或利用我国公民/组织/其他条件连结点、针对第三国，以及危害中华人民共和国国家安全。"
     scopeNote := "仅在危害中华人民共和国国家安全时才适用本法；未危害我国国家安全时不落入本款。"
     externalFacts := ["主体身份、领域或我国条件连结点、针对第三国活动及危害我国国家安全的事实。"] },
   fun f =>
     FactStatus.all [f.spyOrgOrAgentActor, f.inPrcTerritory.or f.usesPrcCitizenOrgOrCondition,
       f.targetsThirdCountry, f.endangersPrcSecurity]⟩

theorem espionage_and_third_country_iff (f : EspionageConductFact) :
    (isEspionageAct.expected f = .established ↔
      ∃ c ∈ espionageCategories.expected, f.byCategory c = .established) ∧
    (thirdCountryEspionageApplies.expected f = .established ↔
      f.spyOrgOrAgentActor = .established ∧
      (f.inPrcTerritory = .established ∨ f.usesPrcCitizenOrgOrCondition = .established) ∧
      f.targetsThirdCountry = .established ∧ f.endangersPrcSecurity = .established) := by
  constructor
  · simp [isEspionageAct, espionageCategories, either]
  · simp [thirdCountryEspionageApplies, FactStatus.all, FactStatus.and_eq_established_iff, either]

/-- 若针对第三国的间谍活动经核定未危害中华人民共和国国家安全，即便发生在我国领域内亦不适用第4条第2款。 -/
theorem third_country_requires_prc_harm (f : EspionageConductFact)
    (hNoHarm : f.endangersPrcSecurity = .negated) :
    thirdCountryEspionageApplies.expected f = .negated := by
  have drop (x : FactStatus) : x.and .negated = .negated := by cases x <;> rfl
  simp [thirdCountryEspionageApplies, FactStatus.all, hNoHarm, drop, FactStatus.and_established]

/-- 第5至10条：协调机制、主管与配合分工、公民与组织义务、支持协助与保护奖励及域外追究。 -/
@[legal_model] structure GovernanceAndDutyFact where
  majorMatterCoordinated : FactStatus
  majorProblemResolved : FactStatus
  stateSecurityCompetent : FactStatus
  partnerOrganCoordinated : FactStatus
  isPrcCitizen : FactStatus
  harmsSecurityHonorInterest : FactStatus
  isListedOrganization : FactStatus
  performsPreventionDuty : FactStatus
  reliesOnPeople : FactStatus
  supportsAndAssists : FactStatus
  preservesStateAndWorkSecrets : FactStatus
  providesSupportOrAssist : FactStatus
  reportsOrMajorContribution : FactStatus
  overseasActorOrCollusion : FactStatus
  espionageHarmingPrc : FactStatus

@[legal_model] def coordinationMechanism : LegalModel (GovernanceAndDutyFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 5, "1"⟩,
        "国家建立反间谍工作协调机制，统筹协调反间谍工作中的重大事项，研究、解决反间谍工作中的重大问题。"⟩
     methods := [.literal]
     conclusion := "反间谍工作协调机制同时承担统筹协调重大事项与研究解决重大问题两项职能。"
     scopeNote := "仅核对机制职责的触发与履行要件。"
     externalFacts := ["重大事项统筹协调及重大问题研究解决事实。"] },
   fun f => f.majorMatterCoordinated.and f.majorProblemResolved⟩

@[legal_model] def competentOrganAllocation : LegalModel (GovernanceAndDutyFact → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 6, "1"⟩,
        "国家安全机关是反间谍工作的主管机关。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_08_002", "2023-07-01", 6, "2"⟩,
        "公安、保密等有关部门和军队有关部门按照职责分工，密切配合，加强协调，依法做好有关工作。"⟩,
        .relatedProvision, "第6条第2款规定公安、保密及军队等有关部门的配合协调职责。"⟩]
     conclusion := "第一项核对国家安全机关主管身份，第二项核对公安、保密、军队等有关部门依职责分工密切配合协调。"
     scopeNote := "配合部门不得替代国家安全机关行使专属主管职权。"
     externalFacts := ["主管机关身份与配合部门按职责分工依法协作的事实。"] },
   fun f => (f.stateSecurityCompetent, f.partnerOrganCoordinated)⟩

@[legal_model] def citizenAndOrgGeneralDuties :
    LegalModel (GovernanceAndDutyFact → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 7, "1"⟩,
        "中华人民共和国公民有维护国家的安全、荣誉和利益的义务，不得有危害国家的安全、荣誉和利益的行为。"⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_08_002", "2023-07-01", 7, "2"⟩,
         "一切国家机关和武装力量、各政党和各人民团体、企业事业组织和其他社会组织，都有防范、制止间谍行为，维护国家安全的义务。"⟩,
         .relatedProvision, "第7条第2款规定各类组织的防范制止义务。"⟩,
       ⟨⟨⟨.registered "cn_08_002", "2023-07-01", 7, "3"⟩,
         "国家安全机关在反间谍工作中必须依靠人民的支持，动员、组织人民防范、制止间谍行为。"⟩,
         .relatedProvision, "第7条第3款规定国家安全机关依靠和动员人民的义务。"⟩]
     conclusion := "分别核对公民无危害行为义务、组织防范制止义务及国家安全机关依靠动员人民义务。"
     scopeNote := "公民身份未核实时第一项保持未决；组织身份未核实时第二项保持未决。"
     externalFacts := ["中国公民身份与危害行为事实、组织身份与防范履职事实、国家安全机关依靠人民事实。"] },
   fun f =>
     (inScope f.isPrcCitizen f.harmsSecurityHonorInterest.not,
      inScope f.isListedOrganization f.performsPreventionDuty,
      inScope f.stateSecurityCompetent f.reliesOnPeople)⟩

@[legal_model] def supportAndSecrecyDuty : LegalModel (GovernanceAndDutyFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 8, "1"⟩,
        "任何公民和组织都应当依法支持、协助反间谍工作，保守所知悉的国家秘密和反间谍工作秘密。"⟩
     methods := [.literal]
     conclusion := "依法支持协助反间谍工作与保守所知悉的国家秘密、反间谍工作秘密两项义务并列要求。"
     scopeNote := "只评价知悉范围内的保密与依法协助。"
     externalFacts := ["是否依法支持协助以及是否保守所知悉的国家秘密与反间谍工作秘密。"] },
   fun f => f.supportsAndAssists.and f.preservesStateAndWorkSecrets⟩

@[legal_model] def protectionAndCommendation : LegalModel (GovernanceAndDutyFact → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 9, "1"⟩,
        "国家对支持、协助反间谍工作的个人和组织给予保护。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_08_002", "2023-07-01", 9, "2"⟩,
        "对举报间谍行为或者在反间谍工作中做出重大贡献的个人和组织，按照国家有关规定给予表彰和奖励。"⟩,
        .relatedProvision, "第9条第2款规定举报或重大贡献的表彰奖励。"⟩]
     conclusion := "第一项核对支持协助触发的国家保护资格，第二项核对举报或重大贡献触发的表彰奖励资格。"
     scopeNote := "具体保护措施与奖励标准依第46条及国家有关规定另核。"
     externalFacts := ["是否支持协助反间谍工作、是否举报间谍行为或做出重大贡献。"] },
   fun f => (f.providesSupportOrAssist, f.reportsOrMajorContribution)⟩

@[legal_model] def extraterritorialAccountability : LegalModel (GovernanceAndDutyFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 10, "1"⟩,
        "境外机构、组织、个人实施或者指使、资助他人实施的，或者境内机构、组织、个人与境外机构、组织、个人相勾结实施的危害中华人民共和国国家安全的间谍行为，都必须受到法律追究。"⟩
     methods := [.literal]
     conclusion := "境外主体实施/指使/资助或境内外勾结实施危害我国国家安全的间谍行为，均须依法追究法律责任。"
     scopeNote := "具体行政处罚或刑事追究依第五章及刑法另行核定。"
     externalFacts := ["是否存在境外主体实施/指使/资助或境内外勾结，以及是否构成危害我国国家安全的间谍行为。"] },
   fun f => f.overseasActorOrCollusion.and f.espionageHarmingPrc⟩

theorem art5_coordination_iff (f : GovernanceAndDutyFact) :
    coordinationMechanism.expected f = .established ↔
      f.majorMatterCoordinated = .established ∧ f.majorProblemResolved = .established := by
  simp [coordinationMechanism, FactStatus.and_eq_established_iff]

theorem art6_competent_organ_iff (f : GovernanceAndDutyFact) :
    competentOrganAllocation.expected f = (.established, .established) ↔
      f.stateSecurityCompetent = .established ∧ f.partnerOrganCoordinated = .established := by
  simp [competentOrganAllocation]

theorem art8_support_secrecy_iff (f : GovernanceAndDutyFact) :
    supportAndSecrecyDuty.expected f = .established ↔
      f.supportsAndAssists = .established ∧ f.preservesStateAndWorkSecrets = .established := by
  simp [supportAndSecrecyDuty, FactStatus.and_eq_established_iff]

theorem art10_extraterritorial_iff (f : GovernanceAndDutyFact) :
    extraterritorialAccountability.expected f = .established ↔
      f.overseasActorOrCollusion = .established ∧ f.espionageHarmingPrc = .established := by
  simp [extraterritorialAccountability, FactStatus.and_eq_established_iff]

theorem citizen_harm_breaches_art7 (f : GovernanceAndDutyFact)
    (hCit : f.isPrcCitizen = .established) (hHarm : f.harmsSecurityHonorInterest = .established) :
    (citizenAndOrgGeneralDuties.expected f).1 = .negated := by
  simp [citizenAndOrgGeneralDuties, inScope, hCit, hHarm, FactStatus.not]

theorem protection_and_reward_triggers (f : GovernanceAndDutyFact) :
    (protectionAndCommendation.expected f).1 = f.providesSupportOrAssist ∧
    (protectionAndCommendation.expected f).2 = f.reportsOrMajorContribution :=
  ⟨rfl, rfl⟩

/-- 第11条第2款：国家安全机关获取信息中受保密约束的五类客体。 -/
@[legal_model, legal_non_action] inductive ProtectedInfoKind where
  | stateSecret | workSecret | tradeSecret | personalPrivacy | personalInfo
  deriving DecidableEq

@[legal_model] def protectedInfoKinds : LegalModel (List ProtectedInfoKind) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 11, "2"⟩,
        "国家安全机关及其工作人员依法履行反间谍工作职责获取的个人和组织的信息，只能用于反间谍工作。对属于国家秘密、工作秘密、商业秘密和个人隐私、个人信息的，应当保密。"⟩
     methods := [.literal]
     conclusion := "五类信息均独立受保密义务约束。"
     scopeNote := "不属于五类的信息仍受第一句用途限定约束。" },
   [.stateSecret, .workSecret, .tradeSecret, .personalPrivacy, .personalInfo]⟩

@[legal_model] def protectedInfoKindsMapping : LegalModel.EnumerationMapping protectedInfoKinds :=
  { entries := [
      ("国家秘密", [.stateSecret]),
      ("工作秘密", [.workSecret]),
      ("商业秘密", [.tradeSecret]),
      ("个人隐私", [.personalPrivacy]),
      ("个人信息", [.personalInfo])] }

@[legal_model] structure StaffDisciplineAndInfoFact where
  strictlyLawful : FactStatus
  exceedsAuthority : FactStatus
  abusesPower : FactStatus
  infringesRights : FactStatus
  obtainedInDuty : FactStatus
  usedOnlyForCounterespionage : FactStatus
  infoKind : Option ProtectedInfoKind
  keptConfidential : FactStatus

@[legal_model] def staffConductAndInfoLimits :
    LegalModel (StaffDisciplineAndInfoFact → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 11, "1"⟩,
        "国家安全机关及其工作人员在工作中，应当严格依法办事，不得超越职权、滥用职权，不得侵犯个人和组织的合法权益。"⟩
     methods := [.literal]
     supporting := [⟨protectedInfoKinds.reading.source, .relatedProvision,
        "第11条第2款的信息用途限定与五类信息保密义务。"⟩]
     conclusion := "三项输出分别核对：严格依法办事且无越权滥权侵权、所获信息仅用于反间谍工作、属于五类信息时已履行保密义务。"
     scopeNote := "信息并非依法履职获取时，第二、三项保持未决；不属于五类信息时第三项不触发保密义务评估。"
     externalFacts := ["履职合法性、越权/滥权/侵权事实、信息来源、实际用途、信息类别及保密情况。"] },
   fun f =>
     let lawful := FactStatus.all [f.strictlyLawful, f.exceedsAuthority.not, f.abusesPower.not, f.infringesRights.not]
     let purpose := inScope f.obtainedInDuty f.usedOnlyForCounterespionage
     let secrecy := match f.infoKind with
       | none => .undetermined
       | some k => inScope (f.obtainedInDuty.and (.ofBool (decide (k ∈ protectedInfoKinds.expected)))) f.keptConfidential
     (lawful, purpose, secrecy)⟩

theorem art11_conduct_and_info_iff (f : StaffDisciplineAndInfoFact) (k : ProtectedInfoKind)
    (hk : f.infoKind = some k) :
    ((staffConductAndInfoLimits.expected f).1 = .established ↔
      f.strictlyLawful = .established ∧ f.exceedsAuthority = .negated ∧
      f.abusesPower = .negated ∧ f.infringesRights = .negated) ∧
    ((staffConductAndInfoLimits.expected f).2.1 = .established ↔
      f.obtainedInDuty = .established ∧ f.usedOnlyForCounterespionage = .established) ∧
    ((staffConductAndInfoLimits.expected f).2.2 = .established ↔
      f.obtainedInDuty = .established ∧ f.keptConfidential = .established) := by
  have hmem : FactStatus.ofBool (decide (k ∈ protectedInfoKinds.expected)) = .established := by
    cases k <;> decide
  refine ⟨?_, ?_, ?_⟩
  · simp [staffConductAndInfoLimits, FactStatus.all, FactStatus.and_eq_established_iff, negative]
  · simp only [staffConductAndInfoLimits, inScope]
    cases f.obtainedInDuty <;> simp
  · simp only [staffConductAndInfoLimits, hk, hmem, FactStatus.and_established, inScope]
    cases f.obtainedInDuty <;> simp

/-! ## 第二章 安全防范（第12至22条） -/

/-- 第12至13条：单位主体责任、分级管理监督与宣传教育核验事实。 -/
@[legal_model] structure PreventionGovernanceFact where
  unitMeasuresImplemented : FactStatus
  unitSecurityEducationDone : FactStatus
  unitStaffMobilized : FactStatus
  localAndIndustryManaged : FactStatus
  mssGuidedAndSupervised : FactStatus
  govPublicityIncorporated : FactStatus
  mediaTargetedPublicity : FactStatus
  mssPublicityGuided : FactStatus

@[legal_model] def unitAndTieredPrevention :
    LegalModel (PreventionGovernanceFact → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 12, "1"⟩,
        "国家机关、人民团体、企业事业组织和其他社会组织承担本单位反间谍安全防范工作的主体责任，落实反间谍安全防范措施，对本单位的人员进行维护国家安全的教育，动员、组织本单位的人员防范、制止间谍行为。"⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_08_002", "2023-07-01", 12, "2"⟩,
         "地方各级人民政府、相关行业主管部门按照职责分工，管理本行政区域、本行业有关反间谍安全防范工作。"⟩,
         .relatedProvision, "地方人民政府与行业主管部门分级管理职责。"⟩,
       ⟨⟨⟨.registered "cn_08_002", "2023-07-01", 12, "3"⟩,
         "国家安全机关依法协调指导、监督检查反间谍安全防范工作。"⟩,
         .relatedProvision, "国家安全机关协调指导与监督检查职责。"⟩]
     conclusion := "分别核对本单位主体责任三要素、地方政府与行业主管部门管理及国家安全机关协调指导监督检查。"
     scopeNote := "未履行本条义务的责令改正与追责程序见第56条。"
     externalFacts := ["单位落实措施、安全教育与动员组织事实，地方与行业管理事实及国家安全机关督导事实。"] },
   fun f =>
     (FactStatus.all [f.unitMeasuresImplemented, f.unitSecurityEducationDone, f.unitStaffMobilized],
      f.localAndIndustryManaged, f.mssGuidedAndSupervised)⟩

@[legal_model] def publicityAndEducation :
    LegalModel (PreventionGovernanceFact → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 13, "1"⟩,
        "各级人民政府和有关部门应当组织开展反间谍安全防范宣传教育，将反间谍安全防范知识纳入教育、培训、普法宣传内容，增强全民反间谍安全防范意识和国家安全素养。"⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_08_002", "2023-07-01", 13, "2"⟩,
         "新闻、广播、电视、文化、互联网信息服务等单位，应当面向社会有针对性地开展反间谍宣传教育。"⟩,
         .relatedProvision, "新闻传媒与互联网信息服务单位的社会宣传义务。"⟩,
       ⟨⟨⟨.registered "cn_08_002", "2023-07-01", 13, "3"⟩,
         "国家安全机关应当根据反间谍安全防范形势，指导有关单位开展反间谍宣传教育活动，提高防范意识和能力。"⟩,
         .relatedProvision, "国家安全机关宣传教育指导职责。"⟩]
     conclusion := "三项分别对应各级政府及有关部门、新闻文化互联网单位、国家安全机关的宣传教育职责。"
     scopeNote := "仅核对各主体宣传教育义务的履行状态。"
     externalFacts := ["政府普法纳入情况、传媒互联网针对性宣传情况与国家安全机关指导情况。"] },
   fun f => (f.govPublicityIncorporated, f.mediaTargetedPublicity, f.mssPublicityGuided)⟩

theorem art12_tiered_prevention_iff (f : PreventionGovernanceFact) :
    (unitAndTieredPrevention.expected f).1 = .established ↔
      f.unitMeasuresImplemented = .established ∧ f.unitSecurityEducationDone = .established ∧
      f.unitStaffMobilized = .established := by
  simp [unitAndTieredPrevention, FactStatus.all, FactStatus.and_eq_established_iff]

theorem art13_publicity_education_iff (f : PreventionGovernanceFact) :
    publicityAndEducation.expected f = (.established, .established, .established) ↔
      f.govPublicityIncorporated = .established ∧ f.mediaTargetedPublicity = .established ∧
      f.mssPublicityGuided = .established := by
  simp [publicityAndEducation]

/-- 第14条：非法获取或持有国家秘密载体的禁止行为类型。 -/
@[legal_model, legal_action] inductive SecretItemAct where
  | acquire | possess
  deriving DecidableEq

@[legal_model] def secretItemActs : LegalModel (List SecretItemAct) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 14, "1"⟩,
        "任何个人和组织都不得非法获取、持有属于国家秘密的文件、数据、资料、物品。"⟩
     methods := [.literal]
     conclusion := "第14条禁止非法获取与非法持有两类行为。"
     scopeNote := "主体同时包含任何个人和任何组织。" },
   [.acquire, .possess]⟩

@[legal_model] def secretItemActsMapping : LegalModel.EnumerationMapping secretItemActs :=
  { entries := [("获取", [.acquire]), ("持有", [.possess])] }

@[legal_model] def secretItemActConcepts : LegalModel (SecretItemAct → List Action) :=
  ⟨{ source := secretItemActs.reading.source
     methods := [.literal]
     conclusion := "非法获取与非法持有均属违法实施行为，以抽象行为词汇保留对应关系。"
     scopeNote := "不替代第14条关于国家秘密属性及非法性的认定。" },
   fun | .acquire => [.receive] | .possess => [.conduct]⟩

/-- 第14条客体类别：文件、数据、资料、物品。 -/
@[legal_model, legal_non_action] inductive SecretCarrierKind where
  | file | data | material | item
  deriving DecidableEq

@[legal_model] def secretCarriers : LegalModel (List SecretCarrierKind) :=
  ⟨{ source := secretItemActs.reading.source
     methods := [.literal]
     conclusion := "第14条列明文件、数据、资料、物品四类国家秘密载体。"
     scopeNote := "是否属于国家秘密须经依法定密或第38条保密部门鉴定。" },
   [.file, .data, .material, .item]⟩

@[legal_model] def secretCarriersMapping : LegalModel.EnumerationMapping secretCarriers :=
  { entries := [("文件", [.file]), ("数据", [.data]), ("资料", [.material]), ("物品", [.item])] }

@[legal_model] def illegalSecretAcquisitionBreach :
    LegalModel (SecretItemAct → SecretCarrierKind → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := secretItemActs.reading.source
     methods := [.literal]
     conclusion := "对属于国家秘密的四类载体实施非法获取或非法持有，即违反第14条禁令。"
     scopeNote := "个人和组织均同等受禁；行政拘留与警告见第61条。"
     externalFacts := ["载体是否属于国家秘密、获取或持有行为是否具有非法性。"] },
   fun act carrier isStateSecret isUnlawful =>
     FactStatus.all [.ofBool (decide (act ∈ secretItemActs.expected)),
       .ofBool (decide (carrier ∈ secretCarriers.expected)), isStateSecret, isUnlawful]⟩

/-- 第15条：专用间谍器材的四种禁止行为。 -/
@[legal_model, legal_action] inductive SpyEquipmentAct where
  | produce | sell | possess | use
  deriving DecidableEq

@[legal_model] def spyEquipmentActs : LegalModel (List SpyEquipmentAct) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 15, "1"⟩,
        "任何个人和组织都不得非法生产、销售、持有、使用间谍活动特殊需要的专用间谍器材。专用间谍器材由国务院国家安全主管部门依照国家有关规定确认。"⟩
     methods := [.literal]
     conclusion := "第15条禁止非法生产、销售、持有、使用专用间谍器材四类行为。"
     scopeNote := "须以国务院国家安全主管部门依法确认为专用间谍器材为前提。" },
   [.produce, .sell, .possess, .use]⟩

@[legal_model] def spyEquipmentActsMapping : LegalModel.EnumerationMapping spyEquipmentActs :=
  { entries := [("生产", [.produce]), ("销售", [.sell]), ("持有", [.possess]), ("使用", [.use])] }

@[legal_model] def spyEquipmentActConcepts : LegalModel (SpyEquipmentAct → List Action) :=
  ⟨{ source := spyEquipmentActs.reading.source
     methods := [.literal]
     conclusion := "四类禁止行为分别对应实施生产、销售与持有使用等抽象动作概念。"
     scopeNote := "仅作动作概念映射，具体合法授权与确认权限由本条规则核定。" },
   fun
   | .produce => [.conduct]
   | .sell => [.sell]
   | .possess => [.conduct]
   | .use => [.implement]⟩

@[legal_model] def illegalSpyEquipmentBreach :
    LegalModel (SpyEquipmentAct → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := spyEquipmentActs.reading.source
     methods := [.literal]
     conclusion := "经国务院国家安全主管部门依法确认为专用间谍器材且存在非法生产、销售、持有或使用行为的，违反第15条禁令。"
     scopeNote := "未经国务院国家安全主管部门依法确认是否为专用间谍器材时，不能径行认定违反本条。"
     externalFacts := ["国务院国家安全主管部门对专用间谍器材的依法确认状态、行为非法性。"] },
   fun act confirmedByCentralMss isUnlawful =>
     FactStatus.all [.ofBool (decide (act ∈ spyEquipmentActs.expected)), confirmedByCentralMss, isUnlawful]⟩

theorem art14_secret_acquisition_breach_iff (a1 : SecretItemAct) (c : SecretCarrierKind)
    (s u : FactStatus) :
    illegalSecretAcquisitionBreach.expected a1 c s u = .established ↔
      s = .established ∧ u = .established := by
  have h1 : FactStatus.ofBool (decide (a1 ∈ secretItemActs.expected)) = .established := by
    cases a1 <;> decide
  have h2 : FactStatus.ofBool (decide (c ∈ secretCarriers.expected)) = .established := by
    cases c <;> decide
  simp [illegalSecretAcquisitionBreach, h1, h2, FactStatus.all, FactStatus.and_eq_established_iff]

theorem art15_spy_equipment_breach_iff (a2 : SpyEquipmentAct) (conf u : FactStatus) :
    illegalSpyEquipmentBreach.expected a2 conf u = .established ↔
      conf = .established ∧ u = .established := by
  have h3 : FactStatus.ofBool (decide (a2 ∈ spyEquipmentActs.expected)) = .established := by
    cases a2 <;> decide
  simp [illegalSpyEquipmentBreach, h3, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 第16条：举报义务、他机关立即移送、举报渠道公开与保密。 -/
@[legal_model] structure ReportingFact where
  espionageDiscovered : FactStatus
  reportedTimelyToMss : FactStatus
  reportedToOtherOrgan : FactStatus
  transferredImmediatelyToMss : FactStatus
  channelsPublished : FactStatus
  handledTimelyLawfully : FactStatus
  reporterKeptConfidential : FactStatus

@[legal_model] def espionageReporting : LegalModel (ReportingFact → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 16, "1"⟩,
        "任何公民和组织发现间谍行为，应当及时向国家安全机关举报；向公安机关等其他国家机关、组织举报的，相关国家机关、组织应当立即移送国家安全机关处理。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_08_002", "2023-07-01", 16, "2"⟩,
        "国家安全机关应当将受理举报的电话、信箱、网络平台等向社会公开，依法及时处理举报信息，并为举报人保密。"⟩,
        .relatedProvision, "第16条第2款规定国家安全机关公开举报渠道、及时处理与保密义务。"⟩]
     conclusion := "分别核对发现者的及时举报履行、其他受报机关组织的立即移送履行，以及国家安全机关公开渠道、及时处理与为举报人保密三项义务。"
     scopeNote := "未发现间谍行为或未向他机关举报时，对应子项保持未决。"
     externalFacts := ["发现间谍行为、及时举报、向他机关举报及立即移送、公开渠道、及时处理与保密事实。"] },
   fun f =>
     (inScope f.espionageDiscovered f.reportedTimelyToMss,
      inScope f.reportedToOtherOrgan f.transferredImmediatelyToMss,
      FactStatus.all [f.channelsPublished, f.handledTimelyLawfully, f.reporterKeptConfidential])⟩

theorem art16_reporting_iff (f : ReportingFact) :
    ((espionageReporting.expected f).1 = .established ↔
      f.espionageDiscovered = .established ∧ f.reportedTimelyToMss = .established) ∧
    ((espionageReporting.expected f).2.1 = .established ↔
      f.reportedToOtherOrgan = .established ∧ f.transferredImmediatelyToMss = .established) ∧
    ((espionageReporting.expected f).2.2 = .established ↔
      f.channelsPublished = .established ∧ f.handledTimelyLawfully = .established ∧
      f.reporterKeptConfidential = .established) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [espionageReporting, inScope]; cases f.espionageDiscovered <;> simp
  · simp only [espionageReporting, inScope]; cases f.reportedToOtherOrgan <;> simp
  · simp [espionageReporting, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 第17至20条：反间谍安全防范重点单位的四重法定义务。 -/
@[legal_model] structure KeyUnitComplianceFact where
  isKeyUnit : FactStatus
  systemEstablished : FactStatus
  requirementsMet : FactStatus
  departmentAndStaffDesignated : FactStatus
  staffEducationManaged : FactStatus
  hasDepartedInDeclassPeriod : FactStatus
  declassPeriodSupervised : FactStatus
  dailySecretManagementDone : FactStatus
  physicalProtectionDone : FactStatus
  technicalMeasuresPerStandard : FactStatus
  keyPartsAndNetworksProtected : FactStatus

@[legal_model] def keyUnitSystemDuty : LegalModel (KeyUnitComplianceFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 17, "2"⟩,
        "反间谍安全防范重点单位应当建立反间谍安全防范工作制度，履行反间谍安全防范工作要求，明确内设职能部门和人员承担反间谍安全防范职责。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_08_002", "2023-07-01", 17, "1"⟩,
        "国家建立反间谍安全防范重点单位管理制度。"⟩,
        .relatedProvision, "第17条第1款确立重点单位管理制度。"⟩]
     conclusion := "重点单位须同时建立工作制度、履行工作要求并明确内设职能部门与责任人员。"
     scopeNote := "非重点单位或重点单位资格未核定时返回未决。"
     externalFacts := ["重点单位名录资格、工作制度、工作要求履行及内设部门人员明确情况。"] },
   fun f => inScope f.isKeyUnit
     (FactStatus.all [f.systemEstablished, f.requirementsMet, f.departmentAndStaffDesignated])⟩

@[legal_model] def keyUnitPersonnelAndDeclassDuty :
    LegalModel (KeyUnitComplianceFact → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 18, "1"⟩,
        "反间谍安全防范重点单位应当加强对工作人员反间谍安全防范的教育和管理，对离岗离职人员脱密期内履行反间谍安全防范义务的情况进行监督检查。"⟩
     methods := [.literal]
     conclusion := "第一项核对在岗工作人员教育管理，第二项核对存在脱密期内离岗离职人员时的监督检查义务。"
     scopeNote := "无离岗离职脱密期人员时第二项不触发；存在该类人员但未监督检查则违反。"
     externalFacts := ["重点单位资格、在岗教育管理、是否存在脱密期内离岗离职人员及监督检查情况。"] },
   fun f =>
     (inScope f.isKeyUnit f.staffEducationManaged,
      inScope (f.isKeyUnit.and f.hasDepartedInDeclassPeriod) f.declassPeriodSupervised)⟩

@[legal_model] def keyUnitPhysicalProtection : LegalModel (KeyUnitComplianceFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 19, "1"⟩,
        "反间谍安全防范重点单位应当加强对涉密事项、场所、载体等的日常安全防范管理，采取隔离加固、封闭管理、设置警戒等反间谍物理防范措施。"⟩
     methods := [.literal]
     conclusion := "重点单位须兼顾涉密事项、场所、载体日常管理与物理防范措施。"
     scopeNote := "物理措施列举含“等”，具体配置依风险等级另核。"
     externalFacts := ["重点单位资格、涉密事项场所载体日常管理与物理防范措施落实情况。"] },
   fun f => inScope f.isKeyUnit (f.dailySecretManagementDone.and f.physicalProtectionDone)⟩

@[legal_model] def keyUnitTechnicalProtection : LegalModel (KeyUnitComplianceFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 20, "1"⟩,
        "反间谍安全防范重点单位应当按照反间谍技术防范的要求和标准，采取相应的技术措施和其他必要措施，加强对要害部门部位、网络设施、信息系统的反间谍技术防范。"⟩
     methods := [.literal]
     conclusion := "重点单位须按技术防范要求标准采取技术及必要措施，覆盖要害部门部位、网络设施和信息系统。"
     scopeNote := "具体技术防范标准依第22条由国家安全机关会同有关部门制定。"
     externalFacts := ["重点单位资格、技术标准合规性及要害部门部位、网络设施、信息系统覆盖情况。"] },
   fun f => inScope f.isKeyUnit (f.technicalMeasuresPerStandard.and f.keyPartsAndNetworksProtected)⟩

theorem art17_key_unit_system_iff (f : KeyUnitComplianceFact) :
    keyUnitSystemDuty.expected f = .established ↔
      f.isKeyUnit = .established ∧ f.systemEstablished = .established ∧
      f.requirementsMet = .established ∧ f.departmentAndStaffDesignated = .established := by
  simp only [keyUnitSystemDuty, inScope]
  cases f.isKeyUnit <;> simp [FactStatus.all, FactStatus.and_eq_established_iff]

theorem art18_key_unit_declass_duty_iff (f : KeyUnitComplianceFact) :
    (keyUnitPersonnelAndDeclassDuty.expected f).2 = .established ↔
      f.isKeyUnit = .established ∧ f.hasDepartedInDeclassPeriod = .established ∧
      f.declassPeriodSupervised = .established := by
  simp only [keyUnitPersonnelAndDeclassDuty, inScope]
  cases f.isKeyUnit <;> cases f.hasDepartedInDeclassPeriod <;> simp [FactStatus.and]

theorem art19_key_unit_physical_iff (f : KeyUnitComplianceFact) :
    keyUnitPhysicalProtection.expected f = .established ↔
      f.isKeyUnit = .established ∧ f.dailySecretManagementDone = .established ∧
      f.physicalProtectionDone = .established := by
  simp only [keyUnitPhysicalProtection, inScope]
  cases f.isKeyUnit <;> simp [FactStatus.and_eq_established_iff]

theorem art20_key_unit_technical_iff (f : KeyUnitComplianceFact) :
    keyUnitTechnicalProtection.expected f = .established ↔
      f.isKeyUnit = .established ∧ f.technicalMeasuresPerStandard = .established ∧
      f.keyPartsAndNetworksProtected = .established := by
  simp only [keyUnitTechnicalProtection, inScope]
  cases f.isKeyUnit <;> simp [FactStatus.and_eq_established_iff]

/-- 第21条第1款：安全控制区域周边所涉四类重点保护对象及三类建设行为。 -/
@[legal_model, legal_non_action] inductive ControlZoneAnchor where
  | importantStateOrgan | defenseMilitaryIndustry | otherImportantSecretUnit | importantMilitaryFacility
  deriving DecidableEq

@[legal_model] def controlZoneAnchors : LegalModel (List ControlZoneAnchor) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 21, "1"⟩,
        "在重要国家机关、国防军工单位和其他重要涉密单位以及重要军事设施的周边安全控制区域内新建、改建、扩建建设项目的，由国家安全机关实施涉及国家安全事项的建设项目许可。"⟩
     methods := [.literal]
     conclusion := "安全控制区域围绕重要国家机关、国防军工单位、其他重要涉密单位与重要军事设施四类对象划定。"
     scopeNote := "须位于经依法划定并批准的周边安全控制区域内。" },
   [.importantStateOrgan, .defenseMilitaryIndustry, .otherImportantSecretUnit, .importantMilitaryFacility]⟩

@[legal_model] def controlZoneAnchorsMapping : LegalModel.EnumerationMapping controlZoneAnchors :=
  { entries := [
      ("重要国家机关", [.importantStateOrgan]),
      ("国防军工单位", [.defenseMilitaryIndustry]),
      ("其他重要涉密单位", [.otherImportantSecretUnit]),
      ("重要军事设施", [.importantMilitaryFacility])] }

@[legal_model, legal_action] inductive ProjectAction where
  | buildNew | renovate | expand
  deriving DecidableEq

@[legal_model] def projectActions : LegalModel (List ProjectAction) :=
  ⟨{ source := controlZoneAnchors.reading.source
     methods := [.literal]
     conclusion := "新建、改建、扩建三类建设项目均触发国家安全事项建设项目许可。"
     scopeNote := "不包含不构成新建、改建、扩建的日常维护行为。" },
   [.buildNew, .renovate, .expand]⟩

@[legal_model] def projectActionsMapping : LegalModel.EnumerationMapping projectActions :=
  { entries := [("新建", [.buildNew]), ("改建", [.renovate]), ("扩建", [.expand])] }

@[legal_model] def projectActionConcepts : LegalModel (ProjectAction → List Action) :=
  ⟨{ source := controlZoneAnchors.reading.source
     methods := [.literal]
     conclusion := "新建、改建、扩建均属工程实施与变更行为。"
     scopeNote := "许可审批权仍专属于国家安全机关。" },
   fun
   | .buildNew => [.establish]
   | .renovate => [.change]
   | .expand => [.change]⟩

/-- 第21、22条：安全控制区域划定、规划征求意见、建设项目许可与技术防范检查检测。 -/
@[legal_model] structure ControlZoneAndTechCheckFact where
  anchor : ControlZoneAnchor
  action : ProjectAction
  withinDemarcatedControlZone : FactStatus
  mssLicenseGranted : FactStatus
  countyOrAboveGovPlanning : FactStatus
  consideredSecurityAndZone : FactStatus
  consultedMss : FactStatus
  jointlyDemarcated : FactStatus
  provincialGovApproved : FactStatus
  dynamicallyAdjusted : FactStatus
  hasHazard : FactStatus
  strictApprovalObtained : FactStatus

@[legal_model] def securityControlZoneLicensing :
    LegalModel (ControlZoneAndTechCheckFact → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := controlZoneAnchors.reading.source
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_08_002", "2023-07-01", 21, "2"⟩,
         "县级以上地方各级人民政府编制国民经济和社会发展规划、国土空间规划等有关规划，应当充分考虑国家安全因素和划定的安全控制区域，征求国家安全机关的意见。"⟩,
         .relatedProvision, "第21条第2款规划编制征求意见义务。"⟩,
       ⟨⟨⟨.registered "cn_08_002", "2023-07-01", 21, "3"⟩,
         "安全控制区域的划定应当统筹发展和安全，坚持科学合理、确有必要的原则，由国家安全机关会同发展改革、自然资源、住房城乡建设、保密、国防科技工业等部门以及军队有关部门共同划定，报省、自治区、直辖市人民政府批准并动态调整。"⟩,
         .relatedProvision, "第21条第3款安全控制区域共同划定、省级批准与动态调整。"⟩,
       ⟨⟨⟨.registered "cn_08_002", "2023-07-01", 21, "4"⟩,
         "涉及国家安全事项的建设项目许可的具体实施办法，由国务院国家安全主管部门会同有关部门制定。"⟩,
         .relatedProvision, "第21条第4款实施办法制定权。"⟩]
     conclusion := "第一项核对安全控制区域内建设项目的国家安全许可合规性；第二项核对县级以上地方政府编制规划的考虑与征求意见义务；第三项核对安全控制区域共同划定、省级政府批准及动态调整的程序要件。"
     scopeNote := "违反第1款未经许可新建改建扩建的法律责任见第57条。"
     externalFacts := ["项目是否位于安全控制区域内、国家安全机关许可、规划编制主体及征求意见、共同划定及省级批准事实。"] },
   fun f =>
     let zoneValid := FactStatus.all [f.jointlyDemarcated, f.provincialGovApproved, f.dynamicallyAdjusted]
     let projectCompliant := inScope
       (FactStatus.all [.ofBool (decide (f.anchor ∈ controlZoneAnchors.expected)),
         .ofBool (decide (f.action ∈ projectActions.expected)), f.withinDemarcatedControlZone])
       f.mssLicenseGranted
     let planningCompliant := inScope f.countyOrAboveGovPlanning
       (f.consideredSecurityAndZone.and f.consultedMss)
     (projectCompliant, planningCompliant, zoneValid)⟩

@[legal_model] def techPreventionInspection : LegalModel (ControlZoneAndTechCheckFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 22, "1"⟩,
        "国家安全机关根据反间谍工作需要，可以会同有关部门制定反间谍技术防范标准，指导有关单位落实反间谍技术防范措施，对存在隐患的单位，经过严格的批准手续，可以进行反间谍技术防范检查和检测。"⟩
     methods := [.literal]
     conclusion := "对单位开展反间谍技术防范检查和检测，须同时满足单位存在隐患与经过严格批准手续两项前提。"
     scopeNote := "仅核对检查检测的启动前提，不替代标准制定与日常指导职能。"
     externalFacts := ["单位存在安全防范隐患的事实、严格批准手续履行事实。"] },
   fun f => f.hasHazard.and f.strictApprovalObtained⟩

theorem art21_control_zone_licensing_iff (f : ControlZoneAndTechCheckFact) :
    ((securityControlZoneLicensing.expected f).1 = .established ↔
      f.withinDemarcatedControlZone = .established ∧ f.mssLicenseGranted = .established) ∧
    ((securityControlZoneLicensing.expected f).2.1 = .established ↔
      f.countyOrAboveGovPlanning = .established ∧ f.consideredSecurityAndZone = .established ∧
      f.consultedMss = .established) ∧
    ((securityControlZoneLicensing.expected f).2.2 = .established ↔
      f.jointlyDemarcated = .established ∧ f.provincialGovApproved = .established ∧
      f.dynamicallyAdjusted = .established) := by
  have ha : FactStatus.ofBool (decide (f.anchor ∈ controlZoneAnchors.expected)) = .established := by
    cases f.anchor <;> decide
  have hp : FactStatus.ofBool (decide (f.action ∈ projectActions.expected)) = .established := by
    cases f.action <;> decide
  refine ⟨?_, ?_, ?_⟩
  · simp only [securityControlZoneLicensing, ha, hp, FactStatus.all, FactStatus.established_and,
      FactStatus.and_established, inScope]
    cases f.withinDemarcatedControlZone <;> simp
  · simp only [securityControlZoneLicensing, inScope]
    cases f.countyOrAboveGovPlanning <;> simp [FactStatus.and_eq_established_iff]
  · simp [securityControlZoneLicensing, FactStatus.all, FactStatus.and_eq_established_iff]

theorem art22_tech_inspection_iff (f : ControlZoneAndTechCheckFact) :
    techPreventionInspection.expected f = .established ↔
      f.hasHazard = .established ∧ f.strictApprovalObtained = .established := by
  simp [techPreventionInspection, FactStatus.and_eq_established_iff]

-- 回归检验：核对第1至22条全部主法源定位无错位
example :
    [legislativePurpose.reading.source, workPrinciples.reading.source,
     legalityAndRightsGuardrail.reading.source, espionageCategories.reading.source,
     thirdCountryEspionageApplies.reading.source, coordinationMechanism.reading.source,
     competentOrganAllocation.reading.source, citizenAndOrgGeneralDuties.reading.source,
     supportAndSecrecyDuty.reading.source, protectionAndCommendation.reading.source,
     extraterritorialAccountability.reading.source, staffConductAndInfoLimits.reading.source,
     protectedInfoKinds.reading.source, unitAndTieredPrevention.reading.source,
     publicityAndEducation.reading.source, secretItemActs.reading.source,
     spyEquipmentActs.reading.source, espionageReporting.reading.source,
     keyUnitSystemDuty.reading.source, keyUnitPersonnelAndDeclassDuty.reading.source,
     keyUnitPhysicalProtection.reading.source, keyUnitTechnicalProtection.reading.source,
     controlZoneAnchors.reading.source, techPreventionInspection.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(1, "1"), (2, "1"), (3, "1"), (4, "1"), (4, "2"), (5, "1"), (6, "1"), (7, "1"),
     (8, "1"), (9, "1"), (10, "1"), (11, "1"), (11, "2"), (12, "1"), (13, "1"), (14, "1"),
     (15, "1"), (16, "1"), (17, "2"), (18, "1"), (19, "1"), (20, "1"), (21, "1"), (22, "1")] := by
  decide

/-! ## 三态否定与完整刻画补充定理 -/

theorem art1_purpose_negated_iff (f : GeneralPrinciplesFact) :
    legislativePurpose.expected f = .negated ↔
      f.strengthenWork = .negated ∨
      f.preventStopPunishEspionage = .negated ∨
      f.safeguardSecurityAndPeople = .negated := by
  simp [legislativePurpose, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem art2_principles_negated_iff (f : GeneralPrinciplesFact) :
    workPrinciples.expected f = .negated ↔
      f.partyAndOverallSecurityView = .negated ∨
      f.openSecretSpecializedMass = .negated ∨
      f.activeDefenseLawfulPunishment = .negated := by
  simp [workPrinciples, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem art3_legality_rights_negated_iff (f : GeneralPrinciplesFact) :
    legalityAndRightsGuardrail.expected f = .negated ↔
      f.conductedLawfully = .negated ∨
      f.respectHumanRights = .negated ∨
      f.protectLawfulRights = .negated := by
  simp [legalityAndRightsGuardrail, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem art4_espionage_act_negated_iff (f : EspionageConductFact) :
    isEspionageAct.expected f = .negated ↔
      ∀ c ∈ espionageCategories.expected, f.byCategory c = .negated := by
  simp only [isEspionageAct, espionageCategories, FactStatus.or_eq_negated_iff,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩ c hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro hall
    exact ⟨hall _ (by simp), hall _ (by simp), hall _ (by simp),
      hall _ (by simp), hall _ (by simp), hall _ (by simp)⟩

theorem art4_third_country_negated_iff (f : EspionageConductFact) :
    thirdCountryEspionageApplies.expected f = .negated ↔
      f.spyOrgOrAgentActor = .negated ∨
      (f.inPrcTerritory = .negated ∧ f.usesPrcCitizenOrgOrCondition = .negated) ∨
      f.targetsThirdCountry = .negated ∨
      f.endangersPrcSecurity = .negated := by
  simp [thirdCountryEspionageApplies, FactStatus.all, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff]

theorem art5_coordination_negated_iff (f : GovernanceAndDutyFact) :
    coordinationMechanism.expected f = .negated ↔
      f.majorMatterCoordinated = .negated ∨ f.majorProblemResolved = .negated := by
  simp [coordinationMechanism, FactStatus.and_eq_negated_iff]

theorem art6_competent_organ_eq (f : GovernanceAndDutyFact) :
    competentOrganAllocation.expected f = (f.stateSecurityCompetent, f.partnerOrganCoordinated) :=
  rfl

theorem art7_citizen_and_org_duties_tristate_iff (f : GovernanceAndDutyFact) :
    ((citizenAndOrgGeneralDuties.expected f).1 = .established ↔
      f.isPrcCitizen = .established ∧ f.harmsSecurityHonorInterest = .negated) ∧
    ((citizenAndOrgGeneralDuties.expected f).1 = .negated ↔
      f.isPrcCitizen = .established ∧ f.harmsSecurityHonorInterest = .established) ∧
    ((citizenAndOrgGeneralDuties.expected f).2.1 = .established ↔
      f.isListedOrganization = .established ∧ f.performsPreventionDuty = .established) ∧
    ((citizenAndOrgGeneralDuties.expected f).2.1 = .negated ↔
      f.isListedOrganization = .established ∧ f.performsPreventionDuty = .negated) ∧
    ((citizenAndOrgGeneralDuties.expected f).2.2 = .established ↔
      f.stateSecurityCompetent = .established ∧ f.reliesOnPeople = .established) ∧
    ((citizenAndOrgGeneralDuties.expected f).2.2 = .negated ↔
      f.stateSecurityCompetent = .established ∧ f.reliesOnPeople = .negated) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases h : f.isPrcCitizen <;>
      simp [citizenAndOrgGeneralDuties, inScope, h, FactStatus.not_eq_established_iff]
  · cases h : f.isPrcCitizen <;>
      simp [citizenAndOrgGeneralDuties, inScope, h, FactStatus.not_eq_negated_iff]
  · cases h : f.isListedOrganization <;> simp [citizenAndOrgGeneralDuties, inScope, h]
  · cases h : f.isListedOrganization <;> simp [citizenAndOrgGeneralDuties, inScope, h]
  · cases h : f.stateSecurityCompetent <;> simp [citizenAndOrgGeneralDuties, inScope, h]
  · cases h : f.stateSecurityCompetent <;> simp [citizenAndOrgGeneralDuties, inScope, h]

theorem art8_support_secrecy_negated_iff (f : GovernanceAndDutyFact) :
    supportAndSecrecyDuty.expected f = .negated ↔
      f.supportsAndAssists = .negated ∨ f.preservesStateAndWorkSecrets = .negated := by
  simp [supportAndSecrecyDuty, FactStatus.and_eq_negated_iff]

theorem art10_extraterritorial_negated_iff (f : GovernanceAndDutyFact) :
    extraterritorialAccountability.expected f = .negated ↔
      f.overseasActorOrCollusion = .negated ∨ f.espionageHarmingPrc = .negated := by
  simp [extraterritorialAccountability, FactStatus.and_eq_negated_iff]

theorem art11_conduct_and_info_tristate_iff (f : StaffDisciplineAndInfoFact) :
    ((staffConductAndInfoLimits.expected f).1 = .negated ↔
      f.strictlyLawful = .negated ∨ f.exceedsAuthority = .established ∨
      f.abusesPower = .established ∨ f.infringesRights = .established) ∧
    ((staffConductAndInfoLimits.expected f).2.1 = .negated ↔
      f.obtainedInDuty = .established ∧ f.usedOnlyForCounterespionage = .negated) ∧
    ((staffConductAndInfoLimits.expected f).2.2 = .established ↔
      f.infoKind.isSome = true ∧ f.obtainedInDuty = .established ∧
      f.keptConfidential = .established) ∧
    ((staffConductAndInfoLimits.expected f).2.2 = .negated ↔
      f.infoKind.isSome = true ∧ f.obtainedInDuty = .established ∧
      f.keptConfidential = .negated) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [staffConductAndInfoLimits, FactStatus.all, FactStatus.and_eq_negated_iff,
      FactStatus.not_eq_negated_iff]
  · cases h : f.obtainedInDuty <;> simp [staffConductAndInfoLimits, inScope, h]
  · cases hk : f.infoKind with
    | none => simp [staffConductAndInfoLimits, hk]
    | some k =>
      have hm : FactStatus.ofBool (decide (k ∈ protectedInfoKinds.expected)) = .established := by
        cases k <;> decide
      cases h : f.obtainedInDuty <;>
        simp [staffConductAndInfoLimits, inScope, hk, hm, h, FactStatus.and]
  · cases hk : f.infoKind with
    | none => simp [staffConductAndInfoLimits, hk]
    | some k =>
      have hm : FactStatus.ofBool (decide (k ∈ protectedInfoKinds.expected)) = .established := by
        cases k <;> decide
      cases h : f.obtainedInDuty <;>
        simp [staffConductAndInfoLimits, inScope, hk, hm, h, FactStatus.and]

theorem art12_tiered_prevention_tristate_iff (f : PreventionGovernanceFact) :
    ((unitAndTieredPrevention.expected f).1 = .negated ↔
      f.unitMeasuresImplemented = .negated ∨ f.unitSecurityEducationDone = .negated ∨
      f.unitStaffMobilized = .negated) ∧
    (unitAndTieredPrevention.expected f).2.1 = f.localAndIndustryManaged ∧
    (unitAndTieredPrevention.expected f).2.2 = f.mssGuidedAndSupervised := by
  refine ⟨?_, rfl, rfl⟩
  simp [unitAndTieredPrevention, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem art13_publicity_education_eq (f : PreventionGovernanceFact) :
    publicityAndEducation.expected f =
      (f.govPublicityIncorporated, f.mediaTargetedPublicity, f.mssPublicityGuided) :=
  rfl

theorem art14_secret_acquisition_breach_negated_iff (a1 : SecretItemAct) (c : SecretCarrierKind)
    (s u : FactStatus) :
    illegalSecretAcquisitionBreach.expected a1 c s u = .negated ↔
      s = .negated ∨ u = .negated := by
  cases a1 <;> cases c <;>
    simp [illegalSecretAcquisitionBreach, secretItemActs, secretCarriers, FactStatus.all,
      FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff]

theorem art15_spy_equipment_breach_negated_iff (a2 : SpyEquipmentAct) (conf u : FactStatus) :
    illegalSpyEquipmentBreach.expected a2 conf u = .negated ↔
      conf = .negated ∨ u = .negated := by
  cases a2 <;>
    simp [illegalSpyEquipmentBreach, spyEquipmentActs, FactStatus.all,
      FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff]

theorem art16_reporting_negated_iff (f : ReportingFact) :
    ((espionageReporting.expected f).1 = .negated ↔
      f.espionageDiscovered = .established ∧ f.reportedTimelyToMss = .negated) ∧
    ((espionageReporting.expected f).2.1 = .negated ↔
      f.reportedToOtherOrgan = .established ∧ f.transferredImmediatelyToMss = .negated) ∧
    ((espionageReporting.expected f).2.2 = .negated ↔
      f.channelsPublished = .negated ∨ f.handledTimelyLawfully = .negated ∨
      f.reporterKeptConfidential = .negated) := by
  refine ⟨?_, ?_, ?_⟩
  · cases h : f.espionageDiscovered <;> simp [espionageReporting, inScope, h]
  · cases h : f.reportedToOtherOrgan <;> simp [espionageReporting, inScope, h]
  · simp [espionageReporting, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem art17_key_unit_system_negated_iff (f : KeyUnitComplianceFact) :
    (keyUnitSystemDuty.expected f = .negated ↔
      f.isKeyUnit = .established ∧
      (f.systemEstablished = .negated ∨ f.requirementsMet = .negated ∨
       f.departmentAndStaffDesignated = .negated)) ∧
    (f.isKeyUnit ≠ .established → keyUnitSystemDuty.expected f = .undetermined) := by
  constructor
  · cases h : f.isKeyUnit <;>
      simp [keyUnitSystemDuty, inScope, h, FactStatus.all, FactStatus.and_eq_negated_iff]
  · intro hne
    cases h : f.isKeyUnit
    · exact absurd h hne
    · simp [keyUnitSystemDuty, inScope, h]
    · simp [keyUnitSystemDuty, inScope, h]

theorem art18_key_unit_personnel_and_declass_tristate_iff (f : KeyUnitComplianceFact) :
    ((keyUnitPersonnelAndDeclassDuty.expected f).1 = .established ↔
      f.isKeyUnit = .established ∧ f.staffEducationManaged = .established) ∧
    ((keyUnitPersonnelAndDeclassDuty.expected f).1 = .negated ↔
      f.isKeyUnit = .established ∧ f.staffEducationManaged = .negated) ∧
    ((keyUnitPersonnelAndDeclassDuty.expected f).2 = .negated ↔
      f.isKeyUnit = .established ∧ f.hasDepartedInDeclassPeriod = .established ∧
      f.declassPeriodSupervised = .negated) := by
  refine ⟨?_, ?_, ?_⟩
  · cases h : f.isKeyUnit <;> simp [keyUnitPersonnelAndDeclassDuty, inScope, h]
  · cases h : f.isKeyUnit <;> simp [keyUnitPersonnelAndDeclassDuty, inScope, h]
  · cases h1 : f.isKeyUnit <;> cases h2 : f.hasDepartedInDeclassPeriod <;>
      simp [keyUnitPersonnelAndDeclassDuty, inScope, h1, h2, FactStatus.and]

theorem art19_key_unit_physical_negated_iff (f : KeyUnitComplianceFact) :
    (keyUnitPhysicalProtection.expected f = .negated ↔
      f.isKeyUnit = .established ∧
      (f.dailySecretManagementDone = .negated ∨ f.physicalProtectionDone = .negated)) ∧
    (f.isKeyUnit ≠ .established → keyUnitPhysicalProtection.expected f = .undetermined) := by
  constructor
  · cases h : f.isKeyUnit <;>
      simp [keyUnitPhysicalProtection, inScope, h, FactStatus.and_eq_negated_iff]
  · intro hne
    cases h : f.isKeyUnit
    · exact absurd h hne
    · simp [keyUnitPhysicalProtection, inScope, h]
    · simp [keyUnitPhysicalProtection, inScope, h]

theorem art20_key_unit_technical_negated_iff (f : KeyUnitComplianceFact) :
    (keyUnitTechnicalProtection.expected f = .negated ↔
      f.isKeyUnit = .established ∧
      (f.technicalMeasuresPerStandard = .negated ∨ f.keyPartsAndNetworksProtected = .negated)) ∧
    (f.isKeyUnit ≠ .established → keyUnitTechnicalProtection.expected f = .undetermined) := by
  constructor
  · cases h : f.isKeyUnit <;>
      simp [keyUnitTechnicalProtection, inScope, h, FactStatus.and_eq_negated_iff]
  · intro hne
    cases h : f.isKeyUnit
    · exact absurd h hne
    · simp [keyUnitTechnicalProtection, inScope, h]
    · simp [keyUnitTechnicalProtection, inScope, h]

theorem art21_control_zone_licensing_negated_iff (f : ControlZoneAndTechCheckFact) :
    ((securityControlZoneLicensing.expected f).1 = .negated ↔
      f.withinDemarcatedControlZone = .established ∧ f.mssLicenseGranted = .negated) ∧
    ((securityControlZoneLicensing.expected f).2.1 = .negated ↔
      f.countyOrAboveGovPlanning = .established ∧
      (f.consideredSecurityAndZone = .negated ∨ f.consultedMss = .negated)) ∧
    ((securityControlZoneLicensing.expected f).2.2 = .negated ↔
      f.jointlyDemarcated = .negated ∨ f.provincialGovApproved = .negated ∨
      f.dynamicallyAdjusted = .negated) := by
  refine ⟨?_, ?_, ?_⟩
  · have ha : FactStatus.ofBool (decide (f.anchor ∈ controlZoneAnchors.expected)) = .established := by
      cases f.anchor <;> decide
    have hb : FactStatus.ofBool (decide (f.action ∈ projectActions.expected)) = .established := by
      cases f.action <;> decide
    cases hw : f.withinDemarcatedControlZone <;>
      simp [securityControlZoneLicensing, inScope, ha, hb, hw, FactStatus.all, FactStatus.and]
  · cases hc : f.countyOrAboveGovPlanning <;>
      simp [securityControlZoneLicensing, inScope, hc, FactStatus.and_eq_negated_iff]
  · simp [securityControlZoneLicensing, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem art22_tech_inspection_negated_iff (f : ControlZoneAndTechCheckFact) :
    techPreventionInspection.expected f = .negated ↔
      f.hasHazard = .negated ∨ f.strictApprovalObtained = .negated := by
  simp [techPreventionInspection, FactStatus.and_eq_negated_iff]

end CnLaw.Semantics.Criminal.CounterEspionageAndOrganizedCrime.CounterEspionageScopeAndPrevention
