import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国国家安全法》维护国家安全的任务（第二章 第 15–34 条）

- 正式法名：《中华人民共和国国家安全法》（全国目录 `cn_02_040`）
- 版本与生效：2015 年 7 月 1 日通过、公布并施行（中华人民共和国主席令第二十九号）
  （官方全文见中国人大网 `http://www.npc.gov.cn/npc/c2/c10134/201905/t20190521_259980.html`，固定镜像 `lexifina/china-law@8cfb75cf/法律/国家安全法`）
- 已建模条款：第二章全部 20 条（第 15–34 条）。
- 阅读导航：
  1. 政治、人民、领土边海空防与军事安全任务（第 15–18 条）
  2. 经济、金融、资源能源与粮食安全任务（第 19–22 条）
  3. 文化、科技与网络信息安全任务（第 23–25 条）
  4. 民族、宗教与邪教、反恐、社会公共安全与生态安全任务（第 26–30 条）
  5. 核安全、太空深海极地新疆域、海外利益保护与任务动态完善（第 31–34 条）
- 共用计算口径与边界：
  - 所有需外部认定的风险、威胁与保障措施均采用三态 `CnLaw.Organization.FactStatus`，全量定理均同时刻画 `= .established` 与 `= .negated` 充要条件以数学锁定 `.undetermined` 不塌缩。
  - 各条任务分别按法定客体、风险触发与应对红线建立可执行规则，不把具体任务条款混同为刑法分则构罪标准或单一部门的独立行政强制授权。
-/

namespace CnLaw.Semantics.Constitutional.NationalSecurity.SecurityTasks

open CnLaw CnLaw.Organization CnLaw.LegalModel CnLaw.LawSource

/-! ## 三值逻辑辅助引理 -/

@[legal_auxiliary "三值列表合取为 negated 的充要条件（数学锁定 undetermined 不塌缩）"]
private theorem all_eq_negated_iff : ∀ (xs : List FactStatus),
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated
  | [] => by simp [FactStatus.all]
  | x :: xs => by
    simp only [FactStatus.all, List.mem_cons, exists_eq_or_imp]
    rw [← all_eq_negated_iff xs]
    cases x <;> cases FactStatus.all xs <;> simp [FactStatus.and]

@[legal_auxiliary "三值二元合取为 negated 的充要条件"]
private theorem and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值二元析取为 established 的充要条件"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定为 established 的充要条件"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值否定为 negated 的充要条件"]
private theorem not_eq_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

/-! ## 一、政治、人民、领土与军事安全（第 15–18 条） -/

/-- 第 15 条第 2 款明列的三类危害政治安全行为与活动。 -/
@[legal_model, legal_non_action] inductive PoliticalThreatCategory where
  | treasonSecessionRebellionSubversion
  | stateSecretsTheftOrLeak
  | foreignForcesInfiltrationSabotageSubversionSecession
  deriving DecidableEq, Repr

@[legal_model] def art15ThreatCategories : LegalModel (List PoliticalThreatCategory) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 15 "2"
    "国家防范、制止和依法惩治任何叛国、分裂国家、煽动叛乱、颠覆或者煽动颠覆人民民主专政政权的行为；防范、制止和依法惩治窃取、泄露国家秘密等危害国家安全的行为；防范、制止和依法惩治境外势力的渗透、破坏、颠覆、分裂活动。").literalModel
    "第 15 条第 2 款将国家须防范、制止和依法惩治的政治安全威胁划分为三类。"
    "仅识别法定威胁类别，具体定罪量刑依刑法及相关法律另核。"
    [.treasonSecessionRebellionSubversion, .stateSecretsTheftOrLeak,
     .foreignForcesInfiltrationSabotageSubversionSecession]

@[legal_model] def art15ThreatCategoriesMapping : EnumerationMapping art15ThreatCategories :=
  art15ThreatCategories.mapAtoms
    [("叛国、分裂国家、煽动叛乱、颠覆或者煽动颠覆人民民主专政政权的行为", .treasonSecessionRebellionSubversion),
     ("窃取、泄露国家秘密等危害国家安全的行为", .stateSecretsTheftOrLeak),
     ("境外势力的渗透、破坏、颠覆、分裂活动", .foreignForcesInfiltrationSabotageSubversionSecession)]

@[legal_model] structure PoliticalSecurityFacts where
  upholdsInstitutionalGovernance : FactStatus
  checksAndSupervisionOfPower : FactStatus
  protectsPeoplesRights : FactStatus
  threatPresent : PoliticalThreatCategory → FactStatus

@[legal_model] def art15PoliticalSecurity : LegalModel (PoliticalSecurityFacts → FactStatus × FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 15 "1"
    "国家坚持中国共产党的领导，维护中国特色社会主义制度，发展社会主义民主政治，健全社会主义法治，强化权力运行制约和监督机制，保障人民当家作主的各项权利。").literalModel
    "第一分量为第 15 条第 1 款政治制度与权力制约保障是否完备；第二分量为第 15 条第 2 款任一政治安全威胁存在时是否触发防范、制止与依法惩治义务。"
    "两款独立判定：正面制度保障与反面威胁处置互不替代。"
    (fun f =>
      let positiveDuty := FactStatus.all [f.upholdsInstitutionalGovernance, f.checksAndSupervisionOfPower, f.protectsPeoplesRights]
      let threatTrigger := art15ThreatCategories.expected.foldr (fun c acc => (f.threatPresent c).or acc) .negated
      (positiveDuty, threatTrigger))
    (supporting := [.related art15ThreatCategories.reading.source "第 15 条第 2 款列明三类危害政治安全行为与活动。"])

theorem art15_political_security_iff (f : PoliticalSecurityFacts) :
    ((art15PoliticalSecurity.expected f).1 = .established ↔
      f.upholdsInstitutionalGovernance = .established ∧
      f.checksAndSupervisionOfPower = .established ∧
      f.protectsPeoplesRights = .established) ∧
    ((art15PoliticalSecurity.expected f).1 = .negated ↔
      f.upholdsInstitutionalGovernance = .negated ∨
      f.checksAndSupervisionOfPower = .negated ∨
      f.protectsPeoplesRights = .negated) ∧
    ((art15PoliticalSecurity.expected f).2 = .established ↔
      f.threatPresent .treasonSecessionRebellionSubversion = .established ∨
      f.threatPresent .stateSecretsTheftOrLeak = .established ∨
      f.threatPresent .foreignForcesInfiltrationSabotageSubversionSecession = .established) ∧
    ((art15PoliticalSecurity.expected f).2 = .negated ↔
      f.threatPresent .treasonSecessionRebellionSubversion = .negated ∧
      f.threatPresent .stateSecretsTheftOrLeak = .negated ∧
      f.threatPresent .foreignForcesInfiltrationSabotageSubversionSecession = .negated) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change FactStatus.all _ = .established ↔ _; rw [FactStatus.all_eq_established_iff]; simp
  · change FactStatus.all _ = .negated ↔ _; rw [all_eq_negated_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  · change (f.threatPresent .treasonSecessionRebellionSubversion).or
        ((f.threatPresent .stateSecretsTheftOrLeak).or
          ((f.threatPresent .foreignForcesInfiltrationSabotageSubversionSecession).or .negated)) = .established ↔ _
    simp only [or_eq_established_iff]; simp
  · change (f.threatPresent .treasonSecessionRebellionSubversion).or
        ((f.threatPresent .stateSecretsTheftOrLeak).or
          ((f.threatPresent .foreignForcesInfiltrationSabotageSubversionSecession).or .negated)) = .negated ↔ _
    simp only [FactStatus.or_eq_negated_iff]; simp

@[legal_model] structure PeopleSecurityFacts where
  fundamentalInterestsProtected : FactStatus
  survivalAndStableEnvironment : FactStatus
  lifePropertyAndLawfulRightsProtected : FactStatus

@[legal_model] def art16PeopleSecurity : LegalModel (PeopleSecurityFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 16 "1"
    "国家维护和发展最广大人民的根本利益，保卫人民安全，创造良好生存发展条件和安定工作生活环境，保障公民的生命财产安全和其他合法权益。").literalModel
    "人民安全保障要求根本利益维护、生存发展与安定环境及公民生命财产合法权益保护同时满足。"
    "仅刻画第 16 条任务要件，不替代具体民事或行政救济程序。"
    (fun f => FactStatus.all [f.fundamentalInterestsProtected, f.survivalAndStableEnvironment, f.lifePropertyAndLawfulRightsProtected])

theorem art16_people_security_iff (f : PeopleSecurityFacts) :
    (art16PeopleSecurity.expected f = .established ↔
      f.fundamentalInterestsProtected = .established ∧
      f.survivalAndStableEnvironment = .established ∧
      f.lifePropertyAndLawfulRightsProtected = .established) ∧
    (art16PeopleSecurity.expected f = .negated ↔
      f.fundamentalInterestsProtected = .negated ∨
      f.survivalAndStableEnvironment = .negated ∨
      f.lifePropertyAndLawfulRightsProtected = .negated) := by
  change (FactStatus.all _ = .established ↔ _) ∧ (FactStatus.all _ = .negated ↔ _)
  exact ⟨by rw [FactStatus.all_eq_established_iff]; simp, by rw [all_eq_negated_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]⟩

/-- 第 17 条领土安全保卫的四类空间域。 -/
@[legal_model, legal_non_action] inductive TerritorialDomain where
  | landTerritory
  | internalWaters
  | territorialSea
  | airspace
  deriving DecidableEq, Repr

@[legal_model] def art17TerritorialDomains : LegalModel (List TerritorialDomain) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 17 "1"
    "国家加强边防、海防和空防建设，采取一切必要的防卫和管控措施，保卫领陆、内水、领海和领空安全，维护国家领土主权和海洋权益。").literalModel
    "第 17 条明列边防、海防、空防所保卫的四类空间域。"
    "“内水”等术语限于本条领土主权语境，不直接移植海商法或水法定义。"
    [.landTerritory, .internalWaters, .territorialSea, .airspace]

@[legal_model] def art17TerritorialDomainsMapping : EnumerationMapping art17TerritorialDomains :=
  art17TerritorialDomains.mapAtoms
    [("领陆", .landTerritory),
     ("内水", .internalWaters),
     ("领海", .territorialSea),
     ("领空", .airspace)]

@[legal_model] structure TerritorialSecurityFacts where
  borderCoastalAirDefenseBuilt : FactStatus
  domainSecured : TerritorialDomain → FactStatus
  sovereigntyAndMaritimeRightsProtected : FactStatus

@[legal_model] def art17TerritorialSecurity : LegalModel (TerritorialSecurityFacts → FactStatus) :=
  art17TerritorialDomains.withExpected
    (fun f =>
      FactStatus.all [f.borderCoastalAirDefenseBuilt,
        FactStatus.all (art17TerritorialDomains.expected.map f.domainSecured),
        f.sovereigntyAndMaritimeRightsProtected])
    (conclusion := "领土安全任务须同时涵盖边海空防建设、领陆内水领海领空四域安全及领土主权与海洋权益维护。")
    (scopeNote := "仅核对第 17 条构成域，不涉及具体海域划界争议。")

theorem art17_territorial_security_iff (f : TerritorialSecurityFacts) :
    (art17TerritorialSecurity.expected f = .established ↔
      f.borderCoastalAirDefenseBuilt = .established ∧
      (∀ d ∈ art17TerritorialDomains.expected, f.domainSecured d = .established) ∧
      f.sovereigntyAndMaritimeRightsProtected = .established) ∧
    (art17TerritorialSecurity.expected f = .negated ↔
      f.borderCoastalAirDefenseBuilt = .negated ∨
      (∃ d ∈ art17TerritorialDomains.expected, f.domainSecured d = .negated) ∨
      f.sovereigntyAndMaritimeRightsProtected = .negated) := by
  change (FactStatus.all [f.borderCoastalAirDefenseBuilt,
      FactStatus.all (art17TerritorialDomains.expected.map f.domainSecured),
      f.sovereigntyAndMaritimeRightsProtected] = .established ↔ _) ∧
    (FactStatus.all [f.borderCoastalAirDefenseBuilt,
      FactStatus.all (art17TerritorialDomains.expected.map f.domainSecured),
      f.sovereigntyAndMaritimeRightsProtected] = .negated ↔ _)
  constructor
  · rw [FactStatus.all_eq_established_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [FactStatus.all_eq_established_iff]
    constructor
    · rintro ⟨hb, hd, hs⟩; exact ⟨hb, fun d hmem => hd _ (List.mem_map_of_mem hmem), hs⟩
    · rintro ⟨hb, hd, hs⟩; refine ⟨hb, fun x hx => ?_, hs⟩; rcases List.mem_map.mp hx with ⟨d, hmem, rfl⟩; exact hd d hmem
  · rw [all_eq_negated_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    rw [all_eq_negated_iff]
    constructor
    · rintro (hb | ⟨x, hx, hneg⟩ | hs)
      · exact Or.inl hb
      · rcases List.mem_map.mp hx with ⟨d, hmem, rfl⟩; exact Or.inr (Or.inl ⟨d, hmem, hneg⟩)
      · exact Or.inr (Or.inr hs)
    · rintro (hb | ⟨d, hmem, hneg⟩ | hs)
      · exact Or.inl hb
      · exact Or.inr (Or.inl ⟨_, List.mem_map_of_mem hmem, hneg⟩)
      · exact Or.inr (Or.inr hs)

/-- 第 18 条武装力量涉外军事安全行动的四项明列类型。 -/
@[legal_model, legal_non_action] inductive IntlMilitaryOperation where
  | unPeacekeeping
  | intlRescue
  | maritimeEscort
  | overseasInterestsProtection
  deriving DecidableEq, Repr

@[legal_model] def art18IntlMilitaryOps : LegalModel (List IntlMilitaryOperation) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 18 "1"
    "国家加强武装力量革命化、现代化、正规化建设，建设与保卫国家安全和发展利益需要相适应的武装力量；实施积极防御军事战略方针，防备和抵御侵略，制止武装颠覆和分裂；开展国际军事安全合作，实施联合国维和、国际救援、海上护航和维护国家海外利益的军事行动，维护国家主权、安全、领土完整、发展利益和世界和平。").literalModel
    "第 18 条明列四类国际军事安全行动并确立积极防御军事战略方针。"
    "不替代第 38 条中央军委统一指挥权限规则。"
    [.unPeacekeeping, .intlRescue, .maritimeEscort, .overseasInterestsProtection]

@[legal_model] def art18IntlMilitaryOpsMapping : EnumerationMapping art18IntlMilitaryOps :=
  art18IntlMilitaryOps.mapAtoms
    [("联合国维和", .unPeacekeeping),
     ("国际救援", .intlRescue),
     ("海上护航", .maritimeEscort),
     ("维护国家海外利益的军事行动", .overseasInterestsProtection)]

@[legal_model] structure MilitarySecurityFacts where
  armedForcesModernization : FactStatus
  activeDefenseStrategy : FactStatus
  intlOpAuthorized : IntlMilitaryOperation → FactStatus

@[legal_model] def art18MilitarySecurity : LegalModel (MilitarySecurityFacts → FactStatus × FactStatus) :=
  art18IntlMilitaryOps.withExpected
    (fun f =>
      let coreDefense := f.armedForcesModernization.and f.activeDefenseStrategy
      let anyIntlOp := art18IntlMilitaryOps.expected.foldr (fun op acc => (f.intlOpAuthorized op).or acc) .negated
      (coreDefense, anyIntlOp))
    (conclusion := "第一分量为武装力量建设与积极防御核心任务，第二分量为四类国际军事安全行动是否激活。")
    (scopeNote := "军事行动的指挥与决策权限另由宪法及第 35–38 条调整。")

theorem art18_military_security_iff (f : MilitarySecurityFacts) :
    ((art18MilitarySecurity.expected f).1 = .established ↔
      f.armedForcesModernization = .established ∧ f.activeDefenseStrategy = .established) ∧
    ((art18MilitarySecurity.expected f).1 = .negated ↔
      f.armedForcesModernization = .negated ∨ f.activeDefenseStrategy = .negated) ∧
    ((art18MilitarySecurity.expected f).2 = .established ↔
      f.intlOpAuthorized .unPeacekeeping = .established ∨
      f.intlOpAuthorized .intlRescue = .established ∨
      f.intlOpAuthorized .maritimeEscort = .established ∨
      f.intlOpAuthorized .overseasInterestsProtection = .established) ∧
    ((art18MilitarySecurity.expected f).2 = .negated ↔
      f.intlOpAuthorized .unPeacekeeping = .negated ∧
      f.intlOpAuthorized .intlRescue = .negated ∧
      f.intlOpAuthorized .maritimeEscort = .negated ∧
      f.intlOpAuthorized .overseasInterestsProtection = .negated) := by
  refine ⟨FactStatus.and_eq_established_iff _ _, and_eq_negated_iff _ _, ?_, ?_⟩
  · change (f.intlOpAuthorized .unPeacekeeping).or
        ((f.intlOpAuthorized .intlRescue).or
          ((f.intlOpAuthorized .maritimeEscort).or
            ((f.intlOpAuthorized .overseasInterestsProtection).or .negated))) = .established ↔ _
    simp only [or_eq_established_iff]; simp
  · change (f.intlOpAuthorized .unPeacekeeping).or
        ((f.intlOpAuthorized .intlRescue).or
          ((f.intlOpAuthorized .maritimeEscort).or
            ((f.intlOpAuthorized .overseasInterestsProtection).or .negated))) = .negated ↔ _
    simp only [FactStatus.or_eq_negated_iff]; simp

/-! ## 二、经济、金融、资源能源与粮食安全（第 19–22 条） -/

/-- 第 19 条保障的五类重大经济安全对象。 -/
@[legal_model, legal_non_action] inductive EconomicSecurityTarget where
  | vitalIndustriesAndKeyFields
  | keyIndustries
  | majorInfrastructure
  | majorConstructionProjects
  | otherMajorEconomicInterests
  deriving DecidableEq, Repr

@[legal_model] def art19EconomicTargets : LegalModel (List EconomicSecurityTarget) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 19 "1"
    "国家维护国家基本经济制度和社会主义市场经济秩序，健全预防和化解经济安全风险的制度机制，保障关系国民经济命脉的重要行业和关键领域、重点产业、重大基础设施和重大建设项目以及其他重大经济利益安全。").literalModel
    "第 19 条明列五类经济安全保障重点对象。"
    "“其他重大经济利益”为开放兜底项，须外部核定。"
    [.vitalIndustriesAndKeyFields, .keyIndustries, .majorInfrastructure,
     .majorConstructionProjects, .otherMajorEconomicInterests]

@[legal_model] def art19EconomicTargetsMapping : EnumerationMapping art19EconomicTargets :=
  art19EconomicTargets.mapAtoms
    [("关系国民经济命脉的重要行业和关键领域", .vitalIndustriesAndKeyFields),
     ("重点产业", .keyIndustries),
     ("重大基础设施", .majorInfrastructure),
     ("重大建设项目", .majorConstructionProjects),
     ("其他重大经济利益", .otherMajorEconomicInterests)]

@[legal_model] structure EconomicSecurityFacts where
  basicSystemAndMarketOrder : FactStatus
  riskPreventionMechanism : FactStatus
  targetSecured : EconomicSecurityTarget → FactStatus

@[legal_model] def art19EconomicSecurity : LegalModel (EconomicSecurityFacts → FactStatus) :=
  art19EconomicTargets.withExpected
    (fun f =>
      (f.basicSystemAndMarketOrder.and f.riskPreventionMechanism).and
        (FactStatus.all (art19EconomicTargets.expected.map f.targetSecured)))
    (conclusion := "经济安全保障须同时维护基本经济制度与市场秩序、健全风险防控机制并保障五类重点对象安全。")
    (scopeNote := "仅刻画第 19 条保障要件，具体外商投资安全审查另见第 59 条。")

theorem art19_economic_security_iff (f : EconomicSecurityFacts) :
    (art19EconomicSecurity.expected f = .established ↔
      f.basicSystemAndMarketOrder = .established ∧
      f.riskPreventionMechanism = .established ∧
      (∀ t ∈ art19EconomicTargets.expected, f.targetSecured t = .established)) ∧
    (art19EconomicSecurity.expected f = .negated ↔
      f.basicSystemAndMarketOrder = .negated ∨
      f.riskPreventionMechanism = .negated ∨
      (∃ t ∈ art19EconomicTargets.expected, f.targetSecured t = .negated)) := by
  change ((f.basicSystemAndMarketOrder.and f.riskPreventionMechanism).and
      (FactStatus.all (art19EconomicTargets.expected.map f.targetSecured)) = .established ↔ _) ∧
    ((f.basicSystemAndMarketOrder.and f.riskPreventionMechanism).and
      (FactStatus.all (art19EconomicTargets.expected.map f.targetSecured)) = .negated ↔ _)
  constructor
  · rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff]
    constructor
    · rintro ⟨⟨hb, hr⟩, ht⟩; exact ⟨hb, hr, fun t hmem => ht _ (List.mem_map_of_mem hmem)⟩
    · rintro ⟨hb, hr, ht⟩; refine ⟨⟨hb, hr⟩, fun x hx => ?_⟩; rcases List.mem_map.mp hx with ⟨t, hmem, rfl⟩; exact ht t hmem
  · rw [and_eq_negated_iff, and_eq_negated_iff, all_eq_negated_iff]
    constructor
    · rintro ((hb | hr) | ⟨x, hx, hneg⟩)
      · exact Or.inl hb
      · exact Or.inr (Or.inl hr)
      · rcases List.mem_map.mp hx with ⟨t, hmem, rfl⟩; exact Or.inr (Or.inr ⟨t, hmem, hneg⟩)
    · rintro (hb | hr | ⟨t, hmem, hneg⟩)
      · exact Or.inl (Or.inl hb)
      · exact Or.inl (Or.inr hr)
      · exact Or.inr ⟨_, List.mem_map_of_mem hmem, hneg⟩

@[legal_model] structure FinancialSecurityFacts where
  macroPrudentialAndRiskDisposal : FactStatus
  financialInfrastructureStrong : FactStatus
  systemicAndRegionalRiskContained : FactStatus
  externalFinancialShockDefended : FactStatus

@[legal_model] def art20FinancialSecurity : LegalModel (FinancialSecurityFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 20 "1"
    "国家健全金融宏观审慎管理和金融风险防范、处置机制，加强金融基础设施和基础能力建设，防范和化解系统性、区域性金融风险，防范和抵御外部金融风险的冲击。").literalModel
    "金融安全要求宏观审慎与处置机制、金融基础设施、境内系统性区域性风险防控及外部金融风险冲击抵御四项并举。"
    "仅刻画第 20 条四重要件，具体金融监管职权由人民银行法、银行业监督管理法等另定。"
    (fun f => FactStatus.all [f.macroPrudentialAndRiskDisposal, f.financialInfrastructureStrong,
      f.systemicAndRegionalRiskContained, f.externalFinancialShockDefended])

theorem art20_financial_security_iff (f : FinancialSecurityFacts) :
    (art20FinancialSecurity.expected f = .established ↔
      f.macroPrudentialAndRiskDisposal = .established ∧
      f.financialInfrastructureStrong = .established ∧
      f.systemicAndRegionalRiskContained = .established ∧
      f.externalFinancialShockDefended = .established) ∧
    (art20FinancialSecurity.expected f = .negated ↔
      f.macroPrudentialAndRiskDisposal = .negated ∨
      f.financialInfrastructureStrong = .negated ∨
      f.systemicAndRegionalRiskContained = .negated ∨
      f.externalFinancialShockDefended = .negated) := by
  change (FactStatus.all _ = .established ↔ _) ∧ (FactStatus.all _ = .negated ↔ _)
  exact ⟨by rw [FactStatus.all_eq_established_iff]; simp, by rw [all_eq_negated_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]⟩

@[legal_model] structure ResourceEnergyFacts where
  strategicDevControlled : FactStatus
  strategicReservesBuilt : FactStatus
  transportCorridorsProtected : FactStatus
  intlCooperationAndEmergencySupply : FactStatus

@[legal_model] def art21ResourceEnergySecurity : LegalModel (ResourceEnergyFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 21 "1"
    "国家合理利用和保护资源能源，有效管控战略资源能源的开发，加强战略资源能源储备，完善资源能源运输战略通道建设和安全保护措施，加强国际资源能源合作，全面提升应急保障能力，保障经济社会发展所需的资源能源持续、可靠和有效供给。").literalModel
    "资源能源安全要求开发管控、战略储备、战略运输通道安全保护及国际合作与应急保障供给四项齐备。"
    "仅刻画第 21 条法定要素，不替代能源法、矿产资源法具体许可程序。"
    (fun f => FactStatus.all [f.strategicDevControlled, f.strategicReservesBuilt,
      f.transportCorridorsProtected, f.intlCooperationAndEmergencySupply])

theorem art21_resource_energy_iff (f : ResourceEnergyFacts) :
    (art21ResourceEnergySecurity.expected f = .established ↔
      f.strategicDevControlled = .established ∧
      f.strategicReservesBuilt = .established ∧
      f.transportCorridorsProtected = .established ∧
      f.intlCooperationAndEmergencySupply = .established) ∧
    (art21ResourceEnergySecurity.expected f = .negated ↔
      f.strategicDevControlled = .negated ∨
      f.strategicReservesBuilt = .negated ∨
      f.transportCorridorsProtected = .negated ∨
      f.intlCooperationAndEmergencySupply = .negated) := by
  change (FactStatus.all _ = .established ↔ _) ∧ (FactStatus.all _ = .negated ↔ _)
  exact ⟨by rw [FactStatus.all_eq_established_iff]; simp, by rw [all_eq_negated_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]⟩

@[legal_model] structure FoodSecurityFacts where
  productionCapacityProtected : FactStatus
  reserveCirculationRegulation : FactStatus
  earlyWarningSystemBuilt : FactStatus
  supplyAndQualitySafe : FactStatus

@[legal_model] def art22FoodSecurity : LegalModel (FoodSecurityFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 22 "1"
    "国家健全粮食安全保障体系，保护和提高粮食综合生产能力，完善粮食储备制度、流通体系和市场调控机制，健全粮食安全预警制度，保障粮食供给和质量安全。").literalModel
    "粮食安全要求综合生产能力、储备流通调控机制、粮食安全预警及供给与质量安全并重。"
    "仅核对第 22 条四项保障要素，不替代粮食安全保障法具体责任分配。"
    (fun f => FactStatus.all [f.productionCapacityProtected, f.reserveCirculationRegulation,
      f.earlyWarningSystemBuilt, f.supplyAndQualitySafe])

theorem art22_food_security_iff (f : FoodSecurityFacts) :
    (art22FoodSecurity.expected f = .established ↔
      f.productionCapacityProtected = .established ∧
      f.reserveCirculationRegulation = .established ∧
      f.earlyWarningSystemBuilt = .established ∧
      f.supplyAndQualitySafe = .established) ∧
    (art22FoodSecurity.expected f = .negated ↔
      f.productionCapacityProtected = .negated ∨
      f.reserveCirculationRegulation = .negated ∨
      f.earlyWarningSystemBuilt = .negated ∨
      f.supplyAndQualitySafe = .negated) := by
  change (FactStatus.all _ = .established ↔ _) ∧ (FactStatus.all _ = .negated ↔ _)
  exact ⟨by rw [FactStatus.all_eq_established_iff]; simp, by rw [all_eq_negated_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]⟩

/-! ## 三、文化、科技与网络信息安全（第 23–25 条） -/

@[legal_model] structure CulturalSecurityFacts where
  advancedCultureAndHeritage : FactStatus
  coreSocialistValuesPracticed : FactStatus
  harmfulCultureResisted : FactStatus
  ideologicalLeadershipMaintained : FactStatus

@[legal_model] def art23CulturalSecurity : LegalModel (CulturalSecurityFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 23 "1"
    "国家坚持社会主义先进文化前进方向，继承和弘扬中华民族优秀传统文化，培育和践行社会主义核心价值观，防范和抵制不良文化的影响，掌握意识形态领域主导权，增强文化整体实力和竞争力。").literalModel
    "文化安全要求先进文化与优秀传统文化传承、核心价值观培育、不良文化抵制及意识形态主导权四项并举。"
    "仅刻画第 23 条任务要素，不构成出版或言论审查的单独处罚依据。"
    (fun f => FactStatus.all [f.advancedCultureAndHeritage, f.coreSocialistValuesPracticed,
      f.harmfulCultureResisted, f.ideologicalLeadershipMaintained])

theorem art23_cultural_security_iff (f : CulturalSecurityFacts) :
    (art23CulturalSecurity.expected f = .established ↔
      f.advancedCultureAndHeritage = .established ∧
      f.coreSocialistValuesPracticed = .established ∧
      f.harmfulCultureResisted = .established ∧
      f.ideologicalLeadershipMaintained = .established) ∧
    (art23CulturalSecurity.expected f = .negated ↔
      f.advancedCultureAndHeritage = .negated ∨
      f.coreSocialistValuesPracticed = .negated ∨
      f.harmfulCultureResisted = .negated ∨
      f.ideologicalLeadershipMaintained = .negated) := by
  change (FactStatus.all _ = .established ↔ _) ∧ (FactStatus.all _ = .negated ↔ _)
  exact ⟨by rw [FactStatus.all_eq_established_iff]; simp, by rw [all_eq_negated_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]⟩

@[legal_model] structure SciTechSecurityFacts where
  independentInnovationAndControllableCoreTech : FactStatus
  ipProtectionAndTechSecrecy : FactStatus
  majorTechAndEngineeringSecured : FactStatus

@[legal_model] def art24SciTechSecurity : LegalModel (SciTechSecurityFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 24 "1"
    "国家加强自主创新能力建设，加快发展自主可控的战略高新技术和重要领域核心关键技术，加强知识产权的运用、保护和科技保密能力建设，保障重大技术和工程的安全。").literalModel
    "科技安全要求自主可控核心关键技术、知识产权保护与科技保密及重大技术工程安全三者兼备。"
    "仅刻画第 24 条任务要素，不替代专利法、保守国家秘密法具体程序。"
    (fun f => FactStatus.all [f.independentInnovationAndControllableCoreTech,
      f.ipProtectionAndTechSecrecy, f.majorTechAndEngineeringSecured])

theorem art24_scitech_security_iff (f : SciTechSecurityFacts) :
    (art24SciTechSecurity.expected f = .established ↔
      f.independentInnovationAndControllableCoreTech = .established ∧
      f.ipProtectionAndTechSecrecy = .established ∧
      f.majorTechAndEngineeringSecured = .established) ∧
    (art24SciTechSecurity.expected f = .negated ↔
      f.independentInnovationAndControllableCoreTech = .negated ∨
      f.ipProtectionAndTechSecrecy = .negated ∨
      f.majorTechAndEngineeringSecured = .negated) := by
  change (FactStatus.all _ = .established ↔ _) ∧ (FactStatus.all _ = .negated ↔ _)
  exact ⟨by rw [FactStatus.all_eq_established_iff]; simp, by rw [all_eq_negated_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]⟩

/-- 第 25 条明列的四类网络违法犯罪行为。 -/
@[legal_model, legal_non_action] inductive CyberIllegalConduct where
  | cyberAttack
  | cyberIntrusion
  | cyberEspionage
  | disseminatingIllegalHarmfulInfo
  deriving DecidableEq, Repr

@[legal_model] def art25CyberThreats : LegalModel (List CyberIllegalConduct) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 25 "1"
    "国家建设网络与信息安全保障体系，提升网络与信息安全保护能力，加强网络和信息技术的创新研究和开发应用，实现网络和信息核心技术、关键基础设施和重要领域信息系统及数据的安全可控；加强网络管理，防范、制止和依法惩治网络攻击、网络入侵、网络窃密、散布违法有害信息等网络违法犯罪行为，维护国家网络空间主权、安全和发展利益。").literalModel
    "第 25 条明列四类须防范、制止和依法惩治的网络违法犯罪行为。"
    "包含开放“等”字兜底，具体构成要件另由网络安全法、数据安全法与刑法规定。"
    [.cyberAttack, .cyberIntrusion, .cyberEspionage, .disseminatingIllegalHarmfulInfo]

@[legal_model] def art25CyberThreatsMapping : EnumerationMapping art25CyberThreats :=
  art25CyberThreats.mapAtoms
    [("网络攻击", .cyberAttack),
     ("网络入侵", .cyberIntrusion),
     ("网络窃密", .cyberEspionage),
     ("散布违法有害信息", .disseminatingIllegalHarmfulInfo)]

@[legal_model] structure CyberSecurityFacts where
  coreTechCiiDataControllable : FactStatus
  threatDetected : CyberIllegalConduct → FactStatus

@[legal_model] def art25CyberSecurity : LegalModel (CyberSecurityFacts → FactStatus × FactStatus) :=
  art25CyberThreats.withExpected
    (fun f =>
      let anyThreat := art25CyberThreats.expected.foldr (fun c acc => (f.threatDetected c).or acc) .negated
      (f.coreTechCiiDataControllable, anyThreat))
    (conclusion := "第一分量为核心技术、关键基础设施及重要信息系统与数据安全可控状态；第二分量为出现四类明列网络违法犯罪行为之一时触发防范、制止与依法惩治任务。")
    (scopeNote := "仅刻画第 25 条双维度结构，不替代网络安全审查具体流程。")

theorem art25_cyber_security_iff (f : CyberSecurityFacts) :
    (art25CyberSecurity.expected f).1 = f.coreTechCiiDataControllable ∧
    ((art25CyberSecurity.expected f).2 = .established ↔
      f.threatDetected .cyberAttack = .established ∨
      f.threatDetected .cyberIntrusion = .established ∨
      f.threatDetected .cyberEspionage = .established ∨
      f.threatDetected .disseminatingIllegalHarmfulInfo = .established) ∧
    ((art25CyberSecurity.expected f).2 = .negated ↔
      f.threatDetected .cyberAttack = .negated ∧
      f.threatDetected .cyberIntrusion = .negated ∧
      f.threatDetected .cyberEspionage = .negated ∧
      f.threatDetected .disseminatingIllegalHarmfulInfo = .negated) := by
  refine ⟨rfl, ?_, ?_⟩
  · change (f.threatDetected .cyberAttack).or
      ((f.threatDetected .cyberIntrusion).or
        ((f.threatDetected .cyberEspionage).or
          ((f.threatDetected .disseminatingIllegalHarmfulInfo).or .negated))) = .established ↔ _
    simp only [or_eq_established_iff]; simp
  · change (f.threatDetected .cyberAttack).or
      ((f.threatDetected .cyberIntrusion).or
        ((f.threatDetected .cyberEspionage).or
          ((f.threatDetected .disseminatingIllegalHarmfulInfo).or .negated))) = .negated ↔ _
    simp only [FactStatus.or_eq_negated_iff]; simp

/-! ## 四、民族、宗教与邪教、反恐、社会公共安全与生态安全（第 26–30 条） -/

@[legal_model] structure EthnicSecurityFacts where
  regionalAutonomyAndEqualityUpheld : FactStatus
  ethnicSeparatismPresent : FactStatus

@[legal_model] def art26EthnicSecurity : LegalModel (EthnicSecurityFacts → FactStatus × FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 26 "1"
    "国家坚持和完善民族区域自治制度，巩固和发展平等团结互助和谐的社会主义民族关系。坚持各民族一律平等，加强民族交往、交流、交融，防范、制止和依法惩治民族分裂活动，维护国家统一、民族团结和社会和谐，实现各民族共同团结奋斗、共同繁荣发展。").literalModel
    "第一分量为民族区域自治与各民族一律平等保障；第二分量为出现民族分裂活动时触发防范、制止与依法惩治任务。"
    "民族区域自治具体权限另由民族区域自治法调整。"
    (fun f => (f.regionalAutonomyAndEqualityUpheld, f.ethnicSeparatismPresent))

theorem art26_ethnic_security_iff (f : EthnicSecurityFacts) :
    (art26EthnicSecurity.expected f).1 = f.regionalAutonomyAndEqualityUpheld ∧
    (art26EthnicSecurity.expected f).2 = f.ethnicSeparatismPresent := ⟨rfl, rfl⟩

/-- 第 27 条宗教信仰自由保护、反对境外干涉、惩治利用宗教违法犯罪、依法取缔邪教组织及惩治邪教违法犯罪活动的分离判定输入。 -/
@[legal_model] structure ReligionAndCultFacts where
  isNormalReligiousActivity : FactStatus
  independentSelfManaged : FactStatus
  usesReligionForNsCrime : FactStatus
  foreignInterferenceInDomesticReligion : FactStatus
  isCultOrganization : FactStatus
  isCultIllegalOrCriminalActivity : FactStatus

@[legal_model] structure Art27Outcome where
  normalReligiousActivityProtected : FactStatus
  opposeForeignInterferenceTriggered : FactStatus
  preventAndPunishReligiousCrimeTriggered : FactStatus
  banCultOrganizationTriggered : FactStatus
  preventAndPunishCultCrimeTriggered : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art27ReligionAndCults : LegalModel (ReligionAndCultFacts → Art27Outcome) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 27 "1"
    "国家依法保护公民宗教信仰自由和正常宗教活动，坚持宗教独立自主自办的原则，防范、制止和依法惩治利用宗教名义进行危害国家安全的违法犯罪活动，反对境外势力干涉境内宗教事务，维护正常宗教活动秩序。").literalModel
    "将第 27 条五项规范后果严格按对象分列：`normalReligiousActivityProtected` 仅要求属正常宗教活动、坚持独立自主自办且排除利用宗教危害国家安全、邪教组织与邪教违法犯罪活动（外部境外干涉企图本身不取消正常自主宗教活动受保护地位）；其余四项分别独立对应反对境外干涉、防范制止惩治利用宗教危害国家安全违法犯罪、依法取缔邪教组织（仅取决于 `isCultOrganization`），以及防范制止并依法惩治邪教违法犯罪活动（仅取决于 `isCultIllegalOrCriminalActivity`）。"
    "参照《宗教事务条例》第 4、62 条，正常、自主的宗教活动遭到境外干扰而未被控制、组织者抵制干扰且未涉犯罪或邪教时，仍继续受保护并同步触发反干涉响应；第 27 条第 2 款分别规范“依法取缔邪教组织”与“防范、制止和依法惩治邪教违法犯罪活动”，仅查明个人邪教违法犯罪活动而组织事实尚待核定或已否定时，不得直接认定取缔组织。"
    (fun f =>
      { normalReligiousActivityProtected :=
          FactStatus.all [f.isNormalReligiousActivity, f.independentSelfManaged,
            f.usesReligionForNsCrime.not, f.isCultOrganization.not,
            f.isCultIllegalOrCriminalActivity.not]
        opposeForeignInterferenceTriggered := f.foreignInterferenceInDomesticReligion
        preventAndPunishReligiousCrimeTriggered := f.usesReligionForNsCrime
        banCultOrganizationTriggered := f.isCultOrganization
        preventAndPunishCultCrimeTriggered := f.isCultIllegalOrCriminalActivity })
    (supporting := [.related (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 27 "2"
      "国家依法取缔邪教组织，防范、制止和依法惩治邪教违法犯罪活动。")
      "第 27 条第 2 款分别明确依法取缔邪教组织，以及防范、制止和依法惩治邪教违法犯罪活动。"])

theorem art27_normal_religion_protected_and_cult_outlawed (f : ReligionAndCultFacts) :
    ((art27ReligionAndCults.expected f).normalReligiousActivityProtected = .established ↔
      f.isNormalReligiousActivity = .established ∧
      f.independentSelfManaged = .established ∧
      f.usesReligionForNsCrime = .negated ∧
      f.isCultOrganization = .negated ∧
      f.isCultIllegalOrCriminalActivity = .negated) ∧
    ((art27ReligionAndCults.expected f).normalReligiousActivityProtected = .negated ↔
      f.isNormalReligiousActivity = .negated ∨
      f.independentSelfManaged = .negated ∨
      f.usesReligionForNsCrime = .established ∨
      f.isCultOrganization = .established ∨
      f.isCultIllegalOrCriminalActivity = .established) ∧
    (art27ReligionAndCults.expected f).opposeForeignInterferenceTriggered = f.foreignInterferenceInDomesticReligion ∧
    (art27ReligionAndCults.expected f).preventAndPunishReligiousCrimeTriggered = f.usesReligionForNsCrime ∧
    (art27ReligionAndCults.expected f).banCultOrganizationTriggered = f.isCultOrganization ∧
    (art27ReligionAndCults.expected f).preventAndPunishCultCrimeTriggered = f.isCultIllegalOrCriminalActivity := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl⟩
  · change FactStatus.all [f.isNormalReligiousActivity, f.independentSelfManaged,
        f.usesReligionForNsCrime.not, f.isCultOrganization.not,
        f.isCultIllegalOrCriminalActivity.not] = .established ↔ _
    rw [FactStatus.all_eq_established_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      not_eq_established_iff]
  · change FactStatus.all [f.isNormalReligiousActivity, f.independentSelfManaged,
        f.usesReligionForNsCrime.not, f.isCultOrganization.not,
        f.isCultIllegalOrCriminalActivity.not] = .negated ↔ _
    rw [all_eq_negated_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      not_eq_negated_iff]

/-- 第 27 条第 1 款正常宗教受保护不受境外干涉取消定理：
在正常性、独立自主自办成立且无利用宗教犯罪、邪教组织及邪教违法犯罪活动前提下，无论是否存在境外干涉企图或干涉尚待核定，正常宗教活动仍持续受保护，同时反干涉响应独立反映境外干涉状态。 -/
theorem art27_foreign_interference_does_not_cancel_normal_protection (fi : FactStatus) :
    (art27ReligionAndCults.expected ⟨.established, .established, .negated, fi, .negated, .negated⟩).normalReligiousActivityProtected = .established ∧
    (art27ReligionAndCults.expected ⟨.established, .established, .negated, fi, .negated, .negated⟩).opposeForeignInterferenceTriggered = fi := by
  exact ⟨rfl, rfl⟩

/-- 第 27 条第 2 款邪教组织取缔与邪教违法犯罪活动惩治分离对照定理：
固定前四项为否且已查明邪教违法犯罪活动（`.established`）时，仅当组织事实已确立才触发取缔组织；组织事实尚待核定或已否定时，取缔组织分别保持待核或否定，不因违法活动成立而被直接触发，同时活动惩治独立触发。 -/
theorem art27_cult_activity_separated_from_org_ban :
    (art27ReligionAndCults.expected ⟨.negated, .negated, .negated, .negated, .established, .established⟩).banCultOrganizationTriggered = .established ∧
    (art27ReligionAndCults.expected ⟨.negated, .negated, .negated, .negated, .established, .established⟩).preventAndPunishCultCrimeTriggered = .established ∧
    (art27ReligionAndCults.expected ⟨.negated, .negated, .negated, .negated, .undetermined, .established⟩).banCultOrganizationTriggered = .undetermined ∧
    (art27ReligionAndCults.expected ⟨.negated, .negated, .negated, .negated, .undetermined, .established⟩).preventAndPunishCultCrimeTriggered = .established ∧
    (art27ReligionAndCults.expected ⟨.negated, .negated, .negated, .negated, .negated, .established⟩).banCultOrganizationTriggered = .negated ∧
    (art27ReligionAndCults.expected ⟨.negated, .negated, .negated, .negated, .negated, .established⟩).preventAndPunishCultCrimeTriggered = .established := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 第 28 条反恐怖主义依法开展的五项明列工作。 -/
@[legal_model, legal_non_action] inductive CounterTerrorWork where
  | intelligence
  | investigation
  | prevention
  | response
  | financialSupervision
  deriving DecidableEq, Repr

@[legal_model] def art28CounterTerrorWorks : LegalModel (List CounterTerrorWork) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 28 "1"
    "国家反对一切形式的恐怖主义和极端主义，加强防范和处置恐怖主义的能力建设，依法开展情报、调查、防范、处置以及资金监管等工作，依法取缔恐怖活动组织和严厉惩治暴力恐怖活动。").literalModel
    "第 28 条明列依法开展反恐的五项工作内容。"
    "具体恐怖活动组织认定与处罚程序另由反恐怖主义法与刑法规定。"
    [.intelligence, .investigation, .prevention, .response, .financialSupervision]

@[legal_model] def art28CounterTerrorWorksMapping : EnumerationMapping art28CounterTerrorWorks :=
  art28CounterTerrorWorks.mapAtoms
    [("情报", .intelligence),
     ("调查", .investigation),
     ("防范", .prevention),
     ("处置", .response),
     ("资金监管", .financialSupervision)]

@[legal_model] structure CounterTerrorFacts where
  capacityBuildingCarriedOut : FactStatus
  workAuthorized : CounterTerrorWork → FactStatus
  extremismPresent : FactStatus
  terroristOrganizationIdentified : FactStatus
  violentTerroristActivityOccurred : FactStatus

@[legal_model] structure Art28Outcome where
  capacityBuildingCompliant : FactStatus
  allFiveWorksAuthorized : FactStatus
  extremismOppositionTriggered : FactStatus
  banTerroristOrgDutyTriggered : FactStatus
  punishViolentTerrorismDutyTriggered : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art28CounterTerrorism : LegalModel (CounterTerrorFacts → Art28Outcome) :=
  art28CounterTerrorWorks.withExpected
    (fun f =>
      { capacityBuildingCompliant := f.capacityBuildingCarriedOut
        allFiveWorksAuthorized := FactStatus.all (art28CounterTerrorWorks.expected.map f.workAuthorized)
        extremismOppositionTriggered := f.extremismPresent
        banTerroristOrgDutyTriggered := f.terroristOrganizationIdentified
        punishViolentTerrorismDutyTriggered := f.violentTerroristActivityOccurred })
    (conclusion := "将第 28 条五项并列义务彻底分离：常态反恐能力建设、五类依法反恐工作机制完备性、反对极端主义、依法取缔已认定恐怖活动组织、严厉惩治暴力恐怖活动各自独立判定，五类工作授权不构成取缔组织或惩治暴恐的前置条件，仅有极端主义风险亦不自动推出存在可取缔恐怖活动组织。")
    (scopeNote := "仅刻画第 28 条并列义务的独立边界，不以缺乏某项工作授权取消取缔组织或惩治暴恐义务。")

theorem art28_counter_terrorism_iff (f : CounterTerrorFacts) :
    (art28CounterTerrorism.expected f).capacityBuildingCompliant = f.capacityBuildingCarriedOut ∧
    ((art28CounterTerrorism.expected f).allFiveWorksAuthorized = .established ↔
      ∀ w ∈ art28CounterTerrorWorks.expected, f.workAuthorized w = .established) ∧
    ((art28CounterTerrorism.expected f).allFiveWorksAuthorized = .negated ↔
      ∃ w ∈ art28CounterTerrorWorks.expected, f.workAuthorized w = .negated) ∧
    (art28CounterTerrorism.expected f).extremismOppositionTriggered = f.extremismPresent ∧
    (art28CounterTerrorism.expected f).banTerroristOrgDutyTriggered = f.terroristOrganizationIdentified ∧
    (art28CounterTerrorism.expected f).punishViolentTerrorismDutyTriggered = f.violentTerroristActivityOccurred := by
  refine ⟨rfl, ?_, ?_, rfl, rfl, rfl⟩
  · change FactStatus.all (art28CounterTerrorWorks.expected.map f.workAuthorized) = .established ↔ _
    rw [FactStatus.all_eq_established_iff]
    constructor
    · exact fun h w hmem => h _ (List.mem_map_of_mem hmem)
    · intro h x hx; rcases List.mem_map.mp hx with ⟨w, hmem, rfl⟩; exact h w hmem
  · change FactStatus.all (art28CounterTerrorWorks.expected.map f.workAuthorized) = .negated ↔ _
    rw [all_eq_negated_iff]
    constructor
    · rintro ⟨x, hx, hneg⟩; rcases List.mem_map.mp hx with ⟨w, hmem, rfl⟩; exact ⟨w, hmem, hneg⟩
    · rintro ⟨w, hmem, hneg⟩; exact ⟨_, List.mem_map_of_mem hmem, hneg⟩

/-- 第 28 条取缔组织及惩治暴恐与五类工作授权独立定理：
（1）对已认定恐怖活动组织，即使五类反恐工作全部未获授权（或任一项未授权/未明），依法取缔义务仍为 `.established`；
（2）仅有极端主义风险且五类工作齐备、尚无恐怖活动组织与暴恐活动时，取缔组织与惩治暴恐输出均为 `.negated`。 -/
theorem art28_ban_and_punishment_independent_of_five_works (wAuth : CounterTerrorWork → FactStatus) :
    (art28CounterTerrorism.expected ⟨.established, wAuth, .negated, .established, .negated⟩).banTerroristOrgDutyTriggered = .established ∧
    (art28CounterTerrorism.expected ⟨.established, fun _ => .negated, .negated, .established, .established⟩).banTerroristOrgDutyTriggered = .established ∧
    (art28CounterTerrorism.expected ⟨.established, fun _ => .negated, .negated, .established, .established⟩).punishViolentTerrorismDutyTriggered = .established ∧
    (art28CounterTerrorism.expected ⟨.established, fun _ => .established, .established, .negated, .negated⟩).banTerroristOrgDutyTriggered = .negated ∧
    (art28CounterTerrorism.expected ⟨.established, fun _ => .established, .established, .negated, .negated⟩).punishViolentTerrorismDutyTriggered = .negated :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

@[legal_model] structure SocialPublicSafetyFacts where
  disputeResolutionMechanism : FactStatus
  publicHealthEmergency : FactStatus
  socialSecurityEmergency : FactStatus
  affectsNsAndStability : FactStatus

@[legal_model] def art29SocialPublicSafety : LegalModel (SocialPublicSafetyFacts → FactStatus × FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 29 "1"
    "国家健全有效预防和化解社会矛盾的体制机制，健全公共安全体系，积极预防、减少和化解社会矛盾，妥善处置公共卫生、社会安全等影响国家安全和社会稳定的突发事件，促进社会和谐，维护公共安全和社会安定。").literalModel
    "第一分量为社会矛盾预防化解体制完备性；第二分量为公共卫生或社会安全突发事件且影响国家安全和社会稳定时触发妥善处置义务。"
    "具体突发事件分级与应急措施另由突发事件应对法及传染病防治法调整。"
    (fun f =>
      (f.disputeResolutionMechanism,
       (f.publicHealthEmergency.or f.socialSecurityEmergency).and f.affectsNsAndStability))

theorem art29_social_public_safety_iff (f : SocialPublicSafetyFacts) :
    (art29SocialPublicSafety.expected f).1 = f.disputeResolutionMechanism ∧
    ((art29SocialPublicSafety.expected f).2 = .established ↔
      (f.publicHealthEmergency = .established ∨ f.socialSecurityEmergency = .established) ∧
      f.affectsNsAndStability = .established) ∧
    ((art29SocialPublicSafety.expected f).2 = .negated ↔
      (f.publicHealthEmergency = .negated ∧ f.socialSecurityEmergency = .negated) ∨
      f.affectsNsAndStability = .negated) := by
  refine ⟨rfl, ?_, ?_⟩
  · change ((f.publicHealthEmergency.or f.socialSecurityEmergency).and f.affectsNsAndStability) = .established ↔ _
    rw [FactStatus.and_eq_established_iff, or_eq_established_iff]
  · change ((f.publicHealthEmergency.or f.socialSecurityEmergency).and f.affectsNsAndStability) = .negated ↔ _
    rw [and_eq_negated_iff, FactStatus.or_eq_negated_iff]

/-- 第 30 条明列保护的三类基础自然环境要素。 -/
@[legal_model, legal_non_action] inductive NaturalEnvElement where
  | atmosphere
  | water
  | soil
  deriving DecidableEq, Repr

@[legal_model] def art30EnvElements : LegalModel (List NaturalEnvElement) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 30 "1"
    "国家完善生态环境保护制度体系，加大生态建设和环境保护力度，划定生态保护红线，强化生态风险的预警和防控，妥善处置突发环境事件，保障人民赖以生存发展的大气、水、土壤等自然环境和条件不受威胁和破坏，促进人与自然和谐发展。").literalModel
    "第 30 条明列生态安全重点保障的大气、水、土壤三类自然环境要素。"
    "含“等”字开放列举，具体排污与红线划定标准另见环境保护法。"
    [.atmosphere, .water, .soil]

@[legal_model] def art30EnvElementsMapping : EnumerationMapping art30EnvElements :=
  art30EnvElements.mapAtoms
    [("大气", .atmosphere),
     ("水", .water),
     ("土壤", .soil)]

@[legal_model] structure EcologicalSecurityFacts where
  ecologicalRedLineDrawn : FactStatus
  riskWarningAndEmergencyControl : FactStatus
  elementProtected : NaturalEnvElement → FactStatus

@[legal_model] def art30EcologicalSecurity : LegalModel (EcologicalSecurityFacts → FactStatus) :=
  art30EnvElements.withExpected
    (fun f =>
      (f.ecologicalRedLineDrawn.and f.riskWarningAndEmergencyControl).and
        (FactStatus.all (art30EnvElements.expected.map f.elementProtected)))
    (conclusion := "生态安全任务须同时划定生态保护红线、强化风险预警防控与应急处置，并保障大气、水、土壤不受威胁和破坏。")
    (scopeNote := "仅刻画第 30 条任务框架。")

theorem art30_ecological_security_iff (f : EcologicalSecurityFacts) :
    (art30EcologicalSecurity.expected f = .established ↔
      f.ecologicalRedLineDrawn = .established ∧
      f.riskWarningAndEmergencyControl = .established ∧
      (∀ e ∈ art30EnvElements.expected, f.elementProtected e = .established)) ∧
    (art30EcologicalSecurity.expected f = .negated ↔
      f.ecologicalRedLineDrawn = .negated ∨
      f.riskWarningAndEmergencyControl = .negated ∨
      (∃ e ∈ art30EnvElements.expected, f.elementProtected e = .negated)) := by
  change ((f.ecologicalRedLineDrawn.and f.riskWarningAndEmergencyControl).and
      (FactStatus.all (art30EnvElements.expected.map f.elementProtected)) = .established ↔ _) ∧
    ((f.ecologicalRedLineDrawn.and f.riskWarningAndEmergencyControl).and
      (FactStatus.all (art30EnvElements.expected.map f.elementProtected)) = .negated ↔ _)
  constructor
  · rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff]
    constructor
    · rintro ⟨⟨hr, hw⟩, he⟩; exact ⟨hr, hw, fun e hmem => he _ (List.mem_map_of_mem hmem)⟩
    · rintro ⟨hr, hw, he⟩; refine ⟨⟨hr, hw⟩, fun x hx => ?_⟩; rcases List.mem_map.mp hx with ⟨e, hmem, rfl⟩; exact he e hmem
  · rw [and_eq_negated_iff, and_eq_negated_iff, all_eq_negated_iff]
    constructor
    · rintro ((hr | hw) | ⟨x, hx, hneg⟩)
      · exact Or.inl hr
      · exact Or.inr (Or.inl hw)
      · rcases List.mem_map.mp hx with ⟨e, hmem, rfl⟩; exact Or.inr (Or.inr ⟨e, hmem, hneg⟩)
    · rintro (hr | hw | ⟨e, hmem, hneg⟩)
      · exact Or.inl (Or.inl hr)
      · exact Or.inl (Or.inr hw)
      · exact Or.inr ⟨_, List.mem_map_of_mem hmem, hneg⟩

/-! ## 五、核安全、新疆域安全、海外利益保护与动态完善（第 31–34 条） -/

/-- 第 31 条实行安全管理、监管与保护的四类核对象。 -/
@[legal_model, legal_non_action] inductive NuclearRegulatedObject where
  | nuclearFacility
  | nuclearMaterial
  | nuclearActivity
  | nuclearWasteDisposal
  deriving DecidableEq, Repr

@[legal_model] def art31NuclearObjects : LegalModel (List NuclearRegulatedObject) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 31 "1"
    "国家坚持和平利用核能和核技术，加强国际合作，防止核扩散，完善防扩散机制，加强对核设施、核材料、核活动和核废料处置的安全管理、监管和保护，加强核事故应急体系和应急能力建设，防止、控制和消除核事故对公民生命健康和生态环境的危害，不断增强有效应对和防范核威胁、核攻击的能力。").literalModel
    "第 31 条明列四类核安全监管保护对象。"
    "具体核设施许可与辐射监管标准另见核安全法。"
    [.nuclearFacility, .nuclearMaterial, .nuclearActivity, .nuclearWasteDisposal]

@[legal_model] def art31NuclearObjectsMapping : EnumerationMapping art31NuclearObjects :=
  art31NuclearObjects.mapAtoms
    [("核设施", .nuclearFacility),
     ("核材料", .nuclearMaterial),
     ("核活动", .nuclearActivity),
     ("核废料处置", .nuclearWasteDisposal)]

@[legal_model] structure NuclearSecurityFacts where
  peacefulUseAndNonProliferation : FactStatus
  objectRegulated : NuclearRegulatedObject → FactStatus
  emergencyAndThreatDefense : FactStatus

@[legal_model] def art31NuclearSecurity : LegalModel (NuclearSecurityFacts → FactStatus) :=
  art31NuclearObjects.withExpected
    (fun f =>
      (f.peacefulUseAndNonProliferation.and f.emergencyAndThreatDefense).and
        (FactStatus.all (art31NuclearObjects.expected.map f.objectRegulated)))
    (conclusion := "核安全要求和平利用与防扩散、全部四类核对象安全监管保护以及核事故应急与核威胁防范能力同时具备。")
    (scopeNote := "仅刻画第 31 条核安全要素结构。")

theorem art31_nuclear_security_iff (f : NuclearSecurityFacts) :
    (art31NuclearSecurity.expected f = .established ↔
      f.peacefulUseAndNonProliferation = .established ∧
      f.emergencyAndThreatDefense = .established ∧
      (∀ o ∈ art31NuclearObjects.expected, f.objectRegulated o = .established)) ∧
    (art31NuclearSecurity.expected f = .negated ↔
      f.peacefulUseAndNonProliferation = .negated ∨
      f.emergencyAndThreatDefense = .negated ∨
      (∃ o ∈ art31NuclearObjects.expected, f.objectRegulated o = .negated)) := by
  change ((f.peacefulUseAndNonProliferation.and f.emergencyAndThreatDefense).and
      (FactStatus.all (art31NuclearObjects.expected.map f.objectRegulated)) = .established ↔ _) ∧
    ((f.peacefulUseAndNonProliferation.and f.emergencyAndThreatDefense).and
      (FactStatus.all (art31NuclearObjects.expected.map f.objectRegulated)) = .negated ↔ _)
  constructor
  · rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff]
    constructor
    · rintro ⟨⟨hp, he⟩, ho⟩; exact ⟨hp, he, fun o hmem => ho _ (List.mem_map_of_mem hmem)⟩
    · rintro ⟨hp, he, ho⟩; refine ⟨⟨hp, he⟩, fun x hx => ?_⟩; rcases List.mem_map.mp hx with ⟨o, hmem, rfl⟩; exact ho o hmem
  · rw [and_eq_negated_iff, and_eq_negated_iff, all_eq_negated_iff]
    constructor
    · rintro ((hp | he) | ⟨x, hx, hneg⟩)
      · exact Or.inl hp
      · exact Or.inr (Or.inl he)
      · rcases List.mem_map.mp hx with ⟨o, hmem, rfl⟩; exact Or.inr (Or.inr ⟨o, hmem, hneg⟩)
    · rintro (hp | he | ⟨o, hmem, hneg⟩)
      · exact Or.inl (Or.inl hp)
      · exact Or.inl (Or.inr he)
      · exact Or.inr ⟨_, List.mem_map_of_mem hmem, hneg⟩

/-- 第 32 条新疆域安全明列的三类国际公共空间。 -/
@[legal_model, legal_non_action] inductive StrategicFrontierDomain where
  | outerSpace
  | internationalSeabedArea
  | polarRegions
  deriving DecidableEq, Repr

@[legal_model] def art32FrontierDomains : LegalModel (List StrategicFrontierDomain) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 32 "1"
    "国家坚持和平探索和利用外层空间、国际海底区域和极地，增强安全进出、科学考察、开发利用的能力，加强国际合作，维护我国在外层空间、国际海底区域和极地的活动、资产和其他利益的安全。").literalModel
    "第 32 条明列外层空间、国际海底区域与极地三类战略新疆域。"
    "须与相关国际公约（外层空间条约、联合国海洋法公约等）并存适用。"
    [.outerSpace, .internationalSeabedArea, .polarRegions]

@[legal_model] def art32FrontierDomainsMapping : EnumerationMapping art32FrontierDomains :=
  art32FrontierDomains.mapAtoms
    [("外层空间", .outerSpace),
     ("国际海底区域", .internationalSeabedArea),
     ("极地", .polarRegions)]

@[legal_model] structure FrontierSecurityFacts where
  peacefulExploration : FactStatus
  domainCapabilityAndInterestProtected : StrategicFrontierDomain → FactStatus

@[legal_model] def art32FrontierSecurity : LegalModel (FrontierSecurityFacts → FactStatus) :=
  art32FrontierDomains.withExpected
    (fun f =>
      f.peacefulExploration.and
        (FactStatus.all (art32FrontierDomains.expected.map f.domainCapabilityAndInterestProtected)))
    (conclusion := "新疆域安全须坚持和平探索利用并在外层空间、国际海底区域与极地全面维护活动、资产与其他利益安全。")
    (scopeNote := "仅刻画第 32 条三疆域并列要件。")

theorem art32_frontier_security_iff (f : FrontierSecurityFacts) :
    (art32FrontierSecurity.expected f = .established ↔
      f.peacefulExploration = .established ∧
      (∀ d ∈ art32FrontierDomains.expected, f.domainCapabilityAndInterestProtected d = .established)) ∧
    (art32FrontierSecurity.expected f = .negated ↔
      f.peacefulExploration = .negated ∨
      (∃ d ∈ art32FrontierDomains.expected, f.domainCapabilityAndInterestProtected d = .negated)) := by
  change (f.peacefulExploration.and
      (FactStatus.all (art32FrontierDomains.expected.map f.domainCapabilityAndInterestProtected)) = .established ↔ _) ∧
    (f.peacefulExploration.and
      (FactStatus.all (art32FrontierDomains.expected.map f.domainCapabilityAndInterestProtected)) = .negated ↔ _)
  constructor
  · rw [FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff]
    constructor
    · rintro ⟨hp, hd⟩; exact ⟨hp, fun d hmem => hd _ (List.mem_map_of_mem hmem)⟩
    · rintro ⟨hp, hd⟩; refine ⟨hp, fun x hx => ?_⟩; rcases List.mem_map.mp hx with ⟨d, hmem, rfl⟩; exact hd d hmem
  · rw [and_eq_negated_iff, all_eq_negated_iff]
    constructor
    · rintro (hp | ⟨x, hx, hneg⟩)
      · exact Or.inl hp
      · rcases List.mem_map.mp hx with ⟨d, hmem, rfl⟩; exact Or.inr ⟨d, hmem, hneg⟩
    · rintro (hp | ⟨d, hmem, hneg⟩)
      · exact Or.inl hp
      · exact Or.inr ⟨_, List.mem_map_of_mem hmem, hneg⟩

/-- 第 33 条海外保护对象类别。 -/
@[legal_model, legal_non_action] inductive OverseasProtectedTarget where
  | chineseCitizen
  | chineseOrganization
  | chineseInstitution
  | nationalOverseasInterests
  deriving DecidableEq, Repr

@[legal_model] def art33OverseasTargets : LegalModel (List OverseasProtectedTarget) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 33 "1"
    "国家依法采取必要措施，保护海外中国公民、组织和机构的安全和正当权益，保护国家的海外利益不受威胁和侵害。").literalModel
    "第 33 条明列四类海外安全保护对象。"
    "须在“依法采取必要措施”框架下实施，不替代领事保护与协助条例具体程序。"
    [.chineseCitizen, .chineseOrganization, .chineseInstitution, .nationalOverseasInterests]

@[legal_model] def art33OverseasTargetsMapping : EnumerationMapping art33OverseasTargets :=
  art33OverseasTargets.mapAtoms
    [("海外中国公民", .chineseCitizen),
     ("组织", .chineseOrganization),
     ("机构", .chineseInstitution),
     ("国家的海外利益", .nationalOverseasInterests)]

@[legal_model] structure OverseasProtectionFacts where
  target : Option OverseasProtectedTarget
  threatenedOrInfringed : FactStatus
  measuresLawfulAndNecessary : FactStatus

@[legal_model] structure Art33Outcome where
  preventiveProtectionBasis : FactStatus
  emergencyResponseBasis : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art33OverseasProtection : LegalModel (OverseasProtectionFacts → Art33Outcome) :=
  art33OverseasTargets.withExpected
    (fun f =>
      match f.target with
      | none => ⟨.undetermined, .undetermined⟩
      | some t =>
        let listed := FactStatus.ofBool (art33OverseasTargets.expected.contains t)
        { preventiveProtectionBasis := listed.and f.measuresLawfulAndNecessary
          emergencyResponseBasis := FactStatus.all [listed, f.threatenedOrInfringed, f.measuresLawfulAndNecessary] })
    (conclusion := "区分第 33 条预防性保护（`preventiveProtectionBasis`，对象明确且措施依法必要时即成立，不以已发生具体威胁侵害为前提）与遇险应急响应（`emergencyResponseBasis`，另以存在现实威胁或侵害为要件）；措施不合法或不必要时两项均为否定。")
    (scopeNote := "参照《领事保护与协助条例》第 3、18 条（2023-09-01 施行），日常海外安全预防指导不以针对个别对象的现实威胁为前提；不替代驻在国主权与国际法领事规则。")

theorem art33_overseas_protection_iff (t : OverseasProtectedTarget) (th m : FactStatus) :
    ((art33OverseasProtection.expected ⟨some t, th, m⟩).preventiveProtectionBasis = m) ∧
    ((art33OverseasProtection.expected ⟨some t, th, m⟩).emergencyResponseBasis = .established ↔
      th = .established ∧ m = .established) ∧
    ((art33OverseasProtection.expected ⟨some t, th, m⟩).emergencyResponseBasis = .negated ↔
      th = .negated ∨ m = .negated) ∧
    art33OverseasProtection.expected ⟨none, th, m⟩ = ⟨.undetermined, .undetermined⟩ := by
  have hmem : art33OverseasTargets.expected.contains t = true := by cases t <;> decide
  refine ⟨?_, ?_, ?_, rfl⟩
  · change (FactStatus.ofBool (art33OverseasTargets.expected.contains t)).and m = m
    rw [hmem]
    exact FactStatus.established_and m
  · change FactStatus.all [FactStatus.ofBool (art33OverseasTargets.expected.contains t), th, m] = .established ↔ _
    rw [hmem, FactStatus.all_eq_established_iff]; simp [FactStatus.ofBool]
  · change FactStatus.all [FactStatus.ofBool (art33OverseasTargets.expected.contains t), th, m] = .negated ↔ _
    rw [hmem, all_eq_negated_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, FactStatus.ofBool, reduceCtorEq, false_or]

/-- 第 33 条预防与应急对照回归定理：
海外中国公民尚无具体威胁时，依法必要的日常安全指导仍享有预防性保护依据（`.established`），仅应急响应为 `.negated`；
若措施不合法或不必要，则预防与应急两项均为 `.negated`。 -/
theorem art33_preventive_without_threat_and_unlawful_barred :
    art33OverseasProtection.expected ⟨some .chineseCitizen, .negated, .established⟩ = ⟨.established, .negated⟩ ∧
    art33OverseasProtection.expected ⟨some .chineseCitizen, .established, .negated⟩ = ⟨.negated, .negated⟩ :=
  ⟨rfl, rfl⟩

@[legal_model] structure DynamicTaskFacts where
  socioEconomicDevelopmentNeed : FactStatus
  nationalDevelopmentInterestNeed : FactStatus

@[legal_model] def art34DynamicTaskRefinement : LegalModel (DynamicTaskFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 34 "1"
    "国家根据经济社会发展和国家发展利益的需要，不断完善维护国家安全的任务。").literalModel
    "经济社会发展需要或国家发展利益需要任一成立时，触发不断完善维护国家安全任务的动态演进机制。"
    "为开放演进条款，新增具体限制公民权利的义务仍须遵守法律保留与第 7、83 条。"
    (fun f => f.socioEconomicDevelopmentNeed.or f.nationalDevelopmentInterestNeed)

theorem art34_dynamic_task_iff (f : DynamicTaskFacts) :
    (art34DynamicTaskRefinement.expected f = .established ↔
      f.socioEconomicDevelopmentNeed = .established ∨ f.nationalDevelopmentInterestNeed = .established) ∧
    (art34DynamicTaskRefinement.expected f = .negated ↔
      f.socioEconomicDevelopmentNeed = .negated ∧ f.nationalDevelopmentInterestNeed = .negated) :=
  ⟨or_eq_established_iff _ _, FactStatus.or_eq_negated_iff _ _⟩

/-! ## 六、匿名临界回归样例 -/

example :
    (art27ReligionAndCults.expected ⟨.established, .established, .negated, .negated, .negated, .negated⟩) =
      ⟨.established, .negated, .negated, .negated, .negated⟩ := rfl

example :
    (art27ReligionAndCults.expected ⟨.established, .established, .negated, .established, .negated, .negated⟩) =
      ⟨.established, .established, .negated, .negated, .negated⟩ := rfl

example :
    (art27ReligionAndCults.expected ⟨.negated, .negated, .negated, .negated, .established, .established⟩) =
      ⟨.negated, .negated, .negated, .established, .established⟩ := rfl

example :
    (art27ReligionAndCults.expected ⟨.negated, .negated, .negated, .negated, .undetermined, .established⟩) =
      ⟨.negated, .negated, .negated, .undetermined, .established⟩ := rfl

example :
    (art27ReligionAndCults.expected ⟨.negated, .negated, .negated, .negated, .negated, .established⟩) =
      ⟨.negated, .negated, .negated, .negated, .established⟩ := rfl

example :
    art33OverseasProtection.expected ⟨none, .established, .established⟩ = ⟨.undetermined, .undetermined⟩ := rfl

end CnLaw.Semantics.Constitutional.NationalSecurity.SecurityTasks
