import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国民族区域自治法》第一、二章（未覆盖条款）：总则、基本自由与建制命名

版本：1984年5月31日通过，2001年2月28日第九届全国人民代表大会常务委员会第二十次会议修正施行（全国目录编号 `cn_02_009`）。

## 已建模条款与阅读导航
本模块覆盖第一、二章全部尚未建模的 13 条（第1—13条；第14—19条由既有 `EthnicRegionalAutonomy.Organs` 维护，第20条由 `StatutoryPeriods.Institutions` 维护，本模块不重复登记）：
- **第1—3条**：宪法制定依据（第1条）、少数民族聚居区区域自治及三级建制（自治区、自治州、自治县）与国家不可分离地位（第2条）、自治机关作为一级地方政权机关与民主集中制原则（第3条）。
- **第4条（第1—2款）**：地方国家机关职权与自治权双重行使结构，以及**自治州行使“下设区、县的市”的地方国家机关职权 + 自治权的等效规则**。
- **第5—7条**：维护国家统一与保证宪法法律执行（第5条）、**“在不违背宪法和法律的原则下”采取特殊政策和灵活措施的合法性底线**（第6条）、国家整体利益首位与完成上级任务（第7条）。
- **第8—10条**：上级国家机关保障自治权与加速建设帮助义务（第8条）、民族平等团结与绝对禁止歧视压迫及民族分裂（第9条）、各民族使用发展本民族语言文字与保持改革风俗习惯双项自由（第10条）。
- **第11条（第1—5款）**：宗教信仰自由五层制度矩阵（自由保障、禁止强制信仰/不信仰与歧视、保护正常宗教活动、三类利用宗教危害活动禁令、不受外国势力支配）。
- **第12—13条**：单个/多个少数民族聚居区建制与嵌套自治地方/民族乡及包含汉族等居民区规则（第12条）；**第13条名称组成顺序（地方名称、民族名称、行政地位）与“除特殊情况外”例外定理**。
-/

namespace CnLaw.Semantics.Constitutional.DeputiesAndRegionalAutonomy.AutonomyFoundations

open CnLaw
open CnLaw.Organization

/-! ## 三级民族自治地方建制 -/

/-- 第2条第2款明列的三级民族自治地方建制。 -/
@[legal_model, legal_non_action] inductive AutonomousAreaLevel where
  | autonomousRegion
  | autonomousPrefecture
  | autonomousCounty
  deriving DecidableEq, Repr

@[legal_model] def art2AreaLevelList : LegalModel (List AutonomousAreaLevel) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 2) "2"
       "民族自治地方分为自治区、自治州、自治县。"
     methods := [.literal]
     conclusion := "民族自治地方严格分为自治区、自治州、自治县三级（不含民族乡）。"
     scopeNote := "民族乡依据第12条第2款在民族自治地方内或其他地方设立，但不属于民族自治地方三级建制。" },
   [.autonomousRegion, .autonomousPrefecture, .autonomousCounty]⟩

@[legal_model] def art2AreaLevelMapping : LegalModel.EnumerationMapping art2AreaLevelList where
  entries := [
    ("自治区", [.autonomousRegion]),
    ("自治州", [.autonomousPrefecture]),
    ("自治县", [.autonomousCounty])]

/-! ## 第1—4条：宪法依据、建制不可分离性、民主集中制与自治州双轨职权 -/

/-- 第1条：根据中华人民共和国宪法制定本法，作为合宪性审查前提。 -/
@[legal_model] def art1ConstitutionalBasis :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 1) "1"
       "中华人民共和国民族区域自治法，根据中华人民共和国宪法制定。"
     methods := [.literal]
     conclusion := "本法的制定与实施规则以符合宪法为最高规范前提。"
     scopeNote := "仅核验制度依据与合宪前提满足状态。"
     externalFacts := ["相关自治制度安排是否符合宪法原则与本法规定。"] },
   fun conformsToConstitution conformsToThisLaw => conformsToConstitution.and conformsToThisLaw⟩

theorem art1_basis_iff (c l : FactStatus) :
    art1ConstitutionalBasis.expected c l = .established ↔
      c = .established ∧ l = .established := by
  cases c <;> cases l <;> decide

/-- 第2条第1—3款：少数民族聚居区实行区域自治、三级建制归属与国家不可分离原则。 -/
@[legal_model] structure Art2StatusFacts where
  level : AutonomousAreaLevel
  minorityCompactArea : FactStatus
  inalienablePartOfPrc : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2AutonomousAreaStatus : LegalModel (Art2StatusFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 2) "3"
       "各民族自治地方都是中华人民共和国不可分离的部分。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 2) "1"
          "各少数民族聚居的地方实行区域自治。",
        .relatedProvision, "第1款确立少数民族聚居地方实行区域自治的地域基础。"⟩,
       ⟨art2AreaLevelList.reading.source, .relatedProvision, "第2款列明三级民族自治地方。"⟩]
     conclusion := "自治区、自治州、自治县均以少数民族聚居区为基础且恒为中华人民共和国不可分离的部分。"
     scopeNote := "不可分离性为绝对宪法与法律前提，否定不可分离性即不合法。"
     externalFacts := ["是否属少数民族聚居地及是否维护国家领土主权不可分离。"] },
   fun f =>
     if art2AreaLevelList.expected.contains f.level then
       f.minorityCompactArea.and f.inalienablePartOfPrc
     else .undetermined⟩

theorem art2_status_iff (f : Art2StatusFacts) :
    art2AutonomousAreaStatus.expected f = .established ↔
      f.minorityCompactArea = .established ∧ f.inalienablePartOfPrc = .established := by
  rcases f with ⟨l, m, i⟩
  cases l <;> cases m <;> cases i <;> decide

/-- 第3条：自治机关是一级地方政权机关并实行民主集中制原则。 -/
@[legal_model] def art3LocalPowerAndCentralism :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 3) "1"
       "民族自治地方设立自治机关，自治机关是国家的一级地方政权机关。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 3) "2"
          "民族自治地方的自治机关实行民主集中制的原则。",
        .relatedProvision, "第2款规定自治机关实行民主集中制原则。"⟩]
     conclusion := "自治机关同时具备一级地方政权机关属性与实行民主集中制的组织原则。"
     scopeNote := "自治机关限于本级人大与人民政府（第15条），不含法院与检察院。"
     externalFacts := ["是否作为一级地方政权机关依法设立并实行民主集中制。"] },
   fun establishedAsLocalPower followsDemocraticCentralism =>
     establishedAsLocalPower.and followsDemocraticCentralism⟩

theorem art3_centralism_iff (e d : FactStatus) :
    art3LocalPowerAndCentralism.expected e d = .established ↔
      e = .established ∧ d = .established := by
  cases e <;> cases d <;> decide

/-- 第4条第1—2款核验结果：第一项核查双重职权（地方国家机关职权 + 自治权），
第二项核查是否特别适用第4条第2款“下设区、县的市的地方国家机关职权”（仅自治州为已证实）。 -/
@[legal_model] def art4DualCompetence :
    LegalModel (AutonomousAreaLevel → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 4) "2"
       "自治州的自治机关行使下设区、县的市的地方国家机关的职权，同时行使自治权。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 4) "1"
          "民族自治地方的自治机关行使宪法第三章第五节规定的地方国家机关的职权，同时依照宪法和本法以及其他法律规定的权限行使自治权，根据本地方的实际情况贯彻执行国家的法律、政策。",
        .relatedProvision, "第1款确立一般地方国家机关职权与自治权并行结构。"⟩]
     conclusion := "三级民族自治地方均并行行使一般地方国家机关职权与法定自治权；其中自治州依第2款特别行使“下设区、县的市”（设区的市级）的地方国家机关职权。"
     scopeNote := "自治区对应省级，自治县对应县级，仅自治州适用第2款设区市等效条款。"
     externalFacts := ["自治地方层级、是否依法行使一般地方职权与自治权。"] },
   fun level localPowersLawful autonomyPowersLawful =>
     let dualOk := localPowersLawful.and autonomyPowersLawful
     let prefectureCityEquiv :=
       match level with
       | .autonomousPrefecture => dualOk
       | .autonomousRegion | .autonomousCounty => .negated
     (dualOk, prefectureCityEquiv)⟩

theorem art4_prefecture_city_equivalence_iff (l : AutonomousAreaLevel) (a b : FactStatus) :
    ((art4DualCompetence.expected l a b).1 = .established ↔ a = .established ∧ b = .established) ∧
    ((art4DualCompetence.expected l a b).2 = .established ↔
      l = .autonomousPrefecture ∧ a = .established ∧ b = .established) := by
  cases l <;> cases a <;> cases b <;> decide

/-! ## 第5—7条：国家统一底线、特殊政策合法性边界与整体利益优先 -/

/-- 第5条：必须维护国家统一，保证宪法和法律在本地方的遵守和执行。 -/
@[legal_model] def art5UnityAndRuleOfLaw : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 5) "1"
       "民族自治地方的自治机关必须维护国家的统一，保证宪法和法律在本地方的遵守和执行。"
     methods := [.literal]
     conclusion := "维护国家统一与保证宪法法律在本地方遵守执行构成自治机关两项并列强制义务。"
     scopeNote := "不得以地方自治名义规避宪法法律实施。"
     externalFacts := ["是否维护国家统一及是否保证宪法和法律在本地方遵守执行。"] },
   fun upholdsUnity guaranteesLawExecution => upholdsUnity.and guaranteesLawExecution⟩

theorem art5_unity_iff (u g : FactStatus) :
    art5UnityAndRuleOfLaw.expected u g = .established ↔
      u = .established ∧ g = .established := by
  cases u <;> cases g <;> decide

/-- 第6条第2款特殊政策与灵活措施授权及第3款计划指导下发展生产力义务分立核验事实。 -/
@[legal_model] structure Art6PolicyFacts where
  basedOnLocalConditions : FactStatus
  doesNotContraveneConstitutionOrLaw : FactStatus
  promotesEconomicOrCulturalDev : FactStatus
  underStatePlanGuidance : FactStatus
  developsProductivityAndMaterialLiving : FactStatus
  deriving DecidableEq, Repr

/-- 第6条分款输出：分别刻画第2款特殊政策和灵活措施授权与第3款在国家计划指导下发展生产力义务，
不将第3款“国家计划指导”前移为第2款全部经济、文化措施（特别是文化建设措施）的授权前提。 -/
@[legal_model] structure Art6PolicyOutcome where
  para2SpecialPolicyAuthorized : FactStatus
  para3ProductivityUnderPlanFulfilled : FactStatus
  deriving DecidableEq, Repr

/-- 第6条（第1—4款）：分别输出第2款特殊政策与灵活措施授权和第3款在国家计划指导下发展生产力义务；
违背宪法或法律原则的措施在第2款下绝对拒绝；符合本地实际、不违背宪法法律并促进经济或文化建设事业发展的措施，
不因未纳入第3款生产力建设计划指导而当然丧失第2款授权。 -/
@[legal_model] def art6SpecialPolicies : LegalModel (Art6PolicyFacts → Art6PolicyOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 6) "2"
       "民族自治地方的自治机关根据本地方的情况，在不违背宪法和法律的原则下，有权采取特殊政策和灵活措施，加速民族自治地方经济、文化建设事业的发展。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 6) "1"
          "民族自治地方的自治机关领导各族人民集中力量进行社会主义现代化建设。",
        .relatedProvision, "第1款明确社会主义现代化建设目标。"⟩,
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 6) "3"
          "民族自治地方的自治机关在国家计划的指导下，从实际出发，不断提高劳动生产率和经济效益，发展社会生产力，逐步提高各民族的物质生活水平。",
        .relatedProvision, "第3款专门规定在国家计划指导下提高劳动生产率与经济效益、发展社会生产力，独立输出而非第2款文化措施的当然前置要件。"⟩,
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 6) "4"
          "民族自治地方的自治机关继承和发扬民族文化的优良传统，建设具有民族特点的社会主义精神文明，不断提高各民族人民的社会主义觉悟和科学文化水平。",
        .relatedProvision, "第4款规定民族文化与精神文明建设，进一步印证文化措施与第3款经济生产力计划义务的分立。"⟩]
     conclusion := "第一项核查第2款授权（结合本地方情况、不违背宪法和法律原则、加速经济或文化建设事业发展），违背宪法法律原则一律否定；第二项独立核查第3款在国家计划指导下从实际出发发展社会生产力、提高物质生活水平的整体履职义务。体系读法下涉及国民经济计划的具体经济建设事项（参见第25、29条）须同时遵循国家计划指导，但不得据此将第3款直接前移为否定第2款合法文化建设措施授权的条件。"
     scopeNote := "违背宪法和法律原则的所谓特殊政策绝对无效；第2款授权与第3款义务分立输出，避免以经济计划指导要件错误否决文化建设等灵活措施。"
     externalFacts := ["是否结合本地情况、是否违背宪法法律原则、是否促进经济或文化建设、是否在国家计划指导下开展生产力建设。"] },
   fun f =>
     { para2SpecialPolicyAuthorized :=
         FactStatus.all [f.basedOnLocalConditions, f.doesNotContraveneConstitutionOrLaw,
           f.promotesEconomicOrCulturalDev]
       para3ProductivityUnderPlanFulfilled :=
         FactStatus.all [f.basedOnLocalConditions, f.underStatePlanGuidance,
           f.developsProductivityAndMaterialLiving] }⟩

theorem art6_contravening_law_barred (loc dev plan prod : FactStatus) :
    (art6SpecialPolicies.expected ⟨loc, .negated, dev, plan, prod⟩).para2SpecialPolicyAuthorized = .negated := by
  cases loc <;> cases dev <;> rfl

theorem art6_cultural_measure_independent_of_plan_guidance (prod : FactStatus) :
    (art6SpecialPolicies.expected ⟨.established, .established, .established, .negated, prod⟩).para2SpecialPolicyAuthorized = .established ∧
    (art6SpecialPolicies.expected ⟨.established, .established, .established, .negated, prod⟩).para3ProductivityUnderPlanFulfilled = .negated := by
  cases prod <;> decide

theorem art6_special_policies_complete_iff (f : Art6PolicyFacts) :
    ((art6SpecialPolicies.expected f).para2SpecialPolicyAuthorized = .established ↔
      f.basedOnLocalConditions = .established ∧
      f.doesNotContraveneConstitutionOrLaw = .established ∧
      f.promotesEconomicOrCulturalDev = .established) ∧
    ((art6SpecialPolicies.expected f).para3ProductivityUnderPlanFulfilled = .established ↔
      f.basedOnLocalConditions = .established ∧
      f.underStatePlanGuidance = .established ∧
      f.developsProductivityAndMaterialLiving = .established) := by
  rcases f with ⟨a, b, c, d, e⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- 第7条：把国家的整体利益放在首位，积极完成上级国家机关交给的各项任务。 -/
@[legal_model] def art7NationalInterestFirst : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 7) "1"
       "民族自治地方的自治机关要把国家的整体利益放在首位，积极完成上级国家机关交给的各项任务。"
     methods := [.literal]
     conclusion := "自治机关须同时履行国家整体利益优先与积极完成上级国家机关交办任务两项义务。"
     scopeNote := "遇上级决定不适合当地实际时应走第20条报批变通/停止执行程序，而非单方拒不执行。"
     externalFacts := ["是否把国家整体利益放在首位、是否积极完成上级机关交办任务。"] },
   fun nationalInterestFirst completesSuperiorTasks => nationalInterestFirst.and completesSuperiorTasks⟩

theorem art7_national_interest_iff (n c : FactStatus) :
    art7NationalInterestFirst.expected n c = .established ↔
      n = .established ∧ c = .established := by
  cases n <;> cases c <;> decide

/-! ## 第8—11条：上级保障、反歧视分裂禁令、语言风俗自由与五层宗教自由边界 -/

/-- 第8条：上级国家机关保障自治权并依据特点和需要帮助加速发展。 -/
@[legal_model] def art8SuperiorGuaranteeAndHelp : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 8) "1"
       "上级国家机关保障民族自治地方的自治机关行使自治权，并且依据民族自治地方的特点和需要，努力帮助民族自治地方加速发展社会主义建设事业。"
     methods := [.literal]
     conclusion := "上级国家机关兼负消极保障（尊重并保障自治权行使）与积极帮助（依当地特点和需要加速建设）双重义务。"
     scopeNote := "具体上级职责与不得单方变更所属企业隶属关系见第六章第54—72条。"
     externalFacts := ["上级机关是否保障自治权行使及是否依据本地特点需要提供帮助。"] },
   fun guaranteesAutonomy helpsConstruction => guaranteesAutonomy.and helpsConstruction⟩

theorem art8_superior_duty_iff (g h : FactStatus) :
    art8SuperiorGuaranteeAndHelp.expected g h = .established ↔
      g = .established ∧ h = .established := by
  cases g <;> cases h <;> decide

/-- 第9条：维护发展平等团结互助民族关系，禁止对任何民族的歧视压迫及破坏团结、制造分裂行为。 -/
@[legal_model] structure Art9EthnicUnityFacts where
  upholdsEqualUnitedMutualRelations : FactStatus
  commitsDiscriminationOrOppression : FactStatus
  underminesUnityOrCreatesSeparatism : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art9EthnicEqualityAndAntiSeparatism : LegalModel (Art9EthnicUnityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 9) "1"
       "上级国家机关和民族自治地方的自治机关维护和发展各民族的平等、团结、互助的社会主义民族关系。禁止对任何民族的歧视和压迫，禁止破坏民族团结和制造民族分裂的行为。"
     methods := [.literal]
     conclusion := "合规须同时维护平等团结互助关系且绝对不存在任何民族歧视压迫、破坏民族团结或制造民族分裂行为。"
     scopeNote := "任一禁止性行为成立即直接构成违法。"
     externalFacts := ["是否维护民族关系、是否存在民族歧视压迫、是否存在破坏团结或制造分裂行为。"] },
   fun f => FactStatus.all [f.upholdsEqualUnitedMutualRelations,
     f.commitsDiscriminationOrOppression.not, f.underminesUnityOrCreatesSeparatism.not]⟩

theorem art9_prohibitions_absolute (u : FactStatus) :
    art9EthnicEqualityAndAntiSeparatism.expected ⟨u, .established, .negated⟩ = .negated ∧
    art9EthnicEqualityAndAntiSeparatism.expected ⟨u, .negated, .established⟩ = .negated := by
  cases u <;> decide

theorem art9_ethnic_equality_complete_iff (f : Art9EthnicUnityFacts) :
    art9EthnicEqualityAndAntiSeparatism.expected f = .established ↔
      f.upholdsEqualUnitedMutualRelations = .established ∧
      f.commitsDiscriminationOrOppression = .negated ∧
      f.underminesUnityOrCreatesSeparatism = .negated := by
  rcases f with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

/-- 第10条：各民族使用和发展本民族语言文字的自由、保持或者改革自己风俗习惯的自由。 -/
@[legal_model] def art10LanguageAndCustomFreedom : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 10) "1"
       "民族自治地方的自治机关保障本地方各民族都有使用和发展自己的语言文字的自由，都有保持或者改革自己的风俗习惯的自由。"
     methods := [.literal]
     conclusion := "自治机关对本地方各民族（不仅限于实行区域自治的民族）均须同时保障语言文字使用发展自由与风俗习惯保持或改革自由。"
     scopeNote := "两项自由均须保障，缺一即未完整履行本条义务。"
     externalFacts := ["是否保障各民族语言文字自由及风俗习惯保持或改革自由。"] },
   fun languageFreedomGuaranteed customFreedomGuaranteed =>
     languageFreedomGuaranteed.and customFreedomGuaranteed⟩

theorem art10_dual_freedoms_iff (l c : FactStatus) :
    art10LanguageAndCustomFreedom.expected l c = .established ↔
      l = .established ∧ c = .established := by
  cases l <;> cases c <;> decide

/-- 第11条第4款明列的三类利用宗教危害活动禁止类别。 -/
@[legal_model, legal_non_action] inductive ProhibitedReligiousAbuse where
  | disruptSocialOrder
  | harmCitizenHealth
  | obstructStateEducation
  deriving DecidableEq, Repr

@[legal_model] def art11AbuseList : LegalModel (List ProhibitedReligiousAbuse) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 11) "4"
       "任何人不得利用宗教进行破坏社会秩序、损害公民身体健康、妨碍国家教育制度的活动。"
     methods := [.literal]
     conclusion := "第4款明列利用宗教破坏社会秩序、损害公民身体健康、妨碍国家教育制度三类绝对禁止行为。"
     scopeNote := "主体涵盖“任何人”。" },
   [.disruptSocialOrder, .harmCitizenHealth, .obstructStateEducation]⟩

@[legal_model] def art11AbuseMapping : LegalModel.EnumerationMapping art11AbuseList where
  entries := [
    ("破坏社会秩序", [.disruptSocialOrder]),
    ("损害公民身体健康", [.harmCitizenHealth]),
    ("妨碍国家教育制度", [.obstructStateEducation])]

/-- 第11条第1—5款宗教信仰自由五层评估事实。 -/
@[legal_model] structure Art11ReligiousFacts where
  noCoercionToBelieveOrNot : FactStatus
  noDiscriminationByBelief : FactStatus
  normalActivityProtected : FactStatus
  noAbuse : ProhibitedReligiousAbuse → FactStatus
  freeFromForeignDomination : FactStatus

/-- 第11条第1—5款综合合规判定：五层要件全部确立，包括无强制、无歧视、保护正常宗教活动、无三类危害活动、不受外国势力支配。 -/
@[legal_model] def art11ReligiousFreedomRegime : LegalModel (Art11ReligiousFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 11) "1"
       "民族自治地方的自治机关保障各民族公民有宗教信仰自由。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 11) "2"
          "任何国家机关、社会团体和个人不得强制公民信仰宗教或者不信仰宗教，不得歧视信仰宗教的公民和不信仰宗教的公民。",
        .relatedProvision, "第2款双向禁止强制与歧视。"⟩,
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 11) "3"
          "国家保护正常的宗教活动。",
        .relatedProvision, "第3款保护正常宗教活动。"⟩,
       ⟨art11AbuseList.reading.source, .relatedProvision, "第4款禁止三类利用宗教进行的危害活动。"⟩,
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 11) "5"
          "宗教团体和宗教事务不受外国势力的支配。",
        .relatedProvision, "第5款确立独立自主自办原则，排除外国势力支配。"⟩]
     conclusion := "第11条构成宗教信仰自由保障与边界五层体系：保障信仰自由、禁止强制与歧视、保护正常活动、禁止三类危害活动、排除外国势力支配。"
     scopeNote := "任意一层要件被否定（例如存在外国势力支配或利用宗教妨碍国家教育制度），整体均不合规。"
     externalFacts := ["无强制、无歧视、保护正常宗教活动、无三类利用宗教危害活动及不受外国势力支配的事实核定。"] },
   fun f =>
     let abusesClean := art11AbuseList.expected.foldr (fun a acc => (f.noAbuse a).and acc) .established
     FactStatus.all [f.noCoercionToBelieveOrNot, f.noDiscriminationByBelief,
       f.normalActivityProtected, abusesClean, f.freeFromForeignDomination]⟩

theorem art11_regime_iff (f : Art11ReligiousFacts) :
    art11ReligiousFreedomRegime.expected f = .established ↔
      f.noCoercionToBelieveOrNot = .established ∧
      f.noDiscriminationByBelief = .established ∧
      f.normalActivityProtected = .established ∧
      f.noAbuse .disruptSocialOrder = .established ∧
      f.noAbuse .harmCitizenHealth = .established ∧
      f.noAbuse .obstructStateEducation = .established ∧
      f.freeFromForeignDomination = .established := by
  rcases f with ⟨nc, nd, np, na, nf⟩
  simp only [art11ReligiousFreedomRegime, art11AbuseList, List.foldr, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_established, and_assoc]

/-! ## 第12条与第13条：建制组成与名称顺序及特殊情况例外 -/

/-- 第12条第1—3款建立自治地方结构事实。 -/
@[legal_model] structure Art12EstablishmentFacts where
  minorityCompactCount : Nat
  evaluatedRelationsEconomyHistory : FactStatus
  hasOtherNestedMinorityCompact : Bool
  nestedAutonomousOrEthnicTownshipEstablished : FactStatus
  includesHanOrOtherResidentialAreas : Bool
  inclusionMatchesLocalReality : FactStatus
  deriving DecidableEq, Repr

/-- 第12条第1—3款：以一个或者几个（`1 ≤ n`）少数民族聚居区为基础，综合评估民族关系、经济发展与历史情况；
内含其他少数民族聚居区的建立相应自治地方或民族乡；可依实际情况包含一部分汉族或其他民族居民区和城镇。 -/
@[legal_model] def art12EstablishmentCriteria : LegalModel (Art12EstablishmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 12) "1"
       "少数民族聚居的地方，根据当地民族关系、经济发展等条件，并参酌历史情况，可以建立以一个或者几个少数民族聚居区为基础的自治地方。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 12) "2"
          "民族自治地方内其他少数民族聚居的地方，建立相应的自治地方或者民族乡。",
        .relatedProvision, "第2款规定自治地方内其他少数民族聚居区的嵌套建制。"⟩,
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 12) "3"
          "民族自治地方依据本地方的实际情况，可以包括一部分汉族或者其他民族的居民区和城镇。",
        .relatedProvision, "第3款允许依据实际情况包含汉族或其他民族居民区和城镇。"⟩]
     conclusion := "建立自治地方至少须以一个少数民族聚居区为基础（`1 ≤ minorityCompactCount`）并综合评估民族关系、经济与历史；内含其他聚居区时须建立相应自治地方或民族乡；包含汉族等居民区须符合当地实际。"
     scopeNote := "报请批准程序另见既有 `EthnicRegionalAutonomy.Organs` 第14条模型。"
     externalFacts := ["聚居少数民族数、综合评估情况、是否存在嵌套聚居区及是否包含汉族等居民区与当地实际匹配情况。"] },
   fun f =>
     let baseCountOk := FactStatus.ofBool (decide (1 ≤ f.minorityCompactCount))
     let nestedOk := if f.hasOtherNestedMinorityCompact then f.nestedAutonomousOrEthnicTownshipEstablished else .established
     let inclusionOk := if f.includesHanOrOtherResidentialAreas then f.inclusionMatchesLocalReality else .established
     FactStatus.all [baseCountOk, f.evaluatedRelationsEconomyHistory, nestedOk, inclusionOk]⟩

theorem art12_zero_minority_compact_rejected (ev ne inc : FactStatus) (hn hi : Bool) :
    art12EstablishmentCriteria.expected ⟨0, ev, hn, ne, hi, inc⟩ = .negated := by
  cases ev <;> cases hn <;> cases ne <;> cases hi <;> cases inc <;> decide

theorem art12_establishment_criteria_complete_iff (f : Art12EstablishmentFacts) :
    art12EstablishmentCriteria.expected f = .established ↔
      1 ≤ f.minorityCompactCount ∧
      f.evaluatedRelationsEconomyHistory = .established ∧
      (f.hasOtherNestedMinorityCompact = true → f.nestedAutonomousOrEthnicTownshipEstablished = .established) ∧
      (f.includesHanOrOtherResidentialAreas = true → f.inclusionMatchesLocalReality = .established) := by
  rcases f with ⟨n, ev, hn, ne, hi, inc⟩
  by_cases h1 : 1 ≤ n
  · cases ev <;> cases hn <;> cases ne <;> cases hi <;> cases inc <;>
      simp [art12EstablishmentCriteria, h1, FactStatus.ofBool, FactStatus.all, FactStatus.and]
  · cases ev <;> cases hn <;> cases ne <;> cases hi <;> cases inc <;>
      simp [art12EstablishmentCriteria, h1, FactStatus.ofBool, FactStatus.all, FactStatus.and]

/-- 第13条明列的名称组成三要素。 -/
@[legal_model, legal_non_action] inductive NameComponent where
  | placeName
  | ethnicName
  | administrativeStatus
  deriving DecidableEq, Repr

@[legal_model] def art13StandardOrder : LegalModel (List NameComponent) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 13) "1"
       "民族自治地方的名称，除特殊情况外，按照地方名称、民族名称、行政地位的顺序组成。"
     methods := [.literal]
     conclusion := "民族自治地方名称的法定标准顺序为“地方名称 → 民族名称 → 行政地位”。"
     scopeNote := "例如“广西（地方）壮族（民族）自治区（行政地位）”；西藏、内蒙古属“特殊情况”例外。" },
   [.placeName, .ethnicName, .administrativeStatus]⟩

@[legal_model] def art13StandardOrderMapping : LegalModel.EnumerationMapping art13StandardOrder where
  entries := [
    ("地方名称", [.placeName]),
    ("民族名称", [.ethnicName]),
    ("行政地位", [.administrativeStatus])]

/-- 第13条名称合法性核验：按标准三元顺序组成，或存在经确认的法定“特殊情况”例外。 -/
@[legal_model] def art13NamingOrderCompliant :
    LegalModel (List NameComponent → FactStatus → FactStatus) :=
  ⟨{ source := art13StandardOrder.reading.source
     methods := [.literal]
     conclusion := "名称符合 `[地方名称, 民族名称, 行政地位]` 顺序即合规；若不符合标准顺序，仅当已证实存在“特殊情况”时合规。"
     scopeNote := "仅核验命名结构顺序与特殊情况例外，协商报批程序另见第14条第1款。"
     externalFacts := ["拟定名称组成序列及是否属于法定特殊情况。"] },
   fun components specialCircumstance =>
     if components == art13StandardOrder.expected then .established else specialCircumstance⟩

theorem art13_standard_and_exception (cs : List NameComponent) (sp : FactStatus) :
    art13NamingOrderCompliant.expected cs sp = .established ↔
      cs = [.placeName, .ethnicName, .administrativeStatus] ∨ sp = .established := by
  by_cases h : cs = [.placeName, .ethnicName, .administrativeStatus]
  · simp [art13NamingOrderCompliant, art13StandardOrder, h]
  · simp [art13NamingOrderCompliant, art13StandardOrder, h]

-- 回归检验
example : art13NamingOrderCompliant.expected [.placeName, .ethnicName, .administrativeStatus] .negated = .established := by decide
example : art13NamingOrderCompliant.expected [.placeName, .administrativeStatus] .negated = .negated := by decide
example : art13NamingOrderCompliant.expected [.placeName, .administrativeStatus] .established = .established := by decide

end CnLaw.Semantics.Constitutional.DeputiesAndRegionalAutonomy.AutonomyFoundations
