import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国民族区域自治法》第三章（上）：语言、人事、公安部队与经济财税自治权

版本：1984年5月31日通过，2001年2月28日修正施行（全国目录编号 `cn_02_009`）。

## 已建模条款与核心不对称/算术边界导航
本模块完整覆盖第三章前半部分全部 15 条（第21—35条）：
- **第21—23条**：执行职务使用当地通用一种或几种语言文字及多语时可以自治民族语言为主（第21条）、干部人才与少数民族妇女培养及录用工作人员适当照顾（第22条）、企事业单位招收人员优先招收少数民族及农牧区来源（第23条）。
- **第24条**：组织地方维护社会治安公安部队的三重累计门槛（依照国家军事制度 + 当地实际需要 + **经国务院批准**）。
- **第25—30条**：地方经济建设计划与自主管理（第25条）、生产关系经济结构调整与公有制为主体鼓励非公有制（第26条）、**草场森林权属确定及两项绝对禁令（禁止破坏草原森林、严禁毁草毁林开垦耕地，第27条）**、自然资源管理保护与优先合理开发利用（第28条）、地方基本建设项目安排（第29条）、隶属企事业自主管理（第30条）。
- **第31条（第1—3款）**：对外经济贸易三档规则（一般外贸依国家规定、**开辟对外贸易口岸须国务院批准**、**开展边境贸易须同时满足“与外国接壤”与“国务院批准”**）及国家优惠政策。
- **第32条（第1—5款）**：一级财政自主使用、转移支付照顾、机动资金、**预备费占预算比例严格高于一般地区的精确有理数交叉相乘不等式**，以及超收节余自主安排。
- **第33条与第34条——核心跨级审批/备案与税收减免不对称定理**：
  - 第33条（开支标准、定员、定额）：自治区**报国务院备案**，自治州/自治县须**报省级人民政府批准**；
  - 第34条（减税免税）：严格排除“应由国家统一审批的减免税收项目”、限定“属于地方财政收入”，自治州/自治县须**报省级人民政府批准**，而**第34条对自治区既未设国务院批准也未设国务院备案**（显性证明第33条与第34条的跨条不对称，提示与后续单行税法衔接）。
- **第35条**：依法设立地方商业银行和城乡信用合作组织权。
-/

namespace CnLaw.Semantics.Constitutional.DeputiesAndRegionalAutonomy.AutonomyGovernanceEconomy

open CnLaw
open CnLaw.Organization

/-! ## 三级民族自治地方（第三章局部作用域） -/

/-- 第33、34条所区分的三级民族自治地方。 -/
@[legal_model, legal_non_action] inductive FiscalTier where
  | autonomousRegion
  | autonomousPrefecture
  | autonomousCounty
  deriving DecidableEq, Repr

@[legal_model] def art33TierList : LegalModel (List FiscalTier) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 33) "1"
       "民族自治地方的自治机关对本地方的各项开支标准、定员、定额，根据国家规定的原则，结合本地方的实际情况，可以制定补充规定和具体办法。自治区制定的补充规定和具体办法，报国务院备案；自治州、自治县制定的补充规定和具体办法，须报省、自治区、直辖市人民政府批准。"
     methods := [.literal]
     conclusion := "第33条明确将自治地方划分为自治区（报国务院备案）与自治州、自治县（报省级政府批准）两档程序。"
     scopeNote := "同类层级划分亦见于第34条减税免税规则。" },
   [.autonomousRegion, .autonomousPrefecture, .autonomousCounty]⟩

@[legal_model] def art33TierMapping : LegalModel.EnumerationMapping art33TierList where
  entries := [
    ("自治区", [.autonomousRegion]),
    ("自治州", [.autonomousPrefecture]),
    ("自治县", [.autonomousCounty])]

/-! ## 第21—24条：职务语言、干部录用招工优先与公安部队国务院审批 -/

/-- 第21条：执行职务依据自治条例使用当地通用的一种或几种语言文字；多语并用时允许以实行区域自治的民族语言文字为主。 -/
@[legal_model] structure Art21LanguageFacts where
  localCommonLanguageCount : Nat
  followsAutonomousOrdinance : FactStatus
  primaryIsAutonomousEthnicLanguage : Bool
  deriving DecidableEq, Repr

@[legal_model] def art21OfficialLanguage : LegalModel (Art21LanguageFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 21) "1"
       "民族自治地方的自治机关在执行职务的时候，依照本民族自治地方自治条例的规定，使用当地通用的一种或者几种语言文字；同时使用几种通用的语言文字执行职务的，可以以实行区域自治的民族的语言文字为主。"
     methods := [.literal]
     conclusion := "执行职务须依据本地方自治条例使用至少一种当地通用语言文字；同时使用两种及以上通用语言文字时，“可以”以实行区域自治的民族语言文字为主（选择性授权，不强制）。"
     scopeNote := "仅核验通用语种数量至少为1且遵循自治条例；多语是否以自治民族语言为主属法定裁量。"
     externalFacts := ["实际使用的当地通用语言文字种数及是否符合自治条例规定。"] },
   fun f =>
     if 1 ≤ f.localCommonLanguageCount then f.followsAutonomousOrdinance else .negated⟩

theorem art21_requires_at_least_one_language (o : FactStatus) (p : Bool) :
    art21OfficialLanguage.expected ⟨0, o, p⟩ = .negated ∧
    art21OfficialLanguage.expected ⟨2, .established, p⟩ = .established := by
  exact ⟨rfl, rfl⟩

theorem art21_official_language_complete_iff (f : Art21LanguageFacts) :
    art21OfficialLanguage.expected f = .established ↔
      1 ≤ f.localCommonLanguageCount ∧ f.followsAutonomousOrdinance = .established := by
  rcases f with ⟨n, o, p⟩
  by_cases h : 1 ≤ n <;> simp [art21OfficialLanguage, h]

/-- 第22条第1—3款：培养当地少数民族干部人才及妇女干部、录用工作人员时对自治民族及其他少数民族人员给予适当照顾。 -/
@[legal_model] structure Art22StaffingFacts where
  trainsLocalCadresAndMinorityWomen : FactStatus
  civilServiceRecruiting : FactStatus
  appropriateCareForMinorities : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art22CadreAndRecruitmentCare : LegalModel (Art22StaffingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 22) "2"
       "民族自治地方的自治机关录用工作人员的时候，对实行区域自治的民族和其他少数民族的人员应当给予适当的照顾。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 22) "1"
          "民族自治地方的自治机关根据社会主义建设的需要，采取各种措施从当地民族中大量培养各级干部、各种科学技术、经营管理等专业人才和技术工人，充分发挥他们的作用，并且注意在少数民族妇女中培养各级干部和各种专业技术人才。",
        .relatedProvision, "第1款规定培养当地民族干部、专业人才与少数民族妇女人才。"⟩,
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 22) "3"
          "民族自治地方的自治机关可以采取特殊措施，优待、鼓励各种专业人员参加自治地方各项建设工作。",
        .relatedProvision, "第3款授权采取特殊措施优待鼓励专业人员。"⟩]
     conclusion := "自治机关须履行培养当地民族干部及少数民族妇女人才义务，且在录用工作人员时必须对实行区域自治的民族和其他少数民族人员给予适当照顾。"
     scopeNote := "第3款为裁量许可，此处仅将第1、2款强制义务纳入合规判断。"
     externalFacts := ["人才培养实施事实、是否正在录用工作人员及是否给予适当照顾。"] },
   fun f =>
     f.trainsLocalCadresAndMinorityWomen.and (f.civilServiceRecruiting.not.or f.appropriateCareForMinorities)⟩

theorem art22_recruiting_requires_care (t c : FactStatus) :
    art22CadreAndRecruitmentCare.expected ⟨t, .established, c⟩ = t.and c := by
  cases t <;> cases c <;> rfl

theorem art22_cadre_and_recruitment_complete_iff (f : Art22StaffingFacts) :
    art22CadreAndRecruitmentCare.expected f = .established ↔
      f.trainsLocalCadresAndMinorityWomen = .established ∧
      (f.civilServiceRecruiting = .negated ∨ f.appropriateCareForMinorities = .established) := by
  rcases f with ⟨t, r, c⟩
  cases t <;> cases r <;> cases c <;> decide

/-- 第23条：民族自治地方企业、事业单位依照国家规定招收人员时优先招收少数民族人员（含允许从农村和牧区少数民族人口招收）。 -/
@[legal_model] def art23EnterprisePriorityHiring :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 23) "1"
       "民族自治地方的企业、事业单位依照国家规定招收人员时，优先招收少数民族人员，并且可以从农村和牧区少数民族人口中招收。"
     methods := [.literal]
     conclusion := "本地企事业单位依法招工时须优先招收少数民族人员；从农村和牧区招收属法定许可路径。"
     scopeNote := "上级国家机关隶属企事业单位在本地招工另见第67条第1款。"
     externalFacts := ["是否依照国家规定招收人员、是否优先招收少数民族人员、是否允许从农牧区招收。"] },
   fun followsStateRules prioritizedMinorities ruralPastoralPermitted =>
     FactStatus.all [followsStateRules, prioritizedMinorities, ruralPastoralPermitted]⟩

/-- 第23条企事业单位招工优先完整三态刻画：对任意三输入完整证明肯定集、否定集（至少一项明确否定）及未决集（无明确否定且至少一项待核），排除将待核静默折算为否定的错误实现。 -/
theorem art23_priority_iff (s p r : FactStatus) :
    (art23EnterprisePriorityHiring.expected s p r = .established ↔
      s = .established ∧ p = .established ∧ r = .established) ∧
    (art23EnterprisePriorityHiring.expected s p r = .negated ↔
      s = .negated ∨ p = .negated ∨ r = .negated) ∧
    (art23EnterprisePriorityHiring.expected s p r = .undetermined ↔
      s ≠ .negated ∧ p ≠ .negated ∧ r ≠ .negated ∧
      (s = .undetermined ∨ p = .undetermined ∨ r = .undetermined)) := by
  cases s <;> cases p <;> cases r <;> decide

/-- 第24条：组织本地方维护社会治安的公安部队——须同时符合国家军事制度、当地实际需要及国务院批准三项累计条件。 -/
@[legal_model] def art24PublicSecurityForces :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 24) "1"
       "民族自治地方的自治机关依照国家的军事制度和当地的实际需要，经国务院批准，可以组织本地方维护社会治安的公安部队。"
     methods := [.literal]
     conclusion := "组织本地方维护社会治安公安部队必须同时具备符合国家军事制度、确有当地实际需要以及经国务院批准三项累计要件，缺一不可。"
     scopeNote := "未经国务院批准不得自行组织。"
     externalFacts := ["是否符合国家军事制度、是否具备当地实际需要、是否取得国务院批准。"] },
   fun followsMilitarySystem localNeed stateCouncilApproved =>
     FactStatus.all [followsMilitarySystem, localNeed, stateCouncilApproved]⟩

theorem art24_state_council_approval_mandatory (m n : FactStatus) :
    art24PublicSecurityForces.expected m n .negated = .negated := by
  cases m <;> cases n <;> decide

theorem art24_public_security_forces_complete_iff (m n a : FactStatus) :
    art24PublicSecurityForces.expected m n a = .established ↔
      m = .established ∧ n = .established ∧ a = .established := by
  cases m <;> cases n <;> cases a <;> decide

/-! ## 第25—30条：经济计划、所有制、草原森林禁令、自然资源与地方企事业 -/

/-- 第25条：在国家计划指导下根据本地特点和需要制定经济建设方针政策计划并自主安排管理地方性经济建设事业。 -/
@[legal_model] def art25EconomicPlanning :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 25) "1"
       "民族自治地方的自治机关在国家计划的指导下，根据本地方的特点和需要，制定经济建设的方针、政策和计划，自主地安排和管理地方性的经济建设事业。"
     methods := [.literal]
     conclusion := "自主安排管理地方性经济建设事业须以接受国家计划指导并结合本地特点和需要为前提。"
     scopeNote := "仅适用于地方性经济建设事业。"
     externalFacts := ["是否受国家计划指导、是否结合本地特点和需要、是否属地方性经济建设事业。"] },
   fun underStatePlan fitsLocalNeeds isLocalScope =>
     FactStatus.all [underStatePlan, fitsLocalNeeds, isLocalScope]⟩

theorem art25_economic_plan_iff (p n l : FactStatus) :
    art25EconomicPlanning.expected p n l = .established ↔
      p = .established ∧ n = .established ∧ l = .established := by
  cases p <;> cases n <;> cases l <;> decide

/-- 第26条：在坚持社会主义原则、法律规定与公有制为主体基础上调整经济结构并鼓励发展非公有制经济。 -/
@[legal_model] structure Art26EconomyFacts where
  upholdsSocialistAndPublicMainstay : FactStatus
  followsLawAndLocalFeatures : FactStatus
  encouragesNonPublicEconomy : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art26EconomicStructure : LegalModel (Art26EconomyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 26) "1"
       "民族自治地方的自治机关在坚持社会主义原则的前提下，根据法律规定和本地方经济发展的特点，合理调整生产关系和经济结构，努力发展社会主义市场经济。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 26) "2"
          "民族自治地方的自治机关坚持公有制为主体、多种所有制经济共同发展的基本经济制度，鼓励发展非公有制经济。",
        .relatedProvision, "第2款明确公有制为主体与鼓励发展非公有制经济并行。"⟩]
     conclusion := "调整生产关系和经济结构须同时坚持社会主义与公有制为主体、依法依当地特点推进并鼓励发展非公有制经济。"
     scopeNote := "仅核第26条两款的核心要件合取。"
     externalFacts := ["是否坚持社会主义和公有制为主体、是否依法结合本地特点、是否鼓励非公有制经济。"] },
   fun f => FactStatus.all [f.upholdsSocialistAndPublicMainstay, f.followsLawAndLocalFeatures,
     f.encouragesNonPublicEconomy]⟩

theorem art26_structure_iff (f : Art26EconomyFacts) :
    art26EconomicStructure.expected f = .established ↔
      f.upholdsSocialistAndPublicMainstay = .established ∧
      f.followsLawAndLocalFeatures = .established ∧
      f.encouragesNonPublicEconomy = .established := by
  rcases f with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

/-- 第27条草原与森林保护及两项绝对禁令核验事实。 -/
@[legal_model] structure Art27PastureForestFacts where
  rightsDeterminedByLaw : FactStatus
  destroysPastureOrForest : FactStatus
  reclaimsFarmlandByDestroyingGrassOrForest : FactStatus
  deriving DecidableEq, Repr

/-- 第27条第1—2款：依法确定草场森林所有权和使用权；绝对禁止以任何手段破坏草原森林，严禁毁草毁林开垦耕地。 -/
@[legal_model] def art27PastureAndForestProtection : LegalModel (Art27PastureForestFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 27) "2"
       "民族自治地方的自治机关保护、建设草原和森林，组织和鼓励植树种草。禁止任何组织或者个人利用任何手段破坏草原和森林。严禁在草原和森林毁草毁林开垦耕地。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 27) "1"
          "民族自治地方的自治机关根据法律规定，确定本地方内草场和森林的所有权和使用权。",
        .relatedProvision, "第1款授权依法确定草场和森林权属。"⟩]
     conclusion := "草场和森林权属须依法确定，且任何组织和个人均绝对不得破坏草原森林或毁草毁林开垦耕地。"
     scopeNote := "即使已取得使用权，实施破坏草原森林或毁草毁林开垦耕地仍绝对违法。"
     externalFacts := ["权属是否依法确定、是否存在破坏草原森林行为、是否存在毁草毁林开垦耕地行为。"] },
   fun f => FactStatus.all [f.rightsDeterminedByLaw,
     f.destroysPastureOrForest.not, f.reclaimsFarmlandByDestroyingGrassOrForest.not]⟩

theorem art27_destruction_or_reclamation_barred (r : FactStatus) :
    art27PastureAndForestProtection.expected ⟨r, .established, .negated⟩ = .negated ∧
    art27PastureAndForestProtection.expected ⟨r, .negated, .established⟩ = .negated := by
  cases r <;> decide

theorem art27_pasture_and_forest_complete_iff (f : Art27PastureForestFacts) :
    art27PastureAndForestProtection.expected f = .established ↔
      f.rightsDeterminedByLaw = .established ∧
      f.destroysPastureOrForest = .negated ∧
      f.reclaimsFarmlandByDestroyingGrassOrForest = .negated := by
  rcases f with ⟨r, d, rec⟩
  cases r <;> cases d <;> cases rec <;> decide

/-- 第28条：依法管理和保护本地自然资源，并在法律和国家统一规划下对可由本地开发的资源优先合理开发利用。 -/
@[legal_model] structure Art28ResourceFacts where
  managedAndProtectedByLaw : FactStatus
  eligibleForLocalDevelopment : FactStatus
  followsLawAndNationalPlan : FactStatus
  rationalUtilization : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art28NaturalResourcePriority :
    LegalModel (Art28ResourceFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 28) "2"
       "民族自治地方的自治机关根据法律规定和国家的统一规划，对可以由本地方开发的自然资源，优先合理开发利用。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 28) "1"
          "民族自治地方的自治机关依照法律规定，管理和保护本地方的自然资源。",
        .relatedProvision, "第1款规定依法管理和保护本地自然资源。"⟩]
     conclusion := "第一项核查自然资源依法管理保护义务；第二项核查对可由本地方开发的资源在法律与国家统一规划下优先合理开发利用的权限条件。"
     scopeNote := "不可由本地开发或违背国家统一规划的自然资源不享有第2款本地优先开发权。"
     externalFacts := ["管理保护合规情况、资源是否可由本地开发、是否符合法律和国家统一规划、是否合理利用。"] },
   fun f =>
     (f.managedAndProtectedByLaw,
      FactStatus.all [f.eligibleForLocalDevelopment, f.followsLawAndNationalPlan, f.rationalUtilization])⟩

theorem art28_local_priority_requires_plan (f : Art28ResourceFacts) :
    (art28NaturalResourcePriority.expected f).1 = f.managedAndProtectedByLaw ∧
    ((art28NaturalResourcePriority.expected f).2 = .established ↔
      f.eligibleForLocalDevelopment = .established ∧
      f.followsLawAndNationalPlan = .established ∧
      f.rationalUtilization = .established) := by
  rcases f with ⟨m, e, p, r⟩
  refine ⟨rfl, ?_⟩
  cases e <;> cases p <;> cases r <;> simp [art28NaturalResourcePriority, FactStatus.all, FactStatus.and]

/-- 第29条：在国家计划指导下根据本地财力、物力和其他具体条件自主安排地方基本建设项目。 -/
@[legal_model] def art29CapitalConstruction :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 29) "1"
       "民族自治地方的自治机关在国家计划的指导下，根据本地方的财力、物力和其他具体条件，自主地安排地方基本建设项目。"
     methods := [.literal]
     conclusion := "自主安排地方基本建设项目须受国家计划指导、与本地财力物力等条件相匹配且限于地方项目范围。"
     scopeNote := "国家统一规划的重大基础设施项目另见第56条。"
     externalFacts := ["是否受国家计划指导、是否匹配本地财力物力条件、是否属地方基本建设项目。"] },
   fun underPlan matchesCapacity isLocalProject => FactStatus.all [underPlan, matchesCapacity, isLocalProject]⟩

theorem art29_construction_iff (p c l : FactStatus) :
    art29CapitalConstruction.expected p c l = .established ↔
      p = .established ∧ c = .established ∧ l = .established := by
  cases p <;> cases c <;> cases l <;> decide

/-- 第30条：自主管理隶属于本地方的企业、事业（与第68条未经同意不得改变隶属关系相呼应）。 -/
@[legal_model] def art30SubordinateEnterprises :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 30) "1"
       "民族自治地方的自治机关自主地管理隶属于本地方的企业、事业。"
     methods := [.literal]
     conclusion := "仅隶属于本民族自治地方的企业、事业适用自治机关的自主管理权；上级国家机关隶属企事业适用第67条。"
     scopeNote := "隶属关系非经自治机关同意不得由上级机关改变（第68条）。"
     externalFacts := ["该企业/事业是否隶属于本民族自治地方、管理行为是否依法进行。"] },
   fun subordinateToLocalArea lawfulManagement => subordinateToLocalArea.and lawfulManagement⟩

theorem art30_subordinate_only_iff (s l : FactStatus) :
    art30SubordinateEnterprises.expected s l = .established ↔
      s = .established ∧ l = .established := by
  cases s <;> cases l <;> decide

/-! ## 第31条：对外经贸、对外贸易口岸与边境贸易三档审批矩阵 -/

/-- 第31条明列的三类对外经济贸易活动。 -/
@[legal_model, legal_non_action] inductive ForeignTradeActivity where
  | generalForeignTrade
  | openForeignTradePort
  | borderTrade
  deriving DecidableEq, Repr

@[legal_model] def art31TradeActivityList : LegalModel (List ForeignTradeActivity) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 31) "1"
       "民族自治地方依照国家规定，可以开展对外经济贸易活动，经国务院批准，可以开辟对外贸易口岸。"
     methods := [.literal]
     conclusion := "第1款区分一般对外经济贸易活动与须经国务院批准的开辟对外贸易口岸。"
     scopeNote := "边境贸易另见第2款。" },
   [.generalForeignTrade, .openForeignTradePort]⟩

@[legal_model] def art31TradeActivityMapping : LegalModel.EnumerationMapping art31TradeActivityList where
  entries := [
    ("对外经济贸易活动", [.generalForeignTrade]),
    ("开辟对外贸易口岸", [.openForeignTradePort])]

@[legal_model] def art31BorderTradeList : LegalModel (List ForeignTradeActivity) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 31) "2"
       "与外国接壤的民族自治地方经国务院批准，开展边境贸易。"
     methods := [.literal]
     conclusion := "第2款规定开展边境贸易须同时满足与外国接壤且经国务院批准。"
     scopeNote := "内陆不接壤外国的民族自治地方不适用本款。" },
   [.borderTrade]⟩

@[legal_model] def art31BorderTradeMapping : LegalModel.EnumerationMapping art31BorderTradeList where
  entries := [("开展边境贸易", [.borderTrade])]

/-- 第31条第1—3款核验：一般外贸依国家规定即可；开辟口岸须国务院批准；边境贸易须同时满足“与外国接壤”与“国务院批准”；
合法开展后均享受国家优惠政策。 -/
@[legal_model] def art31ForeignAndBorderTrade :
    LegalModel (ForeignTradeActivity → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art31TradeActivityList.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨art31BorderTradeList.reading.source, .relatedProvision, "第2款为边境贸易增加与外国接壤和国务院批准两项前置条件。"⟩,
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 31) "3"
          "民族自治地方在对外经济贸易活动中，享受国家的优惠政策。",
        .relatedProvision, "第3款规定合法对外经贸活动享受国家优惠政策。"⟩]
     conclusion := "一般外贸须符合国家规定；开辟对外贸易口岸须符合国家规定并经国务院批准；边境贸易须与外国接壤且经国务院批准。"
     scopeNote := "不接壤外国的自治地方即使获其他一般授权，亦不符合第2款边境贸易法定前提。"
     externalFacts := ["活动类型、是否符合国家规定、是否与外国接壤、是否经国务院批准。"] },
   fun act followsStateRules bordersForeignCountry stateCouncilApproved =>
     match act with
     | .generalForeignTrade => followsStateRules
     | .openForeignTradePort => followsStateRules.and stateCouncilApproved
     | .borderTrade => FactStatus.all [followsStateRules, bordersForeignCountry, stateCouncilApproved]⟩

theorem art31_border_trade_requires_border_and_approval (s b a : FactStatus) :
    art31ForeignAndBorderTrade.expected .borderTrade s b a = .established ↔
      s = .established ∧ b = .established ∧ a = .established := by
  cases s <;> cases b <;> cases a <;> decide

theorem art31_foreign_and_border_trade_complete_iff (act : ForeignTradeActivity) (s b a : FactStatus) :
    art31ForeignAndBorderTrade.expected act s b a = .established ↔
      match act with
      | .generalForeignTrade => s = .established
      | .openForeignTradePort => s = .established ∧ a = .established
      | .borderTrade => s = .established ∧ b = .established ∧ a = .established := by
  cases act <;> cases s <;> cases b <;> cases a <;> decide

/-! ## 第32条：财政自治与预备费比例严格高于一般地区精确不等式 -/

/-- 第32条财政预算与预备费比例核验记录（精确自然数分子/分母，无浮点近似）。 -/
@[legal_model] structure Art32FiscalRecord where
  autonomousReserve : Nat
  autonomousBudget : Nat
  generalReserve : Nat
  generalBudget : Nat
  hasContingencyFund : Bool
  autonomousControlsLocalRevenueAndSurplus : Bool
  receivesTransferPaymentCare : Bool
  deriving DecidableEq, Repr

/-- 第32条第1—5款核验：独立财政自主使用收入及超收节余、设机动资金、享受规范转移支付照顾，
且预备费占预算比例严格高于一般地区（精确交叉相乘：`generalReserve * autonomousBudget < autonomousReserve * generalBudget`）。 -/
@[legal_model] def art32FiscalAutonomy : LegalModel (Art32FiscalRecord → Option Bool) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 32) "4"
       "民族自治地方的财政预算支出，按照国家规定，设机动资金，预备费在预算中所占比例高于一般地区。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 32) "1"
          "民族自治地方的财政是一级财政，是国家财政的组成部分。",
        .relatedProvision, "第1款确立一级财政地位。"⟩,
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 32) "2"
          "民族自治地方的自治机关有管理地方财政的自治权。凡是依照国家财政体制属于民族自治地方的财政收入，都应当由民族自治地方的自治机关自主地安排使用。",
        .relatedProvision, "第2款确立地方财政收入自主使用权。"⟩,
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 32) "3"
          "民族自治地方在全国统一的财政体制下，通过国家实行的规范的财政转移支付制度，享受上级财政的照顾。",
        .relatedProvision, "第3款规定规范财政转移支付照顾。"⟩,
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 32) "5"
          "民族自治地方的自治机关在执行财政预算过程中，自行安排使用收入的超收和支出的节余资金。",
        .relatedProvision, "第5款规定超收与节余自主安排使用。"⟩]
     conclusion := "预算总额非零且预备费不超预算时，须同时设机动资金、自主管理本地收入与超收节余、落实转移支付照顾，且预备费占比严格高于一般地区；预算基数为零或预备费超预算时返回 `none`。"
     scopeNote := "采用精确整数交叉相乘比较有理数比例，彻底避免浮点误差；“高于”取严格大于（相等不满足）。"
     externalFacts := ["自治地方与一般地区预算总额及预备费额、机动资金设置与收入自主使用事实。"] },
   fun r =>
     if r.autonomousBudget == 0 || r.generalBudget == 0 ||
        r.autonomousReserve > r.autonomousBudget || r.generalReserve > r.generalBudget then
       none
     else
       let higherReserveRatio :=
         decide (r.generalReserve * r.autonomousBudget < r.autonomousReserve * r.generalBudget)
       some (r.hasContingencyFund && r.autonomousControlsLocalRevenueAndSurplus &&
         r.receivesTransferPaymentCare && higherReserveRatio)⟩

/-- 预备费比例严格高于一般地区边界定理：相同比例（`ar / ab = gr / gb`）不满足“高于”，严格大于方满足。 -/
theorem art32_equal_reserve_ratio_insufficient (r b : Nat) (hb : 0 < b) (hr : r ≤ b) :
    art32FiscalAutonomy.expected ⟨r, b, r, b, true, true, true⟩ = some false := by
  simp [art32FiscalAutonomy, Nat.ne_of_gt hb, Nat.not_lt.mpr hr, Nat.lt_irrefl]

theorem art32_higher_reserve_ratio_passes :
    art32FiscalAutonomy.expected ⟨3, 100, 2, 100, true, true, true⟩ = some true ∧
    art32FiscalAutonomy.expected ⟨2, 100, 2, 100, true, true, true⟩ = some false ∧
    art32FiscalAutonomy.expected ⟨3, 0, 2, 100, true, true, true⟩ = none := by
  decide

theorem art32_fiscal_autonomy_complete_iff (r : Art32FiscalRecord) :
    (art32FiscalAutonomy.expected r = none ↔
      r.autonomousBudget = 0 ∨ r.generalBudget = 0 ∨
      r.autonomousReserve > r.autonomousBudget ∨ r.generalReserve > r.generalBudget) ∧
    (art32FiscalAutonomy.expected r = some true ↔
      r.autonomousBudget ≠ 0 ∧ r.generalBudget ≠ 0 ∧
      r.autonomousReserve ≤ r.autonomousBudget ∧ r.generalReserve ≤ r.generalBudget ∧
      r.hasContingencyFund = true ∧
      r.autonomousControlsLocalRevenueAndSurplus = true ∧
      r.receivesTransferPaymentCare = true ∧
      r.generalReserve * r.autonomousBudget < r.autonomousReserve * r.generalBudget) := by
  rcases r with ⟨ar, ab, gr, gb, hc, ha, ht⟩
  by_cases hbad : ab = 0 ∨ gb = 0 ∨ ar > ab ∨ gr > gb
  · have hcond : ((ab == 0) || (gb == 0) || decide (ar > ab) || decide (gr > gb)) = true := by
      rcases hbad with h | h | h | h <;> simp [h]
    refine ⟨?_, ?_⟩
    · simp only [art32FiscalAutonomy, hcond, ↓reduceIte, true_iff]
      exact hbad
    · simp only [art32FiscalAutonomy, hcond, ↓reduceIte, reduceCtorEq, false_iff]
      rintro ⟨hab, hgb, har, hgr, _⟩
      omega
  · have hab : ab ≠ 0 := by omega
    have hgb : gb ≠ 0 := by omega
    have har : ar ≤ ab := by omega
    have hgr : gr ≤ gb := by omega
    refine ⟨by simp [art32FiscalAutonomy, hab, hgb, Nat.not_lt.mpr har, Nat.not_lt.mpr hgr], ?_⟩
    by_cases hlt : gr * ab < ar * gb <;>
      cases hc <;> cases ha <;> cases ht <;>
      simp [art32FiscalAutonomy, hab, hgb, har, hgr, hlt]

/-! ## 第33条与第34条：开支定额分级报备/报批 与 税收减免跨级不对称 -/

/-- 第33条：各项开支标准、定员、定额补充规定和具体办法。
自治区须报国务院备案；自治州、自治县须报省、自治区、直辖市人民政府批准。 -/
@[legal_model] def art33SpendingStandards :
    LegalModel (FiscalTier → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art33TierList.reading.source
     methods := [.literal]
     conclusion := "制定开支标准、定员、定额补充规定均须根据国家原则并结合当地实际；自治区报国务院备案，自治州和自治县须报省级人民政府批准。"
     scopeNote := "备案与批准法律性质不同：自治区不以国务院批准为前提，自治州、自治县未经省级政府批准不得生效。"
     externalFacts := ["自治地方层级、是否遵循国家原则、是否结合当地实际、是否报国务院备案、是否获省级政府批准。"] },
   fun tier followsStatePrinciples fitsLocalReality filedWithStateCouncil approvedByProvincialGov =>
     let base := followsStatePrinciples.and fitsLocalReality
     match tier with
     | .autonomousRegion => base.and filedWithStateCouncil
     | .autonomousPrefecture | .autonomousCounty => base.and approvedByProvincialGov⟩

/-- 第34条减税免税核验事实。 -/
@[legal_model] structure Art34TaxFacts where
  tier : FiscalTier
  reservedForNationalUnifiedApproval : Bool
  belongsToLocalFiscalRevenue : FactStatus
  warrantsTaxPreference : FactStatus
  approvedByProvincialGov : FactStatus
  deriving DecidableEq, Repr

/-- 第34条：执行国家税法时的地方减免税权。
1. 属于“应由国家统一审批的减免税收项目”的一律禁止地方减免；
2. 须属于地方财政收入且需要从税收上加以照顾和鼓励；
3. 自治州、自治县须报省、自治区、直辖市人民政府批准；而第34条原文未对自治区附加国务院批准或备案要求。 -/
@[legal_model] def art34LocalTaxExemption : LegalModel (Art34TaxFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 34) "1"
       "民族自治地方的自治机关在执行国家税法的时候，除应由国家统一审批的减免税收项目以外，对属于地方财政收入的某些需要从税收上加以照顾和鼓励的，可以实行减税或者免税。自治州、自治县决定减税或者免税，须报省、自治区、直辖市人民政府批准。"
     methods := [.literal]
     conclusion := "国家统一审批减免项目绝对排除；地方财政收入项目确需照顾鼓励时，自治州、自治县须报省级政府批准，而本条对自治区未设上级批准或备案程序。"
     scopeNote := "仅忠实反映本条2001年自身授权文本；后续单行税法（例如《企业所得税法》第29条仅限企业所得税的地方分享部分并支持自治州、自治县报省级政府批准）对具体税种的特别权限限制仅作跨法衔接提示，不能据此推及所有税种的处理，须逐税种另核。"
     externalFacts := ["自治地方层级、是否属国家统一审批项目、是否属地方财政收入、是否需照顾鼓励及省级政府批准事实。"] },
   fun f =>
     if f.reservedForNationalUnifiedApproval then .negated
     else
       let base := f.belongsToLocalFiscalRevenue.and f.warrantsTaxPreference
       match f.tier with
       | .autonomousRegion => base
       | .autonomousPrefecture | .autonomousCounty => base.and f.approvedByProvincialGov⟩

/-- 第33条与第34条跨条程序不对称定理：
1. 国家统一审批税收减免项目绝对排除；
2. 对自治区而言，第33条开支标准补充规定在未报国务院备案时为否定，而第34条地方减免税在满足本地财政收入与照顾前提后无需国务院备案或省级批准即为已证实；
3. 对自治州、自治县而言，第33条与第34条均严格要求省级人民政府批准。 -/
theorem art33_spending_standards_iff (t : FiscalTier) (s l f a : FactStatus) :
    art33SpendingStandards.expected t s l f a = .established ↔
      s = .established ∧ l = .established ∧
      (if t = .autonomousRegion then f = .established else a = .established) := by
  cases t <;> cases s <;> cases l <;> cases f <;> cases a <;> decide

theorem art33_vs_art34_tier_asymmetry (t : FiscalTier) (l w a : FactStatus) :
    art34LocalTaxExemption.expected ⟨t, true, l, w, a⟩ = .negated ∧
    art33SpendingStandards.expected .autonomousRegion .established .established .negated .negated = .negated ∧
    art34LocalTaxExemption.expected ⟨.autonomousRegion, false, .established, .established, .negated⟩ = .established ∧
    art34LocalTaxExemption.expected ⟨.autonomousPrefecture, false, .established, .established, .negated⟩ = .negated ∧
    art34LocalTaxExemption.expected ⟨.autonomousCounty, false, .established, .established, .negated⟩ = .negated := by
  cases t <;> cases l <;> cases w <;> cases a <;> decide

theorem art34_local_tax_exemption_complete_iff (f : Art34TaxFacts) :
    art34LocalTaxExemption.expected f = .established ↔
      f.reservedForNationalUnifiedApproval = false ∧
      f.belongsToLocalFiscalRevenue = .established ∧
      f.warrantsTaxPreference = .established ∧
      (f.tier ≠ .autonomousRegion → f.approvedByProvincialGov = .established) := by
  rcases f with ⟨t, r, l, w, a⟩
  cases t <;> cases r <;> cases l <;> cases w <;> cases a <;> decide

/-! ## 第35条：地方商业银行与城乡信用合作组织 -/

/-- 第35条明列的可依法设立的两类地方金融机构。 -/
@[legal_model, legal_non_action] inductive LocalFinancialInstitution where
  | localCommercialBank
  | urbanRuralCreditCooperative
  deriving DecidableEq, Repr

@[legal_model] def art35InstitutionList : LegalModel (List LocalFinancialInstitution) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 35) "1"
       "民族自治地方根据本地方经济和社会发展的需要，可以依照法律规定设立地方商业银行和城乡信用合作组织。"
     methods := [.literal]
     conclusion := "第35条列明地方商业银行与城乡信用合作组织两类可依法设立的地方金融机构。"
     scopeNote := "具体设立资本金与金融监管审批须另依《商业银行法》等法律执行。" },
   [.localCommercialBank, .urbanRuralCreditCooperative]⟩

@[legal_model] def art35InstitutionMapping : LegalModel.EnumerationMapping art35InstitutionList where
  entries := [
    ("地方商业银行", [.localCommercialBank]),
    ("城乡信用合作组织", [.urbanRuralCreditCooperative])]

/-- 第35条：根据本地经济社会发展需要并依照法律规定设立地方商业银行或城乡信用合作组织。 -/
@[legal_model] def art35LocalBanking :
    LegalModel (LocalFinancialInstitution → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art35InstitutionList.reading.source
     methods := [.literal]
     conclusion := "设立地方商业银行或城乡信用合作组织须同时具备本地经济社会发展需要并符合法律规定。"
     scopeNote := "未依法定金融审批条件设立的仍不合法。"
     externalFacts := ["机构类型、本地经济社会发展需要及是否符合金融法律规定。"] },
   fun inst localNeed followsLaw =>
     if art35InstitutionList.expected.contains inst then localNeed.and followsLaw else .undetermined⟩

theorem art35_banking_iff (i : LocalFinancialInstitution) (n l : FactStatus) :
    art35LocalBanking.expected i n l = .established ↔ n = .established ∧ l = .established := by
  cases i <;> cases n <;> cases l <;> decide

-- 回归检验
example : art24PublicSecurityForces.expected .established .established .established = .established := by decide
example : art31ForeignAndBorderTrade.expected .openForeignTradePort .established .negated .established = .established := by decide
example : art31ForeignAndBorderTrade.expected .borderTrade .established .negated .established = .negated := by decide

end CnLaw.Semantics.Constitutional.DeputiesAndRegionalAutonomy.AutonomyGovernanceEconomy
