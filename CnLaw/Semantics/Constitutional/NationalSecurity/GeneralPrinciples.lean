import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans

/-!
# 《中华人民共和国国家安全法》总则与施行规则（第 1–14、84 条）

- 正式法名：《中华人民共和国国家安全法》（全国目录 `cn_02_040`）
- 版本与生效：2015 年 7 月 1 日第十二届全国人民代表大会常务委员会第十五次会议通过，同日公布施行（中华人民共和国主席令第二十九号）
  （官方全文见中国人大网 `http://www.npc.gov.cn/npc/c2/c10134/201905/t20190521_259980.html`，固定镜像 `lexifina/china-law@8cfb75cf/法律/国家安全法`）
- 已建模条款：第一章总则（第 1–14 条）与第七章附则（第 84 条），共 15 条；与既有 `Duties.lean`、`Assistance.lean` 互补且零重复。
- 阅读导航：
  1. 立法目的、国家安全双要件法定定义与总体国家安全观（第 1–3 条）
  2. 党的领导体制、中央国家安全领导机构四项职责与国家安全战略（第 4–6 条）
  3. 国家安全工作四项基本原则：法治人权、统筹协调、预防与专门/群众结合、国际合作（第 7–10 条）
  4. 普遍维护义务主体范围、表彰奖励、双轨法律责任、全民国家安全教育日与施行日（第 11–14、84 条）
  5. 跨条文主体边界证明（第 11 条第 1 款“中华人民共和国公民”与第 13 条第 2 款“任何个人和组织”）
- 共用计算口径与边界：
  - 所有需外部认定的事实与评价均采用三态 `CnLaw.Organization.FactStatus`，未查明保持 `.undetermined`，绝不将未决静默折叠为肯定或否定；各条定理同步刻画 `= .established` 与 `= .negated` 充要条件以数学锁定 `.undetermined` 不塌缩。
  - 日期严格采用 `CnLaw.TimePeriod.Ymd` 公历日期并校验 `Ymd.valid`，不做天数近似。
  - 本模块仅刻画法定规范要件与边界，不替代个案事实认定或具体刑行政责任量罚。
-/

namespace CnLaw.Semantics.Constitutional.NationalSecurity.GeneralPrinciples

open CnLaw CnLaw.Organization CnLaw.LegalModel CnLaw.LawSource CnLaw.Interpretation CnLaw.TimePeriod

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

/-! ## 一、立法目的、国家安全定义与总体国家安全观（第 1–3 条） -/

/-- 第 1 条明列的五组立法保护目的。 -/
@[legal_model, legal_non_action] inductive LegislativeGoal where
  | nationalSecurity
  | peoplesDemocraticDictatorshipAndSocialism
  | fundamentalInterestsOfPeople
  | reformOpeningAndModernization
  | nationalRejuvenation
  deriving DecidableEq, Repr

@[legal_model] def art1Goals : LegalModel (List LegislativeGoal) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 1 "1"
    "为了维护国家安全，保卫人民民主专政的政权和中国特色社会主义制度，保护人民的根本利益，保障改革开放和社会主义现代化建设的顺利进行，实现中华民族伟大复兴，根据宪法，制定本法。").literalModel
    "第 1 条明列五组核心立法目的并以宪法为制定依据。"
    "仅识别立法目的明列项，不直接创设具体处罚或强制措施授权。"
    [.nationalSecurity, .peoplesDemocraticDictatorshipAndSocialism,
     .fundamentalInterestsOfPeople, .reformOpeningAndModernization, .nationalRejuvenation]

@[legal_model] def art1GoalsMapping : EnumerationMapping art1Goals :=
  art1Goals.mapAtoms
    [("维护国家安全", .nationalSecurity),
     ("保卫人民民主专政的政权和中国特色社会主义制度", .peoplesDemocraticDictatorshipAndSocialism),
     ("保护人民的根本利益", .fundamentalInterestsOfPeople),
     ("保障改革开放和社会主义现代化建设的顺利进行", .reformOpeningAndModernization),
     ("实现中华民族伟大复兴", .nationalRejuvenation)]

/-- 第 1 条规范依宪性审查：须具备宪法依据且指向至少一项法定目的。 -/
@[legal_model] structure PurposeBasisFacts where
  constitutionalBasis : FactStatus
  alignedGoal : LegislativeGoal → FactStatus

@[legal_model] def art1PurposeBasis : LegalModel (PurposeBasisFacts → FactStatus) :=
  art1Goals.withExpected
    (fun f => f.constitutionalBasis.and
      (art1Goals.expected.foldr (fun g acc => (f.alignedGoal g).or acc) .negated))
    (conclusion := "制定与解释本法须立足宪法依据并指向第 1 条明列立法目的。")
    (scopeNote := "仅检验规范目的与依宪依据要件，不替代具体条款构成要件。")

theorem art1_purpose_requires_constitution_and_goal (f : PurposeBasisFacts) :
    (art1PurposeBasis.expected f = .established ↔
      f.constitutionalBasis = .established ∧
      (∃ g ∈ art1Goals.expected, f.alignedGoal g = .established)) ∧
    (art1PurposeBasis.expected f = .negated ↔
      f.constitutionalBasis = .negated ∨
      (∀ g ∈ art1Goals.expected, f.alignedGoal g = .negated)) := by
  change (f.constitutionalBasis.and
      ((f.alignedGoal .nationalSecurity).or
        ((f.alignedGoal .peoplesDemocraticDictatorshipAndSocialism).or
          ((f.alignedGoal .fundamentalInterestsOfPeople).or
            ((f.alignedGoal .reformOpeningAndModernization).or
              ((f.alignedGoal .nationalRejuvenation).or .negated))))) = .established ↔ _) ∧
    (f.constitutionalBasis.and
      ((f.alignedGoal .nationalSecurity).or
        ((f.alignedGoal .peoplesDemocraticDictatorshipAndSocialism).or
          ((f.alignedGoal .fundamentalInterestsOfPeople).or
            ((f.alignedGoal .reformOpeningAndModernization).or
              ((f.alignedGoal .nationalRejuvenation).or .negated))))) = .negated ↔ _)
  constructor
  · rw [FactStatus.and_eq_established_iff]
    simp only [or_eq_established_iff, art1Goals, SourceText.literalModel, LegalModel.literal,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp]
    simp
  · rw [and_eq_negated_iff]
    simp only [FactStatus.or_eq_negated_iff, art1Goals, SourceText.literalModel, LegalModel.literal,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp

/-- 第 2 条国家安全定义保护的六类核心利益。 -/
@[legal_model, legal_non_action] inductive CoreNationalInterest where
  | statePower
  | sovereignty
  | unityAndTerritorialIntegrity
  | peoplesWellbeing
  | sustainableDevelopment
  | otherMajorInterests
  deriving DecidableEq, Repr

@[legal_model] def art2CoreInterests : LegalModel (List CoreNationalInterest) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 2 "1"
    "国家安全是指国家政权、主权、统一和领土完整、人民福祉、经济社会可持续发展和国家其他重大利益相对处于没有危险和不受内外威胁的状态，以及保障持续安全状态的能力。").literalModel
    "第 2 条列举国家安全涵摄的六项核心国家利益。"
    "仅刻画法定核心利益分类；“国家其他重大利益”为开放兜底项，须另行外部核定。"
    [.statePower, .sovereignty, .unityAndTerritorialIntegrity,
     .peoplesWellbeing, .sustainableDevelopment, .otherMajorInterests]

@[legal_model] def art2CoreInterestsMapping : EnumerationMapping art2CoreInterests :=
  art2CoreInterests.mapAtoms
    [("国家政权", .statePower),
     ("主权", .sovereignty),
     ("统一和领土完整", .unityAndTerritorialIntegrity),
     ("人民福祉", .peoplesWellbeing),
     ("经济社会可持续发展", .sustainableDevelopment),
     ("国家其他重大利益", .otherMajorInterests)]

/-- 第 2 条“国家安全”双要件评估输入：须同时满足相对无险无内外威胁状态与持续保障能力。 -/
@[legal_model] structure NationalSecurityStateFacts where
  interestNoDanger : CoreNationalInterest → FactStatus
  interestFreeFromInternalExternalThreat : CoreNationalInterest → FactStatus
  sustainedSafeguardCapability : FactStatus

@[legal_model] def art2NationalSecurityState : LegalModel (NationalSecurityStateFacts → FactStatus) :=
  art2CoreInterests.withExpected
    (fun f =>
      let allSafe := FactStatus.all (art2CoreInterests.expected.map fun i =>
        (f.interestNoDanger i).and (f.interestFreeFromInternalExternalThreat i))
      allSafe.and f.sustainedSafeguardCapability)
    (conclusion := "国家安全由“六类核心利益相对处于无危险且不受内外威胁的状态”与“保障持续安全状态的能力”共同构成，二者缺一不可。")
    (scopeNote := "仅刻画第 2 条双要件逻辑结构，具体安全态势与能力评估须外部核定。")

theorem art2_national_security_dual_limb_iff (f : NationalSecurityStateFacts) :
    (art2NationalSecurityState.expected f = .established ↔
      (∀ i ∈ art2CoreInterests.expected,
        f.interestNoDanger i = .established ∧
        f.interestFreeFromInternalExternalThreat i = .established) ∧
      f.sustainedSafeguardCapability = .established) ∧
    (art2NationalSecurityState.expected f = .negated ↔
      (∃ i ∈ art2CoreInterests.expected,
        f.interestNoDanger i = .negated ∨
        f.interestFreeFromInternalExternalThreat i = .negated) ∨
      f.sustainedSafeguardCapability = .negated) := by
  change ((FactStatus.all (art2CoreInterests.expected.map fun i =>
      (f.interestNoDanger i).and (f.interestFreeFromInternalExternalThreat i))).and
      f.sustainedSafeguardCapability = .established ↔ _) ∧
    ((FactStatus.all (art2CoreInterests.expected.map fun i =>
      (f.interestNoDanger i).and (f.interestFreeFromInternalExternalThreat i))).and
      f.sustainedSafeguardCapability = .negated ↔ _)
  constructor
  · rw [FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff]
    constructor
    · rintro ⟨hall, hcap⟩
      refine ⟨fun i hi => (FactStatus.and_eq_established_iff _ _).mp (hall _ (List.mem_map_of_mem hi)), hcap⟩
    · rintro ⟨hall, hcap⟩
      refine ⟨fun x hx => ?_, hcap⟩
      rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
      exact (FactStatus.and_eq_established_iff _ _).mpr (hall i hi)
  · rw [and_eq_negated_iff, all_eq_negated_iff]
    constructor
    · rintro (⟨x, hx, hneg⟩ | hcap)
      · rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
        exact Or.inl ⟨i, hi, (and_eq_negated_iff _ _).mp hneg⟩
      · exact Or.inr hcap
    · rintro (⟨i, hi, hneg⟩ | hcap)
      · exact Or.inl ⟨_, List.mem_map_of_mem hi, (and_eq_negated_iff _ _).mpr hneg⟩
      · exact Or.inr hcap

theorem art2_capability_alone_insufficient (f : NationalSecurityStateFacts)
    (i : CoreNationalInterest) (hi : i ∈ art2CoreInterests.expected)
    (hThreat : f.interestFreeFromInternalExternalThreat i = .negated) :
    art2NationalSecurityState.expected f = .negated :=
  (art2_national_security_dual_limb_iff f).2.mpr (Or.inl ⟨i, hi, Or.inr hThreat⟩)

/-- 第 3 条总体国家安全观的五项支柱定位。 -/
@[legal_model, legal_non_action] inductive HolisticSecurityPillar where
  | peopleSecurityPurpose
  | politicalSecurityFoundation
  | economicSecurityBasis
  | militaryCulturalSocialGuarantee
  | internationalSecuritySupport
  deriving DecidableEq, Repr

@[legal_model] def art3Pillars : LegalModel (List HolisticSecurityPillar) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 3 "1"
    "国家安全工作应当坚持总体国家安全观，以人民安全为宗旨，以政治安全为根本，以经济安全为基础，以军事、文化、社会安全为保障，以促进国际安全为依托，维护各领域国家安全，构建国家安全体系，走中国特色国家安全道路。").literalModel
    "第 3 条确立总体国家安全观的五项支柱定位。"
    "仅识别五项支柱结构，不替代各领域具体规范要件。"
    [.peopleSecurityPurpose, .politicalSecurityFoundation, .economicSecurityBasis,
     .militaryCulturalSocialGuarantee, .internationalSecuritySupport]

@[legal_model] def art3PillarsMapping : EnumerationMapping art3Pillars :=
  art3Pillars.mapAtoms
    [("以人民安全为宗旨", .peopleSecurityPurpose),
     ("以政治安全为根本", .politicalSecurityFoundation),
     ("以经济安全为基础", .economicSecurityBasis),
     ("以军事、文化、社会安全为保障", .militaryCulturalSocialGuarantee),
     ("以促进国际安全为依托", .internationalSecuritySupport)]

@[legal_model] structure HolisticWorkFacts where
  pillarUpheld : HolisticSecurityPillar → FactStatus
  buildsSecuritySystem : FactStatus

@[legal_model] def art3HolisticCompliance : LegalModel (HolisticWorkFacts → FactStatus) :=
  art3Pillars.withExpected
    (fun f =>
      (FactStatus.all (art3Pillars.expected.map f.pillarUpheld)).and f.buildsSecuritySystem)
    (conclusion := "坚持总体国家安全观须同时贯彻五项支柱并构建国家安全体系。")
    (scopeNote := "仅判定工作原则符合性，不直接推导具体行政或司法权限。")

theorem art3_holistic_compliance_iff (f : HolisticWorkFacts) :
    (art3HolisticCompliance.expected f = .established ↔
      (∀ p ∈ art3Pillars.expected, f.pillarUpheld p = .established) ∧
      f.buildsSecuritySystem = .established) ∧
    (art3HolisticCompliance.expected f = .negated ↔
      (∃ p ∈ art3Pillars.expected, f.pillarUpheld p = .negated) ∨
      f.buildsSecuritySystem = .negated) := by
  change ((FactStatus.all (art3Pillars.expected.map f.pillarUpheld)).and f.buildsSecuritySystem = .established ↔ _) ∧
    ((FactStatus.all (art3Pillars.expected.map f.pillarUpheld)).and f.buildsSecuritySystem = .negated ↔ _)
  constructor
  · rw [FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff]
    constructor
    · rintro ⟨h, hs⟩; exact ⟨fun p hp => h _ (List.mem_map_of_mem hp), hs⟩
    · rintro ⟨h, hs⟩; refine ⟨fun x hx => ?_, hs⟩; rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩; exact h p hp
  · rw [and_eq_negated_iff, all_eq_negated_iff]
    constructor
    · rintro (⟨x, hx, hneg⟩ | hs)
      · rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩; exact Or.inl ⟨p, hp, hneg⟩
      · exact Or.inr hs
    · rintro (⟨p, hp, hneg⟩ | hs)
      · exact Or.inl ⟨_, List.mem_map_of_mem hp, hneg⟩
      · exact Or.inr hs

/-! ## 二、领导体制、中央国家安全领导机构与国家安全战略（第 4–6 条） -/

@[legal_model] structure LeadershipSystemFacts where
  cpcLeadership : FactStatus
  centralizedUnified : FactStatus
  efficientAuthoritative : FactStatus

@[legal_model] def art4LeadershipSystem : LegalModel (LeadershipSystemFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 4 "1"
    "坚持中国共产党对国家安全工作的领导，建立集中统一、高效权威的国家安全领导体制。").literalModel
    "第 4 条要求同时坚持中国共产党对国家安全工作的领导与建立集中统一、高效权威的国家安全领导体制。"
    "仅刻画领导体制规范要件，不涉及具体机关内部议事细则。"
    (fun f => FactStatus.all [f.cpcLeadership, f.centralizedUnified, f.efficientAuthoritative])

theorem art4_leadership_system_iff (f : LeadershipSystemFacts) :
    (art4LeadershipSystem.expected f = .established ↔
      f.cpcLeadership = .established ∧
      f.centralizedUnified = .established ∧
      f.efficientAuthoritative = .established) ∧
    (art4LeadershipSystem.expected f = .negated ↔
      f.cpcLeadership = .negated ∨
      f.centralizedUnified = .negated ∨
      f.efficientAuthoritative = .negated) := by
  change (FactStatus.all _ = .established ↔ _) ∧ (FactStatus.all _ = .negated ↔ _)
  exact ⟨by rw [FactStatus.all_eq_established_iff]; simp, by rw [all_eq_negated_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]⟩

/-- 第 5 条中央国家安全领导机构的四项法定职责。 -/
@[legal_model, legal_non_action] inductive CentralLeadershipDuty where
  | decisionAndCoordination
  | strategyAndMajorPolicies
  | majorMattersAndWorkCoordination
  | ruleOfLawConstruction
  deriving DecidableEq, Repr

@[legal_model] def art5CentralDuties : LegalModel (List CentralLeadershipDuty) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 5 "1"
    "中央国家安全领导机构负责国家安全工作的决策和议事协调，研究制定、指导实施国家安全战略和有关重大方针政策，统筹协调国家安全重大事项和重要工作，推动国家安全法治建设。").literalModel
    "第 5 条明列中央国家安全领导机构的四项职责。"
    "仅识别法定职责清单，不替代宪法及第 35–38 条对其他国家机关职权的划分。"
    [.decisionAndCoordination, .strategyAndMajorPolicies,
     .majorMattersAndWorkCoordination, .ruleOfLawConstruction]

@[legal_model] def art5CentralDutiesMapping : EnumerationMapping art5CentralDuties :=
  art5CentralDuties.mapAtoms
    [("国家安全工作的决策和议事协调", .decisionAndCoordination),
     ("研究制定、指导实施国家安全战略和有关重大方针政策", .strategyAndMajorPolicies),
     ("统筹协调国家安全重大事项和重要工作", .majorMattersAndWorkCoordination),
     ("推动国家安全法治建设", .ruleOfLawConstruction)]

@[legal_model] structure CentralOrganActionFacts where
  isCentralLeadershipOrgan : FactStatus
  duty : CentralLeadershipDuty
  lawfulProcess : FactStatus

@[legal_model] def art5CentralCompetence : LegalModel (CentralOrganActionFacts → FactStatus) :=
  art5CentralDuties.withExpected
    (fun f =>
      let listed := FactStatus.ofBool (art5CentralDuties.expected.contains f.duty)
      FactStatus.all [f.isCentralLeadershipOrgan, listed, f.lawfulProcess])
    (conclusion := "主体须为中央国家安全领导机构、事项落入四项明列职责且依法履行。")
    (scopeNote := "仅核对第 5 条明列职责范围，不推断其他国家机关无权履行各自法定职责。")

theorem art5_central_competence_iff (f : CentralOrganActionFacts) :
    (art5CentralCompetence.expected f = .established ↔
      f.isCentralLeadershipOrgan = .established ∧ f.lawfulProcess = .established) ∧
    (art5CentralCompetence.expected f = .negated ↔
      f.isCentralLeadershipOrgan = .negated ∨ f.lawfulProcess = .negated) := by
  have hmem : art5CentralDuties.expected.contains f.duty = true := by cases f.duty <;> decide
  change (FactStatus.all [f.isCentralLeadershipOrgan, FactStatus.ofBool (art5CentralDuties.expected.contains f.duty), f.lawfulProcess] = .established ↔ _) ∧
    (FactStatus.all [f.isCentralLeadershipOrgan, FactStatus.ofBool (art5CentralDuties.expected.contains f.duty), f.lawfulProcess] = .negated ↔ _)
  rw [hmem]
  exact ⟨by rw [FactStatus.all_eq_established_iff]; simp [FactStatus.ofBool],
         by rw [all_eq_negated_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, FactStatus.ofBool, reduceCtorEq, false_or]⟩

/-- 第 6 条国家安全战略必须明确的四项内容要素。 -/
@[legal_model, legal_non_action] inductive StrategyElement where
  | guidingPrinciples
  | mediumLongTermGoals
  | keyFieldPolicies
  | workTasksAndMeasures
  deriving DecidableEq, Repr

@[legal_model] def art6StrategyElements : LegalModel (List StrategyElement) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 6 "1"
    "国家制定并不断完善国家安全战略，全面评估国际、国内安全形势，明确国家安全战略的指导方针、中长期目标、重点领域的国家安全政策、工作任务和措施。").literalModel
    "第 6 条列举国家安全战略须明确的四项要素。"
    "仅识别战略法定组成要素，不评估具体战略文本优劣。"
    [.guidingPrinciples, .mediumLongTermGoals, .keyFieldPolicies, .workTasksAndMeasures]

@[legal_model] def art6StrategyElementsMapping : EnumerationMapping art6StrategyElements :=
  art6StrategyElements.mapAtoms
    [("指导方针", .guidingPrinciples),
     ("中长期目标", .mediumLongTermGoals),
     ("重点领域的国家安全政策", .keyFieldPolicies),
     ("工作任务和措施", .workTasksAndMeasures)]

@[legal_model] structure StrategyCompletenessFacts where
  internationalAssessed : FactStatus
  domesticAssessed : FactStatus
  elementSpecified : StrategyElement → FactStatus

@[legal_model] def art6StrategyComplete : LegalModel (StrategyCompletenessFacts → FactStatus) :=
  art6StrategyElements.withExpected
    (fun f =>
      (f.internationalAssessed.and f.domesticAssessed).and
        (FactStatus.all (art6StrategyElements.expected.map f.elementSpecified)))
    (conclusion := "完备的国家安全战略须同时完成国际与国内安全形势全面评估并明确全部四项战略要素。")
    (scopeNote := "仅核对第 6 条法定要素完整性，不规定战略修订周期。")

theorem art6_strategy_complete_iff (f : StrategyCompletenessFacts) :
    (art6StrategyComplete.expected f = .established ↔
      f.internationalAssessed = .established ∧
      f.domesticAssessed = .established ∧
      (∀ e ∈ art6StrategyElements.expected, f.elementSpecified e = .established)) ∧
    (art6StrategyComplete.expected f = .negated ↔
      f.internationalAssessed = .negated ∨
      f.domesticAssessed = .negated ∨
      (∃ e ∈ art6StrategyElements.expected, f.elementSpecified e = .negated)) := by
  change ((f.internationalAssessed.and f.domesticAssessed).and
      (FactStatus.all (art6StrategyElements.expected.map f.elementSpecified)) = .established ↔ _) ∧
    ((f.internationalAssessed.and f.domesticAssessed).and
      (FactStatus.all (art6StrategyElements.expected.map f.elementSpecified)) = .negated ↔ _)
  constructor
  · rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff]
    constructor
    · rintro ⟨⟨hi, hd⟩, he⟩; exact ⟨hi, hd, fun e hmem => he _ (List.mem_map_of_mem hmem)⟩
    · rintro ⟨hi, hd, he⟩; refine ⟨⟨hi, hd⟩, fun x hx => ?_⟩; rcases List.mem_map.mp hx with ⟨e, hmem, rfl⟩; exact he e hmem
  · rw [and_eq_negated_iff, and_eq_negated_iff, all_eq_negated_iff]
    constructor
    · rintro ((hi | hd) | ⟨x, hx, hneg⟩)
      · exact Or.inl hi
      · exact Or.inr (Or.inl hd)
      · rcases List.mem_map.mp hx with ⟨e, hmem, rfl⟩; exact Or.inr (Or.inr ⟨e, hmem, hneg⟩)
    · rintro (hi | hd | ⟨e, hmem, hneg⟩)
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hd)
      · exact Or.inr ⟨_, List.mem_map_of_mem hmem, hneg⟩

/-! ## 三、国家安全工作四项基本原则（第 7–10 条） -/

@[legal_model] structure RuleOfLawPrincipleFacts where
  obeysConstitutionAndLaws : FactStatus
  upholdsSocialistRuleOfLaw : FactStatus
  respectsProtectsHumanRights : FactStatus
  protectsCitizenRightsFreedoms : FactStatus

@[legal_model] def art7RuleOfLawCompliance : LegalModel (RuleOfLawPrincipleFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 7 "1"
    "维护国家安全，应当遵守宪法和法律，坚持社会主义法治原则，尊重和保障人权，依法保护公民的权利和自由。").literalModel
    "维护国家安全须同时满足遵守宪法法律、坚持社会主义法治原则、尊重保障人权及依法保护公民权利自由四项底线。"
    "与第 43 条、第 83 条共同构成合法性审查基准；单一项被否定即不合第 7 条要求。"
    (fun f => FactStatus.all [f.obeysConstitutionAndLaws, f.upholdsSocialistRuleOfLaw,
      f.respectsProtectsHumanRights, f.protectsCitizenRightsFreedoms])

theorem art7_rule_of_law_iff (f : RuleOfLawPrincipleFacts) :
    (art7RuleOfLawCompliance.expected f = .established ↔
      f.obeysConstitutionAndLaws = .established ∧
      f.upholdsSocialistRuleOfLaw = .established ∧
      f.respectsProtectsHumanRights = .established ∧
      f.protectsCitizenRightsFreedoms = .established) ∧
    (art7RuleOfLawCompliance.expected f = .negated ↔
      f.obeysConstitutionAndLaws = .negated ∨
      f.upholdsSocialistRuleOfLaw = .negated ∨
      f.respectsProtectsHumanRights = .negated ∨
      f.protectsCitizenRightsFreedoms = .negated) := by
  change (FactStatus.all _ = .established ↔ _) ∧ (FactStatus.all _ = .negated ↔ _)
  exact ⟨by rw [FactStatus.all_eq_established_iff]; simp, by rw [all_eq_negated_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]⟩

/-- 第 8 条第 2 款要求统筹的四对安全关系。 -/
@[legal_model, legal_non_action] inductive SecurityBalancePair where
  | internalAndExternal
  | territorialAndCitizen
  | traditionalAndNonTraditional
  | selfAndCommon
  deriving DecidableEq, Repr

@[legal_model] def art8BalancePairs : LegalModel (List SecurityBalancePair) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 8 "2"
    "国家安全工作应当统筹内部安全和外部安全、国土安全和国民安全、传统安全和非传统安全、自身安全和共同安全。").literalModel
    "第 8 条第 2 款明列国家安全工作须统筹的四对关系。"
    "仅识别四对统筹关系，不包含具体权衡权重。"
    [.internalAndExternal, .territorialAndCitizen, .traditionalAndNonTraditional, .selfAndCommon]

@[legal_model] def art8BalancePairsMapping : EnumerationMapping art8BalancePairs :=
  art8BalancePairs.mapAtoms
    [("内部安全和外部安全", .internalAndExternal),
     ("国土安全和国民安全", .territorialAndCitizen),
     ("传统安全和非传统安全", .traditionalAndNonTraditional),
     ("自身安全和共同安全", .selfAndCommon)]

@[legal_model] structure CoordinationFacts where
  coordinatedWithSocioEconomicDev : FactStatus
  pairBalanced : SecurityBalancePair → FactStatus

@[legal_model] def art8CoordinationCompliance : LegalModel (CoordinationFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 8 "1"
    "维护国家安全，应当与经济社会发展相协调。").literalModel
    "第 8 条要求第 1 款经济社会发展协调与第 2 款四对安全关系统筹同时满足。"
    "仅检验协调统筹规范要件，不替代政策评估。"
    (fun f => f.coordinatedWithSocioEconomicDev.and
      (FactStatus.all (art8BalancePairs.expected.map f.pairBalanced)))
    (supporting := [.related art8BalancePairs.reading.source "第 8 条第 2 款规定四对统筹关系。"])

theorem art8_coordination_iff (f : CoordinationFacts) :
    (art8CoordinationCompliance.expected f = .established ↔
      f.coordinatedWithSocioEconomicDev = .established ∧
      (∀ p ∈ art8BalancePairs.expected, f.pairBalanced p = .established)) ∧
    (art8CoordinationCompliance.expected f = .negated ↔
      f.coordinatedWithSocioEconomicDev = .negated ∨
      (∃ p ∈ art8BalancePairs.expected, f.pairBalanced p = .negated)) := by
  change (f.coordinatedWithSocioEconomicDev.and
      (FactStatus.all (art8BalancePairs.expected.map f.pairBalanced)) = .established ↔ _) ∧
    (f.coordinatedWithSocioEconomicDev.and
      (FactStatus.all (art8BalancePairs.expected.map f.pairBalanced)) = .negated ↔ _)
  constructor
  · rw [FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff]
    constructor
    · rintro ⟨hc, hp⟩; exact ⟨hc, fun p hmem => hp _ (List.mem_map_of_mem hmem)⟩
    · rintro ⟨hc, hp⟩; refine ⟨hc, fun x hx => ?_⟩; rcases List.mem_map.mp hx with ⟨p, hmem, rfl⟩; exact hp p hmem
  · rw [and_eq_negated_iff, all_eq_negated_iff]
    constructor
    · rintro (hc | ⟨x, hx, hneg⟩)
      · exact Or.inl hc
      · rcases List.mem_map.mp hx with ⟨p, hmem, rfl⟩; exact Or.inr ⟨p, hmem, hneg⟩
    · rintro (hc | ⟨p, hmem, hneg⟩)
      · exact Or.inl hc
      · exact Or.inr ⟨_, List.mem_map_of_mem hmem, hneg⟩

@[legal_model] structure PreventionMassLineFacts where
  preventionFirstAndRootCause : FactStatus
  specializedOrgansActive : FactStatus
  citizensAndOrgsMobilized : FactStatus
  lawfulActionAgainstEndangeringActs : FactStatus

@[legal_model] def art9PreventionMassLine : LegalModel (PreventionMassLineFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 9 "1"
    "维护国家安全，应当坚持预防为主、标本兼治，专门工作与群众路线相结合，充分发挥专门机关和其他有关机关维护国家安全的职能作用，广泛动员公民和组织，防范、制止和依法惩治危害国家安全的行为。").literalModel
    "第 9 条要求预防为主标本兼治、专门机关履职、广泛动员公民组织与依法防范制止惩治危害行为结合推进。"
    "仅刻画工作方针合取要件，不授予公民或组织独立执法权。"
    (fun f => FactStatus.all [f.preventionFirstAndRootCause, f.specializedOrgansActive,
      f.citizensAndOrgsMobilized, f.lawfulActionAgainstEndangeringActs])

theorem art9_prevention_mass_line_iff (f : PreventionMassLineFacts) :
    (art9PreventionMassLine.expected f = .established ↔
      f.preventionFirstAndRootCause = .established ∧
      f.specializedOrgansActive = .established ∧
      f.citizensAndOrgsMobilized = .established ∧
      f.lawfulActionAgainstEndangeringActs = .established) ∧
    (art9PreventionMassLine.expected f = .negated ↔
      f.preventionFirstAndRootCause = .negated ∨
      f.specializedOrgansActive = .negated ∨
      f.citizensAndOrgsMobilized = .negated ∨
      f.lawfulActionAgainstEndangeringActs = .negated) := by
  change (FactStatus.all _ = .established ↔ _) ∧ (FactStatus.all _ = .negated ↔ _)
  exact ⟨by rw [FactStatus.all_eq_established_iff]; simp, by rw [all_eq_negated_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]⟩

/-- 第 10 条国际安全合作的四项基本原则。 -/
@[legal_model, legal_non_action] inductive IntlCooperationPrinciple where
  | mutualTrust
  | mutualBenefit
  | equality
  | collaboration
  deriving DecidableEq, Repr

@[legal_model] def art10Principles : LegalModel (List IntlCooperationPrinciple) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 10 "1"
    "维护国家安全，应当坚持互信、互利、平等、协作，积极同外国政府和国际组织开展安全交流合作，履行国际安全义务，促进共同安全，维护世界和平。").literalModel
    "第 10 条明列国际安全合作的四项原则。"
    "仅识别原则枚举，不替代具体国际条约义务审查。"
    [.mutualTrust, .mutualBenefit, .equality, .collaboration]

@[legal_model] def art10PrinciplesMapping : EnumerationMapping art10Principles :=
  art10Principles.mapAtoms
    [("互信", .mutualTrust),
     ("互利", .mutualBenefit),
     ("平等", .equality),
     ("协作", .collaboration)]

@[legal_model] structure IntlCooperationFacts where
  principleObserved : IntlCooperationPrinciple → FactStatus
  partnerIsForeignGovOrIntlOrg : FactStatus
  fulfillsIntlObligations : FactStatus

@[legal_model] def art10IntlCooperation : LegalModel (IntlCooperationFacts → FactStatus) :=
  art10Principles.withExpected
    (fun f =>
      (FactStatus.all (art10Principles.expected.map f.principleObserved)).and
        (f.partnerIsForeignGovOrIntlOrg.and f.fulfillsIntlObligations))
    (conclusion := "国际安全交流合作须坚持互信、互利、平等、协作四原则，面向外国政府或国际组织并履行国际安全义务。")
    (scopeNote := "仅核对第 10 条合作原则与对象框架。")

theorem art10_intl_cooperation_iff (f : IntlCooperationFacts) :
    (art10IntlCooperation.expected f = .established ↔
      (∀ p ∈ art10Principles.expected, f.principleObserved p = .established) ∧
      f.partnerIsForeignGovOrIntlOrg = .established ∧
      f.fulfillsIntlObligations = .established) ∧
    (art10IntlCooperation.expected f = .negated ↔
      (∃ p ∈ art10Principles.expected, f.principleObserved p = .negated) ∨
      f.partnerIsForeignGovOrIntlOrg = .negated ∨
      f.fulfillsIntlObligations = .negated) := by
  change ((FactStatus.all (art10Principles.expected.map f.principleObserved)).and
      (f.partnerIsForeignGovOrIntlOrg.and f.fulfillsIntlObligations) = .established ↔ _) ∧
    ((FactStatus.all (art10Principles.expected.map f.principleObserved)).and
      (f.partnerIsForeignGovOrIntlOrg.and f.fulfillsIntlObligations) = .negated ↔ _)
  constructor
  · rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff]
    constructor
    · rintro ⟨hp, hf, ho⟩; exact ⟨fun p hmem => hp _ (List.mem_map_of_mem hmem), hf, ho⟩
    · rintro ⟨hp, hf, ho⟩; refine ⟨fun x hx => ?_, hf, ho⟩; rcases List.mem_map.mp hx with ⟨p, hmem, rfl⟩; exact hp p hmem
  · rw [and_eq_negated_iff, and_eq_negated_iff, all_eq_negated_iff]
    constructor
    · rintro (⟨x, hx, hneg⟩ | hf | ho)
      · rcases List.mem_map.mp hx with ⟨p, hmem, rfl⟩; exact Or.inl ⟨p, hmem, hneg⟩
      · exact Or.inr (Or.inl hf)
      · exact Or.inr (Or.inr ho)
    · rintro (⟨p, hmem, hneg⟩ | hf | ho)
      · exact Or.inl ⟨_, List.mem_map_of_mem hmem, hneg⟩
      · exact Or.inr (Or.inl hf)
      · exact Or.inr (Or.inr ho)

/-! ## 四、主体义务、表彰奖励、双轨责任、教育日与施行日（第 11–14、84 条） -/

/-- 第 11 条第 1 款明列的七类普遍义务主体；`foreignActor` 为未列入第 11 条第 1 款的境外个人/组织，保留以刻画第 11 条与第 13 条第 2 款主体边界。 -/
@[legal_model, legal_non_action] inductive GeneralDutySubject where
  | prcCitizen
  | stateOrgan
  | armedForces
  | politicalParty
  | peoplesOrganization
  | enterpriseOrInstitution
  | otherSocialOrganization
  | foreignActor
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第11条第1款未明列外国个人或境外组织，保留以与第13条第2款“任何个人和组织”对照主体范围差异"] GeneralDutySubject.foreignActor

@[legal_model] def art11DutySubjects : LegalModel (List GeneralDutySubject) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 11 "1"
    "中华人民共和国公民、一切国家机关和武装力量、各政党和各人民团体、企业事业组织和其他社会组织，都有维护国家安全的责任和义务。").literalModel
    "第 11 条第 1 款明列七类负有维护国家安全责任和义务的主体，主语采用“中华人民共和国公民”而非“任何个人”。"
    "未直接规定境外个人/组织是否负积极义务，需结合第 13 条第 2 款与第 77 条第 2 款体系核对。"
    [.prcCitizen, .stateOrgan, .armedForces, .politicalParty,
     .peoplesOrganization, .enterpriseOrInstitution, .otherSocialOrganization]

@[legal_model] def art11DutySubjectsMapping : EnumerationMapping art11DutySubjects :=
  art11DutySubjects.mapAtoms
    [("中华人民共和国公民", .prcCitizen),
     ("一切国家机关", .stateOrgan),
     ("武装力量", .armedForces),
     ("各政党", .politicalParty),
     ("各人民团体", .peoplesOrganization),
     ("企业事业组织", .enterpriseOrInstitution),
     ("其他社会组织", .otherSocialOrganization)]

@[legal_model, legal_organization_use] def art11DutySubjectsOrgRefs :
    OrganizationReferences art11DutySubjectsMapping :=
  art11DutySubjectsMapping.orgRefs fun
    | .armedForces => some (.organizationType CnLaw.Semantics.Constitution.StateInstitutions.armedForcesType)
    | _ => none

@[legal_model] structure Art11DutyFacts where
  subject : Option GeneralDutySubject
  isChinesePeopleInclHkMacaoTaiwan : FactStatus

@[legal_model] def art11GeneralAndSovereigntyDuty : LegalModel (Art11DutyFacts → FactStatus × FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 11 "2"
    "中国的主权和领土完整不容侵犯和分割。维护国家主权、统一和领土完整是包括港澳同胞和台湾同胞在内的全中国人民的共同义务。").literalModel
    "第一分量为第 11 条第 1 款明列主体的普遍维护义务（境外主体按文义不在明列清单，保留待定以防越权推定）；第二分量为第 11 条第 2 款全中国人民（含港澳台同胞）维护主权统一和领土完整的共同义务。"
    "不把第 11 条第 1 款未明列境外主体等同于允许其实施危害国家安全行为（见第 13 条第 2 款与第 77 条第 2 款）。"
    (fun f =>
      let p1 := match f.subject with
        | none => .undetermined
        | some .foreignActor => .undetermined
        | some s => FactStatus.ofBool (art11DutySubjects.expected.contains s)
      (p1, f.isChinesePeopleInclHkMacaoTaiwan))
    (supporting := [.related art11DutySubjects.reading.source "第 11 条第 1 款明列七类普遍维护国家安全主体。"])

theorem art11_listed_subject_has_duty (s : GeneralDutySubject) (hs : s ∈ art11DutySubjects.expected)
    (c : FactStatus) :
    (art11GeneralAndSovereigntyDuty.expected ⟨some s, c⟩).1 = .established ∧
    (art11GeneralAndSovereigntyDuty.expected ⟨some s, c⟩).2 = c := by
  simp only [art11DutySubjects, SourceText.literalModel, LegalModel.literal, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  exact ⟨rfl, rfl⟩

theorem art11_foreign_actor_undetermined_in_p1 (c : FactStatus) :
    art11GeneralAndSovereigntyDuty.expected ⟨some .foreignActor, c⟩ = (.undetermined, c) ∧
    art11GeneralAndSovereigntyDuty.expected ⟨none, c⟩ = (.undetermined, c) := ⟨rfl, rfl⟩

@[legal_model] structure CommendationFacts where
  isIndividualOrOrg : FactStatus
  outstandingContributionInNsWork : FactStatus

@[legal_model] def art12CommendationEligibility : LegalModel (CommendationFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 12 "1"
    "国家对在维护国家安全工作中作出突出贡献的个人和组织给予表彰和奖励。").literalModel
    "个人或组织在维护国家安全工作中作出突出贡献的，符合国家表彰和奖励条件。"
    "仅判定法定资格要件；“突出贡献”的认定标准及具体奖励形式由国家有关规定另核。"
    (fun f => f.isIndividualOrOrg.and f.outstandingContributionInNsWork)

theorem art12_commendation_iff (f : CommendationFacts) :
    (art12CommendationEligibility.expected f = .established ↔
      f.isIndividualOrOrg = .established ∧ f.outstandingContributionInNsWork = .established) ∧
    (art12CommendationEligibility.expected f = .negated ↔
      f.isIndividualOrOrg = .negated ∨ f.outstandingContributionInNsWork = .negated) :=
  ⟨FactStatus.and_eq_established_iff _ _, and_eq_negated_iff _ _⟩

/-- 第 13 条第 1 款国家机关工作人员三类渎职违法情形。 -/
@[legal_model, legal_non_action] inductive OfficialMisconduct where
  | abuseOfPower
  | derelictionOfDuty
  | favoritismForPersonalGain
  deriving DecidableEq, Repr

@[legal_model] def art13OfficialMisconducts : LegalModel (List OfficialMisconduct) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 13 "1"
    "国家机关工作人员在国家安全工作和涉及国家安全活动中，滥用职权、玩忽职守、徇私舞弊的，依法追究法律责任。").literalModel
    "第 13 条第 1 款明列国家机关工作人员的三类违法追责事由。"
    "仅列举追责事由，具体刑行政或政务处分种类依有关法律另核。"
    [.abuseOfPower, .derelictionOfDuty, .favoritismForPersonalGain]

@[legal_model] def art13OfficialMisconductsMapping : EnumerationMapping art13OfficialMisconducts :=
  art13OfficialMisconducts.mapAtoms
    [("滥用职权", .abuseOfPower),
     ("玩忽职守", .derelictionOfDuty),
     ("徇私舞弊", .favoritismForPersonalGain)]

@[legal_model] structure OfficialLiabilityFacts where
  isStateFunctionary : FactStatus
  inNsWorkOrActivity : FactStatus
  misconduct : OfficialMisconduct → FactStatus

@[legal_model] def art13OfficialLiability : LegalModel (OfficialLiabilityFacts → FactStatus) :=
  art13OfficialMisconducts.withExpected
    (fun f =>
      let anyMisconduct := art13OfficialMisconducts.expected.foldr
        (fun m acc => (f.misconduct m).or acc) .negated
      (f.isStateFunctionary.and f.inNsWorkOrActivity).and anyMisconduct)
    (conclusion := "国家机关工作人员在国家安全工作或涉及国家安全活动中实施三类渎职行为之一的，依法追究法律责任。")
    (scopeNote := "仅判定第 13 条第 1 款追责入口，不替代刑法或政务处分法具体构罪标准。")

theorem art13_official_liability_iff (f : OfficialLiabilityFacts) :
    (art13OfficialLiability.expected f = .established ↔
      f.isStateFunctionary = .established ∧
      f.inNsWorkOrActivity = .established ∧
      (f.misconduct .abuseOfPower = .established ∨
       f.misconduct .derelictionOfDuty = .established ∨
       f.misconduct .favoritismForPersonalGain = .established)) ∧
    (art13OfficialLiability.expected f = .negated ↔
      f.isStateFunctionary = .negated ∨
      f.inNsWorkOrActivity = .negated ∨
      (f.misconduct .abuseOfPower = .negated ∧
       f.misconduct .derelictionOfDuty = .negated ∧
       f.misconduct .favoritismForPersonalGain = .negated)) := by
  change ((f.isStateFunctionary.and f.inNsWorkOrActivity).and
      ((f.misconduct .abuseOfPower).or
        ((f.misconduct .derelictionOfDuty).or
          ((f.misconduct .favoritismForPersonalGain).or .negated))) = .established ↔ _) ∧
    ((f.isStateFunctionary.and f.inNsWorkOrActivity).and
      ((f.misconduct .abuseOfPower).or
        ((f.misconduct .derelictionOfDuty).or
          ((f.misconduct .favoritismForPersonalGain).or .negated))) = .negated ↔ _)
  constructor
  · rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff]
    simp only [or_eq_established_iff, and_assoc]; simp
  · rw [and_eq_negated_iff, and_eq_negated_iff]
    simp only [FactStatus.or_eq_negated_iff, or_assoc]; simp

/-- 第 13 条第 2 款面向“任何个人和组织”的一般追责要件。 -/
@[legal_model] structure GeneralLiabilityFacts where
  subject : Option GeneralDutySubject
  violatesThisOrRelatedLaw : FactStatus
  failsSecurityDuty : FactStatus
  engagesInEndangeringActivity : FactStatus

@[legal_model] def art13GeneralLiability : LegalModel (GeneralLiabilityFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 13 "2"
    "任何个人和组织违反本法和有关法律，不履行维护国家安全义务或者从事危害国家安全活动的，依法追究法律责任。").literalModel
    "第 13 条第 2 款适用于任何个人和组织（包括非中国公民与境外组织），违反本法及有关法律且不履行义务或从事危害活动的，依法追究法律责任。"
    "与第 11 条第 1 款主体措辞存在显性不对称：境外主体虽未明列于第 11 条第 1 款，但明确落入第 13 条第 2 款追责主体范围。"
    (fun f =>
      match f.subject with
      | none => .undetermined
      | some _ =>
        f.violatesThisOrRelatedLaw.and (f.failsSecurityDuty.or f.engagesInEndangeringActivity))
    (supporting := [.related art11DutySubjects.reading.source "对照第 11 条第 1 款主体表述“中华人民共和国公民”与本款“任何个人和组织”。"])

theorem art13_general_liability_iff (s : GeneralDutySubject) (v fail endg : FactStatus) :
    (art13GeneralLiability.expected ⟨some s, v, fail, endg⟩ = .established ↔
      v = .established ∧ (fail = .established ∨ endg = .established)) ∧
    (art13GeneralLiability.expected ⟨some s, v, fail, endg⟩ = .negated ↔
      v = .negated ∨ (fail = .negated ∧ endg = .negated)) ∧
    art13GeneralLiability.expected ⟨none, v, fail, endg⟩ = .undetermined := by
  refine ⟨?_, ?_, rfl⟩
  · change v.and (fail.or endg) = .established ↔ _
    rw [FactStatus.and_eq_established_iff, or_eq_established_iff]
  · change v.and (fail.or endg) = .negated ↔ _
    rw [and_eq_negated_iff, FactStatus.or_eq_negated_iff]

/-- 跨条文边界定理：对境外个人或组织实施违法危害国家安全活动的情形，第 11 条第 1 款明列清单保持未决，但第 13 条第 2 款明确成立法律责任入口。 -/
theorem art11_art13_foreign_subject_asymmetry :
    (art11GeneralAndSovereigntyDuty.expected ⟨some .foreignActor, .negated⟩).1 = .undetermined ∧
    art13GeneralLiability.expected ⟨some .foreignActor, .established, .negated, .established⟩ = .established :=
  ⟨rfl, rfl⟩

/-- 第 14 条全民国家安全教育日：严格使用公历日期 `TimePeriod.Ymd` 并校验合法日历日。 -/
@[legal_model] def art14EducationDay : LegalModel (Option Ymd → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 14 "1"
    "每年4月15日为全民国家安全教育日。").literalModel
    "合法公历日期当且仅当月份为 4 且日为 15 时为全民国家安全教育日；缺日期或非法公历日保持未定。"
    "仅判定公历 4 月 15 日纪念日属性，不涉及是否属于法定节假日（该日并非法定休假日）。"
    (fun md => match md with
      | none => .undetermined
      | some d =>
        if !d.valid then .undetermined
        else FactStatus.ofBool (d.month == 4 && d.day == 15))

theorem art14_education_day_universal (md : Option Ymd) :
    (art14EducationDay.expected md = .established ↔
      ∃ d, md = some d ∧ d.valid = true ∧ d.month = 4 ∧ d.day = 15) ∧
    (art14EducationDay.expected md = .negated ↔
      ∃ d, md = some d ∧ d.valid = true ∧ ¬ (d.month = 4 ∧ d.day = 15)) ∧
    (art14EducationDay.expected md = .undetermined ↔
      md = none ∨ ∃ d, md = some d ∧ d.valid = false) := by
  cases md with
  | none =>
    exact ⟨by simp [art14EducationDay, SourceText.literalModel, LegalModel.literal],
           by simp [art14EducationDay, SourceText.literalModel, LegalModel.literal],
           by simp [art14EducationDay, SourceText.literalModel, LegalModel.literal]⟩
  | some d =>
    cases hv : d.valid with
    | false =>
      change ((if !d.valid then .undetermined else FactStatus.ofBool (d.month == 4 && d.day == 15)) = .established ↔ _) ∧
        ((if !d.valid then .undetermined else FactStatus.ofBool (d.month == 4 && d.day == 15)) = .negated ↔ _) ∧
        ((if !d.valid then .undetermined else FactStatus.ofBool (d.month == 4 && d.day == 15)) = .undetermined ↔ _)
      simp [hv]
    | true =>
      change ((if !d.valid then .undetermined else FactStatus.ofBool (d.month == 4 && d.day == 15)) = .established ↔ _) ∧
        ((if !d.valid then .undetermined else FactStatus.ofBool (d.month == 4 && d.day == 15)) = .negated ↔ _) ∧
        ((if !d.valid then .undetermined else FactStatus.ofBool (d.month == 4 && d.day == 15)) = .undetermined ↔ _)
      cases hm : (d.month == 4) with
      | false =>
        simp [hv, FactStatus.ofBool]
        simp at hm
        intro h; exact absurd h hm
      | true =>
        cases hd : (d.day == 15) with
        | false =>
          simp [hv, FactStatus.ofBool]
          simp at hd
          intro _; exact hd
        | true =>
          simp [hv, FactStatus.ofBool]
          simp at hm hd
          exact ⟨hm, hd⟩

theorem art14_april_15_established (y : Nat) (hy : 1 ≤ y) :
    art14EducationDay.expected (some ⟨y, 4, 15⟩) = .established := by
  have hv : (Ymd.mk y 4 15).valid = true := by simp [Ymd.valid, daysInMonth, hy]
  exact (art14_education_day_universal (some ⟨y, 4, 15⟩)).1.mpr ⟨⟨y, 4, 15⟩, rfl, hv, rfl, rfl⟩

theorem art14_adjacent_days_negated (y : Nat) (hy : 1 ≤ y) :
    art14EducationDay.expected (some ⟨y, 4, 14⟩) = .negated ∧
    art14EducationDay.expected (some ⟨y, 4, 16⟩) = .negated := by
  have hv14 : (Ymd.mk y 4 14).valid = true := by simp [Ymd.valid, daysInMonth, hy]
  have hv16 : (Ymd.mk y 4 16).valid = true := by simp [Ymd.valid, daysInMonth, hy]
  exact ⟨(art14_education_day_universal (some ⟨y, 4, 14⟩)).2.1.mpr ⟨⟨y, 4, 14⟩, rfl, hv14, by simp⟩,
         (art14_education_day_universal (some ⟨y, 4, 16⟩)).2.1.mpr ⟨⟨y, 4, 16⟩, rfl, hv16, by simp⟩⟩

theorem art14_invalid_date_undetermined :
    art14EducationDay.expected (some ⟨2025, 2, 30⟩) = .undetermined ∧
    art14EducationDay.expected none = .undetermined :=
  ⟨by decide, rfl⟩

/-- 第 84 条公布施行日期：2015 年 7 月 1 日（精确公历 `Ymd`）。 -/
@[legal_model] def art84EffectiveYmd : LegalModel Ymd :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 84 "1"
    "本法自公布之日起施行。").literalModel
    "本法于 2015 年 7 月 1 日由第十二届全国人大常委会第十五次会议通过并同日以主席令第二十九号公布施行。"
    "日期精确到公历日；不单独判断个案溯及力或旧 1993 年国家安全法（已被 2014 年反间谍法替代）衔接问题。"
    ⟨2015, 7, 1⟩
    (methods := [.literal, .historical])

@[legal_model] def art84InForceOn : LegalModel (Option Ymd → FactStatus) :=
  art84EffectiveYmd.withExpected
    (fun md => match md with
      | none => .undetermined
      | some d =>
        if !d.valid then .undetermined
        else FactStatus.ofBool (decide (art84EffectiveYmd.expected.toDay ≤ d.toDay)))
    (conclusion := "查询合法公历日期自 2015 年 7 月 1 日起本法处于施行状态，此前未施行，非法或缺失日期保持未定。")
    (scopeNote := "仅判定 2015 年文本生效日下界；若未来修法或废止须另登记终止日。")

theorem art84_in_force_universal (md : Option Ymd) :
    (art84InForceOn.expected md = .established ↔
      ∃ d, md = some d ∧ d.valid = true ∧ art84EffectiveYmd.expected.toDay ≤ d.toDay) ∧
    (art84InForceOn.expected md = .negated ↔
      ∃ d, md = some d ∧ d.valid = true ∧ d.toDay < art84EffectiveYmd.expected.toDay) ∧
    (art84InForceOn.expected md = .undetermined ↔
      md = none ∨ ∃ d, md = some d ∧ d.valid = false) := by
  cases md with
  | none =>
    exact ⟨by simp [art84InForceOn, LegalModel.withExpected],
           by simp [art84InForceOn, LegalModel.withExpected],
           by simp [art84InForceOn, LegalModel.withExpected]⟩
  | some d =>
    cases hv : d.valid with
    | false =>
      change ((if !d.valid then .undetermined else FactStatus.ofBool (decide (art84EffectiveYmd.expected.toDay ≤ d.toDay))) = .established ↔ _) ∧
        ((if !d.valid then .undetermined else FactStatus.ofBool (decide (art84EffectiveYmd.expected.toDay ≤ d.toDay))) = .negated ↔ _) ∧
        ((if !d.valid then .undetermined else FactStatus.ofBool (decide (art84EffectiveYmd.expected.toDay ≤ d.toDay))) = .undetermined ↔ _)
      simp [hv]
    | true =>
      change ((if !d.valid then .undetermined else FactStatus.ofBool (decide (art84EffectiveYmd.expected.toDay ≤ d.toDay))) = .established ↔ _) ∧
        ((if !d.valid then .undetermined else FactStatus.ofBool (decide (art84EffectiveYmd.expected.toDay ≤ d.toDay))) = .negated ↔ _) ∧
        ((if !d.valid then .undetermined else FactStatus.ofBool (decide (art84EffectiveYmd.expected.toDay ≤ d.toDay))) = .undetermined ↔ _)
      by_cases hle : art84EffectiveYmd.expected.toDay ≤ d.toDay
      · have hnotlt : ¬ d.toDay < art84EffectiveYmd.expected.toDay := Nat.not_lt.mpr hle
        simp [hv, hle, hnotlt, FactStatus.ofBool]
      · have hlt : d.toDay < art84EffectiveYmd.expected.toDay := Nat.lt_of_not_ge hle
        simp [hv, hle, hlt, FactStatus.ofBool]

theorem art84_effective_day_boundary :
    art84InForceOn.expected (some ⟨2015, 6, 30⟩) = .negated ∧
    art84InForceOn.expected (some ⟨2015, 7, 1⟩) = .established ∧
    art84InForceOn.expected none = .undetermined :=
  ⟨by decide, by decide, rfl⟩

/-! ## 五、匿名临界回归样例 -/

example :
    art7RuleOfLawCompliance.expected ⟨.established, .established, .undetermined, .established⟩ = .undetermined := rfl

example :
    art13OfficialLiability.expected ⟨.established, .established, fun | .abuseOfPower => .negated | .derelictionOfDuty => .undetermined | .favoritismForPersonalGain => .negated⟩ = .undetermined := rfl

example :
    art13GeneralLiability.expected ⟨none, .established, .established, .established⟩ = .undetermined := rfl

end CnLaw.Semantics.Constitutional.NationalSecurity.GeneralPrinciples
