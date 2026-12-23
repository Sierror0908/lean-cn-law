import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国对外关系法》目标任务、其余核心制度与工作保障（第17至29、32、34、36至44条）

对应全国目录 `cn_02_051`（2023年6月28日通过，自2023年7月1日起施行）。全部引文逐字核对自固定镜像
`lexifina/china-law@8cfb75cf/法律/对外关系法`。

本模块建模本法第三章发展对外关系的目标任务（第17至28条）、第四章中既有模块尚未覆盖的全部七个制度条款
（第29、32、34、36、37、38、39条；第30、31、33、35条与第45条已由
`CnLaw.Semantics.Constitutional.ForeignRelations.TreatiesCountermeasuresSanctions` 覆盖）以及第五章
发展对外关系的保障（第40至44条），共计 24 条未建模条款，与同目录 `ForeignRelationsGeneralAndOrgans`
合计补齐全部 40 条未登记条款（全法 45/45 条 100% 覆盖）。

## 重点制度边界与候选解释对照
1. **第20条第3款维持和平行动边界**：参与须获联合国安全理事会授权，并坚持维持和平行动基本原则、
   尊重主权国家领土完整与政治独立、保持公平立场；第4款严禁一切形式大规模杀伤性武器相关扩散活动。
2. **第27条第3款对外援助三项红线**：尊重他国主权、不干涉他国内政、不附加任何政治条件（任一触犯即否定）。
3. **第36条特权与豁免双候选解释**：条文两款均表述为“依据有关法律和缔结或者参加的条约和协定”，
   并列登记严格文义合取读法与体系析取读法两个 `.unverified` `Interpretation.Candidate`，并证出在仅具国内单行法
   （如《外国国家豁免法》《外国中央银行财产司法强制措施豁免法》）而无双边条约情形下的精确分歧（`DisagreeOn`）。
4. **第38条境内外国人与外国组织三款制度**：区分第1款境内合法权益保护、第2款入境停留居留准许/拒绝及境内活动管理，
   与第3款遵守中国法律及不得危害国家安全、损害社会公共利益、破坏社会公共秩序三道禁止红线。
5. **第39条第2款执法司法国际合作双轨依据**：依据缔结或参加的条约和协定，**或者**按照平等互惠原则（显式析取）。
-/

namespace CnLaw.Semantics.Constitutional.ForeignRelationsTreaties.ForeignRelationsTasksRegimesGuarantees

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.Interpretation

/-! ## 第三章（第17至28条）：发展对外关系的目标任务 -/

/-- 第17条核心原则要素：维护中国特色社会主义制度、国家主权/统一/领土完整与服务经济社会发展。 -/
@[legal_model] structure Art17GoalFacts where
  upholdsSocialistSystem : FactStatus
  safeguardsSovereigntyUnityTerritory : FactStatus
  servesEconomicSocialDevelopment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17GoalAligned (f : Art17GoalFacts) : FactStatus :=
  FactStatus.all [f.upholdsSocialistSystem, f.safeguardsSovereigntyUnityTerritory, f.servesEconomicSocialDevelopment]

@[legal_model] def art17GoalModel : LegalModel (Art17GoalFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 17, "1"⟩,
     "中华人民共和国发展对外关系，坚持维护中国特色社会主义制度，维护国家主权、统一和领土完整，服务国家经济社会发展。"⟩
    "第17条确立发展对外关系的三项核心目标要求，三者合取成立。"
    "仅核对第17条总体目标导向，不代替具体对外决策程序审查。"
    art17GoalAligned
    (externalFacts := ["待评估对外行动是否符合第17条三项目标要求。"])

@[legal_auxiliary "三值逻辑合取右吸收律，不涉及具体法律判断"]
private theorem fs_and_neg_right (a : FactStatus) : a.and .negated = .negated := by
  cases a <;> rfl

@[legal_auxiliary "三值逻辑合取否定充要条件，不涉及具体法律判断"]
private theorem fs_and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑列表全合取否定充要条件，不涉及具体法律判断"]
private theorem fs_all_eq_negated_iff : ∀ (xs : List FactStatus),
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated
  | [] => by simp [FactStatus.all]
  | x :: xs => by
    simp only [FactStatus.all, fs_and_eq_negated_iff, List.mem_cons, exists_eq_or_imp,
      fs_all_eq_negated_iff]

@[legal_auxiliary "三值逻辑列表全合取含任一否定元素时整体为否定，不涉及具体法律判断"]
private theorem fs_all_neg_of_mem : ∀ {xs : List FactStatus}, .negated ∈ xs → FactStatus.all xs = .negated
  | [], h => nomatch h
  | x :: xs, h => by
    simp only [FactStatus.all]
    cases h with
    | head => rfl
    | tail _ h' =>
      rw [fs_all_neg_of_mem h']
      exact fs_and_neg_right x

theorem art17_goal_iff (f : Art17GoalFacts) :
    (art17GoalAligned f = .established ↔
      f.upholdsSocialistSystem = .established ∧
      f.safeguardsSovereigntyUnityTerritory = .established ∧
      f.servesEconomicSocialDevelopment = .established) ∧
    (art17GoalAligned f = .negated ↔
      f.upholdsSocialistSystem = .negated ∨
      f.safeguardsSovereigntyUnityTerritory = .negated ∨
      f.servesEconomicSocialDevelopment = .negated) := by
  constructor
  · simp only [art17GoalAligned, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art17GoalAligned, fs_all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-- 第18条第1款明列的三项全球倡议。 -/
@[legal_model, legal_non_action] inductive Art18GlobalInitiative where
  | globalDevelopment
  | globalSecurity
  | globalCivilization
  deriving DecidableEq, Repr

@[legal_model] def art18GlobalInitiatives : LegalModel (List Art18GlobalInitiative) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 18, "1"⟩,
       "中华人民共和国推动践行全球发展倡议、全球安全倡议、全球文明倡议，推进全方位、多层次、宽领域、立体化的对外工作布局。"⟩
      "第18条第1款明列全球发展倡议、全球安全倡议与全球文明倡议三项倡议。"
      "第2款另规定大国协调、周边国家、发展中国家及多边主义全球治理布局。")
    [("全球发展倡议", .globalDevelopment),
     ("全球安全倡议", .globalSecurity),
     ("全球文明倡议", .globalCivilization)]

@[legal_model] def art18GlobalInitiativeMapping :
    LegalModel.EnumerationMapping art18GlobalInitiatives :=
  art18GlobalInitiatives.mapAtoms
    [("全球发展倡议", .globalDevelopment),
     ("全球安全倡议", .globalSecurity),
     ("全球文明倡议", .globalCivilization)]

/-- 第18条两款对外工作布局核对输入。 -/
@[legal_model] structure Art18LayoutFacts where
  advancesInitiative : Art18GlobalInitiative → FactStatus
  majorPowerAndNeighborRelations : FactStatus
  developingCountryAndMultilateral : FactStatus

@[legal_model] def art18LayoutAligned (f : Art18LayoutFacts) : FactStatus :=
  FactStatus.all
    [f.advancesInitiative .globalDevelopment,
     f.advancesInitiative .globalSecurity,
     f.advancesInitiative .globalCivilization,
     f.majorPowerAndNeighborRelations,
     f.developingCountryAndMultilateral]

@[legal_model] def art18LayoutModel : LegalModel (Art18LayoutFacts → FactStatus) :=
  LegalModel.literal
    art18GlobalInitiatives.reading.source
    "第18条统筹三大全球倡议与大国、周边、发展中国家及多边治理布局。"
    "属总体对外战略目标任务条款。"
    art18LayoutAligned
    (methods := [.literal, .systematic])
    (supporting :=
      [.related ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 18, "2"⟩,
        "中华人民共和国促进大国协调和良性互动，按照亲诚惠容理念和与邻为善、以邻为伴方针发展同周边国家关系，秉持真实亲诚理念和正确义利观同发展中国家团结合作，维护和践行多边主义，参与全球治理体系改革和建设。"⟩
        "第18条第2款规定分类对外关系方针与多边主义。"])
    (externalFacts := ["各项倡议与对外布局要素的落实状态。"])

theorem art18_layout_iff (f : Art18LayoutFacts) :
    (art18LayoutAligned f = .established ↔
      f.advancesInitiative .globalDevelopment = .established ∧
      f.advancesInitiative .globalSecurity = .established ∧
      f.advancesInitiative .globalCivilization = .established ∧
      f.majorPowerAndNeighborRelations = .established ∧
      f.developingCountryAndMultilateral = .established) ∧
    (art18LayoutAligned f = .negated ↔
      f.advancesInitiative .globalDevelopment = .negated ∨
      f.advancesInitiative .globalSecurity = .negated ∨
      f.advancesInitiative .globalCivilization = .negated ∨
      f.majorPowerAndNeighborRelations = .negated ∨
      f.developingCountryAndMultilateral = .negated) := by
  constructor
  · simp only [art18LayoutAligned, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art18LayoutAligned, fs_all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-- 第19条国际体系与全球治理观输入事实。 -/
@[legal_model] structure Art19IntlOrderFacts where
  unCenteredSystem : FactStatus
  intlLawBasedOrder : FactStatus
  unCharterBasicNorms : FactStatus
  sharedGlobalGovernanceAndRulemaking : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art19OrderAligned (f : Art19IntlOrderFacts) : FactStatus :=
  FactStatus.all [f.unCenteredSystem, f.intlLawBasedOrder, f.unCharterBasicNorms, f.sharedGlobalGovernanceAndRulemaking]

@[legal_model] def art19OrderModel : LegalModel (Art19IntlOrderFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 19, "1"⟩,
     "中华人民共和国维护以联合国为核心的国际体系，维护以国际法为基础的国际秩序，维护以联合国宪章宗旨和原则为基础的国际关系基本准则。"⟩
    "第19条第1款确立“三个维护”国际秩序基准，第2款确立共商共建共享全球治理观与国际规则参与。"
    "不代替具体国际法义务或国际组织章程的个别审查。"
    art19OrderAligned
    (methods := [.literal, .systematic])
    (supporting :=
      [.related ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 19, "2"⟩,
        "中华人民共和国坚持共商共建共享的全球治理观，参与国际规则制定，推动国际关系民主化，推动经济全球化朝着开放、包容、普惠、平衡、共赢方向发展。"⟩
        "第19条第2款规定全球治理观与经济全球化方向。"])
    (externalFacts := ["各项国际秩序与全球治理要素的核定结果。"])

theorem art19_order_iff (f : Art19IntlOrderFacts) :
    (art19OrderAligned f = .established ↔
      f.unCenteredSystem = .established ∧
      f.intlLawBasedOrder = .established ∧
      f.unCharterBasicNorms = .established ∧
      f.sharedGlobalGovernanceAndRulemaking = .established) ∧
    (art19OrderAligned f = .negated ↔
      f.unCenteredSystem = .negated ∨
      f.intlLawBasedOrder = .negated ∨
      f.unCharterBasicNorms = .negated ∨
      f.sharedGlobalGovernanceAndRulemaking = .negated) := by
  constructor
  · simp only [art19OrderAligned, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art19OrderAligned, fs_all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-- 第20条全球安全、安理会维和行动与防扩散输入事实。 -/
@[legal_model] structure Art20SecurityFacts where
  globalSecurityConcept : FactStatus
  unscP5Responsibility : FactStatus
  peacekeepingUNSCAuthorized : FactStatus
  peacekeepingRespectsSovereigntyAndImpartial : FactStatus
  involvesWMDProliferation : FactStatus
  fulfillsNonProliferationObligations : FactStatus
  deriving DecidableEq, Repr

/-- 第20条输出：分别刻画第3款维和行动参与适格性与第4款防扩散合规性。 -/
@[legal_model] structure Art20Outcome where
  peacekeepingEligible : FactStatus
  nonProliferationCompliant : FactStatus
  overallSecurityAligned : FactStatus
  deriving DecidableEq, Repr

/-- 第20条规则：
- 第3款维和行动须获联合国安理会授权且尊重主权国家领土完整、政治独立并保持公平立场；
- 第4款反对和禁止一切形式的大规模杀伤性武器相关扩散活动，并履行相关国际义务。 -/
@[legal_model] def art20Evaluate (f : Art20SecurityFacts) : Art20Outcome :=
  let pk := f.peacekeepingUNSCAuthorized.and f.peacekeepingRespectsSovereigntyAndImpartial
  let np := f.involvesWMDProliferation.not.and f.fulfillsNonProliferationObligations
  { peacekeepingEligible := pk
    nonProliferationCompliant := np
    overallSecurityAligned := FactStatus.all [f.globalSecurityConcept, f.unscP5Responsibility, pk, np] }

@[legal_model] def art20SecurityModel : LegalModel (Art20SecurityFacts → Art20Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 20, "3"⟩,
     "中华人民共和国支持和参与联合国安全理事会授权的维持和平行动，坚持维持和平行动基本原则，尊重主权国家领土完整与政治独立，保持公平立场。"⟩
    "第20条第3款以安理会授权、尊重主权领土完整与政治独立及公平立场为参与维持和平行动前提；第4款绝对禁止一切形式大规模杀伤性武器扩散活动。"
    "不代替《联合国宪章》具体决议条款与国内出口管制法核查。"
    art20Evaluate
    (methods := [.literal, .systematic])
    (supporting :=
      [.related ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 20, "1"⟩,
        "中华人民共和国坚持共同、综合、合作、可持续的全球安全观，加强国际安全合作，完善参与全球安全治理机制。"⟩
        "第20条第1款确立全球安全观。",
       .related ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 20, "2"⟩,
        "中华人民共和国履行联合国安全理事会常任理事国责任，维护国际和平与安全，维护联合国安全理事会权威与地位。"⟩
        "第20条第2款规定安理会常任理事国责任。",
       .related ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 20, "4"⟩,
        "中华人民共和国维护国际军备控制、裁军与防扩散体系，反对军备竞赛，反对和禁止一切形式的大规模杀伤性武器相关扩散活动，履行相关国际义务，开展防扩散国际合作。"⟩
        "第20条第4款规定军控、裁军与严禁大规模杀伤性武器扩散。"])
    (externalFacts := ["维和行动是否获安理会授权及符合维和基本原则、活动是否涉及大规模杀伤性武器扩散。"])

theorem art20_peacekeeping_and_wmd_boundaries (f : Art20SecurityFacts) :
    ((art20Evaluate f).peacekeepingEligible = .established ↔
      f.peacekeepingUNSCAuthorized = .established ∧
      f.peacekeepingRespectsSovereigntyAndImpartial = .established) ∧
    ((art20Evaluate f).peacekeepingEligible = .negated ↔
      f.peacekeepingUNSCAuthorized = .negated ∨
      f.peacekeepingRespectsSovereigntyAndImpartial = .negated) ∧
    ((art20Evaluate f).nonProliferationCompliant = .established ↔
      f.involvesWMDProliferation = .negated ∧
      f.fulfillsNonProliferationObligations = .established) ∧
    ((art20Evaluate f).nonProliferationCompliant = .negated ↔
      f.involvesWMDProliferation = .established ∨
      f.fulfillsNonProliferationObligations = .negated) ∧
    ((art20Evaluate f).overallSecurityAligned = .established ↔
      f.globalSecurityConcept = .established ∧
      f.unscP5Responsibility = .established ∧
      f.peacekeepingUNSCAuthorized = .established ∧
      f.peacekeepingRespectsSovereigntyAndImpartial = .established ∧
      f.involvesWMDProliferation = .negated ∧
      f.fulfillsNonProliferationObligations = .established) ∧
    ((art20Evaluate f).overallSecurityAligned = .negated ↔
      f.globalSecurityConcept = .negated ∨
      f.unscP5Responsibility = .negated ∨
      f.peacekeepingUNSCAuthorized = .negated ∨
      f.peacekeepingRespectsSovereigntyAndImpartial = .negated ∨
      f.involvesWMDProliferation = .established ∨
      f.fulfillsNonProliferationObligations = .negated) := by
  refine ⟨FactStatus.and_eq_established_iff _ _, fs_and_eq_negated_iff _ _, ?_, ?_, ?_, ?_⟩
  · unfold art20Evaluate
    simp only
    cases f.involvesWMDProliferation <;> cases f.fulfillsNonProliferationObligations <;> decide
  · unfold art20Evaluate
    simp only
    cases f.involvesWMDProliferation <;> cases f.fulfillsNonProliferationObligations <;> decide
  · simp only [art20Evaluate, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      FactStatus.and_eq_established_iff]
    cases f.involvesWMDProliferation <;> simp [FactStatus.not, and_assoc]
  · simp only [art20Evaluate, fs_all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      fs_and_eq_negated_iff]
    cases f.involvesWMDProliferation <;> simp [FactStatus.not, or_assoc]

/-- 第21条全球发展观输入事实。 -/
@[legal_model] structure Art21DevelopmentFacts where
  globalDevelopmentConcept : FactStatus
  sustainableCoordDevelopment : FactStatus
  comprehensiveHumanDevelopment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art21DevelopmentAligned (f : Art21DevelopmentFacts) : FactStatus :=
  FactStatus.all [f.globalDevelopmentConcept, f.sustainableCoordDevelopment, f.comprehensiveHumanDevelopment]

@[legal_model] def art21DevelopmentModel : LegalModel (Art21DevelopmentFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 21, "1"⟩,
     "中华人民共和国坚持公平普惠、开放合作、全面协调、创新联动的全球发展观，促进经济、社会、环境协调可持续发展和人的全面发展。"⟩
    "第21条确立全球发展观、经济社会环境协调可持续发展与人的全面发展三项合取目标。"
    "属目标任务条款，具体指标由相关发展合作协议与规划确定。"
    art21DevelopmentAligned
    (externalFacts := ["待评估发展合作是否契合第21条三项要素。"])

theorem art21_development_iff (f : Art21DevelopmentFacts) :
    (art21DevelopmentAligned f = .established ↔
      f.globalDevelopmentConcept = .established ∧
      f.sustainableCoordDevelopment = .established ∧
      f.comprehensiveHumanDevelopment = .established) ∧
    (art21DevelopmentAligned f = .negated ↔
      f.globalDevelopmentConcept = .negated ∨
      f.sustainableCoordDevelopment = .negated ∨
      f.comprehensiveHumanDevelopment = .negated) := by
  constructor
  · simp only [art21DevelopmentAligned, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art21DevelopmentAligned, fs_all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-- 第22条人权交流合作输入事实。 -/
@[legal_model] structure Art22HumanRightsFacts where
  respectsAndProtectsHumanRights : FactStatus
  combinesUniversalityWithNationalReality : FactStatus
  equalityAndMutualRespectBasis : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art22HumanRightsAligned (f : Art22HumanRightsFacts) : FactStatus :=
  FactStatus.all [f.respectsAndProtectsHumanRights, f.combinesUniversalityWithNationalReality, f.equalityAndMutualRespectBasis]

@[legal_model] def art22HumanRightsModel : LegalModel (Art22HumanRightsFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 22, "1"⟩,
     "中华人民共和国尊重和保障人权，坚持人权的普遍性原则同本国实际相结合，促进人权全面协调发展，在平等和相互尊重的基础上开展人权领域国际交流与合作，推动国际人权事业健康发展。"⟩
    "第22条要求人权国际交流与合作须尊重和保障人权、坚持普遍性原则同本国实际相结合并以平等和相互尊重为基础。"
    "不替代具体国际人权公约的履约审查条款。"
    art22HumanRightsAligned
    (externalFacts := ["人权国际交流合作是否符合第22条三项基础要件。"])

theorem art22_human_rights_iff (f : Art22HumanRightsFacts) :
    (art22HumanRightsAligned f = .established ↔
      f.respectsAndProtectsHumanRights = .established ∧
      f.combinesUniversalityWithNationalReality = .established ∧
      f.equalityAndMutualRespectBasis = .established) ∧
    (art22HumanRightsAligned f = .negated ↔
      f.respectsAndProtectsHumanRights = .negated ∨
      f.combinesUniversalityWithNationalReality = .negated ∨
      f.equalityAndMutualRespectBasis = .negated) := by
  constructor
  · simp only [art22HumanRightsAligned, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art22HumanRightsAligned, fs_all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-- 第23条明列的全人类共同价值六项要素。 -/
@[legal_model, legal_non_action] inductive Art23CommonValue where
  | peace | development | fairness | justice | democracy | freedom
  deriving DecidableEq, Repr

@[legal_model] def art23CommonValues : LegalModel (List Art23CommonValue) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 23, "1"⟩,
       "中华人民共和国主张世界各国超越国家、民族、文化差异，弘扬和平、发展、公平、正义、民主、自由的全人类共同价值。"⟩
      "第23条明列和平、发展、公平、正义、民主、自由六项全人类共同价值。"
      "仅记录原文列举的六项价值名称。")
    [("和平", .peace), ("发展", .development), ("公平", .fairness),
     ("正义", .justice), ("民主", .democracy), ("自由", .freedom)]

@[legal_model] def art23CommonValueMapping : LegalModel.EnumerationMapping art23CommonValues :=
  art23CommonValues.mapAtoms
    [("和平", .peace), ("发展", .development), ("公平", .fairness),
     ("正义", .justice), ("民主", .democracy), ("自由", .freedom)]

/-- 第23条核对输入。 -/
@[legal_model] structure Art23Facts where
  transcendsDifferences : FactStatus
  promotesValue : Art23CommonValue → FactStatus

@[legal_model] def art23Aligned (f : Art23Facts) : FactStatus :=
  FactStatus.all
    [f.transcendsDifferences, f.promotesValue .peace, f.promotesValue .development,
     f.promotesValue .fairness, f.promotesValue .justice, f.promotesValue .democracy,
     f.promotesValue .freedom]

@[legal_model] def art23Model : LegalModel (Art23Facts → FactStatus) :=
  art23CommonValues.withExpected art23Aligned
    "第23条主张超越国家、民族、文化差异并弘扬六项全人类共同价值。"
    "属倡议性对外目标条款。"

theorem art23_common_values_iff (f : Art23Facts) :
    (art23Aligned f = .established ↔
      f.transcendsDifferences = .established ∧
      f.promotesValue .peace = .established ∧
      f.promotesValue .development = .established ∧
      f.promotesValue .fairness = .established ∧
      f.promotesValue .justice = .established ∧
      f.promotesValue .democracy = .established ∧
      f.promotesValue .freedom = .established) ∧
    (art23Aligned f = .negated ↔
      f.transcendsDifferences = .negated ∨
      f.promotesValue .peace = .negated ∨
      f.promotesValue .development = .negated ∨
      f.promotesValue .fairness = .negated ∨
      f.promotesValue .justice = .negated ∨
      f.promotesValue .democracy = .negated ∨
      f.promotesValue .freedom = .negated) := by
  constructor
  · simp only [art23Aligned, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art23Aligned, fs_all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-- 第24条文明观输入事实。 -/
@[legal_model] structure Art24CivilizationFacts where
  equalityMutualLearningDialogueInclusion : FactStatus
  respectsDiversity : FactStatus
  promotesDialogue : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art24CivilizationAligned (f : Art24CivilizationFacts) : FactStatus :=
  FactStatus.all [f.equalityMutualLearningDialogueInclusion, f.respectsDiversity, f.promotesDialogue]

@[legal_model] def art24CivilizationModel : LegalModel (Art24CivilizationFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 24, "1"⟩,
     "中华人民共和国坚持平等、互鉴、对话、包容的文明观，尊重文明多样性，推动不同文明交流对话。"⟩
    "第24条确立平等、互鉴、对话、包容的文明观与尊重多样性、推动交流对话三项合取目标。"
    "属文化文明对外政策目标条款。"
    art24CivilizationAligned
    (externalFacts := ["待核活动是否遵循第24条文明观要素。"])

theorem art24_civilization_iff (f : Art24CivilizationFacts) :
    (art24CivilizationAligned f = .established ↔
      f.equalityMutualLearningDialogueInclusion = .established ∧
      f.respectsDiversity = .established ∧
      f.promotesDialogue = .established) ∧
    (art24CivilizationAligned f = .negated ↔
      f.equalityMutualLearningDialogueInclusion = .negated ∨
      f.respectsDiversity = .negated ∨
      f.promotesDialogue = .negated) := by
  constructor
  · simp only [art24CivilizationAligned, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art24CivilizationAligned, fs_all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-- 第25条全球环境气候治理输入事实。 -/
@[legal_model] structure Art25ClimateFacts where
  participatesGlobalClimateGovernance : FactStatus
  greenLowCarbonCooperation : FactStatus
  globalEcologicalCivilization : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art25ClimateAligned (f : Art25ClimateFacts) : FactStatus :=
  FactStatus.all [f.participatesGlobalClimateGovernance, f.greenLowCarbonCooperation, f.globalEcologicalCivilization]

@[legal_model] def art25ClimateModel : LegalModel (Art25ClimateFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 25, "1"⟩,
     "中华人民共和国积极参与全球环境气候治理，加强绿色低碳国际合作，共谋全球生态文明建设，推动构建公平合理、合作共赢的全球环境气候治理体系。"⟩
    "第25条确立参与全球环境气候治理、绿色低碳国际合作与生态文明建设三项合取方向。"
    "不替代具体国际气候条约减排义务核验。"
    art25ClimateAligned
    (externalFacts := ["待核环境气候合作是否符合第25条三项要素。"])

theorem art25_climate_iff (f : Art25ClimateFacts) :
    (art25ClimateAligned f = .established ↔
      f.participatesGlobalClimateGovernance = .established ∧
      f.greenLowCarbonCooperation = .established ∧
      f.globalEcologicalCivilization = .established) ∧
    (art25ClimateAligned f = .negated ↔
      f.participatesGlobalClimateGovernance = .negated ∨
      f.greenLowCarbonCooperation = .negated ∨
      f.globalEcologicalCivilization = .negated) := by
  constructor
  · simp only [art25ClimateAligned, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art25ClimateAligned, fs_all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-- 第26条高水平对外开放与对外经贸合作输入事实。 -/
@[legal_model] structure Art26EconomicFacts where
  highLevelOpeningUpAndTrade : FactStatus
  protectsForeignInvestmentByLaw : FactStatus
  encouragesOutboundInvestmentAndBRI : FactStatus
  upholdsMultilateralTradingSystem : FactStatus
  involvesUnilateralismOrProtectionism : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art26EconomicAligned (f : Art26EconomicFacts) : FactStatus :=
  FactStatus.all
    [f.highLevelOpeningUpAndTrade, f.protectsForeignInvestmentByLaw,
     f.encouragesOutboundInvestmentAndBRI, f.upholdsMultilateralTradingSystem,
     f.involvesUnilateralismOrProtectionism.not]

@[legal_model] def art26EconomicModel : LegalModel (Art26EconomicFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 26, "1"⟩,
     "中华人民共和国坚持推进高水平对外开放，发展对外贸易，积极促进和依法保护外商投资，鼓励开展对外投资等对外经济合作，推动共建“一带一路”高质量发展，维护多边贸易体制，反对单边主义和保护主义，推动建设开放型世界经济。"⟩
    "第26条要求推进高水平对外开放、依法保护外商投资、鼓励对外经济合作与“一带一路”共建、维护多边贸易体制且反对单边主义和保护主义。"
    "具体外贸与外商投资准入规则仍须依《对外贸易法》《外商投资法》等单行法审查。"
    art26EconomicAligned
    (externalFacts := ["对外经贸举措是否依法保护外资、维护多边体制且不构成单边主义或保护主义。"])

theorem art26_economic_iff (f : Art26EconomicFacts) :
    (art26EconomicAligned f = .established ↔
      f.highLevelOpeningUpAndTrade = .established ∧
      f.protectsForeignInvestmentByLaw = .established ∧
      f.encouragesOutboundInvestmentAndBRI = .established ∧
      f.upholdsMultilateralTradingSystem = .established ∧
      f.involvesUnilateralismOrProtectionism = .negated) ∧
    (art26EconomicAligned f = .negated ↔
      f.highLevelOpeningUpAndTrade = .negated ∨
      f.protectsForeignInvestmentByLaw = .negated ∨
      f.encouragesOutboundInvestmentAndBRI = .negated ∨
      f.upholdsMultilateralTradingSystem = .negated ∨
      f.involvesUnilateralismOrProtectionism = .established) := by
  constructor
  · simp only [art26EconomicAligned, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    cases f.involvesUnilateralismOrProtectionism <;> simp [FactStatus.not]
  · simp only [art26EconomicAligned, fs_all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    cases f.involvesUnilateralismOrProtectionism <;> simp [FactStatus.not]

theorem art26_protectionism_violates_policy (f : Art26EconomicFacts)
    (h : f.involvesUnilateralismOrProtectionism = .established) :
    art26EconomicAligned f = .negated := by
  unfold art26EconomicAligned
  apply fs_all_neg_of_mem
  rw [h]
  simp [FactStatus.not]

/-- 第27条第1款明列的五种对外援助方式。 -/
@[legal_model, legal_non_action] inductive Art27AidMethod where
  | economic | technical | material | talent | management
  deriving DecidableEq, Repr

@[legal_model] def art27AidMethods : LegalModel (List Art27AidMethod) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 27, "1"⟩,
       "中华人民共和国通过经济、技术、物资、人才、管理等方式开展对外援助，促进发展中国家经济发展和社会进步，增强其自主可持续发展能力，推动国际发展合作。"⟩
      "第27条第1款明列经济、技术、物资、人才、管理五种对外援助方式。"
      "条文含“等方式”保留开放性，第3款对全部对外援助施加三项强制红线。")
    [("经济", .economic), ("技术", .technical), ("物资", .material),
     ("人才", .talent), ("管理", .management)]

@[legal_model] def art27AidMethodMapping : LegalModel.EnumerationMapping art27AidMethods :=
  art27AidMethods.mapAtoms
    [("经济", .economic), ("技术", .technical), ("物资", .material),
     ("人才", .talent), ("管理", .management)]

/-- 第27条对外援助与人道主义援助审查输入。 -/
@[legal_model] structure Art27AidFacts where
  isDevelopmentOrHumanitarianAid : FactStatus
  respectsRecipientSovereignty : FactStatus
  interferesRecipientInternalAffairs : FactStatus
  attachesPoliticalConditions : FactStatus
  deriving DecidableEq, Repr

/-- 第27条第3款三项红线审查：对外援助须尊重他国主权、不干涉他国内政且不附加任何政治条件。 -/
@[legal_model] def art27AidPermitted (f : Art27AidFacts) : FactStatus :=
  FactStatus.all
    [f.isDevelopmentOrHumanitarianAid,
     f.respectsRecipientSovereignty,
     f.interferesRecipientInternalAffairs.not,
     f.attachesPoliticalConditions.not]

@[legal_model] def art27AidModel : LegalModel (Art27AidFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 27, "3"⟩,
     "中华人民共和国开展对外援助坚持尊重他国主权，不干涉他国内政，不附加任何政治条件。"⟩
    "开展对外援助与国际人道主义援助须同时满足尊重他国主权、不干涉他国内政、不附加任何政治条件三项红线；附加任何政治条件或干涉内政即违反本条。"
    "不代替具体对外援助预算审批与涉外项目管理办法。"
    art27AidPermitted
    (methods := [.literal, .systematic])
    (supporting :=
      [.related art27AidMethods.reading.source "第27条第1款规定发展援助五类方式及目标。",
       .related ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 27, "2"⟩,
        "中华人民共和国开展国际人道主义合作和援助，加强防灾减灾救灾国际合作，协助有关国家应对人道主义紧急状况。"⟩
        "第27条第2款规定国际人道主义合作和援助。"])
    (externalFacts := ["对外援助项目是否尊重受援国主权、是否干涉内政、是否附加任何政治条件。"])

theorem art27_aid_redlines_iff (f : Art27AidFacts) :
    (art27AidPermitted f = .established ↔
      f.isDevelopmentOrHumanitarianAid = .established ∧
      f.respectsRecipientSovereignty = .established ∧
      f.interferesRecipientInternalAffairs = .negated ∧
      f.attachesPoliticalConditions = .negated) ∧
    (art27AidPermitted f = .negated ↔
      f.isDevelopmentOrHumanitarianAid = .negated ∨
      f.respectsRecipientSovereignty = .negated ∨
      f.interferesRecipientInternalAffairs = .established ∨
      f.attachesPoliticalConditions = .established) := by
  unfold art27AidPermitted
  cases f.isDevelopmentOrHumanitarianAid <;> cases f.respectsRecipientSovereignty <;>
    cases f.interferesRecipientInternalAffairs <;> cases f.attachesPoliticalConditions <;> decide

theorem art27_political_condition_bars_aid (f : Art27AidFacts)
    (h : f.attachesPoliticalConditions = .established) :
    art27AidPermitted f = .negated := by
  unfold art27AidPermitted
  apply fs_all_neg_of_mem
  rw [h]
  simp [FactStatus.not]

theorem art27_undetermined_condition_preserves_undetermined (f : Art27AidFacts)
    (h1 : f.isDevelopmentOrHumanitarianAid = .established)
    (h2 : f.respectsRecipientSovereignty = .established)
    (h3 : f.interferesRecipientInternalAffairs = .negated)
    (h4 : f.attachesPoliticalConditions = .undetermined) :
    art27AidPermitted f = .undetermined := by
  simp [art27AidPermitted, h1, h2, h3, h4, FactStatus.not, FactStatus.all, FactStatus.and]

/-- 第28条明列的十个对外交流合作领域。 -/
@[legal_model, legal_non_action] inductive Art28ExchangeDomain where
  | education | scienceTech | culture | health | sports
  | society | ecology | military | security | ruleOfLaw
  deriving DecidableEq, Repr

@[legal_model] def art28ExchangeDomains : LegalModel (List Art28ExchangeDomain) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 28, "1"⟩,
       "中华人民共和国根据发展对外关系的需要，开展教育、科技、文化、卫生、体育、社会、生态、军事、安全、法治等领域交流合作。"⟩
      "第28条明列教育、科技、文化、卫生、体育、社会、生态、军事、安全、法治十个交流合作领域，并以“等领域”保留开放性。"
      "开展具体领域交流合作仍须遵守各该领域的专门法与职权分工。")
    [("教育", .education), ("科技", .scienceTech), ("文化", .culture),
     ("卫生", .health), ("体育", .sports), ("社会", .society),
     ("生态", .ecology), ("军事", .military), ("安全", .security),
     ("法治", .ruleOfLaw)]

@[legal_model] def art28ExchangeDomainMapping :
    LegalModel.EnumerationMapping art28ExchangeDomains :=
  art28ExchangeDomains.mapAtoms
    [("教育", .education), ("科技", .scienceTech), ("文化", .culture),
     ("卫生", .health), ("体育", .sports), ("社会", .society),
     ("生态", .ecology), ("军事", .military), ("安全", .security),
     ("法治", .ruleOfLaw)]

/-- 第28条领域交流合作前提核对：须根据发展对外关系的需要开展。 -/
@[legal_model] structure Art28Facts where
  domain : Art28ExchangeDomain
  neededForForeignRelations : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art28ExchangePermitted (f : Art28Facts) : FactStatus :=
  let _ := f.domain
  f.neededForForeignRelations

@[legal_model] def art28Model : LegalModel (Art28Facts → FactStatus) :=
  art28ExchangeDomains.withExpected art28ExchangePermitted
    "第28条授权根据发展对外关系的需要在十类明列领域开展交流合作。"
    "不排除“等领域”涵盖的其他合法对外交流领域。"

theorem art28_domain_exchange_iff (f : Art28Facts) :
    art28ExchangePermitted f = f.neededForForeignRelations :=
  rfl

/-! ## 第四章未覆盖制度（第29、32、34、36、37、38、39条） -/

/-- 第29条统筹推进国内法治和涉外法治输入事实。 -/
@[legal_model] structure Art29RuleOfLawFacts where
  coordinatesDomesticAndForeignRuleOfLaw : FactStatus
  strengthensForeignRelatedLegislation : FactStatus
  strengthensForeignRelatedSystem : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art29RuleOfLawAligned (f : Art29RuleOfLawFacts) : FactStatus :=
  FactStatus.all
    [f.coordinatesDomesticAndForeignRuleOfLaw, f.strengthensForeignRelatedLegislation, f.strengthensForeignRelatedSystem]

@[legal_model] def art29Model : LegalModel (Art29RuleOfLawFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 29, "1"⟩,
     "国家统筹推进国内法治和涉外法治，加强涉外领域立法，加强涉外法治体系建设。"⟩
    "第29条将统筹国内法治和涉外法治、加强涉外领域立法与加强涉外法治体系建设确立为制度建设基础任务。"
    "具体立法权限与程序仍适用《立法法》。"
    art29RuleOfLawAligned
    (externalFacts := ["涉外立法与法治体系建设举措的核定状态。"])

theorem art29_rule_of_law_iff (f : Art29RuleOfLawFacts) :
    (art29RuleOfLawAligned f = .established ↔
      f.coordinatesDomesticAndForeignRuleOfLaw = .established ∧
      f.strengthensForeignRelatedLegislation = .established ∧
      f.strengthensForeignRelatedSystem = .established) ∧
    (art29RuleOfLawAligned f = .negated ↔
      f.coordinatesDomesticAndForeignRuleOfLaw = .negated ∨
      f.strengthensForeignRelatedLegislation = .negated ∨
      f.strengthensForeignRelatedSystem = .negated) := by
  constructor
  · simp only [art29RuleOfLawAligned, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art29RuleOfLawAligned, fs_all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-- 第32条涉外法律法规实施及执法司法措施审查输入。 -/
@[legal_model] structure Art32EnforcementFacts where
  compliesIntlLawBasicPrinciples : FactStatus
  compliesIntlRelationsBasicNorms : FactStatus
  measureAuthorizedByDomesticLaw : FactStatus
  protectsStateCoreOrCitizensLawfulRights : FactStatus
  deriving DecidableEq, Repr

/-- 第32条：须在遵守国际法基本原则和国际关系基本准则的基础上依法采取执法、司法等措施，
以维护国家主权、安全、发展利益或保护中国公民、组织合法权益。 -/
@[legal_model] def art32EnforcementPermitted (f : Art32EnforcementFacts) : FactStatus :=
  FactStatus.all
    [f.compliesIntlLawBasicPrinciples, f.compliesIntlRelationsBasicNorms,
     f.measureAuthorizedByDomesticLaw, f.protectsStateCoreOrCitizensLawfulRights]

@[legal_model] def art32Model : LegalModel (Art32EnforcementFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 32, "1"⟩,
     "国家在遵守国际法基本原则和国际关系基本准则的基础上，加强涉外领域法律法规的实施和适用，并依法采取执法、司法等措施，维护国家主权、安全、发展利益，保护中国公民、组织合法权益。"⟩
    "第32条规定采取涉外执法、司法等措施须遵守国际法基本原则和国际关系基本准则并具有国内法依据，服务于维护国家核心利益或保护中国公民、组织合法权益。"
    "不替代具体域外适用条款或程序法的管辖要件审查。"
    art32EnforcementPermitted
    (externalFacts := ["执法或司法措施是否符合国际法基本原则、国际关系基本准则、国内法依据及保护目的。"])

theorem art32_enforcement_iff (f : Art32EnforcementFacts) :
    (art32EnforcementPermitted f = .established ↔
      f.compliesIntlLawBasicPrinciples = .established ∧
      f.compliesIntlRelationsBasicNorms = .established ∧
      f.measureAuthorizedByDomesticLaw = .established ∧
      f.protectsStateCoreOrCitizensLawfulRights = .established) ∧
    (art32EnforcementPermitted f = .negated ↔
      f.compliesIntlLawBasicPrinciples = .negated ∨
      f.compliesIntlRelationsBasicNorms = .negated ∨
      f.measureAuthorizedByDomesticLaw = .negated ∨
      f.protectsStateCoreOrCitizensLawfulRights = .negated) := by
  constructor
  · simp only [art32EnforcementPermitted, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art32EnforcementPermitted, fs_all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-- 第34条外交关系的建立发展与变更终止审查输入。 -/
@[legal_model] structure Art34DiplomaticFacts where
  oneChinaPrinciple : FactStatus
  fivePrinciples : FactStatus
  treatyOrIntlLawBasis : FactStatus
  actionIsNecessary : FactStatus
  deriving DecidableEq, Repr

/-- 第34条输出：分别刻画第1款建交/发展外交关系条件与第2款变更/终止外交领事关系等必要行动条件。 -/
@[legal_model] structure Art34Outcome where
  establishOrDevelopPermitted : FactStatus
  modifyOrTerminatePermitted : FactStatus
  deriving DecidableEq, Repr

/-- 第34条规则：
- 第1款：必须在一个中国原则基础上，按照和平共处五项原则建立和发展外交关系；
- 第2款：根据条约协定、国际法基本原则和国际关系基本准则，有权采取变更或终止外交、领事关系等必要外交行动。 -/
@[legal_model] def art34Evaluate (f : Art34DiplomaticFacts) : Art34Outcome :=
  { establishOrDevelopPermitted := f.oneChinaPrinciple.and f.fivePrinciples
    modifyOrTerminatePermitted := f.treatyOrIntlLawBasis.and f.actionIsNecessary }

@[legal_model] def art34Model : LegalModel (Art34DiplomaticFacts → Art34Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 34, "1"⟩,
     "中华人民共和国在一个中国原则基础上，按照和平共处五项原则同世界各国建立和发展外交关系。"⟩
    "第34条第1款将“一个中国原则”与和平共处五项原则确立为建立和发展外交关系的刚性前提；第2款授权依据条约、国际法基本原则和国际关系基本准则采取变更或终止外交、领事关系等必要外交行动。"
    "两款前提分别独立核定；是否实际采取外交行动属国家外交裁量。"
    art34Evaluate
    (methods := [.literal, .systematic])
    (supporting :=
      [.related ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 34, "2"⟩,
        "中华人民共和国根据缔结或者参加的条约和协定、国际法基本原则和国际关系基本准则，有权采取变更或者终止外交、领事关系等必要外交行动。"⟩
        "第34条第2款规定变更或终止外交、领事关系等必要外交行动依据。"])
    (externalFacts := ["对方国家是否坚持一个中国原则、是否符合和平共处五项原则、拟采取外交行动是否具备条约或国际法依据及必要性。"])

theorem art34_one_china_required_for_diplomatic_ties (f : Art34DiplomaticFacts)
    (h : f.oneChinaPrinciple = .negated) :
    (art34Evaluate f).establishOrDevelopPermitted = .negated := by
  simp [art34Evaluate, h, FactStatus.and]

theorem art34_outcomes_iff (f : Art34DiplomaticFacts) :
    ((art34Evaluate f).establishOrDevelopPermitted = .established ↔
      f.oneChinaPrinciple = .established ∧ f.fivePrinciples = .established) ∧
    ((art34Evaluate f).establishOrDevelopPermitted = .negated ↔
      f.oneChinaPrinciple = .negated ∨ f.fivePrinciples = .negated) ∧
    ((art34Evaluate f).modifyOrTerminatePermitted = .established ↔
      f.treatyOrIntlLawBasis = .established ∧ f.actionIsNecessary = .established) ∧
    ((art34Evaluate f).modifyOrTerminatePermitted = .negated ↔
      f.treatyOrIntlLawBasis = .negated ∨ f.actionIsNecessary = .negated) :=
  ⟨FactStatus.and_eq_established_iff _ _, fs_and_eq_negated_iff _ _,
   FactStatus.and_eq_established_iff _ _, fs_and_eq_negated_iff _ _⟩

/-! ### 第36条：外交特权豁免与外国国家及其财产豁免（双候选解释对照） -/

/-- 第36条两款明列的享有特权与豁免或国家财产豁免的五类对象。 -/
@[legal_model, legal_non_action] inductive Art36ImmunityBeneficiary where
  | foreignDiplomaticMission
  | foreignStateOfficial
  | intlOrganizationAndOfficial
  | foreignStateAndProperty
  deriving DecidableEq, Repr

@[legal_model] def art36Beneficiaries : LegalModel (List Art36ImmunityBeneficiary) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 36, "1"⟩,
       "中华人民共和国依据有关法律和缔结或者参加的条约和协定，给予外国外交机构、外国国家官员、国际组织及其官员相应的特权与豁免。"⟩
      "第36条第1款明列外国外交机构、外国国家官员、国际组织及其官员享有特权与豁免；第2款明列外国国家及其财产享有豁免。"
      "具体豁免例外及对等原则另见《外国国家豁免法》《外国中央银行财产司法强制措施豁免法》与外交/领事特权与豁免条例。"
      (supporting :=
        [.related ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 36, "2"⟩,
          "中华人民共和国依据有关法律和缔结或者参加的条约和协定，给予外国国家及其财产豁免。"⟩
          "第36条第2款规定外国国家及其财产豁免。"]))
    [("外国外交机构", .foreignDiplomaticMission),
     ("外国国家官员", .foreignStateOfficial),
     ("国际组织及其官员", .intlOrganizationAndOfficial),
     ("外国国家及其财产", .foreignStateAndProperty)]

@[legal_model] def art36BeneficiaryMapping : LegalModel.EnumerationMapping art36Beneficiaries :=
  art36Beneficiaries.mapAtoms
    [("外国外交机构", .foreignDiplomaticMission),
     ("外国国家官员", .foreignStateOfficial),
     ("国际组织及其官员", .intlOrganizationAndOfficial),
     ("外国国家及其财产", .foreignStateAndProperty)]

/-- 第36条“依据有关法律和缔结或者参加的条约和协定”的两种法学解释口径（均标为未核验候选，待法学复核）：
- `strictConjunctive`：严格按连词“和”的字面合取，同时要求存在国内有关法律及适用条约协定；
- `systematicDisjunctive`：按立法体系解释，具备国内有关法律（如《外国国家豁免法》《外国中央银行财产司法强制措施豁免法》）
  或者缔结/参加的条约协定之一即可成为给予豁免的规范依据。 -/
@[legal_auxiliary "用于并列对照第36条“有关法律和缔结或者参加的条约和协定”合取与析取两种法学读法，非条文明列枚举"]
inductive Art36BasisReading where
  | strictConjunctive
  | systematicDisjunctive
  deriving DecidableEq, Repr

/-- 第36条特权与豁免核对事实。 -/
@[legal_model] structure Art36ImmunityFacts where
  beneficiary : Art36ImmunityBeneficiary
  relevantDomesticLawApplies : FactStatus
  treatyOrAgreementApplies : FactStatus
  deriving DecidableEq, Repr

/-- 第36条在两种候选读法下的输出结果，显式区分第1款“特权与豁免”与第2款“国家及其财产豁免”。 -/
@[legal_model] structure Art36ImmunityOutcome where
  para1PrivilegesAndImmunities : FactStatus
  para2StatePropertyImmunity : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art36Evaluate (r : Art36BasisReading) (f : Art36ImmunityFacts) :
    Art36ImmunityOutcome :=
  let basis := match r with
    | .strictConjunctive => f.relevantDomesticLawApplies.and f.treatyOrAgreementApplies
    | .systematicDisjunctive => f.relevantDomesticLawApplies.or f.treatyOrAgreementApplies
  match f.beneficiary with
  | .foreignDiplomaticMission | .foreignStateOfficial | .intlOrganizationAndOfficial =>
      ⟨basis, .negated⟩
  | .foreignStateAndProperty =>
      ⟨.negated, basis⟩

@[legal_model] def art36Model :
    LegalModel (Art36BasisReading → Art36ImmunityFacts → Art36ImmunityOutcome) :=
  art36Beneficiaries.withExpected art36Evaluate
    "第36条区分第1款外交机构/官员/国际组织特权与豁免和第2款外国国家及其财产豁免；连词“和”的严格合取读法与体系析取读法并列保留。"
    "本模型仅核对第36条规范依据结构，不替代各单行豁免法中的放弃、商业活动例外与对等条款。"

/-- 第36条第2款外国国家及其财产豁免双候选解释登记（均标为 `.unverified`）。 -/
@[legal_model] def art36StateImmunityCandidate (r : Art36BasisReading) :
    Interpretation.Candidate Art36ImmunityFacts where
  id := match r with
    | .strictConjunctive => "foreign_relations.art36.strictConjunctive"
    | .systematicDisjunctive => "foreign_relations.art36.systematicDisjunctive"
  provisionId := "cn_02_051#36.2"
  methods := match r with
    | .strictConjunctive => [.literal]
    | .systematicDisjunctive => [.systematic, .purposive]
  basis := {
    kind := .doctrinalOpinion
    sourceTitle := "《对外关系法》第36条“有关法律和缔结或者参加的条约和协定”并列读法对照（待法学复核）"
    scopeNote := "检验在仅有国内单行豁免法而无双边/多边条约适用情形下两种读法的结论差异"
  }
  status := .unverified
  applies := fun f => f.beneficiary = .foreignStateAndProperty
  holds := fun f => (art36Evaluate r f).para2StatePropertyImmunity = .established

@[legal_model] def art36CandidateModel :
    LegalModel (Art36BasisReading → Interpretation.Candidate Art36ImmunityFacts) :=
  art36Beneficiaries.withExpected art36StateImmunityCandidate
    "将第36条“有关法律和条约协定”的严格合取读法与体系析取读法登记为未核验候选解释。"
    "候选登记不预设任何一方为有权解释结论。"

/-- 全输出与精确分歧域刻画定理：对任意第36条主体与规范依据事实，刻画两款输出的完整值，
并证明严格合取读法与体系析取读法结论一致，当且仅当国内法依据与条约协定依据的核定状态相同（同为成立、同为否定或同为未决）。 -/
theorem art36_full_outcome_and_exact_disagreement (f : Art36ImmunityFacts) :
    (art36Evaluate .strictConjunctive f = art36Evaluate .systematicDisjunctive f ↔
      f.relevantDomesticLawApplies = f.treatyOrAgreementApplies) ∧
    (f.beneficiary = .foreignStateAndProperty →
      (art36Evaluate .strictConjunctive f).para1PrivilegesAndImmunities = .negated ∧
      (art36Evaluate .systematicDisjunctive f).para1PrivilegesAndImmunities = .negated ∧
      (art36Evaluate .strictConjunctive f).para2StatePropertyImmunity =
        f.relevantDomesticLawApplies.and f.treatyOrAgreementApplies ∧
      (art36Evaluate .systematicDisjunctive f).para2StatePropertyImmunity =
        f.relevantDomesticLawApplies.or f.treatyOrAgreementApplies) ∧
    (f.beneficiary ≠ .foreignStateAndProperty →
      (art36Evaluate .strictConjunctive f).para2StatePropertyImmunity = .negated ∧
      (art36Evaluate .systematicDisjunctive f).para2StatePropertyImmunity = .negated ∧
      (art36Evaluate .strictConjunctive f).para1PrivilegesAndImmunities =
        f.relevantDomesticLawApplies.and f.treatyOrAgreementApplies ∧
      (art36Evaluate .systematicDisjunctive f).para1PrivilegesAndImmunities =
        f.relevantDomesticLawApplies.or f.treatyOrAgreementApplies) := by
  cases f with
  | mk ben law treaty =>
    cases ben <;> cases law <;> cases treaty <;> decide

/-- 非空真分歧定理：当外国国家及其财产依据我国国内单行法（如《外国中央银行财产司法强制措施豁免法》或《外国国家豁免法》）
享有豁免但与该国之间并无适用条约时，第36条第2款的严格合取读法与体系析取读法给出相反结论。 -/
theorem art36_basis_reading_disagree :
    Interpretation.DisagreeOn
      (fun f : Art36ImmunityFacts => f.beneficiary = .foreignStateAndProperty)
      (art36StateImmunityCandidate .strictConjunctive).holds
      (art36StateImmunityCandidate .systematicDisjunctive).holds := by
  refine ⟨⟨.foreignStateAndProperty, .established, .negated⟩, rfl, Or.inr ⟨?_, ?_⟩⟩
  · simp [art36StateImmunityCandidate, art36Evaluate, FactStatus.or]
  · simp [art36StateImmunityCandidate, art36Evaluate, FactStatus.and]

/-! ### 第37条：海外利益保护 -/

/-- 第37条海外利益保护核对输入。 -/
@[legal_model] structure Art37OverseasFacts where
  protectsChineseCitizensOrOrgsOverseas : FactStatus
  protectsStateOverseasInterests : FactStatus
  measuresLawfulAndNecessary : FactStatus
  deriving DecidableEq, Repr

/-- 第37条第1款：国家依法采取必要措施，保护中国公民和组织在海外的安全和正当权益，保护国家的海外利益不受威胁和侵害。 -/
@[legal_model] def art37ProtectionPermitted (f : Art37OverseasFacts) : FactStatus :=
  f.measuresLawfulAndNecessary.and (f.protectsChineseCitizensOrOrgsOverseas.or f.protectsStateOverseasInterests)

@[legal_model] def art37Model : LegalModel (Art37OverseasFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 37, "1"⟩,
     "国家依法采取必要措施，保护中国公民和组织在海外的安全和正当权益，保护国家的海外利益不受威胁和侵害。"⟩
    "第37条第1款授权国家为保护海外中国公民与组织安全和正当权益或保护国家海外利益而依法采取必要措施。"
    "具体领事保护与协助程序另见《中华人民共和国领事保护与协助条例》。"
    art37ProtectionPermitted
    (methods := [.literal, .systematic])
    (supporting :=
      [.related ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 37, "2"⟩,
        "国家加强海外利益保护体系、工作机制和能力建设。"⟩
        "第37条第2款规定海外利益保护体系、工作机制和能力建设。"])
    (externalFacts := ["拟采取措施是否依法且必要、保护对象是否为海外中国公民/组织或国家海外利益。"])

theorem art37_protection_iff (f : Art37OverseasFacts) :
    (art37ProtectionPermitted f = .established ↔
      f.measuresLawfulAndNecessary = .established ∧
      (f.protectsChineseCitizensOrOrgsOverseas = .established ∨
       f.protectsStateOverseasInterests = .established)) ∧
    (art37ProtectionPermitted f = .negated ↔
      f.measuresLawfulAndNecessary = .negated ∨
      (f.protectsChineseCitizensOrOrgsOverseas = .negated ∧
       f.protectsStateOverseasInterests = .negated)) := by
  unfold art37ProtectionPermitted
  cases f.measuresLawfulAndNecessary <;>
    cases f.protectsChineseCitizensOrOrgsOverseas <;>
    cases f.protectsStateOverseasInterests <;> decide

/-! ### 第38条：境内外国人与外国组织的保护、管理与禁止红线 -/

/-- 第38条两类外国主体：外国人与外国组织。 -/
@[legal_model, legal_non_action] inductive Art38ForeignSubject where
  | foreignIndividual
  | foreignOrganization
  deriving DecidableEq, Repr

@[legal_model] def art38ForeignSubjects : LegalModel (List Art38ForeignSubject) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 38, "1"⟩,
       "中华人民共和国依法保护在中国境内的外国人和外国组织的合法权利和利益。"⟩
      "第38条全条规范对象为外国人与外国组织两类主体，第2款分别规定外国人入境停留居留权能与外国组织境内活动管理。"
      "第1款与第3款以“在中国境内”为属地限定。")
    [("外国人", .foreignIndividual),
     ("外国组织", .foreignOrganization)]

@[legal_model] def art38ForeignSubjectMapping : LegalModel.EnumerationMapping art38ForeignSubjects :=
  art38ForeignSubjects.mapAtoms
    [("外国人", .foreignIndividual),
     ("外国组织", .foreignOrganization)]

/-- 第38条三款核对事实（显性区分主体位于中国境内 `inChinaTerritory` 与涉案活动发生在中国境内 `activityInChinaTerritory`）。 -/
@[legal_model] structure Art38Facts where
  subject : Art38ForeignSubject
  inChinaTerritory : FactStatus
  activityInChinaTerritory : FactStatus
  rightsAreLawful : FactStatus
  compliesChineseLaw : FactStatus
  endangersNationalSecurity : FactStatus
  harmsPublicInterest : FactStatus
  disruptsPublicOrder : FactStatus
  deriving DecidableEq, Repr

/-- 第38条三款综合判定输出。 -/
@[legal_model] structure Art38Outcome where
  para1LawfulRightsProtected : FactStatus
  para2EntryStayAuthorityApplies : FactStatus
  para2DomesticOrgManagementApplies : FactStatus
  para3DomesticComplianceMet : FactStatus
  deriving DecidableEq, Repr

/-- 第38条三款规则：
- 第1款：位于中国境内且权利利益合法时受依法保护；
- 第2款：入境停留居留准许/拒绝权能针对外国人；外国组织活动管理严格锚定“在境内的活动”（`activityInChinaTerritory`），不因该组织在华设有机构而自动扩展至其境外独立举办的活动；
- 第3款：境内外国人与外国组织须遵守中国法律，且不得危害国家安全、损害社会公共利益、破坏社会公共秩序。 -/
@[legal_model] def art38Evaluate (f : Art38Facts) : Art38Outcome :=
  { para1LawfulRightsProtected := f.inChinaTerritory.and f.rightsAreLawful
    para2EntryStayAuthorityApplies :=
      match f.subject with
      | .foreignIndividual => .established
      | .foreignOrganization => .negated
    para2DomesticOrgManagementApplies :=
      match f.subject with
      | .foreignOrganization => f.activityInChinaTerritory
      | .foreignIndividual => .negated
    para3DomesticComplianceMet :=
      FactStatus.all
        [f.inChinaTerritory, f.compliesChineseLaw,
         f.endangersNationalSecurity.not, f.harmsPublicInterest.not, f.disruptsPublicOrder.not] }

@[legal_model] def art38Model : LegalModel (Art38Facts → Art38Outcome) :=
  LegalModel.literal
    art38ForeignSubjects.reading.source
    "第38条分别确立中国境内外国人和外国组织合法权益保护、外国人入境停留居留管辖与外国组织在境内活动管理，以及境内守法与三项禁止红线。"
    "第2款外国组织管理权限以活动发生地（`activityInChinaTerritory`）为准，不因在华设有机构即推论对该组织境外独立活动具本款管理权；具体出境入境管理与境外非政府组织境内活动管理规则另见对应单行法律。"
    art38Evaluate
    (methods := [.literal, .systematic])
    (supporting :=
      [.related ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 38, "2"⟩,
        "国家有权准许或者拒绝外国人入境、停留居留，依法对外国组织在境内的活动进行管理。"⟩
        "第38条第2款区分外国人入境停留居留权能与外国组织在境内活动管理。",
       .related ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 38, "3"⟩,
        "在中国境内的外国人和外国组织应当遵守中国法律，不得危害中国国家安全、损害社会公共利益、破坏社会公共秩序。"⟩
        "第38条第3款规定守法义务与三项禁止红线。"])
    (externalFacts := ["主体类别、主体是否位于中国境内、涉案活动是否发生在中国境内、权益是否合法、是否守法及是否触犯三项禁止红线。"])

theorem art38_para3_compliance_iff (f : Art38Facts) :
    ((art38Evaluate f).para1LawfulRightsProtected = .established ↔
      f.inChinaTerritory = .established ∧ f.rightsAreLawful = .established) ∧
    ((art38Evaluate f).para1LawfulRightsProtected = .negated ↔
      f.inChinaTerritory = .negated ∨ f.rightsAreLawful = .negated) ∧
    ((art38Evaluate f).para3DomesticComplianceMet = .established ↔
      f.inChinaTerritory = .established ∧
      f.compliesChineseLaw = .established ∧
      f.endangersNationalSecurity = .negated ∧
      f.harmsPublicInterest = .negated ∧
      f.disruptsPublicOrder = .negated) ∧
    ((art38Evaluate f).para3DomesticComplianceMet = .negated ↔
      f.inChinaTerritory = .negated ∨
      f.compliesChineseLaw = .negated ∨
      f.endangersNationalSecurity = .established ∨
      f.harmsPublicInterest = .established ∨
      f.disruptsPublicOrder = .established) := by
  refine ⟨FactStatus.and_eq_established_iff _ _, fs_and_eq_negated_iff _ _, ?_, ?_⟩
  · simp only [art38Evaluate, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    cases f.endangersNationalSecurity <;> cases f.harmsPublicInterest <;>
      cases f.disruptsPublicOrder <;> simp [FactStatus.not]
  · simp only [art38Evaluate, fs_all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    cases f.endangersNationalSecurity <;> cases f.harmsPublicInterest <;>
      cases f.disruptsPublicOrder <;> simp [FactStatus.not]

theorem art38_para2_subject_asymmetry (f : Art38Facts) :
    ((art38Evaluate { f with subject := .foreignIndividual }).para2EntryStayAuthorityApplies = .established ∧
     (art38Evaluate { f with subject := .foreignIndividual }).para2DomesticOrgManagementApplies = .negated) ∧
    ((art38Evaluate { f with subject := .foreignOrganization }).para2EntryStayAuthorityApplies = .negated ∧
     (art38Evaluate { f with subject := .foreignOrganization }).para2DomesticOrgManagementApplies = f.activityInChinaTerritory) ∧
    -- 在华设有机构的外国组织在境外独立举办活动时，不触发第2款“在境内的活动”管理权限
    ((art38Evaluate { f with subject := .foreignOrganization, inChinaTerritory := .established, activityInChinaTerritory := .negated }).para2DomesticOrgManagementApplies = .negated) := by
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩

/-! ### 第39条：对外法治对话与执法、司法领域国际合作 -/

/-- 第39条第2款执法、司法国际合作依据输入。 -/
@[legal_model] structure Art39CooperationFacts where
  partnerIsForeignStateOrIntlOrg : FactStatus
  treatyOrAgreementBasis : FactStatus
  equalityAndReciprocityBasis : FactStatus
  deriving DecidableEq, Repr

/-- 第39条第2款：依据缔结或者参加的条约和协定，**或者**按照平等互惠原则，同外国、国际组织在执法、司法领域开展国际合作。 -/
@[legal_model] def art39CooperationPermitted (f : Art39CooperationFacts) : FactStatus :=
  f.partnerIsForeignStateOrIntlOrg.and (f.treatyOrAgreementBasis.or f.equalityAndReciprocityBasis)

@[legal_model] def art39Model : LegalModel (Art39CooperationFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 39, "2"⟩,
     "中华人民共和国根据缔结或者参加的条约和协定，或者按照平等互惠原则，同外国、国际组织在执法、司法领域开展国际合作。"⟩
    "第39条第2款明确以显式析取“或者”连接条约协定依据与平等互惠原则，二者具备其一即可同外国或国际组织开展执法、司法国际合作。"
    "具体刑事司法协助与引渡程序另适用《国际刑事司法协助法》与《引渡法》。"
    art39CooperationPermitted
    (methods := [.literal, .systematic])
    (supporting :=
      [.related ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 39, "1"⟩,
        "中华人民共和国加强多边双边法治对话，推进对外法治交流合作。"⟩
        "第39条第1款规定多边双边法治对话。",
       .related ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 39, "3"⟩,
        "国家深化拓展对外执法合作工作机制，完善司法协助体制机制，推进执法、司法领域国际合作。国家加强打击跨国犯罪、反腐败等国际合作。"⟩
        "第39条第3款规定执法司法合作机制及打击跨国犯罪、反腐败合作。"])
    (externalFacts := ["合作对象是否为外国或国际组织、是否存在适用条约协定或符合平等互惠原则。"])

theorem art39_cooperation_iff (f : Art39CooperationFacts) :
    (art39CooperationPermitted f = .established ↔
      f.partnerIsForeignStateOrIntlOrg = .established ∧
      (f.treatyOrAgreementBasis = .established ∨ f.equalityAndReciprocityBasis = .established)) ∧
    (art39CooperationPermitted f = .negated ↔
      f.partnerIsForeignStateOrIntlOrg = .negated ∨
      (f.treatyOrAgreementBasis = .negated ∧ f.equalityAndReciprocityBasis = .negated)) := by
  unfold art39CooperationPermitted
  cases f.partnerIsForeignStateOrIntlOrg <;> cases f.treatyOrAgreementBasis <;>
    cases f.equalityAndReciprocityBasis <;> decide

/-! ## 第五章（第40至44条）：发展对外关系的保障 -/

/-- 第40条综合保障体系核对输入。 -/
@[legal_model] structure Art40GuaranteeFacts where
  comprehensiveSupportSystem : FactStatus
  enhancesForeignRelationsAndInterestCapacity : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art40GuaranteeMet (f : Art40GuaranteeFacts) : FactStatus :=
  f.comprehensiveSupportSystem.and f.enhancesForeignRelationsAndInterestCapacity

@[legal_model] def art40Model : LegalModel (Art40GuaranteeFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 40, "1"⟩,
     "国家健全对外工作综合保障体系，增强发展对外关系、维护国家利益的能力。"⟩
    "第40条要求健全对外工作综合保障体系并增强发展对外关系与维护国家利益能力。"
    "属第五章总括保障条款，具体经费、人才、公众支持与国际传播保障分见第41至44条。"
    art40GuaranteeMet
    (externalFacts := ["综合保障体系健全程度及能力建设核定状态。"])

theorem art40_guarantee_iff (f : Art40GuaranteeFacts) :
    (art40GuaranteeMet f = .established ↔
      f.comprehensiveSupportSystem = .established ∧
      f.enhancesForeignRelationsAndInterestCapacity = .established) ∧
    (art40GuaranteeMet f = .negated ↔
      f.comprehensiveSupportSystem = .negated ∨
      f.enhancesForeignRelationsAndInterestCapacity = .negated) :=
  ⟨FactStatus.and_eq_established_iff _ _, fs_and_eq_negated_iff _ _⟩

/-- 第41条经费保障机制核对输入：须同时适应发展对外关系需求与国民经济发展水平。 -/
@[legal_model] structure Art41FundingFacts where
  requiredFundingGuaranteed : FactStatus
  matchedToForeignRelationsDemand : FactStatus
  matchedToNationalEconomicLevel : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art41FundingCompliant (f : Art41FundingFacts) : FactStatus :=
  FactStatus.all [f.requiredFundingGuaranteed, f.matchedToForeignRelationsDemand, f.matchedToNationalEconomicLevel]

@[legal_model] def art41Model : LegalModel (Art41FundingFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 41, "1"⟩,
     "国家保障对外工作所需经费，建立与发展对外关系需求和国民经济发展水平相适应的经费保障机制。"⟩
    "第41条确立对外工作经费保障义务及与对外关系需求、国民经济发展水平双适应机制。"
    "具体预算编制与拨付程序仍适用《预算法》。"
    art41FundingCompliant
    (externalFacts := ["对外工作经费是否落实以及经费机制是否符合双适应标准。"])

theorem art41_funding_iff (f : Art41FundingFacts) :
    (art41FundingCompliant f = .established ↔
      f.requiredFundingGuaranteed = .established ∧
      f.matchedToForeignRelationsDemand = .established ∧
      f.matchedToNationalEconomicLevel = .established) ∧
    (art41FundingCompliant f = .negated ↔
      f.requiredFundingGuaranteed = .negated ∨
      f.matchedToForeignRelationsDemand = .negated ∨
      f.matchedToNationalEconomicLevel = .negated) := by
  constructor
  · simp only [art41FundingCompliant, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art41FundingCompliant, fs_all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-- 第42条明列的对外工作人才队伍建设五个环节。 -/
@[legal_model, legal_non_action] inductive Art42TalentStage where
  | cultivation | utilization | management | service | support
  deriving DecidableEq, Repr

@[legal_model] def art42TalentStages : LegalModel (List Art42TalentStage) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 42, "1"⟩,
       "国家加强对外工作人才队伍建设，采取措施推动做好人才培养、使用、管理、服务、保障等工作。"⟩
      "第42条明列对外工作人才的培养、使用、管理、服务、保障五个环节。"
      "条文中“等工作”保留开放外延，具体公务员或驻外人员管理适用专门法。")
    [("培养", .cultivation), ("使用", .utilization), ("管理", .management),
     ("服务", .service), ("保障", .support)]

@[legal_model] def art42TalentStageMapping : LegalModel.EnumerationMapping art42TalentStages :=
  art42TalentStages.mapAtoms
    [("培养", .cultivation), ("使用", .utilization), ("管理", .management),
     ("服务", .service), ("保障", .support)]

/-- 第42条人才保障全链条审查输入。 -/
@[legal_model] structure Art42TalentFacts where
  stageCovered : Art42TalentStage → FactStatus

@[legal_model] def art42TalentCompliant (f : Art42TalentFacts) : FactStatus :=
  FactStatus.all
    [f.stageCovered .cultivation, f.stageCovered .utilization, f.stageCovered .management,
     f.stageCovered .service, f.stageCovered .support]

@[legal_model] def art42Model : LegalModel (Art42TalentFacts → FactStatus) :=
  art42TalentStages.withExpected art42TalentCompliant
    "第42条要求统筹推进对外工作人才的培养、使用、管理、服务、保障五个环节。"
    "不替代具体人事与外事人才激励办法。"

theorem art42_talent_iff (f : Art42TalentFacts) :
    (art42TalentCompliant f = .established ↔
      f.stageCovered .cultivation = .established ∧
      f.stageCovered .utilization = .established ∧
      f.stageCovered .management = .established ∧
      f.stageCovered .service = .established ∧
      f.stageCovered .support = .established) ∧
    (art42TalentCompliant f = .negated ↔
      f.stageCovered .cultivation = .negated ∨
      f.stageCovered .utilization = .negated ∨
      f.stageCovered .management = .negated ∨
      f.stageCovered .service = .negated ∨
      f.stageCovered .support = .negated) := by
  constructor
  · simp only [art42TalentCompliant, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art42TalentCompliant, fs_all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-- 第43条促进社会公众理解和支持对外工作输入事实。 -/
@[legal_model] structure Art43PublicSupportFacts where
  usesDiverseForms : FactStatus
  promotesPublicUnderstandingAndSupport : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art43PublicSupportMet (f : Art43PublicSupportFacts) : FactStatus :=
  f.usesDiverseForms.and f.promotesPublicUnderstandingAndSupport

@[legal_model] def art43Model : LegalModel (Art43PublicSupportFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 43, "1"⟩,
     "国家通过多种形式促进社会公众理解和支持对外工作。"⟩
    "第43条要求通过多种形式促进社会公众理解和支持对外工作。"
    "不限定具体宣传或公共外交形式。"
    art43PublicSupportMet
    (externalFacts := ["是否通过多种形式开展工作及是否促进公众理解和支持。"])

theorem art43_public_support_iff (f : Art43PublicSupportFacts) :
    (art43PublicSupportMet f = .established ↔
      f.usesDiverseForms = .established ∧ f.promotesPublicUnderstandingAndSupport = .established) ∧
    (art43PublicSupportMet f = .negated ↔
      f.usesDiverseForms = .negated ∨ f.promotesPublicUnderstandingAndSupport = .negated) :=
  ⟨FactStatus.and_eq_established_iff _ _, fs_and_eq_negated_iff _ _⟩

/-- 第44条国际传播能力建设输入事实。 -/
@[legal_model] structure Art44CommFacts where
  advancesIntlCommCapacity : FactStatus
  promotesWorldUnderstandingOfChina : FactStatus
  promotesCivilizationExchange : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art44CommMet (f : Art44CommFacts) : FactStatus :=
  FactStatus.all [f.advancesIntlCommCapacity, f.promotesWorldUnderstandingOfChina, f.promotesCivilizationExchange]

@[legal_model] def art44Model : LegalModel (Art44CommFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 44, "1"⟩,
     "国家推进国际传播能力建设，推动世界更好了解和认识中国，促进人类文明交流互鉴。"⟩
    "第44条确立推进国际传播能力建设、增进世界了解认识中国与促进文明交流互鉴三项合取目标。"
    "属对外传播与文明互鉴保障条款。"
    art44CommMet
    (externalFacts := ["国际传播能力建设及两项预期成效的核定状态。"])

theorem art44_comm_iff (f : Art44CommFacts) :
    (art44CommMet f = .established ↔
      f.advancesIntlCommCapacity = .established ∧
      f.promotesWorldUnderstandingOfChina = .established ∧
      f.promotesCivilizationExchange = .established) ∧
    (art44CommMet f = .negated ↔
      f.advancesIntlCommCapacity = .negated ∨
      f.promotesWorldUnderstandingOfChina = .negated ∨
      f.promotesCivilizationExchange = .negated) := by
  constructor
  · simp only [art44CommMet, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art44CommMet, fs_all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-! ## 匿名边界与反例回归 -/

example :
    (art20Evaluate ⟨.established, .established, .negated, .established, .negated, .established⟩).peacekeepingEligible = .negated ∧
    (art20Evaluate ⟨.established, .established, .established, .established, .established, .established⟩).nonProliferationCompliant = .negated := by
  decide

example :
    art27AidPermitted ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art27AidPermitted ⟨.established, .established, .negated, .undetermined⟩ = .undetermined := by
  decide

example :
    (art36Evaluate .strictConjunctive ⟨.foreignStateAndProperty, .established, .negated⟩).para2StatePropertyImmunity = .negated ∧
    (art36Evaluate .systematicDisjunctive ⟨.foreignStateAndProperty, .established, .negated⟩).para2StatePropertyImmunity = .established ∧
    (art36Evaluate .systematicDisjunctive ⟨.foreignStateAndProperty, .undetermined, .negated⟩).para2StatePropertyImmunity = .undetermined := by
  decide

example :
    art39CooperationPermitted ⟨.established, .negated, .established⟩ = .established ∧
    art39CooperationPermitted ⟨.established, .negated, .undetermined⟩ = .undetermined := by
  decide

end CnLaw.Semantics.Constitutional.ForeignRelationsTreaties.ForeignRelationsTasksRegimesGuarantees
