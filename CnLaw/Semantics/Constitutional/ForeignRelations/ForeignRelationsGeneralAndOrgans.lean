import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国对外关系法》总则与对外关系的职权（第1至16条）

对应全国目录 `cn_02_051`（2023年6月28日第十四届全国人民代表大会常务委员会第三次会议通过，
自2023年7月1日起施行）。所有引文逐字核对自固定镜像 `lexifina/china-law@8cfb75cf/法律/对外关系法`。

本模块建模第一章总则（第1至8条：立法目的与宪法依据、适用范围、指导思想、独立自主和平外交政策与
和平共处五项原则、党的集中统一领导、七类主体维护国家五项利益义务、民间交流鼓励与表彰奖励、
涉外违法损害国家利益法律责任）及第二章对外关系的职权（第9至16条：中央外事工作领导机构、
全国人大及其常委会、国家主席、国务院、中央军委、外交部及中央和国家机关、驻外外交机构及其统一领导、
省级地方经中央授权开展对外交流合作与省级人民政府依职权处理本行政区域事务）。

## 共用计算口径与模型边界
- 全部外部事实输入统一采用三态 `CnLaw.Organization.FactStatus`，已知否定优先于未决，绝不将
  `.undetermined` 静默折叠为 `.negated` 或 `.established`。
- 本模块仅建模《对外关系法》第1至16条自身的要件与职权边界，不修改既有
  `CnLaw.Semantics.Constitutional.ForeignRelations.TreatiesCountermeasuresSanctions`（第30、31、33、35、45条），
  亦不替代《宪法》与《缔结条约程序法》的具体条约批准程序规则。
-/

namespace CnLaw.Semantics.Constitutional.ForeignRelationsTreaties.ForeignRelationsGeneralAndOrgans

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.Interpretation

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

/-! ## 第1条：立法目的与宪法依据 -/

/-- 第1条规定的立法目的与宪法依据要件。 -/
@[legal_model] structure Art1PurposeFacts where
  developForeignRelations : FactStatus
  safeguardCoreInterests : FactStatus
  safeguardPeopleInterests : FactStatus
  modernizationAndRejuvenation : FactStatus
  worldPeaceAndSharedFuture : FactStatus
  constitutionalBasis : FactStatus
  deriving DecidableEq, Repr

/-- 第1条：发展对外关系、维护核心利益与人民利益、服务现代化强国与人类命运共同体，并以宪法为制定依据。 -/
@[legal_model] def art1PurposeCheck (f : Art1PurposeFacts) : FactStatus :=
  FactStatus.all
    [f.developForeignRelations, f.safeguardCoreInterests, f.safeguardPeopleInterests,
     f.modernizationAndRejuvenation, f.worldPeaceAndSharedFuture, f.constitutionalBasis]

@[legal_model] def art1PurposeModel : LegalModel (Art1PurposeFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 1, "1"⟩,
     "为了发展对外关系，维护国家主权、安全、发展利益，维护和发展人民利益，建设社会主义现代化强国，实现中华民族伟大复兴，促进世界和平与发展，推动构建人类命运共同体，根据宪法，制定本法。"⟩
    "第1条将宪法依据与发展对外关系、维护国家核心利益及人民利益、服务民族复兴与推动构建人类命运共同体共同确立为本法立法目的。"
    "仅刻画总则目的与宪法依据的规范核对框架，不代替具体条文的实体构成要件审查。"
    art1PurposeCheck
    (externalFacts := ["待核事项是否具有宪法依据并符合第1条各项立法目的要素。"])

theorem art1_purpose_iff (f : Art1PurposeFacts) :
    (art1PurposeCheck f = .established ↔
      f.developForeignRelations = .established ∧
      f.safeguardCoreInterests = .established ∧
      f.safeguardPeopleInterests = .established ∧
      f.modernizationAndRejuvenation = .established ∧
      f.worldPeaceAndSharedFuture = .established ∧
      f.constitutionalBasis = .established) ∧
    (art1PurposeCheck f = .negated ↔
      f.developForeignRelations = .negated ∨
      f.safeguardCoreInterests = .negated ∨
      f.safeguardPeopleInterests = .negated ∨
      f.modernizationAndRejuvenation = .negated ∨
      f.worldPeaceAndSharedFuture = .negated ∨
      f.constitutionalBasis = .negated) := by
  constructor
  · simp only [art1PurposeCheck, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art1PurposeCheck, fs_all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-! ## 第2条：本法适用范围 -/

/-- 第2条明列的对外关系与交流合作适用领域。 -/
@[legal_model, legal_non_action] inductive Art2ScopeDomain where
  | diplomaticRelations
  | economicExchange
  | culturalExchange
  | unAndIntlOrgRelations
  deriving DecidableEq, Repr

@[legal_model] def art2ScopeDomains : LegalModel (List Art2ScopeDomain) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 2, "1"⟩,
       "中华人民共和国发展同各国的外交关系和经济、文化等各领域的交流与合作，发展同联合国等国际组织的关系，适用本法。"⟩
      "第2条明列同各国的外交关系、经济与文化等各领域交流合作，以及同联合国等国际组织的关系。"
      "条文中“等各领域”“等国际组织”保留开放外延，本枚举仅记录原文显式列举项。")
    [("外交关系", .diplomaticRelations),
     ("经济", .economicExchange),
     ("文化", .culturalExchange),
     ("联合国等国际组织的关系", .unAndIntlOrgRelations)]

@[legal_model] def art2ScopeDomainMapping : LegalModel.EnumerationMapping art2ScopeDomains :=
  art2ScopeDomains.mapAtoms
    [("外交关系", .diplomaticRelations),
     ("经济", .economicExchange),
     ("文化", .culturalExchange),
     ("联合国等国际组织的关系", .unAndIntlOrgRelations)]

/-- 第2条适用范围输入事实：区分同各国关系/交流合作与同国际组织关系两条并列触发路径。 -/
@[legal_model] structure Art2ScopeFacts where
  isPRCRelation : FactStatus
  bilateralDiplomaticOrFieldExchange : FactStatus
  unOrIntlOrgRelation : FactStatus
  deriving DecidableEq, Repr

/-- 第2条适用判定：须属中华人民共和国对外关系，且落入同各国关系/交流合作或同国际组织关系之一。 -/
@[legal_model] def art2Applicable (f : Art2ScopeFacts) : FactStatus :=
  f.isPRCRelation.and (f.bilateralDiplomaticOrFieldExchange.or f.unOrIntlOrgRelation)

@[legal_model] def art2ScopeModel : LegalModel (Art2ScopeFacts → FactStatus) :=
  art2ScopeDomains.withExpected art2Applicable
    "本法适用于中华人民共和国发展同各国的外交关系及各领域交流合作，或者发展同联合国等国际组织的关系；两类对象择一即落入适用范围。"
    "仅判断是否落入第2条调整范围，不排除具体领域单行法的特别适用顺位。"

theorem art2_applicable_iff (f : Art2ScopeFacts) :
    (art2Applicable f = .established ↔
      f.isPRCRelation = .established ∧
      (f.bilateralDiplomaticOrFieldExchange = .established ∨
       f.unOrIntlOrgRelation = .established)) ∧
    (art2Applicable f = .negated ↔
      f.isPRCRelation = .negated ∨
      (f.bilateralDiplomaticOrFieldExchange = .negated ∧
       f.unOrIntlOrgRelation = .negated)) := by
  unfold art2Applicable
  cases f.isPRCRelation <;> cases f.bilateralDiplomaticOrFieldExchange <;>
    cases f.unOrIntlOrgRelation <;> decide

/-! ## 第3条：指导思想 -/

/-- 第3条指导思想与友好交往要件。 -/
@[legal_model] structure Art3GuidanceFacts where
  guidingIdeologyUpheld : FactStatus
  developsForeignRelations : FactStatus
  promotesFriendlyExchange : FactStatus
  deriving DecidableEq, Repr

/-- 第3条：坚持法定指导思想，发展对外关系、促进友好交往。 -/
@[legal_model] def art3GuidanceCheck (f : Art3GuidanceFacts) : FactStatus :=
  FactStatus.all [f.guidingIdeologyUpheld, f.developsForeignRelations, f.promotesFriendlyExchange]

@[legal_model] def art3GuidanceModel : LegalModel (Art3GuidanceFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 3, "1"⟩,
     "中华人民共和国坚持以马克思列宁主义、毛泽东思想、邓小平理论、“三个代表”重要思想、科学发展观、习近平新时代中国特色社会主义思想为指导，发展对外关系，促进友好交往。"⟩
    "第3条要求发展对外关系与促进友好交往须坚持马克思列宁主义、毛泽东思想、邓小平理论、“三个代表”重要思想、科学发展观和习近平新时代中国特色社会主义思想指导。"
    "属总则指导思想规范，各项要素由外部事实分别核定。"
    art3GuidanceCheck
    (externalFacts := ["待评估对外工作是否遵循法定指导思想并促进友好交往。"])

theorem art3_guidance_iff (f : Art3GuidanceFacts) :
    (art3GuidanceCheck f = .established ↔
      f.guidingIdeologyUpheld = .established ∧
      f.developsForeignRelations = .established ∧
      f.promotesFriendlyExchange = .established) ∧
    (art3GuidanceCheck f = .negated ↔
      f.guidingIdeologyUpheld = .negated ∨
      f.developsForeignRelations = .negated ∨
      f.promotesFriendlyExchange = .negated) := by
  constructor
  · simp only [art3GuidanceCheck, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art3GuidanceCheck, fs_all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-! ## 第4条：外交政策、和平共处五项原则与国际关系准则 -/

/-- 第4条第1款明列的和平共处五项原则。 -/
@[legal_model, legal_non_action] inductive FivePrinciple where
  | mutualRespectSovereigntyTerritorial
  | mutualNonAggression
  | nonInterferenceInternalAffairs
  | equalityMutualBenefit
  | peacefulCoexistence
  deriving DecidableEq, Repr

@[legal_model] def fivePrinciples : LegalModel (List FivePrinciple) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 4, "1"⟩,
       "中华人民共和国坚持独立自主的和平外交政策，坚持互相尊重主权和领土完整、互不侵犯、互不干涉内政、平等互利、和平共处的五项原则。"⟩
      "第4条第1款明列和平共处五项原则：互相尊重主权和领土完整、互不侵犯、互不干涉内政、平等互利、和平共处。"
      "仅记录本款明列五项原则，作为第4条外交政策合致审查的基准要素。")
    [("互相尊重主权和领土完整", .mutualRespectSovereigntyTerritorial),
     ("互不侵犯", .mutualNonAggression),
     ("互不干涉内政", .nonInterferenceInternalAffairs),
     ("平等互利", .equalityMutualBenefit),
     ("和平共处", .peacefulCoexistence)]

@[legal_model] def fivePrincipleMapping : LegalModel.EnumerationMapping fivePrinciples :=
  fivePrinciples.mapAtoms
    [("互相尊重主权和领土完整", .mutualRespectSovereigntyTerritorial),
     ("互不侵犯", .mutualNonAggression),
     ("互不干涉内政", .nonInterferenceInternalAffairs),
     ("平等互利", .equalityMutualBenefit),
     ("和平共处", .peacefulCoexistence)]

/-- 第4条三款外交政策与国际关系原则核对输入。 -/
@[legal_model] structure Art4PolicyFacts where
  independentPeacefulPolicy : FactStatus
  upholdsPrinciple : FivePrinciple → FactStatus
  peacefulDevelopmentAndOpeningUp : FactStatus
  compliesUNCharter : FactStatus
  peacefulDisputeSettlement : FactStatus
  usesOrThreatensForce : FactStatus
  sovereignEqualityAndRespectChoice : FactStatus

/-- 第4条合致判定：坚持独立自主和平外交政策、完整遵循五项原则、和平发展与对外开放、
遵守联合国宪章、和平解决争端且不使用武力或以武力相威胁、尊重各国主权平等与自主选择。 -/
@[legal_model] def art4PolicyCompliant (f : Art4PolicyFacts) : FactStatus :=
  FactStatus.all
    [f.independentPeacefulPolicy,
     f.upholdsPrinciple .mutualRespectSovereigntyTerritorial,
     f.upholdsPrinciple .mutualNonAggression,
     f.upholdsPrinciple .nonInterferenceInternalAffairs,
     f.upholdsPrinciple .equalityMutualBenefit,
     f.upholdsPrinciple .peacefulCoexistence,
     f.peacefulDevelopmentAndOpeningUp,
     f.compliesUNCharter,
     f.peacefulDisputeSettlement,
     f.usesOrThreatensForce.not,
     f.sovereignEqualityAndRespectChoice]

@[legal_model] def art4PolicyModel : LegalModel (Art4PolicyFacts → FactStatus) :=
  LegalModel.literal
    fivePrinciples.reading.source
    "第4条将独立自主和平外交政策、和平共处五项原则、和平发展与对外开放国策、遵守联合国宪章以及反对使用武力或以武力相威胁确立为共同准则；使用或威胁使用武力即背离本条准则。"
    "仅刻画第4条原则合致条件；涉及《联合国宪章》自卫权等特别国际法情形须结合宪章另行核定。"
    art4PolicyCompliant
    (methods := [.literal, .systematic])
    (supporting :=
      [.related ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 4, "2"⟩,
        "中华人民共和国坚持和平发展道路，坚持对外开放基本国策，奉行互利共赢开放战略。"⟩
        "第4条第2款规定和平发展道路与对外开放基本国策。",
       .related ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 4, "3"⟩,
        "中华人民共和国遵守联合国宪章宗旨和原则，维护世界和平与安全，促进全球共同发展，推动构建新型国际关系；主张以和平方式解决国际争端，反对在国际关系中使用武力或者以武力相威胁，反对霸权主义和强权政治；坚持国家不分大小、强弱、贫富一律平等，尊重各国人民自主选择的发展道路和社会制度。"⟩
        "第4条第3款规定联合国宪章遵守、和平解决争端及不使用武力原则。"])
    (externalFacts := ["涉外行动是否符合和平共处五项原则、联合国宪章及是否构成使用或威胁使用武力。"])

theorem art4_policy_iff (f : Art4PolicyFacts) :
    (art4PolicyCompliant f = .established ↔
      f.independentPeacefulPolicy = .established ∧
      f.upholdsPrinciple .mutualRespectSovereigntyTerritorial = .established ∧
      f.upholdsPrinciple .mutualNonAggression = .established ∧
      f.upholdsPrinciple .nonInterferenceInternalAffairs = .established ∧
      f.upholdsPrinciple .equalityMutualBenefit = .established ∧
      f.upholdsPrinciple .peacefulCoexistence = .established ∧
      f.peacefulDevelopmentAndOpeningUp = .established ∧
      f.compliesUNCharter = .established ∧
      f.peacefulDisputeSettlement = .established ∧
      f.usesOrThreatensForce = .negated ∧
      f.sovereignEqualityAndRespectChoice = .established) ∧
    (art4PolicyCompliant f = .negated ↔
      f.independentPeacefulPolicy = .negated ∨
      f.upholdsPrinciple .mutualRespectSovereigntyTerritorial = .negated ∨
      f.upholdsPrinciple .mutualNonAggression = .negated ∨
      f.upholdsPrinciple .nonInterferenceInternalAffairs = .negated ∨
      f.upholdsPrinciple .equalityMutualBenefit = .negated ∨
      f.upholdsPrinciple .peacefulCoexistence = .negated ∨
      f.peacefulDevelopmentAndOpeningUp = .negated ∨
      f.compliesUNCharter = .negated ∨
      f.peacefulDisputeSettlement = .negated ∨
      f.usesOrThreatensForce = .established ∨
      f.sovereignEqualityAndRespectChoice = .negated) := by
  constructor
  · simp only [art4PolicyCompliant, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    cases f.usesOrThreatensForce <;> simp [FactStatus.not]
  · simp only [art4PolicyCompliant, fs_all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    cases f.usesOrThreatensForce <;> simp [FactStatus.not]

theorem art4_use_of_force_violates_policy (f : Art4PolicyFacts)
    (h : f.usesOrThreatensForce = .established) :
    art4PolicyCompliant f = .negated := by
  unfold art4PolicyCompliant
  apply fs_all_neg_of_mem
  rw [h]
  simp [FactStatus.not]

theorem art4_force_undetermined_preserves_undetermined (f : Art4PolicyFacts)
    (h1 : f.independentPeacefulPolicy = .established)
    (h2 : ∀ p : FivePrinciple, f.upholdsPrinciple p = .established)
    (h3 : f.peacefulDevelopmentAndOpeningUp = .established)
    (h4 : f.compliesUNCharter = .established)
    (h5 : f.peacefulDisputeSettlement = .established)
    (h6 : f.usesOrThreatensForce = .undetermined)
    (h7 : f.sovereignEqualityAndRespectChoice = .established) :
    art4PolicyCompliant f = .undetermined := by
  simp [art4PolicyCompliant, h1, h2, h3, h4, h5, h6, h7, FactStatus.not, FactStatus.all, FactStatus.and]

/-! ## 第5条：中国共产党的集中统一领导 -/

/-- 第5条核对输入：是否属对外工作及是否坚持党的集中统一领导。 -/
@[legal_model] structure Art5LeadershipFacts where
  isForeignWork : FactStatus
  underCPCCentralizedLeadership : FactStatus
  deriving DecidableEq, Repr

/-- 第5条：对外工作须坚持中国共产党的集中统一领导。 -/
@[legal_model] def art5LeadershipCheck (f : Art5LeadershipFacts) : FactStatus :=
  f.isForeignWork.and f.underCPCCentralizedLeadership

@[legal_model] def art5LeadershipModel : LegalModel (Art5LeadershipFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 5, "1"⟩,
     "中华人民共和国对外工作坚持中国共产党的集中统一领导。"⟩
    "第5条确立中国共产党对中华人民共和国对外工作的集中统一领导原则。"
    "仅核对第5条领导体制原则要件，具体议事协调职责见第9条。"
    art5LeadershipCheck
    (externalFacts := ["待核事项是否属于对外工作及是否置于集中统一领导之下。"])

theorem art5_leadership_iff (f : Art5LeadershipFacts) :
    (art5LeadershipCheck f = .established ↔
      f.isForeignWork = .established ∧ f.underCPCCentralizedLeadership = .established) ∧
    (art5LeadershipCheck f = .negated ↔
      f.isForeignWork = .negated ∨ f.underCPCCentralizedLeadership = .negated) :=
  ⟨FactStatus.and_eq_established_iff _ _, fs_and_eq_negated_iff _ _⟩

/-! ## 第6条：各类国内主体在对外交流合作中的维护义务 -/

/-- 第6条明列承担维护责任和义务的七类主体。 -/
@[legal_model, legal_non_action] inductive Art6DutySubject where
  | stateOrgan
  | armedForces
  | politicalParty
  | peoplesOrganization
  | enterpriseOrInstitution
  | otherSocialOrganization
  | citizen
  deriving DecidableEq, Repr

@[legal_model] def art6DutySubjects : LegalModel (List Art6DutySubject) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 6, "1"⟩,
       "国家机关和武装力量、各政党和各人民团体、企业事业组织和其他社会组织以及公民，在对外交流合作中有维护国家主权、安全、尊严、荣誉、利益的责任和义务。"⟩
      "第6条明列国家机关、武装力量、各政党、各人民团体、企业事业组织、其他社会组织与公民七类义务主体。"
      "本枚举严格对应第6条列举的国内主体类别；外国主体义务另见第38条。")
    [("国家机关", .stateOrgan),
     ("武装力量", .armedForces),
     ("各政党", .politicalParty),
     ("各人民团体", .peoplesOrganization),
     ("企业事业组织", .enterpriseOrInstitution),
     ("其他社会组织", .otherSocialOrganization),
     ("公民", .citizen)]

@[legal_model] def art6DutySubjectMapping : LegalModel.EnumerationMapping art6DutySubjects :=
  art6DutySubjects.mapAtoms
    [("国家机关", .stateOrgan),
     ("武装力量", .armedForces),
     ("各政党", .politicalParty),
     ("各人民团体", .peoplesOrganization),
     ("企业事业组织", .enterpriseOrInstitution),
     ("其他社会组织", .otherSocialOrganization),
     ("公民", .citizen)]

/-- 第6条“武装力量”复用宪法总纲已登记的武装力量组织类别。 -/
@[legal_model, legal_organization_use] def art6DutySubjectOrgRefs :
    Organization.OrganizationReferences art6DutySubjectMapping :=
  art6DutySubjectMapping.orgRefs fun
    | .armedForces => some (.organizationType CnLaw.Semantics.Constitution.StateInstitutions.armedForcesType)
    | _ => none

/-- 第6条明列应当维护的五项国家价值与利益。 -/
@[legal_model, legal_non_action] inductive Art6ProtectedValue where
  | sovereignty
  | security
  | dignity
  | honor
  | interest
  deriving DecidableEq, Repr

@[legal_model] def art6ProtectedValues : LegalModel (List Art6ProtectedValue) :=
  LegalModel.ofAtoms
    (Reading.literal
      art6DutySubjects.reading.source
      "第6条明列国家主权、安全、尊严、荣誉、利益五项须予维护的对象。"
      "区别于第33条的三项核心利益（主权、安全、发展利益），第6条额外涵盖尊严与荣誉。")
    [("国家主权", .sovereignty),
     ("安全", .security),
     ("尊严", .dignity),
     ("荣誉", .honor),
     ("利益", .interest)]

@[legal_model] def art6ProtectedValueMapping : LegalModel.EnumerationMapping art6ProtectedValues :=
  art6ProtectedValues.mapAtoms
    [("国家主权", .sovereignty),
     ("安全", .security),
     ("尊严", .dignity),
     ("荣誉", .honor),
     ("利益", .interest)]

/-- 第6条履责事实输入。 -/
@[legal_model] structure Art6DutyFacts where
  subject : Art6DutySubject
  inForeignExchange : FactStatus
  safeguards : Art6ProtectedValue → FactStatus

/-- 第6条义务履行判定：所有七类主体在对外交流合作中均须同时维护主权、安全、尊严、荣誉、利益五项价值。 -/
@[legal_model] def art6DutyFulfilled (f : Art6DutyFacts) : FactStatus :=
  let _ := f.subject
  FactStatus.all
    [f.inForeignExchange,
     f.safeguards .sovereignty,
     f.safeguards .security,
     f.safeguards .dignity,
     f.safeguards .honor,
     f.safeguards .interest]

@[legal_model] def art6DutyModel : LegalModel (Art6DutyFacts → FactStatus) :=
  art6DutySubjects.withExpected art6DutyFulfilled
    "第6条所列七类主体在对外交流合作中均平等负有维护国家主权、安全、尊严、荣誉、利益五项价值的义务，缺一项即未完整履责。"
    "仅判定第6条义务履行状态；违背义务造成损害时的追责要件见第8条。"

theorem art6_duty_fulfilled_iff (f : Art6DutyFacts) :
    (art6DutyFulfilled f = .established ↔
      f.inForeignExchange = .established ∧
      f.safeguards .sovereignty = .established ∧
      f.safeguards .security = .established ∧
      f.safeguards .dignity = .established ∧
      f.safeguards .honor = .established ∧
      f.safeguards .interest = .established) ∧
    (art6DutyFulfilled f = .negated ↔
      f.inForeignExchange = .negated ∨
      f.safeguards .sovereignty = .negated ∨
      f.safeguards .security = .negated ∨
      f.safeguards .dignity = .negated ∨
      f.safeguards .honor = .negated ∨
      f.safeguards .interest = .negated) := by
  constructor
  · simp only [art6DutyFulfilled, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art6DutyFulfilled, fs_all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-! ## 第7条：民间对外友好交流合作与表彰奖励 -/

/-- 第7条鼓励与表彰奖励输入事实。 -/
@[legal_model] structure Art7CivicFacts where
  isNongovernmentalFriendlyExchange : FactStatus
  madeOutstandingContribution : FactStatus
  compliesWithStateRewardProvisions : FactStatus
  deriving DecidableEq, Repr

/-- 第7条评估结果：分别输出第1款鼓励对象状态与第2款表彰奖励资格状态。 -/
@[legal_model] structure Art7Outcome where
  encouraged : FactStatus
  rewardEligible : FactStatus
  deriving DecidableEq, Repr

/-- 第7条规则：第1款鼓励民间对外友好交流合作；第2款对在对外交流合作中做出突出贡献者，按国家有关规定给予表彰和奖励。 -/
@[legal_model] def art7Evaluate (f : Art7CivicFacts) : Art7Outcome :=
  { encouraged := f.isNongovernmentalFriendlyExchange
    rewardEligible := f.madeOutstandingContribution.and f.compliesWithStateRewardProvisions }

@[legal_model] def art7Model : LegalModel (Art7CivicFacts → Art7Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 7, "1"⟩,
     "国家鼓励积极开展民间对外友好交流合作。"⟩
    "第7条第1款确立鼓励民间对外友好交流合作；第2款规定表彰奖励须同时具备突出贡献事实并依照国家有关规定办理，且第2款贡献者不限于民间主体。"
    "不代替国家勋章和国家荣誉称号法或具体表彰奖励办法的评选程序。"
    art7Evaluate
    (methods := [.literal, .systematic])
    (supporting :=
      [.related ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 7, "2"⟩,
        "对在对外交流合作中做出突出贡献者，按照国家有关规定给予表彰和奖励。"⟩
        "第7条第2款规定表彰奖励条件。"])
    (externalFacts := ["活动是否属民间友好交流合作、是否做出突出贡献及是否符合国家有关表彰规定。"])

theorem art7_full_outcome (f : Art7CivicFacts) :
    (art7Evaluate f).encouraged = f.isNongovernmentalFriendlyExchange ∧
    ((art7Evaluate f).rewardEligible = .established ↔
      f.madeOutstandingContribution = .established ∧
      f.compliesWithStateRewardProvisions = .established) ∧
    ((art7Evaluate f).rewardEligible = .negated ↔
      f.madeOutstandingContribution = .negated ∨
      f.compliesWithStateRewardProvisions = .negated) :=
  ⟨rfl, FactStatus.and_eq_established_iff _ _, fs_and_eq_negated_iff _ _⟩

theorem art7_reward_eligible_iff (f : Art7CivicFacts) :
    ((art7Evaluate f).rewardEligible = .established ↔
      f.madeOutstandingContribution = .established ∧
      f.compliesWithStateRewardProvisions = .established) ∧
    ((art7Evaluate f).rewardEligible = .negated ↔
      f.madeOutstandingContribution = .negated ∨
      f.compliesWithStateRewardProvisions = .negated) :=
  ⟨FactStatus.and_eq_established_iff _ _, fs_and_eq_negated_iff _ _⟩

/-! ## 第8条：涉外违法损害国家利益的法律责任（单法/双法违法双读法） -/

/-- 第8条“违反本法和有关法律”的两种未核验解释读法：
- `disjunctiveEitherLaw`（择一集合指称读法）：违反《对外关系法》或者有关法律之一即可满足违法要件；
- `conjunctiveBothLaws`（累计读法）：须同时违反《对外关系法》与有关法律。 -/
@[legal_auxiliary "用于并列对照第8条“违反本法和有关法律”的择一读法与累计读法，非条文明列枚举"]
inductive Art8ViolationReading where
  | disjunctiveEitherLaw
  | conjunctiveBothLaws
  deriving DecidableEq, Repr

/-- 第8条追责要件输入（显性拆分“违反本法”与“违反有关法律”两项事实）。 -/
@[legal_model] structure Art8LiabilityFacts where
  violatesThisLaw : FactStatus
  violatesRelevantLaw : FactStatus
  inForeignExchanges : FactStatus
  harmsStateInterests : FactStatus
  deriving DecidableEq, Repr

/-- 在给定违法要件读法下判定第8条法律责任是否触发。 -/
@[legal_model] def art8LiabilityUnderReading (r : Art8ViolationReading) (f : Art8LiabilityFacts) :
    FactStatus :=
  let lawBreach := match r with
    | .disjunctiveEitherLaw => f.violatesThisLaw.or f.violatesRelevantLaw
    | .conjunctiveBothLaws => f.violatesThisLaw.and f.violatesRelevantLaw
  FactStatus.all [lawBreach, f.inForeignExchanges, f.harmsStateInterests]

/-- 第8条（默认择一读法，完整双读法对照见 `art8LiabilityUnderReading` 与 `art8ViolationCandidate`）：
任何组织和个人违反本法或有关法律、在对外交往中从事损害国家利益活动的，依法追究法律责任。 -/
@[legal_model] def art8LiabilityTriggered (f : Art8LiabilityFacts) : FactStatus :=
  art8LiabilityUnderReading .disjunctiveEitherLaw f

@[legal_model] def art8LiabilityModel :
    LegalModel (Art8ViolationReading → Art8LiabilityFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 8, "1"⟩,
     "任何组织和个人违反本法和有关法律，在对外交往中从事损害国家利益活动的，依法追究法律责任。"⟩
    "第8条追责条款适用于任何组织和个人，要求满足违法前提、处于对外交往情境、从事损害国家利益活动三项要件；模型拆分“违反本法”与“违反有关法律”并并列择一与累计两种读法。"
    "仅违反有关法律且其余要件成立时，择一读法返回肯定、累计读法返回否定，两读法均标为 unverified 交法学复核；具体民事、行政或刑事责任构成及量罚须另核有关单行法律。"
    art8LiabilityUnderReading
    (methods := [.literal, .systematic])
    (externalFacts := ["是否违反本法、是否违反有关法律、是否发生在对外交往中及是否损害国家利益。"])

@[legal_model] def art8DisjunctiveModel : LegalModel (Art8LiabilityFacts → FactStatus) :=
  art8LiabilityModel.withExpected art8LiabilityTriggered
    "第8条择一违法读法的单函数视图（与累计读法的并列对照见 art8LiabilityModel 与 art8ViolationCandidate）。"
    "仅代表择一读法，不预先排除累计读法。"

@[legal_model] def art8ViolationCandidate (r : Art8ViolationReading) :
    Interpretation.Candidate Art8LiabilityFacts where
  id := match r with
    | .disjunctiveEitherLaw => "foreign_relations.art8.disjunctiveEitherLaw"
    | .conjunctiveBothLaws => "foreign_relations.art8.conjunctiveBothLaws"
  provisionId := "cn_02_051#8.1"
  methods := [.literal, .systematic]
  basis := {
    kind := .doctrinalOpinion
    sourceTitle := "《对外关系法》第8条“违反本法和有关法律”择一与累计读法对照（待法学复核）"
    scopeNote := "对照仅违反有关法律（未单独违反本法其他条款）时两读法的分歧"
  }
  status := .unverified
  applies := fun f =>
    f.inForeignExchanges = .established ∧ f.harmsStateInterests = .established
  holds := fun f => art8LiabilityUnderReading r f = .established

@[legal_model] def art8ViolationCandidateModel :
    LegalModel (Art8ViolationReading → Interpretation.Candidate Art8LiabilityFacts) :=
  art8LiabilityModel.withExpected art8ViolationCandidate
    "并列登记第8条“违反本法和有关法律”的择一读法与累计读法，均标为 `unverified` 交法学复核。"
    "不预先裁断唯一有权解释口径。"

theorem art8_liability_iff (f : Art8LiabilityFacts) :
    (art8LiabilityUnderReading .disjunctiveEitherLaw f = .established ↔
      (f.violatesThisLaw = .established ∨ f.violatesRelevantLaw = .established) ∧
      f.inForeignExchanges = .established ∧
      f.harmsStateInterests = .established) ∧
    (art8LiabilityUnderReading .disjunctiveEitherLaw f = .negated ↔
      (f.violatesThisLaw = .negated ∧ f.violatesRelevantLaw = .negated) ∨
      f.inForeignExchanges = .negated ∨
      f.harmsStateInterests = .negated) ∧
    (art8LiabilityUnderReading .conjunctiveBothLaws f = .established ↔
      f.violatesThisLaw = .established ∧
      f.violatesRelevantLaw = .established ∧
      f.inForeignExchanges = .established ∧
      f.harmsStateInterests = .established) ∧
    (art8LiabilityUnderReading .conjunctiveBothLaws f = .negated ↔
      f.violatesThisLaw = .negated ∨
      f.violatesRelevantLaw = .negated ∨
      f.inForeignExchanges = .negated ∨
      f.harmsStateInterests = .negated) ∧
    Interpretation.DisagreeOn
      (fun x : Art8LiabilityFacts =>
        x.inForeignExchanges = .established ∧ x.harmsStateInterests = .established)
      (art8ViolationCandidate .disjunctiveEitherLaw).holds
      (art8ViolationCandidate .conjunctiveBothLaws).holds := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases f with | mk v1 v2 ex h => cases v1 <;> cases v2 <;> cases ex <;> cases h <;> decide
  · cases f with | mk v1 v2 ex h => cases v1 <;> cases v2 <;> cases ex <;> cases h <;> decide
  · cases f with | mk v1 v2 ex h => cases v1 <;> cases v2 <;> cases ex <;> cases h <;> decide
  · cases f with | mk v1 v2 ex h => cases v1 <;> cases v2 <;> cases ex <;> cases h <;> decide
  · refine ⟨⟨.negated, .established, .established, .established⟩, ⟨rfl, rfl⟩, Or.inl ⟨?_, ?_⟩⟩
    · simp only [art8ViolationCandidate]; decide
    · simp only [art8ViolationCandidate]; decide

theorem art8_no_harm_negates_liability (r : Art8ViolationReading) (f : Art8LiabilityFacts)
    (h : f.harmsStateInterests = .negated) :
    art8LiabilityUnderReading r f = .negated := by
  unfold art8LiabilityUnderReading
  apply fs_all_neg_of_mem
  rw [h]
  simp

theorem art8_undetermined_preserves_undetermined (f : Art8LiabilityFacts)
    (h1 : f.violatesThisLaw = .established)
    (h2 : f.inForeignExchanges = .established)
    (h3 : f.harmsStateInterests = .undetermined) :
    art8LiabilityTriggered f = .undetermined := by
  cases f.violatesRelevantLaw <;>
    simp [art8LiabilityTriggered, art8LiabilityUnderReading, h1, h2, h3,
      FactStatus.all, FactStatus.and, FactStatus.or]

/-! ## 第二章（第9至15条）：中央与驻外外交机构对外关系职权矩阵 -/

/-- 第二章第9至15条明列的中央及驻外机关类别。 -/
@[legal_model, legal_non_action] inductive CentralForeignOrgan where
  | centralForeignAffairsLeadingOrgan
  | npcAndNpcsCommittee
  | presidentOfPRC
  | stateCouncil
  | centralMilitaryCommission
  | ministryOfForeignAffairs
  | centralAndStateOrgans
  | diplomaticMissionAbroad
  | otherOrgan
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第二章第9至15条未明列的中央及驻外机关以外主体，用于检验越权边界"]
  CentralForeignOrgan.otherOrgan

@[legal_model] def centralForeignOrgans : LegalModel (List CentralForeignOrgan) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 9, "1"⟩,
       "中央外事工作领导机构负责对外工作的决策和议事协调，研究制定、指导实施国家对外战略和有关重大方针政策，负责对外工作的顶层设计、统筹协调、整体推进、督促落实。"⟩
      "第二章第9至15条依次规定中央外事工作领导机构、全国人大及其常委会、国家主席、国务院、中央军委、外交部、中央和国家机关以及驻外外交机构八类主体的对外关系职权。"
      "省级地方职权另见第16条；驻外外交机构的具体四类组成另见 Art15MissionKind。"
      (supporting :=
        [.related ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 10, "1"⟩,
          "全国人民代表大会及其常务委员会批准和废除同外国缔结的条约和重要协定，行使宪法和法律规定的对外关系职权。"⟩
          "第10条第1款明列全国人民代表大会及其常务委员会。",
         .related ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 11, "1"⟩,
          "中华人民共和国主席代表中华人民共和国，进行国事活动，行使宪法和法律规定的对外关系职权。"⟩
          "第11条明列中华人民共和国主席。",
         .related ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 12, "1"⟩,
          "国务院管理对外事务，同外国缔结条约和协定，行使宪法和法律规定的对外关系职权。"⟩
          "第12条明列国务院。",
         .related ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 13, "1"⟩,
          "中央军事委员会组织开展国际军事交流与合作，行使宪法和法律规定的对外关系职权。"⟩
          "第13条明列中央军事委员会。",
         .related ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 14, "1"⟩,
          "中华人民共和国外交部依法办理外交事务，承办党和国家领导人同外国领导人的外交往来事务。外交部加强对国家机关各部门、各地区对外交流合作的指导、协调、管理、服务。"⟩
          "第14条第1款明列中华人民共和国外交部。",
         .related ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 14, "2"⟩,
          "中央和国家机关按照职责分工，开展对外交流合作。"⟩
          "第14条第2款明列中央和国家机关。",
         .related ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 15, "1"⟩,
          "中华人民共和国驻外国的使馆、领馆以及常驻联合国和其他政府间国际组织的代表团等驻外外交机构对外代表中华人民共和国。"⟩
          "第15条第1款明列驻外外交机构。"]))
    [("中央外事工作领导机构", .centralForeignAffairsLeadingOrgan),
     ("全国人民代表大会及其常务委员会", .npcAndNpcsCommittee),
     ("中华人民共和国主席", .presidentOfPRC),
     ("国务院", .stateCouncil),
     ("中央军事委员会", .centralMilitaryCommission),
     ("中华人民共和国外交部", .ministryOfForeignAffairs),
     ("中央和国家机关", .centralAndStateOrgans),
     ("驻外外交机构", .diplomaticMissionAbroad)]

@[legal_model] def centralForeignOrganMapping :
    LegalModel.EnumerationMapping centralForeignOrgans :=
  centralForeignOrgans.mapAtoms
    [("中央外事工作领导机构", .centralForeignAffairsLeadingOrgan),
     ("全国人民代表大会及其常务委员会", .npcAndNpcsCommittee),
     ("中华人民共和国主席", .presidentOfPRC),
     ("国务院", .stateCouncil),
     ("中央军事委员会", .centralMilitaryCommission),
     ("中华人民共和国外交部", .ministryOfForeignAffairs),
     ("中央和国家机关", .centralAndStateOrgans),
     ("驻外外交机构", .diplomaticMissionAbroad)]

/-- 第二章中央机关复用宪法已登记的国家主席、国务院与中央军事委员会机关身份。 -/
@[legal_model, legal_organization_use] def centralForeignOrganRefs :
    Organization.OrganizationReferences centralForeignOrganMapping :=
  centralForeignOrganMapping.orgRefs fun
    | .presidentOfPRC => some (.organization CnLaw.Semantics.OrganizationAuthority.presidencyOrgId)
    | .stateCouncil => some (.organization CnLaw.Semantics.OrganizationAuthority.stateCouncilOrgId)
    | .centralMilitaryCommission => some (.organization CnLaw.Semantics.OrganizationAuthority.centralMilitaryCommissionOrgId)
    | _ => none

/-- 第9至15条明列的十项法定对外关系核心职能动作。 -/
@[legal_model, legal_action] inductive ForeignPowerAction where
  | topLevelDecisionAndStrategy
  | ratifyOrAbrogateImportantTreaty
  | parliamentaryForeignExchange
  | representStateAndStateAffairs
  | manageForeignAffairsAndConcludeTreaties
  | organizeIntlMilitaryExchange
  | handleDiplomaticAffairsAndGuide
  | departmentalForeignExchange
  | representPRCAbroadAsMission
  | unifiedLeadDiplomaticMissions
  deriving DecidableEq, Repr

@[legal_model] def foreignPowerActions : LegalModel (List ForeignPowerAction) :=
  LegalModel.ofAtoms
    (Reading.literal
      centralForeignOrgans.reading.source
      "第9至15条分别配置顶层决策战略、批准废除条约和重要协定、议会交往、代表国家与国事活动、管理对外事务与缔约、国际军事交流、办理外交事务与指导协调、按分工开展对外交流、驻外对外代表以及统一领导驻外外交机构十项职权。"
      "第10条第1款“批准和废除”与《缔结条约程序法》第3条第2、3款常委会决定+主席批准的二步制张力在跨法模块显性对照。"
      (supporting :=
        centralForeignOrgans.reading.supporting ++
        [.related ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 10, "2"⟩,
          "全国人民代表大会及其常务委员会积极开展对外交往，加强同各国议会、国际和地区议会组织的交流与合作。"⟩
          "第10条第2款规定全国人大及其常委会的议会对外交往职能。",
         .related ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 15, "2"⟩,
          "外交部统一领导驻外外交机构的工作。"⟩
          "第15条第2款规定外交部统一领导驻外外交机构的工作。"]))
    [("负责对外工作的决策和议事协调", .topLevelDecisionAndStrategy),
     ("批准和废除同外国缔结的条约和重要协定", .ratifyOrAbrogateImportantTreaty),
     ("积极开展对外交往，加强同各国议会、国际和地区议会组织的交流与合作", .parliamentaryForeignExchange),
     ("代表中华人民共和国，进行国事活动", .representStateAndStateAffairs),
     ("管理对外事务，同外国缔结条约和协定", .manageForeignAffairsAndConcludeTreaties),
     ("组织开展国际军事交流与合作", .organizeIntlMilitaryExchange),
     ("依法办理外交事务", .handleDiplomaticAffairsAndGuide),
     ("按照职责分工，开展对外交流合作", .departmentalForeignExchange),
     ("对外代表中华人民共和国", .representPRCAbroadAsMission),
     ("统一领导驻外外交机构的工作", .unifiedLeadDiplomaticMissions)]

@[legal_model] def foreignPowerActionMapping :
    LegalModel.EnumerationMapping foreignPowerActions :=
  foreignPowerActions.mapAtoms
    [("负责对外工作的决策和议事协调", .topLevelDecisionAndStrategy),
     ("批准和废除同外国缔结的条约和重要协定", .ratifyOrAbrogateImportantTreaty),
     ("积极开展对外交往，加强同各国议会、国际和地区议会组织的交流与合作", .parliamentaryForeignExchange),
     ("代表中华人民共和国，进行国事活动", .representStateAndStateAffairs),
     ("管理对外事务，同外国缔结条约和协定", .manageForeignAffairsAndConcludeTreaties),
     ("组织开展国际军事交流与合作", .organizeIntlMilitaryExchange),
     ("依法办理外交事务", .handleDiplomaticAffairsAndGuide),
     ("按照职责分工，开展对外交流合作", .departmentalForeignExchange),
     ("对外代表中华人民共和国", .representPRCAbroadAsMission),
     ("统一领导驻外外交机构的工作", .unifiedLeadDiplomaticMissions)]

/-- 共享动作词汇适配：将第9至15条十项职权动作映射至跨专题抽象行为概念。 -/
@[legal_model] def foreignPowerActionConcepts :
    LegalModel (ForeignPowerAction → List Shared.ActionVocabulary.Action) :=
  foreignPowerActions.withExpected
    (fun
      | .topLevelDecisionAndStrategy => [.decide, .lead]
      | .ratifyOrAbrogateImportantTreaty => [.approve, .abrogate]
      | .parliamentaryForeignExchange => [.cooperate]
      | .representStateAndStateAffairs => [.represent, .conduct]
      | .manageForeignAffairsAndConcludeTreaties => [.manage, .conclude]
      | .organizeIntlMilitaryExchange => [.organize, .cooperate]
      | .handleDiplomaticAffairsAndGuide => [.manage, .lead]
      | .departmentalForeignExchange => [.cooperate]
      | .representPRCAbroadAsMission => [.represent]
      | .unifiedLeadDiplomaticMissions => [.lead])
    "将第9至15条明列的十项对外关系核心职能映射至共享动作概念。"
    "仅抽取抽象动作成分，主体专属归属与条件约束仍由 art9To15PowerAuthorized 判定。"

/-- 第9至15条职权审查输入：对于第14条第2款须另核是否符合职责分工（`withinDivisionOfDuties`），
对于第14条第1款须另核是否依法办理（`accordingToLaw`）。 -/
@[legal_model] structure OrganPowerCase where
  organ : CentralForeignOrgan
  action : ForeignPowerAction
  accordingToLaw : FactStatus
  withinDivisionOfDuties : FactStatus
  deriving DecidableEq, Repr

/-- 第9至15条职权归属判定矩阵。 -/
@[legal_model] def art9To15PowerAuthorized (c : OrganPowerCase) : FactStatus :=
  match c.organ, c.action with
  | .centralForeignAffairsLeadingOrgan, .topLevelDecisionAndStrategy => .established
  | .npcAndNpcsCommittee, .ratifyOrAbrogateImportantTreaty => .established
  | .npcAndNpcsCommittee, .parliamentaryForeignExchange => .established
  | .presidentOfPRC, .representStateAndStateAffairs => .established
  | .stateCouncil, .manageForeignAffairsAndConcludeTreaties => .established
  | .centralMilitaryCommission, .organizeIntlMilitaryExchange => .established
  | .ministryOfForeignAffairs, .handleDiplomaticAffairsAndGuide => c.accordingToLaw
  | .ministryOfForeignAffairs, .unifiedLeadDiplomaticMissions => .established
  | .centralAndStateOrgans, .departmentalForeignExchange => c.withinDivisionOfDuties
  | .diplomaticMissionAbroad, .representPRCAbroadAsMission => .established
  | _, _ => .negated

@[legal_model] def art9To15PowerModel : LegalModel (OrganPowerCase → FactStatus) :=
  foreignPowerActions.withExpected art9To15PowerAuthorized
    "第9至15条为中央外事工作领导机构、全国人大及其常委会、国家主席、国务院、中央军委、外交部、中央和国家机关与驻外外交机构配置各自专属或按分工行使的对外职权；其中外交部办理外交事务须依法办理，中央和国家机关开展对外交流合作须符合职责分工。"
    "本矩阵刻画各条核心明列职权，不穷尽第10至13条“行使宪法和法律规定的对外关系职权”兜底项。"

theorem art9_leading_organ_exclusive (c : OrganPowerCase) :
    art9To15PowerAuthorized { c with action := .topLevelDecisionAndStrategy } = .established ↔
      c.organ = .centralForeignAffairsLeadingOrgan := by
  cases c with
  | mk organ _ law div =>
    cases organ <;> simp [art9To15PowerAuthorized]

theorem art10_npc_ratify_and_parliamentary_iff (c : OrganPowerCase) :
    (art9To15PowerAuthorized { c with action := .ratifyOrAbrogateImportantTreaty } = .established ↔
      c.organ = .npcAndNpcsCommittee) ∧
    (art9To15PowerAuthorized { c with action := .parliamentaryForeignExchange } = .established ↔
      c.organ = .npcAndNpcsCommittee) := by
  cases c with
  | mk organ _ law div =>
    cases organ <;> simp [art9To15PowerAuthorized]

theorem art11_president_represents_state_iff (c : OrganPowerCase) :
    art9To15PowerAuthorized { c with action := .representStateAndStateAffairs } = .established ↔
      c.organ = .presidentOfPRC := by
  cases c with
  | mk organ _ law div =>
    cases organ <;> simp [art9To15PowerAuthorized]

theorem art12_state_council_concludes_treaties_iff (c : OrganPowerCase) :
    art9To15PowerAuthorized { c with action := .manageForeignAffairsAndConcludeTreaties } = .established ↔
      c.organ = .stateCouncil := by
  cases c with
  | mk organ _ law div =>
    cases organ <;> simp [art9To15PowerAuthorized]

theorem art13_cmc_military_exchange_iff (c : OrganPowerCase) :
    art9To15PowerAuthorized { c with action := .organizeIntlMilitaryExchange } = .established ↔
      c.organ = .centralMilitaryCommission := by
  cases c with
  | mk organ _ law div =>
    cases organ <;> simp [art9To15PowerAuthorized]

/-- 第9至15条全矩阵三态刻画：覆盖全部10项职权动作与全部机关类别（含第15条驻外外交机构对外代表与第14条排他边界），
同时锁定 `= .established` 与 `= .negated`（并由此锁定第14条未决保持 `.undetermined`）。 -/
theorem art9To15_power_full_characterization (c : OrganPowerCase) :
    (art9To15PowerAuthorized c = .established ↔
      (c.organ = .centralForeignAffairsLeadingOrgan ∧ c.action = .topLevelDecisionAndStrategy) ∨
      (c.organ = .npcAndNpcsCommittee ∧
        (c.action = .ratifyOrAbrogateImportantTreaty ∨ c.action = .parliamentaryForeignExchange)) ∨
      (c.organ = .presidentOfPRC ∧ c.action = .representStateAndStateAffairs) ∨
      (c.organ = .stateCouncil ∧ c.action = .manageForeignAffairsAndConcludeTreaties) ∨
      (c.organ = .centralMilitaryCommission ∧ c.action = .organizeIntlMilitaryExchange) ∨
      (c.organ = .ministryOfForeignAffairs ∧ c.action = .handleDiplomaticAffairsAndGuide ∧ c.accordingToLaw = .established) ∨
      (c.organ = .ministryOfForeignAffairs ∧ c.action = .unifiedLeadDiplomaticMissions) ∨
      (c.organ = .centralAndStateOrgans ∧ c.action = .departmentalForeignExchange ∧ c.withinDivisionOfDuties = .established) ∨
      (c.organ = .diplomaticMissionAbroad ∧ c.action = .representPRCAbroadAsMission)) ∧
    (art9To15PowerAuthorized c = .negated ↔
      ¬ ((c.organ = .centralForeignAffairsLeadingOrgan ∧ c.action = .topLevelDecisionAndStrategy) ∨
         (c.organ = .npcAndNpcsCommittee ∧
           (c.action = .ratifyOrAbrogateImportantTreaty ∨ c.action = .parliamentaryForeignExchange)) ∨
         (c.organ = .presidentOfPRC ∧ c.action = .representStateAndStateAffairs) ∨
         (c.organ = .stateCouncil ∧ c.action = .manageForeignAffairsAndConcludeTreaties) ∨
         (c.organ = .centralMilitaryCommission ∧ c.action = .organizeIntlMilitaryExchange) ∨
         (c.organ = .ministryOfForeignAffairs ∧ c.action = .handleDiplomaticAffairsAndGuide ∧ c.accordingToLaw ≠ .negated) ∨
         (c.organ = .ministryOfForeignAffairs ∧ c.action = .unifiedLeadDiplomaticMissions) ∨
         (c.organ = .centralAndStateOrgans ∧ c.action = .departmentalForeignExchange ∧ c.withinDivisionOfDuties ≠ .negated) ∨
         (c.organ = .diplomaticMissionAbroad ∧ c.action = .representPRCAbroadAsMission))) := by
  cases c with
  | mk organ act law div =>
    cases organ <;> cases act <;> cases law <;> cases div <;> decide

theorem art14_mfa_and_central_organs_boundaries (c : OrganPowerCase) :
    (art9To15PowerAuthorized { c with organ := .ministryOfForeignAffairs, action := .handleDiplomaticAffairsAndGuide } =
      c.accordingToLaw) ∧
    (c.organ ≠ .ministryOfForeignAffairs →
      art9To15PowerAuthorized { c with action := .handleDiplomaticAffairsAndGuide } = .negated) ∧
    (art9To15PowerAuthorized { c with organ := .centralAndStateOrgans, action := .departmentalForeignExchange } =
      c.withinDivisionOfDuties) ∧
    (c.organ ≠ .centralAndStateOrgans →
      art9To15PowerAuthorized { c with action := .departmentalForeignExchange } = .negated) := by
  cases c with
  | mk organ _ law div =>
    refine ⟨rfl, ?_, rfl, ?_⟩
    · intro h
      cases organ <;> simp_all [art9To15PowerAuthorized]
    · intro h
      cases organ <;> simp_all [art9To15PowerAuthorized]

/-! ## 第15条：驻外外交机构类别与外交部统一领导 -/

/-- 第15条第1款明列的四类驻外外交机构。 -/
@[legal_model, legal_non_action] inductive Art15MissionKind where
  | embassy
  | consulate
  | permanentMissionUN
  | permanentMissionOtherIGO
  deriving DecidableEq, Repr

@[legal_model] def art15MissionKinds : LegalModel (List Art15MissionKind) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 15, "1"⟩,
       "中华人民共和国驻外国的使馆、领馆以及常驻联合国和其他政府间国际组织的代表团等驻外外交机构对外代表中华人民共和国。"⟩
      "第15条第1款明列驻外国使馆、领馆、常驻联合国代表团与常驻其他政府间国际组织代表团四类驻外外交机构，均对外代表中华人民共和国。"
      "条文中“等驻外外交机构”保留开放外延；第2款明确驻外外交机构工作由外交部统一领导。")
    [("使馆", .embassy),
     ("领馆", .consulate),
     ("常驻联合国", .permanentMissionUN),
     ("其他政府间国际组织的代表团", .permanentMissionOtherIGO)]

@[legal_model] def art15MissionKindMapping : LegalModel.EnumerationMapping art15MissionKinds :=
  art15MissionKinds.mapAtoms
    [("使馆", .embassy),
     ("领馆", .consulate),
     ("常驻联合国", .permanentMissionUN),
     ("其他政府间国际组织的代表团", .permanentMissionOtherIGO)]

theorem art15_mfa_unified_leadership_exclusive (c : OrganPowerCase) :
    (art9To15PowerAuthorized { c with action := .unifiedLeadDiplomaticMissions } = .established ↔
      c.organ = .ministryOfForeignAffairs) ∧
    (art9To15PowerAuthorized { c with action := .unifiedLeadDiplomaticMissions } = .negated ↔
      c.organ ≠ .ministryOfForeignAffairs) ∧
    (art9To15PowerAuthorized { c with action := .representPRCAbroadAsMission } = .established ↔
      c.organ = .diplomaticMissionAbroad) ∧
    (art9To15PowerAuthorized { c with action := .representPRCAbroadAsMission } = .negated ↔
      c.organ ≠ .diplomaticMissionAbroad) := by
  cases c with
  | mk organ _ law div =>
    cases organ <;> simp [art9To15PowerAuthorized]

/-! ## 第16条：省、自治区、直辖市对外交流合作的双层授权与属地边界 -/

/-- 第16条明列的省级行政区划层级。 -/
@[legal_model, legal_non_action] inductive Art16LocalLevel where
  | province
  | autonomousRegion
  | directMunicipality
  | subProvincialOrOther
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第16条未直接列举的设区的市、县级或其他地方层级，用于检验省级限定边界"]
  Art16LocalLevel.subProvincialOrOther

@[legal_model] def art16LocalLevels : LegalModel (List Art16LocalLevel) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 16, "1"⟩,
       "省、自治区、直辖市根据中央授权在特定范围内开展对外交流合作。"⟩
      "第16条两款均以省、自治区、直辖市为明列地方层级。"
      "不排除省以下地方依据其他法律法规或省级转授权开展具体涉外事务，但第16条文本仅直接规定省级层级。")
    [("省", .province),
     ("自治区", .autonomousRegion),
     ("直辖市", .directMunicipality)]

@[legal_model] def art16LocalLevelMapping : LegalModel.EnumerationMapping art16LocalLevels :=
  art16LocalLevels.mapAtoms
    [("省", .province),
     ("自治区", .autonomousRegion),
     ("直辖市", .directMunicipality)]

/-- 第16条双款审查输入事实。 -/
@[legal_model] structure Art16LocalFacts where
  level : Art16LocalLevel
  centralAuthorized : FactStatus
  withinSpecifiedScope : FactStatus
  withinStatutoryAuthority : FactStatus
  withinOwnRegion : FactStatus
  deriving DecidableEq, Repr

/-- 第16条双款评估输出：区分第1款中央授权特定范围对外交流合作与第2款省级政府依职权处理本行政区域事务。 -/
@[legal_model] structure Art16Outcome where
  para1CooperationPermitted : FactStatus
  para2GovHandlingPermitted : FactStatus
  deriving DecidableEq, Repr

/-- 第16条规则：
- 第1款：仅省、自治区、直辖市，且同时具备中央授权与未超出特定范围；
- 第2款：仅省、自治区、直辖市人民政府，且同时符合法定职权与本行政区域范围。 -/
@[legal_model] def art16Evaluate (f : Art16LocalFacts) : Art16Outcome :=
  let isProvincial : FactStatus :=
    match f.level with
    | .province | .autonomousRegion | .directMunicipality => .established
    | .subProvincialOrOther => .negated
  { para1CooperationPermitted :=
      FactStatus.all [isProvincial, f.centralAuthorized, f.withinSpecifiedScope]
    para2GovHandlingPermitted :=
      FactStatus.all [isProvincial, f.withinStatutoryAuthority, f.withinOwnRegion] }

@[legal_model] def art16Model : LegalModel (Art16LocalFacts → Art16Outcome) :=
  LegalModel.literal
    art16LocalLevels.reading.source
    "第16条第1款要求省、自治区、直辖市根据中央授权并在特定范围内开展对外交流合作；第2款要求省级人民政府依职权处理本行政区域对外交流合作事务。非省级层级不直接落入两款明列范围。"
    "两款要件各自独立核定；缺失中央授权或超范围不自动推导第2款是否越权，反之亦然。"
    art16Evaluate
    (methods := [.literal, .systematic])
    (supporting :=
      [.related ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 16, "2"⟩,
        "省、自治区、直辖市人民政府依职权处理本行政区域的对外交流合作事务。"⟩
        "第16条第2款规定省级人民政府依职权处理本行政区域事务。"])
    (externalFacts := ["地方行政层级、是否获中央授权、是否在特定范围内、是否在法定职权和本行政区域内。"])

theorem art16_para1_iff (f : Art16LocalFacts) :
    ((art16Evaluate f).para1CooperationPermitted = .established ↔
      f.level ≠ .subProvincialOrOther ∧
      f.centralAuthorized = .established ∧
      f.withinSpecifiedScope = .established) ∧
    ((art16Evaluate f).para1CooperationPermitted = .negated ↔
      f.level = .subProvincialOrOther ∨
      f.centralAuthorized = .negated ∨
      f.withinSpecifiedScope = .negated) := by
  cases f with
  | mk lvl auth scope stat reg =>
    cases lvl <;> cases auth <;> cases scope <;> simp [art16Evaluate, FactStatus.all, FactStatus.and]

theorem art16_para2_iff (f : Art16LocalFacts) :
    ((art16Evaluate f).para2GovHandlingPermitted = .established ↔
      f.level ≠ .subProvincialOrOther ∧
      f.withinStatutoryAuthority = .established ∧
      f.withinOwnRegion = .established) ∧
    ((art16Evaluate f).para2GovHandlingPermitted = .negated ↔
      f.level = .subProvincialOrOther ∨
      f.withinStatutoryAuthority = .negated ∨
      f.withinOwnRegion = .negated) := by
  cases f with
  | mk lvl auth scope stat reg =>
    cases lvl <;> cases stat <;> cases reg <;> simp [art16Evaluate, FactStatus.all, FactStatus.and]

theorem art16_subprovincial_outside_both (auth scope stat reg : FactStatus) :
    art16Evaluate ⟨.subProvincialOrOther, auth, scope, stat, reg⟩ = ⟨.negated, .negated⟩ := by
  cases auth <;> cases scope <;> cases stat <;> cases reg <;> decide

theorem art16_provincial_full_outcome_and_undetermined (f : Art16LocalFacts)
    (hProv : f.level ≠ .subProvincialOrOther) :
    art16Evaluate f =
      ⟨f.centralAuthorized.and f.withinSpecifiedScope,
       f.withinStatutoryAuthority.and f.withinOwnRegion⟩ ∧
    (f.centralAuthorized = .undetermined → f.withinSpecifiedScope = .established →
      (art16Evaluate f).para1CooperationPermitted = .undetermined) ∧
    (f.withinStatutoryAuthority = .undetermined → f.withinOwnRegion = .established →
      (art16Evaluate f).para2GovHandlingPermitted = .undetermined) := by
  cases f with
  | mk lvl auth scope stat reg =>
    have hEq :
        art16Evaluate ⟨lvl, auth, scope, stat, reg⟩ =
          ⟨auth.and scope, stat.and reg⟩ := by
      cases lvl
      · simp [art16Evaluate, FactStatus.all, FactStatus.established_and, FactStatus.and_established]
      · simp [art16Evaluate, FactStatus.all, FactStatus.established_and, FactStatus.and_established]
      · simp [art16Evaluate, FactStatus.all, FactStatus.established_and, FactStatus.and_established]
      · exact absurd rfl hProv
    refine ⟨hEq, ?_, ?_⟩
    · intro h1 h2
      dsimp at h1 h2
      rw [hEq, h1, h2]
      rfl
    · intro h1 h2
      dsimp at h1 h2
      rw [hEq, h1, h2]
      rfl

/-! ## 匿名反例与三态边界回归 -/

example :
    art2Applicable ⟨.established, .negated, .established⟩ = .established ∧
    art2Applicable ⟨.established, .negated, .undetermined⟩ = .undetermined ∧
    art2Applicable ⟨.negated, .established, .established⟩ = .negated := by
  decide

example :
    art8LiabilityTriggered ⟨.established, .negated, .established, .undetermined⟩ = .undetermined ∧
    art8LiabilityTriggered ⟨.established, .negated, .established, .negated⟩ = .negated ∧
    art8LiabilityUnderReading .disjunctiveEitherLaw ⟨.negated, .established, .established, .established⟩ = .established ∧
    art8LiabilityUnderReading .conjunctiveBothLaws ⟨.negated, .established, .established, .established⟩ = .negated := by
  decide

example :
    (art16Evaluate ⟨.province, .undetermined, .established, .established, .established⟩).para1CooperationPermitted = .undetermined ∧
    (art16Evaluate ⟨.province, .negated, .established, .established, .established⟩).para1CooperationPermitted = .negated ∧
    (art16Evaluate ⟨.province, .negated, .established, .established, .established⟩).para2GovHandlingPermitted = .established := by
  decide

end CnLaw.Semantics.Constitutional.ForeignRelationsTreaties.ForeignRelationsGeneralAndOrgans
