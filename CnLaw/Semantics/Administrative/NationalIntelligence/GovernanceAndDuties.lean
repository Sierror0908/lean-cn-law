import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国国家情报法》总则、基本职权、机构保障与监督施行（第1–4、6–14、20–22、26–27、32条）

本模块对应《中华人民共和国国家情报法》（`cn_04_065`，2017 年 6 月 27 日通过，2017 年 6 月 28 日施行；
2018 年 4 月 27 日修正并自公布之日起施行；版本号 `2018-04-27`），在不修改既有 `NationalIntelligence.lean`
（已覆盖第 5、15–19、23–25、28–31 条共 13 条）的前提下，补齐本法全部其余 19 条尚未登记覆盖的条文，
使《国家情报法》达到 32 / 32（100%）全法覆盖：
- 第一章总则：第 1 条（立法目的与宪法依据）、第 2 条（总体国家安全观、两大情报功能与六大维护利益）、第 3 条（国家情报体制、中央国家安全领导机构六项职权与中央军委统一领导军队情报工作分界）、第 4 条（三组工作结合原则）、第 6 条（机构及工作人员七项职业准则）、第 7 条（任何组织和公民支持协助配合与保密双义务及国家保护）、第 8 条（依法进行、尊重保障人权与维护合法权益三约束）、第 9 条（重大贡献表彰奖励）；
- 第二章国家情报工作机构职权：第 10 条（境内外依法采取必要方式手段渠道开展情报工作）、第 11 条（境外实施/指使资助/境内外勾结三类危害国家安全行为情报搜集处理义务）、第 12 条（依规定建立合作关系与委托开展工作）、第 13 条（依规定开展对外交流与合作）、第 14 条（依法要求有关机关、组织和公民提供必要支持协助配合）；
- 第三章国家情报工作保障：第 20 条（依法开展情报工作受法律保护）、第 21 条（五项特殊管理保障与六环节专门人员管理制度）、第 22 条（能力提升与科技手段四环节研判分析）、第 26 条（内部监督及定期/不定期安全审查制度）、第 27 条（三款检举控告、及时查处告知、反压制报复及便利渠道与保密义务）；
- 第五章附则：第 32 条（2017-06-28 原法施行与 2018-04-27 修正版施行精确公历分期）。

## 关键跨条文边界与反隐藏冲突发现（待法学复核）
1. **第 3 条中央国家安全领导机构与中央军事委员会职权分界**：第 3 条第 2 款将国家情报工作统一领导、方针政策、整体发展规划、协调机制、跨领域统筹协调与重大事项决策归属中央国家安全领导机构，第 3 款单独将“军队情报工作”统一领导与组织归属中央军事委员会（`art3_leadership_division`）。
2. **第 7 条第 1 款“国家情报工作秘密”与第 29 条“国家秘密”口径差异及客体主体解耦**：第 7 条第 1 款要求公民与组织保守“所知悉的国家情报工作秘密”，而第 29 条行政拘留/警告罚则针对“泄露与国家情报工作有关的国家秘密”；对属于情报工作秘密但不属于法定“国家秘密”的情形，触发第 7 条保密义务却不落入第 29 条“国家秘密”罚则客体（`art7_vs_art29_secret_scope_tension`），且第 29 条客体判定独立于第 7 条第 1 款义务主体身份，不因当事人为非中国公民自然人而改变所泄露信息是否属于该客体（`art29_object_independent_of_art7_subject`）。
3. **第 7 条第 2 款一般保护与第 23 条人身保护营救主体落差**：第 7 条第 2 款对所有支持、协助和配合国家情报工作的个人和组织给予国家保护，而第 23 条针对本人及近亲属人身安全威胁的保护、营救明列主体为机构工作人员及“建立合作关系的人员”（衔接第 12 条），未直接涵盖仅依第 7、14 条履行一般协助义务但未建立第 12 条合作关系的普通公民及其近亲属（`art7_vs_art23_ordinary_citizen_protection_asymmetry`）。
4. **第 11 条涉外/勾结三类行为边界**：第 11 条强制搜集处理义务限于（一）境外直接实施、（二）境外指使或资助他人实施、（三）境内外相勾结实施三类危害国家安全与利益行为；纯境内非勾结且无境外指使资助行为不落入第 11 条专门义务。
-/

namespace CnLaw.Semantics.Administrative.NationalIntelligence.GovernanceAndDuties
open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.Interpretation CnLaw.LegalModel CnLaw.TimePeriod

@[legal_auxiliary "三值合取确证展开引理"]
private theorem fs_and_est (a b : FactStatus) :
    a.and b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值析取确证展开引理"]
private theorem fs_or_est (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值列表合取否定展开引理"]
private theorem fs_all_neg (xs : List FactStatus) :
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated := by
  have step (a b : FactStatus) : a.and b = .negated ↔ a = .negated ∨ b = .negated := by
    cases a <;> cases b <;> decide
  induction xs with
  | nil => simp [FactStatus.all]
  | cons a tl ih =>
    simp only [FactStatus.all, step, ih, List.mem_cons]
    constructor
    · rintro (ha | ⟨x, hx, hneg⟩)
      · exact ⟨a, Or.inl rfl, ha⟩
      · exact ⟨x, Or.inr hx, hneg⟩
    · rintro ⟨x, rfl | hx, hneg⟩
      · exact Or.inl hneg
      · exact Or.inr ⟨x, hx, hneg⟩

@[legal_auxiliary "三值析取列表求值，无元素时为否定"]
private def fsAny (xs : List FactStatus) : FactStatus :=
  xs.foldr FactStatus.or .negated

@[legal_auxiliary "三值析取列表确证展开引理"]
private theorem fsAny_est (xs : List FactStatus) :
    fsAny xs = .established ↔ FactStatus.established ∈ xs := by
  induction xs with
  | nil => simp [fsAny]
  | cons a tl ih =>
    simp only [fsAny, List.foldr, fs_or_est, List.mem_cons] at ih ⊢
    constructor
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr (ih.mp h)
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr (ih.mpr h)

@[legal_auxiliary "三值合取否定展开引理"]
private theorem fs_and_neg (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值析取否定展开引理"]
private theorem fs_or_neg (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值析取列表否定展开引理"]
private theorem fsAny_neg (xs : List FactStatus) :
    fsAny xs = .negated ↔ ∀ x ∈ xs, x = .negated := by
  induction xs with
  | nil => simp [fsAny]
  | cons a tl ih =>
    simp only [fsAny, List.foldr, fs_or_neg, List.mem_cons] at ih ⊢
    constructor
    · intro ⟨ha, htl⟩ x hx
      rcases hx with rfl | hx
      · exact ha
      · exact ih.mp htl x hx
    · intro hall
      exact ⟨hall a (Or.inl rfl), ih.mpr (fun x hx => hall x (Or.inr hx))⟩

/-! ## 第一条与第二条：立法目的、总体国家安全观与六大维护利益 -/

/-- 第 1 条立法目的与宪法依据核验输入。 -/
@[legal_model] structure Art1PurposeCase where
  constitutionalBasis : FactStatus
  strengthensAndGuaranteesIntelWork : FactStatus
  safeguardsNationalSecurityAndInterests : FactStatus

/-- 第 1 条立法宗旨对齐模型。 -/
@[legal_model] def art1Purpose : LegalModel (Art1PurposeCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_065", "2018-04-27"⟩ (.ordinary 1) "1" "为了加强和保障国家情报工作，维护国家安全和利益，根据宪法，制定本法。")
    "第 1 条确立以宪法为依据、加强和保障国家情报工作并维护国家安全和利益的立法宗旨。"
    "仅刻画第 1 条立法依据与目的，不直接替代第二章具体职权审批条件。"
    (fun c =>
      FactStatus.all
        [c.constitutionalBasis, c.strengthensAndGuaranteesIntelWork, c.safeguardsNationalSecurityAndInterests])
    (externalFacts := ["合宪性依据、加强保障国家情报工作及维护国家安全利益事实。"])

/-- 第 1 条充要与否定保真定理。 -/
theorem art1_purpose_iff (c : Art1PurposeCase) :
    (art1Purpose.expected c = .established ↔
      c.constitutionalBasis = .established ∧
      c.strengthensAndGuaranteesIntelWork = .established ∧
      c.safeguardsNationalSecurityAndInterests = .established) ∧
    (art1Purpose.expected c = .negated ↔
      c.constitutionalBasis = .negated ∨
      c.strengthensAndGuaranteesIntelWork = .negated ∨
      c.safeguardsNationalSecurityAndInterests = .negated) := by
  refine ⟨?_, ?_⟩
  · simp [art1Purpose, LegalModel.literal, FactStatus.all_eq_established_iff]
  · simp [art1Purpose, LegalModel.literal, FactStatus.all, fs_and_neg]

/-- 第 2 条明列的六大维护客体（含兜底项“国家其他重大利益”）。 -/
@[legal_model, legal_non_action] inductive ProtectedNationalInterest where
  | statePower               -- 国家政权
  | sovereignty              -- 主权
  | unityAndTerritorialInteg -- 统一和领土完整
  | peoplesWellbeing         -- 人民福祉
  | sustainableDevelopment   -- 经济社会可持续发展
  | otherMajorInterests      -- 国家其他重大利益
  deriving DecidableEq, Repr

@[legal_model] def art2ProtectedInterests : LegalModel (List ProtectedNationalInterest) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_065", "2018-04-27"⟩ (.ordinary 2) "1" "国家情报工作坚持总体国家安全观，为国家重大决策提供情报参考，为防范和化解危害国家安全的风险提供情报支持，维护国家政权、主权、统一和领土完整、人民福祉、经济社会可持续发展和国家其他重大利益。")
    "第 2 条确立总体国家安全观、两大情报功能及六类维护客体（第六项兜底须独立核实属国家重大利益）。"
    "兜底项“国家其他重大利益”不自动涵盖一般非重大利益。"
    [.statePower, .sovereignty, .unityAndTerritorialInteg,
     .peoplesWellbeing, .sustainableDevelopment, .otherMajorInterests]

@[legal_model] def art2ProtectedInterestTerms : EnumerationMapping art2ProtectedInterests :=
  art2ProtectedInterests.mapAtoms
    [("国家政权", .statePower),
     ("主权", .sovereignty),
     ("统一和领土完整", .unityAndTerritorialInteg),
     ("人民福祉", .peoplesWellbeing),
     ("经济社会可持续发展", .sustainableDevelopment),
     ("国家其他重大利益", .otherMajorInterests)]

/-- 第 2 条指导理念、两大功能与维护客体核验输入。 -/
@[legal_model] structure Art2MissionCase where
  holisticNationalSecurityView : FactStatus
  providesDecisionReference : FactStatus
  providesRiskPreventionSupport : FactStatus
  interest : ProtectedNationalInterest
  verifiedMajorInterestForCatchAll : FactStatus

/-- 第 2 条使命合规模型：坚持总体国家安全观、履行两大功能之一并指向经核实的法定维护客体。 -/
@[legal_model] def art2MissionAlignment : LegalModel (Art2MissionCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_065", "2018-04-27"⟩ (.ordinary 2) "1" "国家情报工作坚持总体国家安全观，为国家重大决策提供情报参考，为防范和化解危害国家安全的风险提供情报支持，维护国家政权、主权、统一和领土完整、人民福祉、经济社会可持续发展和国家其他重大利益。")
    "国家情报工作须坚持总体国家安全观，为国家重大决策提供情报参考或为防范化解危害国家安全风险提供情报支持，并维护第 2 条明列的六大客体之一（兜底项另须核实属国家重大利益）。"
    "仅核对第 2 条法定使命定位，不替代具体执法程序要件。"
    (fun c =>
      let funcOk := c.providesDecisionReference.or c.providesRiskPreventionSupport
      let interestOk := match c.interest with
        | .otherMajorInterests => c.verifiedMajorInterestForCatchAll
        | _ => .established
      FactStatus.all [c.holisticNationalSecurityView, funcOk, interestOk])
    (externalFacts := ["是否坚持总体国家安全观、具体服务功能及兜底项是否属国家重大利益。"])

/-- 第 2 条充要与否定保真定理：兜底项“国家其他重大利益”须经额外核实，防止兜底自扩，缺证保持未定。 -/
theorem art2_mission_iff (c : Art2MissionCase) :
    (c.interest = .otherMajorInterests →
      (art2MissionAlignment.expected c = .established ↔
        c.holisticNationalSecurityView = .established ∧
        (c.providesDecisionReference = .established ∨ c.providesRiskPreventionSupport = .established) ∧
        c.verifiedMajorInterestForCatchAll = .established) ∧
      (art2MissionAlignment.expected c = .negated ↔
        c.holisticNationalSecurityView = .negated ∨
        (c.providesDecisionReference = .negated ∧ c.providesRiskPreventionSupport = .negated) ∨
        c.verifiedMajorInterestForCatchAll = .negated)) ∧
    (c.interest ≠ .otherMajorInterests →
      (art2MissionAlignment.expected c = .established ↔
        c.holisticNationalSecurityView = .established ∧
        (c.providesDecisionReference = .established ∨ c.providesRiskPreventionSupport = .established)) ∧
      (art2MissionAlignment.expected c = .negated ↔
        c.holisticNationalSecurityView = .negated ∨
        (c.providesDecisionReference = .negated ∧ c.providesRiskPreventionSupport = .negated))) := by
  cases hi : c.interest <;>
    simp [art2MissionAlignment, LegalModel.literal, hi, FactStatus.all,
      fs_and_est, fs_and_neg, fs_or_est, fs_or_neg]

/-! ## 第三条：国家情报体制、中央国家安全领导机构六项职权与中央军委职权分界 -/

/-- 第 3 条第 2 款明列的中央国家安全领导机构六项国家情报工作职权。 -/
@[legal_model, legal_non_action] inductive CentralNsLeadershipPower where
  | unifiedLeadership       -- 实行统一领导
  | formulatePolicies       -- 制定国家情报工作方针政策
  | planOverallDevelopment  -- 规划国家情报工作整体发展
  | buildCoordMechanism     -- 建立健全国家情报工作协调机制
  | coordinateAllDomains    -- 统筹协调各领域国家情报工作
  | decideMajorMatters      -- 研究决定国家情报工作中的重大事项
  deriving DecidableEq, Repr

@[legal_model] def art3CentralPowers : LegalModel (List CentralNsLeadershipPower) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_065", "2018-04-27"⟩ (.ordinary 3) "2" "中央国家安全领导机构对国家情报工作实行统一领导，制定国家情报工作方针政策，规划国家情报工作整体发展，建立健全国家情报工作协调机制，统筹协调各领域国家情报工作，研究决定国家情报工作中的重大事项。")
    "第 3 条第 2 款授予中央国家安全领导机构六项国家情报工作顶层领导与统筹决策职权。"
    "军队情报工作的统一领导与组织由第 3 条第 3 款专归中央军事委员会。"
    [.unifiedLeadership, .formulatePolicies, .planOverallDevelopment,
     .buildCoordMechanism, .coordinateAllDomains, .decideMajorMatters]

@[legal_model] def art3CentralPowerTerms : EnumerationMapping art3CentralPowers :=
  art3CentralPowers.mapAtoms
    [("实行统一领导", .unifiedLeadership),
     ("制定国家情报工作方针政策", .formulatePolicies),
     ("规划国家情报工作整体发展", .planOverallDevelopment),
     ("建立健全国家情报工作协调机制", .buildCoordMechanism),
     ("统筹协调各领域国家情报工作", .coordinateAllDomains),
     ("研究决定国家情报工作中的重大事项", .decideMajorMatters)]

/-- 第 3 条三款体制与领导分工核验输入。 -/
@[legal_model] structure Art3SystemCase where
  centralizedUnified : FactStatus
  divisionAndCollaboration : FactStatus
  scientificAndEfficient : FactStatus
  isCentralNsLeadingBody : FactStatus
  centralPower : CentralNsLeadershipPower
  isCentralMilitaryCommission : FactStatus
  isMilitaryIntelWork : FactStatus

/-- 第 3 条三款结果：体制三特征满足、中央国家安全领导机构行使所涉职权合法、中央军委统一领导组织军队情报工作合法。 -/
@[legal_model] structure Art3Result where
  systemPrinciplesMet : FactStatus
  centralNsPowerAuthorized : FactStatus
  cmcMilitaryIntelAuthorized : FactStatus
  deriving DecidableEq, Repr

/-- 第 3 条国家情报体制与双顶层领导分工模型。 -/
@[legal_model] def art3IntelSystemAndLeadership : LegalModel (Art3SystemCase → Art3Result) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_065", "2018-04-27"⟩ (.ordinary 3) "1" "国家建立健全集中统一、分工协作、科学高效的国家情报体制。")
    "国家情报体制须满足集中统一、分工协作、科学高效三要件；中央国家安全领导机构行使第 2 款六项顶层职权；中央军事委员会对军队情报工作实行统一领导和组织。"
    "军队情报工作的统一领导和组织专归中央军事委员会，非军委主体不得直接主张第 3 款军队情报组织领导权。"
    (fun c =>
      let sys := FactStatus.all [c.centralizedUnified, c.divisionAndCollaboration, c.scientificAndEfficient]
      let centralListed := FactStatus.ofBool (decide (c.centralPower ∈ art3CentralPowers.expected))
      ⟨sys,
       c.isCentralNsLeadingBody.and centralListed,
       c.isCentralMilitaryCommission.and c.isMilitaryIntelWork⟩)
    (supporting :=
      [.related
        (SourceText.inEdition ⟨"cn_04_065", "2018-04-27"⟩ (.ordinary 3) "2" "中央国家安全领导机构对国家情报工作实行统一领导，制定国家情报工作方针政策，规划国家情报工作整体发展，建立健全国家情报工作协调机制，统筹协调各领域国家情报工作，研究决定国家情报工作中的重大事项。")
        "第二款列举中央国家安全领导机构对国家情报工作的六项领导统筹职权。",
       .related
        (SourceText.inEdition ⟨"cn_04_065", "2018-04-27"⟩ (.ordinary 3) "3" "中央军事委员会统一领导和组织军队情报工作。")
        "第三款专条明确中央军事委员会统一领导和组织军队情报工作。"])
    (externalFacts := ["体制三要件落实情况、行使主体是否中央国家安全领导机构或中央军事委员会以及事项是否属军队情报工作。"])

/-- 第 3 条全三字段充要、否定保真与计数定理。 -/
theorem art3_leadership_division (c : Art3SystemCase) :
    art3CentralPowers.expected.length = 6 ∧
    ((art3IntelSystemAndLeadership.expected c).systemPrinciplesMet = .established ↔
      c.centralizedUnified = .established ∧ c.divisionAndCollaboration = .established ∧
      c.scientificAndEfficient = .established) ∧
    ((art3IntelSystemAndLeadership.expected c).systemPrinciplesMet = .negated ↔
      c.centralizedUnified = .negated ∨ c.divisionAndCollaboration = .negated ∨
      c.scientificAndEfficient = .negated) ∧
    ((art3IntelSystemAndLeadership.expected c).centralNsPowerAuthorized = .established ↔
      c.isCentralNsLeadingBody = .established) ∧
    ((art3IntelSystemAndLeadership.expected c).centralNsPowerAuthorized = .negated ↔
      c.isCentralNsLeadingBody = .negated) ∧
    ((art3IntelSystemAndLeadership.expected c).cmcMilitaryIntelAuthorized = .established ↔
      c.isCentralMilitaryCommission = .established ∧ c.isMilitaryIntelWork = .established) ∧
    ((art3IntelSystemAndLeadership.expected c).cmcMilitaryIntelAuthorized = .negated ↔
      c.isCentralMilitaryCommission = .negated ∨ c.isMilitaryIntelWork = .negated) := by
  cases hp : c.centralPower <;>
    simp [art3IntelSystemAndLeadership, art3CentralPowers, LegalModel.literal,
      hp, FactStatus.ofBool, FactStatus.all, fs_and_est, fs_and_neg]

/-! ## 第四条与第六条：三组结合原则与机构人员七项准则 -/

/-- 第 4 条三组并列结合原则核验输入。 -/
@[legal_model] structure Art4PrinciplesCase where
  openAndSecretCombined : FactStatus          -- 公开工作与秘密工作相结合
  specializedAndMassLineCombined : FactStatus -- 专门工作与群众路线相结合
  divisionAndCooperationCombined : FactStatus -- 分工负责与协作配合相结合

/-- 第 4 条三结合原则模型。 -/
@[legal_model] def art4WorkingPrinciples : LegalModel (Art4PrinciplesCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_065", "2018-04-27"⟩ (.ordinary 4) "1" "国家情报工作坚持公开工作与秘密工作相结合、专门工作与群众路线相结合、分工负责与协作配合相结合的原则。")
    "国家情报工作须并列坚持公开与秘密结合、专门工作与群众路线结合、分工负责与协作配合结合三项原则。"
    "仅核对第 4 条工作原则对齐状态，不替代具体执法程序条件。"
    (fun c =>
      FactStatus.all [c.openAndSecretCombined, c.specializedAndMassLineCombined, c.divisionAndCooperationCombined])
    (externalFacts := ["三组结合原则的实际遵循事实。"])

/-- 第 4 条充要与否定保真定理。 -/
theorem art4_principles_iff (c : Art4PrinciplesCase) :
    (art4WorkingPrinciples.expected c = .established ↔
      c.openAndSecretCombined = .established ∧
      c.specializedAndMassLineCombined = .established ∧
      c.divisionAndCooperationCombined = .established) ∧
    (art4WorkingPrinciples.expected c = .negated ↔
      c.openAndSecretCombined = .negated ∨
      c.specializedAndMassLineCombined = .negated ∨
      c.divisionAndCooperationCombined = .negated) := by
  refine ⟨?_, ?_⟩
  · simp [art4WorkingPrinciples, LegalModel.literal, FactStatus.all_eq_established_iff]
  · simp [art4WorkingPrinciples, LegalModel.literal, FactStatus.all, fs_and_neg]

/-- 第 6 条国家情报工作机构及工作人员七项职业准则输入。 -/
@[legal_model] structure Art6StaffEthicsCase where
  loyalToStateAndPeople : FactStatus
  obeysConstitutionAndLaw : FactStatus
  faithfulToDuty : FactStatus
  strictDiscipline : FactStatus
  honestAndClean : FactStatus
  selflessDedication : FactStatus
  defendsNationalSecurityAndInterests : FactStatus

/-- 第 6 条七项职业准则合规模型。 -/
@[legal_model] def art6StaffEthics : LegalModel (Art6StaffEthicsCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_065", "2018-04-27"⟩ (.ordinary 6) "1" "国家情报工作机构及其工作人员应当忠于国家和人民，遵守宪法和法律，忠于职守，纪律严明，清正廉洁，无私奉献，坚决维护国家安全和利益。")
    "国家情报工作机构及其工作人员须全部履行第 6 条七项忠职守法与纪律准则。"
    "违纪违法具体追责路径见既有模块对第 19 条、第 31 条的建模。"
    (fun c =>
      FactStatus.all
        [c.loyalToStateAndPeople, c.obeysConstitutionAndLaw, c.faithfulToDuty,
         c.strictDiscipline, c.honestAndClean, c.selflessDedication, c.defendsNationalSecurityAndInterests])
    (externalFacts := ["机构及其工作人员七项法定准则的遵守事实。"])

/-- 第 6 条充要与否定保真定理。 -/
theorem art6_staff_ethics_iff (c : Art6StaffEthicsCase) :
    (art6StaffEthics.expected c = .established ↔
      c.loyalToStateAndPeople = .established ∧ c.obeysConstitutionAndLaw = .established ∧
      c.faithfulToDuty = .established ∧ c.strictDiscipline = .established ∧
      c.honestAndClean = .established ∧ c.selflessDedication = .established ∧
      c.defendsNationalSecurityAndInterests = .established) ∧
    (art6StaffEthics.expected c = .negated ↔
      c.loyalToStateAndPeople = .negated ∨ c.obeysConstitutionAndLaw = .negated ∨
      c.faithfulToDuty = .negated ∨ c.strictDiscipline = .negated ∨
      c.honestAndClean = .negated ∨ c.selflessDedication = .negated ∨
      c.defendsNationalSecurityAndInterests = .negated) := by
  refine ⟨?_, ?_⟩
  · simp [art6StaffEthics, LegalModel.literal, FactStatus.all_eq_established_iff]
  · simp [art6StaffEthics, LegalModel.literal, FactStatus.all, fs_and_neg]

/-! ## 第七条：公民和组织双项义务、国家保护及与第 23、29 条之跨条文对照 -/

/-- 第 7 条及与第 23、29 条跨条文口径对照输入。
- `isOrganizationOrCitizen`：第 7 条第 1 款义务主体（组织或中国公民）；
- `isIndividualOrOrganization`：第 7 条第 2 款保护主体（个人——不限于中国公民——或组织），与第 1 款义务主体严格分立；
- `knowsIntelWorkSecret`：知悉与国家情报工作有关的秘密（同时承载情报工作关联与知悉事实）；
- `secretIsStateSecret`：该秘密属于法定“国家秘密”（对照第 29 条“与国家情报工作有关的国家秘密”客体属性）；
- `leakedKnownSecret`：泄露所知悉的该秘密；
- `threatenedTargetSelf` / `threatenedTargetCloseRelative`：第 23 条“本人或者近亲属”人身安全受到威胁的对象分项；
- `threatCausedByAssistingIntelWork`：第 23 条威胁系“因协助国家情报工作”引发的因果要件（排除私人债务等无关纠纷）。 -/
@[legal_model] structure Art7CitizenDutyCase where
  isOrganizationOrCitizen : FactStatus
  isIndividualOrOrganization : FactStatus
  intelWorkIsLawful : FactStatus
  supportsAssistsCooperates : FactStatus
  knowsIntelWorkSecret : FactStatus
  secretIsStateSecret : FactStatus              -- 对照第 29 条“与国家情报工作有关的国家秘密”
  leakedKnownSecret : FactStatus
  hasArt12CooperationRel : FactStatus           -- 对照第 12 条与第 23 条“建立合作关系的人员”
  threatenedTargetSelf : FactStatus             -- 对照第 23 条“本人”人身安全受威胁
  threatenedTargetCloseRelative : FactStatus    -- 对照第 23 条“近亲属”人身安全受威胁
  threatCausedByAssistingIntelWork : FactStatus -- 对照第 23 条“因协助国家情报工作”因果要件

/-- 第 7 条本体及跨条文边界输出：
- `mustSupportAssistCooperate`：第 7 条第 1 款前段依法支持协助配合义务（主体为组织和公民）；
- `mustKeepIntelWorkSecret`：第 7 条第 1 款后段保守所知悉国家情报工作秘密义务（主体为组织和公民）；
- `entitledToArt7GeneralProtection`：第 7 条第 2 款国家给予保护（主体为个人和组织，不限于中国公民）；
- `art7SecretDutyBreached`：违反第 7 条第 1 款保密义务（受第 7 条第 1 款主体范围限制）；
- `art29StateSecretSanctionScope`：仅判断所泄露信息是否落入第 29 条“与国家情报工作有关的国家秘密”罚则客体及泄露事实（按情报工作关联、国家秘密属性与泄露事实三项独立推导，不依赖 `isOrganizationOrCitizen` 或 `isIndividualOrOrganization`；具体主体能否被制裁属另一问题）；
- `art23CooperatorRescueScope`：落入第 23 条合作人员因协助国家情报工作致本人或近亲属人身安全受威胁之保护营救范围。 -/
@[legal_model] structure Art7Result where
  mustSupportAssistCooperate : FactStatus
  mustKeepIntelWorkSecret : FactStatus
  entitledToArt7GeneralProtection : FactStatus
  art7SecretDutyBreached : FactStatus
  art29StateSecretSanctionScope : FactStatus
  art23CooperatorRescueScope : FactStatus
  deriving DecidableEq, Repr

/-- 第 7 条两款义务、保护及跨条文边界模型。 -/
@[legal_model] def art7CitizenDutyAndProtection : LegalModel (Art7CitizenDutyCase → Art7Result) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_065", "2018-04-27"⟩ (.ordinary 7) "1" "任何组织和公民都应当依法支持、协助和配合国家情报工作，保守所知悉的国家情报工作秘密。")
    "任何组织和公民负依法支持协助配合及保守所知悉国家情报工作秘密双项义务；国家对支持协助配合的个人（不限于中国公民）和组织给予保护；同时显性对比第 7 条“国家情报工作秘密”与第 29 条“与国家情报工作有关的国家秘密”客体差异、第 7 条一般保护与第 23 条合作人员因协助致本人或近亲属人身安全受威胁之保护营救范围差异。"
    "第 7 条第 1 款义务主体（组织和公民）与第 2 款保护主体（个人和组织）严格分立，不因非中国公民而否定第 2 款保护；第 29 条对照输出 `art29StateSecretSanctionScope` 严格按秘密属性、情报工作关联与泄露事实独立推导，与第 7 条第 1 款主体 `isOrganizationOrCitizen` 解耦（仅判断客体与泄露事实，不替代具体主体可否受制裁之独立判定）；第 23 条对照项严格要求“因协助国家情报工作”因果关系与“本人或者近亲属”受威胁对象，无关私人纠纷不落入本条营救范围；跨条文差异仅客观呈现文本边界，供法学复核者区分立法有意分层与解释空白。"
    (fun c =>
      let supportDuty := c.isOrganizationOrCitizen.and c.intelWorkIsLawful
      let secretDuty := c.isOrganizationOrCitizen.and c.knowsIntelWorkSecret
      let art7Prot := FactStatus.all [c.isIndividualOrOrganization, c.intelWorkIsLawful, c.supportsAssistsCooperates]
      let art7Breach := secretDuty.and c.leakedKnownSecret
      let art29Scope := FactStatus.all [c.knowsIntelWorkSecret, c.secretIsStateSecret, c.leakedKnownSecret]
      let threatenedTarget := c.threatenedTargetSelf.or c.threatenedTargetCloseRelative
      let art23Scope := FactStatus.all
        [art7Prot, c.hasArt12CooperationRel, c.threatCausedByAssistingIntelWork, threatenedTarget]
      ⟨supportDuty, secretDuty, art7Prot, art7Breach, art29Scope, art23Scope⟩)
    (supporting :=
      [.related
        (SourceText.inEdition ⟨"cn_04_065", "2018-04-27"⟩ (.ordinary 7) "2" "国家对支持、协助和配合国家情报工作的个人和组织给予保护。")
        "第二款确立国家对支持、协助和配合国家情报工作的个人和组织给予保护的原则。",
       .related
        (SourceText.inEdition ⟨"cn_04_065", "2018-04-27"⟩ (.ordinary 23) "1" "国家情报工作机构工作人员因执行任务，或者与国家情报工作机构建立合作关系的人员因协助国家情报工作，其本人或者近亲属人身安全受到威胁时，国家有关部门应当采取必要措施，予以保护、营救。")
        "第 23 条人身安全保护营救明列工作人员及建立合作关系的人员，且限定因协助国家情报工作致本人或者近亲属人身安全受威胁。",
       .related
        (SourceText.inEdition ⟨"cn_04_065", "2018-04-27"⟩ (.ordinary 29) "1" "泄露与国家情报工作有关的国家秘密的，由国家情报工作机构建议相关单位给予处分或者由国家安全机关、公安机关处警告或者十五日以下拘留；构成犯罪的，依法追究刑事责任。")
        "第 29 条行政拘留/警告罚则客体限定为“与国家情报工作有关的国家秘密”，其客体属性判定独立于第 7 条第 1 款公民义务主体。"])
    (externalFacts := ["组织或公民主体（第1款）、个人或组织主体（第2款）、情报工作依法性、支持协助配合事实、知悉与国家情报工作有关的秘密事实、该秘密是否属法定国家秘密、泄露秘密事实、是否建立第 12 条合作关系、本人或近亲属人身安全受威胁事实及该威胁是否因协助国家情报工作引发。"])

/-- 第 7 条全六字段普遍充要与否定保真定理（分离第 1 款义务主体与第 2 款保护主体，解耦第 29 条国家秘密客体与第 7 条主体，并纳入第 23 条因果及本人/近亲属对象要件）。 -/
theorem art7_duties_and_boundaries_iff (c : Art7CitizenDutyCase) :
    ((art7CitizenDutyAndProtection.expected c).mustSupportAssistCooperate = .established ↔
      c.isOrganizationOrCitizen = .established ∧ c.intelWorkIsLawful = .established) ∧
    ((art7CitizenDutyAndProtection.expected c).mustSupportAssistCooperate = .negated ↔
      c.isOrganizationOrCitizen = .negated ∨ c.intelWorkIsLawful = .negated) ∧
    ((art7CitizenDutyAndProtection.expected c).mustKeepIntelWorkSecret = .established ↔
      c.isOrganizationOrCitizen = .established ∧ c.knowsIntelWorkSecret = .established) ∧
    ((art7CitizenDutyAndProtection.expected c).mustKeepIntelWorkSecret = .negated ↔
      c.isOrganizationOrCitizen = .negated ∨ c.knowsIntelWorkSecret = .negated) ∧
    ((art7CitizenDutyAndProtection.expected c).entitledToArt7GeneralProtection = .established ↔
      c.isIndividualOrOrganization = .established ∧ c.intelWorkIsLawful = .established ∧
      c.supportsAssistsCooperates = .established) ∧
    ((art7CitizenDutyAndProtection.expected c).entitledToArt7GeneralProtection = .negated ↔
      c.isIndividualOrOrganization = .negated ∨ c.intelWorkIsLawful = .negated ∨
      c.supportsAssistsCooperates = .negated) ∧
    ((art7CitizenDutyAndProtection.expected c).art7SecretDutyBreached = .established ↔
      c.isOrganizationOrCitizen = .established ∧ c.knowsIntelWorkSecret = .established ∧
      c.leakedKnownSecret = .established) ∧
    ((art7CitizenDutyAndProtection.expected c).art7SecretDutyBreached = .negated ↔
      c.isOrganizationOrCitizen = .negated ∨ c.knowsIntelWorkSecret = .negated ∨
      c.leakedKnownSecret = .negated) ∧
    ((art7CitizenDutyAndProtection.expected c).art29StateSecretSanctionScope = .established ↔
      c.knowsIntelWorkSecret = .established ∧ c.secretIsStateSecret = .established ∧
      c.leakedKnownSecret = .established) ∧
    ((art7CitizenDutyAndProtection.expected c).art29StateSecretSanctionScope = .negated ↔
      c.knowsIntelWorkSecret = .negated ∨ c.secretIsStateSecret = .negated ∨
      c.leakedKnownSecret = .negated) ∧
    ((art7CitizenDutyAndProtection.expected c).art23CooperatorRescueScope = .established ↔
      (art7CitizenDutyAndProtection.expected c).entitledToArt7GeneralProtection = .established ∧
      c.hasArt12CooperationRel = .established ∧
      c.threatCausedByAssistingIntelWork = .established ∧
      (c.threatenedTargetSelf = .established ∨ c.threatenedTargetCloseRelative = .established)) ∧
    ((art7CitizenDutyAndProtection.expected c).art23CooperatorRescueScope = .negated ↔
      (art7CitizenDutyAndProtection.expected c).entitledToArt7GeneralProtection = .negated ∨
      c.hasArt12CooperationRel = .negated ∨
      c.threatCausedByAssistingIntelWork = .negated ∨
      (c.threatenedTargetSelf = .negated ∧ c.threatenedTargetCloseRelative = .negated)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [art7CitizenDutyAndProtection, LegalModel.literal, fs_and_est]
  · simp [art7CitizenDutyAndProtection, LegalModel.literal, fs_and_neg]
  · simp [art7CitizenDutyAndProtection, LegalModel.literal, fs_and_est]
  · simp [art7CitizenDutyAndProtection, LegalModel.literal, fs_and_neg]
  · simp [art7CitizenDutyAndProtection, LegalModel.literal, FactStatus.all_eq_established_iff]
  · simp [art7CitizenDutyAndProtection, LegalModel.literal, FactStatus.all, fs_and_neg]
  · simp [art7CitizenDutyAndProtection, LegalModel.literal, fs_and_est, and_assoc]
  · simp [art7CitizenDutyAndProtection, LegalModel.literal, fs_and_neg, or_assoc]
  · simp [art7CitizenDutyAndProtection, LegalModel.literal, FactStatus.all_eq_established_iff]
  · simp [art7CitizenDutyAndProtection, LegalModel.literal, FactStatus.all, fs_and_neg]
  · simp [art7CitizenDutyAndProtection, LegalModel.literal, FactStatus.all_eq_established_iff, fs_or_est]
  · simp [art7CitizenDutyAndProtection, LegalModel.literal, FactStatus.all, fs_and_neg, fs_or_neg]

/-- 第 7 条与第 29 条保密客体口径张力见证定理（反隐藏冲突）：泄露属于“国家情报工作秘密”但不属于法定“国家秘密”的信息时，确证违背第 7 条第 1 款保密义务，但明确不落入第 29 条“国家秘密”行政罚则客体。 -/
theorem art7_vs_art29_secret_scope_tension :
    ∃ c : Art7CitizenDutyCase,
      (art7CitizenDutyAndProtection.expected c).art7SecretDutyBreached = .established ∧
      (art7CitizenDutyAndProtection.expected c).art29StateSecretSanctionScope = .negated := by
  refine ⟨
    { isOrganizationOrCitizen := .established
      isIndividualOrOrganization := .established
      intelWorkIsLawful := .established
      supportsAssistsCooperates := .established
      knowsIntelWorkSecret := .established
      secretIsStateSecret := .negated
      leakedKnownSecret := .established
      hasArt12CooperationRel := .negated
      threatenedTargetSelf := .negated
      threatenedTargetCloseRelative := .negated
      threatCausedByAssistingIntelWork := .negated },
    ?_, ?_⟩
  · decide
  · decide

/-- 第 7 条第 2 款与第 23 条普通协助公民保护边界见证定理（反隐藏冲突）：未建立第 12 条合作关系而依第 7 条依法提供协助的公民因协助致本人人身安全受威胁时，享有第 7 条第 2 款国家一般保护，但明确不落入第 23 条“建立合作关系的人员”明列营救主体范围。 -/
theorem art7_vs_art23_ordinary_citizen_protection_asymmetry :
    ∃ c : Art7CitizenDutyCase,
      (art7CitizenDutyAndProtection.expected c).entitledToArt7GeneralProtection = .established ∧
      (art7CitizenDutyAndProtection.expected c).art23CooperatorRescueScope = .negated := by
  refine ⟨
    { isOrganizationOrCitizen := .established
      isIndividualOrOrganization := .established
      intelWorkIsLawful := .established
      supportsAssistsCooperates := .established
      knowsIntelWorkSecret := .negated
      secretIsStateSecret := .negated
      leakedKnownSecret := .negated
      hasArt12CooperationRel := .negated
      threatenedTargetSelf := .established
      threatenedTargetCloseRelative := .negated
      threatCausedByAssistingIntelWork := .established },
    ?_, ?_⟩
  · decide
  · decide

/-- 第 7 条主体分离与第 23 条对象及因果四格对照定理：
1. 非中国公民自然人依法支持协助配合时，第 1 款公民义务为否定但第 2 款“个人和组织”一般保护仍为确立；
2. 依法协助且建立合作关系的公民在“本人受威胁＋因协助”“仅近亲属受威胁＋因协助”“本人受威胁但仅因私人债务无因果”“本人受威胁但因果待核”四格下，第 23 条营救范围分别精确输出确立、确立、否定、未定。 -/
theorem art7_art23_subject_causation_and_target_matrix :
    let nonCitizenAssisting : Art7CitizenDutyCase :=
      { isOrganizationOrCitizen := .negated
        isIndividualOrOrganization := .established
        intelWorkIsLawful := .established
        supportsAssistsCooperates := .established
        knowsIntelWorkSecret := .negated
        secretIsStateSecret := .negated
        leakedKnownSecret := .negated
        hasArt12CooperationRel := .negated
        threatenedTargetSelf := .negated
        threatenedTargetCloseRelative := .negated
        threatCausedByAssistingIntelWork := .negated }
    let mkCooperator (selfThreat relThreat causal : FactStatus) : Art7CitizenDutyCase :=
      { isOrganizationOrCitizen := .established
        isIndividualOrOrganization := .established
        intelWorkIsLawful := .established
        supportsAssistsCooperates := .established
        knowsIntelWorkSecret := .negated
        secretIsStateSecret := .negated
        leakedKnownSecret := .negated
        hasArt12CooperationRel := .established
        threatenedTargetSelf := selfThreat
        threatenedTargetCloseRelative := relThreat
        threatCausedByAssistingIntelWork := causal }
    (art7CitizenDutyAndProtection.expected nonCitizenAssisting).mustSupportAssistCooperate = .negated ∧
    (art7CitizenDutyAndProtection.expected nonCitizenAssisting).entitledToArt7GeneralProtection = .established ∧
    (art7CitizenDutyAndProtection.expected (mkCooperator .established .negated .established)).art23CooperatorRescueScope = .established ∧
    (art7CitizenDutyAndProtection.expected (mkCooperator .negated .established .established)).art23CooperatorRescueScope = .established ∧
    (art7CitizenDutyAndProtection.expected (mkCooperator .established .negated .negated)).art23CooperatorRescueScope = .negated ∧
    (art7CitizenDutyAndProtection.expected (mkCooperator .established .negated .undetermined)).art23CooperatorRescueScope = .undetermined := by
  decide

/-- 第 29 条罚则客体判定独立于第 7 条主体身份定理：
1. 全称不变性：对任意输入记录，单独变更 `isOrganizationOrCitizen` 与 `isIndividualOrOrganization` 不改变 `art29StateSecretSanctionScope` 输出；
2. 公民与非公民自然人对照：固定已依法支持协助的个人，知悉、泄露与国家秘密属性三项均确证，仅将 `isOrganizationOrCitizen` 依次取 `.established`、`.negated`、`.undetermined`（保持 `isIndividualOrOrganization = .established`）时，第 7 条保密义务与违约分别随之变为确立、否定、未定，而第 29 条罚则客体恒保持 `.established`（具体主体可否受制裁另行判断）；
3. 保留非国家秘密反例与未定态：当 `secretIsStateSecret = .negated` 时，公民与非公民均得 `art29StateSecretSanctionScope = .negated`（公民仍触发 `art7SecretDutyBreached = .established`）；当 `secretIsStateSecret = .undetermined` 时，保留 `.undetermined`。 -/
theorem art29_object_independent_of_art7_subject :
    (∀ (c : Art7CitizenDutyCase) (orgOrCit indOrOrg : FactStatus),
      (art7CitizenDutyAndProtection.expected
        { c with isOrganizationOrCitizen := orgOrCit, isIndividualOrOrganization := indOrOrg }).art29StateSecretSanctionScope =
        (art7CitizenDutyAndProtection.expected c).art29StateSecretSanctionScope) ∧
    (let mkLeak (orgOrCit isStateSec : FactStatus) : Art7CitizenDutyCase :=
      { isOrganizationOrCitizen := orgOrCit
        isIndividualOrOrganization := .established
        intelWorkIsLawful := .established
        supportsAssistsCooperates := .established
        knowsIntelWorkSecret := .established
        secretIsStateSecret := isStateSec
        leakedKnownSecret := .established
        hasArt12CooperationRel := .negated
        threatenedTargetSelf := .negated
        threatenedTargetCloseRelative := .negated
        threatCausedByAssistingIntelWork := .negated }
     (art7CitizenDutyAndProtection.expected (mkLeak .established .established)).mustKeepIntelWorkSecret = .established ∧
     (art7CitizenDutyAndProtection.expected (mkLeak .established .established)).art7SecretDutyBreached = .established ∧
     (art7CitizenDutyAndProtection.expected (mkLeak .established .established)).art29StateSecretSanctionScope = .established ∧
     (art7CitizenDutyAndProtection.expected (mkLeak .negated .established)).mustKeepIntelWorkSecret = .negated ∧
     (art7CitizenDutyAndProtection.expected (mkLeak .negated .established)).art7SecretDutyBreached = .negated ∧
     (art7CitizenDutyAndProtection.expected (mkLeak .negated .established)).art29StateSecretSanctionScope = .established ∧
     (art7CitizenDutyAndProtection.expected (mkLeak .undetermined .established)).mustKeepIntelWorkSecret = .undetermined ∧
     (art7CitizenDutyAndProtection.expected (mkLeak .undetermined .established)).art7SecretDutyBreached = .undetermined ∧
     (art7CitizenDutyAndProtection.expected (mkLeak .undetermined .established)).art29StateSecretSanctionScope = .established ∧
     (art7CitizenDutyAndProtection.expected (mkLeak .established .negated)).art7SecretDutyBreached = .established ∧
     (art7CitizenDutyAndProtection.expected (mkLeak .established .negated)).art29StateSecretSanctionScope = .negated ∧
     (art7CitizenDutyAndProtection.expected (mkLeak .negated .negated)).art7SecretDutyBreached = .negated ∧
     (art7CitizenDutyAndProtection.expected (mkLeak .negated .negated)).art29StateSecretSanctionScope = .negated ∧
     (art7CitizenDutyAndProtection.expected (mkLeak .negated .undetermined)).art29StateSecretSanctionScope = .undetermined) := by
  exact ⟨fun _ _ _ => rfl, by decide⟩

/-! ## 第八条与第九条：依法与人权保障约束、重大贡献表彰奖励 -/

/-- 第 8 条合法性与人权权益保障核验输入。 -/
@[legal_model] structure Art8LegalityAndRightsCase where
  conductedAccordingToLaw : FactStatus
  respectsAndProtectsHumanRights : FactStatus
  safeguardsLawfulRightsOfPersonsAndOrgs : FactStatus

/-- 第 8 条三项刚性约束模型。 -/
@[legal_model] def art8LegalityAndHumanRights : LegalModel (Art8LegalityAndRightsCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_065", "2018-04-27"⟩ (.ordinary 8) "1" "国家情报工作应当依法进行，尊重和保障人权，维护个人和组织的合法权益。")
    "国家情报工作必须同时满足依法进行、尊重和保障人权、维护个人和组织的合法权益三项约束。"
    "违反本条且涉及越权滥权或侵权的追责规则衔接第 19 条与第 31 条。"
    (fun c =>
      FactStatus.all
        [c.conductedAccordingToLaw, c.respectsAndProtectsHumanRights, c.safeguardsLawfulRightsOfPersonsAndOrgs])
    (externalFacts := ["情报工作依法性、人权保障与个人组织合法权益维护事实。"])

/-- 第 8 条充要与否定保真定理。 -/
theorem art8_legality_rights_iff (c : Art8LegalityAndRightsCase) :
    (art8LegalityAndHumanRights.expected c = .established ↔
      c.conductedAccordingToLaw = .established ∧
      c.respectsAndProtectsHumanRights = .established ∧
      c.safeguardsLawfulRightsOfPersonsAndOrgs = .established) ∧
    (art8LegalityAndHumanRights.expected c = .negated ↔
      c.conductedAccordingToLaw = .negated ∨
      c.respectsAndProtectsHumanRights = .negated ∨
      c.safeguardsLawfulRightsOfPersonsAndOrgs = .negated) := by
  refine ⟨?_, ?_⟩
  · simp [art8LegalityAndHumanRights, LegalModel.literal, FactStatus.all_eq_established_iff]
  · simp [art8LegalityAndHumanRights, LegalModel.literal, FactStatus.all, fs_and_neg]

/-- 第 9 条重大贡献表彰奖励核验输入。 -/
@[legal_model] structure Art9RewardCase where
  isIndividualOrOrganization : FactStatus
  madeMajorContribution : FactStatus

/-- 第 9 条表彰奖励模型。 -/
@[legal_model] def art9MajorContributionReward : LegalModel (Art9RewardCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_065", "2018-04-27"⟩ (.ordinary 9) "1" "国家对在国家情报工作中作出重大贡献的个人和组织给予表彰和奖励。")
    "个人或组织在国家情报工作中作出重大贡献的，国家给予表彰和奖励。"
    "“重大贡献”的评定标准与奖励等级由国家有关规定确定。"
    (fun c => c.isIndividualOrOrganization.and c.madeMajorContribution)
    (externalFacts := ["主体是否个人或组织以及是否作出重大贡献。"])

/-- 第 9 条充要与否定保真定理。 -/
theorem art9_reward_iff (c : Art9RewardCase) :
    (art9MajorContributionReward.expected c = .established ↔
      c.isIndividualOrOrganization = .established ∧ c.madeMajorContribution = .established) ∧
    (art9MajorContributionReward.expected c = .negated ↔
      c.isIndividualOrOrganization = .negated ∨ c.madeMajorContribution = .negated) := by
  simp [art9MajorContributionReward, LegalModel.literal, fs_and_est, fs_and_neg]

/-! ## 第十条至第十四条：境内外工作、境外涉安情报搜集、合作委托、对外交流与请求协助 -/

/-- 第 10 条境内外开展情报工作核验输入。 -/
@[legal_model] structure Art10OperationsCase where
  isIntelAgency : FactStatus
  workNeed : FactStatus
  lawfulConduct : FactStatus
  necessaryMethodsMeansChannels : FactStatus
  operatingDomestic : FactStatus
  operatingOverseas : FactStatus

/-- 第 10 条境内外作业授权结果。 -/
@[legal_model] structure Art10Result where
  domesticWorkAuthorized : FactStatus
  overseasWorkAuthorized : FactStatus
  deriving DecidableEq, Repr

/-- 第 10 条境内外依法开展情报工作模型。 -/
@[legal_model] def art10DomesticAndOverseasWork : LegalModel (Art10OperationsCase → Art10Result) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_065", "2018-04-27"⟩ (.ordinary 10) "1" "国家情报工作机构根据工作需要，依法使用必要的方式、手段和渠道，在境内外开展情报工作。")
    "国家情报工作机构根据工作需要、依法使用必要的方式手段和渠道时，可在境内与境外开展情报工作。"
    "采用技术侦察、身份保护、进入限制区域等特殊手段时另须满足第 15 至 18 条特别审批与证件门控。"
    (fun c =>
      let base := FactStatus.all [c.isIntelAgency, c.workNeed, c.lawfulConduct, c.necessaryMethodsMeansChannels]
      ⟨base.and c.operatingDomestic, base.and c.operatingOverseas⟩)
    (externalFacts := ["是否属国家情报工作机构、工作需要、依法性、方式手段渠道必要性及境内/境外作业范围。"])

/-- 第 10 条全字段充要与否定保真定理。 -/
theorem art10_operations_iff (c : Art10OperationsCase) :
    ((art10DomesticAndOverseasWork.expected c).domesticWorkAuthorized = .established ↔
      c.isIntelAgency = .established ∧ c.workNeed = .established ∧ c.lawfulConduct = .established ∧
      c.necessaryMethodsMeansChannels = .established ∧ c.operatingDomestic = .established) ∧
    ((art10DomesticAndOverseasWork.expected c).domesticWorkAuthorized = .negated ↔
      c.isIntelAgency = .negated ∨ c.workNeed = .negated ∨ c.lawfulConduct = .negated ∨
      c.necessaryMethodsMeansChannels = .negated ∨ c.operatingDomestic = .negated) ∧
    ((art10DomesticAndOverseasWork.expected c).overseasWorkAuthorized = .established ↔
      c.isIntelAgency = .established ∧ c.workNeed = .established ∧ c.lawfulConduct = .established ∧
      c.necessaryMethodsMeansChannels = .established ∧ c.operatingOverseas = .established) ∧
    ((art10DomesticAndOverseasWork.expected c).overseasWorkAuthorized = .negated ↔
      c.isIntelAgency = .negated ∨ c.workNeed = .negated ∨ c.lawfulConduct = .negated ∨
      c.necessaryMethodsMeansChannels = .negated ∨ c.operatingOverseas = .negated) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [art10DomesticAndOverseasWork, LegalModel.literal, FactStatus.all_eq_established_iff, fs_and_est, and_assoc]
  · simp [art10DomesticAndOverseasWork, LegalModel.literal, FactStatus.all, fs_and_neg, or_assoc]
  · simp [art10DomesticAndOverseasWork, LegalModel.literal, FactStatus.all_eq_established_iff, fs_and_est, and_assoc]
  · simp [art10DomesticAndOverseasWork, LegalModel.literal, FactStatus.all, fs_and_neg, or_assoc]

/-- 第 11 条明列的三类涉外或境内外勾结危害国家安全行为模式。 -/
@[legal_model, legal_non_action] inductive ForeignSecurityThreatPattern where
  | overseasDirectAct       -- 境外机构、组织、个人实施
  | overseasDirectOrFund    -- 境外机构、组织、个人指使、资助他人实施
  | domesticOverseasCollude -- 境内外机构、组织、个人相勾结实施
  deriving DecidableEq, Repr

@[legal_model] def art11ThreatPatterns : LegalModel (List ForeignSecurityThreatPattern) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_065", "2018-04-27"⟩ (.ordinary 11) "1" "国家情报工作机构应当依法搜集和处理境外机构、组织、个人实施或者指使、资助他人实施的，或者境内外机构、组织、个人相勾结实施的危害中华人民共和国国家安全和利益行为的相关情报，为防范、制止和惩治上述行为提供情报依据或者参考。")
    "第 11 条强制搜集处理义务覆盖境外直接实施、境外指使资助实施、境内外相勾结实施三类危害中国国家安全和利益的行为。"
    "纯境内非勾结且无境外指使资助之行为不直接落入第 11 条强制清单，而由第 2、10 条一般条款统筹。"
    [.overseasDirectAct, .overseasDirectOrFund, .domesticOverseasCollude]

@[legal_model] def art11ThreatPatternTerms : EnumerationMapping art11ThreatPatterns :=
  art11ThreatPatterns.mapAtoms
    [("境外机构、组织、个人实施", .overseasDirectAct),
     ("指使、资助他人实施", .overseasDirectOrFund),
     ("境内外机构、组织、个人相勾结实施", .domesticOverseasCollude)]

/-- 第 11 条涉外危害国家安全情报搜集处理义务核验输入。 -/
@[legal_model] structure Art11CollectionCase where
  isIntelAgency : FactStatus
  lawfulConduct : FactStatus
  endangersPrcSecurityAndInterests : FactStatus
  patternPresent : ForeignSecurityThreatPattern → FactStatus

/-- 第 11 条强制搜集处理义务模型。 -/
@[legal_model] def art11ForeignThreatCollection : LegalModel (Art11CollectionCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_065", "2018-04-27"⟩ (.ordinary 11) "1" "国家情报工作机构应当依法搜集和处理境外机构、组织、个人实施或者指使、资助他人实施的，或者境内外机构、组织、个人相勾结实施的危害中华人民共和国国家安全和利益行为的相关情报，为防范、制止和惩治上述行为提供情报依据或者参考。")
    "国家情报工作机构对符合三类涉外/勾结行为模式之一且危害中华人民共和国国家安全和利益的行为，负有依法搜集处理相关情报并提供依据或参考的义务。"
    "三类模式均明确否定时，不触发第 11 条专门涉外搜集义务。"
    (fun c =>
      let anyPat := fsAny (art11ThreatPatterns.expected.map c.patternPresent)
      FactStatus.all [c.isIntelAgency, c.lawfulConduct, c.endangersPrcSecurityAndInterests, anyPat])
    (externalFacts := ["是否国家情报工作机构、依法性、危害中国国家安全与利益事实及三类涉外/勾结行为模式。"])

/-- 第 11 条充要与否定保真定理：三类涉外/勾结模式均否定时明确否定。 -/
theorem art11_collection_iff (c : Art11CollectionCase) :
    (art11ForeignThreatCollection.expected c = .established ↔
      c.isIntelAgency = .established ∧ c.lawfulConduct = .established ∧
      c.endangersPrcSecurityAndInterests = .established ∧
      ∃ p ∈ art11ThreatPatterns.expected, c.patternPresent p = .established) ∧
    (art11ForeignThreatCollection.expected c = .negated ↔
      c.isIntelAgency = .negated ∨ c.lawfulConduct = .negated ∨
      c.endangersPrcSecurityAndInterests = .negated ∨
      ∀ p ∈ art11ThreatPatterns.expected, c.patternPresent p = .negated) := by
  refine ⟨?_, ?_⟩
  · simp [art11ForeignThreatCollection, LegalModel.literal, FactStatus.all_eq_established_iff, fsAny_est]
  · simp [art11ForeignThreatCollection, LegalModel.literal, FactStatus.all, fs_and_neg, fsAny_neg]

/-- 第 12 条建立合作关系与委托开展工作核验输入。 -/
@[legal_model] structure Art12CooperationCase where
  isIntelAgency : FactStatus
  compliesWithStateRegs : FactStatus
  relevantPersonOrOrg : FactStatus

/-- 第 12 条结果：可建立合作关系、可委托开展相关工作。 -/
@[legal_model] structure Art12Result where
  mayEstablishCooperation : FactStatus
  mayEntrustWork : FactStatus
  deriving DecidableEq, Repr

/-- 第 12 条合作关系与委托授权模型（衔接第 23 条合作人员保护范围）。 -/
@[legal_model] def art12CooperationAndEntrustment : LegalModel (Art12CooperationCase → Art12Result) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_065", "2018-04-27"⟩ (.ordinary 12) "1" "国家情报工作机构可以按照国家有关规定，与有关个人和组织建立合作关系，委托开展相关工作。")
    "国家情报工作机构按照国家有关规定，可与有关个人和组织建立合作关系并委托开展相关工作。"
    "本条合作关系构成第 23 条“与国家情报工作机构建立合作关系的人员”保护营救规范的直接前提。"
    (fun c =>
      let auth := FactStatus.all [c.isIntelAgency, c.compliesWithStateRegs, c.relevantPersonOrOrg]
      ⟨auth, auth⟩)
    (externalFacts := ["是否国家情报工作机构、是否符合国家有关规定及相对人是否属有关个人或组织。"])

/-- 第 12 条全字段充要与否定保真定理。 -/
theorem art12_cooperation_iff (c : Art12CooperationCase) :
    ((art12CooperationAndEntrustment.expected c).mayEstablishCooperation =
      (art12CooperationAndEntrustment.expected c).mayEntrustWork) ∧
    ((art12CooperationAndEntrustment.expected c).mayEstablishCooperation = .established ↔
      c.isIntelAgency = .established ∧ c.compliesWithStateRegs = .established ∧
      c.relevantPersonOrOrg = .established) ∧
    ((art12CooperationAndEntrustment.expected c).mayEstablishCooperation = .negated ↔
      c.isIntelAgency = .negated ∨ c.compliesWithStateRegs = .negated ∨
      c.relevantPersonOrOrg = .negated) := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [art12CooperationAndEntrustment, LegalModel.literal, FactStatus.all_eq_established_iff]
  · simp [art12CooperationAndEntrustment, LegalModel.literal, FactStatus.all, fs_and_neg]

/-- 第 13 条对外交流与合作核验输入。 -/
@[legal_model] structure Art13ForeignExchangeCase where
  isIntelAgency : FactStatus
  compliesWithStateRegs : FactStatus

/-- 第 13 条对外交流与合作授权模型。 -/
@[legal_model] def art13ForeignExchange : LegalModel (Art13ForeignExchangeCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_065", "2018-04-27"⟩ (.ordinary 13) "1" "国家情报工作机构可以按照国家有关规定，开展对外交流与合作。")
    "国家情报工作机构须按照国家有关规定方可开展对外交流与合作。"
    "具体审批权限与涉密边界依国家外事与情报交流专门规定执行。"
    (fun c => c.isIntelAgency.and c.compliesWithStateRegs)
    (externalFacts := ["主体是否国家情报工作机构及是否符合国家有关对外交流合作规定。"])

/-- 第 13 条充要与否定保真定理。 -/
theorem art13_foreign_exchange_iff (c : Art13ForeignExchangeCase) :
    (art13ForeignExchange.expected c = .established ↔
      c.isIntelAgency = .established ∧ c.compliesWithStateRegs = .established) ∧
    (art13ForeignExchange.expected c = .negated ↔
      c.isIntelAgency = .negated ∨ c.compliesWithStateRegs = .negated) := by
  simp [art13ForeignExchange, LegalModel.literal, fs_and_est, fs_and_neg]

/-- 第 14 条依法要求支持、协助和配合核验输入。 -/
@[legal_model] structure Art14RequestAssistCase where
  isIntelAgency : FactStatus
  lawfulIntelWork : FactStatus
  targetIsRelevantOrganOrgOrCitizen : FactStatus
  assistanceIsNecessary : FactStatus

/-- 第 14 条要求协助授权模型：须同时满足依法开展情报工作与协助“必要”两项实质限缩。 -/
@[legal_model] def art14RequestAssistance : LegalModel (Art14RequestAssistCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_065", "2018-04-27"⟩ (.ordinary 14) "1" "国家情报工作机构依法开展情报工作，可以要求有关机关、组织和公民提供必要的支持、协助和配合。")
    "国家情报工作机构要求有关机关、组织和公民提供支持、协助和配合，须以依法开展情报工作及所要求协助具有必要性为前提。"
    "超出“必要”限度或非依法开展的要求不获第 14 条授权，并受第 8 条、第 19 条红线约束。"
    (fun c =>
      FactStatus.all
        [c.isIntelAgency, c.lawfulIntelWork, c.targetIsRelevantOrganOrgOrCitizen, c.assistanceIsNecessary])
    (externalFacts := ["是否国家情报工作机构、情报工作依法性、相对人相关性及协助必要性。"])

/-- 第 14 条充要与否定保真定理。 -/
theorem art14_request_assist_iff (c : Art14RequestAssistCase) :
    (art14RequestAssistance.expected c = .established ↔
      c.isIntelAgency = .established ∧ c.lawfulIntelWork = .established ∧
      c.targetIsRelevantOrganOrgOrCitizen = .established ∧ c.assistanceIsNecessary = .established) ∧
    (art14RequestAssistance.expected c = .negated ↔
      c.isIntelAgency = .negated ∨ c.lawfulIntelWork = .negated ∨
      c.targetIsRelevantOrganOrgOrCitizen = .negated ∨ c.assistanceIsNecessary = .negated) := by
  refine ⟨?_, ?_⟩
  · simp [art14RequestAssistance, LegalModel.literal, FactStatus.all_eq_established_iff]
  · simp [art14RequestAssistance, LegalModel.literal, FactStatus.all, fs_and_neg]

/-! ## 第二十条至第二十二条：法律保护、特殊管理保障、人员制度与科技研判 -/

/-- 第 20 条依法开展情报工作受法律保护核验输入。 -/
@[legal_model] structure Art20ProtectionCase where
  isIntelAgencyOrStaff : FactStatus
  conductingIntelWorkLawfully : FactStatus

/-- 第 20 条受法律保护模型。 -/
@[legal_model] def art20LawfulProtection : LegalModel (Art20ProtectionCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_065", "2018-04-27"⟩ (.ordinary 20) "1" "国家情报工作机构及其工作人员依法开展情报工作，受法律保护。")
    "国家情报工作机构及其工作人员仅在依法开展情报工作时受第 20 条法律保护；越权滥权行为不受本条职务保护。"
    "与第 19 条禁止越权滥权及第 31 条追责规范衔接。"
    (fun c => c.isIntelAgencyOrStaff.and c.conductingIntelWorkLawfully)
    (externalFacts := ["主体是否国家情报工作机构或其工作人员，以及是否依法开展情报工作。"])

/-- 第 20 条充要与否定保真定理。 -/
theorem art20_protection_iff (c : Art20ProtectionCase) :
    (art20LawfulProtection.expected c = .established ↔
      c.isIntelAgencyOrStaff = .established ∧ c.conductingIntelWorkLawfully = .established) ∧
    (art20LawfulProtection.expected c = .negated ↔
      c.isIntelAgencyOrStaff = .negated ∨ c.conductingIntelWorkLawfully = .negated) := by
  simp [art20LawfulProtection, LegalModel.literal, fs_and_est, fs_and_neg]

/-- 第 21 条第 1 款明列的五项特殊管理与特殊保障事项。 -/
@[legal_model, legal_non_action] inductive SpecialGuaranteeDomain where
  | orgSetup      -- 机构设置
  | personnel     -- 人员
  | staffingQuota -- 编制
  | funding       -- 经费
  | assets        -- 资产
  deriving DecidableEq, Repr

@[legal_model] def art21GuaranteeDomains : LegalModel (List SpecialGuaranteeDomain) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_065", "2018-04-27"⟩ (.ordinary 21) "1" "国家加强国家情报工作机构建设，对其机构设置、人员、编制、经费、资产实行特殊管理，给予特殊保障。")
    "第 21 条第 1 款明列机构设置、人员、编制、经费、资产五项特殊管理与特殊保障事项。"
    "具体编制、经费与资产特殊管理细则由国家另行规定。"
    [.orgSetup, .personnel, .staffingQuota, .funding, .assets]

@[legal_model] def art21GuaranteeDomainTerms : EnumerationMapping art21GuaranteeDomains :=
  art21GuaranteeDomains.mapAtoms
    [("机构设置", .orgSetup),
     ("人员", .personnel),
     ("编制", .staffingQuota),
     ("经费", .funding),
     ("资产", .assets)]

/-- 第 21 条第 2 款明列的六项情报工作专门人员管理环节。 -/
@[legal_model, legal_non_action] inductive PersonnelManagementStage where
  | recruitment -- 录用
  | selection   -- 选调
  | assessment  -- 考核
  | training    -- 培训
  | benefits    -- 待遇
  | exit        -- 退出
  deriving DecidableEq, Repr

@[legal_model] def art21PersonnelStages : LegalModel (List PersonnelManagementStage) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_065", "2018-04-27"⟩ (.ordinary 21) "2" "国家建立适应情报工作需要的人员录用、选调、考核、培训、待遇、退出等管理制度。")
    "第 21 条第 2 款明列录用、选调、考核、培训、待遇、退出六项专门人员管理环节（文末“等”保留其他适应性制度）。"
    "仅核对制度覆盖环节，不预设具体薪酬或退出补偿数额。"
    [.recruitment, .selection, .assessment, .training, .benefits, .exit]

@[legal_model] def art21PersonnelStageTerms : EnumerationMapping art21PersonnelStages :=
  art21PersonnelStages.mapAtoms
    [("录用", .recruitment),
     ("选调", .selection),
     ("考核", .assessment),
     ("培训", .training),
     ("待遇", .benefits),
     ("退出", .exit)]

/-- 第 21 条两款保障制度合规核验输入。 -/
@[legal_model] structure Art21InstitutionalCase where
  specialMgmtAndGuarantee : SpecialGuaranteeDomain → FactStatus
  personnelSystemAdapted : PersonnelManagementStage → FactStatus

/-- 第 21 条两款结果：五项特殊管理保障全项落实、六环节专门人员管理制度全项建立。 -/
@[legal_model] structure Art21Result where
  allSpecialGuaranteesInPlace : FactStatus
  allPersonnelStagesEstablished : FactStatus
  deriving DecidableEq, Repr

/-- 第 21 条机构特殊保障与人员管理制度模型。 -/
@[legal_model] def art21InstitutionalGuarantees : LegalModel (Art21InstitutionalCase → Art21Result) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_065", "2018-04-27"⟩ (.ordinary 21) "1" "国家加强国家情报工作机构建设，对其机构设置、人员、编制、经费、资产实行特殊管理，给予特殊保障。")
    "第 21 条要求对五类机构要素实行特殊管理保障，并建立覆盖六大环节的适应情报工作需要的人员管理制度。"
    "两款分项独立核验，任一环节缺失仅影响对应款项结论。"
    (fun c =>
      ⟨FactStatus.all (art21GuaranteeDomains.expected.map c.specialMgmtAndGuarantee),
       FactStatus.all (art21PersonnelStages.expected.map c.personnelSystemAdapted)⟩)
    (supporting := [.related
      (SourceText.inEdition ⟨"cn_04_065", "2018-04-27"⟩ (.ordinary 21) "2" "国家建立适应情报工作需要的人员录用、选调、考核、培训、待遇、退出等管理制度。")
      "第二款明列六项专门人员管理制度环节。"])
    (externalFacts := ["五项机构特殊管理保障及六项人员管理制度的建立实施情况。"])

/-- 第 21 条全字段充要、否定保真与计数定理。 -/
theorem art21_institutional_iff (c : Art21InstitutionalCase) :
    art21GuaranteeDomains.expected.length = 5 ∧
    art21PersonnelStages.expected.length = 6 ∧
    ((art21InstitutionalGuarantees.expected c).allSpecialGuaranteesInPlace = .established ↔
      ∀ d ∈ art21GuaranteeDomains.expected, c.specialMgmtAndGuarantee d = .established) ∧
    ((art21InstitutionalGuarantees.expected c).allSpecialGuaranteesInPlace = .negated ↔
      ∃ d ∈ art21GuaranteeDomains.expected, c.specialMgmtAndGuarantee d = .negated) ∧
    ((art21InstitutionalGuarantees.expected c).allPersonnelStagesEstablished = .established ↔
      ∀ s ∈ art21PersonnelStages.expected, c.personnelSystemAdapted s = .established) ∧
    ((art21InstitutionalGuarantees.expected c).allPersonnelStagesEstablished = .negated ↔
      ∃ s ∈ art21PersonnelStages.expected, c.personnelSystemAdapted s = .negated) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simp [art21InstitutionalGuarantees, LegalModel.literal, FactStatus.all_eq_established_iff]
  · simp [art21InstitutionalGuarantees, LegalModel.literal, fs_all_neg]
  · simp [art21InstitutionalGuarantees, LegalModel.literal, FactStatus.all_eq_established_iff]
  · simp [art21InstitutionalGuarantees, LegalModel.literal, fs_all_neg]

/-- 第 22 条第 2 款明列的四项情报信息科技处理环节。 -/
@[legal_model, legal_non_action] inductive IntelAnalysisStage where
  | identification -- 鉴别
  | screening      -- 筛选
  | synthesis      -- 综合
  | assessment     -- 研判分析
  deriving DecidableEq, Repr

@[legal_model] def art22AnalysisStages : LegalModel (List IntelAnalysisStage) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_065", "2018-04-27"⟩ (.ordinary 22) "2" "国家情报工作机构应当运用科学技术手段，提高对情报信息的鉴别、筛选、综合和研判分析水平。")
    "第 22 条第 2 款明列鉴别、筛选、综合、研判分析四项科技赋能情报信息处理环节。"
    "与第 1 款整体情报工作能力提升义务并列适用。"
    [.identification, .screening, .synthesis, .assessment]

@[legal_model] def art22AnalysisStageTerms : EnumerationMapping art22AnalysisStages :=
  art22AnalysisStages.mapAtoms
    [("鉴别", .identification),
     ("筛选", .screening),
     ("综合", .synthesis),
     ("研判分析", .assessment)]

/-- 第 22 条能力建设与科技研判核验输入。 -/
@[legal_model] structure Art22CapabilityCase where
  adaptsAndImprovesCapability : FactStatus
  appliesSciTechMeans : FactStatus
  stageImproved : IntelAnalysisStage → FactStatus

/-- 第 22 条两款能力与科技水平核验模型。 -/
@[legal_model] def art22CapabilityAndTech : LegalModel (Art22CapabilityCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_065", "2018-04-27"⟩ (.ordinary 22) "1" "国家情报工作机构应当适应情报工作需要，提高开展情报工作的能力。")
    "国家情报工作机构须提升开展情报工作能力，并运用科学技术手段提升鉴别、筛选、综合和研判分析四项信息处理水平。"
    "两款合并评估整体能力建设履行状态。"
    (fun c =>
      FactStatus.all
        [c.adaptsAndImprovesCapability, c.appliesSciTechMeans,
         FactStatus.all (art22AnalysisStages.expected.map c.stageImproved)])
    (supporting := [.related
      (SourceText.inEdition ⟨"cn_04_065", "2018-04-27"⟩ (.ordinary 22) "2" "国家情报工作机构应当运用科学技术手段，提高对情报信息的鉴别、筛选、综合和研判分析水平。")
      "第二款细化科学技术手段覆盖的四项情报信息处理环节。"])
    (externalFacts := ["情报工作能力提升、科技手段运用及四项信息处理水平提升事实。"])

/-- 第 22 条充要与否定保真定理。 -/
theorem art22_capability_iff (c : Art22CapabilityCase) :
    (art22CapabilityAndTech.expected c = .established ↔
      c.adaptsAndImprovesCapability = .established ∧
      c.appliesSciTechMeans = .established ∧
      ∀ s ∈ art22AnalysisStages.expected, c.stageImproved s = .established) ∧
    (art22CapabilityAndTech.expected c = .negated ↔
      c.adaptsAndImprovesCapability = .negated ∨
      c.appliesSciTechMeans = .negated ∨
      ∃ s ∈ art22AnalysisStages.expected, c.stageImproved s = .negated) := by
  refine ⟨?_, ?_⟩
  · simp [art22CapabilityAndTech, LegalModel.literal, FactStatus.all_eq_established_iff]
  · simp [art22CapabilityAndTech, LegalModel.literal, FactStatus.all, fs_and_neg, fs_all_neg]

/-! ## 第二十六条与第二十七条：内部监督安全审查与三款检举控告机制 -/

/-- 第 26 条内部监督与定期/不定期安全审查核验输入。 -/
@[legal_model] structure Art26InternalReviewCase where
  isIntelAgency : FactStatus
  strictSupervisionAndReviewSystem : FactStatus
  supervisesLawAndDiscipline : FactStatus
  takesLawfulNecessaryMeasures : FactStatus
  conductsPeriodicReview : FactStatus
  conductsAdHocReview : FactStatus

/-- 第 26 条内部监督与安全审查合规模型：定期或者不定期安全审查二者至少执行其一且须依法采取必要措施。 -/
@[legal_model] def art26InternalSupervisionAndReview : LegalModel (Art26InternalReviewCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_065", "2018-04-27"⟩ (.ordinary 26) "1" "国家情报工作机构应当建立健全严格的监督和安全审查制度，对其工作人员遵守法律和纪律等情况进行监督，并依法采取必要措施，定期或者不定期进行安全审查。")
    "国家情报工作机构须建立严格监督和安全审查制度，监督工作人员守法守纪情况，并依法采取必要措施开展定期或者不定期安全审查。"
    "“定期或者不定期”为法定析取，具备任一审查机制即可满足审查频次要件，但仍须依法采取必要措施。"
    (fun c =>
      FactStatus.all
        [c.isIntelAgency, c.strictSupervisionAndReviewSystem, c.supervisesLawAndDiscipline,
         c.takesLawfulNecessaryMeasures, c.conductsPeriodicReview.or c.conductsAdHocReview])
    (externalFacts := ["机构身份、制度建立、日常守法守纪监督、依法必要措施及定期/不定期安全审查实施事实。"])

/-- 第 26 条充要与否定保真定理。 -/
theorem art26_internal_review_iff (c : Art26InternalReviewCase) :
    (art26InternalSupervisionAndReview.expected c = .established ↔
      c.isIntelAgency = .established ∧ c.strictSupervisionAndReviewSystem = .established ∧
      c.supervisesLawAndDiscipline = .established ∧ c.takesLawfulNecessaryMeasures = .established ∧
      (c.conductsPeriodicReview = .established ∨ c.conductsAdHocReview = .established)) ∧
    (art26InternalSupervisionAndReview.expected c = .negated ↔
      c.isIntelAgency = .negated ∨ c.strictSupervisionAndReviewSystem = .negated ∨
      c.supervisesLawAndDiscipline = .negated ∨ c.takesLawfulNecessaryMeasures = .negated ∨
      (c.conductsPeriodicReview = .negated ∧ c.conductsAdHocReview = .negated)) := by
  refine ⟨?_, ?_⟩
  · simp [art26InternalSupervisionAndReview, LegalModel.literal, FactStatus.all_eq_established_iff, fs_or_est]
  · simp [art26InternalSupervisionAndReview, LegalModel.literal, FactStatus.all, fs_and_neg, fs_or_neg]

/-- 第 27 条第 1 款明列的三类可检举控告违法违纪行为。 -/
@[legal_model, legal_non_action] inductive ReportableIntelMisconduct where
  | exceedingAuthority         -- 超越职权
  | abusingAuthority           -- 滥用职权
  | otherIllegalOrDisciplinary -- 其他违法违纪行为
  deriving DecidableEq, Repr

@[legal_model] def art27Misconducts : LegalModel (List ReportableIntelMisconduct) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_065", "2018-04-27"⟩ (.ordinary 27) "1" "任何个人和组织对国家情报工作机构及其工作人员超越职权、滥用职权和其他违法违纪行为，有权检举、控告。受理检举、控告的有关机关应当及时查处，并将查处结果告知检举人、控告人。")
    "第 27 条第 1 款赋予任何个人和组织对超越职权、滥用职权及其他违法违纪行为的检举控告权。"
    "受理机关负及时查处与结果告知双重义务，且第 3 款另增便利渠道与为检举人保密义务。"
    [.exceedingAuthority, .abusingAuthority, .otherIllegalOrDisciplinary]

@[legal_model] def art27MisconductTerms : EnumerationMapping art27Misconducts :=
  art27Misconducts.mapAtoms
    [("超越职权", .exceedingAuthority),
     ("滥用职权", .abusingAuthority),
     ("其他违法违纪行为", .otherIllegalOrDisciplinary)]

/-- 第 27 条三款检举控告、反报复与便利渠道保密核验输入。 -/
@[legal_model] structure Art27ReportingCase where
  isAnyPersonOrOrg : FactStatus
  misconductPresent : ReportableIntelMisconduct → FactStatus
  organTimelyInvestigated : FactStatus
  organNotifiedResult : FactStatus
  lawfulReport : FactStatus
  suppressionOrRetaliationCommitted : FactStatus
  agencyProvidesConvenientChannels : FactStatus
  agencyKeepsReporterConfidential : FactStatus

/-- 第 27 条三款结果：检举权成立、受理机关查处告知合规、构成禁止性打击报复、情报机构渠道与保密合规。 -/
@[legal_model] structure Art27Result where
  rightToReportEstablished : FactStatus
  handlingAndNoticeCompliant : FactStatus
  unlawfulRetaliationViolation : FactStatus
  agencyChannelAndConfidentialityCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第 27 条三款检举控告与保密保障模型。 -/
@[legal_model] def art27ReportingProtection : LegalModel (Art27ReportingCase → Art27Result) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_065", "2018-04-27"⟩ (.ordinary 27) "1" "任何个人和组织对国家情报工作机构及其工作人员超越职权、滥用职权和其他违法违纪行为，有权检举、控告。受理检举、控告的有关机关应当及时查处，并将查处结果告知检举人、控告人。")
    "任何个人和组织有权检举控告三类违法违纪行为；受理机关须及时查处并告知结果；任何个人和组织不得压制或打击报复；国家情报工作机构另须提供便利渠道并为检举人、控告人保密。"
    "相较《人民警察法》第 46 条，本条第 3 款明文增设了便利渠道与保密两项独立义务。"
    (fun c =>
      let anyMisc := fsAny (art27Misconducts.expected.map c.misconductPresent)
      let right := c.isAnyPersonOrOrg.and anyMisc
      let handling := FactStatus.all [right, c.organTimelyInvestigated, c.organNotifiedResult]
      let retaliation := c.lawfulReport.and c.suppressionOrRetaliationCommitted
      let channelConf := c.agencyProvidesConvenientChannels.and c.agencyKeepsReporterConfidential
      ⟨right, handling, retaliation, channelConf⟩)
    (supporting :=
      [.related
        (SourceText.inEdition ⟨"cn_04_065", "2018-04-27"⟩ (.ordinary 27) "2" "对依法检举、控告国家情报工作机构及其工作人员的个人和组织，任何个人和组织不得压制和打击报复。")
        "第二款禁止任何个人和组织压制、打击报复依法检举控告人。",
       .related
        (SourceText.inEdition ⟨"cn_04_065", "2018-04-27"⟩ (.ordinary 27) "3" "国家情报工作机构应当为个人和组织检举、控告、反映情况提供便利渠道，并为检举人、控告人保密。")
        "第三款规定国家情报工作机构提供便利渠道及为检举人、控告人保密的双重义务。"])
    (externalFacts := ["检举人主体、涉嫌违法违纪事由、查处与告知结果事实、是否压制报复以及机构渠道与保密落实情况。"])

/-- 第 27 条全四字段三款充要与否定保真定理。 -/
theorem art27_reporting_three_paras_iff (c : Art27ReportingCase) :
    ((art27ReportingProtection.expected c).rightToReportEstablished = .established ↔
      c.isAnyPersonOrOrg = .established ∧
      ∃ m ∈ art27Misconducts.expected, c.misconductPresent m = .established) ∧
    ((art27ReportingProtection.expected c).rightToReportEstablished = .negated ↔
      c.isAnyPersonOrOrg = .negated ∨
      ∀ m ∈ art27Misconducts.expected, c.misconductPresent m = .negated) ∧
    ((art27ReportingProtection.expected c).handlingAndNoticeCompliant = .established ↔
      (art27ReportingProtection.expected c).rightToReportEstablished = .established ∧
      c.organTimelyInvestigated = .established ∧ c.organNotifiedResult = .established) ∧
    ((art27ReportingProtection.expected c).handlingAndNoticeCompliant = .negated ↔
      (art27ReportingProtection.expected c).rightToReportEstablished = .negated ∨
      c.organTimelyInvestigated = .negated ∨ c.organNotifiedResult = .negated) ∧
    ((art27ReportingProtection.expected c).unlawfulRetaliationViolation = .established ↔
      c.lawfulReport = .established ∧ c.suppressionOrRetaliationCommitted = .established) ∧
    ((art27ReportingProtection.expected c).unlawfulRetaliationViolation = .negated ↔
      c.lawfulReport = .negated ∨ c.suppressionOrRetaliationCommitted = .negated) ∧
    ((art27ReportingProtection.expected c).agencyChannelAndConfidentialityCompliant = .established ↔
      c.agencyProvidesConvenientChannels = .established ∧ c.agencyKeepsReporterConfidential = .established) ∧
    ((art27ReportingProtection.expected c).agencyChannelAndConfidentialityCompliant = .negated ↔
      c.agencyProvidesConvenientChannels = .negated ∨ c.agencyKeepsReporterConfidential = .negated) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [art27ReportingProtection, LegalModel.literal, fs_and_est, fsAny_est]
  · simp [art27ReportingProtection, LegalModel.literal, fs_and_neg, fsAny_neg]
  · simp [art27ReportingProtection, LegalModel.literal, FactStatus.all_eq_established_iff]
  · simp [art27ReportingProtection, LegalModel.literal, FactStatus.all, fs_and_neg]
  · simp [art27ReportingProtection, LegalModel.literal, fs_and_est]
  · simp [art27ReportingProtection, LegalModel.literal, fs_and_neg]
  · simp [art27ReportingProtection, LegalModel.literal, fs_and_est]
  · simp [art27ReportingProtection, LegalModel.literal, fs_and_neg]

/-! ## 第三十二条：原法施行日与 2018 修正版分期公历核验 -/

/-- 原法施行日（2017 年 6 月 28 日）与 2018 修正决定施行日（2018 年 4 月 27 日）精确公历分期结果。 -/
@[legal_model] structure Art32CalendarResult where
  validCalendarDate : Bool
  lawInForce : Bool
  in2017OriginalWindow : Bool
  in2018AmendedEdition : Bool
  deriving DecidableEq, Repr

/-- 第 32 条与 2018 修正决定精确公历分期模型（使用 `Ymd.ofDay?` 拒绝非法公历日期）。 -/
@[legal_model] def art32CalendarPhases : LegalModel (Nat → Art32CalendarResult) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_065", "2018-04-27"⟩ (.ordinary 32) "1" "本法自2017年6月28日起施行。")
    "《国家情报法》自 2017 年 6 月 28 日起施行；2018 年 4 月 27 日修正决定自公布之日起施行，将 20170628 至 20180426 划为原版窗口、20180427 起划为 2018 修正版窗口，非法公历日期一律返回 false。"
    "与既有 `NationalIntelligence.lean` 施行时间轴保持一致，用于补全第 32 条在语义覆盖分片中的三段分期与非法日期拒绝证明。"
    (fun ymd =>
      let valid := (Ymd.ofDay? ymd).isSome
      let inForce := valid && decide (20170628 ≤ ymd)
      let in2017 := valid && decide (20170628 ≤ ymd ∧ ymd < 20180427)
      let in2018 := valid && decide (20180427 ≤ ymd)
      ⟨valid, inForce, in2017, in2018⟩)
    (methods := [.literal, .historical])
    (supporting := [.historical
      (SourceText.inEdition ⟨"npc_20180427_six_laws_amendment", "2018-04-27"⟩ (.ordinary 6) "1"
        "将第二十四条第二款中的“人力资源和社会保障”修改为“人力资源社会保障、退役军人事务、医疗保障”。本决定自公布之日起施行。")
      "2018 年 4 月 27 日全国人大常委会修正决定确定 2018 修正版生效起点。"])
    (assumptions := ["日期输入为 YYYYMMDD 整数并经 `CnLaw.TimePeriod.Ymd.ofDay?` 公历校验。"])

/-- 第 32 条全四字段精确公历阈值与三段互斥完整分期定理。 -/
theorem art32_calendar_partition_iff (ymd : Nat) :
    ((art32CalendarPhases.expected ymd).validCalendarDate = (Ymd.ofDay? ymd).isSome) ∧
    ((art32CalendarPhases.expected ymd).lawInForce = true ↔
      (Ymd.ofDay? ymd).isSome = true ∧ 20170628 ≤ ymd) ∧
    ((art32CalendarPhases.expected ymd).in2017OriginalWindow = true ↔
      (Ymd.ofDay? ymd).isSome = true ∧ 20170628 ≤ ymd ∧ ymd < 20180427) ∧
    ((art32CalendarPhases.expected ymd).in2018AmendedEdition = true ↔
      (Ymd.ofDay? ymd).isSome = true ∧ 20180427 ≤ ymd) ∧
    ((art32CalendarPhases.expected ymd).lawInForce = true ↔
      (art32CalendarPhases.expected ymd).in2017OriginalWindow = true ∨
      (art32CalendarPhases.expected ymd).in2018AmendedEdition = true) ∧
    ¬((art32CalendarPhases.expected ymd).in2017OriginalWindow = true ∧
      (art32CalendarPhases.expected ymd).in2018AmendedEdition = true) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [art32CalendarPhases, LegalModel.literal]
  · simp [art32CalendarPhases, LegalModel.literal]
  · simp [art32CalendarPhases, LegalModel.literal]
  · simp only [art32CalendarPhases, LegalModel.literal, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro ⟨hv, hge⟩
      by_cases hlt : ymd < 20180427
      · exact Or.inl ⟨hv, hge, hlt⟩
      · exact Or.inr ⟨hv, Nat.le_of_not_lt hlt⟩
    · rintro (⟨hv, hge, _⟩ | ⟨hv, hge⟩)
      · exact ⟨hv, hge⟩
      · exact ⟨hv, Nat.le_trans (by decide : 20170628 ≤ 20180427) hge⟩
  · simp only [art32CalendarPhases, LegalModel.literal, Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨⟨_, _, hlt⟩, ⟨_, hge⟩⟩
    exact Nat.not_lt_of_ge hge hlt

/-- 第 32 条临界公历与非法日期锚点验证（2017-06-27、2017-06-28、2017-06-31 非法日、2018-04-26、2018-04-27）。 -/
example :
    (art32CalendarPhases.expected 20170627).lawInForce = false ∧
    (art32CalendarPhases.expected 20170628).in2017OriginalWindow = true ∧
    (art32CalendarPhases.expected 20170631).validCalendarDate = false ∧
    (art32CalendarPhases.expected 20180426).in2017OriginalWindow = true ∧
    (art32CalendarPhases.expected 20180427).in2018AmendedEdition = true := by
  decide

end CnLaw.Semantics.Administrative.NationalIntelligence.GovernanceAndDuties
