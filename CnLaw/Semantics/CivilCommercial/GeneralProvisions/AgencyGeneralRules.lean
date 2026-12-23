import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国民法典》第一百六十一至一百六十四条：代理适用范围、代理效果归属与代理人责任

2020-05-28 通过、2021-01-01 施行的《中华人民共和国民法典》总则编
（`cn_03_001`，`corpus/civil_code_general.md`）第一百六十一至一百六十四条：
民事主体可以通过代理人实施民事法律行为，但依照法律规定、当事人约定或者民事法律行为的性质
应当由本人亲自实施的除外；代理人在代理权限内以被代理人名义实施的民事法律行为对被代理人发生效力；
代理包括委托代理和法定代理，委托代理人依委托行使代理权、法定代理人依法律规定行使代理权；
代理人不履行或者不完全履行职责造成被代理人损害的应当承担民事责任，
代理人和相对人恶意串通损害被代理人合法权益的应当承担连带责任。

本模块只核上述条文明列的代理适用范围、直接效果归属、代理权依据及两类民事责任成立要件；
代理权具体范围、是否属于“应当由本人亲自实施”、是否以被代理人名义、代理人与相对人是否
恶意串通、损害数额与责任分担等由外部事实或审理者核定。与第168条自己代理、第169条转委托、
第171条无权代理、第172条表见代理等相邻模块互补，不重复建模。本模块不认定立法缺陷。
-/

namespace CnLaw.Semantics.CivilCommercial.AgencyGeneralRules

open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取成立的通用展开"]
private theorem either_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立的通用展开"]
private theorem not_established_iff (s : FactStatus) :
    s.not = .established ↔ s = .negated := by
  cases s <;> decide

@[legal_auxiliary "三值否定为否定的通用展开"]
private theorem not_negated_iff (s : FactStatus) :
    s.not = .negated ↔ s = .established := by
  cases s <;> decide

@[legal_auxiliary "三值合取否定的通用展开"]
private theorem and_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值析取否定的通用展开"]
private theorem or_negated_iff (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三项强三值合取否定的通用展开"]
private theorem all3_negated_iff (a b c : FactStatus) :
    FactStatus.all [a, b, c] = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated := by
  cases a <;> cases b <;> cases c <;> decide

/-! ## 一、第一百六十一条：代理适用范围与本人亲自实施例外 -/

@[legal_model] structure AgencyScopeFacts where
  /-- 依照法律规定应当由本人亲自实施。 -/
  requiredByLaw : FactStatus
  /-- 依照当事人约定应当由本人亲自实施。 -/
  agreedPersonalPerformance : FactStatus
  /-- 依照民事法律行为的性质应当由本人亲自实施。 -/
  personalByNature : FactStatus
  deriving DecidableEq, Repr

/-- 第一百六十一条第二款：三类本人亲自实施事由任一成立时，不得代理。 -/
@[legal_model] def art161PersonalPerformanceRequired :
    LegalModel (AgencyScopeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 161 "2"
       "依照法律规定、当事人约定或者民事法律行为的性质，应当由本人亲自实施的民事法律行为，不得代理。"
     methods := [.literal]
     conclusion := "依照法律规定、当事人约定或者民事法律行为性质，应当由本人亲自实施的民事法律行为，不得代理；三类事由任一成立即触发本人亲自实施要求。"
     scopeNote := "只核三类法定本人亲自实施事由的择一结构；具体行为是否属于法律规定、当事人约定或依性质不得代理，由外部事实或审理者核定。"
     supporting := [
       ⟨.inEdition ⟨"cn_03_001", "2021-01-01"⟩ 161 "1"
         "民事主体可以通过代理人实施民事法律行为。",
         .relatedProvision, "第一款确立民事主体得通过代理人实施民事法律行为的一般规则，第二款设例外。"⟩]
     externalFacts := ["是否依法律规定、当事人约定或者行为性质应当由本人亲自实施。"] },
   fun f =>
     f.requiredByLaw.or (f.agreedPersonalPerformance.or f.personalByNature)⟩

/-- 第一百六十一条第一、二款：不存在本人亲自实施事由时，可以通过代理人实施。 -/
@[legal_model] def art161AgencyPermitted :
    LegalModel (AgencyScopeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 161 "1"
       "民事主体可以通过代理人实施民事法律行为。"
     methods := [.literal, .systematic]
     conclusion := "民事主体可以通过代理人实施民事法律行为；依照法律规定、当事人约定或者民事法律行为性质应当由本人亲自实施的，不得代理。"
     scopeNote := "以第一款的代理许可为结论、第二款三类本人亲自实施事由为例外；任一例外明确成立即否定代理许可，任一项待查且无明确例外时保持待定。"
     supporting := [
       ⟨.inEdition ⟨"cn_03_001", "2021-01-01"⟩ 161 "2"
         "依照法律规定、当事人约定或者民事法律行为的性质，应当由本人亲自实施的民事法律行为，不得代理。",
         .relatedProvision, "第二款列举三类不得代理的本人亲自实施情形。"⟩]
     externalFacts := ["是否依法律规定、当事人约定或者行为性质应当由本人亲自实施。"] },
   fun f =>
     FactStatus.all
       [f.requiredByLaw.not, f.agreedPersonalPerformance.not,
        f.personalByNature.not]⟩

theorem art161_personal_required_exact (f : AgencyScopeFacts) :
    art161PersonalPerformanceRequired.expected f =
      f.requiredByLaw.or (f.agreedPersonalPerformance.or f.personalByNature) := rfl

theorem art161_personal_required_iff (f : AgencyScopeFacts) :
    art161PersonalPerformanceRequired.expected f = .established ↔
      f.requiredByLaw = .established ∨
        f.agreedPersonalPerformance = .established ∨
        f.personalByNature = .established := by
  simp [art161PersonalPerformanceRequired, either_iff]

theorem art161_personal_required_negated_iff (f : AgencyScopeFacts) :
    art161PersonalPerformanceRequired.expected f = .negated ↔
      f.requiredByLaw = .negated ∧
        f.agreedPersonalPerformance = .negated ∧
        f.personalByNature = .negated := by
  simp [art161PersonalPerformanceRequired, FactStatus.or_eq_negated_iff]

theorem art161_agency_permitted_exact (f : AgencyScopeFacts) :
    art161AgencyPermitted.expected f =
      FactStatus.all
        [f.requiredByLaw.not, f.agreedPersonalPerformance.not,
         f.personalByNature.not] := rfl

theorem art161_agency_permitted_iff (f : AgencyScopeFacts) :
    art161AgencyPermitted.expected f = .established ↔
      f.requiredByLaw = .negated ∧
        f.agreedPersonalPerformance = .negated ∧
        f.personalByNature = .negated := by
  unfold art161AgencyPermitted
  rw [FactStatus.all_eq_established_iff]
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
    forall_eq, not_established_iff]

theorem art161_agency_permitted_negated_iff (f : AgencyScopeFacts) :
    art161AgencyPermitted.expected f = .negated ↔
      f.requiredByLaw = .established ∨
        f.agreedPersonalPerformance = .established ∨
        f.personalByNature = .established := by
  simp [art161AgencyPermitted, all3_negated_iff, not_negated_iff]

/-- 代理许可与本人亲自实施要求在强三值逻辑下精确互补。 -/
theorem art161_permitted_iff_not_required (f : AgencyScopeFacts) :
    art161AgencyPermitted.expected f =
      (art161PersonalPerformanceRequired.expected f).not := by
  rcases f with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem art161_scope_edges :
    art161AgencyPermitted.expected
      ⟨.negated, .negated, .negated⟩ = .established ∧
    art161AgencyPermitted.expected
      ⟨.established, .negated, .negated⟩ = .negated ∧
    art161AgencyPermitted.expected
      ⟨.undetermined, .negated, .negated⟩ = .undetermined ∧
    art161PersonalPerformanceRequired.expected
      ⟨.undetermined, .negated, .negated⟩ = .undetermined ∧
    art161PersonalPerformanceRequired.expected
      ⟨.negated, .negated, .negated⟩ = .negated := by
  decide

/-! ## 二、第一百六十二条：代理行为的直接效果归属 -/

@[legal_model] structure AgencyEffectFacts where
  /-- 依第一百六十一条可以通过代理人实施。 -/
  agencyPermitted : FactStatus
  /-- 代理人在代理权限内。 -/
  withinAuthority : FactStatus
  /-- 以被代理人名义实施。 -/
  inPrincipalName : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art162EffectAttribution :
    LegalModel (AgencyEffectFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 162 "1"
       "代理人在代理权限内，以被代理人名义实施的民事法律行为，对被代理人发生效力。"
     methods := [.literal]
     conclusion := "代理人在代理权限内、以被代理人名义实施民事法律行为，且该事项依法可以通过代理人实施的，民事法律行为对被代理人发生效力；任一要件不成立即不产生本条直接归属效果。"
     scopeNote := "只核第一百六十二条在代理权限内、以被代理人名义及可代理前提下的直接效果归属；是否构成表见代理、间接代理、职务代理或代理权瑕疵另核。"
     supporting := [
       ⟨.inEdition ⟨"cn_03_001", "2021-01-01"⟩ 161 "1"
         "民事主体可以通过代理人实施民事法律行为。",
         .relatedProvision, "第一百六十一条提供可以通过代理人实施民事法律行为的前提。"⟩]
     externalFacts := ["是否可以通过代理人实施，是否在代理权限内，是否以被代理人名义实施。"] },
   fun f =>
     FactStatus.all [f.agencyPermitted, f.withinAuthority, f.inPrincipalName]⟩

theorem art162_effect_attribution_exact (f : AgencyEffectFacts) :
    art162EffectAttribution.expected f =
      FactStatus.all [f.agencyPermitted, f.withinAuthority, f.inPrincipalName] := rfl

theorem art162_effect_attribution_iff (f : AgencyEffectFacts) :
    art162EffectAttribution.expected f = .established ↔
      f.agencyPermitted = .established ∧
        f.withinAuthority = .established ∧
        f.inPrincipalName = .established := by
  unfold art162EffectAttribution
  rw [FactStatus.all_eq_established_iff]
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
    forall_eq]

theorem art162_effect_attribution_negated_iff (f : AgencyEffectFacts) :
    art162EffectAttribution.expected f = .negated ↔
      f.agencyPermitted = .negated ∨ f.withinAuthority = .negated ∨
        f.inPrincipalName = .negated := by
  simp [art162EffectAttribution, all3_negated_iff]

theorem art162_effect_edges :
    art162EffectAttribution.expected
      ⟨.established, .established, .established⟩ = .established ∧
    art162EffectAttribution.expected
      ⟨.negated, .established, .established⟩ = .negated ∧
    art162EffectAttribution.expected
      ⟨.established, .negated, .established⟩ = .negated ∧
    art162EffectAttribution.expected
      ⟨.established, .established, .undetermined⟩ = .undetermined ∧
    art162EffectAttribution.expected
      ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 三、第一百六十三条：代理类型与代理权依据 -/

@[legal_model, legal_non_action] inductive AgencyKind where
  | entrusted
  | statutory
  deriving DecidableEq, Repr

@[legal_model] def art163AgencyKinds : LegalModel (List AgencyKind) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 163 "1"
       "代理包括委托代理和法定代理。"
     methods := [.literal]
     conclusion := "代理包括委托代理和法定代理两类。"
     scopeNote := "只列第一百六十三条明列的委托代理与法定代理两类，不扩张到其他代理分类。"
     externalFacts := ["代理属于委托代理还是法定代理。"] },
   [.entrusted, .statutory]⟩

@[legal_model] def art163AgencyKindsMapping :
    LegalModel.EnumerationMapping art163AgencyKinds :=
  { entries :=
      [("委托代理", [.entrusted]),
       ("法定代理", [.statutory])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

theorem art163_agency_kinds_exact (k : AgencyKind) :
    k ∈ art163AgencyKinds.expected ↔ k = .entrusted ∨ k = .statutory := by
  cases k <;> simp [art163AgencyKinds]

@[legal_model] structure AgencyAuthorityFacts where
  kind : AgencyKind
  /-- 委托代理中被代理人的委托或授权。 -/
  principalAuthorization : FactStatus
  /-- 法定代理中的法律规定。 -/
  statutoryAuthorization : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art163AuthorityBasis :
    LegalModel (AgencyAuthorityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 163 "2"
       "委托代理人按照被代理人的委托行使代理权。法定代理人依照法律的规定行使代理权。"
     methods := [.literal]
     conclusion := "委托代理人依被代理人的委托行使代理权，法定代理人依法律规定行使代理权；相应依据不成立即不能依相应代理类型取得代理权依据，异类依据不能互相替代。"
     scopeNote := "只核两类代理权依据的来源匹配：委托代理读取委托授权，法定代理读取法律规定；授权是否明确、范围与期限及具体法定代理情形另核。"
     externalFacts := ["代理属于委托代理还是法定代理，是否存在被代理人的委托授权，是否存在法律规定。"] },
   fun f =>
     match f.kind with
     | .entrusted => f.principalAuthorization
     | .statutory => f.statutoryAuthorization⟩

theorem art163_authority_basis_exact (f : AgencyAuthorityFacts) :
    art163AuthorityBasis.expected f =
      match f.kind with
      | .entrusted => f.principalAuthorization
      | .statutory => f.statutoryAuthorization := rfl

theorem art163_authority_basis_iff (f : AgencyAuthorityFacts) :
    art163AuthorityBasis.expected f = .established ↔
      match f.kind with
      | .entrusted => f.principalAuthorization = .established
      | .statutory => f.statutoryAuthorization = .established := by
  unfold art163AuthorityBasis
  cases h : f.kind <;> simp [h]

theorem art163_authority_basis_negated_iff (f : AgencyAuthorityFacts) :
    art163AuthorityBasis.expected f = .negated ↔
      match f.kind with
      | .entrusted => f.principalAuthorization = .negated
      | .statutory => f.statutoryAuthorization = .negated := by
  unfold art163AuthorityBasis
  cases h : f.kind <;> simp [h]

theorem art163_authority_edges :
    art163AuthorityBasis.expected
      ⟨.entrusted, .established, .negated⟩ = .established ∧
    art163AuthorityBasis.expected
      ⟨.statutory, .negated, .established⟩ = .established ∧
    art163AuthorityBasis.expected
      ⟨.entrusted, .negated, .established⟩ = .negated ∧
    art163AuthorityBasis.expected
      ⟨.statutory, .established, .negated⟩ = .negated ∧
    art163AuthorityBasis.expected
      ⟨.entrusted, .undetermined, .negated⟩ = .undetermined := by
  decide

/-! ## 四、第一百六十四条：代理人不履行职责的民事责任与恶意串通连带责任 -/

@[legal_model] structure AgencyBreachFacts where
  /-- 代理人不履行代理职责。 -/
  nonPerformance : FactStatus
  /-- 代理人不完全履行职责。 -/
  incompletePerformance : FactStatus
  /-- 造成被代理人损害。 -/
  damagesPrincipal : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art164BreachLiability :
    LegalModel (AgencyBreachFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 164 "1"
       "代理人不履行或者不完全履行职责，造成被代理人损害的，应当承担民事责任。"
     methods := [.literal]
     conclusion := "代理人不履行或者不完全履行职责，并造成被代理人损害的，应当承担民事责任；不履行与不完全履行任一成立且损害成立即产生责任。"
     scopeNote := "只核第一百六十四条第一款的民事责任成立要件；不履行与不完全履行的具体形态、损害数额、责任范围及归责抗辩由外部事实或审理者核定。"
     externalFacts := ["代理人是否不履行职责，是否不完全履行职责，是否造成被代理人损害。"] },
   fun f =>
     FactStatus.all
       [f.nonPerformance.or f.incompletePerformance, f.damagesPrincipal]⟩

theorem art164_breach_liability_exact (f : AgencyBreachFacts) :
    art164BreachLiability.expected f =
      FactStatus.all
        [f.nonPerformance.or f.incompletePerformance, f.damagesPrincipal] := rfl

theorem art164_breach_liability_iff (f : AgencyBreachFacts) :
    art164BreachLiability.expected f = .established ↔
      (f.nonPerformance = .established ∨
        f.incompletePerformance = .established) ∧
      f.damagesPrincipal = .established := by
  simp [art164BreachLiability, FactStatus.all_eq_established_iff, either_iff]

theorem art164_breach_liability_negated_iff (f : AgencyBreachFacts) :
    art164BreachLiability.expected f = .negated ↔
      (f.nonPerformance = .negated ∧
        f.incompletePerformance = .negated) ∨
      f.damagesPrincipal = .negated := by
  simp [art164BreachLiability, FactStatus.all, and_negated_iff,
    FactStatus.or_eq_negated_iff]

theorem art164_breach_edges :
    art164BreachLiability.expected
      ⟨.established, .negated, .established⟩ = .established ∧
    art164BreachLiability.expected
      ⟨.negated, .established, .established⟩ = .established ∧
    art164BreachLiability.expected
      ⟨.negated, .negated, .established⟩ = .negated ∧
    art164BreachLiability.expected
      ⟨.established, .negated, .negated⟩ = .negated ∧
    art164BreachLiability.expected
      ⟨.undetermined, .negated, .established⟩ = .undetermined ∧
    art164BreachLiability.expected
      ⟨.established, .negated, .undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure AgencyCollusionFacts where
  /-- 代理人和相对人恶意串通。 -/
  maliciousCollusion : FactStatus
  /-- 损害被代理人合法权益。 -/
  harmsPrincipalLawfulRights : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art164JointLiability :
    LegalModel (AgencyCollusionFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 164 "2"
       "代理人和相对人恶意串通，损害被代理人合法权益的，代理人和相对人应当承担连带责任。"
     methods := [.literal]
     conclusion := "代理人和相对人恶意串通并损害被代理人合法权益的，代理人和相对人均承担连带责任；两个分量分别记录代理人和相对人的连带责任成立状态，二者始终一致。"
     scopeNote := "只核第一百六十四条第二款连带责任成立要件；恶意串通的认定、损害范围、内部份额、追偿及与实际履行关系由外部事实或审理者核定。"
     externalFacts := ["代理人和相对人是否恶意串通，是否损害被代理人合法权益。"] },
   fun f =>
     let joint := f.maliciousCollusion.and f.harmsPrincipalLawfulRights
     (joint, joint)⟩

theorem art164_joint_liability_exact (f : AgencyCollusionFacts) :
    art164JointLiability.expected f =
      (f.maliciousCollusion.and f.harmsPrincipalLawfulRights,
       f.maliciousCollusion.and f.harmsPrincipalLawfulRights) := rfl

theorem art164_joint_liability_components_equal (f : AgencyCollusionFacts) :
    (art164JointLiability.expected f).1 =
      (art164JointLiability.expected f).2 := rfl

theorem art164_joint_liability_iff (f : AgencyCollusionFacts) :
    ((art164JointLiability.expected f).1 = .established ↔
      f.maliciousCollusion = .established ∧
        f.harmsPrincipalLawfulRights = .established) ∧
    ((art164JointLiability.expected f).2 = .established ↔
      f.maliciousCollusion = .established ∧
        f.harmsPrincipalLawfulRights = .established) := by
  simp [art164JointLiability, FactStatus.and_eq_established_iff]

theorem art164_joint_liability_negated_iff (f : AgencyCollusionFacts) :
    ((art164JointLiability.expected f).1 = .negated ↔
      f.maliciousCollusion = .negated ∨
        f.harmsPrincipalLawfulRights = .negated) ∧
    ((art164JointLiability.expected f).2 = .negated ↔
      f.maliciousCollusion = .negated ∨
        f.harmsPrincipalLawfulRights = .negated) := by
  simp [art164JointLiability, and_negated_iff]

theorem art164_joint_liability_edges :
    (art164JointLiability.expected ⟨.established, .established⟩).1 = .established ∧
    (art164JointLiability.expected ⟨.established, .established⟩).2 = .established ∧
    (art164JointLiability.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art164JointLiability.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

-- 逐模型核对主法源条号与款号，防止条文错位。
example :
    [(art161PersonalPerformanceRequired.reading.source.provision.article.base,
        art161PersonalPerformanceRequired.reading.source.provision.paragraph),
      (art161AgencyPermitted.reading.source.provision.article.base,
        art161AgencyPermitted.reading.source.provision.paragraph),
      (art162EffectAttribution.reading.source.provision.article.base,
        art162EffectAttribution.reading.source.provision.paragraph),
      (art163AgencyKinds.reading.source.provision.article.base,
        art163AgencyKinds.reading.source.provision.paragraph),
      (art163AuthorityBasis.reading.source.provision.article.base,
        art163AuthorityBasis.reading.source.provision.paragraph),
      (art164BreachLiability.reading.source.provision.article.base,
        art164BreachLiability.reading.source.provision.paragraph),
      (art164JointLiability.reading.source.provision.article.base,
        art164JointLiability.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(161, "2"), (161, "1"), (162, "1"), (163, "1"), (163, "2"),
       (164, "1"), (164, "2")] := rfl

example :
    [art161PersonalPerformanceRequired.reading, art161AgencyPermitted.reading,
      art162EffectAttribution.reading, art163AgencyKinds.reading,
      art163AuthorityBasis.reading, art164BreachLiability.reading,
      art164JointLiability.reading].map
        (fun r => r.supporting.map
          (fun s => (s.source.provision.article.base, s.source.provision.paragraph))) =
      [[(161, "1")], [(161, "2")], [(161, "1")], [], [], [], []] := rfl

end CnLaw.Semantics.CivilCommercial.AgencyGeneralRules
