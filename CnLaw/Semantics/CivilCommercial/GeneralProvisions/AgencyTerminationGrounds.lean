import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国民法典》第一百七十三、一百七十五条：委托代理与法定代理的终止事由

2020-05-28 通过、2021-01-01 施行的《中华人民共和国民法典》总则编
（`cn_03_001`，`corpus/civil_code_general.md`）第一百七十三条、第一百七十五条：
委托代理因代理期限届满或者代理事务完成、被代理人取消委托或者代理人辞去委托、
代理人丧失民事行为能力、代理人或者被代理人死亡、作为代理人或者被代理人的法人、
非法人组织终止而终止；法定代理因被代理人取得或者恢复完全民事行为能力、
代理人丧失民事行为能力、代理人或者被代理人死亡、法律规定的其他情形而终止。

本模块只核上述两类代理终止事由是否发生；各类终止事由的具体事实认定、
被代理人死亡后代理行为是否有效（第174条）另由既有 `AgencyAfterDeath` 专题处理，
本模块不重复该具体效力判断；委托代理与法定代理的区分及其他后果由外部规范或审理者核定。
本模块不认定立法缺陷。
-/

namespace CnLaw.Semantics.CivilCommercial.AgencyTerminationGrounds

open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取成立的通用展开"]
private theorem either_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "列表三值析取的成立条件"]
private theorem anyStatus_established_iff (xs : List FactStatus) :
    ((xs.foldr FactStatus.or .negated) = .established) ↔
      ∃ x ∈ xs, x = .established := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
      rw [List.foldr, either_iff, ih]
      constructor
      · rintro (hy | ⟨x, hx, hx'⟩)
        · exact ⟨y, by simp, hy⟩
        · exact ⟨x, by simp [hx], hx'⟩
      · rintro ⟨x, hx, hx'⟩
        rcases List.mem_cons.mp hx with rfl | hxys
        · exact Or.inl hx'
        · exact Or.inr ⟨x, hxys, hx'⟩

@[legal_auxiliary "列表三值析取的否定条件"]
private theorem anyStatus_negated_iff (xs : List FactStatus) :
    ((xs.foldr FactStatus.or .negated) = .negated) ↔
      ∀ x ∈ xs, x = .negated := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
      rw [List.foldr, FactStatus.or_eq_negated_iff, ih]
      constructor
      · rintro ⟨hy, hall⟩ x hx
        rcases List.mem_cons.mp hx with rfl | hxys
        · exact hy
        · exact hall x hxys
      · intro hall
        exact ⟨hall y (by simp), fun x hx => hall x (by simp [hx])⟩

/-! ## 一、第一百七十三条：委托代理终止事由 -/

@[legal_model, legal_non_action] inductive EntrustedTerminationGround where
  | termExpiredOrCompleted
  | principalCancelsOrAgentResigns
  | agentLosesCapacity
  | partyDies
  | organizationTerminates
  deriving DecidableEq, Repr

@[legal_model] def art173Grounds : LegalModel (List EntrustedTerminationGround) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 173 "1"
       "有下列情形之一的，委托代理终止：（一）代理期限届满或者代理事务完成；（二）被代理人取消委托或者代理人辞去委托；（三）代理人丧失民事行为能力；（四）代理人或者被代理人死亡；（五）作为代理人或者被代理人的法人、非法人组织终止。"
     methods := [.literal]
     conclusion := "委托代理因以下五类事由之一终止：代理期限届满或者代理事务完成；被代理人取消委托或者代理人辞去委托；代理人丧失民事行为能力；代理人或者被代理人死亡；作为代理人或者被代理人的法人、非法人组织终止。"
     scopeNote := "只枚举第173条第一款列明的五类委托代理终止事由；各事由内部的具体事实认定、代理终止时间及第174条死亡后行为效力另由外部规范或既有专题核定。"
     externalFacts := ["是否出现第173条列明的五类委托代理终止事由之一。"] },
   [.termExpiredOrCompleted, .principalCancelsOrAgentResigns,
    .agentLosesCapacity, .partyDies, .organizationTerminates]⟩

@[legal_model] def art173GroundsMapping :
    LegalModel.EnumerationMapping art173Grounds :=
  { entries :=
      [("代理期限届满或者代理事务完成", [.termExpiredOrCompleted]),
       ("被代理人取消委托或者代理人辞去委托", [.principalCancelsOrAgentResigns]),
       ("代理人丧失民事行为能力", [.agentLosesCapacity]),
       ("代理人或者被代理人死亡", [.partyDies]),
       ("作为代理人或者被代理人的法人、非法人组织终止", [.organizationTerminates])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

theorem art173_grounds_exact (g : EntrustedTerminationGround) :
    g ∈ art173Grounds.expected ↔
      g = .termExpiredOrCompleted ∨ g = .principalCancelsOrAgentResigns ∨
        g = .agentLosesCapacity ∨ g = .partyDies ∨
        g = .organizationTerminates := by
  cases g <;> simp [art173Grounds]

@[legal_model] structure EntrustedTerminationFacts where
  /-- 代理期限届满。 -/
  termExpired : FactStatus
  /-- 代理事务完成。 -/
  affairsCompleted : FactStatus
  /-- 被代理人取消委托。 -/
  principalCancels : FactStatus
  /-- 代理人辞去委托。 -/
  agentResigns : FactStatus
  /-- 代理人丧失民事行为能力。 -/
  agentLosesCapacity : FactStatus
  /-- 代理人或者被代理人死亡。 -/
  partyDies : FactStatus
  /-- 作为代理人或者被代理人的法人、非法人组织终止。 -/
  organizationTerminates : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art173TerminationStatus :
    LegalModel (EntrustedTerminationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 173 "1"
       "有下列情形之一的，委托代理终止：（一）代理期限届满或者代理事务完成；（二）被代理人取消委托或者代理人辞去委托；（三）代理人丧失民事行为能力；（四）代理人或者被代理人死亡；（五）作为代理人或者被代理人的法人、非法人组织终止。"
     methods := [.literal]
     conclusion := "委托代理出现第173条列明的任一事由即终止；各事由内部选项任一成立即该事由成立，全部选项均否定时才不成立，存在待查且无成立项时保持待定。"
     scopeNote := "只核第173条委托代理终止事由是否成立；代理期限、事务完成、取消或辞去委托、丧失行为能力、死亡及组织终止的具体事实由外部核定，死亡后代理行为效力另见 AgencyAfterDeath。"
     externalFacts := ["代理期限是否届满，代理事务是否完成，被代理人是否取消委托，代理人是否辞去委托，代理人是否丧失民事行为能力，代理人或者被代理人是否死亡，组织是否终止。"] },
   fun f =>
     [f.termExpired, f.affairsCompleted, f.principalCancels, f.agentResigns,
       f.agentLosesCapacity, f.partyDies, f.organizationTerminates].foldr
       FactStatus.or .negated⟩

theorem art173_termination_exact (f : EntrustedTerminationFacts) :
    art173TerminationStatus.expected f =
      ([f.termExpired, f.affairsCompleted, f.principalCancels,
        f.agentResigns, f.agentLosesCapacity, f.partyDies,
        f.organizationTerminates].foldr FactStatus.or .negated) := rfl

theorem art173_termination_iff (f : EntrustedTerminationFacts) :
    art173TerminationStatus.expected f = .established ↔
      f.termExpired = .established ∨ f.affairsCompleted = .established ∨
        f.principalCancels = .established ∨ f.agentResigns = .established ∨
        f.agentLosesCapacity = .established ∨ f.partyDies = .established ∨
        f.organizationTerminates = .established := by
  unfold art173TerminationStatus
  rw [anyStatus_established_iff]
  simp [List.mem_cons, eq_comm]

theorem art173_termination_negated_iff (f : EntrustedTerminationFacts) :
    art173TerminationStatus.expected f = .negated ↔
      f.termExpired = .negated ∧ f.affairsCompleted = .negated ∧
        f.principalCancels = .negated ∧ f.agentResigns = .negated ∧
        f.agentLosesCapacity = .negated ∧ f.partyDies = .negated ∧
        f.organizationTerminates = .negated := by
  unfold art173TerminationStatus
  rw [anyStatus_negated_iff]
  simp [List.mem_cons]

theorem art173_edges :
    art173TerminationStatus.expected
      ⟨.established, .negated, .negated, .negated, .negated, .negated, .negated⟩ = .established ∧
    art173TerminationStatus.expected
      ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art173TerminationStatus.expected
      ⟨.undetermined, .negated, .negated, .negated, .negated, .negated, .negated⟩ = .undetermined := by
  decide

/-! ## 二、第一百七十五条：法定代理终止事由 -/

@[legal_model, legal_non_action] inductive StatutoryTerminationGround where
  | principalObtainsOrRestoresCapacity
  | agentLosesCapacity
  | partyDies
  | otherStatutoryCircumstance
  deriving DecidableEq, Repr

@[legal_model] def art175Grounds : LegalModel (List StatutoryTerminationGround) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 175 "1"
       "有下列情形之一的，法定代理终止：（一）被代理人取得或者恢复完全民事行为能力；（二）代理人丧失民事行为能力；（三）代理人或者被代理人死亡；（四）法律规定的其他情形。"
     methods := [.literal]
     conclusion := "法定代理因以下情形之一终止：被代理人取得或者恢复完全民事行为能力；代理人丧失民事行为能力；代理人或者被代理人死亡；法律规定的其他情形。"
     scopeNote := "只枚举第175条列明的四类法定代理终止事由；各项事实认定及‘法律规定的其他情形’的具体范围由外部规范或审理者核定。"
     externalFacts := ["是否出现第175条列明的法定代理终止事由之一。"] },
   [.principalObtainsOrRestoresCapacity, .agentLosesCapacity,
    .partyDies, .otherStatutoryCircumstance]⟩

@[legal_model] def art175GroundsMapping :
    LegalModel.EnumerationMapping art175Grounds :=
  { entries :=
      [("被代理人取得或者恢复完全民事行为能力",
        [.principalObtainsOrRestoresCapacity]),
       ("代理人丧失民事行为能力", [.agentLosesCapacity]),
       ("代理人或者被代理人死亡", [.partyDies]),
       ("法律规定的其他情形", [.otherStatutoryCircumstance])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

theorem art175_grounds_exact (g : StatutoryTerminationGround) :
    g ∈ art175Grounds.expected ↔
      g = .principalObtainsOrRestoresCapacity ∨
        g = .agentLosesCapacity ∨ g = .partyDies ∨
        g = .otherStatutoryCircumstance := by
  cases g <;> simp [art175Grounds]

@[legal_model] structure StatutoryTerminationFacts where
  /-- 被代理人取得或者恢复完全民事行为能力。 -/
  principalObtainsOrRestoresCapacity : FactStatus
  /-- 代理人丧失民事行为能力。 -/
  agentLosesCapacity : FactStatus
  /-- 代理人或者被代理人死亡。 -/
  partyDies : FactStatus
  /-- 法律规定的其他情形。 -/
  otherStatutoryCircumstance : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art175TerminationStatus :
    LegalModel (StatutoryTerminationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 175 "1"
       "有下列情形之一的，法定代理终止：（一）被代理人取得或者恢复完全民事行为能力；（二）代理人丧失民事行为能力；（三）代理人或者被代理人死亡；（四）法律规定的其他情形。"
     methods := [.literal]
     conclusion := "法定代理出现第175条列明的任一事由即终止；各事由任一成立即终止，全部否定时不终止，存在待查且无成立项时保持待定。"
     scopeNote := "只核第175条法定代理终止事由是否成立；无民事行为能力或者限制民事行为能力状态、行为能力恢复、死亡及法定其他情形的具体认定由外部核定。"
     externalFacts := ["被代理人是否取得或者恢复完全民事行为能力，代理人是否丧失民事行为能力，代理人或者被代理人是否死亡，是否存在法律规定的其他情形。"] },
   fun f =>
     [f.principalObtainsOrRestoresCapacity, f.agentLosesCapacity,
       f.partyDies, f.otherStatutoryCircumstance].foldr
       FactStatus.or .negated⟩

theorem art175_termination_exact (f : StatutoryTerminationFacts) :
    art175TerminationStatus.expected f =
      ([f.principalObtainsOrRestoresCapacity, f.agentLosesCapacity,
        f.partyDies, f.otherStatutoryCircumstance].foldr
        FactStatus.or .negated) := rfl

theorem art175_termination_iff (f : StatutoryTerminationFacts) :
    art175TerminationStatus.expected f = .established ↔
      f.principalObtainsOrRestoresCapacity = .established ∨
        f.agentLosesCapacity = .established ∨
        f.partyDies = .established ∨
        f.otherStatutoryCircumstance = .established := by
  unfold art175TerminationStatus
  rw [anyStatus_established_iff]
  simp [List.mem_cons, eq_comm]

theorem art175_termination_negated_iff (f : StatutoryTerminationFacts) :
    art175TerminationStatus.expected f = .negated ↔
      f.principalObtainsOrRestoresCapacity = .negated ∧
        f.agentLosesCapacity = .negated ∧
        f.partyDies = .negated ∧
        f.otherStatutoryCircumstance = .negated := by
  unfold art175TerminationStatus
  rw [anyStatus_negated_iff]
  simp [List.mem_cons]

theorem art175_edges :
    art175TerminationStatus.expected
      ⟨.established, .negated, .negated, .negated⟩ = .established ∧
    art175TerminationStatus.expected
      ⟨.negated, .negated, .negated, .negated⟩ = .negated ∧
    art175TerminationStatus.expected
      ⟨.undetermined, .negated, .negated, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号与款号，防止条文错位。
example :
    [(art173Grounds.reading.source.provision.article.base,
        art173Grounds.reading.source.provision.paragraph),
      (art173TerminationStatus.reading.source.provision.article.base,
        art173TerminationStatus.reading.source.provision.paragraph),
      (art175Grounds.reading.source.provision.article.base,
        art175Grounds.reading.source.provision.paragraph),
      (art175TerminationStatus.reading.source.provision.article.base,
        art175TerminationStatus.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(173, "1"), (173, "1"), (175, "1"), (175, "1")] := rfl

end CnLaw.Semantics.CivilCommercial.AgencyTerminationGrounds
