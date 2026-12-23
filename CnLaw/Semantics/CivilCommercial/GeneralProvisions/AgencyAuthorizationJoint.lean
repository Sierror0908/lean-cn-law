import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国民法典》第一百六十五至一百六十七条：委托授权形式、共同代理与违法代理连带责任

2020-05-28 通过、2021-01-01 施行的《中华人民共和国民法典》总则编
（`cn_03_001`，`corpus/civil_code_general.md`）第一百六十五至一百六十七条：
委托代理授权采用书面形式的，授权委托书应当载明代理人的姓名或者名称、代理事项、权限和期限，
并由被代理人签名或者盖章；数人为同一代理事项的代理人的，应当共同行使代理权，但是当事人另有约定的除外；
代理人知道或者应当知道代理事项违法仍然实施代理行为，或者被代理人知道或者应当知道代理人的代理行为违法
未作反对表示的，被代理人和代理人应当承担连带责任。

本模块只核上述条文明列的书面授权记载要件、共同代理行使义务的例外以及违法代理事项的连带责任成立要件；
授权是否采用书面形式、各项记载是否具备、当事人是否另有约定、知道或应当知道及是否反对等事实，
由外部证据或审理者核定。第168条自己代理、第169条转委托、第170条职务代理、第171条无权代理等另核，
本模块不重复建模。本模块不认定立法缺陷。
-/

namespace CnLaw.Semantics.CivilCommercial.AgencyAuthorizationJoint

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

/-! ## 一、第一百六十五条：书面授权委托书的记载事项与签章 -/

@[legal_model] structure WrittenAuthorizationFacts where
  /-- 委托代理授权采用书面形式。 -/
  writtenForm : FactStatus
  /-- 授权委托书载明代理人的姓名或者名称。 -/
  agentNameOrNameStated : FactStatus
  /-- 授权委托书载明代理事项。 -/
  mattersStated : FactStatus
  /-- 授权委托书载明权限。 -/
  scopeStated : FactStatus
  /-- 授权委托书载明期限。 -/
  durationStated : FactStatus
  /-- 由被代理人签名或者盖章。 -/
  signedOrSealed : FactStatus
  deriving DecidableEq, Repr

/-- 第一分量记录书面形式是否触发；第二分量记录书面授权的形式合规状态。
未采用书面形式时，第165条书面记载要求不触发，形式合规位为成立；采用书面形式时须五项具备。 -/
@[legal_model] def art165WrittenAuthorization :
    LegalModel (WrittenAuthorizationFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 165 "1"
       "委托代理授权采用书面形式的，授权委托书应当载明代理人的姓名或者名称、代理事项、权限和期限，并由被代理人签名或者盖章。"
     methods := [.literal]
     conclusion := "委托代理授权采用书面形式的，授权委托书应当载明代理人姓名或者名称、代理事项、权限和期限，并由被代理人签名或者盖章；未采用书面形式时，本条书面记载要求不触发。第一分量记录书面形式是否触发，第二分量记录形式合规状态。"
     scopeNote := "只核第一百六十五条书面授权的记载事项与签章；授权是否必须采用书面形式、授权是否真实有效、授权范围及越权后果由其他规范或事实核定。"
     externalFacts := ["授权是否采用书面形式，是否载明代理人姓名或者名称、代理事项、权限和期限，是否由被代理人签名或者盖章。"] },
   fun f =>
     let requiredItems :=
       FactStatus.all
         [f.agentNameOrNameStated, f.mattersStated, f.scopeStated,
          f.durationStated, f.signedOrSealed]
     (f.writtenForm, f.writtenForm.not.or requiredItems)⟩

theorem art165_written_authorization_exact (f : WrittenAuthorizationFacts) :
    art165WrittenAuthorization.expected f =
      (f.writtenForm,
        f.writtenForm.not.or
          (FactStatus.all
            [f.agentNameOrNameStated, f.mattersStated, f.scopeStated,
             f.durationStated, f.signedOrSealed])) := rfl

theorem art165_written_form_triggered_iff (f : WrittenAuthorizationFacts) :
    (art165WrittenAuthorization.expected f).1 = .established ↔
      f.writtenForm = .established := by
  simp [art165WrittenAuthorization]

theorem art165_written_form_triggered_negated_iff (f : WrittenAuthorizationFacts) :
    (art165WrittenAuthorization.expected f).1 = .negated ↔
      f.writtenForm = .negated := by
  simp [art165WrittenAuthorization]

theorem art165_written_compliance_iff (f : WrittenAuthorizationFacts) :
    (art165WrittenAuthorization.expected f).2 = .established ↔
      f.writtenForm = .negated ∨
        FactStatus.all
          [f.agentNameOrNameStated, f.mattersStated, f.scopeStated,
           f.durationStated, f.signedOrSealed] = .established := by
  unfold art165WrittenAuthorization
  simp [either_iff, not_established_iff]

theorem art165_written_compliance_negated_iff (f : WrittenAuthorizationFacts) :
    (art165WrittenAuthorization.expected f).2 = .negated ↔
      f.writtenForm = .established ∧
        FactStatus.all
          [f.agentNameOrNameStated, f.mattersStated, f.scopeStated,
           f.durationStated, f.signedOrSealed] = .negated := by
  unfold art165WrittenAuthorization
  simp [FactStatus.or_eq_negated_iff, not_negated_iff]

theorem art165_written_edges :
    (art165WrittenAuthorization.expected
      ⟨.negated, .negated, .negated, .negated, .negated, .negated⟩).2 = .established ∧
    (art165WrittenAuthorization.expected
      ⟨.established, .established, .established, .established, .established, .established⟩).2 = .established ∧
    (art165WrittenAuthorization.expected
      ⟨.established, .established, .established, .established, .established, .negated⟩).2 = .negated ∧
    (art165WrittenAuthorization.expected
      ⟨.established, .established, .established, .established, .undetermined, .established⟩).2 = .undetermined := by
  decide

/-! ## 二、第一百六十六条：数人共同代理与当事人另有约定 -/

@[legal_model] structure JointAgencyFacts where
  /-- 数人为同一代理事项的代理人。 -/
  multipleAgentsSameMatter : FactStatus
  /-- 当事人另有约定。 -/
  partiesAgreedOtherwise : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art166JointExerciseRequirement :
    LegalModel (JointAgencyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 166 "1"
       "数人为同一代理事项的代理人的，应当共同行使代理权，但是当事人另有约定的除外。"
     methods := [.literal]
     conclusion := "数人为同一代理事项的代理人的，应当共同行使代理权；当事人另有约定的除外。"
     scopeNote := "只核共同行使代理权义务的成立与例外；是否属于同一代理事项、是否另有约定及未共同行使的后果由外部事实或其他规范核定。"
     externalFacts := ["是否数人为同一代理事项的代理人，当事人是否另有约定。"] },
   fun f => f.multipleAgentsSameMatter.and f.partiesAgreedOtherwise.not⟩

theorem art166_joint_requirement_exact (f : JointAgencyFacts) :
    art166JointExerciseRequirement.expected f =
      f.multipleAgentsSameMatter.and f.partiesAgreedOtherwise.not := rfl

theorem art166_joint_requirement_iff (f : JointAgencyFacts) :
    art166JointExerciseRequirement.expected f = .established ↔
      f.multipleAgentsSameMatter = .established ∧
        f.partiesAgreedOtherwise = .negated := by
  simp [art166JointExerciseRequirement, FactStatus.and_eq_established_iff,
    not_established_iff]

theorem art166_joint_requirement_negated_iff (f : JointAgencyFacts) :
    art166JointExerciseRequirement.expected f = .negated ↔
      f.multipleAgentsSameMatter = .negated ∨
        f.partiesAgreedOtherwise = .established := by
  simp [art166JointExerciseRequirement, and_negated_iff, not_negated_iff]

theorem art166_joint_requirement_edges :
    art166JointExerciseRequirement.expected ⟨.established, .negated⟩ = .established ∧
    art166JointExerciseRequirement.expected ⟨.established, .established⟩ = .negated ∧
    art166JointExerciseRequirement.expected ⟨.negated, .negated⟩ = .negated ∧
    art166JointExerciseRequirement.expected ⟨.established, .undetermined⟩ = .undetermined ∧
    art166JointExerciseRequirement.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

/-! ## 三、第一百六十七条：代理事项违法与相对方知道或应当知道未反对的连带责任 -/

@[legal_model] structure UnlawfulAgencyFacts where
  /-- 代理人知道代理事项违法。 -/
  agentKnowsIllegalMatter : FactStatus
  /-- 代理人应当知道代理事项违法。 -/
  agentShouldKnowIllegalMatter : FactStatus
  /-- 代理人仍然实施代理行为。 -/
  agentStillPerforms : FactStatus
  /-- 被代理人知道代理人的代理行为违法。 -/
  principalKnowsIllegalAct : FactStatus
  /-- 被代理人应当知道代理人的代理行为违法。 -/
  principalShouldKnowIllegalAct : FactStatus
  /-- 被代理人未作反对表示。 -/
  principalFailsToObject : FactStatus
  deriving DecidableEq, Repr

/-- 两个分量分别记录被代理人与代理人的连带责任成立状态；两条路径任一成立即两者连带责任成立。 -/
@[legal_model] def art167JointLiability :
    LegalModel (UnlawfulAgencyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 167 "1"
       "代理人知道或者应当知道代理事项违法仍然实施代理行为，或者被代理人知道或者应当知道代理人的代理行为违法未作反对表示的，被代理人和代理人应当承担连带责任。"
     methods := [.literal]
     conclusion := "代理人知道或者应当知道代理事项违法仍然实施代理行为，或者被代理人知道或者应当知道代理人的代理行为违法未作反对表示的，被代理人和代理人承担连带责任；两个分量分别记录被代理人与代理人的连带责任状态，二者始终一致。"
     scopeNote := "只核第一百六十七条两类路径下的连带责任成立；代理事项是否违法、知道或者应当知道、是否反对表示及责任范围、内部份额与追偿由外部事实或审理者核定。"
     externalFacts := ["代理人是否知道或者应当知道代理事项违法且仍然实施，被代理人是否知道或者应当知道代理行为违法且未作反对表示。"] },
   fun f =>
     let agentPath :=
       (f.agentKnowsIllegalMatter.or f.agentShouldKnowIllegalMatter).and
         f.agentStillPerforms
     let principalPath :=
       (f.principalKnowsIllegalAct.or f.principalShouldKnowIllegalAct).and
         f.principalFailsToObject
     let joint := agentPath.or principalPath
     (joint, joint)⟩

theorem art167_joint_liability_exact (f : UnlawfulAgencyFacts) :
    art167JointLiability.expected f =
      (((f.agentKnowsIllegalMatter.or f.agentShouldKnowIllegalMatter).and
          f.agentStillPerforms).or
        ((f.principalKnowsIllegalAct.or f.principalShouldKnowIllegalAct).and
          f.principalFailsToObject),
       ((f.agentKnowsIllegalMatter.or f.agentShouldKnowIllegalMatter).and
          f.agentStillPerforms).or
        ((f.principalKnowsIllegalAct.or f.principalShouldKnowIllegalAct).and
          f.principalFailsToObject)) := rfl

theorem art167_joint_liability_components_equal (f : UnlawfulAgencyFacts) :
    (art167JointLiability.expected f).1 = (art167JointLiability.expected f).2 := rfl

theorem art167_joint_liability_iff (f : UnlawfulAgencyFacts) :
    ((art167JointLiability.expected f).1 = .established ↔
      ((f.agentKnowsIllegalMatter = .established ∨
          f.agentShouldKnowIllegalMatter = .established) ∧
        f.agentStillPerforms = .established) ∨
      ((f.principalKnowsIllegalAct = .established ∨
          f.principalShouldKnowIllegalAct = .established) ∧
        f.principalFailsToObject = .established)) ∧
    ((art167JointLiability.expected f).2 = .established ↔
      ((f.agentKnowsIllegalMatter = .established ∨
          f.agentShouldKnowIllegalMatter = .established) ∧
        f.agentStillPerforms = .established) ∨
      ((f.principalKnowsIllegalAct = .established ∨
          f.principalShouldKnowIllegalAct = .established) ∧
        f.principalFailsToObject = .established)) := by
  simp [art167JointLiability, either_iff, FactStatus.and_eq_established_iff]

theorem art167_joint_liability_negated_iff (f : UnlawfulAgencyFacts) :
    ((art167JointLiability.expected f).1 = .negated ↔
      ((f.agentKnowsIllegalMatter = .negated ∧
          f.agentShouldKnowIllegalMatter = .negated) ∨
        f.agentStillPerforms = .negated) ∧
      ((f.principalKnowsIllegalAct = .negated ∧
          f.principalShouldKnowIllegalAct = .negated) ∨
        f.principalFailsToObject = .negated)) ∧
    ((art167JointLiability.expected f).2 = .negated ↔
      ((f.agentKnowsIllegalMatter = .negated ∧
          f.agentShouldKnowIllegalMatter = .negated) ∨
        f.agentStillPerforms = .negated) ∧
      ((f.principalKnowsIllegalAct = .negated ∧
          f.principalShouldKnowIllegalAct = .negated) ∨
        f.principalFailsToObject = .negated)) := by
  simp [art167JointLiability, and_negated_iff,
    FactStatus.or_eq_negated_iff]

theorem art167_joint_liability_edges :
    (art167JointLiability.expected
      ⟨.established, .negated, .established, .negated, .negated, .negated⟩).1 = .established ∧
    (art167JointLiability.expected
      ⟨.negated, .negated, .negated, .established, .negated, .established⟩).2 = .established ∧
    (art167JointLiability.expected
      ⟨.undetermined, .negated, .established, .negated, .negated, .negated⟩).1 = .undetermined ∧
    (art167JointLiability.expected
      ⟨.negated, .negated, .negated, .negated, .negated, .negated⟩).2 = .negated := by
  decide

-- 逐模型核对主法源条号与款号，防止条文错位。
example :
    [(art165WrittenAuthorization.reading.source.provision.article.base,
        art165WrittenAuthorization.reading.source.provision.paragraph),
      (art166JointExerciseRequirement.reading.source.provision.article.base,
        art166JointExerciseRequirement.reading.source.provision.paragraph),
      (art167JointLiability.reading.source.provision.article.base,
        art167JointLiability.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(165, "1"), (166, "1"), (167, "1")] := rfl

end CnLaw.Semantics.CivilCommercial.AgencyAuthorizationJoint
