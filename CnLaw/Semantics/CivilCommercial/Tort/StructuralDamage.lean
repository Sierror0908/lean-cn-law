import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 建筑物倒塌、塌陷与物件脱落、坠落致害

《中华人民共和国民法典》侵权责任编第十章第1252、1253条（2020年5月28日通过，
2021年1月1日施行）。一次判断固定同一设施、致害事件和损害，分别核对对外责任与赔偿后的追偿。
举证输入表示审查结果。审查后未能证明为否，审查尚未完成为待核。
各项否定只排除本条相应路径。第1254条的适用及与本专题的关系另核。
-/

namespace CnLaw.Semantics.CivilCommercial.Tort.StructuralDamage

open CnLaw CnLaw.Organization

/-! ## 第1252条　倒塌、塌陷致害的两种归责依据 -/

@[legal_model] structure Collapse where
  /-- 涉案物属于建筑物、构筑物或者其他设施。 -/
  coveredStructure : FactStatus
  /-- 该设施倒塌造成他人本次损害。 -/
  collapseHarm : FactStatus
  /-- 该设施塌陷造成他人本次损害。 -/
  subsidenceHarm : FactStatus
  deriving DecidableEq, Repr

/-- 最后一项输入是建设单位与施工单位对不存在质量缺陷的举证结果。 -/
@[legal_model] def art1252Joint : LegalModel (Collapse → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 1252 "1"
       "建筑物、构筑物或者其他设施倒塌、塌陷造成他人损害的，由建设单位与施工单位承担连带责任，但是建设单位与施工单位能够证明不存在质量缺陷的除外。建设单位、施工单位赔偿后，有其他责任人的，有权向其他责任人追偿。"
     methods := [.literal]
     conclusion := "建筑物、构筑物或其他设施倒塌或塌陷致害，建设单位与施工单位承担连带责任，但能够证明不存在质量缺陷的除外。"
     scopeNote := "对涉案建设单位与施工单位的连带责任作一次判断。未能证明不存在质量缺陷，不等于已证明存在质量缺陷。"
     externalFacts := ["设施范围及相应事件与损害的因果关系", "建设单位与施工单位就不存在质量缺陷的举证结果"] },
   fun f noDefectProved =>
     let harm : FactStatus := f.collapseHarm.or f.subsidenceHarm
     f.coveredStructure.and (harm.and noDefectProved.not)⟩

theorem joint_iff (f : Collapse) (proof : FactStatus) :
    art1252Joint.expected f proof = .established ↔
      f.coveredStructure = .established ∧
      (f.collapseHarm = .established ∨ f.subsidenceHarm = .established) ∧
      proof = .negated := by
  simp only [art1252Joint, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem joint_negated_iff (f : Collapse) (proof : FactStatus) :
    art1252Joint.expected f proof = .negated ↔
      f.coveredStructure = .negated ∨
      (f.collapseHarm = .negated ∧ f.subsidenceHarm = .negated) ∨
      proof = .established := by
  simp only [art1252Joint, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

/-- 每次只审查一名所有人、管理人、使用人或第三人，两项原因均指向此人和相应的同一次事件。 -/
@[legal_model] def art1252Cause :
    LegalModel (Collapse → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 1252 "2"
       "因所有人、管理人、使用人或者第三人的原因，建筑物、构筑物或者其他设施倒塌、塌陷造成他人损害的，由所有人、管理人、使用人或者第三人承担侵权责任。"
     methods := [.literal]
     conclusion := "因该所有人、管理人、使用人或第三人的原因发生倒塌或塌陷并致害，由该人承担侵权责任。"
     scopeNote := "分别核对该人引起的事件与致害事件是否一致。本款没有把第一款的举证结果列为条件。两款关系及责任份额另核。"
     externalFacts := ["设施范围及各事件与损害的因果关系", "同一被审查人与相应倒塌、塌陷事件的因果关系"] },
   fun f causedCollapse causedSubsidence =>
     let collapse : FactStatus := causedCollapse.and f.collapseHarm
     let subsidence : FactStatus := causedSubsidence.and f.subsidenceHarm
     f.coveredStructure.and (collapse.or subsidence)⟩

theorem cause_iff (f : Collapse) (c s : FactStatus) :
    art1252Cause.expected f c s = .established ↔
      f.coveredStructure = .established ∧
      ((c = .established ∧ f.collapseHarm = .established) ∨
       (s = .established ∧ f.subsidenceHarm = .established)) := by
  simp only [art1252Cause, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem cause_negated_iff (f : Collapse) (c s : FactStatus) :
    art1252Cause.expected f c s = .negated ↔
      f.coveredStructure = .negated ∨
      ((c = .negated ∨ f.collapseHarm = .negated) ∧
       (s = .negated ∨ f.subsidenceHarm = .negated)) := by
  simp only [art1252Cause, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

/-- 若只有倒塌致害，仅引起塌陷的人不因此承担本款责任，反向亦然。 -/
theorem event_match (c s : FactStatus) :
    art1252Cause.expected ⟨.established, .established, .negated⟩ c s = c ∧
    art1252Cause.expected ⟨.established, .negated, .established⟩ c s = s := by
  cases c <;> cases s <;> decide

/-- 确认倒塌致害时，第一款的无质量缺陷举证与第二款的原因各自决定相应结果。 -/
theorem separate_grounds (proof cause : FactStatus) :
    let f : Collapse := ⟨.established, .established, .negated⟩
    (art1252Joint.expected f proof, art1252Cause.expected f cause .undetermined) =
      (proof.not, cause) := by
  cases proof <;> cases cause <;> decide

/-! ## 第1253条　脱落、坠落致害与本人的无过错举证 -/

@[legal_model] structure Keeper where
  owner : FactStatus
  manager : FactStatus
  user : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure FallingObject where
  /-- 建筑物、构筑物、其他设施或者其搁置物、悬挂物。 -/
  coveredObject : FactStatus
  /-- 该物脱落造成他人本次损害。 -/
  detachmentHarm : FactStatus
  /-- 该物坠落造成他人本次损害。 -/
  fallHarm : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1253Liability :
    LegalModel (FallingObject → Keeper → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 1253 "1"
       "建筑物、构筑物或者其他设施及其搁置物、悬挂物发生脱落、坠落造成他人损害，所有人、管理人或者使用人不能证明自己没有过错的，应当承担侵权责任。所有人、管理人或者使用人赔偿后，有其他责任人的，有权向其他责任人追偿。"
     methods := [.literal]
     conclusion := "法定物件脱落或坠落致害，不能证明自己没有过错的所有人、管理人或使用人承担侵权责任。"
     scopeNote := "三种身份和无过错举证均针对同一人。其他人的举证结果不代入，未据此确定多人之间的责任形式。"
     externalFacts := ["物件范围、各事件与损害的因果关系", "被审查人的身份及其无过错举证结果"] },
   fun f k noFaultProved =>
     let harm : FactStatus := f.detachmentHarm.or f.fallHarm
     let role : FactStatus := k.owner.or (k.manager.or k.user)
     f.coveredObject.and (harm.and (role.and noFaultProved.not))⟩

theorem liability_iff (f : FallingObject) (k : Keeper) (proof : FactStatus) :
    art1253Liability.expected f k proof = .established ↔
      f.coveredObject = .established ∧
      (f.detachmentHarm = .established ∨ f.fallHarm = .established) ∧
      (k.owner = .established ∨ k.manager = .established ∨ k.user = .established) ∧
      proof = .negated := by
  simp only [art1253Liability, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem liability_negated_iff (f : FallingObject) (k : Keeper) (proof : FactStatus) :
    art1253Liability.expected f k proof = .negated ↔
      f.coveredObject = .negated ∨
      (f.detachmentHarm = .negated ∧ f.fallHarm = .negated) ∨
      (k.owner = .negated ∧ k.manager = .negated ∧ k.user = .negated) ∨
      proof = .established := by
  simp only [art1253Liability, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

/-- 管理人身份已明即足够。脱落致害已明，坠落与另两项身份待核不改变举证的作用。 -/
theorem manager_proof (proof : FactStatus) :
    art1253Liability.expected ⟨.established, .established, .undetermined⟩
      ⟨.undetermined, .established, .undetermined⟩ proof = proof.not := by
  cases proof <;> decide

/-! ## 赔偿后向其他责任人追偿

两条各自的追偿规定单独审查。赔付指本次追偿人就相应条款的同一损害实际履行赔偿，
仅收到索赔、判决尚未履行、其他主体为自己赔付或清偿其他损害均不计入。
对方是否为该损害的其他责任人另行查明。模型不从赔付反推前句责任或举证结果。
-/

@[legal_model] structure Recourse where
  paidForThisHarm : FactStatus
  /-- 被追偿人是对该损害负有责任的另一人。 -/
  otherResponsible : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1252Recourse :
    LegalModel (Recourse → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 1252 "1"
       "建筑物、构筑物或者其他设施倒塌、塌陷造成他人损害的，由建设单位与施工单位承担连带责任，但是建设单位与施工单位能够证明不存在质量缺陷的除外。建设单位、施工单位赔偿后，有其他责任人的，有权向其他责任人追偿。"
     methods := [.literal]
     conclusion := "建设单位或施工单位就本款损害赔偿后，有其他责任人的，有权向该其他责任人追偿。"
     scopeNote := "逐一核对已赔偿的单位与被追偿人。以第一款所指赔偿为限。"
     assumptions := ["将第二句中的建设单位、施工单位分别作为追偿主体，不要求两家均已付款。"]
     externalFacts := ["追偿人是否为涉案建设单位或施工单位", "本次赔偿的履行及被追偿人的责任"] },
   fun f developer contractor =>
     let role : FactStatus := developer.or contractor
     role.and (f.paidForThisHarm.and f.otherResponsible)⟩

theorem unit_recourse_iff (f : Recourse) (d c : FactStatus) :
    art1252Recourse.expected f d c = .established ↔
      (d = .established ∨ c = .established) ∧
      f.paidForThisHarm = .established ∧ f.otherResponsible = .established := by
  simp only [art1252Recourse, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem unit_recourse_negated_iff (f : Recourse) (d c : FactStatus) :
    art1252Recourse.expected f d c = .negated ↔
      (d = .negated ∧ c = .negated) ∨
      f.paidForThisHarm = .negated ∨ f.otherResponsible = .negated := by
  simp only [art1252Recourse, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

@[legal_model] def art1253Recourse : LegalModel (Recourse → Keeper → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 1253 "1"
       "建筑物、构筑物或者其他设施及其搁置物、悬挂物发生脱落、坠落造成他人损害，所有人、管理人或者使用人不能证明自己没有过错的，应当承担侵权责任。所有人、管理人或者使用人赔偿后，有其他责任人的，有权向其他责任人追偿。"
     methods := [.literal]
     conclusion := "所有人、管理人或者使用人就本条损害赔偿后，有其他责任人的，有权向该其他责任人追偿。"
     scopeNote := "追偿人与实际赔偿人须为同一人。对每个拟追偿对象分别核对。"
     externalFacts := ["追偿人的三种身份", "本次赔偿的履行及被追偿人的责任"] },
   fun f k =>
     let role : FactStatus := k.owner.or (k.manager.or k.user)
     role.and (f.paidForThisHarm.and f.otherResponsible)⟩

theorem keeper_recourse_iff (f : Recourse) (k : Keeper) :
    art1253Recourse.expected f k = .established ↔
      (k.owner = .established ∨ k.manager = .established ∨ k.user = .established) ∧
      f.paidForThisHarm = .established ∧ f.otherResponsible = .established := by
  simp only [art1253Recourse, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem keeper_recourse_negated_iff (f : Recourse) (k : Keeper) :
    art1253Recourse.expected f k = .negated ↔
      (k.owner = .negated ∧ k.manager = .negated ∧ k.user = .negated) ∨
      f.paidForThisHarm = .negated ∨ f.otherResponsible = .negated := by
  simp only [art1253Recourse, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

/-- 确认追偿主体后，已赔偿且有其他责任人才可追偿，缺少任一条件均不能被另一项补足。 -/
theorem payment_boundary (paid other : FactStatus) :
    let f : Recourse := ⟨paid, other⟩
    art1252Recourse.expected f .established .negated = paid.and other ∧
    art1252Recourse.expected f .negated .established = paid.and other ∧
    art1253Recourse.expected f ⟨.negated, .negated, .established⟩ = paid.and other := by
  cases paid <;> cases other <;> decide

/-- 既有责任但尚未赔偿、主体不符以及条件待核。 -/
theorem claim_examples :
    art1252Joint.expected ⟨.established, .negated, .established⟩ .negated = .established ∧
    art1252Recourse.expected ⟨.negated, .established⟩ .negated .established = .negated ∧
    art1253Liability.expected ⟨.established, .negated, .established⟩
      ⟨.negated, .negated, .established⟩ .undetermined = .undetermined ∧
    art1253Recourse.expected ⟨.established, .established⟩
      ⟨.negated, .negated, .negated⟩ = .negated ∧
    art1253Recourse.expected ⟨.established, .undetermined⟩
      ⟨.established, .negated, .negated⟩ = .undetermined := by
  decide

example :
    [art1252Joint.reading, art1252Cause.reading, art1253Liability.reading,
     art1252Recourse.reading, art1253Recourse.reading].map
      (fun r => (r.source.provision.article.base, r.source.provision.paragraph)) =
      [(1252, "1"), (1252, "2"), (1253, "1"), (1252, "1"), (1253, "1")] := rfl

end CnLaw.Semantics.CivilCommercial.Tort.StructuralDamage
