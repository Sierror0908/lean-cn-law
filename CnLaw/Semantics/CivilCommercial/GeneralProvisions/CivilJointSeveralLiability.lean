import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国民法典》第一百七十七、一百七十八条：按份责任与连带责任

2020-05-28 通过、2021-01-01 施行的《中华人民共和国民法典》总则编
（`cn_03_001`，`corpus/civil_code_general.md`）第一百七十七、一百七十八条：
二人以上依法承担按份责任，能够确定责任大小的，各自承担相应的责任；难以确定责任大小的，
平均承担责任。二人以上依法承担连带责任的，权利人有权请求部分或者全部连带责任人承担责任；
连带责任人的责任份额根据各自责任大小确定，难以确定责任大小的，平均承担责任；
实际承担责任超过自己责任份额的连带责任人，有权向其他连带责任人追偿；
连带责任由法律规定或者当事人约定。

本模块只核上述条文明列的按份与连带责任分配规则、请求部分或全部责任人承担及追偿权成立要件；
责任大小如何具体计算、责任份额比例、实际支付数额、追偿范围及多主体内部关系由外部事实或审理者核定。
本模块不认定立法缺陷。
-/

namespace CnLaw.Semantics.CivilCommercial.CivilJointSeveralLiability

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

/-! ## 一、第一百七十七条：按份责任的相应责任与平均责任 -/

@[legal_model] structure SeveralLiabilityFacts where
  /-- 二人以上依法承担按份责任。 -/
  severalLiabilityEstablished : FactStatus
  /-- 能够确定责任大小。 -/
  responsibilitySizeDeterminable : FactStatus
  deriving DecidableEq, Repr

/-- 第一分量记录各自承担相应责任的规则适用；第二分量记录难以确定责任大小时平均承担责任的规则适用。 -/
@[legal_model] def art177SeveralLiabilityAllocation :
    LegalModel (SeveralLiabilityFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 177 "1"
       "二人以上依法承担按份责任，能够确定责任大小的，各自承担相应的责任；难以确定责任大小的，平均承担责任。"
     methods := [.literal]
     conclusion := "二人以上依法承担按份责任的，能够确定责任大小的，各自承担相应的责任；难以确定责任大小的，平均承担责任。"
     scopeNote := "第一分量记录能够确定责任大小时各自承担相应责任的分配规则，第二分量记录难以确定责任大小时平均承担责任的分配规则；责任大小的具体计算与份额比例由外部事实或审理者核定。"
     externalFacts := ["二人以上是否依法承担按份责任，是否能够确定责任大小。"] },
   fun f =>
     let base := f.severalLiabilityEstablished
     (base.and f.responsibilitySizeDeterminable,
       base.and f.responsibilitySizeDeterminable.not)⟩

theorem art177_several_allocation_exact (f : SeveralLiabilityFacts) :
    art177SeveralLiabilityAllocation.expected f =
      (f.severalLiabilityEstablished.and f.responsibilitySizeDeterminable,
        f.severalLiabilityEstablished.and
          f.responsibilitySizeDeterminable.not) := rfl

theorem art177_proportional_rule_iff (f : SeveralLiabilityFacts) :
    (art177SeveralLiabilityAllocation.expected f).1 = .established ↔
      f.severalLiabilityEstablished = .established ∧
        f.responsibilitySizeDeterminable = .established := by
  simp [art177SeveralLiabilityAllocation, FactStatus.and_eq_established_iff]

theorem art177_proportional_rule_negated_iff (f : SeveralLiabilityFacts) :
    (art177SeveralLiabilityAllocation.expected f).1 = .negated ↔
      f.severalLiabilityEstablished = .negated ∨
        f.responsibilitySizeDeterminable = .negated := by
  simp [art177SeveralLiabilityAllocation, and_negated_iff]

theorem art177_equal_rule_iff (f : SeveralLiabilityFacts) :
    (art177SeveralLiabilityAllocation.expected f).2 = .established ↔
      f.severalLiabilityEstablished = .established ∧
        f.responsibilitySizeDeterminable = .negated := by
  simp [art177SeveralLiabilityAllocation, FactStatus.and_eq_established_iff,
    not_established_iff]

theorem art177_equal_rule_negated_iff (f : SeveralLiabilityFacts) :
    (art177SeveralLiabilityAllocation.expected f).2 = .negated ↔
      f.severalLiabilityEstablished = .negated ∨
        f.responsibilitySizeDeterminable = .established := by
  simp [art177SeveralLiabilityAllocation, and_negated_iff, not_negated_iff]

theorem art177_rules_complementary (f : SeveralLiabilityFacts)
    (hbase : f.severalLiabilityEstablished = .established) :
    (art177SeveralLiabilityAllocation.expected f).1 =
      (art177SeveralLiabilityAllocation.expected f).2.not := by
  rcases f with ⟨base, size⟩
  dsimp at hbase
  unfold art177SeveralLiabilityAllocation
  dsimp only
  rw [hbase]
  cases size <;> rfl

theorem art177_edges :
    (art177SeveralLiabilityAllocation.expected
      ⟨.established, .established⟩).1 = .established ∧
    (art177SeveralLiabilityAllocation.expected
      ⟨.established, .established⟩).2 = .negated ∧
    (art177SeveralLiabilityAllocation.expected
      ⟨.established, .negated⟩).1 = .negated ∧
    (art177SeveralLiabilityAllocation.expected
      ⟨.established, .negated⟩).2 = .established ∧
    (art177SeveralLiabilityAllocation.expected
      ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art177SeveralLiabilityAllocation.expected
      ⟨.established, .undetermined⟩).2 = .undetermined ∧
    (art177SeveralLiabilityAllocation.expected
      ⟨.negated, .established⟩).1 = .negated ∧
    (art177SeveralLiabilityAllocation.expected
      ⟨.negated, .established⟩).2 = .negated := by
  decide

/-! ## 二、第一百七十八条：连带责任的依据、请求部分或全部承担、责任份额与追偿 -/

@[legal_model] structure JointLiabilityBasisFacts where
  multiplePersons : FactStatus
  /-- 法律规定承担连带责任。 -/
  lawProvidesJointLiability : FactStatus
  /-- 当事人约定承担连带责任。 -/
  partiesAgreeJointLiability : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art178JointLiabilityBasis :
    LegalModel (JointLiabilityBasisFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 178 "3"
       "连带责任，由法律规定或者当事人约定。"
     methods := [.literal]
     conclusion := "连带责任由法律规定或者当事人约定；二人以上依法承担连带责任时，须有法律规定或者当事人约定之一。"
     scopeNote := "只核连带责任依据是否由法律规定或当事人约定，并保留二人以上主体前提；法律规定或约定的具体内容及主体范围由外部核定。"
     supporting := [
       ⟨.inEdition ⟨"cn_03_001", "2021-01-01"⟩ 178 "1"
         "二人以上依法承担连带责任的，权利人有权请求部分或者全部连带责任人承担责任。",
         .relatedProvision, "第一款规定连带责任的权利人请求规则并体现二人以上责任主体前提。"⟩]
     externalFacts := ["是否二人以上，是否由法律规定承担连带责任，当事人是否约定承担连带责任。"] },
   fun f =>
     f.multiplePersons.and
       (f.lawProvidesJointLiability.or f.partiesAgreeJointLiability)⟩

theorem art178_joint_basis_exact (f : JointLiabilityBasisFacts) :
    art178JointLiabilityBasis.expected f =
      f.multiplePersons.and
        (f.lawProvidesJointLiability.or f.partiesAgreeJointLiability) := rfl

theorem art178_joint_basis_iff (f : JointLiabilityBasisFacts) :
    art178JointLiabilityBasis.expected f = .established ↔
      f.multiplePersons = .established ∧
        (f.lawProvidesJointLiability = .established ∨
          f.partiesAgreeJointLiability = .established) := by
  simp [art178JointLiabilityBasis, FactStatus.and_eq_established_iff, either_iff]

theorem art178_joint_basis_negated_iff (f : JointLiabilityBasisFacts) :
    art178JointLiabilityBasis.expected f = .negated ↔
      f.multiplePersons = .negated ∨
        (f.lawProvidesJointLiability = .negated ∧
          f.partiesAgreeJointLiability = .negated) := by
  simp [art178JointLiabilityBasis, and_negated_iff,
    FactStatus.or_eq_negated_iff]

theorem art178_joint_basis_edges :
    art178JointLiabilityBasis.expected ⟨.established, .established, .negated⟩ = .established ∧
    art178JointLiabilityBasis.expected ⟨.established, .negated, .established⟩ = .established ∧
    art178JointLiabilityBasis.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art178JointLiabilityBasis.expected ⟨.negated, .established, .negated⟩ = .negated ∧
    art178JointLiabilityBasis.expected ⟨.established, .undetermined, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure JointLiabilityEffectFacts where
  /-- 连带责任成立。 -/
  jointLiabilityEstablished : FactStatus
  /-- 能够确定各自责任大小。 -/
  responsibilitySizeDeterminable : FactStatus
  /-- 实际承担责任超过自己责任份额。 -/
  actualPaymentExceedsShare : FactStatus
  deriving DecidableEq, Repr

/-- 四个分量依次记录：权利人可请求部分或全部责任人承担、按责任大小确定份额规则、
平均承担份额规则、超额承担后的追偿权。 -/
@[legal_model] def art178JointLiabilityEffects :
    LegalModel (JointLiabilityEffectFacts → FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 178 "1"
       "二人以上依法承担连带责任的，权利人有权请求部分或者全部连带责任人承担责任。"
     methods := [.literal, .systematic]
     conclusion := "二人以上依法承担连带责任的，权利人有权请求部分或者全部连带责任人承担责任；责任份额根据各自责任大小确定，难以确定责任大小的平均承担责任；实际承担责任超过自己责任份额的，有权向其他连带责任人追偿。"
     scopeNote := "四个分量依次记录权利人请求部分或全部责任人承担、按责任大小确定份额规则、平均承担份额规则和超额承担后的追偿权；份额比例、实际支付数额及追偿范围由外部事实或审理者核定。"
     supporting := [
       ⟨.inEdition ⟨"cn_03_001", "2021-01-01"⟩ 178 "2"
         "连带责任人的责任份额根据各自责任大小确定；难以确定责任大小的，平均承担责任。实际承担责任超过自己责任份额的连带责任人，有权向其他连带责任人追偿。",
         .relatedProvision, "第二款规定责任份额确定、难以确定时平均承担及超额承担后的追偿权。"⟩]
     externalFacts := ["连带责任是否成立，是否能够确定责任大小，实际承担责任是否超过自己责任份额。"] },
   fun f =>
     let joint := f.jointLiabilityEstablished
     let claimPartOrAll := joint
     let shareBySize := joint.and f.responsibilitySizeDeterminable
     let equalShare := joint.and f.responsibilitySizeDeterminable.not
     let recourse := joint.and f.actualPaymentExceedsShare
     (claimPartOrAll, shareBySize, equalShare, recourse)⟩

theorem art178_joint_effects_exact (f : JointLiabilityEffectFacts) :
    art178JointLiabilityEffects.expected f =
      (f.jointLiabilityEstablished,
        f.jointLiabilityEstablished.and f.responsibilitySizeDeterminable,
        f.jointLiabilityEstablished.and
          f.responsibilitySizeDeterminable.not,
        f.jointLiabilityEstablished.and f.actualPaymentExceedsShare) := rfl

theorem art178_claim_part_or_all_iff (f : JointLiabilityEffectFacts) :
    (art178JointLiabilityEffects.expected f).1 = .established ↔
      f.jointLiabilityEstablished = .established := by
  simp [art178JointLiabilityEffects]

theorem art178_claim_part_or_all_negated_iff (f : JointLiabilityEffectFacts) :
    (art178JointLiabilityEffects.expected f).1 = .negated ↔
      f.jointLiabilityEstablished = .negated := by
  simp [art178JointLiabilityEffects]

theorem art178_share_by_size_iff (f : JointLiabilityEffectFacts) :
    (art178JointLiabilityEffects.expected f).2.1 = .established ↔
      f.jointLiabilityEstablished = .established ∧
        f.responsibilitySizeDeterminable = .established := by
  simp [art178JointLiabilityEffects, FactStatus.and_eq_established_iff]

theorem art178_equal_share_iff (f : JointLiabilityEffectFacts) :
    (art178JointLiabilityEffects.expected f).2.2.1 = .established ↔
      f.jointLiabilityEstablished = .established ∧
        f.responsibilitySizeDeterminable = .negated := by
  simp [art178JointLiabilityEffects, FactStatus.and_eq_established_iff,
    not_established_iff]

theorem art178_recourse_iff (f : JointLiabilityEffectFacts) :
    (art178JointLiabilityEffects.expected f).2.2.2 = .established ↔
      f.jointLiabilityEstablished = .established ∧
        f.actualPaymentExceedsShare = .established := by
  simp [art178JointLiabilityEffects, FactStatus.and_eq_established_iff]

theorem art178_recourse_negated_iff (f : JointLiabilityEffectFacts) :
    (art178JointLiabilityEffects.expected f).2.2.2 = .negated ↔
      f.jointLiabilityEstablished = .negated ∨
        f.actualPaymentExceedsShare = .negated := by
  simp [art178JointLiabilityEffects, and_negated_iff]

theorem art178_edges :
    (art178JointLiabilityEffects.expected
      ⟨.established, .established, .established⟩).1 = .established ∧
    (art178JointLiabilityEffects.expected
      ⟨.established, .established, .established⟩).2.1 = .established ∧
    (art178JointLiabilityEffects.expected
      ⟨.established, .negated, .negated⟩).2.2.1 = .established ∧
    (art178JointLiabilityEffects.expected
      ⟨.established, .undetermined, .established⟩).2.2.1 = .undetermined ∧
    (art178JointLiabilityEffects.expected
      ⟨.established, .established, .established⟩).2.2.2 = .established ∧
    (art178JointLiabilityEffects.expected
      ⟨.established, .established, .negated⟩).2.2.2 = .negated ∧
    (art178JointLiabilityEffects.expected
      ⟨.negated, .established, .established⟩).2.2.2 = .negated := by
  decide

-- 逐模型核对主法源条号与款号，防止条文错位。
example :
    [(art177SeveralLiabilityAllocation.reading.source.provision.article.base,
        art177SeveralLiabilityAllocation.reading.source.provision.paragraph),
      (art178JointLiabilityBasis.reading.source.provision.article.base,
        art178JointLiabilityBasis.reading.source.provision.paragraph),
      (art178JointLiabilityEffects.reading.source.provision.article.base,
        art178JointLiabilityEffects.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(177, "1"), (178, "3"), (178, "1")] := rfl

example :
    [art177SeveralLiabilityAllocation.reading, art178JointLiabilityBasis.reading,
      art178JointLiabilityEffects.reading].map
        (fun r => r.supporting.map
          (fun s => (s.source.provision.article.base, s.source.provision.paragraph))) =
      [[], [(178, "1")], [(178, "2")]] := rfl

end CnLaw.Semantics.CivilCommercial.CivilJointSeveralLiability
