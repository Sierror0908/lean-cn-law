import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国民法典》第一百八十至一百八十二条：不可抗力、正当防卫与紧急避险

2020-05-28 通过、2021-01-01 施行的《中华人民共和国民法典》总则编
（`cn_03_001`，`corpus/civil_code_general.md`）第一百八十至一百八十二条：
因不可抗力不能履行民事义务的，不承担民事责任，法律另有规定的依照其规定；不可抗力是不能预见、
不能避免且不能克服的客观情况。因正当防卫造成损害的，不承担民事责任；正当防卫超过必要限度，
造成不应有的损害的，正当防卫人应当承担适当的民事责任。因紧急避险造成损害的，由引起险情发生的人
承担民事责任；危险由自然原因引起的，紧急避险人不承担民事责任，可以给予适当补偿；紧急避险采取
措施不当或者超过必要限度，造成不应有的损害的，紧急避险人应当承担适当的民事责任。

本模块只核上述条文明列的免责与责任成立要件；是否属于不可抗力、是否不能履行、是否正当防卫、
是否超过必要限度、危险来源、紧急避险措施是否适当及损害程度由外部事实或审理者核定。
本模块不认定立法缺陷。
-/

namespace CnLaw.Semantics.CivilCommercial.CivilCodeDefenses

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

@[legal_auxiliary "两项强三值合取否定的通用展开"]
private theorem all2_negated_iff (a b : FactStatus) :
    FactStatus.all [a, b] = .negated ↔
      a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "四项强三值合取否定的通用展开"]
private theorem all4_negated_iff (a b c d : FactStatus) :
    FactStatus.all [a, b, c, d] = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated ∨ d = .negated := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-! ## 一、第一百八十条：不可抗力与免责 -/

@[legal_model] structure ForceMajeureFacts where
  /-- 存在客观情况。 -/
  objectiveCircumstance : FactStatus
  /-- 不能预见。 -/
  unforeseeable : FactStatus
  /-- 不能避免。 -/
  unavoidable : FactStatus
  /-- 不能克服。 -/
  insurmountable : FactStatus
  /-- 因不可抗力不能履行民事义务。 -/
  cannotPerformCaused : FactStatus
  /-- 法律另有规定。 -/
  lawProvidesOtherwise : FactStatus
  deriving DecidableEq, Repr

/-- 第一分量记录不可抗力是否成立；第二分量记录不承担民事责任的免责结论。 -/
@[legal_model] def art180ForceMajeureExemption :
    LegalModel (ForceMajeureFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 180 "1"
       "因不可抗力不能履行民事义务的，不承担民事责任。法律另有规定的，依照其规定。"
     methods := [.literal]
     conclusion := "因不可抗力不能履行民事义务的，不承担民事责任；但法律另有规定的，依照其规定。不可抗力须同时具备客观情况、不能预见、不能避免且不能克服四项要素。"
     scopeNote := "第一分量记录四项不可抗力要素是否同时成立；第二分量记录免责是否成立，须不可抗力成立、因不可抗力不能履行且无法律另有规定。不能履行是否完全或部分、因果关系及法律另有规定的具体内容由外部核定。"
     supporting := [
       ⟨.inEdition ⟨"cn_03_001", "2021-01-01"⟩ 180 "2"
         "不可抗力是不能预见、不能避免且不能克服的客观情况。",
         .relatedProvision, "第二款界定不可抗力的三项特征及客观情况要求。"⟩]
     externalFacts := ["是否存在客观情况，是否不能预见、不能避免且不能克服，是否因不可抗力不能履行民事义务，法律是否另有规定。"] },
   fun f =>
     let forceMajeure :=
       FactStatus.all
         [f.objectiveCircumstance, f.unforeseeable, f.unavoidable,
          f.insurmountable]
     let exemption :=
       (forceMajeure.and f.cannotPerformCaused).and f.lawProvidesOtherwise.not
     (forceMajeure, exemption)⟩

theorem art180_force_majeure_exact (f : ForceMajeureFacts) :
    art180ForceMajeureExemption.expected f =
      (FactStatus.all
          [f.objectiveCircumstance, f.unforeseeable, f.unavoidable,
           f.insurmountable],
        ((FactStatus.all
          [f.objectiveCircumstance, f.unforeseeable, f.unavoidable,
           f.insurmountable]).and f.cannotPerformCaused).and
            f.lawProvidesOtherwise.not) := rfl

theorem art180_force_majeure_iff (f : ForceMajeureFacts) :
    (art180ForceMajeureExemption.expected f).1 = .established ↔
      f.objectiveCircumstance = .established ∧
        f.unforeseeable = .established ∧
        f.unavoidable = .established ∧
        f.insurmountable = .established := by
  unfold art180ForceMajeureExemption
  rw [FactStatus.all_eq_established_iff]
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
    forall_eq]

theorem art180_force_majeure_negated_iff (f : ForceMajeureFacts) :
    (art180ForceMajeureExemption.expected f).1 = .negated ↔
      f.objectiveCircumstance = .negated ∨ f.unforeseeable = .negated ∨
        f.unavoidable = .negated ∨ f.insurmountable = .negated := by
  simp [art180ForceMajeureExemption, all4_negated_iff]

theorem art180_exemption_iff (f : ForceMajeureFacts) :
    (art180ForceMajeureExemption.expected f).2 = .established ↔
      (f.objectiveCircumstance = .established ∧
        f.unforeseeable = .established ∧
        f.unavoidable = .established ∧
        f.insurmountable = .established) ∧
      f.cannotPerformCaused = .established ∧
      f.lawProvidesOtherwise = .negated := by
  unfold art180ForceMajeureExemption
  simp only [FactStatus.and_eq_established_iff, not_established_iff]
  rw [FactStatus.all_eq_established_iff]
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
    forall_eq] <;> grind

theorem art180_exemption_negated_iff (f : ForceMajeureFacts) :
    (art180ForceMajeureExemption.expected f).2 = .negated ↔
      f.objectiveCircumstance = .negated ∨ f.unforeseeable = .negated ∨
        f.unavoidable = .negated ∨ f.insurmountable = .negated ∨
        f.cannotPerformCaused = .negated ∨
        f.lawProvidesOtherwise = .established := by
  simp [art180ForceMajeureExemption, all4_negated_iff, and_negated_iff,
    not_negated_iff, or_assoc]

theorem art180_edges :
    (art180ForceMajeureExemption.expected
      ⟨.established, .established, .established, .established,
        .established, .negated⟩).1 = .established ∧
    (art180ForceMajeureExemption.expected
      ⟨.established, .established, .established, .established,
        .established, .negated⟩).2 = .established ∧
    (art180ForceMajeureExemption.expected
      ⟨.established, .established, .established, .established,
        .established, .established⟩).2 = .negated ∧
    (art180ForceMajeureExemption.expected
      ⟨.established, .established, .established, .undetermined,
        .established, .negated⟩).1 = .undetermined ∧
    (art180ForceMajeureExemption.expected
      ⟨.established, .established, .established, .established,
        .undetermined, .negated⟩).2 = .undetermined := by
  decide

/-! ## 二、第一百八十一条：正当防卫与过当责任 -/

@[legal_model] structure SelfDefenseFacts where
  /-- 正当防卫。 -/
  justifiedDefense : FactStatus
  /-- 造成损害。 -/
  causesDamage : FactStatus
  /-- 超过必要限度。 -/
  exceedsNecessaryLimit : FactStatus
  /-- 造成不应有的损害。 -/
  causesUndueDamage : FactStatus
  deriving DecidableEq, Repr

/-- 两个分量分别记录不承担民事责任与过当应当承担适当民事责任；两者互斥。 -/
@[legal_model] def art181SelfDefense :
    LegalModel (SelfDefenseFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 181 "1"
       "因正当防卫造成损害的，不承担民事责任。"
     methods := [.literal, .systematic]
     conclusion := "因正当防卫造成损害的，不承担民事责任；正当防卫超过必要限度，造成不应有的损害的，正当防卫人应当承担适当的民事责任。"
     scopeNote := "只核正当防卫造成损害时的不承担责任与超过必要限度且造成不应有损害时的适当责任成立；是否正当防卫、是否超过必要限度、损害程度及‘适当’责任幅度由外部事实或审理者核定。"
     supporting := [
       ⟨.inEdition ⟨"cn_03_001", "2021-01-01"⟩ 181 "2"
         "正当防卫超过必要的限度，造成不应有的损害的，正当防卫人应当承担适当的民事责任。",
         .relatedProvision, "第二款规定正当防卫过当造成不应有损害时的适当民事责任。"⟩]
     externalFacts := ["是否正当防卫，是否造成损害，是否超过必要限度，是否造成不应有的损害。"] },
   fun f =>
     let basis := f.justifiedDefense.and f.causesDamage
     let excess :=
       FactStatus.all [f.exceedsNecessaryLimit, f.causesUndueDamage]
     (basis.and excess.not, basis.and excess)⟩

theorem art181_self_defense_exact (f : SelfDefenseFacts) :
    art181SelfDefense.expected f =
      ((f.justifiedDefense.and f.causesDamage).and
          (FactStatus.all
            [f.exceedsNecessaryLimit, f.causesUndueDamage]).not,
        (f.justifiedDefense.and f.causesDamage).and
          (FactStatus.all
            [f.exceedsNecessaryLimit, f.causesUndueDamage])) := rfl

theorem art181_no_liability_iff (f : SelfDefenseFacts) :
    (art181SelfDefense.expected f).1 = .established ↔
      f.justifiedDefense = .established ∧
        f.causesDamage = .established ∧
        (f.exceedsNecessaryLimit = .negated ∨
          f.causesUndueDamage = .negated) := by
  simp [art181SelfDefense, FactStatus.and_eq_established_iff,
    not_established_iff, all2_negated_iff] <;> grind

theorem art181_excessive_liability_iff (f : SelfDefenseFacts) :
    (art181SelfDefense.expected f).2 = .established ↔
      f.justifiedDefense = .established ∧
        f.causesDamage = .established ∧
        f.exceedsNecessaryLimit = .established ∧
        f.causesUndueDamage = .established := by
  simp [art181SelfDefense, FactStatus.and_eq_established_iff,
    FactStatus.all_eq_established_iff] <;> grind

theorem art181_mutual_exclusion (f : SelfDefenseFacts) :
    (art181SelfDefense.expected f).1 = .established →
      (art181SelfDefense.expected f).2 ≠ .established := by
  intro h1 h2
  have h1' := (art181_no_liability_iff f).mp h1
  have h2' := (art181_excessive_liability_iff f).mp h2
  rcases h1' with ⟨_, _, hex⟩
  rcases h2' with ⟨_, _, hex2, hdue⟩
  rcases hex with hneg | hdueNeg
  · rw [hneg] at hex2; cases hex2
  · rw [hdueNeg] at hdue; cases hdue

theorem art181_edges :
    (art181SelfDefense.expected
      ⟨.established, .established, .negated, .negated⟩).1 = .established ∧
    (art181SelfDefense.expected
      ⟨.established, .established, .negated, .negated⟩).2 = .negated ∧
    (art181SelfDefense.expected
      ⟨.established, .established, .established, .established⟩).1 = .negated ∧
    (art181SelfDefense.expected
      ⟨.established, .established, .established, .established⟩).2 = .established ∧
    (art181SelfDefense.expected
      ⟨.established, .established, .undetermined, .established⟩).1 = .undetermined ∧
    (art181SelfDefense.expected
      ⟨.established, .established, .undetermined, .established⟩).2 = .undetermined := by
  decide

/-! ## 三、第一百八十二条：紧急避险的责任分配 -/

@[legal_model] structure NecessityLiabilityFacts where
  /-- 因紧急避险造成损害。 -/
  causesDamage : FactStatus
  /-- 危险由他人引起。 -/
  dangerCausedByPerson : FactStatus
  /-- 危险由自然原因引起。 -/
  dangerCausedByNaturalCause : FactStatus
  /-- 紧急避险采取措施不当。 -/
  measuresImproper : FactStatus
  /-- 紧急避险超过必要限度。 -/
  exceedsNecessaryLimit : FactStatus
  /-- 造成不应有的损害。 -/
  causesUndueDamage : FactStatus
  deriving DecidableEq, Repr

/-- 四个分量依次记录：引起险情发生的人的责任、紧急避险人的适当责任、
紧急避险人不承担责任、自然原因下可以给予适当补偿。 -/
@[legal_model] def art182NecessityLiability :
    LegalModel (NecessityLiabilityFacts → FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 182 "1"
       "因紧急避险造成损害的，由引起险情发生的人承担民事责任。"
     methods := [.literal, .systematic]
     conclusion := "因紧急避险造成损害的，由引起险情发生的人承担民事责任；危险由自然原因引起的，紧急避险人不承担民事责任，可以给予适当补偿；紧急避险采取措施不当或者超过必要限度，造成不应有的损害的，紧急避险人应当承担适当的民事责任。"
     scopeNote := "四个分量依次记录引起险情人的责任、紧急避险人的适当责任、紧急避险人不承担责任、自然原因下可以适当补偿；自然原因下不承担责任及补偿权限以不落入第三款适当责任为前提。危险来源、措施是否适当、是否超过必要限度、损害与补偿数额由外部事实或审理者核定。"
     externalFacts := ["是否因紧急避险造成损害，危险是否由他人引起或自然原因引起，紧急避险措施是否不当或超过必要限度，是否造成不应有的损害。"] },
   fun f =>
     let dangerCreatorLiability :=
       f.causesDamage.and f.dangerCausedByPerson
     let improperOrExceeded :=
       f.measuresImproper.or f.exceedsNecessaryLimit
     let necessityActorLiability :=
       (f.causesDamage.and improperOrExceeded).and f.causesUndueDamage
     let necessityActorNoLiability :=
       f.causesDamage.and necessityActorLiability.not
     let naturalCompensationPermitted :=
       (f.causesDamage.and f.dangerCausedByNaturalCause).and
         necessityActorLiability.not
     (dangerCreatorLiability, necessityActorLiability,
       necessityActorNoLiability, naturalCompensationPermitted)⟩

theorem art182_necessity_liability_exact (f : NecessityLiabilityFacts) :
    art182NecessityLiability.expected f =
      ((f.causesDamage.and f.dangerCausedByPerson),
        (f.causesDamage.and
          (f.measuresImproper.or f.exceedsNecessaryLimit)).and
            f.causesUndueDamage,
        f.causesDamage.and
          ((f.causesDamage.and
            (f.measuresImproper.or f.exceedsNecessaryLimit)).and
              f.causesUndueDamage).not,
        (f.causesDamage.and f.dangerCausedByNaturalCause).and
          ((f.causesDamage.and
            (f.measuresImproper.or f.exceedsNecessaryLimit)).and
              f.causesUndueDamage).not) := rfl

theorem art182_danger_creator_iff (f : NecessityLiabilityFacts) :
    (art182NecessityLiability.expected f).1 = .established ↔
      f.causesDamage = .established ∧
        f.dangerCausedByPerson = .established := by
  simp [art182NecessityLiability, FactStatus.and_eq_established_iff]

theorem art182_danger_creator_negated_iff (f : NecessityLiabilityFacts) :
    (art182NecessityLiability.expected f).1 = .negated ↔
      f.causesDamage = .negated ∨
        f.dangerCausedByPerson = .negated := by
  simp [art182NecessityLiability, and_negated_iff]

theorem art182_actor_liability_iff (f : NecessityLiabilityFacts) :
    (art182NecessityLiability.expected f).2.1 = .established ↔
      f.causesDamage = .established ∧
        (f.measuresImproper = .established ∨
          f.exceedsNecessaryLimit = .established) ∧
        f.causesUndueDamage = .established := by
  simp [art182NecessityLiability, FactStatus.and_eq_established_iff, either_iff] <;> grind

theorem art182_actor_no_liability_iff (f : NecessityLiabilityFacts)
    (hdamage : f.causesDamage = .established) :
    (art182NecessityLiability.expected f).2.2.1 = .established ↔
      (art182NecessityLiability.expected f).2.1 = .negated := by
  simp [art182NecessityLiability, hdamage, FactStatus.and_eq_established_iff,
    not_established_iff]

theorem art182_actor_no_liability_negated_iff (f : NecessityLiabilityFacts) :
    (art182NecessityLiability.expected f).2.2.1 = .negated ↔
      f.causesDamage = .negated ∨
        (art182NecessityLiability.expected f).2.1 = .established := by
  simp [art182NecessityLiability, and_negated_iff, not_negated_iff]

theorem art182_natural_compensation_iff (f : NecessityLiabilityFacts) :
    (art182NecessityLiability.expected f).2.2.2 = .established ↔
      f.causesDamage = .established ∧
        f.dangerCausedByNaturalCause = .established ∧
        (art182NecessityLiability.expected f).2.1 = .negated := by
  simp [art182NecessityLiability, FactStatus.and_eq_established_iff,
    not_established_iff] <;> grind

theorem art182_edges :
    (art182NecessityLiability.expected
      ⟨.established, .established, .negated, .negated, .negated, .negated⟩).1 = .established ∧
    (art182NecessityLiability.expected
      ⟨.established, .negated, .established, .negated, .negated, .negated⟩).2.2.1 = .established ∧
    (art182NecessityLiability.expected
      ⟨.established, .negated, .established, .negated, .negated, .negated⟩).2.2.2 = .established ∧
    (art182NecessityLiability.expected
      ⟨.established, .negated, .negated, .established, .negated, .established⟩).2.1 = .established ∧
    (art182NecessityLiability.expected
      ⟨.established, .negated, .negated, .established, .negated, .established⟩).2.2.1 = .negated ∧
    (art182NecessityLiability.expected
      ⟨.established, .negated, .negated, .undetermined, .negated, .established⟩).2.1 = .undetermined := by
  decide

-- 逐模型核对主法源条号与款号，防止条文错位。
example :
    [(art180ForceMajeureExemption.reading.source.provision.article.base,
        art180ForceMajeureExemption.reading.source.provision.paragraph),
      (art181SelfDefense.reading.source.provision.article.base,
        art181SelfDefense.reading.source.provision.paragraph),
      (art182NecessityLiability.reading.source.provision.article.base,
        art182NecessityLiability.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(180, "1"), (181, "1"), (182, "1")] := rfl

example :
    [art180ForceMajeureExemption.reading, art181SelfDefense.reading,
      art182NecessityLiability.reading].map
        (fun r => r.supporting.map
          (fun s => (s.source.provision.article.base, s.source.provision.paragraph))) =
      [[(180, "2")], [(181, "2")], []] := rfl

end CnLaw.Semantics.CivilCommercial.CivilCodeDefenses
