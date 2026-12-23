import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二十一条：紧急避险的成立、过当与特定责任人员排除

2023 年修正、2024-03-01 施行的现行《中华人民共和国刑法》总则文本
（`cn_08_001`，`corpus/criminal_law_general.md`）第二十一条：
为避免正在发生的危险，不得已采取紧急避险造成损害的，不负刑事责任；
超过必要限度造成不应有的损害的，应当负刑事责任，但是应当减轻或者免除处罚；
职务上、业务上负有特定责任的人，不适用第一款中关于避免本人危险的规定。

本模块只核第二十一条明列的危险状态、不得已、损害、必要限度、不应有损害、
特定责任人员与本人危险排除；危险来源、保护利益衡量、不得已与必要限度的具体判断、
“职务上、业务上负有特定责任的人”的范围及个案裁量由外部事实或法学解释核定。
本模块不认定立法缺陷。
-/

namespace CnLaw.Semantics.CriminalNecessity

open CnLaw CnLaw.Organization

@[legal_model] structure NecessityFacts where
  /-- 为使国家、公共利益、本人或者他人的人身、财产和其他权利免受危险。 -/
  lawfulInterest : FactStatus
  /-- 危险正在发生。 -/
  ongoingDanger : FactStatus
  /-- 不得已采取避险行为。 -/
  unavoidable : FactStatus
  /-- 避险行为造成损害。 -/
  causesDamage : FactStatus
  /-- 超过必要限度。 -/
  beyondNecessaryLimit : FactStatus
  /-- 造成不应有的损害。 -/
  causesUndueDamage : FactStatus
  /-- 行为人属于职务上、业务上负有特定责任的人。 -/
  specialDuty : FactStatus
  /-- 避险是为了避免本人危险。 -/
  avoidingOwnDanger : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "紧急避险基本要素的合取组合，条件由主法源解释绑定"]
private def baseElements (f : NecessityFacts) : FactStatus :=
  f.lawfulInterest.and (f.ongoingDanger.and (f.unavoidable.and f.causesDamage))

@[legal_auxiliary "超过必要限度与造成不应有损害的合取组合"]
private def excessElements (f : NecessityFacts) : FactStatus :=
  f.beyondNecessaryLimit.and f.causesUndueDamage

@[legal_auxiliary "特定责任人员为避免本人危险的排除组合"]
private def specialDutyBar (f : NecessityFacts) : FactStatus :=
  f.specialDuty.and f.avoidingOwnDanger

@[legal_model] def art21Justification :
    LegalModel (NecessityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 21 "1"
       "为了使国家、公共利益、本人或者他人的人身、财产和其他权利免受正在发生的危险，不得已采取的紧急避险行为，造成损害的，不负刑事责任。"
     methods := [.literal]
     conclusion := "为保护国家、公共利益、本人或者他人的人身、财产和其他权利，免受正在发生的危险，不得已采取避险行为造成损害，且未超过必要限度造成不应有损害、又不属于特定责任人员为避免本人危险的，不负刑事责任。"
     scopeNote := "把第二十一条第二款的过当情形与第三款的特定责任人员排除并入正当紧急避险的判断；超过必要限度与造成不应有损害有一项已明确否定即可排除过当，仅有一项未定且另一项成立时仍待核。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 21 "2"
         "紧急避险超过必要限度造成不应有的损害的，应当负刑事责任，但是应当减轻或者免除处罚。",
         .relatedProvision, "第二款规定过当紧急避险的刑事责任与应当从宽范围。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 21 "3"
         "第一款中关于避免本人危险的规定，不适用于职务上、业务上负有特定责任的人。",
         .relatedProvision, "第三款规定特定责任人员为避免本人危险时不适用第一款。"⟩]
     assumptions := ["lawfulInterest、ongoingDanger、unavoidable、causesDamage 分别作为外部事实输入；不把损害对象限于第三人的判断写入本模型。"],
     externalFacts := ["保护的利益是否属于国家、公共利益、本人或他人的人身、财产和其他权利，危险是否正在发生，是否不得已，是否造成损害，是否超过必要限度并造成不应有损害，是否特定责任人员及是否避免本人危险。"] },
   fun f =>
     (baseElements f).and ((excessElements f).not.and (specialDutyBar f).not)⟩

theorem art21_justification_iff (f : NecessityFacts) :
    art21Justification.expected f = .established ↔
      f.lawfulInterest = .established ∧ f.ongoingDanger = .established ∧
      f.unavoidable = .established ∧ f.causesDamage = .established ∧
      (f.beyondNecessaryLimit = .negated ∨ f.causesUndueDamage = .negated) ∧
      (f.specialDuty = .negated ∨ f.avoidingOwnDanger = .negated) := by
  unfold art21Justification baseElements excessElements specialDutyBar
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]
  grind

/-- 基本要素有一项为否、过当两项均成立或特定责任排除成立时，正当避险为否。 -/
theorem art21_justification_negated_iff (f : NecessityFacts) :
    art21Justification.expected f = .negated ↔
      f.lawfulInterest = .negated ∨ f.ongoingDanger = .negated ∨
      f.unavoidable = .negated ∨ f.causesDamage = .negated ∨
      (f.beyondNecessaryLimit = .established ∧ f.causesUndueDamage = .established) ∨
      (f.specialDuty = .established ∧ f.avoidingOwnDanger = .established) := by
  simp only [art21Justification, baseElements, excessElements, specialDutyBar,
    FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff, or_assoc]

theorem art21_justification_edges :
    art21Justification.expected
      ⟨.established, .established, .established, .established,
        .negated, .negated, .negated, .negated⟩ = .established ∧
    art21Justification.expected
      ⟨.established, .established, .established, .established,
        .established, .negated, .negated, .negated⟩ = .established ∧
    art21Justification.expected
      ⟨.established, .established, .established, .established,
        .established, .established, .negated, .negated⟩ = .negated ∧
    art21Justification.expected
      ⟨.established, .established, .established, .established,
        .negated, .negated, .established, .established⟩ = .negated := by
  decide

@[legal_model] def art21ExcessiveLiability :
    LegalModel (NecessityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 21 "2"
       "紧急避险超过必要限度造成不应有的损害的，应当负刑事责任，但是应当减轻或者免除处罚。"
     methods := [.literal, .systematic]
     conclusion := "紧急避险超过必要限度并造成不应有的损害的，应当负刑事责任；但应受特定责任人员本人危险排除约束，且以具备避险基本要素为前提。"
     scopeNote := "只核第二十一条第二款的刑事责任；避险基本要素、特定责任人员排除与过当的判断均需外部事实；不把超过限度但未造成不应有损害的情形纳入本款。将第三款特定责任人员障碍延及第二款过当责任，是本模型的体系解释，不是第二款字面直接规定。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 21 "1"
         "为了使国家、公共利益、本人或者他人的人身、财产和其他权利免受正在发生的危险，不得已采取的紧急避险行为，造成损害的，不负刑事责任。",
         .relatedProvision, "第二十一条第一款提供紧急避险基本要素。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 21 "3"
         "第一款中关于避免本人危险的规定，不适用于职务上、业务上负有特定责任的人。",
         .relatedProvision, "第三款关于特定责任人员的规定在本模型中作为第二款过当责任的排除要件适用，属于体系解释。"⟩]
     externalFacts := ["避险基本要素、是否超过必要限度、是否造成不应有损害、是否特定责任人员及是否避免本人危险。"] },
   fun f =>
     (baseElements f).and ((excessElements f).and (specialDutyBar f).not)⟩

theorem art21_excessive_liability_iff (f : NecessityFacts) :
    art21ExcessiveLiability.expected f = .established ↔
      f.lawfulInterest = .established ∧ f.ongoingDanger = .established ∧
      f.unavoidable = .established ∧ f.causesDamage = .established ∧
      f.beyondNecessaryLimit = .established ∧ f.causesUndueDamage = .established ∧
      (f.specialDuty = .negated ∨ f.avoidingOwnDanger = .negated) := by
  unfold art21ExcessiveLiability baseElements excessElements specialDutyBar
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]
  grind

/-- 未查明超限或不应有的损害，本身不足以否定过当责任。 -/
theorem art21_excessive_liability_negated_iff (f : NecessityFacts) :
    art21ExcessiveLiability.expected f = .negated ↔
      f.lawfulInterest = .negated ∨ f.ongoingDanger = .negated ∨
      f.unavoidable = .negated ∨ f.causesDamage = .negated ∨
      f.beyondNecessaryLimit = .negated ∨ f.causesUndueDamage = .negated ∨
      (f.specialDuty = .established ∧ f.avoidingOwnDanger = .established) := by
  simp only [art21ExcessiveLiability, baseElements, excessElements, specialDutyBar,
    FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff, or_assoc]

theorem art21_excessive_edges :
    art21ExcessiveLiability.expected
      ⟨.established, .established, .established, .established,
        .established, .established, .negated, .negated⟩ = .established ∧
    art21ExcessiveLiability.expected
      ⟨.established, .established, .established, .established,
        .established, .negated, .negated, .negated⟩ = .negated ∧
    art21ExcessiveLiability.expected
      ⟨.established, .established, .established, .established,
        .established, .established, .established, .established⟩ = .negated := by
  decide

/-- 未定对照：一项明确否定即可排除过当；仅一项未定且另一项成立时，正当与过当均待核。 -/
theorem art21_excess_undetermined_edges :
    let oneNegated : NecessityFacts :=
      ⟨.established, .established, .established, .established,
        .negated, .undetermined, .negated, .negated⟩
    let oneUndetermined : NecessityFacts :=
      ⟨.established, .established, .established, .established,
        .established, .undetermined, .negated, .negated⟩
    let otherUndetermined : NecessityFacts :=
      ⟨.established, .established, .established, .established,
        .undetermined, .negated, .negated, .negated⟩
    art21Justification.expected oneNegated = .established ∧
      art21ExcessiveLiability.expected oneNegated = .negated ∧
      art21Justification.expected oneUndetermined = .undetermined ∧
      art21ExcessiveLiability.expected oneUndetermined = .undetermined ∧
      art21Justification.expected otherUndetermined = .established ∧
      art21ExcessiveLiability.expected otherUndetermined = .negated := by
  decide

/-- 一般分类：基本四要素成立且特定责任排除明确为否时，超限与不应有损害两项的三态组合决定正当与过当输出。 -/
theorem art21_excess_general_classification
    (beyond undue specialDuty avoidingOwnDanger : FactStatus)
    (hspecial : specialDuty.and avoidingOwnDanger = .negated) :
    let f : NecessityFacts :=
      ⟨.established, .established, .established, .established,
        beyond, undue, specialDuty, avoidingOwnDanger⟩
    (((beyond = .undetermined ∧ undue = .established) ∨
        (beyond = .established ∧ undue = .undetermined) ∨
        (beyond = .undetermined ∧ undue = .undetermined)) →
        art21Justification.expected f = .undetermined ∧
        art21ExcessiveLiability.expected f = .undetermined) ∧
    ((beyond = .negated ∨ undue = .negated) →
        art21Justification.expected f = .established ∧
        art21ExcessiveLiability.expected f = .negated) ∧
    ((beyond = .established ∧ undue = .established) →
        art21Justification.expected f = .negated ∧
        art21ExcessiveLiability.expected f = .established) := by
  cases beyond <;> cases undue <;>
    simp only [art21Justification, art21ExcessiveLiability, baseElements,
      excessElements, specialDutyBar, hspecial] <;> decide

/-- 超过必要限度但未造成不应有损害的，仍不落入第二十一条第二款的过当责任。 -/
theorem art21_beyond_without_undue_remains_justified :
    let f : NecessityFacts :=
      ⟨.established, .established, .established, .established,
        .established, .negated, .negated, .negated⟩
    art21Justification.expected f = .established ∧
      art21ExcessiveLiability.expected f = .negated := by
  decide

/-- 同一事实输入下，正当紧急避险的不负刑事责任与第二十一条第二款的过当刑事责任互斥。 -/
theorem art21_justification_not_excessive (f : NecessityFacts) :
    art21Justification.expected f = .established →
      art21ExcessiveLiability.expected f ≠ .established := by
  intro h1 h2
  have h1' := (art21_justification_iff f).mp h1
  have h2' := (art21_excessive_liability_iff f).mp h2
  rcases h1' with ⟨_, _, _, _, hno, _⟩
  rcases h2' with ⟨_, _, _, _, hb, hu, _⟩
  rcases hno with hbn | hun
  · rw [hbn] at hb; cases hb
  · rw [hun] at hu; cases hu

/-- 过当紧急避险的法定处罚范围只列减轻处罚或者免除处罚，不列从轻处罚。 -/
@[legal_model] def art21ExcessiveDisposition :
    LegalModel (FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 21 "2"
       "紧急避险超过必要限度造成不应有的损害的，应当负刑事责任，但是应当减轻或者免除处罚。"
     methods := [.literal]
     conclusion := "过当紧急避险应当负刑事责任，并应当在减轻处罚或者免除处罚之间选择；第二款未列从轻处罚。"
     scopeNote := "只列第二十一条第二款的法定处罚范围，不判断个案应当选择减轻还是免除；其他法定、酌定量刑情节不在本模型内。"
     externalFacts := ["过当紧急避险的刑事责任是否成立，以及减轻或免除的个案选择。"] },
   fun excessive => (.negated, excessive, excessive)⟩

/-- 三项依次为从轻、减轻、免除。后两项都保留过当责任的状态，包括未定。 -/
theorem art21_excessive_disposition_exact (s : FactStatus) :
    art21ExcessiveDisposition.expected s = (.negated, s, s) := by
  rfl

theorem art21_excessive_disposition_iff (s : FactStatus) :
    (art21ExcessiveDisposition.expected s).1 = .negated ∧
    ((art21ExcessiveDisposition.expected s).2.1 = .established ↔ s = .established) ∧
    ((art21ExcessiveDisposition.expected s).2.2 = .established ↔ s = .established) := by
  cases s <;> decide

/-- 第二十一条第三款：职务上、业务上负有特定责任的人，为避免本人危险，
不适用第一款关于避免本人危险的规定。 -/
@[legal_model] def art21SpecialDuty :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 21 "3"
       "第一款中关于避免本人危险的规定，不适用于职务上、业务上负有特定责任的人。"
     methods := [.literal]
     conclusion := "行为人属于职务上、业务上负有特定责任的人，并且避险是为了避免本人危险时，第一款关于避免本人危险的规定不适用；两项须同时成立。"
     scopeNote := "只核特定责任人员为避免本人危险的排除；特定责任人员的具体职业范围、是否避免本人危险与同时保护他人利益的边界由外部核定。"
     externalFacts := ["行为人是否在职务上、业务上负有特定责任，避险是否为了避免本人危险。"] },
   fun specialDuty avoidingOwnDanger => specialDuty.and avoidingOwnDanger⟩

theorem art21_special_duty_iff (specialDuty avoidingOwnDanger : FactStatus) :
    art21SpecialDuty.expected specialDuty avoidingOwnDanger = .established ↔
      specialDuty = .established ∧ avoidingOwnDanger = .established := by
  simp [art21SpecialDuty, FactStatus.and_eq_established_iff]

/-- 特定责任或避免本人危险有一项明确为否，第三款排除才明确为否。 -/
theorem art21_special_duty_negated_iff (specialDuty avoidingOwnDanger : FactStatus) :
    art21SpecialDuty.expected specialDuty avoidingOwnDanger = .negated ↔
      specialDuty = .negated ∨ avoidingOwnDanger = .negated := by
  simp only [art21SpecialDuty, FactStatus.and_eq_negated_iff]

theorem art21_special_duty_edges :
    art21SpecialDuty.expected .established .established = .established ∧
    art21SpecialDuty.expected .established .negated = .negated ∧
    art21SpecialDuty.expected .negated .established = .negated := by
  decide

-- 逐模型核对主法源条号、款号与主要辅助来源，防止条文错位。
example :
    [(art21Justification.reading.source.provision.article.base,
        art21Justification.reading.source.provision.paragraph),
      (art21ExcessiveLiability.reading.source.provision.article.base,
        art21ExcessiveLiability.reading.source.provision.paragraph),
      (art21ExcessiveDisposition.reading.source.provision.article.base,
        art21ExcessiveDisposition.reading.source.provision.paragraph),
      (art21SpecialDuty.reading.source.provision.article.base,
        art21SpecialDuty.reading.source.provision.paragraph)].map (fun p => (p.1, p.2)) =
      [(21, "1"), (21, "2"), (21, "2"), (21, "3")] := rfl

example :
    [art21Justification.reading, art21ExcessiveLiability.reading,
      art21ExcessiveDisposition.reading, art21SpecialDuty.reading].map
        (fun r => r.supporting.map
          (fun s => (s.source.provision.article.base, s.source.provision.paragraph))) =
      [[(21, "2"), (21, "3")], [(21, "1"), (21, "3")], [], []] := rfl

end CnLaw.Semantics.CriminalNecessity
