import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国民法典》第一千二百四十八条至第一千二百五十条的动物致害责任

法源为 2020-05-28 通过、2021-01-01 施行的《中华人民共和国民法典》侵权责任编
（`cn_03_001`，`corpus/civil_code_tort.md`）。每次判断只涉及同一动物和同一损害。
本模块分别核对动物园举证、原饲养人或者管理人的身份与致害期间、第三人过错与赔偿后追偿。
三条各自输出本条的法律效果，不决定责任竞合、分担比例或尚欠金额。
-/

namespace CnLaw.Semantics.CivilCommercial.Tort.AnimalSpecialLiability

open CnLaw CnLaw.Organization

/-! ## 第一千二百四十八条　动物园的管理职责 -/

@[legal_model] structure ZooFacts where
  /-- 涉案动物是动物园的动物。 -/
  zooAnimal : FactStatus
  /-- 该动物造成他人损害。 -/
  causedHarm : FactStatus
  /-- 动物园能够证明尽到管理职责。审查后未能证明为否定，尚待审查为待定。 -/
  dutyProved : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure ZooOutcome where
  /-- 动物园依本条承担侵权责任。 -/
  liable : FactStatus
  /-- 动物园因证明尽到管理职责而免责。 -/
  exempt : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1248Zoo : LegalModel (ZooFacts → ZooOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 1248 "1"
       "动物园的动物造成他人损害的，动物园应当承担侵权责任；但是，能够证明尽到管理职责的，不承担侵权责任。"
     methods := [.literal]
     conclusion := "动物园的动物造成他人损害，动物园未能证明尽到管理职责时承担侵权责任，能够证明时免责。"
     scopeNote := "两项结果都以动物园的动物致害为前提。举证尚待审查时保留待定，不要求受害人证明动物园有过错。"
     externalFacts := ["动物是否属于本条所指动物园的动物", "该动物是否造成他人损害", "动物园能否证明尽到管理职责"] },
   fun f =>
     let harm := f.zooAnimal.and f.causedHarm
     ⟨harm.and f.dutyProved.not, harm.and f.dutyProved⟩⟩

theorem art1248_liability_iff (f : ZooFacts) :
    (art1248Zoo.expected f).liable = .established ↔
      (f.zooAnimal = .established ∧ f.causedHarm = .established) ∧ f.dutyProved = .negated := by
  simp only [art1248Zoo, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art1248_liability_negated_iff (f : ZooFacts) :
    (art1248Zoo.expected f).liable = .negated ↔
      (f.zooAnimal = .negated ∨ f.causedHarm = .negated) ∨ f.dutyProved = .established := by
  simp only [art1248Zoo, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art1248_exemption_iff (f : ZooFacts) :
    (art1248Zoo.expected f).exempt = .established ↔
      (f.zooAnimal = .established ∧ f.causedHarm = .established) ∧ f.dutyProved = .established := by
  simp only [art1248Zoo, FactStatus.and_eq_established_iff]

theorem art1248_exemption_negated_iff (f : ZooFacts) :
    (art1248Zoo.expected f).exempt = .negated ↔
      (f.zooAnimal = .negated ∨ f.causedHarm = .negated) ∨ f.dutyProved = .negated := by
  simp only [art1248Zoo, FactStatus.and_eq_negated_iff]

/-- 只有动物园的动物致害已经确定，举证结果才直接决定责任与免责。 -/
theorem art1248_proof_outcomes (p : FactStatus) :
    art1248Zoo.expected ⟨.established, .established, p⟩ = ⟨p.not, p⟩ := by
  cases p <;> rfl

/-- 动物身份不符时，即使能证明尽责，也不产生本条的免责结论。 -/
theorem art1248_outside_zoo (harm proof : FactStatus) :
    art1248Zoo.expected ⟨.negated, harm, proof⟩ = ⟨.negated, .negated⟩ := by
  cases harm <;> cases proof <;> rfl

/-! ## 第一千二百四十九条　遗弃、逃逸期间的原饲养人或者管理人 -/

@[legal_model] structure FormerKeeperFacts where
  /-- 该动物造成他人损害。 -/
  causedHarm : FactStatus
  /-- 致害发生在该动物被遗弃期间。 -/
  duringAbandonment : FactStatus
  /-- 受审查的人是该次遗弃所涉的动物原饲养人或者管理人。 -/
  formerAtAbandonment : FactStatus
  /-- 致害发生在该动物逃逸期间。 -/
  duringEscape : FactStatus
  /-- 同一受审查的人是该次逃逸所涉的动物原饲养人或者管理人。 -/
  formerAtEscape : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1249FormerKeeper : LegalModel (FormerKeeperFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 1249 "1"
       "遗弃、逃逸的动物在遗弃、逃逸期间造成他人损害的，由动物原饲养人或者管理人承担侵权责任。"
     methods := [.literal]
     conclusion := "动物在遗弃或者逃逸期间造成他人损害，对应的动物原饲养人或者管理人承担侵权责任。"
     scopeNote := "对同一候选人逐次核对致害期间与原饲养人或者管理人身份。不同事件的期间和身份不能拼接。"
     externalFacts := ["动物致害事实", "致害是否发生于相应遗弃或逃逸期间", "该人对相应事件的原饲养人或者管理人身份"] },
   fun f =>
     let abandoned := f.duringAbandonment.and f.formerAtAbandonment
     let escaped := f.duringEscape.and f.formerAtEscape
     f.causedHarm.and (abandoned.or escaped)⟩

theorem art1249_former_keeper_iff (f : FormerKeeperFacts) :
    art1249FormerKeeper.expected f = .established ↔
      f.causedHarm = .established ∧
        ((f.duringAbandonment = .established ∧ f.formerAtAbandonment = .established) ∨
          (f.duringEscape = .established ∧ f.formerAtEscape = .established)) := by
  simp only [art1249FormerKeeper, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art1249_former_keeper_negated_iff (f : FormerKeeperFacts) :
    art1249FormerKeeper.expected f = .negated ↔
      f.causedHarm = .negated ∨
        ((f.duringAbandonment = .negated ∨ f.formerAtAbandonment = .negated) ∧
          (f.duringEscape = .negated ∨ f.formerAtEscape = .negated)) := by
  simp only [art1249FormerKeeper, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

/-- 仅在一次事件中符合身份，致害却发生在另一次事件中，两个方向均不成立。 -/
theorem art1249_no_cross_match (harm : FactStatus) :
    art1249FormerKeeper.expected ⟨harm, .established, .negated, .negated, .established⟩ = .negated ∧
    art1249FormerKeeper.expected ⟨harm, .negated, .established, .established, .negated⟩ = .negated := by
  cases harm <;> decide

theorem art1249_period_edges :
    art1249FormerKeeper.expected
      ⟨.established, .established, .established, .undetermined, .undetermined⟩ = .established ∧
    art1249FormerKeeper.expected
      ⟨.established, .negated, .negated, .established, .established⟩ = .established ∧
    art1249FormerKeeper.expected
      ⟨.established, .negated, .established, .undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 第一千二百五十条　第三人过错致害时的请求与追偿 -/

@[legal_model] structure ThirdPartyFacts where
  /-- 动物造成他人损害。 -/
  causedHarm : FactStatus
  /-- 涉案第三人有过错。 -/
  thirdPartyFault : FactStatus
  /-- 该过错致使动物造成上述损害。 -/
  causalLink : FactStatus
  /-- 主张追偿的动物饲养人或者管理人已经就同一损害赔偿被侵权人。 -/
  keeperPaid : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure ThirdPartyRemedies where
  /-- 被侵权人因本次致害可以向饲养人或者管理人请求赔偿，也可以向第三人请求赔偿。 -/
  choiceOfClaims : FactStatus
  /-- 已赔偿的动物饲养人或者管理人有权向该第三人追偿。 -/
  recourse : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1250ThirdParty : LegalModel (ThirdPartyFacts → ThirdPartyRemedies) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 1250 "1"
       "因第三人的过错致使动物造成他人损害的，被侵权人可以向动物饲养人或者管理人请求赔偿，也可以向第三人请求赔偿。动物饲养人或者管理人赔偿后，有权向第三人追偿。"
     methods := [.literal]
     conclusion := "第三人过错致使动物造成他人损害，被侵权人可向饲养人或者管理人请求赔偿，也可向第三人请求赔偿。饲养人或者管理人赔偿后可向该第三人追偿。"
     scopeNote := "第一项记录致害时产生的两种请求途径，第二项记录赔偿后产生的追偿权。不计算已清偿范围或追偿数额。"
     externalFacts := ["动物致害事实", "第三人过错及其与动物致害的因果关系", "主张追偿的饲养人或者管理人是否已就同一损害赔偿"] },
   fun f =>
     let claims := (f.causedHarm.and f.thirdPartyFault).and f.causalLink
     ⟨claims, claims.and f.keeperPaid⟩⟩

theorem art1250_claims_iff (f : ThirdPartyFacts) :
    (art1250ThirdParty.expected f).choiceOfClaims = .established ↔
      (f.causedHarm = .established ∧ f.thirdPartyFault = .established) ∧
        f.causalLink = .established := by
  simp only [art1250ThirdParty, FactStatus.and_eq_established_iff]

theorem art1250_claims_negated_iff (f : ThirdPartyFacts) :
    (art1250ThirdParty.expected f).choiceOfClaims = .negated ↔
      (f.causedHarm = .negated ∨ f.thirdPartyFault = .negated) ∨ f.causalLink = .negated := by
  simp only [art1250ThirdParty, FactStatus.and_eq_negated_iff]

theorem art1250_recourse_iff (f : ThirdPartyFacts) :
    (art1250ThirdParty.expected f).recourse = .established ↔
      ((f.causedHarm = .established ∧ f.thirdPartyFault = .established) ∧
        f.causalLink = .established) ∧ f.keeperPaid = .established := by
  simp only [art1250ThirdParty, FactStatus.and_eq_established_iff]

theorem art1250_recourse_negated_iff (f : ThirdPartyFacts) :
    (art1250ThirdParty.expected f).recourse = .negated ↔
      ((f.causedHarm = .negated ∨ f.thirdPartyFault = .negated) ∨ f.causalLink = .negated) ∨
        f.keeperPaid = .negated := by
  simp only [art1250ThirdParty, FactStatus.and_eq_negated_iff]

/-- 后续赔偿不改变致害时产生的请求途径，未赔偿时不能依本条追偿。 -/
theorem art1250_before_payment (f : ThirdPartyFacts) :
    art1250ThirdParty.expected { f with keeperPaid := .negated } =
      ⟨(art1250ThirdParty.expected f).choiceOfClaims, .negated⟩ := by
  simp [art1250ThirdParty, FactStatus.and_eq_negated_iff]

theorem art1250_payment_effect (paid : FactStatus) :
    art1250ThirdParty.expected ⟨.established, .established, .established, paid⟩ =
      ⟨.established, paid⟩ := by
  cases paid <;> rfl

/-- 已经赔偿也不能替代第三人过错与本次致害之间的因果关系。 -/
theorem art1250_causation (link : FactStatus) :
    art1250ThirdParty.expected ⟨.established, .established, link, .established⟩ =
      ⟨link, link⟩ := by
  cases link <;> rfl

example :
    [(art1248Zoo.reading.source.provision.article.base,
      art1248Zoo.reading.source.provision.paragraph),
     (art1249FormerKeeper.reading.source.provision.article.base,
      art1249FormerKeeper.reading.source.provision.paragraph),
     (art1250ThirdParty.reading.source.provision.article.base,
      art1250ThirdParty.reading.source.provision.paragraph)] =
      [(1248, "1"), (1249, "1"), (1250, "1")] := rfl

end CnLaw.Semantics.CivilCommercial.Tort.AnimalSpecialLiability
