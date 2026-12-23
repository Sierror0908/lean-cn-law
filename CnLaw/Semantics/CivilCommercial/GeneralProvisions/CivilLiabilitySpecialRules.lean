import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国民法典》第一百八十三、一百八十五、一百八十七条：民事责任特别规则

2020-05-28 通过、2021-01-01 施行的《中华人民共和国民法典》总则编
（`cn_03_001`，`corpus/civil_code_general.md`）第一百八十三条、第一百八十五条、第一百八十七条：
因保护他人民事权益使自己受到损害的，由侵权人承担民事责任，受益人可以给予适当补偿；
没有侵权人、侵权人逃逸或者无力承担民事责任，受害人请求补偿的，受益人应当给予适当补偿。
侵害英雄烈士等的姓名、肖像、名誉、荣誉，损害社会公共利益的，应当承担民事责任。
民事主体因同一行为应当承担民事责任、行政责任和刑事责任的，承担行政责任或者刑事责任不影响承担民事责任；
民事主体的财产不足以支付的，优先用于承担民事责任。

本模块只核上述条文明列的民事责任与补偿成立要件；是否存在侵权人、逃逸或无力承担、是否保护他人民事权益、
是否属于英雄烈士等及损害公共利益、财产是否不足以支付及责任竞合的具体范围由外部事实或审理者核定。
第184条自愿紧急救助免责与第186条违约责任侵权责任竞合另见既有模块，本专题不重复。
本模块不认定立法缺陷。
-/

namespace CnLaw.Semantics.CivilCommercial.CivilLiabilitySpecialRules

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

/-! ## 一、第一百八十三条：保护他人民事权益受损时的侵权人责任与受益人补偿 -/

@[legal_model] structure ProtectiveRescueFacts where
  /-- 因保护他人民事权益。 -/
  protectsOthersCivilRights : FactStatus
  /-- 使自己受到损害。 -/
  suffersDamage : FactStatus
  /-- 侵权人承担民事责任。 -/
  tortfeasorLiable : FactStatus
  /-- 没有侵权人。 -/
  noTortfeasor : FactStatus
  /-- 侵权人逃逸。 -/
  tortfeasorEscaped : FactStatus
  /-- 侵权人无力承担民事责任。 -/
  tortfeasorUnableToPay : FactStatus
  /-- 受害人请求补偿。 -/
  victimRequestsCompensation : FactStatus
  deriving DecidableEq, Repr

/-- 三个分量依次记录：侵权人责任、受益人 discretionary 补偿、受益人应当补偿。 -/
@[legal_model] def art183ProtectiveRescue :
    LegalModel (ProtectiveRescueFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 183 "1"
       "因保护他人民事权益使自己受到损害的，由侵权人承担民事责任，受益人可以给予适当补偿。没有侵权人、侵权人逃逸或者无力承担民事责任，受害人请求补偿的，受益人应当给予适当补偿。"
     methods := [.literal]
     conclusion := "因保护他人民事权益使自己受到损害的，由侵权人承担民事责任，受益人可以给予适当补偿；没有侵权人、侵权人逃逸或者无力承担民事责任，受害人请求补偿的，受益人应当给予适当补偿。"
     scopeNote := "第一分量记录侵权人责任；第二分量记录受益人可给予适当补偿的裁量许可；第三分量记录没有侵权人、侵权人逃逸或者无力承担民事责任且受害人请求补偿时受益人的应当补偿义务。各项事实由外部核定，补偿数额与受益人认定另核。"
     externalFacts := ["是否因保护他人民事权益使自己受到损害，侵权人是否承担民事责任，是否没有侵权人、侵权人逃逸或者无力承担民事责任，受害人是否请求补偿。"] },
   fun f =>
     let rescue := f.protectsOthersCivilRights.and f.suffersDamage
     let noTortfeasorOrUnenforceable :=
       f.noTortfeasor.or (f.tortfeasorEscaped.or f.tortfeasorUnableToPay)
     let tortfeasorLiability := rescue.and f.tortfeasorLiable
     let beneficiaryMayCompensate := rescue
     let beneficiaryMustCompensate :=
       (rescue.and noTortfeasorOrUnenforceable).and
         f.victimRequestsCompensation
     (tortfeasorLiability, beneficiaryMayCompensate,
       beneficiaryMustCompensate)⟩

theorem art183_protective_rescue_exact (f : ProtectiveRescueFacts) :
    art183ProtectiveRescue.expected f =
      (((f.protectsOthersCivilRights.and f.suffersDamage).and
          f.tortfeasorLiable),
        (f.protectsOthersCivilRights.and f.suffersDamage),
        ((f.protectsOthersCivilRights.and f.suffersDamage).and
          (f.noTortfeasor.or
            (f.tortfeasorEscaped.or f.tortfeasorUnableToPay))).and
          f.victimRequestsCompensation) := rfl

theorem art183_tortfeasor_liability_iff (f : ProtectiveRescueFacts) :
    (art183ProtectiveRescue.expected f).1 = .established ↔
      f.protectsOthersCivilRights = .established ∧
        f.suffersDamage = .established ∧
        f.tortfeasorLiable = .established := by
  simp [art183ProtectiveRescue, FactStatus.and_eq_established_iff] <;> grind

theorem art183_tortfeasor_liability_negated_iff (f : ProtectiveRescueFacts) :
    (art183ProtectiveRescue.expected f).1 = .negated ↔
      f.protectsOthersCivilRights = .negated ∨
        f.suffersDamage = .negated ∨ f.tortfeasorLiable = .negated := by
  simp [art183ProtectiveRescue, and_negated_iff] <;> grind

theorem art183_beneficiary_may_compensate_iff (f : ProtectiveRescueFacts) :
    (art183ProtectiveRescue.expected f).2.1 = .established ↔
      f.protectsOthersCivilRights = .established ∧
        f.suffersDamage = .established := by
  simp [art183ProtectiveRescue, FactStatus.and_eq_established_iff]

theorem art183_beneficiary_must_compensate_iff (f : ProtectiveRescueFacts) :
    (art183ProtectiveRescue.expected f).2.2 = .established ↔
      f.protectsOthersCivilRights = .established ∧
        f.suffersDamage = .established ∧
        (f.noTortfeasor = .established ∨
          f.tortfeasorEscaped = .established ∨
          f.tortfeasorUnableToPay = .established) ∧
        f.victimRequestsCompensation = .established := by
  simp [art183ProtectiveRescue, FactStatus.and_eq_established_iff, either_iff] <;> grind

theorem art183_beneficiary_must_compensate_negated_iff (f : ProtectiveRescueFacts) :
    (art183ProtectiveRescue.expected f).2.2 = .negated ↔
      f.protectsOthersCivilRights = .negated ∨ f.suffersDamage = .negated ∨
        (f.noTortfeasor = .negated ∧ f.tortfeasorEscaped = .negated ∧
          f.tortfeasorUnableToPay = .negated) ∨
        f.victimRequestsCompensation = .negated := by
  simp [art183ProtectiveRescue, and_negated_iff, FactStatus.or_eq_negated_iff] <;> grind

theorem art183_edges :
    (art183ProtectiveRescue.expected
      ⟨.established, .established, .established, .negated, .negated, .negated, .negated⟩).1 = .established ∧
    (art183ProtectiveRescue.expected
      ⟨.established, .established, .negated, .negated, .negated, .negated, .negated⟩).2.1 = .established ∧
    (art183ProtectiveRescue.expected
      ⟨.established, .established, .negated, .negated, .negated, .negated, .negated⟩).2.2 = .negated ∧
    (art183ProtectiveRescue.expected
      ⟨.established, .established, .negated, .established, .negated, .negated, .established⟩).2.2 = .established ∧
    (art183ProtectiveRescue.expected
      ⟨.established, .established, .negated, .negated, .negated, .established, .established⟩).2.2 = .established ∧
    (art183ProtectiveRescue.expected
      ⟨.established, .established, .negated, .established, .negated, .negated, .negated⟩).2.2 = .negated := by
  decide

/-! ## 二、第一百八十五条：侵害英雄烈士等姓名、肖像、名誉、荣誉并损害社会公共利益 -/

@[legal_model] structure HeroMartyrDignityFacts where
  /-- 侵害姓名。 -/
  infringesName : FactStatus
  /-- 侵害肖像。 -/
  infringesPortrait : FactStatus
  /-- 侵害名誉。 -/
  infringesReputation : FactStatus
  /-- 侵害荣誉。 -/
  infringesHonor : FactStatus
  /-- 损害社会公共利益。 -/
  harmsPublicInterest : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art185HeroMartyrLiability :
    LegalModel (HeroMartyrDignityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 185 "1"
       "侵害英雄烈士等的姓名、肖像、名誉、荣誉，损害社会公共利益的，应当承担民事责任。"
     methods := [.literal]
     conclusion := "侵害英雄烈士等的姓名、肖像、名誉、荣誉，并损害社会公共利益的，应当承担民事责任；四项人格利益任一受侵害且损害社会公共利益即产生责任。"
     scopeNote := "只核第一百八十五条民事责任成立要件；英雄烈士等的范围、侵害行为与损害社会公共利益的认定、责任方式与范围由外部规范或审理者核定。"
     externalFacts := ["是否侵害英雄烈士等的姓名、肖像、名誉、荣誉，是否损害社会公共利益。"] },
   fun f =>
     let infringement :=
       f.infringesName.or
         (f.infringesPortrait.or (f.infringesReputation.or f.infringesHonor))
     infringement.and f.harmsPublicInterest⟩

theorem art185_hero_martyr_exact (f : HeroMartyrDignityFacts) :
    art185HeroMartyrLiability.expected f =
      ((f.infringesName.or
        (f.infringesPortrait.or (f.infringesReputation.or f.infringesHonor))).and
        f.harmsPublicInterest) := rfl

theorem art185_hero_martyr_iff (f : HeroMartyrDignityFacts) :
    art185HeroMartyrLiability.expected f = .established ↔
      (f.infringesName = .established ∨
        f.infringesPortrait = .established ∨
        f.infringesReputation = .established ∨
        f.infringesHonor = .established) ∧
      f.harmsPublicInterest = .established := by
  simp [art185HeroMartyrLiability, FactStatus.and_eq_established_iff, either_iff] <;> grind

theorem art185_hero_martyr_negated_iff (f : HeroMartyrDignityFacts) :
    art185HeroMartyrLiability.expected f = .negated ↔
      (f.infringesName = .negated ∧ f.infringesPortrait = .negated ∧
        f.infringesReputation = .negated ∧ f.infringesHonor = .negated) ∨
      f.harmsPublicInterest = .negated := by
  simp [art185HeroMartyrLiability, and_negated_iff,
    FactStatus.or_eq_negated_iff] <;> grind

theorem art185_edges :
    art185HeroMartyrLiability.expected
      ⟨.established, .negated, .negated, .negated, .established⟩ = .established ∧
    art185HeroMartyrLiability.expected
      ⟨.negated, .negated, .negated, .established, .established⟩ = .established ∧
    art185HeroMartyrLiability.expected
      ⟨.established, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art185HeroMartyrLiability.expected
      ⟨.negated, .negated, .negated, .negated, .established⟩ = .negated ∧
    art185HeroMartyrLiability.expected
      ⟨.undetermined, .negated, .negated, .negated, .established⟩ = .undetermined := by
  decide

/-! ## 三、第一百八十七条：行政责任、刑事责任不影响民事责任与民事优先承担 -/

@[legal_model] structure LiabilityPriorityFacts where
  /-- 同一行为应当承担民事责任。 -/
  civilLiabilityArose : FactStatus
  /-- 同一行为应当承担行政责任。 -/
  administrativeLiabilityArose : FactStatus
  /-- 同一行为应当承担刑事责任。 -/
  criminalLiabilityArose : FactStatus
  /-- 财产不足以支付。 -/
  propertyInsufficient : FactStatus
  deriving DecidableEq, Repr

/-- 第一分量记录民事责任不受行政责任或刑事责任影响而仍然承担；第二分量记录财产不足时民事责任的优先承担。 -/
@[legal_model] def art187CivilPriority :
    LegalModel (LiabilityPriorityFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 187 "1"
       "民事主体因同一行为应当承担民事责任、行政责任和刑事责任的，承担行政责任或者刑事责任不影响承担民事责任；民事主体的财产不足以支付的，优先用于承担民事责任。"
     methods := [.literal]
     conclusion := "民事主体因同一行为应当承担民事责任、行政责任和刑事责任的，承担行政责任或者刑事责任不影响承担民事责任；民事主体的财产不足以支付的，优先用于承担民事责任。"
     scopeNote := "第一分量记录民事责任在同时存在行政责任或刑事责任时仍应承担；第二分量记录财产不足以支付时民事责任相对于行政责任或刑事责任优先承担。是否存在行政、刑事责任及财产不足由外部事实核定。"
     externalFacts := ["同一行为是否应当承担民事责任、行政责任或刑事责任，财产是否不足以支付。"] },
   fun f =>
     let publicLiability :=
       f.administrativeLiabilityArose.or f.criminalLiabilityArose
     let civilLiabilityRetained := f.civilLiabilityArose
     let civilPriority :=
       (civilLiabilityRetained.and publicLiability).and f.propertyInsufficient
     (civilLiabilityRetained, civilPriority)⟩

theorem art187_civil_priority_exact (f : LiabilityPriorityFacts) :
    art187CivilPriority.expected f =
      (f.civilLiabilityArose,
        (f.civilLiabilityArose.and
          (f.administrativeLiabilityArose.or f.criminalLiabilityArose)).and
            f.propertyInsufficient) := rfl

theorem art187_civil_retained_iff (f : LiabilityPriorityFacts) :
    (art187CivilPriority.expected f).1 = .established ↔
      f.civilLiabilityArose = .established := by
  simp [art187CivilPriority]

theorem art187_civil_retained_negated_iff (f : LiabilityPriorityFacts) :
    (art187CivilPriority.expected f).1 = .negated ↔
      f.civilLiabilityArose = .negated := by
  simp [art187CivilPriority]

theorem art187_civil_priority_iff (f : LiabilityPriorityFacts) :
    (art187CivilPriority.expected f).2 = .established ↔
      f.civilLiabilityArose = .established ∧
        (f.administrativeLiabilityArose = .established ∨
          f.criminalLiabilityArose = .established) ∧
        f.propertyInsufficient = .established := by
  simp [art187CivilPriority, FactStatus.and_eq_established_iff, either_iff] <;> grind

theorem art187_civil_priority_negated_iff (f : LiabilityPriorityFacts) :
    (art187CivilPriority.expected f).2 = .negated ↔
      f.civilLiabilityArose = .negated ∨
        (f.administrativeLiabilityArose = .negated ∧
          f.criminalLiabilityArose = .negated) ∨
        f.propertyInsufficient = .negated := by
  simp [art187CivilPriority, and_negated_iff, FactStatus.or_eq_negated_iff] <;> grind

theorem art187_edges :
    (art187CivilPriority.expected
      ⟨.established, .established, .negated, .negated⟩).1 = .established ∧
    (art187CivilPriority.expected
      ⟨.established, .established, .negated, .established⟩).2 = .established ∧
    (art187CivilPriority.expected
      ⟨.established, .negated, .established, .established⟩).2 = .established ∧
    (art187CivilPriority.expected
      ⟨.established, .negated, .negated, .established⟩).2 = .negated ∧
    (art187CivilPriority.expected
      ⟨.established, .established, .negated, .undetermined⟩).2 = .undetermined := by
  decide

-- 逐模型核对主法源条号与款号，防止条文错位。
example :
    [(art183ProtectiveRescue.reading.source.provision.article.base,
        art183ProtectiveRescue.reading.source.provision.paragraph),
      (art185HeroMartyrLiability.reading.source.provision.article.base,
        art185HeroMartyrLiability.reading.source.provision.paragraph),
      (art187CivilPriority.reading.source.provision.article.base,
        art187CivilPriority.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(183, "1"), (185, "1"), (187, "1")] := rfl

end CnLaw.Semantics.CivilCommercial.CivilLiabilitySpecialRules
