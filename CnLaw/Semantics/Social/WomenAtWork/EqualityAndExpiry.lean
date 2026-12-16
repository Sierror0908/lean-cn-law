import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 女职工同工同酬、孕产保护和合同期满续延
《中华人民共和国妇女权益保障法》2022-10-30 修订，2023-01-01 施行。
https://gzca.miit.gov.cn/zwgk/zcwj/zcfg/art/2022/art_47b4c78a8f52484587e1b198c52fa909.html
-/

namespace CnLaw.Semantics.Social.WomenAtWork.EqualityAndExpiry
open CnLaw CnLaw.Organization

@[legal_auxiliary "展开三值析取的真值表，以便逐项证明各个独立触发条件"]
private theorem orYes (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "将三值否定还原为有证据否定，不能把待查等同于没有例外"]
private theorem notYes (a : FactStatus) : a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-- 对照同一用人单位的男女职工。福利待遇与同工同酬分判。 -/
@[legal_model] def disparities :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_007", "2023-01-01", 45, "1"⟩,
        "实行男女同工同酬。妇女在享受福利待遇方面享有与男子平等的权利。"⟩
     methods := [.literal]
     conclusion := "同工且不同酬触发第一句。妇女享受福利待遇的权利不平等另行核对，不要求先证同工。"
     scopeNote := "同工、同酬的评价均由外部给出，不从名义岗位或单项收入直接推定。"
     externalFacts := ["同工、不同酬、妇女享受福利权利受不平等待遇。"] },
   fun sameWork differentPay unequalBenefitRights =>
     (sameWork.and differentPay, unequalBenefitRights)⟩

theorem pay_gap_iff (w p b : FactStatus) :
    (disparities.expected w p b).1 = .established ↔ w = .established ∧ p = .established :=
  FactStatus.and_eq_established_iff _ _

theorem benefits_independent (p b : FactStatus) :
    disparities.expected .negated p b = (.negated, b) := rfl

@[legal_model] structure Opportunity where
  promotion : FactStatus
  grade : FactStatus
  technicalTitle : FactStatus
  position : FactStatus
  training : FactStatus
  otherCovered : FactStatus

@[legal_model] def discrimination : LegalModel (Opportunity → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_007", "2023-01-01", 46, "1"⟩,
        "在晋职、晋级、评聘专业技术职称和职务、培训等方面，应当坚持男女平等的原则，不得歧视妇女。"⟩
     methods := [.literal]
     conclusion := "在晋职、晋级、评聘专业技术职称和职务、培训或其他已确认涵盖事项中核对歧视妇女的行为。"
     scopeNote := "按一件待遇决定判断。仅有未晋升或未受训不证明歧视。"
     externalFacts := ["该决定所在环节，其他事项是否落入等字范围，针对妇女的性别歧视事实。"] },
   fun f bias => bias.and (f.promotion.or (f.grade.or (f.technicalTitle.or
     (f.position.or (f.training.or f.otherCovered)))))⟩

theorem discrimination_iff (f : Opportunity) (b : FactStatus) :
    discrimination.expected f b = .established ↔ b = .established ∧
      (f.promotion = .established ∨ f.grade = .established ∨ f.technicalTitle = .established ∨
       f.position = .established ∨ f.training = .established ∨ f.otherCovered = .established) := by
  simp only [discrimination, FactStatus.and_eq_established_iff, orYes]

theorem training (f : Opportunity) (b : FactStatus) :
    discrimination.expected {f with training := .established} b = b := by
  cases f.promotion <;> cases f.grade <;> cases f.technicalTitle <;>
    cases f.position <;> cases b <;> rfl

/-- 产期、法定产假、哺乳期分别核对，不能相互替换。 -/
@[legal_model] structure Periods where
  menstrual : FactStatus
  pregnant : FactStatus
  childbirth : FactStatus
  nursing : FactStatus
  lawfulMaternityLeave : FactStatus

@[legal_model] def special : LegalModel (Periods → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_007", "2023-01-01", 47, "2"⟩,
        "妇女在经期、孕期、产期、哺乳期受特殊保护。"⟩
     methods := [.literal]
     conclusion := "经期、孕期、产期、哺乳期任一成立即进入本款特殊保护。"
     scopeNote := "只判断保护期间，不据此决定排班、假期长度或合同终止日期。"
     externalFacts := ["四个生理期间实际所处状态。"] },
   fun p => p.menstrual.or (p.pregnant.or (p.childbirth.or p.nursing))⟩

theorem special_iff (p : Periods) :
    special.expected p = .established ↔ p.menstrual = .established ∨
      p.pregnant = .established ∨ p.childbirth = .established ∨ p.nursing = .established := by
  simp only [special, orYes]

/-- 同一项待遇处分的归因，逐个原因查明。怀孕归因并不要求在处分当日仍怀孕。 -/
@[legal_model] structure Reasons where
  marriage : FactStatus
  pregnancy : FactStatus
  leave : FactStatus
  breastfeeding : FactStatus
  otherCovered : FactStatus

@[legal_model] structure ActionFacts where
  payCut : FactStatus
  benefitCut : FactStatus
  promotionLimited : FactStatus
  gradeLimited : FactStatus
  titleLimited : FactStatus
  positionLimited : FactStatus
  dismissed : FactStatus
  unilateralRescission : FactStatus

@[legal_model] def adverse : LegalModel (Reasons → ActionFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_007", "2023-01-01", 48, "1"⟩,
        "用人单位不得因结婚、怀孕、产假、哺乳等情形，降低女职工的工资和福利待遇，限制女职工晋职、晋级、评聘专业技术职称和职务，辞退女职工，单方解除劳动（聘用）合同或者服务协议。"⟩
     methods := [.literal]
     conclusion := "降低工资或福利、限制列明晋升评聘、辞退或单方解除之一，且由婚育等事由造成，才命中本款。"
     scopeNote := "仅核同一项处分及其原因。不得把怀孕与处分同时发生当成已经查明因果。"
     externalFacts := ["待遇变化、受限事项、辞退、劳动或聘用合同或服务协议单方解除及其实际原因，其他原因是否依法涵盖。"] },
   fun r a =>
     let cause := r.marriage.or (r.pregnancy.or (r.leave.or (r.breastfeeding.or r.otherCovered)))
     let loss := a.payCut.or (a.benefitCut.or (a.promotionLimited.or (a.gradeLimited.or
       (a.titleLimited.or (a.positionLimited.or (a.dismissed.or a.unilateralRescission))))))
     cause.and loss⟩

theorem adverse_iff (r : Reasons) (a : ActionFacts) :
    adverse.expected r a = .established ↔
      (r.marriage = .established ∨ r.pregnancy = .established ∨ r.leave = .established ∨
       r.breastfeeding = .established ∨ r.otherCovered = .established) ∧
      (a.payCut = .established ∨ a.benefitCut = .established ∨ a.promotionLimited = .established ∨
       a.gradeLimited = .established ∨ a.titleLimited = .established ∨ a.positionLimited = .established ∨
       a.dismissed = .established ∨ a.unilateralRescission = .established) := by
  simp only [adverse, FactStatus.and_eq_established_iff, orYes]

theorem pay_cut_needs_cause (p : FactStatus) (a : ActionFacts) :
    adverse.expected ⟨.negated, p, .negated, .negated, .negated⟩
      {a with payCut := .established} = p := by
  cases p <;> rfl

@[legal_model] structure Expiry where
  due : FactStatus
  employerLawfulRescission : FactStatus
  employerLawfulTermination : FactStatus
  employeeLawfulRescissionRequest : FactStatus
  employeeLawfulTerminationRequest : FactStatus

@[legal_model] def throughLeave : LegalModel (Periods → Expiry → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_007", "2023-01-01", 48, "2"⟩,
        "女职工在怀孕以及依法享受产假期间，劳动（聘用）合同或者服务协议期满的，劳动（聘用）合同或者服务协议期限自动延续至产假结束。但是，用人单位依法解除、终止劳动（聘用）合同、服务协议，或者女职工依法要求解除、终止劳动（聘用）合同、服务协议的除外。"⟩
     methods := [.literal]
     conclusion := "劳动（聘用）合同或服务协议在怀孕或依法休产假时到期，自动延续至产假结束，排除单位依法解除、终止及女职工依法要求解除、终止。"
     scopeNote := "只判本款延续依据。一般到期本身不作单位依法终止的独立依据，不能由产假结束推出必然离职。"
     externalFacts := ["合同种类、期满、届时孕期及法定产假，各项行为或请求的存在及合法性分别核实。"] },
   fun p f => f.due.and ((p.pregnant.or p.lawfulMaternityLeave).and
     ((f.employerLawfulRescission.or f.employerLawfulTermination).or
       (f.employeeLawfulRescissionRequest.or f.employeeLawfulTerminationRequest)).not)⟩

theorem extension_iff (p : Periods) (f : Expiry) :
    throughLeave.expected p f = .established ↔ f.due = .established ∧
      (p.pregnant = .established ∨ p.lawfulMaternityLeave = .established) ∧
      ((f.employerLawfulRescission = .negated ∧ f.employerLawfulTermination = .negated) ∧
       (f.employeeLawfulRescissionRequest = .negated ∧ f.employeeLawfulTerminationRequest = .negated)) := by
  simp only [throughLeave, FactStatus.and_eq_established_iff, orYes, notYes, FactStatus.or_eq_negated_iff]

theorem requested_end (p : Periods) (f : Expiry) :
    throughLeave.expected p {f with employeeLawfulTerminationRequest := .established} = .negated := by
  simp only [throughLeave]
  cases f.employeeLawfulRescissionRequest <;>
    cases (f.employerLawfulRescission.or f.employerLawfulTermination) <;>
    cases (p.pregnant.or p.lawfulMaternityLeave) <;> cases f.due <;> rfl

theorem uncertain_exception (p : Periods) :
    throughLeave.expected {p with pregnant := .established}
      ⟨.established, .undetermined, .negated, .negated, .negated⟩ = .undetermined := rfl

/-- 另按劳动合同法核定第42条第4项的续延基础，并保留第2项工伤规则的转介。
第一分量只回答第4项是否命中，不合并其他续延事由，也不计算最终终止日。 -/
@[legal_model] def laborExpiry :
    LegalModel (Periods → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_018", "2013-07-01", 45, "1"⟩,
        "劳动合同期满，有本法第四十二条规定情形之一的，劳动合同应当续延至相应的情形消失时终止。但是，本法第四十二条第二项规定丧失或者部分丧失劳动能力劳动者的劳动合同的终止，按照国家有关工伤保险的规定执行。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_06_018", "2013-07-01", 42, "1.4"⟩,
        "（四）女职工在孕期、产期、哺乳期的；"⟩, .relatedProvision, "仅提取第4项三期。"⟩]
     conclusion := "仍在履行的劳动合同期满，核对孕产哺乳三期的续延事由，另标第2项工伤终止转介。"
     scopeNote := "限劳动合同。本条规定的相应情形消失与妇女权益保障法所指产假结束分开核对。"
     externalFacts := ["是否为存续至届满的劳动合同、三期事实、第42条第2项事实是否成立。"] },
   fun p due injury =>
     (due.and (p.pregnant.or (p.childbirth.or p.nursing)), due.and injury)⟩

theorem labor_ground_iff (p : Periods) (d i : FactStatus) :
    (laborExpiry.expected p d i).1 = .established ↔ d = .established ∧
      (p.pregnant = .established ∨ p.childbirth = .established ∨ p.nursing = .established) := by
  simp only [laborExpiry, FactStatus.and_eq_established_iff, orYes]

theorem nursing_after_leave (injury : FactStatus) :
    let p : Periods := ⟨.negated, .negated, .negated, .established, .negated⟩
    special.expected p = .established ∧
    throughLeave.expected p ⟨.established, .negated, .negated, .negated, .negated⟩ = .negated ∧
    laborExpiry.expected p .established injury = (.established, injury) := by
  cases injury <;> exact ⟨rfl, rfl, rfl⟩

theorem leave_and_childbirth (p : Periods) :
    let q := {p with lawfulMaternityLeave := .established, childbirth := .established}
    throughLeave.expected q ⟨.established, .negated, .negated, .negated, .negated⟩ = .established ∧
    laborExpiry.expected q .established .negated = (.established, .negated) := by
  simp only [throughLeave, laborExpiry]
  cases p.pregnant <;> exact ⟨rfl, rfl⟩

end CnLaw.Semantics.Social.WomenAtWork.EqualityAndExpiry
