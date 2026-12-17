import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 邮政普遍服务中的邮件损失、查询和汇款退费
《中华人民共和国邮政法》2015-04-24 第二次修正，2015-04-24 施行。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_4a75c57f63864fc88e8ccfcca0e8c352.html
-/

namespace CnLaw.Semantics.Economic.PostalServices.LossAndInquiry
open CnLaw CnLaw.Organization

@[legal_auxiliary "三个事实值的合取展开，用于逐项核对外部事实"]
private theorem both (x y : FactStatus) :
    x.and y = .established ↔ x = .established ∧ y = .established := by
  cases x <;> cases y <;> decide

@[legal_auxiliary "三个事实值的析取展开，供多个条文的独立事由使用"]
private theorem either (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

@[legal_auxiliary "只展开已否定与未确定的区别"]
private theorem denial (x : FactStatus) :
    x.not = .established ↔ x = .negated := by cases x <;> decide

@[legal_source] def lossText : LawSource.SourceText :=
  ⟨⟨.registered "cn_05_006", "2015-04-24", 45, "3"⟩,
        "邮件的损失，是指邮件丢失、损毁或者内件短少。"⟩

@[legal_source] def outsideText : LawSource.SourceText :=
  ⟨⟨.registered "cn_05_006", "2015-04-24", 45, "2"⟩,
        "邮政普遍服务业务范围以外的邮件的损失赔偿，适用有关民事法律的规定。"⟩

/-- 邮件损失的两条法源路径。汇款另查，不以邮件损失三种事由限制。 -/
@[legal_model] structure MailRoutes where
  chapter : FactStatus
  civil : FactStatus

@[legal_model] def routes :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → MailRoutes) :=
  ⟨{ source := ⟨⟨.registered "cn_05_006", "2015-04-24", 45, "1"⟩,
        "邮政普遍服务业务范围内的邮件和汇款的损失赔偿，适用本章规定。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨outsideText, .relatedProvision, "范围外邮件转有关民事法律。"⟩,
       ⟨lossText, .relatedProvision, "邮件须有法定损失事由。"⟩]
     conclusion := "丢失、损毁或内件短少任一成立，再按是否属于普遍服务划分邮件损失赔偿路径。"
     scopeNote := "输入为邮件。排除快件，排除仅延误但无本款损失的情况。"
     externalFacts := ["是否属于普遍服务、丢失、损毁和内件短少。"] },
   fun universal lost damaged short =>
     let loss := lost.or (damaged.or short)
     ⟨universal.and loss, universal.not.and loss⟩⟩

theorem chapter_iff (u l d s : FactStatus) :
    (routes.expected u l d s).chapter = .established ↔
      u = .established ∧ (l = .established ∨ d = .established ∨ s = .established) := by
  simp only [routes, both, either]

theorem routes_exclusive (u l d s : FactStatus)
    (h : (routes.expected u l d s).civil = .established) :
    (routes.expected u l d s).chapter = .negated := by
  simp only [routes, both, denial] at h
  rw [h.1]
  rfl

@[legal_model] def ordinaryExemption : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_006", "2015-04-24", 46, "1"⟩,
        "邮政企业对平常邮件的损失不承担赔偿责任。但是，邮政企业因故意或者重大过失造成平常邮件损失的除外。"⟩
     methods := [.literal]
     conclusion := "平常邮件已发生损失时，企业故意或者重大过失致损均排除该免责。"
     scopeNote := "限已进入本章的平常邮件损失。免责被排除不直接给出赔偿额。"
     externalFacts := ["企业故意致损、重大过失致损两个因果判断。"] },
   fun intent gross => (intent.or gross).not⟩

theorem ordinary_iff (i g : FactStatus) :
    ordinaryExemption.expected i g = .established ↔ i = .negated ∧ g = .negated := by
  cases i <;> cases g <;> decide

theorem gross_defeats_exemption (i : FactStatus) :
    ordinaryExemption.expected i .established = .negated := by cases i <;> rfl

@[legal_source] def noticeText : LawSource.SourceText :=
  ⟨⟨.registered "cn_05_006", "2015-04-24", 47, "2"⟩,
        "邮政企业应当在营业场所的告示中和提供给用户的给据邮件单据上，以足以引起用户注意的方式载明前款规定。"⟩

@[legal_model] def barOnLimit :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_006", "2015-04-24", 47, "3"⟩,
        "邮政企业因故意或者重大过失造成给据邮件损失，或者未履行前款规定义务的，无权援用本条第一款的规定限制赔偿责任。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨noticeText, .relatedProvision, "两处都须以足以引起注意的方式载明规定。"⟩]
     conclusion := "故意或重大过失致损、营业场所告示或单据任一提示义务未履行，均不得援用第一款限责。"
     scopeNote := "限本章给据邮件损失。仅判断第三款禁止，不直接判决实际损失全赔。"
     externalFacts := ["两种过错致损事实、两处载明内容和提示方式是否分别充分。"] },
   fun intent gross site slip => (intent.or gross).or (site.not.or slip.not)⟩

theorem limit_bar_iff (i g a b : FactStatus) :
    barOnLimit.expected i g a b = .established ↔
      (i = .established ∨ g = .established) ∨ (a = .negated ∨ b = .negated) := by
  simp only [barOnLimit, either, denial]

theorem missing_slip (i g a : FactStatus) :
    barOnLimit.expected i g a .negated = .established := by
  exact (limit_bar_iff ..).2 (.inr (.inr rfl))

/-- 金额单位为分。保留分数分子与正分母，暂不舍入。 -/
@[legal_model] structure FenRatio where
  numerator : Nat
  denominator : { d : Nat // 0 < d }

@[legal_model] def insuredFormula :
    LegalModel (Bool → Nat → { v : Nat // 0 < v } → Nat → FenRatio) :=
  ⟨{ source := ⟨⟨.registered "cn_05_006", "2015-04-24", 47, "1.1"⟩,
        "（一）保价的给据邮件丢失或者全部损毁的，按照保价额赔偿；部分损毁或者内件短少的，按照保价额与邮件全部价值的比例对邮件的实际损失予以赔偿。"⟩
     methods := [.literal]
     conclusion := "丢失或全部损毁按保价额，部分损毁或短少按保价额乘实际损失除以邮件全部价值。"
     scopeNote := "第一款第1项的独立算式。给据邮件已保价，全部价值为正。不据此判断可否限责。"
     assumptions := ["首参为真指丢失或全部损毁，为假指部分损毁或内件短少。金额均为分。"]
     externalFacts := ["已核损失分类、保价额、邮件全部价值、实际损失。"] },
   fun total cover value loss =>
     if total then ⟨cover, ⟨1, by decide⟩⟩ else ⟨cover * loss, value⟩⟩

theorem full_loss_independent (c l : Nat) (v : { x : Nat // 0 < x }) :
    (insuredFormula.expected true c v l).numerator = c ∧
    (insuredFormula.expected true c v l).denominator.val = 1 := ⟨rfl, rfl⟩

theorem half_fen_preserved :
    (insuredFormula.expected false 100 ⟨200, by decide⟩ 1).numerator = 100 ∧
    (insuredFormula.expected false 100 ⟨200, by decide⟩ 1).denominator.val = 200 := by decide

@[legal_model] def uninsuredFormula : LegalModel (Bool → Nat → Nat → Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_006", "2015-04-24", 47, "1.2"⟩,
        "（二）未保价的给据邮件丢失、损毁或者内件短少的，按照实际损失赔偿，但最高赔偿额不超过所收取资费的三倍；挂号信件丢失、损毁的，按照所收取资费的三倍予以赔偿。"⟩
     methods := [.literal]
     conclusion := "未保价通常按实际损失与三倍资费的较低值。挂号信件丢失、损毁直接按三倍资费。"
     scopeNote := "仅第一款第2项算式，须另核免责及限责禁止。挂号信件仅内件短少不进固定额分支。"
     assumptions := ["首参为真仅指已核实的挂号信件丢失或损毁，金额为分。"]
     externalFacts := ["邮件种类和损失类型、实收资费及实际损失。"] },
   fun registeredLossOrDamage fee loss =>
     if registeredLossOrDamage then 3 * fee else min loss (3 * fee)⟩

theorem formulas_differ_iff (f l : Nat) :
    uninsuredFormula.expected false f l < uninsuredFormula.expected true f l ↔ l < 3 * f := by
  change min l (3 * f) < 3 * f ↔ l < 3 * f
  omega

theorem cap_boundary :
    uninsuredFormula.expected false 100 299 = 299 ∧
    uninsuredFormula.expected true 100 299 = 300 ∧
    uninsuredFormula.expected false 100 300 = 300 ∧
    uninsuredFormula.expected false 100 301 = 300 := by decide

@[legal_source] def naturalText : LawSource.SourceText :=
  ⟨⟨.registered "cn_05_006", "2015-04-24", 48, "1.2"⟩,
        "（二）所寄物品本身的自然性质或者合理损耗；"⟩

@[legal_source] def partyText : LawSource.SourceText :=
  ⟨⟨.registered "cn_05_006", "2015-04-24", 48, "1.3"⟩,
        "（三）寄件人、收件人的过错。"⟩

@[legal_model] def recordedExemption :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_006", "2015-04-24", 48, "1.1"⟩,
        "（一）不可抗力，但因不可抗力造成的保价的给据邮件的损失除外；"⟩
     methods := [.literal, .systematic]
     supporting := [⟨naturalText, .relatedProvision, "第2项自然性质或合理损耗。"⟩,
       ⟨partyText, .relatedProvision, "第3项寄件人或收件人过错。"⟩]
     conclusion := "保价排除不可抗力免责。自然性质、合理损耗、寄件人或收件人过错致损各自仍可独立支持免责。"
     scopeNote := "本章给据邮件，各事由输入均指足以独立致损的已评定原因，不拆分混合过错责任。"
     externalFacts := ["保价和各项原因与损失的因果关系。"] },
   fun insured force nature wear sender recipient =>
     (force.and insured.not).or ((nature.or wear).or (sender.or recipient))⟩

theorem exemption_iff (i f n w s r : FactStatus) :
    recordedExemption.expected i f n w s r = .established ↔
      (f = .established ∧ i = .negated) ∨
      ((n = .established ∨ w = .established) ∨ s = .established ∨ r = .established) := by
  simp only [recordedExemption, either, both, denial]

theorem force_alone (i : FactStatus) :
    recordedExemption.expected i .established .negated .negated .negated .negated = i.not := by
  cases i <;> rfl

@[legal_model] def inquiry :
    LegalModel (Bool → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_006", "2015-04-24", 49, "1"⟩,
        "用户交寄给据邮件后，对国内邮件可以自交寄之日起一年内持收据向邮政企业查询，对国际邮件可以自交寄之日起一百八十日内持收据向邮政企业查询。"⟩
     methods := [.literal]
     conclusion := "给据邮件持收据查询，国内以交寄起一年为限，国际以交寄起一百八十日为限。"
     scopeNote := "只查本款用户查询路径，邮件国内或国际属性已知。"
     externalFacts := ["国际属性、持收据、是否在交寄起一年内、是否在交寄起一百八十日内。"] },
   fun international receipt withinYear within180 =>
     receipt.and (if international then within180 else withinYear)⟩

theorem after_180_within_year :
    inquiry.expected false .established .established .negated = .established ∧
    inquiry.expected true .established .established .negated = .negated := by decide

/-- 已受理查询。分别输出告知期限天数与查复期满时是否触发转致。 -/
@[legal_model] structure MailReply where
  days : Nat
  referTo47 : FactStatus

@[legal_model] def reply : LegalModel (Bool → Bool → FactStatus → FactStatus → MailReply) :=
  ⟨{ source := ⟨⟨.registered "cn_05_006", "2015-04-24", 49, "2"⟩,
        "查询国际邮件或者查询国务院邮政管理部门规定的边远地区的邮件的，邮政企业应当自用户查询之日起六十日内将查询结果告知用户；查询其他邮件的，邮政企业应当自用户查询之日起三十日内将查询结果告知用户。查复期满未查到邮件的，邮政企业应当依照本法第四十七条的规定予以赔偿。"⟩
     methods := [.literal]
     conclusion := "国际或规定边远地区邮件六十日内告知，其他三十日内。相应查复期满未查到时转第47条。"
     scopeNote := "仅给据邮件有效查询，输出自用户查询起算的法定日数，期满事实由外部按该期限核定。"
     externalFacts := ["国际属性和规定边远地区属性已知，所选查复期是否届满、届满时是否查到。"] },
   fun international remote expired found =>
     ⟨if international || remote then 60 else 30, expired.and found.not⟩⟩

theorem longer_reply_iff (i r : Bool) (e f : FactStatus) :
    (reply.expected i r e f).days = 60 ↔ i = true ∨ r = true := by
  cases i <;> cases r <;> simp [reply]

theorem domestic_reply :
    (reply.expected false false .negated .negated).days = 30 ∧
    (reply.expected false false .negated .negated).referTo47 = .negated := by decide

theorem referral_iff (i r : Bool) (e f : FactStatus) :
    (reply.expected i r e f).referTo47 = .established ↔ e = .established ∧ f = .negated := by
  simp only [reply, both, denial]

@[legal_model] def lapse :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_006", "2015-04-24", 49, "3"⟩,
        "用户在本条第一款规定的查询期限内未向邮政企业查询又未提出赔偿要求的，邮政企业不再承担赔偿责任。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨inquiry.reading.source, .relatedProvision, "查询和索赔都检查同一查询期间。"⟩]
     conclusion := "期间已满，且期间内既未查询又未要求赔偿，才触发本款不再承担赔偿责任。"
     scopeNote := "限给据邮件，不将本款移用于第50条汇款。"
     externalFacts := ["相应查询期是否届满、期内有效查询及期内提出赔偿要求的事实。"] },
   fun expired queried claimed => expired.and (queried.not.and claimed.not)⟩

theorem lapse_iff (e q c : FactStatus) :
    lapse.expected e q c = .established ↔
      e = .established ∧ q = .negated ∧ c = .negated := by
  simp only [lapse, both, denial]

theorem claim_without_inquiry :
    lapse.expected .established .negated .established = .negated ∧
    lapse.expected .established .negated .undetermined = .undetermined := by decide

/-- 汇款人查询路径、告知期限、退费触发和触发后的退还总额分列。 -/
@[legal_model] structure Remittance where
  inquiryAvailable : FactStatus
  days : Nat
  refundDue : FactStatus
  principalAndFees : Nat

@[legal_model] def remit :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Nat → Nat → Remittance) :=
  ⟨{ source := ⟨⟨.registered "cn_05_006", "2015-04-24", 50, "1"⟩,
        "邮政汇款的汇款人自汇款之日起一年内，可以持收据向邮政企业查询。邮政企业应当自用户查询之日起二十日内将查询结果告知汇款人。查复期满未查到汇款的，邮政企业应当向汇款人退还汇款和汇款费用。"⟩
     methods := [.literal]
     supporting := [⟨routes.reading.source, .relatedProvision, "只限普遍服务范围内的邮政汇款。"⟩]
     conclusion := "汇款起一年内持收据查询。已按此查询的，自查询起二十日内告知。期满未查到时退还汇款和汇款费用。"
     scopeNote := "对汇款人已提出的查询检查该路径，金额为触发时的应退总额，不是无条件给付。"
     externalFacts := ["持收据、汇款起一年内、该次查询二十日查复期是否已满及届满时是否查到、汇款与费用分值。"] },
   fun receipt withinYear expired found principal fees =>
     let valid := receipt.and withinYear
     ⟨valid, 20, valid.and (expired.and found.not), principal + fees⟩⟩

theorem refund_iff (r y e f : FactStatus) (p c : Nat) :
    (remit.expected r y e f p c).refundDue = .established ↔
      (r = .established ∧ y = .established) ∧ e = .established ∧ f = .negated := by
  simp only [remit, both, denial]

theorem includes_fee (p c : Nat) (h : 0 < c) :
    let x := remit.expected .established .established .established .negated p c
    x.days = 20 ∧ x.refundDue = .established ∧ p < x.principalAndFees := by
  exact ⟨rfl, rfl, Nat.lt_add_of_pos_right h⟩

end CnLaw.Semantics.Economic.PostalServices.LossAndInquiry
