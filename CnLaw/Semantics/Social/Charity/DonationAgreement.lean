import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Social.Charity.Fundraising

/-!
# 慈善捐赠的协议履行、困难例外与双向救济
《中华人民共和国慈善法》（2024-09-05 施行）。
https://mzt.fj.gov.cn/mgj/flfg/202409/t20240906_6513071.htm

第39–42、56条，2023年修正文本。每次只核同一笔捐赠和同一项请求。
将可不再履行、违反协议逾期未交付及拒不交付分开。支付令另查民事诉讼法第225条。
-/

namespace CnLaw.Semantics.Charity.DonationAgreement
open CnLaw CnLaw.Organization

/-- 输出签订书面协议义务以及该义务已触发但尚未签订的状态。 -/
@[legal_model] def writtenForm :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨.fromFamily CharityFundraising.family .v2023 39 "1",
        "慈善组织接受捐赠，捐赠人要求签订书面捐赠协议的，慈善组织应当与捐赠人签订书面捐赠协议。"⟩
     methods := [.literal]
     conclusion := "慈善组织接受捐赠与捐赠人要求书面协议共同触发签订义务。另核是否仍未签订。"
     scopeNote := "不推定所有捐赠须书面，也不判协议已经成立或无效。第37条经营性活动另查。"
     externalFacts := ["慈善组织接受捐赠、捐赠人要求书面协议、双方已签书面协议。"] },
   fun accepts request signed =>
     let duty := accepts.and request
     (duty, duty.and signed.not)⟩

theorem signature_pending (a r s : FactStatus) :
    (writtenForm.expected a r s).2 = .established ↔
      (a = .established ∧ r = .established) ∧ s = .negated := by
  cases a <;> cases r <;> cases s <;> decide

theorem uncertain_signature :
    writtenForm.expected .established .established .undetermined =
      (.established, .undetermined) := by decide

@[legal_model] def conflictedDesignation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨.fromFamily CharityFundraising.family .v2023 40 "1",
        "捐赠人与慈善组织约定捐赠财产的用途和受益人时，不得指定或者变相指定捐赠人的利害关系人作为受益人。"⟩
     methods := [.literal]
     conclusion := "约定用途和受益人时，直接指定与变相指定均受限制，须指向捐赠人的利害关系人。"
     scopeNote := "限定捐赠人与慈善组织的约定，慈善信托另查第46条。"
     externalFacts := ["订约场景、候选人与捐赠人的利害关系、直接和变相指定事实。"] },
   fun setting related direct indirect => setting.and (related.and (direct.or indirect))⟩

theorem indirect_counts (d : FactStatus) :
    conflictedDesignation.expected .established .established d .established = .established := by
  cases d <;> rfl

theorem relationship_needed (d i : FactStatus) :
    conflictedDesignation.expected .established .negated d i = .negated := by rfl

/-- 分别核对公开承诺后、书面签订后出现的显著经济恶化及向对应地点报告的事实。
报告指向该地点县级以上人民政府民政部门。公开承诺不预设媒体形式。 -/
@[legal_model] structure Hardship where
  afterPublicPromise : FactStatus
  afterSigning : FactStatus
  businessSeverelyAffected : FactStatus
  familySeverelyAffected : FactStatus
  reportedAtPromise : FactStatus
  reportedAtSigning : FactStatus
  explainedPublicly : FactStatus

@[legal_model] def mayStop : LegalModel (Hardship → FactStatus) :=
  ⟨{ source := ⟨.fromFamily CharityFundraising.family .v2023 41 "2",
        "捐赠人公开承诺捐赠或者签订书面捐赠协议后经济状况显著恶化，严重影响其生产经营或者家庭生活的，经向公开承诺捐赠地或者书面捐赠协议签订地的县级以上人民政府民政部门报告并向社会公开说明情况后，可以不再履行捐赠义务。"⟩
     methods := [.literal]
     conclusion := "须在公开承诺或签订书面协议之后显著恶化，严重影响生产经营或家庭生活，向法定地点之一报告并向社会公开说明。"
     scopeNote := "只判断本款可以不再履行的条件。不得径认已行使权利，不推定既往违约责任消灭。"
     externalFacts := ["同一次显著恶化与两种行为各自的先后、两类严重影响及因果关系、法定地点与层级的民政报告、向社会公开说明。"] },
   fun h => (h.afterPublicPromise.or h.afterSigning).and
     ((h.businessSeverelyAffected.or h.familySeverelyAffected).and
       ((h.reportedAtPromise.or h.reportedAtSigning).and h.explainedPublicly))⟩

theorem hardship_iff (h : Hardship) :
    mayStop.expected h = .established ↔
      (h.afterPublicPromise = .established ∨ h.afterSigning = .established) ∧
      (h.businessSeverelyAffected = .established ∨ h.familySeverelyAffected = .established) ∧
      (h.reportedAtPromise = .established ∨ h.reportedAtSigning = .established) ∧
      h.explainedPublicly = .established := by
  have hOr (x y : FactStatus) :
      x.or y = .established ↔ x = .established ∨ y = .established := by
    cases x <;> cases y <;> decide
  simp only [mayStop, FactStatus.and_eq_established_iff, hOr]

theorem report_without_explanation (x : FactStatus) :
    mayStop.expected ⟨.negated, .established, .negated, .established, .negated,
      .established, x⟩ = x := by cases x <;> rfl

theorem neither_location (b f : FactStatus) :
    mayStop.expected ⟨.established, .established, b, f, .negated, .negated,
      .established⟩ = .negated := by cases b <;> cases f <;> rfl

theorem earlier_deterioration (b f : FactStatus) :
    mayStop.expected ⟨.negated, .negated, b, f, .established, .established,
      .established⟩ = .negated := by rfl

/-- 违约须按请求时的协议、到期事实和实际适用的抗辩核定。媒体承诺与第2款的公开承诺有别。 -/
@[legal_model] structure Delivery where
  properRecipient : FactStatus
  breach : FactStatus
  overdueUndelivered : FactStatus
  publicMedia : FactStatus
  written : FactStatus
  firstThreePurposes : FactStatus
  refusal : FactStatus

/-- 第一项为要求交付，第二项为拒不交付后的司法救济入口。 -/
@[legal_model] def demand : LegalModel (Delivery → FactStatus × FactStatus) :=
  ⟨{ source := ⟨.fromFamily CharityFundraising.family .v2023 41 "1",
        "捐赠人应当按照捐赠协议履行捐赠义务。捐赠人违反捐赠协议逾期未交付捐赠财产，有下列情形之一的，慈善组织或者其他接受捐赠的人可以要求交付；捐赠人拒不交付的，慈善组织和其他接受捐赠的人可以依法向人民法院申请支付令或者提起诉讼："⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨.fromFamily CharityFundraising.family .v2023 41 "1.1",
          "（一）捐赠人通过广播、电视、报刊、互联网等媒体公开承诺捐赠的；"⟩,
         .relatedProvision, "媒体公开承诺为独立路径，媒体例举不封闭。"⟩,
       ⟨⟨.fromFamily CharityFundraising.family .v2023 41 "1.2",
          "（二）捐赠财产用于本法第三条第一项至第三项规定的慈善活动，并签订书面捐赠协议的。"⟩,
         .relatedProvision, "另一条路径要求用途及书面形式兼备。"⟩,
       ⟨mayStop.reading.source, .relatedProvision, "认定违反捐赠协议前须核查例外及其实际行使。"⟩]
     conclusion := "对违反协议逾期未交付，适格接受人具备两项路径之一可要求交付。拒不交付再进入依法申请支付令或起诉的审查。"
     scopeNote := "不以提出要求代替拒不交付。只判本款特别救济，不排除民法典第660条等独立请求基础。"
     externalFacts := ["请求人为慈善组织或其他接受人、协议违反、逾期未交付、媒体公开承诺、书面协议、用途是否属第3条前三项、拒不交付。"] },
   fun d =>
     let route := d.publicMedia.or (d.written.and d.firstThreePurposes)
     let ask := d.properRecipient.and (d.breach.and (d.overdueUndelivered.and route))
     (ask, ask.and d.refusal)⟩

theorem delivery_iff (d : Delivery) :
    (demand.expected d).1 = .established ↔
      d.properRecipient = .established ∧ d.breach = .established ∧
      d.overdueUndelivered = .established ∧ (d.publicMedia = .established ∨
        d.written = .established ∧ d.firstThreePurposes = .established) := by
  have hOr (x y : FactStatus) :
      x.or y = .established ↔ x = .established ∨ y = .established := by
    cases x <;> cases y <;> decide
  simp only [demand, FactStatus.and_eq_established_iff, hOr]

theorem refusal_step (d : Delivery) :
    (demand.expected d).2 = .established ↔
      (demand.expected d).1 = .established ∧ d.refusal = .established :=
  FactStatus.and_eq_established_iff _ _

theorem written_alone (r : FactStatus) :
    demand.expected ⟨.established, .established, .established, .negated,
      .established, .negated, r⟩ = (.negated, .negated) := by rfl

theorem independent_media (r : FactStatus) :
    demand.expected ⟨.established, .established, .established, .established,
      .negated, .negated, r⟩ = (.established, r) := by cases r <;> rfl

theorem no_breach (p : FactStatus) :
    demand.expected ⟨.established, .negated, .established, p, .established,
      .established, .established⟩ = (.negated, .negated) := by rfl

@[legal_model] def paymentOrder :
    LegalModel (Delivery → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := demand.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_09_003", "2024-01-01", 225, "1"⟩,
          "债权人请求债务人给付金钱、有价证券，符合下列条件的，可以向有管辖权的基层人民法院申请支付令："⟩,
         .companionNorm, "限定申请支付令的给付标的。"⟩,
       ⟨⟨⟨.registered "cn_09_003", "2024-01-01", 225, "1.1"⟩,
          "（一）债权人与债务人没有其他债务纠纷的；"⟩, .companionNorm, "另核其他债务纠纷。"⟩,
       ⟨⟨⟨.registered "cn_09_003", "2024-01-01", 225, "1.2"⟩,
          "（二）支付令能够送达债务人的。"⟩, .companionNorm, "另核送达可能。"⟩]
     conclusion := "在本款救济入口成立时，支付令分支还须为金钱或有价证券给付、无其他债务纠纷且可送达。"
     scopeNote := "以有管辖权的基层人民法院为前提，申请书、其他程序条件和法院裁定另核。"
     externalFacts := ["请求给付金钱或有价证券、当事人之间有无其他债务纠纷、支付令可否送达债务人。"] },
   fun d moneyOrSecurities otherDispute deliverable =>
     (demand.expected d).2.and (moneyOrSecurities.and (otherDispute.not.and deliverable))⟩

theorem order_iff (d : Delivery) (m o s : FactStatus) :
    paymentOrder.expected d m o s = .established ↔
      (demand.expected d).2 = .established ∧ m = .established ∧
      o = .negated ∧ s = .established := by
  have hn (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  simp only [paymentOrder, FactStatus.and_eq_established_iff, hn]

theorem specific_goods :
    let d : Delivery := ⟨.established, .established, .established, .negated,
      .established, .established, .established⟩
    (demand.expected d).2 = .established ∧
      paymentOrder.expected d .negated .negated .established = .negated ∧
      paymentOrder.expected d .established .negated .established = .established := by decide

/-- 仅查确需变更时两个来源各自的程序要件，可能同时适用。 -/
@[legal_model] def changeOfUse :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨.fromFamily CharityFundraising.family .v2023 56 "1",
        "慈善组织开展慈善活动，应当依照法律法规和章程的规定，按照募捐方案或者捐赠协议使用捐赠财产。慈善组织确需变更募捐方案规定的捐赠财产用途的，应当报原备案的民政部门备案；确需变更捐赠协议约定的捐赠财产用途的，应当征得捐赠人同意。"⟩
     methods := [.literal]
     conclusion := "确需改变募捐方案用途时查原备案民政部门备案，确需改变协议用途时查捐赠人同意，两项分别判断。"
     scopeNote := "两项分别输出已触发且已履行。不从单项符合推定整体变更合法。"
     externalFacts := ["分别确需变更募捐方案或协议用途、向原备案机关备案、捐赠人已同意。"] },
   fun plan agreement filed consent => (plan.and filed, agreement.and consent)⟩

theorem filing_and_consent (c : FactStatus) :
    changeOfUse.expected .established .established .established c = (.established, c) := by
  cases c <;> rfl

theorem both_changes (f c : FactStatus) :
    changeOfUse.expected .established .established f c = (.established, .established) ↔
      f = .established ∧ c = .established := by cases f <;> cases c <;> decide

@[legal_model] def donorRemedy :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨.fromFamily CharityFundraising.family .v2023 42 "2",
        "慈善组织违反捐赠协议约定的用途，滥用捐赠财产的，捐赠人有权要求其改正；拒不改正的，捐赠人可以向县级以上人民政府民政部门投诉、举报或者向人民法院提起诉讼。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨changeOfUse.reading.source, .relatedProvision, "按依法变更后的有效约定核查用途。"⟩]
     conclusion := "慈善组织违反协议用途且滥用财产，捐赠人可要求改正。拒不改正再进入投诉、举报或起诉路径。"
     scopeNote := "投诉举报指向县级以上政府民政部门，诉讼指向人民法院。第1款资料权利另核。"
     externalFacts := ["慈善组织违反协议用途、滥用捐赠财产、拒不改正。"] },
   fun departed misuse refused =>
     let correct := departed.and misuse
     (correct, correct.and refused)⟩

theorem escalation_iff (v m r : FactStatus) :
    (donorRemedy.expected v m r).2 = .established ↔
      (v = .established ∧ m = .established) ∧ r = .established := by
  simp only [donorRemedy, FactStatus.and_eq_established_iff]

theorem unresolved_refusal :
    donorRemedy.expected .established .established .undetermined =
      (.established, .undetermined) := by decide

end CnLaw.Semantics.Charity.DonationAgreement
