import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Procedural.PeopleMediation.Organization
/-!
# 人民调解法第3、17、18、23、26条 · 调解意愿、权利保障与调解不成后的告知
2010-08-28 通过、公布，2011-01-01 施行，核对日期 2026-12-15。
https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201101/t20110101_781290.html
按同一民间纠纷分阶段取证。第18条受理前的申请指引与第26条调解不成时的维权告知内容不同。
-/

namespace CnLaw.Semantics.PeopleMediation.VoluntaryProcess
open CnLaw CnLaw.Organization

@[legal_auxiliary "纯三值逻辑析取消去，不涉及法律分类"]
private theorem or_pos (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "纯三值否定的真值条件"]
private theorem not_pos (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-- 告知向人民调解委员会申请，只生成一种可选择的指引。 -/
@[legal_model] def referral :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := mediationFamily.source .enacted2010 18 "1"
        "基层人民法院、公安机关对适宜通过人民调解方式解决的纠纷，可以在受理前告知当事人向人民调解委员会申请调解。"
     methods := [.literal]
     conclusion := "基层法院或者公安机关，纠纷适宜人民调解且尚未受理，可以作本条告知。"
     scopeNote := "只查告知权限，不由告知推导申请、调解同意或前置程序。"
     externalFacts := ["告知机关身份、适宜性和相对该机关受理的时点。"] },
   fun basicCourt police suitable beforeAcceptance =>
     (basicCourt.or police).and (suitable.and beforeAcceptance)⟩

theorem referral_iff (c p s b : FactStatus) :
    referral.expected c p s b = .established ↔
      (c = .established ∨ p = .established) ∧ s = .established ∧ b = .established := by
  simp only [referral, FactStatus.and_eq_established_iff, or_pos]

theorem before_acceptance :
    referral.expected .negated .established .established .established = .established ∧
    referral.expected .negated .established .established .negated = .negated ∧
    referral.expected .established .negated .undetermined .established = .undetermined := by decide

@[legal_source] def voluntary : LawSource.SourceText :=
  mediationFamily.source .enacted2010 3 "1.1"
    "（一）在当事人自愿、平等的基础上进行调解；"

@[legal_source] def partyChoice : LawSource.SourceText :=
  mediationFamily.source .enacted2010 23 "1.2"
    "（二）接受调解、拒绝调解或者要求终止调解；"

@[legal_model] structure Start where
  application : FactStatus
  committeeInitiative : FactStatus
  anyExpressRefusal : FactStatus
  allWilling : FactStatus
  equalFooting : FactStatus

/-- 第一项仅识别启动来源，第二项核对按该来源实际开展调解所需的意愿与平等条件。 -/
@[legal_model] def commencement : LegalModel (Start → FactStatus × FactStatus) :=
  ⟨{ source := mediationFamily.source .enacted2010 17 "1"
        "当事人可以向人民调解委员会申请调解；人民调解委员会也可以主动调解。当事人一方明确拒绝调解的，不得调解。"
     methods := [.literal, .systematic]
     supporting := [⟨voluntary, .relatedProvision, "主动调解仍受自愿、平等约束。"⟩,
       ⟨partyChoice, .relatedProvision, "拒绝或者要求终止是当事人权利。"⟩]
     conclusion := "当事人申请或委员会主动提出均为来源。任一方明确拒绝即阻断实际调解，另须查明各方自愿、平等。"
     scopeNote := "对当前时点取证。仅查启动来源及意愿、平等，不判断实体合法性或其他受理条件。"
     externalFacts := ["申请、委员会主动提出、任一方当下明确拒绝、各方自愿与调解地位平等分别核实。"] },
   fun f => let origin := f.application.or f.committeeInitiative
            (origin, f.anyExpressRefusal.not.and (origin.and (f.allWilling.and f.equalFooting)))⟩

theorem start_iff (s : Start) :
    (commencement.expected s).2 = .established ↔
      s.anyExpressRefusal = .negated ∧
        (s.application = .established ∨ s.committeeInitiative = .established) ∧
        s.allWilling = .established ∧ s.equalFooting = .established := by
  simp only [commencement, FactStatus.and_eq_established_iff, not_pos, or_pos]

theorem refusal_prevails (s : Start) :
    (commencement.expected {s with anyExpressRefusal := .established}).2 = .negated := rfl

theorem silence_not_consent :
    commencement.expected ⟨.established, .negated, .negated, .undetermined, .established⟩ =
      (.established, .undetermined) ∧
    commencement.expected ⟨.negated, .established, .negated, .established, .established⟩ =
      (.established, .established) ∧
    commencement.expected ⟨.negated, .established, .negated, .established, .negated⟩ =
      (.established, .negated) := by decide

theorem guidance_alone :
    referral.expected .established .negated .established .established = .established ∧
    commencement.expected ⟨.negated, .negated, .negated, .established, .established⟩ =
      (.negated, .negated) := by decide

/-- 每一项表示该项权利的行使机会受到保障。未要求公开不代表不能要求公开。 -/
@[legal_model] structure Freedoms where
  choose : FactStatus
  acceptMediator : FactStatus
  acceptProcess : FactStatus
  refuse : FactStatus
  requestEnd : FactStatus
  requestPublic : FactStatus
  requestPrivate : FactStatus
  expressViews : FactStatus
  voluntaryAgreement : FactStatus

@[legal_source] def mediator : LawSource.SourceText :=
  mediationFamily.source .enacted2010 23 "1.1"
    "（一）选择或者接受人民调解员；"

@[legal_source] def publicity : LawSource.SourceText :=
  mediationFamily.source .enacted2010 23 "1.3"
    "（三）要求调解公开进行或者不公开进行；"

@[legal_source] def selfDetermination : LawSource.SourceText :=
  mediationFamily.source .enacted2010 23 "1.4"
    "（四）自主表达意愿、自愿达成调解协议。"

@[legal_model] def protectedChoices : LegalModel (Freedoms → FactStatus) :=
  ⟨{ source := mediationFamily.source .enacted2010 23 "1" "当事人在人民调解活动中享有下列权利："
     methods := [.literal, .systematic]
     supporting := [⟨mediator, .relatedProvision, "选择、接受调解员。"⟩,
       ⟨partyChoice, .relatedProvision, "接受、拒绝和要求终止。"⟩,
       ⟨publicity, .relatedProvision, "可提出公开或不公开的要求。"⟩,
       ⟨selfDetermination, .relatedProvision, "表达和达成协议时的自主性。"⟩]
     conclusion := "每项权利都须保留，核对同一当事人能否自主选择各替代项。"
     scopeNote := "合取针对权利是否均受保障，不要求当事人同时做互斥选择，不推定公开请求当然获准。"
     externalFacts := ["分别查明每个选择的行使机会。未行使与被拒绝行使分别取证。"] },
   fun r => (r.choose.and r.acceptMediator).and
     ((r.acceptProcess.and (r.refuse.and r.requestEnd)).and
       ((r.requestPublic.and r.requestPrivate).and (r.expressViews.and r.voluntaryAgreement)))⟩

theorem rights_iff (r : Freedoms) :
    protectedChoices.expected r = .established ↔
      (r.choose = .established ∧ r.acceptMediator = .established) ∧
      (r.acceptProcess = .established ∧ r.refuse = .established ∧ r.requestEnd = .established) ∧
      (r.requestPublic = .established ∧ r.requestPrivate = .established) ∧
      r.expressViews = .established ∧ r.voluntaryAgreement = .established := by
  simp only [protectedChoices, FactStatus.and_eq_established_iff]

theorem ending_protected (r : Freedoms) (h : r.requestEnd = .negated) :
    protectedChoices.expected r ≠ .established := by
  intro hp
  have he := ((rights_iff r).mp hp).2.1.2.2
  rw [h] at he
  contradiction

theorem private_request_distinct :
    let r : Freedoms := ⟨.established, .established, .established, .established,
      .established, .established, .established, .established, .established⟩
    protectedChoices.expected r = .established ∧
      protectedChoices.expected {r with requestPrivate := .negated} = .negated ∧
      protectedChoices.expected {r with requestPrivate := .undetermined} = .undetermined := by decide

@[legal_source] def remedies : LawSource.SourceText :=
  mediationFamily.source .enacted2010 3 "1.3"
    "（三）尊重当事人的权利，不得因调解而阻止当事人依法通过仲裁、行政、司法等途径维护自己的权利。"

/-- 阻挠合法救济和调解不成时未履行积极义务分别判断。 -/
@[legal_model] structure Outcome where
  failed : FactStatus
  terminated : FactStatus
  advised : FactStatus
  obstructedRemedy : FactStatus

@[legal_model] def outstanding : LegalModel (Outcome → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := mediationFamily.source .enacted2010 26 "1"
        "人民调解员调解纠纷，调解不成的，应当终止调解，并依据有关法律、法规的规定，告知当事人可以依法通过仲裁、行政、司法等途径维护自己的权利。"
     methods := [.literal, .systematic]
     supporting := [⟨remedies, .relatedProvision, "第3条禁止阻碍依法维权，不以调解不成为条件。"⟩]
     conclusion := "依次核对调解不成但尚未终止、调解不成但尚未依法告知、因调解阻碍合法维权三个问题。"
     scopeNote := "未查明调解不成不因一方行使终止请求权而自动补足。告知范围依本案适用规范，不一概推定仲裁等途径均可用。"
     externalFacts := ["调解不成、已终止、已依法告知适用途径、因调解阻止依法维权。"] },
   fun f => (f.failed.and f.terminated.not, f.failed.and f.advised.not, f.obstructedRemedy)⟩

theorem pending_end_iff (f : Outcome) :
    (outstanding.expected f).1 = .established ↔
      f.failed = .established ∧ f.terminated = .negated := by
  simp only [outstanding, FactStatus.and_eq_established_iff, not_pos]

theorem pending_advice_iff (f : Outcome) :
    (outstanding.expected f).2.1 = .established ↔
      f.failed = .established ∧ f.advised = .negated := by
  simp only [outstanding, FactStatus.and_eq_established_iff, not_pos]

theorem independent_duties :
    outstanding.expected ⟨.established, .established, .negated, .negated⟩ =
      (.negated, .established, .negated) ∧
    outstanding.expected ⟨.established, .negated, .established, .negated⟩ =
      (.established, .negated, .negated) ∧
    outstanding.expected ⟨.undetermined, .negated, .negated, .negated⟩ =
      (.undetermined, .undetermined, .negated) := by decide

theorem access_before_failure (e a : FactStatus) :
    outstanding.expected ⟨.negated, e, a, .established⟩ =
      (.negated, .negated, .established) := rfl

end CnLaw.Semantics.PeopleMediation.VoluntaryProcess
