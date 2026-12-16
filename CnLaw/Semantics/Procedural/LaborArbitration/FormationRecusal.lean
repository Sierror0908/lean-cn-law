import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 劳动争议调解仲裁法第31–34条 · 仲裁庭组成通知、仲裁员回避与解聘
版本施行日 2008-05-01，核对日期 2026-12-15。
https://chinajob.mohrss.gov.cn/c/2022-07-15/356212.shtml
《劳动人事争议仲裁办案规则》（2017-07-01施行）https://hrss.sz.gov.cn/gkmlpt/content/5/5529/post_5529637.html
限同一劳动争议、同一仲裁庭。第31条独任资格及办案规则第56、57、62、65条作用域须另核。
期间按分别核定的工作日用时计，0含当日。只查已经进行的行为，不据缺少日期推定逾期。
-/

namespace CnLaw.Semantics.LaborArbitration.FormationRecusal
open CnLaw CnLaw.Organization

@[legal_auxiliary "析取三值事实的纯逻辑引理"]
private theorem or_pos (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_source] def workdays : LawSource.SourceText where
  provision := ⟨.pending "labor-arbitration-rules-2017" "劳动人事争议仲裁办案规则",
    "2017-07-01", 80, "1"⟩
  quotation := "本规则规定的“三日”、“五日”、“十日”指工作日，“十五日”、“四十五日”指自然日。"

@[legal_model] def composition : LegalModel (Nat → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_007", "2008-05-01", 31, "1"⟩,
       "劳动争议仲裁委员会裁决劳动争议案件实行仲裁庭制。仲裁庭由三名仲裁员组成，设首席仲裁员。简单劳动争议案件可以由一名仲裁员独任仲裁。"⟩
     methods := [.literal]
     conclusion := "三人组成须设首席，独任只在已具相应简单案件独任条件时可以采用。"
     scopeNote := "仅核对人数与首席要求。简单案件仍可组三人庭。集体争议特别组庭及简易处理的准入和决定另核。"
     externalFacts := ["核定名册人数、三人庭首席设置、按本法和适用办案规则独任条件是否具备。"] },
   fun count chaired soleAvailable =>
     if count = 3 then chaired else if count = 1 then soleAvailable else .negated⟩

theorem composition_iff (n : Nat) (c s : FactStatus) :
    composition.expected n c s = .established ↔
      (n = 3 ∧ c = .established) ∨ (n = 1 ∧ s = .established) := by
  by_cases h : n = 3
  · simp [composition, h]
  · by_cases h' : n = 1 <;> simp [composition, h, h']

theorem sole_not_compulsory :
    composition.expected 3 .established .established = .established ∧
    composition.expected 3 .negated .established = .negated ∧
    composition.expected 2 .established .established = .negated ∧
    composition.expected 1 .undetermined .undetermined = .undetermined ∧
    composition.expected 1 .negated .established = .established := by decide

@[legal_source] def formationRule : LawSource.SourceText where
  provision := ⟨.pending "labor-arbitration-rules-2017" "劳动人事争议仲裁办案规则",
    "2017-07-01", 37, "1"⟩
  quotation := "仲裁委员会应当在受理仲裁申请之日起五日内组成仲裁庭并将仲裁庭的组成情况书面通知当事人。"

/-- 已受理，两个天数均以受理为基准。工作日相同的先后顺序由通知对象是否确为已组之庭另证。 -/
@[legal_model] def formationNotice :
    LegalModel (Option Nat → Option Nat → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_007", "2008-05-01", 32, "1"⟩,
        "劳动争议仲裁委员会应当在受理仲裁申请之日起五日内将仲裁庭的组成情况书面通知当事人。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨formationRule, .relatedProvision, "组成与通知同一受理起点。"⟩,
       ⟨workdays, .relatedProvision, "规则第37条五日按工作日计算。"⟩]
     conclusion := "组庭与书面通知当事人均须在受理起五个工作日内，且所通知的为已组成的仲裁庭。"
     scopeNote := "检查已实施的组庭及通知，独立于名册本身是否合法。无日数时仍可凭其他确证否定。"
     externalFacts := ["受理至组庭、受理至通知的工作日数、是否书面、实际组庭后通知各当事人的内容与顺序。"] },
   fun formed notified written actual =>
     let order : FactStatus := match formed, notified with
       | some a, some b => .ofBool (decide (a ≤ b))
       | _, _ => .undetermined
     let timely : FactStatus := match notified with
       | some b => .ofBool (decide (b ≤ 5))
       | none => .undetermined
     let formedOnTime : FactStatus := match formed with
       | some a => .ofBool (decide (a ≤ 5))
       | none => .undetermined
     (written.and actual).and (formedOnTime.and (order.and timely))⟩

theorem notice_iff (a b : Nat) (w x : FactStatus) :
    formationNotice.expected (some a) (some b) w x = .established ↔
      (w = .established ∧ x = .established) ∧ a ≤ b ∧ b ≤ 5 := by
  simp only [formationNotice, FactStatus.and_eq_established_iff]
  by_cases ha : a ≤ 5 <;> by_cases hab : a ≤ b <;> by_cases hb : b ≤ 5 <;>
    simp [ha, hab, hb, FactStatus.ofBool] <;> omega

theorem no_restart :
    let m := fun a b => formationNotice.expected a b .established .established
    m (some 0) (some 0) = .established ∧ m (some 4) (some 5) = .established ∧
      m (some 5) (some 6) = .negated ∧ m (some 4) (some 3) = .negated ∧
      m none (some 5) = .undetermined ∧ m (some 6) none = .negated ∧
      formationNotice.expected (some 1) (some 2) .negated .established = .negated := by decide

@[legal_source] def kinship : LawSource.SourceText where
  provision := ⟨.registered "cn_09_007", "2008-05-01", 33, "1.1"⟩
  quotation := "（一）是本案当事人或者当事人、代理人的近亲属的；"

@[legal_source] def interest : LawSource.SourceText where
  provision := ⟨.registered "cn_09_007", "2008-05-01", 33, "1.2"⟩
  quotation := "（二）与本案有利害关系的；"

@[legal_source] def influence : LawSource.SourceText where
  provision := ⟨.registered "cn_09_007", "2008-05-01", 33, "1.3"⟩
  quotation := "（三）与本案当事人、代理人有其他关系，可能影响公正裁决的；"

@[legal_source] def contact : LawSource.SourceText where
  provision := ⟨.registered "cn_09_007", "2008-05-01", 33, "1.4"⟩
  quotation := "（四）私自会见当事人、代理人，或者接受当事人、代理人的请客送礼的。"

@[legal_model] structure Grounds where
  party : FactStatus
  kinOfParty : FactStatus
  kinOfAgent : FactStatus
  interested : FactStatus
  otherRelation : FactStatus
  possiblePrejudice : FactStatus
  privateMeeting : FactStatus
  acceptedHospitalityOrGifts : FactStatus

@[legal_model] def recusal : LegalModel (Grounds → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_007", "2008-05-01", 33, "1"⟩,
       "仲裁员有下列情形之一，应当回避，当事人也有权以口头或者书面方式提出回避申请："⟩
     methods := [.literal]
     supporting := [⟨kinship, .relatedProvision, "当事人本人或当事人、代理人的近亲属。"⟩,
       ⟨interest, .relatedProvision, "与本案有利害关系。"⟩,
       ⟨influence, .relatedProvision, "其他关系与可能影响公正须并存。"⟩,
       ⟨contact, .relatedProvision, "两类接触行为任一即可。"⟩]
     conclusion := "四项任一成立即有自行回避义务，亦有当事人口头或书面申请回避的根据。"
     scopeNote := "不以当事人实际申请为回避前提，不从一般关系直接推定可能影响公正。"
     externalFacts := ["同一仲裁员的身份、近亲属关系、案件利益、与当事人或代理人的其他关系及影响风险、私会或接受请客送礼。"] },
   fun g => ((g.party.or (g.kinOfParty.or g.kinOfAgent)).or g.interested).or
     ((g.otherRelation.and g.possiblePrejudice).or
       (g.privateMeeting.or g.acceptedHospitalityOrGifts))⟩

theorem grounds_iff (g : Grounds) :
    recusal.expected g = .established ↔
      ((g.party = .established ∨ g.kinOfParty = .established ∨ g.kinOfAgent = .established) ∨
       g.interested = .established) ∨
      (g.otherRelation = .established ∧ g.possiblePrejudice = .established) ∨
        g.privateMeeting = .established ∨ g.acceptedHospitalityOrGifts = .established := by
  simp only [recusal, FactStatus.and_eq_established_iff, or_pos]

theorem relationship_needs_risk (risk : FactStatus) :
    recusal.expected ⟨.negated, .negated, .negated, .negated, .established, risk,
      .negated, .negated⟩ = risk := by cases risk <;> rfl

theorem agent_kin_suffices (g : Grounds) (h : g.kinOfAgent = .established) :
    recusal.expected g = .established :=
  (grounds_iff g).mpr (Or.inl (Or.inl (Or.inr (Or.inr h))))

@[legal_source] def decisionRule : LawSource.SourceText where
  provision := ⟨.pending "labor-arbitration-rules-2017" "劳动人事争议仲裁办案规则",
    "2017-07-01", 11, "3"⟩
  quotation := "仲裁委员会应当在回避申请提出的三日内，以口头或者书面形式作出决定。以口头形式作出的，应当记入笔录。"

@[legal_model] structure Response where
  competent : FactStatus
  decisionDays : Option Nat
  oralDecision : FactStatus
  recorded : FactStatus
  writtenDecision : FactStatus
  oralNotice : FactStatus
  writtenNotice : FactStatus

@[legal_model] def handling : LegalModel (Response → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_007", "2008-05-01", 33, "2"⟩,
       "劳动争议仲裁委员会对回避申请应当及时作出决定，并以口头或者书面方式通知当事人。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨decisionRule, .relatedProvision, "口头决定另须记入笔录。"⟩,
       ⟨workdays, .relatedProvision, "申请提出起三工作日作出决定。"⟩]
     conclusion := "分别核对有权主体及时作出符合形式的决定、以口头或书面方式通知当事人。"
     scopeNote := "限已提出的回避申请，对已作决定以一种经核准的作出方式取证。三日检验仅及决定。申请时点、理由、暂停参与和紧急措施另核。"
     externalFacts := ["依规则第12条核定决定权限，申请至作决定的工作日数，决定方式、口头决定笔录、通知方式。"] },
   fun r =>
     let timely : FactStatus := match r.decisionDays with
       | some days => .ofBool (decide (days ≤ 3))
       | none => .undetermined
     ((r.competent.and timely).and
       (r.writtenDecision.or (r.oralDecision.and r.recorded)), r.oralNotice.or r.writtenNotice)⟩

theorem notice_methods (r : Response) :
    (handling.expected r).2 = .established ↔
      r.oralNotice = .established ∨ r.writtenNotice = .established := or_pos _ _

theorem decision_methods (r : Response) :
    (handling.expected r).1 = .established ↔
      (r.competent = .established ∧ ∃ d, r.decisionDays = some d ∧ d ≤ 3) ∧
      (r.writtenDecision = .established ∨
        r.oralDecision = .established ∧ r.recorded = .established) := by
  simp only [handling, FactStatus.and_eq_established_iff, or_pos]
  cases r.decisionDays with
  | none => simp
  | some d => by_cases h : d ≤ 3 <;> simp [h, FactStatus.ofBool]

theorem oral_record :
    let r : Response := ⟨.established, some 3, .established, .established,
      .negated, .established, .negated⟩
    handling.expected r = (.established, .established) ∧
    handling.expected {r with recorded := .negated} = (.negated, .established) ∧
    handling.expected {r with decisionDays := some 4} = (.negated, .established) ∧
    handling.expected {r with decisionDays := none} = (.undetermined, .established) ∧
    handling.expected {r with oralNotice := .negated} = (.established, .negated) := by decide

@[legal_model] def dismissal :
    LegalModel (Grounds → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_007", "2008-05-01", 34, "1"⟩,
        "仲裁员有本法第三十三条第四项规定情形，或者有索贿受贿、徇私舞弊、枉法裁决行为的，应当依法承担法律责任。劳动争议仲裁委员会应当将其解聘。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨contact, .relatedProvision, "转引第33条第4项，两类行为独立触发。"⟩]
     conclusion := "第33条第4项或本条另列任一行为触发依法承担责任和仲裁委解聘义务。"
     scopeNote := "仅检验共同触发条件，不推定具体责任性质、实际解聘或裁决无效。"
     externalFacts := ["同一仲裁员私会、接受请客送礼、索贿受贿、徇私舞弊、枉法裁决各自认定。"] },
   fun g bribery misconduct unlawfulAward =>
     (g.privateMeeting.or g.acceptedHospitalityOrGifts).or
       (bribery.or (misconduct.or unlawfulAward))⟩

theorem dismissal_iff (g : Grounds) (b m u : FactStatus) :
    dismissal.expected g b m u = .established ↔
      (g.privateMeeting = .established ∨ g.acceptedHospitalityOrGifts = .established) ∨
        b = .established ∨ m = .established ∨ u = .established := by
  simp only [dismissal, or_pos]

theorem contact_both (g : Grounds) (b m u : FactStatus)
    (h : g.privateMeeting.or g.acceptedHospitalityOrGifts = .established) :
    recusal.expected g = .established ∧ dismissal.expected g b m u = .established :=
  ⟨(grounds_iff g).mpr (Or.inr (Or.inr ((or_pos _ _).mp h))),
    (dismissal_iff g b m u).mpr (Or.inl ((or_pos _ _).mp h))⟩

theorem kinship_not_dismissal :
    let g : Grounds := ⟨.negated, .negated, .established, .negated,
      .negated, .negated, .negated, .negated⟩
    recusal.expected g = .established ∧
      dismissal.expected g .negated .negated .negated = .negated ∧
      dismissal.expected g .undetermined .negated .negated = .undetermined ∧
      dismissal.expected g .negated .negated .established = .established := by decide

end CnLaw.Semantics.LaborArbitration.FormationRecusal
