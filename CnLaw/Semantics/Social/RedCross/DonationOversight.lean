import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 红十字会捐赠票据、专项监督、独立审计和信息公开
《中华人民共和国红十字会法》2017-02-24 修订，2017-05-08 施行。
https://wjw.wuxi.gov.cn/doc/2023/02/03/3874847.shtml
-/

namespace CnLaw.Semantics.Social.RedCross.DonationOversight
open CnLaw CnLaw.Organization

@[legal_auxiliary "展开三值合取的真值表，供下列各组并列要件使用"]
private theorem both (a b : FactStatus) :
    a.and b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "展开三值析取的真值表，供下列各组选择要件使用"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "反向条件要求相反事实确已排除，未核实的输入不能充当否定"]
private theorem absent (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-- 限红十字会依法接受的一笔捐赠。票据须为财政部门统一监（印）制的公益事业捐赠票据。 -/
@[legal_model] structure Donation where
  anonymous : FactStatus
  waivedReceipt : FactStatus
  recorded : FactStatus
  properReceipt : FactStatus

/-- 特殊情形的记录义务和普通情形下明确的未开票缺口分别输出。 -/
@[legal_model] structure ReceiptCheck where
  recordDue : FactStatus
  missingRecord : FactStatus
  ordinaryReceiptLapse : FactStatus

@[legal_model] def receipts : LegalModel (Donation → ReceiptCheck) :=
  ⟨{ source := ⟨⟨.registered "cn_06_009", "2017-05-08", 20, "1"⟩,
        "红十字会依法接受自然人、法人以及其他组织捐赠的款物，应当向捐赠人开具由财政部门统一监（印）制的公益事业捐赠票据。捐赠人匿名或者放弃接受捐赠票据的，红十字会应当做好相关记录。"⟩
     methods := [.literal]
     conclusion := "匿名或放弃接受票据引出记录义务。实名且未放弃时，记录不能代替依法开票。"
     scopeNote := "只对非匿名、未放弃者核算未依法开票的普通路径，不推定特殊情形下记录即免除其他义务。"
     externalFacts := ["匿名、放弃接受票据、相关记录，以及是否向该捐赠人依法开具合格票据。"] },
   fun d =>
     let special := d.anonymous.or d.waivedReceipt
     ⟨special, special.and d.recorded.not, special.not.and d.properReceipt.not⟩⟩

theorem missing_record_iff (d : Donation) :
    (receipts.expected d).missingRecord = .established ↔
      (d.anonymous = .established ∨ d.waivedReceipt = .established) ∧
      d.recorded = .negated := by
  simp only [receipts, both, either, absent]

theorem ordinary_lapse_iff (d : Donation) :
    (receipts.expected d).ordinaryReceiptLapse = .established ↔
      (d.anonymous = .negated ∧ d.waivedReceipt = .negated) ∧
      d.properReceipt = .negated := by
  have neither (a b : FactStatus) :
      a.or b = .negated ↔ a = .negated ∧ b = .negated := by
    cases a <;> cases b <;> decide
  simp only [receipts, both, absent, neither]

theorem waiver_requires_record (a i : FactStatus) :
    (receipts.expected ⟨a, .established, .negated, i⟩).missingRecord =
      .established := by
  exact (missing_record_iff _).mpr ⟨.inr rfl, rfl⟩

theorem anonymous_recorded (w i : FactStatus) :
    (receipts.expected ⟨.established, w, .established, i⟩).recordDue = .established ∧
    (receipts.expected ⟨.established, w, .established, i⟩).missingRecord = .negated :=
  ⟨rfl, rfl⟩

theorem waiver_unresolved (i : FactStatus) :
    (receipts.expected ⟨.negated, .undetermined, .negated, i⟩).missingRecord =
      .undetermined ∧
    (receipts.expected ⟨.negated, .undetermined, .negated, .negated⟩).ordinaryReceiptLapse =
      .undetermined := ⟨rfl, rfl⟩

@[legal_model] def specialLapse : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_009", "2017-05-08", 22, "3"⟩,
        "红十字会对接受的境外捐赠款物，应当建立专项审查监督制度。"⟩
     methods := [.literal]
     conclusion := "接受境外捐赠款物而未建立专项审查监督制度，构成本款缺口。"
     scopeNote := "仅核专项制度。不以一般内控、年度审计或是否公布结果代替专项制度。"
     externalFacts := ["是否接受境外捐赠款物，是否已建立相应专项审查监督制度。"] },
   fun overseas system => overseas.and system.not⟩

theorem special_lapse_iff (o s : FactStatus) :
    specialLapse.expected o s = .established ↔ o = .established ∧ s = .negated := by
  simp only [specialLapse, both, absent]

/-- 同一范围内的款物和同一份审计结果。两个报告对象和社会公布分别认定。 -/
@[legal_model] structure Audit where
  timelyAppointment : FactStatus
  lawfulEstablishment : FactStatus
  independentThirdParty : FactStatus
  incomeAudited : FactStatus
  useAudited : FactStatus
  toCouncil : FactStatus
  toSupervisors : FactStatus
  publicResult : FactStatus

@[legal_model] structure AuditCheck where
  commissionedAndAudited : FactStatus
  resultDisseminated : FactStatus
  complete : FactStatus

@[legal_model] def audit : LegalModel (Audit → AuditCheck) :=
  ⟨{ source := ⟨⟨.registered "cn_06_009", "2017-05-08", 22, "4"⟩,
        "红十字会应当及时聘请依法设立的独立第三方机构，对捐赠款物的收入和使用情况进行审计，将审计结果向红十字会理事会和监事会报告，并向社会公布。"⟩
     methods := [.literal]
     conclusion := "及时聘请依法设立的独立第三方审计收入和使用，结果须报告两个机关并向社会公布。"
     scopeNote := "分别核聘请与审计、结果传达、全款履行。不据结果已公开倒推聘请合法。"
     externalFacts := ["聘请时点、机构设立及独立性、实际审计范围、理事会和监事会收到报告及向社会公布情况。"] },
   fun a =>
     let work := a.timelyAppointment.and (a.lawfulEstablishment.and
       (a.independentThirdParty.and (a.incomeAudited.and a.useAudited)))
     let sent := a.toCouncil.and (a.toSupervisors.and a.publicResult)
     ⟨work, sent, work.and sent⟩⟩

theorem audit_iff (a : Audit) :
    (audit.expected a).complete = .established ↔
      (a.timelyAppointment = .established ∧ a.lawfulEstablishment = .established ∧
       a.independentThirdParty = .established ∧ a.incomeAudited = .established ∧
       a.useAudited = .established) ∧
      (a.toCouncil = .established ∧ a.toSupervisors = .established ∧
       a.publicResult = .established) := by
  simp only [audit, both]

theorem internal_only (a : Audit) (h : a.independentThirdParty = .negated) :
    (audit.expected a).complete ≠ .established := by
  intro hc
  have hi := ((audit_iff a).mp hc).1.2.2.1
  rw [h] at hi
  contradiction

theorem council_and_public (supervisors : FactStatus) :
    (audit.expected ⟨.established, .established, .established, .established,
      .established, .established, supervisors, .established⟩).complete = supervisors := by
  cases supervisors <;> rfl

theorem audit_does_not_cure_overseas :
    (audit.expected ⟨.established, .established, .established, .established,
      .established, .established, .established, .established⟩).complete = .established ∧
    specialLapse.expected .established .negated = .established := ⟨rfl, rfl⟩

@[legal_model] def platform :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_009", "2017-05-08", 23, "1"⟩,
        "红十字会应当建立健全信息公开制度，规范信息发布，在统一的信息平台及时向社会公布捐赠款物的收入和使用情况，接受社会监督。"⟩
     methods := [.literal]
     conclusion := "统一平台、及时性和向社会公布收入及使用两项内容，缺一不能满足本条的公布要求。"
     scopeNote := "只核公布环节，另有建制、规范发布和接受监督要求。不以审计结果公布替代。"
     externalFacts := ["是否在统一信息平台、是否及时、向社会公布的内容是否分别覆盖捐赠款物收入和使用情况。"] },
   fun unified timely income use => unified.and (timely.and (income.and use))⟩

theorem platform_iff (u t i s : FactStatus) :
    platform.expected u t i s = .established ↔ u = .established ∧
      t = .established ∧ i = .established ∧ s = .established := by
  simp only [platform, both]

theorem publishing_result_insufficient (a : Audit) (h : (audit.expected a).complete = .established)
    (u t i : FactStatus) :
    a.publicResult = .established ∧ platform.expected u t i .negated = .negated := by
  refine ⟨((audit_iff a).mp h).2.2.2, ?_⟩
  cases u <;> cases t <;> cases i <;> rfl

/-- 对同一监督事项核对是否属于两款各自的对象。两类职权可同时适用。 -/
@[legal_model] def supervision :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_009", "2017-05-08", 24, "1"⟩,
        "红十字会财产的收入和使用情况依法接受人民政府审计等部门的监督。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_06_009", "2017-05-08", 24, "2"⟩,
        "红十字会接受社会捐赠及其使用情况，依法接受人民政府民政部门的监督。"⟩, .relatedProvision, "另列民政部门的监督对象。"⟩]
     conclusion := "政府审计等部门监督财产收入或使用，民政部门监督社会捐赠的接受或使用。"
     scopeNote := "前一输出为第一款对象，后一输出为第二款对象。按核查事项逐项输入，不裁定具体权限或执法程序。"
     externalFacts := ["核查事项是否涉及红十字会财产收入、财产使用、接受社会捐赠、使用社会捐赠。"] },
   fun income use received applied => (income.or use, received.or applied)⟩

theorem concurrent_supervision_iff (i u r a : FactStatus) :
    ((supervision.expected i u r a).1 = .established ∧
     (supervision.expected i u r a).2 = .established) ↔
    (i = .established ∨ u = .established) ∧ (r = .established ∨ a = .established) := by
  simp only [supervision, either]

theorem other_income (u : FactStatus) :
    supervision.expected .established u .negated .negated = (.established, .negated) := rfl

/-- 只核第三至五项。反馈、特殊情形开票、法定审计和信息公开缺失均另作法律评价。 -/
@[legal_model] structure Failures where
  donation : Donation
  feedbackBreach : FactStatus
  otherReceiptBreach : FactStatus
  auditBreach : FactStatus
  disclosureBreach : FactStatus

@[legal_model] structure Response where
  correct : FactStatus
  discipline : FactStatus

@[legal_model] def response : LegalModel (Failures → FactStatus → FactStatus → Response) :=
  ⟨{ source := ⟨⟨.registered "cn_06_009", "2017-05-08", 26, "1"⟩,
        "红十字会及其工作人员有下列情形之一的，由同级人民政府审计、民政等部门责令改正；情节严重的，对直接负责的主管人员和其他直接责任人员依法给予处分；造成损害的，依法承担民事责任；构成犯罪的，依法追究刑事责任："⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_06_009", "2017-05-08", 26, "1.3"⟩,
        "（三）未依法向捐赠人反馈情况或者开具捐赠票据的；"⟩, .relatedProvision, "反馈或票据。"⟩,
       ⟨⟨⟨.registered "cn_06_009", "2017-05-08", 26, "1.4"⟩,
        "（四）未依法对捐赠款物的收入和使用情况进行审计的；"⟩, .relatedProvision, "收入和使用审计。"⟩,
       ⟨⟨⟨.registered "cn_06_009", "2017-05-08", 26, "1.5"⟩,
        "（五）未依法公开信息的；"⟩, .relatedProvision, "信息公开。"⟩,
       ⟨receipts.reading.source, .relatedProvision, "普通情形未依法开票的具体路径。"⟩,
       ⟨audit.reading.source, .relatedProvision, "审计义务。"⟩,
       ⟨platform.reading.source, .relatedProvision, "公开义务。"⟩]
     conclusion := "第三至五项任一成立，由同级政府审计、民政等部门责令改正。情节严重时对直接责任人员依法处分。"
     scopeNote := "限红十字会及其工作人员。记录、报告等缺口不能直接等同第三至五项。不核其他项及民事、刑事责任。"
     externalFacts := ["反馈和普通路径之外的开票违法，审计及公开违法，情节严重，直接负责的主管人员或其他直接责任人员身份。"] },
   fun f serious responsible =>
     let cause := (receipts.expected f.donation).ordinaryReceiptLapse.or
       (f.feedbackBreach.or (f.otherReceiptBreach.or (f.auditBreach.or f.disclosureBreach)))
     ⟨cause, cause.and (serious.and responsible)⟩⟩

theorem correction_iff (f : Failures) (s r : FactStatus) :
    (response.expected f s r).correct = .established ↔
      ((f.donation.anonymous = .negated ∧ f.donation.waivedReceipt = .negated) ∧
       f.donation.properReceipt = .negated) ∨ f.feedbackBreach = .established ∨
      f.otherReceiptBreach = .established ∨ f.auditBreach = .established ∨
      f.disclosureBreach = .established := by
  simp only [response, either, ordinary_lapse_iff]

theorem discipline_iff (f : Failures) (s r : FactStatus) :
    (response.expected f s r).discipline = .established ↔
      (response.expected f s r).correct = .established ∧
      s = .established ∧ r = .established := by
  simp only [response, both]

theorem ordinary_record_no_substitute (feed other a d : FactStatus) :
    (response.expected ⟨⟨.negated, .negated, .established, .negated⟩, feed, other, a, d⟩
      .negated .established).correct = .established ∧
    (response.expected ⟨⟨.negated, .negated, .established, .negated⟩, feed, other, a, d⟩
      .negated .established).discipline = .negated := ⟨rfl, rfl⟩

theorem serious_audit_failure (f : Failures) (h : f.auditBreach = .established) :
    (response.expected f .established .established).discipline = .established := by
  rw [discipline_iff, correction_iff]
  exact ⟨.inr (.inr (.inr (.inl h))), rfl, rfl⟩

end CnLaw.Semantics.Social.RedCross.DonationOversight
