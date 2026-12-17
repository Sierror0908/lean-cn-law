import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 法律援助期间的失职、终止事由、报告和投诉
《中华人民共和国法律援助法》2021-08-20 通过，2022-01-01 施行。
https://www.shanghai.gov.cn/zjfcgj/20250919/55e60eb8ae9a44e9b8ed7d9f71392ce5.html
-/

namespace CnLaw.Semantics.Social.LegalAid.ServiceTermination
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

/-- 同一件受援事项、一次被指违反服务义务的行为和适用于该行为的理由。 -/
@[legal_model] structure Service where
  acceptedAssignment : FactStatus
  refused : FactStatus
  delayed : FactStatus
  stopped : FactStatus
  justified : FactStatus

@[legal_model] def interruption : LegalModel (Service → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_027", "2022-01-01", 46, "1"⟩,
        "法律援助人员接受指派后，无正当理由不得拒绝、拖延或者终止提供法律援助服务。"⟩
     methods := [.literal]
     conclusion := "接受指派后，无正当理由拒绝、拖延、终止服务，任一行为均违反本款。"
     scopeNote := "仅核人员的行为，不代替机构作出终止决定。"
     externalFacts := ["是否已接受指派，随后发生何种行为，是否有正当理由。"] },
   fun s => s.acceptedAssignment.and
     ((s.refused.or (s.delayed.or s.stopped)).and s.justified.not)⟩

theorem interruption_iff (s : Service) :
    interruption.expected s = .established ↔ s.acceptedAssignment = .established ∧
      (s.refused = .established ∨ s.delayed = .established ∨ s.stopped = .established) ∧
      s.justified = .negated := by
  simp only [interruption, both, either, absent]

theorem reason_open (r d : FactStatus) :
    interruption.expected ⟨.established, r, d, .established, .undetermined⟩ =
      .undetermined := by
  cases r <;> cases d <;> rfl

@[legal_model] def cooperation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_027", "2022-01-01", 47, "1"⟩,
        "受援人应当向法律援助人员如实陈述与法律援助事项有关的情况，及时提供证据材料，协助、配合办理法律援助事项。"⟩
     methods := [.literal]
     conclusion := "如实陈述、及时提供证据材料和协助配合须同时满足。"
     scopeNote := "在三项义务均已到履行阶段时核对，不能把一切不配合都视为终止事由。"
     externalFacts := ["陈述的相关性和真实性，提供材料是否及时，是否协助配合。"] },
   fun truthful timely assisted => truthful.and (timely.and assisted)⟩

theorem cooperation_iff (t e a : FactStatus) :
    cooperation.expected t e a = .established ↔
      t = .established ∧ e = .established ∧ a = .established := by
  simp only [cooperation, both]

/-- 各项均就同一受援人、同一案件认定。第二项整体输入，不裁断故意的修饰范围。 -/
@[legal_model] structure Grounds where
  improperAcquisition : FactStatus
  concealmentOrFalseEvidence : FactStatus
  unlawfulUse : FactStatus
  meansChanged : FactStatus
  noLongerEligible : FactStatus
  proceedingsEndedOrRevoked : FactStatus
  retainedRepresentative : FactStatus
  requestedEnd : FactStatus
  validReason : FactStatus
  otherStatutory : FactStatus

@[legal_model] def decision : LegalModel (Grounds → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_027", "2022-01-01", 48, "1"⟩,
        "有下列情形之一的，法律援助机构应当作出终止法律援助的决定："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_06_027", "2022-01-01", 48, "1.1"⟩,
        "（一）受援人以欺骗或者其他不正当手段获得法律援助；"⟩, .relatedProvision, "取得援助的手段。"⟩,
       ⟨⟨⟨.registered "cn_06_027", "2022-01-01", 48, "1.2"⟩,
        "（二）受援人故意隐瞒与案件有关的重要事实或者提供虚假证据；"⟩, .relatedProvision, "重要事实或虚假证据。"⟩,
       ⟨⟨⟨.registered "cn_06_027", "2022-01-01", 48, "1.3"⟩,
        "（三）受援人利用法律援助从事违法活动；"⟩, .relatedProvision, "利用援助从事违法活动。"⟩,
       ⟨⟨⟨.registered "cn_06_027", "2022-01-01", 48, "1.4"⟩,
        "（四）受援人的经济状况发生变化，不再符合法律援助条件；"⟩, .relatedProvision, "经济变化须导致失去资格。"⟩,
       ⟨⟨⟨.registered "cn_06_027", "2022-01-01", 48, "1.5"⟩,
        "（五）案件终止审理或者已经被撤销；"⟩, .relatedProvision, "案件终止审理或被撤销。"⟩,
       ⟨⟨⟨.registered "cn_06_027", "2022-01-01", 48, "1.6"⟩,
        "（六）受援人自行委托律师或者其他代理人；"⟩, .relatedProvision, "自行委托代理人。"⟩,
       ⟨⟨⟨.registered "cn_06_027", "2022-01-01", 48, "1.7"⟩,
        "（七）受援人有正当理由要求终止法律援助；"⟩, .relatedProvision, "本人请求及其正当理由。"⟩,
       ⟨⟨⟨.registered "cn_06_027", "2022-01-01", 48, "1.8"⟩,
        "（八）法律法规规定的其他情形。"⟩, .relatedProvision, "其他法定事由。"⟩]
     conclusion := "任一完整事由成立，机构即有义务作出终止决定。"
     scopeNote := "只核应否作决定。未收到人员报告不排除事由，未查清兜底项也不能直接排除终止义务。"
     externalFacts := ["各项完整的法律评价，包括资格丧失与经济变化的关联、请求的理由、其他适用法律法规。"] },
   fun g =>
     let economic := g.meansChanged.and g.noLongerEligible
     let request := g.requestedEnd.and g.validReason
     g.improperAcquisition.or (g.concealmentOrFalseEvidence.or (g.unlawfulUse.or
       (economic.or (g.proceedingsEndedOrRevoked.or
         (g.retainedRepresentative.or (request.or g.otherStatutory))))))⟩

theorem decision_iff (g : Grounds) :
    decision.expected g = .established ↔
      g.improperAcquisition = .established ∨ g.concealmentOrFalseEvidence = .established ∨
      g.unlawfulUse = .established ∨
      (g.meansChanged = .established ∧ g.noLongerEligible = .established) ∨
      g.proceedingsEndedOrRevoked = .established ∨ g.retainedRepresentative = .established ∨
      (g.requestedEnd = .established ∧ g.validReason = .established) ∨
      g.otherStatutory = .established := by
  simp only [decision, either, both]

theorem lost_eligibility_suffices (g : Grounds) (hm : g.meansChanged = .established)
    (he : g.noLongerEligible = .established) : decision.expected g = .established := by
  rw [decision_iff]
  exact .inr (.inr (.inr (.inl ⟨hm, he⟩)))

theorem means_change_only (qualifiesNoMore : FactStatus) :
    decision.expected ⟨.negated, .negated, .negated, .established, qualifiesNoMore,
      .negated, .negated, .negated, .negated, .negated⟩ = qualifiesNoMore := by
  cases qualifiesNoMore <;> rfl

theorem request_only (reason : FactStatus) :
    decision.expected ⟨.negated, .negated, .negated, .negated, .negated,
      .negated, .negated, .established, reason, .negated⟩ = reason := by
  cases reason <;> rfl

theorem late_materials_alone (t a : FactStatus) :
    cooperation.expected t .negated a = .negated ∧
    decision.expected ⟨.negated, .negated, .negated, .negated, .negated,
      .negated, .negated, .negated, .negated, .negated⟩ = .negated := by
  cases t <;> cases a <;> exact ⟨rfl, rfl⟩

theorem residual_open :
    decision.expected ⟨.negated, .negated, .negated, .negated, .negated,
      .negated, .negated, .negated, .negated, .undetermined⟩ = .undetermined := rfl

/-- 报告义务与应报未及时报分开。发现指人员发现至少一个实际成立的事由。 -/
@[legal_model] structure ReportCheck where
  due : FactStatus
  missed : FactStatus

@[legal_model] def reporting : LegalModel (Grounds → FactStatus → FactStatus → ReportCheck) :=
  ⟨{ source := ⟨⟨.registered "cn_06_027", "2022-01-01", 48, "2"⟩,
        "法律援助人员发现有前款规定情形的，应当及时向法律援助机构报告。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨decision.reading.source, .relatedProvision, "所发现事项属于前款事由。"⟩]
     conclusion := "人员发现法定事由后应及时报告，报告迟误另核。"
     scopeNote := "只核事由和发现均可认定的路径，不把怀疑当作发现，不设固定天数。"
     externalFacts := ["发现情况、及时向该法律援助机构报告的履行情况。"] },
   fun g discovered timely =>
     let duty := (decision.expected g).and discovered
     ⟨duty, duty.and timely.not⟩⟩

theorem missed_report_iff (g : Grounds) (d t : FactStatus) :
    (reporting.expected g d t).missed = .established ↔
      (decision.expected g = .established ∧ d = .established) ∧ t = .negated := by
  simp only [reporting, both, absent]

theorem undiscovered_retainer (g : Grounds) (t : FactStatus)
    (h : g.retainedRepresentative = .established) :
    decision.expected g = .established ∧ (reporting.expected g .negated t).due = .negated := by
  have he := (decision_iff g).mpr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
  exact ⟨he, by simp only [reporting, he]; rfl⟩

/-- 受援人的两项救济均可主张。外部另核其他失职，包括未通报进度及侵害权益。 -/
@[legal_model] def remedies : LegalModel (Service → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_027", "2022-01-01", 55, "1"⟩,
        "受援人有权向法律援助机构、法律援助人员了解法律援助事项办理情况；法律援助机构、法律援助人员未依法履行职责的，受援人可以向司法行政部门投诉，并可以请求法律援助机构更换法律援助人员。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨interruption.reading.source, .relatedProvision, "人员失职的一条具体路径。"⟩,
       ⟨⟨⟨.registered "cn_06_027", "2022-01-01", 46, "2"⟩,
        "法律援助人员应当按照规定向受援人通报法律援助事项办理情况，不得损害受援人合法权益。"⟩, .relatedProvision, "其他服务义务。"⟩]
     conclusion := "机构或人员失职，受援人可以向司法行政部门投诉，并可请求机构更换人员。"
     scopeNote := "只核已证失职的两项主张依据，不限制了解进度的权利或按投诉办法反映涉嫌失职，不推出必然更换。"
     externalFacts := ["机构是否失职，人员在本模型所核中断服务之外是否还存在其他失职。"] },
   fun s agency otherStaff => agency.or ((interruption.expected s).or otherStaff)⟩

theorem remedies_iff (s : Service) (a o : FactStatus) :
    remedies.expected s a o = .established ↔ a = .established ∨
      (s.acceptedAssignment = .established ∧
        (s.refused = .established ∨ s.delayed = .established ∨ s.stopped = .established) ∧
        s.justified = .negated) ∨ o = .established := by
  simp only [remedies, either, interruption_iff]

theorem delay_suffices (r s a o : FactStatus) :
    remedies.expected ⟨.established, r, .established, s, .negated⟩ a o = .established := by
  rw [remedies_iff]
  exact .inr (.inl ⟨rfl, .inr (.inl rfl), rfl⟩)

theorem agency_alone (s : Service) (o : FactStatus) :
    remedies.expected s .established o = .established := rfl

@[legal_model] def complaintLapse :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_027", "2022-01-01", 56, "1"⟩,
        "司法行政部门应当建立法律援助工作投诉查处制度；接到投诉后，应当依照有关规定受理和调查处理，并及时向投诉人告知处理结果。"⟩
     methods := [.literal]
     conclusion := "接到投诉后，未按规定办理或未及时告知结果，均构成本款后段履行缺口。"
     scopeNote := "在两项履行情况均已到可评价阶段时核对，不把接到投诉视为必然受理。"
     externalFacts := ["司法行政部门收到投诉，依法办理情况，是否及时向投诉人告知处理结果。"] },
   fun received processed notified => received.and (processed.not.or notified.not)⟩

theorem complaint_lapse_iff (r p n : FactStatus) :
    complaintLapse.expected r p n = .established ↔
      r = .established ∧ (p = .negated ∨ n = .negated) := by
  simp only [complaintLapse, both, either, absent]

theorem missing_notice (p : FactStatus) :
    complaintLapse.expected .established p .negated = .established := by
  exact (complaint_lapse_iff ..).mpr ⟨rfl, .inr rfl⟩

theorem receipt_unknown (n : FactStatus) :
    complaintLapse.expected .undetermined .negated n = .undetermined := rfl

end CnLaw.Semantics.Social.LegalAid.ServiceTermination
