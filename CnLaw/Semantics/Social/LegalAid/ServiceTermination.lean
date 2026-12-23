import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 法律援助期间的失职、终止事由、报告和投诉
《中华人民共和国法律援助法》2021-08-20 通过（全国库版别键 `2021-08-20`），2022-01-01 施行。
https://www.shanghai.gov.cn/zjfcgj/20250919/55e60eb8ae9a44e9b8ed7d9f71392ce5.html
-/

namespace CnLaw.Semantics.Social.LegalAid.ServiceTermination
open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.Interpretation
open CnLaw.Semantics.Shared.ActionVocabulary (Action)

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
  ⟨{ source := ⟨⟨.registered "cn_06_027", "2021-08-20", .ordinary 46, "1"⟩,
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
  ⟨{ source := ⟨⟨.registered "cn_06_027", "2021-08-20", .ordinary 47, "1"⟩,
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
  ⟨{ source := ⟨⟨.registered "cn_06_027", "2021-08-20", .ordinary 48, "1"⟩,
        "有下列情形之一的，法律援助机构应当作出终止法律援助的决定："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_06_027", "2021-08-20", .ordinary 48, "1.1"⟩,
        "（一）受援人以欺骗或者其他不正当手段获得法律援助；"⟩, .relatedProvision, "取得援助的手段。"⟩,
       ⟨⟨⟨.registered "cn_06_027", "2021-08-20", .ordinary 48, "1.2"⟩,
        "（二）受援人故意隐瞒与案件有关的重要事实或者提供虚假证据；"⟩, .relatedProvision, "重要事实或虚假证据。"⟩,
       ⟨⟨⟨.registered "cn_06_027", "2021-08-20", .ordinary 48, "1.3"⟩,
        "（三）受援人利用法律援助从事违法活动；"⟩, .relatedProvision, "利用援助从事违法活动。"⟩,
       ⟨⟨⟨.registered "cn_06_027", "2021-08-20", .ordinary 48, "1.4"⟩,
        "（四）受援人的经济状况发生变化，不再符合法律援助条件；"⟩, .relatedProvision, "经济变化须导致失去资格。"⟩,
       ⟨⟨⟨.registered "cn_06_027", "2021-08-20", .ordinary 48, "1.5"⟩,
        "（五）案件终止审理或者已经被撤销；"⟩, .relatedProvision, "案件终止审理或被撤销。"⟩,
       ⟨⟨⟨.registered "cn_06_027", "2021-08-20", .ordinary 48, "1.6"⟩,
        "（六）受援人自行委托律师或者其他代理人；"⟩, .relatedProvision, "自行委托代理人。"⟩,
       ⟨⟨⟨.registered "cn_06_027", "2021-08-20", .ordinary 48, "1.7"⟩,
        "（七）受援人有正当理由要求终止法律援助；"⟩, .relatedProvision, "本人请求及其正当理由。"⟩,
       ⟨⟨⟨.registered "cn_06_027", "2021-08-20", .ordinary 48, "1.8"⟩,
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
  ⟨{ source := ⟨⟨.registered "cn_06_027", "2021-08-20", .ordinary 48, "2"⟩,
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
  ⟨{ source := ⟨⟨.registered "cn_06_027", "2021-08-20", .ordinary 55, "1"⟩,
        "受援人有权向法律援助机构、法律援助人员了解法律援助事项办理情况；法律援助机构、法律援助人员未依法履行职责的，受援人可以向司法行政部门投诉，并可以请求法律援助机构更换法律援助人员。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨interruption.reading.source, .relatedProvision, "人员失职的一条具体路径。"⟩,
       ⟨⟨⟨.registered "cn_06_027", "2021-08-20", .ordinary 46, "2"⟩,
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
  ⟨{ source := ⟨⟨.registered "cn_06_027", "2021-08-20", .ordinary 56, "1"⟩,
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

/-! ## 逐条 NormVerify 机器对照投影（第 46、47、48、55、56 条） -/

/-- 第 46、47、48、55、56 条涉及的法定规范动作。 -/
@[legal_model, legal_action] inductive ServiceRuleAction where
  | prohibitRefuseDelayTerminate
  | reportProgressToRecipient
  | prohibitHarmRecipientRights
  | truthfulStatement
  | timelyEvidence
  | assistAndCooperate
  | decideTermination
  | reportTerminationGround
  | inquireProgress
  | complainAndRequestReplacement
  | establishComplaintSystem
  | handleAndNotifyComplaint
  deriving DecidableEq, Repr

@[legal_model] def serviceRuleActionToShared : ServiceRuleAction → List Action
  | .prohibitRefuseDelayTerminate => [.withhold]
  | .reportProgressToRecipient => [.convey]
  | .prohibitHarmRecipientRights => [.encroach]
  | .truthfulStatement => [.speak]
  | .timelyEvidence => [.submit]
  | .assistAndCooperate => [.cooperate]
  | .decideTermination => [.decide, .revoke]
  | .reportTerminationGround => [.report]
  | .inquireProgress => [.contact]
  | .complainAndRequestReplacement => [.report, .request]
  | .establishComplaintSystem => [.establish]
  | .handleAndNotifyComplaint => [.examine, .convey]

/-- 第 46 条第 1 款：接受指派后无正当理由不得拒绝、拖延或者终止提供法律援助服务。 -/
@[legal_model] def art46p1Scope : LegalModel (List ServiceRuleAction) :=
  interruption.withExpected [.prohibitRefuseDelayTerminate]
    (conclusion := "法律援助人员接受指派后无正当理由禁止拒绝、拖延或者终止提供法律援助服务。")

@[legal_model] def art46p1Mapping : LegalModel.EnumerationMapping art46p1Scope :=
  art46p1Scope.mapSingleExplicit
    "法律援助人员接受指派后，无正当理由不得拒绝、拖延或者终止提供法律援助服务"
    [.prohibitRefuseDelayTerminate]

@[norm_projection] def art46p1Projection :
    LegalModel.EnumerationProjection art46p1Scope :=
  art46p1Mapping.statement .prohibition "法律援助人员"
    (decode := art46p1Mapping.decodeWrapped "法律援助人员接受指派后，无正当理由不得" "")
    (prerequisites := ["接受指派后"])
    (exceptions := ["无正当理由"])
    (variants := [(fun t => t.replace "拒绝、拖延或者终止" "按期完成", none)])
    (wrongActors := ["受援人"])

/-- 第 46 条第 2 款前句（整款承载 `i_60[0]`）：按规定通报办理情况。 -/
@[legal_model] def art46p2ReportScope : LegalModel (List ServiceRuleAction) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_06_027", "2021-08-20"⟩ (.ordinary 46) "2"
      "法律援助人员应当按照规定向受援人通报法律援助事项办理情况，不得损害受援人合法权益。")
    "法律援助人员应当按照规定向受援人通报法律援助事项办理情况。"
    "仅覆盖第 46 条第 2 款通报办理情况义务；后句禁止损害受援人合法权益另行投影核验。"
    [.reportProgressToRecipient]

@[legal_model] def art46p2ReportMapping : LegalModel.EnumerationMapping art46p2ReportScope :=
  art46p2ReportScope.mapSingleExplicit "法律援助人员应当按照规定向受援人通报法律援助事项办理情况" [.reportProgressToRecipient]

@[norm_projection] def art46p2ReportProjection :
    LegalModel.EnumerationProjection art46p2ReportScope :=
  art46p2ReportMapping.statement .duty "法律援助人员"
    (decode := art46p2ReportMapping.decodeWrapped "法律援助人员应当" "")
    (variants := [(fun t => t.replace "通报" "隐瞒", none)])
    (wrongActors := ["受援人"])

/-- 第 46 条第 2 款后句：不得损害受援人合法权益。 -/
@[legal_model] def art46p2NoHarmScope : LegalModel (List ServiceRuleAction) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_06_027", "2021-08-20"⟩ (.ordinary 46) "2"
      "不得损害受援人合法权益。")
    "法律援助人员禁止损害受援人合法权益。"
    "仅覆盖第 46 条第 2 款后句禁令。"
    [.prohibitHarmRecipientRights]

@[legal_model] def art46p2NoHarmMapping : LegalModel.EnumerationMapping art46p2NoHarmScope :=
  art46p2NoHarmScope.mapSingleExplicit "不得损害受援人合法权益" [.prohibitHarmRecipientRights]

@[norm_projection] def art46p2NoHarmProjection :
    LegalModel.EnumerationProjection art46p2NoHarmScope :=
  art46p2NoHarmMapping.statement .prohibition "法律援助人员"
    (decode := art46p2NoHarmMapping.decodeWrapped "不得" "")
    (variants := [(fun t => t.replace "损害" "维护", none)])
    (wrongActors := ["司法行政部门"])

/-- 第 47 条：受援人如实陈述、及时提供证据材料与协助配合三项并列义务。 -/
@[legal_model] def art47CooperationScope : LegalModel (List ServiceRuleAction) :=
  cooperation.withExpected [.truthfulStatement, .timelyEvidence, .assistAndCooperate]
    (conclusion := "受援人负有如实陈述情况、及时提供证据材料、协助配合办理三项并列义务。")

@[legal_model] def art47CooperationMapping :
    LegalModel.EnumerationMapping art47CooperationScope :=
  art47CooperationScope.mapAtoms [
    ("受援人应当向法律援助人员如实陈述与法律援助事项有关的情况", .truthfulStatement),
    ("及时提供证据材料", .timelyEvidence),
    ("协助、配合办理法律援助事项", .assistAndCooperate)
  ]

theorem art47CooperationMapping_decode_pinned :
    art47CooperationMapping.decode "受援人应当向法律援助人员如实陈述与法律援助事项有关的情况" = some [.truthfulStatement] ∧
    art47CooperationMapping.decode "及时提供证据材料" = some [.timelyEvidence] ∧
    art47CooperationMapping.decode "协助、配合办理法律援助事项" = some [.assistAndCooperate] := by
  simp [art47CooperationMapping, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]


@[norm_projection] def art47CooperationProjection :
    LegalModel.EnumerationProjection art47CooperationScope :=
  art47CooperationMapping.statement .duty "受援人"
    (decode := art47CooperationMapping.decodeHeadTail "，" "受援人应当")
    (variants := [(fun t => t.replace "如实陈述" "隐瞒陈述", none)])
    (wrongActors := ["法律援助人员"])

/-- 第 48 条第 1 款明列的八项终止法律援助法定事由。 -/
@[legal_model, legal_non_action] inductive TerminationGround where
  | improperAcquisition
  | concealmentOrFalseEvidence
  | unlawfulUse
  | meansChangedNoLongerEligible
  | proceedingsEndedOrRevoked
  | retainedRepresentative
  | requestedEndWithValidReason
  | otherStatutory
  deriving DecidableEq, Repr

@[legal_model] def art48TerminationGrounds : LegalModel (List TerminationGround) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_06_027", "2021-08-20"⟩ (.ordinary 48) "1"
      "有下列情形之一的，法律援助机构应当作出终止法律援助的决定：\n（一）受援人以欺骗或者其他不正当手段获得法律援助；\n（二）受援人故意隐瞒与案件有关的重要事实或者提供虚假证据；\n（三）受援人利用法律援助从事违法活动；\n（四）受援人的经济状况发生变化，不再符合法律援助条件；\n（五）案件终止审理或者已经被撤销；\n（六）受援人自行委托律师或者其他代理人；\n（七）受援人有正当理由要求终止法律援助；\n（八）法律法规规定的其他情形。")
    "列明法律援助机构应当作出终止法律援助决定的八项法定事由。"
    "仅列明第 48 条第 1 款事由范围，与 `decision` 逻辑规则对应。"
    [.improperAcquisition, .concealmentOrFalseEvidence, .unlawfulUse,
     .meansChangedNoLongerEligible, .proceedingsEndedOrRevoked, .retainedRepresentative,
     .requestedEndWithValidReason, .otherStatutory]

@[legal_model] def art48TerminationGroundsMapping :
    LegalModel.EnumerationMapping art48TerminationGrounds :=
  art48TerminationGrounds.mapAtoms [
    ("受援人以欺骗或者其他不正当手段获得法律援助", .improperAcquisition),
    ("受援人故意隐瞒与案件有关的重要事实或者提供虚假证据", .concealmentOrFalseEvidence),
    ("受援人利用法律援助从事违法活动", .unlawfulUse),
    ("受援人的经济状况发生变化，不再符合法律援助条件", .meansChangedNoLongerEligible),
    ("案件终止审理或者已经被撤销", .proceedingsEndedOrRevoked),
    ("受援人自行委托律师或者其他代理人", .retainedRepresentative),
    ("受援人有正当理由要求终止法律援助", .requestedEndWithValidReason),
    ("法律法规规定的其他情形", .otherStatutory)
  ]

/-- 第 48 条第 1 款统领句：法律援助机构应当作出终止法律援助的决定。 -/
@[legal_model] def art48p1Scope : LegalModel (List ServiceRuleAction) :=
  decision.withExpected [.decideTermination]
    (conclusion := "具备第 48 条第 1 款列明情形之一时，法律援助机构应当作出终止法律援助的决定。")

@[legal_model] def art48p1Mapping : LegalModel.EnumerationMapping art48p1Scope :=
  art48p1Scope.mapSingleExplicit "有下列情形之一的，法律援助机构应当作出终止法律援助的决定" [.decideTermination]

@[norm_projection] def art48p1Projection :
    LegalModel.EnumerationProjection art48p1Scope :=
  art48p1Mapping.statement .procedure "法律援助机构"
    (decode := art48p1Mapping.decodeWrapped "有下列情形之一的，法律援助机构应当" "")
    (prerequisites := ["有下列情形之一：受援人以欺骗或者其他不正当手段获得法律援助；受援人故意隐瞒与案件有关的重要事实或者提供虚假证据；受援人利用法律援助从事违法活动；受援人的经济状况发生变化，不再符合法律援助条件；案件终止审理或者已经被撤销；受援人自行委托律师或者其他代理人；受援人有正当理由要求终止法律援助；法律法规规定的其他情形"])
    (variants := [(fun t => t.replace "终止法律援助" "延续法律援助", none)])
    (wrongActors := ["受援人"])

/-- 第 48 条第 2 款：法律援助人员发现前款情形应当及时向法律援助机构报告。 -/
@[legal_model] def art48p2Scope : LegalModel (List ServiceRuleAction) :=
  reporting.withExpected [.reportTerminationGround]
    (conclusion := "法律援助人员发现有第 48 条第 1 款规定情形的，应当及时向法律援助机构报告。")

@[legal_model] def art48p2Mapping : LegalModel.EnumerationMapping art48p2Scope :=
  art48p2Scope.mapSingleExplicit "法律援助人员发现有前款规定情形的，应当及时向法律援助机构报告" [.reportTerminationGround]

@[norm_projection] def art48p2Projection :
    LegalModel.EnumerationProjection art48p2Scope :=
  art48p2Mapping.statement .duty "法律援助人员"
    (decode := art48p2Mapping.decodeWrapped "法律援助人员发现有前款规定情形的，应当" "")
    (prerequisites := ["发现有前款规定情形"])
    (variants := [(fun t => t.replace "报告" "隐瞒", none)])
    (wrongActors := ["受援人"])

/-- 第 55 条：受援人在正常履职期间即有权了解办理情况（不以未依法履职为前提）；
仅在法律援助机构或人员未依法履行职责时，受援人可向司法行政部门投诉并请求更换法律援助人员。 -/
@[legal_model] def art55RemediesScope : LegalModel (List ServiceRuleAction) :=
  remedies.withExpected [.inquireProgress, .complainAndRequestReplacement]
    (conclusion := "受援人无论机构或人员是否失职，在正常履职期间均有权向其了解法律援助事项办理情况；“未依法履行职责”的前提仅限定后句向司法行政部门投诉及请求更换法律援助人员两项救济权利。")
    (scopeNote := "原实体判断 `remedies` 仅核定失职时的投诉与请求更换依据，不限制了解办理情况权利；对照投影 `art55RemediesProjection` 为对齐上游单条合并快照 `i_75` 保留其条件数组 `[\"法律援助机构、法律援助人员未依法履行职责\"]`，该前提仅作用于后句 `.complainAndRequestReplacement`，不适用于正常履职期间的前句 `.inquireProgress`。")

@[legal_model] def art55RemediesMapping : LegalModel.EnumerationMapping art55RemediesScope :=
  art55RemediesScope.mapAtoms [
    ("受援人有权向法律援助机构、法律援助人员了解法律援助事项办理情况", .inquireProgress),
    ("法律援助机构、法律援助人员未依法履行职责的，受援人可以向司法行政部门投诉，并可以请求法律援助机构更换法律援助人员", .complainAndRequestReplacement)
  ]

/-- 第 55 条对照投影（对齐上游单条合并快照 `i_75`）：分段解码前句了解进度（正常履职亦可行使）与后句投诉及请求更换；
`prerequisites` 所列“未依法履行职责”在法律语义上仅限定后句投诉及请求更换，不构成了解办理情况的前置门槛。 -/

theorem art55RemediesMapping_decode_pinned :
    art55RemediesMapping.decode "受援人有权向法律援助机构、法律援助人员了解法律援助事项办理情况" = some [.inquireProgress] ∧
    art55RemediesMapping.decode "法律援助机构、法律援助人员未依法履行职责的，受援人可以向司法行政部门投诉，并可以请求法律援助机构更换法律援助人员" = some [.complainAndRequestReplacement] := by
  simp [art55RemediesMapping, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]

@[norm_projection] def art55RemediesProjection :
    LegalModel.EnumerationProjection art55RemediesScope :=
  art55RemediesMapping.statement .right "受援人"
    (decode := fun text => do
      let [first, second] := text.splitOn "；" | none
      let a ← art55RemediesMapping.decode ("受援人有权" ++ first)
      let [b1, b2, b3] := second.splitOn "，" | none
      let b ← art55RemediesMapping.decode (b1 ++ "，受援人" ++ b2 ++ "，" ++ b3)
      return a ++ b)
    (prerequisites := ["法律援助机构、法律援助人员未依法履行职责"])
    (variants := [(fun t => t.replace "投诉" "撤诉", none)])
    (wrongActors := ["司法行政部门"])

/-- 第 56 条：司法行政部门建立投诉查处制度并及时受理调查处理和告知结果。 -/
@[legal_model] def art56ComplaintScope : LegalModel (List ServiceRuleAction) :=
  complaintLapse.withExpected [.establishComplaintSystem, .handleAndNotifyComplaint]
    (conclusion := "司法行政部门应当建立投诉查处制度，接到投诉后依法受理调查处理并及时向投诉人告知结果。")

@[legal_model] def art56ComplaintMapping : LegalModel.EnumerationMapping art56ComplaintScope :=
  art56ComplaintScope.mapAtoms [
    ("司法行政部门应当建立法律援助工作投诉查处制度", .establishComplaintSystem),
    ("接到投诉后，应当依照有关规定受理和调查处理，并及时向投诉人告知处理结果", .handleAndNotifyComplaint)
  ]

theorem art56ComplaintMapping_decode_pinned :
    art56ComplaintMapping.decode "司法行政部门应当建立法律援助工作投诉查处制度" = some [.establishComplaintSystem] ∧
    art56ComplaintMapping.decode "接到投诉后，应当依照有关规定受理和调查处理，并及时向投诉人告知处理结果" = some [.handleAndNotifyComplaint] := by
  simp [art56ComplaintMapping, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]


@[norm_projection] def art56ComplaintProjection :
    LegalModel.EnumerationProjection art56ComplaintScope :=
  art56ComplaintMapping.statement .duty "司法行政部门"
    (decode := fun text => do
      let [first, second] := text.splitOn "；" | none
      let a ← art56ComplaintMapping.decode ("司法行政部门应当" ++ first)
      let [b1, b2, b3] := second.splitOn "，" | none
      let b ← art56ComplaintMapping.decode (b1 ++ "，应当" ++ b2 ++ "，" ++ b3)
      return a ++ b)
    (prerequisites := ["接到投诉"])
    (proceduralTiming := some "接到投诉后")
    (variants := [(fun t => t.replace "告知处理结果" "拒绝答复", none)])
    (wrongActors := ["受援人"])

@[legal_model] def serviceRuleActionAdapter : LegalModel (ServiceRuleAction → List Action) :=
  art46p1Scope.withRelatedSources
    [(art46p2ReportScope.reading.source, "第 46 条第 2 款通报办理情况义务。"),
     (art46p2NoHarmScope.reading.source, "第 46 条第 2 款后句禁止损害受援人合法权益。"),
     (art47CooperationScope.reading.source, "第 47 条受援人如实陈述、及时供证与协助配合。"),
     (art48p1Scope.reading.source, "第 48 条第 1 款机构作出终止法律援助决定。"),
     (art48p2Scope.reading.source, "第 48 条第 2 款人员发现终止事由及时报告。"),
     (art55RemediesScope.reading.source, "第 55 条受援人了解情况、投诉及请求更换人员。"),
     (art56ComplaintScope.reading.source, "第 56 条司法行政部门建立投诉查处制度及受理告知。")]
    serviceRuleActionToShared
    (conclusion := "将第 46、47、48、55、56 条涉及的服务义务、终止决定、报告及投诉救济动作映射至共享抽象行为词汇。")
    (scopeNote := "仅作抽象动作成分对齐，不扩大具体机关或机构权限。")

end CnLaw.Semantics.Social.LegalAid.ServiceTermination
