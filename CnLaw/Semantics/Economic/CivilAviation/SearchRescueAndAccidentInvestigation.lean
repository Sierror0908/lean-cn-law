import CnLaw.Semantics.Economic.CivilAviation.Part2Common

/-!
# 《中华人民共和国民用航空法》第九章搜寻援救和事故调查（第173–184条）

- 官方法源：《中华人民共和国民用航空法》（2025年12月27日修订，2026年7月1日起施行，`cn_05_024`）。
- 覆盖范围：第九章搜寻援救和事故调查全部 **12 条**（第173–184条）。
- 建模要点：
  1. 第173–178条：事故应急预案与定期演练、紧急信号与海上附加求救信号、社会发现/收听即报义务、搜救协调中心/海上搜救组织/地方政府立即组织搜救与回告、家属援助计划制定及事故启动、现场抢救与证据保护；
  2. 第177条第1款修饰语作用域候选解释分歧（`.unverified` 双候选）：“从事定期运输的”仅修饰“通用航空企业”还是同时修饰“通用机场”，并证出精确分歧域（非定期运输通用机场）与非重言见证；
  3. 第179–182、184条：事故四级分类及伤亡/直接经济损失双轨标准、特别重大事故（国务院/授权部门）与其他等级事故（民航主管部门/地区管理局）调查管辖分流、调查取证权与地方政府现场保障、技术调查协调、境外事故依条约调查；
  4. 第183条：**精确公历十二个月**事故调查报告公布期限（直接调用 `CnLaw.TimePeriod.computePeriodEnd`）与特殊情况及时公布进展义务，并列 `.unverified` 双候选解释核验“自事故发生之日起十二个月内”排除/包含起算日分歧及闰年截断见证。
-/

namespace CnLaw.Semantics.Economic.CivilAviation.SearchRescueAndAccidentInvestigation

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.TimePeriod CnLaw.LegalModel
open CnLaw.Interpretation
open CnLaw.Semantics.Economic.CivilAviation.Part2Common

/-! ## 第173–176条：应急预案与搜寻援救触发链条 -/

/-- 第173条：国务院有关部门、空管单位、航司、民用机场运营人及其他有关单位依法制定事故应急预案并定期演练。 -/
@[legal_model] def art173EmergencyPlanAndDrills :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 173, "1"⟩, "国务院有关部门、空中交通管制单位、航空运输企业、民用机场运营人及其他有关单位应当依照法律、行政法规和国家有关规定，制定民用航空器事故应急预案，并定期开展应急演练。"⟩
    "负有应急预案义务的单位须同时完成依法制定民用航空器事故应急预案与定期开展应急演练。"
    "两项义务缺一即不完全合规。"
    (externalFacts := ["属于法定负有应急义务的单位、已依法制定民用航空器事故应急预案、定期开展应急演练。"])
    (fun isObligatedUnit hasPlan conductsPeriodicDrills =>
      isObligatedUnit.and (hasPlan.and conductsPeriodicDrills))

/-- 第173条全称充要刻画。 -/
theorem art173_emergency_plan_drills_iff (u p d : FactStatus) :
    (art173EmergencyPlanAndDrills.expected u p d = .established ↔
      u = .established ∧ p = .established ∧ d = .established) ∧
    (art173EmergencyPlanAndDrills.expected u p d = .negated ↔
      u = .negated ∨ p = .negated ∨ d = .negated) := by
  simp [art173EmergencyPlanAndDrills, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第174条遇险信号与空管通报输入。 -/
@[legal_model] structure Art174DistressFacts where
  aircraftInEmergency : FactStatus
  sentSignalAndReportedToAtc : FactStatus
  atcImmediatelyNotifiedSarCenter : FactStatus
  isOverSea : FactStatus
  sentSignalToVesselsAndMaritimeSar : FactStatus

/-- 第174条双输出：航空器求救与空管联动合规（含海上附加求救信号）、海上附加求救信号义务触发。 -/
@[legal_auxiliary "第174条遇险信号双输出结构"]
structure Art174DistressOutcome where
  maritimeExtraSignalRequired : FactStatus
  distressProtocolComplied : FactStatus
  deriving DecidableEq, Repr

/-- 第174条：航空器遇险发送信号并向空管报告求救、空管立即通知搜救协调中心；在海上遇险时还须向船舶和国家海上搜救组织发送信号。 -/
@[legal_model] def art174DistressSignalProtocol :
    LegalModel (Art174DistressFacts → Art174DistressOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 174, "1"⟩, "民用航空器遇到紧急情况时，应当发送信号，并向空中交通管制单位报告，提出援救请求；空中交通管制单位应当立即通知搜寻援救协调中心。民用航空器在海上遇到紧急情况时，还应当向船舶和国家海上搜寻援救组织发送信号。"⟩
    "遇险时航空器须发信号并向空管报告求救、空管须立即通知搜救协调中心；位于海上时额外触发向船舶和国家海上搜救组织发送信号的义务。"
    "非海上遇险不触发海上附加信号义务。"
    (externalFacts := ["民用航空器遇险、已发信号并向空管报告求救、空管立即通知搜救协调中心、位于海上、已向船舶与国家海上搜救组织发信号。"])
    (fun f =>
      let maritimeReq := f.aircraftInEmergency.and f.isOverSea
      let maritimeOk := f.isOverSea.not.or f.sentSignalToVesselsAndMaritimeSar
      let complied := f.aircraftInEmergency.and
        (f.sentSignalAndReportedToAtc.and (f.atcImmediatelyNotifiedSarCenter.and maritimeOk))
      ⟨maritimeReq, complied⟩)

/-- 第174条全称充要刻画。 -/
theorem art174_distress_signal_iff (f : Art174DistressFacts) :
    ((art174DistressSignalProtocol.expected f).maritimeExtraSignalRequired = .established ↔
      f.aircraftInEmergency = .established ∧ f.isOverSea = .established) ∧
    ((art174DistressSignalProtocol.expected f).maritimeExtraSignalRequired = .negated ↔
      f.aircraftInEmergency = .negated ∨ f.isOverSea = .negated) ∧
    ((art174DistressSignalProtocol.expected f).distressProtocolComplied = .established ↔
      f.aircraftInEmergency = .established ∧
      f.sentSignalAndReportedToAtc = .established ∧
      f.atcImmediatelyNotifiedSarCenter = .established ∧
      (f.isOverSea = .negated ∨ f.sentSignalToVesselsAndMaritimeSar = .established)) ∧
    ((art174DistressSignalProtocol.expected f).distressProtocolComplied = .negated ↔
      f.aircraftInEmergency = .negated ∨
      f.sentSignalAndReportedToAtc = .negated ∨
      f.atcImmediatelyNotifiedSarCenter = .negated ∨
      (f.isOverSea = .established ∧ f.sentSignalToVesselsAndMaritimeSar = .negated)) := by
  simp [art174DistressSignalProtocol, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff, not_eq_established_iff,
    not_eq_negated_iff]

/-- 第175条：发现民用航空器遇险或收听遇险信号的单位或个人，应当立即通知搜救协调中心、海上搜救组织或当地人民政府。 -/
@[legal_model] def art175WitnessImmediateReport :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 175, "1"⟩, "发现民用航空器遇到紧急情况或者收听到民用航空器遇到紧急情况的信号的单位或者个人，应当立即通知有关的搜寻援救协调中心、海上搜寻援救组织或者当地人民政府。"⟩
    "任何单位或个人发现遇险或收听遇险信号之一即触发立即通知三类法定机构之一的义务。"
    "第一输出为通知义务触发，第二输出为义务履行合规。"
    (externalFacts := ["发现民用航空器遇险、收听到遇险信号、已立即通知搜救协调中心或海上搜救组织或当地人民政府。"])
    (fun discoveredEmergency heardDistressSignal notifiedDesignatedBody =>
      let triggered := discoveredEmergency.or heardDistressSignal
      (triggered, triggered.and notifiedDesignatedBody))

/-- 第175条全称充要刻画。 -/
theorem art175_witness_report_iff (d h n : FactStatus) :
    ((art175WitnessImmediateReport.expected d h n).1 = .established ↔
      d = .established ∨ h = .established) ∧
    ((art175WitnessImmediateReport.expected d h n).1 = .negated ↔
      d = .negated ∧ h = .negated) ∧
    ((art175WitnessImmediateReport.expected d h n).2 = .established ↔
      (d = .established ∨ h = .established) ∧ n = .established) ∧
    ((art175WitnessImmediateReport.expected d h n).2 = .negated ↔
      (d = .negated ∧ h = .negated) ∨ n = .negated) := by
  simp [art175WitnessImmediateReport, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 第176条第1–3款：收到通知的搜救协调中心、海上搜救组织和地方人民政府立即组织搜救；搜救协调中心还须设法将已采取措施通知遇险航空器。 -/
@[legal_model] def art176SarMobilizationAndFeedback :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 176, "1"⟩, "收到通知的搜寻援救协调中心、海上搜寻援救组织和地方人民政府，应当立即组织搜寻援救。"⟩
    "收到通知后三类主体均须立即组织搜救；其中搜寻援救协调中心负有设法向遇险航空器回告已采取措施的专项义务。"
    "第3款授权国务院制定具体办法。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 176, "2"⟩, "收到通知的搜寻援救协调中心，应当设法将已经采取的搜寻援救措施通知遇到紧急情况的民用航空器。"⟩ "第2款搜救协调中心回告遇险航空器。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 176, "3"⟩, "搜寻援救民用航空器的具体办法，由国务院规定。"⟩ "第3款国务院规定具体办法。"])
    (externalFacts := ["已收到通知、立即组织搜救、系搜寻援救协调中心、设法向遇险航空器通知已采取搜救措施。"])
    (fun receivedNotice immediatelyOrganizedSar isSarCoordCenter endeavoredToNotifyAircraft =>
      (receivedNotice.and immediatelyOrganizedSar,
       receivedNotice.and (isSarCoordCenter.not.or endeavoredToNotifyAircraft)))

/-- 第176条全称充要刻画。 -/
theorem art176_sar_mobilization_iff (r o c n : FactStatus) :
    ((art176SarMobilizationAndFeedback.expected r o c n).1 = .established ↔
      r = .established ∧ o = .established) ∧
    ((art176SarMobilizationAndFeedback.expected r o c n).1 = .negated ↔
      r = .negated ∨ o = .negated) ∧
    ((art176SarMobilizationAndFeedback.expected r o c n).2 = .established ↔
      r = .established ∧ (c = .negated ∨ n = .established)) ∧
    ((art176SarMobilizationAndFeedback.expected r o c n).2 = .negated ↔
      r = .negated ∨ (c = .established ∧ n = .negated)) := by
  simp [art176SarMobilizationAndFeedback, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff, not_eq_established_iff, not_eq_negated_iff]

/-! ## 第177–178条：家属援助计划（含双候选修饰语分歧）与现场证据保护 -/

/-- 第177条第1款明列制定家属援助计划的主体类别（细化通用机场是否服务定期运输以显性呈现修饰语分歧）。 -/
@[legal_model, legal_non_action] inductive Art177FamilyAssistanceEntity where
  | publicAirTransportEnterprise
  | transportAirport
  | scheduledGeneralAviationEnterprise
  | scheduledGeneralAirport
  | nonScheduledGeneralAirport
  deriving DecidableEq, Repr

/-- 第177条第1款主体类别清单。 -/
@[legal_model] def art177EntityList : LegalModel (List Art177FamilyAssistanceEntity) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 177, "1"⟩, "公共航空运输企业、运输机场，以及从事定期运输的通用航空企业、通用机场应当根据国务院民用航空主管部门的规定，制定民用航空器事故家属援助计划。"⟩
    "公共航空运输企业、运输机场与从事定期运输的通用航空企业及服务定期运输的通用机场均确定义务；非定期运输通用机场是否纳入存在语法修饰作用域分歧，另设双候选解释。"
    "将通用机场拆分为服务定期运输与非定期运输两子项，避免掩盖顿号并列修饰歧义。"
    [.publicAirTransportEnterprise, .transportAirport, .scheduledGeneralAviationEnterprise,
     .scheduledGeneralAirport, .nonScheduledGeneralAirport]

/-- 第177条主体词项映射。 -/
@[legal_model] def art177EntityTerms :
    LegalModel.EnumerationMapping art177EntityList :=
  art177EntityList.mapEntries [
    ("公共航空运输企业", [.publicAirTransportEnterprise]),
    ("运输机场", [.transportAirport]),
    ("从事定期运输的通用航空企业", [.scheduledGeneralAviationEnterprise]),
    ("通用机场", [.scheduledGeneralAirport, .nonScheduledGeneralAirport])
  ]

/-- 第177条第2款事故发生后立即启动应急预案与实施家属援助。 -/
@[legal_model] def art177FamilyAssistanceActivation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 177, "2"⟩, "民用航空器事故发生后，国务院有关部门、有关地方人民政府、公共航空运输企业、运输机场、从事定期运输的通用航空企业、通用机场及其他有关单位应当立即启动应急预案，并按照家属援助计划做好事故罹难者、幸存者、失踪者及其家属的援助工作。"⟩
    "事故发生后各有关单位须立即启动应急预案并按家属援助计划援助罹难者、幸存者、失踪者及其家属。"
    "未按规定制定或执行家属援助计划衔接第251条第1款第5项（及第2款机场运营人）法律责任。"
    (supporting := [.related art177EntityList.reading.source "第1款家属援助计划制定义务。"])
    (externalFacts := ["民用航空器事故已发生、立即启动应急预案、按计划做好罹难者幸存者失踪者及其家属援助。"])
    (fun accidentOccurred activatedEmergencyPlan executedFamilyAssistance =>
      accidentOccurred.and (activatedEmergencyPlan.and executedFamilyAssistance))

/-- 第177条第2款全称充要刻画。 -/
theorem art177_family_assistance_activation_iff (a e f : FactStatus) :
    (art177FamilyAssistanceActivation.expected a e f = .established ↔
      a = .established ∧ e = .established ∧ f = .established) ∧
    (art177FamilyAssistanceActivation.expected a e f = .negated ↔
      a = .negated ∨ e = .negated ∨ f = .negated) := by
  simp [art177FamilyAssistanceActivation, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第177条第1款修饰语双候选核验输入：`some e` 表示第177条所涉五类航空/机场主体，`none` 表示不从事定期运输的通用航空企业（两读法下均非本款义务主体，确保两候选在适用域上均非重言）。 -/
@[legal_model] structure Art177CandidateCase where
  subject : Option Art177FamilyAssistanceEntity
  deriving DecidableEq, Repr

/-- 第177条第1款修饰语双候选核验输出：针对不同主体评估窄修饰（全部通用机场）与共修饰（仅定期运输通用机场）两种读法。 -/
@[legal_auxiliary "第177条第1款修饰语双候选输出"]
structure Art177ModifierDualOutcome where
  allGeneralAirportsObligated : Bool
  onlyScheduledGeneralAirportsObligated : Bool
  deriving DecidableEq, Repr

/-- 第177条第1款“从事定期运输的通用航空企业、通用机场”双候选求值函数。 -/
@[legal_model] def art177ModifierDualEval :
    LegalModel (Art177CandidateCase → Art177ModifierDualOutcome) :=
  LegalModel.literal
    art177EntityList.reading.source
    "并列刻画第177条第1款“从事定期运输的”仅修饰通用航空企业（全部通用机场均须制定计划）与同时修饰通用航空企业及通用机场（非定期运输通用机场免除）两种读法；不从事定期运输的通用航空企业（`none`）在两种读法下均不负本款义务。"
    "两种读法仅在非定期运输通用机场上发生分歧，留交法学复核定性。"
    (methods := [.literal, .systematic])
    (fun c =>
      match c.subject with
      | some .publicAirTransportEnterprise | some .transportAirport
      | some .scheduledGeneralAviationEnterprise | some .scheduledGeneralAirport => ⟨true, true⟩
      | some .nonScheduledGeneralAirport => ⟨true, false⟩
      | none => ⟨false, false⟩)

/-- 候选解释一：窄修饰读法——“从事定期运输的”仅修饰“通用航空企业”，全部通用机场均须制定家属援助计划（非定期运输通用航空企业除外）。 -/
@[legal_model] def art177AllGeneralAirportsCandidate :
    Interpretation.Candidate Art177CandidateCase where
  id := "cn_05_024-art177-narrow-modifier-all-general-airports"
  provisionId := "cn_05_024:2026-07-01:177.1"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "《民用航空法》第177条第1款（窄修饰：全部通用机场均须制定计划）"
             scopeNote := "待法学复核，不自动选边；可对照第251条第2款民用机场运营人处罚条款。" }
  status := .unverified
  applies := fun _ => True
  holds := fun c => (art177ModifierDualEval.expected c).allGeneralAirportsObligated = true

/-- 候选解释二：共修饰读法——“从事定期运输的”同时修饰“通用航空企业、通用机场”，仅服务定期运输的通用机场须制定家属援助计划。 -/
@[legal_model] def art177ScheduledGeneralAirportsOnlyCandidate :
    Interpretation.Candidate Art177CandidateCase where
  id := "cn_05_024-art177-shared-modifier-scheduled-general-airports-only"
  provisionId := "cn_05_024:2026-07-01:177.1"
  methods := [.literal, .systematic]
  basis := { kind := .statutoryText
             sourceTitle := "《民用航空法》第177条第1款（共修饰：仅服务定期运输的通用机场须制定计划）"
             scopeNote := "待法学复核，不自动选边。" }
  status := .unverified
  applies := fun _ => True
  holds := fun c => (art177ModifierDualEval.expected c).onlyScheduledGeneralAirportsObligated = true

/-- 第177条第1款双候选容器与绑定。 -/
@[legal_model] structure Art177ModifierCandidatePair where
  allGeneralAirports : Interpretation.Candidate Art177CandidateCase
  onlyScheduledGeneralAirports : Interpretation.Candidate Art177CandidateCase

@[legal_model] def art177ModifierCandidates : LegalModel Art177ModifierCandidatePair :=
  LegalModel.literal
    art177EntityList.reading.source
    "并列绑定第177条第1款通用机场家属援助计划适用范围两项未核验候选解释。"
    "均保持 `.unverified` 状态。"
    (methods := [.literal, .systematic])
    ⟨art177AllGeneralAirportsCandidate, art177ScheduledGeneralAirportsOnlyCandidate⟩

/-- 第177条第1款全称精确分歧域定理。 -/
theorem art177_modifier_disagreement_iff (c : Art177CandidateCase) :
    (art177AllGeneralAirportsCandidate.holds c ∧
      ¬ art177ScheduledGeneralAirportsOnlyCandidate.holds c) ↔
      c.subject = some .nonScheduledGeneralAirport := by
  cases c with
  | mk s =>
    cases s with
    | none =>
      simp [art177AllGeneralAirportsCandidate,
        art177ScheduledGeneralAirportsOnlyCandidate, art177ModifierDualEval]
    | some e =>
      cases e <;> simp [art177AllGeneralAirportsCandidate,
        art177ScheduledGeneralAirportsOnlyCandidate, art177ModifierDualEval]

/-- 第177条第1款三态非重言见证（服务定期运输通用机场双成立、非定期运输通用机场分歧、非定期运输通用航空企业双否定）。 -/
theorem art177_modifier_candidates_witness :
    DisagreeOn (fun _ => True)
      art177AllGeneralAirportsCandidate.holds
      art177ScheduledGeneralAirportsOnlyCandidate.holds ∧
    art177ModifierDualEval.expected ⟨some .scheduledGeneralAirport⟩ = ⟨true, true⟩ ∧
    art177ModifierDualEval.expected ⟨some .nonScheduledGeneralAirport⟩ = ⟨true, false⟩ ∧
    art177ModifierDualEval.expected ⟨none⟩ = ⟨false, false⟩ := by
  refine ⟨⟨⟨some .nonScheduledGeneralAirport⟩, trivial,
    Or.inl ⟨by simp [art177AllGeneralAirportsCandidate]; decide,
            by simp [art177ScheduledGeneralAirportsOnlyCandidate]; decide⟩⟩,
    by decide, by decide, by decide⟩

/-- 第178条：执行搜寻援救任务的单位或个人须尽力抢救所载人员、抢救航空器、保护现场并保存证据。 -/
@[legal_model] def art178RescuerDuties :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 178, "1"⟩, "执行搜寻援救任务的单位或者个人，应当尽力抢救民用航空器所载人员，按照规定对民用航空器采取抢救措施并保护现场，保存证据。"⟩
    "执行搜救任务的单位或个人须同步履行尽力抢救所载人员、依规抢救航空器并保护现场、保存证据三项职责。"
    "任一环节违背即不符合第178条。"
    (externalFacts := ["执行搜救任务、尽力抢救所载人员、依规抢救航空器并保护现场、保存证据。"])
    (fun executingSar rescuedPersons protectedAircraftAndScene preservedEvidence =>
      executingSar.and (rescuedPersons.and (protectedAircraftAndScene.and preservedEvidence)))

/-- 第178条全称充要刻画。 -/
theorem art178_rescuer_duties_iff (s p a e : FactStatus) :
    (art178RescuerDuties.expected s p a e = .established ↔
      s = .established ∧ p = .established ∧ a = .established ∧ e = .established) ∧
    (art178RescuerDuties.expected s p a e = .negated ↔
      s = .negated ∨ p = .negated ∨ a = .negated ∨ e = .negated) := by
  simp [art178RescuerDuties, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-! ## 第179–184条：事故分级、调查管辖、取证、技术调查、十二个月公历期限与境外调查 -/

/-- 第179条明列的四级民用航空器事故分类。 -/
@[legal_model, legal_non_action] inductive Art179AccidentGrade where
  | extraordinaryMajor
  | major
  | larger
  | general
  deriving DecidableEq, Repr

/-- 第179条事故四级分类清单。 -/
@[legal_model] def art179AccidentGrades : LegalModel (List Art179AccidentGrade) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 179, "1"⟩, "民用航空器事故根据造成的损害后果分为特别重大事故、重大事故、较大事故和一般事故。事故等级划分的人身伤亡标准依照有关安全生产的法律、行政法规的规定确定；事故等级划分的直接经济损失标准，由国务院民用航空主管部门会同国务院有关部门根据民用航空器事故中的特殊情况确定，报国务院批准后公布施行。"⟩
    "民用航空器事故分特别重大、重大、较大、一般四级；人身伤亡标准适用安全生产法律法规，直接经济损失标准由民航主管部门会同有关部门制定并报国务院批准公布。"
    "具体伤亡与直接经济损失数值阈值由配套规范确定。"
    [.extraordinaryMajor, .major, .larger, .general]

/-- 第179条事故等级词项映射。 -/
@[legal_model] def art179AccidentGradeTerms :
    LegalModel.EnumerationMapping art179AccidentGrades :=
  art179AccidentGrades.mapAtoms [
    ("特别重大事故", .extraordinaryMajor),
    ("重大事故", .major),
    ("较大事故", .larger),
    ("一般事故", .general)
  ]

/-- 第179条：事故等级评定须归入四级法定分类之一，并分别依照安全生产法律法规人身伤亡标准与经国务院批准公布的直接经济损失标准。 -/
@[legal_model] def art179AccidentGradingCompliance :
    LegalModel ((Art179AccidentGrade → FactStatus) → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    art179AccidentGrades.reading.source
    "事故须归入四级法定分类之一，且分别符合法定人身伤亡标准与经国务院批准的直接经济损失标准。"
    "两项标准的实体数额不在此硬编码。"
    (externalFacts := ["四级事故等级逐项核定状态、符合安全生产法律法规人身伤亡标准、符合经国务院批准的直接经济损失标准。"])
    (fun gradeMatch casualtyStandardApplied directLossStandardApproved =>
      (anyStatus (art179AccidentGrades.expected.map gradeMatch)).and
        (casualtyStandardApplied.and directLossStandardApproved))

/-- 第179条全称充要刻画。 -/
theorem art179_accident_grading_iff
    (grade : Art179AccidentGrade → FactStatus) (cs ls : FactStatus) :
    (art179AccidentGradingCompliance.expected grade cs ls = .established ↔
      (∃ k ∈ art179AccidentGrades.expected, grade k = .established) ∧
      cs = .established ∧ ls = .established) ∧
    (art179AccidentGradingCompliance.expected grade cs ls = .negated ↔
      (∀ k ∈ art179AccidentGrades.expected, grade k = .negated) ∨
      cs = .negated ∨ ls = .negated) := by
  simp [art179AccidentGradingCompliance, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    anyStatus_eq_established_iff, anyStatus_eq_negated_iff]

/-- 第180条第1–2款：特别重大事故由国务院或授权部门组织调查；其他三个等级由民航主管部门或事故发生地地区民航管理机构组织调查。 -/
@[legal_model] def art180InvestigationJurisdiction :
    LegalModel (Art179AccidentGrade → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 180, "1"⟩, "特别重大民用航空器事故由国务院或者国务院授权的部门组织事故调查组进行调查。"⟩
    "特别重大事故专属国务院或其授权部门组织调查；重大、较大、一般事故由国务院民航主管部门或事故发生地地区民航管理机构组织调查。"
    "第一输出为是否属于国务院级调查管辖，第二输出为实际组织主体适格。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 180, "2"⟩, "其他等级的民用航空器事故由国务院民用航空主管部门或者事故发生地地区民用航空管理机构组织事故调查组进行调查，具体办法由国务院民用航空主管部门会同有关部门制定。"⟩ "第2款其他等级事故调查主体。"])
    (externalFacts := ["事故等级、由国务院或国务院授权部门组织调查、由民航主管部门或事发地地区民航管理机构组织调查。"])
    (fun grade byStateCouncilOrAuth byCaacOrRegional =>
      match grade with
      | .extraordinaryMajor => (.established, byStateCouncilOrAuth)
      | .major | .larger | .general => (.negated, byCaacOrRegional))

/-- 第180条全称充要刻画。 -/
theorem art180_investigation_jurisdiction_iff
    (grade : Art179AccidentGrade) (sc caac : FactStatus) :
    ((art180InvestigationJurisdiction.expected grade sc caac).1 = .established ↔
      grade = .extraordinaryMajor) ∧
    ((art180InvestigationJurisdiction.expected grade sc caac).1 = .negated ↔
      grade ≠ .extraordinaryMajor) ∧
    ((art180InvestigationJurisdiction.expected grade sc caac).2 = .established ↔
      (grade = .extraordinaryMajor ∧ sc = .established) ∨
      (grade ≠ .extraordinaryMajor ∧ caac = .established)) ∧
    ((art180InvestigationJurisdiction.expected grade sc caac).2 = .negated ↔
      (grade = .extraordinaryMajor ∧ sc = .negated) ∨
      (grade ≠ .extraordinaryMajor ∧ caac = .negated)) := by
  cases grade <;> simp [art180InvestigationJurisdiction]

/-- 第181条第1–2款：事故调查组依法取证、有关单位人员如实提供情况与信息、地方政府保障现场进入和取证权利。 -/
@[legal_model] def art181InvestigationPowersAndCooperation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 181, "1"⟩, "事故调查组可以根据调查需要，依法要求有关单位提供相关记录、设备、资料，询问当事人等有关人员，查阅、检验和留存证据。有关单位和人员应当如实提供现场情况和事故相关信息。"⟩
    "依法成立的事故调查组享有调取资料、询问人员与留存证据权，有关单位和人员负如实提供义务；地方政府管理事故现场时须保障调查组进入现场与取证权利。"
    "第一输出为有关单位人员如实配合合规，第二输出为地方政府现场保障合规。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 181, "2"⟩, "相关地方人民政府对事故现场实施管理时，应当保障调查组进入现场、获取和使用相关取证资料等权利。"⟩ "第2款地方政府保障调查组进入现场与取证权。"])
    (externalFacts := ["调查组依法提出调查需要、有关单位人员如实提供情况与信息、地方政府保障进入现场及取证权利。"])
    (fun lawfulRequest truthfulDisclosure localGovGuaranteedAccess =>
      (lawfulRequest.and truthfulDisclosure, lawfulRequest.and localGovGuaranteedAccess))

/-- 第181条全称充要刻画。 -/
theorem art181_investigation_powers_iff (r t g : FactStatus) :
    ((art181InvestigationPowersAndCooperation.expected r t g).1 = .established ↔
      r = .established ∧ t = .established) ∧
    ((art181InvestigationPowersAndCooperation.expected r t g).1 = .negated ↔
      r = .negated ∨ t = .negated) ∧
    ((art181InvestigationPowersAndCooperation.expected r t g).2 = .established ↔
      r = .established ∧ g = .established) ∧
    ((art181InvestigationPowersAndCooperation.expected r t g).2 = .negated ↔
      r = .negated ∨ g = .negated) := by
  simp [art181InvestigationPowersAndCooperation, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第182条：查明事故原因的技术调查工作应当与其他事故调查工作相互协调。 -/
@[legal_model] def art182TechnicalInvestigationCoordination :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 182, "1"⟩, "为了查明民用航空器事故原因开展的技术调查工作应当与其他事故调查工作相互协调。开展民用航空器事故技术调查的具体办法由国务院民用航空主管部门制定。"⟩
    "为查明事故原因开展的技术调查须与司法、责任等其他调查工作相互协调，并遵循民航主管部门具体办法。"
    "不合并技术调查与责任追究的法律性质。"
    (externalFacts := ["开展民用航空器事故技术调查、与其他事故调查工作相互协调且符合民航主管部门办法。"])
    (fun isTechnicalInvestigation coordinatedAndCompliant =>
      isTechnicalInvestigation.and coordinatedAndCompliant)

/-- 第182条全称充要刻画。 -/
theorem art182_technical_investigation_iff (t c : FactStatus) :
    (art182TechnicalInvestigationCoordination.expected t c = .established ↔
      t = .established ∧ c = .established) ∧
    (art182TechnicalInvestigationCoordination.expected t c = .negated ↔
      t = .negated ∨ c = .negated) := by
  simp [art182TechnicalInvestigationCoordination, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第183条十二个月事故调查报告公布期限核验输入（使用精确 `Ymd` 公历日期）。 -/
@[legal_model] structure Art183ReportDeadlineFacts where
  accidentDate : Ymd
  publicationDate : Ymd
  specialCircumstancesPreventTimely : FactStatus
  interimProgressPublishedTimely : FactStatus
  startRule : StartRule := .excludeStartDay
  policy : HolidayPolicy := .noRollover
  schedule : DaySchedule := calendarOnlySchedule

/-- 第183条双输出：报告在精确十二个月公历期内公布、履行按期公布或特殊情况下及时公布调查进展的法定义务。 -/
@[legal_auxiliary "第183条事故调查报告公布期限双输出"]
structure Art183ReportDeadlineOutcome where
  publishedWithinTwelveMonths : FactStatus
  disclosureDutySatisfied : FactStatus
  deriving DecidableEq, Repr

/-- 第183条：自民用航空器事故发生之日起十二个月内依法公布事故调查报告；特殊情况不能按期公布的须及时公布调查进展。 -/
@[legal_model] def art183ReportPublicationDeadline :
    LegalModel (Art183ReportDeadlineFacts → Art183ReportDeadlineOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 183, "1"⟩, "组织事故调查的单位应当自民用航空器事故发生之日起十二个月内依法公布事故调查报告。特殊情况下不能按期公布事故调查报告的，应当及时公布调查进展情况。"⟩
    "直接调用 `TimePeriod.computePeriodEnd` 按精确公历十二个月计算公布届满日；未能按期公布须同时具备特殊情况且及时公布调查进展方满足公布义务。"
    "对“自民用航空器事故发生之日起十二个月内”排除或包含事故当日两种起算读法，另设双候选解释。"
    (externalFacts := ["事故发生日期、调查报告公布日期、存在特殊情况不能按期公布、及时公布调查进展情况。"])
    (fun f =>
      let onTime := withinCalendarPeriod f.accidentDate f.publicationDate (.months 12)
        f.startRule f.policy f.schedule
      let satisfied := onTime.or
        (f.specialCircumstancesPreventTimely.and f.interimProgressPublishedTimely)
      ⟨onTime, satisfied⟩)

/-- 第183条全称充要刻画。 -/
theorem art183_report_deadline_iff (f : Art183ReportDeadlineFacts) :
    ((art183ReportPublicationDeadline.expected f).publishedWithinTwelveMonths = .established ↔
      ∃ endDay,
        exactPeriodEnd f.accidentDate (.months 12) f.startRule f.policy f.schedule = .determined endDay ∧
        f.accidentDate.valid = true ∧ f.publicationDate.valid = true ∧ endDay.valid = true ∧
        f.accidentDate.toOrdinal ≤ f.publicationDate.toOrdinal ∧
        f.publicationDate.toOrdinal ≤ endDay.toOrdinal) ∧
    ((art183ReportPublicationDeadline.expected f).publishedWithinTwelveMonths = .negated ↔
      ∃ endDay,
        exactPeriodEnd f.accidentDate (.months 12) f.startRule f.policy f.schedule = .determined endDay ∧
        f.accidentDate.valid = true ∧ f.publicationDate.valid = true ∧ endDay.valid = true ∧
        f.accidentDate.toOrdinal ≤ f.publicationDate.toOrdinal ∧
        endDay.toOrdinal < f.publicationDate.toOrdinal) ∧
    ((art183ReportPublicationDeadline.expected f).disclosureDutySatisfied = .established ↔
      (∃ endDay,
        exactPeriodEnd f.accidentDate (.months 12) f.startRule f.policy f.schedule = .determined endDay ∧
        f.accidentDate.valid = true ∧ f.publicationDate.valid = true ∧ endDay.valid = true ∧
        f.accidentDate.toOrdinal ≤ f.publicationDate.toOrdinal ∧
        f.publicationDate.toOrdinal ≤ endDay.toOrdinal) ∨
      (f.specialCircumstancesPreventTimely = .established ∧
       f.interimProgressPublishedTimely = .established)) ∧
    ((art183ReportPublicationDeadline.expected f).disclosureDutySatisfied = .negated ↔
      (∃ endDay,
        exactPeriodEnd f.accidentDate (.months 12) f.startRule f.policy f.schedule = .determined endDay ∧
        f.accidentDate.valid = true ∧ f.publicationDate.valid = true ∧ endDay.valid = true ∧
        f.accidentDate.toOrdinal ≤ f.publicationDate.toOrdinal ∧
        endDay.toOrdinal < f.publicationDate.toOrdinal) ∧
      (f.specialCircumstancesPreventTimely = .negated ∨
       f.interimProgressPublishedTimely = .negated)) := by
  simp [art183ReportPublicationDeadline, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff,
    withinCalendarPeriod_eq_established_iff, withinCalendarPeriod_eq_negated_iff]

/-- 第183条起算日双候选核验输入。 -/
@[legal_model] structure Art183StartDayCase where
  accidentDate : Ymd
  publicationDate : Ymd
  deriving DecidableEq, Repr

/-- 第183条起算日双候选输出。 -/
@[legal_auxiliary "第183条十二个月期限起算日双候选输出"]
structure Art183StartDayDualOutcome where
  withinIfExcludeStartDay : Option Bool
  withinIfIncludeStartDay : Option Bool
  deriving DecidableEq, Repr

/-- 第183条“自民用航空器事故发生之日起十二个月内”排除起算日与包含起算日双候选求值函数。 -/
@[legal_model] def art183StartDayDualEval :
    LegalModel (Art183StartDayCase → Art183StartDayDualOutcome) :=
  LegalModel.literal
    art183ReportPublicationDeadline.reading.source
    "并行比较“自事故发生之日起十二个月内”按民法典/通例次日起算（`.excludeStartDay`）与字面含当日（`.includeStartDay`）两项读法。"
    "保持 `.unverified` 留交法学复核。"
    (methods := [.literal, .systematic])
    (fun c =>
      let evalRule (r : StartRule) : Option Bool :=
        match exactPeriodEnd c.accidentDate (.months 12) r .noRollover calendarOnlySchedule with
        | .determined endDay =>
          match ymdLe? c.accidentDate c.publicationDate, ymdLe? c.publicationDate endDay with
          | some true, some ok => some ok
          | _, _ => none
        | .unknown _ => none
      ⟨evalRule .excludeStartDay, evalRule .includeStartDay⟩)

/-- 候选解释一：排除事故发生当日（次日起算十二个月，符合民法典第201条通例）。 -/
@[legal_model] def art183ExcludeStartCandidate :
    Interpretation.Candidate Art183StartDayCase where
  id := "cn_05_024-art183-exclude-start-day"
  provisionId := "cn_05_024:2026-07-01:183.1"
  methods := [.systematic]
  basis := { kind := .statutoryText
             sourceTitle := "《民用航空法》第183条（参照期间次日起算通例排除事故当日）"
             scopeNote := "待法学复核，不自动选边。" }
  status := .unverified
  applies := fun c => c.accidentDate.valid = true ∧ c.publicationDate.valid = true
  holds := fun c => (art183StartDayDualEval.expected c).withinIfExcludeStartDay = some true

/-- 候选解释二：包含事故发生当日（字面自事故发生之日起满十二个月）。 -/
@[legal_model] def art183IncludeStartCandidate :
    Interpretation.Candidate Art183StartDayCase where
  id := "cn_05_024-art183-include-start-day"
  provisionId := "cn_05_024:2026-07-01:183.1"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "《民用航空法》第183条（字面包含事故发生当日口径）"
             scopeNote := "待法学复核，不自动选边。" }
  status := .unverified
  applies := fun c => c.accidentDate.valid = true ∧ c.publicationDate.valid = true
  holds := fun c => (art183StartDayDualEval.expected c).withinIfIncludeStartDay = some true

/-- 第183条起算日双候选容器与绑定。 -/
@[legal_model] structure Art183StartDayCandidatePair where
  excludeStartDay : Interpretation.Candidate Art183StartDayCase
  includeStartDay : Interpretation.Candidate Art183StartDayCase

@[legal_model] def art183StartDayCandidates : LegalModel Art183StartDayCandidatePair :=
  LegalModel.literal
    art183ReportPublicationDeadline.reading.source
    "并列绑定第183条十二个月公布期限起算日排除与包含两项未核验候选解释。"
    "均保持 `.unverified` 状态。"
    (methods := [.literal, .systematic])
    ⟨art183ExcludeStartCandidate, art183IncludeStartCandidate⟩

/-- 第183条起算日双候选全称精确分歧域定理。 -/
theorem art183_start_day_disagreement_iff (c : Art183StartDayCase) (eEx eIn : Ymd)
    (hEx : exactPeriodEnd c.accidentDate (.months 12) .excludeStartDay .noRollover calendarOnlySchedule = .determined eEx)
    (hIn : exactPeriodEnd c.accidentDate (.months 12) .includeStartDay .noRollover calendarOnlySchedule = .determined eIn)
    (hva : c.accidentDate.valid = true) (hvp : c.publicationDate.valid = true)
    (hvEx : eEx.valid = true) (hvIn : eIn.valid = true)
    (hord : c.accidentDate.toOrdinal ≤ c.publicationDate.toOrdinal) :
    (art183ExcludeStartCandidate.holds c ∧ ¬ art183IncludeStartCandidate.holds c) ↔
      (eIn.toOrdinal < c.publicationDate.toOrdinal ∧ c.publicationDate.toOrdinal ≤ eEx.toOrdinal) := by
  unfold art183ExcludeStartCandidate art183IncludeStartCandidate art183StartDayDualEval
  simp only [literal_expected, hEx, hIn, ymdLe?, hva, hvp, hvEx, hvIn, Bool.and_self, ↓reduceIte,
    hord, decide_true, Option.some.injEq, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, hn2⟩
    exact ⟨Nat.lt_of_not_le hn2, h1⟩
  · rintro ⟨hlt, h1⟩
    exact ⟨h1, Nat.not_le.mpr hlt⟩

/-- 第183条闰年截断与三态非重言见证（2024-02-29 → 2025-02-28；2026-07-01 起算 2027-06-30/07-01/07-02 三态分流）。 -/
theorem art183_start_day_witness_and_leap :
    DisagreeOn
      (fun c => c.accidentDate.valid = true ∧ c.publicationDate.valid = true)
      art183ExcludeStartCandidate.holds
      art183IncludeStartCandidate.holds ∧
    exactPeriodEnd ⟨2024, 2, 29⟩ (.months 12) = .determined ⟨2025, 2, 28⟩ ∧
    art183StartDayDualEval.expected ⟨⟨2026, 7, 1⟩, ⟨2027, 6, 30⟩⟩ = ⟨some true, some true⟩ ∧
    art183StartDayDualEval.expected ⟨⟨2026, 7, 1⟩, ⟨2027, 7, 1⟩⟩ = ⟨some true, some false⟩ ∧
    art183StartDayDualEval.expected ⟨⟨2026, 7, 1⟩, ⟨2027, 7, 2⟩⟩ = ⟨some false, some false⟩ := by
  refine ⟨⟨⟨⟨2026, 7, 1⟩, ⟨2027, 7, 1⟩⟩, by decide,
    Or.inl ⟨by simp [art183ExcludeStartCandidate]; decide,
            by simp [art183IncludeStartCandidate]; decide⟩⟩,
    by decide, by decide, by decide, by decide⟩

/-- 第184条：我国参加或者组织的对境外民用航空器事故调查，按照我国缔结或者参加的国际条约规定执行。 -/
@[legal_model] def art184OffshoreAccidentInvestigation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 184, "1"⟩, "我国参加或者组织的对境外发生的民用航空器事故的调查工作，按照我国缔结或者参加的国际条约的规定执行。"⟩
    "境外发生的民用航空器事故由我国参加或组织调查的，适用我国缔结或参加的国际条约（如《芝加哥公约》附件13）。"
    "我国境内事故调查另依第180–183条（外国航空器衔接第213条）。"
    (externalFacts := ["事故发生于我国境外、我国参加或组织调查、符合我国缔结或参加的国际条约规定。"])
    (fun occurredAbroad prcParticipatesOrOrganizes compliesWithTreaty =>
      occurredAbroad.and (prcParticipatesOrOrganizes.and compliesWithTreaty))

/-- 第184条全称充要刻画。 -/
theorem art184_offshore_investigation_iff (a p t : FactStatus) :
    (art184OffshoreAccidentInvestigation.expected a p t = .established ↔
      a = .established ∧ p = .established ∧ t = .established) ∧
    (art184OffshoreAccidentInvestigation.expected a p t = .negated ↔
      a = .negated ∨ p = .negated ∨ t = .negated) := by
  simp [art184OffshoreAccidentInvestigation, FactStatus.and_eq_established_iff, and_eq_negated_iff]

end CnLaw.Semantics.Economic.CivilAviation.SearchRescueAndAccidentInvestigation
