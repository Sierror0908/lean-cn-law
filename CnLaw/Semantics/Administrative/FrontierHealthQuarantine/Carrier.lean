import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.FixedFine

/-!
# 《中华人民共和国国境卫生检疫法》交通运输工具负责人在口岸的责任
2024 年 6 月 28 日修订，按全国目录施行日 2025-01-01 定位。
https://wsjk.ln.gov.cn/wsjk/zfxxgk/fdzdgknr/lzyj/fl/2025102214401822065/index.shtml

第14条第2款的单次行为、第17条的报告事件，分别接入第45条第1款第（四）（五）项。
各项独立认定。只核验本法规定的基础处置，不计算多行为合并处罚。
-/
namespace CnLaw.Semantics.FrontierHealthQuarantine
open CnLaw CnLaw.Organization CnLaw.Semantics.FixedFine

@[legal_auxiliary "三值析取成立的逻辑等价式"]
private theorem or_established (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立的逻辑等价式"]
private theorem not_established (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-- 以行为发生时为准。出境查验后仅含尚未出境的时间。 -/
@[legal_model, legal_non_action] inductive Phase where
  | inboundBeforeEnd
  | outboundAfterEndBeforeExit
  | outsideWindow
  | unknown
  deriving DecidableEq

attribute [legal_auxiliary "禁限时段之外的状态分流构造子"] Phase.outsideWindow
attribute [legal_auxiliary "查验时点未核定的状态分流构造子"] Phase.unknown

/-- 每次评价一个已发生行为。人员逐人判断，引航员身份可待核。 -/
@[legal_model, legal_non_action] inductive Act where
  | leaveDesignatedSite | handleGoodsOrArticles | embarkOrDisembark (pilot : FactStatus)
  deriving DecidableEq

@[legal_model] def movement (phase : Phase) (act : Act) (emergency permission : FactStatus) :
    FactStatus :=
  let window : FactStatus := match phase with
    | .inboundBeforeEnd | .outboundAfterEndBeforeExit => .established
    | .outsideWindow => .negated
    | .unknown => .undetermined
  let covered : FactStatus := match act with
    | .embarkOrDisembark pilot => pilot.not
    | _ => .established
  window.and (covered.and (emergency.not.and permission.not))

@[legal_source] def art14 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_009", "2024-06-28", .ordinary 14, "2"⟩
  quotation := "除避险等紧急情况外，进境的交通运输工具在检疫查验结束前、出境的交通运输工具在检疫查验结束后至出境前，未经海关准许，不得驶离指定的检疫查验地点，不得装卸货物、物品，不得上下引航员以外的人员。"

@[legal_model] def movementRule : LegalModel (Phase → Act → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art14, methods := [.literal]
     conclusion := "两个方向各有禁限时段，紧急情况与海关准许分别排除三类禁止，引航员例外只修饰人员上下。"
     scopeNote := "仅判本款禁止是否被违反，不能据此取得其他许可。"
     assumptions := ["一次选取一个行为，混合上下人员逐人核验。"]
     externalFacts := ["进出境方向及查验时点、行为、引航员身份、紧急情况、海关准许。"] }, movement⟩

theorem movement_iff (p : Phase) (a : Act) (e h : FactStatus) :
    movement p a e h = .established ↔
      (p = .inboundBeforeEnd ∨ p = .outboundAfterEndBeforeExit) ∧
      (a = .leaveDesignatedSite ∨ a = .handleGoodsOrArticles ∨ a = .embarkOrDisembark .negated) ∧
      e = .negated ∧ h = .negated := by
  cases p <;> cases a <;> simp [movement, FactStatus.and_eq_established_iff, not_established]

/-- 各字段均为在相应时点发现的事实。死亡原因不明须经认定，缺材料仍为待定。 -/
@[legal_model] structure Discovery where
  inspected : FactStatus
  stayingAtPort : FactStatus
  infected : FactStatus
  suspected : FactStatus
  deathNotFromAccidentalInjury : FactStatus
  causeUnknown : FactStatus
  deriving DecidableEq

/-- 本条仅取负责人立即向海关报告的义务。 -/
@[legal_model] def reportDue (d : Discovery) : FactStatus :=
  d.inspected.and (d.stayingAtPort.and (d.infected.or (d.suspected.or
    (d.deathNotFromAccidentalInjury.and d.causeUnknown))))

@[legal_source] def art17 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_009", "2024-06-28", .ordinary 17, "1"⟩
  quotation := "已经实施检疫查验的交通运输工具在口岸停留期间，发现检疫传染病染疫人、疑似染疫人或者有人非因意外伤害死亡且死因不明的，交通运输工具负责人应当立即向海关报告，海关应当依照本法规定采取相应的措施。"

@[legal_model] def reportRule : LegalModel (Discovery → FactStatus) :=
  ⟨{ source := art17, methods := [.literal]
     conclusion := "染疫、疑似各自足够，只有死亡分支须同时符合非因意外伤害死亡和死因不明。"
     scopeNote := "限已经实施检疫查验且在口岸停留的交通运输工具，不推断海关措施。"
     assumptions := ["两个死亡条件指向同一人。"]
     externalFacts := ["查验及停留状态、发现检疫传染病染疫人或疑似染疫人、死亡及原因认定。"] }, reportDue⟩

theorem reportDue_iff (d : Discovery) :
    reportDue d = .established ↔ d.inspected = .established ∧ d.stayingAtPort = .established ∧
      (d.infected = .established ∨ d.suspected = .established ∨
        d.deathNotFromAccidentalInjury = .established ∧ d.causeUnknown = .established) := by
  simp only [reportDue, FactStatus.and_eq_established_iff, or_established]

/-- 同一负责人按项核验。第（五）项的报告须立即向海关作出。 -/
@[legal_model, legal_non_action] inductive Incident where
  | fourth (phase : Phase) (act : Act) (emergency permission : FactStatus)
  | fifth (discovery : Discovery) (immediateReportToCustoms : FactStatus)
  deriving DecidableEq

@[legal_model] def breach : Incident → FactStatus
  | .fourth p a e h => movement p a e h
  | .fifth d r => (reportDue d).and r.not

/-- 区分不适用、要件待核、已须责令改正并警告。后者的罚款档次可单独待核。 -/
@[legal_model, legal_non_action] inductive Response where
  | outside
  | pending
  | correctAndWarn (fine : Option Route)
  deriving DecidableEq

attribute [legal_auxiliary "三值核验未触发状态输出构造子"] Response.outside
attribute [legal_auxiliary "三值核验要件待核状态输出构造子"] Response.pending

@[legal_model] def response (i : Incident) (responsible serious : FactStatus) : Response :=
  match responsible.and (breach i) with
  | .negated => .outside
  | .undetermined => .pending
  | .established => .correctAndWarn (match serious with
    | .established => some (.band false 50000 300000)
    | .negated => some (.band true 0 50000)
    | .undetermined => none)

@[legal_source] def art45 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_009", "2024-06-28", .ordinary 45, "1"⟩
  quotation := "违反本法规定，有下列情形之一的，对交通运输工具负责人，由海关责令改正，给予警告，可以并处五万元以下的罚款；情节严重的，并处五万元以上三十万元以下的罚款：\n（一）未按照规定向海关申报与检疫查验有关的事项或者不如实申报有关事项；\n（二）拒绝接受对交通运输工具的检疫查验或者拒绝实施卫生处理；\n（三）未取得进境检疫证或者出境检疫证，交通运输工具擅自进境或者出境；\n（四）未经海关准许，交通运输工具驶离指定的检疫查验地点，装卸货物、物品或者上下人员；\n（五）已经实施检疫查验的交通运输工具在口岸停留期间，发现检疫传染病染疫人、疑似染疫人或者有人非因意外伤害死亡且死因不明的，未立即向海关报告；\n（六）过境的交通运输工具在中国境内装卸货物、物品或者上下人员，或者添加燃料、饮用水、食品和供应品不接受海关监督。"

@[legal_source] def fourthItem : LawSource.SourceText where
  provision := ⟨.registered "cn_04_009", "2024-06-28", .ordinary 45, "1.4"⟩
  quotation := "（四）未经海关准许，交通运输工具驶离指定的检疫查验地点，装卸货物、物品或者上下人员；"

@[legal_source] def fifthItem : LawSource.SourceText where
  provision := ⟨.registered "cn_04_009", "2024-06-28", .ordinary 45, "1.5"⟩
  quotation := "（五）已经实施检疫查验的交通运输工具在口岸停留期间，发现检疫传染病染疫人、疑似染疫人或者有人非因意外伤害死亡且死因不明的，未立即向海关报告；"

@[legal_model] def responseRule : LegalModel (Incident → FactStatus → FactStatus → Response) :=
  ⟨{ source := art45, methods := [.literal, .systematic]
     supporting := [⟨fourthItem, .relatedProvision, "本款第四项列明行为。"⟩,
       ⟨art14, .relatedProvision, "同版第十四条第二款限定违反本法规定的范围。"⟩,
       ⟨fifthItem, .relatedProvision, "本款第五项要求未立即报告。"⟩,
       ⟨art17, .relatedProvision, "同版第十七条确定报告义务。"⟩]
     conclusion := "按违反本法规定回接行为规范。海关责令改正并警告，普通档可不并罚，严重档必须并罚，两档均含五万元。"
     scopeNote := "仅第一款第四、五项的交通运输工具负责人，不处理其他处罚依据、减免或竞合。"
     assumptions := ["FixedFine 档端点用元，提案用分，零表示未并处罚款。"]
     externalFacts := ["负责人身份、行为与发现事实、是否立即向海关报告、情节严重与否。"] }, response⟩

theorem failure_iff (d : Discovery) (r : FactStatus) :
    breach (.fifth d r) = .established ↔ reportDue d = .established ∧ r = .negated := by
  simp only [breach, FactStatus.and_eq_established_iff, not_established]

theorem penalty_iff (i : Incident) (who s : FactStatus) (f : Option Route) :
    response i who s = .correctAndWarn f ↔ who = .established ∧ breach i = .established ∧
      ((s = .negated ∧ f = some (.band true 0 50000)) ∨
       (s = .established ∧ f = some (.band false 50000 300000)) ∨
       (s = .undetermined ∧ f = none)) := by
  rw [← and_assoc, ← FactStatus.and_eq_established_iff]
  unfold response
  cases who.and (breach i) <;> cases s <;> simp [eq_comm]

theorem pending_iff (i : Incident) (who s : FactStatus) :
    response i who s = .pending ↔ who ≠ .negated ∧ breach i ≠ .negated ∧
      (who = .undetermined ∨ breach i = .undetermined) := by
  unfold response
  cases who <;> cases breach i <;> cases s <;> decide

/-- 提案按分，零只代表不并罚。情节未定时没有已选定的档次。 -/
theorem fine_iff (i : Incident) (who s : FactStatus) (n : Nat) :
    (∃ f, response i who s = .correctAndWarn (some f) ∧ accepts f n) ↔
      who = .established ∧ breach i = .established ∧
      ((s = .negated ∧ n ≤ 5000000) ∨
       (s = .established ∧ 5000000 ≤ n ∧ n ≤ 30000000)) := by
  rw [← and_assoc, ← FactStatus.and_eq_established_iff]
  unfold response
  cases who.and (breach i) <;> cases s <;> simp [accepts_band] <;> omega

/-- 仅按第四项的人员字面匹配会误报。紧急情况也排除驶离禁令。 -/
theorem exceptions (s : FactStatus) :
    response (.fourth .inboundBeforeEnd (.embarkOrDisembark .established) .negated .negated)
      .established s = .outside ∧
    response (.fourth .outboundAfterEndBeforeExit .leaveDesignatedSite .established .negated)
      .established s = .outside := by constructor <;> rfl

example :
    response (.fourth .inboundBeforeEnd (.embarkOrDisembark .negated) .negated .negated)
      .established .negated = .correctAndWarn (some (.band true 0 50000)) ∧
    movement .outsideWindow .handleGoodsOrArticles .negated .negated = .negated ∧
    movement .outboundAfterEndBeforeExit .handleGoodsOrArticles .negated .established = .negated ∧
    movement .inboundBeforeEnd .leaveDesignatedSite .undetermined .negated = .undetermined := by decide

example :
    let d : Discovery := ⟨.established, .established, .negated, .negated, .established, .established⟩
    response (.fifth d .negated) .established .established =
      .correctAndWarn (some (.band false 50000 300000)) ∧
    response (.fifth d .established) .established .established = .outside ∧
    reportDue { d with causeUnknown := .negated } = .negated ∧
    reportDue { d with causeUnknown := .undetermined } = .undetermined ∧
    reportDue { d with suspected := .established, causeUnknown := .negated } = .established := by decide

/-- 同一违规，仅改变严重程度。五万元同时落入两档，不能倒推严重程度。 -/
theorem fine_edges :
    let i := Incident.fourth .outboundAfterEndBeforeExit .handleGoodsOrArticles .negated .negated
    let check := fun s n => match response i .established s with
      | .correctAndWarn (some f) => inspect f n
      | _ => Result.outside
    check .negated 0 = .discretionaryOmission ∧ check .negated 1 = .within ∧
    check .negated 5000000 = .within ∧ check .negated 5000001 = .above ∧
    check .established 0 = .requiredButOmitted ∧ check .established 4999999 = .below ∧
    check .established 5000000 = .within ∧ check .established 30000000 = .within ∧
    check .established 30000001 = .above := by decide

/-! ## 逐条原文—规则机器核验投影（第 14、17、45 条） -/

/-- 第 14、17、45 条规范分句与违法情形列举项。 -/
@[legal_model, legal_non_action] inductive CarrierNormClause where
  | art14Para1BoardingAndTelecom
  | art14Para2PortMovementBan
  | art17Para1MasterReportDuty
  | art17Para1CustomsMeasureDuty
  | art45Para1CarrierPenaltyStem
  | art45Para1Item1FalseDeclaration
  | art45Para1Item2RefuseInspection
  | art45Para1Item3NoCertificate
  | art45Para1Item4UnauthorizedMovement
  | art45Para1Item5FailureToReport
  | art45Para1Item6TransitBreach
  | art45Para2CargoPenaltyStem
  | art45Para2Item1CargoBreach
  | art45Para2Item2RemainsBreach
  deriving DecidableEq, Repr

@[legal_model] def art14Para1Model : LegalModel (List CarrierNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_009", "2024-06-28"⟩ (.ordinary 14) "1"
    "海关可以登临交通运输工具进行检疫查验，对符合规定条件的，可以采取电讯方式进行检疫查验。").literalModel
    "海关可以登临或采取电讯方式对交通运输工具进行检疫查验。"
    "仅核对第 14 条第 1 款。"
    [.art14Para1BoardingAndTelecom]
@[legal_model] def art14Para1Map : LegalModel.EnumerationMapping art14Para1Model :=
  art14Para1Model.mapSingleExplicit "海关可以登临交通运输工具进行检疫查验，对符合规定条件的，可以采取电讯方式进行检疫查验" [.art14Para1BoardingAndTelecom]
@[norm_projection] def art14Para1Projection : LegalModel.EnumerationProjection art14Para1Model :=
  art14Para1Map.statement .authority "海关"
    (decode := art14Para1Map.decodeExact
      "登临交通运输工具进行检疫查验；对符合规定条件的，采取电讯方式进行检疫查验"
      "海关可以登临交通运输工具进行检疫查验，对符合规定条件的，可以采取电讯方式进行检疫查验")
    (prerequisites := ["符合规定条件（电讯方式）"])

@[legal_model] def phaseScopeModel : LegalModel (List Phase) :=
  art14.literalModel
    "第 14 条第 2 款两项法定禁限时段。"
    "绑定 Phase 法定构造子至第 14 条第 2 款原文。"
    [.inboundBeforeEnd, .outboundAfterEndBeforeExit]
@[legal_model] def phaseScopeMap : LegalModel.EnumerationMapping phaseScopeModel :=
  phaseScopeModel.mapAtoms [
    ("进境的交通运输工具在检疫查验结束前", .inboundBeforeEnd),
    ("出境的交通运输工具在检疫查验结束后至出境前", .outboundAfterEndBeforeExit)
  ]

@[legal_model] def actScopeModel : LegalModel (List Act) :=
  art14.literalModel
    "第 14 条第 2 款三类受禁行为。"
    "绑定 Act 法定构造子至第 14 条第 2 款原文。"
    [.leaveDesignatedSite, .handleGoodsOrArticles, .embarkOrDisembark .negated]
@[legal_model] def actScopeMap : LegalModel.EnumerationMapping actScopeModel :=
  actScopeModel.mapAtoms [
    ("不得驶离指定的检疫查验地点", .leaveDesignatedSite),
    ("不得装卸货物、物品", .handleGoodsOrArticles),
    ("不得上下引航员以外的人员", .embarkOrDisembark .negated)
  ]

@[legal_model] def incidentScopeModel : LegalModel (List Incident) :=
  art45.literalModel
    "第 45 条第 1 款第（四）（五）项受处罚情形。"
    "绑定 Incident 法定构造子至第 45 条第 1 款第（四）（五）项原文。"
    [.fourth .inboundBeforeEnd .leaveDesignatedSite .negated .negated,
     .fifth ⟨.established, .established, .established, .negated, .negated, .negated⟩ .negated]
@[legal_model] def incidentScopeMap : LegalModel.EnumerationMapping incidentScopeModel :=
  incidentScopeModel.mapAtoms [
    ("（四）未经海关准许，交通运输工具驶离指定的检疫查验地点，装卸货物、物品或者上下人员；",
      .fourth .inboundBeforeEnd .leaveDesignatedSite .negated .negated),
    ("（五）已经实施检疫查验的交通运输工具在口岸停留期间，发现检疫传染病染疫人、疑似染疫人或者有人非因意外伤害死亡且死因不明的，未立即向海关报告；",
      .fifth ⟨.established, .established, .established, .negated, .negated, .negated⟩ .negated)
  ]

@[legal_model] def responseScopeModel : LegalModel (List Response) :=
  art45.literalModel
    "第 45 条第 1 款责令改正并给予警告的基础处置。"
    "绑定 Response 法定构造子至第 45 条第 1 款原文。"
    [.correctAndWarn none]
@[legal_model] def responseScopeMap : LegalModel.EnumerationMapping responseScopeModel :=
  responseScopeModel.mapSingleExplicit "由海关责令改正，给予警告" [.correctAndWarn none]

@[legal_model] def art14Para2Model : LegalModel (List CarrierNormClause) :=
  art14.literalModel
    "除避险等紧急情况外，进出境交通运输工具在指定时段未经海关准许不得驶离、装卸或上下非引航员人员。"
    "仅核对第 14 条第 2 款。"
    [.art14Para2PortMovementBan]
@[legal_model] def art14Para2Map : LegalModel.EnumerationMapping art14Para2Model :=
  art14Para2Model.mapSingleExplicit "除避险等紧急情况外，进境的交通运输工具在检疫查验结束前、出境的交通运输工具在检疫查验结束后至出境前，未经海关准许，不得驶离指定的检疫查验地点，不得装卸货物、物品，不得上下引航员以外的人员"
  [.art14Para2PortMovementBan]
@[norm_projection] def art14Para2Projection : LegalModel.EnumerationProjection art14Para2Model :=
  art14Para2Map.statement .prohibition "进境出境交通运输工具"
    (decode := art14Para2Map.decodeExact
      "未经海关准许，不得驶离指定的检疫查验地点，不得装卸货物、物品，不得上下引航员以外的人员"
      "除避险等紧急情况外，进境的交通运输工具在检疫查验结束前、出境的交通运输工具在检疫查验结束后至出境前，未经海关准许，不得驶离指定的检疫查验地点，不得装卸货物、物品，不得上下引航员以外的人员")
    (prerequisites := ["进境交通运输工具在检疫查验结束前", "出境交通运输工具在检疫查验结束后至出境前"])
    (exceptions := ["避险等紧急情况"])

@[legal_model] def art17Para1FullModel : LegalModel (List CarrierNormClause) :=
  art17.literalModel
    "已经实施检疫查验的交通运输工具在口岸停留期间发现法定情形的报告与处置全文。"
    "核对第 17 条第 1 款完整原文。"
    [.art17Para1MasterReportDuty, .art17Para1CustomsMeasureDuty]
@[legal_model] def art17Para1FullMap : LegalModel.EnumerationMapping art17Para1FullModel :=
  art17Para1FullModel.mapAtoms [
    ("已经实施检疫查验的交通运输工具在口岸停留期间，发现检疫传染病染疫人、疑似染疫人或者有人非因意外伤害死亡且死因不明的，交通运输工具负责人应当立即向海关报告", .art17Para1MasterReportDuty),
    ("海关应当依照本法规定采取相应的措施", .art17Para1CustomsMeasureDuty)
  ]

@[legal_model] def art17Para1ReportModel : LegalModel (List CarrierNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_009", "2024-06-28"⟩ (.ordinary 17) "1"
    "交通运输工具负责人应当立即向海关报告").literalModel
    "交通运输工具负责人发现法定疫情或死因不明情形应当立即向海关报告。"
    "仅核对第 17 条负责人报告义务分句。"
    [.art17Para1MasterReportDuty]
@[legal_model] def art17Para1ReportMap : LegalModel.EnumerationMapping art17Para1ReportModel :=
  art17Para1ReportModel.mapSingleExplicit "交通运输工具负责人应当立即向海关报告" [.art17Para1MasterReportDuty]
@[norm_projection] def art17Para1ReportProjection : LegalModel.EnumerationProjection art17Para1ReportModel :=
  art17Para1ReportMap.statement .duty "交通运输工具负责人"
    (decode := art17Para1ReportMap.decodeExact "立即向海关报告" "交通运输工具负责人应当立即向海关报告")
    (prerequisites := ["已经实施检疫查验的交通运输工具在口岸停留期间", "发现检疫传染病染疫人、疑似染疫人或者有人非因意外伤害死亡且死因不明"])
    (proceduralTiming := some "立即")

@[legal_model] def art17Para1CustomsModel : LegalModel (List CarrierNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_009", "2024-06-28"⟩ (.ordinary 17) "1"
    "海关应当依照本法规定采取相应的措施").literalModel
    "海关接到报告或发现法定情形应当依照本法规定采取相应措施。"
    "仅核对第 17 条海关处置义务分句。"
    [.art17Para1CustomsMeasureDuty]
@[legal_model] def art17Para1CustomsMap : LegalModel.EnumerationMapping art17Para1CustomsModel :=
  art17Para1CustomsModel.mapSingleExplicit "海关应当依照本法规定采取相应的措施" [.art17Para1CustomsMeasureDuty]
@[norm_projection] def art17Para1CustomsProjection : LegalModel.EnumerationProjection art17Para1CustomsModel :=
  art17Para1CustomsMap.statement .duty "海关"
    (decode := art17Para1CustomsMap.decodeExact "依照本法规定采取相应的措施" "海关应当依照本法规定采取相应的措施")
    (prerequisites := ["发现检疫传染病染疫人、疑似染疫人或者有人非因意外伤害死亡且死因不明"])

@[legal_model] def art45Para1StemModel : LegalModel (List CarrierNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_009", "2024-06-28"⟩ (.ordinary 45) "1"
    "违反本法规定，有下列情形之一的，对交通运输工具负责人，由海关责令改正，给予警告，可以并处五万元以下的罚款；情节严重的，并处五万元以上三十万元以下的罚款：").literalModel
    "交通运输工具负责人违反本法规定有列举情形之一的由海关责令改正、警告并可处罚款。"
    "仅核对第 45 条第 1 款统领句。"
    [.art45Para1CarrierPenaltyStem]
@[legal_model] def art45Para1StemMap : LegalModel.EnumerationMapping art45Para1StemModel :=
  art45Para1StemModel.mapSingleExplicit "违反本法规定，有下列情形之一的，对交通运输工具负责人，由海关责令改正，给予警告，可以并处五万元以下的罚款；情节严重的，并处五万元以上三十万元以下的罚款"
  [.art45Para1CarrierPenaltyStem]
@[norm_projection] def art45Para1StemProjection : LegalModel.EnumerationProjection art45Para1StemModel :=
  art45Para1StemMap.statement .penalty "交通运输工具负责人"
    (decode := art45Para1StemMap.decodeExact
      "有列举情形之一的，由海关责令改正，给予警告，可以并处五万元以下的罚款；情节严重的，并处五万元以上三十万元以下的罚款"
      "违反本法规定，有下列情形之一的，对交通运输工具负责人，由海关责令改正，给予警告，可以并处五万元以下的罚款；情节严重的，并处五万元以上三十万元以下的罚款")
    (prerequisites := ["违反本法规定", "有下列情形之一：未按规定申报或不如实申报；拒绝检疫查验或卫生处理；未取得检疫证擅自进境出境；未经准许驶离指定地点装卸货物上下人员；发现染疫人、疑似染疫人或非意外死亡未立即报告；过境交通工具在中国境内装卸货物上下人员或添加燃料等不接受海关监督"])
    (quantityConstraint := some "五万元以下；情节严重的五万元以上三十万元以下")

@[legal_model] def art45Para1ItemsModel : LegalModel (List CarrierNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_009", "2024-06-28"⟩ (.ordinary 45) "1"
    "违反本法规定，有下列情形之一的，对交通运输工具负责人，由海关责令改正，给予警告，可以并处五万元以下的罚款；情节严重的，并处五万元以上三十万元以下的罚款：\n（一）未按照规定向海关申报与检疫查验有关的事项或者不如实申报有关事项；\n（二）拒绝接受对交通运输工具的检疫查验或者拒绝实施卫生处理；\n（三）未取得进境检疫证或者出境检疫证，交通运输工具擅自进境或者出境；\n（四）未经海关准许，交通运输工具驶离指定的检疫查验地点，装卸货物、物品或者上下人员；\n（五）已经实施检疫查验的交通运输工具在口岸停留期间，发现检疫传染病染疫人、疑似染疫人或者有人非因意外伤害死亡且死因不明的，未立即向海关报告；\n（六）过境的交通运输工具在中国境内装卸货物、物品或者上下人员，或者添加燃料、饮用水、食品和供应品不接受海关监督。").literalModel
    "第 45 条第 1 款六项列明交通运输工具负责人违法情形。"
    "核对第 45 条第 1 款六项违法情形全文。"
    [.art45Para1Item1FalseDeclaration, .art45Para1Item2RefuseInspection, .art45Para1Item3NoCertificate,
     .art45Para1Item4UnauthorizedMovement, .art45Para1Item5FailureToReport, .art45Para1Item6TransitBreach]
@[legal_model] def art45Para1ItemsMap : LegalModel.EnumerationMapping art45Para1ItemsModel :=
  art45Para1ItemsModel.mapAtoms [
    ("（一）未按照规定向海关申报与检疫查验有关的事项或者不如实申报有关事项", .art45Para1Item1FalseDeclaration),
    ("（二）拒绝接受对交通运输工具的检疫查验或者拒绝实施卫生处理", .art45Para1Item2RefuseInspection),
    ("（三）未取得进境检疫证或者出境检疫证，交通运输工具擅自进境或者出境", .art45Para1Item3NoCertificate),
    ("（四）未经海关准许，交通运输工具驶离指定的检疫查验地点，装卸货物、物品或者上下人员", .art45Para1Item4UnauthorizedMovement),
    ("（五）已经实施检疫查验的交通运输工具在口岸停留期间，发现检疫传染病染疫人、疑似染疫人或者有人非因意外伤害死亡且死因不明的，未立即向海关报告", .art45Para1Item5FailureToReport),
    ("（六）过境的交通运输工具在中国境内装卸货物、物品或者上下人员，或者添加燃料、饮用水、食品和供应品不接受海关监督", .art45Para1Item6TransitBreach)
  ]

@[legal_model] def art45Para2StemModel : LegalModel (List CarrierNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_009", "2024-06-28"⟩ (.ordinary 45) "2"
    "有下列情形之一的，依照前款规定给予处罚：").literalModel
    "货物物品及尸体骸骨相关主体有列举违法情形之一的依照前款规定处罚。"
    "仅核对第 45 条第 2 款统领句。"
    [.art45Para2CargoPenaltyStem]
@[legal_model] def art45Para2StemMap : LegalModel.EnumerationMapping art45Para2StemModel :=
  art45Para2StemModel.mapSingleExplicit "有下列情形之一的，依照前款规定给予处罚" [.art45Para2CargoPenaltyStem]
@[norm_projection] def art45Para2StemProjection : LegalModel.EnumerationProjection art45Para2StemModel :=
  art45Para2StemMap.statement .penalty
    "进境出境货物、物品的收发货人、收寄件人、携运人（携带人）、承运人或者其代理人；托运尸体、骸骨的托运人或者其代理人"
    (decode := art45Para2StemMap.decodeExact
      "有列举情形之一的，依照前款规定给予处罚"
      "有下列情形之一的，依照前款规定给予处罚")
    (prerequisites := ["违反本法规定", "有下列情形之一：未按规定申报或不如实申报，或拒绝检疫查验、卫生处理，或未经准许移运或提离货物物品；托运尸体骸骨未按规定申报或不如实申报，或未经检疫查验合格擅自进境出境"])
    (quantityConstraint := some "依照前款规定（五万元以下；情节严重的五万元以上三十万元以下）")

@[legal_model] def art45Para2ItemsModel : LegalModel (List CarrierNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_009", "2024-06-28"⟩ (.ordinary 45) "2"
    "有下列情形之一的，依照前款规定给予处罚：\n（一）进境出境货物、物品的收发货人、收寄件人、携运人（携带人）、承运人或者其代理人未按照规定向海关申报与检疫查验有关的事项或者不如实申报有关事项，或者拒绝接受检疫查验、拒绝实施卫生处理，或者未经海关准许移运或者提离货物、物品；\n（二）托运尸体、骸骨进境出境的托运人或者其代理人未按照规定向海关申报或者不如实申报，或者未经检疫查验合格擅自进境出境。").literalModel
    "第 45 条第 2 款两项列明货物物品及尸体骸骨违法情形。"
    "核对第 45 条第 2 款两项违法情形全文。"
    [.art45Para2Item1CargoBreach, .art45Para2Item2RemainsBreach]
@[legal_model] def art45Para2ItemsMap : LegalModel.EnumerationMapping art45Para2ItemsModel :=
  art45Para2ItemsModel.mapAtoms [
    ("（一）进境出境货物、物品的收发货人、收寄件人、携运人（携带人）、承运人或者其代理人未按照规定向海关申报与检疫查验有关的事项或者不如实申报有关事项，或者拒绝接受检疫查验、拒绝实施卫生处理，或者未经海关准许移运或者提离货物、物品", .art45Para2Item1CargoBreach),
    ("（二）托运尸体、骸骨进境出境的托运人或者其代理人未按照规定向海关申报或者不如实申报，或者未经检疫查验合格擅自进境出境", .art45Para2Item2RemainsBreach)
  ]

end CnLaw.Semantics.FrontierHealthQuarantine
