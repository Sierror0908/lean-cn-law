import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 公共文化服务保障法中的资金监督、限期改正与个人处分
《中华人民共和国公共文化服务保障法》2016-12-25 通过，2017-03-01 施行。
https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202008/t20200804_1973824.html
-/

namespace CnLaw.Semantics.Administrative.PublicCulture.FundingOversight
open CnLaw CnLaw.Organization

@[legal_auxiliary "析取确证只需一项确证"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 以下仅核资金禁令。侵占和挪用均指同一笔已核明的公共文化服务资金。 -/
@[legal_model] def fundingBreach : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_064", "2016-12-25", 55, "1"⟩,
        "县级以上人民政府应当建立健全公共文化服务资金使用的监督和统计公告制度，加强绩效考评，确保资金用于公共文化服务。任何单位和个人不得侵占、挪用公共文化服务资金。"⟩
     methods := [.literal]
     conclusion := "资金禁令覆盖任何单位和个人，侵占、挪用任一行为即可命中。"
     scopeNote := "只核第二句，资金性质已核实。不将本款首句的县级门槛移入禁令。"
     externalFacts := ["同一行为主体对该笔资金是否存在侵占、挪用行为。"] },
   fun occupied diverted => occupied.or diverted⟩

theorem funding_breach_iff (o d : FactStatus) :
    fundingBreach.expected o d = .established ↔ o = .established ∨ d = .established := by
  simp only [fundingBreach, either]

theorem funding_clear_iff (o d : FactStatus) :
    fundingBreach.expected o d = .negated ↔ o = .negated ∧ d = .negated := by
  simp only [fundingBreach, FactStatus.or_eq_negated_iff]

/-- 仅在同一地方政府的补贴或奖励确定环节核验。 -/
@[legal_model] def assessment :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_064", "2016-12-25", 56, "1"⟩,
        "各级人民政府应当加强对公共文化服务工作的监督检查，建立反映公众文化需求的征询反馈制度和有公众参与的公共文化服务考核评价制度，并将考核评价结果作为确定补贴或者奖励的依据。"⟩
     methods := [.literal]
     conclusion := "征询反馈和考核评价并列，考核评价须有公众参与。确定补贴或奖励时要以评价结果为依据。"
     scopeNote := "限已确认适用本条的地方政府及单次决定，不处理一般监督检查或推定奖励金额。"
     externalFacts := ["是否建立反映公众文化需求的征询反馈制度、建立考核评价制度、有公众参与。",
       "考核评价结果是否作为本次确定补贴或奖励的依据。"] },
   fun feedback system participation used =>
     feedback.and ((system.and participation).and used)⟩

theorem assessment_iff (f s p u : FactStatus) :
    assessment.expected f s p u = .established ↔
      f = .established ∧ (s = .established ∧ p = .established) ∧ u = .established := by
  simp only [assessment, FactStatus.and_eq_established_iff]

theorem feedback_cannot_replace_participation (u : FactStatus) :
    assessment.expected .established .established .negated u = .negated := by rfl

theorem decision_basis_pending (u : FactStatus) :
    assessment.expected .established .established .established u = u := by
  cases u <;> rfl

@[legal_model] def openness : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_064", "2016-12-25", 57, "1"⟩,
        "各级人民政府及有关部门应当及时公开公共文化服务信息，主动接受社会监督。"⟩
     methods := [.literal]
     conclusion := "及时公开与主动接受社会监督是两个并列要求。"
     scopeNote := "限同一地方政府的公共文化服务信息，不核新闻媒体义务。"
     externalFacts := ["是否及时公开、是否主动接受社会监督，及时性依法外核。"] },
   fun timely supervised => timely.and supervised⟩

theorem openness_iff (t s : FactStatus) :
    openness.expected t s = .established ↔ t = .established ∧ s = .established := by
  simp only [openness, FactStatus.and_eq_established_iff]

theorem participation_does_not_discharge_openness (s : FactStatus) :
    assessment.expected .established .established .established .established = .established ∧
      openness.expected .established s = s := by
  exact ⟨rfl, FactStatus.established_and _⟩

/-- 限期改正针对单位，处分条件按每名有关人员核实。 -/
@[legal_model] structure Response where
  correction : FactStatus
  discipline : FactStatus

@[legal_model] def omittedDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → Response) :=
  ⟨{ source := ⟨⟨.registered "cn_04_064", "2016-12-25", 58, "1"⟩,
        "违反本法规定，地方各级人民政府和县级以上人民政府有关部门未履行公共文化服务保障职责的，由其上级机关或者监察机关责令限期改正；情节严重的，对直接负责的主管人员和其他直接责任人员依法给予处分。"⟩
     methods := [.literal]
     conclusion := "违反本法未履行保障职责触发限期改正。处分还须情节严重并属法定直接责任人员范围。"
     scopeNote := "限已确认的地方政府。前述评价或公开检查有缺口不直接判定法定失职。"
     externalFacts := ["违反本法未履行公共文化服务保障职责、情节严重、被核人员是否属直接负责的主管人员或其他直接责任人员。"] },
   fun omission serious responsible =>
     ⟨omission, omission.and (serious.and responsible)⟩⟩

theorem omission_discipline_iff (o s r : FactStatus) :
    (omittedDuty.expected o s r).discipline = .established ↔
      o = .established ∧ s = .established ∧ r = .established := by
  simp only [omittedDuty, FactStatus.and_eq_established_iff]

theorem omission_without_seriousness (r : FactStatus) :
    let result := omittedDuty.expected .established .negated r
    result.correction = .established ∧ result.discipline = .negated := by
  exact ⟨rfl, rfl⟩

/-- 第五十九条仅展开第一项，不把资金禁令对任何人的适用扩大为本条责任主体。 -/
@[legal_model] def fundingResponse :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Response) :=
  ⟨{ source := ⟨⟨.registered "cn_04_064", "2016-12-25", 59, "1"⟩,
        "违反本法规定，地方各级人民政府和县级以上人民政府有关部门，有下列行为之一的，由其上级机关或者监察机关责令限期改正；情节严重的，对直接负责的主管人员和其他直接责任人员依法给予处分："⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_04_064", "2016-12-25", 59, "1.1"⟩,
        "（一）侵占、挪用公共文化服务资金的；"⟩, .relatedProvision, "仅核第一项的两类资金行为。"⟩,
       ⟨fundingBreach.reading.source, .relatedProvision, "复用资金禁令，另核本条的主体范围。"⟩]
     conclusion := "第一项限期改正还要求主体落入本条范围。情节严重时再对法定直接责任人员核处分。"
     scopeNote := "不核其他三项，不指定执法机关，不处理第五十八条与本条的竞合。"
     externalFacts := ["是否属于地方各级人民政府或县级以上人民政府有关部门，由外部核定主体资格。",
       "公共文化服务资金侵占、挪用事实，情节是否严重，是否属直接负责的主管人员或其他直接责任人员。"] },
   fun covered occupied diverted serious responsible =>
     let triggered := covered.and (fundingBreach.expected occupied diverted)
     ⟨triggered, triggered.and (serious.and responsible)⟩⟩

theorem funding_correction_iff (c o d s r : FactStatus) :
    (fundingResponse.expected c o d s r).correction = .established ↔
      c = .established ∧ (o = .established ∨ d = .established) := by
  simp only [fundingResponse, FactStatus.and_eq_established_iff, funding_breach_iff]

theorem funding_discipline_iff (c o d s r : FactStatus) :
    (fundingResponse.expected c o d s r).discipline = .established ↔
      (c = .established ∧ (o = .established ∨ d = .established)) ∧
        s = .established ∧ r = .established := by
  simp only [fundingResponse, FactStatus.and_eq_established_iff, funding_breach_iff]

theorem prohibition_wider_than_correction (d s r : FactStatus) :
    fundingBreach.expected .established d = .established ∧
    (fundingResponse.expected .negated .established d s r).correction = .negated := by
  exact ⟨rfl, rfl⟩

theorem unknown_responsibility (o : FactStatus) :
    let result := fundingResponse.expected .established o .established .established .undetermined
    result.correction = .established ∧ result.discipline = .undetermined := by
  cases o <;> exact ⟨rfl, rfl⟩

example : fundingBreach.expected .undetermined .negated = .undetermined := by rfl

example : assessment.expected .established .established .established .negated =
    .negated := by rfl

example : (omittedDuty.expected .established .established .negated).discipline =
    .negated := by rfl

example : (fundingResponse.expected .undetermined .negated .established .established
    .established).correction = .undetermined := by rfl

/-! ### 逐条原文—规则机器核验投影 -/

@[legal_model, legal_non_action] inductive FundingOversightClause where
  | art55Para1SupervisionSystem
  | art55Para1NoMisappropriation
  | art55Para2AuditSupervision
  | art56Para1AssessmentSystem
  | art57Para1InfoDisclosure
  | art57Para2MediaSupervision
  | art58Para1OmittedDutyPenalty
  | art59Para1PenaltyStem
  | art59Item1FundMisuse
  | art59Item2FacilityViolation
  | art59Item3NoRebuild
  | art59Item4AbuseOfPower
  deriving DecidableEq

@[legal_model] def art55Para1SysModel : LegalModel (List FundingOversightClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_064", "2016-12-25"⟩ 55 "1"
    "县级以上人民政府应当建立健全公共文化服务资金使用的监督和统计公告制度，加强绩效考评，确保资金用于公共文化服务。").literalModel
    "县级以上人民政府建立健全公共文化服务资金监督统计公告制度并加强绩效考评。"
    "仅核对第 55 条第 1 款第 1 句。"
    [.art55Para1SupervisionSystem]
@[legal_model] def art55Para1SysMap : LegalModel.EnumerationMapping art55Para1SysModel :=
  art55Para1SysModel.mapSingleExplicit
    "县级以上人民政府应当建立健全公共文化服务资金使用的监督和统计公告制度，加强绩效考评，确保资金用于公共文化服务"
    [.art55Para1SupervisionSystem]
@[norm_projection] def art55Para1SysProjection : LegalModel.EnumerationProjection art55Para1SysModel :=
  art55Para1SysMap.statement .duty "县级以上人民政府"
    (decode := art55Para1SysMap.decodeExact
      "建立健全公共文化服务资金使用的监督和统计公告制度，加强绩效考评，确保资金用于公共文化服务"
      "县级以上人民政府应当建立健全公共文化服务资金使用的监督和统计公告制度，加强绩效考评，确保资金用于公共文化服务")

@[legal_model] def art55Para1BanModel : LegalModel (List FundingOversightClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_064", "2016-12-25"⟩ 55 "1"
    "任何单位和个人不得侵占、挪用公共文化服务资金。").literalModel
    "任何单位和个人不得侵占、挪用公共文化服务资金。"
    "仅核对第 55 条第 1 款第 2 句。"
    [.art55Para1NoMisappropriation]
@[legal_model] def art55Para1BanMap : LegalModel.EnumerationMapping art55Para1BanModel :=
  art55Para1BanModel.mapSingleExplicit "任何单位和个人不得侵占、挪用公共文化服务资金" [.art55Para1NoMisappropriation]
@[norm_projection] def art55Para1BanProjection : LegalModel.EnumerationProjection art55Para1BanModel :=
  art55Para1BanMap.statement .prohibition "任何单位和个人"
    (decode := art55Para1BanMap.decodeExact
      "不得侵占、挪用公共文化服务资金"
      "任何单位和个人不得侵占、挪用公共文化服务资金")

@[legal_model] def art55Para2Model : LegalModel (List FundingOversightClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_064", "2016-12-25"⟩ 55 "2"
    "审计机关应当依法加强对公共文化服务资金的审计监督。").literalModel
    "审计机关依法加强对公共文化服务资金的审计监督。"
    "仅核对第 55 条第 2 款。"
    [.art55Para2AuditSupervision]
@[legal_model] def art55Para2Map : LegalModel.EnumerationMapping art55Para2Model :=
  art55Para2Model.mapSingleExplicit "审计机关应当依法加强对公共文化服务资金的审计监督" [.art55Para2AuditSupervision]
@[norm_projection] def art55Para2Projection : LegalModel.EnumerationProjection art55Para2Model :=
  art55Para2Map.statement .duty "审计机关"
    (decode := art55Para2Map.decodeExact
      "依法加强对公共文化服务资金的审计监督"
      "审计机关应当依法加强对公共文化服务资金的审计监督")

@[legal_model] def art56Para1Model : LegalModel (List FundingOversightClause) :=
  assessment.reading.source.literalModel
    "各级人民政府建立征询反馈和公众参与的考核评价制度并将其结果作为确定补贴或奖励依据。"
    "仅核对第 56 条第 1 款。"
    [.art56Para1AssessmentSystem]
@[legal_model] def art56Para1Map : LegalModel.EnumerationMapping art56Para1Model :=
  art56Para1Model.mapSingleExplicit
    "各级人民政府应当加强对公共文化服务工作的监督检查，建立反映公众文化需求的征询反馈制度和有公众参与的公共文化服务考核评价制度，并将考核评价结果作为确定补贴或者奖励的依据"
    [.art56Para1AssessmentSystem]
@[norm_projection] def art56Para1Projection : LegalModel.EnumerationProjection art56Para1Model :=
  art56Para1Map.statement .duty "各级人民政府"
    (decode := art56Para1Map.decodeExact
      "加强对公共文化服务工作的监督检查，建立反映公众文化需求的征询反馈制度和有公众参与的公共文化服务考核评价制度，并将考核评价结果作为确定补贴或者奖励的依据"
      "各级人民政府应当加强对公共文化服务工作的监督检查，建立反映公众文化需求的征询反馈制度和有公众参与的公共文化服务考核评价制度，并将考核评价结果作为确定补贴或者奖励的依据")

@[legal_model] def art57Para1Model : LegalModel (List FundingOversightClause) :=
  openness.reading.source.literalModel
    "各级人民政府及有关部门及时公开公共文化服务信息并主动接受社会监督。"
    "仅核对第 57 条第 1 款。"
    [.art57Para1InfoDisclosure]
@[legal_model] def art57Para1Map : LegalModel.EnumerationMapping art57Para1Model :=
  art57Para1Model.mapSingleExplicit "各级人民政府及有关部门应当及时公开公共文化服务信息，主动接受社会监督" [.art57Para1InfoDisclosure]
@[norm_projection] def art57Para1Projection : LegalModel.EnumerationProjection art57Para1Model :=
  art57Para1Map.statement .duty "各级人民政府及有关部门"
    (decode := art57Para1Map.decodeExact
      "及时公开公共文化服务信息，主动接受社会监督"
      "各级人民政府及有关部门应当及时公开公共文化服务信息，主动接受社会监督")

@[legal_model] def art57Para2Model : LegalModel (List FundingOversightClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_064", "2016-12-25"⟩ 57 "2"
    "新闻媒体应当积极开展公共文化服务的宣传报道，并加强舆论监督。").literalModel
    "新闻媒体积极开展公共文化服务宣传报道并加强舆论监督。"
    "仅核对第 57 条第 2 款。"
    [.art57Para2MediaSupervision]
@[legal_model] def art57Para2Map : LegalModel.EnumerationMapping art57Para2Model :=
  art57Para2Model.mapSingleExplicit "新闻媒体应当积极开展公共文化服务的宣传报道，并加强舆论监督" [.art57Para2MediaSupervision]
@[norm_projection] def art57Para2Projection : LegalModel.EnumerationProjection art57Para2Model :=
  art57Para2Map.statement .duty "新闻媒体"
    (decode := art57Para2Map.decodeExact
      "积极开展公共文化服务的宣传报道，并加强舆论监督"
      "新闻媒体应当积极开展公共文化服务的宣传报道，并加强舆论监督")

@[legal_model] def art58Para1Model : LegalModel (List FundingOversightClause) :=
  omittedDuty.reading.source.literalModel
    "地方各级人民政府及县级以上部门未履行公共文化服务保障职责的责令限期改正，情节严重处分责任人员。"
    "仅核对第 58 条第 1 款。"
    [.art58Para1OmittedDutyPenalty]
@[legal_model] def art58Para1Map : LegalModel.EnumerationMapping art58Para1Model :=
  art58Para1Model.mapSingleExplicit
    "违反本法规定，地方各级人民政府和县级以上人民政府有关部门未履行公共文化服务保障职责的，由其上级机关或者监察机关责令限期改正；情节严重的，对直接负责的主管人员和其他直接责任人员依法给予处分"
    [.art58Para1OmittedDutyPenalty]
@[norm_projection] def art58Para1Projection : LegalModel.EnumerationProjection art58Para1Model :=
  art58Para1Map.statement .penalty "地方各级人民政府和县级以上人民政府有关部门"
    (decode := art58Para1Map.decodeExact
      "由其上级机关或者监察机关责令限期改正；情节严重的，对直接负责的主管人员和其他直接责任人员依法给予处分"
      "违反本法规定，地方各级人民政府和县级以上人民政府有关部门未履行公共文化服务保障职责的，由其上级机关或者监察机关责令限期改正；情节严重的，对直接负责的主管人员和其他直接责任人员依法给予处分")
    (prerequisites := ["违反本法规定，未履行公共文化服务保障职责"])

@[legal_model] def art59Para1StemModel : LegalModel (List FundingOversightClause) :=
  fundingResponse.reading.source.literalModel
    "地方各级人民政府及县级以上部门有列举四项违法行为的责令限期改正，情节严重处分责任人员。"
    "仅核对第 59 条第 1 款统领句。"
    [.art59Para1PenaltyStem]
@[legal_model] def art59Para1StemMap : LegalModel.EnumerationMapping art59Para1StemModel :=
  art59Para1StemModel.mapSingleExplicit
    "违反本法规定，地方各级人民政府和县级以上人民政府有关部门，有下列行为之一的，由其上级机关或者监察机关责令限期改正；情节严重的，对直接负责的主管人员和其他直接责任人员依法给予处分"
    [.art59Para1PenaltyStem]
@[norm_projection] def art59Para1StemProjection : LegalModel.EnumerationProjection art59Para1StemModel :=
  art59Para1StemMap.statement .penalty "地方各级人民政府和县级以上人民政府有关部门"
    (decode := art59Para1StemMap.decodeExact
      "由其上级机关或者监察机关责令限期改正；情节严重的，对直接负责的主管人员和其他直接责任人员依法给予处分"
      "违反本法规定，地方各级人民政府和县级以上人民政府有关部门，有下列行为之一的，由其上级机关或者监察机关责令限期改正；情节严重的，对直接负责的主管人员和其他直接责任人员依法给予处分")
    (prerequisites := ["违反本法规定，有侵占、挪用公共文化服务资金等行为之一"])

@[legal_model] def art59Para1ItemsModel : LegalModel (List FundingOversightClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_064", "2016-12-25"⟩ 59 "1"
    "违反本法规定，地方各级人民政府和县级以上人民政府有关部门，有下列行为之一的，由其上级机关或者监察机关责令限期改正；情节严重的，对直接负责的主管人员和其他直接责任人员依法给予处分：\n（一）侵占、挪用公共文化服务资金的；\n（二）擅自拆除、侵占、挪用公共文化设施，或者改变其功能、用途，或者妨碍其正常运行的；\n（三）未依照本法规定重建公共文化设施的；\n（四）滥用职权、玩忽职守、徇私舞弊的。").literalModel
    "第 59 条四项列明地方各级人民政府及有关部门的违法追责情形。"
    "核对第 59 条全部四项全文。"
    [.art59Item1FundMisuse, .art59Item2FacilityViolation, .art59Item3NoRebuild, .art59Item4AbuseOfPower]
@[legal_model] def art59Para1ItemsMap : LegalModel.EnumerationMapping art59Para1ItemsModel :=
  art59Para1ItemsModel.mapAtoms [
    ("（一）侵占、挪用公共文化服务资金的", .art59Item1FundMisuse),
    ("（二）擅自拆除、侵占、挪用公共文化设施，或者改变其功能、用途，或者妨碍其正常运行的", .art59Item2FacilityViolation),
    ("（三）未依照本法规定重建公共文化设施的", .art59Item3NoRebuild),
    ("（四）滥用职权、玩忽职守、徇私舞弊的", .art59Item4AbuseOfPower)
  ]

end CnLaw.Semantics.Administrative.PublicCulture.FundingOversight
