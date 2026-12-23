import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders

/-!
# 《中华人民共和国政府采购法》（2014-08-31 修正）第七至九章 NormVerify 对照模型

覆盖第七章后段「监督检查」（第 66—70 条）、第八章「法律责任」（第 71—83 条）及
第九章「附则」（第 84—86、88 条），共 22 条法定条文。

本模块仅就 `cn_05_032`（`2014-08-31`）上述条文建立类型化条款模型、明列映射与
`EnumerationProjection` 投影对照；不改动 `GovernmentProcurement` 目录下的既有规则模型，
不跨法外推概念或推定个案违法与责任。
-/

namespace CnLaw.Semantics.Economic.GovernmentProcurement.NormVerifyCh7To9

open CnLaw CnLaw.LawSource CnLaw.LegalModel

/-! ## 第 66 条：集中采购机构考核与结果公布 -/

@[legal_model, legal_non_action] inductive Art66AgencyAssessmentDuty where
  | assessCentralAgencyAndPublishResults
  deriving DecidableEq, Repr

@[legal_model] def art66AgencyAssessmentModel : LegalModel (List Art66AgencyAssessmentDuty) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 66) "1"
    "政府采购监督管理部门应当对集中采购机构的采购价格、节约资金效果、服务质量、信誉状况、有无违法行为等事项进行考核，并定期如实公布考核结果。").literalModel
    "政府采购监督管理部门应当对集中采购机构相关事项进行考核并定期如实公布结果。"
    "限第66条考核内容与公布义务。"
    [.assessCentralAgencyAndPublishResults]

@[legal_model] def art66AgencyAssessmentMap : EnumerationMapping art66AgencyAssessmentModel :=
  art66AgencyAssessmentModel.mapSingle
    "政府采购监督管理部门应当对集中采购机构的采购价格、节约资金效果、服务质量、信誉状况、有无违法行为等事项进行考核，并定期如实公布考核结果。"

@[norm_projection] def art66AgencyAssessmentProj : EnumerationProjection art66AgencyAssessmentModel :=
  art66AgencyAssessmentMap.statement .duty "政府采购监督管理部门"
    (decode := art66AgencyAssessmentMap.decodeWrapped "政府采购监督管理部门" "。")
    (proceduralTiming := some "定期")

/-! ## 第 67 条：政府有关部门行政监督职责分工 -/

@[legal_model, legal_non_action] inductive Art67DepartmentSupervisionDuty where
  | strengthenSupervisionByDivisionOfDuties
  deriving DecidableEq, Repr

@[legal_model] def art67DepartmentSupervisionModel : LegalModel (List Art67DepartmentSupervisionDuty) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 67) "1"
    "依照法律、行政法规的规定对政府采购负有行政监督职责的政府有关部门，应当按照其职责分工，加强对政府采购活动的监督。").literalModel
    "负有行政监督职责的政府有关部门应当按照职责分工加强对政府采购活动的监督。"
    "限第67条部门分工监督义务。"
    [.strengthenSupervisionByDivisionOfDuties]

@[legal_model] def art67DepartmentSupervisionMap : EnumerationMapping art67DepartmentSupervisionModel :=
  art67DepartmentSupervisionModel.mapSingle
    "依照法律、行政法规的规定对政府采购负有行政监督职责的政府有关部门，应当按照其职责分工，加强对政府采购活动的监督。"

@[norm_projection] def art67DepartmentSupervisionProj : EnumerationProjection art67DepartmentSupervisionModel :=
  art67DepartmentSupervisionMap.statement .duty "依照法律、行政法规的规定对政府采购负有行政监督职责的政府有关部门"
    (decode := art67DepartmentSupervisionMap.decodeWrapped
      "依照法律、行政法规的规定对政府采购负有行政监督职责的政府有关部门，" "。")

/-! ## 第 68 条：审计机关审计监督与接受审计监督 -/

@[legal_model, legal_non_action] inductive Art68AuditSupervisionDuty where
  | conductAuditSupervision
  deriving DecidableEq, Repr

@[legal_model] def art68AuditSupervisionModel : LegalModel (List Art68AuditSupervisionDuty) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 68) "1"
    "审计机关应当对政府采购进行审计监督。").literalModel
    "审计机关应当对政府采购进行审计监督。"
    "限第68条第1句。"
    [.conductAuditSupervision]

@[legal_model] def art68AuditSupervisionMap : EnumerationMapping art68AuditSupervisionModel :=
  art68AuditSupervisionModel.mapSingle "审计机关应当对政府采购进行审计监督。"

@[norm_projection] def art68AuditSupervisionProj : EnumerationProjection art68AuditSupervisionModel :=
  art68AuditSupervisionMap.statement .duty "审计机关"
    (decode := art68AuditSupervisionMap.decodeWrapped "审计机关" "。")

@[legal_model, legal_non_action] inductive Art68AcceptAuditDuty where
  | acceptAuditSupervision
  deriving DecidableEq, Repr

@[legal_model] def art68AcceptAuditModel : LegalModel (List Art68AcceptAuditDuty) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 68) "1"
    "政府采购监督管理部门、政府采购各当事人有关政府采购活动，应当接受审计机关的审计监督。").literalModel
    "政府采购监管部门及各当事人有关政府采购活动应当接受审计机关审计监督。"
    "限第68条第2句。"
    [.acceptAuditSupervision]

@[legal_model] def art68AcceptAuditMap : EnumerationMapping art68AcceptAuditModel :=
  art68AcceptAuditModel.mapSingle "政府采购监督管理部门、政府采购各当事人有关政府采购活动，应当接受审计机关的审计监督。"

@[norm_projection] def art68AcceptAuditProj : EnumerationProjection art68AcceptAuditModel :=
  art68AcceptAuditMap.statement .duty "政府采购监督管理部门、政府采购各当事人"
    (decode := art68AcceptAuditMap.decodeWrapped
      "政府采购监督管理部门、政府采购各当事人有关政府采购活动，" "。")

/-! ## 第 69 条：监察机关对相关公职人员实施监察 -/

@[legal_model, legal_non_action] inductive Art69SupervisoryOrganDuty where
  | strengthenOversightOverParticipatingPersonnel
  deriving DecidableEq, Repr

@[legal_model] def art69SupervisoryOrganModel : LegalModel (List Art69SupervisoryOrganDuty) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 69) "1"
    "监察机关应当加强对参与政府采购活动的国家机关、国家公务员和国家行政机关任命的其他人员实施监察。").literalModel
    "监察机关应当加强对参与政府采购活动的国家机关及相关公职人员实施监察。"
    "限第69条监察职责。"
    [.strengthenOversightOverParticipatingPersonnel]

@[legal_model] def art69SupervisoryOrganMap : EnumerationMapping art69SupervisoryOrganModel :=
  art69SupervisoryOrganModel.mapSingle
    "监察机关应当加强对参与政府采购活动的国家机关、国家公务员和国家行政机关任命的其他人员实施监察。"

@[norm_projection] def art69SupervisoryOrganProj : EnumerationProjection art69SupervisoryOrganModel :=
  art69SupervisoryOrganMap.statement .duty "监察机关"
    (decode := art69SupervisoryOrganMap.decodeWrapped "监察机关" "。")

/-! ## 第 70 条：违法行为控告检举权与及时处理义务 -/

@[legal_model, legal_non_action] inductive Art70ReportingRight where
  | accuseAndReportUnlawfulConduct
  deriving DecidableEq, Repr

@[legal_model] def art70ReportingModel : LegalModel (List Art70ReportingRight) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 70) "1"
    "任何单位和个人对政府采购活动中的违法行为，有权控告和检举").literalModel
    "任何单位和个人对政府采购活动中的违法行为有权控告和检举。"
    "限第70条前段。"
    [.accuseAndReportUnlawfulConduct]

@[legal_model] def art70ReportingMap : EnumerationMapping art70ReportingModel :=
  art70ReportingModel.mapSingle "任何单位和个人对政府采购活动中的违法行为，有权控告和检举"

@[norm_projection] def art70ReportingProj : EnumerationProjection art70ReportingModel :=
  art70ReportingMap.statement .right "任何单位和个人"
    (decode := art70ReportingMap.decodeExact
      "有权控告和检举政府采购活动中的违法行为"
      "任何单位和个人对政府采购活动中的违法行为，有权控告和检举")

@[legal_model, legal_non_action] inductive Art70HandlingDuty where
  | handleTimelyPerDuties
  deriving DecidableEq, Repr

@[legal_model] def art70HandlingModel : LegalModel (List Art70HandlingDuty) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 70) "1"
    "有关部门、机关应当依照各自职责及时处理。").literalModel
    "有关部门、机关应当依照各自职责及时处理控告和检举。"
    "限第70条后段。"
    [.handleTimelyPerDuties]

@[legal_model] def art70HandlingMap : EnumerationMapping art70HandlingModel :=
  art70HandlingModel.mapSingle "有关部门、机关应当依照各自职责及时处理。"

@[norm_projection] def art70HandlingProj : EnumerationProjection art70HandlingModel :=
  art70HandlingMap.statement .duty "有关部门、机关"
    (decode := art70HandlingMap.decodeWrapped "有关部门、机关" "。")
    (proceduralTiming := some "及时")

/-! ## 第 71 条：采购人、采购代理机构六类一般违法行为的行政责任 -/

@[legal_model, legal_non_action] inductive Art71PenaltyRule where
  | orderCorrectionWarnFineAndDiscipline
  deriving DecidableEq, Repr

@[legal_model] def art71PenaltyModel : LegalModel (List Art71PenaltyRule) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 71) "1"
    "采购人、采购代理机构有下列情形之一的，责令限期改正，给予警告，可以并处罚款，对直接负责的主管人员和其他直接责任人员，由其行政主管部门或者有关机关给予处分，并予通报：").literalModel
    "采购人、采购代理机构有本条六项情形之一的，责令限期改正、警告、可并处罚款并对责任人员处分通报。"
    "限第71条处罚统领句；六项违法情形另见本条分项模型。"
    [.orderCorrectionWarnFineAndDiscipline]

@[legal_model] def art71PenaltyMap : EnumerationMapping art71PenaltyModel :=
  art71PenaltyModel.mapSingle
    "采购人、采购代理机构有下列情形之一的，责令限期改正，给予警告，可以并处罚款，对直接负责的主管人员和其他直接责任人员，由其行政主管部门或者有关机关给予处分，并予通报："

@[norm_projection] def art71PenaltyProj : EnumerationProjection art71PenaltyModel :=
  art71PenaltyMap.statement .penalty "采购人、采购代理机构"
    (decode := art71PenaltyMap.decodeWrapped "采购人、采购代理机构有下列情形之一的，" "：")
    (prerequisites := ["有下列情形之一：应当采用公开招标方式而擅自采用其他方式采购的；擅自提高采购标准的；以不合理的条件对供应商实行差别待遇或者歧视待遇的；在招标采购过程中与投标人进行协商谈判的；中标、成交通知书发出后不与中标、成交供应商签订采购合同的；拒绝有关部门依法实施监督检查的"])

@[legal_model, legal_non_action] inductive Art71ViolationItem where
  | bypassPublicBidding
  | raiseStandardsWithoutAuth
  | discriminatoryTreatment
  | negotiateDuringBidding
  | refuseContractAfterNotice
  | refuseSupervisionInspection
  deriving DecidableEq, Repr

@[legal_model] def art71ViolationItemsModel : LegalModel (List Art71ViolationItem) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 71) "1"
    "采购人、采购代理机构有下列情形之一的，责令限期改正，给予警告，可以并处罚款，对直接负责的主管人员和其他直接责任人员，由其行政主管部门或者有关机关给予处分，并予通报：\n（一）应当采用公开招标方式而擅自采用其他方式采购的；\n（二）擅自提高采购标准的；\n（三）以不合理的条件对供应商实行差别待遇或者歧视待遇的；\n（四）在招标采购过程中与投标人进行协商谈判的；\n（五）中标、成交通知书发出后不与中标、成交供应商签订采购合同的；\n（六）拒绝有关部门依法实施监督检查的。").literalModel
    "明列第71条第（一）至（六）项采购人、采购代理机构违法情形。"
    "限第71条分项枚举，对应官方第1款第1至6项。"
    [.bypassPublicBidding, .raiseStandardsWithoutAuth, .discriminatoryTreatment,
     .negotiateDuringBidding, .refuseContractAfterNotice, .refuseSupervisionInspection]

@[legal_model] def art71ViolationItemsMap : EnumerationMapping art71ViolationItemsModel :=
  art71ViolationItemsModel.mapAtoms [
    ("（一）应当采用公开招标方式而擅自采用其他方式采购的；", .bypassPublicBidding),
    ("（二）擅自提高采购标准的；", .raiseStandardsWithoutAuth),
    ("（三）以不合理的条件对供应商实行差别待遇或者歧视待遇的；", .discriminatoryTreatment),
    ("（四）在招标采购过程中与投标人进行协商谈判的；", .negotiateDuringBidding),
    ("（五）中标、成交通知书发出后不与中标、成交供应商签订采购合同的；", .refuseContractAfterNotice),
    ("（六）拒绝有关部门依法实施监督检查的。", .refuseSupervisionInspection)
  ]

/-! ## 第 72 条：采购人、采购代理机构及其工作人员四类严重违法责任 -/

@[legal_model, legal_non_action] inductive Art72PenaltyRule where
  | criminalOrFineConfiscationAndDiscipline
  deriving DecidableEq, Repr

@[legal_model] def art72PenaltyModel : LegalModel (List Art72PenaltyRule) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 72) "1"
    "采购人、采购代理机构及其工作人员有下列情形之一，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，处以罚款，有违法所得的，并处没收违法所得，属于国家机关工作人员的，依法给予行政处分：").literalModel
    "采购人、采购代理机构及其工作人员有本条四项情形之一的，依情节追究刑责或处以罚款、没收违法所得及行政处分。"
    "限第72条处罚统领句；四项违法情形另见本条分项模型。"
    [.criminalOrFineConfiscationAndDiscipline]

@[legal_model] def art72PenaltyMap : EnumerationMapping art72PenaltyModel :=
  art72PenaltyModel.mapSingle
    "采购人、采购代理机构及其工作人员有下列情形之一，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，处以罚款，有违法所得的，并处没收违法所得，属于国家机关工作人员的，依法给予行政处分："

@[norm_projection] def art72PenaltyProj : EnumerationProjection art72PenaltyModel :=
  art72PenaltyMap.statement .penalty "采购人、采购代理机构及其工作人员"
    (decode := art72PenaltyMap.decodeWrapped "采购人、采购代理机构及其工作人员有下列情形之一，" "：")
    (prerequisites := ["有下列情形之一：与供应商或者采购代理机构恶意串通的；在采购过程中接受贿赂或者获取其他不正当利益的；在有关部门依法实施的监督检查中提供虚假情况的；开标前泄露标底的"])

@[legal_model, legal_non_action] inductive Art72ViolationItem where
  | maliciousCollusion
  | acceptBribesOrImproperBenefits
  | provideFalseInfoInInspection
  | leakBasePriceBeforeOpening
  deriving DecidableEq, Repr

@[legal_model] def art72ViolationItemsModel : LegalModel (List Art72ViolationItem) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 72) "1"
    "采购人、采购代理机构及其工作人员有下列情形之一，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，处以罚款，有违法所得的，并处没收违法所得，属于国家机关工作人员的，依法给予行政处分：\n（一）与供应商或者采购代理机构恶意串通的；\n（二）在采购过程中接受贿赂或者获取其他不正当利益的；\n（三）在有关部门依法实施的监督检查中提供虚假情况的；\n（四）开标前泄露标底的。").literalModel
    "明列第72条第（一）至（四）项严重违法情形。"
    "限第72条分项枚举，对应官方第1款第1至4项。"
    [.maliciousCollusion, .acceptBribesOrImproperBenefits,
     .provideFalseInfoInInspection, .leakBasePriceBeforeOpening]

@[legal_model] def art72ViolationItemsMap : EnumerationMapping art72ViolationItemsModel :=
  art72ViolationItemsModel.mapAtoms [
    ("（一）与供应商或者采购代理机构恶意串通的；", .maliciousCollusion),
    ("（二）在采购过程中接受贿赂或者获取其他不正当利益的；", .acceptBribesOrImproperBenefits),
    ("（三）在有关部门依法实施的监督检查中提供虚假情况的；", .provideFalseInfoInInspection),
    ("（四）开标前泄露标底的。", .leakBasePriceBeforeOpening)
  ]

/-! ## 第 73 条：前两条违法行为影响中标、成交结果的分阶段处理 -/

@[legal_model, legal_non_action] inductive Art73DispositionIntroRule where
  | handleSeparatelyByStage
  deriving DecidableEq, Repr

@[legal_model] def art73DispositionIntroModel : LegalModel (List Art73DispositionIntroRule) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 73) "1"
    "有前两条违法行为之一影响中标、成交结果或者可能影响中标、成交结果的，按下列情况分别处理：").literalModel
    "有第71、72条违法行为之一影响或可能影响结果的，按三项情况分别处理。"
    "限第73条第1款统领句。"
    [.handleSeparatelyByStage]

@[legal_model] def art73DispositionIntroMap : EnumerationMapping art73DispositionIntroModel :=
  art73DispositionIntroModel.mapSingle
    "有前两条违法行为之一影响中标、成交结果或者可能影响中标、成交结果的，按下列情况分别处理："

@[norm_projection] def art73DispositionIntroProj : EnumerationProjection art73DispositionIntroModel :=
  art73DispositionIntroMap.statement .procedure "采购人、采购代理机构等"
    (decode := art73DispositionIntroMap.decodeWrapped "" "：")
    (prerequisites := ["有前两条违法行为之一", "影响中标、成交结果或者可能影响中标、成交结果"])

@[legal_model, legal_non_action] inductive Art73Item1Rule where
  | terminateProcurementIfNoWinner
  deriving DecidableEq, Repr

@[legal_model] def art73Item1Model : LegalModel (List Art73Item1Rule) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 73) "1.1"
    "（一）未确定中标、成交供应商的，终止采购活动；").literalModel
    "未确定中标、成交供应商的，终止采购活动。"
    "限第73条第（一）项。"
    [.terminateProcurementIfNoWinner]

@[legal_model] def art73Item1Map : EnumerationMapping art73Item1Model :=
  art73Item1Model.mapSingle "（一）未确定中标、成交供应商的，终止采购活动；"

@[norm_projection] def art73Item1Proj : EnumerationProjection art73Item1Model :=
  art73Item1Map.statement .procedure "采购人、采购代理机构等"
    (decode := art73Item1Map.decodeWrapped "（一）" "；")
    (prerequisites := ["有前两条违法行为之一影响中标、成交结果或者可能影响中标、成交结果", "未确定中标、成交供应商"])

@[legal_model, legal_non_action] inductive Art73Item2Rule where
  | revokeContractAndReassignCandidate
  deriving DecidableEq, Repr

@[legal_model] def art73Item2Model : LegalModel (List Art73Item2Rule) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 73) "1.2"
    "（二）中标、成交供应商已经确定但采购合同尚未履行的，撤销合同，从合格的中标、成交候选人中另行确定中标、成交供应商；").literalModel
    "已确定供应商但合同尚未履行的，撤销合同并从合格候选人中另行确定。"
    "限第73条第（二）项。"
    [.revokeContractAndReassignCandidate]

@[legal_model] def art73Item2Map : EnumerationMapping art73Item2Model :=
  art73Item2Model.mapSingle
    "（二）中标、成交供应商已经确定但采购合同尚未履行的，撤销合同，从合格的中标、成交候选人中另行确定中标、成交供应商；"

@[norm_projection] def art73Item2Proj : EnumerationProjection art73Item2Model :=
  art73Item2Map.statement .procedure "采购人、采购代理机构等"
    (decode := art73Item2Map.decodeWrapped "（二）" "；")
    (prerequisites := ["有前两条违法行为之一影响中标、成交结果或者可能影响中标、成交结果", "中标、成交供应商已经确定但采购合同尚未履行"])

@[legal_model, legal_non_action] inductive Art73Item3Rule where
  | responsiblePartyCompensatesLoss
  deriving DecidableEq, Repr

@[legal_model] def art73Item3Model : LegalModel (List Art73Item3Rule) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 73) "1.3"
    "（三）采购合同已经履行的，给采购人、供应商造成损失的，由责任人承担赔偿责任。").literalModel
    "合同已经履行且造成损失的，由责任人承担赔偿责任。"
    "限第73条第（三）项。"
    [.responsiblePartyCompensatesLoss]

@[legal_model] def art73Item3Map : EnumerationMapping art73Item3Model :=
  art73Item3Model.mapSingle "（三）采购合同已经履行的，给采购人、供应商造成损失的，由责任人承担赔偿责任。"

@[norm_projection] def art73Item3Proj : EnumerationProjection art73Item3Model :=
  art73Item3Map.statement .penalty "责任人"
    (decode := art73Item3Map.decodeWrapped "（三）" "。")
    (prerequisites := ["有前两条违法行为之一影响中标、成交结果或者可能影响中标、成交结果", "采购合同已经履行", "给采购人、供应商造成损失"])

/-! ## 第 74 条：未依法委托集中采购的责令改正与拒不改正处罚 -/

@[legal_model, legal_non_action] inductive Art74CentralizeDuty where
  | entrustCentralProcurementAgency
  deriving DecidableEq, Repr

@[legal_model] def art74CentralizeDutyModel : LegalModel (List Art74CentralizeDuty) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 74) "1"
    "采购人对应当实行集中采购的政府采购项目，不委托集中采购机构实行集中采购的，由政府采购监督管理部门责令改正；").literalModel
    "应当实行集中采购的项目不委托集中采购机构的，由监管部门责令改正。"
    "限第74条前段。"
    [.entrustCentralProcurementAgency]

@[legal_model] def art74CentralizeDutyMap : EnumerationMapping art74CentralizeDutyModel :=
  art74CentralizeDutyModel.mapSingle
    "采购人对应当实行集中采购的政府采购项目，不委托集中采购机构实行集中采购的，由政府采购监督管理部门责令改正；"

@[norm_projection] def art74CentralizeDutyProj : EnumerationProjection art74CentralizeDutyModel :=
  art74CentralizeDutyMap.statement .duty "采购人"
    (decode := art74CentralizeDutyMap.decodeExact
      "对应当实行集中采购的政府采购项目，应当委托集中采购机构实行集中采购"
      "采购人对应当实行集中采购的政府采购项目，不委托集中采购机构实行集中采购的，由政府采购监督管理部门责令改正；")
    (prerequisites := ["采购项目应当实行集中采购"])

@[legal_model, legal_non_action] inductive Art74RefusalPenalty where
  | stopBudgetPaymentAndDisciplinePersonnel
  deriving DecidableEq, Repr

@[legal_model] def art74RefusalPenaltyModel : LegalModel (List Art74RefusalPenalty) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 74) "1"
    "拒不改正的，停止按预算向其支付资金，由其上级行政主管部门或者有关机关依法给予其直接负责的主管人员和其他直接责任人员处分。").literalModel
    "拒不改正的，停止按预算支付资金并对直接负责的主管人员和其他直接责任人员给予处分。"
    "限第74条后段。"
    [.stopBudgetPaymentAndDisciplinePersonnel]

@[legal_model] def art74RefusalPenaltyMap : EnumerationMapping art74RefusalPenaltyModel :=
  art74RefusalPenaltyModel.mapSingle
    "拒不改正的，停止按预算向其支付资金，由其上级行政主管部门或者有关机关依法给予其直接负责的主管人员和其他直接责任人员处分。"

@[norm_projection] def art74RefusalPenaltyProj : EnumerationProjection art74RefusalPenaltyModel :=
  art74RefusalPenaltyMap.statement .penalty "政府采购监督管理部门"
    (decode := art74RefusalPenaltyMap.decodeExact
      "责令改正；拒不改正的，停止按预算向其支付资金，由其上级行政主管部门或者有关机关依法给予其直接负责的主管人员和其他直接责任人员处分"
      "拒不改正的，停止按预算向其支付资金，由其上级行政主管部门或者有关机关依法给予其直接负责的主管人员和其他直接责任人员处分。")
    (prerequisites := ["采购人未委托集中采购机构实行集中采购"])

/-! ## 第 75 条：未依法公布采购标准与采购结果的责任 -/

@[legal_model, legal_non_action] inductive Art75PublishDuty where
  | publishStandardsAndResultsByLaw
  deriving DecidableEq, Repr

@[legal_model] def art75PublishDutyModel : LegalModel (List Art75PublishDuty) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 75) "1"
    "采购人未依法公布政府采购项目的采购标准和采购结果的，责令改正，对直接负责的主管人员依法给予处分。").literalModel
    "采购人未依法公布采购标准和采购结果的，责令改正并处分直接负责的主管人员。"
    "限第75条义务反面与责任全句。"
    [.publishStandardsAndResultsByLaw]

@[legal_model] def art75PublishDutyMap : EnumerationMapping art75PublishDutyModel :=
  art75PublishDutyModel.mapSingle
    "采购人未依法公布政府采购项目的采购标准和采购结果的，责令改正，对直接负责的主管人员依法给予处分。"

@[norm_projection] def art75PublishDutyProj : EnumerationProjection art75PublishDutyModel :=
  art75PublishDutyMap.statement .duty "采购人"
    (decode := art75PublishDutyMap.decodeWrapped
      "采购人未" "的，责令改正，对直接负责的主管人员依法给予处分。")

@[legal_model, legal_non_action] inductive Art75PublishPenalty where
  | orderCorrectionAndDisciplineResponsibleOfficer
  deriving DecidableEq, Repr

@[legal_model] def art75PublishPenaltyModel : LegalModel (List Art75PublishPenalty) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 75) "1"
    "责令改正，对直接负责的主管人员依法给予处分。").literalModel
    "责令改正，对直接负责的主管人员依法给予处分。"
    "限第75条处罚后段。"
    [.orderCorrectionAndDisciplineResponsibleOfficer]

@[legal_model] def art75PublishPenaltyMap : EnumerationMapping art75PublishPenaltyModel :=
  art75PublishPenaltyModel.mapSingle "责令改正，对直接负责的主管人员依法给予处分。"

@[norm_projection] def art75PublishPenaltyProj : EnumerationProjection art75PublishPenaltyModel :=
  art75PublishPenaltyMap.statement .penalty "采购人直接负责的主管人员"
    (decode := art75PublishPenaltyMap.decodeWrapped "" "。")
    (prerequisites := ["采购人未依法公布政府采购项目的采购标准和采购结果"])

/-! ## 第 76 条：隐匿、销毁、伪造、变造采购文件的法律责任 -/

@[legal_model, legal_non_action] inductive Art76FileIntegrityProhibition where
  | concealDestroyForgeOrAlterFiles
  deriving DecidableEq, Repr

@[legal_model] def art76FileIntegrityModel : LegalModel (List Art76FileIntegrityProhibition) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 76) "1"
    "采购人、采购代理机构违反本法规定隐匿、销毁应当保存的采购文件或者伪造、变造采购文件的").literalModel
    "禁止采购人、采购代理机构隐匿、销毁应当保存的采购文件或者伪造、变造采购文件。"
    "限第76条前段违法行为界定。"
    [.concealDestroyForgeOrAlterFiles]

@[legal_model] def art76FileIntegrityMap : EnumerationMapping art76FileIntegrityModel :=
  art76FileIntegrityModel.mapSingle
    "采购人、采购代理机构违反本法规定隐匿、销毁应当保存的采购文件或者伪造、变造采购文件的"

@[norm_projection] def art76FileIntegrityProj : EnumerationProjection art76FileIntegrityModel :=
  art76FileIntegrityMap.statement .prohibition "采购人、采购代理机构"
    (decode := art76FileIntegrityMap.decodeStripped
      (dropPre := "不得") (rePre := "采购人、采购代理机构违反本法规定") (reSuf := "的"))

@[legal_model, legal_non_action] inductive Art76FileTamperingPenalty where
  | fineDisciplineAndCriminalLiability
  deriving DecidableEq, Repr

@[legal_model] def art76FileTamperingPenaltyModel : LegalModel (List Art76FileTamperingPenalty) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 76) "1"
    "由政府采购监督管理部门处以二万元以上十万元以下的罚款，对其直接负责的主管人员和其他直接责任人员依法给予处分；构成犯罪的，依法追究刑事责任。").literalModel
    "由监管部门处二万元以上十万元以下罚款、处分责任人员；构成犯罪的追究刑责。"
    "限第76条后段处罚条款。"
    [.fineDisciplineAndCriminalLiability]

@[legal_model] def art76FileTamperingPenaltyMap : EnumerationMapping art76FileTamperingPenaltyModel :=
  art76FileTamperingPenaltyModel.mapSingle
    "由政府采购监督管理部门处以二万元以上十万元以下的罚款，对其直接负责的主管人员和其他直接责任人员依法给予处分；构成犯罪的，依法追究刑事责任。"

@[norm_projection] def art76FileTamperingPenaltyProj : EnumerationProjection art76FileTamperingPenaltyModel :=
  art76FileTamperingPenaltyMap.statement .penalty "政府采购监督管理部门"
    (decode := art76FileTamperingPenaltyMap.decodeWrapped "由政府采购监督管理部门" "。")
    (prerequisites := ["采购人、采购代理机构违反本法规定隐匿、销毁应当保存的采购文件或者伪造、变造采购文件"])
    (quantityConstraint := some "二万元以上十万元以下")

/-! ## 第 77 条：供应商六类违法行为的行政处罚、刑责与中标成交无效 -/

@[legal_model, legal_non_action] inductive Art77SupplierPenaltyRule where
  | fineBlacklistBanConfiscateRevokeOrCriminal
  deriving DecidableEq, Repr

@[legal_model] def art77SupplierPenaltyModel : LegalModel (List Art77SupplierPenaltyRule) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 77) "1"
    "供应商有下列情形之一的，处以采购金额千分之五以上千分之十以下的罚款，列入不良行为记录名单，在一至三年内禁止参加政府采购活动，有违法所得的，并处没收违法所得，情节严重的，由工商行政管理机关吊销营业执照；构成犯罪的，依法追究刑事责任：").literalModel
    "供应商有本条第1款六项情形之一的，处以罚款、列入不良行为记录并一至三年禁入等处罚。"
    "限第77条第1款处罚统领句。"
    [.fineBlacklistBanConfiscateRevokeOrCriminal]

@[legal_model] def art77SupplierPenaltyMap : EnumerationMapping art77SupplierPenaltyModel :=
  art77SupplierPenaltyModel.mapSingle
    "供应商有下列情形之一的，处以采购金额千分之五以上千分之十以下的罚款，列入不良行为记录名单，在一至三年内禁止参加政府采购活动，有违法所得的，并处没收违法所得，情节严重的，由工商行政管理机关吊销营业执照；构成犯罪的，依法追究刑事责任："

@[norm_projection] def art77SupplierPenaltyProj : EnumerationProjection art77SupplierPenaltyModel :=
  art77SupplierPenaltyMap.statement .penalty "供应商"
    (decode := art77SupplierPenaltyMap.decodeWrapped "供应商有下列情形之一的，" "：")
    (prerequisites := ["供应商有本条第一款所列情形之一"])
    (proceduralTiming := some "一至三年内")
    (quantityConstraint := some "采购金额千分之五以上千分之十以下")

@[legal_model, legal_non_action] inductive Art77Item1Prohibition where
  | submitFalseMaterialsForAward
  deriving DecidableEq, Repr

@[legal_model] def art77Item1Model : LegalModel (List Art77Item1Prohibition) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 77) "1.1"
    "（一）提供虚假材料谋取中标、成交的；").literalModel
    "供应商不得提供虚假材料谋取中标、成交。"
    "限第77条第1款第（一）项。"
    [.submitFalseMaterialsForAward]

@[legal_model] def art77Item1Map : EnumerationMapping art77Item1Model :=
  art77Item1Model.mapSingle "（一）提供虚假材料谋取中标、成交的；"

@[norm_projection] def art77Item1Proj : EnumerationProjection art77Item1Model :=
  art77Item1Map.statement .prohibition "供应商"
    (decode := art77Item1Map.decodeStripped (dropPre := "不得") (rePre := "（一）") (reSuf := "的；"))

@[legal_model, legal_non_action] inductive Art77Item2Prohibition where
  | disparageOrExcludeOtherSuppliers
  deriving DecidableEq, Repr

@[legal_model] def art77Item2Model : LegalModel (List Art77Item2Prohibition) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 77) "1.2"
    "（二）采取不正当手段诋毁、排挤其他供应商的；").literalModel
    "供应商不得采取不正当手段诋毁、排挤其他供应商。"
    "限第77条第1款第（二）项。"
    [.disparageOrExcludeOtherSuppliers]

@[legal_model] def art77Item2Map : EnumerationMapping art77Item2Model :=
  art77Item2Model.mapSingle "（二）采取不正当手段诋毁、排挤其他供应商的；"

@[norm_projection] def art77Item2Proj : EnumerationProjection art77Item2Model :=
  art77Item2Map.statement .prohibition "供应商"
    (decode := art77Item2Map.decodeStripped (dropPre := "不得") (rePre := "（二）") (reSuf := "的；"))

@[legal_model, legal_non_action] inductive Art77Item3Prohibition where
  | maliciousCollusionWithOthers
  deriving DecidableEq, Repr

@[legal_model] def art77Item3Model : LegalModel (List Art77Item3Prohibition) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 77) "1.3"
    "（三）与采购人、其他供应商或者采购代理机构恶意串通的；").literalModel
    "供应商不得与采购人、其他供应商或者采购代理机构恶意串通。"
    "限第77条第1款第（三）项。"
    [.maliciousCollusionWithOthers]

@[legal_model] def art77Item3Map : EnumerationMapping art77Item3Model :=
  art77Item3Model.mapSingle "（三）与采购人、其他供应商或者采购代理机构恶意串通的；"

@[norm_projection] def art77Item3Proj : EnumerationProjection art77Item3Model :=
  art77Item3Map.statement .prohibition "供应商"
    (decode := art77Item3Map.decodeStripped (dropPre := "不得") (rePre := "（三）") (reSuf := "的；"))

@[legal_model, legal_non_action] inductive Art77Item4Prohibition where
  | bribeOrOfferImproperBenefits
  deriving DecidableEq, Repr

@[legal_model] def art77Item4Model : LegalModel (List Art77Item4Prohibition) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 77) "1.4"
    "（四）向采购人、采购代理机构行贿或者提供其他不正当利益的；").literalModel
    "供应商不得向采购人、采购代理机构行贿或者提供其他不正当利益。"
    "限第77条第1款第（四）项。"
    [.bribeOrOfferImproperBenefits]

@[legal_model] def art77Item4Map : EnumerationMapping art77Item4Model :=
  art77Item4Model.mapSingle "（四）向采购人、采购代理机构行贿或者提供其他不正当利益的；"

@[norm_projection] def art77Item4Proj : EnumerationProjection art77Item4Model :=
  art77Item4Map.statement .prohibition "供应商"
    (decode := art77Item4Map.decodeStripped (dropPre := "不得") (rePre := "（四）") (reSuf := "的；"))

@[legal_model, legal_non_action] inductive Art77Item5Prohibition where
  | negotiateWithPurchaserDuringBidding
  deriving DecidableEq, Repr

@[legal_model] def art77Item5Model : LegalModel (List Art77Item5Prohibition) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 77) "1.5"
    "（五）在招标采购过程中与采购人进行协商谈判的；").literalModel
    "供应商不得在招标采购过程中与采购人进行协商谈判。"
    "限第77条第1款第（五）项。"
    [.negotiateWithPurchaserDuringBidding]

@[legal_model] def art77Item5Map : EnumerationMapping art77Item5Model :=
  art77Item5Model.mapSingle "（五）在招标采购过程中与采购人进行协商谈判的；"

@[norm_projection] def art77Item5Proj : EnumerationProjection art77Item5Model :=
  art77Item5Map.statement .prohibition "供应商"
    (decode := art77Item5Map.decodeStripped (dropPre := "不得") (rePre := "（五）") (reSuf := "的；"))

@[legal_model, legal_non_action] inductive Art77Item6Prohibition where
  | refuseInspectionOrProvideFalseInfo
  deriving DecidableEq, Repr

@[legal_model] def art77Item6Model : LegalModel (List Art77Item6Prohibition) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 77) "1.6"
    "（六）拒绝有关部门监督检查或者提供虚假情况的。").literalModel
    "供应商不得拒绝有关部门监督检查或者提供虚假情况。"
    "限第77条第1款第（六）项。"
    [.refuseInspectionOrProvideFalseInfo]

@[legal_model] def art77Item6Map : EnumerationMapping art77Item6Model :=
  art77Item6Model.mapSingle "（六）拒绝有关部门监督检查或者提供虚假情况的。"

@[norm_projection] def art77Item6Proj : EnumerationProjection art77Item6Model :=
  art77Item6Map.statement .prohibition "供应商"
    (decode := art77Item6Map.decodeStripped (dropPre := "不得") (rePre := "（六）") (reSuf := "的。"))

@[legal_model, legal_non_action] inductive Art77InvalidAwardEffect where
  | winningOrTransactionInvalid
  deriving DecidableEq, Repr

@[legal_model] def art77InvalidAwardModel : LegalModel (List Art77InvalidAwardEffect) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 77) "2"
    "供应商有前款第（一）至（五）项情形之一的，中标、成交无效。").literalModel
    "供应商有前款第（一）至（五）项情形之一的，中标、成交无效。"
    "限第77条第2款。"
    [.winningOrTransactionInvalid]

@[legal_model] def art77InvalidAwardMap : EnumerationMapping art77InvalidAwardModel :=
  art77InvalidAwardModel.mapSingle "供应商有前款第（一）至（五）项情形之一的，中标、成交无效。"

@[norm_projection] def art77InvalidAwardProj : EnumerationProjection art77InvalidAwardModel :=
  art77InvalidAwardMap.statement .effect "供应商"
    (decode := art77InvalidAwardMap.decodeWrapped "供应商有前款第（一）至（五）项情形之一的，" "。")
    (prerequisites := ["供应商有前款第（一）至（五）项情形之一"])

/-! ## 第 78 条：采购代理机构代理业务违法责任 -/

@[legal_model, legal_non_action] inductive Art78AgencyPenalty where
  | fineBanAgencyBusinessAndCriminalLiability
  deriving DecidableEq, Repr

@[legal_model] def art78AgencyPenaltyModel : LegalModel (List Art78AgencyPenalty) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 78) "1"
    "采购代理机构在代理政府采购业务中有违法行为的，按照有关法律规定处以罚款，可以在一至三年内禁止其代理政府采购业务，构成犯罪的，依法追究刑事责任。").literalModel
    "采购代理机构在代理业务中违法的，依法罚款、可在一至三年内禁止代理业务；构成犯罪的追究刑责。"
    "限第78条代理机构责任。"
    [.fineBanAgencyBusinessAndCriminalLiability]

@[legal_model] def art78AgencyPenaltyMap : EnumerationMapping art78AgencyPenaltyModel :=
  art78AgencyPenaltyModel.mapSingle
    "采购代理机构在代理政府采购业务中有违法行为的，按照有关法律规定处以罚款，可以在一至三年内禁止其代理政府采购业务，构成犯罪的，依法追究刑事责任。"

@[norm_projection] def art78AgencyPenaltyProj : EnumerationProjection art78AgencyPenaltyModel :=
  art78AgencyPenaltyMap.statement .penalty "采购代理机构"
    (decode := art78AgencyPenaltyMap.decodeWrapped "采购代理机构在代理政府采购业务中有违法行为的，" "。")
    (prerequisites := ["采购代理机构在代理政府采购业务中有违法行为"])
    (proceduralTiming := some "一至三年内")

/-! ## 第 79 条：违法造成他人损失的民事责任 -/

@[legal_model, legal_non_action] inductive Art79CivilLiability where
  | bearCivilLiabilityUnderCivilLaw
  deriving DecidableEq, Repr

@[legal_model] def art79CivilLiabilityModel : LegalModel (List Art79CivilLiability) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 79) "1"
    "政府采购当事人有本法第七十一条、第七十二条、第七十七条违法行为之一，给他人造成损失的，并应依照有关民事法律规定承担民事责任。").literalModel
    "政府采购当事人有第71、72、77条违法行为之一给他人造成损失的，并应依法承担民事责任。"
    "限第79条民事责任衔接。"
    [.bearCivilLiabilityUnderCivilLaw]

@[legal_model] def art79CivilLiabilityMap : EnumerationMapping art79CivilLiabilityModel :=
  art79CivilLiabilityModel.mapSingle
    "政府采购当事人有本法第七十一条、第七十二条、第七十七条违法行为之一，给他人造成损失的，并应依照有关民事法律规定承担民事责任。"

@[norm_projection] def art79CivilLiabilityProj : EnumerationProjection art79CivilLiabilityModel :=
  art79CivilLiabilityMap.statement .penalty "政府采购当事人"
    (decode := art79CivilLiabilityMap.decodeWrapped
      "政府采购当事人有本法第七十一条、第七十二条、第七十七条违法行为之一，给他人造成损失的，并应" "。")
    (prerequisites := ["有本法第七十一条、第七十二条、第七十七条违法行为之一", "给他人造成损失"])

/-! ## 第 80 条：监管部门工作人员监督检查渎职责任 -/

@[legal_model, legal_non_action] inductive Art80SupervisorStaffLiability where
  | adminDisciplineOrCriminalLiability
  deriving DecidableEq, Repr

@[legal_model] def art80SupervisorStaffModel : LegalModel (List Art80SupervisorStaffLiability) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 80) "1"
    "政府采购监督管理部门的工作人员在实施监督检查中违反本法规定滥用职权，玩忽职守，徇私舞弊的，依法给予行政处分；构成犯罪的，依法追究刑事责任。").literalModel
    "监管部门工作人员监督检查中滥用职权、玩忽职守、徇私舞弊的，给予行政处分或追究刑责。"
    "限第80条公职人员渎职责任。"
    [.adminDisciplineOrCriminalLiability]

@[legal_model] def art80SupervisorStaffMap : EnumerationMapping art80SupervisorStaffModel :=
  art80SupervisorStaffModel.mapSingle
    "政府采购监督管理部门的工作人员在实施监督检查中违反本法规定滥用职权，玩忽职守，徇私舞弊的，依法给予行政处分；构成犯罪的，依法追究刑事责任。"

@[norm_projection] def art80SupervisorStaffProj : EnumerationProjection art80SupervisorStaffModel :=
  art80SupervisorStaffMap.statement .penalty "政府采购监督管理部门的工作人员"
    (decode := art80SupervisorStaffMap.decodeWrapped
      "政府采购监督管理部门的工作人员在实施监督检查中违反本法规定滥用职权，玩忽职守，徇私舞弊的，" "。")
    (prerequisites := ["在实施监督检查中违反本法规定滥用职权，玩忽职守，徇私舞弊"])

/-! ## 第 81 条：投诉逾期未作处理的行政处分 -/

@[legal_model, legal_non_action] inductive Art81OverdueComplaintLiability where
  | adminDisciplineForResponsibleOfficers
  deriving DecidableEq, Repr

@[legal_model] def art81OverdueComplaintModel : LegalModel (List Art81OverdueComplaintLiability) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 81) "1"
    "政府采购监督管理部门对供应商的投诉逾期未作处理的，给予直接负责的主管人员和其他直接责任人员行政处分。").literalModel
    "监管部门对供应商投诉逾期未作处理的，给予直接负责的主管人员和其他直接责任人员行政处分。"
    "限第81条逾期不作为处分。"
    [.adminDisciplineForResponsibleOfficers]

@[legal_model] def art81OverdueComplaintMap : EnumerationMapping art81OverdueComplaintModel :=
  art81OverdueComplaintModel.mapSingle
    "政府采购监督管理部门对供应商的投诉逾期未作处理的，给予直接负责的主管人员和其他直接责任人员行政处分。"

@[norm_projection] def art81OverdueComplaintProj : EnumerationProjection art81OverdueComplaintModel :=
  art81OverdueComplaintMap.statement .penalty "政府采购监督管理部门直接负责的主管人员和其他直接责任人员"
    (decode := art81OverdueComplaintMap.decodeExact
      "给予行政处分"
      "政府采购监督管理部门对供应商的投诉逾期未作处理的，给予直接负责的主管人员和其他直接责任人员行政处分。")
    (prerequisites := ["对供应商的投诉逾期未作处理"])

/-! ## 第 82 条：考核虚假陈述、不作考核及虚报业绩的责任 -/

@[legal_model, legal_non_action] inductive Art82SupervisorAssessmentDuty where
  | rectifyNotifyAndDiscipline
  deriving DecidableEq, Repr

@[legal_model] def art82SupervisorAssessmentModel : LegalModel (List Art82SupervisorAssessmentDuty) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 82) "1"
    "政府采购监督管理部门对集中采购机构业绩的考核，有虚假陈述，隐瞒真实情况的，或者不作定期考核和公布考核结果的，应当及时纠正，由其上级机关或者监察机关对其负责人进行通报，并对直接负责的人员依法给予行政处分。").literalModel
    "监管部门考核有虚假陈述、隐瞒实情或不定期考核公布结果的，须及时纠正并通报处分相关人员。"
    "限第82条第1款。"
    [.rectifyNotifyAndDiscipline]

@[legal_model] def art82SupervisorAssessmentMap : EnumerationMapping art82SupervisorAssessmentModel :=
  art82SupervisorAssessmentModel.mapSingle
    "政府采购监督管理部门对集中采购机构业绩的考核，有虚假陈述，隐瞒真实情况的，或者不作定期考核和公布考核结果的，应当及时纠正，由其上级机关或者监察机关对其负责人进行通报，并对直接负责的人员依法给予行政处分。"

@[norm_projection] def art82SupervisorAssessmentProj : EnumerationProjection art82SupervisorAssessmentModel :=
  art82SupervisorAssessmentMap.statement .duty "政府采购监督管理部门"
    (decode := art82SupervisorAssessmentMap.decodeWrapped
      "政府采购监督管理部门对集中采购机构业绩的考核，有虚假陈述，隐瞒真实情况的，或者不作定期考核和公布考核结果的，" "。")
    (prerequisites := ["对集中采购机构业绩的考核，有虚假陈述，隐瞒真实情况的，或者不作定期考核和公布考核结果"])

@[legal_model, legal_non_action] inductive Art82AgencyFalseReportPenalty where
  | fineNotifyAndRevokeQualification
  deriving DecidableEq, Repr

@[legal_model] def art82AgencyFalseReportModel : LegalModel (List Art82AgencyFalseReportPenalty) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 82) "2"
    "集中采购机构在政府采购监督管理部门考核中，虚报业绩，隐瞒真实情况的，处以二万元以上二十万元以下的罚款，并予以通报；情节严重的，取消其代理采购的资格。").literalModel
    "集中采购机构在考核中虚报业绩、隐瞒实情的，处二万元以上二十万元以下罚款并通报；情节严重的取消代理资格。"
    "限第82条第2款。"
    [.fineNotifyAndRevokeQualification]

@[legal_model] def art82AgencyFalseReportMap : EnumerationMapping art82AgencyFalseReportModel :=
  art82AgencyFalseReportModel.mapSingle
    "集中采购机构在政府采购监督管理部门考核中，虚报业绩，隐瞒真实情况的，处以二万元以上二十万元以下的罚款，并予以通报；情节严重的，取消其代理采购的资格。"

@[norm_projection] def art82AgencyFalseReportProj : EnumerationProjection art82AgencyFalseReportModel :=
  art82AgencyFalseReportMap.statement .penalty "集中采购机构"
    (decode := art82AgencyFalseReportMap.decodeWrapped
      "集中采购机构在政府采购监督管理部门考核中，虚报业绩，隐瞒真实情况的，" "。")
    (prerequisites := ["在政府采购监督管理部门考核中，虚报业绩，隐瞒真实情况"])
    (quantityConstraint := some "二万元以上二十万元以下")

/-! ## 第 83 条：阻挠和限制供应商进入政府采购市场的责任 -/

@[legal_model, legal_non_action] inductive Art83MarketBarrierProhibition where
  | obstructOrRestrictMarketEntry
  deriving DecidableEq, Repr

@[legal_model] def art83MarketBarrierModel : LegalModel (List Art83MarketBarrierProhibition) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 83) "1"
    "任何单位或者个人阻挠和限制供应商进入本地区或者本行业政府采购市场的，责令限期改正；").literalModel
    "任何单位或者个人不得阻挠和限制供应商进入本地区或者本行业政府采购市场，违者责令限期改正。"
    "限第83条前段。"
    [.obstructOrRestrictMarketEntry]

@[legal_model] def art83MarketBarrierMap : EnumerationMapping art83MarketBarrierModel :=
  art83MarketBarrierModel.mapSingle
    "任何单位或者个人阻挠和限制供应商进入本地区或者本行业政府采购市场的，责令限期改正；"

@[norm_projection] def art83MarketBarrierProj : EnumerationProjection art83MarketBarrierModel :=
  art83MarketBarrierMap.statement .prohibition "任何单位或者个人"
    (decode := art83MarketBarrierMap.decodeStripped
      (dropPre := "不得") (rePre := "任何单位或者个人") (reSuf := "的，责令限期改正；"))

@[legal_model, legal_non_action] inductive Art83RefusalDisciplinePenalty where
  | disciplineUnitOfficerOrIndividual
  deriving DecidableEq, Repr

@[legal_model] def art83RefusalDisciplineModel : LegalModel (List Art83RefusalDisciplinePenalty) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 83) "1"
    "拒不改正的，由该单位、个人的上级行政主管部门或者有关机关给予单位责任人或者个人处分。").literalModel
    "拒不改正的，由上级行政主管部门或有关机关给予单位责任人或个人处分。"
    "限第83条后段。"
    [.disciplineUnitOfficerOrIndividual]

@[legal_model] def art83RefusalDisciplineMap : EnumerationMapping art83RefusalDisciplineModel :=
  art83RefusalDisciplineModel.mapSingle
    "拒不改正的，由该单位、个人的上级行政主管部门或者有关机关给予单位责任人或者个人处分。"

@[norm_projection] def art83RefusalDisciplineProj : EnumerationProjection art83RefusalDisciplineModel :=
  art83RefusalDisciplineMap.statement .penalty "该单位、个人的上级行政主管部门或者有关机关"
    (decode := art83RefusalDisciplineMap.decodeExact
      "责令限期改正；拒不改正的，给予单位责任人或者个人处分"
      "拒不改正的，由该单位、个人的上级行政主管部门或者有关机关给予单位责任人或者个人处分。")
    (prerequisites := ["任何单位或者个人阻挠和限制供应商进入本地区或者本行业政府采购市场"])

/-! ## 第 84 条：国际组织和外国政府贷款政府采购的协议优先适用 -/

@[legal_model, legal_non_action] inductive Art84ForeignLoanExemption where
  | applyLoanAgreementConditionsWithPublicInterestGuard
  deriving DecidableEq, Repr

@[legal_model] def art84ForeignLoanModel : LegalModel (List Art84ForeignLoanExemption) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 84) "1"
    "使用国际组织和外国政府贷款进行的政府采购，贷款方、资金提供方与中方达成的协议对采购的具体条件另有规定的，可以适用其规定，但不得损害国家利益和社会公共利益。").literalModel
    "使用国际组织和外国政府贷款进行的政府采购，协议另有规定的可适用其规定，但不得损害国家和社会公共利益。"
    "限第84条例外适用与底线。"
    [.applyLoanAgreementConditionsWithPublicInterestGuard]

@[legal_model] def art84ForeignLoanMap : EnumerationMapping art84ForeignLoanModel :=
  art84ForeignLoanModel.mapSingle
    "使用国际组织和外国政府贷款进行的政府采购，贷款方、资金提供方与中方达成的协议对采购的具体条件另有规定的，可以适用其规定，但不得损害国家利益和社会公共利益。"

@[norm_projection] def art84ForeignLoanProj : EnumerationProjection art84ForeignLoanModel :=
  art84ForeignLoanMap.statement .exemption "使用国际组织和外国政府贷款进行的政府采购"
    (decode := art84ForeignLoanMap.decodeWrapped
      "使用国际组织和外国政府贷款进行的政府采购，" "。")
    (prerequisites := ["使用国际组织和外国政府贷款进行的政府采购", "贷款方、资金提供方与中方达成的协议对采购的具体条件另有规定"])
    (exceptions := ["不得损害国家利益和社会公共利益"])

/-! ## 第 85 条：紧急采购与涉及国家安全和秘密采购的适用排除 -/

@[legal_model, legal_non_action] inductive Art85ExemptionRule where
  | exemptFromGovernmentProcurementLaw
  deriving DecidableEq, Repr

@[legal_model] def art85ExemptionModel : LegalModel (List Art85ExemptionRule) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 85) "1"
    "对因严重自然灾害和其他不可抗力事件所实施的紧急采购和涉及国家安全和秘密的采购，不适用本法。").literalModel
    "因严重自然灾害和其他不可抗力实施的紧急采购及涉国家安全秘密采购，不适用本法。"
    "限第85条适用排除。"
    [.exemptFromGovernmentProcurementLaw]

@[legal_model] def art85ExemptionMap : EnumerationMapping art85ExemptionModel :=
  art85ExemptionModel.mapSingle
    "对因严重自然灾害和其他不可抗力事件所实施的紧急采购和涉及国家安全和秘密的采购，不适用本法。"

@[norm_projection] def art85ExemptionProj : EnumerationProjection art85ExemptionModel :=
  art85ExemptionMap.statement .exemption "采购人"
    (decode := art85ExemptionMap.decodeWrapped
      "对因严重自然灾害和其他不可抗力事件所实施的紧急采购和涉及国家安全和秘密的采购，" "。")
    (prerequisites := ["因严重自然灾害和其他不可抗力事件所实施的紧急采购", "涉及国家安全和秘密的采购"])
    (territorialScope := some "紧急采购和涉及国家安全和秘密的采购")

/-! ## 第 86 条：军事采购法规另行制定权限 -/

@[legal_model, legal_non_action] inductive Art86MilitaryProcurementPower where
  | formulateMilitaryProcurementRegulationsSeparately
  deriving DecidableEq, Repr

@[legal_model] def art86MilitaryProcurementModel : LegalModel (List Art86MilitaryProcurementPower) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 86) "1"
    "军事采购法规由中央军事委员会另行制定。").literalModel
    "军事采购法规由中央军事委员会另行制定。"
    "限第86条立法分工。"
    [.formulateMilitaryProcurementRegulationsSeparately]

@[legal_model] def art86MilitaryProcurementMap : EnumerationMapping art86MilitaryProcurementModel :=
  art86MilitaryProcurementModel.mapSingle "军事采购法规由中央军事委员会另行制定。"

@[norm_projection] def art86MilitaryProcurementProj : EnumerationProjection art86MilitaryProcurementModel :=
  art86MilitaryProcurementMap.statement .authority "中央军事委员会"
    (decode := art86MilitaryProcurementMap.decodeExact
      "另行制定军事采购法规"
      "军事采购法规由中央军事委员会另行制定。")
    (territorialScope := some "军事采购法规")

/-! ## 第 88 条：本法施行日期 -/

@[legal_model, legal_non_action] inductive Art88EffectiveDateRule where
  | takeEffectFrom20030101
  deriving DecidableEq, Repr

@[legal_model] def art88EffectiveDateModel : LegalModel (List Art88EffectiveDateRule) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 88) "1"
    "本法自2003年1月1日起施行。").literalModel
    "本法自2003年1月1日起施行。"
    "限第88条原文施行日期表述；本法尚未登记于全局 ValidityEvents。"
    [.takeEffectFrom20030101]

@[legal_model] def art88EffectiveDateMap : EnumerationMapping art88EffectiveDateModel :=
  art88EffectiveDateModel.mapSingle "本法自2003年1月1日起施行。"

@[norm_projection] def art88EffectiveDateProj : EnumerationProjection art88EffectiveDateModel :=
  art88EffectiveDateMap.statement .effect "本法"
    (decode := art88EffectiveDateMap.decodeWrapped "本法" "。")
    (proceduralTiming := some "2003年1月1日")

end CnLaw.Semantics.Economic.GovernmentProcurement.NormVerifyCh7To9
