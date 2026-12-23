import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Administrative.EmergencyResponse.FalseInformation

/-!
# 《中华人民共和国突发事件应对法》第95、98至102条 · 法律责任触发与处置分流

2024年6月28日修订、2024年11月1日施行本（版本键
2024-11-01），全法共106条。原文逐字核对仓库固定镜像的
逐条规范层（CnLawNational.N.Administrative.S049）。

本专题只核六条：第95条地方各级人民政府和县级以上
人民政府有关部门不履行或者不正确履行法定职责的责令
改正，与有本条所列九种情形之一时对负有责任的领导
人员和直接责任人员依法给予处分；第98条单位或者个人
不服从决定、命令或者不配合措施的责令改正、造成严重
后果的行政处罚与公职人员处分；第99条违反第八十四条、
第八十五条关于个人信息保护规定的处罚；第100条导致
突发事件发生或者危害扩大造成损害的民事责任；第101条
紧急避险依照民法典、刑法等法律关于紧急避险的规定
处理；第102条治安管理处罚与刑事责任。既有登记
第2、7、12、60、63、64、66、67、72、73、96、97条
不重证，第96条罚款档次与第97条虚假信息处罚不在本
专题内；第94条档案工作、第103条紧急状态、第104条
境外突发事件应对、第105条外国人和无国籍人遵守本法
与第106条施行不在本专题内，施行条款不另写本地日期
比较。第95条九种情形镜像逐项收录，外部事实逐项明示
限定并独立入参。

并列行为、并列主体、并列处置逐项独立入参；严重后果、
公职人员身份、构成犯罪等附加事实未定时只影响依赖
该事实的结论，未定不塌陷为否定、也不污染无关结论，
强三值析取中任一分支确立时结论即确立。多项结论依次
对应各模型结论与范围说明列明的顺序。各条
characterization 为完整结论向量等式，并逐项给出
成立与否定的充要条件（未定即两者皆非）；gates 为
整向量混合对照，含第98条严重后果未定而公职身份
确立、严重后果否定而公职身份未定，与第102条
犯罪未定等复验见证，使删去主体或附加门控、交换
结论分量、把未定塌陷为否定都会被固定期望拒绝。
-/

namespace CnLaw.Semantics.Administrative.EmergencyResponse.PenaltyTriggers
open CnLaw CnLaw.Organization

/-- 2项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerPair where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 3项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerTriple where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "三值析取确证条件，供并列行为独立入参的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值合取确证条件，供附加事实门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_auxiliary "三值析取否定条件，供并列行为独立入参的刻画证明"]
theorem factStatus_or_negated_iff (a b : FactStatus) :
    (a.or b) = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值合取否定条件，供附加事实门控的刻画证明"]
theorem factStatus_and_negated_iff (a b : FactStatus) :
    (a.and b) = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> simp [FactStatus.and]


@[legal_model] def article95 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.EmergencyResponse.family .revised2024 95 "1"
        "地方各级人民政府和县级以上人民政府有关部门违反本法规定，不履行或者不正确履行法定职责的，由其上级行政机关责令改正；有下列情形之一，由有关机关综合考虑突发事件发生的原因、后果、应对处置情况、行为人过错等因素，对负有责任的领导人员和直接责任人员依法给予处分："
     methods := [.literal]
     conclusion := "地方各级人民政府或者县级以上人民政府有关部门违反本法规定，不履行或者不正确履行法定职责时，触发由其上级行政机关责令改正；上述主体有本条所列九种情形之一时，触发由有关机关对负有责任的领导人员依法给予处分，与对直接责任人员依法给予处分。"
     scopeNote := "只核第95条责令改正、对负有责任的领导人员依法给予处分、对直接责任人员依法给予处分三项，依次为第一至第三项结论；两类主体、不履行与不正确履行、九种情形逐项独立入参，处分结论以主体类别与九种情形之一为门控、不另要求泛称的不履行或者不正确履行事实，综合考虑因素与处分种类不在本结论内。"
     externalFacts := ["主体是否为地方各级人民政府", "主体是否为县级以上人民政府有关部门", "是否违反本法规定", "是否不履行法定职责", "是否不正确履行法定职责", "是否有第95条所列情形：未按照规定采取预防措施，导致发生突发事件，或者未采取必要的防范措施，导致发生次生、衍生事件", "是否有第95条所列情形：迟报、谎报、瞒报、漏报或者授意他人迟报、谎报、瞒报以及阻碍他人报告有关突发事件的信息，或者通报、报送、公布虚假信息，造成后果", "是否有第95条所列情形：未按照规定及时发布突发事件警报、采取预警期的措施，导致损害发生", "是否有第95条所列情形：未按照规定及时采取措施处置突发事件或者处置不当，造成后果", "是否有第95条所列情形：违反法律规定采取应对措施，侵犯公民生命健康权益", "是否有第95条所列情形：不服从上级人民政府对突发事件应急处置工作的统一领导、指挥和协调", "是否有第95条所列情形：未及时组织开展生产自救、恢复重建等善后工作", "是否有第95条所列情形：截留、挪用、私分或者变相私分应急救援资金、物资", "是否有第95条所列情形：不及时归还征用的单位和个人的财产，或者对被征用财产的单位和个人不按照规定给予补偿"] },
   fun subjectLocalGovernment subjectCountyDepartment violatesThisLaw notPerformDuty improperPerformDuty circumstance1 circumstance2 circumstance3 circumstance4 circumstance5 circumstance6 circumstance7 circumstance8 circumstance9 =>
     let subject := (subjectLocalGovernment.or subjectCountyDepartment)
     ⟨((subject.and violatesThisLaw).and (notPerformDuty.or improperPerformDuty)), (subject.and ((((((((circumstance1.or circumstance2).or circumstance3).or circumstance4).or circumstance5).or circumstance6).or circumstance7).or circumstance8).or circumstance9)), (subject.and ((((((((circumstance1.or circumstance2).or circumstance3).or circumstance4).or circumstance5).or circumstance6).or circumstance7).or circumstance8).or circumstance9))⟩⟩

theorem article95_established :
    (article95.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article95.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article95.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established).thirdTrigger = .established := by
  decide

theorem article95_gates :
    article95.expected .negated .negated .established .established .established .established .established .established .established .established .established .established .established .established = ⟨.negated, .negated, .negated⟩ ∧
    article95.expected .undetermined .negated .established .established .negated .established .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.undetermined, .undetermined, .undetermined⟩ ∧
    article95.expected .established .negated .negated .established .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated⟩ ∧
    article95.expected .established .negated .established .negated .negated .negated .negated .negated .negated .negated .negated .negated .established .negated = ⟨.negated, .established, .established⟩ ∧
    article95.expected .established .negated .established .established .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.established, .negated, .negated⟩ ∧
    article95.expected .established .negated .established .undetermined .negated .undetermined .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.undetermined, .undetermined, .undetermined⟩ ∧
    article95.expected .negated .established .established .negated .established .negated .negated .negated .negated .negated .negated .negated .negated .established = ⟨.established, .established, .established⟩ ∧
    article95.expected .established .negated .established .established .negated .negated .negated .negated .negated .negated .negated .negated .negated .undetermined = ⟨.established, .undetermined, .undetermined⟩ ∧
    article95.expected .established .negated .undetermined .established .negated .established .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.undetermined, .established, .established⟩ ∧
    article95.expected .established .negated .established .established .negated .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.established, .undetermined, .undetermined⟩ := by
  decide

theorem article95_characterization (subjectLocalGovernment : FactStatus) (subjectCountyDepartment : FactStatus) (violatesThisLaw : FactStatus) (notPerformDuty : FactStatus) (improperPerformDuty : FactStatus) (circumstance1 : FactStatus) (circumstance2 : FactStatus) (circumstance3 : FactStatus) (circumstance4 : FactStatus) (circumstance5 : FactStatus) (circumstance6 : FactStatus) (circumstance7 : FactStatus) (circumstance8 : FactStatus) (circumstance9 : FactStatus) :
    (article95.expected subjectLocalGovernment subjectCountyDepartment violatesThisLaw notPerformDuty improperPerformDuty circumstance1 circumstance2 circumstance3 circumstance4 circumstance5 circumstance6 circumstance7 circumstance8 circumstance9 = ⟨(((subjectLocalGovernment.or subjectCountyDepartment).and violatesThisLaw).and (notPerformDuty.or improperPerformDuty)), ((subjectLocalGovernment.or subjectCountyDepartment).and ((((((((circumstance1.or circumstance2).or circumstance3).or circumstance4).or circumstance5).or circumstance6).or circumstance7).or circumstance8).or circumstance9)), ((subjectLocalGovernment.or subjectCountyDepartment).and ((((((((circumstance1.or circumstance2).or circumstance3).or circumstance4).or circumstance5).or circumstance6).or circumstance7).or circumstance8).or circumstance9))⟩) ∧
    (((article95.expected subjectLocalGovernment subjectCountyDepartment violatesThisLaw notPerformDuty improperPerformDuty circumstance1 circumstance2 circumstance3 circumstance4 circumstance5 circumstance6 circumstance7 circumstance8 circumstance9).firstTrigger = .established ↔ (((subjectLocalGovernment = .established ∨ subjectCountyDepartment = .established) ∧ violatesThisLaw = .established) ∧ (notPerformDuty = .established ∨ improperPerformDuty = .established))) ∧
      ((article95.expected subjectLocalGovernment subjectCountyDepartment violatesThisLaw notPerformDuty improperPerformDuty circumstance1 circumstance2 circumstance3 circumstance4 circumstance5 circumstance6 circumstance7 circumstance8 circumstance9).secondTrigger = .established ↔ ((subjectLocalGovernment = .established ∨ subjectCountyDepartment = .established) ∧ ((((((((circumstance1 = .established ∨ circumstance2 = .established) ∨ circumstance3 = .established) ∨ circumstance4 = .established) ∨ circumstance5 = .established) ∨ circumstance6 = .established) ∨ circumstance7 = .established) ∨ circumstance8 = .established) ∨ circumstance9 = .established))) ∧
      ((article95.expected subjectLocalGovernment subjectCountyDepartment violatesThisLaw notPerformDuty improperPerformDuty circumstance1 circumstance2 circumstance3 circumstance4 circumstance5 circumstance6 circumstance7 circumstance8 circumstance9).thirdTrigger = .established ↔ ((subjectLocalGovernment = .established ∨ subjectCountyDepartment = .established) ∧ ((((((((circumstance1 = .established ∨ circumstance2 = .established) ∨ circumstance3 = .established) ∨ circumstance4 = .established) ∨ circumstance5 = .established) ∨ circumstance6 = .established) ∨ circumstance7 = .established) ∨ circumstance8 = .established) ∨ circumstance9 = .established)))) ∧
    (((article95.expected subjectLocalGovernment subjectCountyDepartment violatesThisLaw notPerformDuty improperPerformDuty circumstance1 circumstance2 circumstance3 circumstance4 circumstance5 circumstance6 circumstance7 circumstance8 circumstance9).firstTrigger = .negated ↔ (((subjectLocalGovernment = .negated ∧ subjectCountyDepartment = .negated) ∨ violatesThisLaw = .negated) ∨ (notPerformDuty = .negated ∧ improperPerformDuty = .negated))) ∧
      ((article95.expected subjectLocalGovernment subjectCountyDepartment violatesThisLaw notPerformDuty improperPerformDuty circumstance1 circumstance2 circumstance3 circumstance4 circumstance5 circumstance6 circumstance7 circumstance8 circumstance9).secondTrigger = .negated ↔ ((subjectLocalGovernment = .negated ∧ subjectCountyDepartment = .negated) ∨ ((((((((circumstance1 = .negated ∧ circumstance2 = .negated) ∧ circumstance3 = .negated) ∧ circumstance4 = .negated) ∧ circumstance5 = .negated) ∧ circumstance6 = .negated) ∧ circumstance7 = .negated) ∧ circumstance8 = .negated) ∧ circumstance9 = .negated))) ∧
      ((article95.expected subjectLocalGovernment subjectCountyDepartment violatesThisLaw notPerformDuty improperPerformDuty circumstance1 circumstance2 circumstance3 circumstance4 circumstance5 circumstance6 circumstance7 circumstance8 circumstance9).thirdTrigger = .negated ↔ ((subjectLocalGovernment = .negated ∧ subjectCountyDepartment = .negated) ∨ ((((((((circumstance1 = .negated ∧ circumstance2 = .negated) ∧ circumstance3 = .negated) ∧ circumstance4 = .negated) ∧ circumstance5 = .negated) ∧ circumstance6 = .negated) ∧ circumstance7 = .negated) ∧ circumstance8 = .negated) ∧ circumstance9 = .negated)))) := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp [article95, factStatus_or_established_iff, factStatus_and_established_iff, factStatus_or_negated_iff, factStatus_and_negated_iff]


@[legal_model] def article98 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.EmergencyResponse.family .revised2024 98 "1"
        "单位或者个人违反本法规定，不服从所在地人民政府及其有关部门依法发布的决定、命令或者不配合其依法采取的措施的，责令改正；造成严重后果的，依法给予行政处罚；负有直接责任的人员是公职人员的，还应当依法给予处分。"
     methods := [.literal]
     conclusion := "单位或者个人违反本法规定，不服从所在地人民政府及其有关部门依法发布的决定、命令或者不配合其依法采取的措施时，触发责令改正；造成严重后果时另触发依法给予行政处罚，负有直接责任的人员是公职人员时另触发依法给予处分，两项附加处置分别门控、互不替代。"
     scopeNote := "只核第98条责令改正、依法给予行政处罚、依法给予处分三项，依次为第一至第三项结论；单位与个人两类主体、不服从决定与不服从命令与不配合措施三类行为逐项独立入参，严重后果未定时只影响第二项、公职人员身份未定时只影响第三项，行政处罚与处分的具体种类不在本结论内。"
     externalFacts := ["主体是否为单位", "主体是否为个人", "是否违反本法规定", "是否不服从所在地人民政府及其有关部门依法发布的决定", "是否不服从所在地人民政府及其有关部门依法发布的命令", "是否不配合所在地人民政府及其有关部门依法采取的措施", "是否造成严重后果", "负有直接责任的人员是否为公职人员"] },
   fun subjectUnit subjectIndividual violatesThisLaw disobeyDecision disobeyOrder notCooperateMeasures seriousConsequences directlyResponsibleIsPublicOfficial =>
     let base := (((subjectUnit.or subjectIndividual).and violatesThisLaw).and ((disobeyDecision.or disobeyOrder).or notCooperateMeasures))
     ⟨base, (base.and seriousConsequences), (base.and directlyResponsibleIsPublicOfficial)⟩⟩

theorem article98_established :
    (article98.expected .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article98.expected .established .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article98.expected .established .established .established .established .established .established .established .established).thirdTrigger = .established := by
  decide

theorem article98_gates :
    article98.expected .established .negated .established .negated .established .negated .undetermined .established = ⟨.established, .undetermined, .established⟩ ∧
    article98.expected .established .negated .established .negated .established .negated .negated .undetermined = ⟨.established, .negated, .undetermined⟩ ∧
    article98.expected .negated .negated .established .established .negated .negated .established .established = ⟨.negated, .negated, .negated⟩ ∧
    article98.expected .undetermined .negated .established .established .negated .negated .established .established = ⟨.undetermined, .undetermined, .undetermined⟩ ∧
    article98.expected .established .negated .negated .established .negated .negated .established .established = ⟨.negated, .negated, .negated⟩ ∧
    article98.expected .established .negated .established .negated .negated .negated .established .established = ⟨.negated, .negated, .negated⟩ ∧
    article98.expected .negated .established .established .negated .negated .established .negated .negated = ⟨.established, .negated, .negated⟩ ∧
    article98.expected .established .negated .established .established .negated .negated .undetermined .undetermined = ⟨.established, .undetermined, .undetermined⟩ := by
  decide

theorem article98_characterization (subjectUnit : FactStatus) (subjectIndividual : FactStatus) (violatesThisLaw : FactStatus) (disobeyDecision : FactStatus) (disobeyOrder : FactStatus) (notCooperateMeasures : FactStatus) (seriousConsequences : FactStatus) (directlyResponsibleIsPublicOfficial : FactStatus) :
    (article98.expected subjectUnit subjectIndividual violatesThisLaw disobeyDecision disobeyOrder notCooperateMeasures seriousConsequences directlyResponsibleIsPublicOfficial = ⟨(((subjectUnit.or subjectIndividual).and violatesThisLaw).and ((disobeyDecision.or disobeyOrder).or notCooperateMeasures)), ((((subjectUnit.or subjectIndividual).and violatesThisLaw).and ((disobeyDecision.or disobeyOrder).or notCooperateMeasures)).and seriousConsequences), ((((subjectUnit.or subjectIndividual).and violatesThisLaw).and ((disobeyDecision.or disobeyOrder).or notCooperateMeasures)).and directlyResponsibleIsPublicOfficial)⟩) ∧
    (((article98.expected subjectUnit subjectIndividual violatesThisLaw disobeyDecision disobeyOrder notCooperateMeasures seriousConsequences directlyResponsibleIsPublicOfficial).firstTrigger = .established ↔ (((subjectUnit = .established ∨ subjectIndividual = .established) ∧ violatesThisLaw = .established) ∧ ((disobeyDecision = .established ∨ disobeyOrder = .established) ∨ notCooperateMeasures = .established))) ∧
      ((article98.expected subjectUnit subjectIndividual violatesThisLaw disobeyDecision disobeyOrder notCooperateMeasures seriousConsequences directlyResponsibleIsPublicOfficial).secondTrigger = .established ↔ ((((subjectUnit = .established ∨ subjectIndividual = .established) ∧ violatesThisLaw = .established) ∧ ((disobeyDecision = .established ∨ disobeyOrder = .established) ∨ notCooperateMeasures = .established)) ∧ seriousConsequences = .established)) ∧
      ((article98.expected subjectUnit subjectIndividual violatesThisLaw disobeyDecision disobeyOrder notCooperateMeasures seriousConsequences directlyResponsibleIsPublicOfficial).thirdTrigger = .established ↔ ((((subjectUnit = .established ∨ subjectIndividual = .established) ∧ violatesThisLaw = .established) ∧ ((disobeyDecision = .established ∨ disobeyOrder = .established) ∨ notCooperateMeasures = .established)) ∧ directlyResponsibleIsPublicOfficial = .established))) ∧
    (((article98.expected subjectUnit subjectIndividual violatesThisLaw disobeyDecision disobeyOrder notCooperateMeasures seriousConsequences directlyResponsibleIsPublicOfficial).firstTrigger = .negated ↔ (((subjectUnit = .negated ∧ subjectIndividual = .negated) ∨ violatesThisLaw = .negated) ∨ ((disobeyDecision = .negated ∧ disobeyOrder = .negated) ∧ notCooperateMeasures = .negated))) ∧
      ((article98.expected subjectUnit subjectIndividual violatesThisLaw disobeyDecision disobeyOrder notCooperateMeasures seriousConsequences directlyResponsibleIsPublicOfficial).secondTrigger = .negated ↔ ((((subjectUnit = .negated ∧ subjectIndividual = .negated) ∨ violatesThisLaw = .negated) ∨ ((disobeyDecision = .negated ∧ disobeyOrder = .negated) ∧ notCooperateMeasures = .negated)) ∨ seriousConsequences = .negated)) ∧
      ((article98.expected subjectUnit subjectIndividual violatesThisLaw disobeyDecision disobeyOrder notCooperateMeasures seriousConsequences directlyResponsibleIsPublicOfficial).thirdTrigger = .negated ↔ ((((subjectUnit = .negated ∧ subjectIndividual = .negated) ∨ violatesThisLaw = .negated) ∨ ((disobeyDecision = .negated ∧ disobeyOrder = .negated) ∧ notCooperateMeasures = .negated)) ∨ directlyResponsibleIsPublicOfficial = .negated))) := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp [article98, factStatus_or_established_iff, factStatus_and_established_iff, factStatus_or_negated_iff, factStatus_and_negated_iff]


@[legal_model] def article99 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.EmergencyResponse.family .revised2024 99 "1"
        "单位或者个人违反本法第八十四条、第八十五条关于个人信息保护规定的，由主管部门依照有关法律规定给予处罚。"
     methods := [.literal]
     conclusion := "单位违反本法第八十四条或者第八十五条关于个人信息保护规定时，触发由主管部门依照有关法律规定给予处罚；个人违反上述规定时，同样触发由主管部门依照有关法律规定给予处罚，两类主体分别门控、互不替代。"
     scopeNote := "只核第99条对单位、对个人由主管部门依照有关法律规定给予处罚两项，依次为第一、第二项结论；单位与个人两类主体、违反第八十四条与违反第八十五条逐项独立入参，任一所指条款的个人信息保护规定被违反时对应主体结论即确立，具体处罚种类与幅度由有关法律规定、不在本结论内。"
     externalFacts := ["主体是否为单位", "主体是否为个人", "是否违反本法第八十四条关于个人信息保护规定", "是否违反本法第八十五条关于个人信息保护规定"] },
   fun subjectUnit subjectIndividual violatesArticle84 violatesArticle85 =>
     ⟨(subjectUnit.and (violatesArticle84.or violatesArticle85)), (subjectIndividual.and (violatesArticle84.or violatesArticle85))⟩⟩

theorem article99_established :
    (article99.expected .established .established .established .established).firstTrigger = .established ∧
      (article99.expected .established .established .established .established).secondTrigger = .established := by
  decide

theorem article99_gates :
    article99.expected .established .negated .established .negated = ⟨.established, .negated⟩ ∧
    article99.expected .negated .established .negated .established = ⟨.negated, .established⟩ ∧
    article99.expected .undetermined .established .negated .undetermined = ⟨.undetermined, .undetermined⟩ ∧
    article99.expected .established .established .negated .negated = ⟨.negated, .negated⟩ ∧
    article99.expected .established .negated .undetermined .negated = ⟨.undetermined, .negated⟩ ∧
    article99.expected .negated .negated .established .established = ⟨.negated, .negated⟩ := by
  decide

theorem article99_characterization (subjectUnit : FactStatus) (subjectIndividual : FactStatus) (violatesArticle84 : FactStatus) (violatesArticle85 : FactStatus) :
    (article99.expected subjectUnit subjectIndividual violatesArticle84 violatesArticle85 = ⟨(subjectUnit.and (violatesArticle84.or violatesArticle85)), (subjectIndividual.and (violatesArticle84.or violatesArticle85))⟩) ∧
    (((article99.expected subjectUnit subjectIndividual violatesArticle84 violatesArticle85).firstTrigger = .established ↔ (subjectUnit = .established ∧ (violatesArticle84 = .established ∨ violatesArticle85 = .established))) ∧
      ((article99.expected subjectUnit subjectIndividual violatesArticle84 violatesArticle85).secondTrigger = .established ↔ (subjectIndividual = .established ∧ (violatesArticle84 = .established ∨ violatesArticle85 = .established)))) ∧
    (((article99.expected subjectUnit subjectIndividual violatesArticle84 violatesArticle85).firstTrigger = .negated ↔ (subjectUnit = .negated ∨ (violatesArticle84 = .negated ∧ violatesArticle85 = .negated))) ∧
      ((article99.expected subjectUnit subjectIndividual violatesArticle84 violatesArticle85).secondTrigger = .negated ↔ (subjectIndividual = .negated ∨ (violatesArticle84 = .negated ∧ violatesArticle85 = .negated)))) := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp [article99, factStatus_or_established_iff, factStatus_and_established_iff, factStatus_or_negated_iff, factStatus_and_negated_iff]


@[legal_model] def article100 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.EmergencyResponse.family .revised2024 100 "1"
        "单位或者个人违反本法规定，导致突发事件发生或者危害扩大，造成人身、财产或者其他损害的，应当依法承担民事责任。"
     methods := [.literal]
     conclusion := "单位违反本法规定，导致突发事件发生或者危害扩大，造成人身、财产或者其他损害时，触发应当依法承担民事责任；个人有上述情形时，同样触发应当依法承担民事责任，两类主体分别门控、互不替代。"
     scopeNote := "只核第100条单位、个人应当依法承担民事责任两项，依次为第一、第二项结论；单位与个人两类主体、导致突发事件发生与危害扩大、人身损害与财产损害与其他损害逐项独立入参，民事责任的具体承担方式与赔偿数额不在本结论内。"
     externalFacts := ["主体是否为单位", "主体是否为个人", "是否违反本法规定", "是否导致突发事件发生", "是否导致危害扩大", "是否造成人身损害", "是否造成财产损害", "是否造成其他损害"] },
   fun subjectUnit subjectIndividual violatesThisLaw causedEmergency expandedHarm personalDamage propertyDamage otherDamage =>
     let harm := ((violatesThisLaw.and (causedEmergency.or expandedHarm)).and ((personalDamage.or propertyDamage).or otherDamage))
     ⟨(subjectUnit.and harm), (subjectIndividual.and harm)⟩⟩

theorem article100_established :
    (article100.expected .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article100.expected .established .established .established .established .established .established .established .established).secondTrigger = .established := by
  decide

theorem article100_gates :
    article100.expected .established .negated .established .established .negated .established .negated .negated = ⟨.established, .negated⟩ ∧
    article100.expected .negated .established .established .negated .established .negated .established .negated = ⟨.negated, .established⟩ ∧
    article100.expected .established .established .negated .established .negated .established .negated .negated = ⟨.negated, .negated⟩ ∧
    article100.expected .established .negated .established .negated .negated .established .negated .negated = ⟨.negated, .negated⟩ ∧
    article100.expected .established .negated .established .established .negated .negated .negated .negated = ⟨.negated, .negated⟩ ∧
    article100.expected .undetermined .established .established .established .negated .negated .undetermined .negated = ⟨.undetermined, .undetermined⟩ ∧
    article100.expected .established .negated .undetermined .established .negated .established .negated .negated = ⟨.undetermined, .negated⟩ ∧
    article100.expected .established .negated .established .established .negated .negated .negated .undetermined = ⟨.undetermined, .negated⟩ := by
  decide

theorem article100_characterization (subjectUnit : FactStatus) (subjectIndividual : FactStatus) (violatesThisLaw : FactStatus) (causedEmergency : FactStatus) (expandedHarm : FactStatus) (personalDamage : FactStatus) (propertyDamage : FactStatus) (otherDamage : FactStatus) :
    (article100.expected subjectUnit subjectIndividual violatesThisLaw causedEmergency expandedHarm personalDamage propertyDamage otherDamage = ⟨(subjectUnit.and ((violatesThisLaw.and (causedEmergency.or expandedHarm)).and ((personalDamage.or propertyDamage).or otherDamage))), (subjectIndividual.and ((violatesThisLaw.and (causedEmergency.or expandedHarm)).and ((personalDamage.or propertyDamage).or otherDamage)))⟩) ∧
    (((article100.expected subjectUnit subjectIndividual violatesThisLaw causedEmergency expandedHarm personalDamage propertyDamage otherDamage).firstTrigger = .established ↔ (subjectUnit = .established ∧ ((violatesThisLaw = .established ∧ (causedEmergency = .established ∨ expandedHarm = .established)) ∧ ((personalDamage = .established ∨ propertyDamage = .established) ∨ otherDamage = .established)))) ∧
      ((article100.expected subjectUnit subjectIndividual violatesThisLaw causedEmergency expandedHarm personalDamage propertyDamage otherDamage).secondTrigger = .established ↔ (subjectIndividual = .established ∧ ((violatesThisLaw = .established ∧ (causedEmergency = .established ∨ expandedHarm = .established)) ∧ ((personalDamage = .established ∨ propertyDamage = .established) ∨ otherDamage = .established))))) ∧
    (((article100.expected subjectUnit subjectIndividual violatesThisLaw causedEmergency expandedHarm personalDamage propertyDamage otherDamage).firstTrigger = .negated ↔ (subjectUnit = .negated ∨ ((violatesThisLaw = .negated ∨ (causedEmergency = .negated ∧ expandedHarm = .negated)) ∨ ((personalDamage = .negated ∧ propertyDamage = .negated) ∧ otherDamage = .negated)))) ∧
      ((article100.expected subjectUnit subjectIndividual violatesThisLaw causedEmergency expandedHarm personalDamage propertyDamage otherDamage).secondTrigger = .negated ↔ (subjectIndividual = .negated ∨ ((violatesThisLaw = .negated ∨ (causedEmergency = .negated ∧ expandedHarm = .negated)) ∨ ((personalDamage = .negated ∧ propertyDamage = .negated) ∧ otherDamage = .negated))))) := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp [article100, factStatus_or_established_iff, factStatus_and_established_iff, factStatus_or_negated_iff, factStatus_and_negated_iff]


@[legal_model] def article101 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.EmergencyResponse.family .revised2024 101 "1"
        "为了使本人或者他人的人身、财产免受正在发生的危险而采取避险措施的，依照《中华人民共和国民法典》、《中华人民共和国刑法》等法律关于紧急避险的规定处理。"
     methods := [.literal]
     conclusion := "为了使本人的人身、财产免受正在发生的危险而采取避险措施时，触发依照民法典、刑法等法律关于紧急避险的规定处理；为了使他人的人身、财产免受正在发生的危险而采取避险措施时，同样触发依照上述规定处理，两种受益对象分别门控、互不替代。"
     scopeNote := "只核第101条为本人避险、为他人避险依照民法典、刑法等法律关于紧急避险的规定处理两项，依次为第一、第二项结论；本人与他人、人身与财产逐项独立入参，紧急避险的成立要件与法律后果由所指法律规定、不在本结论内。"
     externalFacts := ["是否为了使本人免受危险", "是否为了使他人免受危险", "危险是否针对人身", "危险是否针对财产", "危险是否正在发生", "是否采取避险措施"] },
   fun purposeSelf purposeOther personalDanger propertyDanger ongoingDanger tookAvoidanceMeasures =>
     let danger := (((personalDanger.or propertyDanger).and ongoingDanger).and tookAvoidanceMeasures)
     ⟨(purposeSelf.and danger), (purposeOther.and danger)⟩⟩

theorem article101_established :
    (article101.expected .established .established .established .established .established .established).firstTrigger = .established ∧
      (article101.expected .established .established .established .established .established .established).secondTrigger = .established := by
  decide

theorem article101_gates :
    article101.expected .established .negated .established .negated .established .established = ⟨.established, .negated⟩ ∧
    article101.expected .negated .established .negated .established .established .established = ⟨.negated, .established⟩ ∧
    article101.expected .established .established .negated .negated .established .established = ⟨.negated, .negated⟩ ∧
    article101.expected .established .negated .established .negated .negated .established = ⟨.negated, .negated⟩ ∧
    article101.expected .established .negated .established .negated .established .negated = ⟨.negated, .negated⟩ ∧
    article101.expected .undetermined .established .established .negated .undetermined .established = ⟨.undetermined, .undetermined⟩ ∧
    article101.expected .established .negated .undetermined .negated .established .established = ⟨.undetermined, .negated⟩ := by
  decide

theorem article101_characterization (purposeSelf : FactStatus) (purposeOther : FactStatus) (personalDanger : FactStatus) (propertyDanger : FactStatus) (ongoingDanger : FactStatus) (tookAvoidanceMeasures : FactStatus) :
    (article101.expected purposeSelf purposeOther personalDanger propertyDanger ongoingDanger tookAvoidanceMeasures = ⟨(purposeSelf.and (((personalDanger.or propertyDanger).and ongoingDanger).and tookAvoidanceMeasures)), (purposeOther.and (((personalDanger.or propertyDanger).and ongoingDanger).and tookAvoidanceMeasures))⟩) ∧
    (((article101.expected purposeSelf purposeOther personalDanger propertyDanger ongoingDanger tookAvoidanceMeasures).firstTrigger = .established ↔ (purposeSelf = .established ∧ (((personalDanger = .established ∨ propertyDanger = .established) ∧ ongoingDanger = .established) ∧ tookAvoidanceMeasures = .established))) ∧
      ((article101.expected purposeSelf purposeOther personalDanger propertyDanger ongoingDanger tookAvoidanceMeasures).secondTrigger = .established ↔ (purposeOther = .established ∧ (((personalDanger = .established ∨ propertyDanger = .established) ∧ ongoingDanger = .established) ∧ tookAvoidanceMeasures = .established)))) ∧
    (((article101.expected purposeSelf purposeOther personalDanger propertyDanger ongoingDanger tookAvoidanceMeasures).firstTrigger = .negated ↔ (purposeSelf = .negated ∨ (((personalDanger = .negated ∧ propertyDanger = .negated) ∨ ongoingDanger = .negated) ∨ tookAvoidanceMeasures = .negated))) ∧
      ((article101.expected purposeSelf purposeOther personalDanger propertyDanger ongoingDanger tookAvoidanceMeasures).secondTrigger = .negated ↔ (purposeOther = .negated ∨ (((personalDanger = .negated ∧ propertyDanger = .negated) ∨ ongoingDanger = .negated) ∨ tookAvoidanceMeasures = .negated)))) := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp [article101, factStatus_or_established_iff, factStatus_and_established_iff, factStatus_or_negated_iff, factStatus_and_negated_iff]


@[legal_model] def article102 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.EmergencyResponse.family .revised2024 102 "1"
        "违反本法规定，构成违反治安管理行为的，依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "违反本法规定构成违反治安管理行为时，触发依法给予治安管理处罚；违反本法规定构成犯罪时，触发依法追究刑事责任，两项处置分别门控、互不替代。"
     scopeNote := "只核第102条依法给予治安管理处罚、依法追究刑事责任两项，依次为第一、第二项结论；违反本法规定、构成违反治安管理行为、构成犯罪逐项独立入参，治安管理处罚种类、罪名与刑罚不在本结论内。"
     externalFacts := ["是否违反本法规定", "是否构成违反治安管理行为", "是否构成犯罪"] },
   fun violatesThisLaw constitutesPublicSecurityViolation constitutesCrime =>
     ⟨(violatesThisLaw.and constitutesPublicSecurityViolation), (violatesThisLaw.and constitutesCrime)⟩⟩

theorem article102_established :
    (article102.expected .established .established .established).firstTrigger = .established ∧
      (article102.expected .established .established .established).secondTrigger = .established := by
  decide

theorem article102_gates :
    article102.expected .established .established .negated = ⟨.established, .negated⟩ ∧
    article102.expected .established .negated .established = ⟨.negated, .established⟩ ∧
    article102.expected .established .negated .undetermined = ⟨.negated, .undetermined⟩ ∧
    article102.expected .undetermined .established .established = ⟨.undetermined, .undetermined⟩ ∧
    article102.expected .negated .established .established = ⟨.negated, .negated⟩ ∧
    article102.expected .established .undetermined .negated = ⟨.undetermined, .negated⟩ := by
  decide

theorem article102_characterization (violatesThisLaw : FactStatus) (constitutesPublicSecurityViolation : FactStatus) (constitutesCrime : FactStatus) :
    (article102.expected violatesThisLaw constitutesPublicSecurityViolation constitutesCrime = ⟨(violatesThisLaw.and constitutesPublicSecurityViolation), (violatesThisLaw.and constitutesCrime)⟩) ∧
    (((article102.expected violatesThisLaw constitutesPublicSecurityViolation constitutesCrime).firstTrigger = .established ↔ (violatesThisLaw = .established ∧ constitutesPublicSecurityViolation = .established)) ∧
      ((article102.expected violatesThisLaw constitutesPublicSecurityViolation constitutesCrime).secondTrigger = .established ↔ (violatesThisLaw = .established ∧ constitutesCrime = .established))) ∧
    (((article102.expected violatesThisLaw constitutesPublicSecurityViolation constitutesCrime).firstTrigger = .negated ↔ (violatesThisLaw = .negated ∨ constitutesPublicSecurityViolation = .negated)) ∧
      ((article102.expected violatesThisLaw constitutesPublicSecurityViolation constitutesCrime).secondTrigger = .negated ↔ (violatesThisLaw = .negated ∨ constitutesCrime = .negated))) := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp [article102, factStatus_and_established_iff, factStatus_and_negated_iff]

end CnLaw.Semantics.Administrative.EmergencyResponse.PenaltyTriggers
