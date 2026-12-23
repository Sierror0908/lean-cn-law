import CnLaw.Semantics.Administrative.MaritimeTraffic.Common

/-!
# 《中华人民共和国海上交通安全法》第八章（监督管理）

覆盖《中华人民共和国海上交通安全法》（`cn_04_005`，2021年4月29日修订，2021年9月1日起施行）
第88至94条全部7条实质规则：海事监督检查权与港口国/沿岸国检查及执法着装亮证、五类监督检查方式与涉嫌瞒报谎报危险货物开箱查验通报、
减少影响正常作业与航行中船舶禁止拦截原则及法定但书、港口安全威胁/不适航不适拖/超载强制减载费用负担与事故欠费禁离港、
外国籍船舶威胁安全责令离开与紧追权、社会举报核实处理及违他法通报移送。
-/

namespace CnLaw.Semantics.Administrative.MaritimeTrafficSafetyDisjoint.SupervisionManagement

open CnLaw CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.Administrative.MaritimeTrafficSafetyDisjoint

/-! ## 第88条：海事监督检查、港口国/沿岸国检查、着装亮证及配合不得拒阻 -/

/-- 第88条：一般监督检查、外国籍船港口国/沿岸国检查、执法程序与相对人配合要件。 -/
@[legal_model] structure Art88Facts where
  activityInPrcJurisdictionalWaters : FactStatus
  isForeignFlagVessel : FactStatus
  inUniformWithRankInsigniaAndLawEnforcementId : FactStatus
  subjectRefusesOrObstructsLawfulInspection : FactStatus
  deriving DecidableEq, Repr

/-- 第88条四输出：`(具备管辖海域海事监督检查权, 具备外国籍船港口国/沿岸国监督检查权, 执法人员着装亮证程序合规, 相对人违反禁止拒绝阻碍监督检查禁令)`。 -/
@[legal_model] structure Art88Outcome where
  generalSupervisionAuthorized : FactStatus
  portOrCoastalStateControlAuthorized : FactStatus
  officerProcedureCompliant : FactStatus
  refusalOrObstructionBreach : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art88MaritimeSupervisionFramework : LegalModel (Art88Facts → Art88Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 88) "1"
      "海事管理机构对在中华人民共和国管辖海域内从事航行、停泊、作业以及其他与海上交通安全相关的活动，依法实施监督检查。")
    "第88条确立管辖海域海事监督检查权与外国籍船港口国/沿岸国监督检查权，要求执法人员着装、佩戴职衔标志并出示执法证件，相对人应当配合且不得拒绝、阻碍依法实施的监督检查。"
    "拒绝、阻碍监督检查或在接受监督检查时弄虚作假之法律责任见第113条。"
    (supporting := [
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 88) "2"
        "海事管理机构依照中华人民共和国法律、行政法规以及中华人民共和国缔结或者参加的国际条约对外国籍船舶实施港口国、沿岸国监督检查。") "第88条第2款港口国与沿岸国监督检查。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 88) "3"
        "海事管理机构工作人员执行公务时，应当按照规定着装，佩戴职衔标志，出示执法证件，并自觉接受监督。") "第88条第3款着装佩戴标志出示执法证件。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 88) "4"
        "海事管理机构依法履行监督检查职责，有关单位、个人应当予以配合，不得拒绝、阻碍依法实施的监督检查。") "第88条第4款配合与不得拒绝阻碍义务。"
    ])
    (fun f =>
      ⟨f.activityInPrcJurisdictionalWaters,
       f.activityInPrcJurisdictionalWaters.and f.isForeignFlagVessel,
       f.inUniformWithRankInsigniaAndLawEnforcementId,
       f.activityInPrcJurisdictionalWaters.and f.subjectRefusesOrObstructsLawfulInspection⟩)
    (externalFacts := ["活动是否位于管辖海域、是否属外国籍船、执法着装亮证及相对人拒绝阻碍事实"])

theorem art88_supervision_framework_full_spec (f : Art88Facts) :
    ((art88MaritimeSupervisionFramework.expected f).generalSupervisionAuthorized = .established ↔
      f.activityInPrcJurisdictionalWaters = .established) ∧
    ((art88MaritimeSupervisionFramework.expected f).generalSupervisionAuthorized = .negated ↔
      f.activityInPrcJurisdictionalWaters = .negated) ∧
    ((art88MaritimeSupervisionFramework.expected f).portOrCoastalStateControlAuthorized = .established ↔
      f.activityInPrcJurisdictionalWaters = .established ∧ f.isForeignFlagVessel = .established) ∧
    ((art88MaritimeSupervisionFramework.expected f).portOrCoastalStateControlAuthorized = .negated ↔
      f.activityInPrcJurisdictionalWaters = .negated ∨ f.isForeignFlagVessel = .negated) ∧
    ((art88MaritimeSupervisionFramework.expected f).officerProcedureCompliant = .established ↔
      f.inUniformWithRankInsigniaAndLawEnforcementId = .established) ∧
    ((art88MaritimeSupervisionFramework.expected f).officerProcedureCompliant = .negated ↔
      f.inUniformWithRankInsigniaAndLawEnforcementId = .negated) ∧
    ((art88MaritimeSupervisionFramework.expected f).refusalOrObstructionBreach = .established ↔
      f.activityInPrcJurisdictionalWaters = .established ∧ f.subjectRefusesOrObstructsLawfulInspection = .established) ∧
    ((art88MaritimeSupervisionFramework.expected f).refusalOrObstructionBreach = .negated ↔
      f.activityInPrcJurisdictionalWaters = .negated ∨ f.subjectRefusesOrObstructsLawfulInspection = .negated) := by
  simp [art88MaritimeSupervisionFramework, LegalModel.literal, fs_and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第89条：五类法定监督检查方式与涉嫌瞒报谎报危险货物开箱查验 -/

/-- 第89条第1款明列的五类海事监督检查方式。 -/
@[legal_model, legal_non_action] inductive InspectionMethod where
  | boardingInspection
  | certificateVerification
  | onsiteInspection
  | personnelInquiry
  | electronicMonitoring
  deriving DecidableEq, Repr

@[legal_model] def art89InspectionMethods : LegalModel (List InspectionMethod) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 89) "1"
      "海事管理机构实施监督检查可以采取登船检查、查验证书、现场检查、询问有关人员、电子监控等方式。")
    "第89条第1款列举登船检查、查验证书、现场检查、询问有关人员与电子监控五种监督检查方式。"
    "对涉嫌瞒报谎报危险货物的船舶可采取开箱查验（第2款）。"
    [.boardingInspection, .certificateVerification, .onsiteInspection, .personnelInquiry, .electronicMonitoring]

@[legal_model] def art89InspectionMethodTerms : LegalModel.EnumerationMapping art89InspectionMethods :=
  art89InspectionMethods.mapAtoms [
    ("登船检查", .boardingInspection),
    ("查验证书", .certificateVerification),
    ("现场检查", .onsiteInspection),
    ("询问有关人员", .personnelInquiry),
    ("电子监控", .electronicMonitoring)
  ]

/-- 第89条：涉嫌瞒报谎报危险货物开箱查验授权、通报及港口协助要件。 -/
@[legal_model] structure Art89Facts where
  vesselCarriesDangerousGoods : FactStatus
  suspectedConcealmentOrMisdeclaration : FactStatus
  notifiedRelevantDepartments : FactStatus
  portOperatorAndPartiesAssisted : FactStatus
  deriving DecidableEq, Repr

/-- 第89条双输出：`(有权实施开箱查验, 开箱查验后通报有关部门与港口经营人协助全面履行)`。 -/
@[legal_model] structure Art89Outcome where
  containerUnpackingAuthorized : FactStatus
  unpackingNoticeAndAssistanceCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art89ContainerUnpackingCheck : LegalModel (Art89Facts → Art89Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 89) "2"
      "载运危险货物的船舶涉嫌存在瞒报、谎报危险货物等情况的，海事管理机构可以采取开箱查验等方式进行检查。海事管理机构应当将开箱查验情况通报有关部门。港口经营人和有关单位、个人应当予以协助。")
    "载运危险货物船舶涉嫌瞒报谎报危险货物等情形的，海事管理机构有权采取开箱查验，并须将查验情况通报有关部门，港口经营人及有关单位个人应当协助。"
    "一般监督检查五种法定方式见第1款枚举模型 `art89InspectionMethods`。"
    (supporting := [.related art89InspectionMethods.reading.source "第89条第1款五种常规监督检查方式。"])
    (fun f =>
      let auth := f.vesselCarriesDangerousGoods.and f.suspectedConcealmentOrMisdeclaration
      ⟨auth, auth.not.or (f.notifiedRelevantDepartments.and f.portOperatorAndPartiesAssisted)⟩)
    (externalFacts := ["船舶载运危险货物事实、涉嫌瞒报谎报事实、开箱查验通报与港口经营人协助事实"])

theorem art89_container_unpacking_full_spec (f : Art89Facts) :
    ((art89ContainerUnpackingCheck.expected f).containerUnpackingAuthorized = .established ↔
      f.vesselCarriesDangerousGoods = .established ∧ f.suspectedConcealmentOrMisdeclaration = .established) ∧
    ((art89ContainerUnpackingCheck.expected f).containerUnpackingAuthorized = .negated ↔
      f.vesselCarriesDangerousGoods = .negated ∨ f.suspectedConcealmentOrMisdeclaration = .negated) ∧
    ((art89ContainerUnpackingCheck.expected f).unpackingNoticeAndAssistanceCompliant = .established ↔
      (f.vesselCarriesDangerousGoods = .negated ∨ f.suspectedConcealmentOrMisdeclaration = .negated) ∨
      (f.notifiedRelevantDepartments = .established ∧ f.portOperatorAndPartiesAssisted = .established)) ∧
    ((art89ContainerUnpackingCheck.expected f).unpackingNoticeAndAssistanceCompliant = .negated ↔
      (f.vesselCarriesDangerousGoods = .established ∧ f.suspectedConcealmentOrMisdeclaration = .established) ∧
      (f.notifiedRelevantDepartments = .negated ∨ f.portOperatorAndPartiesAssisted = .negated)) := by
  simp [art89ContainerUnpackingCheck, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第90条：避免减少影响正常作业与原则禁止拦截在航船舶检查（含双但书） -/

/-- 第90条：海事检查最小干扰义务与拦截正在航行中船舶的合法性要件。 -/
@[legal_model] structure Art90Facts where
  avoidsOrReducesImpactOnNormalOps : FactStatus
  vesselCurrentlyUnderway : FactStatus
  otherwiseProvidedByLawOrAdminReg : FactStatus
  notInspectingImmediatelyMayCauseSeriousConsequences : FactStatus
  deriving DecidableEq, Repr

/-- 第90条双输出：`(监督检查减少干扰义务合规, 依法有权拦截正在航行中的船舶检查)`。 -/
@[legal_model] structure Art90Outcome where
  minimalDisruptionCompliant : FactStatus
  underwayInterceptionPermitted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art90UnderwayInterceptionRule : LegalModel (Art90Facts → Art90Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 90) "2"
      "除法律、行政法规另有规定或者不立即实施监督检查可能造成严重后果外，不得拦截正在航行中的船舶进行检查。")
    "第90条要求海事检查避免减少对正常作业的影响，且对正在航行中的船舶原则禁止拦截检查，仅在法律行政法规另有规定或不立即检查可能造成严重后果时方可拦截。"
    "两项但书均否定而强行拦截在航船舶检查即属违法拦截。"
    (supporting := [.related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 90) "1"
      "海事管理机构对船舶、海上设施实施监督检查时，应当避免、减少对其正常作业的影响。")
      "第90条第1款避免减少对正常作业影响原则。"])
    (fun f =>
      ⟨f.avoidsOrReducesImpactOnNormalOps,
       f.vesselCurrentlyUnderway.not.or
         (f.otherwiseProvidedByLawOrAdminReg.or f.notInspectingImmediatelyMayCauseSeriousConsequences)⟩)
    (externalFacts := ["是否减少对正常作业影响、船舶是否在航、法律法规另有规定及不立即检查的严重后果风险"])

theorem art90_underway_interception_full_spec (f : Art90Facts) :
    ((art90UnderwayInterceptionRule.expected f).minimalDisruptionCompliant = .established ↔
      f.avoidsOrReducesImpactOnNormalOps = .established) ∧
    ((art90UnderwayInterceptionRule.expected f).minimalDisruptionCompliant = .negated ↔
      f.avoidsOrReducesImpactOnNormalOps = .negated) ∧
    ((art90UnderwayInterceptionRule.expected f).underwayInterceptionPermitted = .established ↔
      f.vesselCurrentlyUnderway = .negated ∨
      f.otherwiseProvidedByLawOrAdminReg = .established ∨
      f.notInspectingImmediatelyMayCauseSeriousConsequences = .established) ∧
    ((art90UnderwayInterceptionRule.expected f).underwayInterceptionPermitted = .negated ↔
      f.vesselCurrentlyUnderway = .established ∧
      f.otherwiseProvidedByLawOrAdminReg = .negated ∧
      f.notInspectingImmediatelyMayCauseSeriousConsequences = .negated) := by
  simp [art90UnderwayInterceptionRule, LegalModel.literal, fs_or_eq_established_iff,
    fs_or_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第91条：港口安全威胁驱逐、不适航/缺证停航禁进出港、超载强制减载费用承担及事故欠费禁离港 -/

/-- 第91条：三款行政强制与安全监管措施触发要件。 -/
@[legal_model] structure Art91Facts where
  threatensPortSafety : FactStatus
  unseaworthyOrUntowable : FactStatus
  crewOrStaffLackValidCerts : FactStatus
  otherSeriousSafetyOrPollutionHazard : FactStatus
  vesselOverloaded : FactStatus
  accidentOrPollutionOccurred : FactStatus
  unpaidStatutoryTaxesOrLateFees : FactStatus
  providedSecurity : FactStatus
  failedOtherStatutoryObligations : FactStatus
  deriving DecidableEq, Repr

/-- 第91条四输出：`(须责令改正/限操作/禁进港/驱逐出港, 须禁进出港/暂扣证书/责令停航改航停业, 可依法强制减载且费用由船方承担, 须责令改正并可禁止离港)`。 -/
@[legal_model] structure Art91Outcome where
  portThreatEnforcementRequired : FactStatus
  unseaworthyHazardEnforcementRequired : FactStatus
  compulsoryLighteningAtOwnerExpense : FactStatus
  accidentObligationDetentionAuthorized : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art91SupervisionEnforcementMeasures : LegalModel (Art91Facts → Art91Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 91) "1"
      "船舶、海上设施对港口安全具有威胁的，海事管理机构应当责令立即或者限期改正、限制操作，责令驶往指定地点、禁止进港或者将其驱逐出港。")
    "第91条三款分别规定对港口安全具威胁时的责改驱逐、不适航/缺证/重大安全环保隐患时的禁进出港暂扣证书停航及超载强制减载（费用由船方承担），以及发生海上交通或污染事故后未结清税费滞纳金且未提供担保或未履行其他法定义务时的责改与禁离港。"
    "注意第3款中“已提供担保”可阻却单纯因未结清税费滞纳金触发的禁离港，但若另存在“未履行其他法定义务”仍可触发禁离港。"
    (supporting := [
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 91) "2"
        "船舶、海上设施处于不适航或者不适拖状态，船员、海上设施上的相关人员未持有有效的法定证书、文书，或者存在其他严重危害海上交通安全、污染海洋环境的隐患的，海事管理机构应当根据情况禁止有关船舶、海上设施进出港，暂扣有关证书、文书或者责令其停航、改航、驶往指定地点或者停止作业。船舶超载的，海事管理机构可以依法对船舶进行强制减载。因强制减载发生的费用由违法船舶所有人、经营人或者管理人承担。")
        "第91条第2款不适航/缺证/隐患监管及超载强制减载费用承担。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 91) "3"
        "船舶、海上设施发生海上交通事故、污染事故，未结清国家规定的税费、滞纳金且未提供担保或者未履行其他法定义务的，海事管理机构应当责令改正，并可以禁止其离港。")
        "第91条第3款事故后未结清税费未担保或未履其他法定义务禁离港。"
    ])
    (fun f =>
      let para2 := fsOr3 f.unseaworthyOrUntowable f.crewOrStaffLackValidCerts f.otherSeriousSafetyOrPollutionHazard
      let unpaidNoSec := f.unpaidStatutoryTaxesOrLateFees.and f.providedSecurity.not
      let para3 := f.accidentOrPollutionOccurred.and (unpaidNoSec.or f.failedOtherStatutoryObligations)
      ⟨f.threatensPortSafety, para2, f.vesselOverloaded, para3⟩)
    (externalFacts := ["港口安全威胁、不适航/缺证/严重隐患、超载、事故与税费担保及其他法定义务履行事实"])

theorem art91_enforcement_measures_full_spec (f : Art91Facts) :
    ((art91SupervisionEnforcementMeasures.expected f).portThreatEnforcementRequired = .established ↔
      f.threatensPortSafety = .established) ∧
    ((art91SupervisionEnforcementMeasures.expected f).portThreatEnforcementRequired = .negated ↔
      f.threatensPortSafety = .negated) ∧
    ((art91SupervisionEnforcementMeasures.expected f).unseaworthyHazardEnforcementRequired = .established ↔
      f.unseaworthyOrUntowable = .established ∨
      f.crewOrStaffLackValidCerts = .established ∨
      f.otherSeriousSafetyOrPollutionHazard = .established) ∧
    ((art91SupervisionEnforcementMeasures.expected f).unseaworthyHazardEnforcementRequired = .negated ↔
      f.unseaworthyOrUntowable = .negated ∧
      f.crewOrStaffLackValidCerts = .negated ∧
      f.otherSeriousSafetyOrPollutionHazard = .negated) ∧
    ((art91SupervisionEnforcementMeasures.expected f).compulsoryLighteningAtOwnerExpense = .established ↔
      f.vesselOverloaded = .established) ∧
    ((art91SupervisionEnforcementMeasures.expected f).compulsoryLighteningAtOwnerExpense = .negated ↔
      f.vesselOverloaded = .negated) ∧
    ((art91SupervisionEnforcementMeasures.expected f).accidentObligationDetentionAuthorized = .established ↔
      f.accidentOrPollutionOccurred = .established ∧
      ((f.unpaidStatutoryTaxesOrLateFees = .established ∧ f.providedSecurity = .negated) ∨
       f.failedOtherStatutoryObligations = .established)) ∧
    ((art91SupervisionEnforcementMeasures.expected f).accidentObligationDetentionAuthorized = .negated ↔
      f.accidentOrPollutionOccurred = .negated ∨
      ((f.unpaidStatutoryTaxesOrLateFees = .negated ∨ f.providedSecurity = .established) ∧
       f.failedOtherStatutoryObligations = .negated)) := by
  simp [art91SupervisionEnforcementMeasures, LegalModel.literal, fsOr3_est, fsOr3_neg,
    fs_and_eq_established_iff, fs_and_eq_negated_iff, fs_or_eq_established_iff,
    fs_or_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第92条：外国籍船舶威胁内水领海安全责令离开与依法行使紧追权 -/

/-- 第92条：外国籍船舶责令离开与行使紧追权法定要件。 -/
@[legal_model] structure Art92Facts where
  isForeignFlagVessel : FactStatus
  mayThreatenInternalOrTerritorialSeaSafety : FactStatus
  violatedPrcTrafficSafetyOrPollutionLaw : FactStatus
  deriving DecidableEq, Repr

/-- 第92条双输出：`(海事管理机构有权责令其离开, 海事管理机构可以依法行使紧追权)`。 -/
@[legal_model] structure Art92Outcome where
  orderToLeaveAuthorized : FactStatus
  hotPursuitAuthorized : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art92ForeignVesselExpulsionAndHotPursuit : LegalModel (Art92Facts → Art92Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 92) "1"
      "外国籍船舶可能威胁中华人民共和国内水、领海安全的，海事管理机构有权责令其离开。")
    "外国籍船舶可能威胁我国内水、领海安全时海事管理机构有权责令离开；违反我国海上交通安全或防治船舶污染法律法规的，海事管理机构可依法行使紧追权。"
    "外国籍军用船舶和公务船舶另受第120条特别规定约束。"
    (supporting := [.related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 92) "2"
      "外国籍船舶违反中华人民共和国海上交通安全或者防治船舶污染的法律、行政法规的，海事管理机构可以依法行使紧追权。")
      "第92条第2款紧追权。"])
    (fun f =>
      ⟨f.isForeignFlagVessel.and f.mayThreatenInternalOrTerritorialSeaSafety,
       f.isForeignFlagVessel.and f.violatedPrcTrafficSafetyOrPollutionLaw⟩)
    (externalFacts := ["船舶国籍、是否可能威胁内水领海安全及是否违反海上交通安全或防污法律法规"])

theorem art92_expulsion_hot_pursuit_full_spec (f : Art92Facts) :
    ((art92ForeignVesselExpulsionAndHotPursuit.expected f).orderToLeaveAuthorized = .established ↔
      f.isForeignFlagVessel = .established ∧ f.mayThreatenInternalOrTerritorialSeaSafety = .established) ∧
    ((art92ForeignVesselExpulsionAndHotPursuit.expected f).orderToLeaveAuthorized = .negated ↔
      f.isForeignFlagVessel = .negated ∨ f.mayThreatenInternalOrTerritorialSeaSafety = .negated) ∧
    ((art92ForeignVesselExpulsionAndHotPursuit.expected f).hotPursuitAuthorized = .established ↔
      f.isForeignFlagVessel = .established ∧ f.violatedPrcTrafficSafetyOrPollutionLaw = .established) ∧
    ((art92ForeignVesselExpulsionAndHotPursuit.expected f).hotPursuitAuthorized = .negated ↔
      f.isForeignFlagVessel = .negated ∨ f.violatedPrcTrafficSafetyOrPollutionLaw = .negated) := by
  simp [art92ForeignVesselExpulsionAndHotPursuit, LegalModel.literal, fs_and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第93条：社会举报权与海事管理机构及时核实处理义务 -/

/-- 第93条：举报妨碍海上交通安全行为及接报后及时核实处理要件。 -/
@[legal_model] structure Art93Facts where
  reportConcernsTrafficSafetyHindrance : FactStatus
  msaReceivedReport : FactStatus
  msaTimelyVerifiedAndHandled : FactStatus
  deriving DecidableEq, Repr

/-- 第93条双输出：`(享有向海事管理机构举报权, 接报后及时核实处理履职合规)`。 -/
@[legal_model] structure Art93Outcome where
  reportingRightValid : FactStatus
  msaHandlingDutyCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art93PublicReporting : LegalModel (Art93Facts → Art93Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 93) "1"
      "任何单位、个人有权向海事管理机构举报妨碍海上交通安全的行为。海事管理机构接到举报后，应当及时进行核实、处理。")
    "任何单位和个人均有权举报妨碍海上交通安全的行为，海事管理机构接报后应当及时核实处理。"
    "接报未及时核实处理即构成履职瑕疵。"
    (fun f =>
      ⟨f.reportConcernsTrafficSafetyHindrance,
       (f.reportConcernsTrafficSafetyHindrance.and f.msaReceivedReport).not.or f.msaTimelyVerifiedAndHandled⟩)
    (externalFacts := ["举报事项是否涉及妨碍海上交通安全、海事接报事实及及时核实处理事实"])

theorem art93_public_reporting_full_spec (f : Art93Facts) :
    ((art93PublicReporting.expected f).reportingRightValid = .established ↔
      f.reportConcernsTrafficSafetyHindrance = .established) ∧
    ((art93PublicReporting.expected f).reportingRightValid = .negated ↔
      f.reportConcernsTrafficSafetyHindrance = .negated) ∧
    ((art93PublicReporting.expected f).msaHandlingDutyCompliant = .established ↔
      (f.reportConcernsTrafficSafetyHindrance = .negated ∨ f.msaReceivedReport = .negated) ∨
      f.msaTimelyVerifiedAndHandled = .established) ∧
    ((art93PublicReporting.expected f).msaHandlingDutyCompliant = .negated ↔
      (f.reportConcernsTrafficSafetyHindrance = .established ∧ f.msaReceivedReport = .established) ∧
      f.msaTimelyVerifiedAndHandled = .negated) := by
  simp [art93PublicReporting, LegalModel.literal, fs_and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, fs_or_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第94条：监督检查发现违反其他法律法规之及时通报或移送 -/

/-- 第94条：海事监督检查中发现违反其他法律法规行为的通报或移送义务要件。 -/
@[legal_model] structure Art94Facts where
  foundViolationOfOtherLawsOrAdminRegs : FactStatus
  timelyNotifiedOrTransferredToCompetentDept : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art94InterAgencyTransferDuty : LegalModel (Art94Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 94) "1"
      "海事管理机构在监督检查中，发现船舶、海上设施有违反其他法律、行政法规行为的，应当依法及时通报或者移送有关主管部门处理。")
    "海事管理机构在监督检查中发现违反其他法律、行政法规行为的，应当依法及时通报或者移送有关主管部门处理。"
    "未发现其他违法行为时不触发通报移送违约。"
    (fun f => f.foundViolationOfOtherLawsOrAdminRegs.not.or f.timelyNotifiedOrTransferredToCompetentDept)
    (externalFacts := ["是否发现违反其他法律行政法规行为及是否依法及时通报或移送"])

theorem art94_interagency_transfer_full_spec (f : Art94Facts) :
    (art94InterAgencyTransferDuty.expected f = .established ↔
      f.foundViolationOfOtherLawsOrAdminRegs = .negated ∨
      f.timelyNotifiedOrTransferredToCompetentDept = .established) ∧
    (art94InterAgencyTransferDuty.expected f = .negated ↔
      f.foundViolationOfOtherLawsOrAdminRegs = .established ∧
      f.timelyNotifiedOrTransferredToCompetentDept = .negated) := by
  simp [art94InterAgencyTransferDuty, LegalModel.literal, fs_or_eq_established_iff,
    fs_or_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

end CnLaw.Semantics.Administrative.MaritimeTrafficSafetyDisjoint.SupervisionManagement
