import CnLaw.Semantics.Economic.CivilAviation.Part2Common

/-!
# 《中华人民共和国民用航空法》第八章民用航空安全保卫（第163–172条）

- 官方法源：《中华人民共和国民用航空法》（2025年12月27日修订，2026年7月1日起施行，`cn_05_024`）。
- 覆盖范围：第八章民用航空安全保卫全部 **10 条**（第163–172条）。
- 建模要点：
  1. 第163–164条：民航主管部门与公安部门安保职责分工（含国家调整职责优先条款）及公安机关机场治安执法；
  2. 第165条：安全检查强制义务（国务院规定免检除外）、**不在场开包检查**（须具备安全风险嫌疑、全程录像、事后书面告知及违禁/危险品依规处置）及三类严禁进入控制区红线；
  3. 第166–170条：安检设备许可与人员国家职业资格、单位安保方案制定与备案、民用机场人财安全保障、控制区人员安全背景审查、机长与机组安保职责；
  4. 第171条：完整明列并映射 **12 项**妨害民用航空运输安全与秩序禁止行为；
  5. 第172条：通用航空安保分类分级管理。
-/

namespace CnLaw.Semantics.Economic.CivilAviation.AviationSecurity

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.TimePeriod CnLaw.LegalModel
open CnLaw.Semantics.Economic.CivilAviation.Part2Common

/-! ## 第163–164条：民航安保管理体制与公安机关职责 -/

/-- 第163条第1–2款：国务院民航主管部门与公安部门分工协作维护民航安保，国家作出职责调整的依照其规定。 -/
@[legal_model] def art163SecurityGovernanceDivision :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 163, "1"⟩, "国务院民用航空主管部门依照本法和有关法律、行政法规的规定负责民用航空安全保卫管理工作，国务院公安部门依照本法和有关法律、行政法规的规定负责民用航空安全保卫管理有关工作，其他有关部门和单位应当密切配合、协调联动，按照职责共同维护民用航空安全和秩序。"⟩
    "国家未作职责调整时按民航主管部门与公安部门法定分工并协同联动履职；国家对安保职责作出调整的，依照国家调整规定执行。"
    "第2款调整规定构成优先覆盖分支。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 163, "2"⟩, "国家对民用航空安全保卫管理职责作出调整的，依照其规定。"⟩ "第2款国家职责调整优先规则。"])
    (externalFacts := ["国家已对安保管理职责作出调整、符合国家调整规定、民航与公安按法定分工履职、其他有关部门单位密切配合。"])
    (fun stateAdjusted followsAdjustedRule statutoryDivisionExecuted interagencyCoordinated =>
      (stateAdjusted.and followsAdjustedRule).or
        (stateAdjusted.not.and (statutoryDivisionExecuted.and interagencyCoordinated)))

/-- 第163条全称充要刻画。 -/
theorem art163_security_governance_iff (adj fAdj div coord : FactStatus) :
    (art163SecurityGovernanceDivision.expected adj fAdj div coord = .established ↔
      (adj = .established ∧ fAdj = .established) ∨
      (adj = .negated ∧ div = .established ∧ coord = .established)) ∧
    (art163SecurityGovernanceDivision.expected adj fAdj div coord = .negated ↔
      (adj = .negated ∨ fAdj = .negated) ∧
      (adj = .established ∨ div = .negated ∨ coord = .negated)) := by
  simp [art163SecurityGovernanceDivision, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff, not_eq_established_iff,
    not_eq_negated_iff]

/-- 第164条：有关公安机关依法维护民用机场内安全秩序，预防、制止和惩治危害民航运输活动的违法犯罪行为。 -/
@[legal_model] def art164AirportPublicSecurityDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 164, "1"⟩, "有关公安机关应当依法维护民用机场内的安全和秩序，预防、制止和惩治危害民用航空运输活动的违法犯罪行为。"⟩
    "有关公安机关须依法维护民用机场内安全秩序，并预防、制止和惩治危害民航运输的违法犯罪。"
    "具体治安处罚与刑事追责衔接第255条。"
    (externalFacts := ["属于有管辖权的有关公安机关、依法维护民用机场安全秩序、依法预防制止惩治危害民航违法犯罪。"])
    (fun isCompetentPolice maintainsOrder preventsStopsPunishes =>
      isCompetentPolice.and (maintainsOrder.and preventsStopsPunishes))

/-- 第164条全称充要刻画。 -/
theorem art164_airport_public_security_iff (p o c : FactStatus) :
    (art164AirportPublicSecurityDuty.expected p o c = .established ↔
      p = .established ∧ o = .established ∧ c = .established) ∧
    (art164AirportPublicSecurityDuty.expected p o c = .negated ↔
      p = .negated ∨ o = .negated ∨ c = .negated) := by
  simp [art164AirportPublicSecurityDuty, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-! ## 第165–166条：安全检查、不在场开包检查、控制区准入与设备人员资质 -/

/-- 第165条安全检查与不在场开包核验输入（显式区分“实际接受过检查”与“完整按规定标准受检”）。 -/
@[legal_model] structure Art165ScreeningFacts where
  stateCouncilExempt : FactStatus
  /-- 是否实际接受过安全检查（包括部分检查或未按完整规定标准完成的检查；`.negated` 仅表示从未接受任何安全检查）。 -/
  actuallyInspected : FactStatus
  /-- 是否按民航主管部门规定程序与标准完整接受安全检查。 -/
  screenedPerStandard : FactStatus
  securityRiskCleared : FactStatus
  isBaggageOrCargo : FactStatus
  isAuthorizedScreeningBody : FactStatus
  hasSecurityRiskSuspicion : FactStatus
  fullProcessVideoRecorded : FactStatus
  writtenNoticeGivenAfter : FactStatus
  prohibitedItemsHandledPerRule : FactStatus

/-- 第165条三输出：
1. `notBarredByArt165Screening`：未触发第165条第3款安检禁入红线（仅排除本条安检禁入本身，不替代登机牌、控制区通行证等其他准入许可）；
2. `barredFromRestrictedArea`：触发第165条第3款不得进入民用机场控制区红线（非免检而未按规定受检，或实际经检查——无论是否完整按标准完成——仍无法排除安全风险嫌疑）；
3. `absenteeOpenBagLawful`：第165条第2款不在场开包检查程序要件齐备。 -/
@[legal_auxiliary "第165条安检禁入红线与不在场开包三输出结构"]
structure Art165ScreeningOutcome where
  notBarredByArt165Screening : FactStatus
  barredFromRestrictedArea : FactStatus
  absenteeOpenBagLawful : FactStatus
  deriving DecidableEq, Repr

/-- 第165条第1–4款：强制安检（国务院规定免检仅免除接受安检义务）、三类禁入控制区情形及不在场开包检查四项硬条件。 -/
@[legal_model] def art165SecurityScreening :
    LegalModel (Art165ScreeningFacts → Art165ScreeningOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 165, "1"⟩, "旅客、行李和货物应当接受安全检查；但是，国务院规定免检的除外。"⟩
    "第1款国务院规定免检仅免除接受安检的义务（故免检且实际未受检时不触发未检禁入）；非免检者未经安检或不按规定接受安检，以及任何对象实际经检查（包括仅接受部分或非标准检查）仍无法排除安全风险嫌疑的，均触发第3款不得进入民用机场控制区红线；法定安检机构对有安全风险嫌疑的行李货物实施不在场开包检查，必须全程录像、事后书面告知并依规处理违禁危险品。"
    "显式分离实际受检事实（`actuallyInspected`）与完整按标准受检事实（`screenedPerStandard`），并取 `actuallyInspected.or screenedPerStandard` 刻画“经检查”前提：免检且从未受检不触发禁入；即使具有免检资格，只要实际接受部分或完整检查且无法排除安全风险嫌疑，仍触发第3款禁入红线；第一输出 `notBarredByArt165Screening` 仅排除本条安检禁入，不构成登机或控制区通行许可。不在场开包检查仅适用于行李和货物，不适用于人身。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 165, "2"⟩, "公共航空运输企业、运输机场运营人设立的民用航空安全检查机构对于存在安全风险嫌疑的行李和货物，可以在旅客、托运人或者其代理人不在场的情况下实施开包检查。不在场开包检查应当全程录像并在检查后书面告知，检查中发现的违禁物品和危险物品按照规定程序处理。"⟩ "第2款不在场开包检查条件与程序。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 165, "3"⟩, "未经安全检查、不按照规定接受安全检查、经检查无法排除安全风险嫌疑的旅客、行李和货物不得进入民用机场控制区。"⟩ "第3款三类不得进入控制区红线。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 165, "4"⟩, "民用航空安全检查程序、标准由国务院民用航空主管部门制定。"⟩ "第4款安检程序标准制定权。"])
    (externalFacts := ["国务院规定免检、实际接受过检查、完整按规定标准接受安检、经检查已排除安全风险嫌疑、属于行李或货物、系法定安检机构、存在安全风险嫌疑、全程录像、检查后书面告知、违禁危险品依规处置。"])
    (fun f =>
      let unscreenedBar := f.stateCouncilExempt.not.and f.screenedPerStandard.not
      let wasInspected := f.actuallyInspected.or f.screenedPerStandard
      let inspectedUnresolvedRiskBar := wasInspected.and f.securityRiskCleared.not
      let barred := unscreenedBar.or inspectedUnresolvedRiskBar
      let notBarred := barred.not
      let absenteeOk :=
        f.isBaggageOrCargo.and
          (f.isAuthorizedScreeningBody.and
            (f.hasSecurityRiskSuspicion.and
              (f.fullProcessVideoRecorded.and
                (f.writtenNoticeGivenAfter.and f.prohibitedItemsHandledPerRule))))
      ⟨notBarred, barred, absenteeOk⟩)

/-- 第165条全称充要刻画（分离免检未检、部分检查未排险与按标准受检未排险，并保留三态未决边界）。 -/
theorem art165_security_screening_iff (f : Art165ScreeningFacts) :
    ((art165SecurityScreening.expected f).notBarredByArt165Screening = .established ↔
      (f.stateCouncilExempt = .established ∨ f.screenedPerStandard = .established) ∧
      ((f.actuallyInspected = .negated ∧ f.screenedPerStandard = .negated) ∨
       f.securityRiskCleared = .established)) ∧
    ((art165SecurityScreening.expected f).notBarredByArt165Screening = .negated ↔
      (f.stateCouncilExempt = .negated ∧ f.screenedPerStandard = .negated) ∨
      ((f.actuallyInspected = .established ∨ f.screenedPerStandard = .established) ∧
       f.securityRiskCleared = .negated)) ∧
    ((art165SecurityScreening.expected f).barredFromRestrictedArea = .established ↔
      (f.stateCouncilExempt = .negated ∧ f.screenedPerStandard = .negated) ∨
      ((f.actuallyInspected = .established ∨ f.screenedPerStandard = .established) ∧
       f.securityRiskCleared = .negated)) ∧
    ((art165SecurityScreening.expected f).barredFromRestrictedArea = .negated ↔
      (f.stateCouncilExempt = .established ∨ f.screenedPerStandard = .established) ∧
      ((f.actuallyInspected = .negated ∧ f.screenedPerStandard = .negated) ∨
       f.securityRiskCleared = .established)) ∧
    ((art165SecurityScreening.expected f).absenteeOpenBagLawful = .established ↔
      f.isBaggageOrCargo = .established ∧ f.isAuthorizedScreeningBody = .established ∧
      f.hasSecurityRiskSuspicion = .established ∧ f.fullProcessVideoRecorded = .established ∧
      f.writtenNoticeGivenAfter = .established ∧ f.prohibitedItemsHandledPerRule = .established) ∧
    ((art165SecurityScreening.expected f).absenteeOpenBagLawful = .negated ↔
      f.isBaggageOrCargo = .negated ∨ f.isAuthorizedScreeningBody = .negated ∨
      f.hasSecurityRiskSuspicion = .negated ∨ f.fullProcessVideoRecorded = .negated ∨
      f.writtenNoticeGivenAfter = .negated ∨ f.prohibitedItemsHandledPerRule = .negated) := by
  simp [art165SecurityScreening, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff, not_eq_established_iff,
    not_eq_negated_iff]

/-- 第165条免检未检、部分检查未排险、按标准已查未排险与合规已排险边界区分见证：
1. 免检且从未接受检查：不触发第3款禁入红线（`barredFromRestrictedArea = .negated`）；
2. 免检但实际接受部分检查（未按完整标准完成）且仍未排除安全风险嫌疑：仍触发第3款禁入红线（`barredFromRestrictedArea = .established`）；
3. 已按标准受检且无法排除安全风险嫌疑：普通旅客与免检对象均触发第3款禁入红线；
4. 普通旅客按标准受检且已排除风险：不触发禁入红线（仅排除本条安检禁入，不构成通行许可）；
5. 非免检未按标准受检（含未检或仅部分检查）：触发禁入红线；
6. 未决边界：免检未按标准但实际是否受检未知且未排险，或已部分检查而排险未决，均保持 `.undetermined`。 -/
theorem art165_exempt_vs_inspected_risk_witness :
    let mkF (ex insp sc cl : FactStatus) : Art165ScreeningFacts :=
      ⟨ex, insp, sc, cl, .negated, .negated, .negated, .negated, .negated, .negated⟩
    -- 1. 免检未检
    (art165SecurityScreening.expected (mkF .established .negated .negated .undetermined)).barredFromRestrictedArea = .negated ∧
    (art165SecurityScreening.expected (mkF .established .negated .negated .undetermined)).notBarredByArt165Screening = .established ∧
    (art165SecurityScreening.expected (mkF .established .negated .negated .negated)).barredFromRestrictedArea = .negated ∧
    -- 2. 免检但接受部分检查（非标准）且未排险：必须禁入
    (art165SecurityScreening.expected (mkF .established .established .negated .negated)).barredFromRestrictedArea = .established ∧
    (art165SecurityScreening.expected (mkF .established .established .negated .negated)).notBarredByArt165Screening = .negated ∧
    -- 3. 按标准已查未排险（普通与免检均禁入）
    (art165SecurityScreening.expected (mkF .negated .established .established .negated)).barredFromRestrictedArea = .established ∧
    (art165SecurityScreening.expected (mkF .established .established .established .negated)).barredFromRestrictedArea = .established ∧
    (art165SecurityScreening.expected (mkF .established .established .established .negated)).notBarredByArt165Screening = .negated ∧
    -- 4. 合规已排险
    (art165SecurityScreening.expected (mkF .negated .established .established .established)).barredFromRestrictedArea = .negated ∧
    (art165SecurityScreening.expected (mkF .negated .established .established .established)).notBarredByArt165Screening = .established ∧
    -- 5. 非免检未检或仅部分检查（不按照规定接受安检）
    (art165SecurityScreening.expected (mkF .negated .negated .negated .undetermined)).barredFromRestrictedArea = .established ∧
    (art165SecurityScreening.expected (mkF .negated .established .negated .established)).barredFromRestrictedArea = .established ∧
    -- 6. 三态未决边界
    (art165SecurityScreening.expected (mkF .undetermined .negated .negated .undetermined)).barredFromRestrictedArea = .undetermined ∧
    (art165SecurityScreening.expected (mkF .established .undetermined .negated .negated)).barredFromRestrictedArea = .undetermined ∧
    (art165SecurityScreening.expected (mkF .established .established .negated .undetermined)).barredFromRestrictedArea = .undetermined := by
  decide

/-- 第166条第1–2款：安检仪器设备须经民航主管部门许可；安检人员须取得国家职业资格证书。 -/
@[legal_model] def art166EquipmentAndInspectorQualification :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 166, "1"⟩, "民用航空安全检查应当使用经国务院民用航空主管部门许可的安全检查仪器设备。"⟩
    "安检仪器设备须获民航主管部门许可，且安检人员须取得国家职业资格证书，两项均合格方符合第166条资质要求。"
    "分别输出设备合规、人员合规与双项均合规。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 166, "2"⟩, "民用航空安全检查人员应当取得国家职业资格证书。"⟩ "第2款安检人员国家职业资格证书。"])
    (externalFacts := ["安检仪器设备经国务院民航主管部门许可、安检人员取得国家职业资格证书。"])
    (fun equipmentLicensed inspectorCertified =>
      (equipmentLicensed, inspectorCertified, equipmentLicensed.and inspectorCertified))

/-- 第166条全称充要刻画。 -/
theorem art166_equipment_inspector_iff (e i : FactStatus) :
    ((art166EquipmentAndInspectorQualification.expected e i).1 = .established ↔ e = .established) ∧
    ((art166EquipmentAndInspectorQualification.expected e i).1 = .negated ↔ e = .negated) ∧
    ((art166EquipmentAndInspectorQualification.expected e i).2.1 = .established ↔ i = .established) ∧
    ((art166EquipmentAndInspectorQualification.expected e i).2.1 = .negated ↔ i = .negated) ∧
    ((art166EquipmentAndInspectorQualification.expected e i).2.2 = .established ↔
      e = .established ∧ i = .established) ∧
    ((art166EquipmentAndInspectorQualification.expected e i).2.2 = .negated ↔
      e = .negated ∨ i = .negated) := by
  simp [art166EquipmentAndInspectorQualification, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-! ## 第167–170条：安保方案备案、机场防护、背景审查与机组安保 -/

/-- 第167条：公共航空运输企业、运输机场运营人、空中交通管制单位等制定单位安保方案并报民航主管部门备案。 -/
@[legal_model] def art167SecurityProgramFiling :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 167, "1"⟩, "公共航空运输企业、运输机场运营人、民用航空空中交通管制单位等应当按照国家民用航空安全保卫方案，制定本单位的安全保卫方案并报国务院民用航空主管部门备案。"⟩
    "负有安保方案义务的单位须按照国家安保方案制定本单位方案并向国务院民航主管部门备案。"
    "未制定并备案衔接第250条行政处罚。"
    (externalFacts := ["属于须制定安保方案的单位、按国家安保方案制定本单位方案、已报国务院民航主管部门备案。"])
    (fun isObligatedUnit formulatedPerNational filedWithCaac =>
      isObligatedUnit.and (formulatedPerNational.and filedWithCaac))

/-- 第167条全称充要刻画。 -/
theorem art167_security_program_filing_iff (u p f : FactStatus) :
    (art167SecurityProgramFiling.expected u p f = .established ↔
      u = .established ∧ p = .established ∧ f = .established) ∧
    (art167SecurityProgramFiling.expected u p f = .negated ↔
      u = .negated ∨ p = .negated ∨ f = .negated) := by
  simp [art167SecurityProgramFiling, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第168条：民用机场运营人按照国务院民航主管部门规定采取措施保障机场内人员和财产安全。 -/
@[legal_model] def art168AirportSafetyMeasures :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 168, "1"⟩, "民用机场运营人应当按照国务院民用航空主管部门的规定，采取措施保障机场内人员和财产的安全。"⟩
    "民用机场运营人须按民航主管部门规定采取保障机场内人员与财产安全的有效措施。"
    "覆盖运输机场及通用机场运营人。"
    (externalFacts := ["属于民用机场运营人、符合民航主管部门规定、已采取保障人员和财产安全措施。"])
    (fun isAirportOperator followsCaacRules safeguardsPersonsAndProperty =>
      isAirportOperator.and (followsCaacRules.and safeguardsPersonsAndProperty))

/-- 第168条全称充要刻画。 -/
theorem art168_airport_safety_measures_iff (a r s : FactStatus) :
    (art168AirportSafetyMeasures.expected a r s = .established ↔
      a = .established ∧ r = .established ∧ s = .established) ∧
    (art168AirportSafetyMeasures.expected a r s = .negated ↔
      a = .negated ∨ r = .negated ∨ s = .negated) := by
  simp [art168AirportSafetyMeasures, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第169条明列须接受安全背景审查的三类人员。 -/
@[legal_model, legal_non_action] inductive Art169BackgroundCheckCategory where
  | aviationPersonnel
  | aviationSecurityPersonnel
  | otherRestrictedAreaAccessPersonnel
  deriving DecidableEq, Repr

/-- 第169条背景审查对象清单。 -/
@[legal_model] def art169BackgroundCheckCategories :
    LegalModel (List Art169BackgroundCheckCategory) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 169, "1"⟩, "航空人员、民用航空安全保卫人员以及其他需要进入民用机场控制区的相关人员应当依法接受安全背景审查。"⟩
    "航空人员、民航安保人员以及其他需要进入民用机场控制区的相关人员均须依法接受安全背景审查。"
    "任一类别人员未经依法审查均不合规。"
    [.aviationPersonnel, .aviationSecurityPersonnel, .otherRestrictedAreaAccessPersonnel]

/-- 第169条人员类别词项映射。 -/
@[legal_model] def art169BackgroundCheckCategoryTerms :
    LegalModel.EnumerationMapping art169BackgroundCheckCategories :=
  art169BackgroundCheckCategories.mapAtoms [
    ("航空人员", .aviationPersonnel),
    ("民用航空安全保卫人员", .aviationSecurityPersonnel),
    ("其他需要进入民用机场控制区的相关人员", .otherRestrictedAreaAccessPersonnel)
  ]

/-- 第169条：三类人员依法接受并通过安全背景审查。 -/
@[legal_model] def art169BackgroundCheckCompliance :
    LegalModel ((Art169BackgroundCheckCategory → FactStatus) → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    art169BackgroundCheckCategories.reading.source
    "属于第169条三类对象之一的人员须依法接受安全背景审查且满足审查要求。"
    "审查具体标准依国家有关安全背景审查规范核定。"
    (externalFacts := ["三类人员身份逐项核定状态、已依法接受安全背景审查、审查结果合格。"])
    (fun categoryMatch underwentLawfulCheck checkCleared =>
      (anyStatus (art169BackgroundCheckCategories.expected.map categoryMatch)).and
        (underwentLawfulCheck.and checkCleared))

/-- 第169条全称充要刻画。 -/
theorem art169_background_check_iff (c : Art169BackgroundCheckCategory → FactStatus) (u ok : FactStatus) :
    (art169BackgroundCheckCompliance.expected c u ok = .established ↔
      (∃ k ∈ art169BackgroundCheckCategories.expected, c k = .established) ∧
      u = .established ∧ ok = .established) ∧
    (art169BackgroundCheckCompliance.expected c u ok = .negated ↔
      (∀ k ∈ art169BackgroundCheckCategories.expected, c k = .negated) ∨
      u = .negated ∨ ok = .negated) := by
  simp [art169BackgroundCheckCompliance, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    anyStatus_eq_established_iff, anyStatus_eq_negated_iff]

/-- 第170条：机长和机组其他人员严格履行安保职责，维护航空器内秩序，保护航空器及所载人员财产安全。 -/
@[legal_model] def art170CrewSecurityDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 170, "1"⟩, "机长和机组其他人员，应当严格履行安全保卫职责，维护民用航空器内秩序，保护民用航空器及其所载人员、财产的安全。"⟩
    "机长及机组其他人员须同时履行安保职责、维护客舱/机内秩序并保护航空器及其所载人员财产安全。"
    "不替代第50条等机长特别处置权条款。"
    (externalFacts := ["属于机长或机组其他人员、严格履行安保职责、维护机内秩序、保护航空器及所载人员财产安全。"])
    (fun isCrewMember fulfillsSecurityDuty maintainsCabinOrder protectsAircraftPersonsProperty =>
      isCrewMember.and (fulfillsSecurityDuty.and (maintainsCabinOrder.and protectsAircraftPersonsProperty)))

/-- 第170条全称充要刻画。 -/
theorem art170_crew_security_duty_iff (c d o p : FactStatus) :
    (art170CrewSecurityDuty.expected c d o p = .established ↔
      c = .established ∧ d = .established ∧ o = .established ∧ p = .established) ∧
    (art170CrewSecurityDuty.expected c d o p = .negated ↔
      c = .negated ∨ d = .negated ∨ o = .negated ∨ p = .negated) := by
  simp [art170CrewSecurityDuty, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-! ## 第171–172条：十二项禁止妨害民航安全秩序行为与通用航空安保分类分级管理 -/

/-- 第171条明列的十二项禁止实施的妨害民用航空运输安全和秩序的行为。 -/
@[legal_model, legal_non_action] inductive Art171ProhibitedAct where
  | theftDamageEmergencyDoorOrCockpitIntrusion
  | sabotageIctOrAtcFacilities
  | forcibleOccupationOfSeatBinCounterChannelOrGate
  | obstructOrInciteObstructionOfCrewOrScreeners
  | insultOrAssaultCrewOrGroundStaff
  | unlawfulBoardingRetentionInterceptionOrBrawl
  | fireSmokingEcigOrUnauthorizedElectronics
  | breachAirportPerimeterFenceOrDamageProtection
  | enterRestrictedAreaWithoutOrWithForgedPass
  | spreadRumorThreatOrFakeHazardousMaterial
  | carryCheckProhibitedItemsOrConcealDangerousGoods
  | otherActsProhibitedByLawOrAdminRegulation
  deriving DecidableEq, Repr

/-- 第171条十二项禁止行为清单。 -/
@[legal_model] def art171ProhibitedActs : LegalModel (List Art171ProhibitedAct) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 171, "1"⟩, "禁止实施下列妨害民用航空运输安全和秩序的行为："⟩
    "实施第171条所列十二项妨害民航安全秩序行为之一的，即构成法定禁止行为。"
    "第12项为法律、行政法规兜底条款；情节严重者衔接第252条乘机限制及第255条治安/刑事责任。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 171, "1.1"⟩, "（一）盗窃、故意损坏、擅自移动民用航空器设备或者机场内其他民用航空设施设备，擅自开启民用航空器应急舱门，或者违规进入民用航空器驾驶舱；"⟩ "第一项。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 171, "1.2"⟩, "（二）破坏用于民用航空用途的信息和通信技术系统或者用于空中交通管制的设施设备；"⟩ "第二项。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 171, "1.3"⟩, "（三）强占民用航空器内座位、行李架，堵塞、强占值机柜台、安检通道或者登机口；"⟩ "第三项。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 171, "1.4"⟩, "（四）妨碍或者煽动他人妨碍机组人员、安检员履行职责；"⟩ "第四项。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 171, "1.5"⟩, "（五）辱骂、殴打机组人员、地面工作人员；"⟩ "第五项。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 171, "1.6"⟩, "（六）非法进入、滞留、拦截民用航空器，或者在民用航空器内打架斗殴、寻衅滋事；"⟩ "第六项。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 171, "1.7"⟩, "（七）在民用航空器内使用火种、吸烟（包括电子烟），或者违反规定使用可能影响民用航空安全的电子设备；"⟩ "第七项。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 171, "1.8"⟩, "（八）非法进入民用机场防护围栏、损毁安全防护设施；"⟩ "第八项。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 171, "1.9"⟩, "（九）无机场控制区通行证或者冒用、伪造、变造机场控制区通行证进入民用机场控制区；"⟩ "第九项。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 171, "1.10"⟩, "（十）以散布关于民用航空安全的谣言，扬言实施放火、爆炸等危险行为，或者投放虚假的爆炸性、毒害性、放射性、腐蚀性物质或者传染病病原体等危险物质等方式，扰乱民用航空运行秩序；"⟩ "第十项。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 171, "1.11"⟩, "（十一）违反规定随身携带、托运禁止、限制运输的物品乘坐民用航空器，或者在普通货物、邮件中夹带危险物品；"⟩ "第十一项。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 171, "1.12"⟩, "（十二）法律、行政法规禁止的其他行为。"⟩ "第十二项。"])
    [.theftDamageEmergencyDoorOrCockpitIntrusion,
     .sabotageIctOrAtcFacilities,
     .forcibleOccupationOfSeatBinCounterChannelOrGate,
     .obstructOrInciteObstructionOfCrewOrScreeners,
     .insultOrAssaultCrewOrGroundStaff,
     .unlawfulBoardingRetentionInterceptionOrBrawl,
     .fireSmokingEcigOrUnauthorizedElectronics,
     .breachAirportPerimeterFenceOrDamageProtection,
     .enterRestrictedAreaWithoutOrWithForgedPass,
     .spreadRumorThreatOrFakeHazardousMaterial,
     .carryCheckProhibitedItemsOrConcealDangerousGoods,
     .otherActsProhibitedByLawOrAdminRegulation]

/-- 第171条十二项禁止行为词项映射。 -/
@[legal_model] def art171ProhibitedActTerms :
    LegalModel.EnumerationMapping art171ProhibitedActs :=
  art171ProhibitedActs.mapAtoms [
    ("盗窃、故意损坏、擅自移动民用航空器设备或者机场内其他民用航空设施设备，擅自开启民用航空器应急舱门，或者违规进入民用航空器驾驶舱", .theftDamageEmergencyDoorOrCockpitIntrusion),
    ("破坏用于民用航空用途的信息和通信技术系统或者用于空中交通管制的设施设备", .sabotageIctOrAtcFacilities),
    ("强占民用航空器内座位、行李架，堵塞、强占值机柜台、安检通道或者登机口", .forcibleOccupationOfSeatBinCounterChannelOrGate),
    ("妨碍或者煽动他人妨碍机组人员、安检员履行职责", .obstructOrInciteObstructionOfCrewOrScreeners),
    ("辱骂、殴打机组人员、地面工作人员", .insultOrAssaultCrewOrGroundStaff),
    ("非法进入、滞留、拦截民用航空器，或者在民用航空器内打架斗殴、寻衅滋事", .unlawfulBoardingRetentionInterceptionOrBrawl),
    ("在民用航空器内使用火种、吸烟（包括电子烟），或者违反规定使用可能影响民用航空安全的电子设备", .fireSmokingEcigOrUnauthorizedElectronics),
    ("非法进入民用机场防护围栏、损毁安全防护设施", .breachAirportPerimeterFenceOrDamageProtection),
    ("无机场控制区通行证或者冒用、伪造、变造机场控制区通行证进入民用机场控制区", .enterRestrictedAreaWithoutOrWithForgedPass),
    ("以散布关于民用航空安全的谣言，扬言实施放火、爆炸等危险行为，或者投放虚假的爆炸性、毒害性、放射性、腐蚀性物质或者传染病病原体等危险物质等方式，扰乱民用航空运行秩序", .spreadRumorThreatOrFakeHazardousMaterial),
    ("违反规定随身携带、托运禁止、限制运输的物品乘坐民用航空器，或者在普通货物、邮件中夹带危险物品", .carryCheckProhibitedItemsOrConcealDangerousGoods),
    ("法律、行政法规禁止的其他行为", .otherActsProhibitedByLawOrAdminRegulation)
  ]

/-- 第171条：任一明列禁止行为成立即构成妨害民用航空运输安全和秩序的禁止行为。 -/
@[legal_model] def art171ProhibitedConductEval :
    LegalModel ((Art171ProhibitedAct → FactStatus) → FactStatus) :=
  LegalModel.literal
    art171ProhibitedActs.reading.source
    "十二项禁止行为中任一项成立即构成第171条违法妨害行为；全部十二项均否定方排除本条违法。"
    "三态析取保留任一未查明项的未决状态。"
    (externalFacts := ["十二项明列妨害行为的逐项事实核定状态。"])
    (fun actPresent => anyStatus (art171ProhibitedActs.expected.map actPresent))

/-- 第171条全称充要刻画。 -/
theorem art171_prohibited_conduct_iff (actPresent : Art171ProhibitedAct → FactStatus) :
    (art171ProhibitedConductEval.expected actPresent = .established ↔
      ∃ a ∈ art171ProhibitedActs.expected, actPresent a = .established) ∧
    (art171ProhibitedConductEval.expected actPresent = .negated ↔
      ∀ a ∈ art171ProhibitedActs.expected, actPresent a = .negated) := by
  simp [art171ProhibitedConductEval, anyStatus_eq_established_iff, anyStatus_eq_negated_iff]

/-- 第172条：通用航空活动安保按活动类型在机构、方案、措施等方面实施分类分级管理。 -/
@[legal_model] def art172GeneralAviationSecurityGrading :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 172, "1"⟩, "通用航空活动安全保卫工作应当根据通用航空活动类型，在安全保卫机构、方案、措施等方面实施分类分级管理。具体办法由国务院民用航空主管部门制定。"⟩
    "通用航空活动安保工作须依据民航主管部门制定的分类分级办法，匹配对应活动类型的安保机构、方案与措施。"
    "具体分类分级标准待配套部门规章进一步细化。"
    (externalFacts := ["属于通用航空活动、安保机构符合分类分级要求、安保方案符合要求、安保措施符合要求。"])
    (fun isGaActivity orgCompliant programCompliant measuresCompliant =>
      isGaActivity.and (orgCompliant.and (programCompliant.and measuresCompliant)))

/-- 第172条全称充要刻画。 -/
theorem art172_ga_security_grading_iff (g o p m : FactStatus) :
    (art172GeneralAviationSecurityGrading.expected g o p m = .established ↔
      g = .established ∧ o = .established ∧ p = .established ∧ m = .established) ∧
    (art172GeneralAviationSecurityGrading.expected g o p m = .negated ↔
      g = .negated ∨ o = .negated ∨ p = .negated ∨ m = .negated) := by
  simp [art172GeneralAviationSecurityGrading, FactStatus.and_eq_established_iff, and_eq_negated_iff]

end CnLaw.Semantics.Economic.CivilAviation.AviationSecurity
