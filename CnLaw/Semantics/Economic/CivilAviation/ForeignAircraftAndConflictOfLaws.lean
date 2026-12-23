import CnLaw.Semantics.Economic.CivilAviation.Part2Common

/-!
# 《中华人民共和国民用航空法》第十一章对外国民用航空器的特别规定与第十二章涉外关系的法律适用（第201–219条）

- 官方法源：《中华人民共和国民用航空法》（2025年12月27日修订，2026年7月1日起施行，`cn_05_024`）。
- 覆盖范围：第十一章（第201–213条）与第十二章（第214–219条）全部 **19 条**。
- 建模要点：
  1. 第201–213条：外国民用航空器在境内活动的特别法优先与兜底适用、领空入出飞降授权及强令指定机场降落（擅自飞入出或有合理检查根据）、入领空第三人保险/担保凭证与拒入权、定期与不定期国际运输双轨审批及安保备案、中文运输总条件与中文投诉机构、**国内两点间航权（国内载运权/Cabotage）绝对禁止**、班期计划批准与变更报告、指定国际机场起降、第78条文件查验、**≥ ICAO 最低标准**的外国适航/机组证照承认、无线电合规、搜救与事故调查参与；
  2. 第214–219条：涉外冲突规范完整体系——所有权与抵押权（国籍登记国法）、优先权（法院地法）、运输合同（意思自治优先且受强制法除外、无选择适用最密切联系国法）、第三人损害（侵权行为地法、公海上空适用法院地法）与**同国籍航空器碰撞（无论何地碰撞均适用国籍登记国法）**，以及第219条主权/安全/发展利益与社会公共利益保留红线。
-/

namespace CnLaw.Semantics.Economic.CivilAviation.ForeignAircraftAndConflictOfLaws

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.TimePeriod CnLaw.LegalModel
open CnLaw.Semantics.Economic.CivilAviation.Part2Common

/-! ## 第201–213条：对外国民用航空器的特别规定 -/

/-- 第201条：外国民用航空器在境内从事民航活动优先适用第十一章，本章没有规定的适用本法其他有关规定。 -/
@[legal_model] def art201ForeignAircraftLawSelection :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 201, "1"⟩, "外国民用航空器在中华人民共和国境内从事民用航空活动，适用本章规定；本章没有规定的，适用本法其他有关规定。"⟩
    "外国民用航空器在境内活动时，第十一章有特别规定的优先适用第十一章，无规定的补充适用本法其他条款。"
    "第一输出为适用第十一章特别规定，第二输出为补充适用本法其他有关规定。"
    (externalFacts := ["外国民用航空器在中华人民共和国境内从事民航活动、第十一章有明确规定、本法其他章节有有关规定。"])
    (fun foreignInPrc chapterElevenProvides otherProvisionsExist =>
      (foreignInPrc.and chapterElevenProvides,
       foreignInPrc.and (chapterElevenProvides.not.and otherProvisionsExist)))

/-- 第201条全称充要刻画。 -/
theorem art201_foreign_law_selection_iff (f c11 oth : FactStatus) :
    ((art201ForeignAircraftLawSelection.expected f c11 oth).1 = .established ↔
      f = .established ∧ c11 = .established) ∧
    ((art201ForeignAircraftLawSelection.expected f c11 oth).1 = .negated ↔
      f = .negated ∨ c11 = .negated) ∧
    ((art201ForeignAircraftLawSelection.expected f c11 oth).2 = .established ↔
      f = .established ∧ c11 = .negated ∧ oth = .established) ∧
    ((art201ForeignAircraftLawSelection.expected f c11 oth).2 = .negated ↔
      f = .negated ∨ c11 = .established ∨ oth = .negated) := by
  simp [art201ForeignAircraftLawSelection, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-- 第202条第1–2款：外国民用航空器入出领空及境内飞降须凭双边协定协议或民航主管部门批准接受；擅自飞入出或虽合法但有合理检查根据的，有关机关有权令其在指定机场降落。 -/
@[legal_model] def art202AirspaceEntryAndForcedLanding :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 202, "1"⟩, "外国民用航空器根据其国籍登记国政府与中华人民共和国政府签订的协定、协议的规定，或者经国务院民用航空主管部门批准或者接受，方可飞入、飞出中华人民共和国领空和在中华人民共和国境内飞行、降落。"⟩
    "具备双边政府协定协议依据或经民航主管部门批准接受之一方为合法飞入出；不符合前款擅自飞入出，或虽符合但有合理根据需检查的，有关机关均有权令其指定机场降落。"
    "第一输出为入出飞降合法，第二输出为有关机关有权令其指定机场降落。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 202, "2"⟩, "对于不符合前款规定，擅自飞入、飞出中华人民共和国领空的外国民用航空器，中华人民共和国有关机关有权采取必要措施，令其在指定的机场降落；对于虽然符合前款规定，但是有合理的根据认为需要对其进行检查的，有关机关有权令其在指定的机场降落。"⟩ "第2款强制指定机场降落两类情形。"])
    (externalFacts := ["符合两国政府协定协议、经国务院民航主管部门批准或接受、有合理根据认为需要对其进行检查。"])
    (fun perBilateralAgreement approvedOrAcceptedByCaac reasonableGroundForInspection =>
      let authorized := perBilateralAgreement.or approvedOrAcceptedByCaac
      let mayOrderLanding := authorized.not.or reasonableGroundForInspection
      (authorized, mayOrderLanding))

/-- 第202条全称充要刻画。 -/
theorem art202_airspace_entry_forced_landing_iff (b a r : FactStatus) :
    ((art202AirspaceEntryAndForcedLanding.expected b a r).1 = .established ↔
      b = .established ∨ a = .established) ∧
    ((art202AirspaceEntryAndForcedLanding.expected b a r).1 = .negated ↔
      b = .negated ∧ a = .negated) ∧
    ((art202AirspaceEntryAndForcedLanding.expected b a r).2 = .established ↔
      (b = .negated ∧ a = .negated) ∨ r = .established) ∧
    ((art202AirspaceEntryAndForcedLanding.expected b a r).2 = .negated ↔
      (b = .established ∨ a = .established) ∧ r = .negated) := by
  simp [art202AirspaceEntryAndForcedLanding, or_eq_established_iff, FactStatus.or_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-- 第203条：外国民用航空器飞入我国领空须提供第三人责任险或财务担保凭证，未提供的民航主管部门有权拒绝飞入。 -/
@[legal_model] def art203ForeignInsuranceCertificate :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 203, "1"⟩, "外国民用航空器飞入中华人民共和国领空，其运营人应当提供有关证明书，证明其已经投保第三人责任险或者已经取得相应的财务担保；其运营人未提供有关证明书的，国务院民用航空主管部门有权拒绝其飞入中华人民共和国领空。"⟩
    "外国航空器入领空须由运营人提供第三人责任险或财务担保凭证；未提供凭证时民航主管部门有权拒绝其飞入。"
    "第一输出为满足入领空凭证要求，第二输出为民航主管部门有权拒绝飞入。"
    (externalFacts := ["外国民用航空器拟飞入我国领空、运营人已提供第三人责任险或财务担保有关证明书。"])
    (fun enteringPrcAirspace providedSecurityCert =>
      (enteringPrcAirspace.and providedSecurityCert,
       enteringPrcAirspace.and providedSecurityCert.not))

/-- 第203条全称充要刻画。 -/
theorem art203_foreign_insurance_cert_iff (e c : FactStatus) :
    ((art203ForeignInsuranceCertificate.expected e c).1 = .established ↔
      e = .established ∧ c = .established) ∧
    ((art203ForeignInsuranceCertificate.expected e c).1 = .negated ↔
      e = .negated ∨ c = .negated) ∧
    ((art203ForeignInsuranceCertificate.expected e c).2 = .established ↔
      e = .established ∧ c = .negated) ∧
    ((art203ForeignInsuranceCertificate.expected e c).2 = .negated ↔
      e = .negated ∨ c = .established) := by
  simp [art203ForeignInsuranceCertificate, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-- 第204条外国航空器运营人国际运输双轨许可与安保备案输入。 -/
@[legal_model] structure Art204ForeignTrafficRightsFacts where
  isScheduledInternational : FactStatus
  bilateralOpenTrafficRights : FactStatus
  homeGovDesignated : FactStatus
  caacRoutePermit : FactStatus
  caacOperatingPermit : FactStatus
  homeGovApprovedNonScheduled : FactStatus
  caacApprovedNonScheduled : FactStatus
  securityProgramFiledWithCaac : FactStatus

/-- 第204条三输出：定期国际航班经营合法、不定期国际运输经营合法、安保方案备案合规。 -/
@[legal_auxiliary "第204条外国航司国际运输三输出"]
structure Art204ForeignTrafficRightsOutcome where
  scheduledTransportAuthorized : FactStatus
  nonScheduledTransportAuthorized : FactStatus
  securityProgramCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第204条第1–3款：开放航权协定、定期航班须本国指定+民航航线许可+运行许可、不定期须本国批准+民航批准、制定安保方案报民航备案。 -/
@[legal_model] def art204ForeignInternationalOperations :
    LegalModel (Art204ForeignTrafficRightsFacts → Art204ForeignTrafficRightsOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 204, "2"⟩, "外国民用航空器运营人经其本国政府指定，并取得国务院民用航空主管部门颁发的航线经营许可和运行许可，方可经营中华人民共和国政府与该外国政府签订的协定、协议规定的国际航班运输；外国民用航空器运营人经其本国政府批准，并获得国务院民用航空主管部门批准，方可经营中华人民共和国境内一地和境外一地之间的不定期航空运输。"⟩
    "外国运营人经营定期国际航班须具协定开放航权、本国政府指定及民航主管部门颁发的航线经营许可与运行许可；经营不定期运输须经本国政府批准及民航主管部门批准；并均须依法制定安保方案报民航主管部门备案。"
    "国内两点间运输另由第206条绝对禁止。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 204, "1"⟩, "中华人民共和国政府根据与外国政府签订的协定、协议开放航权，允许该外国的民用航空器运营人经营相关国际航班运输。"⟩ "第1款双边协定开放航权。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 204, "3"⟩, "外国民用航空器运营人应当依照中华人民共和国政府与该外国政府签订的协定、协议以及中华人民共和国法律、行政法规的规定，制定相应的安全保卫方案，报国务院民用航空主管部门备案。"⟩ "第3款安保方案备案。"])
    (externalFacts := ["是否定期国际航班、双边协定开放航权、本国政府指定、航线经营许可、运行许可、本国批准不定期、民航批准不定期、安保方案报民航备案。"])
    (fun f =>
      let sched := f.isScheduledInternational.and
        (f.bilateralOpenTrafficRights.and
          (f.homeGovDesignated.and (f.caacRoutePermit.and f.caacOperatingPermit)))
      let nonSched := f.isScheduledInternational.not.and
        (f.homeGovApprovedNonScheduled.and f.caacApprovedNonScheduled)
      ⟨sched, nonSched, f.securityProgramFiledWithCaac⟩)

/-- 第204条全称充要刻画。 -/
theorem art204_foreign_international_ops_iff (f : Art204ForeignTrafficRightsFacts) :
    ((art204ForeignInternationalOperations.expected f).scheduledTransportAuthorized = .established ↔
      f.isScheduledInternational = .established ∧ f.bilateralOpenTrafficRights = .established ∧
      f.homeGovDesignated = .established ∧ f.caacRoutePermit = .established ∧
      f.caacOperatingPermit = .established) ∧
    ((art204ForeignInternationalOperations.expected f).scheduledTransportAuthorized = .negated ↔
      f.isScheduledInternational = .negated ∨ f.bilateralOpenTrafficRights = .negated ∨
      f.homeGovDesignated = .negated ∨ f.caacRoutePermit = .negated ∨
      f.caacOperatingPermit = .negated) ∧
    ((art204ForeignInternationalOperations.expected f).nonScheduledTransportAuthorized = .established ↔
      f.isScheduledInternational = .negated ∧ f.homeGovApprovedNonScheduled = .established ∧
      f.caacApprovedNonScheduled = .established) ∧
    ((art204ForeignInternationalOperations.expected f).nonScheduledTransportAuthorized = .negated ↔
      f.isScheduledInternational = .established ∨ f.homeGovApprovedNonScheduled = .negated ∨
      f.caacApprovedNonScheduled = .negated) ∧
    ((art204ForeignInternationalOperations.expected f).securityProgramCompliant = .established ↔
      f.securityProgramFiledWithCaac = .established) ∧
    ((art204ForeignInternationalOperations.expected f).securityProgramCompliant = .negated ↔
      f.securityProgramFiledWithCaac = .negated) := by
  simp [art204ForeignInternationalOperations, FactStatus.and_eq_established_iff,
    and_eq_negated_iff, not_eq_established_iff, not_eq_negated_iff]

/-- 第205条：外国运营人制定运输总条件等格式条款须公布中文版本，并设具备中文能力的专门机构或指定专人受理投诉。 -/
@[legal_model] def art205ForeignChineseConditionsAndComplaints :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 205, "1"⟩, "外国民用航空器运营人制定运输总条件等格式条款的，应当公布中文版本，并设立具备中文能力的专门机构或者指定专人负责受理投诉。"⟩
    "外国运营人制定运输总条件等格式条款时，须同时公布中文版本，并设立中文专门机构或指定具备中文能力的专人受理投诉。"
    "专门机构与指定专人二者择一满足即可。"
    (externalFacts := ["外国运营人制定运输总条件等格式条款、已公布中文版本、设立中文专门投诉机构、指定具备中文能力专人。"])
    (fun adoptsStandardTerms publishedChinese hasChineseComplaintUnit hasDesignatedChinesePerson =>
      adoptsStandardTerms.and
        (publishedChinese.and (hasChineseComplaintUnit.or hasDesignatedChinesePerson)))

/-- 第205条全称充要刻画。 -/
theorem art205_foreign_chinese_conditions_iff (a p u d : FactStatus) :
    (art205ForeignChineseConditionsAndComplaints.expected a p u d = .established ↔
      a = .established ∧ p = .established ∧ (u = .established ∨ d = .established)) ∧
    (art205ForeignChineseConditionsAndComplaints.expected a p u d = .negated ↔
      a = .negated ∨ p = .negated ∨ (u = .negated ∧ d = .negated)) := by
  simp [art205ForeignChineseConditionsAndComplaints, FactStatus.and_eq_established_iff,
    and_eq_negated_iff, or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 第206条两输出：仅判定本条国内载运权禁令是否触发及其未触发状态，
不表示已获得第204条国际航班/不定期运输许可或其他实质经营资格。 -/
@[legal_auxiliary "第206条国内载运权禁令适用性两输出"]
structure Art206CabotageOutcome where
  prohibitedByArt206 : FactStatus
  notBarredByArt206 : FactStatus
  deriving DecidableEq, Repr

/-- 第206条：外国民用航空器运营人不得经营中华人民共和国境内两点之间的航空运输（绝对禁止国内载运权）。 -/
@[legal_model] def art206CabotageProhibition :
    LegalModel (FactStatus → FactStatus → Art206CabotageOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 206, "1"⟩, "外国民用航空器运营人，不得经营中华人民共和国境内两点之间的航空运输。"⟩
    "外国民用航空器运营人从事我国境内两点间航空运输触犯第206条国内载运权禁令（无豁免但书）；未触发本条禁令仅排除本条本身之禁止，不构成经营许可或实际经营授权。"
    "第一输出 `prohibitedByArt206` 为是否触犯第206条国内载运权禁令；第二输出 `notBarredByArt206` 仅表示未触发第206条禁令，绝不表示已取得第204条国际运输许可或其他经营资格（外国运营人国际航班经营资格另由 `art204ForeignInternationalOperations` 独立核验）。"
    (externalFacts := ["属于外国民用航空器运营人、拟经营我国境内两点之间的航空运输。"])
    (fun isForeignOperator isDomesticPointToPoint =>
      let prohibited := isForeignOperator.and isDomesticPointToPoint
      ⟨prohibited, prohibited.not⟩)

/-- 第206条全称充要刻画（严格限定第二输出仅表示未触发本条禁令，保留三态未决边界）。 -/
theorem art206_cabotage_prohibition_iff (f d : FactStatus) :
    ((art206CabotageProhibition.expected f d).prohibitedByArt206 = .established ↔
      f = .established ∧ d = .established) ∧
    ((art206CabotageProhibition.expected f d).prohibitedByArt206 = .negated ↔
      f = .negated ∨ d = .negated) ∧
    ((art206CabotageProhibition.expected f d).notBarredByArt206 = .established ↔
      f = .negated ∨ d = .negated) ∧
    ((art206CabotageProhibition.expected f d).notBarredByArt206 = .negated ↔
      f = .established ∧ d = .established) := by
  simp [art206CabotageProhibition, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-- 第206条与第204条边界区分见证：
1. 外国运营人定期国际航班在航权、指定、航线经营许可齐备但缺少运行许可时，第204条定期国际航班许可由 `.established` 翻转为 `.negated`，
   而第206条仅表明未触发国内载运权禁令（`prohibitedByArt206 = .negated`、`notBarredByArt206 = .established`），不输出“允许经营”；
2. 外国运营人经营境内两点间运输仍触犯第206条禁令（`prohibitedByArt206 = .established`、`notBarredByArt206 = .negated`）；
3. 是否境内两点未查明时两输出均保持 `.undetermined`，严格区分事实未决与明确否定。 -/
theorem art206_not_barred_distinct_from_art204_permit :
    let withOpPermit : Art204ForeignTrafficRightsFacts :=
      ⟨.established, .established, .established, .established, .established,
        .negated, .negated, .established⟩
    let withoutOpPermit : Art204ForeignTrafficRightsFacts :=
      ⟨.established, .established, .established, .established, .negated,
        .negated, .negated, .established⟩
    (art204ForeignInternationalOperations.expected withOpPermit).scheduledTransportAuthorized = .established ∧
    (art204ForeignInternationalOperations.expected withoutOpPermit).scheduledTransportAuthorized = .negated ∧
    art206CabotageProhibition.expected .established .negated = ⟨.negated, .established⟩ ∧
    art206CabotageProhibition.expected .established .established = ⟨.established, .negated⟩ ∧
    art206CabotageProhibition.expected .established .undetermined = ⟨.undetermined, .undetermined⟩ := by
  decide

/-- 第207条第1–2款：按批准班期时刻或飞行计划飞行；变更须获批准；因故变更/取消须及时报告；擅自变更可责令改正并采取必要措施。 -/
@[legal_model] def art207FlightPlanComplianceAndRemedies :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 207, "1"⟩, "外国民用航空器应当按照国务院民用航空主管部门批准的班期时刻或者飞行计划飞行；变更班期时刻或者飞行计划的，其运营人应当获得国务院民用航空主管部门的批准；因故变更或者取消飞行的，其运营人应当及时报告国务院民用航空主管部门。"⟩
    "外国航空器未变更时须按批准计划飞行，变更须获批准，因故变更/取消须及时报告；未经批准擅自变更的，民航及其他主管机关有权责令改正并采取必要措施。"
    "第一输出为合规运行，第二输出为触发责令改正及必要措施执法权。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 207, "2"⟩, "外国民用航空器未经批准擅自变更班期时刻或者飞行计划的，国务院民用航空主管部门和其他主管机关有权责令改正，并采取必要措施。"⟩ "第2款擅自变更行政处置权。"])
    (externalFacts := ["遵循原批准班期时刻/飞行计划、发生变更、变更获民航主管部门批准、因故变更或取消、及时报告民航主管部门。"])
    (fun followsApproved changed changeApproved changedOrCancelledForCause timelyReported =>
      let planOk := (changed.not.and followsApproved).or (changed.and changeApproved)
      let reportOk := changedOrCancelledForCause.not.or timelyReported
      let unauthorizedChange := changed.and changeApproved.not
      (planOk.and reportOk, unauthorizedChange))

/-- 第207条全称充要刻画。 -/
theorem art207_flight_plan_compliance_iff (fl ch ca fc tr : FactStatus) :
    ((art207FlightPlanComplianceAndRemedies.expected fl ch ca fc tr).1 = .established ↔
      ((ch = .negated ∧ fl = .established) ∨ (ch = .established ∧ ca = .established)) ∧
      (fc = .negated ∨ tr = .established)) ∧
    ((art207FlightPlanComplianceAndRemedies.expected fl ch ca fc tr).1 = .negated ↔
      ((ch = .established ∨ fl = .negated) ∧ (ch = .negated ∨ ca = .negated)) ∨
      (fc = .established ∧ tr = .negated)) ∧
    ((art207FlightPlanComplianceAndRemedies.expected fl ch ca fc tr).2 = .established ↔
      ch = .established ∧ ca = .negated) ∧
    ((art207FlightPlanComplianceAndRemedies.expected fl ch ca fc tr).2 = .negated ↔
      ch = .negated ∨ ca = .established) := by
  simp [art207FlightPlanComplianceAndRemedies, FactStatus.and_eq_established_iff,
    and_eq_negated_iff, or_eq_established_iff, FactStatus.or_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-- 第208条：外国民用航空器应当在国务院民用航空主管部门指定的国际机场起飞或者降落。 -/
@[legal_model] def art208DesignatedInternationalAirport :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 208, "1"⟩, "外国民用航空器应当在国务院民用航空主管部门指定的国际机场起飞或者降落。"⟩
    "外国民用航空器起降地点须为国务院民用航空主管部门指定的国际机场。"
    "强令降落或遇险备降等特别情形另依相关条款处理。"
    (externalFacts := ["属于外国民用航空器起降、该机场为民航主管部门指定的国际机场。"])
    (fun isForeignTakeoffOrLanding isCaacDesignatedIntlAirport =>
      isForeignTakeoffOrLanding.and isCaacDesignatedIntlAirport)

/-- 第208条全称充要刻画。 -/
theorem art208_designated_intl_airport_iff (f d : FactStatus) :
    (art208DesignatedInternationalAirport.expected f d = .established ↔
      f = .established ∧ d = .established) ∧
    (art208DesignatedInternationalAirport.expected f d = .negated ↔
      f = .negated ∨ d = .negated) := by
  simp [art208DesignatedInternationalAirport, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第209条：民航主管部门和其他主管机关有权在外国民用航空器降落或起飞时查验第78条规定的文件。 -/
@[legal_model] def art209OnboardDocumentInspection :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 209, "1"⟩, "国务院民用航空主管部门和其他主管机关，有权在外国民用航空器降落或者起飞时查验本法第七十八条规定的文件。"⟩
    "民航主管部门或其他主管机关在外国民用航空器降落或起飞时，对第78条规定随带文件享有法定查验权。"
    "具体随带文件清单由第78条规定。"
    (externalFacts := ["属于民航主管部门或其他主管机关、处于外国航空器降落或起飞时、查验对象为第78条规定文件。"])
    (fun isCompetentAuthority atLandingOrTakeoff isArt78Document =>
      isCompetentAuthority.and (atLandingOrTakeoff.and isArt78Document))

/-- 第209条全称充要刻画。 -/
theorem art209_document_inspection_iff (a t d : FactStatus) :
    (art209OnboardDocumentInspection.expected a t d = .established ↔
      a = .established ∧ t = .established ∧ d = .established) ∧
    (art209OnboardDocumentInspection.expected a t d = .negated ↔
      a = .negated ∨ t = .negated ∨ d = .negated) := by
  simp [art209OnboardDocumentInspection, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第210条：外国国籍登记国颁发或核准的适航证书、机组人员合格证书和执照，须颁发或核准要求等于或高于国际民航组织最低标准，我国政府方承认有效。 -/
@[legal_model] def art210ForeignCertificateRecognition :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 210, "1"⟩, "外国民用航空器国籍登记国颁发或者核准的民用航空器适航证书、机组人员合格证书和执照，中华人民共和国政府承认其有效；但是，颁发或者核准此项证书或者执照的要求，应当等于或者高于国际民用航空组织制定的最低标准。"⟩
    "外国国籍登记国颁发或核准的适航及机组证照，仅在颁发/核准要求等于或高于 ICAO 最低标准时获我国政府承认有效。"
    "低于 ICAO 最低标准的不予承认。"
    (externalFacts := ["由外国民用航空器国籍登记国颁发或核准、颁发或核准要求等于或高于国际民用航空组织最低标准。"])
    (fun issuedOrValidatedByStateOfRegistry meetsOrExceedsIcaoMin =>
      issuedOrValidatedByStateOfRegistry.and meetsOrExceedsIcaoMin)

/-- 第210条全称充要刻画。 -/
theorem art210_foreign_cert_recognition_iff (i m : FactStatus) :
    (art210ForeignCertificateRecognition.expected i m = .established ↔
      i = .established ∧ m = .established) ∧
    (art210ForeignCertificateRecognition.expected i m = .negated ↔
      i = .negated ∨ m = .negated) := by
  simp [art210ForeignCertificateRecognition, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第211条：外国民用航空器在境内使用无线电设备须遵守我国无线电管理有关规定。 -/
@[legal_model] def art211ForeignRadioCompliance :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 211, "1"⟩, "外国民用航空器在中华人民共和国境内使用无线电设备，应当遵守中华人民共和国无线电管理有关规定。"⟩
    "外国航空器在境内使用无线电设备须符合我国无线电管理规范。"
    "具体频率与台站许可转致无线电管理法规。"
    (externalFacts := ["外国民用航空器在境内使用无线电设备、遵守我国无线电管理有关规定。"])
    (fun usesRadioInPrc compliesWithPrcRadioRules => usesRadioInPrc.and compliesWithPrcRadioRules)

/-- 第211条全称充要刻画。 -/
theorem art211_foreign_radio_iff (u c : FactStatus) :
    (art211ForeignRadioCompliance.expected u c = .established ↔
      u = .established ∧ c = .established) ∧
    (art211ForeignRadioCompliance.expected u c = .negated ↔
      u = .negated ∨ c = .negated) := by
  simp [art211ForeignRadioCompliance, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第212条：外国民用航空器在我国搜救区内遇险，其所有人或国籍登记国参加搜救须经民航主管部门批准或按两国政府协议进行。 -/
@[legal_model] def art212ForeignSarParticipation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 212, "1"⟩, "外国民用航空器在中华人民共和国搜寻援救区内遇险，其所有人或者国籍登记国参加搜寻援救工作，应当经国务院民用航空主管部门批准或者按照两国政府协议进行。"⟩
    "外国航空器在我国搜救区内遇险时，其所有人或国籍登记国参与搜救须具备民航主管部门批准或两国政府协议依据之一。"
    "未经批准且无双边协议的不得擅自进入我国搜救区开展搜救。"
    (externalFacts := ["外国航空器在我国搜救区遇险、经国务院民航主管部门批准、依据两国政府协议进行。"])
    (fun inPrcSarRegion approvedByCaac perBilateralProtocol =>
      inPrcSarRegion.and (approvedByCaac.or perBilateralProtocol))

/-- 第212条全称充要刻画。 -/
theorem art212_foreign_sar_participation_iff (r a b : FactStatus) :
    (art212ForeignSarParticipation.expected r a b = .established ↔
      r = .established ∧ (a = .established ∨ b = .established)) ∧
    (art212ForeignSarParticipation.expected r a b = .negated ↔
      r = .negated ∨ (a = .negated ∧ b = .negated)) := by
  simp [art212ForeignSarParticipation, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 第213条：外国民用航空器在境内发生事故，其国籍登记国和其他有关国家可依国际条约参加调查，并由民航主管部门告知调查报告和结果。 -/
@[legal_model] def art213ForeignAccidentParticipationAndNotice :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 213, "1"⟩, "外国民用航空器在中华人民共和国境内发生事故，其国籍登记国和其他有关国家可以按照我国缔结或者参加的国际条约的规定参加事故调查。事故调查报告和调查结果，由国务院民用航空主管部门告知该外国民用航空器的国籍登记国和其他有关国家。"⟩
    "外国航空器境内事故中，国籍登记国及其他有关国家依我国缔结或参加的国际条约可参与调查，民航主管部门负有向其告知报告和结果的义务。"
    "第一输出为外国参与调查合法，第二输出为报告结果告知合规。"
    (externalFacts := ["外国航空器在境内发生事故、符合我国缔结或参加的国际条约规定、民航主管部门已告知报告和调查结果。"])
    (fun foreignAccidentInPrc perPrcTreaty caacNotifiedReportAndResults =>
      (foreignAccidentInPrc.and perPrcTreaty,
       foreignAccidentInPrc.and caacNotifiedReportAndResults))

/-- 第213条全称充要刻画。 -/
theorem art213_foreign_accident_notice_iff (a t n : FactStatus) :
    ((art213ForeignAccidentParticipationAndNotice.expected a t n).1 = .established ↔
      a = .established ∧ t = .established) ∧
    ((art213ForeignAccidentParticipationAndNotice.expected a t n).1 = .negated ↔
      a = .negated ∨ t = .negated) ∧
    ((art213ForeignAccidentParticipationAndNotice.expected a t n).2 = .established ↔
      a = .established ∧ n = .established) ∧
    ((art213ForeignAccidentParticipationAndNotice.expected a t n).2 = .negated ↔
      a = .negated ∨ n = .negated) := by
  simp [art213ForeignAccidentParticipationAndNotice, FactStatus.and_eq_established_iff,
    and_eq_negated_iff]

/-! ## 第214–219条：涉外关系的法律适用与公共利益保留 -/

/-- 第十二章涉外冲突规范指向的五类准据法系属。 -/
@[legal_model, legal_non_action] inductive GoverningLawConnectingFactor where
  | stateOfNationalityRegistration
  | lexFori
  | partyChosenLaw
  | mostCloselyConnectedState
  | lexLociDelicti
  deriving DecidableEq, Repr

/-- 第十二章五类准据法系属清单（综合第214–218条）。 -/
@[legal_model] def chapterTwelveConnectingFactors :
    LegalModel (List GoverningLawConnectingFactor) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 214, "1"⟩, "民用航空器所有权的取得、转让和消灭，适用民用航空器国籍登记国法律。"⟩
    "第十二章涉外民航法律适用涵盖国籍登记国法、法院所在地法、当事人选择法、最密切联系国法与侵权行为地法五类系属。"
    "均受第219条主权安全发展利益及社会公共利益保留限制。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 216, "1"⟩, "民用航空器优先权适用受理案件的法院所在地法律。"⟩ "第216条法院所在地法。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 217, "1"⟩, "民用航空运输合同当事人可以选择合同适用的法律，但是法律另有规定的除外；合同当事人没有选择的，适用与合同有最密切联系的国家的法律。"⟩ "第217条当事人选择法与最密切联系国法。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 218, "1"⟩, "民用航空器对第三人的损害赔偿,适用侵权行为地法律。"⟩ "第218条第1款侵权行为地法。"])
    [.stateOfNationalityRegistration, .lexFori, .partyChosenLaw,
     .mostCloselyConnectedState, .lexLociDelicti]

/-- 第十二章五类系属词项映射。 -/
@[legal_model] def chapterTwelveConnectingFactorTerms :
    LegalModel.EnumerationMapping chapterTwelveConnectingFactors :=
  chapterTwelveConnectingFactors.mapAtoms [
    ("民用航空器国籍登记国法律", .stateOfNationalityRegistration),
    ("受理案件的法院所在地法律", .lexFori),
    ("当事人可以选择合同适用的法律", .partyChosenLaw),
    ("与合同有最密切联系的国家的法律", .mostCloselyConnectedState),
    ("侵权行为地法律", .lexLociDelicti)
  ]

/-- 第214条：民用航空器所有权的取得、转让和消灭，适用民用航空器国籍登记国法律。 -/
@[legal_model] def art214OwnershipGoverningLaw :
    LegalModel (FactStatus → GoverningLawConnectingFactor → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 214, "1"⟩, "民用航空器所有权的取得、转让和消灭，适用民用航空器国籍登记国法律。"⟩
    "涉外民用航空器所有权取得、转让或消灭，唯一准据法系属为民用航空器国籍登记国法律。"
    "受第219条公共利益保留约束。"
    (externalFacts := ["属于民用航空器所有权取得/转让/消灭争议、拟适用系属。"])
    (fun isOwnershipIssue factor =>
      isOwnershipIssue.and (FactStatus.ofBool (decide (factor = .stateOfNationalityRegistration))))

/-- 第214条全称充要刻画。 -/
theorem art214_ownership_law_iff (o : FactStatus) (f : GoverningLawConnectingFactor) :
    (art214OwnershipGoverningLaw.expected o f = .established ↔
      o = .established ∧ f = .stateOfNationalityRegistration) ∧
    (art214OwnershipGoverningLaw.expected o f = .negated ↔
      o = .negated ∨ f ≠ .stateOfNationalityRegistration) := by
  cases f <;> simp [art214OwnershipGoverningLaw, FactStatus.and_eq_established_iff,
    and_eq_negated_iff, FactStatus.ofBool]

/-- 第215条：民用航空器抵押权适用民用航空器国籍登记国法律。 -/
@[legal_model] def art215MortgageGoverningLaw :
    LegalModel (FactStatus → GoverningLawConnectingFactor → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 215, "1"⟩, "民用航空器抵押权适用民用航空器国籍登记国法律。"⟩
    "涉外民用航空器抵押权争议，唯一准据法系属为民用航空器国籍登记国法律。"
    "受第219条公共利益保留约束。"
    (externalFacts := ["属于民用航空器抵押权争议、拟适用系属。"])
    (fun isMortgageIssue factor =>
      isMortgageIssue.and (FactStatus.ofBool (decide (factor = .stateOfNationalityRegistration))))

/-- 第215条全称充要刻画。 -/
theorem art215_mortgage_law_iff (m : FactStatus) (f : GoverningLawConnectingFactor) :
    (art215MortgageGoverningLaw.expected m f = .established ↔
      m = .established ∧ f = .stateOfNationalityRegistration) ∧
    (art215MortgageGoverningLaw.expected m f = .negated ↔
      m = .negated ∨ f ≠ .stateOfNationalityRegistration) := by
  cases f <;> simp [art215MortgageGoverningLaw, FactStatus.and_eq_established_iff,
    and_eq_negated_iff, FactStatus.ofBool]

/-- 第216条：民用航空器优先权适用受理案件的法院所在地法律。 -/
@[legal_model] def art216PriorityGoverningLaw :
    LegalModel (FactStatus → GoverningLawConnectingFactor → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 216, "1"⟩, "民用航空器优先权适用受理案件的法院所在地法律。"⟩
    "涉外民用航空器优先权争议，唯一准据法系属为受理案件的法院所在地法律（lex fori）。"
    "与第214、215条国籍登记国法形成区分。"
    (externalFacts := ["属于民用航空器优先权争议、拟适用系属。"])
    (fun isPriorityIssue factor =>
      isPriorityIssue.and (FactStatus.ofBool (decide (factor = .lexFori))))

/-- 第216条全称充要刻画。 -/
theorem art216_priority_law_iff (p : FactStatus) (f : GoverningLawConnectingFactor) :
    (art216PriorityGoverningLaw.expected p f = .established ↔
      p = .established ∧ f = .lexFori) ∧
    (art216PriorityGoverningLaw.expected p f = .negated ↔
      p = .negated ∨ f ≠ .lexFori) := by
  cases f <;> simp [art216PriorityGoverningLaw, FactStatus.and_eq_established_iff,
    and_eq_negated_iff, FactStatus.ofBool]

/-- 第217条：民用航空运输合同当事人可选择适用法律（法律另有规定除外）；未选择的适用最密切联系国法律。 -/
@[legal_model] def art217ContractGoverningLaw :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 217, "1"⟩, "民用航空运输合同当事人可以选择合同适用的法律，但是法律另有规定的除外；合同当事人没有选择的，适用与合同有最密切联系的国家的法律。"⟩
    "无法律另有强制规定且当事人已作选择的，适用当事人选择法；无法律另有强制规定且当事人未作选择的，适用最密切联系国法律。"
    "第一输出为适用当事人选择法，第二输出为适用最密切联系国法律。"
    (externalFacts := ["属于涉外民用航空运输合同、法律另有强制规定排除选择、当事人已选择适用法律。"])
    (fun isTransportContract statutoryException partySelected =>
      (isTransportContract.and (statutoryException.not.and partySelected),
       isTransportContract.and (statutoryException.not.and partySelected.not)))

/-- 第217条全称充要刻画。 -/
theorem art217_contract_law_iff (c e s : FactStatus) :
    ((art217ContractGoverningLaw.expected c e s).1 = .established ↔
      c = .established ∧ e = .negated ∧ s = .established) ∧
    ((art217ContractGoverningLaw.expected c e s).1 = .negated ↔
      c = .negated ∨ e = .established ∨ s = .negated) ∧
    ((art217ContractGoverningLaw.expected c e s).2 = .established ↔
      c = .established ∧ e = .negated ∧ s = .negated) ∧
    ((art217ContractGoverningLaw.expected c e s).2 = .negated ↔
      c = .negated ∨ e = .established ∨ s = .established) := by
  simp [art217ContractGoverningLaw, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-- 第218条第1–3款输入：区分对第三人陆域/领空损害、公海上空对第三人损害与同国籍航空器碰撞相互损害。 -/
@[legal_model] structure Art218TortLawFacts where
  isThirdPartyDamageClaim : FactStatus
  occurredOverHighSeas : FactStatus
  isCollisionBetweenSameNationalityAircraft : FactStatus

/-- 第218条三输出：适用侵权行为地法、适用法院地法（公海上空第三人）、适用国籍登记国法（同国籍航空器碰撞相互间）。 -/
@[legal_auxiliary "第218条涉外侵权准据法三输出"]
structure Art218TortLawOutcome where
  applyLexLociDelicti : FactStatus
  applyLexForiHighSeas : FactStatus
  applyNationalityLawCollision : FactStatus
  deriving DecidableEq, Repr

/-- 第218条第1–3款：对第三人损害适用侵权行为地法，公海上空对第三人适用法院地法；同国籍航空器无论在何地碰撞，碰撞航空器之间损害赔偿适用其国籍登记国法律。 -/
@[legal_model] def art218TortAndCollisionGoverningLaw :
    LegalModel (Art218TortLawFacts → Art218TortLawOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 218, "1"⟩, "民用航空器对第三人的损害赔偿,适用侵权行为地法律。"⟩
    "对第三人损害原则适用侵权行为地法，在公海上空致第三人损害适用法院所在地法；同一国籍民用航空器发生碰撞时，无论碰撞地是否在公海上空，碰撞航空器相互间损害赔偿适用国籍登记国法律。"
    "严格保留官方正文第1、2款半角逗号及第3款限于“碰撞航空器之间”的适用边界。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 218, "2"⟩, "民用航空器在公海上空对第三人的损害赔偿,适用受理案件的法院所在地法律。"⟩ "第2款公海上空对第三人适用法院地法。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 218, "3"⟩, "同一国籍的民用航空器发生碰撞的，无论碰撞发生在何地，碰撞航空器之间的损害赔偿适用其国籍登记国法律。"⟩ "第3款同国籍碰撞航空器之间适用国籍登记国法。"])
    (externalFacts := ["属于对第三人损害赔偿请求、发生于公海上空、属于同国籍民用航空器碰撞相互间损害赔偿。"])
    (fun f =>
      ⟨f.isThirdPartyDamageClaim.and f.occurredOverHighSeas.not,
       f.isThirdPartyDamageClaim.and f.occurredOverHighSeas,
       f.isCollisionBetweenSameNationalityAircraft⟩)

/-- 第218条全称充要刻画。 -/
theorem art218_tort_collision_law_iff (f : Art218TortLawFacts) :
    ((art218TortAndCollisionGoverningLaw.expected f).applyLexLociDelicti = .established ↔
      f.isThirdPartyDamageClaim = .established ∧ f.occurredOverHighSeas = .negated) ∧
    ((art218TortAndCollisionGoverningLaw.expected f).applyLexLociDelicti = .negated ↔
      f.isThirdPartyDamageClaim = .negated ∨ f.occurredOverHighSeas = .established) ∧
    ((art218TortAndCollisionGoverningLaw.expected f).applyLexForiHighSeas = .established ↔
      f.isThirdPartyDamageClaim = .established ∧ f.occurredOverHighSeas = .established) ∧
    ((art218TortAndCollisionGoverningLaw.expected f).applyLexForiHighSeas = .negated ↔
      f.isThirdPartyDamageClaim = .negated ∨ f.occurredOverHighSeas = .negated) ∧
    ((art218TortAndCollisionGoverningLaw.expected f).applyNationalityLawCollision = .established ↔
      f.isCollisionBetweenSameNationalityAircraft = .established) ∧
    ((art218TortAndCollisionGoverningLaw.expected f).applyNationalityLawCollision = .negated ↔
      f.isCollisionBetweenSameNationalityAircraft = .negated) := by
  simp [art218TortAndCollisionGoverningLaw, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-- 第219条：适用外国法律或国际惯例，不得危害中华人民共和国主权、安全、发展利益，不得违背社会公共利益。 -/
@[legal_model] def art219PublicOrderReservation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 219, "1"⟩, "依照本章规定适用外国法律或者国际惯例，不得危害中华人民共和国主权、安全、发展利益，不得违背中华人民共和国的社会公共利益。"⟩
    "涉外冲突规范指向适用外国法律或国际惯例时，须同时不危害国家主权、安全、发展利益且不违背社会公共利益方得适用；触犯任一红线即阻却适用。"
    "第一输出为允许适用外国法或国际惯例，第二输出为因公共秩序保留被阻却。"
    (externalFacts := ["依第十二章拟适用外国法律或国际惯例、危害我国主权安全发展利益、违背我国社会公共利益。"])
    (fun foreignLawOrCustomSelected harmsSovereigntySecurityDev violatesPublicInterest =>
      let barred := foreignLawOrCustomSelected.and (harmsSovereigntySecurityDev.or violatesPublicInterest)
      let allowed := foreignLawOrCustomSelected.and
        (harmsSovereigntySecurityDev.not.and violatesPublicInterest.not)
      (allowed, barred))

/-- 第219条全称充要刻画。 -/
theorem art219_public_order_reservation_iff (sel harm pub : FactStatus) :
    ((art219PublicOrderReservation.expected sel harm pub).1 = .established ↔
      sel = .established ∧ harm = .negated ∧ pub = .negated) ∧
    ((art219PublicOrderReservation.expected sel harm pub).1 = .negated ↔
      sel = .negated ∨ harm = .established ∨ pub = .established) ∧
    ((art219PublicOrderReservation.expected sel harm pub).2 = .established ↔
      sel = .established ∧ (harm = .established ∨ pub = .established)) ∧
    ((art219PublicOrderReservation.expected sel harm pub).2 = .negated ↔
      sel = .negated ∨ (harm = .negated ∧ pub = .negated)) := by
  simp [art219PublicOrderReservation, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff, not_eq_established_iff,
    not_eq_negated_iff]

end CnLaw.Semantics.Economic.CivilAviation.ForeignAircraftAndConflictOfLaws
