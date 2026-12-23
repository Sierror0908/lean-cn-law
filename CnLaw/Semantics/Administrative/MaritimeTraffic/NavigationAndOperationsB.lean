import CnLaw.Semantics.Administrative.MaritimeTraffic.Common

/-!
# 《中华人民共和国海上交通安全法》第四章（航行、停泊、作业）下篇（第47至56条）

覆盖《中华人民共和国海上交通安全法》（`cn_04_005`，2021年4月29日修订，2021年9月1日起施行）
第47至56条全部10条实质规则（严格排除 `main` 已有第46条）：安全停泊与进出港核查、海上施工作业三项许可条件与港口水域特别法转致、
水上水下活动提前十个工作日报告、作业后消除隐患、碍航物设标报告打捞及放弃所有权不免责原则、六类交通管制公告、
外国籍船舶非无害通过制止、四类外国籍船舶进出领海报告与特别预防措施、外国籍船舶进入内水许可原则与紧急避险但书及跨部门通报、
军用船舶与公务船舶紧急任务规则豁免前提。
-/

namespace CnLaw.Semantics.Administrative.MaritimeTrafficSafetyDisjoint.NavigationAndOperationsB

open CnLaw CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.Administrative.MaritimeTrafficSafetyDisjoint

/-! ## 第47条：安全停泊、靠泊与航行条件及超限/操纵受限船舶进出港核查 -/

/-- 第47条：停泊安全、进出港靠泊气象海况要求及超限/操纵受限船舶进出港核查要件。 -/
@[legal_model] structure Art47Facts where
  berthsAtSafeFacilityOrZone : FactStatus
  endangersOtherVesselsOrFacilities : FactStatus
  meetsBerthingTideWeatherSeaConditions : FactStatus
  isOversizeOrRestrictedManoeuvrability : FactStatus
  enteringOrLeavingPortMayAffectSafety : FactStatus
  deriving DecidableEq, Repr

/-- 第47条三输出：`(安全停泊合规, 进出港靠泊与航行条件合规, 海事管理机构须核查进出港安全条件并可要求加配拖轮乘潮等措施)`。 -/
@[legal_model] structure Art47Outcome where
  safeBerthingCompliant : FactStatus
  portEntryConditionsMet : FactStatus
  msaSafetyVerificationRequired : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art47BerthingAndPortSafetyCheck : LegalModel (Art47Facts → Art47Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 47) "1"
      "船舶应当在符合安全条件的码头、泊位、装卸站、锚地、安全作业区停泊。船舶停泊不得危及其他船舶、海上设施的安全。")
    "第47条要求船舶在符合安全条件的场所停泊且不得危及他船或海上设施、进出港口或港外装卸站符合靠泊与潮汐气象海况条件，超长超高超宽或操纵受限船舶进出港可能影响安全时海事管理机构须核查并可要求安全措施。"
    "违反第1款安全停泊义务之法律责任见第103条第9项。"
    (supporting := [
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 47) "2"
        "船舶进出港口、港外装卸站，应当符合靠泊条件和关于潮汐、气象、海况等航行条件的要求。") "第47条第2款靠泊与潮汐气象海况条件。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 47) "3"
        "超长、超高、超宽的船舶或者操纵能力受到限制的船舶进出港口、港外装卸站可能影响海上交通安全的，海事管理机构应当对船舶进出港安全条件进行核查，并可以要求船舶采取加配拖轮、乘潮进港等相应的安全措施。")
        "第47条第3款超限或操纵受限船舶进出港安全核查。"
    ])
    (fun f =>
      ⟨f.berthsAtSafeFacilityOrZone.and f.endangersOtherVesselsOrFacilities.not,
       f.meetsBerthingTideWeatherSeaConditions,
       f.isOversizeOrRestrictedManoeuvrability.and f.enteringOrLeavingPortMayAffectSafety⟩)
    (externalFacts := ["停泊场所安全条件、是否危及他船设施、靠泊与水文气象条件、超限/操纵受限属性及影响评估"])

theorem art47_berthing_port_check_full_spec (f : Art47Facts) :
    ((art47BerthingAndPortSafetyCheck.expected f).safeBerthingCompliant = .established ↔
      f.berthsAtSafeFacilityOrZone = .established ∧ f.endangersOtherVesselsOrFacilities = .negated) ∧
    ((art47BerthingAndPortSafetyCheck.expected f).safeBerthingCompliant = .negated ↔
      f.berthsAtSafeFacilityOrZone = .negated ∨ f.endangersOtherVesselsOrFacilities = .established) ∧
    ((art47BerthingAndPortSafetyCheck.expected f).portEntryConditionsMet = .established ↔
      f.meetsBerthingTideWeatherSeaConditions = .established) ∧
    ((art47BerthingAndPortSafetyCheck.expected f).portEntryConditionsMet = .negated ↔
      f.meetsBerthingTideWeatherSeaConditions = .negated) ∧
    ((art47BerthingAndPortSafetyCheck.expected f).msaSafetyVerificationRequired = .established ↔
      f.isOversizeOrRestrictedManoeuvrability = .established ∧
      f.enteringOrLeavingPortMayAffectSafety = .established) ∧
    ((art47BerthingAndPortSafetyCheck.expected f).msaSafetyVerificationRequired = .negated ↔
      f.isOversizeOrRestrictedManoeuvrability = .negated ∨
      f.enteringOrLeavingPortMayAffectSafety = .negated) := by
  simp [art47BerthingAndPortSafetyCheck, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第48条：海上施工作业三项许可条件、安全作业区隔离与港口水域采掘爆破特别法转致 -/

/-- 第48条：海上施工作业许可三要件、安全作业区作业与无关船禁入、港口水域采掘爆破转致要件。 -/
@[legal_model] structure Art48Facts where
  unitStaffVesselFacilitySafe : FactStatus
  hasConstructionPlan : FactStatus
  hasSafetyPollutionMeasuresPlanAndLiability : FactStatus
  withinApprovedSafetyZoneAndMeasures : FactStatus
  unrelatedVesselEntersSafetyZone : FactStatus
  inPortWatersExcavationOrBlastingEndangeringPort : FactStatus
  deriving DecidableEq, Repr

/-- 第48条四输出：`(满足三项施工作业许可实质条件, 作业船舶安全作业区作业合规, 无关船舶/设施违规闯入安全作业区, 转致适用港口管理法律规定)`。 -/
@[legal_model] structure Art48Outcome where
  permitConditionsMet : FactStatus
  operationInApprovedZoneCompliant : FactStatus
  unrelatedIntrusionBreached : FactStatus
  portLawGovernsInstead : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art48MaritimeConstructionPermit : LegalModel (Art48Facts → Art48Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 48) "1"
      "在中华人民共和国管辖海域内进行施工作业，应当经海事管理机构许可，并核定相应安全作业区。取得海上施工作业许可，应当符合下列条件：")
    "管辖海域内施工作业须具备单位人员船施安全、施工作业方案、安全防污保障措施/应急预案/责任制度三项许可条件并由海事管理机构核定安全作业区；无关船施禁入安全作业区；港口水域内可能危及港口安全的采掘爆破适用港口管理法律规定。"
    "施工作业法定定义及“航道养护疏浚除外”见第117条第5款；未经许可或超区作业法律责任见第105条第1款。"
    (supporting := [
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 48) "1.1"
        "（一）施工作业的单位、人员、船舶、设施符合安全航行、停泊、作业的要求；") "第48条第1款第1项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 48) "1.2"
        "（二）有施工作业方案；") "第48条第1款第2项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 48) "1.3"
        "（三）有符合海上交通安全和防治船舶污染海洋环境要求的保障措施、应急预案和责任制度。") "第48条第1款第3项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 48) "2"
        "从事施工作业的船舶应当在核定的安全作业区内作业，并落实海上交通安全管理措施。其他无关船舶、海上设施不得进入安全作业区。") "第48条第2款安全作业区与无关船施禁入。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 48) "3"
        "在港口水域内进行采掘、爆破等可能危及港口安全的作业，适用港口管理的法律规定。") "第48条第3款港口水域特别法转致。"
    ])
    (fun f =>
      ⟨fsAnd3 f.unitStaffVesselFacilitySafe f.hasConstructionPlan f.hasSafetyPollutionMeasuresPlanAndLiability,
       f.withinApprovedSafetyZoneAndMeasures,
       f.unrelatedVesselEntersSafetyZone,
       f.inPortWatersExcavationOrBlastingEndangeringPort⟩)
    (externalFacts := ["三项许可条件核查、核定安全作业区执行、无关船施闯入及是否属港口水域采掘爆破作业"])

theorem art48_construction_permit_full_spec (f : Art48Facts) :
    ((art48MaritimeConstructionPermit.expected f).permitConditionsMet = .established ↔
      f.unitStaffVesselFacilitySafe = .established ∧
      f.hasConstructionPlan = .established ∧
      f.hasSafetyPollutionMeasuresPlanAndLiability = .established) ∧
    ((art48MaritimeConstructionPermit.expected f).permitConditionsMet = .negated ↔
      f.unitStaffVesselFacilitySafe = .negated ∨
      f.hasConstructionPlan = .negated ∨
      f.hasSafetyPollutionMeasuresPlanAndLiability = .negated) ∧
    ((art48MaritimeConstructionPermit.expected f).operationInApprovedZoneCompliant = .established ↔
      f.withinApprovedSafetyZoneAndMeasures = .established) ∧
    ((art48MaritimeConstructionPermit.expected f).operationInApprovedZoneCompliant = .negated ↔
      f.withinApprovedSafetyZoneAndMeasures = .negated) ∧
    ((art48MaritimeConstructionPermit.expected f).unrelatedIntrusionBreached = .established ↔
      f.unrelatedVesselEntersSafetyZone = .established) ∧
    ((art48MaritimeConstructionPermit.expected f).unrelatedIntrusionBreached = .negated ↔
      f.unrelatedVesselEntersSafetyZone = .negated) ∧
    ((art48MaritimeConstructionPermit.expected f).portLawGovernsInstead = .established ↔
      f.inPortWatersExcavationOrBlastingEndangeringPort = .established) ∧
    ((art48MaritimeConstructionPermit.expected f).portLawGovernsInstead = .negated ↔
      f.inPortWatersExcavationOrBlastingEndangeringPort = .negated) := by
  simp [art48MaritimeConstructionPermit, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-! ## 第49条：体育娱乐演练试航科考等水上水下活动提前十个工作日报告 -/

/-- 第49条：水上水下活动守规与可能影响海上交通安全时提前10个工作日报告要件。 -/
@[legal_model] structure Art49Facts where
  compliesWithSafetyMgmtRegs : FactStatus
  mayAffectMaritimeTrafficSafety : FactStatus
  reportedSeaAreaScopeToMsa : FactStatus
  advanceWorkingDays : Option Nat
  deriving DecidableEq, Repr

/-- 第49条双输出：`(触发提前10个工作日报告义务, 活动合规含提前≥10个工作日报告)`。 -/
@[legal_model] structure Art49Outcome where
  advanceReportRequired : FactStatus
  activityCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art49WaterUnderwaterActivityReport : LegalModel (Art49Facts → Art49Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 49) "1"
      "从事体育、娱乐、演练、试航、科学观测等水上水下活动，应当遵守海上交通安全管理规定；可能影响海上交通安全的，应当提前十个工作日将活动涉及的海域范围报告海事管理机构。")
    "水上水下活动须遵守海上交通安全管理规定；可能影响海上交通安全的还须提前至少十个工作日将活动涉及海域范围报告海事管理机构。"
    "提前工作日数以 `Option Nat` 精确核验 `≥ 10`，缺计数时保持 `.undetermined`；未按规定提前报告之处罚见第105条第2款。"
    (fun f =>
      let timelyReport := f.reportedSeaAreaScopeToMsa.and (optGeStatus f.advanceWorkingDays 10)
      let reportOk := f.mayAffectMaritimeTrafficSafety.not.or timelyReport
      ⟨f.mayAffectMaritimeTrafficSafety, f.compliesWithSafetyMgmtRegs.and reportOk⟩)
    (externalFacts := ["是否遵守安全管理规定、是否可能影响海上交通安全、海域范围报告及提前工作日数"])

theorem art49_water_activity_full_spec (f : Art49Facts) :
    ((art49WaterUnderwaterActivityReport.expected f).advanceReportRequired = .established ↔
      f.mayAffectMaritimeTrafficSafety = .established) ∧
    ((art49WaterUnderwaterActivityReport.expected f).advanceReportRequired = .negated ↔
      f.mayAffectMaritimeTrafficSafety = .negated) ∧
    ((art49WaterUnderwaterActivityReport.expected f).activityCompliant = .established ↔
      f.compliesWithSafetyMgmtRegs = .established ∧
      (f.mayAffectMaritimeTrafficSafety = .negated ∨
       (f.reportedSeaAreaScopeToMsa = .established ∧ ∃ d, f.advanceWorkingDays = some d ∧ 10 ≤ d))) ∧
    ((art49WaterUnderwaterActivityReport.expected f).activityCompliant = .negated ↔
      f.compliesWithSafetyMgmtRegs = .negated ∨
      (f.mayAffectMaritimeTrafficSafety = .established ∧
       (f.reportedSeaAreaScopeToMsa = .negated ∨ ∃ d, f.advanceWorkingDays = some d ∧ d < 10))) := by
  simp [art49WaterUnderwaterActivityReport, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff, optGeStatus_est, optGeStatus_neg]

/-! ## 第50条：施工作业或水上水下活动结束后及时消除安全隐患 -/

/-- 第50条：海上施工作业或水上水下活动结束后消除妨碍交通安全隐患要件。 -/
@[legal_model] structure Art50Facts where
  constructionOrActivityEnded : FactStatus
  potentialTrafficHazardExists : FactStatus
  timelyEliminatedHazard : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art50PostActivityHazardClearance : LegalModel (Art50Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 50) "1"
      "海上施工作业或者水上水下活动结束后，有关单位、个人应当及时消除可能妨碍海上交通安全的隐患。")
    "施工作业或水上水下活动结束后存在可能妨碍海上交通安全隐患的，有关单位和个人应当及时消除方属合规。"
    "未发生隐患或活动尚未结束时不触发事后消除违约判定。"
    (fun f => (f.constructionOrActivityEnded.and f.potentialTrafficHazardExists).not.or f.timelyEliminatedHazard)
    (externalFacts := ["作业活动结束状态、是否遗留可能妨碍交通安全隐患及及时消除事实"])

theorem art50_post_activity_clearance_full_spec (f : Art50Facts) :
    (art50PostActivityHazardClearance.expected f = .established ↔
      (f.constructionOrActivityEnded = .negated ∨ f.potentialTrafficHazardExists = .negated) ∨
      f.timelyEliminatedHazard = .established) ∧
    (art50PostActivityHazardClearance.expected f = .negated ↔
      (f.constructionOrActivityEnded = .established ∧ f.potentialTrafficHazardExists = .established) ∧
      f.timelyEliminatedHazard = .negated) := by
  simp [art50PostActivityHazardClearance, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第51条：碍航物设标报告打捞义务、放弃所有权不免责及所有人不明时海事兜底处置 -/

/-- 第51条：碍航物三项主体义务、放弃所有权不免除义务及所有人不明时海事机构预算兜底要件。 -/
@[legal_model] structure Art51Facts where
  obstructionExists : FactStatus
  ownerOperatorOrManagerIdentifiable : FactStatus
  ownerAbandonedOwnership : FactStatus
  timelySetWarningMarks : FactStatus
  reportedNameShapeSizePosDepth : FactStatus
  clearedWithinMsaDeadline : FactStatus
  deriving DecidableEq, Repr

/-- 第51条三输出：`(责任主体仍负打捞清除义务含弃权不免责, 责任主体三项义务全面合规, 海事管理机构须组织设标打捞且费用纳入部门预算)`。 -/
@[legal_model] structure Art51Outcome where
  ownerClearanceDutyRemains : FactStatus
  ownerAllDutiesCompliant : FactStatus
  msaFallbackClearanceAndBudgetDuty : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art51ObstructionClearance : LegalModel (Art51Facts → Art51Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 51) "1"
      "碍航物的所有人、经营人或者管理人应当按照有关强制性标准和技术规范的要求及时设置警示标志，向海事管理机构报告碍航物的名称、形状、尺寸、位置和深度，并在海事管理机构限定的期限内打捞清除。碍航物的所有人放弃所有权的，不免除其打捞清除义务。")
    "存在碍航物且责任人可确定时，无论所有人是否放弃所有权，均不免除其打捞清除义务，并须按标设警示、报告五项参数及限期打捞清除；无法确定责任人时海事管理机构须组织设标打捞且费用纳入部门预算。"
    "违反第1款三项义务之罚款与逾期代履行见第106条。"
    (supporting := [.related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 51) "2"
      "不能确定碍航物的所有人、经营人或者管理人的，海事管理机构应当组织设置标志、打捞或者采取相应措施，发生的费用纳入部门预算。")
      "第51条第2款责任人不明时海事兜底处置与部门预算保障。"])
    (fun f =>
      -- 放弃所有权不免除义务：ownerClearanceDutyRemains 恒与 ownerAbandonedOwnership 独立，仅取决于存在碍航物且责任人可确定
      let known := f.obstructionExists.and f.ownerOperatorOrManagerIdentifiable
      let ownerOk := fsAnd4 known f.timelySetWarningMarks f.reportedNameShapeSizePosDepth f.clearedWithinMsaDeadline
      let msaFallback := f.obstructionExists.and f.ownerOperatorOrManagerIdentifiable.not
      ⟨known, ownerOk, msaFallback⟩)
    (externalFacts := ["碍航物存在事实、所有人/经营人/管理人可确定性、弃权声明、设标报告与限期打捞事实"])

theorem art51_obstruction_clearance_full_spec (f : Art51Facts) :
    ((art51ObstructionClearance.expected f).ownerClearanceDutyRemains = .established ↔
      f.obstructionExists = .established ∧ f.ownerOperatorOrManagerIdentifiable = .established) ∧
    ((art51ObstructionClearance.expected f).ownerClearanceDutyRemains = .negated ↔
      f.obstructionExists = .negated ∨ f.ownerOperatorOrManagerIdentifiable = .negated) ∧
    ((art51ObstructionClearance.expected f).ownerAllDutiesCompliant = .established ↔
      f.obstructionExists = .established ∧ f.ownerOperatorOrManagerIdentifiable = .established ∧
      f.timelySetWarningMarks = .established ∧ f.reportedNameShapeSizePosDepth = .established ∧
      f.clearedWithinMsaDeadline = .established) ∧
    ((art51ObstructionClearance.expected f).ownerAllDutiesCompliant = .negated ↔
      f.obstructionExists = .negated ∨ f.ownerOperatorOrManagerIdentifiable = .negated ∨
      f.timelySetWarningMarks = .negated ∨ f.reportedNameShapeSizePosDepth = .negated ∨
      f.clearedWithinMsaDeadline = .negated) ∧
    ((art51ObstructionClearance.expected f).msaFallbackClearanceAndBudgetDuty = .established ↔
      f.obstructionExists = .established ∧ f.ownerOperatorOrManagerIdentifiable = .negated) ∧
    ((art51ObstructionClearance.expected f).msaFallbackClearanceAndBudgetDuty = .negated ↔
      f.obstructionExists = .negated ∨ f.ownerOperatorOrManagerIdentifiable = .established) := by
  simp [art51ObstructionClearance, LegalModel.literal, fsAnd4_est, fsAnd4_neg,
    fs_and_eq_established_iff, fs_and_eq_negated_iff, fs_not_eq_established_iff,
    fs_not_eq_negated_iff, and_assoc, or_assoc]

/-- 第51条第1款放弃所有权不免责全称不变性定理：无论所有人放弃所有权状态如何变化（成立、否定或待定），均不改变打捞清除义务及三项合规结果。 -/
theorem art51_abandonment_does_not_exonerate (f : Art51Facts) (a1 a2 : FactStatus) :
    art51ObstructionClearance.expected { f with ownerAbandonedOwnership := a1 } =
    art51ObstructionClearance.expected { f with ownerAbandonedOwnership := a2 } := by
  rfl

/-! ## 第52条：六类对海上交通安全有较大影响情形之交通管制措施与公告 -/

/-- 第52条明列的六类触发交通管制的法定情形。 -/
@[legal_model, legal_non_action] inductive TrafficControlTrigger where
  | severeWeatherOrSeaState
  | maritimeDistressOrTrafficAccident
  | militaryTrainingOrDrill
  | largeScaleWaterUnderwaterActivity
  | nearSaturationTrafficDensity
  | otherMajorSafetyImpact
  deriving DecidableEq, Repr

@[legal_model] def art52ControlTriggers : LegalModel (List TrafficControlTrigger) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 52) "1"
      "有下列情形之一，对海上交通安全有较大影响的，海事管理机构应当根据具体情况采取停航、限速或者划定交通管制区等相应交通管制措施并向社会公告：")
    "第52条列举恶劣天气海况、海上险情事故、军事训练演习、大型水上水下活动、通航密度接近饱和及其他较大影响六类交通管制触发情形。"
    "须同时具备“对海上交通安全有较大影响”程度要件，并向社会公告。"
    (supporting := [
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 52) "1.1" "（一）天气、海况恶劣；") "第52条第1项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 52) "1.2" "（二）发生影响航行的海上险情或者海上交通事故；") "第52条第2项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 52) "1.3" "（三）进行军事训练、演习或者其他相关活动；") "第52条第3项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 52) "1.4" "（四）开展大型水上水下活动；") "第52条第4项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 52) "1.5" "（五）特定海域通航密度接近饱和；") "第52条第5项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 52) "1.6" "（六）其他对海上交通安全有较大影响的情形。") "第52条第6项。"
    ])
    [.severeWeatherOrSeaState, .maritimeDistressOrTrafficAccident, .militaryTrainingOrDrill,
     .largeScaleWaterUnderwaterActivity, .nearSaturationTrafficDensity, .otherMajorSafetyImpact]

@[legal_model] def art52ControlTriggerTerms : LegalModel.EnumerationMapping art52ControlTriggers :=
  art52ControlTriggers.mapAtoms [
    ("天气、海况恶劣", .severeWeatherOrSeaState),
    ("发生影响航行的海上险情或者海上交通事故", .maritimeDistressOrTrafficAccident),
    ("进行军事训练、演习或者其他相关活动", .militaryTrainingOrDrill),
    ("开展大型水上水下活动", .largeScaleWaterUnderwaterActivity),
    ("特定海域通航密度接近饱和", .nearSaturationTrafficDensity),
    ("其他对海上交通安全有较大影响的情形", .otherMajorSafetyImpact)
  ]

/-- 第52条：交通管制措施触发与公告程序要件。 -/
@[legal_model] structure Art52Facts where
  hasStatutoryTriggerScenario : FactStatus
  majorImpactOnTrafficSafety : FactStatus
  adoptedControlMeasuresAndAnnounced : FactStatus
  deriving DecidableEq, Repr

/-- 第52条双输出：`(应当采取停航/限速/划定管制区等管制措施并公告, 已依法实施并向社会公告)`。 -/
@[legal_model] structure Art52Outcome where
  trafficControlDutyTriggered : FactStatus
  trafficControlAndNoticeFulfilled : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art52TrafficControlMeasures : LegalModel (Art52Facts → Art52Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 52) "1"
      "有下列情形之一，对海上交通安全有较大影响的，海事管理机构应当根据具体情况采取停航、限速或者划定交通管制区等相应交通管制措施并向社会公告：")
    "六类法定情形之一且对海上交通安全有较大影响时，海事管理机构应当采取相应交通管制措施并向社会公告。"
    "六项子项原文均完整挂接为辅助法源。"
    (supporting := [
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 52) "1.1" "（一）天气、海况恶劣；") "第52条第1项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 52) "1.2" "（二）发生影响航行的海上险情或者海上交通事故；") "第52条第2项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 52) "1.3" "（三）进行军事训练、演习或者其他相关活动；") "第52条第3项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 52) "1.4" "（四）开展大型水上水下活动；") "第52条第4项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 52) "1.5" "（五）特定海域通航密度接近饱和；") "第52条第5项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 52) "1.6" "（六）其他对海上交通安全有较大影响的情形。") "第52条第6项。"
    ])
    (fun f =>
      let trig := f.hasStatutoryTriggerScenario.and f.majorImpactOnTrafficSafety
      ⟨trig, trig.and f.adoptedControlMeasuresAndAnnounced⟩)
    (externalFacts := ["六类法定情形之一是否出现、是否造成较大安全影响及管制措施公告事实"])

theorem art52_traffic_control_full_spec (f : Art52Facts) :
    ((art52TrafficControlMeasures.expected f).trafficControlDutyTriggered = .established ↔
      f.hasStatutoryTriggerScenario = .established ∧ f.majorImpactOnTrafficSafety = .established) ∧
    ((art52TrafficControlMeasures.expected f).trafficControlDutyTriggered = .negated ↔
      f.hasStatutoryTriggerScenario = .negated ∨ f.majorImpactOnTrafficSafety = .negated) ∧
    ((art52TrafficControlMeasures.expected f).trafficControlAndNoticeFulfilled = .established ↔
      f.hasStatutoryTriggerScenario = .established ∧ f.majorImpactOnTrafficSafety = .established ∧
      f.adoptedControlMeasuresAndAnnounced = .established) ∧
    ((art52TrafficControlMeasures.expected f).trafficControlAndNoticeFulfilled = .negated ↔
      f.hasStatutoryTriggerScenario = .negated ∨ f.majorImpactOnTrafficSafety = .negated ∨
      f.adoptedControlMeasuresAndAnnounced = .negated) := by
  simp [art52TrafficControlMeasures, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, and_assoc, or_assoc]

/-! ## 第53条：防止和制止外国籍船舶在领海的非无害通过 -/

/-- 第53条：外国籍船舶领海非无害通过制止授权要件。 -/
@[legal_model] structure Art53Facts where
  isForeignFlagVessel : FactStatus
  inPrcTerritorialSea : FactStatus
  passageIsNonInnocent : FactStatus
  forTrafficSafetyOrMarineEnvProtection : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art53NonInnocentPassagePrevention : LegalModel (Art53Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 53) "1"
      "国务院交通运输主管部门为维护海上交通安全、保护海洋环境，可以会同有关主管部门采取必要措施，防止和制止外国籍船舶在领海的非无害通过。")
    "外国籍船舶在我国领海存在非无害通过且为维护海上交通安全或保护海洋环境目的时，国务院交通运输主管部门可会同有关主管部门采取必要措施予以防止和制止。"
    "外国籍公务船舶与军用船舶另受第120条特别规定约束。"
    (fun f => fsAnd4 f.isForeignFlagVessel f.inPrcTerritorialSea f.passageIsNonInnocent
      f.forTrafficSafetyOrMarineEnvProtection)
    (externalFacts := ["船舶国籍、是否处于我国领海、非无害通过认定及安全/环保目的"])

theorem art53_non_innocent_passage_full_spec (f : Art53Facts) :
    (art53NonInnocentPassagePrevention.expected f = .established ↔
      f.isForeignFlagVessel = .established ∧ f.inPrcTerritorialSea = .established ∧
      f.passageIsNonInnocent = .established ∧ f.forTrafficSafetyOrMarineEnvProtection = .established) ∧
    (art53NonInnocentPassagePrevention.expected f = .negated ↔
      f.isForeignFlagVessel = .negated ∨ f.inPrcTerritorialSea = .negated ∨
      f.passageIsNonInnocent = .negated ∨ f.forTrafficSafetyOrMarineEnvProtection = .negated) := by
  simp [art53NonInnocentPassagePrevention, LegalModel.literal, fsAnd4_est, fsAnd4_neg]

/-! ## 第54条：四类外国籍特殊船舶进出领海报告、持证与特别预防措施 -/

/-- 第54条：四类外国籍特殊船舶进出领海报告与通过领海三项合规要件。 -/
@[legal_model] structure Art54Facts where
  isForeignFlagVessel : FactStatus
  enteringOrExitingTerritorialSea : FactStatus
  isSubmersible : FactStatus
  isNuclearPowered : FactStatus
  carriesRadioactiveOrToxicHarmfulSubstance : FactStatus
  isOtherDesignatedSafetyThreatVessel : FactStatus
  reportedToMsa : FactStatus
  holdsRelevantCertificates : FactStatus
  takesSpecialPreventiveMeasures : FactStatus
  acceptsMsaInstructionsAndSupervision : FactStatus
  deriving DecidableEq, Repr

/-- 第54条双输出：`(触发四类特殊外国籍船领海报告义务, 进出及通过领海全部义务合规)`。 -/
@[legal_model] structure Art54Outcome where
  specialTerritorialSeaReportRequired : FactStatus
  specialTerritorialSeaPassageCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art54ForeignSpecialVesselTerritorialSea : LegalModel (Art54Facts → Art54Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 54) "1"
      "下列外国籍船舶进出中华人民共和国领海，应当向海事管理机构报告：")
    "外国籍潜水器、核动力船、载运放射性或有毒有害物质船及其他法定危及安全船舶进出领海须向海事管理机构报告，且通过领海须持有关证书、采取特别预防措施并接受指令与监督。"
    "违反本条之行政处罚见第107条。"
    (supporting := [
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 54) "1.1" "（一）潜水器；") "第54条第1款第1项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 54) "1.2" "（二）核动力船舶；") "第54条第1款第2项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 54) "1.3" "（三）载运放射性物质或者其他有毒有害物质的船舶；") "第54条第1款第3项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 54) "1.4" "（四）法律、行政法规或者国务院规定的可能危及中华人民共和国海上交通安全的其他船舶。") "第54条第1款第4项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 54) "2"
        "前款规定的船舶通过中华人民共和国领海，应当持有有关证书，采取符合中华人民共和国法律、行政法规和规章规定的特别预防措施，并接受海事管理机构的指令和监督。")
        "第54条第2款通过领海持证、特别预防措施及接受指令监督。"
    ])
    (fun f =>
      let special := fsOr4 f.isSubmersible f.isNuclearPowered f.carriesRadioactiveOrToxicHarmfulSubstance
        f.isOtherDesignatedSafetyThreatVessel
      let trig := fsAnd3 f.isForeignFlagVessel f.enteringOrExitingTerritorialSea special
      let complied := fsAnd5 trig f.reportedToMsa f.holdsRelevantCertificates
        f.takesSpecialPreventiveMeasures f.acceptsMsaInstructionsAndSupervision
      ⟨trig, complied⟩)
    (externalFacts := ["船舶国籍、进出领海事实、四类特殊船舶属性、报告/持证/特别预防措施与指令服从事实"])

theorem art54_foreign_territorial_sea_full_spec (f : Art54Facts) :
    ((art54ForeignSpecialVesselTerritorialSea.expected f).specialTerritorialSeaReportRequired = .established ↔
      f.isForeignFlagVessel = .established ∧ f.enteringOrExitingTerritorialSea = .established ∧
      (f.isSubmersible = .established ∨ f.isNuclearPowered = .established ∨
       f.carriesRadioactiveOrToxicHarmfulSubstance = .established ∨
       f.isOtherDesignatedSafetyThreatVessel = .established)) ∧
    ((art54ForeignSpecialVesselTerritorialSea.expected f).specialTerritorialSeaReportRequired = .negated ↔
      f.isForeignFlagVessel = .negated ∨ f.enteringOrExitingTerritorialSea = .negated ∨
      (f.isSubmersible = .negated ∧ f.isNuclearPowered = .negated ∧
       f.carriesRadioactiveOrToxicHarmfulSubstance = .negated ∧
       f.isOtherDesignatedSafetyThreatVessel = .negated)) ∧
    ((art54ForeignSpecialVesselTerritorialSea.expected f).specialTerritorialSeaPassageCompliant = .established ↔
      f.isForeignFlagVessel = .established ∧ f.enteringOrExitingTerritorialSea = .established ∧
      (f.isSubmersible = .established ∨ f.isNuclearPowered = .established ∨
       f.carriesRadioactiveOrToxicHarmfulSubstance = .established ∨
       f.isOtherDesignatedSafetyThreatVessel = .established) ∧
      f.reportedToMsa = .established ∧ f.holdsRelevantCertificates = .established ∧
      f.takesSpecialPreventiveMeasures = .established ∧
      f.acceptsMsaInstructionsAndSupervision = .established) ∧
    ((art54ForeignSpecialVesselTerritorialSea.expected f).specialTerritorialSeaPassageCompliant = .negated ↔
      f.isForeignFlagVessel = .negated ∨ f.enteringOrExitingTerritorialSea = .negated ∨
      (f.isSubmersible = .negated ∧ f.isNuclearPowered = .negated ∧
       f.carriesRadioactiveOrToxicHarmfulSubstance = .negated ∧
       f.isOtherDesignatedSafetyThreatVessel = .negated) ∨
      f.reportedToMsa = .negated ∨ f.holdsRelevantCertificates = .negated ∨
      f.takesSpecialPreventiveMeasures = .negated ∨
      f.acceptsMsaInstructionsAndSupervision = .negated) := by
  simp [art54ForeignSpecialVesselTerritorialSea, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    fsAnd5_est, fsAnd5_neg, fsOr4_est, fsOr4_neg, and_assoc, or_assoc]

/-! ## 第55条：外国籍船舶进入内水许可原则、紧急避险进入但书与多部门联动通报 -/

/-- 第55条：外国籍船舶进入内水许可、紧急情况进入与同步报告/受控/多部门通报要件。 -/
@[legal_model] structure Art55Facts where
  isForeignFlagVessel : FactStatus
  entersPrcInternalWaters : FactStatus
  holdsPortEntryPermit : FactStatus
  hasEmergencyWithoutTimeForPermit : FactStatus
  madeEmergencyReportSimultaneously : FactStatus
  acceptsMsaInstructionsAndSupervision : FactStatus
  msaNotifiedCoastGuardBorderPoliceCustoms : FactStatus
  deriving DecidableEq, Repr

/-- 第55条三输出：`(进入内水本身具有合法事由, 紧急进入同步报告与服从指令合规, 海事管理机构完成海警/边检/公安/海关通报)`。 -/
@[legal_model] structure Art55Outcome where
  entryLawful : FactStatus
  emergencyEntryCompliance : FactStatus
  msaInterAgencyNoticeDuty : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art55ForeignVesselInternalWaters : LegalModel (Art55Facts → Art55Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 55) "1"
      "除依照本法规定获得进入口岸许可外，外国籍船舶不得进入中华人民共和国内水；但是，因人员病急、机件故障、遇难、避风等紧急情况未及获得许可的可以进入。")
    "外国籍船舶进入我国内水须持有进入口岸许可或符合人员病急、机件故障、遇难、避风等未及获批紧急但书；依紧急但书进入的须同时紧急报告并接受指令监督，海事管理机构须及时通报海警、边检、公安、海关等主管部门。"
    "内水定义见第117条第4款；违规进出内水处罚见第107条。"
    (supporting := [.related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 55) "2"
      "外国籍船舶因前款规定的紧急情况进入中华人民共和国内水的，应当在进入的同时向海事管理机构紧急报告，接受海事管理机构的指令和监督。海事管理机构应当及时通报管辖海域的海警机构、就近的出入境边防检查机关和当地公安机关、海关等其他主管部门。")
      "第55条第2款紧急进入同步报告、服从指令及海事通报四类机关义务。"])
    (fun f =>
      let entering := f.isForeignFlagVessel.and f.entersPrcInternalWaters
      let emergencyEntry := entering.and (f.holdsPortEntryPermit.not.and f.hasEmergencyWithoutTimeForPermit)
      ⟨entering.not.or (f.holdsPortEntryPermit.or f.hasEmergencyWithoutTimeForPermit),
       emergencyEntry.not.or (f.madeEmergencyReportSimultaneously.and f.acceptsMsaInstructionsAndSupervision),
       emergencyEntry.and f.msaNotifiedCoastGuardBorderPoliceCustoms⟩)
    (externalFacts := ["船舶国籍、进入内水事实、口岸许可、紧急情形、同步报告、服从指令及海事多部门通报事实"])

theorem art55_foreign_internal_waters_full_spec (f : Art55Facts) :
    ((art55ForeignVesselInternalWaters.expected f).entryLawful = .established ↔
      (f.isForeignFlagVessel = .negated ∨ f.entersPrcInternalWaters = .negated) ∨
      (f.holdsPortEntryPermit = .established ∨ f.hasEmergencyWithoutTimeForPermit = .established)) ∧
    ((art55ForeignVesselInternalWaters.expected f).entryLawful = .negated ↔
      (f.isForeignFlagVessel = .established ∧ f.entersPrcInternalWaters = .established) ∧
      (f.holdsPortEntryPermit = .negated ∧ f.hasEmergencyWithoutTimeForPermit = .negated)) ∧
    ((art55ForeignVesselInternalWaters.expected f).emergencyEntryCompliance = .established ↔
      (f.isForeignFlagVessel = .negated ∨ f.entersPrcInternalWaters = .negated ∨
       f.holdsPortEntryPermit = .established ∨ f.hasEmergencyWithoutTimeForPermit = .negated) ∨
      (f.madeEmergencyReportSimultaneously = .established ∧ f.acceptsMsaInstructionsAndSupervision = .established)) ∧
    ((art55ForeignVesselInternalWaters.expected f).emergencyEntryCompliance = .negated ↔
      (f.isForeignFlagVessel = .established ∧ f.entersPrcInternalWaters = .established ∧
       f.holdsPortEntryPermit = .negated ∧ f.hasEmergencyWithoutTimeForPermit = .established) ∧
      (f.madeEmergencyReportSimultaneously = .negated ∨ f.acceptsMsaInstructionsAndSupervision = .negated)) ∧
    ((art55ForeignVesselInternalWaters.expected f).msaInterAgencyNoticeDuty = .established ↔
      f.isForeignFlagVessel = .established ∧ f.entersPrcInternalWaters = .established ∧
      f.holdsPortEntryPermit = .negated ∧ f.hasEmergencyWithoutTimeForPermit = .established ∧
      f.msaNotifiedCoastGuardBorderPoliceCustoms = .established) ∧
    ((art55ForeignVesselInternalWaters.expected f).msaInterAgencyNoticeDuty = .negated ↔
      f.isForeignFlagVessel = .negated ∨ f.entersPrcInternalWaters = .negated ∨
      f.holdsPortEntryPermit = .established ∨ f.hasEmergencyWithoutTimeForPermit = .negated ∨
      f.msaNotifiedCoastGuardBorderPoliceCustoms = .negated) := by
  simp [art55ForeignVesselInternalWaters, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff, and_assoc, or_assoc]

/-! ## 第56条：军用船舶与公务船舶执行紧急任务时在保证安全前提下的规则豁免 -/

/-- 第56条：我国军用/公务船舶执行紧急任务豁免一般航行停泊作业规则的法定前提要件。 -/
@[legal_model] structure Art56Facts where
  isPrcMilitaryVesselOnMilitaryTask : FactStatus
  isPrcOfficialVesselOnOfficialDuty : FactStatus
  emergencySituation : FactStatus
  maritimeTrafficSafetyGuaranteed : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art56MilitaryOfficialEmergencyExemption : LegalModel (Art56Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 56) "1"
      "中华人民共和国军用船舶执行军事任务、公务船舶执行公务，遇有紧急情况，在保证海上交通安全的前提下，可以不受航行、停泊、作业有关规则的限制。")
    "我国军用船舶执行军事任务或公务船舶执行公务，仅在遇有紧急情况且以保证海上交通安全为前提时，方可不受一般航行停泊作业规则限制。"
    "缺“紧急情况”或“保证海上交通安全”任一前提即不触发本条豁免。"
    (fun f => fsAnd3 (f.isPrcMilitaryVesselOnMilitaryTask.or f.isPrcOfficialVesselOnOfficialDuty)
      f.emergencySituation f.maritimeTrafficSafetyGuaranteed)
    (externalFacts := ["船舶是否属我国军用/公务船并执行任务、是否遇紧急情况及是否保证海上交通安全"])

theorem art56_military_official_exemption_full_spec (f : Art56Facts) :
    (art56MilitaryOfficialEmergencyExemption.expected f = .established ↔
      (f.isPrcMilitaryVesselOnMilitaryTask = .established ∨
       f.isPrcOfficialVesselOnOfficialDuty = .established) ∧
      f.emergencySituation = .established ∧
      f.maritimeTrafficSafetyGuaranteed = .established) ∧
    (art56MilitaryOfficialEmergencyExemption.expected f = .negated ↔
      (f.isPrcMilitaryVesselOnMilitaryTask = .negated ∧
       f.isPrcOfficialVesselOnOfficialDuty = .negated) ∨
      f.emergencySituation = .negated ∨
      f.maritimeTrafficSafetyGuaranteed = .negated) := by
  simp [art56MilitaryOfficialEmergencyExemption, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    fs_or_eq_established_iff, fs_or_eq_negated_iff]

end CnLaw.Semantics.Administrative.MaritimeTrafficSafetyDisjoint.NavigationAndOperationsB
