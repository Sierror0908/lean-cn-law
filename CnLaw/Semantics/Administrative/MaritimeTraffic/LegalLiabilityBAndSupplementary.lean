import CnLaw.Semantics.Administrative.MaritimeTraffic.Common
import CnLaw.Semantics.Administrative.MaritimeTraffic.PassengerCargoTransport
import CnLaw.Semantics.Administrative.MaritimeTraffic.SearchRescueAndAccident

/-!
# 《中华人民共和国海上交通安全法》第九章下篇（第106至116条）与第十章附则（第117至122条）

覆盖《中华人民共和国海上交通安全法》（`cn_04_005`，2021年4月29日修订，2021年9月1日起施行）
第九章下篇（第106至116条）与第十章附则（第117至122条）全部17条实质规则。
注：固定镜像 `lexifina/china-law@8cfb75cfc5` 中 `法律/海上交通安全法/第113条.md` 仅存条头，本文件第113条引文
逐字核对同一镜像提交内全国人大常委会公报2021年第4号文本 `公报/全国人大常委会公报/2021/第04号/25-中华人民共和国海上交通安全法.md`。
本文件同时证成：
- 第112条“不依法履行海上救助义务，不服从海上搜救中心指挥的”析取触发 vs 合取触发双候选 `.unverified` 精确分歧定理与四象限见证；
- 第73条与第111条关于海上设施碰撞逃逸之跨条主体范围不对称定理；
- 第63条第3款与第117条第8款关于列明危险货物与未列明但具危险特性货物之跨条分区定理；
- 第122条施行日期2021-09-01精确公历边界见证。
-/

namespace CnLaw.Semantics.Administrative.MaritimeTrafficSafetyDisjoint.LegalLiabilityBAndSupplementary

open CnLaw CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.Administrative.MaritimeTrafficSafetyDisjoint
open CnLaw.Semantics.Administrative.MaritimeTrafficSafetyDisjoint.PassengerCargoTransport
open CnLaw.Semantics.Administrative.MaritimeTrafficSafetyDisjoint.SearchRescueAndAccident

/-! ## 第106条：碍航物三项违法（责改+2万–20万罚款，逾期未改正代履行及费用承担） -/

/-- 第106条：碍航物设标/报告/限期打捞违法与逾期代履行要件。 -/
@[legal_model] structure Art106Facts where
  failedWarningMarks : FactStatus
  failedObstructionReport : FactStatus
  failedClearanceWithinDeadline : FactStatus
  fineFen : Option Nat
  overdueWithoutRectification : FactStatus
  deriving DecidableEq, Repr

/-- 第106条双输出：`(责令改正并处2万-20万元罚款合档, 逾期未改正海事管理机构有权依法代履行且费用由碍航物责任人承担)`。 -/
@[legal_model] structure Art106Outcome where
  fineInBand : FactStatus
  substitutePerformanceAtOwnerExpense : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art106ObstructionLiability : LegalModel (Art106Facts → Art106Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 106) "1"
      "碍航物的所有人、经营人或者管理人有下列情形之一的，由海事管理机构责令改正，处二万元以上二十万元以下的罚款；逾期未改正的，海事管理机构有权依法实施代履行，代履行的费用由碍航物的所有人、经营人或者管理人承担：")
    "碍航物所有人、经营人或管理人未按标设警示标志、未报告五项参数或未在限定期限内打捞清除的，责令改正并处2万至20万元罚款；逾期未改正的，海事管理机构有权依法实施代履行且费用由责任人承担。"
    "对应实体义务与放弃所有权不免责见第51条。"
    (supporting := [
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 106) "1.1" "（一）未按照有关强制性标准和技术规范的要求及时设置警示标志；") "第106条第1项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 106) "1.2" "（二）未向海事管理机构报告碍航物的名称、形状、尺寸、位置和深度；") "第106条第2项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 106) "1.3" "（三）未在海事管理机构限定的期限内打捞清除碍航物。") "第106条第3项。"
    ])
    (fun f =>
      let v := fsOr3 f.failedWarningMarks f.failedObstructionReport f.failedClearanceWithinDeadline
      ⟨v.and (optBandStatus f.fineFen 2000000 20000000), v.and f.overdueWithoutRectification⟩)
    (externalFacts := ["三项碍航物违法事实、拟处罚款分数及逾期未改正事实"])

theorem art106_obstruction_liability_full_spec (f : Art106Facts) :
    ((art106ObstructionLiability.expected f).fineInBand = .established ↔
      (f.failedWarningMarks = .established ∨ f.failedObstructionReport = .established ∨
       f.failedClearanceWithinDeadline = .established) ∧
      ∃ x, f.fineFen = some x ∧ 2000000 ≤ x ∧ x ≤ 20000000) ∧
    ((art106ObstructionLiability.expected f).fineInBand = .negated ↔
      (f.failedWarningMarks = .negated ∧ f.failedObstructionReport = .negated ∧
       f.failedClearanceWithinDeadline = .negated) ∨
      ∃ x, f.fineFen = some x ∧ (x < 2000000 ∨ 20000000 < x)) ∧
    ((art106ObstructionLiability.expected f).substitutePerformanceAtOwnerExpense = .established ↔
      (f.failedWarningMarks = .established ∨ f.failedObstructionReport = .established ∨
       f.failedClearanceWithinDeadline = .established) ∧ f.overdueWithoutRectification = .established) ∧
    ((art106ObstructionLiability.expected f).substitutePerformanceAtOwnerExpense = .negated ↔
      (f.failedWarningMarks = .negated ∧ f.failedObstructionReport = .negated ∧
       f.failedClearanceWithinDeadline = .negated) ∨ f.overdueWithoutRectification = .negated) := by
  simp [art106ObstructionLiability, LegalModel.literal, fsOr3_est, fsOr3_neg,
    fs_and_eq_established_iff, fs_and_eq_negated_iff, optBandStatus_est, optBandStatus_neg]

/-! ## 第107条：外国籍船舶违法进出内水、领海（船方5万–50万、船长1万–3万） -/

/-- 第107条：外国籍船舶违规进出我国内水、领海双主体罚款要件。 -/
@[legal_model] structure Art107Facts where
  isForeignFlagVessel : FactStatus
  violatedInternalOrTerritorialSeaEntryExitRules : FactStatus
  ownerFineFen : Option Nat
  masterFineFen : Option Nat
  deriving DecidableEq, Repr

/-- 第107条双输出：`(船方5万-50万元罚款合档, 船长1万-3万元罚款合档)`。 -/
@[legal_model] structure Art107Outcome where
  ownerFineInBand : FactStatus
  masterFineInBand : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art107ForeignVesselEntryExitLiability : LegalModel (Art107Facts → Art107Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 107) "1"
      "外国籍船舶进出中华人民共和国内水、领海违反本法规定的，由海事管理机构对违法船舶的所有人、经营人或者管理人处五万元以上五十万元以下的罚款，对船长处一万元以上三万元以下的罚款。")
    "外国籍船舶进出我国内水或领海违反本法规定的，对船舶所有人/经营人/管理人处5万至50万元罚款，对船长处1万至3万元罚款。"
    "对应实体规则见第54条、第55条。"
    (fun f =>
      let v := f.isForeignFlagVessel.and f.violatedInternalOrTerritorialSeaEntryExitRules
      ⟨v.and (optBandStatus f.ownerFineFen 5000000 50000000),
       v.and (optBandStatus f.masterFineFen 1000000 3000000)⟩)
    (externalFacts := ["船舶国籍、违反进出内水领海规定事实及船方/船长拟处罚款分数"])

theorem art107_foreign_entry_exit_liability_full_spec (f : Art107Facts) :
    ((art107ForeignVesselEntryExitLiability.expected f).ownerFineInBand = .established ↔
      f.isForeignFlagVessel = .established ∧ f.violatedInternalOrTerritorialSeaEntryExitRules = .established ∧
      ∃ x, f.ownerFineFen = some x ∧ 5000000 ≤ x ∧ x ≤ 50000000) ∧
    ((art107ForeignVesselEntryExitLiability.expected f).ownerFineInBand = .negated ↔
      f.isForeignFlagVessel = .negated ∨ f.violatedInternalOrTerritorialSeaEntryExitRules = .negated ∨
      ∃ x, f.ownerFineFen = some x ∧ (x < 5000000 ∨ 50000000 < x)) ∧
    ((art107ForeignVesselEntryExitLiability.expected f).masterFineInBand = .established ↔
      f.isForeignFlagVessel = .established ∧ f.violatedInternalOrTerritorialSeaEntryExitRules = .established ∧
      ∃ x, f.masterFineFen = some x ∧ 1000000 ≤ x ∧ x ≤ 3000000) ∧
    ((art107ForeignVesselEntryExitLiability.expected f).masterFineInBand = .negated ↔
      f.isForeignFlagVessel = .negated ∨ f.violatedInternalOrTerritorialSeaEntryExitRules = .negated ∨
      ∃ x, f.masterFineFen = some x ∧ (x < 1000000 ∨ 3000000 < x)) := by
  simp [art107ForeignVesselEntryExitLiability, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, optBandStatus_est, optBandStatus_neg, and_assoc, or_assoc]

/-! ## 第108条：载运危险货物船舶三项违法（船方5万–50万、船长责任人员5千–5万、情节严重停业停航并暂扣6–12月直至吊证） -/

/-- 第108条：载运危险货物船舶三项违法及一般/情节严重制裁要件。 -/
@[legal_model] structure Art108Facts where
  unpermittedPortEntryOrBulkTransfer : FactStatus
  missingDgEmergencyPlanOrGear : FactStatus
  unsafeDgLoadingTransferOp : FactStatus
  seriousCircumstance : FactStatus
  ownerFineFen : Option Nat
  masterCrewOtherLiableFineFen : Option Nat
  crewCertSuspensionMonths : Option Nat
  deriving DecidableEq, Repr

/-- 第108条四输出：`(船方5万-50万元罚款合档, 船长/责任船员/其他责任人员5千-5万元罚款合档, 情节严重责令停止作业或者航行, 情节严重暂扣船长责任船员适任证书6-12个月合档)`。 -/
@[legal_model] structure Art108Outcome where
  ownerFineInBand : FactStatus
  personnelFineInBand : FactStatus
  seriousStopWorkOrVoyage : FactStatus
  seriousCrewSuspensionInBand : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art108DgVesselLiability : LegalModel (Art108Facts → Art108Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 108) "1"
      "载运危险货物的船舶有下列情形之一的，海事管理机构应当责令改正，对违法船舶的所有人、经营人或者管理人处五万元以上五十万元以下的罚款，对船长、责任船员或者其他责任人员，处五千元以上五万元以下的罚款；情节严重的，责令停止作业或者航行，暂扣船长、责任船员的船员适任证书六个月至十二个月，直至吊销船员适任证书：")
    "载运危险货物船舶未经许可进出港或过驳散装液体危货、未按规定编应急预案配器材、违反强制标准操作规程装卸过驳三项之一成立，责令改正并处船方5万至50万元、船长/责任船员/其他责任人员5千至5万元罚款；情节严重的责令停止作业或航行并暂扣船长责任船员适任证书6至12个月直至吊销。"
    "注意罚款对象包含“其他责任人员”，而暂扣/吊销适任证书仅针对船长、责任船员。"
    (supporting := [
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 108) "1.1" "（一）未经许可进出港口或者从事散装液体危险货物过驳作业；") "第108条第1项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 108) "1.2" "（二）未按规定编制相应的应急处置预案，配备相应的消防、应急设备和器材；") "第108条第2项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 108) "1.3" "（三）违反有关强制性标准和安全作业操作规程的要求从事危险货物装卸、过驳作业。") "第108条第3项。"
    ])
    (fun f =>
      let v := fsOr3 f.unpermittedPortEntryOrBulkTransfer f.missingDgEmergencyPlanOrGear f.unsafeDgLoadingTransferOp
      ⟨v.and (optBandStatus f.ownerFineFen 5000000 50000000),
       v.and (optBandStatus f.masterCrewOtherLiableFineFen 500000 5000000),
       v.and f.seriousCircumstance,
       fsAnd3 v f.seriousCircumstance (optBandStatus f.crewCertSuspensionMonths 6 12)⟩)
    (externalFacts := ["三项危货船舶违法事实、情节严重认定及拟处罚款分数与暂扣月数"])

theorem art108_dg_vessel_liability_full_spec (f : Art108Facts) :
    ((art108DgVesselLiability.expected f).ownerFineInBand = .established ↔
      (f.unpermittedPortEntryOrBulkTransfer = .established ∨ f.missingDgEmergencyPlanOrGear = .established ∨
       f.unsafeDgLoadingTransferOp = .established) ∧
      ∃ x, f.ownerFineFen = some x ∧ 5000000 ≤ x ∧ x ≤ 50000000) ∧
    ((art108DgVesselLiability.expected f).ownerFineInBand = .negated ↔
      (f.unpermittedPortEntryOrBulkTransfer = .negated ∧ f.missingDgEmergencyPlanOrGear = .negated ∧
       f.unsafeDgLoadingTransferOp = .negated) ∨
      ∃ x, f.ownerFineFen = some x ∧ (x < 5000000 ∨ 50000000 < x)) ∧
    ((art108DgVesselLiability.expected f).personnelFineInBand = .established ↔
      (f.unpermittedPortEntryOrBulkTransfer = .established ∨ f.missingDgEmergencyPlanOrGear = .established ∨
       f.unsafeDgLoadingTransferOp = .established) ∧
      ∃ x, f.masterCrewOtherLiableFineFen = some x ∧ 500000 ≤ x ∧ x ≤ 5000000) ∧
    ((art108DgVesselLiability.expected f).personnelFineInBand = .negated ↔
      (f.unpermittedPortEntryOrBulkTransfer = .negated ∧ f.missingDgEmergencyPlanOrGear = .negated ∧
       f.unsafeDgLoadingTransferOp = .negated) ∨
      ∃ x, f.masterCrewOtherLiableFineFen = some x ∧ (x < 500000 ∨ 5000000 < x)) ∧
    ((art108DgVesselLiability.expected f).seriousStopWorkOrVoyage = .established ↔
      (f.unpermittedPortEntryOrBulkTransfer = .established ∨ f.missingDgEmergencyPlanOrGear = .established ∨
       f.unsafeDgLoadingTransferOp = .established) ∧ f.seriousCircumstance = .established) ∧
    ((art108DgVesselLiability.expected f).seriousStopWorkOrVoyage = .negated ↔
      (f.unpermittedPortEntryOrBulkTransfer = .negated ∧ f.missingDgEmergencyPlanOrGear = .negated ∧
       f.unsafeDgLoadingTransferOp = .negated) ∨ f.seriousCircumstance = .negated) ∧
    ((art108DgVesselLiability.expected f).seriousCrewSuspensionInBand = .established ↔
      (f.unpermittedPortEntryOrBulkTransfer = .established ∨ f.missingDgEmergencyPlanOrGear = .established ∨
       f.unsafeDgLoadingTransferOp = .established) ∧ f.seriousCircumstance = .established ∧
      ∃ m, f.crewCertSuspensionMonths = some m ∧ 6 ≤ m ∧ m ≤ 12) ∧
    ((art108DgVesselLiability.expected f).seriousCrewSuspensionInBand = .negated ↔
      (f.unpermittedPortEntryOrBulkTransfer = .negated ∧ f.missingDgEmergencyPlanOrGear = .negated ∧
       f.unsafeDgLoadingTransferOp = .negated) ∨ f.seriousCircumstance = .negated ∨
      ∃ m, f.crewCertSuspensionMonths = some m ∧ (m < 6 ∨ 12 < m)) := by
  simp [art108DgVesselLiability, LegalModel.literal, fsOr3_est, fsOr3_neg, fsAnd3_est, fsAnd3_neg,
    fs_and_eq_established_iff, fs_and_eq_negated_iff, optBandStatus_est, optBandStatus_neg]

/-! ## 第109条：危险货物托运人四项违法（责令改正并处5万–30万元罚款） -/

/-- 第109条：托运人四项危险货物违法与5万–30万元罚款要件。 -/
@[legal_model] structure Art109Facts where
  failedNotifyCarrierDgDetails : FactStatus
  improperPackagingOrMissingMarksLabels : FactStatus
  concealedOrMisdeclaredDg : FactStatus
  failedSubmitUnlistedHazardProfDoc : FactStatus
  shipperFineFen : Option Nat
  deriving DecidableEq, Repr

/-- 第109条双输出：`(应当责令改正, 托运人5万-30万元罚款合档)`。 -/
@[legal_model] structure Art109Outcome where
  orderRectificationRequired : FactStatus
  shipperFineInBand : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art109DgShipperLiability : LegalModel (Art109Facts → Art109Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 109) "1"
      "托运人托运危险货物，有下列情形之一的，由海事管理机构责令改正，处五万元以上三十万元以下的罚款：")
    "托运人未通知承运人危险货物详情、未妥善包装标示、夹带或谎报普通货物、或未依法提交未列明危险特性货物专业评估文件四项之一成立，责令改正并处5万至30万元罚款。"
    "对应第63条四项实体义务。"
    (supporting := [
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 109) "1.1" "（一）未将托运的危险货物的正式名称、危险性质以及应当采取的防护措施通知承运人；") "第109条第1项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 109) "1.2" "（二）未按照有关法律、行政法规、规章以及强制性标准和技术规范的要求对危险货物妥善包装，设置明显的危险品标志和标签；") "第109条第2项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 109) "1.3" "（三）在托运的普通货物中夹带危险货物或者将危险货物谎报为普通货物托运；") "第109条第3项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 109) "1.4" "（四）未依法提交有关专业机构出具的表明该货物危险特性以及应当采取的防护措施等情况的文件。") "第109条第4项。"
    ])
    (fun f =>
      let v := fsOr4 f.failedNotifyCarrierDgDetails f.improperPackagingOrMissingMarksLabels
        f.concealedOrMisdeclaredDg f.failedSubmitUnlistedHazardProfDoc
      ⟨v, v.and (optBandStatus f.shipperFineFen 5000000 30000000)⟩)
    (externalFacts := ["四项托运人违法事实及拟处罚款分数"])

theorem art109_dg_shipper_liability_full_spec (f : Art109Facts) :
    ((art109DgShipperLiability.expected f).orderRectificationRequired = .established ↔
      f.failedNotifyCarrierDgDetails = .established ∨ f.improperPackagingOrMissingMarksLabels = .established ∨
      f.concealedOrMisdeclaredDg = .established ∨ f.failedSubmitUnlistedHazardProfDoc = .established) ∧
    ((art109DgShipperLiability.expected f).orderRectificationRequired = .negated ↔
      f.failedNotifyCarrierDgDetails = .negated ∧ f.improperPackagingOrMissingMarksLabels = .negated ∧
      f.concealedOrMisdeclaredDg = .negated ∧ f.failedSubmitUnlistedHazardProfDoc = .negated) ∧
    ((art109DgShipperLiability.expected f).shipperFineInBand = .established ↔
      (f.failedNotifyCarrierDgDetails = .established ∨ f.improperPackagingOrMissingMarksLabels = .established ∨
       f.concealedOrMisdeclaredDg = .established ∨ f.failedSubmitUnlistedHazardProfDoc = .established) ∧
      ∃ x, f.shipperFineFen = some x ∧ 5000000 ≤ x ∧ x ≤ 30000000) ∧
    ((art109DgShipperLiability.expected f).shipperFineInBand = .negated ↔
      (f.failedNotifyCarrierDgDetails = .negated ∧ f.improperPackagingOrMissingMarksLabels = .negated ∧
       f.concealedOrMisdeclaredDg = .negated ∧ f.failedSubmitUnlistedHazardProfDoc = .negated) ∨
      ∃ x, f.shipperFineFen = some x ∧ (x < 5000000 ∨ 30000000 < x)) := by
  simp [art109DgShipperLiability, LegalModel.literal, fsOr4_est, fsOr4_neg,
    fs_and_eq_established_iff, fs_and_eq_negated_iff, optBandStatus_est, optBandStatus_neg]

/-! ## 第110条：遇险或海上交通事故未报告、瞒报、谎报（一般/情节严重两档罚款与6–24月暂扣/吊证） -/

/-- 第110条：遇险或事故未报、瞒报、谎报之双档罚款与暂扣/吊证要件。 -/
@[legal_model] structure Art110Facts where
  failedDistressOrAccidentReport : FactStatus
  concealedOrFalselyReported : FactStatus
  seriousCircumstance : FactStatus
  ownerFineFen : Option Nat
  masterCrewFineFen : Option Nat
  crewCertSuspensionMonths : Option Nat
  deriving DecidableEq, Repr

/-- 第110条五输出：`(一般情节船方3千-3万罚款合档, 情节严重船方1万-10万罚款合档, 船长责任船员2千-2万罚款合档, 一般情节暂扣适任证书6-24个月合档, 情节严重吊销船长与责任船员适任证书)`。 -/
@[legal_model] structure Art110Outcome where
  ordinaryOwnerFineInBand : FactStatus
  seriousOwnerFineInBand : FactStatus
  masterCrewFineInBand : FactStatus
  ordinaryCrewSuspensionInBand : FactStatus
  seriousRevocationRequired : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art110AccidentNonReportLiability : LegalModel (Art110Facts → Art110Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 110) "1"
      "船舶、海上设施遇险或者发生海上交通事故后未履行报告义务，或者存在瞒报、谎报情形的，由海事管理机构对违法船舶、海上设施的所有人、经营人或者管理人处三千元以上三万元以下的罚款，对船长、责任船员处二千元以上二万元以下的罚款，暂扣船员适任证书六个月至二十四个月；情节严重的，对违法船舶、海上设施的所有人、经营人或者管理人处一万元以上十万元以下的罚款，吊销船长、责任船员的船员适任证书。")
    "船舶、海上设施遇险或发生海上交通事故后未报告、瞒报或谎报的，一般情节处船方3千至3万元、船长责任船员2千至2万元罚款并暂扣适任证书6至24个月；情节严重处船方1万至10万元罚款并吊销船长责任船员适任证书。"
    "注意本条明确覆盖“船舶、海上设施”两类主体，与紧邻第111条仅写“船舶”形成鲜明对照。"
    (fun f =>
      let v := f.failedDistressOrAccidentReport.or f.concealedOrFalselyReported
      ⟨fsAnd3 v f.seriousCircumstance.not (optBandStatus f.ownerFineFen 300000 3000000),
       fsAnd3 v f.seriousCircumstance (optBandStatus f.ownerFineFen 1000000 10000000),
       v.and (optBandStatus f.masterCrewFineFen 200000 2000000),
       fsAnd3 v f.seriousCircumstance.not (optBandStatus f.crewCertSuspensionMonths 6 24),
       v.and f.seriousCircumstance⟩)
    (externalFacts := ["未报告或瞒报谎报事实、情节严重认定及拟处罚款分数与暂扣月数"])

theorem art110_accident_nonreport_liability_full_spec (f : Art110Facts) :
    ((art110AccidentNonReportLiability.expected f).ordinaryOwnerFineInBand = .established ↔
      (f.failedDistressOrAccidentReport = .established ∨ f.concealedOrFalselyReported = .established) ∧
      f.seriousCircumstance = .negated ∧ ∃ x, f.ownerFineFen = some x ∧ 300000 ≤ x ∧ x ≤ 3000000) ∧
    ((art110AccidentNonReportLiability.expected f).ordinaryOwnerFineInBand = .negated ↔
      (f.failedDistressOrAccidentReport = .negated ∧ f.concealedOrFalselyReported = .negated) ∨
      f.seriousCircumstance = .established ∨ ∃ x, f.ownerFineFen = some x ∧ (x < 300000 ∨ 3000000 < x)) ∧
    ((art110AccidentNonReportLiability.expected f).seriousOwnerFineInBand = .established ↔
      (f.failedDistressOrAccidentReport = .established ∨ f.concealedOrFalselyReported = .established) ∧
      f.seriousCircumstance = .established ∧ ∃ x, f.ownerFineFen = some x ∧ 1000000 ≤ x ∧ x ≤ 10000000) ∧
    ((art110AccidentNonReportLiability.expected f).seriousOwnerFineInBand = .negated ↔
      (f.failedDistressOrAccidentReport = .negated ∧ f.concealedOrFalselyReported = .negated) ∨
      f.seriousCircumstance = .negated ∨ ∃ x, f.ownerFineFen = some x ∧ (x < 1000000 ∨ 10000000 < x)) ∧
    ((art110AccidentNonReportLiability.expected f).masterCrewFineInBand = .established ↔
      (f.failedDistressOrAccidentReport = .established ∨ f.concealedOrFalselyReported = .established) ∧
      ∃ x, f.masterCrewFineFen = some x ∧ 200000 ≤ x ∧ x ≤ 2000000) ∧
    ((art110AccidentNonReportLiability.expected f).masterCrewFineInBand = .negated ↔
      (f.failedDistressOrAccidentReport = .negated ∧ f.concealedOrFalselyReported = .negated) ∨
      ∃ x, f.masterCrewFineFen = some x ∧ (x < 200000 ∨ 2000000 < x)) ∧
    ((art110AccidentNonReportLiability.expected f).ordinaryCrewSuspensionInBand = .established ↔
      (f.failedDistressOrAccidentReport = .established ∨ f.concealedOrFalselyReported = .established) ∧
      f.seriousCircumstance = .negated ∧ ∃ m, f.crewCertSuspensionMonths = some m ∧ 6 ≤ m ∧ m ≤ 24) ∧
    ((art110AccidentNonReportLiability.expected f).ordinaryCrewSuspensionInBand = .negated ↔
      (f.failedDistressOrAccidentReport = .negated ∧ f.concealedOrFalselyReported = .negated) ∨
      f.seriousCircumstance = .established ∨ ∃ m, f.crewCertSuspensionMonths = some m ∧ (m < 6 ∨ 24 < m)) ∧
    ((art110AccidentNonReportLiability.expected f).seriousRevocationRequired = .established ↔
      (f.failedDistressOrAccidentReport = .established ∨ f.concealedOrFalselyReported = .established) ∧
      f.seriousCircumstance = .established) ∧
    ((art110AccidentNonReportLiability.expected f).seriousRevocationRequired = .negated ↔
      (f.failedDistressOrAccidentReport = .negated ∧ f.concealedOrFalselyReported = .negated) ∨
      f.seriousCircumstance = .negated) := by
  simp [art110AccidentNonReportLiability, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    fs_and_eq_established_iff, fs_and_eq_negated_iff, fs_or_eq_established_iff,
    fs_or_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff,
    optBandStatus_est, optBandStatus_neg]

/-! ## 第111条：船舶事故后逃逸（船方10万–50万、船长责任船员5千–5万并吊证终身禁考）与第73条跨条不对称证明 -/

/-- 第111条：船舶发生海上交通事故后逃逸之最严厉行政处罚要件。 -/
@[legal_model] structure Art111Facts where
  isVessel : FactStatus
  fledAfterMaritimeTrafficAccident : FactStatus
  ownerFineFen : Option Nat
  masterCrewFineFen : Option Nat
  deriving DecidableEq, Repr

/-- 第111条三输出：`(船方10万-50万元罚款合档, 船长责任船员5千-5万元罚款合档, 吊销船员适任证书且终身不得重新申请)`。 -/
@[legal_model] structure Art111Outcome where
  ownerFineInBand : FactStatus
  masterCrewFineInBand : FactStatus
  revokeAndLifetimeReapplyBan : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art111HitAndRunLiability : LegalModel (Art111Facts → Art111Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 111) "1"
      "船舶发生海上交通事故后逃逸的，由海事管理机构对违法船舶的所有人、经营人或者管理人处十万元以上五十万元以下的罚款，对船长、责任船员处五千元以上五万元以下的罚款并吊销船员适任证书，受处罚者终身不得重新申请。")
    "船舶发生海上交通事故后逃逸的，对船方处10万至50万元罚款，对船长、责任船员处5千至5万元罚款并吊销船员适任证书，受处罚者终身不得重新申请。"
    "忠实按原文限定主体为“船舶”（不含第117条第3款所称非移动式“海上设施”），与第73条同时禁止船舶和海上设施碰撞逃逸之跨条差异由下方定理显性证明并交法学复核。"
    (fun f =>
      let v := f.isVessel.and f.fledAfterMaritimeTrafficAccident
      ⟨v.and (optBandStatus f.ownerFineFen 10000000 50000000),
       v.and (optBandStatus f.masterCrewFineFen 500000 5000000),
       v⟩)
    (externalFacts := ["主体是否属第117条第2款所称船舶、是否事故后逃逸及拟处罚款分数"])

theorem art111_hit_and_run_liability_full_spec (f : Art111Facts) :
    ((art111HitAndRunLiability.expected f).ownerFineInBand = .established ↔
      f.isVessel = .established ∧ f.fledAfterMaritimeTrafficAccident = .established ∧
      ∃ x, f.ownerFineFen = some x ∧ 10000000 ≤ x ∧ x ≤ 50000000) ∧
    ((art111HitAndRunLiability.expected f).ownerFineInBand = .negated ↔
      f.isVessel = .negated ∨ f.fledAfterMaritimeTrafficAccident = .negated ∨
      ∃ x, f.ownerFineFen = some x ∧ (x < 10000000 ∨ 50000000 < x)) ∧
    ((art111HitAndRunLiability.expected f).masterCrewFineInBand = .established ↔
      f.isVessel = .established ∧ f.fledAfterMaritimeTrafficAccident = .established ∧
      ∃ x, f.masterCrewFineFen = some x ∧ 500000 ≤ x ∧ x ≤ 5000000) ∧
    ((art111HitAndRunLiability.expected f).masterCrewFineInBand = .negated ↔
      f.isVessel = .negated ∨ f.fledAfterMaritimeTrafficAccident = .negated ∨
      ∃ x, f.masterCrewFineFen = some x ∧ (x < 500000 ∨ 5000000 < x)) ∧
    ((art111HitAndRunLiability.expected f).revokeAndLifetimeReapplyBan = .established ↔
      f.isVessel = .established ∧ f.fledAfterMaritimeTrafficAccident = .established) ∧
    ((art111HitAndRunLiability.expected f).revokeAndLifetimeReapplyBan = .negated ↔
      f.isVessel = .negated ∨ f.fledAfterMaritimeTrafficAccident = .negated) := by
  simp [art111HitAndRunLiability, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, optBandStatus_est, optBandStatus_neg, and_assoc, or_assoc]

/-- 跨条主体范围不对称证明（第73条 × 第111条）：纯海上设施（非船舶，如浮动装置/浮动平台）碰撞后逃逸，依第73条构成明确违法（`unlawfulLeaveOrFleeBreach = .established`），却因第111条条文仅写“船舶”而不落入第111条10万–50万元罚款与终身禁考罚则（`revokeAndLifetimeReapplyBan = .negated`）。此结构性不对称诚实交由法学复核定性（属立法有意留白抑或立法技术疏漏）。 -/
theorem art73_art111_offshore_facility_flee_asymmetry (ownerFine masterFine : Option Nat) :
    let f73 : Art73Facts :=
      ⟨.negated, .established, .established, .negated, .negated, .negated, .established⟩
    let f111 : Art111Facts := ⟨.negated, .established, ownerFine, masterFine⟩
    (art73CollisionDuties.expected f73).unlawfulLeaveOrFleeBreach = .established ∧
    (art111HitAndRunLiability.expected f111).revokeAndLifetimeReapplyBan = .negated := by
  simp [art73CollisionDuties, art111HitAndRunLiability, LegalModel.literal]
  decide

/-! ## 第112条：不依法履行海上救助义务、不服从海上搜救中心指挥的双候选解释分歧（析取 vs 合取） -/

/-- 第112条：不依法履行海上救助义务、不服从海上搜救中心指挥要件及3万–30万元罚款与6–12个月暂扣。 -/
@[legal_model] structure Art112Facts where
  breachesStatutoryRescueDuty : FactStatus
  disobeysMrccCommand : FactStatus
  ownerFineFen : Option Nat
  crewCertSuspensionMonths : Option Nat
  deriving DecidableEq, Repr

/-- 第112条双候选触发读法并行输出：`(析取读法触发, 合取读法触发, 析取下船方3万-30万合档, 合取下船方3万-30万合档, 析取下6-12月暂扣合档, 合取下6-12月暂扣合档)`。 -/
@[legal_model] structure Art112Outcome where
  disjunctiveTrigger : FactStatus
  conjunctiveTrigger : FactStatus
  disjunctiveOwnerFineInBand : FactStatus
  conjunctiveOwnerFineInBand : FactStatus
  disjunctiveSuspensionInBand : FactStatus
  conjunctiveSuspensionInBand : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art112RescueAndMrccDisobedienceDual : LegalModel (Art112Facts → Art112Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 112) "1"
      "船舶、海上设施不依法履行海上救助义务，不服从海上搜救中心指挥的，由海事管理机构对船舶、海上设施的所有人、经营人或者管理人处三万元以上三十万元以下的罚款，暂扣船长、责任船员的船员适任证书六个月至十二个月，直至吊销船员适任证书。")
    "第112条以逗号连接“不依法履行海上救助义务，不服从海上搜救中心指挥的”而未使用“或者”亦未使用“并且”，在汉语法律文本中存在析取触发（二违其一即罚）与合取触发（二者兼备始罚）两种合理解读；本模型并行评估两种触发读法及对应3万至30万元罚款、6至12个月暂扣直至吊证后果。"
    "两项候选解释均标注 `.unverified`，不自动选边，交由法学复核结合海事执法实践裁断。"
    (methods := [.literal, .systematic, .purposive])
    (fun f =>
      let disj := f.breachesStatutoryRescueDuty.or f.disobeysMrccCommand
      let conj := f.breachesStatutoryRescueDuty.and f.disobeysMrccCommand
      let fineOk := optBandStatus f.ownerFineFen 3000000 30000000
      let suspOk := optBandStatus f.crewCertSuspensionMonths 6 12
      ⟨disj, conj, disj.and fineOk, conj.and fineOk, disj.and suspOk, conj.and suspOk⟩)
    (externalFacts := ["是否不依法履行海上救助义务、是否不服从海上搜救中心指挥及拟处罚款分数与暂扣月数"])

theorem art112_rescue_disobedience_full_spec (f : Art112Facts) :
    ((art112RescueAndMrccDisobedienceDual.expected f).disjunctiveTrigger = .established ↔
      f.breachesStatutoryRescueDuty = .established ∨ f.disobeysMrccCommand = .established) ∧
    ((art112RescueAndMrccDisobedienceDual.expected f).disjunctiveTrigger = .negated ↔
      f.breachesStatutoryRescueDuty = .negated ∧ f.disobeysMrccCommand = .negated) ∧
    ((art112RescueAndMrccDisobedienceDual.expected f).conjunctiveTrigger = .established ↔
      f.breachesStatutoryRescueDuty = .established ∧ f.disobeysMrccCommand = .established) ∧
    ((art112RescueAndMrccDisobedienceDual.expected f).conjunctiveTrigger = .negated ↔
      f.breachesStatutoryRescueDuty = .negated ∨ f.disobeysMrccCommand = .negated) ∧
    ((art112RescueAndMrccDisobedienceDual.expected f).disjunctiveOwnerFineInBand = .established ↔
      (f.breachesStatutoryRescueDuty = .established ∨ f.disobeysMrccCommand = .established) ∧
      ∃ x, f.ownerFineFen = some x ∧ 3000000 ≤ x ∧ x ≤ 30000000) ∧
    ((art112RescueAndMrccDisobedienceDual.expected f).disjunctiveOwnerFineInBand = .negated ↔
      (f.breachesStatutoryRescueDuty = .negated ∧ f.disobeysMrccCommand = .negated) ∨
      ∃ x, f.ownerFineFen = some x ∧ (x < 3000000 ∨ 30000000 < x)) ∧
    ((art112RescueAndMrccDisobedienceDual.expected f).conjunctiveOwnerFineInBand = .established ↔
      (f.breachesStatutoryRescueDuty = .established ∧ f.disobeysMrccCommand = .established) ∧
      ∃ x, f.ownerFineFen = some x ∧ 3000000 ≤ x ∧ x ≤ 30000000) ∧
    ((art112RescueAndMrccDisobedienceDual.expected f).conjunctiveOwnerFineInBand = .negated ↔
      (f.breachesStatutoryRescueDuty = .negated ∨ f.disobeysMrccCommand = .negated) ∨
      ∃ x, f.ownerFineFen = some x ∧ (x < 3000000 ∨ 30000000 < x)) ∧
    ((art112RescueAndMrccDisobedienceDual.expected f).disjunctiveSuspensionInBand = .established ↔
      (f.breachesStatutoryRescueDuty = .established ∨ f.disobeysMrccCommand = .established) ∧
      ∃ m, f.crewCertSuspensionMonths = some m ∧ 6 ≤ m ∧ m ≤ 12) ∧
    ((art112RescueAndMrccDisobedienceDual.expected f).disjunctiveSuspensionInBand = .negated ↔
      (f.breachesStatutoryRescueDuty = .negated ∧ f.disobeysMrccCommand = .negated) ∨
      ∃ m, f.crewCertSuspensionMonths = some m ∧ (m < 6 ∨ 12 < m)) ∧
    ((art112RescueAndMrccDisobedienceDual.expected f).conjunctiveSuspensionInBand = .established ↔
      (f.breachesStatutoryRescueDuty = .established ∧ f.disobeysMrccCommand = .established) ∧
      ∃ m, f.crewCertSuspensionMonths = some m ∧ 6 ≤ m ∧ m ≤ 12) ∧
    ((art112RescueAndMrccDisobedienceDual.expected f).conjunctiveSuspensionInBand = .negated ↔
      (f.breachesStatutoryRescueDuty = .negated ∨ f.disobeysMrccCommand = .negated) ∨
      ∃ m, f.crewCertSuspensionMonths = some m ∧ (m < 6 ∨ 12 < m)) := by
  simp [art112RescueAndMrccDisobedienceDual, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff,
    optBandStatus_est, optBandStatus_neg]

/-- 候选解释一（析取触发口径）：不依法履行海上救助义务与不服从海上搜救中心指挥二者具备其一即触发第112条行政处罚。 -/
@[legal_model] def art112DisjunctiveCandidate : Interpretation.Candidate Art112Facts where
  id := "cn_04_005-art112-disjunctive-trigger"
  provisionId := "cn_04_005:2021-09-01:112.1"
  methods := [.purposive, .systematic]
  basis := { kind := .statutoryText
             sourceTitle := "《海上交通安全法》第112条（目的体系口径：并列逗号作析取理解，防单方违约脱罚）"
             scopeNote := "防止在搜救中心尚未下达指挥时拒绝救助或服从部分救助却违抗指挥者免受行政处罚；待法学复核。" }
  status := .unverified
  applies := fun f => f.breachesStatutoryRescueDuty ≠ .undetermined ∧ f.disobeysMrccCommand ≠ .undetermined
  holds := fun f => (art112RescueAndMrccDisobedienceDual.expected f).disjunctiveTrigger = .established

/-- 候选解释二（合取触发口径）：依处罚法定严格文义，须同时构成不依法履行海上救助义务且不服从海上搜救中心指挥始触发第112条。 -/
@[legal_model] def art112ConjunctiveCandidate : Interpretation.Candidate Art112Facts where
  id := "cn_04_005-art112-conjunctive-trigger"
  provisionId := "cn_04_005:2021-09-01:112.1"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "《海上交通安全法》第112条（严格文义口径：未使用“或者”须双要件累积成立）"
             scopeNote := "对照第110条、第113条均显式使用“或者”而本条仅用逗号连接；待法学复核。" }
  status := .unverified
  applies := fun f => f.breachesStatutoryRescueDuty ≠ .undetermined ∧ f.disobeysMrccCommand ≠ .undetermined
  holds := fun f => (art112RescueAndMrccDisobedienceDual.expected f).conjunctiveTrigger = .established

/-- 第112条触发条件双候选解释并列结构。 -/
@[legal_auxiliary "第112条触发条件双候选解释打包结构"]
structure Art112TriggerCandidatePair where
  disjunctive : Interpretation.Candidate Art112Facts
  conjunctive : Interpretation.Candidate Art112Facts

@[legal_model] def art112TriggerCandidates : LegalModel Art112TriggerCandidatePair :=
  LegalModel.literal
    art112RescueAndMrccDisobedienceDual.reading.source
    "并列记录第112条析取触发与合取触发两项 `.unverified` 候选解释。"
    "不自动选边，交法学复核结合海事执法指导意见与裁量基准确认。"
    (methods := [.literal, .systematic, .purposive])
    ⟨art112DisjunctiveCandidate, art112ConjunctiveCandidate⟩

/-- 第112条双候选解释精确分歧域全称定理：在事实已核定域内，两项候选严格分歧当且仅当“不履行救助义务”与“不服从搜救中心指挥”恰有一项成立而另一项否定。 -/
theorem art112_rescue_disobey_dual_disagreement_full_spec (f : Art112Facts)
    (h1 : f.breachesStatutoryRescueDuty ≠ .undetermined)
    (h2 : f.disobeysMrccCommand ≠ .undetermined) :
    (art112TriggerCandidates.expected.disjunctive.holds f ↔
      f.breachesStatutoryRescueDuty = .established ∨ f.disobeysMrccCommand = .established) ∧
    (art112TriggerCandidates.expected.conjunctive.holds f ↔
      f.breachesStatutoryRescueDuty = .established ∧ f.disobeysMrccCommand = .established) ∧
    (((art112TriggerCandidates.expected.disjunctive.holds f ∧
       ¬ art112TriggerCandidates.expected.conjunctive.holds f) ∨
      (art112TriggerCandidates.expected.conjunctive.holds f ∧
       ¬ art112TriggerCandidates.expected.disjunctive.holds f)) ↔
      (f.breachesStatutoryRescueDuty = .established ∧ f.disobeysMrccCommand = .negated) ∨
      (f.breachesStatutoryRescueDuty = .negated ∧ f.disobeysMrccCommand = .established)) := by
  cases ha : f.breachesStatutoryRescueDuty <;> cases hb : f.disobeysMrccCommand <;>
    (simp_all [art112TriggerCandidates, art112DisjunctiveCandidate, art112ConjunctiveCandidate,
      art112RescueAndMrccDisobedienceDual, LegalModel.literal]; try decide)

/-- 第112条四象限非重言见证：仅拒救助分歧、仅抗指挥分歧、双违同成、双守同否。 -/
theorem art112_rescue_disobey_nontautological_witnesses :
    let onlyRescueBreach : Art112Facts := ⟨.established, .negated, some 5000000, some 6⟩
    let onlyDisobey : Art112Facts := ⟨.negated, .established, some 5000000, some 6⟩
    let bothBreach : Art112Facts := ⟨.established, .established, some 5000000, some 6⟩
    let neitherBreach : Art112Facts := ⟨.negated, .negated, some 5000000, some 6⟩
    ((art112RescueAndMrccDisobedienceDual.expected onlyRescueBreach).disjunctiveTrigger = .established ∧
     (art112RescueAndMrccDisobedienceDual.expected onlyRescueBreach).conjunctiveTrigger = .negated) ∧
    ((art112RescueAndMrccDisobedienceDual.expected onlyDisobey).disjunctiveTrigger = .established ∧
     (art112RescueAndMrccDisobedienceDual.expected onlyDisobey).conjunctiveTrigger = .negated) ∧
    ((art112RescueAndMrccDisobedienceDual.expected bothBreach).disjunctiveTrigger = .established ∧
     (art112RescueAndMrccDisobedienceDual.expected bothBreach).conjunctiveTrigger = .established) ∧
    ((art112RescueAndMrccDisobedienceDual.expected neitherBreach).disjunctiveTrigger = .negated ∧
     (art112RescueAndMrccDisobedienceDual.expected neitherBreach).conjunctiveTrigger = .negated) := by
  decide

/-! ## 第113条：拒绝阻碍海事监督检查或接受检查时弄虚作假（2千–2万罚款、6–24个月暂扣直至吊证） -/

/-- 第113条：拒绝阻碍海事管理机构监督检查或弄虚作假要件（原文逐字核对全国人大常委会公报2021年第4号）。 -/
@[legal_model] structure Art113Facts where
  refusesOrObstructsMsaSupervision : FactStatus
  falsifiesDuringMsaSupervision : FactStatus
  fineFen : Option Nat
  crewCertSuspensionMonths : Option Nat
  deriving DecidableEq, Repr

/-- 第113条双输出：`(2千-2万元罚款合档, 暂扣船长责任船员适任证书6-24个月合档直至吊销)`。 -/
@[legal_model] structure Art113Outcome where
  fineInBand : FactStatus
  crewSuspensionInBand : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art113SupervisionObstructionLiability : LegalModel (Art113Facts → Art113Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 113) "1"
      "有关单位、个人拒绝、阻碍海事管理机构监督检查，或者在接受监督检查时弄虚作假的，由海事管理机构处二千元以上二万元以下的罚款，暂扣船长、责任船员的船员适任证书六个月至二十四个月，直至吊销船员适任证书。")
    "拒绝、阻碍海事管理机构监督检查或在接受监督检查时弄虚作假的，处2千至2万元罚款并暂扣船长、责任船员适任证书6至24个月直至吊销。"
    "原文逐字核对同一镜像提交 `8cfb75cfc5` 内全国人大常委会公报2021年第4号全本（该镜像拆分单条文件仅含条头）。"
    (fun f =>
      let v := f.refusesOrObstructsMsaSupervision.or f.falsifiesDuringMsaSupervision
      ⟨v.and (optBandStatus f.fineFen 200000 2000000),
       v.and (optBandStatus f.crewCertSuspensionMonths 6 24)⟩)
    (externalFacts := ["拒绝阻碍监督检查或弄虚作假事实及拟处罚款分数与暂扣月数"])

theorem art113_supervision_obstruction_liability_full_spec (f : Art113Facts) :
    ((art113SupervisionObstructionLiability.expected f).fineInBand = .established ↔
      (f.refusesOrObstructsMsaSupervision = .established ∨ f.falsifiesDuringMsaSupervision = .established) ∧
      ∃ x, f.fineFen = some x ∧ 200000 ≤ x ∧ x ≤ 2000000) ∧
    ((art113SupervisionObstructionLiability.expected f).fineInBand = .negated ↔
      (f.refusesOrObstructsMsaSupervision = .negated ∧ f.falsifiesDuringMsaSupervision = .negated) ∨
      ∃ x, f.fineFen = some x ∧ (x < 200000 ∨ 2000000 < x)) ∧
    ((art113SupervisionObstructionLiability.expected f).crewSuspensionInBand = .established ↔
      (f.refusesOrObstructsMsaSupervision = .established ∨ f.falsifiesDuringMsaSupervision = .established) ∧
      ∃ m, f.crewCertSuspensionMonths = some m ∧ 6 ≤ m ∧ m ≤ 24) ∧
    ((art113SupervisionObstructionLiability.expected f).crewSuspensionInBand = .negated ↔
      (f.refusesOrObstructsMsaSupervision = .negated ∧ f.falsifiesDuringMsaSupervision = .negated) ∨
      ∃ m, f.crewCertSuspensionMonths = some m ∧ (m < 6 ∨ 24 < m)) := by
  simp [art113SupervisionObstructionLiability, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff,
    optBandStatus_est, optBandStatus_neg]

/-! ## 第114条：监管部门工作人员滥用职权、玩忽职守、徇私舞弊处分责任 -/

/-- 第114条：交通运输、海事及其他有关部门工作人员渎职处分要件。 -/
@[legal_model] structure Art114Facts where
  isTransportMsaOrRelatedStaff : FactStatus
  abuseOfPower : FactStatus
  derelictionOfDuty : FactStatus
  malpracticeForPersonalGain : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art114OfficialDisciplinaryLiability : LegalModel (Art114Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 114) "1"
      "交通运输主管部门、海事管理机构及其他有关部门的工作人员违反本法规定，滥用职权、玩忽职守、徇私舞弊的，依法给予处分。")
    "交通运输主管部门、海事管理机构及其他有关部门工作人员滥用职权、玩忽职守或徇私舞弊三项之一成立即依法给予处分。"
    "构成犯罪的另依第116条追究刑事责任。"
    (fun f => f.isTransportMsaOrRelatedStaff.and (fsOr3 f.abuseOfPower f.derelictionOfDuty f.malpracticeForPersonalGain))
    (externalFacts := ["主体是否属交通运输/海事/其他有关部门工作人员及三类渎职行为事实"])

theorem art114_official_discipline_full_spec (f : Art114Facts) :
    (art114OfficialDisciplinaryLiability.expected f = .established ↔
      f.isTransportMsaOrRelatedStaff = .established ∧
      (f.abuseOfPower = .established ∨ f.derelictionOfDuty = .established ∨
       f.malpracticeForPersonalGain = .established)) ∧
    (art114OfficialDisciplinaryLiability.expected f = .negated ↔
      f.isTransportMsaOrRelatedStaff = .negated ∨
      (f.abuseOfPower = .negated ∧ f.derelictionOfDuty = .negated ∧
       f.malpracticeForPersonalGain = .negated)) := by
  simp [art114OfficialDisciplinaryLiability, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fsOr3_est, fsOr3_neg]

/-! ## 第115条：海上交通事故引发民事纠纷之仲裁或诉讼救济途径 -/

/-- 第115条：海上交通事故民事纠纷仲裁或诉讼双轨途径要件。 -/
@[legal_model] structure Art115Facts where
  civilDisputeFromMaritimeTrafficAccident : FactStatus
  hasValidArbitrationAgreement : FactStatus
  deriving DecidableEq, Repr

/-- 第115条双输出：`(可依法申请仲裁, 可依法向人民法院提起诉讼)`。 -/
@[legal_model] structure Art115Outcome where
  arbitrationRouteAvailable : FactStatus
  litigationRouteAvailable : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art115CivilDisputeResolution : LegalModel (Art115Facts → Art115Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 115) "1"
      "因海上交通事故引发民事纠纷的，当事人可以依法申请仲裁或者向人民法院提起诉讼。")
    "因海上交通事故引发民事纠纷时，当事人存在有效仲裁协议的可依法申请仲裁，无有效仲裁协议的可依法向人民法院提起诉讼。"
    "仲裁与诉讼衔接具体规则受《仲裁法》《海事诉讼特别程序法》规范。"
    (fun f =>
      ⟨f.civilDisputeFromMaritimeTrafficAccident.and f.hasValidArbitrationAgreement,
       f.civilDisputeFromMaritimeTrafficAccident.and f.hasValidArbitrationAgreement.not⟩)
    (externalFacts := ["是否因海上交通事故引发民事纠纷及是否存在有效仲裁协议"])

theorem art115_civil_dispute_full_spec (f : Art115Facts) :
    ((art115CivilDisputeResolution.expected f).arbitrationRouteAvailable = .established ↔
      f.civilDisputeFromMaritimeTrafficAccident = .established ∧ f.hasValidArbitrationAgreement = .established) ∧
    ((art115CivilDisputeResolution.expected f).arbitrationRouteAvailable = .negated ↔
      f.civilDisputeFromMaritimeTrafficAccident = .negated ∨ f.hasValidArbitrationAgreement = .negated) ∧
    ((art115CivilDisputeResolution.expected f).litigationRouteAvailable = .established ↔
      f.civilDisputeFromMaritimeTrafficAccident = .established ∧ f.hasValidArbitrationAgreement = .negated) ∧
    ((art115CivilDisputeResolution.expected f).litigationRouteAvailable = .negated ↔
      f.civilDisputeFromMaritimeTrafficAccident = .negated ∨ f.hasValidArbitrationAgreement = .established) := by
  simp [art115CivilDisputeResolution, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第116条：治安管理处罚、民事赔偿责任与刑事责任三轨并行衔接 -/

/-- 第116条：违反本法并行触发治安、民事与刑事责任要件。 -/
@[legal_model] structure Art116Facts where
  violatedThisLaw : FactStatus
  constitutesPublicSecurityOffense : FactStatus
  causedPersonalOrPropertyDamage : FactStatus
  constitutesCrime : FactStatus
  deriving DecidableEq, Repr

/-- 第116条三输出：`(依法给予治安管理处罚, 依法承担民事责任, 依法追究刑事责任)`。 -/
@[legal_model] structure Art116Outcome where
  publicSecurityPenaltyApplies : FactStatus
  civilLiabilityApplies : FactStatus
  criminalLiabilityApplies : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art116ParallelLiabilities : LegalModel (Art116Facts → Art116Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 116) "1"
      "违反本法规定，构成违反治安管理行为的，依法给予治安管理处罚；造成人身、财产损害的，依法承担民事责任；构成犯罪的，依法追究刑事责任。")
    "违反本法规定时，分别根据是否构成违反治安管理行为、是否造成人身财产损害及是否构成犯罪并行衔接治安管理处罚、民事责任与刑事责任。"
    "三条责任轨道互不排斥。"
    (fun f =>
      ⟨f.violatedThisLaw.and f.constitutesPublicSecurityOffense,
       f.violatedThisLaw.and f.causedPersonalOrPropertyDamage,
       f.violatedThisLaw.and f.constitutesCrime⟩)
    (externalFacts := ["是否违反本法及治安违法、人身财产损害与刑事犯罪构成要件核查事实"])

theorem art116_parallel_liabilities_full_spec (f : Art116Facts) :
    ((art116ParallelLiabilities.expected f).publicSecurityPenaltyApplies = .established ↔
      f.violatedThisLaw = .established ∧ f.constitutesPublicSecurityOffense = .established) ∧
    ((art116ParallelLiabilities.expected f).publicSecurityPenaltyApplies = .negated ↔
      f.violatedThisLaw = .negated ∨ f.constitutesPublicSecurityOffense = .negated) ∧
    ((art116ParallelLiabilities.expected f).civilLiabilityApplies = .established ↔
      f.violatedThisLaw = .established ∧ f.causedPersonalOrPropertyDamage = .established) ∧
    ((art116ParallelLiabilities.expected f).civilLiabilityApplies = .negated ↔
      f.violatedThisLaw = .negated ∨ f.causedPersonalOrPropertyDamage = .negated) ∧
    ((art116ParallelLiabilities.expected f).criminalLiabilityApplies = .established ↔
      f.violatedThisLaw = .established ∧ f.constitutesCrime = .established) ∧
    ((art116ParallelLiabilities.expected f).criminalLiabilityApplies = .negated ↔
      f.violatedThisLaw = .negated ∨ f.constitutesCrime = .negated) := by
  simp [art116ParallelLiabilities, LegalModel.literal, fs_and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第117条：八项法定用语界定（含海上设施排除港口设施、施工作业排除航道养护疏浚、列明危险货物界定） -/

/-- 第117条：本法八项法定用语核心界定与明示除外要件。 -/
@[legal_model] structure Art117Facts where
  isFixedOrFloatingWaterStructureOrPlatform : FactStatus
  isPortFacilitySuchAsWharfOrBreakwater : FactStatus
  isWaterwayConstructionOrDredgingOrSalvageOrBlast : FactStatus
  isChannelMaintenanceDredging : FactStatus
  listedOnImdgAndNationalDgList : FactStatus
  hasHazardAndNeedsSpecialProtection : FactStatus
  deriving DecidableEq, Repr

/-- 第117条三输出：`(构成第117条第3款所称“海上设施”且排除码头防波堤等港口设施, 构成第117条第5款所称“施工作业”且排除航道养护疏浚, 构成第117条第8款所称“危险货物”)`。 -/
@[legal_model] structure Art117Outcome where
  isOffshoreFacility : FactStatus
  isConstructionOperation : FactStatus
  isStatutoryDangerousGoods : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art117StatutoryDefinitions : LegalModel (Art117Facts → Art117Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 117) "1" "本法下列用语的含义是：")
    "第117条界定船舶、海上设施（明文排除码头、防波堤等港口设施）、内水、施工作业（明文排除航道养护疏浚）、海上交通事故、海上险情、危险货物（限于国际海上危险货物运输规则和国家危险货物品名表列明且具危害需特别防护之货物）与海上渡口八项法定概念。"
    "全部八项术语原文作为辅助法源逐字挂接；按法律术语相对性原则，上述定义严格限于本法作用域。"
    (supporting := [
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 117) "2"
        "船舶，是指各类排水或者非排水的船、艇、筏、水上飞行器、潜水器、移动式平台以及其他移动式装置。") "第117条第2款船舶定义。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 117) "3"
        "海上设施，是指水上水下各种固定或者浮动建筑、装置和固定平台，但是不包括码头、防波堤等港口设施。") "第117条第3款海上设施定义及港口设施除外。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 117) "4"
        "内水，是指中华人民共和国领海基线向陆地一侧至海岸线的海域。") "第117条第4款内水定义。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 117) "5"
        "施工作业，是指勘探、采掘、爆破，构筑、维修、拆除水上水下构筑物或者设施，航道建设、疏浚（航道养护疏浚除外）作业，打捞沉船沉物。") "第117条第5款施工作业定义及航道养护疏浚除外。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 117) "6"
        "海上交通事故，是指船舶、海上设施在航行、停泊、作业过程中发生的，由于碰撞、搁浅、触礁、触碰、火灾、风灾、浪损、沉没等原因造成人员伤亡或者财产损失的事故。") "第117条第6款海上交通事故定义。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 117) "7"
        "海上险情，是指对海上生命安全、水域环境构成威胁，需立即采取措施规避、控制、减轻和消除的各种情形。") "第117条第7款海上险情定义。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 117) "8"
        "危险货物，是指国际海上危险货物运输规则和国家危险货物品名表上列明的，易燃、易爆、有毒、有腐蚀性、有放射性、有污染危害性等，在船舶载运过程中可能造成人身伤害、财产损失或者环境污染而需要采取特别防护措施的货物。") "第117条第8款危险货物定义。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 117) "9"
        "海上渡口，是指海上岛屿之间、海上岛屿与大陆之间，以及隔海相望的大陆与大陆之间，专用于渡船渡运人员、行李、车辆的交通基础设施。") "第117条第9款海上渡口定义。"
    ])
    (fun f =>
      ⟨f.isFixedOrFloatingWaterStructureOrPlatform.and f.isPortFacilitySuchAsWharfOrBreakwater.not,
       f.isWaterwayConstructionOrDredgingOrSalvageOrBlast.and f.isChannelMaintenanceDredging.not,
       f.listedOnImdgAndNationalDgList.and f.hasHazardAndNeedsSpecialProtection⟩)
    (externalFacts := ["设施构筑物类型、是否属港口设施、是否属航道养护疏浚及是否列明于国际/国家危险货物品名表"])

theorem art117_statutory_definitions_full_spec (f : Art117Facts) :
    ((art117StatutoryDefinitions.expected f).isOffshoreFacility = .established ↔
      f.isFixedOrFloatingWaterStructureOrPlatform = .established ∧
      f.isPortFacilitySuchAsWharfOrBreakwater = .negated) ∧
    ((art117StatutoryDefinitions.expected f).isOffshoreFacility = .negated ↔
      f.isFixedOrFloatingWaterStructureOrPlatform = .negated ∨
      f.isPortFacilitySuchAsWharfOrBreakwater = .established) ∧
    ((art117StatutoryDefinitions.expected f).isConstructionOperation = .established ↔
      f.isWaterwayConstructionOrDredgingOrSalvageOrBlast = .established ∧
      f.isChannelMaintenanceDredging = .negated) ∧
    ((art117StatutoryDefinitions.expected f).isConstructionOperation = .negated ↔
      f.isWaterwayConstructionOrDredgingOrSalvageOrBlast = .negated ∨
      f.isChannelMaintenanceDredging = .established) ∧
    ((art117StatutoryDefinitions.expected f).isStatutoryDangerousGoods = .established ↔
      f.listedOnImdgAndNationalDgList = .established ∧ f.hasHazardAndNeedsSpecialProtection = .established) ∧
    ((art117StatutoryDefinitions.expected f).isStatutoryDangerousGoods = .negated ↔
      f.listedOnImdgAndNationalDgList = .negated ∨ f.hasHazardAndNeedsSpecialProtection = .negated) := by
  simp [art117StatutoryDefinitions, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 跨条分区证明（第63条第3款 × 第117条第8款）：未列明于IMDG规则与国家危险货物品名表但具有危险特性的货物，虽不落入第117条第8款“危险货物”列明定义（`isStatutoryDangerousGoods = .negated`），却单独触发第63条第3款托运人提交专业机构危险特性与防护文件义务（缺文件则 `unlistedHazardDocCompliant = .negated`）。 -/
theorem art63_art117_listed_vs_unlisted_dangerous_cargo :
    let f117 : Art117Facts := ⟨.negated, .negated, .negated, .negated, .negated, .established⟩
    let f63NoDoc : Art63Facts := ⟨.negated, .established, .established, .established, .negated, .negated⟩
    let f63WithDoc : Art63Facts := ⟨.negated, .established, .established, .established, .negated, .established⟩
    (art117StatutoryDefinitions.expected f117).isStatutoryDangerousGoods = .negated ∧
    (art63DangerousGoodsShipperDuties.expected f63NoDoc).unlistedHazardDocCompliant = .negated ∧
    (art63DangerousGoodsShipperDuties.expected f63WithDoc).unlistedHazardDocCompliant = .established := by
  decide

/-! ## 第118条：公务船、体育运动船、渔业船（渔政与海事管辖分界）及海上油气生产设施特别管理 -/

/-- 第118条：体育运动船、渔业船与海上油气设施管辖分工要件。 -/
@[legal_model] structure Art118Facts where
  isSportsVesselInTrainingOrCompetition : FactStatus
  isFishingMatterInPara3Scope : FactStatus
  otherLawOrStateCouncilOverridesFishingAccident : FactStatus
  isFishingVesselOutsidePara3 : FactStatus
  isFishingVesselInspection : FactStatus
  deriving DecidableEq, Repr

/-- 第118条三输出：`(体育主管部门负责训练比赛期间体育船安全监管, 县级以上渔业渔政主管部门负责第3款所列渔业事项含但书排除, 海事管理机构负责其余渔船安全管理及渔船检验监督)`。 -/
@[legal_model] structure Art118Outcome where
  sportsDeptSupervises : FactStatus
  fisheryDeptSupervises : FactStatus
  msaSupervisesFishingRemainderOrInspection : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art118SpecialVesselJurisdictions : LegalModel (Art118Facts → Art118Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 118) "3"
      "渔业船员、渔业无线电、渔业航标的监督管理，渔业船舶的登记管理，渔港水域内的海上交通安全管理，渔业船舶（含外国籍渔业船舶）之间交通事故的调查处理，由县级以上人民政府渔业渔政主管部门负责。法律、行政法规或者国务院对渔业船舶之间交通事故的调查处理另有规定的，从其规定。")
    "第118条切分公务船、体育运动船（训练比赛期间由体育主管部门监管）、渔业船舶（第3款列明事项含含外籍渔船间交通事故归渔业渔政部门但受另有规定但书约束，其余安全管理及渔船检验归海事管理机构）及海上油气生产设施检验特别规定。"
    "全部五款原文均挂接为法源，严禁将渔业船舶检验或渔港外商渔碰撞事故误归渔业渔政部门。"
    (supporting := [
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 118) "1"
        "公务船舶检验、船员配备的具体办法由国务院交通运输主管部门会同有关主管部门另行制定。") "第118条第1款公务船舶另行制定办法。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 118) "2"
        "体育运动船舶的登记、检验办法由国务院体育主管部门另行制定。训练、比赛期间的体育运动船舶的海上交通安全监督管理由体育主管部门负责。") "第118条第2款体育运动船舶管理。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 118) "4"
        "除前款规定外，渔业船舶的海上交通安全管理由海事管理机构负责。渔业船舶的检验及其监督管理，由海事管理机构依照有关法律、行政法规的规定执行。") "第118条第4款其余渔船安全与渔船检验归海事。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 118) "5"
        "浮式储油装置等海上石油、天然气生产设施的检验适用有关法律、行政法规的规定。") "第118条第5款海上油气生产设施检验。"
    ])
    (fun f =>
      ⟨f.isSportsVesselInTrainingOrCompetition,
       f.isFishingMatterInPara3Scope.and f.otherLawOrStateCouncilOverridesFishingAccident.not,
       f.isFishingVesselOutsidePara3.or f.isFishingVesselInspection⟩)
    (externalFacts := ["船舶类别、训练比赛状态、是否属第3款渔业事项、是否存在另有规定及是否属渔船检验"])

theorem art118_special_vessel_jurisdictions_full_spec (f : Art118Facts) :
    ((art118SpecialVesselJurisdictions.expected f).sportsDeptSupervises = .established ↔
      f.isSportsVesselInTrainingOrCompetition = .established) ∧
    ((art118SpecialVesselJurisdictions.expected f).sportsDeptSupervises = .negated ↔
      f.isSportsVesselInTrainingOrCompetition = .negated) ∧
    ((art118SpecialVesselJurisdictions.expected f).fisheryDeptSupervises = .established ↔
      f.isFishingMatterInPara3Scope = .established ∧ f.otherLawOrStateCouncilOverridesFishingAccident = .negated) ∧
    ((art118SpecialVesselJurisdictions.expected f).fisheryDeptSupervises = .negated ↔
      f.isFishingMatterInPara3Scope = .negated ∨ f.otherLawOrStateCouncilOverridesFishingAccident = .established) ∧
    ((art118SpecialVesselJurisdictions.expected f).msaSupervisesFishingRemainderOrInspection = .established ↔
      f.isFishingVesselOutsidePara3 = .established ∨ f.isFishingVesselInspection = .established) ∧
    ((art118SpecialVesselJurisdictions.expected f).msaSupervisesFishingRemainderOrInspection = .negated ↔
      f.isFishingVesselOutsidePara3 = .negated ∧ f.isFishingVesselInspection = .negated) := by
  simp [art118SpecialVesselJurisdictions, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第119条：中央军委军事管辖办法、涉军用船舶行动事先征求意见及军事运输便利保障 -/

/-- 第119条：军事管辖区管理归属、海事涉军行为事先征求意见与军事运输通报便利要件。 -/
@[legal_model] structure Art119Facts where
  isMilitaryZoneVesselNavAidOrMilitaryOp : FactStatus
  msaDesignatingZoneFerryOrPermittingConstruction : FactStatus
  mayAffectMilitaryVesselReadinessTrainingOrDuty : FactStatus
  specialNeedForMilitaryTransportTask : FactStatus
  militaryNotifiedMsaTimely : FactStatus
  deriving DecidableEq, Repr

/-- 第119条三输出：`(由中央军事委员会另行制定管理办法, 海事管理机构须事先征求有关军事机关意见, 海事管理机构须给予军事运输必要便利)`。 -/
@[legal_model] structure Art119Outcome where
  cmcSeparateManagementApplies : FactStatus
  priorMilitaryConsultationRequired : FactStatus
  msaMilitaryTransportFacilitationDuty : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art119MilitaryMaritimeCoordination : LegalModel (Art119Facts → Art119Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 119) "1"
      "海上军事管辖区和军用船舶、海上设施的内部海上交通安全管理，军用航标的设立和管理，以及为军事目的进行作业或者水上水下活动的管理，由中央军事委员会另行制定管理办法。")
    "第119条明确海上军事管辖区与军用航标等由中央军委另行制定管理办法；海事管理机构划定功能区/特定水域/渡运线路或施工作业许可可能影响军用船舶战备训练执勤的须事先征求有关军事机关意见；涉军事运输特殊需要并经军事机关及时通报的海事管理机构须给予必要便利。"
    "涉及国防交通、军事设施保护的另依第4款执行有关法律规定。"
    (supporting := [
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 119) "2"
        "划定、调整海上交通功能区或者领海内特定水域，划定海上渡口的渡运线路，许可海上施工作业，可能对军用船舶的战备、训练、执勤等行动造成影响的，海事管理机构应当事先征求有关军事机关的意见。") "第119条第2款事先征求军事机关意见。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 119) "3"
        "执行军事运输任务有特殊需要的，有关军事机关应当及时向海事管理机构通报相关信息。海事管理机构应当给予必要的便利。") "第119条第3款军事运输通报与便利。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 119) "4"
        "海上交通安全管理涉及国防交通、军事设施保护的，依照有关法律的规定执行。") "第119条第4款国防交通与军事设施保护法律转致。"
    ])
    (fun f =>
      ⟨f.isMilitaryZoneVesselNavAidOrMilitaryOp,
       f.msaDesignatingZoneFerryOrPermittingConstruction.and f.mayAffectMilitaryVesselReadinessTrainingOrDuty,
       f.specialNeedForMilitaryTransportTask.and f.militaryNotifiedMsaTimely⟩)
    (externalFacts := ["是否属军事管辖事项、海事拟作决策是否影响军船行动及军事运输通报事实"])

theorem art119_military_coordination_full_spec (f : Art119Facts) :
    ((art119MilitaryMaritimeCoordination.expected f).cmcSeparateManagementApplies = .established ↔
      f.isMilitaryZoneVesselNavAidOrMilitaryOp = .established) ∧
    ((art119MilitaryMaritimeCoordination.expected f).cmcSeparateManagementApplies = .negated ↔
      f.isMilitaryZoneVesselNavAidOrMilitaryOp = .negated) ∧
    ((art119MilitaryMaritimeCoordination.expected f).priorMilitaryConsultationRequired = .established ↔
      f.msaDesignatingZoneFerryOrPermittingConstruction = .established ∧
      f.mayAffectMilitaryVesselReadinessTrainingOrDuty = .established) ∧
    ((art119MilitaryMaritimeCoordination.expected f).priorMilitaryConsultationRequired = .negated ↔
      f.msaDesignatingZoneFerryOrPermittingConstruction = .negated ∨
      f.mayAffectMilitaryVesselReadinessTrainingOrDuty = .negated) ∧
    ((art119MilitaryMaritimeCoordination.expected f).msaMilitaryTransportFacilitationDuty = .established ↔
      f.specialNeedForMilitaryTransportTask = .established ∧ f.militaryNotifiedMsaTimely = .established) ∧
    ((art119MilitaryMaritimeCoordination.expected f).msaMilitaryTransportFacilitationDuty = .negated ↔
      f.specialNeedForMilitaryTransportTask = .negated ∨ f.militaryNotifiedMsaTimely = .negated) := by
  simp [art119MilitaryMaritimeCoordination, LegalModel.literal, fs_and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第120条：外国籍公务船舶在领海违法与外国籍军用船舶在管辖海域内管理转致 -/

/-- 第120条：外国籍公务船舶与外国籍军用船舶特别法转致要件。 -/
@[legal_model] structure Art120Facts where
  isForeignOfficialVesselInTerritorialSea : FactStatus
  violatedPrcLawsOrAdminRegs : FactStatus
  isForeignMilitaryVesselInPrcWaters : FactStatus
  deriving DecidableEq, Repr

/-- 第120条双输出：`(依照有关法律、行政法规的规定处理外国籍公务船舶违法, 适用有关法律的规定管理外国籍军用船舶)`。 -/
@[legal_model] structure Art120Outcome where
  foreignOfficialVesselHandledPerLawAndRegs : FactStatus
  foreignMilitaryVesselGovernedByRelevantLaws : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art120ForeignOfficialAndMilitaryVessels : LegalModel (Art120Facts → Art120Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 120) "1"
      "外国籍公务船舶在中华人民共和国领海航行、停泊、作业，违反中华人民共和国法律、行政法规的，依照有关法律、行政法规的规定处理。")
    "外国籍公务船舶在我国领海违反我国法律法规的依照有关法律、行政法规处理；管辖海域内外国籍军用船舶的管理适用有关法律（法律层级，不含行政法规单独创设）规定。"
    "注意第1款转致“有关法律、行政法规”，第2款仅转致“有关法律”。"
    (supporting := [.related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 120) "2"
      "在中华人民共和国管辖海域内的外国籍军用船舶的管理，适用有关法律的规定。") "第120条第2款外国籍军用船舶管理转致。"])
    (fun f =>
      ⟨f.isForeignOfficialVesselInTerritorialSea.and f.violatedPrcLawsOrAdminRegs,
       f.isForeignMilitaryVesselInPrcWaters⟩)
    (externalFacts := ["船舶是否属外国籍公务船或军用船、所在海域及违法事实"])

theorem art120_foreign_official_military_full_spec (f : Art120Facts) :
    ((art120ForeignOfficialAndMilitaryVessels.expected f).foreignOfficialVesselHandledPerLawAndRegs = .established ↔
      f.isForeignOfficialVesselInTerritorialSea = .established ∧ f.violatedPrcLawsOrAdminRegs = .established) ∧
    ((art120ForeignOfficialAndMilitaryVessels.expected f).foreignOfficialVesselHandledPerLawAndRegs = .negated ↔
      f.isForeignOfficialVesselInTerritorialSea = .negated ∨ f.violatedPrcLawsOrAdminRegs = .negated) ∧
    ((art120ForeignOfficialAndMilitaryVessels.expected f).foreignMilitaryVesselGovernedByRelevantLaws = .established ↔
      f.isForeignMilitaryVesselInPrcWaters = .established) ∧
    ((art120ForeignOfficialAndMilitaryVessels.expected f).foreignMilitaryVesselGovernedByRelevantLaws = .negated ↔
      f.isForeignMilitaryVesselInPrcWaters = .negated) := by
  simp [art120ForeignOfficialAndMilitaryVessels, LegalModel.literal, fs_and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第121条：国际条约优先适用及中华人民共和国声明保留条款除外 -/

/-- 第121条：国际条约与本法冲突时优先适用规则及保留条款除外要件。 -/
@[legal_model] structure Art121Facts where
  treatyConcludedOrAccededByPrc : FactStatus
  treatyDiffersFromThisLaw : FactStatus
  clauseReservedByPrc : FactStatus
  deriving DecidableEq, Repr

/-- 第121条双输出：`(适用国际条约规定, 仍适用本法规定)`。 -/
@[legal_model] structure Art121Outcome where
  applyInternationalTreaty : FactStatus
  applyDomesticLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art121TreatyPriorityWithReservation : LegalModel (Art121Facts → Art121Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 121) "1"
      "中华人民共和国缔结或者参加的国际条约同本法有不同规定的，适用国际条约的规定，但中华人民共和国声明保留的条款除外。")
    "我国缔结或参加的国际条约同本法有不同规定且不属于我国声明保留条款时适用国际条约；否则（无不同规定或属我国声明保留条款）仍适用本法。"
    "保留条款但书确保主权声明不被条约优先原则覆盖。"
    (fun f =>
      let treatyApplies := fsAnd3 f.treatyConcludedOrAccededByPrc f.treatyDiffersFromThisLaw f.clauseReservedByPrc.not
      ⟨treatyApplies, treatyApplies.not⟩)
    (externalFacts := ["国际条约缔结参加状态、与本法是否存在不同规定及我国是否声明保留"])

theorem art121_treaty_priority_full_spec (f : Art121Facts) :
    ((art121TreatyPriorityWithReservation.expected f).applyInternationalTreaty = .established ↔
      f.treatyConcludedOrAccededByPrc = .established ∧
      f.treatyDiffersFromThisLaw = .established ∧
      f.clauseReservedByPrc = .negated) ∧
    ((art121TreatyPriorityWithReservation.expected f).applyInternationalTreaty = .negated ↔
      f.treatyConcludedOrAccededByPrc = .negated ∨
      f.treatyDiffersFromThisLaw = .negated ∨
      f.clauseReservedByPrc = .established) ∧
    ((art121TreatyPriorityWithReservation.expected f).applyDomesticLaw = .established ↔
      f.treatyConcludedOrAccededByPrc = .negated ∨
      f.treatyDiffersFromThisLaw = .negated ∨
      f.clauseReservedByPrc = .established) ∧
    ((art121TreatyPriorityWithReservation.expected f).applyDomesticLaw = .negated ↔
      f.treatyConcludedOrAccededByPrc = .established ∧
      f.treatyDiffersFromThisLaw = .established ∧
      f.clauseReservedByPrc = .negated) := by
  simp [art121TreatyPriorityWithReservation, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第122条：本法施行日期（2021年9月1日精确公历校验） -/

/-- 第122条：2021年修订版《海上交通安全法》生效日期精确公历判定要件。 -/
@[legal_model] structure Art122Facts where
  queryDate : Ymd
  deriving DecidableEq, Repr

@[legal_model] def art122EffectiveDate : LegalModel (Art122Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 122) "1" "本法自2021年9月1日起施行。")
    "2021年修订版《中华人民共和国海上交通安全法》自2021年9月1日（含当日）起施行；非法公历日期失败关闭保持 `.undetermined`。"
    "2021年9月1日前发生之行为不直接适用本修订版，须核查1983年制定/2016年修正旧法衔接。"
    (fun f => ymdLeStatus ⟨2021, 9, 1⟩ f.queryDate)
    (externalFacts := ["法律适用行为发生日或争议核验公历日期"])

theorem art122_effective_date_full_spec (f : Art122Facts) :
    (art122EffectiveDate.expected f = .established ↔
      f.queryDate.valid = true ∧ (Ymd.mk 2021 9 1).toOrdinal ≤ f.queryDate.toOrdinal) ∧
    (art122EffectiveDate.expected f = .negated ↔
      f.queryDate.valid = true ∧ f.queryDate.toOrdinal < (Ymd.mk 2021 9 1).toOrdinal) := by
  have hv : (Ymd.mk 2021 9 1).valid = true := by decide
  simp [art122EffectiveDate, LegalModel.literal, ymdLeStatus_est, ymdLeStatus_neg, hv]

/-- 第122条精确公历施行边界见证（2021-08-31未施行、2021-09-01施行、2021-02-29非闰年非法日期保持未定）。 -/
theorem art122_effective_date_boundary_witnesses :
    art122EffectiveDate.expected ⟨⟨2021, 8, 31⟩⟩ = .negated ∧
    art122EffectiveDate.expected ⟨⟨2021, 9, 1⟩⟩ = .established ∧
    art122EffectiveDate.expected ⟨⟨2021, 2, 29⟩⟩ = .undetermined := by
  decide

end CnLaw.Semantics.Administrative.MaritimeTrafficSafetyDisjoint.LegalLiabilityBAndSupplementary
