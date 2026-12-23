import CnLaw.Semantics.Administrative.MaritimeTraffic.Common

/-!
# 《中华人民共和国海上交通安全法》第九章（法律责任）上篇（第95至103、105条）

覆盖《中华人民共和国海上交通安全法》（`cn_04_005`，2021年4月29日修订，2021年9月1日起施行）
第九章上篇全部10条未覆盖条款（第95、96、97、98、99、100、101、102、103、105条；严格排除 `main` 已有第104条）。
全部罚款幅度均采用精确整数“分”（`Option Nat`），全部船员适任证书及船舶证书暂扣期限均采用精确自然月数（`Option Nat`），
缺值保持 `.undetermined`；并就第101条“三万元以下”与“情节严重的，处三万元以上十万元以下”在 `3,000,000 分`（三万元整）
分档临界点处的“含本数重叠”与“严格分档互斥”两种读法建立非重言 `.unverified` 双候选解释模型及精确分歧域全称定理。
-/

namespace CnLaw.Semantics.Administrative.MaritimeTrafficSafetyDisjoint.LegalLiabilityA

open CnLaw CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.Administrative.MaritimeTrafficSafetyDisjoint

/-! ## 第95条：无有效证书文书之双主体罚款、18–30个月暂扣/吊证、没收伪造证件与严重隐患船舶 -/

/-- 第95条：无有效证书文书违法要件、精确分制罚款与自然月暂扣及没收条件。 -/
@[legal_model] structure Art95Facts where
  lacksValidCertificatesOrDocs : FactStatus
  seriousCircumstance : FactStatus
  holdsForgedOrAlteredCerts : FactStatus
  vesselHasSeriousSafetyHazard : FactStatus
  ownerFineFen : Option Nat
  masterAndLiableFineFen : Option Nat
  crewCertSuspensionMonths : Option Nat
  deriving DecidableEq, Repr

/-- 第95条五输出：`(所有人/经营人/管理人3万-30万元罚款合档, 船长及有关责任人员3千-3万元罚款合档, 情节严重18-30个月暂扣合档, 没收伪造变造证书文书, 存在严重安全隐患船舶可依法没收)`。 -/
@[legal_model] structure Art95Outcome where
  ownerFineInBand : FactStatus
  masterLiableFineInBand : FactStatus
  seriousSuspensionInBand : FactStatus
  confiscateForgedCerts : FactStatus
  mayConfiscateHazardousVessel : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art95MissingCertLiability : LegalModel (Art95Facts → Art95Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 95) "1"
      "船舶、海上设施未持有有效的证书、文书的，由海事管理机构责令改正，对违法船舶或者海上设施的所有人、经营人或者管理人处三万元以上三十万元以下的罚款，对船长和有关责任人员处三千元以上三万元以下的罚款；情节严重的，暂扣船长、责任船员的船员适任证书十八个月至三十个月，直至吊销船员适任证书；对船舶持有的伪造、变造证书、文书，予以没收；对存在严重安全隐患的船舶，可以依法予以没收。")
    "未持有有效证书文书时，责令改正并按精确分制核验所有人/经营人/管理人3万至30万元、船长及有关责任人员3千至3万元罚款；情节严重可暂扣船长与责任船员适任证书18至30个月直至吊销；伪造变造证书予以没收，存在严重安全隐患船舶可依法没收。"
    "金额单位为整数分（1元=100分），暂扣单位为整数自然月；缺值保持 `.undetermined`。"
    (fun f =>
      ⟨f.lacksValidCertificatesOrDocs.and (optBandStatus f.ownerFineFen 3000000 30000000),
       f.lacksValidCertificatesOrDocs.and (optBandStatus f.masterAndLiableFineFen 300000 3000000),
       fsAnd3 f.lacksValidCertificatesOrDocs f.seriousCircumstance (optBandStatus f.crewCertSuspensionMonths 18 30),
       f.lacksValidCertificatesOrDocs.and f.holdsForgedOrAlteredCerts,
       f.lacksValidCertificatesOrDocs.and f.vesselHasSeriousSafetyHazard⟩)
    (externalFacts := ["无有效证书事实、情节严重认定、伪造变造证件与严重隐患事实及拟处罚款分数与暂扣月数"])

theorem art95_missing_cert_liability_full_spec (f : Art95Facts) :
    ((art95MissingCertLiability.expected f).ownerFineInBand = .established ↔
      f.lacksValidCertificatesOrDocs = .established ∧
      ∃ v, f.ownerFineFen = some v ∧ 3000000 ≤ v ∧ v ≤ 30000000) ∧
    ((art95MissingCertLiability.expected f).ownerFineInBand = .negated ↔
      f.lacksValidCertificatesOrDocs = .negated ∨
      ∃ v, f.ownerFineFen = some v ∧ (v < 3000000 ∨ 30000000 < v)) ∧
    ((art95MissingCertLiability.expected f).masterLiableFineInBand = .established ↔
      f.lacksValidCertificatesOrDocs = .established ∧
      ∃ v, f.masterAndLiableFineFen = some v ∧ 300000 ≤ v ∧ v ≤ 3000000) ∧
    ((art95MissingCertLiability.expected f).masterLiableFineInBand = .negated ↔
      f.lacksValidCertificatesOrDocs = .negated ∨
      ∃ v, f.masterAndLiableFineFen = some v ∧ (v < 300000 ∨ 3000000 < v)) ∧
    ((art95MissingCertLiability.expected f).seriousSuspensionInBand = .established ↔
      f.lacksValidCertificatesOrDocs = .established ∧ f.seriousCircumstance = .established ∧
      ∃ m, f.crewCertSuspensionMonths = some m ∧ 18 ≤ m ∧ m ≤ 30) ∧
    ((art95MissingCertLiability.expected f).seriousSuspensionInBand = .negated ↔
      f.lacksValidCertificatesOrDocs = .negated ∨ f.seriousCircumstance = .negated ∨
      ∃ m, f.crewCertSuspensionMonths = some m ∧ (m < 18 ∨ 30 < m)) ∧
    ((art95MissingCertLiability.expected f).confiscateForgedCerts = .established ↔
      f.lacksValidCertificatesOrDocs = .established ∧ f.holdsForgedOrAlteredCerts = .established) ∧
    ((art95MissingCertLiability.expected f).confiscateForgedCerts = .negated ↔
      f.lacksValidCertificatesOrDocs = .negated ∨ f.holdsForgedOrAlteredCerts = .negated) ∧
    ((art95MissingCertLiability.expected f).mayConfiscateHazardousVessel = .established ↔
      f.lacksValidCertificatesOrDocs = .established ∧ f.vesselHasSeriousSafetyHazard = .established) ∧
    ((art95MissingCertLiability.expected f).mayConfiscateHazardousVessel = .negated ↔
      f.lacksValidCertificatesOrDocs = .negated ∨ f.vesselHasSeriousSafetyHazard = .negated) := by
  simp [art95MissingCertLiability, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    fs_and_eq_established_iff, fs_and_eq_negated_iff, optBandStatus_est, optBandStatus_neg]

/-! ## 第96条：船证不符、违法悬旗、未标船名识别号载重线或配员不足四项违法责任 -/

/-- 第96条：四项违法情形与2万–20万/2千–2万罚款、情节严重吊销船证及12–24个月暂扣要件。 -/
@[legal_model] structure Art96Facts where
  actualConditionMismatchCert : FactStatus
  unlawfulFlagFlying : FactStatus
  missingRequiredVesselMarkings : FactStatus
  belowMinimumSafeManning : FactStatus
  seriousCircumstance : FactStatus
  ownerFineFen : Option Nat
  masterAndLiableFineFen : Option Nat
  crewCertSuspensionMonths : Option Nat
  deriving DecidableEq, Repr

/-- 第96条四输出：`(存在四项法定违法之一, 所有人/经营人/管理人2万-20万元罚款合档, 船长及有关责任人员2千-2万元罚款合档, 情节严重吊销船证并12-24个月暂扣船员适任证书合档)`。 -/
@[legal_model] structure Art96Outcome where
  violationTriggered : FactStatus
  ownerFineInBand : FactStatus
  masterLiableFineInBand : FactStatus
  seriousCertRevokeAndCrewSuspend : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art96CertMismatchFlagManningLiability : LegalModel (Art96Facts → Art96Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 96) "1"
      "船舶或者海上设施有下列情形之一的，由海事管理机构责令改正，对违法船舶或者海上设施的所有人、经营人或者管理人处二万元以上二十万元以下的罚款，对船长和有关责任人员处二千元以上二万元以下的罚款；情节严重的，吊销违法船舶所有人、经营人或者管理人的有关证书、文书，暂扣船长、责任船员的船员适任证书十二个月至二十四个月，直至吊销船员适任证书：")
    "船证不符、违法悬旗、未按规定标明船名识别号船籍港载重线或配员不足最低安全配员四项之一成立即触发责令改正、2万至20万元/2千至2万元双主体罚款，情节严重的吊销船方有关证书文书并暂扣船长责任船员适任证书12至24个月直至吊销。"
    "四项情形完整挂接为辅助法源。"
    (supporting := [
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 96) "1.1" "（一）船舶、海上设施的实际状况与持有的证书、文书不符；") "第96条第1项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 96) "1.2" "（二）船舶未依法悬挂国旗，或者违法悬挂其他国家、地区或者组织的旗帜；") "第96条第2项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 96) "1.3" "（三）船舶未按规定标明船名、船舶识别号、船籍港、载重线标志；") "第96条第3项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 96) "1.4" "（四）船舶、海上设施的配员不符合最低安全配员要求。") "第96条第4项。"
    ])
    (fun f =>
      let v := fsOr4 f.actualConditionMismatchCert f.unlawfulFlagFlying f.missingRequiredVesselMarkings f.belowMinimumSafeManning
      ⟨v,
       v.and (optBandStatus f.ownerFineFen 2000000 20000000),
       v.and (optBandStatus f.masterAndLiableFineFen 200000 2000000),
       fsAnd3 v f.seriousCircumstance (optBandStatus f.crewCertSuspensionMonths 12 24)⟩)
    (externalFacts := ["四项法定违法事实、情节严重认定及拟处罚款分数与暂扣月数"])

theorem art96_cert_flag_manning_liability_full_spec (f : Art96Facts) :
    ((art96CertMismatchFlagManningLiability.expected f).violationTriggered = .established ↔
      f.actualConditionMismatchCert = .established ∨ f.unlawfulFlagFlying = .established ∨
      f.missingRequiredVesselMarkings = .established ∨ f.belowMinimumSafeManning = .established) ∧
    ((art96CertMismatchFlagManningLiability.expected f).violationTriggered = .negated ↔
      f.actualConditionMismatchCert = .negated ∧ f.unlawfulFlagFlying = .negated ∧
      f.missingRequiredVesselMarkings = .negated ∧ f.belowMinimumSafeManning = .negated) ∧
    ((art96CertMismatchFlagManningLiability.expected f).ownerFineInBand = .established ↔
      (f.actualConditionMismatchCert = .established ∨ f.unlawfulFlagFlying = .established ∨
       f.missingRequiredVesselMarkings = .established ∨ f.belowMinimumSafeManning = .established) ∧
      ∃ x, f.ownerFineFen = some x ∧ 2000000 ≤ x ∧ x ≤ 20000000) ∧
    ((art96CertMismatchFlagManningLiability.expected f).ownerFineInBand = .negated ↔
      (f.actualConditionMismatchCert = .negated ∧ f.unlawfulFlagFlying = .negated ∧
       f.missingRequiredVesselMarkings = .negated ∧ f.belowMinimumSafeManning = .negated) ∨
      ∃ x, f.ownerFineFen = some x ∧ (x < 2000000 ∨ 20000000 < x)) ∧
    ((art96CertMismatchFlagManningLiability.expected f).masterLiableFineInBand = .established ↔
      (f.actualConditionMismatchCert = .established ∨ f.unlawfulFlagFlying = .established ∨
       f.missingRequiredVesselMarkings = .established ∨ f.belowMinimumSafeManning = .established) ∧
      ∃ x, f.masterAndLiableFineFen = some x ∧ 200000 ≤ x ∧ x ≤ 2000000) ∧
    ((art96CertMismatchFlagManningLiability.expected f).masterLiableFineInBand = .negated ↔
      (f.actualConditionMismatchCert = .negated ∧ f.unlawfulFlagFlying = .negated ∧
       f.missingRequiredVesselMarkings = .negated ∧ f.belowMinimumSafeManning = .negated) ∨
      ∃ x, f.masterAndLiableFineFen = some x ∧ (x < 200000 ∨ 2000000 < x)) ∧
    ((art96CertMismatchFlagManningLiability.expected f).seriousCertRevokeAndCrewSuspend = .established ↔
      (f.actualConditionMismatchCert = .established ∨ f.unlawfulFlagFlying = .established ∨
       f.missingRequiredVesselMarkings = .established ∨ f.belowMinimumSafeManning = .established) ∧
      f.seriousCircumstance = .established ∧
      ∃ m, f.crewCertSuspensionMonths = some m ∧ 12 ≤ m ∧ m ≤ 24) ∧
    ((art96CertMismatchFlagManningLiability.expected f).seriousCertRevokeAndCrewSuspend = .negated ↔
      (f.actualConditionMismatchCert = .negated ∧ f.unlawfulFlagFlying = .negated ∧
       f.missingRequiredVesselMarkings = .negated ∧ f.belowMinimumSafeManning = .negated) ∨
      f.seriousCircumstance = .negated ∨
      ∃ m, f.crewCertSuspensionMonths = some m ∧ (m < 12 ∨ 24 < m)) := by
  simp [art96CertMismatchFlagManningLiability, LegalModel.literal, fsOr4_est, fsOr4_neg,
    fsAnd3_est, fsAnd3_neg, fs_and_eq_established_iff, fs_and_eq_negated_iff,
    optBandStatus_est, optBandStatus_neg]

/-! ## 第97条：船员无证或证书不符在船工作之分档罚款（1万-10万 / 情节严重3万-30万）与6–12个月暂扣 -/

/-- 第97条：无船员适任证书/健康证明或证书不符要件及双档罚款、暂扣边界。 -/
@[legal_model] structure Art97Facts where
  crewLacksOrNonCompliantCertOrHealth : FactStatus
  seriousCircumstance : FactStatus
  ownerFineFen : Option Nat
  liableCrewFineFen : Option Nat
  crewCertSuspensionMonths : Option Nat
  deriving DecidableEq, Repr

/-- 第97条四输出：`(一般情节船方1万-10万元罚款合档, 情节严重船方3万-30万元罚款合档, 责任船员3千-3万元罚款合档, 情节严重责任船员6-12个月暂扣合档)`。 -/
@[legal_model] structure Art97Outcome where
  ordinaryOwnerFineInBand : FactStatus
  seriousOwnerFineInBand : FactStatus
  liableCrewFineInBand : FactStatus
  seriousCrewSuspensionInBand : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art97UnqualifiedCrewLiability : LegalModel (Art97Facts → Art97Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 97) "1"
      "在船舶上工作未持有船员适任证书、船员健康证明或者所持船员适任证书、健康证明不符合要求的，由海事管理机构对船舶的所有人、经营人或者管理人处一万元以上十万元以下的罚款，对责任船员处三千元以上三万元以下的罚款；情节严重的，对船舶的所有人、经营人或者管理人处三万元以上三十万元以下的罚款，暂扣责任船员的船员适任证书六个月至十二个月，直至吊销船员适任证书。")
    "无船员适任证书/健康证明或所持证书不符在船工作的，一般情节对船方处1万至10万元、对责任船员处3千至3万元罚款；情节严重对船方提档至3万至30万元，暂扣责任船员适任证书6至12个月直至吊销。"
    "一般与情节严重分档对船方罚款区间分别校验。"
    (fun f =>
      ⟨fsAnd3 f.crewLacksOrNonCompliantCertOrHealth f.seriousCircumstance.not
         (optBandStatus f.ownerFineFen 1000000 10000000),
       fsAnd3 f.crewLacksOrNonCompliantCertOrHealth f.seriousCircumstance
         (optBandStatus f.ownerFineFen 3000000 30000000),
       f.crewLacksOrNonCompliantCertOrHealth.and (optBandStatus f.liableCrewFineFen 300000 3000000),
       fsAnd3 f.crewLacksOrNonCompliantCertOrHealth f.seriousCircumstance
         (optBandStatus f.crewCertSuspensionMonths 6 12)⟩)
    (externalFacts := ["无证或证书不符在船工作事实、情节严重认定及拟处罚款分数与暂扣月数"])

theorem art97_unqualified_crew_liability_full_spec (f : Art97Facts) :
    ((art97UnqualifiedCrewLiability.expected f).ordinaryOwnerFineInBand = .established ↔
      f.crewLacksOrNonCompliantCertOrHealth = .established ∧ f.seriousCircumstance = .negated ∧
      ∃ x, f.ownerFineFen = some x ∧ 1000000 ≤ x ∧ x ≤ 10000000) ∧
    ((art97UnqualifiedCrewLiability.expected f).ordinaryOwnerFineInBand = .negated ↔
      f.crewLacksOrNonCompliantCertOrHealth = .negated ∨ f.seriousCircumstance = .established ∨
      ∃ x, f.ownerFineFen = some x ∧ (x < 1000000 ∨ 10000000 < x)) ∧
    ((art97UnqualifiedCrewLiability.expected f).seriousOwnerFineInBand = .established ↔
      f.crewLacksOrNonCompliantCertOrHealth = .established ∧ f.seriousCircumstance = .established ∧
      ∃ x, f.ownerFineFen = some x ∧ 3000000 ≤ x ∧ x ≤ 30000000) ∧
    ((art97UnqualifiedCrewLiability.expected f).seriousOwnerFineInBand = .negated ↔
      f.crewLacksOrNonCompliantCertOrHealth = .negated ∨ f.seriousCircumstance = .negated ∨
      ∃ x, f.ownerFineFen = some x ∧ (x < 3000000 ∨ 30000000 < x)) ∧
    ((art97UnqualifiedCrewLiability.expected f).liableCrewFineInBand = .established ↔
      f.crewLacksOrNonCompliantCertOrHealth = .established ∧
      ∃ x, f.liableCrewFineFen = some x ∧ 300000 ≤ x ∧ x ≤ 3000000) ∧
    ((art97UnqualifiedCrewLiability.expected f).liableCrewFineInBand = .negated ↔
      f.crewLacksOrNonCompliantCertOrHealth = .negated ∨
      ∃ x, f.liableCrewFineFen = some x ∧ (x < 300000 ∨ 3000000 < x)) ∧
    ((art97UnqualifiedCrewLiability.expected f).seriousCrewSuspensionInBand = .established ↔
      f.crewLacksOrNonCompliantCertOrHealth = .established ∧ f.seriousCircumstance = .established ∧
      ∃ m, f.crewCertSuspensionMonths = some m ∧ 6 ≤ m ∧ m ≤ 12) ∧
    ((art97UnqualifiedCrewLiability.expected f).seriousCrewSuspensionInBand = .negated ↔
      f.crewLacksOrNonCompliantCertOrHealth = .negated ∨ f.seriousCircumstance = .negated ∨
      ∃ m, f.crewCertSuspensionMonths = some m ∧ (m < 6 ∨ 12 < m)) := by
  simp [art97UnqualifiedCrewLiability, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    fs_and_eq_established_iff, fs_and_eq_negated_iff, fs_not_eq_established_iff,
    fs_not_eq_negated_iff, optBandStatus_est, optBandStatus_neg]

/-! ## 第98条：欺骗贿赂取得船舶证书（4万–40万）与取得船员适任证书（5千–5万）撤销没收罚款 -/

/-- 第98条：两款以欺骗贿赂等不正当手段取得船舶证书与船员适任证书要件。 -/
@[legal_model] structure Art98Facts where
  fraudObtainedChineseVesselCerts : FactStatus
  fraudObtainedCrewCompetencyCert : FactStatus
  vesselOwnerFineFen : Option Nat
  crewLiableFineFen : Option Nat
  deriving DecidableEq, Repr

/-- 第98条四输出：`(撤销船舶许可并没收证书, 船方4万-40万元罚款合档, 撤销船员许可并没收适任证书, 责任人员5千-5万元罚款合档)`。 -/
@[legal_model] structure Art98Outcome where
  revokeAndConfiscateVesselCerts : FactStatus
  vesselOwnerFineInBand : FactStatus
  revokeAndConfiscateCrewCert : FactStatus
  crewLiableFineInBand : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art98FraudulentCertLiability : LegalModel (Art98Facts → Art98Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 98) "1"
      "以欺骗、贿赂等不正当手段为中国籍船舶取得相关证书、文书的，由海事管理机构撤销有关许可，没收相关证书、文书，对船舶所有人、经营人或者管理人处四万元以上四十万元以下的罚款。")
    "第98条第1款对欺骗贿赂取得中国籍船舶证书文书处撤销许可、没收证书并罚4万至40万元；第2款对欺骗贿赂取得船员适任证书处撤销许可、没收证书并罚责任人员5千至5万元。"
    "两款分别针对中国籍船舶证书文书与船员适任证书，不可混用罚款档次。"
    (supporting := [.related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 98) "2"
      "以欺骗、贿赂等不正当手段取得船员适任证书的，由海事管理机构撤销有关许可，没收船员适任证书，对责任人员处五千元以上五万元以下的罚款。")
      "第98条第2款欺骗贿赂取得船员适任证书法律责任。"])
    (fun f =>
      ⟨f.fraudObtainedChineseVesselCerts,
       f.fraudObtainedChineseVesselCerts.and (optBandStatus f.vesselOwnerFineFen 4000000 40000000),
       f.fraudObtainedCrewCompetencyCert,
       f.fraudObtainedCrewCompetencyCert.and (optBandStatus f.crewLiableFineFen 500000 5000000)⟩)
    (externalFacts := ["欺骗贿赂取得船舶证书或船员适任证书事实及拟处罚款分数"])

theorem art98_fraud_cert_liability_full_spec (f : Art98Facts) :
    ((art98FraudulentCertLiability.expected f).revokeAndConfiscateVesselCerts = .established ↔
      f.fraudObtainedChineseVesselCerts = .established) ∧
    ((art98FraudulentCertLiability.expected f).revokeAndConfiscateVesselCerts = .negated ↔
      f.fraudObtainedChineseVesselCerts = .negated) ∧
    ((art98FraudulentCertLiability.expected f).vesselOwnerFineInBand = .established ↔
      f.fraudObtainedChineseVesselCerts = .established ∧
      ∃ x, f.vesselOwnerFineFen = some x ∧ 4000000 ≤ x ∧ x ≤ 40000000) ∧
    ((art98FraudulentCertLiability.expected f).vesselOwnerFineInBand = .negated ↔
      f.fraudObtainedChineseVesselCerts = .negated ∨
      ∃ x, f.vesselOwnerFineFen = some x ∧ (x < 4000000 ∨ 40000000 < x)) ∧
    ((art98FraudulentCertLiability.expected f).revokeAndConfiscateCrewCert = .established ↔
      f.fraudObtainedCrewCompetencyCert = .established) ∧
    ((art98FraudulentCertLiability.expected f).revokeAndConfiscateCrewCert = .negated ↔
      f.fraudObtainedCrewCompetencyCert = .negated) ∧
    ((art98FraudulentCertLiability.expected f).crewLiableFineInBand = .established ↔
      f.fraudObtainedCrewCompetencyCert = .established ∧
      ∃ x, f.crewLiableFineFen = some x ∧ 500000 ≤ x ∧ x ≤ 5000000) ∧
    ((art98FraudulentCertLiability.expected f).crewLiableFineInBand = .negated ↔
      f.fraudObtainedCrewCompetencyCert = .negated ∨
      ∃ x, f.crewLiableFineFen = some x ∧ (x < 500000 ∨ 5000000 < x)) := by
  simp [art98FraudulentCertLiability, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, optBandStatus_est, optBandStatus_neg]

/-! ## 第99条：违反船员值班规则或违规摄入影响值班物品（罚款或暂扣择一、情节严重吊证） -/

/-- 第99条：船员值班违法与1千–1万元罚款或3–12个月暂扣及情节严重吊证要件。 -/
@[legal_model] structure Art99Facts where
  failedSafeWatch : FactStatus
  ingestedImpairingSubstance : FactStatus
  otherWatchRuleBreach : FactStatus
  seriousCircumstance : FactStatus
  fineFen : Option Nat
  suspensionMonths : Option Nat
  deriving DecidableEq, Repr

/-- 第99条三输出：`(1千-1万元罚款合档, 3-12个月暂扣适任证书合档, 情节严重吊销船长与责任船员适任证书)`。 -/
@[legal_model] structure Art99Outcome where
  fineAlternativeInBand : FactStatus
  suspensionAlternativeInBand : FactStatus
  seriousRevocationRequired : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art99WatchkeepingLiability : LegalModel (Art99Facts → Art99Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 99) "1"
      "船员未保持安全值班，违反规定摄入可能影响安全值班的食品、药品或者其他物品，或者有其他违反海上船员值班规则的行为的，由海事管理机构对船长、责任船员处一千元以上一万元以下的罚款，或者暂扣船员适任证书三个月至十二个月；情节严重的，吊销船长、责任船员的船员适任证书。")
    "船员值班违规时，一般情形对船长、责任船员处1千至1万元罚款或者暂扣适任证书3至12个月（法定“或者”择一结构）；情节严重的吊销船长、责任船员适任证书。"
    "对应实体行为规范见第42条。"
    (fun f =>
      let v := fsOr3 f.failedSafeWatch f.ingestedImpairingSubstance f.otherWatchRuleBreach
      ⟨v.and (optBandStatus f.fineFen 100000 1000000),
       v.and (optBandStatus f.suspensionMonths 3 12),
       v.and f.seriousCircumstance⟩)
    (externalFacts := ["三类值班违法事实、情节严重认定及拟处罚款分数或暂扣月数"])

theorem art99_watchkeeping_liability_full_spec (f : Art99Facts) :
    ((art99WatchkeepingLiability.expected f).fineAlternativeInBand = .established ↔
      (f.failedSafeWatch = .established ∨ f.ingestedImpairingSubstance = .established ∨
       f.otherWatchRuleBreach = .established) ∧
      ∃ x, f.fineFen = some x ∧ 100000 ≤ x ∧ x ≤ 1000000) ∧
    ((art99WatchkeepingLiability.expected f).fineAlternativeInBand = .negated ↔
      (f.failedSafeWatch = .negated ∧ f.ingestedImpairingSubstance = .negated ∧
       f.otherWatchRuleBreach = .negated) ∨
      ∃ x, f.fineFen = some x ∧ (x < 100000 ∨ 1000000 < x)) ∧
    ((art99WatchkeepingLiability.expected f).suspensionAlternativeInBand = .established ↔
      (f.failedSafeWatch = .established ∨ f.ingestedImpairingSubstance = .established ∨
       f.otherWatchRuleBreach = .established) ∧
      ∃ m, f.suspensionMonths = some m ∧ 3 ≤ m ∧ m ≤ 12) ∧
    ((art99WatchkeepingLiability.expected f).suspensionAlternativeInBand = .negated ↔
      (f.failedSafeWatch = .negated ∧ f.ingestedImpairingSubstance = .negated ∧
       f.otherWatchRuleBreach = .negated) ∨
      ∃ m, f.suspensionMonths = some m ∧ (m < 3 ∨ 12 < m)) ∧
    ((art99WatchkeepingLiability.expected f).seriousRevocationRequired = .established ↔
      (f.failedSafeWatch = .established ∨ f.ingestedImpairingSubstance = .established ∨
       f.otherWatchRuleBreach = .established) ∧ f.seriousCircumstance = .established) ∧
    ((art99WatchkeepingLiability.expected f).seriousRevocationRequired = .negated ↔
      (f.failedSafeWatch = .negated ∧ f.ingestedImpairingSubstance = .negated ∧
       f.otherWatchRuleBreach = .negated) ∨ f.seriousCircumstance = .negated) := by
  simp [art99WatchkeepingLiability, LegalModel.literal, fsOr3_est, fsOr3_neg,
    fs_and_eq_established_iff, fs_and_eq_negated_iff, optBandStatus_est, optBandStatus_neg]

/-! ## 第100条：工程防撞、支持服务系统、航标变动与安全作业区/港外锚地四项违法（责改；情节严重3万–10万） -/

/-- 第100条：四项通航保障与功能区违法及情节严重3万–10万元罚款要件。 -/
@[legal_model] structure Art100Facts where
  missingEngAntiCollisionOrAid : FactStatus
  damagedOrImpairedSupportSystem : FactStatus
  unauthorizedNavAidChangeOrPoint : FactStatus
  prohibitedActivityInZoneOrAnchorage : FactStatus
  seriousCircumstance : FactStatus
  seriousFineFen : Option Nat
  deriving DecidableEq, Repr

/-- 第100条双输出：`(应当责令改正, 情节严重3万-10万元罚款合档)`。 -/
@[legal_model] structure Art100Outcome where
  orderRectificationRequired : FactStatus
  seriousFineInBand : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art100TrafficSupportAndZoneLiability : LegalModel (Art100Facts → Art100Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 100) "1"
      "有下列情形之一的，由海事管理机构责令改正；情节严重的，处三万元以上十万元以下的罚款：")
    "第100条对海洋海岸工程未配防撞设施专用航标、损坏妨碍支持服务系统、擅自变动专用航标或临时航标不符定点、安全作业区港外锚地内禁行活动四类情形一律先责令改正，情节严重的处3万至10万元罚款。"
    "一般情形（非情节严重）不设独立罚款档次。"
    (supporting := [
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 100) "1.1" "（一）建设海洋工程、海岸工程未按规定配备相应的防止船舶碰撞的设施、设备并设置专用航标；") "第100条第1项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 100) "1.2" "（二）损坏海上交通支持服务系统或者妨碍其工作效能；") "第100条第2项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 100) "1.3" "（三）未经海事管理机构同意设置、撤除专用航标，移动专用航标位置或者改变航标灯光、功率等其他状况，或者设置临时航标不符合海事管理机构确定的航标设置点；") "第100条第3项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 100) "1.4" "（四）在安全作业区、港外锚地范围内从事养殖、种植、捕捞以及其他影响海上交通安全的作业或者活动。") "第100条第4项。"
    ])
    (fun f =>
      let v := fsOr4 f.missingEngAntiCollisionOrAid f.damagedOrImpairedSupportSystem
        f.unauthorizedNavAidChangeOrPoint f.prohibitedActivityInZoneOrAnchorage
      ⟨v, fsAnd3 v f.seriousCircumstance (optBandStatus f.seriousFineFen 3000000 10000000)⟩)
    (externalFacts := ["四项法定违法事实、情节严重认定及拟处罚款分数"])

theorem art100_support_zone_liability_full_spec (f : Art100Facts) :
    ((art100TrafficSupportAndZoneLiability.expected f).orderRectificationRequired = .established ↔
      f.missingEngAntiCollisionOrAid = .established ∨ f.damagedOrImpairedSupportSystem = .established ∨
      f.unauthorizedNavAidChangeOrPoint = .established ∨ f.prohibitedActivityInZoneOrAnchorage = .established) ∧
    ((art100TrafficSupportAndZoneLiability.expected f).orderRectificationRequired = .negated ↔
      f.missingEngAntiCollisionOrAid = .negated ∧ f.damagedOrImpairedSupportSystem = .negated ∧
      f.unauthorizedNavAidChangeOrPoint = .negated ∧ f.prohibitedActivityInZoneOrAnchorage = .negated) ∧
    ((art100TrafficSupportAndZoneLiability.expected f).seriousFineInBand = .established ↔
      (f.missingEngAntiCollisionOrAid = .established ∨ f.damagedOrImpairedSupportSystem = .established ∨
       f.unauthorizedNavAidChangeOrPoint = .established ∨ f.prohibitedActivityInZoneOrAnchorage = .established) ∧
      f.seriousCircumstance = .established ∧
      ∃ x, f.seriousFineFen = some x ∧ 3000000 ≤ x ∧ x ≤ 10000000) ∧
    ((art100TrafficSupportAndZoneLiability.expected f).seriousFineInBand = .negated ↔
      (f.missingEngAntiCollisionOrAid = .negated ∧ f.damagedOrImpairedSupportSystem = .negated ∧
       f.unauthorizedNavAidChangeOrPoint = .negated ∧ f.prohibitedActivityInZoneOrAnchorage = .negated) ∨
      f.seriousCircumstance = .negated ∨
      ∃ x, f.seriousFineFen = some x ∧ (x < 3000000 ∨ 10000000 < x)) := by
  simp [art100TrafficSupportAndZoneLiability, LegalModel.literal, fsOr4_est, fsOr4_neg,
    fsAnd3_est, fsAnd3_neg, optBandStatus_est, optBandStatus_neg]

/-! ## 第101条：无线电通信违法及“三万元以下”与“三万元以上十万元以下”临界点双候选解释分歧 -/

/-- 第101条：海上无线电通信三项违法、一般/情节严重两档罚款与1–3个月暂扣要件。 -/
@[legal_model] structure Art101Facts where
  channelWatchOrUnrelatedContentBreach : FactStatus
  radioIdCodeBreachAffectingSar : FactStatus
  otherRadioRuleBreach : FactStatus
  seriousCircumstance : FactStatus
  fineFen : Option Nat
  crewCertSuspensionMonths : Option Nat
  deriving DecidableEq, Repr

/-- 第101条四输出：`(应当责令改正, 一般情节三万元以下含本数口径罚款合档, 情节严重3万-10万元罚款合档, 情节严重暂扣责任船员适任证书1-3个月合档)`。 -/
@[legal_model] structure Art101Outcome where
  orderRectificationRequired : FactStatus
  ordinaryFineInclusiveInBand : FactStatus
  seriousFineInBand : FactStatus
  seriousCrewSuspensionInBand : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art101RadioLiability : LegalModel (Art101Facts → Art101Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 101) "1"
      "有下列情形之一的，由海事管理机构责令改正，对有关责任人员处三万元以下的罚款；情节严重的，处三万元以上十万元以下的罚款，并暂扣责任船员的船员适任证书一个月至三个月：")
    "违反海上无线电通信规则三项之一时，责令改正并对有关责任人员处三万元以下罚款；情节严重的处三万元以上十万元以下罚款并暂扣责任船员适任证书1至3个月。"
    "关于“三万元以下”与“三万元以上十万元以下”在3,000,000分（三万元整）处系含本数重叠抑或严格分档互斥，详见下方双候选解释模型 `art101TierBoundaryCandidates`。"
    (supporting := [
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 101) "1.1"
        "（一）承担无线电通信任务的船员和岸基无线电台（站）的工作人员未保持海上交通安全通信频道的值守和畅通，或者使用海上交通安全通信频率交流与海上交通安全无关的内容；") "第101条第1项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 101) "1.2"
        "（二）违反国家有关规定使用无线电台识别码，影响海上搜救的身份识别；") "第101条第2项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 101) "1.3"
        "（三）其他违反海上无线电通信规则的行为。") "第101条第3项。"
    ])
    (fun f =>
      let v := fsOr3 f.channelWatchOrUnrelatedContentBreach f.radioIdCodeBreachAffectingSar f.otherRadioRuleBreach
      ⟨v,
       fsAnd3 v f.seriousCircumstance.not (optPosLeStatus f.fineFen 3000000),
       fsAnd3 v f.seriousCircumstance (optBandStatus f.fineFen 3000000 10000000),
       fsAnd3 v f.seriousCircumstance (optBandStatus f.crewCertSuspensionMonths 1 3)⟩)
    (externalFacts := ["三项无线电违法事实、情节严重认定及拟处罚款分数与暂扣月数"])

theorem art101_radio_liability_full_spec (f : Art101Facts) :
    ((art101RadioLiability.expected f).orderRectificationRequired = .established ↔
      f.channelWatchOrUnrelatedContentBreach = .established ∨
      f.radioIdCodeBreachAffectingSar = .established ∨
      f.otherRadioRuleBreach = .established) ∧
    ((art101RadioLiability.expected f).orderRectificationRequired = .negated ↔
      f.channelWatchOrUnrelatedContentBreach = .negated ∧
      f.radioIdCodeBreachAffectingSar = .negated ∧
      f.otherRadioRuleBreach = .negated) ∧
    ((art101RadioLiability.expected f).ordinaryFineInclusiveInBand = .established ↔
      (f.channelWatchOrUnrelatedContentBreach = .established ∨
       f.radioIdCodeBreachAffectingSar = .established ∨
       f.otherRadioRuleBreach = .established) ∧
      f.seriousCircumstance = .negated ∧
      ∃ x, f.fineFen = some x ∧ 0 < x ∧ x ≤ 3000000) ∧
    ((art101RadioLiability.expected f).ordinaryFineInclusiveInBand = .negated ↔
      (f.channelWatchOrUnrelatedContentBreach = .negated ∧
       f.radioIdCodeBreachAffectingSar = .negated ∧
       f.otherRadioRuleBreach = .negated) ∨
      f.seriousCircumstance = .established ∨
      ∃ x, f.fineFen = some x ∧ (x = 0 ∨ 3000000 < x)) ∧
    ((art101RadioLiability.expected f).seriousFineInBand = .established ↔
      (f.channelWatchOrUnrelatedContentBreach = .established ∨
       f.radioIdCodeBreachAffectingSar = .established ∨
       f.otherRadioRuleBreach = .established) ∧
      f.seriousCircumstance = .established ∧
      ∃ x, f.fineFen = some x ∧ 3000000 ≤ x ∧ x ≤ 10000000) ∧
    ((art101RadioLiability.expected f).seriousFineInBand = .negated ↔
      (f.channelWatchOrUnrelatedContentBreach = .negated ∧
       f.radioIdCodeBreachAffectingSar = .negated ∧
       f.otherRadioRuleBreach = .negated) ∨
      f.seriousCircumstance = .negated ∨
      ∃ x, f.fineFen = some x ∧ (x < 3000000 ∨ 10000000 < x)) ∧
    ((art101RadioLiability.expected f).seriousCrewSuspensionInBand = .established ↔
      (f.channelWatchOrUnrelatedContentBreach = .established ∨
       f.radioIdCodeBreachAffectingSar = .established ∨
       f.otherRadioRuleBreach = .established) ∧
      f.seriousCircumstance = .established ∧
      ∃ m, f.crewCertSuspensionMonths = some m ∧ 1 ≤ m ∧ m ≤ 3) ∧
    ((art101RadioLiability.expected f).seriousCrewSuspensionInBand = .negated ↔
      (f.channelWatchOrUnrelatedContentBreach = .negated ∧
       f.radioIdCodeBreachAffectingSar = .negated ∧
       f.otherRadioRuleBreach = .negated) ∨
      f.seriousCircumstance = .negated ∨
      ∃ m, f.crewCertSuspensionMonths = some m ∧ (m < 1 ∨ 3 < m)) := by
  simp [art101RadioLiability, LegalModel.literal, fsOr3_est, fsOr3_neg, fsAnd3_est, fsAnd3_neg,
    fs_not_eq_established_iff, fs_not_eq_negated_iff, optPosLeStatus_est, optPosLeStatus_neg,
    optBandStatus_est, optBandStatus_neg]

/-- 第101条一般档“三万元以下”上界双候选读法并行输出（含3000000分 vs 严格低于3000000分）。 -/
@[legal_auxiliary "第101条一般档三万元以下上界双候选并行评估结构"]
structure Art101DualUpperBoundResult where
  inclusiveUpperAt30k : FactStatus
  strictUpperBelow30k : FactStatus
  deriving DecidableEq, Repr

/-- 第101条一般档上界双候选并行评估模型（不自动选边，交法学复核）。 -/
@[legal_model] def art101OrdinaryUpperDualEval : LegalModel (Art101Facts → Art101DualUpperBoundResult) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 101) "1"
      "有下列情形之一的，由海事管理机构责令改正，对有关责任人员处三万元以下的罚款；情节严重的，处三万元以上十万元以下的罚款，并暂扣责任船员的船员适任证书一个月至三个月：")
    "第101条未明示一般档“三万元以下”与情节严重档“三万元以上十万元以下”在三万元整（3,000,000分）处的开闭界划分：按传统“以下/以上均含本数”惯例则两档在30,000元整重叠，按行政裁量严格互斥分档口径则一般档不含30,000元整；本模型并行评估两种读法。"
    "两项候选读法均标注 `.unverified`，交由法学复核结合交通运输部海事行政处罚裁量基准定性。"
    (methods := [.literal, .systematic])
    (fun f =>
      let v := fsOr3 f.channelWatchOrUnrelatedContentBreach f.radioIdCodeBreachAffectingSar f.otherRadioRuleBreach
      ⟨fsAnd3 v f.seriousCircumstance.not (optPosLeStatus f.fineFen 3000000),
       fsAnd3 v f.seriousCircumstance.not (optPosLtStatus f.fineFen 3000000)⟩)
    (externalFacts := ["三项无线电违法事实、非情节严重认定及拟处罚款精确分数"])

/-- 候选解释一（含本数重叠口径）：一般档“三万元以下”包含三万元整（`0 < fine ≤ 3,000,000`），与情节严重档下限三万元整重叠。 -/
@[legal_model] def art101InclusiveUpperCandidate : Interpretation.Candidate Art101Facts where
  id := "cn_04_005-art101-ordinary-upper-inclusive-30k"
  provisionId := "cn_04_005:2021-09-01:101.1"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "《海上交通安全法》第101条（立法惯例口径：“以下”含本数30,000元）"
             scopeNote := "参照我国成文法一般“以上/以下含本数”惯例，导致一般档与情节严重档在3,000,000分单点重叠；待法学复核。" }
  status := .unverified
  applies := fun f => f.fineFen.isSome = true
  holds := fun f => (art101OrdinaryUpperDualEval.expected f).inclusiveUpperAt30k = .established

/-- 候选解释二（严格分档互斥口径）：为避免一般情节与情节严重同罚三万元整，一般档“三万元以下”不含本数（`0 < fine < 3,000,000`）。 -/
@[legal_model] def art101StrictUpperCandidate : Interpretation.Candidate Art101Facts where
  id := "cn_04_005-art101-ordinary-upper-strict-below-30k"
  provisionId := "cn_04_005:2021-09-01:101.1"
  methods := [.systematic, .purposive]
  basis := { kind := .statutoryText
             sourceTitle := "《海上交通安全法》第101条（体系分档口径：一般档不含30,000元以与严重档互斥）"
             scopeNote := "按行政处罚过罚相当与梯次分档原则排除单点重叠；待法学复核。" }
  status := .unverified
  applies := fun f => f.fineFen.isSome = true
  holds := fun f => (art101OrdinaryUpperDualEval.expected f).strictUpperBelow30k = .established

/-- 第101条一般档上界双候选解释并列结构。 -/
@[legal_auxiliary "第101条一般档上界双候选解释打包结构"]
structure Art101TierBoundaryCandidatePair where
  inclusiveUpper : Interpretation.Candidate Art101Facts
  strictUpper : Interpretation.Candidate Art101Facts

@[legal_model] def art101TierBoundaryCandidates : LegalModel Art101TierBoundaryCandidatePair :=
  LegalModel.literal
    art101OrdinaryUpperDualEval.reading.source
    "并列记录第101条一般档“三万元以下”含本数与不含本数两项 `.unverified` 候选解释。"
    "交法学复核核查交通运输部海事行政处罚裁量基准是否采用严格分档或允许30,000元整重叠。"
    (methods := [.literal, .systematic])
    ⟨art101InclusiveUpperCandidate, art101StrictUpperCandidate⟩

/-- 第101条双候选解释精确分歧域全称定理：两项候选严格分歧当且仅当构成无线电违法、非情节严重且拟处罚款恰好等于 `3,000,000` 分（三万元整）。 -/
theorem art101_tier_boundary_dual_disagreement_full_spec (f : Art101Facts) :
    (art101TierBoundaryCandidates.expected.inclusiveUpper.holds f ↔
      (f.channelWatchOrUnrelatedContentBreach = .established ∨
       f.radioIdCodeBreachAffectingSar = .established ∨
       f.otherRadioRuleBreach = .established) ∧
      f.seriousCircumstance = .negated ∧
      ∃ x, f.fineFen = some x ∧ 0 < x ∧ x ≤ 3000000) ∧
    (art101TierBoundaryCandidates.expected.strictUpper.holds f ↔
      (f.channelWatchOrUnrelatedContentBreach = .established ∨
       f.radioIdCodeBreachAffectingSar = .established ∨
       f.otherRadioRuleBreach = .established) ∧
      f.seriousCircumstance = .negated ∧
      ∃ x, f.fineFen = some x ∧ 0 < x ∧ x < 3000000) ∧
    (((art101TierBoundaryCandidates.expected.inclusiveUpper.holds f ∧
       ¬ art101TierBoundaryCandidates.expected.strictUpper.holds f) ∨
      (art101TierBoundaryCandidates.expected.strictUpper.holds f ∧
       ¬ art101TierBoundaryCandidates.expected.inclusiveUpper.holds f)) ↔
      (f.channelWatchOrUnrelatedContentBreach = .established ∨
       f.radioIdCodeBreachAffectingSar = .established ∨
       f.otherRadioRuleBreach = .established) ∧
      f.seriousCircumstance = .negated ∧
      f.fineFen = some 3000000) := by
  have h1 : art101TierBoundaryCandidates.expected.inclusiveUpper.holds f ↔
      (f.channelWatchOrUnrelatedContentBreach = .established ∨
       f.radioIdCodeBreachAffectingSar = .established ∨
       f.otherRadioRuleBreach = .established) ∧
      f.seriousCircumstance = .negated ∧
      ∃ x, f.fineFen = some x ∧ 0 < x ∧ x ≤ 3000000 := by
    simp [art101TierBoundaryCandidates, art101InclusiveUpperCandidate,
      art101OrdinaryUpperDualEval, LegalModel.literal, fsAnd3_est, fsOr3_est,
      fs_not_eq_established_iff, optPosLeStatus_est]
  have h2 : art101TierBoundaryCandidates.expected.strictUpper.holds f ↔
      (f.channelWatchOrUnrelatedContentBreach = .established ∨
       f.radioIdCodeBreachAffectingSar = .established ∨
       f.otherRadioRuleBreach = .established) ∧
      f.seriousCircumstance = .negated ∧
      ∃ x, f.fineFen = some x ∧ 0 < x ∧ x < 3000000 := by
    simp [art101TierBoundaryCandidates, art101StrictUpperCandidate,
      art101OrdinaryUpperDualEval, LegalModel.literal, fsAnd3_est, fsOr3_est,
      fs_not_eq_established_iff, optPosLtStatus_est]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  constructor
  · rintro (⟨⟨hv, hns, x, hx, hpos, hle⟩, hnot⟩ | ⟨⟨hv, hns, x, hx, hpos, hlt⟩, hnot⟩)
    · refine ⟨hv, hns, ?_⟩
      have heq : x = 3000000 :=
        Classical.byContradiction fun hne => hnot ⟨hv, hns, x, hx, hpos, by omega⟩
      subst heq
      exact hx
    · exact False.elim (hnot ⟨hv, hns, x, hx, hpos, by omega⟩)
  · rintro ⟨hv, hns, hx⟩
    left
    refine ⟨⟨hv, hns, 3000000, hx, by omega, by omega⟩, ?_⟩
    rintro ⟨_, _, x, hx', _, hlt⟩
    rw [hx] at hx'
    injection hx' with heq
    omega

/-- 第101条非重言边界见证：2,999,999分双成、3,000,000分分歧且与情节严重档下限重叠、3,000,001分双否、缺值双未定。 -/
theorem art101_tier_boundary_nontautological_witnesses :
    let mk (ser : FactStatus) (fen : Option Nat) : Art101Facts :=
      ⟨.established, .negated, .negated, ser, fen, some 2⟩
    art101OrdinaryUpperDualEval.expected (mk .negated (some 2999999)) = ⟨.established, .established⟩ ∧
    art101OrdinaryUpperDualEval.expected (mk .negated (some 3000000)) = ⟨.established, .negated⟩ ∧
    (art101RadioLiability.expected (mk .established (some 3000000))).seriousFineInBand = .established ∧
    art101OrdinaryUpperDualEval.expected (mk .negated (some 3000001)) = ⟨.negated, .negated⟩ ∧
    art101OrdinaryUpperDualEval.expected (mk .negated none) = ⟨.undetermined, .undetermined⟩ := by
  decide

/-! ## 第102条：未申请引航（船方5万-50万、船长1千-1万、情节严重暂扣船证3-12月与船长证1-3月）、引航机构过失致损（3万-30万）及擅自引航（3千-3万） -/

/-- 第102条：三款引航相关法律责任要件。 -/
@[legal_model] structure Art102Facts where
  failedMandatoryPilotage : FactStatus
  seriousCircumstance : FactStatus
  ownerFineFen : Option Nat
  masterFineFen : Option Nat
  vesselCertSuspensionMonths : Option Nat
  masterCertSuspensionMonths : Option Nat
  pilotOrgNegligenceCausedVesselLoss : FactStatus
  pilotOrgFineFen : Option Nat
  unauthorizedPilotageProvided : FactStatus
  unauthorizedPilotFineFen : Option Nat
  deriving DecidableEq, Repr

/-- 第102条六输出：`(未引航船方5万-50万罚款合档, 未引航船长1千-1万罚款合档, 情节严重暂扣船舶证书3-12月合档, 情节严重暂扣船长适任证书1-3月合档, 引航机构过失致损3万-30万罚款合档, 擅自引航3千-3万罚款合档)`。 -/
@[legal_model] structure Art102Outcome where
  ownerNoPilotFineInBand : FactStatus
  masterNoPilotFineInBand : FactStatus
  seriousVesselCertSuspendInBand : FactStatus
  seriousMasterCertSuspendInBand : FactStatus
  pilotOrgNegligenceFineInBand : FactStatus
  unauthorizedPilotFineInBand : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art102PilotageLiability : LegalModel (Art102Facts → Art102Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 102) "1"
      "船舶未依照本法规定申请引航的，由海事管理机构对违法船舶的所有人、经营人或者管理人处五万元以上五十万元以下的罚款，对船长处一千元以上一万元以下的罚款；情节严重的，暂扣有关船舶证书三个月至十二个月，暂扣船长的船员适任证书一个月至三个月。")
    "第102条三款分别规定未依法申请引航之双主体罚款与双证书暂扣、引航机构派遣过失造成船舶损失处3万至30万元罚款，以及未经引航机构指派擅自提供引航服务处3千至3万元罚款。"
    "注意第1款情节严重时船舶证书暂扣（3-12个月）与船长适任证书暂扣（1-3个月）期限档次不同。"
    (supporting := [
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 102) "2"
        "引航机构派遣引航员存在过失，造成船舶损失的，由海事管理机构对引航机构处三万元以上三十万元以下的罚款。") "第102条第2款引航机构过失致损责任。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 102) "3"
        "未经引航机构指派擅自提供引航服务的，由海事管理机构对引领船舶的人员处三千元以上三万元以下的罚款。") "第102条第3款擅自提供引航服务责任。"
    ])
    (fun f =>
      ⟨f.failedMandatoryPilotage.and (optBandStatus f.ownerFineFen 5000000 50000000),
       f.failedMandatoryPilotage.and (optBandStatus f.masterFineFen 100000 1000000),
       fsAnd3 f.failedMandatoryPilotage f.seriousCircumstance (optBandStatus f.vesselCertSuspensionMonths 3 12),
       fsAnd3 f.failedMandatoryPilotage f.seriousCircumstance (optBandStatus f.masterCertSuspensionMonths 1 3),
       f.pilotOrgNegligenceCausedVesselLoss.and (optBandStatus f.pilotOrgFineFen 3000000 30000000),
       f.unauthorizedPilotageProvided.and (optBandStatus f.unauthorizedPilotFineFen 300000 3000000)⟩)
    (externalFacts := ["未申请引航、情节严重、引航过失致损、擅自引航事实及各档罚款分数与暂扣月数"])

theorem art102_pilotage_liability_full_spec (f : Art102Facts) :
    ((art102PilotageLiability.expected f).ownerNoPilotFineInBand = .established ↔
      f.failedMandatoryPilotage = .established ∧ ∃ x, f.ownerFineFen = some x ∧ 5000000 ≤ x ∧ x ≤ 50000000) ∧
    ((art102PilotageLiability.expected f).ownerNoPilotFineInBand = .negated ↔
      f.failedMandatoryPilotage = .negated ∨ ∃ x, f.ownerFineFen = some x ∧ (x < 5000000 ∨ 50000000 < x)) ∧
    ((art102PilotageLiability.expected f).masterNoPilotFineInBand = .established ↔
      f.failedMandatoryPilotage = .established ∧ ∃ x, f.masterFineFen = some x ∧ 100000 ≤ x ∧ x ≤ 1000000) ∧
    ((art102PilotageLiability.expected f).masterNoPilotFineInBand = .negated ↔
      f.failedMandatoryPilotage = .negated ∨ ∃ x, f.masterFineFen = some x ∧ (x < 100000 ∨ 1000000 < x)) ∧
    ((art102PilotageLiability.expected f).seriousVesselCertSuspendInBand = .established ↔
      f.failedMandatoryPilotage = .established ∧ f.seriousCircumstance = .established ∧
      ∃ m, f.vesselCertSuspensionMonths = some m ∧ 3 ≤ m ∧ m ≤ 12) ∧
    ((art102PilotageLiability.expected f).seriousVesselCertSuspendInBand = .negated ↔
      f.failedMandatoryPilotage = .negated ∨ f.seriousCircumstance = .negated ∨
      ∃ m, f.vesselCertSuspensionMonths = some m ∧ (m < 3 ∨ 12 < m)) ∧
    ((art102PilotageLiability.expected f).seriousMasterCertSuspendInBand = .established ↔
      f.failedMandatoryPilotage = .established ∧ f.seriousCircumstance = .established ∧
      ∃ m, f.masterCertSuspensionMonths = some m ∧ 1 ≤ m ∧ m ≤ 3) ∧
    ((art102PilotageLiability.expected f).seriousMasterCertSuspendInBand = .negated ↔
      f.failedMandatoryPilotage = .negated ∨ f.seriousCircumstance = .negated ∨
      ∃ m, f.masterCertSuspensionMonths = some m ∧ (m < 1 ∨ 3 < m)) ∧
    ((art102PilotageLiability.expected f).pilotOrgNegligenceFineInBand = .established ↔
      f.pilotOrgNegligenceCausedVesselLoss = .established ∧ ∃ x, f.pilotOrgFineFen = some x ∧ 3000000 ≤ x ∧ x ≤ 30000000) ∧
    ((art102PilotageLiability.expected f).pilotOrgNegligenceFineInBand = .negated ↔
      f.pilotOrgNegligenceCausedVesselLoss = .negated ∨ ∃ x, f.pilotOrgFineFen = some x ∧ (x < 3000000 ∨ 30000000 < x)) ∧
    ((art102PilotageLiability.expected f).unauthorizedPilotFineInBand = .established ↔
      f.unauthorizedPilotageProvided = .established ∧ ∃ x, f.unauthorizedPilotFineFen = some x ∧ 300000 ≤ x ∧ x ≤ 3000000) ∧
    ((art102PilotageLiability.expected f).unauthorizedPilotFineInBand = .negated ↔
      f.unauthorizedPilotageProvided = .negated ∨ ∃ x, f.unauthorizedPilotFineFen = some x ∧ (x < 300000 ∨ 3000000 < x)) := by
  simp [art102PilotageLiability, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    fs_and_eq_established_iff, fs_and_eq_negated_iff, optBandStatus_est, optBandStatus_neg]

/-! ## 第103条：海上航行停泊作业十三项违法（船方2万-20万、船长责任船员2千-2万并暂扣3-12月、情节严重吊证） -/

/-- 第103条明列的十三类海上航行、停泊、作业违法行为枚举。 -/
@[legal_model, legal_non_action] inductive NavigationViolationItem where
  | specialAreaLookoutSpeedRule
  | signalsMarksOrUkc
  | riskySailingOrOutOfArea
  | safetyDevicesNotOnOrRecording
  | unauthorizedVdrTampering
  | channelObstructionBowCutOrBridgeScale
  | noNavigationZoneEntry
  | oversizeTowageNonCompliance
  | unsafeBerthing
  | overloadOverquotaOrMixedPassengerDg
  | passengerSafetyNoticeOmitted
  | unsafeCargoHandlingStowage
  | otherNavigationBerthingOpViolation
  deriving DecidableEq, Repr

@[legal_model] def art103ViolationItems : LegalModel (List NavigationViolationItem) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 103) "1"
      "船舶在海上航行、停泊、作业，有下列情形之一的，由海事管理机构责令改正，对违法船舶的所有人、经营人或者管理人处二万元以上二十万元以下的罚款，对船长、责任船员处二千元以上二万元以下的罚款，暂扣船员适任证书三个月至十二个月；情节严重的，吊销船长、责任船员的船员适任证书：")
    "第103条完整列举海上航行、停泊、作业十三项违法情形（含第13项兜底条款）。"
    "十三项均适用同一基础罚档（2万-20万、2千-2万、暂扣3-12月）及情节严重吊销船长、责任船员适任证书。"
    (supporting := [
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 103) "1.1"
        "（一）船舶进出港口、锚地或者通过桥区水域、海峡、狭水道、重要渔业水域、通航船舶密集的区域、船舶定线区、交通管制区时，未加强瞭望、保持安全航速并遵守前述区域的特殊航行规则；") "第103条第1项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 103) "1.2"
        "（二）未按照有关规定显示信号、悬挂标志或者保持足够的富余水深；") "第103条第2项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 103) "1.3"
        "（三）不符合安全开航条件冒险开航，违章冒险操作、作业，或者未按照船舶检验证书载明的航区航行、停泊、作业；") "第103条第3项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 103) "1.4"
        "（四）未按照有关规定开启船舶的自动识别、航行数据记录、远程识别和跟踪、通信等与航行安全、保安、防治污染相关的装置，并持续进行显示和记录；") "第103条第4项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 103) "1.5"
        "（五）擅自拆封、拆解、初始化、再设置航行数据记录装置或者读取其记录的信息；") "第103条第5项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 103) "1.6"
        "（六）船舶穿越航道妨碍航道内船舶的正常航行，抢越他船船艏或者超过桥梁通航尺度进入桥区水域；") "第103条第6项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 103) "1.7"
        "（七）船舶违反规定进入或者穿越禁航区；") "第103条第7项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 103) "1.8"
        "（八）船舶载运或者拖带超长、超高、超宽、半潜的船舶、海上设施或者其他物体航行，未采取特殊的安全保障措施，未在开航前向海事管理机构报告航行计划，未按规定显示信号、悬挂标志，或者拖带移动式平台、浮船坞等大型海上设施未依法交验船舶检验机构出具的拖航检验证书；") "第103条第8项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 103) "1.9"
        "（九）船舶在不符合安全条件的码头、泊位、装卸站、锚地、安全作业区停泊，或者停泊危及其他船舶、海上设施的安全；") "第103条第9项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 103) "1.10"
        "（十）船舶违反规定超过检验证书核定的载客定额、载重线、载货种类载运乘客、货物，或者客船载运乘客同时载运危险货物；") "第103条第10项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 103) "1.11"
        "（十一）客船未向乘客明示安全须知、设置安全标志和警示；") "第103条第11项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 103) "1.12"
        "（十二）未按照有关法律、行政法规、规章以及强制性标准和技术规范的要求安全装卸、积载、隔离、系固和管理货物；") "第103条第12项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 103) "1.13"
        "（十三）其他违反海上航行、停泊、作业规则的行为。") "第103条第13项。"
    ])
    [.specialAreaLookoutSpeedRule, .signalsMarksOrUkc, .riskySailingOrOutOfArea,
     .safetyDevicesNotOnOrRecording, .unauthorizedVdrTampering, .channelObstructionBowCutOrBridgeScale,
     .noNavigationZoneEntry, .oversizeTowageNonCompliance, .unsafeBerthing,
     .overloadOverquotaOrMixedPassengerDg, .passengerSafetyNoticeOmitted,
     .unsafeCargoHandlingStowage, .otherNavigationBerthingOpViolation]

@[legal_model] def art103ViolationItemTerms : LegalModel.EnumerationMapping art103ViolationItems :=
  art103ViolationItems.mapAtoms [
    ("未加强瞭望、保持安全航速并遵守前述区域的特殊航行规则", .specialAreaLookoutSpeedRule),
    ("未按照有关规定显示信号、悬挂标志或者保持足够的富余水深", .signalsMarksOrUkc),
    ("不符合安全开航条件冒险开航，违章冒险操作、作业，或者未按照船舶检验证书载明的航区航行、停泊、作业", .riskySailingOrOutOfArea),
    ("未按照有关规定开启船舶的自动识别、航行数据记录、远程识别和跟踪、通信等与航行安全、保安、防治污染相关的装置，并持续进行显示和记录", .safetyDevicesNotOnOrRecording),
    ("擅自拆封、拆解、初始化、再设置航行数据记录装置或者读取其记录的信息", .unauthorizedVdrTampering),
    ("船舶穿越航道妨碍航道内船舶的正常航行，抢越他船船艏或者超过桥梁通航尺度进入桥区水域", .channelObstructionBowCutOrBridgeScale),
    ("船舶违反规定进入或者穿越禁航区", .noNavigationZoneEntry),
    ("船舶载运或者拖带超长、超高、超宽、半潜的船舶、海上设施或者其他物体航行", .oversizeTowageNonCompliance),
    ("船舶在不符合安全条件的码头、泊位、装卸站、锚地、安全作业区停泊，或者停泊危及其他船舶、海上设施的安全", .unsafeBerthing),
    ("船舶违反规定超过检验证书核定的载客定额、载重线、载货种类载运乘客、货物，或者客船载运乘客同时载运危险货物", .overloadOverquotaOrMixedPassengerDg),
    ("客船未向乘客明示安全须知、设置安全标志和警示", .passengerSafetyNoticeOmitted),
    ("未按照有关法律、行政法规、规章以及强制性标准和技术规范的要求安全装卸、积载、隔离、系固和管理货物", .unsafeCargoHandlingStowage),
    ("其他违反海上航行、停泊、作业规则的行为", .otherNavigationBerthingOpViolation)
  ]

/-- 第103条：十三项违法触发与并处船方罚款、船长责任船员罚款、3–12个月暂扣及情节严重吊证要件。 -/
@[legal_model] structure Art103Facts where
  hasOneOfThirteenViolations : FactStatus
  seriousCircumstance : FactStatus
  ownerFineFen : Option Nat
  masterCrewFineFen : Option Nat
  crewCertSuspensionMonths : Option Nat
  deriving DecidableEq, Repr

/-- 第103条四输出：`(船方2万-20万元罚款合档, 船长责任船员2千-2万元罚款合档, 暂扣船员适任证书3-12个月合档, 情节严重吊销船长与责任船员适任证书)`。 -/
@[legal_model] structure Art103Outcome where
  ownerFineInBand : FactStatus
  masterCrewFineInBand : FactStatus
  crewSuspensionInBand : FactStatus
  seriousRevocationRequired : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art103NavigationOperationLiability : LegalModel (Art103Facts → Art103Outcome) :=
  LegalModel.literal
    art103ViolationItems.reading.source
    "船舶存在第103条十三项航行、停泊、作业违法之一时，责令改正并处船方2万至20万元罚款、船长及责任船员2千至2万元罚款并暂扣适任证书3至12个月；情节严重吊销船长、责任船员适任证书。"
    "十三项完整法定子项均作为辅助法源逐字挂载。"
    (supporting := [
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 103) "1.1"
        "（一）船舶进出港口、锚地或者通过桥区水域、海峡、狭水道、重要渔业水域、通航船舶密集的区域、船舶定线区、交通管制区时，未加强瞭望、保持安全航速并遵守前述区域的特殊航行规则；") "第103条第1项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 103) "1.2"
        "（二）未按照有关规定显示信号、悬挂标志或者保持足够的富余水深；") "第103条第2项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 103) "1.3"
        "（三）不符合安全开航条件冒险开航，违章冒险操作、作业，或者未按照船舶检验证书载明的航区航行、停泊、作业；") "第103条第3项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 103) "1.4"
        "（四）未按照有关规定开启船舶的自动识别、航行数据记录、远程识别和跟踪、通信等与航行安全、保安、防治污染相关的装置，并持续进行显示和记录；") "第103条第4项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 103) "1.5"
        "（五）擅自拆封、拆解、初始化、再设置航行数据记录装置或者读取其记录的信息；") "第103条第5项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 103) "1.6"
        "（六）船舶穿越航道妨碍航道内船舶的正常航行，抢越他船船艏或者超过桥梁通航尺度进入桥区水域；") "第103条第6项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 103) "1.7"
        "（七）船舶违反规定进入或者穿越禁航区；") "第103条第7项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 103) "1.8"
        "（八）船舶载运或者拖带超长、超高、超宽、半潜的船舶、海上设施或者其他物体航行，未采取特殊的安全保障措施，未在开航前向海事管理机构报告航行计划，未按规定显示信号、悬挂标志，或者拖带移动式平台、浮船坞等大型海上设施未依法交验船舶检验机构出具的拖航检验证书；") "第103条第8项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 103) "1.9"
        "（九）船舶在不符合安全条件的码头、泊位、装卸站、锚地、安全作业区停泊，或者停泊危及其他船舶、海上设施的安全；") "第103条第9项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 103) "1.10"
        "（十）船舶违反规定超过检验证书核定的载客定额、载重线、载货种类载运乘客、货物，或者客船载运乘客同时载运危险货物；") "第103条第10项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 103) "1.11"
        "（十一）客船未向乘客明示安全须知、设置安全标志和警示；") "第103条第11项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 103) "1.12"
        "（十二）未按照有关法律、行政法规、规章以及强制性标准和技术规范的要求安全装卸、积载、隔离、系固和管理货物；") "第103条第12项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 103) "1.13"
        "（十三）其他违反海上航行、停泊、作业规则的行为。") "第103条第13项。"
    ])
    (fun f =>
      ⟨f.hasOneOfThirteenViolations.and (optBandStatus f.ownerFineFen 2000000 20000000),
       f.hasOneOfThirteenViolations.and (optBandStatus f.masterCrewFineFen 200000 2000000),
       f.hasOneOfThirteenViolations.and (optBandStatus f.crewCertSuspensionMonths 3 12),
       f.hasOneOfThirteenViolations.and f.seriousCircumstance⟩)
    (externalFacts := ["十三项法定违法行为认定、情节严重认定及拟处罚款分数与暂扣月数"])

theorem art103_nav_op_liability_full_spec (f : Art103Facts) :
    ((art103NavigationOperationLiability.expected f).ownerFineInBand = .established ↔
      f.hasOneOfThirteenViolations = .established ∧ ∃ x, f.ownerFineFen = some x ∧ 2000000 ≤ x ∧ x ≤ 20000000) ∧
    ((art103NavigationOperationLiability.expected f).ownerFineInBand = .negated ↔
      f.hasOneOfThirteenViolations = .negated ∨ ∃ x, f.ownerFineFen = some x ∧ (x < 2000000 ∨ 20000000 < x)) ∧
    ((art103NavigationOperationLiability.expected f).masterCrewFineInBand = .established ↔
      f.hasOneOfThirteenViolations = .established ∧ ∃ x, f.masterCrewFineFen = some x ∧ 200000 ≤ x ∧ x ≤ 2000000) ∧
    ((art103NavigationOperationLiability.expected f).masterCrewFineInBand = .negated ↔
      f.hasOneOfThirteenViolations = .negated ∨ ∃ x, f.masterCrewFineFen = some x ∧ (x < 200000 ∨ 2000000 < x)) ∧
    ((art103NavigationOperationLiability.expected f).crewSuspensionInBand = .established ↔
      f.hasOneOfThirteenViolations = .established ∧ ∃ m, f.crewCertSuspensionMonths = some m ∧ 3 ≤ m ∧ m ≤ 12) ∧
    ((art103NavigationOperationLiability.expected f).crewSuspensionInBand = .negated ↔
      f.hasOneOfThirteenViolations = .negated ∨ ∃ m, f.crewCertSuspensionMonths = some m ∧ (m < 3 ∨ 12 < m)) ∧
    ((art103NavigationOperationLiability.expected f).seriousRevocationRequired = .established ↔
      f.hasOneOfThirteenViolations = .established ∧ f.seriousCircumstance = .established) ∧
    ((art103NavigationOperationLiability.expected f).seriousRevocationRequired = .negated ↔
      f.hasOneOfThirteenViolations = .negated ∨ f.seriousCircumstance = .negated) := by
  simp [art103NavigationOperationLiability, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, optBandStatus_est, optBandStatus_neg]

/-! ## 第105条：未经许可或超区施工作业（第1款）与未提前报告水上水下活动（第2款） -/

/-- 第105条：两款海上施工作业与水上水下活动违法责任要件（严格跳过 `main` 已有第104条）。 -/
@[legal_model] structure Art105Facts where
  constructionPermitOrZoneBreach : FactStatus
  seriousCircumstance : FactStatus
  para1OwnerFineFen : Option Nat
  para1MasterCrewFineFen : Option Nat
  para1SuspensionMonths : Option Nat
  unreportedWaterUnderwaterActivity : FactStatus
  para2OwnerFineFen : Option Nat
  para2MasterCrewFineFen : Option Nat
  deriving DecidableEq, Repr

/-- 第105条六输出：`(第1款船方3万-30万合档, 第1款船长责任船员3千-3万罚款合档, 第1款船长责任船员6-12月暂扣合档, 第1款情节严重吊证, 第2款船方1万-3万合档, 第2款船长责任船员2千-2万合档)`。 -/
@[legal_model] structure Art105Outcome where
  para1OwnerFineInBand : FactStatus
  para1MasterCrewFineAltInBand : FactStatus
  para1SuspensionAltInBand : FactStatus
  para1SeriousRevocation : FactStatus
  para2OwnerFineInBand : FactStatus
  para2MasterCrewFineInBand : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art105ConstructionAndActivityLiability : LegalModel (Art105Facts → Art105Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 105) "1"
      "船舶、海上设施未经许可从事海上施工作业，或者未按照许可要求、超出核定的安全作业区进行作业的，由海事管理机构责令改正，对违法船舶、海上设施的所有人、经营人或者管理人处三万元以上三十万元以下的罚款，对船长、责任船员处三千元以上三万元以下的罚款，或者暂扣船员适任证书六个月至十二个月；情节严重的，吊销船长、责任船员的船员适任证书。")
    "第105条第1款对未经许可或违反许可/超区施工作业处责令改正、船方3万至30万元、船长责任船员3千至3万元罚款或暂扣适任证书6至12个月、情节严重吊证；第2款对可能影响交通安全水上水下活动未提前报告处船方1万至3万元、船长责任船员2千至2万元罚款。"
    "分别对应第48条施工作业许可与第49条提前十个工作日报告义务。"
    (supporting := [.related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 105) "2"
      "从事可能影响海上交通安全的水上水下活动，未按规定提前报告海事管理机构的，由海事管理机构对违法船舶、海上设施的所有人、经营人或者管理人处一万元以上三万元以下的罚款，对船长、责任船员处二千元以上二万元以下的罚款。")
      "第105条第2款未按规定提前报告水上水下活动法律责任。"])
    (fun f =>
      ⟨f.constructionPermitOrZoneBreach.and (optBandStatus f.para1OwnerFineFen 3000000 30000000),
       f.constructionPermitOrZoneBreach.and (optBandStatus f.para1MasterCrewFineFen 300000 3000000),
       f.constructionPermitOrZoneBreach.and (optBandStatus f.para1SuspensionMonths 6 12),
       f.constructionPermitOrZoneBreach.and f.seriousCircumstance,
       f.unreportedWaterUnderwaterActivity.and (optBandStatus f.para2OwnerFineFen 1000000 3000000),
       f.unreportedWaterUnderwaterActivity.and (optBandStatus f.para2MasterCrewFineFen 200000 2000000)⟩)
    (externalFacts := ["未经许可/超区施工作业与未提前报告水上水下活动事实、情节严重及各档罚款分数与暂扣月数"])

theorem art105_construction_activity_liability_full_spec (f : Art105Facts) :
    ((art105ConstructionAndActivityLiability.expected f).para1OwnerFineInBand = .established ↔
      f.constructionPermitOrZoneBreach = .established ∧ ∃ x, f.para1OwnerFineFen = some x ∧ 3000000 ≤ x ∧ x ≤ 30000000) ∧
    ((art105ConstructionAndActivityLiability.expected f).para1OwnerFineInBand = .negated ↔
      f.constructionPermitOrZoneBreach = .negated ∨ ∃ x, f.para1OwnerFineFen = some x ∧ (x < 3000000 ∨ 30000000 < x)) ∧
    ((art105ConstructionAndActivityLiability.expected f).para1MasterCrewFineAltInBand = .established ↔
      f.constructionPermitOrZoneBreach = .established ∧ ∃ x, f.para1MasterCrewFineFen = some x ∧ 300000 ≤ x ∧ x ≤ 3000000) ∧
    ((art105ConstructionAndActivityLiability.expected f).para1MasterCrewFineAltInBand = .negated ↔
      f.constructionPermitOrZoneBreach = .negated ∨ ∃ x, f.para1MasterCrewFineFen = some x ∧ (x < 300000 ∨ 3000000 < x)) ∧
    ((art105ConstructionAndActivityLiability.expected f).para1SuspensionAltInBand = .established ↔
      f.constructionPermitOrZoneBreach = .established ∧ ∃ m, f.para1SuspensionMonths = some m ∧ 6 ≤ m ∧ m ≤ 12) ∧
    ((art105ConstructionAndActivityLiability.expected f).para1SuspensionAltInBand = .negated ↔
      f.constructionPermitOrZoneBreach = .negated ∨ ∃ m, f.para1SuspensionMonths = some m ∧ (m < 6 ∨ 12 < m)) ∧
    ((art105ConstructionAndActivityLiability.expected f).para1SeriousRevocation = .established ↔
      f.constructionPermitOrZoneBreach = .established ∧ f.seriousCircumstance = .established) ∧
    ((art105ConstructionAndActivityLiability.expected f).para1SeriousRevocation = .negated ↔
      f.constructionPermitOrZoneBreach = .negated ∨ f.seriousCircumstance = .negated) ∧
    ((art105ConstructionAndActivityLiability.expected f).para2OwnerFineInBand = .established ↔
      f.unreportedWaterUnderwaterActivity = .established ∧ ∃ x, f.para2OwnerFineFen = some x ∧ 1000000 ≤ x ∧ x ≤ 3000000) ∧
    ((art105ConstructionAndActivityLiability.expected f).para2OwnerFineInBand = .negated ↔
      f.unreportedWaterUnderwaterActivity = .negated ∨ ∃ x, f.para2OwnerFineFen = some x ∧ (x < 1000000 ∨ 3000000 < x)) ∧
    ((art105ConstructionAndActivityLiability.expected f).para2MasterCrewFineInBand = .established ↔
      f.unreportedWaterUnderwaterActivity = .established ∧ ∃ x, f.para2MasterCrewFineFen = some x ∧ 200000 ≤ x ∧ x ≤ 2000000) ∧
    ((art105ConstructionAndActivityLiability.expected f).para2MasterCrewFineInBand = .negated ↔
      f.unreportedWaterUnderwaterActivity = .negated ∨ ∃ x, f.para2MasterCrewFineFen = some x ∧ (x < 200000 ∨ 2000000 < x)) := by
  simp [art105ConstructionAndActivityLiability, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, optBandStatus_est, optBandStatus_neg]

end CnLaw.Semantics.Administrative.MaritimeTrafficSafetyDisjoint.LegalLiabilityA
