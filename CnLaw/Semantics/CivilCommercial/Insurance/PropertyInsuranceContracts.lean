import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.CivilCommercial.Insurance.Common

/-!
# 《中华人民共和国保险法》第二章第三节财产保险合同（第48、51、53至55、58至66条）

- **正式法名**：《中华人民共和国保险法》（全国目录 `cn_03_010`）
- **版本与施行**：2015 年 4 月 24 日第三次修正并施行（逐字核对固定镜像
  `lexifina/china-law@8cfb75cfc5/法律/保险法`，共 14 条；严格排除主干既有第 49、50、52、57 条及在途第 56 条）。
- **已建模条款**（14 条）：第 48 条出险时无保险利益不得请求赔偿、第 51 条保险标的安全维护与检查建议及经同意安全预防、
  第 53 条危险程度或保险价值明显减少按日退费、第 54 条责任开始前后投保人解约退费分流、
  第 55 条定值/不定值赔偿标准及超额保险部分无效与不足额比例赔偿、
  第 58 条部分损失精确 30 日内解约与保险人提前 15 日通知解约及未受损部分退费、
  第 59 条足额与不足额全损赔付后残值权利移转、第 60 条财产险代位求偿权与已获第三者赔偿扣减及余损保留、
  第 61 条赔付前后放弃对第三者求偿权与过错妨碍代位扣减返还、第 62 条家庭成员或组成人员仅限故意始得代位规则、
  第 63 条代位求偿必要文件与知情协助义务、第 64 条查勘定损必要合理费用由保险人承担、
  **第 65 条责任保险直接赔偿、未赔第三者不得赔付被保险人及“被保险人怠于请求”第三者直接请求权触发条件双候选未核验解释精确分歧域与见证**、
  第 66 条责任保险仲裁诉讼及必要合理费用由保险人承担（除另有约定外）。
-/

namespace CnLaw.Semantics.CivilCommercial.InsuranceLawDisjoint.PropertyInsuranceContracts

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.LegalModel CnLaw.Interpretation
open CnLaw.Semantics.CivilCommercial.InsuranceLawDisjoint

/-- 第48条：保险事故发生时被保险人对保险标的不具有保险利益的，不得请求赔偿保险金。 -/
@[legal_model] structure Art48Facts where
  accidentOccurred : FactStatus
  insuredHasInterestAtAccident : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art48ClaimBarredWithoutInterest : LegalModel (Art48Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 48) "1"
      "保险事故发生时，被保险人对保险标的不具有保险利益的，不得向保险人请求赔偿保险金。")
    "财产保险事故发生时，被保险人对保险标的不具有保险利益的，依法不得向保险人请求赔偿保险金。"
    "与第12条第2款呼应：合同订立时无保险利益但出险时已取得利益的，不触发本条不得请求赔偿之限制。"
    (fun f => f.accidentOccurred.and f.insuredHasInterestAtAccident.not)
    (externalFacts := ["是否发生保险事故及出险时被保险人是否具有保险利益"])

theorem art48_no_interest_claim_barred_full_spec (f : Art48Facts) :
    (art48ClaimBarredWithoutInterest.expected f = .established ↔
      f.accidentOccurred = .established ∧ f.insuredHasInterestAtAccident = .negated) ∧
    (art48ClaimBarredWithoutInterest.expected f = .negated ↔
      f.accidentOccurred = .negated ∨ f.insuredHasInterestAtAccident = .established) := by
  simp [art48ClaimBarredWithoutInterest, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第51条：保险标的安全维护、违约加费/解约及经被保险人同意采取安全预防措施。 -/
@[legal_model] structure Art51Facts where
  insuredCompliesSafetyRegs : FactStatus
  breachedAgreedSafetyDuty : FactStatus
  insurerTakesPreventiveMeasure : FactStatus
  insuredConsentedToPrevention : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art51Outcome where
  statutorySafetyDutyMet : FactStatus
  insurerMayIncreasePremiumOrRescind : FactStatus
  preventiveMeasureAuthorized : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art51SubjectSafetyAndPrevention : LegalModel (Art51Facts → Art51Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 51) "3"
      "投保人、被保险人未按照约定履行其对保险标的的安全应尽责任的，保险人有权要求增加保险费或者解除合同。")
    "被保险人须遵守国家安全规定维护标的安全；未依约履行安全应尽责任的，保险人可要求加费或解除合同；保险人自行采取安全预防措施须经被保险人同意。"
    "安全检查与书面消除隐患建议权依第51条第2款结合合同约定行使。"
    (fun f =>
      ⟨f.insuredCompliesSafetyRegs,
       f.breachedAgreedSafetyDuty,
       f.insurerTakesPreventiveMeasure.and f.insuredConsentedToPrevention⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 51) "1"
        "被保险人应当遵守国家有关消防、安全、生产操作、劳动保护等方面的规定，维护保险标的的安全。")
        "第51条第1款法定安全维护义务",
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 51) "2"
        "保险人可以按照合同约定对保险标的的安全状况进行检查，及时向投保人、被保险人提出消除不安全因素和隐患的书面建议。")
        "第51条第2款安全检查与书面建议权",
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 51) "4"
        "保险人为维护保险标的的安全，经被保险人同意，可以采取安全预防措施。")
        "第51条第4款采取安全预防措施须经被保险人同意"
    ])
    (externalFacts := ["遵守安全规定、是否违反约定安全责任及预防措施是否经被保险人同意"])

theorem art51_subject_safety_full_spec (f : Art51Facts) :
    ((art51SubjectSafetyAndPrevention.expected f).statutorySafetyDutyMet = .established ↔
      f.insuredCompliesSafetyRegs = .established) ∧
    ((art51SubjectSafetyAndPrevention.expected f).statutorySafetyDutyMet = .negated ↔
      f.insuredCompliesSafetyRegs = .negated) ∧
    ((art51SubjectSafetyAndPrevention.expected f).insurerMayIncreasePremiumOrRescind = .established ↔
      f.breachedAgreedSafetyDuty = .established) ∧
    ((art51SubjectSafetyAndPrevention.expected f).insurerMayIncreasePremiumOrRescind = .negated ↔
      f.breachedAgreedSafetyDuty = .negated) ∧
    ((art51SubjectSafetyAndPrevention.expected f).preventiveMeasureAuthorized = .established ↔
      f.insurerTakesPreventiveMeasure = .established ∧ f.insuredConsentedToPrevention = .established) ∧
    ((art51SubjectSafetyAndPrevention.expected f).preventiveMeasureAuthorized = .negated ↔
      f.insurerTakesPreventiveMeasure = .negated ∨ f.insuredConsentedToPrevention = .negated) := by
  simp [art51SubjectSafetyAndPrevention, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第53条：危险程度或保险价值明显减少时的降费并按日退费义务（除合同另有约定外）。 -/
@[legal_model] structure Art53Facts where
  riskMateriallyDecreased : FactStatus
  insurableValueMateriallyDecreased : FactStatus
  contractProvidesOtherwise : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art53PremiumReductionAndDailyRefund : LegalModel (Art53Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 53) "1"
      "有下列情形之一的，除合同另有约定外，保险人应当降低保险费，并按日计算退还相应的保险费：\n（一）据以确定保险费率的有关情况发生变化，保险标的的危险程度明显减少的；\n（二）保险标的的保险价值明显减少的。")
    "除合同另有约定外，保险标的危险程度明显减少或者保险价值明显减少的，保险人应当降低保险费并按日计算退还相应保费。"
    "“明显减少”的量化程度结合费率厘定基础与标的评估报告由个案核定。"
    (fun f =>
      (f.riskMateriallyDecreased.or f.insurableValueMateriallyDecreased).and
        f.contractProvidesOtherwise.not)
    (externalFacts := ["危险程度是否明显减少、保险价值是否明显减少以及合同是否另有约定"])

theorem art53_premium_reduction_full_spec (f : Art53Facts) :
    (art53PremiumReductionAndDailyRefund.expected f = .established ↔
      (f.riskMateriallyDecreased = .established ∨ f.insurableValueMateriallyDecreased = .established) ∧
      f.contractProvidesOtherwise = .negated) ∧
    (art53PremiumReductionAndDailyRefund.expected f = .negated ↔
      (f.riskMateriallyDecreased = .negated ∧ f.insurableValueMateriallyDecreased = .negated) ∨
      f.contractProvidesOtherwise = .established) := by
  simp [art53PremiumReductionAndDailyRefund, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第54条：保险责任开始前与开始后投保人要求解除合同的退费分流。 -/
@[legal_model] structure Art54Facts where
  policyholderRequestsRescission : FactStatus
  liabilityAlreadyCommenced : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art54Outcome where
  preInceptionFeeAndFullRefundTrack : FactStatus
  postInceptionDeductEarnedAndRefundTrack : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art54RescissionRefundTracks : LegalModel (Art54Facts → Art54Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 54) "1"
      "保险责任开始前，投保人要求解除合同的，应当按照合同约定向保险人支付手续费，保险人应当退还保险费。保险责任开始后，投保人要求解除合同的，保险人应当将已收取的保险费，按照合同约定扣除自保险责任开始之日起至合同解除之日止应收的部分后，退还投保人。")
    "投保人要求解除财产保险合同的：责任开始前按约付手续费并退保费；责任开始后扣除自责任开始日至解除日应收部分后退还剩余保费。"
    "货物运输保险及运输工具航程保险责任开始后禁止任意解除由主干既有第50条规范。"
    (fun f =>
      ⟨f.policyholderRequestsRescission.and f.liabilityAlreadyCommenced.not,
       f.policyholderRequestsRescission.and f.liabilityAlreadyCommenced⟩)
    (externalFacts := ["投保人是否请求解除合同及保险责任是否已经开始"])

theorem art54_rescission_refund_tracks_full_spec (f : Art54Facts) :
    ((art54RescissionRefundTracks.expected f).preInceptionFeeAndFullRefundTrack = .established ↔
      f.policyholderRequestsRescission = .established ∧ f.liabilityAlreadyCommenced = .negated) ∧
    ((art54RescissionRefundTracks.expected f).preInceptionFeeAndFullRefundTrack = .negated ↔
      f.policyholderRequestsRescission = .negated ∨ f.liabilityAlreadyCommenced = .established) ∧
    ((art54RescissionRefundTracks.expected f).postInceptionDeductEarnedAndRefundTrack = .established ↔
      f.policyholderRequestsRescission = .established ∧ f.liabilityAlreadyCommenced = .established) ∧
    ((art54RescissionRefundTracks.expected f).postInceptionDeductEarnedAndRefundTrack = .negated ↔
      f.policyholderRequestsRescission = .negated ∨ f.liabilityAlreadyCommenced = .negated) := by
  simp [art54RescissionRefundTracks, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第55条：定值/不定值保险标准、超额保险超过部分无效退费与不足额比例赔偿（精确整数分）。 -/
@[legal_model] structure Art55Facts where
  insurableValueAgreedInContract : FactStatus
  sumInsuredFen : Option Nat
  insurableValueFen : Option Nat
  contractProvidesOtherwiseForUnderinsurance : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art55Outcome where
  usesAgreedValueStandard : FactStatus
  usesActualValueAtAccidentStandard : FactStatus
  overInsuranceExcessVoidAndRefund : FactStatus
  underInsuranceProRataApplies : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art55ValuationAndCoverageRatio : LegalModel (Art55Facts → Art55Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 55) "3"
      "保险金额不得超过保险价值。超过保险价值的，超过部分无效，保险人应当退还相应的保险费。")
    "约定并载明保险价值的以约定价值为赔付标准，未约定的以出险时实际价值为标准；保额超保险价值的超过部分无效并退相应保费；保额低于保险价值且无另约的按保额与价值比例赔偿。"
    "保额等于保险价值时既不触发超额无效也不触发不足额比例缩减；金额未核定时保持未定。"
    (fun f =>
      ⟨f.insurableValueAgreedInContract,
       f.insurableValueAgreedInContract.not,
       optNatGtStatus f.sumInsuredFen f.insurableValueFen,
       (optNatGtStatus f.insurableValueFen f.sumInsuredFen).and
         f.contractProvidesOtherwiseForUnderinsurance.not⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 55) "1"
        "投保人和保险人约定保险标的的保险价值并在合同中载明的，保险标的发生损失时，以约定的保险价值为赔偿计算标准。")
        "第55条第1款定值保险标准",
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 55) "2"
        "投保人和保险人未约定保险标的的保险价值的，保险标的发生损失时，以保险事故发生时保险标的的实际价值为赔偿计算标准。")
        "第55条第2款不定值保险标准",
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 55) "4"
        "保险金额低于保险价值的，除合同另有约定外，保险人按照保险金额与保险价值的比例承担赔偿保险金的责任。")
        "第55条第4款不足额保险比例赔偿"
    ])
    (externalFacts := ["是否约定载明保险价值、保险金额与保险价值（分）及不足额时合同是否另有约定"])

theorem art55_valuation_coverage_ratio_full_spec (f : Art55Facts) :
    ((art55ValuationAndCoverageRatio.expected f).usesAgreedValueStandard = .established ↔
      f.insurableValueAgreedInContract = .established) ∧
    ((art55ValuationAndCoverageRatio.expected f).usesAgreedValueStandard = .negated ↔
      f.insurableValueAgreedInContract = .negated) ∧
    ((art55ValuationAndCoverageRatio.expected f).usesActualValueAtAccidentStandard = .established ↔
      f.insurableValueAgreedInContract = .negated) ∧
    ((art55ValuationAndCoverageRatio.expected f).usesActualValueAtAccidentStandard = .negated ↔
      f.insurableValueAgreedInContract = .established) ∧
    ((art55ValuationAndCoverageRatio.expected f).overInsuranceExcessVoidAndRefund = .established ↔
      ∃ s v, f.sumInsuredFen = some s ∧ f.insurableValueFen = some v ∧ v < s) ∧
    ((art55ValuationAndCoverageRatio.expected f).overInsuranceExcessVoidAndRefund = .negated ↔
      ∃ s v, f.sumInsuredFen = some s ∧ f.insurableValueFen = some v ∧ s ≤ v) ∧
    ((art55ValuationAndCoverageRatio.expected f).underInsuranceProRataApplies = .established ↔
      (∃ v s, f.insurableValueFen = some v ∧ f.sumInsuredFen = some s ∧ s < v) ∧
      f.contractProvidesOtherwiseForUnderinsurance = .negated) ∧
    ((art55ValuationAndCoverageRatio.expected f).underInsuranceProRataApplies = .negated ↔
      (∃ v s, f.insurableValueFen = some v ∧ f.sumInsuredFen = some s ∧ v ≤ s) ∨
      f.contractProvidesOtherwiseForUnderinsurance = .established) := by
  simp [art55ValuationAndCoverageRatio, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff,
    optNatGtStatus_est, optNatGtStatus_neg]

/-- 第58条：部分损失后30日内投保人解除权、保险人提前15日通知解除权及未受损部分退费。 -/
@[legal_model] structure Art58Facts where
  partialLossOccurred : FactStatus
  indemnityDate : Ymd
  policyholderRescissionDate : Ymd
  contractBarsInsurerRescission : FactStatus
  insurerNoticeDate : Ymd
  insurerRescissionDate : Ymd
  deriving DecidableEq, Repr

@[legal_model] structure Art58Outcome where
  policyholderMayRescindWithin30Days : FactStatus
  insurerMayRescindWith15DayNotice : FactStatus
  undamagedPartUnearnedRefundOnRescission : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art58PartialLossRescission : LegalModel (Art58Facts → Art58Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 58) "1"
      "保险标的发生部分损失的，自保险人赔偿之日起三十日内，投保人可以解除合同；除合同另有约定外，保险人也可以解除合同，但应当提前十五日通知投保人。")
    "部分损失后，投保人可自保险人赔偿日起精确30日内解除合同；除合同另有约定外，保险人须提前至少15日通知投保人始得解除；解除后须扣除应收部分退还未受损部分保费。"
    "日期无效时保持未定，不折算近似天数。"
    (fun f =>
      let phOk := f.partialLossOccurred.and (withinDaysStatus f.indemnityDate f.policyholderRescissionDate 30)
      let insOk :=
        fsAnd3 f.partialLossOccurred f.contractBarsInsurerRescission.not
          (advanceDaysMetStatus f.insurerNoticeDate f.insurerRescissionDate 15)
      ⟨phOk, insOk, phOk.or insOk⟩)
    (supporting := [.related
      (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 58) "2"
        "合同解除的，保险人应当将保险标的未受损失部分的保险费，按照合同约定扣除自保险责任开始之日起至合同解除之日止应收的部分后，退还投保人。")
      "第58条第2款未受损失部分保费扣除应收后退还"])
    (externalFacts := ["是否发生部分损失、赔付日、投保人解约日、合同有无限制及保险人通知日与解约日"])

theorem art58_partial_loss_rescission_full_spec (f : Art58Facts) :
    ((art58PartialLossRescission.expected f).policyholderMayRescindWithin30Days = .established ↔
      f.partialLossOccurred = .established ∧
      f.indemnityDate.valid = true ∧ f.policyholderRescissionDate.valid = true ∧
      f.indemnityDate.toOrdinal ≤ f.policyholderRescissionDate.toOrdinal ∧
      f.policyholderRescissionDate.toOrdinal ≤ f.indemnityDate.toOrdinal + 30) ∧
    ((art58PartialLossRescission.expected f).policyholderMayRescindWithin30Days = .negated ↔
      f.partialLossOccurred = .negated ∨
      (f.indemnityDate.valid = true ∧ f.policyholderRescissionDate.valid = true ∧
        ¬ (f.indemnityDate.toOrdinal ≤ f.policyholderRescissionDate.toOrdinal ∧
           f.policyholderRescissionDate.toOrdinal ≤ f.indemnityDate.toOrdinal + 30))) ∧
    ((art58PartialLossRescission.expected f).insurerMayRescindWith15DayNotice = .established ↔
      f.partialLossOccurred = .established ∧
      f.contractBarsInsurerRescission = .negated ∧
      f.insurerNoticeDate.valid = true ∧ f.insurerRescissionDate.valid = true ∧
      f.insurerNoticeDate.toOrdinal + 15 ≤ f.insurerRescissionDate.toOrdinal) ∧
    ((art58PartialLossRescission.expected f).insurerMayRescindWith15DayNotice = .negated ↔
      f.partialLossOccurred = .negated ∨
      f.contractBarsInsurerRescission = .established ∨
      (f.insurerNoticeDate.valid = true ∧ f.insurerRescissionDate.valid = true ∧
        f.insurerRescissionDate.toOrdinal < f.insurerNoticeDate.toOrdinal + 15)) ∧
    ((art58PartialLossRescission.expected f).undamagedPartUnearnedRefundOnRescission = .established ↔
      ((f.partialLossOccurred = .established ∧
        f.indemnityDate.valid = true ∧ f.policyholderRescissionDate.valid = true ∧
        f.indemnityDate.toOrdinal ≤ f.policyholderRescissionDate.toOrdinal ∧
        f.policyholderRescissionDate.toOrdinal ≤ f.indemnityDate.toOrdinal + 30) ∨
       (f.partialLossOccurred = .established ∧
        f.contractBarsInsurerRescission = .negated ∧
        f.insurerNoticeDate.valid = true ∧ f.insurerRescissionDate.valid = true ∧
        f.insurerNoticeDate.toOrdinal + 15 ≤ f.insurerRescissionDate.toOrdinal))) ∧
    ((art58PartialLossRescission.expected f).undamagedPartUnearnedRefundOnRescission = .negated ↔
      (f.partialLossOccurred = .negated ∨
       (f.indemnityDate.valid = true ∧ f.policyholderRescissionDate.valid = true ∧
         ¬ (f.indemnityDate.toOrdinal ≤ f.policyholderRescissionDate.toOrdinal ∧
            f.policyholderRescissionDate.toOrdinal ≤ f.indemnityDate.toOrdinal + 30))) ∧
      (f.partialLossOccurred = .negated ∨
       f.contractBarsInsurerRescission = .established ∨
       (f.insurerNoticeDate.valid = true ∧ f.insurerRescissionDate.valid = true ∧
         f.insurerRescissionDate.toOrdinal < f.insurerNoticeDate.toOrdinal + 15))) := by
  simp [art58PartialLossRescission, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fsAnd3_est, fsAnd3_neg, fs_or_eq_established_iff,
    fs_or_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff,
    withinDaysStatus_est, withinDaysStatus_neg, advanceDaysMetStatus_est, advanceDaysMetStatus_neg]

/-- 第59条：足额与不足额支付全部保险金额后受损保险标的残值权利移转。 -/
@[legal_model] structure Art59Facts where
  accidentOccurred : FactStatus
  insurerPaidFullSumInsured : FactStatus
  sumInsuredFen : Option Nat
  insurableValueFen : Option Nat
  deriving DecidableEq, Repr

@[legal_model] structure Art59Outcome where
  fullSalvageRightsTransferToInsurer : FactStatus
  proportionalSalvageRightsTransferToInsurer : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art59SalvageRightsTransfer : LegalModel (Art59Facts → Art59Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 59) "1"
      "保险事故发生后，保险人已支付了全部保险金额，并且保险金额等于保险价值的，受损保险标的的全部权利归于保险人；保险金额低于保险价值的，保险人按照保险金额与保险价值的比例取得受损保险标的的部分权利。")
    "出险且保险人支付全部保险金额后：保额等于保险价值的，受损标的的全部权利归于保险人；保额低于保险价值的，按保额与保险价值比例取得部分权利。"
    "保额超过保险价值时超过部分依第55条第3款无效，故不产生高于100%之标的权利。"
    (fun f =>
      let eqStatus : FactStatus :=
        match f.sumInsuredFen, f.insurableValueFen with
        | some s, some v => FactStatus.ofBool (decide (s = v))
        | _, _ => .undetermined
      let base := f.accidentOccurred.and f.insurerPaidFullSumInsured
      ⟨base.and eqStatus, base.and (optNatGtStatus f.insurableValueFen f.sumInsuredFen)⟩)
    (externalFacts := ["出险、是否已支付全部保额以及保额与保险价值（分）"])

theorem art59_salvage_rights_full_spec (f : Art59Facts) :
    ((art59SalvageRightsTransfer.expected f).fullSalvageRightsTransferToInsurer = .established ↔
      f.accidentOccurred = .established ∧
      f.insurerPaidFullSumInsured = .established ∧
      ∃ s v, f.sumInsuredFen = some s ∧ f.insurableValueFen = some v ∧ s = v) ∧
    ((art59SalvageRightsTransfer.expected f).fullSalvageRightsTransferToInsurer = .negated ↔
      f.accidentOccurred = .negated ∨
      f.insurerPaidFullSumInsured = .negated ∨
      ∃ s v, f.sumInsuredFen = some s ∧ f.insurableValueFen = some v ∧ s ≠ v) ∧
    ((art59SalvageRightsTransfer.expected f).proportionalSalvageRightsTransferToInsurer = .established ↔
      f.accidentOccurred = .established ∧
      f.insurerPaidFullSumInsured = .established ∧
      ∃ v s, f.insurableValueFen = some v ∧ f.sumInsuredFen = some s ∧ s < v) ∧
    ((art59SalvageRightsTransfer.expected f).proportionalSalvageRightsTransferToInsurer = .negated ↔
      f.accidentOccurred = .negated ∨
      f.insurerPaidFullSumInsured = .negated ∨
      ∃ v s, f.insurableValueFen = some v ∧ f.sumInsuredFen = some s ∧ v ≤ s) := by
  cases hs : f.sumInsuredFen <;> cases hv : f.insurableValueFen
  · simp [art59SalvageRightsTransfer, LegalModel.literal, hs, hv, fs_and_eq_established_iff,
      fs_and_eq_negated_iff, optNatGtStatus]
  · simp [art59SalvageRightsTransfer, LegalModel.literal, hs, hv, fs_and_eq_established_iff,
      fs_and_eq_negated_iff, optNatGtStatus]
  · simp [art59SalvageRightsTransfer, LegalModel.literal, hs, hv, fs_and_eq_established_iff,
      fs_and_eq_negated_iff, optNatGtStatus]
  · case some.some s v =>
    have heq1 : FactStatus.ofBool (decide (s = v)) = .established ↔ s = v := by
      by_cases h : s = v <;> simp [FactStatus.ofBool, h]
    have heq2 : FactStatus.ofBool (decide (s = v)) = .negated ↔ s ≠ v := by
      by_cases h : s = v <;> simp [FactStatus.ofBool, h]
    simp [art59SalvageRightsTransfer, LegalModel.literal, hs, hv, fs_and_eq_established_iff,
      fs_and_eq_negated_iff, optNatGtStatus_est, optNatGtStatus_neg, heq1, heq2, and_assoc, or_assoc]

/-- 第60条：第三者损害保险标的之代位求偿权、已获第三者赔偿扣减与未获赔偿部分追偿保留。 -/
@[legal_model] structure Art60Facts where
  thirdPartyDamagedSubjectCausingAccident : FactStatus
  insurerPaidIndemnity : FactStatus
  insuredAlreadyRecoveredFromThirdParty : FactStatus
  uncompensatedLossRemains : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art60Outcome where
  insurerSubrogationAcquired : FactStatus
  insurerMayDeductThirdPartyRecovery : FactStatus
  insuredRetainsClaimForRemainder : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art60PropertySubrogation : LegalModel (Art60Facts → Art60Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 60) "1"
      "因第三者对保险标的的损害而造成保险事故的，保险人自向被保险人赔偿保险金之日起，在赔偿金额范围内代位行使被保险人对第三者请求赔偿的权利。")
    "第三者致损出险且保险人赔付后，保险人在赔偿金额范围内取得代位求偿权；被保险人已从第三者获赔的，保险人赔付时可相应扣减；代位权不影响被保险人就未获赔部分继续向第三者索赔。"
    "对被保险人家庭成员或组成人员的代位限制另由第62条规范。"
    (fun f =>
      ⟨f.thirdPartyDamagedSubjectCausingAccident.and f.insurerPaidIndemnity,
       f.thirdPartyDamagedSubjectCausingAccident.and f.insuredAlreadyRecoveredFromThirdParty,
       f.thirdPartyDamagedSubjectCausingAccident.and f.uncompensatedLossRemains⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 60) "2"
        "前款规定的保险事故发生后，被保险人已经从第三者取得损害赔偿的，保险人赔偿保险金时，可以相应扣减被保险人从第三者已取得的赔偿金额。")
        "第60条第2款扣减已从第三者取得之赔偿",
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 60) "3"
        "保险人依照本条第一款规定行使代位请求赔偿的权利，不影响被保险人就未取得赔偿的部分向第三者请求赔偿的权利。")
        "第60条第3款保留被保险人就未获赔部分向第三者求偿权"
    ])
    (externalFacts := ["是否第三者致损出险、保险人是否赔付、是否已从第三者获赔及是否存在未获赔余损"])

theorem art60_property_subrogation_full_spec (f : Art60Facts) :
    ((art60PropertySubrogation.expected f).insurerSubrogationAcquired = .established ↔
      f.thirdPartyDamagedSubjectCausingAccident = .established ∧ f.insurerPaidIndemnity = .established) ∧
    ((art60PropertySubrogation.expected f).insurerSubrogationAcquired = .negated ↔
      f.thirdPartyDamagedSubjectCausingAccident = .negated ∨ f.insurerPaidIndemnity = .negated) ∧
    ((art60PropertySubrogation.expected f).insurerMayDeductThirdPartyRecovery = .established ↔
      f.thirdPartyDamagedSubjectCausingAccident = .established ∧
      f.insuredAlreadyRecoveredFromThirdParty = .established) ∧
    ((art60PropertySubrogation.expected f).insurerMayDeductThirdPartyRecovery = .negated ↔
      f.thirdPartyDamagedSubjectCausingAccident = .negated ∨
      f.insuredAlreadyRecoveredFromThirdParty = .negated) ∧
    ((art60PropertySubrogation.expected f).insuredRetainsClaimForRemainder = .established ↔
      f.thirdPartyDamagedSubjectCausingAccident = .established ∧ f.uncompensatedLossRemains = .established) ∧
    ((art60PropertySubrogation.expected f).insuredRetainsClaimForRemainder = .negated ↔
      f.thirdPartyDamagedSubjectCausingAccident = .negated ∨ f.uncompensatedLossRemains = .negated) := by
  simp [art60PropertySubrogation, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第61条：赔付前后放弃对第三者求偿权以及故意或重大过失妨碍代位求偿权之法律后果。 -/
@[legal_model] structure Art61Facts where
  accidentOccurred : FactStatus
  insurerAlreadyPaid : FactStatus
  insuredWaivedThirdPartyClaim : FactStatus
  insurerConsentedToWaiver : FactStatus
  insuredFaultPreventedSubrogation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art61Outcome where
  insurerExemptByPrePayoutWaiver : FactStatus
  postPayoutWaiverInvalid : FactStatus
  insurerMayDeductOrReclaim : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art61SubrogationWaiverAndImpairment : LegalModel (Art61Facts → Art61Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 61) "1"
      "保险事故发生后，保险人未赔偿保险金之前，被保险人放弃对第三者请求赔偿的权利的，保险人不承担赔偿保险金的责任。")
    "赔付前被保险人放弃对第三者求偿权的，保险人免责；赔付后未经保险人同意放弃的，该放弃行为无效；故意或重大过失致保险人不能行使代位权的，保险人可扣减或要求返还相应保险金。"
    "一般过失或无过错未能协助追偿不触发第61条第3款扣减返还。"
    (fun f =>
      ⟨fsAnd3 f.accidentOccurred f.insurerAlreadyPaid.not f.insuredWaivedThirdPartyClaim,
       fsAnd3 f.insurerAlreadyPaid f.insuredWaivedThirdPartyClaim f.insurerConsentedToWaiver.not,
       f.accidentOccurred.and f.insuredFaultPreventedSubrogation⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 61) "2"
        "保险人向被保险人赔偿保险金后，被保险人未经保险人同意放弃对第三者请求赔偿的权利的，该行为无效。")
        "第61条第2款赔付后未经同意放弃无效",
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 61) "3"
        "被保险人故意或者因重大过失致使保险人不能行使代位请求赔偿的权利的，保险人可以扣减或者要求返还相应的保险金。")
        "第61条第3款故意或重大过失妨碍代位之扣减与返还"
    ])
    (externalFacts := ["出险、赔付先后、放弃求偿权、保险人是否同意以及是否因故意或重大过失妨碍代位"])

theorem art61_subrogation_waiver_full_spec (f : Art61Facts) :
    ((art61SubrogationWaiverAndImpairment.expected f).insurerExemptByPrePayoutWaiver = .established ↔
      f.accidentOccurred = .established ∧ f.insurerAlreadyPaid = .negated ∧
      f.insuredWaivedThirdPartyClaim = .established) ∧
    ((art61SubrogationWaiverAndImpairment.expected f).insurerExemptByPrePayoutWaiver = .negated ↔
      f.accidentOccurred = .negated ∨ f.insurerAlreadyPaid = .established ∨
      f.insuredWaivedThirdPartyClaim = .negated) ∧
    ((art61SubrogationWaiverAndImpairment.expected f).postPayoutWaiverInvalid = .established ↔
      f.insurerAlreadyPaid = .established ∧ f.insuredWaivedThirdPartyClaim = .established ∧
      f.insurerConsentedToWaiver = .negated) ∧
    ((art61SubrogationWaiverAndImpairment.expected f).postPayoutWaiverInvalid = .negated ↔
      f.insurerAlreadyPaid = .negated ∨ f.insuredWaivedThirdPartyClaim = .negated ∨
      f.insurerConsentedToWaiver = .established) ∧
    ((art61SubrogationWaiverAndImpairment.expected f).insurerMayDeductOrReclaim = .established ↔
      f.accidentOccurred = .established ∧ f.insuredFaultPreventedSubrogation = .established) ∧
    ((art61SubrogationWaiverAndImpairment.expected f).insurerMayDeductOrReclaim = .negated ↔
      f.accidentOccurred = .negated ∨ f.insuredFaultPreventedSubrogation = .negated) := by
  simp [art61SubrogationWaiverAndImpairment, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    fs_and_eq_established_iff, fs_and_eq_negated_iff, fs_not_eq_established_iff,
    fs_not_eq_negated_iff]

/-- 第62条：对被保险人家庭成员或组成人员仅在故意造成保险事故时始得行使代位求偿权。 -/
@[legal_model] structure Art62Facts where
  targetIsFamilyMemberOrStaffOfInsured : FactStatus
  causedArt60AccidentIntentionally : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art62Outcome where
  subrogationBarredAgainstTarget : FactStatus
  subrogationPermittedDespiteRelationship : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art62FamilyOrStaffSubrogationBar : LegalModel (Art62Facts → Art62Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 62) "1"
      "除被保险人的家庭成员或者其组成人员故意造成本法第六十条第一款规定的保险事故外，保险人不得对被保险人的家庭成员或者其组成人员行使代位请求赔偿的权利。")
    "对被保险人家庭成员或其组成人员，非因其故意造成第60条第1款保险事故的，保险人一律不得行使代位求偿权；仅在其故意致损时允许代位。"
    "过失（含重大过失）造成事故仍受本条代位禁止保护。"
    (fun f =>
      ⟨f.targetIsFamilyMemberOrStaffOfInsured.and f.causedArt60AccidentIntentionally.not,
       f.targetIsFamilyMemberOrStaffOfInsured.and f.causedArt60AccidentIntentionally⟩)
    (externalFacts := ["追偿对象是否属被保险人家庭成员或组成人员，以及是否系故意造成第60条第1款事故"])

theorem art62_family_staff_subrogation_full_spec (f : Art62Facts) :
    ((art62FamilyOrStaffSubrogationBar.expected f).subrogationBarredAgainstTarget = .established ↔
      f.targetIsFamilyMemberOrStaffOfInsured = .established ∧
      f.causedArt60AccidentIntentionally = .negated) ∧
    ((art62FamilyOrStaffSubrogationBar.expected f).subrogationBarredAgainstTarget = .negated ↔
      f.targetIsFamilyMemberOrStaffOfInsured = .negated ∨
      f.causedArt60AccidentIntentionally = .established) ∧
    ((art62FamilyOrStaffSubrogationBar.expected f).subrogationPermittedDespiteRelationship = .established ↔
      f.targetIsFamilyMemberOrStaffOfInsured = .established ∧
      f.causedArt60AccidentIntentionally = .established) ∧
    ((art62FamilyOrStaffSubrogationBar.expected f).subrogationPermittedDespiteRelationship = .negated ↔
      f.targetIsFamilyMemberOrStaffOfInsured = .negated ∨
      f.causedArt60AccidentIntentionally = .negated) := by
  simp [art62FamilyOrStaffSubrogationBar, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第63条：保险人行使代位求偿权时被保险人的必要文件与知情协助义务。 -/
@[legal_model] structure Art63Facts where
  insurerExercisesSubrogation : FactStatus
  insuredProvidesNecessaryDocsAndKnownFacts : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art63Outcome where
  cooperationDutyTriggered : FactStatus
  cooperationDutyPerformed : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art63SubrogationCooperation : LegalModel (Art63Facts → Art63Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 63) "1"
      "保险人向第三者行使代位请求赔偿的权利时，被保险人应当向保险人提供必要的文件和所知道的有关情况。")
    "保险人向第三者行使代位权时，被保险人负有提供必要文件及所知情况的协助义务。"
    "因故意或重大过失拒不协助致代位权不能行使的，衔接第61条第3款处理。"
    (fun f =>
      ⟨f.insurerExercisesSubrogation,
       f.insurerExercisesSubrogation.and f.insuredProvidesNecessaryDocsAndKnownFacts⟩)
    (externalFacts := ["保险人是否正在行使代位权及被保险人是否提供必要文件与有关情况"])

theorem art63_subrogation_cooperation_full_spec (f : Art63Facts) :
    ((art63SubrogationCooperation.expected f).cooperationDutyTriggered = .established ↔
      f.insurerExercisesSubrogation = .established) ∧
    ((art63SubrogationCooperation.expected f).cooperationDutyTriggered = .negated ↔
      f.insurerExercisesSubrogation = .negated) ∧
    ((art63SubrogationCooperation.expected f).cooperationDutyPerformed = .established ↔
      f.insurerExercisesSubrogation = .established ∧
      f.insuredProvidesNecessaryDocsAndKnownFacts = .established) ∧
    ((art63SubrogationCooperation.expected f).cooperationDutyPerformed = .negated ↔
      f.insurerExercisesSubrogation = .negated ∨
      f.insuredProvidesNecessaryDocsAndKnownFacts = .negated) := by
  simp [art63SubrogationCooperation, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第64条：查明和确定保险事故性质、原因和损失程度的必要合理费用由保险人承担。 -/
@[legal_model] structure Art64Facts where
  expensePaidByInsurerOrInsured : FactStatus
  forDeterminingNatureCauseAndLoss : FactStatus
  necessaryAndReasonable : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art64InvestigationExpenseBorneByInsurer : LegalModel (Art64Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 64) "1"
      "保险人、被保险人为查明和确定保险事故的性质、原因和保险标的的损失程度所支付的必要的、合理的费用，由保险人承担。")
    "保险人或被保险人为查明确定事故性质、原因和标的损失程度所支出的必要且合理费用，由保险人承担。"
    "不必要或不合理费用不在本条保险人法定承担范围内。"
    (fun f => fsAnd3 f.expensePaidByInsurerOrInsured f.forDeterminingNatureCauseAndLoss
      f.necessaryAndReasonable)
    (externalFacts := ["费用支付主体、查勘定损目的及费用是否必要合理"])

theorem art64_investigation_expense_full_spec (f : Art64Facts) :
    (art64InvestigationExpenseBorneByInsurer.expected f = .established ↔
      f.expensePaidByInsurerOrInsured = .established ∧
      f.forDeterminingNatureCauseAndLoss = .established ∧
      f.necessaryAndReasonable = .established) ∧
    (art64InvestigationExpenseBorneByInsurer.expected f = .negated ↔
      f.expensePaidByInsurerOrInsured = .negated ∨
      f.forDeterminingNatureCauseAndLoss = .negated ∨
      f.necessaryAndReasonable = .negated) := by
  simp [art64InvestigationExpenseBorneByInsurer, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-! ### 第65条：责任保险直接赔付、未赔第三者不得赔付被保险人及“怠于请求”双候选解释分歧 -/

/-- 第65条：责任保险赔付流向与第三者直接请求权事实。 -/
@[legal_model] structure Art65Facts where
  isLiabilityInsuranceThirdPartyDamage : FactStatus
  statutoryOrContractualDirectPayPermitted : FactStatus
  insuredLiabilityToThirdPartyDetermined : FactStatus
  insuredRequestedDirectPayToThirdParty : FactStatus
  insuredFailedToRequestInsurer : FactStatus
  thirdPartyFirstDemandedInsuredToRequest : FactStatus
  insuredAlreadyCompensatedThirdParty : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art65Outcome where
  insurerMayPayThirdPartyDirectly : FactStatus
  insurerMustPayThirdPartyOnInsuredRequest : FactStatus
  insurerBarredFromPayingUncompensatingInsured : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art65LiabilityInsuranceDirectPay : LegalModel (Art65Facts → Art65Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 65) "2"
      "责任保险的被保险人给第三者造成损害，被保险人对第三者应负的赔偿责任确定的，根据被保险人的请求，保险人应当直接向该第三者赔偿保险金。被保险人怠于请求的，第三者有权就其应获赔偿部分直接向保险人请求赔偿保险金。")
    "责任保险中，依法或依约可直接赔付第三者；赔偿责任确定且经被保险人请求的，保险人应当直接向第三者赔付；被保险人未向第三者赔偿的，保险人不得向被保险人赔付保险金。"
    "第65条第2款后段“被保险人怠于请求”是否以第三者先行催告/请求被保险人向保险人理赔为前提，另由双候选未核验模型并列呈现。"
    (fun f =>
      ⟨f.isLiabilityInsuranceThirdPartyDamage.and f.statutoryOrContractualDirectPayPermitted,
       fsAnd3 f.isLiabilityInsuranceThirdPartyDamage f.insuredLiabilityToThirdPartyDetermined
         f.insuredRequestedDirectPayToThirdParty,
       f.isLiabilityInsuranceThirdPartyDamage.and f.insuredAlreadyCompensatedThirdParty.not⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 65) "1"
        "保险人对责任保险的被保险人给第三者造成的损害，可以依照法律的规定或者合同的约定，直接向该第三者赔偿保险金。")
        "第65条第1款依法或依约直接向第三者赔偿",
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 65) "3"
        "责任保险的被保险人给第三者造成损害，被保险人未向该第三者赔偿的，保险人不得向被保险人赔偿保险金。")
        "第65条第3款被保险人未赔第三者时禁止向被保险人赔付",
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 65) "4"
        "责任保险是指以被保险人对第三者依法应负的赔偿责任为保险标的的保险。")
        "第65条第4款界定责任保险"
    ])
    (externalFacts := ["是否责任险第三者损害、赔偿责任是否确定、被保险人请求或未向第三者赔偿事实"])

theorem art65_liability_direct_pay_full_spec (f : Art65Facts) :
    ((art65LiabilityInsuranceDirectPay.expected f).insurerMayPayThirdPartyDirectly = .established ↔
      f.isLiabilityInsuranceThirdPartyDamage = .established ∧
      f.statutoryOrContractualDirectPayPermitted = .established) ∧
    ((art65LiabilityInsuranceDirectPay.expected f).insurerMayPayThirdPartyDirectly = .negated ↔
      f.isLiabilityInsuranceThirdPartyDamage = .negated ∨
      f.statutoryOrContractualDirectPayPermitted = .negated) ∧
    ((art65LiabilityInsuranceDirectPay.expected f).insurerMustPayThirdPartyOnInsuredRequest = .established ↔
      f.isLiabilityInsuranceThirdPartyDamage = .established ∧
      f.insuredLiabilityToThirdPartyDetermined = .established ∧
      f.insuredRequestedDirectPayToThirdParty = .established) ∧
    ((art65LiabilityInsuranceDirectPay.expected f).insurerMustPayThirdPartyOnInsuredRequest = .negated ↔
      f.isLiabilityInsuranceThirdPartyDamage = .negated ∨
      f.insuredLiabilityToThirdPartyDetermined = .negated ∨
      f.insuredRequestedDirectPayToThirdParty = .negated) ∧
    ((art65LiabilityInsuranceDirectPay.expected f).insurerBarredFromPayingUncompensatingInsured = .established ↔
      f.isLiabilityInsuranceThirdPartyDamage = .established ∧
      f.insuredAlreadyCompensatedThirdParty = .negated) ∧
    ((art65LiabilityInsuranceDirectPay.expected f).insurerBarredFromPayingUncompensatingInsured = .negated ↔
      f.isLiabilityInsuranceThirdPartyDamage = .negated ∨
      f.insuredAlreadyCompensatedThirdParty = .established) := by
  simp [art65LiabilityInsuranceDirectPay, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fsAnd3_est, fsAnd3_neg, fs_not_eq_established_iff,
    fs_not_eq_negated_iff]

/-- 第65条第2款“被保险人怠于请求”双候选未核验评估结果。 -/
@[legal_model] structure Art65DirectClaimDualOutcome where
  objectiveNonRequestTrigger : FactStatus
  priorThirdPartyDemandTrigger : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art65DirectClaimDualEval : LegalModel (Art65Facts → Art65DirectClaimDualOutcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 65) "2"
      "责任保险的被保险人给第三者造成损害，被保险人对第三者应负的赔偿责任确定的，根据被保险人的请求，保险人应当直接向该第三者赔偿保险金。被保险人怠于请求的，第三者有权就其应获赔偿部分直接向保险人请求赔偿保险金。")
    "并列评估第65条第2款“被保险人怠于请求”的两种文本可行读法：其一，赔偿责任确定后被保险人客观上未向保险人请求即触发第三者直接请求权；其二，须第三者先行向被保险人提出请求或催告而被保险人仍未向保险人请求始构成“怠于请求”。"
    "两项候选均保持 `.unverified` 状态，交由法学复核结合《保险法司法解释（四）》实务口径定性。"
    (methods := [.literal, .systematic, .purposive])
    (fun f =>
      let core :=
        fsAnd3 f.isLiabilityInsuranceThirdPartyDamage f.insuredLiabilityToThirdPartyDetermined
          f.insuredFailedToRequestInsurer
      ⟨core, core.and f.thirdPartyFirstDemandedInsuredToRequest⟩)
    (externalFacts := ["责任确定、被保险人未向保险人请求及第三者是否先行请求/催告被保险人"])

@[legal_model] def art65ObjectiveDelayCandidate : Interpretation.Candidate Art65Facts where
  id := "cn_03_010_art65_delay_objective_non_request"
  provisionId := "cn_03_010#art65p2"
  methods := [.literal, .purposive]
  basis :=
    { kind := .statutoryText
      sourceTitle := "中华人民共和国保险法（2015年修正）第六十五条第二款"
      effectiveDate := some 20150424
      scopeNote := "赔偿责任确定后，被保险人未主动向保险人请求直接赔偿的，第三者即可直接向保险人主张，不以另行前置催告为必要。" }
  status := .unverified
  applies := fun f =>
    f.isLiabilityInsuranceThirdPartyDamage = .established ∧
    f.insuredLiabilityToThirdPartyDetermined = .established
  holds := fun f => (art65DirectClaimDualEval.expected f).objectiveNonRequestTrigger = .established

@[legal_model] def art65PriorDemandDelayCandidate : Interpretation.Candidate Art65Facts where
  id := "cn_03_010_art65_delay_prior_demand_required"
  provisionId := "cn_03_010#art65p2"
  methods := [.systematic]
  basis :=
    { kind := .statutoryText
      sourceTitle := "中华人民共和国保险法（2015年修正）第六十五条第二款"
      effectiveDate := some 20150424
      scopeNote := "参照合同法代位权语境下“怠于行使”的构成要件，须第三者先行请求或催告被保险人理赔而被保险人仍不请求的，始构成“怠于请求”。" }
  status := .unverified
  applies := fun f =>
    f.isLiabilityInsuranceThirdPartyDamage = .established ∧
    f.insuredLiabilityToThirdPartyDetermined = .established
  holds := fun f => (art65DirectClaimDualEval.expected f).priorThirdPartyDemandTrigger = .established

@[legal_model] structure Art65DualCandidatePair where
  objectiveDelay : Interpretation.Candidate Art65Facts
  priorDemandDelay : Interpretation.Candidate Art65Facts

@[legal_model] def art65DirectClaimCandidates : LegalModel Art65DualCandidatePair :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 65) "2"
      "责任保险的被保险人给第三者造成损害，被保险人对第三者应负的赔偿责任确定的，根据被保险人的请求，保险人应当直接向该第三者赔偿保险金。被保险人怠于请求的，第三者有权就其应获赔偿部分直接向保险人请求赔偿保险金。")
    "将第65条第2款“被保险人怠于请求”的两项未核验候选解释并列绑定于本法源。"
    "两项候选均保持 `.unverified` 状态，不自动择一。"
    (methods := [.literal, .systematic, .purposive])
    ⟨art65ObjectiveDelayCandidate, art65PriorDemandDelayCandidate⟩

/-- 第65条第2款双候选全称精确分歧域定理：精确证出两项候选的成立充要条件及分歧充要域
（恰好发生在：责任险第三者损害、被保险人赔偿责任确定、被保险人未向保险人请求，但第三者尚未先行催告/请求被保险人向保险人请求赔付）。 -/
theorem art65_direct_claim_delay_dual_disagreement_full_spec (f : Art65Facts) :
    (art65DirectClaimCandidates.expected.objectiveDelay.holds f ↔
      f.isLiabilityInsuranceThirdPartyDamage = .established ∧
      f.insuredLiabilityToThirdPartyDetermined = .established ∧
      f.insuredFailedToRequestInsurer = .established) ∧
    (art65DirectClaimCandidates.expected.priorDemandDelay.holds f ↔
      f.isLiabilityInsuranceThirdPartyDamage = .established ∧
      f.insuredLiabilityToThirdPartyDetermined = .established ∧
      f.insuredFailedToRequestInsurer = .established ∧
      f.thirdPartyFirstDemandedInsuredToRequest = .established) ∧
    (((art65DirectClaimCandidates.expected.objectiveDelay.holds f ∧
       ¬ art65DirectClaimCandidates.expected.priorDemandDelay.holds f) ∨
      (art65DirectClaimCandidates.expected.priorDemandDelay.holds f ∧
       ¬ art65DirectClaimCandidates.expected.objectiveDelay.holds f)) ↔
      f.isLiabilityInsuranceThirdPartyDamage = .established ∧
      f.insuredLiabilityToThirdPartyDetermined = .established ∧
      f.insuredFailedToRequestInsurer = .established ∧
      f.thirdPartyFirstDemandedInsuredToRequest ≠ .established) := by
  have h1 :
      art65DirectClaimCandidates.expected.objectiveDelay.holds f ↔
        f.isLiabilityInsuranceThirdPartyDamage = .established ∧
        f.insuredLiabilityToThirdPartyDetermined = .established ∧
        f.insuredFailedToRequestInsurer = .established := by
    simp [art65DirectClaimCandidates, art65ObjectiveDelayCandidate, art65DirectClaimDualEval,
      LegalModel.literal, fsAnd3_est]
  have h2 :
      art65DirectClaimCandidates.expected.priorDemandDelay.holds f ↔
        f.isLiabilityInsuranceThirdPartyDamage = .established ∧
        f.insuredLiabilityToThirdPartyDetermined = .established ∧
        f.insuredFailedToRequestInsurer = .established ∧
        f.thirdPartyFirstDemandedInsuredToRequest = .established := by
    simp [art65DirectClaimCandidates, art65PriorDemandDelayCandidate, art65DirectClaimDualEval,
      LegalModel.literal, fs_and_eq_established_iff, fsAnd3_est, and_assoc]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  constructor
  · intro h
    rcases h with ⟨⟨hd, hdet, hfail⟩, hnot⟩ | ⟨⟨hd, hdet, hfail, _⟩, hnot⟩
    · refine ⟨hd, hdet, hfail, ?_⟩
      intro hdem
      exact hnot ⟨hd, hdet, hfail, hdem⟩
    · exact False.elim (hnot ⟨hd, hdet, hfail⟩)
  · rintro ⟨hd, hdet, hfail, hndem⟩
    left
    refine ⟨⟨hd, hdet, hfail⟩, ?_⟩
    rintro ⟨_, _, _, hdem⟩
    exact hndem hdem

theorem art65_direct_claim_nontautological_witnesses :
    let noPriorDemandCase : Art65Facts :=
      ⟨.established, .negated, .established, .negated, .established, .negated, .negated⟩
    let withPriorDemandCase : Art65Facts :=
      ⟨.established, .negated, .established, .negated, .established, .established, .negated⟩
    let undeterminedLiabilityCase : Art65Facts :=
      ⟨.established, .negated, .negated, .negated, .established, .established, .negated⟩
    art65DirectClaimDualEval.expected noPriorDemandCase = ⟨.established, .negated⟩ ∧
    art65DirectClaimDualEval.expected withPriorDemandCase = ⟨.established, .established⟩ ∧
    art65DirectClaimDualEval.expected undeterminedLiabilityCase = ⟨.negated, .negated⟩ := by
  decide

/-- 第66条：责任保险被保险人因第三者致损事故涉诉/仲裁所支付的仲裁诉讼及必要合理费用由保险人承担（除合同另有约定外）。 -/
@[legal_model] structure Art66Facts where
  isLiabilityInsuranceInsuredSuedOrArbitratedForAccident : FactStatus
  paidArbitrationLitigationOrNecessaryReasonableCosts : FactStatus
  contractProvidesOtherwise : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art66LiabilityDefenseCosts : LegalModel (Art66Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 66) "1"
      "责任保险的被保险人因给第三者造成损害的保险事故而被提起仲裁或者诉讼的，被保险人支付的仲裁或者诉讼费用以及其他必要的、合理的费用，除合同另有约定外，由保险人承担。")
    "责任保险被保险人因致第三者损害的保险事故被提起仲裁或诉讼的，其支付的仲裁费、诉讼费及其他必要合理费用，除合同另有约定外由保险人承担。"
    "本条允许合同另有约定排除或限额；非因承保事故引发的诉讼费用不适用本条。"
    (fun f =>
      fsAnd3 f.isLiabilityInsuranceInsuredSuedOrArbitratedForAccident
        f.paidArbitrationLitigationOrNecessaryReasonableCosts f.contractProvidesOtherwise.not)
    (externalFacts := ["是否因承保致损事故被诉/仲裁、费用是否必要合理以及合同是否另有约定"])

theorem art66_liability_defense_costs_full_spec (f : Art66Facts) :
    (art66LiabilityDefenseCosts.expected f = .established ↔
      f.isLiabilityInsuranceInsuredSuedOrArbitratedForAccident = .established ∧
      f.paidArbitrationLitigationOrNecessaryReasonableCosts = .established ∧
      f.contractProvidesOtherwise = .negated) ∧
    (art66LiabilityDefenseCosts.expected f = .negated ↔
      f.isLiabilityInsuranceInsuredSuedOrArbitratedForAccident = .negated ∨
      f.paidArbitrationLitigationOrNecessaryReasonableCosts = .negated ∨
      f.contractProvidesOtherwise = .established) := by
  simp [art66LiabilityDefenseCosts, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

end CnLaw.Semantics.CivilCommercial.InsuranceLawDisjoint.PropertyInsuranceContracts
