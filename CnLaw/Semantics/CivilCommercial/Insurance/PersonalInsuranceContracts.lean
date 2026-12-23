import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.CivilCommercial.Insurance.Common

/-!
# 《中华人民共和国保险法》第二章第二节人身保险合同（第32至36、38至46条）

- **正式法名**：《中华人民共和国保险法》（全国目录 `cn_03_010`）
- **版本与施行**：2015 年 4 月 24 日第三次修正并施行（逐字核对固定镜像
  `lexifina/china-law@8cfb75cfc5/法律/保险法`，共 14 条；严格排除主干既有第 37、47 条及在途审校第 22 至 31 条）。
- **已建模条款**（14 条）：第 32 条年龄误告解除（衔接第 16 条第 3、6 款精确公历 30 日与 2 年除斥期）及少缴补交/比例给付/多缴退费、
  第 33 条无民事行为能力人死亡险禁令及父母为未成年子女投保限额但书、第 34 条死亡险被保险人同意与保单转让质押书面同意（附第 33/34 条父母投保仅豁免第 1 款而未豁免第 2 款转让质押限制之跨条不对称证明）、
  第 35 条一次或分期缴费、第 36 条分期缴费 30 日/60 日宽限期及宽限期内出险给付扣减、
  第 38 条人寿保费禁止诉讼追索、第 39 条受益人指定及劳动关系限缩与监护人指定、
  第 40 条数名受益人顺位份额及未定均分、第 41 条受益人变更书面通知批注与被保险人同意、
  第 42 条三项遗产化情形及同一事件死亡推定受益人先死、第 43 条投保人/受益人故意加害及交足二年保费退还现金价值、
  第 44 条精确公历二年自杀免责（合同成立或复效起算）与无民事行为能力人除外及退还现金价值、
  第 45 条被保险人故意犯罪或抗拒刑事强制措施免责及交足二年退现价、第 46 条人身保险无代位求偿权。
-/

namespace CnLaw.Semantics.CivilCommercial.InsuranceLawDisjoint.PersonalInsuranceContracts

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.LegalModel CnLaw.Interpretation
open CnLaw.Semantics.CivilCommercial.InsuranceLawDisjoint

/-- 第32条：投保人申报被保险人年龄不真实（超年龄限制解除 + 因年龄误告致使少缴/多缴保费处理）。 -/
@[legal_model] structure Art32Facts where
  declaredAgeUntrue : FactStatus
  trueAgeOutsideContractLimit : FactStatus
  insurerKnewAtFormation : FactStatus
  contractFormationDate : Ymd
  insurerKnowledgeDate : Ymd
  rescissionDate : Ymd
  paidPremiumFen : Option Nat
  duePremiumFen : Option Nat
  /-- 实付保费与应付保费之差额是否确系因投保人申报被保险人年龄不真实所“致使”（第32条第2、3款因果要件）。 -/
  premiumDiffCausedByAgeMisstatement : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art32Outcome where
  insurerCanRescindAndRefundCashValue : FactStatus
  underpaidCorrectionOrProRataApplies : FactStatus
  overpaidRefundRequired : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art32AgeMisstatement : LegalModel (Art32Facts → Art32Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 32) "1"
      "投保人申报的被保险人年龄不真实，并且其真实年龄不符合合同约定的年龄限制的，保险人可以解除合同，并按照合同约定退还保险单的现金价值。保险人行使合同解除权，适用本法第十六条第三款、第六款的规定。")
    "年龄误告且真实年龄不符约定年龄限制的，保险人在未超过知道起30日、未超过成立起2年且订立时不知情时可解除并退现金价值；仅在年龄误告“致使”少缴保费时可要求补交或按实付/应付比例给付；仅在年龄误告“致使”多缴保费时须依本条退还多收部分。"
    "比例给付的具体金额算式在实付与应付保费均核定且应付为正时按精确有理数比例执行。若真实年龄与误报年龄适用同一费率、差额系因转账笔误等其他原因产生而非年龄误告所致，则不触发第32条第2、3款调整（另依其他民商事规则处理，不在此处判断）；差额已知但原因待查时，对应少缴或多缴分支保持 `.undetermined`。"
    (fun f =>
      let thirtyExpired := afterDaysStatus f.insurerKnowledgeDate f.rescissionDate 30
      let twoYearPassed := afterYearsStatus f.contractFormationDate f.rescissionDate 2
      let canRescind :=
        fsAnd5 f.declaredAgeUntrue f.trueAgeOutsideContractLimit
          f.insurerKnewAtFormation.not thirtyExpired.not twoYearPassed.not
      let underpaid :=
        fsAnd3 f.declaredAgeUntrue f.premiumDiffCausedByAgeMisstatement
          (optNatGtStatus f.duePremiumFen f.paidPremiumFen)
      let overpaid :=
        fsAnd3 f.declaredAgeUntrue f.premiumDiffCausedByAgeMisstatement
          (optNatGtStatus f.paidPremiumFen f.duePremiumFen)
      ⟨canRescind, underpaid, overpaid⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 32) "2"
        "投保人申报的被保险人年龄不真实，致使投保人支付的保险费少于应付保险费的，保险人有权更正并要求投保人补交保险费，或者在给付保险金时按照实付保险费与应付保险费的比例支付。")
        "第32条第2款少缴保费补交或按比例给付",
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 32) "3"
        "投保人申报的被保险人年龄不真实，致使投保人支付的保险费多于应付保险费的，保险人应当将多收的保险费退还投保人。")
        "第32条第3款多缴保费退还"
    ])
    (externalFacts := ["年龄是否误告、真实年龄是否超限、订立时是否知情、成立/知情/解除日、实付/应付保费（分）及保费差额是否系因年龄误告所致"])

theorem art32_age_misstatement_full_spec (f : Art32Facts) :
    ((art32AgeMisstatement.expected f).insurerCanRescindAndRefundCashValue = .established ↔
      f.declaredAgeUntrue = .established ∧
      f.trueAgeOutsideContractLimit = .established ∧
      f.insurerKnewAtFormation = .negated ∧
      (f.insurerKnowledgeDate.valid = true ∧ f.rescissionDate.valid = true ∧
        f.rescissionDate.toOrdinal ≤ f.insurerKnowledgeDate.toOrdinal + 30) ∧
      (∃ endDate, f.contractFormationDate.addYearsClamped? 2 = some endDate ∧
        f.rescissionDate.valid = true ∧
        f.rescissionDate.toOrdinal ≤ endDate.toOrdinal)) ∧
    ((art32AgeMisstatement.expected f).insurerCanRescindAndRefundCashValue = .negated ↔
      f.declaredAgeUntrue = .negated ∨
      f.trueAgeOutsideContractLimit = .negated ∨
      f.insurerKnewAtFormation = .established ∨
      (f.insurerKnowledgeDate.valid = true ∧ f.rescissionDate.valid = true ∧
        f.insurerKnowledgeDate.toOrdinal + 30 < f.rescissionDate.toOrdinal) ∨
      (∃ endDate, f.contractFormationDate.addYearsClamped? 2 = some endDate ∧
        f.rescissionDate.valid = true ∧
        endDate.toOrdinal < f.rescissionDate.toOrdinal)) ∧
    ((art32AgeMisstatement.expected f).underpaidCorrectionOrProRataApplies = .established ↔
      f.declaredAgeUntrue = .established ∧
      f.premiumDiffCausedByAgeMisstatement = .established ∧
      ∃ d p, f.duePremiumFen = some d ∧ f.paidPremiumFen = some p ∧ p < d) ∧
    ((art32AgeMisstatement.expected f).underpaidCorrectionOrProRataApplies = .negated ↔
      f.declaredAgeUntrue = .negated ∨
      f.premiumDiffCausedByAgeMisstatement = .negated ∨
      ∃ d p, f.duePremiumFen = some d ∧ f.paidPremiumFen = some p ∧ d ≤ p) ∧
    ((art32AgeMisstatement.expected f).overpaidRefundRequired = .established ↔
      f.declaredAgeUntrue = .established ∧
      f.premiumDiffCausedByAgeMisstatement = .established ∧
      ∃ p d, f.paidPremiumFen = some p ∧ f.duePremiumFen = some d ∧ d < p) ∧
    ((art32AgeMisstatement.expected f).overpaidRefundRequired = .negated ↔
      f.declaredAgeUntrue = .negated ∨
      f.premiumDiffCausedByAgeMisstatement = .negated ∨
      ∃ p d, f.paidPremiumFen = some p ∧ f.duePremiumFen = some d ∧ p ≤ d) := by
  simp [art32AgeMisstatement, LegalModel.literal, fsAnd5_est, fsAnd5_neg, fsAnd3_est, fsAnd3_neg,
    fs_not_eq_established_iff, fs_not_eq_negated_iff, afterDaysStatus_est, afterDaysStatus_neg,
    afterYearsStatus_est, afterYearsStatus_neg, optNatGtStatus_est, optNatGtStatus_neg]

/-- 第32条第2、3款全称因果边界与 100/90/110 元回归对照定理：
对任意实付与应付保费金额证明：（1）年龄误告且因果成立时，少缴触发补交/比例给付、多缴触发退费、相等均不触发；
（2）明确无因果时（如两年龄同费率而因转账差错多付或少付），不论金额高低两项均不触发；
（3）差额已知但因果待查时，对应差额分支保持 `.undetermined`、相反分支保持 `.negated`；
并附应付 100 元对照实付 90/100/110 元的具体机验见证。 -/
theorem art32_causation_universal_boundaries (f : Art32Facts) (p d : Nat) :
    (f.declaredAgeUntrue = .established →
      f.premiumDiffCausedByAgeMisstatement = .established →
      f.paidPremiumFen = some p → f.duePremiumFen = some d →
      (p < d →
        (art32AgeMisstatement.expected f).underpaidCorrectionOrProRataApplies = .established ∧
        (art32AgeMisstatement.expected f).overpaidRefundRequired = .negated) ∧
      (d < p →
        (art32AgeMisstatement.expected f).underpaidCorrectionOrProRataApplies = .negated ∧
        (art32AgeMisstatement.expected f).overpaidRefundRequired = .established) ∧
      (p = d →
        (art32AgeMisstatement.expected f).underpaidCorrectionOrProRataApplies = .negated ∧
        (art32AgeMisstatement.expected f).overpaidRefundRequired = .negated)) ∧
    (f.premiumDiffCausedByAgeMisstatement = .negated →
      (art32AgeMisstatement.expected f).underpaidCorrectionOrProRataApplies = .negated ∧
      (art32AgeMisstatement.expected f).overpaidRefundRequired = .negated) ∧
    (f.declaredAgeUntrue = .established →
      f.premiumDiffCausedByAgeMisstatement = .undetermined →
      f.paidPremiumFen = some p → f.duePremiumFen = some d →
      (p < d →
        (art32AgeMisstatement.expected f).underpaidCorrectionOrProRataApplies = .undetermined ∧
        (art32AgeMisstatement.expected f).overpaidRefundRequired = .negated) ∧
      (d < p →
        (art32AgeMisstatement.expected f).underpaidCorrectionOrProRataApplies = .negated ∧
        (art32AgeMisstatement.expected f).overpaidRefundRequired = .undetermined)) ∧
    (let base : Art32Facts :=
      { declaredAgeUntrue := .established
        trueAgeOutsideContractLimit := .negated
        insurerKnewAtFormation := .negated
        contractFormationDate := ⟨2024, 1, 1⟩
        insurerKnowledgeDate := ⟨2024, 6, 1⟩
        rescissionDate := ⟨2024, 6, 10⟩
        paidPremiumFen := some 10000
        duePremiumFen := some 10000
        premiumDiffCausedByAgeMisstatement := .negated }
     (art32AgeMisstatement.expected { base with paidPremiumFen := some 9000 }).underpaidCorrectionOrProRataApplies = .negated ∧
     (art32AgeMisstatement.expected { base with paidPremiumFen := some 9000 }).overpaidRefundRequired = .negated ∧
     (art32AgeMisstatement.expected { base with paidPremiumFen := some 11000 }).underpaidCorrectionOrProRataApplies = .negated ∧
     (art32AgeMisstatement.expected { base with paidPremiumFen := some 11000 }).overpaidRefundRequired = .negated ∧
     (art32AgeMisstatement.expected { base with paidPremiumFen := some 9000, premiumDiffCausedByAgeMisstatement := .established }).underpaidCorrectionOrProRataApplies = .established ∧
     (art32AgeMisstatement.expected { base with paidPremiumFen := some 11000, premiumDiffCausedByAgeMisstatement := .established }).overpaidRefundRequired = .established ∧
     (art32AgeMisstatement.expected { base with paidPremiumFen := some 10000, premiumDiffCausedByAgeMisstatement := .established }).underpaidCorrectionOrProRataApplies = .negated ∧
     (art32AgeMisstatement.expected { base with paidPremiumFen := some 10000, premiumDiffCausedByAgeMisstatement := .established }).overpaidRefundRequired = .negated ∧
     (art32AgeMisstatement.expected { base with paidPremiumFen := some 9000, premiumDiffCausedByAgeMisstatement := .undetermined }).underpaidCorrectionOrProRataApplies = .undetermined ∧
     (art32AgeMisstatement.expected { base with paidPremiumFen := some 9000, premiumDiffCausedByAgeMisstatement := .undetermined }).overpaidRefundRequired = .negated ∧
     (art32AgeMisstatement.expected { base with paidPremiumFen := some 11000, premiumDiffCausedByAgeMisstatement := .undetermined }).underpaidCorrectionOrProRataApplies = .negated ∧
     (art32AgeMisstatement.expected { base with paidPremiumFen := some 11000, premiumDiffCausedByAgeMisstatement := .undetermined }).overpaidRefundRequired = .undetermined) := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro hage hcause hp hd
    refine ⟨?_, ?_, ?_⟩
    · intro hlt
      have hnot : ¬ d < p := by omega
      simp [art32AgeMisstatement, LegalModel.literal, hage, hcause, hp, hd,
        fsAnd3, optNatGtStatus, FactStatus.ofBool, hlt, hnot, FactStatus.and]
    · intro hlt
      have hnot : ¬ p < d := by omega
      simp [art32AgeMisstatement, LegalModel.literal, hage, hcause, hp, hd,
        fsAnd3, optNatGtStatus, FactStatus.ofBool, hlt, hnot, FactStatus.and]
    · intro heq
      subst heq
      simp [art32AgeMisstatement, LegalModel.literal, hage, hcause, hp, hd,
        fsAnd3, optNatGtStatus, FactStatus.ofBool, FactStatus.and]
  · intro hneg
    simp [art32AgeMisstatement, LegalModel.literal, hneg, fsAnd3_neg]
  · intro hage hund hp hd
    refine ⟨?_, ?_⟩
    · intro hlt
      have hnot : ¬ d < p := by omega
      simp [art32AgeMisstatement, LegalModel.literal, hage, hund, hp, hd,
        fsAnd3, optNatGtStatus, FactStatus.ofBool, hlt, hnot, FactStatus.and]
    · intro hlt
      have hnot : ¬ p < d := by omega
      simp [art32AgeMisstatement, LegalModel.literal, hage, hund, hp, hd,
        fsAnd3, optNatGtStatus, FactStatus.ofBool, hlt, hnot, FactStatus.and]

/-- 第33条：无民事行为能力人死亡险禁令与父母为未成年子女投保限额但书。 -/
@[legal_model] structure Art33Facts where
  isDeathBenefitPersonalInsurance : FactStatus
  insuredLacksCivilCapacity : FactStatus
  policyholderIsParentOfMinorChild : FactStatus
  totalDeathBenefitFen : Option Nat
  regulatorDeathBenefitCapFen : Option Nat
  deriving DecidableEq, Repr

@[legal_model] structure Art33Outcome where
  underwritingPermitted : FactStatus
  deathPayoutWithinMinorCap : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art33IncapacityDeathInsurance : LegalModel (Art33Facts → Art33Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 33) "1"
      "投保人不得为无民事行为能力人投保以死亡为给付保险金条件的人身保险，保险人也不得承保。")
    "禁止为无民事行为能力人投保并承保死亡险，但父母为其未成年子女投保不受该禁止限制，且死亡给付保险金总和不得超过国务院保险监督管理机构规定限额。"
    "限额标准依监管部门现行有效规范性文件确定，未核定限额或总和时保持未定。"
    (fun f =>
      let forbidden :=
        fsAnd3 f.isDeathBenefitPersonalInsurance f.insuredLacksCivilCapacity
          f.policyholderIsParentOfMinorChild.not
      let capOk :=
        f.policyholderIsParentOfMinorChild.and
          (optNatLeStatus f.totalDeathBenefitFen f.regulatorDeathBenefitCapFen)
      ⟨forbidden.not, capOk⟩)
    (supporting := [.related
      (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 33) "2"
        "父母为其未成年子女投保的人身保险，不受前款规定限制。但是，因被保险人死亡给付的保险金总和不得超过国务院保险监督管理机构规定的限额。")
      "第33条第2款父母为未成年子女投保例外及死亡给付限额"])
    (externalFacts := ["是否死亡险、被保险人是否无民事行为能力、是否父母为未成年子女投保及总保额与监管限额（分）"])

theorem art33_incapacity_death_insurance_full_spec (f : Art33Facts) :
    ((art33IncapacityDeathInsurance.expected f).underwritingPermitted = .established ↔
      f.isDeathBenefitPersonalInsurance = .negated ∨
      f.insuredLacksCivilCapacity = .negated ∨
      f.policyholderIsParentOfMinorChild = .established) ∧
    ((art33IncapacityDeathInsurance.expected f).underwritingPermitted = .negated ↔
      f.isDeathBenefitPersonalInsurance = .established ∧
      f.insuredLacksCivilCapacity = .established ∧
      f.policyholderIsParentOfMinorChild = .negated) ∧
    ((art33IncapacityDeathInsurance.expected f).deathPayoutWithinMinorCap = .established ↔
      f.policyholderIsParentOfMinorChild = .established ∧
      ∃ t c, f.totalDeathBenefitFen = some t ∧ f.regulatorDeathBenefitCapFen = some c ∧ t ≤ c) ∧
    ((art33IncapacityDeathInsurance.expected f).deathPayoutWithinMinorCap = .negated ↔
      f.policyholderIsParentOfMinorChild = .negated ∨
      ∃ t c, f.totalDeathBenefitFen = some t ∧ f.regulatorDeathBenefitCapFen = some c ∧ c < t) := by
  simp [art33IncapacityDeathInsurance, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    fs_and_eq_established_iff, fs_and_eq_negated_iff, fs_not_eq_established_iff,
    fs_not_eq_negated_iff, optNatLeStatus_est, optNatLeStatus_neg]

/-- 第34条：死亡险合同须经被保险人同意并认可保额（父母为未成年子女除外），保单转让质押须经被保险人书面同意。 -/
@[legal_model] structure Art34Facts where
  isDeathBenefitContract : FactStatus
  insuredConsentedAndApprovedAmount : FactStatus
  policyholderIsParentOfMinorChild : FactStatus
  insuredWrittenConsentForTransferOrPledge : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art34Outcome where
  contractValidityConsentMet : FactStatus
  transferOrPledgePermitted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art34DeathContractConsent : LegalModel (Art34Facts → Art34Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 34) "1"
      "以死亡为给付保险金条件的合同，未经被保险人同意并认可保险金额的，合同无效。")
    "死亡险合同须经被保险人同意并认可保险金额（父母为未成年子女投保除外）；死亡险保单转让或质押须经被保险人书面同意，且第3款明文仅豁免第1款而未豁免第2款。"
    "父母为未成年子女投保保单能否转让或质押在文义上未获第3款豁免，具体监护处分规则须结合民法典监护制度核定。"
    (fun f =>
      let validityMet :=
        f.isDeathBenefitContract.not.or
          (f.policyholderIsParentOfMinorChild.or f.insuredConsentedAndApprovedAmount)
      let transferOk :=
        f.isDeathBenefitContract.not.or f.insuredWrittenConsentForTransferOrPledge
      ⟨validityMet, transferOk⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 34) "2"
        "按照以死亡为给付保险金条件的合同所签发的保险单，未经被保险人书面同意，不得转让或者质押。")
        "第34条第2款死亡险保单转让质押须书面同意",
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 34) "3"
        "父母为其未成年子女投保的人身保险，不受本条第一款规定限制。")
        "第34条第3款仅豁免第1款而不豁免第2款"
    ])
    (externalFacts := ["是否死亡险合同、被保险人同意与保额认可、是否父母为未成年子女投保及转让质押书面同意"])

theorem art34_death_contract_consent_full_spec (f : Art34Facts) :
    ((art34DeathContractConsent.expected f).contractValidityConsentMet = .established ↔
      f.isDeathBenefitContract = .negated ∨
      f.policyholderIsParentOfMinorChild = .established ∨
      f.insuredConsentedAndApprovedAmount = .established) ∧
    ((art34DeathContractConsent.expected f).contractValidityConsentMet = .negated ↔
      f.isDeathBenefitContract = .established ∧
      f.policyholderIsParentOfMinorChild = .negated ∧
      f.insuredConsentedAndApprovedAmount = .negated) ∧
    ((art34DeathContractConsent.expected f).transferOrPledgePermitted = .established ↔
      f.isDeathBenefitContract = .negated ∨
      f.insuredWrittenConsentForTransferOrPledge = .established) ∧
    ((art34DeathContractConsent.expected f).transferOrPledgePermitted = .negated ↔
      f.isDeathBenefitContract = .established ∧
      f.insuredWrittenConsentForTransferOrPledge = .negated) := by
  simp [art34DeathContractConsent, LegalModel.literal, fs_or_eq_established_iff,
    fs_or_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 跨条不对称证明（第33条第2款 × 第34条第2、3款）：父母为无民事行为能力未成年子女投保死亡险，
在限额内虽满足第33条承保许可与第34条第1、3款合同生效要件，但因第34条第3款仅豁免第1款而未豁免第2款，
未经被保险人书面同意仍不得转让或质押该保单。 -/
theorem art33_art34_parent_minor_transfer_asymmetry (capFen benefitFen : Nat)
    (hcap : benefitFen ≤ capFen) :
    let f33 : Art33Facts :=
      ⟨.established, .established, .established, some benefitFen, some capFen⟩
    let f34 : Art34Facts :=
      ⟨.established, .negated, .established, .negated⟩
    (art33IncapacityDeathInsurance.expected f33).underwritingPermitted = .established ∧
    (art33IncapacityDeathInsurance.expected f33).deathPayoutWithinMinorCap = .established ∧
    (art34DeathContractConsent.expected f34).contractValidityConsentMet = .established ∧
    (art34DeathContractConsent.expected f34).transferOrPledgePermitted = .negated := by
  simp [art33IncapacityDeathInsurance, art34DeathContractConsent, LegalModel.literal,
    fsAnd3, FactStatus.and, FactStatus.or, FactStatus.not, optNatLeStatus, FactStatus.ofBool, hcap]

/-- 第35条：投保人依合同约定一次支付全部保费或分期支付保费。 -/
@[legal_model] structure Art35Facts where
  contractPermitsLumpSum : FactStatus
  paysLumpSum : FactStatus
  contractPermitsInstalments : FactStatus
  paysByInstalments : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art35PremiumPaymentModes : LegalModel (Art35Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 35) "1"
      "投保人可以按照合同约定向保险人一次支付全部保险费或者分期支付保险费。")
    "投保人可依合同约定采取一次付清全额保费或分期支付保费两种履约方式。"
    "分期支付首期后的续期宽限规则由第36条衔接。"
    (fun f =>
      (f.contractPermitsLumpSum.and f.paysLumpSum).or
        (f.contractPermitsInstalments.and f.paysByInstalments))
    (externalFacts := ["合同约定缴费方式及投保人实际一次或分期缴费情况"])

theorem art35_premium_payment_modes_full_spec (f : Art35Facts) :
    (art35PremiumPaymentModes.expected f = .established ↔
      (f.contractPermitsLumpSum = .established ∧ f.paysLumpSum = .established) ∨
      (f.contractPermitsInstalments = .established ∧ f.paysByInstalments = .established)) ∧
    (art35PremiumPaymentModes.expected f = .negated ↔
      (f.contractPermitsLumpSum = .negated ∨ f.paysLumpSum = .negated) ∧
      (f.contractPermitsInstalments = .negated ∨ f.paysByInstalments = .negated)) := by
  simp [art35PremiumPaymentModes, LegalModel.literal, fs_or_eq_established_iff,
    fs_or_eq_negated_iff, fs_and_eq_established_iff, fs_and_eq_negated_iff]

/-- 第36条：分期支付保费之30日（催告起）或60日（约定期限起）宽限期及宽限期内出险给付。 -/
@[legal_model] structure Art36Facts where
  agreedInstalmentPayment : FactStatus
  firstPremiumPaid : FactStatus
  contractProvidesOtherwise : FactStatus
  currentInstalmentUnpaid : FactStatus
  insurerDemanded : FactStatus
  demandDate : Ymd
  agreedDueDate : Ymd
  checkDate : Ymd
  accidentOccurredInGraceWindow : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art36Outcome where
  suspensionOrReductionTriggered : FactStatus
  gracePeriodPayoutWithDeduction : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art36InstalmentGraceAndSuspension : LegalModel (Art36Facts → Art36Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 36) "1"
      "合同约定分期支付保险费，投保人支付首期保险费后，除合同另有约定外，投保人自保险人催告之日起超过三十日未支付当期保险费，或者超过约定的期限六十日未支付当期保险费的，合同效力中止，或者由保险人按照合同约定的条件减少保险金额。")
    "分期缴付首期保费后（除合同另有约定外），自催告起超30日未付或超约定期限60日未付当期保费的，触发效力中止或减额；宽限期内出险的，保险人须依约给付并可扣减欠交保费。"
    "合同中止后的复效与二年解除规则见主干既有第37条模块，本文件不重复建模第37条。"
    (fun f =>
      let past30 := f.insurerDemanded.and (afterDaysStatus f.demandDate f.checkDate 30)
      let past60 := afterDaysStatus f.agreedDueDate f.checkDate 60
      let trig :=
        fsAnd5 f.agreedInstalmentPayment f.firstPremiumPaid f.contractProvidesOtherwise.not
          f.currentInstalmentUnpaid (past30.or past60)
      let gracePayout :=
        fsAnd3 f.agreedInstalmentPayment f.firstPremiumPaid f.accidentOccurredInGraceWindow
      ⟨trig, gracePayout⟩)
    (supporting := [.related
      (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 36) "2"
        "被保险人在前款规定期限内发生保险事故的，保险人应当按照合同约定给付保险金，但可以扣减欠交的保险费。")
      "第36条第2款宽限期内出险给付及欠费扣减"])
    (externalFacts := ["是否分期付费、首期已付、合同有无另约、催告日/约定期限日/核查日及宽限期内出险事实"])

theorem art36_instalment_grace_full_spec (f : Art36Facts) :
    ((art36InstalmentGraceAndSuspension.expected f).suspensionOrReductionTriggered = .established ↔
      f.agreedInstalmentPayment = .established ∧
      f.firstPremiumPaid = .established ∧
      f.contractProvidesOtherwise = .negated ∧
      f.currentInstalmentUnpaid = .established ∧
      ((f.insurerDemanded = .established ∧ f.demandDate.valid = true ∧ f.checkDate.valid = true ∧
          f.demandDate.toOrdinal + 30 < f.checkDate.toOrdinal) ∨
       (f.agreedDueDate.valid = true ∧ f.checkDate.valid = true ∧
          f.agreedDueDate.toOrdinal + 60 < f.checkDate.toOrdinal))) ∧
    ((art36InstalmentGraceAndSuspension.expected f).suspensionOrReductionTriggered = .negated ↔
      f.agreedInstalmentPayment = .negated ∨
      f.firstPremiumPaid = .negated ∨
      f.contractProvidesOtherwise = .established ∨
      f.currentInstalmentUnpaid = .negated ∨
      ((f.insurerDemanded = .negated ∨
        (f.demandDate.valid = true ∧ f.checkDate.valid = true ∧
          f.checkDate.toOrdinal ≤ f.demandDate.toOrdinal + 30)) ∧
       (f.agreedDueDate.valid = true ∧ f.checkDate.valid = true ∧
          f.checkDate.toOrdinal ≤ f.agreedDueDate.toOrdinal + 60))) ∧
    ((art36InstalmentGraceAndSuspension.expected f).gracePeriodPayoutWithDeduction = .established ↔
      f.agreedInstalmentPayment = .established ∧
      f.firstPremiumPaid = .established ∧
      f.accidentOccurredInGraceWindow = .established) ∧
    ((art36InstalmentGraceAndSuspension.expected f).gracePeriodPayoutWithDeduction = .negated ↔
      f.agreedInstalmentPayment = .negated ∨
      f.firstPremiumPaid = .negated ∨
      f.accidentOccurredInGraceWindow = .negated) := by
  simp [art36InstalmentGraceAndSuspension, LegalModel.literal, fsAnd5_est, fsAnd5_neg,
    fsAnd3_est, fsAnd3_neg, fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_and_eq_established_iff, fs_and_eq_negated_iff, fs_not_eq_established_iff,
    fs_not_eq_negated_iff, afterDaysStatus_est, afterDaysStatus_neg]

/-- 第38条：保险人对人寿保险保费不得以诉讼方式请求支付。 -/
@[legal_model] structure Art38Facts where
  isLifeInsurance : FactStatus
  insurerSeeksPremiumByLitigation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art38LifePremiumNoLitigation : LegalModel (Art38Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 38) "1"
      "保险人对人寿保险的保险费，不得用诉讼方式要求投保人支付。")
    "凡属人寿保险保费，保险人以诉讼方式要求投保人支付的，构成法定禁止行为。"
    "本条限于人寿保险；财产保险保费催收诉讼不受本条禁止。"
    (fun f => f.isLifeInsurance.and f.insurerSeeksPremiumByLitigation)
    (externalFacts := ["是否属于人寿保险及保险人是否以诉讼方式要求支付保费"])

theorem art38_life_premium_no_litigation_full_spec (f : Art38Facts) :
    (art38LifePremiumNoLitigation.expected f = .established ↔
      f.isLifeInsurance = .established ∧ f.insurerSeeksPremiumByLitigation = .established) ∧
    (art38LifePremiumNoLitigation.expected f = .negated ↔
      f.isLifeInsurance = .negated ∨ f.insurerSeeksPremiumByLitigation = .negated) := by
  simp [art38LifePremiumNoLitigation, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第39条：受益人指定主体（被保险人/投保人/监护人）与劳动关系雇主投保限制。 -/
@[legal_model, legal_non_action] inductive Art39Designator where
  | insured
  | policyholder
  | guardian
  deriving DecidableEq, Repr

@[legal_model] def art39Designators : LegalModel (List Art39Designator) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 39) "1"
      "人身保险的受益人由被保险人或者投保人指定。")
    "第39条第1、3款明列被保险人、投保人及无/限制民事行为能力被保险人的监护人三类受益人指定主体。"
    "各指定主体的同意要件与劳动关系受益人范围限制由规则函数分别核验。"
    [.insured, .policyholder, .guardian]
    (supporting := [.related
      (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 39) "3"
        "被保险人为无民事行为能力人或者限制民事行为能力人的，可以由其监护人指定受益人。")
      "第39条第3款监护人指定权"])

@[legal_model] def art39DesignatorsMap : EnumerationMapping art39Designators :=
  art39Designators.mapAtoms
    [("被保险人", .insured), ("投保人", .policyholder), ("监护人", .guardian)]

@[legal_model] structure Art39Facts where
  designator : Art39Designator
  insuredConsented : FactStatus
  insuredNoOrLimitedCapacity : FactStatus
  isEmployerInsuringWorker : FactStatus
  beneficiaryIsInsuredOrCloseRelative : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art39BeneficiaryDesignation : LegalModel (Art39Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 39) "2"
      "投保人指定受益人时须经被保险人同意。投保人为与其有劳动关系的劳动者投保人身保险，不得指定被保险人及其近亲属以外的人为受益人。")
    "被保险人可直接指定受益人；投保人指定须经被保险人同意，且用人单位为劳动者投保时不得指定被保险人及其近亲属以外之人；被保险人无或限制民事行为能力时可由监护人指定。"
    "近亲属外延按民法典第1045条及司法解释核定。"
    (fun f =>
      let laborOk := f.isEmployerInsuringWorker.not.or f.beneficiaryIsInsuredOrCloseRelative
      match f.designator with
      | .insured => laborOk
      | .policyholder => f.insuredConsented.and laborOk
      | .guardian => f.insuredNoOrLimitedCapacity.and laborOk)
    (externalFacts := ["指定主体身份、被保险人是否同意、是否无/限制行为能力、是否用人单位投保及受益人是否属本人或近亲属"])

theorem art39_beneficiary_designation_full_spec (f : Art39Facts) :
    (art39BeneficiaryDesignation.expected f = .established ↔
      (f.isEmployerInsuringWorker = .negated ∨ f.beneficiaryIsInsuredOrCloseRelative = .established) ∧
      (f.designator = .insured ∨
       (f.designator = .policyholder ∧ f.insuredConsented = .established) ∨
       (f.designator = .guardian ∧ f.insuredNoOrLimitedCapacity = .established))) ∧
    (art39BeneficiaryDesignation.expected f = .negated ↔
      (f.isEmployerInsuringWorker = .established ∧ f.beneficiaryIsInsuredOrCloseRelative = .negated) ∨
      (f.designator = .policyholder ∧ f.insuredConsented = .negated) ∨
      (f.designator = .guardian ∧ f.insuredNoOrLimitedCapacity = .negated)) := by
  cases hd : f.designator <;>
    simp [art39BeneficiaryDesignation, LegalModel.literal, hd, fs_and_eq_established_iff,
      fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff,
      fs_not_eq_established_iff, fs_not_eq_negated_iff, and_comm, or_comm]

/-- 第40条：指定一人或数人受益人、确定顺位与份额及未确定份额时的均分规则。 -/
@[legal_model] structure Art40Facts where
  beneficiaryCount : Nat
  sharesExplicitlySpecified : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art40Outcome where
  validBeneficiaryCount : FactStatus
  multipleBeneficiaries : FactStatus
  equalSharesDefaultApplies : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art40BeneficiaryShares : LegalModel (Art40Facts → Art40Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 40) "2"
      "受益人为数人的，被保险人或者投保人可以确定受益顺序和受益份额；未确定受益份额的，受益人按照相等份额享有受益权。")
    "受益人可为一人或数人（人数 ≥ 1）；受益人为数人（人数 ≥ 2）且未确定受益份额的，适用按相等份额享有受益权的法定默认规则。"
    "未指定任何受益人（人数为 0）转入第42条遗产给付路径。"
    (fun f =>
      let validCnt := FactStatus.ofBool (decide (1 ≤ f.beneficiaryCount))
      let multi := FactStatus.ofBool (decide (2 ≤ f.beneficiaryCount))
      ⟨validCnt, multi, multi.and f.sharesExplicitlySpecified.not⟩)
    (supporting := [.related
      (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 40) "1"
        "被保险人或者投保人可以指定一人或者数人为受益人。")
      "第40条第1款一人或数人受益人指定"])
    (externalFacts := ["指定受益人人数及是否明示约定受益份额"])

theorem art40_beneficiary_shares_full_spec (f : Art40Facts) :
    ((art40BeneficiaryShares.expected f).validBeneficiaryCount = .established ↔ 1 ≤ f.beneficiaryCount) ∧
    ((art40BeneficiaryShares.expected f).validBeneficiaryCount = .negated ↔ f.beneficiaryCount = 0) ∧
    ((art40BeneficiaryShares.expected f).multipleBeneficiaries = .established ↔ 2 ≤ f.beneficiaryCount) ∧
    ((art40BeneficiaryShares.expected f).multipleBeneficiaries = .negated ↔ f.beneficiaryCount < 2) ∧
    ((art40BeneficiaryShares.expected f).equalSharesDefaultApplies = .established ↔
      2 ≤ f.beneficiaryCount ∧ f.sharesExplicitlySpecified = .negated) ∧
    ((art40BeneficiaryShares.expected f).equalSharesDefaultApplies = .negated ↔
      f.beneficiaryCount < 2 ∨ f.sharesExplicitlySpecified = .established) := by
  have h1 : FactStatus.ofBool (decide (1 ≤ f.beneficiaryCount)) = .established ↔ 1 ≤ f.beneficiaryCount := by
    by_cases h : 1 ≤ f.beneficiaryCount <;> simp [FactStatus.ofBool, h]
  have h1n : FactStatus.ofBool (decide (1 ≤ f.beneficiaryCount)) = .negated ↔ f.beneficiaryCount = 0 := by
    by_cases h : 1 ≤ f.beneficiaryCount
    · have hne : f.beneficiaryCount ≠ 0 := by omega
      simp [FactStatus.ofBool, h, hne]
    · have hz : f.beneficiaryCount = 0 := by omega
      simp [FactStatus.ofBool, hz]
  have h2 : FactStatus.ofBool (decide (2 ≤ f.beneficiaryCount)) = .established ↔ 2 ≤ f.beneficiaryCount := by
    by_cases h : 2 ≤ f.beneficiaryCount <;> simp [FactStatus.ofBool, h]
  have h2n : FactStatus.ofBool (decide (2 ≤ f.beneficiaryCount)) = .negated ↔ f.beneficiaryCount < 2 := by
    by_cases h : 2 ≤ f.beneficiaryCount
    · have hlt : ¬ f.beneficiaryCount < 2 := by omega
      simp [FactStatus.ofBool, h, hlt]
    · have hlt : f.beneficiaryCount < 2 := by omega
      simp [FactStatus.ofBool, h, hlt]
  simp [art40BeneficiaryShares, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff, h1, h1n, h2, h2n]

/-- 第41条：变更受益人书面通知、保险人批注/批单义务及投保人变更须经被保险人同意。 -/
@[legal_model] structure Art41Facts where
  changedByPolicyholder : FactStatus
  changedByInsured : FactStatus
  insuredConsentedToChange : FactStatus
  writtenNoticeReceivedByInsurer : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art41Outcome where
  changeSubstantivelyAuthorized : FactStatus
  insurerEndorsementDutyTriggered : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art41BeneficiaryChange : LegalModel (Art41Facts → Art41Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 41) "1"
      "被保险人或者投保人可以变更受益人并书面通知保险人。保险人收到变更受益人的书面通知后，应当在保险单或者其他保险凭证上批注或者附贴批单。")
    "被保险人可自行变更受益人，投保人变更须经被保险人同意；保险人收到书面变更通知后负有在保单或凭证上批注或附贴批单的法定义务。"
    "未通知保险人但已合法作出变更意思表示时的对抗效力由最高法保险法司法解释（三）进一步明确。"
    (fun f =>
      let auth := f.changedByInsured.or (f.changedByPolicyholder.and f.insuredConsentedToChange)
      ⟨auth, auth.and f.writtenNoticeReceivedByInsurer⟩)
    (supporting := [.related
      (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 41) "2"
        "投保人变更受益人时须经被保险人同意。")
      "第41条第2款投保人变更受益人须经被保险人同意"])
    (externalFacts := ["变更主体为被保险人抑或投保人、被保险人同意及保险人是否收到书面通知"])

theorem art41_beneficiary_change_full_spec (f : Art41Facts) :
    ((art41BeneficiaryChange.expected f).changeSubstantivelyAuthorized = .established ↔
      f.changedByInsured = .established ∨
      (f.changedByPolicyholder = .established ∧ f.insuredConsentedToChange = .established)) ∧
    ((art41BeneficiaryChange.expected f).changeSubstantivelyAuthorized = .negated ↔
      f.changedByInsured = .negated ∧
      (f.changedByPolicyholder = .negated ∨ f.insuredConsentedToChange = .negated)) ∧
    ((art41BeneficiaryChange.expected f).insurerEndorsementDutyTriggered = .established ↔
      (f.changedByInsured = .established ∨
       (f.changedByPolicyholder = .established ∧ f.insuredConsentedToChange = .established)) ∧
      f.writtenNoticeReceivedByInsurer = .established) ∧
    ((art41BeneficiaryChange.expected f).insurerEndorsementDutyTriggered = .negated ↔
      (f.changedByInsured = .negated ∧
       (f.changedByPolicyholder = .negated ∨ f.insuredConsentedToChange = .negated)) ∨
      f.writtenNoticeReceivedByInsurer = .negated) := by
  simp [art41BeneficiaryChange, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff]

/-- 第42条：保险金作为被保险人遗产给付的三项情形及同一事件死亡推定受益人死亡在先。 -/
@[legal_model] structure Art42Facts where
  insuredDied : FactStatus
  noBeneficiaryOrUncertain : FactStatus
  beneficiaryPredeceased : FactStatus
  diedInSameEventOrderUncertain : FactStatus
  beneficiaryForfeitedOrWaived : FactStatus
  hasOtherSurvivingEligibleBeneficiary : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art42Outcome where
  presumedBeneficiaryPredeceased : FactStatus
  paidAsInsuredEstate : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art42EstateReversionAndSimultaneousDeath : LegalModel (Art42Facts → Art42Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 42) "1"
      "被保险人死亡后，有下列情形之一的，保险金作为被保险人的遗产，由保险人依照《中华人民共和国继承法》的规定履行给付保险金的义务：\n（一）没有指定受益人，或者受益人指定不明无法确定的；\n（二）受益人先于被保险人死亡，没有其他受益人的；\n（三）受益人依法丧失受益权或者放弃受益权，没有其他受益人的。")
    "被保险人死亡后，无/不明受益人、受益人先死（含同一事件死亡且顺序不明之法定推定）且无其他受益人、或受益人丧失/放弃受益权且无其他受益人的，保险金作为被保险人遗产依法给付。"
    "2021年《民法典》施行后《继承法》已废止，继承顺位实体规则衔接民法典继承编；本条忠实保留2015年修正版条文引述。"
    (fun f =>
      let presumedPre := f.diedInSameEventOrderUncertain
      let effectivePre := f.beneficiaryPredeceased.or presumedPre
      let ground2 := effectivePre.and f.hasOtherSurvivingEligibleBeneficiary.not
      let ground3 := f.beneficiaryForfeitedOrWaived.and f.hasOtherSurvivingEligibleBeneficiary.not
      let estate := f.insuredDied.and (fsOr3 f.noBeneficiaryOrUncertain ground2 ground3)
      ⟨presumedPre, estate⟩)
    (supporting := [.related
      (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 42) "2"
        "受益人与被保险人在同一事件中死亡，且不能确定死亡先后顺序的，推定受益人死亡在先。")
      "第42条第2款同一事件死亡推定受益人死亡在先"])
    (externalFacts := ["被保险人死亡、受益人指定状态、先死或同事件死亡顺位不明、丧失/放弃受益权及有无其他受益人"])

theorem art42_estate_reversion_full_spec (f : Art42Facts) :
    ((art42EstateReversionAndSimultaneousDeath.expected f).presumedBeneficiaryPredeceased = .established ↔
      f.diedInSameEventOrderUncertain = .established) ∧
    ((art42EstateReversionAndSimultaneousDeath.expected f).presumedBeneficiaryPredeceased = .negated ↔
      f.diedInSameEventOrderUncertain = .negated) ∧
    ((art42EstateReversionAndSimultaneousDeath.expected f).paidAsInsuredEstate = .established ↔
      f.insuredDied = .established ∧
      (f.noBeneficiaryOrUncertain = .established ∨
       ((f.beneficiaryPredeceased = .established ∨ f.diedInSameEventOrderUncertain = .established) ∧
         f.hasOtherSurvivingEligibleBeneficiary = .negated) ∨
       (f.beneficiaryForfeitedOrWaived = .established ∧
         f.hasOtherSurvivingEligibleBeneficiary = .negated))) ∧
    ((art42EstateReversionAndSimultaneousDeath.expected f).paidAsInsuredEstate = .negated ↔
      f.insuredDied = .negated ∨
      (f.noBeneficiaryOrUncertain = .negated ∧
       ((f.beneficiaryPredeceased = .negated ∧ f.diedInSameEventOrderUncertain = .negated) ∨
         f.hasOtherSurvivingEligibleBeneficiary = .established) ∧
       (f.beneficiaryForfeitedOrWaived = .negated ∨
         f.hasOtherSurvivingEligibleBeneficiary = .established))) := by
  simp [art42EstateReversionAndSimultaneousDeath, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fsOr3_est, fsOr3_neg, fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第43条：投保人故意加害免责及交足二年退还现金价值；受益人故意加害或杀害未遂丧失受益权。 -/
@[legal_model] structure Art43Facts where
  policyholderIntentionallyCausedHarm : FactStatus
  paidAtLeastTwoYearsPremium : FactStatus
  beneficiaryIntentionallyCausedHarmOrAttemptedMurder : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art43Outcome where
  insurerExemptByPolicyholderIntent : FactStatus
  refundCashValueToOtherEntitledPersons : FactStatus
  beneficiaryForfeitsRight : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art43IntentionalHarmByPolicyholderOrBeneficiary :
    LegalModel (Art43Facts → Art43Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 43) "1"
      "投保人故意造成被保险人死亡、伤残或者疾病的，保险人不承担给付保险金的责任。投保人已交足二年以上保险费的，保险人应当按照合同约定向其他权利人退还保险单的现金价值。")
    "投保人故意造成被保险人死亡、伤残或疾病的，保险人免责，但已交足二年以上保费的须向其他权利人退还现金价值；受益人故意造成前述后果或故意杀害未遂的，仅该受益人丧失受益权。"
    "受益人丧失受益权但存在其他未涉案受益人时，保险人并不因第43条第2款免除给付义务。"
    (fun f =>
      ⟨f.policyholderIntentionallyCausedHarm,
       f.policyholderIntentionallyCausedHarm.and f.paidAtLeastTwoYearsPremium,
       f.beneficiaryIntentionallyCausedHarmOrAttemptedMurder⟩)
    (supporting := [.related
      (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 43) "2"
        "受益人故意造成被保险人死亡、伤残、疾病的，或者故意杀害被保险人未遂的，该受益人丧失受益权。")
      "第43条第2款受益人故意加害或杀害未遂丧失受益权"])
    (externalFacts := ["投保人故意加害、是否已交足二年以上保费及受益人故意加害或杀害未遂事实"])

theorem art43_intentional_harm_full_spec (f : Art43Facts) :
    ((art43IntentionalHarmByPolicyholderOrBeneficiary.expected f).insurerExemptByPolicyholderIntent = .established ↔
      f.policyholderIntentionallyCausedHarm = .established) ∧
    ((art43IntentionalHarmByPolicyholderOrBeneficiary.expected f).insurerExemptByPolicyholderIntent = .negated ↔
      f.policyholderIntentionallyCausedHarm = .negated) ∧
    ((art43IntentionalHarmByPolicyholderOrBeneficiary.expected f).refundCashValueToOtherEntitledPersons = .established ↔
      f.policyholderIntentionallyCausedHarm = .established ∧
      f.paidAtLeastTwoYearsPremium = .established) ∧
    ((art43IntentionalHarmByPolicyholderOrBeneficiary.expected f).refundCashValueToOtherEntitledPersons = .negated ↔
      f.policyholderIntentionallyCausedHarm = .negated ∨
      f.paidAtLeastTwoYearsPremium = .negated) ∧
    ((art43IntentionalHarmByPolicyholderOrBeneficiary.expected f).beneficiaryForfeitsRight = .established ↔
      f.beneficiaryIntentionallyCausedHarmOrAttemptedMurder = .established) ∧
    ((art43IntentionalHarmByPolicyholderOrBeneficiary.expected f).beneficiaryForfeitsRight = .negated ↔
      f.beneficiaryIntentionallyCausedHarmOrAttemptedMurder = .negated) := by
  simp [art43IntentionalHarmByPolicyholderOrBeneficiary, LegalModel.literal,
    fs_and_eq_established_iff, fs_and_eq_negated_iff]

/-- 第44条：精确公历二年自杀免责条款（成立或复效起算）、无民事行为能力人除外与退还现金价值。 -/
@[legal_model] structure Art44Facts where
  isDeathBenefitContract : FactStatus
  formationOrReinstatementDate : Ymd
  suicideDate : Ymd
  insuredCommittedSuicide : FactStatus
  insuredNoCivilCapacityAtSuicide : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art44Outcome where
  insurerExemptForSuicide : FactStatus
  mustRefundCashValue : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art44SuicideTwoYearExclusion : LegalModel (Art44Facts → Art44Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 44) "1"
      "以被保险人死亡为给付保险金条件的合同，自合同成立或者合同效力恢复之日起二年内，被保险人自杀的，保险人不承担给付保险金的责任，但被保险人自杀时为无民事行为能力人的除外。")
    "死亡险合同自成立或复效之日起精确公历二年内被保险人自杀且非无民事行为能力人的，保险人免除给付责任但须依约退还现金价值；超过二年或自杀时无民事行为能力的，不适用本条免责。"
    "起算日为合同成立日或效力恢复日，采用 `Ymd.addYearsClamped? 2` 精确公历计算，日期无效时保持未定。"
    (fun f =>
      let withinTwo := withinYearsStatus f.formationOrReinstatementDate f.suicideDate 2
      let exempt :=
        fsAnd4 f.isDeathBenefitContract withinTwo f.insuredCommittedSuicide
          f.insuredNoCivilCapacityAtSuicide.not
      ⟨exempt, exempt⟩)
    (supporting := [.related
      (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 44) "2"
        "保险人依照前款规定不承担给付保险金责任的，应当按照合同约定退还保险单的现金价值。")
      "第44条第2款自杀免责时退还现金价值"])
    (externalFacts := ["是否死亡险、成立/复效公历日、自杀公历日、自杀事实及自杀时是否无民事行为能力"])

theorem art44_suicide_exclusion_full_spec (f : Art44Facts) :
    ((art44SuicideTwoYearExclusion.expected f).insurerExemptForSuicide = .established ↔
      f.isDeathBenefitContract = .established ∧
      (∃ endDate, f.formationOrReinstatementDate.addYearsClamped? 2 = some endDate ∧
        f.suicideDate.valid = true ∧
        f.formationOrReinstatementDate.toOrdinal ≤ f.suicideDate.toOrdinal ∧
        f.suicideDate.toOrdinal ≤ endDate.toOrdinal) ∧
      f.insuredCommittedSuicide = .established ∧
      f.insuredNoCivilCapacityAtSuicide = .negated) ∧
    ((art44SuicideTwoYearExclusion.expected f).insurerExemptForSuicide = .negated ↔
      f.isDeathBenefitContract = .negated ∨
      (∃ endDate, f.formationOrReinstatementDate.addYearsClamped? 2 = some endDate ∧
        f.suicideDate.valid = true ∧
        ¬ (f.formationOrReinstatementDate.toOrdinal ≤ f.suicideDate.toOrdinal ∧
           f.suicideDate.toOrdinal ≤ endDate.toOrdinal)) ∨
      f.insuredCommittedSuicide = .negated ∨
      f.insuredNoCivilCapacityAtSuicide = .established) ∧
    ((art44SuicideTwoYearExclusion.expected f).mustRefundCashValue = .established ↔
      f.isDeathBenefitContract = .established ∧
      (∃ endDate, f.formationOrReinstatementDate.addYearsClamped? 2 = some endDate ∧
        f.suicideDate.valid = true ∧
        f.formationOrReinstatementDate.toOrdinal ≤ f.suicideDate.toOrdinal ∧
        f.suicideDate.toOrdinal ≤ endDate.toOrdinal) ∧
      f.insuredCommittedSuicide = .established ∧
      f.insuredNoCivilCapacityAtSuicide = .negated) ∧
    ((art44SuicideTwoYearExclusion.expected f).mustRefundCashValue = .negated ↔
      f.isDeathBenefitContract = .negated ∨
      (∃ endDate, f.formationOrReinstatementDate.addYearsClamped? 2 = some endDate ∧
        f.suicideDate.valid = true ∧
        ¬ (f.formationOrReinstatementDate.toOrdinal ≤ f.suicideDate.toOrdinal ∧
           f.suicideDate.toOrdinal ≤ endDate.toOrdinal)) ∨
      f.insuredCommittedSuicide = .negated ∨
      f.insuredNoCivilCapacityAtSuicide = .established) := by
  simp [art44SuicideTwoYearExclusion, LegalModel.literal, fsAnd4_est, fsAnd4_neg,
    withinYearsStatus_est, withinYearsStatus_neg, fs_not_eq_established_iff,
    fs_not_eq_negated_iff]

/-- 第45条：被保险人故意犯罪或抗拒依法采取的刑事强制措施致伤残死亡免责与二年现金价值退还。 -/
@[legal_model] structure Art45Facts where
  intentionalCrimeCausedDisabilityOrDeath : FactStatus
  resistingLawfulCriminalCoerciveMeasureCausedDisabilityOrDeath : FactStatus
  paidAtLeastTwoYearsPremium : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art45Outcome where
  insurerExempt : FactStatus
  mustRefundCashValue : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art45IntentionalCrimeExclusion : LegalModel (Art45Facts → Art45Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 45) "1"
      "因被保险人故意犯罪或者抗拒依法采取的刑事强制措施导致其伤残或者死亡的，保险人不承担给付保险金的责任。投保人已交足二年以上保险费的，保险人应当按照合同约定退还保险单的现金价值。")
    "被保险人因故意犯罪或抗拒依法采取的刑事强制措施致伤残或死亡的，保险人免除给付责任；投保人已交足二年以上保费的，应当依约退还现金价值。"
    "过失犯罪或一般行政违法不属于本条法定免责事由。"
    (fun f =>
      let exempt :=
        f.intentionalCrimeCausedDisabilityOrDeath.or
          f.resistingLawfulCriminalCoerciveMeasureCausedDisabilityOrDeath
      ⟨exempt, exempt.and f.paidAtLeastTwoYearsPremium⟩)
    (externalFacts := ["是否因故意犯罪或抗拒依法刑事强制措施致伤残/死亡，以及是否交足二年以上保费"])

theorem art45_intentional_crime_full_spec (f : Art45Facts) :
    ((art45IntentionalCrimeExclusion.expected f).insurerExempt = .established ↔
      f.intentionalCrimeCausedDisabilityOrDeath = .established ∨
      f.resistingLawfulCriminalCoerciveMeasureCausedDisabilityOrDeath = .established) ∧
    ((art45IntentionalCrimeExclusion.expected f).insurerExempt = .negated ↔
      f.intentionalCrimeCausedDisabilityOrDeath = .negated ∧
      f.resistingLawfulCriminalCoerciveMeasureCausedDisabilityOrDeath = .negated) ∧
    ((art45IntentionalCrimeExclusion.expected f).mustRefundCashValue = .established ↔
      (f.intentionalCrimeCausedDisabilityOrDeath = .established ∨
       f.resistingLawfulCriminalCoerciveMeasureCausedDisabilityOrDeath = .established) ∧
      f.paidAtLeastTwoYearsPremium = .established) ∧
    ((art45IntentionalCrimeExclusion.expected f).mustRefundCashValue = .negated ↔
      (f.intentionalCrimeCausedDisabilityOrDeath = .negated ∧
       f.resistingLawfulCriminalCoerciveMeasureCausedDisabilityOrDeath = .negated) ∨
      f.paidAtLeastTwoYearsPremium = .negated) := by
  simp [art45IntentionalCrimeExclusion, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff]

/-- 第46条：人身保险因第三者行为致出险时保险人无代位求偿权，被保险人/受益人仍可向第三者索赔。 -/
@[legal_model] structure Art46Facts where
  isPersonalInsuranceAccidentCausedByThirdParty : FactStatus
  insurerPaidBenefit : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art46Outcome where
  insurerSubrogationBarred : FactStatus
  insuredOrBeneficiaryRetainsThirdPartyClaim : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art46NoPersonalSubrogation : LegalModel (Art46Facts → Art46Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 46) "1"
      "被保险人因第三者的行为而发生死亡、伤残或者疾病等保险事故的，保险人向被保险人或者受益人给付保险金后，不享有向第三者追偿的权利，但被保险人或者受益人仍有权向第三者请求赔偿。")
    "人身保险中因第三者行为发生死亡、伤残或疾病事故的，保险人给付后不享有代位追偿权，且不影响被保险人或受益人向第三者请求赔偿。"
    "费用补偿型医疗保险是否适用财产保险代位求偿原则在实务中结合合同性质另行认定。"
    (fun f =>
      ⟨f.isPersonalInsuranceAccidentCausedByThirdParty.and f.insurerPaidBenefit,
       f.isPersonalInsuranceAccidentCausedByThirdParty⟩)
    (externalFacts := ["是否属人身保险第三者致害事故及保险人是否已给付保险金"])

theorem art46_no_personal_subrogation_full_spec (f : Art46Facts) :
    ((art46NoPersonalSubrogation.expected f).insurerSubrogationBarred = .established ↔
      f.isPersonalInsuranceAccidentCausedByThirdParty = .established ∧
      f.insurerPaidBenefit = .established) ∧
    ((art46NoPersonalSubrogation.expected f).insurerSubrogationBarred = .negated ↔
      f.isPersonalInsuranceAccidentCausedByThirdParty = .negated ∨
      f.insurerPaidBenefit = .negated) ∧
    ((art46NoPersonalSubrogation.expected f).insuredOrBeneficiaryRetainsThirdPartyClaim = .established ↔
      f.isPersonalInsuranceAccidentCausedByThirdParty = .established) ∧
    ((art46NoPersonalSubrogation.expected f).insuredOrBeneficiaryRetainsThirdPartyClaim = .negated ↔
      f.isPersonalInsuranceAccidentCausedByThirdParty = .negated) := by
  simp [art46NoPersonalSubrogation, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

end CnLaw.Semantics.CivilCommercial.InsuranceLawDisjoint.PersonalInsuranceContracts
