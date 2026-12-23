import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.CivilCommercial.Insurance.Common

/-!
# 《中华人民共和国保险法》第五章保险代理人和保险经纪人（第117至132条）

- **正式法名**：《中华人民共和国保险法》（全国目录 `cn_03_010`）
- **版本与施行**：2015 年 4 月 24 日第三次修正并施行（逐字核对固定镜像
  `lexifina/china-law@8cfb75cfc5/法律/保险法`，共 16 条，全部属于未覆盖目标条款）。
- **已建模条款**（16 条）：第 117 条保险代理人定义及专业/兼业代理机构分类、第 118 条保险经纪人（仅限机构、基于投保人利益）、
  第 119 条代理机构与经纪人业务许可证、第 120 条注册资本适用公司法且监管仅可上调及实缴货币资本要求、
  第 121 条专业代理与经纪高管事前核准资格、第 122 条个人代理人及从业人员品行与专业能力、
  第 123 条自有营业场所与专门账簿、第 124 条缴存保证金或投保职业责任保险二选一合规、
  第 125 条个人保险代理人代办人寿保险禁止同时接受两个以上保险人委托（精确数量边界 `≤ 1` vs `≥ 2`）、
  第 126 条委托代理协议、第 127 条有权代理归责与表见代理有效及保险人追责权、
  第 128 条经纪人过错致损赔偿责任、第 129 条独立公估评估不受干涉与故意/过失致损赔偿责任、
  第 130 条保险佣金严格限于向代理人/经纪人支付、第 131 条代理人经纪人及从业人员十项禁止行为（含明列词表映射）、
  第 132 条准用第 86 条第 1 款报送义务与第 113 条许可证禁止转让出租出借。
-/

namespace CnLaw.Semantics.CivilCommercial.InsuranceLawDisjoint.AgentsAndBrokers

open CnLaw CnLaw.Organization CnLaw.LegalModel CnLaw.Interpretation
open CnLaw.Semantics.CivilCommercial.InsuranceLawDisjoint

/-- 第117条：保险代理人定义及专业/兼业代理机构二元分类。 -/
@[legal_model] structure Art117Facts where
  entrustedByInsurer : FactStatus
  receivesCommissionFromInsurer : FactStatus
  actsWithinInsurerAuthorization : FactStatus
  isSpecializedOrSidelineAgencyOrIndividual : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art117InsuranceAgentDefinition : LegalModel (Art117Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 117) "1"
      "保险代理人是根据保险人的委托，向保险人收取佣金，并在保险人授权的范围内代为办理保险业务的机构或者个人。")
    "保险代理人须基于保险人委托、向保险人收取佣金并在授权范围内代办业务，主体可为专业/兼业代理机构或个人。"
    "兼业代理机构与专业代理机构在许可证与注册资本上的细分规则由配套规章及第119、120条衔接。"
    (fun f => fsAnd4 f.entrustedByInsurer f.receivesCommissionFromInsurer
      f.actsWithinInsurerAuthorization f.isSpecializedOrSidelineAgencyOrIndividual)
    (supporting := [.related
      (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 117) "2"
        "保险代理机构包括专门从事保险代理业务的保险专业代理机构和兼营保险代理业务的保险兼业代理机构。")
      "第117条第2款专业与兼业代理机构分类"])
    (externalFacts := ["保险人委托、佣金收取、授权范围及代理机构或个人身份"])

theorem art117_agent_definition_full_spec (f : Art117Facts) :
    (art117InsuranceAgentDefinition.expected f = .established ↔
      f.entrustedByInsurer = .established ∧
      f.receivesCommissionFromInsurer = .established ∧
      f.actsWithinInsurerAuthorization = .established ∧
      f.isSpecializedOrSidelineAgencyOrIndividual = .established) ∧
    (art117InsuranceAgentDefinition.expected f = .negated ↔
      f.entrustedByInsurer = .negated ∨
      f.receivesCommissionFromInsurer = .negated ∨
      f.actsWithinInsurerAuthorization = .negated ∨
      f.isSpecializedOrSidelineAgencyOrIndividual = .negated) := by
  simp [art117InsuranceAgentDefinition, LegalModel.literal, fsAnd4_est, fsAnd4_neg]

/-- 第118条：保险经纪人定义（基于投保人利益、提供订约中介服务、依法收佣且仅限机构）。 -/
@[legal_model] structure Art118Facts where
  actsForPolicyholderInterest : FactStatus
  providesContractIntermediaryService : FactStatus
  collectsCommissionLawfully : FactStatus
  isInstitutionalEntity : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art118InsuranceBrokerDefinition : LegalModel (Art118Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 118) "1"
      "保险经纪人是基于投保人的利益，为投保人与保险人订立保险合同提供中介服务，并依法收取佣金的机构。")
    "保险经纪人须为机构（排除自然人个人经纪），基于投保人利益为订立保险合同提供中介服务并依法收取佣金。"
    "自然人不能成为本法意义上的保险经纪人，仅可作为经纪机构从业人员。"
    (fun f => fsAnd4 f.actsForPolicyholderInterest f.providesContractIntermediaryService
      f.collectsCommissionLawfully f.isInstitutionalEntity)
    (externalFacts := ["是否基于投保人利益、提供订约中介、依法收佣及是否为机构主体"])

theorem art118_broker_definition_full_spec (f : Art118Facts) :
    (art118InsuranceBrokerDefinition.expected f = .established ↔
      f.actsForPolicyholderInterest = .established ∧
      f.providesContractIntermediaryService = .established ∧
      f.collectsCommissionLawfully = .established ∧
      f.isInstitutionalEntity = .established) ∧
    (art118InsuranceBrokerDefinition.expected f = .negated ↔
      f.actsForPolicyholderInterest = .negated ∨
      f.providesContractIntermediaryService = .negated ∨
      f.collectsCommissionLawfully = .negated ∨
      f.isInstitutionalEntity = .negated) := by
  simp [art118InsuranceBrokerDefinition, LegalModel.literal, fsAnd4_est, fsAnd4_neg]

/-- 第119条：保险代理机构与保险经纪人须具备监管条件并取得业务许可证。 -/
@[legal_model] structure Art119Facts where
  meetsRegulatorConditions : FactStatus
  holdsAgencyOrBrokerageLicense : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art119IntermediaryLicensing : LegalModel (Art119Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 119) "1"
      "保险代理机构、保险经纪人应当具备国务院保险监督管理机构规定的条件，取得保险监督管理机构颁发的经营保险代理业务许可证、保险经纪业务许可证。")
    "保险代理机构和保险经纪人须同时具备国务院保险监管机构规定条件并取得对应业务许可证。"
    "无证从事代理或经纪业务的取缔与罚则见第159条。"
    (fun f => f.meetsRegulatorConditions.and f.holdsAgencyOrBrokerageLicense)
    (externalFacts := ["是否具备监管规定条件及是否取得代理或经纪业务许可证"])

theorem art119_intermediary_licensing_full_spec (f : Art119Facts) :
    (art119IntermediaryLicensing.expected f = .established ↔
      f.meetsRegulatorConditions = .established ∧ f.holdsAgencyOrBrokerageLicense = .established) ∧
    (art119IntermediaryLicensing.expected f = .negated ↔
      f.meetsRegulatorConditions = .negated ∨ f.holdsAgencyOrBrokerageLicense = .negated) := by
  simp [art119IntermediaryLicensing, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第120条：专业代理机构与经纪人最低注册资本（监管调整不得低于公司法底线）及实缴货币资本。 -/
@[legal_model] structure Art120Facts where
  registeredCapitalFen : Option Nat
  companyLawFloorFen : Option Nat
  regulatorAdjustedFloorFen : Option Nat
  isPaidInMonetaryCapital : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art120Outcome where
  regulatorFloorLawful : FactStatus
  capitalRequirementMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art120IntermediaryCapital : LegalModel (Art120Facts → Art120Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 120) "3"
      "保险专业代理机构、保险经纪人的注册资本或者出资额必须为实缴货币资本。")
    "专业代理机构与经纪人注册资本不得低于公司法底线及监管依法调整之不低于公司法底线的限额，且必须为实缴货币资本。"
    "未核定金额时保持未定。"
    (fun f =>
      let floorOk := optNatGeStatus f.regulatorAdjustedFloorFen f.companyLawFloorFen
      let meetsLaw := optNatGeStatus f.registeredCapitalFen f.companyLawFloorFen
      let meetsAdj := optNatGeStatus f.registeredCapitalFen f.regulatorAdjustedFloorFen
      ⟨floorOk, fsAnd3 meetsLaw meetsAdj f.isPaidInMonetaryCapital⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 120) "1"
        "以公司形式设立保险专业代理机构、保险经纪人，其注册资本最低限额适用《中华人民共和国公司法》的规定。")
        "第120条第1款适用公司法最低限额",
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 120) "2"
        "国务院保险监督管理机构根据保险专业代理机构、保险经纪人的业务范围和经营规模，可以调整其注册资本的最低限额，但不得低于《中华人民共和国公司法》规定的限额。")
        "第120条第2款监管仅可上调最低限额"
    ])
    (externalFacts := ["实缴注册资本、公司法底线、监管调整限额（分）及是否实缴货币资本"])

theorem art120_intermediary_capital_full_spec (f : Art120Facts) :
    ((art120IntermediaryCapital.expected f).regulatorFloorLawful = .established ↔
      ∃ adj cl, f.regulatorAdjustedFloorFen = some adj ∧ f.companyLawFloorFen = some cl ∧ cl ≤ adj) ∧
    ((art120IntermediaryCapital.expected f).regulatorFloorLawful = .negated ↔
      ∃ adj cl, f.regulatorAdjustedFloorFen = some adj ∧ f.companyLawFloorFen = some cl ∧ adj < cl) ∧
    ((art120IntermediaryCapital.expected f).capitalRequirementMet = .established ↔
      (∃ c cl, f.registeredCapitalFen = some c ∧ f.companyLawFloorFen = some cl ∧ cl ≤ c) ∧
      (∃ c adj, f.registeredCapitalFen = some c ∧ f.regulatorAdjustedFloorFen = some adj ∧ adj ≤ c) ∧
      f.isPaidInMonetaryCapital = .established) ∧
    ((art120IntermediaryCapital.expected f).capitalRequirementMet = .negated ↔
      (∃ c cl, f.registeredCapitalFen = some c ∧ f.companyLawFloorFen = some cl ∧ c < cl) ∨
      (∃ c adj, f.registeredCapitalFen = some c ∧ f.regulatorAdjustedFloorFen = some adj ∧ c < adj) ∨
      f.isPaidInMonetaryCapital = .negated) := by
  simp [art120IntermediaryCapital, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    optNatGeStatus_est, optNatGeStatus_neg]

/-- 第121条：专业代理机构与保险经纪人高管品行、熟悉法规、管理能力及任职前核准资格。 -/
@[legal_model] structure Art121Facts where
  goodCharacter : FactStatus
  familiarWithInsuranceLaws : FactStatus
  hasManagementCapability : FactStatus
  qualificationApprovedBeforeTakingOffice : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art121IntermediaryOfficerQual : LegalModel (Art121Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 121) "1"
      "保险专业代理机构、保险经纪人的高级管理人员，应当品行良好，熟悉保险法律、行政法规，具有履行职责所需的经营管理能力，并在任职前取得保险监督管理机构核准的任职资格。")
    "保险专业代理机构与保险经纪人高管须兼具品行、熟悉法规、管理能力及任职前监管核准资格四要件。"
    "聘任无任职资格人员的处罚由第167条规范。"
    (fun f => fsAnd4 f.goodCharacter f.familiarWithInsuranceLaws
      f.hasManagementCapability f.qualificationApprovedBeforeTakingOffice)
    (externalFacts := ["高管品行、法规熟悉度、经营管理能力及任职前核准事实"])

theorem art121_intermediary_officer_qual_full_spec (f : Art121Facts) :
    (art121IntermediaryOfficerQual.expected f = .established ↔
      f.goodCharacter = .established ∧
      f.familiarWithInsuranceLaws = .established ∧
      f.hasManagementCapability = .established ∧
      f.qualificationApprovedBeforeTakingOffice = .established) ∧
    (art121IntermediaryOfficerQual.expected f = .negated ↔
      f.goodCharacter = .negated ∨
      f.familiarWithInsuranceLaws = .negated ∨
      f.hasManagementCapability = .negated ∨
      f.qualificationApprovedBeforeTakingOffice = .negated) := by
  simp [art121IntermediaryOfficerQual, LegalModel.literal, fsAnd4_est, fsAnd4_neg]

/-- 第122条：个人代理人、代理机构及经纪人从业人员品行良好与专业能力要件。 -/
@[legal_model] structure Art122Facts where
  goodCharacter : FactStatus
  hasRequiredProfessionalCapability : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art122PractitionerQualification : LegalModel (Art122Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 122) "1"
      "个人保险代理人、保险代理机构的代理从业人员、保险经纪人的经纪从业人员，应当品行良好，具有从事保险代理业务或者保险经纪业务所需的专业能力。")
    "个人代理人及代理/经纪从业人员须兼具良好品行与从业所需专业能力。"
    "2015年修正取消资格核准证，改为实体品行与专业能力要求。"
    (fun f => f.goodCharacter.and f.hasRequiredProfessionalCapability)
    (externalFacts := ["从业人员品行与专业能力"])

theorem art122_practitioner_qual_full_spec (f : Art122Facts) :
    (art122PractitionerQualification.expected f = .established ↔
      f.goodCharacter = .established ∧ f.hasRequiredProfessionalCapability = .established) ∧
    (art122PractitionerQualification.expected f = .negated ↔
      f.goodCharacter = .negated ∨ f.hasRequiredProfessionalCapability = .negated) := by
  simp [art122PractitionerQualification, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第123条：代理机构与经纪人须有自有经营场所并设立专门账簿记载收支。 -/
@[legal_model] structure Art123Facts where
  hasOwnBusinessPremises : FactStatus
  establishedDedicatedAccountingBooks : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art123PremisesAndBooks : LegalModel (Art123Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 123) "1"
      "保险代理机构、保险经纪人应当有自己的经营场所，设立专门账簿记载保险代理业务、经纪业务的收支情况。")
    "代理机构与经纪人须同时具备自有经营场所并设立专门账簿记载代理/经纪收支。"
    "未按规定设立专门账簿的处罚见第166条第（二）项。"
    (fun f => f.hasOwnBusinessPremises.and f.establishedDedicatedAccountingBooks)
    (externalFacts := ["是否具备自有经营场所及是否设立专门账簿"])

theorem art123_premises_books_full_spec (f : Art123Facts) :
    (art123PremisesAndBooks.expected f = .established ↔
      f.hasOwnBusinessPremises = .established ∧ f.establishedDedicatedAccountingBooks = .established) ∧
    (art123PremisesAndBooks.expected f = .negated ↔
      f.hasOwnBusinessPremises = .negated ∨ f.establishedDedicatedAccountingBooks = .negated) := by
  simp [art123PremisesAndBooks, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第124条：代理机构与经纪人按规定缴存保证金或投保职业责任保险（二选一合规）。 -/
@[legal_model] structure Art124Facts where
  depositedGuaranteePerRules : FactStatus
  purchasedProfessionalLiabilityInsurancePerRules : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art124DepositOrLiabilityInsurance : LegalModel (Art124Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 124) "1"
      "保险代理机构、保险经纪人应当按照国务院保险监督管理机构的规定缴存保证金或者投保职业责任保险。")
    "代理机构与经纪人按监管规定缴存保证金或投保职业责任保险满足其一即符合本条要求；二者均未履行则违规。"
    "违者处罚见第166条第（一）项。"
    (fun f => f.depositedGuaranteePerRules.or f.purchasedProfessionalLiabilityInsurancePerRules)
    (externalFacts := ["是否按规缴存保证金或投保职业责任保险"])

theorem art124_deposit_or_liability_ins_full_spec (f : Art124Facts) :
    (art124DepositOrLiabilityInsurance.expected f = .established ↔
      f.depositedGuaranteePerRules = .established ∨
      f.purchasedProfessionalLiabilityInsurancePerRules = .established) ∧
    (art124DepositOrLiabilityInsurance.expected f = .negated ↔
      f.depositedGuaranteePerRules = .negated ∧
      f.purchasedProfessionalLiabilityInsurancePerRules = .negated) := by
  simp [art124DepositOrLiabilityInsurance, LegalModel.literal, fs_or_eq_established_iff,
    fs_or_eq_negated_iff]

/-- 第125条：个人保险代理人代办人寿保险业务时不得同时接受两个以上保险人委托（精确数量边界 `≤ 1` vs `≥ 2`）。 -/
@[legal_model] structure Art125Facts where
  isIndividualAgentHandlingLifeInsurance : FactStatus
  concurrentEntrustingInsurerCount : Option Nat
  deriving DecidableEq, Repr

@[legal_model] def art125SingleLifeInsurerLimit : LegalModel (Art125Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 125) "1"
      "个人保险代理人在代为办理人寿保险业务时，不得同时接受两个以上保险人的委托。")
    "个人保险代理人代办人寿保险业务时，同时接受委托的保险人数量不得超过1家（`count ≤ 1` 合规，`count ≥ 2` 违规）；非人寿业务或机构代理不受本条单一委托限制。"
    "本条“两个以上”含本数（即2家及以上即触发禁止）；同时委托家数未核定时保持未定。"
    (fun f =>
      f.isIndividualAgentHandlingLifeInsurance.not.or
        (optNatLeStatus f.concurrentEntrustingInsurerCount (some 1)))
    (externalFacts := ["是否个人代理人代办人寿保险及同时接受委托的保险人家数"])

theorem art125_single_life_insurer_full_spec (f : Art125Facts) :
    (art125SingleLifeInsurerLimit.expected f = .established ↔
      f.isIndividualAgentHandlingLifeInsurance = .negated ∨
      ∃ n, f.concurrentEntrustingInsurerCount = some n ∧ n ≤ 1) ∧
    (art125SingleLifeInsurerLimit.expected f = .negated ↔
      f.isIndividualAgentHandlingLifeInsurance = .established ∧
      ∃ n, f.concurrentEntrustingInsurerCount = some n ∧ 2 ≤ n) := by
  cases hn : f.concurrentEntrustingInsurerCount
  · simp [art125SingleLifeInsurerLimit, LegalModel.literal, hn, fs_or_eq_established_iff,
      fs_or_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff, optNatLeStatus]
  · case some n =>
    have hlt : (1 < n) ↔ (2 ≤ n) := by omega
    simp [art125SingleLifeInsurerLimit, LegalModel.literal, hn, fs_or_eq_established_iff,
      fs_or_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff,
      optNatLeStatus_est, optNatLeStatus_neg, hlt]

/-- 第126条：保险人委托保险代理人须签订委托代理协议。 -/
@[legal_model] structure Art126Facts where
  insurerEntrustsAgent : FactStatus
  signedAgencyAgreementWithLawfulTerms : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art126AgencyAgreementDuty : LegalModel (Art126Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 126) "1"
      "保险人委托保险代理人代为办理保险业务，应当与保险代理人签订委托代理协议，依法约定双方的权利和义务。")
    "保险人委托代理人代办业务的，须依法签订委托代理协议约定双方权利义务。"
    "未委托代理时不触发本条义务。"
    (fun f => f.insurerEntrustsAgent.not.or f.signedAgencyAgreementWithLawfulTerms)
    (externalFacts := ["保险人是否委托代理人及是否依法签订委托代理协议"])

theorem art126_agency_agreement_full_spec (f : Art126Facts) :
    (art126AgencyAgreementDuty.expected f = .established ↔
      f.insurerEntrustsAgent = .negated ∨ f.signedAgencyAgreementWithLawfulTerms = .established) ∧
    (art126AgencyAgreementDuty.expected f = .negated ↔
      f.insurerEntrustsAgent = .established ∧ f.signedAgencyAgreementWithLawfulTerms = .negated) := by
  simp [art126AgencyAgreementDuty, LegalModel.literal, fs_or_eq_established_iff,
    fs_or_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第127条：有权代理归责保险人及表见代理有效与保险人向越权代理人追责。 -/
@[legal_model] structure Art127Facts where
  actedWithinInsurerAuthorization : FactStatus
  actedWithoutOrBeyondOrAfterAuthorityInInsurerName : FactStatus
  policyholderHadReasonableGroundsToBelieveAuthority : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art127Outcome where
  agencyActBindsInsurer : FactStatus
  insurerMayPursueUltraViresAgent : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art127AgencyLiabilityAndApparentAgency : LegalModel (Art127Facts → Art127Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 127) "2"
      "保险代理人没有代理权、超越代理权或者代理权终止后以保险人名义订立合同，使投保人有理由相信其有代理权的，该代理行为有效。保险人可以依法追究越权的保险代理人的责任。")
    "有权代理行为由保险人承担责任；无权、越权或代理权终止后以保险人名义订约且使投保人有理由相信其有代理权的，构成表见代理对保险人有效，且保险人可依法追究越权代理人责任。"
    "投保人明知代理人无权代理的，不满足“有理由相信”要件。"
    (fun f =>
      let apparent :=
        f.actedWithoutOrBeyondOrAfterAuthorityInInsurerName.and
          f.policyholderHadReasonableGroundsToBelieveAuthority
      ⟨f.actedWithinInsurerAuthorization.or apparent, apparent⟩)
    (supporting := [.related
      (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 127) "1"
        "保险代理人根据保险人的授权代为办理保险业务的行为，由保险人承担责任。")
      "第127条第1款有权代理归责保险人"])
    (externalFacts := ["是否属授权范围、是否无权/越权/终止后以保险人名义订约及投保人是否有理由相信"])

theorem art127_agency_liability_full_spec (f : Art127Facts) :
    ((art127AgencyLiabilityAndApparentAgency.expected f).agencyActBindsInsurer = .established ↔
      f.actedWithinInsurerAuthorization = .established ∨
      (f.actedWithoutOrBeyondOrAfterAuthorityInInsurerName = .established ∧
       f.policyholderHadReasonableGroundsToBelieveAuthority = .established)) ∧
    ((art127AgencyLiabilityAndApparentAgency.expected f).agencyActBindsInsurer = .negated ↔
      f.actedWithinInsurerAuthorization = .negated ∧
      (f.actedWithoutOrBeyondOrAfterAuthorityInInsurerName = .negated ∨
       f.policyholderHadReasonableGroundsToBelieveAuthority = .negated)) ∧
    ((art127AgencyLiabilityAndApparentAgency.expected f).insurerMayPursueUltraViresAgent = .established ↔
      f.actedWithoutOrBeyondOrAfterAuthorityInInsurerName = .established ∧
      f.policyholderHadReasonableGroundsToBelieveAuthority = .established) ∧
    ((art127AgencyLiabilityAndApparentAgency.expected f).insurerMayPursueUltraViresAgent = .negated ↔
      f.actedWithoutOrBeyondOrAfterAuthorityInInsurerName = .negated ∨
      f.policyholderHadReasonableGroundsToBelieveAuthority = .negated) := by
  simp [art127AgencyLiabilityAndApparentAgency, LegalModel.literal, fs_or_eq_established_iff,
    fs_or_eq_negated_iff, fs_and_eq_established_iff, fs_and_eq_negated_iff]

/-- 第128条：保险经纪人因过错给投保人、被保险人造成损失的赔偿责任。 -/
@[legal_model] structure Art128Facts where
  isInsuranceBroker : FactStatus
  brokerAtFault : FactStatus
  causedLossToPolicyholderOrInsured : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art128BrokerFaultLiability : LegalModel (Art128Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 128) "1"
      "保险经纪人因过错给投保人、被保险人造成损失的，依法承担赔偿责任。")
    "保险经纪人因过错造成投保人或被保险人损失的，依法承担民事赔偿责任。"
    "无过错或未造成损失时不触发本条赔偿责任。"
    (fun f => fsAnd3 f.isInsuranceBroker f.brokerAtFault f.causedLossToPolicyholderOrInsured)
    (externalFacts := ["是否保险经纪人、是否存在过错及是否给投保人或被保险人造成损失"])

theorem art128_broker_liability_full_spec (f : Art128Facts) :
    (art128BrokerFaultLiability.expected f = .established ↔
      f.isInsuranceBroker = .established ∧ f.brokerAtFault = .established ∧
      f.causedLossToPolicyholderOrInsured = .established) ∧
    (art128BrokerFaultLiability.expected f = .negated ↔
      f.isInsuranceBroker = .negated ∨ f.brokerAtFault = .negated ∨
      f.causedLossToPolicyholderOrInsured = .negated) := by
  simp [art128BrokerFaultLiability, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-- 第129条：保险公估等独立评估鉴定不受干涉与因故意/过失致损赔偿责任。 -/
@[legal_model] structure Art129Facts where
  entrustedIndependentAppraiserOrExpert : FactStatus
  conductedLawfullyIndependentlyObjectivelyImpartially : FactStatus
  externalInterferenceOccurred : FactStatus
  intentionalOrNegligentFault : FactStatus
  causedLossToInsurerOrInsured : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art129Outcome where
  appraisalProcedureCompliant : FactStatus
  appraiserCompensationLiable : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art129IndependentAppraisalAndLiability : LegalModel (Art129Facts → Art129Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 129) "3"
      "前款规定的机构和人员，因故意或者过失给保险人或者被保险人造成损失的，依法承担赔偿责任。")
    "受托对保险事故进行评估鉴定的公估机构或专业人员须依法、独立、客观、公正履职且任何单位和个人不得干涉；因故意或过失给保险人或被保险人造成损失的依法承担赔偿责任。"
    "故意提供虚假证明文件为保险诈骗提供条件的，另依第174条第2款给予行政处罚。"
    (fun f =>
      ⟨fsAnd3 f.entrustedIndependentAppraiserOrExpert
         f.conductedLawfullyIndependentlyObjectivelyImpartially f.externalInterferenceOccurred.not,
       fsAnd3 f.entrustedIndependentAppraiserOrExpert
         f.intentionalOrNegligentFault f.causedLossToInsurerOrInsured⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 129) "1"
        "保险活动当事人可以委托保险公估机构等依法设立的独立评估机构或者具有相关专业知识的人员，对保险事故进行评估和鉴定。")
        "第129条第1款委托独立评估鉴定权",
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 129) "2"
        "接受委托对保险事故进行评估和鉴定的机构和人员，应当依法、独立、客观、公正地进行评估和鉴定，任何单位和个人不得干涉。")
        "第129条第2款独立客观公正与禁止干涉"
    ])
    (externalFacts := ["受托评估主体、独立客观公正履职、有无干涉、是否存在故意/过失及是否造成损失"])

theorem art129_independent_appraisal_full_spec (f : Art129Facts) :
    ((art129IndependentAppraisalAndLiability.expected f).appraisalProcedureCompliant = .established ↔
      f.entrustedIndependentAppraiserOrExpert = .established ∧
      f.conductedLawfullyIndependentlyObjectivelyImpartially = .established ∧
      f.externalInterferenceOccurred = .negated) ∧
    ((art129IndependentAppraisalAndLiability.expected f).appraisalProcedureCompliant = .negated ↔
      f.entrustedIndependentAppraiserOrExpert = .negated ∨
      f.conductedLawfullyIndependentlyObjectivelyImpartially = .negated ∨
      f.externalInterferenceOccurred = .established) ∧
    ((art129IndependentAppraisalAndLiability.expected f).appraiserCompensationLiable = .established ↔
      f.entrustedIndependentAppraiserOrExpert = .established ∧
      f.intentionalOrNegligentFault = .established ∧
      f.causedLossToInsurerOrInsured = .established) ∧
    ((art129IndependentAppraisalAndLiability.expected f).appraiserCompensationLiable = .negated ↔
      f.entrustedIndependentAppraiserOrExpert = .negated ∨
      f.intentionalOrNegligentFault = .negated ∨
      f.causedLossToInsurerOrInsured = .negated) := by
  simp [art129IndependentAppraisalAndLiability, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第130条：保险佣金只限于向保险代理人、保险经纪人支付，不得向其他人支付。 -/
@[legal_model] structure Art130Facts where
  isInsuranceCommissionPayment : FactStatus
  recipientIsInsuranceAgent : FactStatus
  recipientIsInsuranceBroker : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art130CommissionRecipientRestriction : LegalModel (Art130Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 130) "1"
      "保险佣金只限于向保险代理人、保险经纪人支付，不得向其他人支付。")
    "支付保险佣金时，收款人必须为保险代理人或保险经纪人，向其他任何单位或个人支付均属违法。"
    "非佣金性质的合法技术服务费等不落入本条，但变相套取费用归第116条第（十）项规制。"
    (fun f =>
      f.isInsuranceCommissionPayment.not.or
        (f.recipientIsInsuranceAgent.or f.recipientIsInsuranceBroker))
    (externalFacts := ["是否支付保险佣金及收款人是否系保险代理人或保险经纪人"])

theorem art130_commission_restriction_full_spec (f : Art130Facts) :
    (art130CommissionRecipientRestriction.expected f = .established ↔
      f.isInsuranceCommissionPayment = .negated ∨
      f.recipientIsInsuranceAgent = .established ∨
      f.recipientIsInsuranceBroker = .established) ∧
    (art130CommissionRecipientRestriction.expected f = .negated ↔
      f.isInsuranceCommissionPayment = .established ∧
      f.recipientIsInsuranceAgent = .negated ∧
      f.recipientIsInsuranceBroker = .negated) := by
  simp [art130CommissionRecipientRestriction, LegalModel.literal, fs_or_eq_established_iff,
    fs_or_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第131条明列的保险代理人、保险经纪人及其从业人员十项禁止行为。 -/
@[legal_model, legal_non_action] inductive Art131ProhibitedAct where
  | deceiveParties
  | concealMaterialContractInfo
  | obstructOrInduceNonDisclosure
  | extraContractualBenefit
  | coerceOrInduceByPowerOrPosition
  | forgeOrAlterContractOrFalseProof
  | misappropriatePremiumOrBenefit
  | seekImproperBenefitForOthers
  | colludeInInsuranceFraud
  | discloseTradeSecrets
  deriving DecidableEq, Repr

@[legal_model] def art131ProhibitedActs : LegalModel (List Art131ProhibitedAct) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 131) "1"
      "保险代理人、保险经纪人及其从业人员在办理保险业务活动中不得有下列行为：\n（一）欺骗保险人、投保人、被保险人或者受益人；\n（二）隐瞒与保险合同有关的重要情况；\n（三）阻碍投保人履行本法规定的如实告知义务，或者诱导其不履行本法规定的如实告知义务；\n（四）给予或者承诺给予投保人、被保险人或者受益人保险合同约定以外的利益；\n（五）利用行政权力、职务或者职业便利以及其他不正当手段强迫、引诱或者限制投保人订立保险合同；\n（六）伪造、擅自变更保险合同，或者为保险合同当事人提供虚假证明材料；\n（七）挪用、截留、侵占保险费或者保险金；\n（八）利用业务便利为其他机构或者个人牟取不正当利益；\n（九）串通投保人、被保险人或者受益人，骗取保险金；\n（十）泄露在业务活动中知悉的保险人、投保人、被保险人的商业秘密。")
    "第131条完整明列保险代理人、经纪人及其从业人员的十项禁止行为。"
    "违反本条任一禁止行为的行政处罚见第165条（机构）与第172条（个人代理人）。"
    [.deceiveParties, .concealMaterialContractInfo, .obstructOrInduceNonDisclosure,
     .extraContractualBenefit, .coerceOrInduceByPowerOrPosition,
     .forgeOrAlterContractOrFalseProof, .misappropriatePremiumOrBenefit,
     .seekImproperBenefitForOthers, .colludeInInsuranceFraud, .discloseTradeSecrets]

@[legal_model] def art131ProhibitedActsMap : EnumerationMapping art131ProhibitedActs :=
  art131ProhibitedActs.mapAtoms
    [("欺骗保险人、投保人、被保险人或者受益人", .deceiveParties),
     ("隐瞒与保险合同有关的重要情况", .concealMaterialContractInfo),
     ("阻碍投保人履行本法规定的如实告知义务，或者诱导其不履行本法规定的如实告知义务",
      .obstructOrInduceNonDisclosure),
     ("给予或者承诺给予投保人、被保险人或者受益人保险合同约定以外的利益", .extraContractualBenefit),
     ("利用行政权力、职务或者职业便利以及其他不正当手段强迫、引诱或者限制投保人订立保险合同",
      .coerceOrInduceByPowerOrPosition),
     ("伪造、擅自变更保险合同，或者为保险合同当事人提供虚假证明材料", .forgeOrAlterContractOrFalseProof),
     ("挪用、截留、侵占保险费或者保险金", .misappropriatePremiumOrBenefit),
     ("利用业务便利为其他机构或者个人牟取不正当利益", .seekImproperBenefitForOthers),
     ("串通投保人、被保险人或者受益人，骗取保险金", .colludeInInsuranceFraud),
     ("泄露在业务活动中知悉的保险人、投保人、被保险人的商业秘密", .discloseTradeSecrets)]

@[legal_model] structure Art131Facts where
  isIntermediaryOrPractitionerInBusiness : FactStatus
  deceptionConcealmentOrObstruction : FactStatus
  extraBenefitCoercionOrForgery : FactStatus
  embezzlementImproperBenefitCollusionOrSecretLeak : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art131IntermediaryProhibitedViolation : LegalModel (Art131Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 131) "1"
      "保险代理人、保险经纪人及其从业人员在办理保险业务活动中不得有下列行为：\n（一）欺骗保险人、投保人、被保险人或者受益人；\n（二）隐瞒与保险合同有关的重要情况；\n（三）阻碍投保人履行本法规定的如实告知义务，或者诱导其不履行本法规定的如实告知义务；\n（四）给予或者承诺给予投保人、被保险人或者受益人保险合同约定以外的利益；\n（五）利用行政权力、职务或者职业便利以及其他不正当手段强迫、引诱或者限制投保人订立保险合同；\n（六）伪造、擅自变更保险合同，或者为保险合同当事人提供虚假证明材料；\n（七）挪用、截留、侵占保险费或者保险金；\n（八）利用业务便利为其他机构或者个人牟取不正当利益；\n（九）串通投保人、被保险人或者受益人，骗取保险金；\n（十）泄露在业务活动中知悉的保险人、投保人、被保险人的商业秘密。")
    "代理人、经纪人及其从业人员在办理保险业务活动中实施十项禁止行为之一的，即构成第131条违法行为。"
    "构成第165条行政处罚的直接构成要件。"
    (fun f =>
      f.isIntermediaryOrPractitionerInBusiness.and
        (fsOr3 f.deceptionConcealmentOrObstruction f.extraBenefitCoercionOrForgery
          f.embezzlementImproperBenefitCollusionOrSecretLeak))
    (externalFacts := ["主体身份与办理业务活动及是否实施十项禁止行为之一"])

theorem art131_intermediary_prohibited_full_spec (f : Art131Facts) :
    (art131IntermediaryProhibitedViolation.expected f = .established ↔
      f.isIntermediaryOrPractitionerInBusiness = .established ∧
      (f.deceptionConcealmentOrObstruction = .established ∨
       f.extraBenefitCoercionOrForgery = .established ∨
       f.embezzlementImproperBenefitCollusionOrSecretLeak = .established)) ∧
    (art131IntermediaryProhibitedViolation.expected f = .negated ↔
      f.isIntermediaryOrPractitionerInBusiness = .negated ∨
      (f.deceptionConcealmentOrObstruction = .negated ∧
       f.extraBenefitCoercionOrForgery = .negated ∧
       f.embezzlementImproperBenefitCollusionOrSecretLeak = .negated)) := by
  simp [art131IntermediaryProhibitedViolation, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fsOr3_est, fsOr3_neg]

/-- 第132条：保险代理机构与保险经纪人准用第86条第1款（报送报告资料）及第113条（许可证禁止转让出租出借）。 -/
@[legal_model] structure Art132Facts where
  isAgencyInstitutionOrBroker : FactStatus
  submittedRequiredReportsPerArt86p1 : FactStatus
  lawfullyUsedLicenseWithoutTransferLeaseLendPerArt113 : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art132IntermediaryCrossAppliedDuties : LegalModel (Art132Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 132) "1"
      "本法第八十六条第一款、第一百一十三条的规定，适用于保险代理机构和保险经纪人。")
    "保险代理机构与保险经纪人准用第86条第1款按规定报送报告资料义务及第113条依法使用且不得转让、出租、出借许可证义务。"
    "个人保险代理人不在本条“保险代理机构和保险经纪人”准用范围内。"
    (fun f =>
      f.isAgencyInstitutionOrBroker.not.or
        (f.submittedRequiredReportsPerArt86p1.and
          f.lawfullyUsedLicenseWithoutTransferLeaseLendPerArt113))
    (externalFacts := ["是否保险代理机构或经纪人及是否履行准用之第86条第1款与第113条义务"])

theorem art132_cross_applied_duties_full_spec (f : Art132Facts) :
    (art132IntermediaryCrossAppliedDuties.expected f = .established ↔
      f.isAgencyInstitutionOrBroker = .negated ∨
      (f.submittedRequiredReportsPerArt86p1 = .established ∧
       f.lawfullyUsedLicenseWithoutTransferLeaseLendPerArt113 = .established)) ∧
    (art132IntermediaryCrossAppliedDuties.expected f = .negated ↔
      f.isAgencyInstitutionOrBroker = .established ∧
      (f.submittedRequiredReportsPerArt86p1 = .negated ∨
       f.lawfullyUsedLicenseWithoutTransferLeaseLendPerArt113 = .negated)) := by
  simp [art132IntermediaryCrossAppliedDuties, LegalModel.literal, fs_or_eq_established_iff,
    fs_or_eq_negated_iff, fs_and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

end CnLaw.Semantics.CivilCommercial.InsuranceLawDisjoint.AgentsAndBrokers
