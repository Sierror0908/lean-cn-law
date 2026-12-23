import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.CivilCommercial.Insurance.Common

/-!
# 《中华人民共和国保险法》第一章总则与第二章第一节一般规定（第1至21条）

- **正式法名**：《中华人民共和国保险法》（全国目录 `cn_03_010`）
- **版本与施行**：2015 年 4 月 24 日第三次修正并施行（逐字核对固定镜像
  `lexifina/china-law@8cfb75cfc5/法律/保险法`，第 1 至 21 条；严格排除在途审校第 22 至 31 条）。
- **已建模条款**（共 21 条）：
  - 第一章总则（第 1 至 9 条）：立法宗旨、商业保险定义（财产损失赔偿与人身保险给付双轨）、
    境内适用范围、守法与公德底线、诚实信用原则、持牌专营禁止非法经营、境内法人境内投保规则、
    分业经营分业管理及国家另有规定但书、国务院保险监督管理机构及其派出机构授权监管体制；
  - 第二章第一节保险合同一般规定前半部（第 10 至 21 条）：保险合同与投保人/保险人界定、
    协商公平与自愿订立及法定强制保险但书、第 12 条人身保险订立时与财产保险出险时保险利益时点不对称、
    合同成立签单与附条件/附期限生效、交付保费与按约承担责任、投保人原则任意解除权与保险人原则不得解除、
    **第 16 条如实告知义务（含精确 30 日除斥期间与精确公历 2 年不可抗辩期、故意与重大过失退费不对称，
    以及“二年内出险但二年后解除”双候选未核验解释精确分歧域与非重言见证）**、
    第 17 条格式条款附送说明及免责条款提示与明确说明双生效要件、第 18 条十项法定合同记载事项（含明列词表映射）、
    第 19 条格式条款两类当然无效情形、第 20 条协商变更与批注/批单/书面协议形式要件、
    第 21 条及时通知义务与难以确定部分免责及保险人他途知悉但书。
-/

namespace CnLaw.Semantics.CivilCommercial.InsuranceLawDisjoint.GeneralAndContractFormation

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.LegalModel CnLaw.Interpretation
open CnLaw.Semantics.CivilCommercial.InsuranceLawDisjoint

/-! ## 第一章 总则（第1至9条） -/

/-- 第1条：保险法五重立法目的检核事实。 -/
@[legal_model] structure Art1Facts where
  regulatesInsuranceActivities : FactStatus
  protectsPartyLawfulRights : FactStatus
  strengthensIndustrySupervision : FactStatus
  maintainsOrderAndPublicInterest : FactStatus
  promotesHealthyDevelopment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1LegislativePurpose : LegalModel (Art1Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 1) "1"
      "为了规范保险活动，保护保险活动当事人的合法权益，加强对保险业的监督管理，维护社会经济秩序和社会公共利益，促进保险事业的健康发展，制定本法。")
    "立法目的由规范保险活动、保护当事人合法权益、加强监管、维护社会经济秩序与公共利益、促进健康发展五项合取构成。"
    "立法目的条款用于目的解释基准，不直接创设具体请求权或行政罚则。"
    (fun f => fsAnd5 f.regulatesInsuranceActivities f.protectsPartyLawfulRights
      f.strengthensIndustrySupervision f.maintainsOrderAndPublicInterest
      f.promotesHealthyDevelopment)
    (externalFacts := ["待评估规范或行为是否符合本法五项立法目的"])

theorem art1_purpose_full_spec (f : Art1Facts) :
    (art1LegislativePurpose.expected f = .established ↔
      f.regulatesInsuranceActivities = .established ∧
      f.protectsPartyLawfulRights = .established ∧
      f.strengthensIndustrySupervision = .established ∧
      f.maintainsOrderAndPublicInterest = .established ∧
      f.promotesHealthyDevelopment = .established) ∧
    (art1LegislativePurpose.expected f = .negated ↔
      f.regulatesInsuranceActivities = .negated ∨
      f.protectsPartyLawfulRights = .negated ∨
      f.strengthensIndustrySupervision = .negated ∨
      f.maintainsOrderAndPublicInterest = .negated ∨
      f.promotesHealthyDevelopment = .negated) := by
  simp [art1LegislativePurpose, LegalModel.literal, fsAnd5_est, fsAnd5_neg]

/-- 第2条：商业保险行为要件（投保人依约付费 + 财产损失赔偿或人身保险给付双轨之一）。 -/
@[legal_model] structure Art2Facts where
  policyholderPaysPremiumByContract : FactStatus
  propertyLossIndemnityTrack : FactStatus
  personalDeathDisabilityIllnessOrAgeTermTrack : FactStatus
  isCommercialInsurance : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2CommercialInsuranceDef : LegalModel (Art2Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 2) "1"
      "本法所称保险，是指投保人根据合同约定，向保险人支付保险费，保险人对于合同约定的可能发生的事故因其发生所造成的财产损失承担赔偿保险金责任，或者当被保险人死亡、伤残、疾病或者达到合同约定的年龄、期限等条件时承担给付保险金责任的商业保险行为。")
    "本法所称保险须同时具备投保人依约支付保费、保险人承担财产损失赔偿或人身给付责任之一，且属于商业保险行为。"
    "社会保险适用《社会保险法》，不纳入本条商业保险定义。"
    (fun f => fsAnd3 f.policyholderPaysPremiumByContract
      (f.propertyLossIndemnityTrack.or f.personalDeathDisabilityIllnessOrAgeTermTrack)
      f.isCommercialInsurance)
    (externalFacts := ["合同约定保费支付、承保事故类别及是否属于商业保险行为"])

theorem art2_definition_full_spec (f : Art2Facts) :
    (art2CommercialInsuranceDef.expected f = .established ↔
      f.policyholderPaysPremiumByContract = .established ∧
      (f.propertyLossIndemnityTrack = .established ∨
       f.personalDeathDisabilityIllnessOrAgeTermTrack = .established) ∧
      f.isCommercialInsurance = .established) ∧
    (art2CommercialInsuranceDef.expected f = .negated ↔
      f.policyholderPaysPremiumByContract = .negated ∨
      (f.propertyLossIndemnityTrack = .negated ∧
       f.personalDeathDisabilityIllnessOrAgeTermTrack = .negated) ∨
      f.isCommercialInsurance = .negated) := by
  simp [art2CommercialInsuranceDef, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    fs_or_eq_established_iff, fs_or_eq_negated_iff]

/-- 第3条：属地适用范围事实。 -/
@[legal_model] structure Art3Facts where
  withinPrcTerritory : FactStatus
  engagesInInsuranceActivity : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3TerritorialScope : LegalModel (Art3Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 3) "1"
      "在中华人民共和国境内从事保险活动，适用本法。")
    "在中华人民共和国境内从事保险活动的，适用本法。"
    "海上保险、农业保险等特别法衔接另由第八章附则第182至184条处理。"
    (fun f => f.withinPrcTerritory.and f.engagesInInsuranceActivity)
    (externalFacts := ["行为发生地是否在中华人民共和国境内及是否构成保险活动"])

theorem art3_territorial_scope_full_spec (f : Art3Facts) :
    (art3TerritorialScope.expected f = .established ↔
      f.withinPrcTerritory = .established ∧ f.engagesInInsuranceActivity = .established) ∧
    (art3TerritorialScope.expected f = .negated ↔
      f.withinPrcTerritory = .negated ∨ f.engagesInInsuranceActivity = .negated) := by
  simp [art3TerritorialScope, LegalModel.literal, fs_and_eq_established_iff, fs_and_eq_negated_iff]

/-- 第4条：守法、公德与不得损害社会公共利益底线。 -/
@[legal_model] structure Art4Facts where
  compliesWithLawsAndAdminRegs : FactStatus
  respectsSocialMorality : FactStatus
  harmsSocialPublicInterest : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art4LawfulnessAndPublicInterest : LegalModel (Art4Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 4) "1"
      "从事保险活动必须遵守法律、行政法规，尊重社会公德，不得损害社会公共利益。")
    "保险活动须同时遵守法律行政法规、尊重社会公德且不损害社会公共利益。"
    "本条为一般合法性底线，具体行政与民事责任另按第七章及民法典确定。"
    (fun f => fsAnd3 f.compliesWithLawsAndAdminRegs f.respectsSocialMorality
      f.harmsSocialPublicInterest.not)
    (externalFacts := ["守法合规、公德遵守及是否损害社会公共利益"])

theorem art4_lawfulness_full_spec (f : Art4Facts) :
    (art4LawfulnessAndPublicInterest.expected f = .established ↔
      f.compliesWithLawsAndAdminRegs = .established ∧
      f.respectsSocialMorality = .established ∧
      f.harmsSocialPublicInterest = .negated) ∧
    (art4LawfulnessAndPublicInterest.expected f = .negated ↔
      f.compliesWithLawsAndAdminRegs = .negated ∨
      f.respectsSocialMorality = .negated ∨
      f.harmsSocialPublicInterest = .established) := by
  simp [art4LawfulnessAndPublicInterest, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第5条：诚实信用原则。 -/
@[legal_model] structure Art5Facts where
  isInsuranceActivityParty : FactStatus
  exercisesRightsOrPerformsDuties : FactStatus
  followsGoodFaith : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5GoodFaithPrinciple : LegalModel (Art5Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 5) "1"
      "保险活动当事人行使权利、履行义务应当遵循诚实信用原则。")
    "保险活动当事人行使权利、履行义务时须遵循诚实信用原则。"
    "具体如实告知、提示说明与欺诈后果由第16、17、27、174条等特别规则细化。"
    (fun f => fsAnd3 f.isInsuranceActivityParty f.exercisesRightsOrPerformsDuties f.followsGoodFaith)
    (externalFacts := ["当事人身份、行权履约行为及是否遵循诚实信用原则"])

theorem art5_good_faith_full_spec (f : Art5Facts) :
    (art5GoodFaithPrinciple.expected f = .established ↔
      f.isInsuranceActivityParty = .established ∧
      f.exercisesRightsOrPerformsDuties = .established ∧
      f.followsGoodFaith = .established) ∧
    (art5GoodFaithPrinciple.expected f = .negated ↔
      f.isInsuranceActivityParty = .negated ∨
      f.exercisesRightsOrPerformsDuties = .negated ∨
      f.followsGoodFaith = .negated) := by
  simp [art5GoodFaithPrinciple, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-- 第6条：保险业务专营许可与非许可主体禁止经营。 -/
@[legal_model] structure Art6Facts where
  isLawfullyEstablishedInsuranceCompany : FactStatus
  isOtherStatutoryInsuranceOrg : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art6Outcome where
  permittedToOperateInsurance : FactStatus
  prohibitedFromOperatingInsurance : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6ExclusiveOperation : LegalModel (Art6Facts → Art6Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 6) "1"
      "保险业务由依照本法设立的保险公司以及法律、行政法规规定的其他保险组织经营，其他单位和个人不得经营保险业务。")
    "仅依法设立的保险公司或法律、行政法规规定的其他保险组织得以经营保险业务；其他单位和个人一律禁止经营。"
    "非法经营商业保险业务的行政取缔与罚则由第158条规定。"
    (fun f =>
      let qualified := f.isLawfullyEstablishedInsuranceCompany.or f.isOtherStatutoryInsuranceOrg
      ⟨qualified, qualified.not⟩)
    (externalFacts := ["主体是否系依照本法设立的保险公司或法定其他保险组织"])

theorem art6_exclusive_operation_full_spec (f : Art6Facts) :
    ((art6ExclusiveOperation.expected f).permittedToOperateInsurance = .established ↔
      f.isLawfullyEstablishedInsuranceCompany = .established ∨
      f.isOtherStatutoryInsuranceOrg = .established) ∧
    ((art6ExclusiveOperation.expected f).permittedToOperateInsurance = .negated ↔
      f.isLawfullyEstablishedInsuranceCompany = .negated ∧
      f.isOtherStatutoryInsuranceOrg = .negated) ∧
    ((art6ExclusiveOperation.expected f).prohibitedFromOperatingInsurance = .established ↔
      f.isLawfullyEstablishedInsuranceCompany = .negated ∧
      f.isOtherStatutoryInsuranceOrg = .negated) ∧
    ((art6ExclusiveOperation.expected f).prohibitedFromOperatingInsurance = .negated ↔
      f.isLawfullyEstablishedInsuranceCompany = .established ∨
      f.isOtherStatutoryInsuranceOrg = .established) := by
  simp [art6ExclusiveOperation, LegalModel.literal, fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第7条：境内法人及其他组织办理境内保险须向境内保险公司投保。 -/
@[legal_model] structure Art7Facts where
  isDomesticLegalPersonOrOtherOrg : FactStatus
  needsDomesticInsurance : FactStatus
  insuresWithDomesticCompany : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art7Outcome where
  domesticPlacementRequired : FactStatus
  compliantPlacement : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art7DomesticInsurerMandate : LegalModel (Art7Facts → Art7Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 7) "1"
      "在中华人民共和国境内的法人和其他组织需要办理境内保险的，应当向中华人民共和国境内的保险公司投保。")
    "境内法人和其他组织办理境内保险时负有向境内保险公司投保的义务；自然人及境外保险不在本条直接强制范围。"
    "本条不限制自然人或境外标的，亦不判断涉外再保险安排。"
    (fun f =>
      let req := f.isDomesticLegalPersonOrOtherOrg.and f.needsDomesticInsurance
      ⟨req, req.and f.insuresWithDomesticCompany⟩)
    (externalFacts := ["投保主体是否为境内法人或其他组织、是否办理境内保险及承保人是否位于境内"])

theorem art7_domestic_insurer_full_spec (f : Art7Facts) :
    ((art7DomesticInsurerMandate.expected f).domesticPlacementRequired = .established ↔
      f.isDomesticLegalPersonOrOtherOrg = .established ∧ f.needsDomesticInsurance = .established) ∧
    ((art7DomesticInsurerMandate.expected f).domesticPlacementRequired = .negated ↔
      f.isDomesticLegalPersonOrOtherOrg = .negated ∨ f.needsDomesticInsurance = .negated) ∧
    ((art7DomesticInsurerMandate.expected f).compliantPlacement = .established ↔
      f.isDomesticLegalPersonOrOtherOrg = .established ∧
      f.needsDomesticInsurance = .established ∧
      f.insuresWithDomesticCompany = .established) ∧
    ((art7DomesticInsurerMandate.expected f).compliantPlacement = .negated ↔
      f.isDomesticLegalPersonOrOtherOrg = .negated ∨
      f.needsDomesticInsurance = .negated ∨
      f.insuresWithDomesticCompany = .negated) := by
  simp [art7DomesticInsurerMandate, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, and_assoc, or_assoc]

/-- 第8条：金融分业经营、分业管理与分别设立及国家另有规定但书。 -/
@[legal_model] structure Art8Facts where
  separateOperationAndManagement : FactStatus
  separatelyEstablishedFromBankSecuritiesTrust : FactStatus
  stateOtherwiseProvides : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art8SectorSeparation : LegalModel (Art8Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 8) "1"
      "保险业和银行业、证券业、信托业实行分业经营、分业管理，保险公司与银行、证券、信托业务机构分别设立。国家另有规定的除外。")
    "保险公司须与银行、证券、信托业务实行分业经营、分业管理并分别设立，但国家另有规定的除外。"
    "国家另有规定之综合经营试点或监管体制调整须以外部权威规范核定。"
    (fun f =>
      f.stateOtherwiseProvides.or
        (f.separateOperationAndManagement.and f.separatelyEstablishedFromBankSecuritiesTrust))
    (externalFacts := ["是否实行分业经营管理、是否分别设立以及国家是否另有规定"])

theorem art8_sector_separation_full_spec (f : Art8Facts) :
    (art8SectorSeparation.expected f = .established ↔
      f.stateOtherwiseProvides = .established ∨
      (f.separateOperationAndManagement = .established ∧
       f.separatelyEstablishedFromBankSecuritiesTrust = .established)) ∧
    (art8SectorSeparation.expected f = .negated ↔
      f.stateOtherwiseProvides = .negated ∧
      (f.separateOperationAndManagement = .negated ∨
       f.separatelyEstablishedFromBankSecuritiesTrust = .negated)) := by
  simp [art8SectorSeparation, LegalModel.literal, fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_and_eq_established_iff, fs_and_eq_negated_iff]

/-- 第9条：国务院保险监督管理机构及其派出机构授权监管职权。 -/
@[legal_model] structure Art9Facts where
  isStateCouncilInsuranceRegulator : FactStatus
  isDispatchedAgencyOfRegulator : FactStatus
  withinRegulatorAuthorization : FactStatus
  actsAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art9RegulatoryAuthority : LegalModel (Art9Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 9) "1"
      "国务院保险监督管理机构依法对保险业实施监督管理。")
    "国务院保险监督管理机构依法监管保险业；其设立的派出机构须在授权范围内依法履职。"
    "机构改革后国务院保险监督管理机构职能承继依现行有效国务院机构改革方案核定。"
    (fun f =>
      let directTrack := f.isStateCouncilInsuranceRegulator.and f.actsAccordingToLaw
      let dispatchedTrack :=
        fsAnd3 f.isDispatchedAgencyOfRegulator f.withinRegulatorAuthorization f.actsAccordingToLaw
      directTrack.or dispatchedTrack)
    (supporting := [.related
      (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 9) "2"
        "国务院保险监督管理机构根据履行职责的需要设立派出机构。派出机构按照国务院保险监督管理机构的授权履行监督管理职责。")
      "第9条第2款规定派出机构设立与授权履职界限"])
    (externalFacts := ["监管主体身份、授权范围与依法履职事实"])

theorem art9_regulatory_authority_full_spec (f : Art9Facts) :
    (art9RegulatoryAuthority.expected f = .established ↔
      (f.isStateCouncilInsuranceRegulator = .established ∧ f.actsAccordingToLaw = .established) ∨
      (f.isDispatchedAgencyOfRegulator = .established ∧
       f.withinRegulatorAuthorization = .established ∧
       f.actsAccordingToLaw = .established)) ∧
    (art9RegulatoryAuthority.expected f = .negated ↔
      (f.isStateCouncilInsuranceRegulator = .negated ∨ f.actsAccordingToLaw = .negated) ∧
      (f.isDispatchedAgencyOfRegulator = .negated ∨
       f.withinRegulatorAuthorization = .negated ∨
       f.actsAccordingToLaw = .negated)) := by
  simp [art9RegulatoryAuthority, LegalModel.literal, fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_and_eq_established_iff, fs_and_eq_negated_iff, fsAnd3_est, fsAnd3_neg]

/-! ## 第二章 保险合同 · 第一节 一般规定（第10至21条） -/

/-- 第10条：保险合同及投保人、保险人三重界定。 -/
@[legal_model] structure Art10Facts where
  agreementBetweenPolicyholderAndInsurer : FactStatus
  agreesOnInsuranceRightsAndDuties : FactStatus
  partyHasContractualPremiumDuty : FactStatus
  counterpartyIsInsuranceCompany : FactStatus
  counterpartyHasIndemnityOrPayoutDuty : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art10Outcome where
  validContractDefinition : FactStatus
  qualifiesAsPolicyholder : FactStatus
  qualifiesAsInsurer : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art10ContractAndParties : LegalModel (Art10Facts → Art10Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 10) "1"
      "保险合同是投保人与保险人约定保险权利义务关系的协议。")
    "第10条第1至3款分别界定保险合同、负有支付保费义务的投保人以及承担赔偿或给付保险金责任的保险公司（保险人）。"
    "保险公司以外的其他法定保险组织准用情形由第181条规定。"
    (fun f =>
      let contractDef :=
        f.agreementBetweenPolicyholderAndInsurer.and f.agreesOnInsuranceRightsAndDuties
      ⟨contractDef,
       contractDef.and f.partyHasContractualPremiumDuty,
       fsAnd3 contractDef f.counterpartyIsInsuranceCompany f.counterpartyHasIndemnityOrPayoutDuty⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 10) "2"
        "投保人是指与保险人订立保险合同，并按照合同约定负有支付保险费义务的人。")
        "第10条第2款界定投保人",
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 10) "3"
        "保险人是指与投保人订立保险合同，并按照合同约定承担赔偿或者给付保险金责任的保险公司。")
        "第10条第3款界定保险人"
    ])
    (externalFacts := ["协议达成、权利义务约定、保费义务主体及保险公司承保责任"])

theorem art10_contract_and_parties_full_spec (f : Art10Facts) :
    ((art10ContractAndParties.expected f).validContractDefinition = .established ↔
      f.agreementBetweenPolicyholderAndInsurer = .established ∧
      f.agreesOnInsuranceRightsAndDuties = .established) ∧
    ((art10ContractAndParties.expected f).validContractDefinition = .negated ↔
      f.agreementBetweenPolicyholderAndInsurer = .negated ∨
      f.agreesOnInsuranceRightsAndDuties = .negated) ∧
    ((art10ContractAndParties.expected f).qualifiesAsPolicyholder = .established ↔
      f.agreementBetweenPolicyholderAndInsurer = .established ∧
      f.agreesOnInsuranceRightsAndDuties = .established ∧
      f.partyHasContractualPremiumDuty = .established) ∧
    ((art10ContractAndParties.expected f).qualifiesAsPolicyholder = .negated ↔
      f.agreementBetweenPolicyholderAndInsurer = .negated ∨
      f.agreesOnInsuranceRightsAndDuties = .negated ∨
      f.partyHasContractualPremiumDuty = .negated) ∧
    ((art10ContractAndParties.expected f).qualifiesAsInsurer = .established ↔
      f.agreementBetweenPolicyholderAndInsurer = .established ∧
      f.agreesOnInsuranceRightsAndDuties = .established ∧
      f.counterpartyIsInsuranceCompany = .established ∧
      f.counterpartyHasIndemnityOrPayoutDuty = .established) ∧
    ((art10ContractAndParties.expected f).qualifiesAsInsurer = .negated ↔
      f.agreementBetweenPolicyholderAndInsurer = .negated ∨
      f.agreesOnInsuranceRightsAndDuties = .negated ∨
      f.counterpartyIsInsuranceCompany = .negated ∨
      f.counterpartyHasIndemnityOrPayoutDuty = .negated) := by
  simp [art10ContractAndParties, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fsAnd3_est, fsAnd3_neg, and_assoc, or_assoc]

/-- 第11条：订立保险合同协商一致、公平原则与自愿原则（除法定强制保险外）。 -/
@[legal_model] structure Art11Facts where
  consensusReached : FactStatus
  followsFairnessPrinciple : FactStatus
  statutorilyCompulsory : FactStatus
  voluntarilyConcluded : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11FairnessAndVoluntariness : LegalModel (Art11Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 11) "1"
      "订立保险合同，应当协商一致，遵循公平原则确定各方的权利和义务。")
    "订立保险合同须协商一致并遵循公平原则；除法律、行政法规规定必须保险（强制保险）外，均应自愿订立。"
    "强制保险的特别规定由第184条第2款衔接《机动车交通事故责任强制保险条例》等。"
    (fun f =>
      fsAnd3 f.consensusReached f.followsFairnessPrinciple
        (f.statutorilyCompulsory.or f.voluntarilyConcluded))
    (supporting := [.related
      (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 11) "2"
        "除法律、行政法规规定必须保险的外，保险合同自愿订立。")
      "第11条第2款规定自愿原则与法定强制保险例外"])
    (externalFacts := ["是否协商一致、遵循公平原则、属于法定强制保险或自愿订立"])

theorem art11_fairness_voluntariness_full_spec (f : Art11Facts) :
    (art11FairnessAndVoluntariness.expected f = .established ↔
      f.consensusReached = .established ∧
      f.followsFairnessPrinciple = .established ∧
      (f.statutorilyCompulsory = .established ∨ f.voluntarilyConcluded = .established)) ∧
    (art11FairnessAndVoluntariness.expected f = .negated ↔
      f.consensusReached = .negated ∨
      f.followsFairnessPrinciple = .negated ∨
      (f.statutorilyCompulsory = .negated ∧ f.voluntarilyConcluded = .negated)) := by
  simp [art11FairnessAndVoluntariness, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    fs_or_eq_established_iff, fs_or_eq_negated_iff]

/-- 第12条：保险类别（人身保险 vs 财产保险），体现保险利益主体与判断时点的法定不对称。 -/
@[legal_model, legal_non_action] inductive Art12InsuranceKind where
  | personal
  | property
  deriving DecidableEq, Repr

@[legal_model] def art12InsuranceKinds : LegalModel (List Art12InsuranceKind) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 12) "3"
      "人身保险是以人的寿命和身体为保险标的的保险。")
    "本法第12条第3、4款将商业保险标的划分为人身保险与财产保险两大类。"
    "第12条第1、2款对两类保险的保险利益主体与时点作出不同规定。"
    [.personal, .property]
    (supporting := [.related
      (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 12) "4"
        "财产保险是以财产及其有关利益为保险标的的保险。")
      "第12条第4款界定财产保险"])

@[legal_model] def art12InsuranceKindsMap : EnumerationMapping art12InsuranceKinds :=
  art12InsuranceKinds.mapAtoms [("人身保险", .personal), ("财产保险", .property)]

/-- 第12条：人身保险订立时投保人保险利益 vs 财产保险事故发生时被保险人保险利益。 -/
@[legal_model] structure Art12Facts where
  kind : Art12InsuranceKind
  policyholderInterestAtFormation : FactStatus
  insuredInterestAtAccident : FactStatus
  legallyRecognizedInterest : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art12InsurableInterest : LegalModel (Art12Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 12) "1"
      "人身保险的投保人在保险合同订立时，对被保险人应当具有保险利益。")
    "人身保险要求投保人在合同订立时具有法律上承认的保险利益；财产保险要求被保险人在保险事故发生时对保险标的具有法律上承认的保险利益。"
    "人身保险无保险利益致合同无效的具体情形见第31条（在途另案），财产保险无保险利益不得请求赔偿见第48条。"
    (fun f =>
      match f.kind with
      | .personal => f.policyholderInterestAtFormation.and f.legallyRecognizedInterest
      | .property => f.insuredInterestAtAccident.and f.legallyRecognizedInterest)
    (supporting := [
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 12) "2"
        "财产保险的被保险人在保险事故发生时，对保险标的应当具有保险利益。")
        "第12条第2款规定财产保险利益主体与出险时点",
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 12) "5"
        "被保险人是指其财产或者人身受保险合同保障，享有保险金请求权的人。投保人可以为被保险人。")
        "第12条第5款界定被保险人",
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 12) "6"
        "保险利益是指投保人或者被保险人对保险标的具有的法律上承认的利益。")
        "第12条第6款界定保险利益"
    ])
    (externalFacts := ["保险类别、订立时投保人利益、出险时被保险人利益及是否属法律上承认的利益"])

theorem art12_insurable_interest_full_spec (f : Art12Facts) :
    (art12InsurableInterest.expected f = .established ↔
      f.legallyRecognizedInterest = .established ∧
      ((f.kind = .personal ∧ f.policyholderInterestAtFormation = .established) ∨
       (f.kind = .property ∧ f.insuredInterestAtAccident = .established))) ∧
    (art12InsurableInterest.expected f = .negated ↔
      f.legallyRecognizedInterest = .negated ∨
      (f.kind = .personal ∧ f.policyholderInterestAtFormation = .negated) ∨
      (f.kind = .property ∧ f.insuredInterestAtAccident = .negated)) := by
  cases hk : f.kind <;>
    simp [art12InsurableInterest, LegalModel.literal, hk, fs_and_eq_established_iff,
      fs_and_eq_negated_iff, and_comm, or_comm]

/-- 第13条：保险合同成立、及时签发保单凭证以及依法成立即生效（除附条件/附期限外）。 -/
@[legal_model] structure Art13Facts where
  policyholderProposed : FactStatus
  insurerAgreedToUnderwrite : FactStatus
  lawfullyFormed : FactStatus
  hasConditionOrTermOnEffectiveness : FactStatus
  agreedConditionOrTermSatisfied : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art13Outcome where
  contractFormed : FactStatus
  timelyPolicyIssuanceRequired : FactStatus
  contractEffective : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art13FormationAndEffectiveness : LegalModel (Art13Facts → Art13Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 13) "1"
      "投保人提出保险要求，经保险人同意承保，保险合同成立。保险人应当及时向投保人签发保险单或者其他保险凭证。")
    "投保人提出要约且保险人同意承保时合同成立并触发及时签发保单义务；依法成立的合同自成立时生效，附条件或附期限的须所附条件或期限成就。"
    "书面形式与其他保险凭证的内容记载由第13条第2款及第18条规范。"
    (fun f =>
      let formed := f.policyholderProposed.and f.insurerAgreedToUnderwrite
      let effective :=
        fsAnd3 formed f.lawfullyFormed
          (f.hasConditionOrTermOnEffectiveness.not.or f.agreedConditionOrTermSatisfied)
      ⟨formed, formed, effective⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 13) "2"
        "保险单或者其他保险凭证应当载明当事人双方约定的合同内容。当事人也可以约定采用其他书面形式载明合同内容。")
        "第13条第2款规定保险单或其他书面形式载明内容",
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 13) "3"
        "依法成立的保险合同，自成立时生效。投保人和保险人可以对合同的效力约定附条件或者附期限。")
        "第13条第3款规定成立即生效及附条件/附期限例外"
    ])
    (externalFacts := ["投保要约、承保同意、合法成立及所附生效条件或期限是否成就"])

theorem art13_formation_effectiveness_full_spec (f : Art13Facts) :
    ((art13FormationAndEffectiveness.expected f).contractFormed = .established ↔
      f.policyholderProposed = .established ∧ f.insurerAgreedToUnderwrite = .established) ∧
    ((art13FormationAndEffectiveness.expected f).contractFormed = .negated ↔
      f.policyholderProposed = .negated ∨ f.insurerAgreedToUnderwrite = .negated) ∧
    ((art13FormationAndEffectiveness.expected f).timelyPolicyIssuanceRequired = .established ↔
      f.policyholderProposed = .established ∧ f.insurerAgreedToUnderwrite = .established) ∧
    ((art13FormationAndEffectiveness.expected f).timelyPolicyIssuanceRequired = .negated ↔
      f.policyholderProposed = .negated ∨ f.insurerAgreedToUnderwrite = .negated) ∧
    ((art13FormationAndEffectiveness.expected f).contractEffective = .established ↔
      f.policyholderProposed = .established ∧
      f.insurerAgreedToUnderwrite = .established ∧
      f.lawfullyFormed = .established ∧
      (f.hasConditionOrTermOnEffectiveness = .negated ∨
       f.agreedConditionOrTermSatisfied = .established)) ∧
    ((art13FormationAndEffectiveness.expected f).contractEffective = .negated ↔
      f.policyholderProposed = .negated ∨
      f.insurerAgreedToUnderwrite = .negated ∨
      f.lawfullyFormed = .negated ∨
      (f.hasConditionOrTermOnEffectiveness = .established ∧
       f.agreedConditionOrTermSatisfied = .negated)) := by
  simp [art13FormationAndEffectiveness, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fsAnd3_est, fsAnd3_neg, fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff, and_assoc, or_assoc]

/-- 第14条：合同成立后的保费交付与按约定时间起算保险责任。 -/
@[legal_model] structure Art14Facts where
  contractFormed : FactStatus
  premiumPaidAsAgreed : FactStatus
  agreedLiabilityStartDate : Ymd
  checkDate : Ymd
  deriving DecidableEq, Repr

@[legal_model] structure Art14Outcome where
  premiumObligationPerformed : FactStatus
  insurerLiabilityCommenced : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art14PremiumAndLiabilityStart : LegalModel (Art14Facts → Art14Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 14) "1"
      "保险合同成立后，投保人按照约定交付保险费，保险人按照约定的时间开始承担保险责任。")
    "合同成立后，投保人按约交付保费，保险人自约定的保险责任开始日（含当日）起承担保险责任；日期无效保持未定。"
    "若合同将交付保费约定为附条件生效，另依第13条第3款判断效力。"
    (fun f =>
      ⟨f.contractFormed.and f.premiumPaidAsAgreed,
       f.contractFormed.and (ymdLeStatus f.agreedLiabilityStartDate f.checkDate)⟩)
    (externalFacts := ["合同成立、按约交付保费及约定的责任起算公历日与核查日"])

theorem art14_premium_liability_start_full_spec (f : Art14Facts) :
    ((art14PremiumAndLiabilityStart.expected f).premiumObligationPerformed = .established ↔
      f.contractFormed = .established ∧ f.premiumPaidAsAgreed = .established) ∧
    ((art14PremiumAndLiabilityStart.expected f).premiumObligationPerformed = .negated ↔
      f.contractFormed = .negated ∨ f.premiumPaidAsAgreed = .negated) ∧
    ((art14PremiumAndLiabilityStart.expected f).insurerLiabilityCommenced = .established ↔
      f.contractFormed = .established ∧
      f.agreedLiabilityStartDate.valid = true ∧
      f.checkDate.valid = true ∧
      f.agreedLiabilityStartDate.toOrdinal ≤ f.checkDate.toOrdinal) ∧
    ((art14PremiumAndLiabilityStart.expected f).insurerLiabilityCommenced = .negated ↔
      f.contractFormed = .negated ∨
      (f.agreedLiabilityStartDate.valid = true ∧
       f.checkDate.valid = true ∧
       f.checkDate.toOrdinal < f.agreedLiabilityStartDate.toOrdinal)) := by
  simp [art14PremiumAndLiabilityStart, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, ymdLeStatus_est, ymdLeStatus_neg]

/-- 第15条：合同成立后投保人原则任意解除权与保险人原则不得解除。 -/
@[legal_model] structure Art15Facts where
  contractFormed : FactStatus
  statutoryExceptionApplies : FactStatus
  contractualExceptionApplies : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art15Outcome where
  policyholderDefaultRescissionRight : FactStatus
  insurerDefaultRescissionBarred : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art15AsymmetricRescission : LegalModel (Art15Facts → Art15Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 15) "1"
      "除本法另有规定或者保险合同另有约定外，保险合同成立后，投保人可以解除合同，保险人不得解除合同。")
    "除非本法另有规定（如第16、32、37、50、51、52、58条）或合同另有约定，合同成立后投保人享有解除权而保险人不得解除。"
    "本条仅刻画无例外情形下的默认解除权不对称；存在法定或约定例外时转由相应专条判定。"
    (fun f =>
      let noException := (f.statutoryExceptionApplies.or f.contractualExceptionApplies).not
      let defaultRule := f.contractFormed.and noException
      ⟨defaultRule, defaultRule⟩)
    (externalFacts := ["合同是否成立及是否存在本法另有规定或合同另有约定"])

theorem art15_asymmetric_rescission_full_spec (f : Art15Facts) :
    ((art15AsymmetricRescission.expected f).policyholderDefaultRescissionRight = .established ↔
      f.contractFormed = .established ∧
      f.statutoryExceptionApplies = .negated ∧
      f.contractualExceptionApplies = .negated) ∧
    ((art15AsymmetricRescission.expected f).policyholderDefaultRescissionRight = .negated ↔
      f.contractFormed = .negated ∨
      f.statutoryExceptionApplies = .established ∨
      f.contractualExceptionApplies = .established) ∧
    ((art15AsymmetricRescission.expected f).insurerDefaultRescissionBarred = .established ↔
      f.contractFormed = .established ∧
      f.statutoryExceptionApplies = .negated ∧
      f.contractualExceptionApplies = .negated) ∧
    ((art15AsymmetricRescission.expected f).insurerDefaultRescissionBarred = .negated ↔
      f.contractFormed = .negated ∨
      f.statutoryExceptionApplies = .established ∨
      f.contractualExceptionApplies = .established) := by
  simp [art15AsymmetricRescission, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff,
    fs_or_eq_established_iff, fs_or_eq_negated_iff]

/-! ### 第16条：如实告知义务、30日除斥期、2年不可抗辩期及“期内出险期满后主张解除”双候选解释分歧 -/

/-- 第16条：如实告知义务违约形态（故意 vs 重大过失 vs 无违约/一般过失）。 -/
@[legal_model, legal_non_action] inductive Art16BreachFault where
  | intentional
  | grossNegligence
  | noneOrOrdinary
  deriving DecidableEq, Repr

@[legal_model] def art16BreachFaults : LegalModel (List Art16BreachFault) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 16) "2"
      "投保人故意或者因重大过失未履行前款规定的如实告知义务，足以影响保险人决定是否同意承保或者提高保险费率的，保险人有权解除合同。")
    "第16条第2、4、5款按主观过错将未履行如实告知义务区分为故意与重大过失两类可解除情形，未达重大过失者不触发解除权。"
    "一般过失或已如实告知归入不触发第16条第2款解除权之第三分支。"
    [.intentional, .grossNegligence, .noneOrOrdinary]
    (supporting := [
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 16) "4"
        "投保人故意不履行如实告知义务的，保险人对于合同解除前发生的保险事故，不承担赔偿或者给付保险金的责任，并不退还保险费。")
        "第16条第4款故意不告知之免责与不退费",
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 16) "5"
        "投保人因重大过失未履行如实告知义务，对保险事故的发生有严重影响的，保险人对于合同解除前发生的保险事故，不承担赔偿或者给付保险金的责任，但应当退还保险费。")
        "第16条第5款重大过失之严重影响免责与退费"
    ])

@[legal_model] def art16BreachFaultsMap : EnumerationMapping art16BreachFaults :=
  art16BreachFaults.mapAtoms
    [("故意", .intentional), ("重大过失", .grossNegligence), ("如实告知义务", .noneOrOrdinary)]

/-- 第16条：如实告知与不可抗辩期完整事实（全部期限采用精确公历 `Ymd`）。 -/
@[legal_model] structure Art16Facts where
  insurerInquired : FactStatus
  fault : Art16BreachFault
  materialToUnderwritingOrRate : FactStatus
  insurerKnewAtFormation : FactStatus
  contractFormationDate : Ymd
  insurerKnowledgeDate : Ymd
  rescissionExerciseDate : Ymd
  accidentDate : Ymd
  seriousImpactOnAccident : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art16Outcome where
  thirtyDayBarExpired : FactStatus
  twoYearIncontestableReached : FactStatus
  insurerCanRescindLiteral : FactStatus
  accidentPreRescission : FactStatus
  faultExemptionConditionMet : FactStatus
  insurerExemptPreRescissionAccident : FactStatus
  mustRefundPremiumOnPreRescissionExemption : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art16DisclosureAndIncontestability : LegalModel (Art16Facts → Art16Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 16) "3"
      "前款规定的合同解除权，自保险人知道有解除事由之日起，超过三十日不行使而消灭。自合同成立之日起超过二年的，保险人不得解除合同；发生保险事故的，保险人应当承担赔偿或者给付保险金的责任。")
    "第16条确立询问告知原则、30日除斥期、精确公历2年不可抗辩期、订立时已知阻却解除，并严格区分过错要件与最终免责/退费：须先满足法定解除权（且无30日/2年除斥与订立已知阻却）并属于合同成立后、解除前发生的保险事故，始依故意（免责且不退费）或重大过失且对事故发生有严重影响（免责并退费）触发第4、5款后果。"
    "对“合同成立后二年内出险、但保险人在二年届满后主张解除”的解释分歧，另由双候选未核验模型并列呈现；若保险事故发生于成立满二年之后，两项候选均不允许解除，主模型亦不触发免责与随附退费。日粒度下以 `contractFormationDate ≤ accidentDate ≤ rescissionExerciseDate` 刻画“合同解除前发生的保险事故”。"
    (fun f =>
      let qualifiedFault : FactStatus :=
        match f.fault with
        | .intentional => .established
        | .grossNegligence => .established
        | .noneOrOrdinary => .negated
      let thirtyExpired := afterDaysStatus f.insurerKnowledgeDate f.rescissionExerciseDate 30
      let twoYearPassed := afterYearsStatus f.contractFormationDate f.rescissionExerciseDate 2
      let canRescind :=
        fsAnd6 f.insurerInquired qualifiedFault f.materialToUnderwritingOrRate
          f.insurerKnewAtFormation.not thirtyExpired.not twoYearPassed.not
      let accidentPreRescission :=
        (ymdLeStatus f.contractFormationDate f.accidentDate).and
          (ymdLeStatus f.accidentDate f.rescissionExerciseDate)
      let faultExemptionCond : FactStatus :=
        match f.fault with
        | .intentional => .established
        | .grossNegligence => f.seriousImpactOnAccident
        | .noneOrOrdinary => .negated
      let exemptPreRescission : FactStatus :=
        fsAnd3 canRescind accidentPreRescission faultExemptionCond
      let refundPremium : FactStatus :=
        match f.fault with
        | .intentional => .negated
        | .grossNegligence =>
          fsAnd3 canRescind accidentPreRescission f.seriousImpactOnAccident
        | .noneOrOrdinary => .negated
      ⟨thirtyExpired, twoYearPassed, canRescind, accidentPreRescission,
       faultExemptionCond, exemptPreRescission, refundPremium⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 16) "1"
        "订立保险合同，保险人就保险标的或者被保险人的有关情况提出询问的，投保人应当如实告知。")
        "第16条第1款确立询问告知义务",
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 16) "6"
        "保险人在合同订立时已经知道投保人未如实告知的情况的，保险人不得解除合同；发生保险事故的，保险人应当承担赔偿或者给付保险金的责任。")
        "第16条第6款规定保险人订立时已知不得解除",
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 16) "7"
        "保险事故是指保险合同约定的保险责任范围内的事故。")
        "第16条第7款界定保险事故"
    ])
    (externalFacts := ["保险人是否提出询问、投保人过错形态、是否足以影响承保费率、订立时是否已知、成立日、知情日、解除主张日、保险事故发生日及重大过失对事故是否有严重影响"])

theorem art16_disclosure_full_spec (f : Art16Facts) :
    ((art16DisclosureAndIncontestability.expected f).thirtyDayBarExpired = .established ↔
      f.insurerKnowledgeDate.valid = true ∧ f.rescissionExerciseDate.valid = true ∧
      f.insurerKnowledgeDate.toOrdinal + 30 < f.rescissionExerciseDate.toOrdinal) ∧
    ((art16DisclosureAndIncontestability.expected f).thirtyDayBarExpired = .negated ↔
      f.insurerKnowledgeDate.valid = true ∧ f.rescissionExerciseDate.valid = true ∧
      f.rescissionExerciseDate.toOrdinal ≤ f.insurerKnowledgeDate.toOrdinal + 30) ∧
    ((art16DisclosureAndIncontestability.expected f).twoYearIncontestableReached = .established ↔
      ∃ endDate, f.contractFormationDate.addYearsClamped? 2 = some endDate ∧
        f.rescissionExerciseDate.valid = true ∧
        endDate.toOrdinal < f.rescissionExerciseDate.toOrdinal) ∧
    ((art16DisclosureAndIncontestability.expected f).twoYearIncontestableReached = .negated ↔
      ∃ endDate, f.contractFormationDate.addYearsClamped? 2 = some endDate ∧
        f.rescissionExerciseDate.valid = true ∧
        f.rescissionExerciseDate.toOrdinal ≤ endDate.toOrdinal) ∧
    ((art16DisclosureAndIncontestability.expected f).insurerCanRescindLiteral = .established ↔
      f.insurerInquired = .established ∧
      (f.fault = .intentional ∨ f.fault = .grossNegligence) ∧
      f.materialToUnderwritingOrRate = .established ∧
      f.insurerKnewAtFormation = .negated ∧
      (f.insurerKnowledgeDate.valid = true ∧ f.rescissionExerciseDate.valid = true ∧
        f.rescissionExerciseDate.toOrdinal ≤ f.insurerKnowledgeDate.toOrdinal + 30) ∧
      (∃ endDate, f.contractFormationDate.addYearsClamped? 2 = some endDate ∧
        f.rescissionExerciseDate.valid = true ∧
        f.rescissionExerciseDate.toOrdinal ≤ endDate.toOrdinal)) ∧
    ((art16DisclosureAndIncontestability.expected f).insurerCanRescindLiteral = .negated ↔
      f.insurerInquired = .negated ∨
      f.fault = .noneOrOrdinary ∨
      f.materialToUnderwritingOrRate = .negated ∨
      f.insurerKnewAtFormation = .established ∨
      (f.insurerKnowledgeDate.valid = true ∧ f.rescissionExerciseDate.valid = true ∧
        f.insurerKnowledgeDate.toOrdinal + 30 < f.rescissionExerciseDate.toOrdinal) ∨
      (∃ endDate, f.contractFormationDate.addYearsClamped? 2 = some endDate ∧
        f.rescissionExerciseDate.valid = true ∧
        endDate.toOrdinal < f.rescissionExerciseDate.toOrdinal)) ∧
    ((art16DisclosureAndIncontestability.expected f).accidentPreRescission = .established ↔
      f.contractFormationDate.valid = true ∧ f.accidentDate.valid = true ∧
      f.contractFormationDate.toOrdinal ≤ f.accidentDate.toOrdinal ∧
      f.rescissionExerciseDate.valid = true ∧
      f.accidentDate.toOrdinal ≤ f.rescissionExerciseDate.toOrdinal) ∧
    ((art16DisclosureAndIncontestability.expected f).accidentPreRescission = .negated ↔
      (f.contractFormationDate.valid = true ∧ f.accidentDate.valid = true ∧
        f.accidentDate.toOrdinal < f.contractFormationDate.toOrdinal) ∨
      (f.accidentDate.valid = true ∧ f.rescissionExerciseDate.valid = true ∧
        f.rescissionExerciseDate.toOrdinal < f.accidentDate.toOrdinal)) ∧
    ((art16DisclosureAndIncontestability.expected f).faultExemptionConditionMet = .established ↔
      f.fault = .intentional ∨
      (f.fault = .grossNegligence ∧ f.seriousImpactOnAccident = .established)) ∧
    ((art16DisclosureAndIncontestability.expected f).faultExemptionConditionMet = .negated ↔
      f.fault = .noneOrOrdinary ∨
      (f.fault = .grossNegligence ∧ f.seriousImpactOnAccident = .negated)) ∧
    ((art16DisclosureAndIncontestability.expected f).insurerExemptPreRescissionAccident = .established ↔
      (art16DisclosureAndIncontestability.expected f).insurerCanRescindLiteral = .established ∧
      (art16DisclosureAndIncontestability.expected f).accidentPreRescission = .established ∧
      (art16DisclosureAndIncontestability.expected f).faultExemptionConditionMet = .established) ∧
    ((art16DisclosureAndIncontestability.expected f).insurerExemptPreRescissionAccident = .negated ↔
      (art16DisclosureAndIncontestability.expected f).insurerCanRescindLiteral = .negated ∨
      (art16DisclosureAndIncontestability.expected f).accidentPreRescission = .negated ∨
      (art16DisclosureAndIncontestability.expected f).faultExemptionConditionMet = .negated) ∧
    ((art16DisclosureAndIncontestability.expected f).mustRefundPremiumOnPreRescissionExemption = .established ↔
      f.fault = .grossNegligence ∧
      (art16DisclosureAndIncontestability.expected f).insurerCanRescindLiteral = .established ∧
      (art16DisclosureAndIncontestability.expected f).accidentPreRescission = .established ∧
      f.seriousImpactOnAccident = .established) ∧
    ((art16DisclosureAndIncontestability.expected f).mustRefundPremiumOnPreRescissionExemption = .negated ↔
      f.fault = .intentional ∨ f.fault = .noneOrOrdinary ∨
      (f.fault = .grossNegligence ∧
        ((art16DisclosureAndIncontestability.expected f).insurerCanRescindLiteral = .negated ∨
         (art16DisclosureAndIncontestability.expected f).accidentPreRescission = .negated ∨
         f.seriousImpactOnAccident = .negated))) := by
  cases hf : f.fault <;>
    (simp [art16DisclosureAndIncontestability, LegalModel.literal, hf, fsAnd6_est, fsAnd6_neg,
      fsAnd3_est, fsAnd3_neg, fs_and_eq_established_iff, fs_and_eq_negated_iff,
      fs_not_eq_established_iff, fs_not_eq_negated_iff, afterDaysStatus_est, afterDaysStatus_neg,
      afterYearsStatus_est, afterYearsStatus_neg, ymdLeStatus_est, ymdLeStatus_neg, and_assoc];
     try (intros; assumption))

/-- 第16条第3款“二年内出险、二年后解除”双候选未核验评估结果。 -/
@[legal_model] structure Art16TwoYearDualOutcome where
  strictLiteralBar : FactStatus
  accidentWithinTwoYearsException : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art16TwoYearDualEval : LegalModel (Art16Facts → Art16TwoYearDualOutcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 16) "3"
      "前款规定的合同解除权，自保险人知道有解除事由之日起，超过三十日不行使而消灭。自合同成立之日起超过二年的，保险人不得解除合同；发生保险事故的，保险人应当承担赔偿或者给付保险金的责任。")
    "并列评估第16条第3款二年不可抗辩期之严格文义读法（仅看解除主张日是否超过成立满二年）与防道德风险目的读法（若保险事故发生在合同成立二年内，则不适用二年不可抗辩期阻却，仍可在知道解除事由30日内解除）。"
    "两项候选均保留 `.unverified` 状态，不自动择一，交由法学复核结合司法实务裁断。"
    (methods := [.literal, .purposive, .systematic])
    (fun f =>
      let qualifiedFault : FactStatus :=
        match f.fault with
        | .intentional => .established
        | .grossNegligence => .established
        | .noneOrOrdinary => .negated
      let baseEligible :=
        fsAnd5 f.insurerInquired qualifiedFault f.materialToUnderwritingOrRate
          f.insurerKnewAtFormation.not
          (afterDaysStatus f.insurerKnowledgeDate f.rescissionExerciseDate 30).not
      let twoYearPassed := afterYearsStatus f.contractFormationDate f.rescissionExerciseDate 2
      let accidentWithinTwoYears := withinYearsStatus f.contractFormationDate f.accidentDate 2
      ⟨baseEligible.and twoYearPassed.not,
       baseEligible.and (twoYearPassed.not.or accidentWithinTwoYears)⟩)
    (externalFacts := ["合同成立日、保险事故发生日、保险人知道解除事由日与解除主张日"])

@[legal_model] def art16StrictLiteralCandidate : Interpretation.Candidate Art16Facts where
  id := "cn_03_010_art16_two_year_strict_literal"
  provisionId := "cn_03_010#art16p3"
  methods := [.literal]
  basis :=
    { kind := .statutoryText
      sourceTitle := "中华人民共和国保险法（2015年修正）第十六条第三款"
      effectiveDate := some 20150424
      scopeNote := "按条文字面，只要解除主张日超过合同成立满二年即不得解除合同，无论出险是否在二年内。" }
  status := .unverified
  applies := fun f => f.contractFormationDate.valid = true ∧ f.rescissionExerciseDate.valid = true
  holds := fun f => (art16TwoYearDualEval.expected f).strictLiteralBar = .established

@[legal_model] def art16AccidentWithinTwoYearsCandidate : Interpretation.Candidate Art16Facts where
  id := "cn_03_010_art16_two_year_accident_tolling"
  provisionId := "cn_03_010#art16p3"
  methods := [.purposive, .systematic]
  basis :=
    { kind := .statutoryText
      sourceTitle := "中华人民共和国保险法（2015年修正）第十六条第三款"
      effectiveDate := some 20150424
      scopeNote := "若保险事故发生在合同成立之日起二年内，纵使保险人满二年后始获知并主张解除（仍受知道起30日限制），亦不受二年不可抗辩期阻却。" }
  status := .unverified
  applies := fun f =>
    f.contractFormationDate.valid = true ∧ f.rescissionExerciseDate.valid = true ∧
    f.accidentDate.valid = true
  holds := fun f => (art16TwoYearDualEval.expected f).accidentWithinTwoYearsException = .established

@[legal_model] structure Art16DualCandidatePair where
  strictLiteral : Interpretation.Candidate Art16Facts
  accidentWithinTwoYears : Interpretation.Candidate Art16Facts

@[legal_model] def art16TwoYearCandidates : LegalModel Art16DualCandidatePair :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 16) "3"
      "前款规定的合同解除权，自保险人知道有解除事由之日起，超过三十日不行使而消灭。自合同成立之日起超过二年的，保险人不得解除合同；发生保险事故的，保险人应当承担赔偿或者给付保险金的责任。")
    "将第16条第3款二年不可抗辩期的两项未核验候选解释并列绑定于本法源。"
    "两项候选均保持 `.unverified` 状态，不自动择一。"
    (methods := [.literal, .purposive, .systematic])
    ⟨art16StrictLiteralCandidate, art16AccidentWithinTwoYearsCandidate⟩

/-- 第16条第3款双候选全称精确分歧域定理：对任意有效合同成立日、知情日、解除日与出险日，
精确证出两项候选的成立充要条件及精确分歧充要域（恰好发生在：满足询问、故意或重大过失、实质影响、
订立时不知且在知情起30日内主张解除，同时出险日在合同成立二年内而解除主张日超过成立二年）。 -/
theorem art16_two_year_bar_dual_disagreement_full_spec (f : Art16Facts) (endDate : Ymd)
    (hend : f.contractFormationDate.addYearsClamped? 2 = some endDate)
    (hk : f.insurerKnowledgeDate.valid = true)
    (hr : f.rescissionExerciseDate.valid = true)
    (ha : f.accidentDate.valid = true) :
    (art16TwoYearCandidates.expected.strictLiteral.holds f ↔
      f.insurerInquired = .established ∧
      (f.fault = .intentional ∨ f.fault = .grossNegligence) ∧
      f.materialToUnderwritingOrRate = .established ∧
      f.insurerKnewAtFormation = .negated ∧
      f.rescissionExerciseDate.toOrdinal ≤ f.insurerKnowledgeDate.toOrdinal + 30 ∧
      f.rescissionExerciseDate.toOrdinal ≤ endDate.toOrdinal) ∧
    (art16TwoYearCandidates.expected.accidentWithinTwoYears.holds f ↔
      f.insurerInquired = .established ∧
      (f.fault = .intentional ∨ f.fault = .grossNegligence) ∧
      f.materialToUnderwritingOrRate = .established ∧
      f.insurerKnewAtFormation = .negated ∧
      f.rescissionExerciseDate.toOrdinal ≤ f.insurerKnowledgeDate.toOrdinal + 30 ∧
      (f.rescissionExerciseDate.toOrdinal ≤ endDate.toOrdinal ∨
       (f.contractFormationDate.toOrdinal ≤ f.accidentDate.toOrdinal ∧
        f.accidentDate.toOrdinal ≤ endDate.toOrdinal))) ∧
    (((art16TwoYearCandidates.expected.strictLiteral.holds f ∧
       ¬ art16TwoYearCandidates.expected.accidentWithinTwoYears.holds f) ∨
      (art16TwoYearCandidates.expected.accidentWithinTwoYears.holds f ∧
       ¬ art16TwoYearCandidates.expected.strictLiteral.holds f)) ↔
      f.insurerInquired = .established ∧
      (f.fault = .intentional ∨ f.fault = .grossNegligence) ∧
      f.materialToUnderwritingOrRate = .established ∧
      f.insurerKnewAtFormation = .negated ∧
      f.rescissionExerciseDate.toOrdinal ≤ f.insurerKnowledgeDate.toOrdinal + 30 ∧
      endDate.toOrdinal < f.rescissionExerciseDate.toOrdinal ∧
      f.contractFormationDate.toOrdinal ≤ f.accidentDate.toOrdinal ∧
      f.accidentDate.toOrdinal ≤ endDate.toOrdinal) := by
  have h1 :
      art16TwoYearCandidates.expected.strictLiteral.holds f ↔
        f.insurerInquired = .established ∧
        (f.fault = .intentional ∨ f.fault = .grossNegligence) ∧
        f.materialToUnderwritingOrRate = .established ∧
        f.insurerKnewAtFormation = .negated ∧
        f.rescissionExerciseDate.toOrdinal ≤ f.insurerKnowledgeDate.toOrdinal + 30 ∧
        f.rescissionExerciseDate.toOrdinal ≤ endDate.toOrdinal := by
    cases hf : f.fault <;>
      simp [art16TwoYearCandidates, art16StrictLiteralCandidate, art16TwoYearDualEval,
        LegalModel.literal, hf, fs_and_eq_established_iff, fsAnd5_est,
        fs_not_eq_established_iff, afterDaysStatus_neg, afterYearsStatus_neg, hend, hk, hr,
        and_assoc]
  have h2 :
      art16TwoYearCandidates.expected.accidentWithinTwoYears.holds f ↔
        f.insurerInquired = .established ∧
        (f.fault = .intentional ∨ f.fault = .grossNegligence) ∧
        f.materialToUnderwritingOrRate = .established ∧
        f.insurerKnewAtFormation = .negated ∧
        f.rescissionExerciseDate.toOrdinal ≤ f.insurerKnowledgeDate.toOrdinal + 30 ∧
        (f.rescissionExerciseDate.toOrdinal ≤ endDate.toOrdinal ∨
         (f.contractFormationDate.toOrdinal ≤ f.accidentDate.toOrdinal ∧
          f.accidentDate.toOrdinal ≤ endDate.toOrdinal)) := by
    cases hf : f.fault <;>
      simp [art16TwoYearCandidates, art16AccidentWithinTwoYearsCandidate, art16TwoYearDualEval,
        LegalModel.literal, hf, fs_and_eq_established_iff, fsAnd5_est,
        fs_or_eq_established_iff, fs_not_eq_established_iff, afterDaysStatus_neg,
        afterYearsStatus_neg, withinYearsStatus_est, hend, hk, hr, ha, and_assoc]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  constructor
  · intro h
    rcases h with ⟨⟨hi, hf, hm, hkn, h30, hle⟩, hnot⟩ | ⟨⟨hi, hf, hm, hkn, h30, hdisj⟩, hnot⟩
    · exact False.elim (hnot ⟨hi, hf, hm, hkn, h30, Or.inl hle⟩)
    · rcases hdisj with hle | ⟨ha1, ha2⟩
      · exact False.elim (hnot ⟨hi, hf, hm, hkn, h30, hle⟩)
      · refine ⟨hi, hf, hm, hkn, h30, ?_, ha1, ha2⟩
        exact Classical.byContradiction fun hngt => hnot ⟨hi, hf, hm, hkn, h30, by omega⟩
  · rintro ⟨hi, hf, hm, hkn, h30, hgt, ha1, ha2⟩
    right
    refine ⟨⟨hi, hf, hm, hkn, h30, Or.inr ⟨ha1, ha2⟩⟩, ?_⟩
    rintro ⟨_, _, _, _, _, hle⟩
    omega

/-- 第16条第3至5款全称不可抗辩免责排除定理：凡保险事故发生于合同成立满二年之后，
不论投保人属故意抑或重大过失且对事故有严重影响，均不触发解除前免责及随附退费；
且当解除主张日不早于该期外事故日时，严格文义与期内出险两项候选均不允许解除合同。 -/
theorem art16_post_two_year_accident_never_exempt_or_refund (f : Art16Facts) (endDate : Ymd)
    (hend : f.contractFormationDate.addYearsClamped? 2 = some endDate)
    (ha : f.accidentDate.valid = true)
    (hr : f.rescissionExerciseDate.valid = true)
    (hpost : endDate.toOrdinal < f.accidentDate.toOrdinal) :
    (art16DisclosureAndIncontestability.expected f).insurerExemptPreRescissionAccident = .negated ∧
    (art16DisclosureAndIncontestability.expected f).mustRefundPremiumOnPreRescissionExemption = .negated ∧
    (f.accidentDate.toOrdinal ≤ f.rescissionExerciseDate.toOrdinal →
      (art16DisclosureAndIncontestability.expected f).insurerCanRescindLiteral = .negated ∧
      (art16TwoYearDualEval.expected f).strictLiteralBar = .negated ∧
      (art16TwoYearDualEval.expected f).accidentWithinTwoYearsException = .negated) := by
  have hspec := art16_disclosure_full_spec f
  have hnot_pre_or_bar :
      (art16DisclosureAndIncontestability.expected f).insurerCanRescindLiteral = .negated ∨
      (art16DisclosureAndIncontestability.expected f).accidentPreRescission = .negated := by
    by_cases hord : f.accidentDate.toOrdinal ≤ f.rescissionExerciseDate.toOrdinal
    · left
      rw [hspec.2.2.2.2.2.1]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨endDate, hend, hr, by omega⟩))))
    · right
      rw [hspec.2.2.2.2.2.2.2.1]
      exact Or.inr ⟨ha, hr, by omega⟩
  have hexempt : (art16DisclosureAndIncontestability.expected f).insurerExemptPreRescissionAccident = .negated := by
    rw [hspec.2.2.2.2.2.2.2.2.2.2.2.1]
    rcases hnot_pre_or_bar with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hrefund : (art16DisclosureAndIncontestability.expected f).mustRefundPremiumOnPreRescissionExemption = .negated := by
    rw [hspec.2.2.2.2.2.2.2.2.2.2.2.2.2]
    cases hf : f.fault with
    | intentional => exact Or.inl rfl
    | noneOrOrdinary => exact Or.inr (Or.inl rfl)
    | grossNegligence =>
      refine Or.inr (Or.inr ⟨rfl, ?_⟩)
      rcases hnot_pre_or_bar with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  refine ⟨hexempt, hrefund, ?_⟩
  intro hord
  have hcan : (art16DisclosureAndIncontestability.expected f).insurerCanRescindLiteral = .negated := by
    rw [hspec.2.2.2.2.2.1]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨endDate, hend, hr, by omega⟩))))
  have h2yr : afterYearsStatus f.contractFormationDate f.rescissionExerciseDate 2 = .established := by
    rw [afterYearsStatus_est]
    exact ⟨endDate, hend, hr, by omega⟩
  have haccOut : withinYearsStatus f.contractFormationDate f.accidentDate 2 = .negated := by
    rw [withinYearsStatus_neg]
    exact ⟨endDate, hend, ha, by omega⟩
  refine ⟨hcan, ?_, ?_⟩
  · simp [art16TwoYearDualEval, LegalModel.literal, h2yr, fs_and_eq_negated_iff, fs_not_eq_negated_iff]
  · simp [art16TwoYearDualEval, LegalModel.literal, h2yr, haccOut, fs_and_eq_negated_iff,
      fs_or_eq_negated_iff, fs_not_eq_negated_iff]

/-- 第16条第3至5款闰年精确边界、非重言双候选及免责/退费对照见证（2024-02-29成立，两年届满日为2026-02-28）：
1. 期内出险期满后主张解除产生严格分歧；期内解除双可解；期满后出险双不可解；
2. 两年后出险（2026-03-05）无论故意或重大过失且严重影响，均不得解除、不免责、不触发随附退费；
3. 将出险/知情/解除移回两年内（2025年3月）：故意有效解除免责不退费，重大过失有严重影响免责并退费、无严重影响不免责，
   解除后始出险（2025-03-25）亦不触发第4、5款解除前免责。 -/
theorem art16_two_year_nontautological_witnesses :
    let divergenceCase : Art16Facts :=
      ⟨.established, .intentional, .established, .negated,
       ⟨2024, 2, 29⟩, ⟨2026, 3, 1⟩, ⟨2026, 3, 10⟩, ⟨2026, 2, 20⟩, .established⟩
    let withinTwoYearCase : Art16Facts :=
      ⟨.established, .intentional, .established, .negated,
       ⟨2024, 2, 29⟩, ⟨2026, 2, 10⟩, ⟨2026, 2, 28⟩, ⟨2026, 2, 1⟩, .established⟩
    let postTwoYearAccidentCase : Art16Facts :=
      ⟨.established, .intentional, .established, .negated,
       ⟨2024, 2, 29⟩, ⟨2026, 3, 10⟩, ⟨2026, 3, 20⟩, ⟨2026, 3, 5⟩, .established⟩
    let postTwoYearGrossNegCase : Art16Facts :=
      { postTwoYearAccidentCase with fault := .grossNegligence }
    let within2025Intentional : Art16Facts :=
      ⟨.established, .intentional, .established, .negated,
       ⟨2024, 2, 29⟩, ⟨2025, 3, 10⟩, ⟨2025, 3, 20⟩, ⟨2025, 3, 5⟩, .established⟩
    let within2025GrossNegSerious : Art16Facts :=
      { within2025Intentional with fault := .grossNegligence }
    let within2025GrossNegNoImpact : Art16Facts :=
      { within2025GrossNegSerious with seriousImpactOnAccident := .negated }
    let within2025PostRescissionAccident : Art16Facts :=
      { within2025Intentional with accidentDate := ⟨2025, 3, 25⟩ }
    art16TwoYearDualEval.expected divergenceCase = ⟨.negated, .established⟩ ∧
    art16TwoYearDualEval.expected withinTwoYearCase = ⟨.established, .established⟩ ∧
    art16TwoYearDualEval.expected postTwoYearAccidentCase = ⟨.negated, .negated⟩ ∧
    (art16DisclosureAndIncontestability.expected postTwoYearAccidentCase).insurerCanRescindLiteral = .negated ∧
    (art16DisclosureAndIncontestability.expected postTwoYearAccidentCase).faultExemptionConditionMet = .established ∧
    (art16DisclosureAndIncontestability.expected postTwoYearAccidentCase).insurerExemptPreRescissionAccident = .negated ∧
    (art16DisclosureAndIncontestability.expected postTwoYearAccidentCase).mustRefundPremiumOnPreRescissionExemption = .negated ∧
    (art16DisclosureAndIncontestability.expected postTwoYearGrossNegCase).insurerCanRescindLiteral = .negated ∧
    (art16DisclosureAndIncontestability.expected postTwoYearGrossNegCase).faultExemptionConditionMet = .established ∧
    (art16DisclosureAndIncontestability.expected postTwoYearGrossNegCase).insurerExemptPreRescissionAccident = .negated ∧
    (art16DisclosureAndIncontestability.expected postTwoYearGrossNegCase).mustRefundPremiumOnPreRescissionExemption = .negated ∧
    (art16DisclosureAndIncontestability.expected within2025Intentional).insurerCanRescindLiteral = .established ∧
    (art16DisclosureAndIncontestability.expected within2025Intentional).insurerExemptPreRescissionAccident = .established ∧
    (art16DisclosureAndIncontestability.expected within2025Intentional).mustRefundPremiumOnPreRescissionExemption = .negated ∧
    (art16DisclosureAndIncontestability.expected within2025GrossNegSerious).insurerCanRescindLiteral = .established ∧
    (art16DisclosureAndIncontestability.expected within2025GrossNegSerious).insurerExemptPreRescissionAccident = .established ∧
    (art16DisclosureAndIncontestability.expected within2025GrossNegSerious).mustRefundPremiumOnPreRescissionExemption = .established ∧
    (art16DisclosureAndIncontestability.expected within2025GrossNegNoImpact).insurerCanRescindLiteral = .established ∧
    (art16DisclosureAndIncontestability.expected within2025GrossNegNoImpact).insurerExemptPreRescissionAccident = .negated ∧
    (art16DisclosureAndIncontestability.expected within2025GrossNegNoImpact).mustRefundPremiumOnPreRescissionExemption = .negated ∧
    (art16DisclosureAndIncontestability.expected within2025PostRescissionAccident).insurerCanRescindLiteral = .established ∧
    (art16DisclosureAndIncontestability.expected within2025PostRescissionAccident).accidentPreRescission = .negated ∧
    (art16DisclosureAndIncontestability.expected within2025PostRescissionAccident).insurerExemptPreRescissionAccident = .negated ∧
    (art16DisclosureAndIncontestability.expected within2025PostRescissionAccident).mustRefundPremiumOnPreRescissionExemption = .negated := by
  decide

/-- 第17条：格式条款附送说明义务与免责条款提示加明确说明双生效要件。 -/
@[legal_model] structure Art17Facts where
  usesStandardClauses : FactStatus
  attachedStandardClausesToApplication : FactStatus
  explainedContractContent : FactStatus
  isExemptionClause : FactStatus
  prominentNoticeOnPolicyOrVoucher : FactStatus
  explicitWrittenOrOralExplanation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art17Outcome where
  generalStandardClauseDutyMet : FactStatus
  exemptionClauseEffective : FactStatus
  exemptionClauseIneffective : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17StandardAndExemptionClauses : LegalModel (Art17Facts → Art17Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 17) "2"
      "对保险合同中免除保险人责任的条款，保险人在订立合同时应当在投保单、保险单或者其他保险凭证上作出足以引起投保人注意的提示，并对该条款的内容以书面或者口头形式向投保人作出明确说明；未作提示或者明确说明的，该条款不产生效力。")
    "采用格式条款的须附送条款并说明内容；免除保险人责任的条款须同时履行足以引起注意的提示与书面/口头明确说明两项义务，缺一则该免责条款不产生效力。"
    "提示程度与明确说明举证责任由最高人民法院保险法司法解释（二）进一步细化。"
    (fun f =>
      let generalMet :=
        fsAnd3 f.usesStandardClauses f.attachedStandardClausesToApplication f.explainedContractContent
      let bothDone := f.prominentNoticeOnPolicyOrVoucher.and f.explicitWrittenOrOralExplanation
      let eff := f.isExemptionClause.and bothDone
      let ineff := f.isExemptionClause.and bothDone.not
      ⟨generalMet, eff, ineff⟩)
    (supporting := [.related
      (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 17) "1"
        "订立保险合同，采用保险人提供的格式条款的，保险人向投保人提供的投保单应当附格式条款，保险人应当向投保人说明合同的内容。")
      "第17条第1款规定格式条款附送与一般说明义务"])
    (externalFacts := ["是否采用格式条款、附送与说明情况、是否属免责条款以及提示与明确说明事实"])

theorem art17_standard_exemption_full_spec (f : Art17Facts) :
    ((art17StandardAndExemptionClauses.expected f).generalStandardClauseDutyMet = .established ↔
      f.usesStandardClauses = .established ∧
      f.attachedStandardClausesToApplication = .established ∧
      f.explainedContractContent = .established) ∧
    ((art17StandardAndExemptionClauses.expected f).generalStandardClauseDutyMet = .negated ↔
      f.usesStandardClauses = .negated ∨
      f.attachedStandardClausesToApplication = .negated ∨
      f.explainedContractContent = .negated) ∧
    ((art17StandardAndExemptionClauses.expected f).exemptionClauseEffective = .established ↔
      f.isExemptionClause = .established ∧
      f.prominentNoticeOnPolicyOrVoucher = .established ∧
      f.explicitWrittenOrOralExplanation = .established) ∧
    ((art17StandardAndExemptionClauses.expected f).exemptionClauseEffective = .negated ↔
      f.isExemptionClause = .negated ∨
      f.prominentNoticeOnPolicyOrVoucher = .negated ∨
      f.explicitWrittenOrOralExplanation = .negated) ∧
    ((art17StandardAndExemptionClauses.expected f).exemptionClauseIneffective = .established ↔
      f.isExemptionClause = .established ∧
      (f.prominentNoticeOnPolicyOrVoucher = .negated ∨
       f.explicitWrittenOrOralExplanation = .negated)) ∧
    ((art17StandardAndExemptionClauses.expected f).exemptionClauseIneffective = .negated ↔
      f.isExemptionClause = .negated ∨
      (f.prominentNoticeOnPolicyOrVoucher = .established ∧
       f.explicitWrittenOrOralExplanation = .established)) := by
  simp [art17StandardAndExemptionClauses, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    fs_and_eq_established_iff, fs_and_eq_negated_iff, fs_not_eq_established_iff,
    fs_not_eq_negated_iff]

/-- 第18条第1款明列的十项保险合同法定记载事项。 -/
@[legal_model, legal_non_action] inductive Art18ContractItem where
  | insurerNameAndDomicile
  | partiesAndBeneficiaryInfo
  | insuredSubjectMatter
  | coverageAndExclusions
  | insurancePeriodAndLiabilityStart
  | sumInsured
  | premiumAndPaymentMethod
  | claimIndemnityOrPayoutMethod
  | breachAndDisputeResolution
  | conclusionDate
  deriving DecidableEq, Repr

@[legal_model] def art18MandatoryItems : LegalModel (List Art18ContractItem) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 18) "1"
      "保险合同应当包括下列事项：\n（一）保险人的名称和住所；\n（二）投保人、被保险人的姓名或者名称、住所，以及人身保险的受益人的姓名或者名称、住所；\n（三）保险标的；\n（四）保险责任和责任免除；\n（五）保险期间和保险责任开始时间；\n（六）保险金额；\n（七）保险费以及支付办法；\n（八）保险金赔偿或者给付办法；\n（九）违约责任和争议处理；\n（十）订立合同的年、月、日。")
    "第18条第1款完整明列保险合同应当记载的十项核心事项。"
    "第18条第2款允许当事人另行约定其他与保险有关的事项；欠缺非核心项不当然导致合同不成立。"
    [.insurerNameAndDomicile, .partiesAndBeneficiaryInfo, .insuredSubjectMatter,
     .coverageAndExclusions, .insurancePeriodAndLiabilityStart, .sumInsured,
     .premiumAndPaymentMethod, .claimIndemnityOrPayoutMethod, .breachAndDisputeResolution,
     .conclusionDate]

@[legal_model] def art18MandatoryItemsMap : EnumerationMapping art18MandatoryItems :=
  art18MandatoryItems.mapAtoms
    [("保险人的名称和住所", .insurerNameAndDomicile),
     ("投保人、被保险人的姓名或者名称、住所，以及人身保险的受益人的姓名或者名称、住所", .partiesAndBeneficiaryInfo),
     ("保险标的", .insuredSubjectMatter),
     ("保险责任和责任免除", .coverageAndExclusions),
     ("保险期间和保险责任开始时间", .insurancePeriodAndLiabilityStart),
     ("保险金额", .sumInsured),
     ("保险费以及支付办法", .premiumAndPaymentMethod),
     ("保险金赔偿或者给付办法", .claimIndemnityOrPayoutMethod),
     ("违约责任和争议处理", .breachAndDisputeResolution),
     ("订立合同的年、月、日", .conclusionDate)]

/-- 第18条：十项记载完整性与保险金额最高限额约束。 -/
@[legal_model] structure Art18Facts where
  hasPartiesAndSubject : FactStatus
  hasCoverageExclusionsAndPeriod : FactStatus
  hasSumPremiumAndPayoutMethod : FactStatus
  hasBreachDisputeAndDate : FactStatus
  payoutAmountFen : Option Nat
  sumInsuredCapFen : Option Nat
  deriving DecidableEq, Repr

@[legal_model] structure Art18Outcome where
  allMandatoryItemsRecorded : FactStatus
  payoutWithinSumInsuredCap : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art18ContractContentAndCap : LegalModel (Art18Facts → Art18Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 18) "4"
      "保险金额是指保险人承担赔偿或者给付保险金责任的最高限额。")
    "合同应当完整记载第18条第1款十项事项，且保险金额构成保险人承担赔偿或给付保险金责任的最高限额（精确整数分校验）。"
    "受益人界定见第18条第3款；施救费、查勘费等法定额外费用是否突破保险金额另由第57、64、66条规定。"
    (fun f =>
      ⟨fsAnd4 f.hasPartiesAndSubject f.hasCoverageExclusionsAndPeriod
         f.hasSumPremiumAndPayoutMethod f.hasBreachDisputeAndDate,
       optNatLeStatus f.payoutAmountFen f.sumInsuredCapFen⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 18) "2"
        "投保人和保险人可以约定与保险有关的其他事项。")
        "第18条第2款允许约定其他事项",
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 18) "3"
        "受益人是指人身保险合同中由被保险人或者投保人指定的享有保险金请求权的人。投保人、被保险人可以为受益人。")
        "第18条第3款界定受益人"
    ])
    (externalFacts := ["十项记载是否齐全及赔付金额与保险金额（分）"])

theorem art18_contract_content_full_spec (f : Art18Facts) :
    ((art18ContractContentAndCap.expected f).allMandatoryItemsRecorded = .established ↔
      f.hasPartiesAndSubject = .established ∧
      f.hasCoverageExclusionsAndPeriod = .established ∧
      f.hasSumPremiumAndPayoutMethod = .established ∧
      f.hasBreachDisputeAndDate = .established) ∧
    ((art18ContractContentAndCap.expected f).allMandatoryItemsRecorded = .negated ↔
      f.hasPartiesAndSubject = .negated ∨
      f.hasCoverageExclusionsAndPeriod = .negated ∨
      f.hasSumPremiumAndPayoutMethod = .negated ∨
      f.hasBreachDisputeAndDate = .negated) ∧
    ((art18ContractContentAndCap.expected f).payoutWithinSumInsuredCap = .established ↔
      ∃ p c, f.payoutAmountFen = some p ∧ f.sumInsuredCapFen = some c ∧ p ≤ c) ∧
    ((art18ContractContentAndCap.expected f).payoutWithinSumInsuredCap = .negated ↔
      ∃ p c, f.payoutAmountFen = some p ∧ f.sumInsuredCapFen = some c ∧ c < p) := by
  simp [art18ContractContentAndCap, LegalModel.literal, fsAnd4_est, fsAnd4_neg,
    optNatLeStatus_est, optNatLeStatus_neg]

/-- 第19条：采用保险人提供的格式条款订立的合同中两类法定无效条款。 -/
@[legal_model] structure Art19Facts where
  usesInsurerStandardClauses : FactStatus
  exemptsInsurerStatutoryDuty : FactStatus
  aggravatesPolicyholderOrInsuredDuty : FactStatus
  excludesStatutoryRightsOfClaimants : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art19InvalidStandardClauses : LegalModel (Art19Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 19) "1"
      "采用保险人提供的格式条款订立的保险合同中的下列条款无效：\n（一）免除保险人依法应承担的义务或者加重投保人、被保险人责任的；\n（二）排除投保人、被保险人或者受益人依法享有的权利的。")
    "凡属保险人提供的格式条款，且具有免除保险人法定义务、加重投保人/被保险人责任，或排除投保人/被保险人/受益人法定权利之一的，该条款绝对无效。"
    "非格式条款（双方特别协商条款）不直接适用本条，须依民法典一般效力规则评价。"
    (fun f =>
      f.usesInsurerStandardClauses.and
        (fsOr3 f.exemptsInsurerStatutoryDuty f.aggravatesPolicyholderOrInsuredDuty
          f.excludesStatutoryRightsOfClaimants))
    (externalFacts := ["是否属保险人格式条款及是否具备三项非法限权/减责/加责情形之一"])

theorem art19_invalid_standard_clauses_full_spec (f : Art19Facts) :
    (art19InvalidStandardClauses.expected f = .established ↔
      f.usesInsurerStandardClauses = .established ∧
      (f.exemptsInsurerStatutoryDuty = .established ∨
       f.aggravatesPolicyholderOrInsuredDuty = .established ∨
       f.excludesStatutoryRightsOfClaimants = .established)) ∧
    (art19InvalidStandardClauses.expected f = .negated ↔
      f.usesInsurerStandardClauses = .negated ∨
      (f.exemptsInsurerStatutoryDuty = .negated ∧
       f.aggravatesPolicyholderOrInsuredDuty = .negated ∧
       f.excludesStatutoryRightsOfClaimants = .negated)) := by
  simp [art19InvalidStandardClauses, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fsOr3_est, fsOr3_neg]

/-- 第20条：保险合同协商变更及书面批注/批单/书面协议形式要件。 -/
@[legal_model] structure Art20Facts where
  mutuallyAgreedChange : FactStatus
  endorsedOnPolicyOrVoucher : FactStatus
  attachedEndorsementSlip : FactStatus
  writtenModificationAgreement : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art20ContractModification : LegalModel (Art20Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 20) "2"
      "变更保险合同的，应当由保险人在保险单或者其他保险凭证上批注或者附贴批单，或者由投保人和保险人订立变更的书面协议。")
    "变更保险合同须经投保人与保险人协商一致，并具备保险人批注、附贴批单或双方订立书面变更协议三种形式之一。"
    "口头变更但已实际履行接受保费时的效力争议，另依合同编及保险法司法解释实务核定。"
    (fun f =>
      f.mutuallyAgreedChange.and
        (fsOr3 f.endorsedOnPolicyOrVoucher f.attachedEndorsementSlip f.writtenModificationAgreement))
    (supporting := [.related
      (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 20) "1"
        "投保人和保险人可以协商变更合同内容。")
      "第20条第1款确立协商变更原则"])
    (externalFacts := ["双方是否协商一致及是否采用批注、批单或书面协议形式"])

theorem art20_contract_modification_full_spec (f : Art20Facts) :
    (art20ContractModification.expected f = .established ↔
      f.mutuallyAgreedChange = .established ∧
      (f.endorsedOnPolicyOrVoucher = .established ∨
       f.attachedEndorsementSlip = .established ∨
       f.writtenModificationAgreement = .established)) ∧
    (art20ContractModification.expected f = .negated ↔
      f.mutuallyAgreedChange = .negated ∨
      (f.endorsedOnPolicyOrVoucher = .negated ∧
       f.attachedEndorsementSlip = .negated ∧
       f.writtenModificationAgreement = .negated)) := by
  simp [art20ContractModification, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fsOr3_est, fsOr3_neg]

/-- 第21条：出险及时通知义务、因果致难以确定部分免责及保险人他途知悉但书。 -/
@[legal_model] structure Art21Facts where
  claimantKnewAccidentOccurred : FactStatus
  timelyNotifiedInsurer : FactStatus
  intentionalOrGrosslyNegligentDelay : FactStatus
  makesNatureCauseOrLossUncertain : FactStatus
  insurerKnewOrShouldHaveKnownOtherwise : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art21Outcome where
  timelyNoticeDutyTriggered : FactStatus
  insurerExemptForUncertainPart : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art21AccidentNoticeAndExemption : LegalModel (Art21Facts → Art21Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 21) "1"
      "投保人、被保险人或者受益人知道保险事故发生后，应当及时通知保险人。故意或者因重大过失未及时通知，致使保险事故的性质、原因、损失程度等难以确定的，保险人对无法确定的部分，不承担赔偿或者给付保险金的责任，但保险人通过其他途径已经及时知道或者应当及时知道保险事故发生的除外。")
    "知悉出险即触发及时通知义务；仅在故意或重大过失未及时通知、致使事故性质/原因/损失程度难以确定，且保险人未通过其他途径及时知道或应当知道时，保险人对无法确定部分免责。"
    "可以确定的损失部分保险人仍须赔付，不因迟延通知而全部免责。"
    (fun f =>
      ⟨f.claimantKnewAccidentOccurred,
       fsAnd5 f.claimantKnewAccidentOccurred f.timelyNotifiedInsurer.not
         f.intentionalOrGrosslyNegligentDelay f.makesNatureCauseOrLossUncertain
         f.insurerKnewOrShouldHaveKnownOtherwise.not⟩)
    (externalFacts := ["知悉出险、是否及时通知、是否故意或重大过失、是否致难以确定及保险人是否他途及时知悉"])

theorem art21_accident_notice_full_spec (f : Art21Facts) :
    ((art21AccidentNoticeAndExemption.expected f).timelyNoticeDutyTriggered = .established ↔
      f.claimantKnewAccidentOccurred = .established) ∧
    ((art21AccidentNoticeAndExemption.expected f).timelyNoticeDutyTriggered = .negated ↔
      f.claimantKnewAccidentOccurred = .negated) ∧
    ((art21AccidentNoticeAndExemption.expected f).insurerExemptForUncertainPart = .established ↔
      f.claimantKnewAccidentOccurred = .established ∧
      f.timelyNotifiedInsurer = .negated ∧
      f.intentionalOrGrosslyNegligentDelay = .established ∧
      f.makesNatureCauseOrLossUncertain = .established ∧
      f.insurerKnewOrShouldHaveKnownOtherwise = .negated) ∧
    ((art21AccidentNoticeAndExemption.expected f).insurerExemptForUncertainPart = .negated ↔
      f.claimantKnewAccidentOccurred = .negated ∨
      f.timelyNotifiedInsurer = .established ∨
      f.intentionalOrGrosslyNegligentDelay = .negated ∨
      f.makesNatureCauseOrLossUncertain = .negated ∨
      f.insurerKnewOrShouldHaveKnownOtherwise = .established) := by
  simp [art21AccidentNoticeAndExemption, LegalModel.literal, fsAnd5_est, fsAnd5_neg,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

end CnLaw.Semantics.CivilCommercial.InsuranceLawDisjoint.GeneralAndContractFormation
