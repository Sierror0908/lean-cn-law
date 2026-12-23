import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Administrative.DrugAdministrationDisjoint.Common

/-!
# 《中华人民共和国药品管理法》第八章 药品价格和广告与第九章 药品储备和供应（第 84 至 97 条）

- **正式法名**：《中华人民共和国药品管理法》（全国目录 `cn_04_007`）
- **版本与施行**：2019 年 8 月 26 日修订，2019 年 12 月 1 日施行（版本键 `2019-12-01`；
  原文逐字核对固定镜像 `lexifina/china-law@8cfb75cfc5/法律/药品管理法`）。
- **已建模条款**：第八章（第 84 至 91 条）与第九章（第 92 至 97 条），共 14 条。
- **阅读导航**：
  1. 第 84 至 88 条：药品采购与价格监测查处、市场调节价公平合理标明零售价与禁暴利垄断欺诈、
     实际购销价格数量报送、医疗机构患者药品价格清单与常用药价格公布、购销回扣与商业贿赂双边禁令；
  2. 第 89 至 91 条：药品广告省级审查机关事前审批、广告内容以核准说明书为准与禁功效断言/权威形象代言及非药品广告禁涉药宣传、
     与价格法/反垄断法/反不正当竞争法/广告法衔接适用；
  3. 第 92 至 97 条：中央地方两级储备与突发事件紧急调用、基本药物制度、短缺药品供求监测预警、
     短缺药品清单与持有人停产报告、临床急需短缺药及重大传染病/罕见病新药优先审评审批、短缺药出口限制与供应保障。
-/

namespace CnLaw.Semantics.Administrative.DrugAdministrationDisjoint.PricingAdvertisingAndSupply

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.LegalModel
open CnLaw.Semantics.Administrative.DrugAdministrationDisjoint

/-! ## 第八章：药品价格和广告（第 84 至 91 条） -/

/-- 第 84 条：药品采购管理、价格监测、成本调查与价格违法查处要件。 -/
@[legal_model] structure Art84Facts where
  monitorsDrugPricesAndSurveysCost : FactStatus
  investigatesPriceMonopolyAndPriceGouging : FactStatus
  maintainsOrderlyDrugPricing : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art84DrugPriceSupervision : LegalModel (Art84Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 84) "1"
      "国家完善药品采购管理制度，对药品价格进行监测，开展成本价格调查，加强药品价格监督检查，依法查处价格垄断、哄抬价格等药品价格违法行为，维护药品价格秩序。")
    "国家开展药品价格监测与成本价格调查，加强价格监督检查并依法查处价格垄断、哄抬价格等违法行为。"
    "本法未作规定的价格违法责任衔接价格法与反垄断法，见第91条。"
    (fun f => FactStatus.all
      [f.monitorsDrugPricesAndSurveysCost, f.investigatesPriceMonopolyAndPriceGouging,
       f.maintainsOrderlyDrugPricing])
    (externalFacts := ["是否开展药品价格监测与成本调查", "是否依法查处价格垄断和哄抬价格", "是否维护药品价格秩序"])

theorem art84_price_supervision_iff (f : Art84Facts) :
    (art84DrugPriceSupervision.expected f = .established ↔
      f.monitorsDrugPricesAndSurveysCost = .established ∧
      f.investigatesPriceMonopolyAndPriceGouging = .established ∧
      f.maintainsOrderlyDrugPricing = .established) ∧
    (art84DrugPriceSupervision.expected f = .negated ↔
      f.monitorsDrugPricesAndSurveysCost = .negated ∨
      f.investigatesPriceMonopolyAndPriceGouging = .negated ∨
      f.maintainsOrderlyDrugPricing = .negated) := by
  simp [art84DrugPriceSupervision, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff]

/-- 第 85 条：市场调节价药品定价原则、标明零售价与禁暴利/垄断/欺诈要件。 -/
@[legal_model] structure Art85Facts where
  marketRegulatedPriceDrug : FactStatus
  pricedFairlyReasonablyInGoodFaithAndQualityCommensurate : FactStatus
  compliesWithPricingRulesAndMarksRetailPrice : FactStatus
  engagesInProfiteering : FactStatus
  engagesInPriceMonopoly : FactStatus
  engagesInPriceFraud : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art85Outcome where
  prohibitedPricingConduct : FactStatus
  pricingCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art85MarketRegulatedPricing : LegalModel (Art85Facts → Art85Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 85) "1"
      "依法实行市场调节价的药品，药品上市许可持有人、药品生产企业、药品经营企业和医疗机构应当按照公平、合理和诚实信用、质价相符的原则制定价格，为用药者提供价格合理的药品。")
    "市场调节价药品须依公平合理、诚实信用、质价相符原则定价并标明零售价，严禁暴利、价格垄断和价格欺诈等行为。"
    "第2款明确四类主体须遵守国务院药品价格主管部门关于药品价格管理的规定。"
    (fun f =>
      let bad := anyFactStatus [f.engagesInProfiteering, f.engagesInPriceMonopoly, f.engagesInPriceFraud]
      let marketOk := f.marketRegulatedPriceDrug.not.or
        f.pricedFairlyReasonablyInGoodFaithAndQualityCommensurate
      let ok := FactStatus.all [marketOk, f.compliesWithPricingRulesAndMarksRetailPrice, bad.not]
      ⟨bad, ok⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 85) "2"
        "药品上市许可持有人、药品生产企业、药品经营企业和医疗机构应当遵守国务院药品价格主管部门关于药品价格管理的规定，制定和标明药品零售价格，禁止暴利、价格垄断和价格欺诈等行为。")
        "第2款确立标明药品零售价格及禁止暴利、价格垄断与价格欺诈义务。"
    ])
    (externalFacts := ["是否依法实行市场调节价", "定价是否公平合理诚实信用质价相符", "是否遵守价格管理规定并标明零售价", "是否存在暴利/价格垄断/价格欺诈"])

theorem art85_pricing_violations_block_compliance (f : Art85Facts) :
    ((art85MarketRegulatedPricing.expected f).prohibitedPricingConduct = .established ↔
      f.engagesInProfiteering = .established ∨ f.engagesInPriceMonopoly = .established ∨
      f.engagesInPriceFraud = .established) ∧
    ((art85MarketRegulatedPricing.expected f).prohibitedPricingConduct = .negated ↔
      f.engagesInProfiteering = .negated ∧ f.engagesInPriceMonopoly = .negated ∧
      f.engagesInPriceFraud = .negated) := by
  simp [art85MarketRegulatedPricing, LegalModel.literal, fs_any_cons_established_iff, fs_any_nil, fs_any_cons_negated_iff]

/-- 第 86 条：四类主体向药品价格主管部门提供实际购销价格与数量资料要件。 -/
@[legal_model] structure Art86Facts where
  isCoveredEntity : FactStatus
  providesActualPurchaseSalePrices : FactStatus
  providesActualPurchaseSaleQuantities : FactStatus
  submittedLawfullyToPricingAuthority : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art86PriceAndVolumeReporting : LegalModel (Art86Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 86) "1"
      "药品上市许可持有人、药品生产企业、药品经营企业和医疗机构应当依法向药品价格主管部门提供其药品的实际购销价格和购销数量等资料。")
    "持有人、生产企业、经营企业和医疗机构须依法向药品价格主管部门提供药品实际购销价格和购销数量等资料。"
    "未按规定报送资料的价格监管责任衔接第91条价格法。"
    (fun f =>
      f.isCoveredEntity.not.or
        (FactStatus.all
          [f.providesActualPurchaseSalePrices, f.providesActualPurchaseSaleQuantities,
           f.submittedLawfullyToPricingAuthority]))
    (externalFacts := ["是否为四类义务主体", "是否提供实际购销价格与数量资料", "是否依法提交给药品价格主管部门"])

theorem art86_price_reporting_iff (f : Art86Facts) :
    (art86PriceAndVolumeReporting.expected f = .established ↔
      f.isCoveredEntity = .negated ∨
      (f.providesActualPurchaseSalePrices = .established ∧
       f.providesActualPurchaseSaleQuantities = .established ∧
       f.submittedLawfullyToPricingAuthority = .established)) ∧
    (art86PriceAndVolumeReporting.expected f = .negated ↔
      f.isCoveredEntity = .established ∧
      (f.providesActualPurchaseSalePrices = .negated ∨
       f.providesActualPurchaseSaleQuantities = .negated ∨
       f.submittedLawfullyToPricingAuthority = .negated)) := by
  simp [art86PriceAndVolumeReporting, LegalModel.literal, fs_or_eq_established_iff, fs_not_eq_established_iff, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff, fs_or_eq_negated_iff, fs_not_eq_negated_iff]

/-- 第 87 条：医疗机构患者用药价格清单与常用药价格如实公布要件。 -/
@[legal_model] structure Art87Facts where
  providesPatientDrugPriceList : FactStatus
  truthfullyPublishesCommonDrugPrices : FactStatus
  strengthensRationalMedicationManagement : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art87MedicalInstPriceDisclosure : LegalModel (Art87Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 87) "1"
      "医疗机构应当向患者提供所用药品的价格清单，按照规定如实公布其常用药品的价格，加强合理用药管理。具体办法由国务院卫生健康主管部门制定。")
    "医疗机构须同时履行向患者提供所用药品价格清单、按规定如实公布常用药品价格及加强合理用药管理三项义务。"
    "具体公布形式与清单明细由国务院卫生健康主管部门制定。"
    (fun f => FactStatus.all
      [f.providesPatientDrugPriceList, f.truthfullyPublishesCommonDrugPrices,
       f.strengthensRationalMedicationManagement])
    (externalFacts := ["是否向患者提供所用药品价格清单", "是否按规定如实公布常用药品价格", "是否加强合理用药管理"])

theorem art87_hospital_price_list_iff (f : Art87Facts) :
    (art87MedicalInstPriceDisclosure.expected f = .established ↔
      f.providesPatientDrugPriceList = .established ∧
      f.truthfullyPublishesCommonDrugPrices = .established ∧
      f.strengthensRationalMedicationManagement = .established) ∧
    (art87MedicalInstPriceDisclosure.expected f = .negated ↔
      f.providesPatientDrugPriceList = .negated ∨
      f.truthfullyPublishesCommonDrugPrices = .negated ∨
      f.strengthensRationalMedicationManagement = .negated) := by
  simp [art87MedicalInstPriceDisclosure, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff]

/-- 第 88 条：药品购销回扣与商业贿赂双边绝对禁令要件。 -/
@[legal_model] structure Art88Facts where
  entityGivesOrReceivesKickbackInProcurement : FactStatus
  supplierOrAgentGivesPropertyToHospitalStaff : FactStatus
  hospitalStaffReceivesPropertyFromSupplierOrAgent : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art88Outcome where
  briberyViolationOccurred : FactStatus
  antiBriberyCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art88CommercialBriberyProhibition : LegalModel (Art88Facts → Art88Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 88) "1"
      "禁止药品上市许可持有人、药品生产企业、药品经营企业和医疗机构在药品购销中给予、收受回扣或者其他不正当利益。")
    "全面禁止购销主体给予或收受回扣及其他不正当利益，并双向禁止供药方/代理人向医疗机构负责人、采购人员、医师、药师等给付财物或不正当利益及受贿方以任何名义收受。"
    "违反本条的三十万至三百万元罚款、吊销证照、五年或终身禁业及吊销执业证书罚则见第141条与第142条。"
    (fun f =>
      let viol := anyFactStatus
        [f.entityGivesOrReceivesKickbackInProcurement,
         f.supplierOrAgentGivesPropertyToHospitalStaff,
         f.hospitalStaffReceivesPropertyFromSupplierOrAgent]
      ⟨viol, viol.not⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 88) "2"
        "禁止药品上市许可持有人、药品生产企业、药品经营企业或者代理人以任何名义给予使用其药品的医疗机构的负责人、药品采购人员、医师、药师等有关人员财物或者其他不正当利益。禁止医疗机构的负责人、药品采购人员、医师、药师等有关人员以任何名义收受药品上市许可持有人、药品生产企业、药品经营企业或者代理人给予的财物或者其他不正当利益。")
        "第2款明确行贿方与医疗机构收贿人员双边禁止红线。"
    ])
    (externalFacts := ["购销单位是否给予或收受回扣及不正当利益", "供药方或代理人是否向医疗机构人员给付财物", "医疗机构人员是否收受供药方或代理人财物"])

theorem art88_any_bribery_branch_violates (f : Art88Facts) :
    ((art88CommercialBriberyProhibition.expected f).briberyViolationOccurred = .established ↔
      f.entityGivesOrReceivesKickbackInProcurement = .established ∨
      f.supplierOrAgentGivesPropertyToHospitalStaff = .established ∨
      f.hospitalStaffReceivesPropertyFromSupplierOrAgent = .established) ∧
    ((art88CommercialBriberyProhibition.expected f).briberyViolationOccurred = .negated ↔
      f.entityGivesOrReceivesKickbackInProcurement = .negated ∧
      f.supplierOrAgentGivesPropertyToHospitalStaff = .negated ∧
      f.hospitalStaffReceivesPropertyFromSupplierOrAgent = .negated) := by
  simp [art88CommercialBriberyProhibition, LegalModel.literal, fs_any_cons_established_iff, fs_any_nil, fs_any_cons_negated_iff]

/-- 第 89 条：药品广告事前审批禁令要件。 -/
@[legal_model] structure Art89Facts where
  isDrugAdvertisement : FactStatus
  approvedByProvincialAdReviewAuthority : FactStatus
  publishedAdvertisement : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art89Outcome where
  publicationPermitted : FactStatus
  unapprovedPublicationViolation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art89DrugAdPreApproval : LegalModel (Art89Facts → Art89Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 89) "1"
      "药品广告应当经广告主所在地省、自治区、直辖市人民政府确定的广告审查机关批准；未经批准的，不得发布。")
    "药品广告必须经广告主所在地省级人民政府确定的广告审查机关批准，未经批准严禁发布。"
    "未经批准发布药品广告的行政处罚依据第91条适用广告法。"
    (fun f =>
      let perm := f.isDrugAdvertisement.not.or f.approvedByProvincialAdReviewAuthority
      let viol := FactStatus.all
        [f.isDrugAdvertisement, f.approvedByProvincialAdReviewAuthority.not, f.publishedAdvertisement]
      ⟨perm, viol⟩)
    (externalFacts := ["是否为药品广告", "是否经广告主所在地省级广告审查机关批准", "是否已发布"])

theorem art89_unapproved_ad_violation_iff (f : Art89Facts) :
    ((art89DrugAdPreApproval.expected f).unapprovedPublicationViolation = .established ↔
      f.isDrugAdvertisement = .established ∧
      f.approvedByProvincialAdReviewAuthority = .negated ∧
      f.publishedAdvertisement = .established) ∧
    ((art89DrugAdPreApproval.expected f).unapprovedPublicationViolation = .negated ↔
      f.isDrugAdvertisement = .negated ∨
      f.approvedByProvincialAdReviewAuthority = .established ∨
      f.publishedAdvertisement = .negated) := by
  simp [art89DrugAdPreApproval, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_not_eq_established_iff, fs_all_cons_negated_iff, fs_not_eq_negated_iff]

/-- 第 90 条：药品广告真实合法/说明书基准/禁断言代言与非药品广告禁涉药宣传要件。 -/
@[legal_model] structure Art90Facts where
  isDrugAdvertisement : FactStatus
  contentTrueLawfulBasedOnApprovedInsertNoFalsehood : FactStatus
  containsEfficacyOrSafetyAssertionOrGuarantee : FactStatus
  usesProhibitedEndorserNameOrImage : FactStatus
  nonDrugAdContainsDrugPromotion : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art90DrugAdContentRestrictions : LegalModel (Art90Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 90) "1"
      "药品广告的内容应当真实、合法，以国务院药品监督管理部门核准的药品说明书为准，不得含有虚假的内容。")
    "药品广告须真实合法并以国务院药监部门核准的说明书为准，不得含功效/安全性断言或保证，不得利用国家机关、科研学术机构、行业协会、专家学者医师药师患者等名义形象推荐证明；非药品广告一律不得涉及药品宣传。"
    "药品广告与非药品广告分别受第1、2款与第3款独立约束。"
    (fun f =>
      let drugAdOk := f.isDrugAdvertisement.not.or
        (FactStatus.all
          [f.contentTrueLawfulBasedOnApprovedInsertNoFalsehood,
           f.containsEfficacyOrSafetyAssertionOrGuarantee.not,
           f.usesProhibitedEndorserNameOrImage.not])
      let nonDrugAdOk := f.isDrugAdvertisement.or f.nonDrugAdContainsDrugPromotion.not
      drugAdOk.and nonDrugAdOk)
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 90) "2"
        "药品广告不得含有表示功效、安全性的断言或者保证；不得利用国家机关、科研单位、学术机构、行业协会或者专家、学者、医师、药师、患者等的名义或者形象作推荐、证明。")
        "第2款禁止功效安全性断言保证及各类机构与专业人士/患者推荐证明。",
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 90) "3"
        "非药品广告不得有涉及药品的宣传。")
        "第3款禁止非药品广告涉及药品宣传。"
    ])
    (externalFacts := ["是否为药品广告", "药品广告内容是否真实合法并以核准说明书为准", "是否含功效安全断言保证或禁止主体代言", "非药品广告是否涉及药品宣传"])

theorem art90_drug_and_nondrug_ad_redlines :
    art90DrugAdContentRestrictions.expected ⟨.established, .established, .established, .negated, .negated⟩ = .negated ∧
    art90DrugAdContentRestrictions.expected ⟨.established, .established, .negated, .established, .negated⟩ = .negated ∧
    art90DrugAdContentRestrictions.expected ⟨.negated, .negated, .negated, .negated, .established⟩ = .negated ∧
    art90DrugAdContentRestrictions.expected ⟨.negated, .negated, .negated, .negated, .negated⟩ = .established := by
  decide

/-- 第 91 条：药品价格与广告未规定事项之关联法律补充适用要件。 -/
@[legal_model] structure Art91Facts where
  isDrugPriceOrAdMatter : FactStatus
  expresslyStipulatedInThisLaw : FactStatus
  compliesWithPriceAntiMonopolyUnfairCompAdLaws : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art91SupplementaryPriceAndAdLaws : LegalModel (Art91Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 91) "1"
      "药品价格和广告，本法未作规定的，适用《中华人民共和国价格法》、《中华人民共和国反垄断法》、《中华人民共和国反不正当竞争法》、《中华人民共和国广告法》等的规定。")
    "药品价格与广告事项本法未作特别规定的，补充适用价格法、反垄断法、反不正当竞争法、广告法等规定。"
    "本法已作特别规定的优先适用本法第八章与第十一章。"
    (fun f =>
      let fallbackTriggered := f.isDrugPriceOrAdMatter.and f.expresslyStipulatedInThisLaw.not
      fallbackTriggered.not.or f.compliesWithPriceAntiMonopolyUnfairCompAdLaws)
    (externalFacts := ["是否属药品价格或广告事项", "本法是否已作明确规定", "是否符合价格法/反垄断法/反不正当竞争法/广告法等规定"])

theorem art91_fallback_laws_triggered_iff (f : Art91Facts) :
    (art91SupplementaryPriceAndAdLaws.expected f = .established ↔
      (f.isDrugPriceOrAdMatter = .negated ∨ f.expresslyStipulatedInThisLaw = .established) ∨
      f.compliesWithPriceAntiMonopolyUnfairCompAdLaws = .established) ∧
    (art91SupplementaryPriceAndAdLaws.expected f = .negated ↔
      (f.isDrugPriceOrAdMatter = .established ∧ f.expresslyStipulatedInThisLaw = .negated) ∧
      f.compliesWithPriceAntiMonopolyUnfairCompAdLaws = .negated) := by
  simp [art91SupplementaryPriceAndAdLaws, LegalModel.literal, fs_or_eq_established_iff, fs_not_eq_established_iff, fs_and_eq_negated_iff, fs_not_eq_negated_iff, fs_and_eq_established_iff, fs_or_eq_negated_iff]

/-! ## 第九章：药品储备和供应（第 92 至 97 条） -/

/-- 第 92 条：中央和地方两级药品储备及突发事件紧急调用要件。 -/
@[legal_model] structure Art92Facts where
  maintainsCentralAndLocalTwoTierReserves : FactStatus
  majorDisasterEpidemicOrEmergencyOccurred : FactStatus
  followsEmergencyResponseLawForRequisition : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art92Outcome where
  emergencyRequisitionAuthorized : FactStatus
  reserveAndRequisitionCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art92DrugReserveAndEmergencyRequisition : LegalModel (Art92Facts → Art92Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 92) "1"
      "国家实行药品储备制度，建立中央和地方两级药品储备。")
    "国家建立中央和地方两级药品储备；发生重大灾情、疫情或其他突发事件时，须依照《突发事件应对法》规定方可紧急调用药品。"
    "无重大灾情、疫情或其他突发事件时，不得援引第2款紧急调用。"
    (fun f =>
      let reqAuth := f.majorDisasterEpidemicOrEmergencyOccurred.and
        f.followsEmergencyResponseLawForRequisition
      let ok := f.maintainsCentralAndLocalTwoTierReserves.and
        (f.majorDisasterEpidemicOrEmergencyOccurred.not.or f.followsEmergencyResponseLawForRequisition)
      ⟨reqAuth, ok⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 92) "2"
        "发生重大灾情、疫情或者其他突发事件时，依照《中华人民共和国突发事件应对法》的规定，可以紧急调用药品。")
        "第2款明确重大突发事件下依法紧急调用药品的法定前提。"
    ])
    (externalFacts := ["是否建立中央和地方两级药品储备", "是否发生重大灾情/疫情/其他突发事件", "紧急调用是否符合突发事件应对法"])

theorem art92_emergency_requisition_iff (f : Art92Facts) :
    ((art92DrugReserveAndEmergencyRequisition.expected f).emergencyRequisitionAuthorized = .established ↔
      f.majorDisasterEpidemicOrEmergencyOccurred = .established ∧
      f.followsEmergencyResponseLawForRequisition = .established) ∧
    ((art92DrugReserveAndEmergencyRequisition.expected f).emergencyRequisitionAuthorized = .negated ↔
      f.majorDisasterEpidemicOrEmergencyOccurred = .negated ∨
      f.followsEmergencyResponseLawForRequisition = .negated) := by
  simp [art92DrugReserveAndEmergencyRequisition, LegalModel.literal, fs_and_eq_established_iff, fs_and_eq_negated_iff]

/-- 第 93 条：国家基本药物制度遴选、生产储备与基本用药供给要件。 -/
@[legal_model] structure Art93Facts where
  selectedAppropriateEssentialMedicines : FactStatus
  strengthensProductionAndReserve : FactStatus
  enhancesSupplyCapacityForBasicDiseaseNeeds : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art93EssentialMedicinesSystem : LegalModel (Art93Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 93) "1"
      "国家实行基本药物制度，遴选适当数量的基本药物品种，加强组织生产和储备，提高基本药物的供给能力，满足疾病防治基本用药需求。")
    "国家实行基本药物制度，须统筹品种遴选、组织生产储备与供给能力提升以满足疾病防治基本用药需求。"
    "基本药物目录动态调整细则由国务院卫生健康等部门另行规定。"
    (fun f => FactStatus.all
      [f.selectedAppropriateEssentialMedicines, f.strengthensProductionAndReserve,
       f.enhancesSupplyCapacityForBasicDiseaseNeeds])
    (externalFacts := ["是否遴选适当数量基本药物品种", "是否加强组织生产和储备", "是否提高供给能力满足基本用药需求"])

theorem art93_essential_medicines_iff (f : Art93Facts) :
    (art93EssentialMedicinesSystem.expected f = .established ↔
      f.selectedAppropriateEssentialMedicines = .established ∧
      f.strengthensProductionAndReserve = .established ∧
      f.enhancesSupplyCapacityForBasicDiseaseNeeds = .established) ∧
    (art93EssentialMedicinesSystem.expected f = .negated ↔
      f.selectedAppropriateEssentialMedicines = .negated ∨
      f.strengthensProductionAndReserve = .negated ∨
      f.enhancesSupplyCapacityForBasicDiseaseNeeds = .negated) := by
  simp [art93EssentialMedicinesSystem, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff]

/-- 第 94 条：药品供求监测体系与短缺药品预警应对要件。 -/
@[legal_model] structure Art94Facts where
  collectsAndAnalyzesShortageSupplyDemandInfo : FactStatus
  shortageRiskDetected : FactStatus
  issuesEarlyWarningAndTakesResponseMeasures : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art94ShortageMonitoringAndWarning : LegalModel (Art94Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 94) "1"
      "国家建立药品供求监测体系，及时收集和汇总分析短缺药品供求信息，对短缺药品实行预警，采取应对措施。")
    "药品供求监测体系须及时收集汇总分析短缺药品供求信息，并在识别短缺风险时实行预警、采取应对措施。"
    "与第95条短缺药品清单管理及停产报告制度衔接。"
    (fun f =>
      f.collectsAndAnalyzesShortageSupplyDemandInfo.and
        (f.shortageRiskDetected.not.or f.issuesEarlyWarningAndTakesResponseMeasures))
    (externalFacts := ["是否及时收集汇总分析短缺药品供求信息", "是否出现短缺风险", "是否实行预警并采取应对措施"])

theorem art94_monitoring_warning_iff (f : Art94Facts) :
    (art94ShortageMonitoringAndWarning.expected f = .established ↔
      f.collectsAndAnalyzesShortageSupplyDemandInfo = .established ∧
      (f.shortageRiskDetected = .negated ∨
       f.issuesEarlyWarningAndTakesResponseMeasures = .established)) ∧
    (art94ShortageMonitoringAndWarning.expected f = .negated ↔
      f.collectsAndAnalyzesShortageSupplyDemandInfo = .negated ∨
      (f.shortageRiskDetected = .established ∧
       f.issuesEarlyWarningAndTakesResponseMeasures = .negated)) := by
  simp [art94ShortageMonitoringAndWarning, LegalModel.literal, fs_and_eq_established_iff, fs_or_eq_established_iff, fs_not_eq_established_iff, fs_and_eq_negated_iff, fs_or_eq_negated_iff, fs_not_eq_negated_iff]

/-- 第 95 条：短缺药品清单管理及持有人停止生产短缺药品强制报告要件。 -/
@[legal_model] structure Art95Facts where
  drugOnShortageDrugList : FactStatus
  mahStopsProduction : FactStatus
  reportedToStateCouncilOrProvincialDrugAdmin : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art95Outcome where
  stopProductionReportRequired : FactStatus
  mahCompliance : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art95ShortageListAndStopProductionReport : LegalModel (Art95Facts → Art95Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 95) "2"
      "药品上市许可持有人停止生产短缺药品的，应当按照规定向国务院药品监督管理部门或者省、自治区、直辖市人民政府药品监督管理部门报告。")
    "药品上市许可持有人停止生产列入短缺药品清单的药品时，必须按规定向国务院药监部门或省级药监部门报告。"
    "第1款明确国家实行短缺药品清单管理制度，具体办法由国务院卫生健康主管部门会同国务院药监部门等制定。"
    (fun f =>
      let req := f.drugOnShortageDrugList.and f.mahStopsProduction
      ⟨req, req.not.or f.reportedToStateCouncilOrProvincialDrugAdmin⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 95) "1"
        "国家实行短缺药品清单管理制度。具体办法由国务院卫生健康主管部门会同国务院药品监督管理部门等部门制定。")
        "第1款确立短缺药品清单管理制度。"
    ])
    (externalFacts := ["药品是否列入短缺药品清单", "持有人是否停止生产该药品", "是否按规定向国务院或省级药监部门报告"])

theorem art95_stop_shortage_production_requires_report (f : Art95Facts) :
    ((art95ShortageListAndStopProductionReport.expected f).mahCompliance = .established ↔
      (f.drugOnShortageDrugList = .negated ∨ f.mahStopsProduction = .negated) ∨
      f.reportedToStateCouncilOrProvincialDrugAdmin = .established) ∧
    ((art95ShortageListAndStopProductionReport.expected f).mahCompliance = .negated ↔
      (f.drugOnShortageDrugList = .established ∧ f.mahStopsProduction = .established) ∧
      f.reportedToStateCouncilOrProvincialDrugAdmin = .negated) := by
  simp [art95ShortageListAndStopProductionReport, LegalModel.literal, fs_or_eq_established_iff, fs_not_eq_established_iff, fs_and_eq_negated_iff, fs_and_eq_established_iff, fs_or_eq_negated_iff, fs_not_eq_negated_iff]

/-- 第 96 条：临床急需短缺药品及重大传染病/罕见病新药优先审评审批要件。 -/
@[legal_model] structure Art96Facts where
  isClinicallyUrgentShortageDrug : FactStatus
  isNewDrugForMajorInfectiousDisease : FactStatus
  isNewDrugForRareDisease : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art96PriorityReviewForShortageAndMajorDiseases : LegalModel (Art96Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 96) "1"
      "国家鼓励短缺药品的研制和生产，对临床急需的短缺药品、防治重大传染病和罕见病等疾病的新药予以优先审评审批。")
    "临床急需的短缺药品、防治重大传染病的新药或防治罕见病的新药，任一情形满足即可触发优先审评审批。"
    "儿童用药品优先审评审批另见第16条第3款；附条件批准见既有模块第26条。"
    (fun f => anyFactStatus
      [f.isClinicallyUrgentShortageDrug, f.isNewDrugForMajorInfectiousDisease,
       f.isNewDrugForRareDisease])
    (externalFacts := ["是否为临床急需短缺药品", "是否为防治重大传染病新药", "是否为防治罕见病新药"])

theorem art96_priority_review_iff (f : Art96Facts) :
    (art96PriorityReviewForShortageAndMajorDiseases.expected f = .established ↔
      f.isClinicallyUrgentShortageDrug = .established ∨
      f.isNewDrugForMajorInfectiousDisease = .established ∨
      f.isNewDrugForRareDisease = .established) ∧
    (art96PriorityReviewForShortageAndMajorDiseases.expected f = .negated ↔
      f.isClinicallyUrgentShortageDrug = .negated ∧
      f.isNewDrugForMajorInfectiousDisease = .negated ∧
      f.isNewDrugForRareDisease = .negated) := by
  simp [art96PriorityReviewForShortageAndMajorDiseases, LegalModel.literal, fs_any_cons_established_iff, fs_any_nil, fs_any_cons_negated_iff]

/-- 第 97 条：短缺药品出口限制/禁止、政府供应干预与企业生产供应保障义务要件。 -/
@[legal_model] structure Art97Facts where
  isShortageDrug : FactStatus
  stateCouncilRestrictsOrProhibitsExport : FactStatus
  attemptedExport : FactStatus
  enterpriseGuaranteesProductionAndSupplyAsPrescribed : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art97Outcome where
  exportBlocked : FactStatus
  exportAndSupplyCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art97ShortageExportControlAndSupplyDuty : LegalModel (Art97Facts → Art97Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 97) "1"
      "对短缺药品，国务院可以限制或者禁止出口。必要时，国务院有关部门可以采取组织生产、价格干预和扩大进口等措施，保障药品供应。")
    "国务院可对短缺药品限制或禁止出口，相关部门必要时可组织生产、价格干预和扩大进口；持有人、生产企业与经营企业须按规定保障药品生产和供应。"
    "第2款明确企业生产和供应保障法定义务。"
    (fun f =>
      let exportBlocked := f.isShortageDrug.and f.stateCouncilRestrictsOrProhibitsExport
      let exportOk := (exportBlocked.and f.attemptedExport).not
      ⟨exportBlocked, exportOk.and f.enterpriseGuaranteesProductionAndSupplyAsPrescribed⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 97) "2"
        "药品上市许可持有人、药品生产企业、药品经营企业应当按照规定保障药品的生产和供应。")
        "第2款确立持有人、生产企业与经营企业保障药品生产和供应义务。"
    ])
    (externalFacts := ["是否为短缺药品", "国务院是否采取限制或禁止出口措施", "企业是否拟出口该药品", "企业是否按规定保障药品生产和供应"])

theorem art97_export_control_iff (f : Art97Facts) :
    ((art97ShortageExportControlAndSupplyDuty.expected f).exportBlocked = .established ↔
      f.isShortageDrug = .established ∧ f.stateCouncilRestrictsOrProhibitsExport = .established) ∧
    ((art97ShortageExportControlAndSupplyDuty.expected f).exportBlocked = .negated ↔
      f.isShortageDrug = .negated ∨ f.stateCouncilRestrictsOrProhibitsExport = .negated) := by
  simp [art97ShortageExportControlAndSupplyDuty, LegalModel.literal, fs_and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 全输出字段三态普遍刻画定理（第 84 至 97 条） -/

theorem art84_to_art97_full_tristate_spec
    (f84 : Art84Facts) (f85 : Art85Facts) (f86 : Art86Facts) (f87 : Art87Facts)
    (f88 : Art88Facts) (f89 : Art89Facts) (f90 : Art90Facts) (f91 : Art91Facts)
    (f92 : Art92Facts) (f93 : Art93Facts) (f94 : Art94Facts) (f95 : Art95Facts)
    (f96 : Art96Facts) (f97 : Art97Facts) :
    (art84DrugPriceSupervision.expected f84 = .negated ↔
      f84.monitorsDrugPricesAndSurveysCost = .negated ∨
      f84.investigatesPriceMonopolyAndPriceGouging = .negated ∨
      f84.maintainsOrderlyDrugPricing = .negated) ∧
    ((art85MarketRegulatedPricing.expected f85).prohibitedPricingConduct = .negated ↔
      f85.engagesInProfiteering = .negated ∧ f85.engagesInPriceMonopoly = .negated ∧
      f85.engagesInPriceFraud = .negated) ∧
    ((art85MarketRegulatedPricing.expected f85).pricingCompliant = .established ↔
      (f85.marketRegulatedPriceDrug = .negated ∨
       f85.pricedFairlyReasonablyInGoodFaithAndQualityCommensurate = .established) ∧
      f85.compliesWithPricingRulesAndMarksRetailPrice = .established ∧
      f85.engagesInProfiteering = .negated ∧ f85.engagesInPriceMonopoly = .negated ∧
      f85.engagesInPriceFraud = .negated) ∧
    ((art85MarketRegulatedPricing.expected f85).pricingCompliant = .negated ↔
      (f85.marketRegulatedPriceDrug = .established ∧
       f85.pricedFairlyReasonablyInGoodFaithAndQualityCommensurate = .negated) ∨
      f85.compliesWithPricingRulesAndMarksRetailPrice = .negated ∨
      f85.engagesInProfiteering = .established ∨ f85.engagesInPriceMonopoly = .established ∨
      f85.engagesInPriceFraud = .established) ∧
    (art86PriceAndVolumeReporting.expected f86 = .negated ↔
      f86.isCoveredEntity = .established ∧
      (f86.providesActualPurchaseSalePrices = .negated ∨
       f86.providesActualPurchaseSaleQuantities = .negated ∨
       f86.submittedLawfullyToPricingAuthority = .negated)) ∧
    (art87MedicalInstPriceDisclosure.expected f87 = .negated ↔
      f87.providesPatientDrugPriceList = .negated ∨
      f87.truthfullyPublishesCommonDrugPrices = .negated ∨
      f87.strengthensRationalMedicationManagement = .negated) ∧
    ((art88CommercialBriberyProhibition.expected f88).briberyViolationOccurred = .negated ↔
      f88.entityGivesOrReceivesKickbackInProcurement = .negated ∧
      f88.supplierOrAgentGivesPropertyToHospitalStaff = .negated ∧
      f88.hospitalStaffReceivesPropertyFromSupplierOrAgent = .negated) ∧
    ((art88CommercialBriberyProhibition.expected f88).antiBriberyCompliant =
      (art88CommercialBriberyProhibition.expected f88).briberyViolationOccurred.not) ∧
    ((art89DrugAdPreApproval.expected f89).publicationPermitted = .established ↔
      f89.isDrugAdvertisement = .negated ∨ f89.approvedByProvincialAdReviewAuthority = .established) ∧
    ((art89DrugAdPreApproval.expected f89).publicationPermitted = .negated ↔
      f89.isDrugAdvertisement = .established ∧ f89.approvedByProvincialAdReviewAuthority = .negated) ∧
    ((art89DrugAdPreApproval.expected f89).unapprovedPublicationViolation = .negated ↔
      f89.isDrugAdvertisement = .negated ∨ f89.approvedByProvincialAdReviewAuthority = .established ∨
      f89.publishedAdvertisement = .negated) ∧
    (art90DrugAdContentRestrictions.expected f90 = .established ↔
      (f90.isDrugAdvertisement = .negated ∨
       (f90.contentTrueLawfulBasedOnApprovedInsertNoFalsehood = .established ∧
        f90.containsEfficacyOrSafetyAssertionOrGuarantee = .negated ∧
        f90.usesProhibitedEndorserNameOrImage = .negated)) ∧
      (f90.isDrugAdvertisement = .established ∨ f90.nonDrugAdContainsDrugPromotion = .negated)) ∧
    (art90DrugAdContentRestrictions.expected f90 = .negated ↔
      (f90.isDrugAdvertisement = .established ∧
       (f90.contentTrueLawfulBasedOnApprovedInsertNoFalsehood = .negated ∨
        f90.containsEfficacyOrSafetyAssertionOrGuarantee = .established ∨
        f90.usesProhibitedEndorserNameOrImage = .established)) ∨
      (f90.isDrugAdvertisement = .negated ∧ f90.nonDrugAdContainsDrugPromotion = .established)) ∧
    (art91SupplementaryPriceAndAdLaws.expected f91 = .negated ↔
      f91.isDrugPriceOrAdMatter = .established ∧ f91.expresslyStipulatedInThisLaw = .negated ∧
      f91.compliesWithPriceAntiMonopolyUnfairCompAdLaws = .negated) ∧
    ((art92DrugReserveAndEmergencyRequisition.expected f92).emergencyRequisitionAuthorized = .negated ↔
      f92.majorDisasterEpidemicOrEmergencyOccurred = .negated ∨
      f92.followsEmergencyResponseLawForRequisition = .negated) ∧
    ((art92DrugReserveAndEmergencyRequisition.expected f92).reserveAndRequisitionCompliant = .established ↔
      f92.maintainsCentralAndLocalTwoTierReserves = .established ∧
      (f92.majorDisasterEpidemicOrEmergencyOccurred = .negated ∨
       f92.followsEmergencyResponseLawForRequisition = .established)) ∧
    ((art92DrugReserveAndEmergencyRequisition.expected f92).reserveAndRequisitionCompliant = .negated ↔
      f92.maintainsCentralAndLocalTwoTierReserves = .negated ∨
      (f92.majorDisasterEpidemicOrEmergencyOccurred = .established ∧
       f92.followsEmergencyResponseLawForRequisition = .negated)) ∧
    (art93EssentialMedicinesSystem.expected f93 = .negated ↔
      f93.selectedAppropriateEssentialMedicines = .negated ∨
      f93.strengthensProductionAndReserve = .negated ∨
      f93.enhancesSupplyCapacityForBasicDiseaseNeeds = .negated) ∧
    (art94ShortageMonitoringAndWarning.expected f94 = .negated ↔
      f94.collectsAndAnalyzesShortageSupplyDemandInfo = .negated ∨
      (f94.shortageRiskDetected = .established ∧
       f94.issuesEarlyWarningAndTakesResponseMeasures = .negated)) ∧
    ((art95ShortageListAndStopProductionReport.expected f95).stopProductionReportRequired = .established ↔
      f95.drugOnShortageDrugList = .established ∧ f95.mahStopsProduction = .established) ∧
    ((art95ShortageListAndStopProductionReport.expected f95).stopProductionReportRequired = .negated ↔
      f95.drugOnShortageDrugList = .negated ∨ f95.mahStopsProduction = .negated) ∧
    ((art95ShortageListAndStopProductionReport.expected f95).mahCompliance = .negated ↔
      f95.drugOnShortageDrugList = .established ∧ f95.mahStopsProduction = .established ∧
      f95.reportedToStateCouncilOrProvincialDrugAdmin = .negated) ∧
    (art96PriorityReviewForShortageAndMajorDiseases.expected f96 = .negated ↔
      f96.isClinicallyUrgentShortageDrug = .negated ∧
      f96.isNewDrugForMajorInfectiousDisease = .negated ∧
      f96.isNewDrugForRareDisease = .negated) ∧
    ((art97ShortageExportControlAndSupplyDuty.expected f97).exportBlocked = .negated ↔
      f97.isShortageDrug = .negated ∨ f97.stateCouncilRestrictsOrProhibitsExport = .negated) ∧
    ((art97ShortageExportControlAndSupplyDuty.expected f97).exportAndSupplyCompliant = .established ↔
      ((f97.isShortageDrug = .negated ∨ f97.stateCouncilRestrictsOrProhibitsExport = .negated) ∨
       f97.attemptedExport = .negated) ∧
      f97.enterpriseGuaranteesProductionAndSupplyAsPrescribed = .established) ∧
    ((art97ShortageExportControlAndSupplyDuty.expected f97).exportAndSupplyCompliant = .negated ↔
      (f97.isShortageDrug = .established ∧ f97.stateCouncilRestrictsOrProhibitsExport = .established ∧
       f97.attemptedExport = .established) ∨
      f97.enterpriseGuaranteesProductionAndSupplyAsPrescribed = .negated) := by
  simp [art84DrugPriceSupervision, art85MarketRegulatedPricing,
    art86PriceAndVolumeReporting, art87MedicalInstPriceDisclosure,
    art88CommercialBriberyProhibition, art89DrugAdPreApproval,
    art90DrugAdContentRestrictions, art91SupplementaryPriceAndAdLaws,
    art92DrugReserveAndEmergencyRequisition, art93EssentialMedicinesSystem,
    art94ShortageMonitoringAndWarning, art95ShortageListAndStopProductionReport,
    art96PriorityReviewForShortageAndMajorDiseases, art97ShortageExportControlAndSupplyDuty,
    LegalModel.literal,
    fs_all_cons_established_iff, fs_all_cons_negated_iff, fs_all_nil_established, fs_all_nil_negated,
    fs_any_cons_established_iff, fs_any_cons_negated_iff, fs_any_nil_established, fs_any_nil_negated,
    fs_and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff,
    and_assoc, or_assoc]

end CnLaw.Semantics.Administrative.DrugAdministrationDisjoint.PricingAdvertisingAndSupply
