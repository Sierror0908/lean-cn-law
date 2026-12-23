import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Administrative.DrugAdministrationDisjoint.Common

/-!
# 《中华人民共和国药品管理法》第三章 药品上市许可持有人（未认领条款：第 30 至 32、34 至 40 条）

- **正式法名**：《中华人民共和国药品管理法》（全国目录 `cn_04_007`）
- **版本与施行**：2019 年 8 月 26 日修订，2019 年 12 月 1 日施行（版本键 `2019-12-01`；
  原文逐字核对固定镜像 `lexifina/china-law@8cfb75cfc5/法律/药品管理法`）。
- **已建模条款**：第三章未覆盖的 10 条（第 30 至 32 条、第 34 至 40 条）。
  第 33 条已由主干既有模块 `CnLaw.Semantics.Administrative.DrugAdministration.MarketAccess` 覆盖，本模块严格隔离不重复登记。
- **阅读导航**：
  1. 第 30 至 32 条：持有人定义与全链条/法定代表人全面负责制、质量保证体系与受托方定期审核、
     自行生产与委托生产双轨条件及五类特殊药品禁止委托生产与国务院药监部门另有规定例外；
  2. 第 34 至 37 条：持有人自行销售（批发免另领经营许可证但须符第 52 条条件、零售须领经营许可证）与委托销售、
     委托储存运输评估签约监督、四类主体药品追溯制度、年度报告向省级药监部门报送；
  3. 第 38 至 40 条：境外持有人指定境内企业法人履责并承担连带责任、中药饮片生产企业履行持有人相关义务、
     经国务院药监部门批准转让药品上市许可及受让方能力要件。
-/

namespace CnLaw.Semantics.Administrative.DrugAdministrationDisjoint.MarketingAuthorizationHolder

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.LegalModel
open CnLaw.Semantics.Administrative.DrugAdministrationDisjoint

/-! ## 第 30 至 32 条：持有人主体资格、质量体系与委托生产禁令 -/

/-- 第 30 条：药品上市许可持有人定义及法定代表人/主要负责人全面质量负责要件。 -/
@[legal_model] structure Art30Facts where
  obtainedDrugRegistrationCertificate : FactStatus
  isEnterpriseOrDrugResearchInstitution : FactStatus
  assumesLifecycleStatutoryLiability : FactStatus
  legalRepAndPrincipalLeadFullQualityResponsibility : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art30Outcome where
  qualifiesAsMah : FactStatus
  governanceAndLiabilityCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art30MahStatusAndLiability : LegalModel (Art30Facts → Art30Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 30) "1"
      "药品上市许可持有人是指取得药品注册证书的企业或者药品研制机构等。")
    "取得药品注册证书的企业或药品研制机构等为药品上市许可持有人，须对全生命周期环节依法担责，其法定代表人、主要负责人对药品质量全面负责。"
    "第2款同时保留其他从事研制、生产、经营、储存、运输、使用单位和个人的相应法律责任。"
    (fun f =>
      let isMah := f.obtainedDrugRegistrationCertificate.and f.isEnterpriseOrDrugResearchInstitution
      let compliant := FactStatus.all
        [isMah, f.assumesLifecycleStatutoryLiability,
         f.legalRepAndPrincipalLeadFullQualityResponsibility]
      ⟨isMah, compliant⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 30) "2"
        "药品上市许可持有人应当依照本法规定，对药品的非临床研究、临床试验、生产经营、上市后研究、不良反应监测及报告与处理等承担责任。其他从事药品研制、生产、经营、储存、运输、使用等活动的单位和个人依法承担相应责任。")
        "第2款明确持有人全过程法定责任及其他环节主体相应责任。",
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 30) "3"
        "药品上市许可持有人的法定代表人、主要负责人对药品质量全面负责。")
        "第3款确立持有人法定代表人、主要负责人全面质量责任。"
    ])
    (externalFacts := ["是否取得药品注册证书", "是否为企业或药品研制机构等", "是否承担全周期法定责任", "法定代表人/主要负责人是否履行全面质量责任"])

theorem art30_mah_status_iff (f : Art30Facts) :
    ((art30MahStatusAndLiability.expected f).qualifiesAsMah = .established ↔
      f.obtainedDrugRegistrationCertificate = .established ∧
      f.isEnterpriseOrDrugResearchInstitution = .established) ∧
    ((art30MahStatusAndLiability.expected f).qualifiesAsMah = .negated ↔
      f.obtainedDrugRegistrationCertificate = .negated ∨
      f.isEnterpriseOrDrugResearchInstitution = .negated) := by
  simp [art30MahStatusAndLiability, LegalModel.literal, fs_and_eq_established_iff, fs_and_eq_negated_iff]

/-- 第 31 条：持有人质量保证体系、独立质量管理人员及受托企业定期审核要件。 -/
@[legal_model] structure Art31Facts where
  establishedQualityAssuranceSystem : FactStatus
  dedicatedStaffIndependentlyManageQuality : FactStatus
  usesEntrustedManufacturerOrDistributor : FactStatus
  periodicallyAuditsEntrusteeQms : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art31MahQualityAssuranceAndAudit : LegalModel (Art31Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 31) "1"
      "药品上市许可持有人应当建立药品质量保证体系，配备专门人员独立负责药品质量管理。")
    "持有人须建立药品质量保证体系并配备专门人员独立负责质量管理；委托生产或经营的，还须对受托企业质量管理体系定期审核监督。"
    "未委托生产或经营时不触发第2款受托方定期审核义务。"
    (fun f =>
      let auditOk := f.usesEntrustedManufacturerOrDistributor.not.or f.periodicallyAuditsEntrusteeQms
      FactStatus.all
        [f.establishedQualityAssuranceSystem, f.dedicatedStaffIndependentlyManageQuality, auditOk])
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 31) "2"
        "药品上市许可持有人应当对受托药品生产企业、药品经营企业的质量管理体系进行定期审核，监督其持续具备质量保证和控制能力。")
        "第2款明确持有人对受托生产、经营企业质量管理体系的定期审核监督义务。"
    ])
    (externalFacts := ["是否建立药品质量保证体系", "是否配备独立专门质量管理人员", "是否存在受托生产/经营企业", "是否对受托企业定期审核"])

theorem art31_entrusted_requires_audit (f : Art31Facts) :
    (art31MahQualityAssuranceAndAudit.expected f = .established ↔
      f.establishedQualityAssuranceSystem = .established ∧
      f.dedicatedStaffIndependentlyManageQuality = .established ∧
      (f.usesEntrustedManufacturerOrDistributor = .negated ∨
       f.periodicallyAuditsEntrusteeQms = .established)) ∧
    (art31MahQualityAssuranceAndAudit.expected f = .negated ↔
      f.establishedQualityAssuranceSystem = .negated ∨
      f.dedicatedStaffIndependentlyManageQuality = .negated ∨
      (f.usesEntrustedManufacturerOrDistributor = .established ∧
       f.periodicallyAuditsEntrusteeQms = .negated)) := by
  simp [art31MahQualityAssuranceAndAudit, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_or_eq_established_iff, fs_not_eq_established_iff, fs_all_cons_negated_iff, fs_or_eq_negated_iff, fs_not_eq_negated_iff]

/-- 第 32 条：持有人生产方式枚举。 -/
@[legal_model, legal_non_action] inductive Art32ProductionMode where
  | selfManufactured
  | entrustedManufacturing
  deriving DecidableEq, Repr

@[legal_model] def art32ProductionModes : LegalModel (List Art32ProductionMode) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 32) "1"
      "药品上市许可持有人可以自行生产药品，也可以委托药品生产企业生产。")
    "第32条第1款确立持有人自行生产与委托生产两种生产方式。"
    "两种方式适用不同的许可与委托协议规则。"
    [.selfManufactured, .entrustedManufacturing]

@[legal_model] def art32ProductionModeTerms : LegalModel.EnumerationMapping art32ProductionModes :=
  art32ProductionModes.mapAtoms [
    ("自行生产药品", .selfManufactured),
    ("委托药品生产企业生产", .entrustedManufacturing)
  ]

/-- 第 32 条第 4 款禁止委托生产的五类特殊管理药品枚举。 -/
@[legal_model, legal_non_action] inductive Art32RestrictedCategory where
  | bloodProduct
  | narcoticDrug
  | psychotropicDrug
  | medicalToxicDrug
  | pharmaceuticalPrecursorChemical
  deriving DecidableEq, Repr

@[legal_model] def art32RestrictedCategories : LegalModel (List Art32RestrictedCategory) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 32) "4"
      "血液制品、麻醉药品、精神药品、医疗用毒性药品、药品类易制毒化学品不得委托生产；但是，国务院药品监督管理部门另有规定的除外。")
    "第32条第4款明列五类禁止委托生产的特殊管理药品类别。"
    "国务院药品监督管理部门另有规定的除外。"
    [.bloodProduct, .narcoticDrug, .psychotropicDrug,
     .medicalToxicDrug, .pharmaceuticalPrecursorChemical]

@[legal_model] def art32RestrictedCategoryTerms : LegalModel.EnumerationMapping art32RestrictedCategories :=
  art32RestrictedCategories.mapAtoms [
    ("血液制品", .bloodProduct),
    ("麻醉药品", .narcoticDrug),
    ("精神药品", .psychotropicDrug),
    ("医疗用毒性药品", .medicalToxicDrug),
    ("药品类易制毒化学品", .pharmaceuticalPrecursorChemical)
  ]

/-- 第 32 条：持有人自行生产、委托生产及五类特殊药品禁止委托生产要件（`restrictedCategory = none` 表示一般非受限药品）。 -/
@[legal_model] structure Art32Facts where
  mode : Art32ProductionMode
  restrictedCategory : Option Art32RestrictedCategory
  mahHoldsManufacturingLicense : FactStatus
  entrusteeQualifiedManufacturer : FactStatus
  signedEntrustmentAndQualityAgreementsAndPerforms : FactStatus
  stateCouncilDrugAdminProvidesException : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art32Outcome where
  entrustmentProhibited : FactStatus
  productionArrangementLawful : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art32MahManufacturingAndEntrustment : LegalModel (Art32Facts → Art32Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 32) "1"
      "药品上市许可持有人可以自行生产药品，也可以委托药品生产企业生产。")
    "持有人自行生产须依法取得药品生产许可证；委托生产须委托符合条件的生产企业并签订履行委托协议和质量协议，且血液制品、麻醉药品、精神药品、医疗用毒性药品、药品类易制毒化学品除非国务院药监部门另有规定，一律禁止委托生产。"
    "第3款规定国务院药监部门制定药品委托生产质量协议指南；五类特殊药品在自行生产模式下不触发第4款委托生产禁令。"
    (fun f =>
      let isRestricted :=
        match f.restrictedCategory with
        | none => FactStatus.negated
        | some _ => FactStatus.established
      let prohibited :=
        match f.mode with
        | .selfManufactured => FactStatus.negated
        | .entrustedManufacturing => isRestricted.and f.stateCouncilDrugAdminProvidesException.not
      let lawful :=
        match f.mode with
        | .selfManufactured => f.mahHoldsManufacturingLicense
        | .entrustedManufacturing =>
          FactStatus.all
            [prohibited.not, f.entrusteeQualifiedManufacturer,
             f.signedEntrustmentAndQualityAgreementsAndPerforms]
      ⟨prohibited, lawful⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 32) "2"
        "药品上市许可持有人自行生产药品的，应当依照本法规定取得药品生产许可证；委托生产的，应当委托符合条件的药品生产企业。药品上市许可持有人和受托生产企业应当签订委托协议和质量协议，并严格履行协议约定的义务。")
        "第2款明确自行生产领证与委托生产资质及双协议要件。",
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 32) "3"
        "国务院药品监督管理部门制定药品委托生产质量协议指南，指导、监督药品上市许可持有人和受托生产企业履行药品质量保证义务。")
        "第3款规定委托生产质量协议指南制定职责。",
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 32) "4"
        "血液制品、麻醉药品、精神药品、医疗用毒性药品、药品类易制毒化学品不得委托生产；但是，国务院药品监督管理部门另有规定的除外。")
        "第4款确立五类特殊药品禁止委托生产红线及国务院药监部门另有规定但书。"
    ])
    (externalFacts := ["自行生产或委托生产模式", "药品是否属五类禁止委托品种", "持有人是否持生产许可证", "受托方是否具备资质并签订履行双协议", "国务院药监部门是否另有允许委托规定"])

theorem art32_restricted_entrustment_blocked_unless_state_council_exception :
    (art32MahManufacturingAndEntrustment.expected
      ⟨.entrustedManufacturing, some .bloodProduct, .negated, .established, .established, .negated⟩).entrustmentProhibited = .established ∧
    (art32MahManufacturingAndEntrustment.expected
      ⟨.entrustedManufacturing, some .bloodProduct, .negated, .established, .established, .negated⟩).productionArrangementLawful = .negated ∧
    (art32MahManufacturingAndEntrustment.expected
      ⟨.entrustedManufacturing, some .bloodProduct, .negated, .established, .established, .established⟩).productionArrangementLawful = .established ∧
    (art32MahManufacturingAndEntrustment.expected
      ⟨.selfManufactured, some .bloodProduct, .established, .negated, .negated, .negated⟩).productionArrangementLawful = .established := by
  decide

/-! ## 第 34 至 37 条：持有人销售模式分流、委托储运、追溯与年度报告 -/

/-- 第 34 条：持有人药品销售模式枚举。 -/
@[legal_model, legal_non_action] inductive Art34SaleMode where
  | selfWholesaleOwnRegisteredDrug
  | selfRetail
  | entrustedSale
  deriving DecidableEq, Repr

@[legal_model] def art34SaleModes : LegalModel (List Art34SaleMode) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 34) "1"
      "药品上市许可持有人可以自行销售其取得药品注册证书的药品，也可以委托药品经营企业销售。药品上市许可持有人从事药品零售活动的，应当取得药品经营许可证。")
    "第34条第1款区分持有人自行批发销售注册药品、从事药品零售活动与委托药品经营企业销售三种渠道。"
    "仅从事药品零售活动时强制要求持有人取得药品经营许可证。"
    [.selfWholesaleOwnRegisteredDrug, .selfRetail, .entrustedSale]

@[legal_model] def art34SaleModeTerms : LegalModel.EnumerationMapping art34SaleModes :=
  art34SaleModes.mapAtoms [
    ("自行销售其取得药品注册证书的药品", .selfWholesaleOwnRegisteredDrug),
    ("从事药品零售活动", .selfRetail),
    ("委托药品经营企业销售", .entrustedSale)
  ]

/-- 第 34 条：持有人自行批发、自行零售与委托销售分流要件。 -/
@[legal_model] structure Art34Facts where
  mode : Art34SaleMode
  holdsRegistrationCertForThisDrug : FactStatus
  meetsArt52SubstantiveConditions : FactStatus
  holdsDrugDistributionLicense : FactStatus
  entrusteeQualifiedDistributor : FactStatus
  signedAndPerformsEntrustmentAgreement : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art34Outcome where
  distributionLicenseRequired : FactStatus
  saleArrangementLawful : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art34MahSalesChannels : LegalModel (Art34Facts → Art34Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 34) "1"
      "药品上市许可持有人可以自行销售其取得药品注册证书的药品，也可以委托药品经营企业销售。药品上市许可持有人从事药品零售活动的，应当取得药品经营许可证。")
    "持有人自行批发销售其取得注册证书的药品，须具备第52条规定条件但免另行取得药品经营许可证；持有人从事药品零售的必须取得药品经营许可证；委托销售须委托符合条件的药品经营企业并签订履行委托协议。"
    "本条与第51条第1款一般主体批发须领证规则构成持有人自销批发豁免的不对称制度，见 DistributionAndImport 中跨条定理。"
    (fun f =>
      match f.mode with
      | .selfWholesaleOwnRegisteredDrug =>
        ⟨.negated, f.holdsRegistrationCertForThisDrug.and f.meetsArt52SubstantiveConditions⟩
      | .selfRetail =>
        ⟨.established, FactStatus.all
          [f.holdsRegistrationCertForThisDrug, f.meetsArt52SubstantiveConditions,
           f.holdsDrugDistributionLicense]⟩
      | .entrustedSale =>
        ⟨.negated, FactStatus.all
          [f.holdsRegistrationCertForThisDrug, f.entrusteeQualifiedDistributor,
           f.signedAndPerformsEntrustmentAgreement]⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 34) "2"
        "药品上市许可持有人自行销售药品的，应当具备本法第五十二条规定的条件；委托销售的，应当委托符合条件的药品经营企业。药品上市许可持有人和受托经营企业应当签订委托协议，并严格履行协议约定的义务。")
        "第2款明确持有人自行销售须符合第52条条件及委托销售资质与协议义务。"
    ])
    (externalFacts := ["销售模式（自销批发/自销零售/委托销售）", "是否持有该药品注册证书", "是否具备第52条条件", "是否取得药品经营许可证", "受托经营企业是否合资格并签约履约"])

theorem art34_retail_requires_license_while_self_wholesale_does_not :
    (art34MahSalesChannels.expected
      ⟨.selfWholesaleOwnRegisteredDrug, .established, .established, .negated, .negated, .negated⟩).saleArrangementLawful = .established ∧
    (art34MahSalesChannels.expected
      ⟨.selfRetail, .established, .established, .negated, .negated, .negated⟩).saleArrangementLawful = .negated ∧
    (art34MahSalesChannels.expected
      ⟨.selfRetail, .established, .established, .established, .negated, .negated⟩).saleArrangementLawful = .established := by
  decide

/-- 第 35 条：委托储存、运输药品评估签约监督要件。 -/
@[legal_model] structure Art35Facts where
  entrustsStorageOrTransport : FactStatus
  assessedEntrusteeQaAndRiskCapability : FactStatus
  signedAgreementSpecifyingLiabilityAndSop : FactStatus
  supervisesEntrustee : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art35EntrustedStorageAndTransport : LegalModel (Art35Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 35) "1"
      "药品上市许可持有人、药品生产企业、药品经营企业委托储存、运输药品的，应当对受托方的质量保证能力和风险管理能力进行评估，与其签订委托协议，约定药品质量责任、操作规程等内容，并对受托方进行监督。")
    "持有人、药品生产企业或药品经营企业委托储存、运输药品的，须同时完成受托方能力评估、签订含质量责任与操作规程的委托协议及持续监督三项义务。"
    "明知假劣药等违法药品而提供储运便利的独立罚则另见第120条（另案专题覆盖，本专题不重复建模）。"
    (fun f =>
      f.entrustsStorageOrTransport.not.or
        (FactStatus.all
          [f.assessedEntrusteeQaAndRiskCapability,
           f.signedAgreementSpecifyingLiabilityAndSop,
           f.supervisesEntrustee]))
    (externalFacts := ["是否委托储存或运输药品", "是否评估受托方质量保证与风险管理能力", "是否签订含质量责任与操作规程的协议", "是否监督受托方"])

theorem art35_entrusted_logistics_iff (f : Art35Facts) :
    (art35EntrustedStorageAndTransport.expected f = .established ↔
      f.entrustsStorageOrTransport = .negated ∨
      (f.assessedEntrusteeQaAndRiskCapability = .established ∧
       f.signedAgreementSpecifyingLiabilityAndSop = .established ∧
       f.supervisesEntrustee = .established)) ∧
    (art35EntrustedStorageAndTransport.expected f = .negated ↔
      f.entrustsStorageOrTransport = .established ∧
      (f.assessedEntrusteeQaAndRiskCapability = .negated ∨
       f.signedAgreementSpecifyingLiabilityAndSop = .negated ∨
       f.supervisesEntrustee = .negated)) := by
  simp [art35EntrustedStorageAndTransport, LegalModel.literal, fs_or_eq_established_iff, fs_not_eq_established_iff, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff, fs_or_eq_negated_iff, fs_not_eq_negated_iff]

/-- 第 36 条：四类主体药品追溯制度实施要件。 -/
@[legal_model] structure Art36Facts where
  isCoveredEntity : FactStatus
  establishedAndImplementedTraceabilitySystem : FactStatus
  providesTraceabilityInfoAsPrescribed : FactStatus
  guaranteesDrugTraceability : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art36EntityTraceabilityDuty : LegalModel (Art36Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 36) "1"
      "药品上市许可持有人、药品生产企业、药品经营企业和医疗机构应当建立并实施药品追溯制度，按照规定提供追溯信息，保证药品可追溯。")
    "持有人、药品生产企业、药品经营企业和医疗机构均须建立并实施药品追溯制度、按规定提供追溯信息并保证药品可追溯。"
    "未按规定建立实施追溯制度的罚则见第127条第3项。"
    (fun f =>
      f.isCoveredEntity.not.or
        (FactStatus.all
          [f.establishedAndImplementedTraceabilitySystem,
           f.providesTraceabilityInfoAsPrescribed,
           f.guaranteesDrugTraceability]))
    (externalFacts := ["主体是否为持有人/生产企业/经营企业/医疗机构", "是否建立并实施追溯制度", "是否按规定提供追溯信息并保证可追溯"])

theorem art36_traceability_duty_iff (f : Art36Facts) :
    (art36EntityTraceabilityDuty.expected f = .established ↔
      f.isCoveredEntity = .negated ∨
      (f.establishedAndImplementedTraceabilitySystem = .established ∧
       f.providesTraceabilityInfoAsPrescribed = .established ∧
       f.guaranteesDrugTraceability = .established)) ∧
    (art36EntityTraceabilityDuty.expected f = .negated ↔
      f.isCoveredEntity = .established ∧
      (f.establishedAndImplementedTraceabilitySystem = .negated ∨
       f.providesTraceabilityInfoAsPrescribed = .negated ∨
       f.guaranteesDrugTraceability = .negated)) := by
  simp [art36EntityTraceabilityDuty, LegalModel.literal, fs_or_eq_established_iff, fs_not_eq_established_iff, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff, fs_or_eq_negated_iff, fs_not_eq_negated_iff]

/-- 第 37 条：持有人年度报告制度要件。 -/
@[legal_model] structure Art37Facts where
  establishedAnnualReportSystem : FactStatus
  reportsProductionSalesPostMarketAndRiskAnnually : FactStatus
  submittedToProvincialDrugAdmin : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art37AnnualReportDuty : LegalModel (Art37Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 37) "1"
      "药品上市许可持有人应当建立年度报告制度，每年将药品生产销售、上市后研究、风险管理等情况按照规定向省、自治区、直辖市人民政府药品监督管理部门报告。")
    "持有人须建立年度报告制度，每年按规定将生产销售、上市后研究、风险管理等情况向省级药品监督管理部门报告。"
    "未按规定提交年度报告的罚则见第127条第4项。"
    (fun f => FactStatus.all
      [f.establishedAnnualReportSystem, f.reportsProductionSalesPostMarketAndRiskAnnually,
       f.submittedToProvincialDrugAdmin])
    (externalFacts := ["是否建立年度报告制度", "是否每年报告生产销售/上市后研究/风险管理情况", "是否向省级药监部门报告"])

theorem art37_annual_report_iff (f : Art37Facts) :
    (art37AnnualReportDuty.expected f = .established ↔
      f.establishedAnnualReportSystem = .established ∧
      f.reportsProductionSalesPostMarketAndRiskAnnually = .established ∧
      f.submittedToProvincialDrugAdmin = .established) ∧
    (art37AnnualReportDuty.expected f = .negated ↔
      f.establishedAnnualReportSystem = .negated ∨
      f.reportsProductionSalesPostMarketAndRiskAnnually = .negated ∨
      f.submittedToProvincialDrugAdmin = .negated) := by
  simp [art37AnnualReportDuty, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff]

/-! ## 第 38 至 40 条：境外持有人境内连带责任、中药饮片义务与许可转让 -/

/-- 第 38 条：境外持有人指定境内企业法人履责与连带责任要件。 -/
@[legal_model] structure Art38Facts where
  mahIsOverseasEnterprise : FactStatus
  designatedDomesticEnterpriseLegalPerson : FactStatus
  designeeFulfillsMahObligations : FactStatus
  designeeBearsJointAndSeveralLiability : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art38Outcome where
  domesticDesigneeRequired : FactStatus
  complianceStatus : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art38OverseasMahDomesticDesignee : LegalModel (Art38Facts → Art38Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 38) "1"
      "药品上市许可持有人为境外企业的，应当由其指定的在中国境内的企业法人履行药品上市许可持有人义务，与药品上市许可持有人承担连带责任。")
    "境外企业担任药品上市许可持有人时，必须指定中国境内企业法人履行持有人义务并与境外持有人承担连带责任。"
    "境内指定企业法人未依法履责的行政责任归属直接适用持有人法律责任规定，见第136条。"
    (fun f =>
      let req := f.mahIsOverseasEnterprise
      let ok := req.not.or
        (FactStatus.all
          [f.designatedDomesticEnterpriseLegalPerson,
           f.designeeFulfillsMahObligations,
           f.designeeBearsJointAndSeveralLiability])
      ⟨req, ok⟩)
    (externalFacts := ["持有人是否为境外企业", "是否指定中国境内企业法人", "境内法人是否履行持有人义务并承担连带责任"])

theorem art38_overseas_mah_requires_joint_liable_domestic_designee (f : Art38Facts) :
    ((art38OverseasMahDomesticDesignee.expected f).complianceStatus = .established ↔
      f.mahIsOverseasEnterprise = .negated ∨
      (f.designatedDomesticEnterpriseLegalPerson = .established ∧
       f.designeeFulfillsMahObligations = .established ∧
       f.designeeBearsJointAndSeveralLiability = .established)) ∧
    ((art38OverseasMahDomesticDesignee.expected f).complianceStatus = .negated ↔
      f.mahIsOverseasEnterprise = .established ∧
      (f.designatedDomesticEnterpriseLegalPerson = .negated ∨
       f.designeeFulfillsMahObligations = .negated ∨
       f.designeeBearsJointAndSeveralLiability = .negated)) := by
  simp [art38OverseasMahDomesticDesignee, LegalModel.literal, fs_or_eq_established_iff, fs_not_eq_established_iff, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff, fs_or_eq_negated_iff, fs_not_eq_negated_iff]

/-- 第 39 条：中药饮片生产企业履行持有人相关义务要件。 -/
@[legal_model] structure Art39Facts where
  isDecoctionPieceManufacturer : FactStatus
  fulfillsRelevantMahObligations : FactStatus
  managesFullProductionAndSalesProcess : FactStatus
  establishedDecoctionTraceabilitySystem : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art39DecoctionPieceManufacturerDuties : LegalModel (Art39Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 39) "1"
      "中药饮片生产企业履行药品上市许可持有人的相关义务，对中药饮片生产、销售实行全过程管理，建立中药饮片追溯体系，保证中药饮片安全、有效、可追溯。")
    "中药饮片生产企业虽在未列入审批目录时免领注册证书（第24条），但仍须履行持有人相关义务，实行生产销售全过程管理并建立中药饮片追溯体系。"
    "中药饮片炮制标准规则见第44条第2款。"
    (fun f =>
      f.isDecoctionPieceManufacturer.not.or
        (FactStatus.all
          [f.fulfillsRelevantMahObligations, f.managesFullProductionAndSalesProcess,
           f.establishedDecoctionTraceabilitySystem]))
    (externalFacts := ["是否为中药饮片生产企业", "是否履行持有人相关义务", "是否实行生产销售全过程管理", "是否建立中药饮片追溯体系"])

theorem art39_decoction_piece_duties_iff (f : Art39Facts) :
    (art39DecoctionPieceManufacturerDuties.expected f = .established ↔
      f.isDecoctionPieceManufacturer = .negated ∨
      (f.fulfillsRelevantMahObligations = .established ∧
       f.managesFullProductionAndSalesProcess = .established ∧
       f.establishedDecoctionTraceabilitySystem = .established)) ∧
    (art39DecoctionPieceManufacturerDuties.expected f = .negated ↔
      f.isDecoctionPieceManufacturer = .established ∧
      (f.fulfillsRelevantMahObligations = .negated ∨
       f.managesFullProductionAndSalesProcess = .negated ∨
       f.establishedDecoctionTraceabilitySystem = .negated)) := by
  simp [art39DecoctionPieceManufacturerDuties, LegalModel.literal, fs_or_eq_established_iff, fs_not_eq_established_iff, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff, fs_or_eq_negated_iff, fs_not_eq_negated_iff]

/-- 第 40 条：药品上市许可转让审批与受让方能力要件。 -/
@[legal_model] structure Art40Facts where
  approvedByStateCouncilDrugAdmin : FactStatus
  transfereeHasQualityRiskCompensationCapabilities : FactStatus
  transfereeFulfillsMahObligations : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art40MahTransferGate : LegalModel (Art40Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 40) "1"
      "经国务院药品监督管理部门批准，药品上市许可持有人可以转让药品上市许可。受让方应当具备保障药品安全性、有效性和质量可控性的质量管理、风险防控和责任赔偿等能力，履行药品上市许可持有人义务。")
    "转让药品上市许可必须经国务院药品监督管理部门批准，且受让方须具备质量管理、风险防控和责任赔偿等能力并履行持有人义务。"
    "未经批准擅自转让或买卖药品批准证明文件的罚则另见第122条（另案专题覆盖，本专题不重复建模）。"
    (fun f => FactStatus.all
      [f.approvedByStateCouncilDrugAdmin,
       f.transfereeHasQualityRiskCompensationCapabilities,
       f.transfereeFulfillsMahObligations])
    (externalFacts := ["是否经国务院药监部门批准", "受让方是否具备质量管理/风险防控/责任赔偿能力", "受让方是否履行持有人义务"])

theorem art40_transfer_gate_iff (f : Art40Facts) :
    (art40MahTransferGate.expected f = .established ↔
      f.approvedByStateCouncilDrugAdmin = .established ∧
      f.transfereeHasQualityRiskCompensationCapabilities = .established ∧
      f.transfereeFulfillsMahObligations = .established) ∧
    (art40MahTransferGate.expected f = .negated ↔
      f.approvedByStateCouncilDrugAdmin = .negated ∨
      f.transfereeHasQualityRiskCompensationCapabilities = .negated ∨
      f.transfereeFulfillsMahObligations = .negated) := by
  simp [art40MahTransferGate, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff]

/-! ## 全输出字段三态普遍刻画定理（第 30 至 32、34 至 40 条） -/

theorem art30_to_art40_full_tristate_spec
    (f30 : Art30Facts) (f31 : Art31Facts) (f32 : Art32Facts) (f34 : Art34Facts)
    (f35 : Art35Facts) (f36 : Art36Facts) (f37 : Art37Facts) (f38 : Art38Facts)
    (f39 : Art39Facts) (f40 : Art40Facts) :
    ((art30MahStatusAndLiability.expected f30).qualifiesAsMah = .negated ↔
      f30.obtainedDrugRegistrationCertificate = .negated ∨
      f30.isEnterpriseOrDrugResearchInstitution = .negated) ∧
    ((art30MahStatusAndLiability.expected f30).governanceAndLiabilityCompliant = .established ↔
      f30.obtainedDrugRegistrationCertificate = .established ∧
      f30.isEnterpriseOrDrugResearchInstitution = .established ∧
      f30.assumesLifecycleStatutoryLiability = .established ∧
      f30.legalRepAndPrincipalLeadFullQualityResponsibility = .established) ∧
    ((art30MahStatusAndLiability.expected f30).governanceAndLiabilityCompliant = .negated ↔
      f30.obtainedDrugRegistrationCertificate = .negated ∨
      f30.isEnterpriseOrDrugResearchInstitution = .negated ∨
      f30.assumesLifecycleStatutoryLiability = .negated ∨
      f30.legalRepAndPrincipalLeadFullQualityResponsibility = .negated) ∧
    (art31MahQualityAssuranceAndAudit.expected f31 = .negated ↔
      f31.establishedQualityAssuranceSystem = .negated ∨
      f31.dedicatedStaffIndependentlyManageQuality = .negated ∨
      (f31.usesEntrustedManufacturerOrDistributor = .established ∧
       f31.periodicallyAuditsEntrusteeQms = .negated)) ∧
    ((art32MahManufacturingAndEntrustment.expected f32).entrustmentProhibited = .established ↔
      f32.mode = .entrustedManufacturing ∧ f32.restrictedCategory.isSome = true ∧
      f32.stateCouncilDrugAdminProvidesException = .negated) ∧
    ((art32MahManufacturingAndEntrustment.expected f32).entrustmentProhibited = .negated ↔
      f32.mode = .selfManufactured ∨ f32.restrictedCategory = none ∨
      f32.stateCouncilDrugAdminProvidesException = .established) ∧
    ((art32MahManufacturingAndEntrustment.expected f32).productionArrangementLawful = .established ↔
      (f32.mode = .selfManufactured ∧ f32.mahHoldsManufacturingLicense = .established) ∨
      (f32.mode = .entrustedManufacturing ∧
       (f32.restrictedCategory = none ∨ f32.stateCouncilDrugAdminProvidesException = .established) ∧
       f32.entrusteeQualifiedManufacturer = .established ∧
       f32.signedEntrustmentAndQualityAgreementsAndPerforms = .established)) ∧
    ((art32MahManufacturingAndEntrustment.expected f32).productionArrangementLawful = .negated ↔
      (f32.mode = .selfManufactured ∧ f32.mahHoldsManufacturingLicense = .negated) ∨
      (f32.mode = .entrustedManufacturing ∧
       ((f32.restrictedCategory.isSome = true ∧ f32.stateCouncilDrugAdminProvidesException = .negated) ∨
        f32.entrusteeQualifiedManufacturer = .negated ∨
        f32.signedEntrustmentAndQualityAgreementsAndPerforms = .negated))) ∧
    ((art34MahSalesChannels.expected f34).distributionLicenseRequired =
      if f34.mode == .selfRetail then .established else .negated) ∧
    ((art34MahSalesChannels.expected f34).saleArrangementLawful = .established ↔
      f34.holdsRegistrationCertForThisDrug = .established ∧
      ((f34.mode = .selfWholesaleOwnRegisteredDrug ∧ f34.meetsArt52SubstantiveConditions = .established) ∨
       (f34.mode = .selfRetail ∧ f34.meetsArt52SubstantiveConditions = .established ∧
        f34.holdsDrugDistributionLicense = .established) ∨
       (f34.mode = .entrustedSale ∧ f34.entrusteeQualifiedDistributor = .established ∧
        f34.signedAndPerformsEntrustmentAgreement = .established))) ∧
    ((art34MahSalesChannels.expected f34).saleArrangementLawful = .negated ↔
      f34.holdsRegistrationCertForThisDrug = .negated ∨
      (f34.mode = .selfWholesaleOwnRegisteredDrug ∧ f34.meetsArt52SubstantiveConditions = .negated) ∨
      (f34.mode = .selfRetail ∧
       (f34.meetsArt52SubstantiveConditions = .negated ∨ f34.holdsDrugDistributionLicense = .negated)) ∨
      (f34.mode = .entrustedSale ∧
       (f34.entrusteeQualifiedDistributor = .negated ∨
        f34.signedAndPerformsEntrustmentAgreement = .negated))) ∧
    (art35EntrustedStorageAndTransport.expected f35 = .negated ↔
      f35.entrustsStorageOrTransport = .established ∧
      (f35.assessedEntrusteeQaAndRiskCapability = .negated ∨
       f35.signedAgreementSpecifyingLiabilityAndSop = .negated ∨
       f35.supervisesEntrustee = .negated)) ∧
    (art36EntityTraceabilityDuty.expected f36 = .negated ↔
      f36.isCoveredEntity = .established ∧
      (f36.establishedAndImplementedTraceabilitySystem = .negated ∨
       f36.providesTraceabilityInfoAsPrescribed = .negated ∨
       f36.guaranteesDrugTraceability = .negated)) ∧
    (art37AnnualReportDuty.expected f37 = .negated ↔
      f37.establishedAnnualReportSystem = .negated ∨
      f37.reportsProductionSalesPostMarketAndRiskAnnually = .negated ∨
      f37.submittedToProvincialDrugAdmin = .negated) ∧
    ((art38OverseasMahDomesticDesignee.expected f38).domesticDesigneeRequired =
      f38.mahIsOverseasEnterprise) ∧
    ((art38OverseasMahDomesticDesignee.expected f38).complianceStatus = .negated ↔
      f38.mahIsOverseasEnterprise = .established ∧
      (f38.designatedDomesticEnterpriseLegalPerson = .negated ∨
       f38.designeeFulfillsMahObligations = .negated ∨
       f38.designeeBearsJointAndSeveralLiability = .negated)) ∧
    (art39DecoctionPieceManufacturerDuties.expected f39 = .negated ↔
      f39.isDecoctionPieceManufacturer = .established ∧
      (f39.fulfillsRelevantMahObligations = .negated ∨
       f39.managesFullProductionAndSalesProcess = .negated ∨
       f39.establishedDecoctionTraceabilitySystem = .negated)) ∧
    (art40MahTransferGate.expected f40 = .negated ↔
      f40.approvedByStateCouncilDrugAdmin = .negated ∨
      f40.transfereeHasQualityRiskCompensationCapabilities = .negated ∨
      f40.transfereeFulfillsMahObligations = .negated) := by
  have h32 :
      ((art32MahManufacturingAndEntrustment.expected f32).entrustmentProhibited = .established ↔
        f32.mode = .entrustedManufacturing ∧ f32.restrictedCategory.isSome = true ∧
        f32.stateCouncilDrugAdminProvidesException = .negated) ∧
      ((art32MahManufacturingAndEntrustment.expected f32).entrustmentProhibited = .negated ↔
        f32.mode = .selfManufactured ∨ f32.restrictedCategory = none ∨
        f32.stateCouncilDrugAdminProvidesException = .established) ∧
      ((art32MahManufacturingAndEntrustment.expected f32).productionArrangementLawful = .established ↔
        (f32.mode = .selfManufactured ∧ f32.mahHoldsManufacturingLicense = .established) ∨
        (f32.mode = .entrustedManufacturing ∧
         (f32.restrictedCategory = none ∨ f32.stateCouncilDrugAdminProvidesException = .established) ∧
         f32.entrusteeQualifiedManufacturer = .established ∧
         f32.signedEntrustmentAndQualityAgreementsAndPerforms = .established)) ∧
      ((art32MahManufacturingAndEntrustment.expected f32).productionArrangementLawful = .negated ↔
        (f32.mode = .selfManufactured ∧ f32.mahHoldsManufacturingLicense = .negated) ∨
        (f32.mode = .entrustedManufacturing ∧
         ((f32.restrictedCategory.isSome = true ∧ f32.stateCouncilDrugAdminProvidesException = .negated) ∨
          f32.entrusteeQualifiedManufacturer = .negated ∨
          f32.signedEntrustmentAndQualityAgreementsAndPerforms = .negated))) := by
    cases hm : f32.mode <;> cases hc : f32.restrictedCategory <;> cases he : f32.stateCouncilDrugAdminProvidesException <;>
      simp [art32MahManufacturingAndEntrustment, LegalModel.literal, hm, hc, he,
        fs_all_cons_established_iff, fs_all_cons_negated_iff,
        fs_all_nil_established, fs_all_nil_negated,
        FactStatus.and, FactStatus.not]
  have h34 :
      ((art34MahSalesChannels.expected f34).distributionLicenseRequired =
        if f34.mode == .selfRetail then .established else .negated) ∧
      ((art34MahSalesChannels.expected f34).saleArrangementLawful = .established ↔
        f34.holdsRegistrationCertForThisDrug = .established ∧
        ((f34.mode = .selfWholesaleOwnRegisteredDrug ∧ f34.meetsArt52SubstantiveConditions = .established) ∨
         (f34.mode = .selfRetail ∧ f34.meetsArt52SubstantiveConditions = .established ∧
          f34.holdsDrugDistributionLicense = .established) ∨
         (f34.mode = .entrustedSale ∧ f34.entrusteeQualifiedDistributor = .established ∧
          f34.signedAndPerformsEntrustmentAgreement = .established))) ∧
      ((art34MahSalesChannels.expected f34).saleArrangementLawful = .negated ↔
        f34.holdsRegistrationCertForThisDrug = .negated ∨
        (f34.mode = .selfWholesaleOwnRegisteredDrug ∧ f34.meetsArt52SubstantiveConditions = .negated) ∨
        (f34.mode = .selfRetail ∧
         (f34.meetsArt52SubstantiveConditions = .negated ∨ f34.holdsDrugDistributionLicense = .negated)) ∨
        (f34.mode = .entrustedSale ∧
         (f34.entrusteeQualifiedDistributor = .negated ∨
          f34.signedAndPerformsEntrustmentAgreement = .negated))) := by
    cases hm : f34.mode <;>
      simp [art34MahSalesChannels, LegalModel.literal, hm,
        fs_and_eq_established_iff, fs_and_eq_negated_iff,
        fs_all_cons_established_iff, fs_all_cons_negated_iff,
        fs_all_nil_established, fs_all_nil_negated]
  simp [art30MahStatusAndLiability, art31MahQualityAssuranceAndAudit,
    art35EntrustedStorageAndTransport, art36EntityTraceabilityDuty,
    art37AnnualReportDuty, art38OverseasMahDomesticDesignee,
    art39DecoctionPieceManufacturerDuties, art40MahTransferGate, LegalModel.literal,
    fs_all_cons_established_iff, fs_all_cons_negated_iff, fs_all_nil_established, fs_all_nil_negated,
    fs_and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_negated_iff,
    fs_not_eq_negated_iff,
    and_assoc, or_assoc, h32, h34]

end CnLaw.Semantics.Administrative.DrugAdministrationDisjoint.MarketingAuthorizationHolder
