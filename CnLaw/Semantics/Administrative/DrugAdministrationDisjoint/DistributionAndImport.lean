import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Administrative.DrugAdministrationDisjoint.Common
import CnLaw.Semantics.Administrative.DrugAdministrationDisjoint.ResearchAndRegistration
import CnLaw.Semantics.Administrative.DrugAdministrationDisjoint.MarketingAuthorizationHolder

/-!
# 《中华人民共和国药品管理法》第五章 药品经营（未认领条款：第 51 至 60、62 至 68 条）

- **正式法名**：《中华人民共和国药品管理法》（全国目录 `cn_04_007`）
- **版本与施行**：2019 年 8 月 26 日修订，2019 年 12 月 1 日施行（版本键 `2019-12-01`；
  原文逐字核对固定镜像 `lexifina/china-law@8cfb75cfc5/法律/药品管理法`）。
- **已建模条款**：第五章未覆盖的 17 条（第 51 至 60 条、第 62 至 68 条）。
  第 61 条已由主干既有模块 `CnLaw.Semantics.Administrative.DrugAdministration.MarketAccess` 覆盖，本模块严格隔离不重复登记。
- **核心跨条边界证明**：
  1. `art34_art51_mah_wholesale_vs_retail_license_asymmetry`：持有人自销批发豁免另领《药品经营许可证》与一般批发及持有人零售强制领证之不对称；
  2. `art24_art55_art60_herbal_material_vs_decoction_piece_asymmetry`：未实施审批管理的中药材与中药饮片在第 24 条注册豁免、第 55 条购进渠道豁免及第 60 条集贸市场出售边界上的结构分化。
-/

namespace CnLaw.Semantics.Administrative.DrugAdministrationDisjoint.DistributionAndImport

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.LegalModel
open CnLaw.Semantics.Administrative.DrugAdministrationDisjoint
open CnLaw.Semantics.Administrative.DrugAdministrationDisjoint.ResearchAndRegistration
open CnLaw.Semantics.Administrative.DrugAdministrationDisjoint.MarketingAuthorizationHolder

/-! ## 第 51 至 54 条：经营许可分级审批、四项条件、GSP 与处方/非处方分类 -/

/-- 第 51 条：药品经营活动类型（批发 vs. 零售）。 -/
@[legal_model, legal_non_action] inductive Art51DistributionType where
  | wholesale
  | retail
  deriving DecidableEq, Repr

@[legal_model] def art51DistributionTypes : LegalModel (List Art51DistributionType) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 51) "1"
      "从事药品批发活动，应当经所在地省、自治区、直辖市人民政府药品监督管理部门批准，取得药品经营许可证。从事药品零售活动，应当经所在地县级以上地方人民政府药品监督管理部门批准，取得药品经营许可证。无药品经营许可证的，不得经营药品。")
    "第51条第1款将药品经营许可区分为药品批发活动（省级审批）与药品零售活动（县级以上地方审批）。"
    "两类活动均须取得药品经营许可证。"
    [.wholesale, .retail]

@[legal_model] def art51DistributionTypeTerms : LegalModel.EnumerationMapping art51DistributionTypes :=
  art51DistributionTypes.mapAtoms [
    ("从事药品批发活动", .wholesale),
    ("从事药品零售活动", .retail)
  ]

/-- 第 51 条：药品经营许可证分级审批、有效期/范围及便民购药原则要件。 -/
@[legal_model] structure Art51Facts where
  distType : Art51DistributionType
  approvedByProvincialDrugAdmin : FactStatus
  approvedByCountyOrAboveDrugAdmin : FactStatus
  holdsDrugDistributionLicense : FactStatus
  licenseSpecifiesValidityAndScope : FactStatus
  withinValidityOrRenewedAndInScope : FactStatus
  meetsArt52AndPublicConveniencePrinciple : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art51DistributionLicenseGate : LegalModel (Art51Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 51) "1"
      "从事药品批发活动，应当经所在地省、自治区、直辖市人民政府药品监督管理部门批准，取得药品经营许可证。从事药品零售活动，应当经所在地县级以上地方人民政府药品监督管理部门批准，取得药品经营许可证。无药品经营许可证的，不得经营药品。")
    "从事药品批发须经所在地省级药监部门批准领证，从事药品零售须经所在地县级以上地方药监部门批准领证，无证不得经营，且许可证须标明有效期和经营范围并遵循第52条条件及方便群众购药原则。"
    "药品上市许可持有人自行批发其取得注册证书药品的特别规则见第34条。"
    (fun f =>
      let authorityOk :=
        match f.distType with
        | .wholesale => f.approvedByProvincialDrugAdmin
        | .retail => f.approvedByCountyOrAboveDrugAdmin
      FactStatus.all
        [authorityOk, f.holdsDrugDistributionLicense, f.licenseSpecifiesValidityAndScope,
         f.withinValidityOrRenewedAndInScope, f.meetsArt52AndPublicConveniencePrinciple])
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 51) "2"
        "药品经营许可证应当标明有效期和经营范围，到期重新审查发证。")
        "第2款规定经营许可证有效期、经营范围及到期重审发证。",
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 51) "3"
        "药品监督管理部门实施药品经营许可，除依据本法第五十二条规定的条件外，还应当遵循方便群众购药的原则。")
        "第3款确立实施药品经营许可兼顾第52条条件与方便群众购药原则。"
    ])
    (externalFacts := ["批发或零售类型", "是否经对应层级药监部门批准", "是否持有有效且覆盖范围的药品经营许可证", "是否符合第52条条件与便民原则"])

/-- 跨条不对称定理（第 34 条 vs. 第 51 条）：
持有人满足第 52 条条件但未领《药品经营许可证》时，自销其注册药品批发在 第 34 条下合法，
而一般批发商（第 51 条）或持有人从事零售（第 34 条）均因缺《药品经营许可证》而不合法。 -/
theorem art34_art51_mah_wholesale_vs_retail_license_asymmetry :
    (art34MahSalesChannels.expected
      ⟨.selfWholesaleOwnRegisteredDrug, .established, .established, .negated, .negated, .negated⟩).saleArrangementLawful = .established ∧
    (art34MahSalesChannels.expected
      ⟨.selfRetail, .established, .established, .negated, .negated, .negated⟩).saleArrangementLawful = .negated ∧
    art51DistributionLicenseGate.expected
      ⟨.wholesale, .established, .established, .negated, .established, .established, .established⟩ = .negated := by
  decide

/-- 第 52 条：从事药品经营活动的四项法定条件要件。 -/
@[legal_model] structure Art52Facts where
  hasCertifiedPharmacistOrPharmaTechs : FactStatus
  hasCommensuratePremisesEquipmentWarehouseSanitation : FactStatus
  hasCommensurateQaOrgOrStaff : FactStatus
  hasQualityRegsConformingToGsp : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art52DistributionConditions : LegalModel (Art52Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 52) "1"
      "从事药品经营活动应当具备以下条件：\n（一）有依法经过资格认定的药师或者其他药学技术人员；\n（二）有与所经营药品相适应的营业场所、设备、仓储设施和卫生环境；\n（三）有与所经营药品相适应的质量管理机构或者人员；\n（四）有保证药品质量的规章制度，并符合国务院药品监督管理部门依据本法制定的药品经营质量管理规范要求。")
    "从事药品经营活动必须同时具备药学技术人员、相适应营业场所设备仓储卫生环境、质量管理机构或人员以及符合 GSP 要求的规章制度四项条件。"
    "对不符合条件颁发药品经营许可证的监管追责见第147条第3项。"
    (fun f => FactStatus.all
      [f.hasCertifiedPharmacistOrPharmaTechs, f.hasCommensuratePremisesEquipmentWarehouseSanitation,
       f.hasCommensurateQaOrgOrStaff, f.hasQualityRegsConformingToGsp])
    (externalFacts := ["是否具备四项法定药品经营条件"])

theorem art52_distribution_conditions_iff (f : Art52Facts) :
    (art52DistributionConditions.expected f = .established ↔
      f.hasCertifiedPharmacistOrPharmaTechs = .established ∧
      f.hasCommensuratePremisesEquipmentWarehouseSanitation = .established ∧
      f.hasCommensurateQaOrgOrStaff = .established ∧
      f.hasQualityRegsConformingToGsp = .established) ∧
    (art52DistributionConditions.expected f = .negated ↔
      f.hasCertifiedPharmacistOrPharmaTechs = .negated ∨
      f.hasCommensuratePremisesEquipmentWarehouseSanitation = .negated ∨
      f.hasCommensurateQaOrgOrStaff = .negated ∨
      f.hasQualityRegsConformingToGsp = .negated) := by
  simp [art52DistributionConditions, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff]

/-- 第 53 条：药品经营 GSP 持续合规、零售连锁总部统一管理与法定代表人全面负责要件。 -/
@[legal_model] structure Art53Facts where
  compliesWithGspAndSoundQms : FactStatus
  isRetailChainHeadquarters : FactStatus
  chainHqUnifiedQmsAndManagesStores : FactStatus
  legalRepAndPrincipalLeadFullResponsibility : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art53GspAndRetailChainManagement : LegalModel (Art53Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 53) "1"
      "从事药品经营活动，应当遵守药品经营质量管理规范，建立健全药品经营质量管理体系，保证药品经营全过程持续符合法定要求。")
    "药品经营须遵守 GSP 并健全质量管理体系、法定代表人和主要负责人全面负责；从事零售连锁经营的企业总部还须建立统一质量管理制度并对所属零售企业履行管理责任。"
    "未遵守 GSP 的梯度罚则见第126条。"
    (fun f =>
      let chainOk := f.isRetailChainHeadquarters.not.or f.chainHqUnifiedQmsAndManagesStores
      FactStatus.all
        [f.compliesWithGspAndSoundQms, chainOk, f.legalRepAndPrincipalLeadFullResponsibility])
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 53) "2"
        "国家鼓励、引导药品零售连锁经营。从事药品零售连锁经营活动的企业总部，应当建立统一的质量管理制度，对所属零售企业的经营活动履行管理责任。")
        "第2款明确药品零售连锁企业总部统一质量管理与对所属门店管理责任。",
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 53) "3"
        "药品经营企业的法定代表人、主要负责人对本企业的药品经营活动全面负责。")
        "第3款确立药品经营企业法定代表人、主要负责人全面负责制。"
    ])
    (externalFacts := ["是否遵守 GSP 并健全质量管理体系", "是否为零售连锁总部及是否统一管理所属门店", "法定代表人/主要负责人是否全面负责"])

theorem art53_chain_hq_requires_unified_qms (f : Art53Facts) :
    (art53GspAndRetailChainManagement.expected f = .established ↔
      f.compliesWithGspAndSoundQms = .established ∧
      (f.isRetailChainHeadquarters = .negated ∨ f.chainHqUnifiedQmsAndManagesStores = .established) ∧
      f.legalRepAndPrincipalLeadFullResponsibility = .established) ∧
    (art53GspAndRetailChainManagement.expected f = .negated ↔
      f.compliesWithGspAndSoundQms = .negated ∨
      (f.isRetailChainHeadquarters = .established ∧ f.chainHqUnifiedQmsAndManagesStores = .negated) ∨
      f.legalRepAndPrincipalLeadFullResponsibility = .negated) := by
  simp [art53GspAndRetailChainManagement, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_or_eq_established_iff, fs_not_eq_established_iff, fs_all_cons_negated_iff, fs_or_eq_negated_iff, fs_not_eq_negated_iff]

/-- 第 54 条：处方药与非处方药分类管理制度要件。 -/
@[legal_model] structure Art54Facts where
  isPrescriptionDrug : FactStatus
  dispensedPerPrescriptionClassificationRules : FactStatus
  compliesWithJointClassificationMeasures : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art54RxOtcClassification : LegalModel (Art54Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 54) "1"
      "国家对药品实行处方药与非处方药分类管理制度。具体办法由国务院药品监督管理部门会同国务院卫生健康主管部门制定。")
    "药品流通与使用须遵守处方药与非处方药分类管理制度；处方药须依处方分类管理规定凭方调配销售。"
    "具体分类目录及凭处方销售细则由国务院药监部门会同卫生健康主管部门配套办法落实。"
    (fun f =>
      let rxOk := f.isPrescriptionDrug.not.or f.dispensedPerPrescriptionClassificationRules
      rxOk.and f.compliesWithJointClassificationMeasures)
    (externalFacts := ["是否为处方药", "是否按处方药分类管理规则销售调配", "是否遵守国务院药监与卫健部门联合制定的分类管理办法"])

theorem art54_rx_classification_iff (f : Art54Facts) :
    (art54RxOtcClassification.expected f = .established ↔
      (f.isPrescriptionDrug = .negated ∨ f.dispensedPerPrescriptionClassificationRules = .established) ∧
      f.compliesWithJointClassificationMeasures = .established) ∧
    (art54RxOtcClassification.expected f = .negated ↔
      (f.isPrescriptionDrug = .established ∧ f.dispensedPerPrescriptionClassificationRules = .negated) ∨
      f.compliesWithJointClassificationMeasures = .negated) := by
  simp [art54RxOtcClassification, LegalModel.literal, fs_and_eq_established_iff, fs_or_eq_established_iff, fs_not_eq_established_iff, fs_and_eq_negated_iff, fs_or_eq_negated_iff, fs_not_eq_negated_iff]

/-! ## 第 55 至 60 条：合法购进渠道、验收记录、零售处方核对、保管与集贸市场中药材 -/

/-- 第 55 条：合法购进渠道义务及“未实施审批管理的中药材”唯一但书要件。 -/
@[legal_model] structure Art55Facts where
  category : Art24ProductCategory
  onApprovalManagedHerbalList : FactStatus
  purchasedFromMahOrQualifiedMfgOrDist : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art55Outcome where
  exemptFromLicensedSupplierRule : FactStatus
  procurementLawful : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art55LawfulProcurementChannel : LegalModel (Art55Facts → Art55Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 55) "1"
      "药品上市许可持有人、药品生产企业、药品经营企业和医疗机构应当从药品上市许可持有人或者具有药品生产、经营资格的企业购进药品；但是，购进未实施审批管理的中药材除外。")
    "持有人、生产企业、经营企业和医疗机构购进药品必须从持有人或具有药品生产、经营资格的企业购进；但书仅豁免“未实施审批管理的中药材”，不豁免中药饮片。"
    "违反本条未从合法渠道购进药品的货值二至十倍/十至三十倍罚款与五万元货值保底规则见第129条。"
    (fun f =>
      let exempt :=
        match f.category with
        | .chineseHerbalMaterial => f.onApprovalManagedHerbalList.not
        | .generalDrug | .chineseHerbalDecoctionPiece => FactStatus.negated
      ⟨exempt, exempt.or f.purchasedFromMahOrQualifiedMfgOrDist⟩)
    (externalFacts := ["购进药品品类（一般药品/中药材/中药饮片）", "是否列入审批管理目录", "是否从持有人或具生产经营资格企业购进"])

/-- 第 56 条：药品经营企业进货检查验收制度要件。 -/
@[legal_model] structure Art56Facts where
  establishedAndExecutedIncomingInspection : FactStatus
  verifiedQualificationCertAndOtherMarks : FactStatus
  meetsPrescribedRequirements : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art56Outcome where
  purchaseAndSaleAllowed : FactStatus
  purchaseAndSaleProhibited : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art56DistributorIncomingInspection : LegalModel (Art56Facts → Art56Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 56) "1"
      "药品经营企业购进药品，应当建立并执行进货检查验收制度，验明药品合格证明和其他标识；不符合规定要求的，不得购进和销售。")
    "药品经营企业购进药品必须建立并执行进货检查验收制度，验明合格证明与其他标识；不符合规定要求的不得购进和销售。"
    "医疗机构平行的进货检查验收与禁止购进使用义务见第70条。"
    (fun f =>
      let ok := FactStatus.all
        [f.establishedAndExecutedIncomingInspection, f.verifiedQualificationCertAndOtherMarks,
         f.meetsPrescribedRequirements]
      ⟨ok, f.meetsPrescribedRequirements.not⟩)
    (externalFacts := ["是否建立并执行进货检查验收制度", "是否验明药品合格证明和其他标识", "药品是否符合规定要求"])

theorem art56_incoming_inspection_iff (f : Art56Facts) :
    ((art56DistributorIncomingInspection.expected f).purchaseAndSaleAllowed = .established ↔
      f.establishedAndExecutedIncomingInspection = .established ∧
      f.verifiedQualificationCertAndOtherMarks = .established ∧
      f.meetsPrescribedRequirements = .established) ∧
    ((art56DistributorIncomingInspection.expected f).purchaseAndSaleAllowed = .negated ↔
      f.establishedAndExecutedIncomingInspection = .negated ∨
      f.verifiedQualificationCertAndOtherMarks = .negated ∨
      f.meetsPrescribedRequirements = .negated) := by
  simp [art56DistributorIncomingInspection, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff]

/-- 第 57 条：药品经营企业真实完整购销记录要件。 -/
@[legal_model] structure Art57Facts where
  hasAuthenticAndCompleteRecords : FactStatus
  specifiesDrugIdentityAndBatchExpiry : FactStatus
  specifiesMahManufacturerCounterparty : FactStatus
  specifiesQuantityPriceDateAndOtherRequired : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art57PurchaseSaleRecords : LegalModel (Art57Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 57) "1"
      "药品经营企业购销药品，应当有真实、完整的购销记录。购销记录应当注明药品的通用名称、剂型、规格、产品批号、有效期、上市许可持有人、生产企业、购销单位、购销数量、购销价格、购销日期及国务院药品监督管理部门规定的其他内容。")
    "药品经营企业购销记录须真实完整，载明通用名称、剂型、规格、批号、有效期、持有人、生产企业、购销单位、数量、价格、日期及国务院药监部门规定的其他内容。"
    "未按规定记录的行政处罚见第130条。"
    (fun f => FactStatus.all
      [f.hasAuthenticAndCompleteRecords, f.specifiesDrugIdentityAndBatchExpiry,
       f.specifiesMahManufacturerCounterparty, f.specifiesQuantityPriceDateAndOtherRequired])
    (externalFacts := ["购销记录是否真实完整", "是否注明药品身份批号有效期/持有人生产企业购销单位/数量价格日期及其他规定内容"])

theorem art57_records_iff (f : Art57Facts) :
    (art57PurchaseSaleRecords.expected f = .established ↔
      f.hasAuthenticAndCompleteRecords = .established ∧
      f.specifiesDrugIdentityAndBatchExpiry = .established ∧
      f.specifiesMahManufacturerCounterparty = .established ∧
      f.specifiesQuantityPriceDateAndOtherRequired = .established) ∧
    (art57PurchaseSaleRecords.expected f = .negated ↔
      f.hasAuthenticAndCompleteRecords = .negated ∨
      f.specifiesDrugIdentityAndBatchExpiry = .negated ∨
      f.specifiesMahManufacturerCounterparty = .negated ∨
      f.specifiesQuantityPriceDateAndOtherRequired = .negated) := by
  simp [art57PurchaseSaleRecords, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff]

/-- 第 58 条：药品零售说明、处方核对/配伍禁忌超剂量拒绝调配及中药材标明产地要件。 -/
@[legal_model] structure Art58Facts where
  retailAccurateAndExplainsUsageDosagePrecautions : FactStatus
  dispensedByCertifiedPharmacistOrPharmaTech : FactStatus
  prescriptionVerifiedWithoutUnauthorizedChange : FactStatus
  hasIncompatibilityOrOverdose : FactStatus
  prescribingPhysicianCorrectedOrResigned : FactStatus
  sellsChineseHerbalMaterials : FactStatus
  herbalOriginMarked : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art58Outcome where
  mustRefuseDispensing : FactStatus
  dispensingLawful : FactStatus
  retailOverallCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art58RetailDispensingAndHerbalOrigin : LegalModel (Art58Facts → Art58Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 58) "1"
      "药品经营企业零售药品应当准确无误，并正确说明用法、用量和注意事项；调配处方应当经过核对，对处方所列药品不得擅自更改或者代用。对有配伍禁忌或者超剂量的处方，应当拒绝调配；必要时，经处方医师更正或者重新签字，方可调配。")
    "零售调配处方须经依法认定的药学技术人员核对且不得擅自更改代用；遇配伍禁忌或超剂量必须拒绝调配，仅在处方医师更正或重新签字后方可调配；销售中药材须标明产地。"
    "未正确说明用法用量或未按规定调配处方的行政处罚见第130条；医疗机构平行处方核对规则见第73条。"
    (fun f =>
      let mustRefuse := f.hasIncompatibilityOrOverdose.and f.prescribingPhysicianCorrectedOrResigned.not
      let dispenseOk := FactStatus.all
        [f.dispensedByCertifiedPharmacistOrPharmaTech,
         f.prescriptionVerifiedWithoutUnauthorizedChange,
         mustRefuse.not]
      let originOk := f.sellsChineseHerbalMaterials.not.or f.herbalOriginMarked
      let overall := FactStatus.all
        [f.retailAccurateAndExplainsUsageDosagePrecautions, dispenseOk, originOk]
      ⟨mustRefuse, dispenseOk, overall⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 58) "2"
        "药品经营企业销售中药材，应当标明产地。")
        "第2款规定销售中药材标明产地的强制义务。",
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 58) "3"
        "依法经过资格认定的药师或者其他药学技术人员负责本企业的药品管理、处方审核和调配、合理用药指导等工作。")
        "第3款明确药师或药学技术人员负责处方审核调配与合理用药指导。"
    ])
    (externalFacts := ["零售是否准确并正确说明用法用量注意事项", "是否由药学技术人员核对且无擅自更改代用", "是否存在配伍禁忌或超剂量", "处方医师是否更正或重新签字", "销售中药材是否标明产地"])

theorem art58_overdose_requires_physician_override :
    (art58RetailDispensingAndHerbalOrigin.expected
      ⟨.established, .established, .established, .established, .negated, .negated, .negated⟩).mustRefuseDispensing = .established ∧
    (art58RetailDispensingAndHerbalOrigin.expected
      ⟨.established, .established, .established, .established, .negated, .negated, .negated⟩).dispensingLawful = .negated ∧
    (art58RetailDispensingAndHerbalOrigin.expected
      ⟨.established, .established, .established, .established, .established, .negated, .negated⟩).dispensingLawful = .established := by
  decide

/-- 第 59 条：药品经营企业保管制度与出入库检查要件。 -/
@[legal_model] structure Art59Facts where
  formulatedAndExecutedStorageSystem : FactStatus
  tookNecessaryTempMoisturePestRodentMeasures : FactStatus
  executedInboundAndOutboundInspection : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art59DistributorStorageAndInventoryInspection : LegalModel (Art59Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 59) "1"
      "药品经营企业应当制定和执行药品保管制度，采取必要的冷藏、防冻、防潮、防虫、防鼠等措施，保证药品质量。")
    "药品经营企业须制定执行药品保管制度、采取冷藏防冻防潮防虫防鼠等必要措施并执行药品入库和出库检查制度。"
    "医疗机构对应的药品保管要求见第71条。"
    (fun f => FactStatus.all
      [f.formulatedAndExecutedStorageSystem, f.tookNecessaryTempMoisturePestRodentMeasures,
       f.executedInboundAndOutboundInspection])
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 59) "2"
        "药品入库和出库应当执行检查制度。")
        "第2款明确药品入库与出库检查制度。"
    ])
    (externalFacts := ["是否制定执行保管制度", "是否采取必要冷藏防冻防潮防虫防鼠措施", "是否执行入库和出库检查"])

theorem art59_storage_iff (f : Art59Facts) :
    (art59DistributorStorageAndInventoryInspection.expected f = .established ↔
      f.formulatedAndExecutedStorageSystem = .established ∧
      f.tookNecessaryTempMoisturePestRodentMeasures = .established ∧
      f.executedInboundAndOutboundInspection = .established) ∧
    (art59DistributorStorageAndInventoryInspection.expected f = .negated ↔
      f.formulatedAndExecutedStorageSystem = .negated ∨
      f.tookNecessaryTempMoisturePestRodentMeasures = .negated ∨
      f.executedInboundAndOutboundInspection = .negated) := by
  simp [art59DistributorStorageAndInventoryInspection, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff]

/-- 第 60 条：城乡集市贸易市场出售中药材范围及国务院除外规定要件。 -/
@[legal_model] structure Art60Facts where
  category : Art24ProductCategory
  stateCouncilProvidesOtherwise : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art60TradeFairHerbalSale : LegalModel (Art60Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 60) "1"
      "城乡集市贸易市场可以出售中药材，国务院另有规定的除外。")
    "城乡集市贸易市场仅允许出售未被国务院另行排除的中药材；一般药品与中药饮片不在本条集贸市场允许出售范围之内。"
    "国务院另有规定排除的品种（如国家重点保护野生药材或毒性药材限制）须按具体行政法规排除。"
    (fun f =>
      match f.category with
      | .chineseHerbalMaterial => f.stateCouncilProvidesOtherwise.not
      | .generalDrug | .chineseHerbalDecoctionPiece => FactStatus.negated)
    (externalFacts := ["拟出售品种是否为中药材", "国务院是否另有禁止或限制规定"])

theorem art60_trade_fair_herbal_only_iff (f : Art60Facts) :
    (art60TradeFairHerbalSale.expected f = .established ↔
      f.category = .chineseHerbalMaterial ∧ f.stateCouncilProvidesOtherwise = .negated) ∧
    (art60TradeFairHerbalSale.expected f = .negated ↔
      f.category ≠ .chineseHerbalMaterial ∨ f.stateCouncilProvidesOtherwise = .established) := by
  cases hc : f.category <;>
    simp [art60TradeFairHerbalSale, LegalModel.literal, hc,
      fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 跨条不对称定理（第 24 条 vs. 第 55 条 vs. 第 60 条）：
同为未列入审批管理目录的品种，中药材同时豁免第 24 条注册审批、豁免第 55 条合法渠道购进限制
并可在第 60 条城乡集市贸易市场出售；而中药饮片虽同样豁免第 24 条注册审批，
却不享有第 55 条购进渠道豁免（仍须从持有人或有资质企业购进），亦不得依据第 60 条在集贸市场出售。 -/
theorem art24_art55_art60_herbal_material_vs_decoction_piece_asymmetry :
    (art24DrugRegistrationGate.expected
      ⟨.established, .chineseHerbalMaterial, .negated, .negated, .negated⟩).registrationRequired = .negated ∧
    (art55LawfulProcurementChannel.expected
      ⟨.chineseHerbalMaterial, .negated, .negated⟩).procurementLawful = .established ∧
    art60TradeFairHerbalSale.expected ⟨.chineseHerbalMaterial, .negated⟩ = .established ∧
    (art24DrugRegistrationGate.expected
      ⟨.established, .chineseHerbalDecoctionPiece, .negated, .negated, .negated⟩).registrationRequired = .negated ∧
    (art55LawfulProcurementChannel.expected
      ⟨.chineseHerbalDecoctionPiece, .negated, .negated⟩).procurementLawful = .negated ∧
    art60TradeFairHerbalSale.expected ⟨.chineseHerbalDecoctionPiece, .negated⟩ = .negated := by
  decide

/-! ## 第 62 至 68 条：第三方网售平台、新药材审批与药品进出口及强制批检 -/

/-- 第 62 条：药品网络交易第三方平台备案、资质审核、发现违法制止报告与严重违法停服要件。 -/
@[legal_model] structure Art62Facts where
  filedWithProvincialDrugAdmin : FactStatus
  auditedMerchantQualificationsAndManagesActivity : FactStatus
  discoveredViolation : FactStatus
  timelyStoppedAndImmediatelyReportedToCountyDrugAdmin : FactStatus
  discoveredSeriousViolation : FactStatus
  immediatelyStoppedPlatformService : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art62Outcome where
  routineCompliance : FactStatus
  violationResponseCompliant : FactStatus
  overallCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art62OnlinePlatformDuties : LegalModel (Art62Facts → Art62Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 62) "1"
      "药品网络交易第三方平台提供者应当按照国务院药品监督管理部门的规定，向所在地省、自治区、直辖市人民政府药品监督管理部门备案。")
    "药品网售第三方平台须向省级药监部门备案、审核入驻主体资质并管理经营行为；发现违法须及时制止并立即报告所在地县级药监部门；发现严重违法须立即停止提供网络交易平台服务。"
    "第三方平台未履行资质审核、报告或停止服务义务的二十万至二百万元/二百至五百万元罚款见第131条；特殊管理药品禁止网售见既有模块第61条。"
    (fun f =>
      let routine := f.filedWithProvincialDrugAdmin.and f.auditedMerchantQualificationsAndManagesActivity
      let respNormal := f.discoveredViolation.not.or f.timelyStoppedAndImmediatelyReportedToCountyDrugAdmin
      let respSerious := f.discoveredSeriousViolation.not.or f.immediatelyStoppedPlatformService
      let resp := respNormal.and respSerious
      ⟨routine, resp, routine.and resp⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 62) "2"
        "第三方平台提供者应当依法对申请进入平台经营的药品上市许可持有人、药品经营企业的资质等进行审核，保证其符合法定要求，并对发生在平台的药品经营行为进行管理。")
        "第2款明确第三方平台入驻资质审核与平台内经营行为管理义务。",
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 62) "3"
        "第三方平台提供者发现进入平台经营的药品上市许可持有人、药品经营企业有违反本法规定行为的，应当及时制止并立即报告所在地县级人民政府药品监督管理部门；发现严重违法行为的，应当立即停止提供网络交易平台服务。")
        "第3款确立发现违法制止报告县级药监及发现严重违法立即停服的双阶梯义务。"
    ])
    (externalFacts := ["是否向省级药监部门备案", "是否审核资质并管理经营行为", "发现违法是否及时制止并立即报告县级药监", "发现严重违法是否立即停止平台服务"])

theorem art62_serious_violation_requires_immediate_service_stop (f : Art62Facts) :
    ((art62OnlinePlatformDuties.expected f).violationResponseCompliant = .established ↔
      (f.discoveredViolation = .negated ∨
       f.timelyStoppedAndImmediatelyReportedToCountyDrugAdmin = .established) ∧
      (f.discoveredSeriousViolation = .negated ∨
       f.immediatelyStoppedPlatformService = .established)) ∧
    ((art62OnlinePlatformDuties.expected f).violationResponseCompliant = .negated ↔
      (f.discoveredViolation = .established ∧
       f.timelyStoppedAndImmediatelyReportedToCountyDrugAdmin = .negated) ∨
      (f.discoveredSeriousViolation = .established ∧
       f.immediatelyStoppedPlatformService = .negated)) := by
  simp [art62OnlinePlatformDuties, LegalModel.literal, fs_and_eq_established_iff, fs_or_eq_established_iff, fs_not_eq_established_iff, fs_and_eq_negated_iff, fs_or_eq_negated_iff, fs_not_eq_negated_iff]

/-- 第 63 条：新发现和从境外引种药材审批要件。 -/
@[legal_model] structure Art63Facts where
  isNewlyDiscoveredOrForeignIntroducedHerb : FactStatus
  approvedByStateCouncilDrugAdmin : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art63NewOrForeignIntroducedHerbSale : LegalModel (Art63Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 63) "1"
      "新发现和从境外引种的药材，经国务院药品监督管理部门批准后，方可销售。")
    "新发现或从境外引种的药材必须经国务院药品监督管理部门批准后方可销售，未经批准禁止销售。"
    "非新发现且非境外引种的常规中药材不触发本条前置审批。"
    (fun f => f.isNewlyDiscoveredOrForeignIntroducedHerb.not.or f.approvedByStateCouncilDrugAdmin)
    (externalFacts := ["是否属于新发现或从境外引种的药材", "是否经国务院药监部门批准"])

theorem art63_new_herb_requires_state_council_approval (f : Art63Facts) :
    (art63NewOrForeignIntroducedHerbSale.expected f = .established ↔
      f.isNewlyDiscoveredOrForeignIntroducedHerb = .negated ∨
      f.approvedByStateCouncilDrugAdmin = .established) ∧
    (art63NewOrForeignIntroducedHerbSale.expected f = .negated ↔
      f.isNewlyDiscoveredOrForeignIntroducedHerb = .established ∧
      f.approvedByStateCouncilDrugAdmin = .negated) := by
  simp [art63NewOrForeignIntroducedHerbSale, LegalModel.literal, fs_or_eq_established_iff, fs_not_eq_established_iff, fs_or_eq_negated_iff, fs_not_eq_negated_iff]

/-- 第 64 条：药品口岸进口备案、海关凭通关单放行与抽查检验要件。 -/
@[legal_model] structure Art64Facts where
  importedViaApprovedDrugPort : FactStatus
  filedWithPortDrugAdmin : FactStatus
  holdsImportDrugClearanceSheet : FactStatus
  notifiedInspectionInstituteForSampling : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art64Outcome where
  customsReleasePermitted : FactStatus
  importProcedureFullyCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art64DrugPortImportAndCustoms : LegalModel (Art64Facts → Art64Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 64) "1"
      "药品应当从允许药品进口的口岸进口，并由进口药品的企业向口岸所在地药品监督管理部门备案。海关凭药品监督管理部门出具的进口药品通关单办理通关手续。无进口药品通关单的，海关不得放行。")
    "进口药品须经国务院批准的允许进口口岸进口并向口岸药监部门备案，海关凭进口药品通关单放行（无通关单严禁放行），口岸药监部门同步通知检验机构抽检。"
    "已获注册证书进口药品未按规定向口岸药监部门备案的限期改正与吊销注册证书罚则见第132条。"
    (fun f =>
      let customsOk := f.holdsImportDrugClearanceSheet
      let fullOk := FactStatus.all
        [f.importedViaApprovedDrugPort, f.filedWithPortDrugAdmin,
         customsOk, f.notifiedInspectionInstituteForSampling]
      ⟨customsOk, fullOk⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 64) "2"
        "口岸所在地药品监督管理部门应当通知药品检验机构按照国务院药品监督管理部门的规定对进口药品进行抽查检验。")
        "第2款明确口岸药监部门通知检验机构对进口药品抽查检验义务。",
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 64) "3"
        "允许药品进口的口岸由国务院药品监督管理部门会同海关总署提出，报国务院批准。")
        "第3款明确允许药品进口口岸的审批程序。"
    ])
    (externalFacts := ["是否从允许药品进口口岸进口", "是否向口岸药监部门备案", "是否持有进口药品通关单", "口岸药监是否通知检验机构抽检"])

theorem art64_no_clearance_sheet_bars_customs_release (f : Art64Facts) :
    ((art64DrugPortImportAndCustoms.expected f).importProcedureFullyCompliant = .established ↔
      f.importedViaApprovedDrugPort = .established ∧ f.filedWithPortDrugAdmin = .established ∧
      f.holdsImportDrugClearanceSheet = .established ∧
      f.notifiedInspectionInstituteForSampling = .established) ∧
    ((art64DrugPortImportAndCustoms.expected f).importProcedureFullyCompliant = .negated ↔
      f.importedViaApprovedDrugPort = .negated ∨ f.filedWithPortDrugAdmin = .negated ∨
      f.holdsImportDrugClearanceSheet = .negated ∨
      f.notifiedInspectionInstituteForSampling = .negated) := by
  simp [art64DrugPortImportAndCustoms, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff]

/-- 第 65 条：医疗机构因临床急需少量进口审批与特定目的限用要件。 -/
@[legal_model] structure Art65Facts where
  clinicallyUrgentSmallQuantityByMedicalInst : FactStatus
  approvedByStateCouncilOrAuthorizedProvincialGov : FactStatus
  usedOnlyWithinDesignatedMedicalInst : FactStatus
  usedOnlyForSpecificMedicalPurpose : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art65UrgentClinicalSmallImport : LegalModel (Art65Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 65) "1"
      "医疗机构因临床急需进口少量药品的，经国务院药品监督管理部门或者国务院授权的省、自治区、直辖市人民政府批准，可以进口。进口的药品应当在指定医疗机构内用于特定医疗目的。")
    "医疗机构因临床急需进口少量药品须经国务院药监部门或国务院授权的省级人民政府批准，且进口药品严格限定在指定医疗机构内用于特定医疗目的。"
    "第2款个人自用携带入境少量药品依照国家有关规定办理；未经批准进口少量境外已合法上市药品情节较轻的减轻免罚条款另见第124条第3款（另案专题覆盖）。"
    (fun f => FactStatus.all
      [f.clinicallyUrgentSmallQuantityByMedicalInst,
       f.approvedByStateCouncilOrAuthorizedProvincialGov,
       f.usedOnlyWithinDesignatedMedicalInst,
       f.usedOnlyForSpecificMedicalPurpose])
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 65) "2"
        "个人自用携带入境少量药品，按照国家有关规定办理。")
        "第2款保留个人自用携带入境少量药品的国家专门通道。"
    ])
    (externalFacts := ["是否为医疗机构因临床急需少量进口", "是否经国务院药监或授权省级政府批准", "是否在指定医疗机构内用于特定医疗目的"])

theorem art65_urgent_import_iff (f : Art65Facts) :
    (art65UrgentClinicalSmallImport.expected f = .established ↔
      f.clinicallyUrgentSmallQuantityByMedicalInst = .established ∧
      f.approvedByStateCouncilOrAuthorizedProvincialGov = .established ∧
      f.usedOnlyWithinDesignatedMedicalInst = .established ∧
      f.usedOnlyForSpecificMedicalPurpose = .established) ∧
    (art65UrgentClinicalSmallImport.expected f = .negated ↔
      f.clinicallyUrgentSmallQuantityByMedicalInst = .negated ∨
      f.approvedByStateCouncilOrAuthorizedProvincialGov = .negated ∨
      f.usedOnlyWithinDesignatedMedicalInst = .negated ∨
      f.usedOnlyForSpecificMedicalPurpose = .negated) := by
  simp [art65UrgentClinicalSmallImport, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff]

/-- 第 66 条：麻醉药品与国家规定范围内精神药品进出口准许证要件。 -/
@[legal_model] structure Art66Facts where
  isNarcoticOrRegulatedPsychotropicDrug : FactStatus
  holdsStateCouncilDrugAdminImportOrExportPermit : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art66ControlledDrugImportExportPermit : LegalModel (Art66Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 66) "1"
      "进口、出口麻醉药品和国家规定范围内的精神药品，应当持有国务院药品监督管理部门颁发的进口准许证、出口准许证。")
    "进出口麻醉药品或国家规定范围内精神药品的，必须持有国务院药品监督管理部门颁发的进口准许证或出口准许证。"
    "国务院关于麻醉药品、精神药品的其他特殊管理规定优先适用，见第112条。"
    (fun f => f.isNarcoticOrRegulatedPsychotropicDrug.not.or
      f.holdsStateCouncilDrugAdminImportOrExportPermit)
    (externalFacts := ["进出口品种是否为麻醉药品或国家规定范围内精神药品", "是否持有国务院药监部门颁发的进出口准许证"])

theorem art66_controlled_permit_iff (f : Art66Facts) :
    (art66ControlledDrugImportExportPermit.expected f = .established ↔
      f.isNarcoticOrRegulatedPsychotropicDrug = .negated ∨
      f.holdsStateCouncilDrugAdminImportOrExportPermit = .established) ∧
    (art66ControlledDrugImportExportPermit.expected f = .negated ↔
      f.isNarcoticOrRegulatedPsychotropicDrug = .established ∧
      f.holdsStateCouncilDrugAdminImportOrExportPermit = .negated) := by
  simp [art66ControlledDrugImportExportPermit, LegalModel.literal, fs_or_eq_established_iff, fs_not_eq_established_iff, fs_or_eq_negated_iff, fs_not_eq_negated_iff]

/-- 第 67 条：禁止进口疗效不确切、不良反应大或危害人体健康药品要件。 -/
@[legal_model] structure Art67Facts where
  uncertainEfficacy : FactStatus
  severeAdverseReactions : FactStatus
  otherwiseEndangersHumanHealth : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art67ImportProhibition : LegalModel (Art67Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 67) "1"
      "禁止进口疗效不确切、不良反应大或者因其他原因危害人体健康的药品。")
    "药品存在疗效不确切、不良反应大或因其他原因危害人体健康任一情形的，绝对禁止进口。"
    "已上市药品出现同等情形的注销药品注册证书与禁止进口规则见第83条第2、3款。"
    (fun f => anyFactStatus
      [f.uncertainEfficacy, f.severeAdverseReactions, f.otherwiseEndangersHumanHealth])
    (externalFacts := ["药品是否疗效不确切", "是否不良反应大", "是否因其他原因危害人体健康"])

theorem art67_import_prohibited_iff (f : Art67Facts) :
    (art67ImportProhibition.expected f = .established ↔
      f.uncertainEfficacy = .established ∨ f.severeAdverseReactions = .established ∨
      f.otherwiseEndangersHumanHealth = .established) ∧
    (art67ImportProhibition.expected f = .negated ↔
      f.uncertainEfficacy = .negated ∧ f.severeAdverseReactions = .negated ∧
      f.otherwiseEndangersHumanHealth = .negated) := by
  simp [art67ImportProhibition, LegalModel.literal, fs_any_cons_established_iff, fs_any_nil, fs_any_cons_negated_iff]

/-- 第 68 条：三类药品销售前或进口时强制指定检验要件。 -/
@[legal_model] structure Art68Facts where
  firstTimeSoldInChina : FactStatus
  prescribedBiologicalProduct : FactStatus
  otherStateCouncilPrescribedDrug : FactStatus
  inspectedByDesignatedInstitute : FactStatus
  passedInspection : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art68Outcome where
  mandatoryPreSaleOrImportInspectionRequired : FactStatus
  saleOrImportPermitted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art68MandatoryDesignatedInspection : LegalModel (Art68Facts → Art68Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 68) "1"
      "国务院药品监督管理部门对下列药品在销售前或者进口时，应当指定药品检验机构进行检验；未经检验或者检验不合格的，不得销售或者进口：\n（一）首次在中国境内销售的药品；\n（二）国务院药品监督管理部门规定的生物制品；\n（三）国务院规定的其他药品。")
    "首次在中国境内销售的药品、国务院药监部门规定的生物制品或国务院规定的其他药品，销售前或进口时须经指定检验机构检验合格；未经检验或检验不合格的绝对不得销售或进口。"
    "应当检验而未经检验即销售药品的严厉处罚另见第124条第1款第4项（另案专题覆盖）。"
    (fun f =>
      let req := anyFactStatus
        [f.firstTimeSoldInChina, f.prescribedBiologicalProduct, f.otherStateCouncilPrescribedDrug]
      let ok := req.not.or (f.inspectedByDesignatedInstitute.and f.passedInspection)
      ⟨req, ok⟩)
    (externalFacts := ["是否属三类强制检验药品之一", "是否经指定检验机构检验", "检验是否合格"])

theorem art68_uninspected_or_failed_blocked (f : Art68Facts) :
    ((art68MandatoryDesignatedInspection.expected f).saleOrImportPermitted = .established ↔
      (f.firstTimeSoldInChina = .negated ∧ f.prescribedBiologicalProduct = .negated ∧
       f.otherStateCouncilPrescribedDrug = .negated) ∨
      (f.inspectedByDesignatedInstitute = .established ∧ f.passedInspection = .established)) ∧
    ((art68MandatoryDesignatedInspection.expected f).saleOrImportPermitted = .negated ↔
      (f.firstTimeSoldInChina = .established ∨ f.prescribedBiologicalProduct = .established ∨
       f.otherStateCouncilPrescribedDrug = .established) ∧
      (f.inspectedByDesignatedInstitute = .negated ∨ f.passedInspection = .negated)) := by
  simp [art68MandatoryDesignatedInspection, LegalModel.literal, fs_or_eq_established_iff, fs_not_eq_established_iff, fs_any_cons_negated_iff, fs_any_nil, fs_and_eq_established_iff, fs_any_cons_established_iff, fs_and_eq_negated_iff, fs_or_eq_negated_iff, fs_not_eq_negated_iff]

/-! ## 全输出字段三态普遍刻画定理（第 51 至 60、62 至 68 条） -/

theorem art51_to_art68_full_tristate_spec
    (f51 : Art51Facts) (f52 : Art52Facts) (f53 : Art53Facts) (f54 : Art54Facts)
    (f55 : Art55Facts) (f56 : Art56Facts) (f57 : Art57Facts) (f58 : Art58Facts)
    (f59 : Art59Facts) (f60 : Art60Facts) (f62 : Art62Facts) (f63 : Art63Facts)
    (f64 : Art64Facts) (f65 : Art65Facts) (f66 : Art66Facts) (f67 : Art67Facts)
    (f68 : Art68Facts) :
    (art51DistributionLicenseGate.expected f51 = .established ↔
      ((f51.distType = .wholesale → f51.approvedByProvincialDrugAdmin = .established) ∧
       (f51.distType = .retail → f51.approvedByCountyOrAboveDrugAdmin = .established)) ∧
      f51.holdsDrugDistributionLicense = .established ∧
      f51.licenseSpecifiesValidityAndScope = .established ∧
      f51.withinValidityOrRenewedAndInScope = .established ∧
      f51.meetsArt52AndPublicConveniencePrinciple = .established) ∧
    (art51DistributionLicenseGate.expected f51 = .negated ↔
      (f51.distType = .wholesale ∧ f51.approvedByProvincialDrugAdmin = .negated) ∨
      (f51.distType = .retail ∧ f51.approvedByCountyOrAboveDrugAdmin = .negated) ∨
      f51.holdsDrugDistributionLicense = .negated ∨
      f51.licenseSpecifiesValidityAndScope = .negated ∨
      f51.withinValidityOrRenewedAndInScope = .negated ∨
      f51.meetsArt52AndPublicConveniencePrinciple = .negated) ∧
    (art52DistributionConditions.expected f52 = .negated ↔
      f52.hasCertifiedPharmacistOrPharmaTechs = .negated ∨
      f52.hasCommensuratePremisesEquipmentWarehouseSanitation = .negated ∨
      f52.hasCommensurateQaOrgOrStaff = .negated ∨ f52.hasQualityRegsConformingToGsp = .negated) ∧
    (art53GspAndRetailChainManagement.expected f53 = .negated ↔
      f53.compliesWithGspAndSoundQms = .negated ∨
      (f53.isRetailChainHeadquarters = .established ∧ f53.chainHqUnifiedQmsAndManagesStores = .negated) ∨
      f53.legalRepAndPrincipalLeadFullResponsibility = .negated) ∧
    (art54RxOtcClassification.expected f54 = .negated ↔
      (f54.isPrescriptionDrug = .established ∧
       f54.dispensedPerPrescriptionClassificationRules = .negated) ∨
      f54.compliesWithJointClassificationMeasures = .negated) ∧
    ((art55LawfulProcurementChannel.expected f55).exemptFromLicensedSupplierRule = .established ↔
      f55.category = .chineseHerbalMaterial ∧ f55.onApprovalManagedHerbalList = .negated) ∧
    ((art55LawfulProcurementChannel.expected f55).exemptFromLicensedSupplierRule = .negated ↔
      f55.category ≠ .chineseHerbalMaterial ∨ f55.onApprovalManagedHerbalList = .established) ∧
    ((art55LawfulProcurementChannel.expected f55).procurementLawful =
      (art55LawfulProcurementChannel.expected f55).exemptFromLicensedSupplierRule.or
        f55.purchasedFromMahOrQualifiedMfgOrDist) ∧
    ((art56DistributorIncomingInspection.expected f56).purchaseAndSaleAllowed = .negated ↔
      f56.establishedAndExecutedIncomingInspection = .negated ∨
      f56.verifiedQualificationCertAndOtherMarks = .negated ∨
      f56.meetsPrescribedRequirements = .negated) ∧
    ((art56DistributorIncomingInspection.expected f56).purchaseAndSaleProhibited =
      f56.meetsPrescribedRequirements.not) ∧
    (art57PurchaseSaleRecords.expected f57 = .negated ↔
      f57.hasAuthenticAndCompleteRecords = .negated ∨
      f57.specifiesDrugIdentityAndBatchExpiry = .negated ∨
      f57.specifiesMahManufacturerCounterparty = .negated ∨
      f57.specifiesQuantityPriceDateAndOtherRequired = .negated) ∧
    ((art58RetailDispensingAndHerbalOrigin.expected f58).mustRefuseDispensing = .established ↔
      f58.hasIncompatibilityOrOverdose = .established ∧
      f58.prescribingPhysicianCorrectedOrResigned = .negated) ∧
    ((art58RetailDispensingAndHerbalOrigin.expected f58).mustRefuseDispensing = .negated ↔
      f58.hasIncompatibilityOrOverdose = .negated ∨
      f58.prescribingPhysicianCorrectedOrResigned = .established) ∧
    ((art58RetailDispensingAndHerbalOrigin.expected f58).dispensingLawful = .established ↔
      f58.dispensedByCertifiedPharmacistOrPharmaTech = .established ∧
      f58.prescriptionVerifiedWithoutUnauthorizedChange = .established ∧
      (f58.hasIncompatibilityOrOverdose = .negated ∨
       f58.prescribingPhysicianCorrectedOrResigned = .established)) ∧
    ((art58RetailDispensingAndHerbalOrigin.expected f58).dispensingLawful = .negated ↔
      f58.dispensedByCertifiedPharmacistOrPharmaTech = .negated ∨
      f58.prescriptionVerifiedWithoutUnauthorizedChange = .negated ∨
      (f58.hasIncompatibilityOrOverdose = .established ∧
       f58.prescribingPhysicianCorrectedOrResigned = .negated)) ∧
    ((art58RetailDispensingAndHerbalOrigin.expected f58).retailOverallCompliant =
      FactStatus.all
        [f58.retailAccurateAndExplainsUsageDosagePrecautions,
         (art58RetailDispensingAndHerbalOrigin.expected f58).dispensingLawful,
         f58.sellsChineseHerbalMaterials.not.or f58.herbalOriginMarked]) ∧
    (art59DistributorStorageAndInventoryInspection.expected f59 = .negated ↔
      f59.formulatedAndExecutedStorageSystem = .negated ∨
      f59.tookNecessaryTempMoisturePestRodentMeasures = .negated ∨
      f59.executedInboundAndOutboundInspection = .negated) ∧
    (art60TradeFairHerbalSale.expected f60 = .established ↔
      f60.category = .chineseHerbalMaterial ∧ f60.stateCouncilProvidesOtherwise = .negated) ∧
    (art60TradeFairHerbalSale.expected f60 = .negated ↔
      f60.category ≠ .chineseHerbalMaterial ∨ f60.stateCouncilProvidesOtherwise = .established) ∧
    ((art62OnlinePlatformDuties.expected f62).routineCompliance = .established ↔
      f62.filedWithProvincialDrugAdmin = .established ∧
      f62.auditedMerchantQualificationsAndManagesActivity = .established) ∧
    ((art62OnlinePlatformDuties.expected f62).routineCompliance = .negated ↔
      f62.filedWithProvincialDrugAdmin = .negated ∨
      f62.auditedMerchantQualificationsAndManagesActivity = .negated) ∧
    ((art62OnlinePlatformDuties.expected f62).violationResponseCompliant = .negated ↔
      (f62.discoveredViolation = .established ∧
       f62.timelyStoppedAndImmediatelyReportedToCountyDrugAdmin = .negated) ∨
      (f62.discoveredSeriousViolation = .established ∧
       f62.immediatelyStoppedPlatformService = .negated)) ∧
    ((art62OnlinePlatformDuties.expected f62).overallCompliant =
      (art62OnlinePlatformDuties.expected f62).routineCompliance.and
        (art62OnlinePlatformDuties.expected f62).violationResponseCompliant) ∧
    (art63NewOrForeignIntroducedHerbSale.expected f63 = .negated ↔
      f63.isNewlyDiscoveredOrForeignIntroducedHerb = .established ∧
      f63.approvedByStateCouncilDrugAdmin = .negated) ∧
    ((art64DrugPortImportAndCustoms.expected f64).customsReleasePermitted =
      f64.holdsImportDrugClearanceSheet) ∧
    ((art64DrugPortImportAndCustoms.expected f64).importProcedureFullyCompliant = .negated ↔
      f64.importedViaApprovedDrugPort = .negated ∨ f64.filedWithPortDrugAdmin = .negated ∨
      f64.holdsImportDrugClearanceSheet = .negated ∨
      f64.notifiedInspectionInstituteForSampling = .negated) ∧
    (art65UrgentClinicalSmallImport.expected f65 = .negated ↔
      f65.clinicallyUrgentSmallQuantityByMedicalInst = .negated ∨
      f65.approvedByStateCouncilOrAuthorizedProvincialGov = .negated ∨
      f65.usedOnlyWithinDesignatedMedicalInst = .negated ∨
      f65.usedOnlyForSpecificMedicalPurpose = .negated) ∧
    (art66ControlledDrugImportExportPermit.expected f66 = .negated ↔
      f66.isNarcoticOrRegulatedPsychotropicDrug = .established ∧
      f66.holdsStateCouncilDrugAdminImportOrExportPermit = .negated) ∧
    (art67ImportProhibition.expected f67 = .negated ↔
      f67.uncertainEfficacy = .negated ∧ f67.severeAdverseReactions = .negated ∧
      f67.otherwiseEndangersHumanHealth = .negated) ∧
    ((art68MandatoryDesignatedInspection.expected f68).mandatoryPreSaleOrImportInspectionRequired = .established ↔
      f68.firstTimeSoldInChina = .established ∨ f68.prescribedBiologicalProduct = .established ∨
      f68.otherStateCouncilPrescribedDrug = .established) ∧
    ((art68MandatoryDesignatedInspection.expected f68).mandatoryPreSaleOrImportInspectionRequired = .negated ↔
      f68.firstTimeSoldInChina = .negated ∧ f68.prescribedBiologicalProduct = .negated ∧
      f68.otherStateCouncilPrescribedDrug = .negated) ∧
    ((art68MandatoryDesignatedInspection.expected f68).saleOrImportPermitted = .negated ↔
      (f68.firstTimeSoldInChina = .established ∨ f68.prescribedBiologicalProduct = .established ∨
       f68.otherStateCouncilPrescribedDrug = .established) ∧
      (f68.inspectedByDesignatedInstitute = .negated ∨ f68.passedInspection = .negated)) := by
  have h51 :
      (art51DistributionLicenseGate.expected f51 = .established ↔
        ((f51.distType = .wholesale → f51.approvedByProvincialDrugAdmin = .established) ∧
         (f51.distType = .retail → f51.approvedByCountyOrAboveDrugAdmin = .established)) ∧
        f51.holdsDrugDistributionLicense = .established ∧
        f51.licenseSpecifiesValidityAndScope = .established ∧
        f51.withinValidityOrRenewedAndInScope = .established ∧
        f51.meetsArt52AndPublicConveniencePrinciple = .established) ∧
      (art51DistributionLicenseGate.expected f51 = .negated ↔
        (f51.distType = .wholesale ∧ f51.approvedByProvincialDrugAdmin = .negated) ∨
        (f51.distType = .retail ∧ f51.approvedByCountyOrAboveDrugAdmin = .negated) ∨
        f51.holdsDrugDistributionLicense = .negated ∨
        f51.licenseSpecifiesValidityAndScope = .negated ∨
        f51.withinValidityOrRenewedAndInScope = .negated ∨
        f51.meetsArt52AndPublicConveniencePrinciple = .negated) := by
    cases hd : f51.distType <;>
      simp [art51DistributionLicenseGate, LegalModel.literal, hd,
        fs_all_cons_established_iff, fs_all_cons_negated_iff, fs_all_nil]
  have h55 :
      ((art55LawfulProcurementChannel.expected f55).exemptFromLicensedSupplierRule = .established ↔
        f55.category = .chineseHerbalMaterial ∧ f55.onApprovalManagedHerbalList = .negated) ∧
      ((art55LawfulProcurementChannel.expected f55).exemptFromLicensedSupplierRule = .negated ↔
        f55.category ≠ .chineseHerbalMaterial ∨ f55.onApprovalManagedHerbalList = .established) ∧
      ((art55LawfulProcurementChannel.expected f55).procurementLawful =
        (art55LawfulProcurementChannel.expected f55).exemptFromLicensedSupplierRule.or
          f55.purchasedFromMahOrQualifiedMfgOrDist) := by
    cases hc : f55.category <;>
      simp [art55LawfulProcurementChannel, LegalModel.literal, hc,
        fs_not_eq_established_iff, fs_not_eq_negated_iff]
  have h60 :
      (art60TradeFairHerbalSale.expected f60 = .established ↔
        f60.category = .chineseHerbalMaterial ∧ f60.stateCouncilProvidesOtherwise = .negated) ∧
      (art60TradeFairHerbalSale.expected f60 = .negated ↔
        f60.category ≠ .chineseHerbalMaterial ∨ f60.stateCouncilProvidesOtherwise = .established) := by
    cases hc : f60.category <;>
      simp [art60TradeFairHerbalSale, LegalModel.literal, hc,
        fs_not_eq_established_iff, fs_not_eq_negated_iff]
  simp [art52DistributionConditions, art53GspAndRetailChainManagement,
    art54RxOtcClassification,
    art56DistributorIncomingInspection, art57PurchaseSaleRecords,
    art58RetailDispensingAndHerbalOrigin, art59DistributorStorageAndInventoryInspection,
    art62OnlinePlatformDuties, art63NewOrForeignIntroducedHerbSale,
    art64DrugPortImportAndCustoms, art65UrgentClinicalSmallImport,
    art66ControlledDrugImportExportPermit, art67ImportProhibition,
    art68MandatoryDesignatedInspection, LegalModel.literal,
    fs_all_cons_established_iff, fs_all_cons_negated_iff, fs_all_nil_established, fs_all_nil_negated,
    fs_any_cons_established_iff, fs_any_cons_negated_iff, fs_any_nil_established, fs_any_nil_negated,
    fs_and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff,
    and_assoc, h51, h55, h60]

end CnLaw.Semantics.Administrative.DrugAdministrationDisjoint.DistributionAndImport
