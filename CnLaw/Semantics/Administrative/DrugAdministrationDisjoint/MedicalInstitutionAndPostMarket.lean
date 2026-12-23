import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Administrative.DrugAdministrationDisjoint.Common
import CnLaw.Semantics.Administrative.DrugAdministrationDisjoint.DistributionAndImport

/-!
# 《中华人民共和国药品管理法》第六章 医疗机构药事管理与第七章 药品上市后管理（未认领条款：第 69 至 75、77、79 至 83 条）

- **正式法名**：《中华人民共和国药品管理法》（全国目录 `cn_04_007`）
- **版本与施行**：2019 年 8 月 26 日修订，2019 年 12 月 1 日施行（版本键 `2019-12-01`；
  原文逐字核对固定镜像 `lexifina/china-law@8cfb75cfc5/法律/药品管理法`）。
- **已建模条款**：第六章未覆盖的 7 条（第 69 至 75 条）与第七章未覆盖的 6 条（第 77 条、第 79 至 83 条），共 13 条。
  第 76 条与第 78 条已由主干既有模块 `CnLaw.Semantics.Administrative.DrugAdministration.MarketAccess` 覆盖，本模块严格隔离不重复登记。
- **核心跨条与公历期限证明**：
  1. `art58_art73_prescription_override_symmetry`：零售药店（第 58 条）与医疗机构（第 73 条）处方配伍禁忌/超剂量拒绝调配及医师更正重签覆盖之精确对称；
  2. `art81_five_and_fifteen_day_calendar_boundaries`：已确认严重不良反应后 5 个公历日组织鉴定、自鉴定结论作出之日起 15 个公历日作出行政处理决定的精确公历日历边界。
-/

namespace CnLaw.Semantics.Administrative.DrugAdministrationDisjoint.MedicalInstitutionAndPostMarket

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.LegalModel
open CnLaw.Semantics.Administrative.DrugAdministrationDisjoint
open CnLaw.Semantics.Administrative.DrugAdministrationDisjoint.DistributionAndImport

/-! ## 第六章：医疗机构药事管理（第 69 至 75 条） -/

/-- 第 69 条：医疗机构药师配备及非药学技术人员不得直接从事药剂技术工作要件。 -/
@[legal_model] structure Art69Facts where
  staffsCertifiedPharmacistOrPharmaTechs : FactStatus
  operatorIsPharmacyTechnician : FactStatus
  directlyPerformsPharmacyTechnicalWork : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art69Outcome where
  unauthorizedPharmacyWorkViolation : FactStatus
  staffingCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art69MedicalInstPharmacistStaffing : LegalModel (Art69Facts → Art69Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 69) "1"
      "医疗机构应当配备依法经过资格认定的药师或者其他药学技术人员，负责本单位的药品管理、处方审核和调配、合理用药指导等工作。非药学技术人员不得直接从事药剂技术工作。")
    "医疗机构须配备依法资格认定的药师或其他药学技术人员，严禁非药学技术人员直接从事药剂技术工作。"
    "违反本法规定聘用人员的责令解聘与五万至二十万元罚款见第140条。"
    (fun f =>
      let violation := f.operatorIsPharmacyTechnician.not.and f.directlyPerformsPharmacyTechnicalWork
      ⟨violation, f.staffsCertifiedPharmacistOrPharmaTechs.and violation.not⟩)
    (externalFacts := ["是否配备依法资格认定的药师或其他药学技术人员", "操作人员是否为药学技术人员", "是否直接从事药剂技术工作"])

theorem art69_non_pharma_tech_barred (f : Art69Facts) :
    ((art69MedicalInstPharmacistStaffing.expected f).unauthorizedPharmacyWorkViolation = .established ↔
      f.operatorIsPharmacyTechnician = .negated ∧
      f.directlyPerformsPharmacyTechnicalWork = .established) ∧
    ((art69MedicalInstPharmacistStaffing.expected f).unauthorizedPharmacyWorkViolation = .negated ↔
      f.operatorIsPharmacyTechnician = .established ∨
      f.directlyPerformsPharmacyTechnicalWork = .negated) := by
  simp [art69MedicalInstPharmacistStaffing, LegalModel.literal, fs_and_eq_established_iff, fs_not_eq_established_iff, fs_and_eq_negated_iff, fs_not_eq_negated_iff]

/-- 第 70 条：医疗机构进货检查验收与不合格禁止购进使用要件。 -/
@[legal_model] structure Art70Facts where
  establishedAndExecutedIncomingInspection : FactStatus
  verifiedQualificationCertAndOtherMarks : FactStatus
  meetsPrescribedRequirements : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art70Outcome where
  purchaseAndUseAllowed : FactStatus
  purchaseAndUseProhibited : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art70MedicalInstIncomingInspection : LegalModel (Art70Facts → Art70Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 70) "1"
      "医疗机构购进药品，应当建立并执行进货检查验收制度，验明药品合格证明和其他标识；不符合规定要求的，不得购进和使用。")
    "医疗机构购进药品须建立并执行进货检查验收制度，验明合格证明和其他标识；不符合规定要求的不得购进和使用。"
    "医疗机构使用假药、劣药的行政责任见第119条。"
    (fun f =>
      let ok := FactStatus.all
        [f.establishedAndExecutedIncomingInspection, f.verifiedQualificationCertAndOtherMarks,
         f.meetsPrescribedRequirements]
      ⟨ok, f.meetsPrescribedRequirements.not⟩)
    (externalFacts := ["是否建立并执行进货检查验收制度", "是否验明合格证明和其他标识", "是否符合规定要求"])

theorem art70_medical_incoming_iff (f : Art70Facts) :
    ((art70MedicalInstIncomingInspection.expected f).purchaseAndUseAllowed = .established ↔
      f.establishedAndExecutedIncomingInspection = .established ∧
      f.verifiedQualificationCertAndOtherMarks = .established ∧
      f.meetsPrescribedRequirements = .established) ∧
    ((art70MedicalInstIncomingInspection.expected f).purchaseAndUseAllowed = .negated ↔
      f.establishedAndExecutedIncomingInspection = .negated ∨
      f.verifiedQualificationCertAndOtherMarks = .negated ∨
      f.meetsPrescribedRequirements = .negated) := by
  simp [art70MedicalInstIncomingInspection, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff]

/-- 第 71 条：医疗机构药品仓储设施、卫生环境与保管制度要件。 -/
@[legal_model] structure Art71Facts where
  hasCommensuratePremisesEquipmentWarehouseSanitation : FactStatus
  formulatedAndExecutedStorageSystem : FactStatus
  tookNecessaryTempMoisturePestRodentMeasures : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art71MedicalInstDrugStorage : LegalModel (Art71Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 71) "1"
      "医疗机构应当有与所使用药品相适应的场所、设备、仓储设施和卫生环境，制定和执行药品保管制度，采取必要的冷藏、防冻、防潮、防虫、防鼠等措施，保证药品质量。")
    "医疗机构须具备与使用药品相适应的场所、设备、仓储设施和卫生环境，制定执行药品保管制度并采取必要温湿度防虫防鼠措施。"
    "与药品经营企业第59条保管义务并列。"
    (fun f => FactStatus.all
      [f.hasCommensuratePremisesEquipmentWarehouseSanitation,
       f.formulatedAndExecutedStorageSystem,
       f.tookNecessaryTempMoisturePestRodentMeasures])
    (externalFacts := ["是否具备相适应场所设备仓储和卫生环境", "是否制定执行保管制度", "是否采取必要冷藏防冻防潮防虫防鼠措施"])

theorem art71_storage_iff (f : Art71Facts) :
    (art71MedicalInstDrugStorage.expected f = .established ↔
      f.hasCommensuratePremisesEquipmentWarehouseSanitation = .established ∧
      f.formulatedAndExecutedStorageSystem = .established ∧
      f.tookNecessaryTempMoisturePestRodentMeasures = .established) ∧
    (art71MedicalInstDrugStorage.expected f = .negated ↔
      f.hasCommensuratePremisesEquipmentWarehouseSanitation = .negated ∨
      f.formulatedAndExecutedStorageSystem = .negated ∨
      f.tookNecessaryTempMoisturePestRodentMeasures = .negated) := by
  simp [art71MedicalInstDrugStorage, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff]

/-- 第 72 条：医疗机构合理用药审核及其他药品使用单位准用要件。 -/
@[legal_model] structure Art72Facts where
  isMedicalInstOrOtherDrugUsingUnit : FactStatus
  adheresToSafeEffectiveEconomicalRationalPrinciples : FactStatus
  followsClinicalGuidelinesAndPackageInserts : FactStatus
  reviewsPrescriptionAndOrderAppropriateness : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art72RationalMedicationAndOtherUnits : LegalModel (Art72Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 72) "1"
      "医疗机构应当坚持安全有效、经济合理的用药原则，遵循药品临床应用指导原则、临床诊疗指南和药品说明书等合理用药，对医师处方、用药医嘱的适宜性进行审核。")
    "医疗机构及医疗机构以外的其他药品使用单位均须坚持安全有效、经济合理用药原则，遵循临床应用指导原则、临床诊疗指南和药品说明书，并对医师处方和用药医嘱进行适宜性审核。"
    "第2款明确医疗机构以外的其他药品使用单位准用本法关于医疗机构使用药品的规定。"
    (fun f =>
      f.isMedicalInstOrOtherDrugUsingUnit.not.or
        (FactStatus.all
          [f.adheresToSafeEffectiveEconomicalRationalPrinciples,
           f.followsClinicalGuidelinesAndPackageInserts,
           f.reviewsPrescriptionAndOrderAppropriateness]))
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 72) "2"
        "医疗机构以外的其他药品使用单位，应当遵守本法有关医疗机构使用药品的规定。")
        "第2款将医疗机构药品使用规范扩展至其他药品使用单位。"
    ])
    (externalFacts := ["主体是否为医疗机构或其他药品使用单位", "是否坚持安全有效经济合理原则", "是否遵循临床指导原则诊疗指南与说明书", "是否审核处方和用药医嘱适宜性"])

theorem art72_rational_use_iff (f : Art72Facts) :
    (art72RationalMedicationAndOtherUnits.expected f = .established ↔
      f.isMedicalInstOrOtherDrugUsingUnit = .negated ∨
      (f.adheresToSafeEffectiveEconomicalRationalPrinciples = .established ∧
       f.followsClinicalGuidelinesAndPackageInserts = .established ∧
       f.reviewsPrescriptionAndOrderAppropriateness = .established)) ∧
    (art72RationalMedicationAndOtherUnits.expected f = .negated ↔
      f.isMedicalInstOrOtherDrugUsingUnit = .established ∧
      (f.adheresToSafeEffectiveEconomicalRationalPrinciples = .negated ∨
       f.followsClinicalGuidelinesAndPackageInserts = .negated ∨
       f.reviewsPrescriptionAndOrderAppropriateness = .negated)) := by
  simp [art72RationalMedicationAndOtherUnits, LegalModel.literal, fs_or_eq_established_iff, fs_not_eq_established_iff, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff, fs_or_eq_negated_iff, fs_not_eq_negated_iff]

/-- 第 73 条：医疗机构药师处方调配核对与配伍禁忌/超剂量拒绝调配要件。 -/
@[legal_model] structure Art73Facts where
  dispensedByCertifiedPharmacistOrPharmaTech : FactStatus
  prescriptionVerifiedWithoutUnauthorizedChange : FactStatus
  hasIncompatibilityOrOverdose : FactStatus
  prescribingPhysicianCorrectedOrResigned : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art73Outcome where
  mustRefuseDispensing : FactStatus
  dispensingLawful : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art73MedicalInstPrescriptionDispensing : LegalModel (Art73Facts → Art73Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 73) "1"
      "依法经过资格认定的药师或者其他药学技术人员调配处方，应当进行核对，对处方所列药品不得擅自更改或者代用。对有配伍禁忌或者超剂量的处方，应当拒绝调配；必要时，经处方医师更正或者重新签字，方可调配。")
    "医疗机构药师或其他药学技术人员调配处方须经核对且不得擅自更改代用；遇配伍禁忌或超剂量处方必须拒绝调配，必要时经处方医师更正或重新签字后方可调配。"
    "与药品经营企业零售端第58条第1款处方调配规则保持完全对称。"
    (fun f =>
      let mustRefuse := f.hasIncompatibilityOrOverdose.and f.prescribingPhysicianCorrectedOrResigned.not
      let ok := FactStatus.all
        [f.dispensedByCertifiedPharmacistOrPharmaTech,
         f.prescriptionVerifiedWithoutUnauthorizedChange,
         mustRefuse.not]
      ⟨mustRefuse, ok⟩)
    (externalFacts := ["是否由依法资格认定的药师或其他药学技术人员调配", "是否核对且无擅自更改代用", "是否存在配伍禁忌或超剂量", "处方医师是否更正或重新签字"])

/-- 跨条对称定理（第 58 条第 1 款 vs. 第 73 条）：
药品经营企业零售端与医疗机构院内端在处方核对、配伍禁忌/超剂量拒绝调配及医师更正/重签放行闸门上逻辑完全同构。 -/
theorem art58_art73_prescription_override_symmetry
    (p v io ov : FactStatus) (r s o : FactStatus) :
    (art58RetailDispensingAndHerbalOrigin.expected ⟨r, p, v, io, ov, s, o⟩).mustRefuseDispensing =
      (art73MedicalInstPrescriptionDispensing.expected ⟨p, v, io, ov⟩).mustRefuseDispensing ∧
    (art58RetailDispensingAndHerbalOrigin.expected ⟨r, p, v, io, ov, s, o⟩).dispensingLawful =
      (art73MedicalInstPrescriptionDispensing.expected ⟨p, v, io, ov⟩).dispensingLawful := by
  exact ⟨rfl, rfl⟩

/-- 第 74 条：医疗机构制剂许可证准入与到期复审要件。 -/
@[legal_model] structure Art74Facts where
  approvedByProvincialDrugAdmin : FactStatus
  holdsMedicalInstPreparationLicense : FactStatus
  licenseSpecifiesValidityAndNotExpired : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art74PreparationLicenseGate : LegalModel (Art74Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 74) "1"
      "医疗机构配制制剂，应当经所在地省、自治区、直辖市人民政府药品监督管理部门批准，取得医疗机构制剂许可证。无医疗机构制剂许可证的，不得配制制剂。")
    "医疗机构配制制剂须经所在地省级药监部门批准取得有效期内《医疗机构制剂许可证》，无证不得配制，到期须重新审查发证。"
    "医疗机构自配制剂品种范围、院内使用及禁入市场销售规则见既有模块第76条，违规市场销售罚则见第133条。"
    (fun f => FactStatus.all
      [f.approvedByProvincialDrugAdmin, f.holdsMedicalInstPreparationLicense,
       f.licenseSpecifiesValidityAndNotExpired])
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 74) "2"
        "医疗机构制剂许可证应当标明有效期，到期重新审查发证。")
        "第2款明确医疗机构制剂许可证有效期及到期重审发证要求。"
    ])
    (externalFacts := ["是否经省级药监部门批准", "是否取得医疗机构制剂许可证", "是否标明有效期且在有效期内或已到期重审发证"])

theorem art74_prep_license_iff (f : Art74Facts) :
    (art74PreparationLicenseGate.expected f = .established ↔
      f.approvedByProvincialDrugAdmin = .established ∧
      f.holdsMedicalInstPreparationLicense = .established ∧
      f.licenseSpecifiesValidityAndNotExpired = .established) ∧
    (art74PreparationLicenseGate.expected f = .negated ↔
      f.approvedByProvincialDrugAdmin = .negated ∨
      f.holdsMedicalInstPreparationLicense = .negated ∨
      f.licenseSpecifiesValidityAndNotExpired = .negated) := by
  simp [art74PreparationLicenseGate, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff]

/-- 第 75 条：医疗机构配制制剂条件、核准工艺与药用原辅包要求要件。 -/
@[legal_model] structure Art75Facts where
  hasQualityAssuringFacilitiesSystemsInstrumentsSanitation : FactStatus
  followsApprovedCompoundingProcess : FactStatus
  rawMaterialsExcipientsPackagingMeetPharmaUse : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art75PreparationCompoundingStandards : LegalModel (Art75Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 75) "1"
      "医疗机构配制制剂，应当有能够保证制剂质量的设施、管理制度、检验仪器和卫生环境。")
    "医疗机构配制制剂须具备保证制剂质量的设施、管理制度、检验仪器和卫生环境，严格按核准工艺配制且所需原料、辅料和包装材料符合药用要求。"
    "中药制剂配制另有规定的例外衔接中医药法及第76条第1款。"
    (fun f => FactStatus.all
      [f.hasQualityAssuringFacilitiesSystemsInstrumentsSanitation,
       f.followsApprovedCompoundingProcess,
       f.rawMaterialsExcipientsPackagingMeetPharmaUse])
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 75) "2"
        "医疗机构配制制剂，应当按照经核准的工艺进行，所需的原料、辅料和包装材料等应当符合药用要求。")
        "第2款明确按核准工艺配制与原辅包药用要求。"
    ])
    (externalFacts := ["是否具备保证质量的设施制度仪器与卫生环境", "是否按核准工艺配制", "原料辅料包装材料是否符合药用要求"])

theorem art75_compounding_iff (f : Art75Facts) :
    (art75PreparationCompoundingStandards.expected f = .established ↔
      f.hasQualityAssuringFacilitiesSystemsInstrumentsSanitation = .established ∧
      f.followsApprovedCompoundingProcess = .established ∧
      f.rawMaterialsExcipientsPackagingMeetPharmaUse = .established) ∧
    (art75PreparationCompoundingStandards.expected f = .negated ↔
      f.hasQualityAssuringFacilitiesSystemsInstrumentsSanitation = .negated ∨
      f.followsApprovedCompoundingProcess = .negated ∨
      f.rawMaterialsExcipientsPackagingMeetPharmaUse = .negated) := by
  simp [art75PreparationCompoundingStandards, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff]

/-! ## 第七章：药品上市后管理（第 77 条、第 79 至 83 条） -/

/-- 第 77 条：持有人上市后风险管理计划与主动上市后研究要件。 -/
@[legal_model] structure Art77Facts where
  formulatedPostMarketRiskManagementPlan : FactStatus
  conductsProactivePostMarketResearch : FactStatus
  furtherConfirmsSafetyEfficacyQuality : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art77PostMarketRiskPlanAndResearch : LegalModel (Art77Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 77) "1"
      "药品上市许可持有人应当制定药品上市后风险管理计划，主动开展药品上市后研究，对药品的安全性、有效性和质量可控性进行进一步确证，加强对已上市药品的持续管理。")
    "持有人须制定药品上市后风险管理计划并主动开展上市后研究以进一步确证药品安全性、有效性和质量可控性。"
    "未制定上市后风险管理计划或未按规定开展上市后研究的罚则见第127条第6、7项；附条件批准药品专项研究义务见既有模块第78条。"
    (fun f => FactStatus.all
      [f.formulatedPostMarketRiskManagementPlan, f.conductsProactivePostMarketResearch,
       f.furtherConfirmsSafetyEfficacyQuality])
    (externalFacts := ["是否制定药品上市后风险管理计划", "是否主动开展上市后研究", "是否进一步确证安全性有效性和质量可控性"])

theorem art77_post_market_plan_iff (f : Art77Facts) :
    (art77PostMarketRiskPlanAndResearch.expected f = .established ↔
      f.formulatedPostMarketRiskManagementPlan = .established ∧
      f.conductsProactivePostMarketResearch = .established ∧
      f.furtherConfirmsSafetyEfficacyQuality = .established) ∧
    (art77PostMarketRiskPlanAndResearch.expected f = .negated ↔
      f.formulatedPostMarketRiskManagementPlan = .negated ∨
      f.conductsProactivePostMarketResearch = .negated ∨
      f.furtherConfirmsSafetyEfficacyQuality = .negated) := by
  simp [art77PostMarketRiskPlanAndResearch, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff]

/-- 第 79 条：药品生产过程变更分类级别。 -/
@[legal_model, legal_non_action] inductive Art79ChangeClass where
  | majorChange
  | otherChange
  deriving DecidableEq, Repr

@[legal_model] def art79ChangeClasses : LegalModel (List Art79ChangeClass) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 79) "1"
      "对药品生产过程中的变更，按照其对药品安全性、有效性和质量可控性的风险和产生影响的程度，实行分类管理。属于重大变更的，应当经国务院药品监督管理部门批准，其他变更应当按照国务院药品监督管理部门的规定备案或者报告。")
    "第79条第1款将药品生产过程变更区分为重大变更与其他变更两类。"
    "重大变更须经批准，其他变更须按规定备案或者报告。"
    [.majorChange, .otherChange]

@[legal_model] def art79ChangeClassTerms : LegalModel.EnumerationMapping art79ChangeClasses :=
  art79ChangeClasses.mapAtoms [
    ("重大变更", .majorChange),
    ("其他变更", .otherChange)
  ]

/-- 第 79 条：药品生产过程变更分类审批/备案报告与全面评估验证要件。 -/
@[legal_model] structure Art79Facts where
  changeClass : Art79ChangeClass
  approvedByStateCouncilDrugAdmin : FactStatus
  filedOrReportedPerStateCouncilRules : FactStatus
  comprehensivelyAssessedAndVerifiedImpact : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art79ManufacturingChangeControl : LegalModel (Art79Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 79) "1"
      "对药品生产过程中的变更，按照其对药品安全性、有效性和质量可控性的风险和产生影响的程度，实行分类管理。属于重大变更的，应当经国务院药品监督管理部门批准，其他变更应当按照国务院药品监督管理部门的规定备案或者报告。")
    "药品生产过程变更实行风险分级分类管理：重大变更须经国务院药监部门批准，其他变更须按规定备案或报告，且所有变更均须经持有人全面评估、验证其对药品三性的影响。"
    "未经批准重大变更的严厉处罚另见第124条第1款第7项（另案专题覆盖）；其他变更未按规定备案报告的处罚见第127条第5项。"
    (fun f =>
      let procOk :=
        match f.changeClass with
        | .majorChange => f.approvedByStateCouncilDrugAdmin
        | .otherChange => f.filedOrReportedPerStateCouncilRules
      procOk.and f.comprehensivelyAssessedAndVerifiedImpact)
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 79) "2"
        "药品上市许可持有人应当按照国务院药品监督管理部门的规定，全面评估、验证变更事项对药品安全性、有效性和质量可控性的影响。")
        "第2款明确持有人对所有变更事项的全面评估与验证前置义务。"
    ])
    (externalFacts := ["变更属重大变更还是其他变更", "重大变更是否获国务院药监部门批准", "其他变更是否按规定备案或报告", "持有人是否全面评估验证对药品三性的影响"])

theorem art79_major_vs_other_change_gate :
    art79ManufacturingChangeControl.expected ⟨.majorChange, .negated, .established, .established⟩ = .negated ∧
    art79ManufacturingChangeControl.expected ⟨.majorChange, .established, .negated, .established⟩ = .established ∧
    art79ManufacturingChangeControl.expected ⟨.otherChange, .negated, .established, .established⟩ = .established := by
  decide

/-- 第 80 条：持有人上市后不良反应监测与风险控制要件。 -/
@[legal_model] structure Art80Facts where
  proactivelyCollectsAndAnalyzesSuspectedAdr : FactStatus
  riskIdentified : FactStatus
  timelyTakesRiskControlMeasures : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art80MahAdrMonitoring : LegalModel (Art80Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 80) "1"
      "药品上市许可持有人应当开展药品上市后不良反应监测，主动收集、跟踪分析疑似药品不良反应信息，对已识别风险的药品及时采取风险控制措施。")
    "持有人须开展上市后不良反应监测，主动收集跟踪分析疑似不良反应信息，并对已识别风险及时采取风险控制措施。"
    "持有人未按规定开展不良反应监测的罚则见第134条第1款。"
    (fun f =>
      f.proactivelyCollectsAndAnalyzesSuspectedAdr.and
        (f.riskIdentified.not.or f.timelyTakesRiskControlMeasures))
    (externalFacts := ["是否主动收集跟踪分析疑似不良反应信息", "是否已识别药品风险", "对已识别风险是否及时采取风险控制措施"])

theorem art80_adr_monitoring_iff (f : Art80Facts) :
    (art80MahAdrMonitoring.expected f = .established ↔
      f.proactivelyCollectsAndAnalyzesSuspectedAdr = .established ∧
      (f.riskIdentified = .negated ∨ f.timelyTakesRiskControlMeasures = .established)) ∧
    (art80MahAdrMonitoring.expected f = .negated ↔
      f.proactivelyCollectsAndAnalyzesSuspectedAdr = .negated ∨
      (f.riskIdentified = .established ∧ f.timelyTakesRiskControlMeasures = .negated)) := by
  simp [art80MahAdrMonitoring, LegalModel.literal, fs_and_eq_established_iff, fs_or_eq_established_iff, fs_not_eq_established_iff, fs_and_eq_negated_iff, fs_or_eq_negated_iff, fs_not_eq_negated_iff]

/-- 第 81 条：四类法定疑似不良反应报告义务主体枚举（供与第 134 条罚则主体覆盖对照）。 -/
@[legal_model, legal_non_action] inductive Art81ReportingEntity where
  | mah
  | drugManufacturer
  | drugDistributor
  | medicalInstitution
  deriving DecidableEq, Repr

@[legal_model] def art81ReportingEntities : LegalModel (List Art81ReportingEntity) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 81) "1"
      "药品上市许可持有人、药品生产企业、药品经营企业和医疗机构应当经常考察本单位所生产、经营、使用的药品质量、疗效和不良反应。发现疑似不良反应的，应当及时向药品监督管理部门和卫生健康主管部门报告。具体办法由国务院药品监督管理部门会同国务院卫生健康主管部门制定。")
    "第81条第1款明列四类疑似不良反应报告义务主体。"
    "用于与第134条三款处罚主体覆盖范围作结构对照。"
    [.mah, .drugManufacturer, .drugDistributor, .medicalInstitution]

@[legal_model] def art81ReportingEntityTerms : LegalModel.EnumerationMapping art81ReportingEntities :=
  art81ReportingEntities.mapAtoms [
    ("药品上市许可持有人", .mah),
    ("药品生产企业", .drugManufacturer),
    ("药品经营企业", .drugDistributor),
    ("医疗机构", .medicalInstitution)
  ]

/-- 第 81 条：疑似不良反应双部门报告及严重不良反应 5 日鉴定 + 15 日行政处理精确公历链要件（`entity = none` 表示非本条列举四类主体）。 -/
@[legal_model] structure Art81Facts where
  entity : Option Art81ReportingEntity
  suspectedAdrFound : FactStatus
  timelyReportedToDrugAdminAndHealthCommission : FactStatus
  seriousAdrConfirmed : FactStatus
  emergencyControlTakenByStateCouncilOrProvincialDrugAdmin : FactStatus
  confirmationDate : Ymd
  appraisalOrganizedDate : Ymd
  appraisalConclusionDate : Ymd
  adminDecisionDate : Ymd
  deriving DecidableEq, Repr

@[legal_model] structure Art81Outcome where
  entityReportingDutyTriggered : FactStatus
  entityReportingCompliant : FactStatus
  appraisalWithinFiveDays : FactStatus
  decisionWithinFifteenDays : FactStatus
  seriousAdrEmergencyResponseCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art81AdrReportingAndEmergencyTimeline : LegalModel (Art81Facts → Art81Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 81) "1"
      "药品上市许可持有人、药品生产企业、药品经营企业和医疗机构应当经常考察本单位所生产、经营、使用的药品质量、疗效和不良反应。发现疑似不良反应的，应当及时向药品监督管理部门和卫生健康主管部门报告。具体办法由国务院药品监督管理部门会同国务院卫生健康主管部门制定。")
    "持有人、药品生产企业、药品经营企业和医疗机构四类主体发现疑似不良反应均须及时向药监部门和卫健主管部门报告；已确认严重不良反应的，国务院或省级药监部门须采取紧急控制措施，在5个公历日内组织鉴定并自鉴定结论作出之日起15个公历日内作出行政处理决定。"
    "五日与十五日均通过 `CnLaw.Kernel.TimePeriod.Ymd.addDays?` 按精确公历日历计算；第81条第1款义务涵盖“药品生产企业”而第134条未单列非持有人药品生产企业罚则的结构缺口见 EnterpriseLiabilityDisjoint 模块专证。"
    (fun f =>
      let isCovered :=
        match f.entity with
        | some _ => FactStatus.established
        | none => FactStatus.negated
      let repTriggered := isCovered.and f.suspectedAdrFound
      let repOk := repTriggered.not.or f.timelyReportedToDrugAdminAndHealthCommission
      let within5 := withinCalendarDays f.confirmationDate f.appraisalOrganizedDate 5
      let within15 := withinCalendarDays f.appraisalConclusionDate f.adminDecisionDate 15
      let seriousOk := f.seriousAdrConfirmed.not.or
        (FactStatus.all
          [f.emergencyControlTakenByStateCouncilOrProvincialDrugAdmin, within5, within15])
      ⟨repTriggered, repOk, within5, within15, seriousOk⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 81) "2"
        "对已确认发生严重不良反应的药品，由国务院药品监督管理部门或者省、自治区、直辖市人民政府药品监督管理部门根据实际情况采取停止生产、销售、使用等紧急控制措施，并应当在五日内组织鉴定，自鉴定结论作出之日起十五日内依法作出行政处理决定。")
        "第2款确立严重不良反应紧急控制措施及5日组织鉴定、15日作出行政处理决定的双阶段法定时限。"
    ])
    (externalFacts := ["义务主体类别", "是否发现疑似不良反应并向药监与卫健双部门报告", "是否确认发生严重不良反应及各节点公历日期"])

theorem art81_five_and_fifteen_day_calendar_boundaries :
    let d0 : Ymd := ⟨2024, 2, 26⟩
    let d5 : Ymd := ⟨2024, 3, 2⟩
    let d6 : Ymd := ⟨2024, 3, 3⟩
    let c0 : Ymd := ⟨2024, 3, 10⟩
    let c15 : Ymd := ⟨2024, 3, 25⟩
    let c16 : Ymd := ⟨2024, 3, 26⟩
    (art81AdrReportingAndEmergencyTimeline.expected
      ⟨some .mah, .established, .established, .established, .established, d0, d5, c0, c15⟩).seriousAdrEmergencyResponseCompliant = .established ∧
    (art81AdrReportingAndEmergencyTimeline.expected
      ⟨some .mah, .established, .established, .established, .established, d0, d6, c0, c15⟩).appraisalWithinFiveDays = .negated ∧
    (art81AdrReportingAndEmergencyTimeline.expected
      ⟨some .mah, .established, .established, .established, .established, d0, d5, c0, c16⟩).decisionWithinFifteenDays = .negated := by
  decide

/-- 第 82 条：存在质量问题或安全隐患的药品主动召回与省级药监责令召回要件。 -/
@[legal_model] structure Art82Facts where
  hasQualityIssueOrSafetyHazard : FactStatus
  mahStoppedSaleNotifiedRecalledDisclosedReported : FactStatus
  necessitatesProductionStop : FactStatus
  mahImmediatelyStoppedProduction : FactStatus
  downstreamEntitiesCooperated : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art82Outcome where
  mahRecallCompliant : FactStatus
  provincialDrugAdminMustOrderRecall : FactStatus
  fullRecallChainCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art82DrugRecallAndMandatoryOrder : LegalModel (Art82Facts → Art82Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 82) "1"
      "药品存在质量问题或者其他安全隐患的，药品上市许可持有人应当立即停止销售，告知相关药品经营企业和医疗机构停止销售和使用，召回已销售的药品，及时公开召回信息，必要时应当立即停止生产，并将药品召回和处理情况向省、自治区、直辖市人民政府药品监督管理部门和卫生健康主管部门报告。药品生产企业、药品经营企业和医疗机构应当配合。")
    "药品存在质量问题或其他安全隐患的，持有人须立即停售、告知下游停售停用、召回已售药品、及时公开信息、必要时停产并向省级药监和卫健双部门报告；应当召回而未召回的，省级药监部门应当责令其召回。"
    "责令召回后持有人拒不召回或下游企业医疗机构拒不配合的行政处罚见第135条。"
    (fun f =>
      let prodStopOk := f.necessitatesProductionStop.not.or f.mahImmediatelyStoppedProduction
      let mahDone := f.mahStoppedSaleNotifiedRecalledDisclosedReported.and prodStopOk
      let mahOk := f.hasQualityIssueOrSafetyHazard.not.or mahDone
      let mustOrder := f.hasQualityIssueOrSafetyHazard.and mahDone.not
      let fullOk := f.hasQualityIssueOrSafetyHazard.not.or (mahDone.and f.downstreamEntitiesCooperated)
      ⟨mahOk, mustOrder, fullOk⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 82) "2"
        "药品上市许可持有人依法应当召回药品而未召回的，省、自治区、直辖市人民政府药品监督管理部门应当责令其召回。")
        "第2款明确持有人应召回未召回时省级药监部门责令召回义务。"
    ])
    (externalFacts := ["药品是否存在质量问题或其他安全隐患", "持有人是否履行停售告知召回公开报告义务", "必要时是否立即停产", "生产经营企业与医疗机构是否配合"])

theorem art82_failure_to_recall_triggers_provincial_order (f : Art82Facts) :
    ((art82DrugRecallAndMandatoryOrder.expected f).provincialDrugAdminMustOrderRecall = .established ↔
      f.hasQualityIssueOrSafetyHazard = .established ∧
      (f.mahStoppedSaleNotifiedRecalledDisclosedReported = .negated ∨
       (f.necessitatesProductionStop = .established ∧ f.mahImmediatelyStoppedProduction = .negated))) ∧
    ((art82DrugRecallAndMandatoryOrder.expected f).provincialDrugAdminMustOrderRecall = .negated ↔
      f.hasQualityIssueOrSafetyHazard = .negated ∨
      (f.mahStoppedSaleNotifiedRecalledDisclosedReported = .established ∧
       (f.necessitatesProductionStop = .negated ∨ f.mahImmediatelyStoppedProduction = .established))) := by
  simp [art82DrugRecallAndMandatoryOrder, LegalModel.literal, fs_and_eq_established_iff, fs_not_eq_established_iff, fs_and_eq_negated_iff, fs_or_eq_negated_iff, fs_not_eq_negated_iff, fs_or_eq_established_iff]

/-- 第 83 条：上市后定期评价、强制注销药品注册证书、四禁止与监督销毁要件。 -/
@[legal_model] structure Art83Facts where
  conductedPeriodicPostMarketEvaluation : FactStatus
  evalFoundUncertainEfficacyOrSevereAdrOrHealthHarm : FactStatus
  registrationCertificateCancelled : FactStatus
  drugExpired : FactStatus
  destroyedOrHarmlesslyDisposedUnderSupervision : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art83Outcome where
  mustCancelRegistrationCert : FactStatus
  prohibitedFromProdImportSaleUse : FactStatus
  supervisedDisposalRequired : FactStatus
  disposalCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art83PostMarketEvalCancellationAndDisposal : LegalModel (Art83Facts → Art83Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 83) "1"
      "药品上市许可持有人应当对已上市药品的安全性、有效性和质量可控性定期开展上市后评价。必要时，国务院药品监督管理部门可以责令药品上市许可持有人开展上市后评价或者直接组织开展上市后评价。")
    "经上市后评价认定疗效不确切、不良反应大或因其他原因危害人体健康的，应当注销药品注册证书；已注销证书药品绝对禁止生产、进口、销售和使用，且已注销证书或超过有效期的药品须由药监部门监督销毁或依法无害化处理。"
    "持有人未按规定开展上市后评价的罚则见第127条第7项。"
    (fun f =>
      let mustCancel := f.conductedPeriodicPostMarketEvaluation.and
        f.evalFoundUncertainEfficacyOrSevereAdrOrHealthHarm
      let prohibited := f.registrationCertificateCancelled
      let disposalReq := f.registrationCertificateCancelled.or f.drugExpired
      let disposalOk := disposalReq.not.or f.destroyedOrHarmlesslyDisposedUnderSupervision
      ⟨mustCancel, prohibited, disposalReq, disposalOk⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 83) "2"
        "经评价，对疗效不确切、不良反应大或者因其他原因危害人体健康的药品，应当注销药品注册证书。")
        "第2款明确经评价危害人体健康等情形应当注销药品注册证书。",
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 83) "3"
        "已被注销药品注册证书的药品，不得生产或者进口、销售和使用。")
        "第3款确立已注销证书药品之生产、进口、销售、使用全面禁令。",
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 83) "4"
        "已被注销药品注册证书、超过有效期等的药品，应当由药品监督管理部门监督销毁或者依法采取其他无害化处理等措施。")
        "第4款规定已注销证书或过期药品的监督销毁与无害化处理义务。"
    ])
    (externalFacts := ["是否开展上市后评价", "评价是否认定疗效不确切/不良反应大/危害健康", "是否已注销注册证书", "是否超过有效期", "是否在药监监督下销毁或无害化处理"])

theorem art83_cancelled_or_expired_requires_supervised_disposal (f : Art83Facts) :
    ((art83PostMarketEvalCancellationAndDisposal.expected f).disposalCompliant = .established ↔
      (f.registrationCertificateCancelled = .negated ∧ f.drugExpired = .negated) ∨
      f.destroyedOrHarmlesslyDisposedUnderSupervision = .established) ∧
    ((art83PostMarketEvalCancellationAndDisposal.expected f).disposalCompliant = .negated ↔
      (f.registrationCertificateCancelled = .established ∨ f.drugExpired = .established) ∧
      f.destroyedOrHarmlesslyDisposedUnderSupervision = .negated) := by
  simp [art83PostMarketEvalCancellationAndDisposal, LegalModel.literal, fs_or_eq_established_iff, fs_not_eq_established_iff, fs_or_eq_negated_iff, fs_not_eq_negated_iff]

/-! ## 全输出字段三态普遍刻画定理（第 69 至 75、77、79 至 83 条） -/

theorem art69_to_art83_full_tristate_spec
    (f69 : Art69Facts) (f70 : Art70Facts) (f71 : Art71Facts) (f72 : Art72Facts)
    (f73 : Art73Facts) (f74 : Art74Facts) (f75 : Art75Facts) (f77 : Art77Facts)
    (f79 : Art79Facts) (f80 : Art80Facts) (f81 : Art81Facts) (f82 : Art82Facts)
    (f83 : Art83Facts) :
    ((art69MedicalInstPharmacistStaffing.expected f69).unauthorizedPharmacyWorkViolation = .negated ↔
      f69.operatorIsPharmacyTechnician = .established ∨
      f69.directlyPerformsPharmacyTechnicalWork = .negated) ∧
    ((art69MedicalInstPharmacistStaffing.expected f69).staffingCompliant = .established ↔
      f69.staffsCertifiedPharmacistOrPharmaTechs = .established ∧
      (f69.operatorIsPharmacyTechnician = .established ∨
       f69.directlyPerformsPharmacyTechnicalWork = .negated)) ∧
    ((art69MedicalInstPharmacistStaffing.expected f69).staffingCompliant = .negated ↔
      f69.staffsCertifiedPharmacistOrPharmaTechs = .negated ∨
      (f69.operatorIsPharmacyTechnician = .negated ∧
       f69.directlyPerformsPharmacyTechnicalWork = .established)) ∧
    ((art70MedicalInstIncomingInspection.expected f70).purchaseAndUseAllowed = .negated ↔
      f70.establishedAndExecutedIncomingInspection = .negated ∨
      f70.verifiedQualificationCertAndOtherMarks = .negated ∨
      f70.meetsPrescribedRequirements = .negated) ∧
    ((art70MedicalInstIncomingInspection.expected f70).purchaseAndUseProhibited =
      f70.meetsPrescribedRequirements.not) ∧
    (art71MedicalInstDrugStorage.expected f71 = .negated ↔
      f71.hasCommensuratePremisesEquipmentWarehouseSanitation = .negated ∨
      f71.formulatedAndExecutedStorageSystem = .negated ∨
      f71.tookNecessaryTempMoisturePestRodentMeasures = .negated) ∧
    (art72RationalMedicationAndOtherUnits.expected f72 = .negated ↔
      f72.isMedicalInstOrOtherDrugUsingUnit = .established ∧
      (f72.adheresToSafeEffectiveEconomicalRationalPrinciples = .negated ∨
       f72.followsClinicalGuidelinesAndPackageInserts = .negated ∨
       f72.reviewsPrescriptionAndOrderAppropriateness = .negated)) ∧
    ((art73MedicalInstPrescriptionDispensing.expected f73).mustRefuseDispensing = .established ↔
      f73.hasIncompatibilityOrOverdose = .established ∧
      f73.prescribingPhysicianCorrectedOrResigned = .negated) ∧
    ((art73MedicalInstPrescriptionDispensing.expected f73).mustRefuseDispensing = .negated ↔
      f73.hasIncompatibilityOrOverdose = .negated ∨
      f73.prescribingPhysicianCorrectedOrResigned = .established) ∧
    ((art73MedicalInstPrescriptionDispensing.expected f73).dispensingLawful = .established ↔
      f73.dispensedByCertifiedPharmacistOrPharmaTech = .established ∧
      f73.prescriptionVerifiedWithoutUnauthorizedChange = .established ∧
      (f73.hasIncompatibilityOrOverdose = .negated ∨
       f73.prescribingPhysicianCorrectedOrResigned = .established)) ∧
    ((art73MedicalInstPrescriptionDispensing.expected f73).dispensingLawful = .negated ↔
      f73.dispensedByCertifiedPharmacistOrPharmaTech = .negated ∨
      f73.prescriptionVerifiedWithoutUnauthorizedChange = .negated ∨
      (f73.hasIncompatibilityOrOverdose = .established ∧
       f73.prescribingPhysicianCorrectedOrResigned = .negated)) ∧
    (art74PreparationLicenseGate.expected f74 = .negated ↔
      f74.approvedByProvincialDrugAdmin = .negated ∨
      f74.holdsMedicalInstPreparationLicense = .negated ∨
      f74.licenseSpecifiesValidityAndNotExpired = .negated) ∧
    (art75PreparationCompoundingStandards.expected f75 = .negated ↔
      f75.hasQualityAssuringFacilitiesSystemsInstrumentsSanitation = .negated ∨
      f75.followsApprovedCompoundingProcess = .negated ∨
      f75.rawMaterialsExcipientsPackagingMeetPharmaUse = .negated) ∧
    (art77PostMarketRiskPlanAndResearch.expected f77 = .negated ↔
      f77.formulatedPostMarketRiskManagementPlan = .negated ∨
      f77.conductsProactivePostMarketResearch = .negated ∨
      f77.furtherConfirmsSafetyEfficacyQuality = .negated) ∧
    (art79ManufacturingChangeControl.expected f79 = .established ↔
      ((f79.changeClass = .majorChange → f79.approvedByStateCouncilDrugAdmin = .established) ∧
       (f79.changeClass = .otherChange → f79.filedOrReportedPerStateCouncilRules = .established)) ∧
      f79.comprehensivelyAssessedAndVerifiedImpact = .established) ∧
    (art79ManufacturingChangeControl.expected f79 = .negated ↔
      (f79.changeClass = .majorChange ∧ f79.approvedByStateCouncilDrugAdmin = .negated) ∨
      (f79.changeClass = .otherChange ∧ f79.filedOrReportedPerStateCouncilRules = .negated) ∨
      f79.comprehensivelyAssessedAndVerifiedImpact = .negated) ∧
    (art80MahAdrMonitoring.expected f80 = .negated ↔
      f80.proactivelyCollectsAndAnalyzesSuspectedAdr = .negated ∨
      (f80.riskIdentified = .established ∧ f80.timelyTakesRiskControlMeasures = .negated)) ∧
    ((art81AdrReportingAndEmergencyTimeline.expected f81).entityReportingDutyTriggered =
      if f81.entity.isNone then .negated else f81.suspectedAdrFound) ∧
    ((art81AdrReportingAndEmergencyTimeline.expected f81).entityReportingCompliant = .established ↔
      f81.entity = none ∨ f81.suspectedAdrFound = .negated ∨
      f81.timelyReportedToDrugAdminAndHealthCommission = .established) ∧
    ((art81AdrReportingAndEmergencyTimeline.expected f81).entityReportingCompliant = .negated ↔
      f81.entity.isSome = true ∧ f81.suspectedAdrFound = .established ∧
      f81.timelyReportedToDrugAdminAndHealthCommission = .negated) ∧
    ((art81AdrReportingAndEmergencyTimeline.expected f81).appraisalWithinFiveDays =
      withinCalendarDays f81.confirmationDate f81.appraisalOrganizedDate 5) ∧
    ((art81AdrReportingAndEmergencyTimeline.expected f81).decisionWithinFifteenDays =
      withinCalendarDays f81.appraisalConclusionDate f81.adminDecisionDate 15) ∧
    ((art81AdrReportingAndEmergencyTimeline.expected f81).seriousAdrEmergencyResponseCompliant =
      f81.seriousAdrConfirmed.not.or
        (FactStatus.all
          [f81.emergencyControlTakenByStateCouncilOrProvincialDrugAdmin,
           withinCalendarDays f81.confirmationDate f81.appraisalOrganizedDate 5,
           withinCalendarDays f81.appraisalConclusionDate f81.adminDecisionDate 15])) ∧
    ((art82DrugRecallAndMandatoryOrder.expected f82).mahRecallCompliant = .established ↔
      f82.hasQualityIssueOrSafetyHazard = .negated ∨
      (f82.mahStoppedSaleNotifiedRecalledDisclosedReported = .established ∧
       (f82.necessitatesProductionStop = .negated ∨
        f82.mahImmediatelyStoppedProduction = .established))) ∧
    ((art82DrugRecallAndMandatoryOrder.expected f82).mahRecallCompliant = .negated ↔
      f82.hasQualityIssueOrSafetyHazard = .established ∧
      (f82.mahStoppedSaleNotifiedRecalledDisclosedReported = .negated ∨
       (f82.necessitatesProductionStop = .established ∧
        f82.mahImmediatelyStoppedProduction = .negated))) ∧
    ((art82DrugRecallAndMandatoryOrder.expected f82).provincialDrugAdminMustOrderRecall = .negated ↔
      f82.hasQualityIssueOrSafetyHazard = .negated ∨
      (f82.mahStoppedSaleNotifiedRecalledDisclosedReported = .established ∧
       (f82.necessitatesProductionStop = .negated ∨
        f82.mahImmediatelyStoppedProduction = .established))) ∧
    ((art82DrugRecallAndMandatoryOrder.expected f82).fullRecallChainCompliant = .established ↔
      f82.hasQualityIssueOrSafetyHazard = .negated ∨
      (f82.mahStoppedSaleNotifiedRecalledDisclosedReported = .established ∧
       (f82.necessitatesProductionStop = .negated ∨
        f82.mahImmediatelyStoppedProduction = .established) ∧
       f82.downstreamEntitiesCooperated = .established)) ∧
    ((art82DrugRecallAndMandatoryOrder.expected f82).fullRecallChainCompliant = .negated ↔
      f82.hasQualityIssueOrSafetyHazard = .established ∧
      (f82.mahStoppedSaleNotifiedRecalledDisclosedReported = .negated ∨
       (f82.necessitatesProductionStop = .established ∧
        f82.mahImmediatelyStoppedProduction = .negated) ∨
       f82.downstreamEntitiesCooperated = .negated)) ∧
    ((art83PostMarketEvalCancellationAndDisposal.expected f83).mustCancelRegistrationCert = .established ↔
      f83.conductedPeriodicPostMarketEvaluation = .established ∧
      f83.evalFoundUncertainEfficacyOrSevereAdrOrHealthHarm = .established) ∧
    ((art83PostMarketEvalCancellationAndDisposal.expected f83).mustCancelRegistrationCert = .negated ↔
      f83.conductedPeriodicPostMarketEvaluation = .negated ∨
      f83.evalFoundUncertainEfficacyOrSevereAdrOrHealthHarm = .negated) ∧
    ((art83PostMarketEvalCancellationAndDisposal.expected f83).prohibitedFromProdImportSaleUse =
      f83.registrationCertificateCancelled) ∧
    ((art83PostMarketEvalCancellationAndDisposal.expected f83).supervisedDisposalRequired = .established ↔
      f83.registrationCertificateCancelled = .established ∨ f83.drugExpired = .established) ∧
    ((art83PostMarketEvalCancellationAndDisposal.expected f83).supervisedDisposalRequired = .negated ↔
      f83.registrationCertificateCancelled = .negated ∧ f83.drugExpired = .negated) ∧
    ((art83PostMarketEvalCancellationAndDisposal.expected f83).disposalCompliant = .negated ↔
      (f83.registrationCertificateCancelled = .established ∨ f83.drugExpired = .established) ∧
      f83.destroyedOrHarmlesslyDisposedUnderSupervision = .negated) := by
  have h79 :
      (art79ManufacturingChangeControl.expected f79 = .established ↔
        ((f79.changeClass = .majorChange → f79.approvedByStateCouncilDrugAdmin = .established) ∧
         (f79.changeClass = .otherChange → f79.filedOrReportedPerStateCouncilRules = .established)) ∧
        f79.comprehensivelyAssessedAndVerifiedImpact = .established) ∧
      (art79ManufacturingChangeControl.expected f79 = .negated ↔
        (f79.changeClass = .majorChange ∧ f79.approvedByStateCouncilDrugAdmin = .negated) ∨
        (f79.changeClass = .otherChange ∧ f79.filedOrReportedPerStateCouncilRules = .negated) ∨
        f79.comprehensivelyAssessedAndVerifiedImpact = .negated) := by
    cases hc : f79.changeClass <;>
      simp [art79ManufacturingChangeControl, LegalModel.literal, hc,
        fs_and_eq_established_iff, fs_and_eq_negated_iff]
  have h81 :
      ((art81AdrReportingAndEmergencyTimeline.expected f81).entityReportingDutyTriggered =
        if f81.entity.isNone then .negated else f81.suspectedAdrFound) ∧
      ((art81AdrReportingAndEmergencyTimeline.expected f81).entityReportingCompliant = .established ↔
        f81.entity = none ∨ f81.suspectedAdrFound = .negated ∨
        f81.timelyReportedToDrugAdminAndHealthCommission = .established) ∧
      ((art81AdrReportingAndEmergencyTimeline.expected f81).entityReportingCompliant = .negated ↔
        f81.entity.isSome = true ∧ f81.suspectedAdrFound = .established ∧
        f81.timelyReportedToDrugAdminAndHealthCommission = .negated) ∧
      ((art81AdrReportingAndEmergencyTimeline.expected f81).appraisalWithinFiveDays =
        withinCalendarDays f81.confirmationDate f81.appraisalOrganizedDate 5) ∧
      ((art81AdrReportingAndEmergencyTimeline.expected f81).decisionWithinFifteenDays =
        withinCalendarDays f81.appraisalConclusionDate f81.adminDecisionDate 15) ∧
      ((art81AdrReportingAndEmergencyTimeline.expected f81).seriousAdrEmergencyResponseCompliant =
        f81.seriousAdrConfirmed.not.or
          (FactStatus.all
            [f81.emergencyControlTakenByStateCouncilOrProvincialDrugAdmin,
             withinCalendarDays f81.confirmationDate f81.appraisalOrganizedDate 5,
             withinCalendarDays f81.appraisalConclusionDate f81.adminDecisionDate 15])) := by
    cases he : f81.entity <;> cases hs : f81.suspectedAdrFound <;>
      simp [art81AdrReportingAndEmergencyTimeline, LegalModel.literal, he, hs,
        FactStatus.and, FactStatus.not,
        fs_or_eq_established_iff, fs_or_eq_negated_iff]
  simp [art69MedicalInstPharmacistStaffing, art70MedicalInstIncomingInspection,
    art71MedicalInstDrugStorage, art72RationalMedicationAndOtherUnits,
    art73MedicalInstPrescriptionDispensing, art74PreparationLicenseGate,
    art75PreparationCompoundingStandards, art77PostMarketRiskPlanAndResearch,
    art80MahAdrMonitoring,
    art82DrugRecallAndMandatoryOrder, art83PostMarketEvalCancellationAndDisposal,
    LegalModel.literal,
    fs_all_cons_established_iff, fs_all_cons_negated_iff, fs_all_nil_established, fs_all_nil_negated,
    fs_and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff,
    and_assoc, or_assoc, h79, h81]

end CnLaw.Semantics.Administrative.DrugAdministrationDisjoint.MedicalInstitutionAndPostMarket
