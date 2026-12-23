import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Administrative.DrugAdministrationDisjoint.Common

/-!
# 《中华人民共和国药品管理法》第四章 药品生产（第 41 至 50 条）

- **正式法名**：《中华人民共和国药品管理法》（全国目录 `cn_04_007`）
- **版本与施行**：2019 年 8 月 26 日修订，2019 年 12 月 1 日施行（版本键 `2019-12-01`；
  原文逐字核对固定镜像 `lexifina/china-law@8cfb75cfc5/法律/药品管理法`）。
- **已建模条款**：第四章药品生产全部 10 条（第 41 至 50 条）。
- **阅读导航**：
  1. 第 41 至 44 条：省级药品生产许可证核发与有效期/生产范围/到期复审、四项生产准入条件、
     GMP 全过程合规与法定代表人全面负责、国家药品标准/核准工艺与记录禁编造及中药饮片国家标准/省级炮制规范阶梯；
  2. 第 45 至 47 条：原料辅料药用与 GMP 要求及供应商审核、直接接触包材容器标准与不合格责令停用、
     出厂质量检验与质量受权人签字放行规程；
  3. 第 48 至 50 条：药品包装与发运中药材每件四要素及合格标志、标签说明书法定载明与六类特殊药品专用标志、
     直接接触药品工作人员年度健康检查与传染病等污染风险岗位禁入。
-/

namespace CnLaw.Semantics.Administrative.DrugAdministrationDisjoint.Manufacturing

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.LegalModel
open CnLaw.Semantics.Administrative.DrugAdministrationDisjoint

/-! ## 第 41 至 44 条：生产许可、四项条件、GMP 与工艺/炮制标准 -/

/-- 第 41 条：药品生产许可证准入、标明事项与到期复审要件。 -/
@[legal_model] structure Art41Facts where
  approvedByProvincialDrugAdmin : FactStatus
  holdsDrugManufacturingLicense : FactStatus
  licenseSpecifiesValidityAndScope : FactStatus
  withinValidityOrRenewedUponExpiry : FactStatus
  withinLicensedScope : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art41ManufacturingLicenseGate : LegalModel (Art41Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 41) "1"
      "从事药品生产活动，应当经所在地省、自治区、直辖市人民政府药品监督管理部门批准，取得药品生产许可证。无药品生产许可证的，不得生产药品。")
    "从事药品生产须经所在地省级药监部门批准取得标明有效期和生产范围的药品生产许可证，在有效期与生产范围内生产，到期须重新审查发证。"
    "无证生产药品的罚则另见第115条（另案专题覆盖，本专题不重复建模）。"
    (fun f => FactStatus.all
      [f.approvedByProvincialDrugAdmin, f.holdsDrugManufacturingLicense,
       f.licenseSpecifiesValidityAndScope, f.withinValidityOrRenewedUponExpiry,
       f.withinLicensedScope])
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 41) "2"
        "药品生产许可证应当标明有效期和生产范围，到期重新审查发证。")
        "第2款明确许可证载明有效期与生产范围及到期重新审查发证规则。"
    ])
    (externalFacts := ["是否经省级药监部门批准", "是否取得药品生产许可证", "是否标明有效期与生产范围", "是否在有效期内及许可范围内生产"])

theorem art41_manufacturing_license_iff (f : Art41Facts) :
    (art41ManufacturingLicenseGate.expected f = .established ↔
      f.approvedByProvincialDrugAdmin = .established ∧ f.holdsDrugManufacturingLicense = .established ∧
      f.licenseSpecifiesValidityAndScope = .established ∧
      f.withinValidityOrRenewedUponExpiry = .established ∧ f.withinLicensedScope = .established) ∧
    (art41ManufacturingLicenseGate.expected f = .negated ↔
      f.approvedByProvincialDrugAdmin = .negated ∨ f.holdsDrugManufacturingLicense = .negated ∨
      f.licenseSpecifiesValidityAndScope = .negated ∨
      f.withinValidityOrRenewedUponExpiry = .negated ∨ f.withinLicensedScope = .negated) := by
  simp [art41ManufacturingLicenseGate, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff]

/-- 第 42 条：从事药品生产活动的四项法定条件要件。 -/
@[legal_model] structure Art42Facts where
  hasCertifiedPharmaEngTechsAndWorkers : FactStatus
  hasCommensuratePlantFacilitiesSanitation : FactStatus
  hasQaQcOrgStaffAndInstruments : FactStatus
  hasQualityRegsConformingToGmp : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art42ManufacturingConditions : LegalModel (Art42Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 42) "1"
      "从事药品生产活动，应当具备以下条件：\n（一）有依法经过资格认定的药学技术人员、工程技术人员及相应的技术工人；\n（二）有与药品生产相适应的厂房、设施和卫生环境；\n（三）有能对所生产药品进行质量管理和质量检验的机构、人员及必要的仪器设备；\n（四）有保证药品质量的规章制度，并符合国务院药品监督管理部门依据本法制定的药品生产质量管理规范要求。")
    "从事药品生产活动必须同时具备人员资质、厂房设施卫生环境、质量管理与检验机构人员设备及符合 GMP 要求的规章制度四项条件。"
    "对不符合条件颁发药品生产许可证的监管追责见第147条第3项。"
    (fun f => FactStatus.all
      [f.hasCertifiedPharmaEngTechsAndWorkers, f.hasCommensuratePlantFacilitiesSanitation,
       f.hasQaQcOrgStaffAndInstruments, f.hasQualityRegsConformingToGmp])
    (externalFacts := ["是否具备四项法定药品生产条件"])

theorem art42_all_four_conditions_required (f : Art42Facts) :
    (art42ManufacturingConditions.expected f = .established ↔
      f.hasCertifiedPharmaEngTechsAndWorkers = .established ∧
      f.hasCommensuratePlantFacilitiesSanitation = .established ∧
      f.hasQaQcOrgStaffAndInstruments = .established ∧
      f.hasQualityRegsConformingToGmp = .established) ∧
    (art42ManufacturingConditions.expected f = .negated ↔
      f.hasCertifiedPharmaEngTechsAndWorkers = .negated ∨
      f.hasCommensuratePlantFacilitiesSanitation = .negated ∨
      f.hasQaQcOrgStaffAndInstruments = .negated ∨
      f.hasQualityRegsConformingToGmp = .negated) := by
  simp [art42ManufacturingConditions, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff]

/-- 第 43 条：药品生产 GMP 持续合规与法定代表人全面负责要件。 -/
@[legal_model] structure Art43Facts where
  compliesWithGmp : FactStatus
  establishedSoundManufacturingQms : FactStatus
  continuousStatutoryCompliance : FactStatus
  legalRepAndPrincipalLeadFullResponsibility : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art43ManufacturingGmpAndLeadership : LegalModel (Art43Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 43) "1"
      "从事药品生产活动，应当遵守药品生产质量管理规范，建立健全药品生产质量管理体系，保证药品生产全过程持续符合法定要求。")
    "药品生产须遵守 GMP、健全生产质量管理体系并持续合规，且企业法定代表人、主要负责人对本企业药品生产活动全面负责。"
    "未遵守 GMP 的梯度罚则与个人追责见第126条。"
    (fun f => FactStatus.all
      [f.compliesWithGmp, f.establishedSoundManufacturingQms,
       f.continuousStatutoryCompliance, f.legalRepAndPrincipalLeadFullResponsibility])
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 43) "2"
        "药品生产企业的法定代表人、主要负责人对本企业的药品生产活动全面负责。")
        "第2款明确药品生产企业法定代表人、主要负责人全面负责制。"
    ])
    (externalFacts := ["是否遵守 GMP", "是否健全质量管理体系并持续合规", "法定代表人/主要负责人是否全面负责"])

theorem art43_gmp_leadership_iff (f : Art43Facts) :
    (art43ManufacturingGmpAndLeadership.expected f = .established ↔
      f.compliesWithGmp = .established ∧ f.establishedSoundManufacturingQms = .established ∧
      f.continuousStatutoryCompliance = .established ∧
      f.legalRepAndPrincipalLeadFullResponsibility = .established) ∧
    (art43ManufacturingGmpAndLeadership.expected f = .negated ↔
      f.compliesWithGmp = .negated ∨ f.establishedSoundManufacturingQms = .negated ∨
      f.continuousStatutoryCompliance = .negated ∨
      f.legalRepAndPrincipalLeadFullResponsibility = .negated) := by
  simp [art43ManufacturingGmpAndLeadership, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff]

/-- 第 44 条：药品生产标准/工艺/记录禁编造与中药饮片炮制规范阶梯要件。 -/
@[legal_model] structure Art44Facts where
  isDecoctionPiece : FactStatus
  hasNationalStandard : FactStatus
  conformsToNationalStandard : FactStatus
  conformsToApprovedProcess : FactStatus
  recordsCompleteAccurateAndNotFabricated : FactStatus
  conformsToProvincialProcessingNorm : FactStatus
  provincialNormFiledWithStateCouncil : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art44Outcome where
  generalProductionCompliant : FactStatus
  decoctionPieceReleaseAllowed : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art44ProductionProcessAndDecoctionStandards : LegalModel (Art44Facts → Art44Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 44) "1"
      "药品应当按照国家药品标准和经药品监督管理部门核准的生产工艺进行生产。生产、检验记录应当完整准确，不得编造。")
    "一般药品生产须符合国家药品标准与核准工艺且记录完整准确不得编造；中药饮片有国家标准的须按国家标准炮制，无国家标准的须按已向国务院药监部门备案的省级炮制规范炮制，否则不得出厂、销售。"
    "编造生产检验记录的罚则另见第124条第1款第6项（另案专题覆盖，本专题不重复建模）；生产销售不符合标准但尚不影响安全性有效性中药饮片的特殊处罚见既有模块第117条第2款。"
    (fun f =>
      let generalOk := FactStatus.all
        [f.conformsToNationalStandard, f.conformsToApprovedProcess,
         f.recordsCompleteAccurateAndNotFabricated]
      let decoctionStdOk :=
        (f.hasNationalStandard.and f.conformsToNationalStandard).or
        (FactStatus.all
          [f.hasNationalStandard.not, f.conformsToProvincialProcessingNorm,
           f.provincialNormFiledWithStateCouncil])
      let decoctionOk := f.isDecoctionPiece.not.or
        (decoctionStdOk.and f.recordsCompleteAccurateAndNotFabricated)
      ⟨generalOk, decoctionOk⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 44) "2"
        "中药饮片应当按照国家药品标准炮制；国家药品标准没有规定的，应当按照省、自治区、直辖市人民政府药品监督管理部门制定的炮制规范炮制。省、自治区、直辖市人民政府药品监督管理部门制定的炮制规范应当报国务院药品监督管理部门备案。不符合国家药品标准或者不按照省、自治区、直辖市人民政府药品监督管理部门制定的炮制规范炮制的，不得出厂、销售。")
        "第2款确立中药饮片炮制“国标优先、无国标按备案省标补位”及不符禁止出厂销售规则。"
    ])
    (externalFacts := ["是否为中药饮片", "是否存在国家药品标准", "是否符合国标/核准工艺/省级炮制规范", "省级规范是否备案", "生产检验记录是否完整准确且未编造"])

theorem art44_decoction_piece_fallback_requires_no_national_std :
    (art44ProductionProcessAndDecoctionStandards.expected
      ⟨.established, .established, .negated, .established, .established, .established, .established⟩).decoctionPieceReleaseAllowed = .negated ∧
    (art44ProductionProcessAndDecoctionStandards.expected
      ⟨.established, .negated, .negated, .established, .established, .established, .established⟩).decoctionPieceReleaseAllowed = .established ∧
    (art44ProductionProcessAndDecoctionStandards.expected
      ⟨.established, .negated, .negated, .established, .established, .established, .negated⟩).decoctionPieceReleaseAllowed = .negated := by
  decide

/-! ## 第 45 至 47 条：原料辅料、直接接触包材与出厂放行规程 -/

/-- 第 45 条：原料、辅料药用/GMP 要求及供应商审核要件。 -/
@[legal_model] structure Art45Facts where
  rawMaterialsExcipientsMeetPharmaUse : FactStatus
  rawMaterialsExcipientsMeetGmp : FactStatus
  supplierAuditedAsPrescribed : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art45RawMaterialsAndSupplierAudit : LegalModel (Art45Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 45) "1"
      "生产药品所需的原料、辅料，应当符合药用要求、药品生产质量管理规范的有关要求。")
    "生产药品使用的原料、辅料须符合药用要求及 GMP 相关要求，且企业须按规定对供应商进行审核以保障购进和使用合规。"
    "使用未经审评审批原料药的独立罚则另见第124条第1款第3项（另案专题覆盖）。"
    (fun f => FactStatus.all
      [f.rawMaterialsExcipientsMeetPharmaUse, f.rawMaterialsExcipientsMeetGmp,
       f.supplierAuditedAsPrescribed])
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 45) "2"
        "生产药品，应当按照规定对供应原料、辅料等的供应商进行审核，保证购进、使用的原料、辅料等符合前款规定要求。")
        "第2款确立原料辅料供应商审核义务。"
    ])
    (externalFacts := ["原料辅料是否符合药用要求", "是否符合 GMP 要求", "是否按规定审核供应商"])

theorem art45_raw_materials_iff (f : Art45Facts) :
    (art45RawMaterialsAndSupplierAudit.expected f = .established ↔
      f.rawMaterialsExcipientsMeetPharmaUse = .established ∧
      f.rawMaterialsExcipientsMeetGmp = .established ∧
      f.supplierAuditedAsPrescribed = .established) ∧
    (art45RawMaterialsAndSupplierAudit.expected f = .negated ↔
      f.rawMaterialsExcipientsMeetPharmaUse = .negated ∨
      f.rawMaterialsExcipientsMeetGmp = .negated ∨
      f.supplierAuditedAsPrescribed = .negated) := by
  simp [art45RawMaterialsAndSupplierAudit, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff]

/-- 第 46 条：直接接触药品的包装材料和容器标准及不合格责令停用要件。 -/
@[legal_model] structure Art46Facts where
  meetsPharmaceuticalUseRequirement : FactStatus
  meetsHumanHealthSafetyStandards : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art46Outcome where
  packagingQualified : FactStatus
  mustOrderStopUse : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art46DirectContactPackaging : LegalModel (Art46Facts → Art46Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 46) "1"
      "直接接触药品的包装材料和容器，应当符合药用要求，符合保障人体健康、安全的标准。")
    "直接接触药品的包装材料和容器须同时符合药用要求及保障人体健康、安全的标准；不合格的由药品监督管理部门责令停止使用。"
    "使用未经审评的直接接触药品包装材料容器生产或销售药品的罚则见第125条第2项。"
    (fun f =>
      let qual := f.meetsPharmaceuticalUseRequirement.and f.meetsHumanHealthSafetyStandards
      ⟨qual, qual.not⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 46) "2"
        "对不合格的直接接触药品的包装材料和容器，由药品监督管理部门责令停止使用。")
        "第2款明确不合格直接接触包材容器的责令停用措施。"
    ])
    (externalFacts := ["直接接触包材容器是否符合药用要求", "是否符合保障人体健康安全的标准"])

theorem art46_unqualified_triggers_stop_use (f : Art46Facts) :
    ((art46DirectContactPackaging.expected f).mustOrderStopUse = .established ↔
      f.meetsPharmaceuticalUseRequirement = .negated ∨
      f.meetsHumanHealthSafetyStandards = .negated) ∧
    ((art46DirectContactPackaging.expected f).mustOrderStopUse = .negated ↔
      f.meetsPharmaceuticalUseRequirement = .established ∧
      f.meetsHumanHealthSafetyStandards = .established) := by
  simp [art46DirectContactPackaging, LegalModel.literal, fs_not_eq_established_iff, fs_and_eq_negated_iff, fs_and_eq_established_iff, fs_not_eq_negated_iff]

/-- 第 47 条：药品生产企业质量检验与质量受权人签字出厂放行要件。 -/
@[legal_model] structure Art47Facts where
  qualityInspectedByManufacturer : FactStatus
  meetsNationalDrugStandard : FactStatus
  establishedFactoryReleaseSop : FactStatus
  meetsFactoryReleaseCriteria : FactStatus
  signedByQualifiedPersonBeforeRelease : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art47Outcome where
  factoryReleasePermitted : FactStatus
  standardNonConformityVeto : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art47FactoryQualityRelease : LegalModel (Art47Facts → Art47Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 47) "1"
      "药品生产企业应当对药品进行质量检验。不符合国家药品标准的，不得出厂。")
    "药品生产企业出厂放行须同时满足完成质量检验、符合国家药品标准、建立出厂放行规程、符合放行标准条件并经质量受权人签字五要件；不符合国家药品标准的绝对不得出厂。"
    "药品上市许可持有人对出厂放行药品的二次上市放行审核规则见既有模块第33条。"
    (fun f =>
      let ok := FactStatus.all
        [f.qualityInspectedByManufacturer, f.meetsNationalDrugStandard,
         f.establishedFactoryReleaseSop, f.meetsFactoryReleaseCriteria,
         f.signedByQualifiedPersonBeforeRelease]
      ⟨ok, f.meetsNationalDrugStandard.not⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 47) "2"
        "药品生产企业应当建立药品出厂放行规程，明确出厂放行的标准、条件。符合标准、条件的，经质量受权人签字后方可放行。")
        "第2款明确出厂放行规程与质量受权人签字放行闸门。"
    ])
    (externalFacts := ["是否进行质量检验", "是否符合国家药品标准", "是否建立出厂放行规程", "是否符合放行标准条件", "是否经质量受权人签字"])

theorem art47_factory_release_iff (f : Art47Facts) :
    ((art47FactoryQualityRelease.expected f).factoryReleasePermitted = .established ↔
      f.qualityInspectedByManufacturer = .established ∧ f.meetsNationalDrugStandard = .established ∧
      f.establishedFactoryReleaseSop = .established ∧ f.meetsFactoryReleaseCriteria = .established ∧
      f.signedByQualifiedPersonBeforeRelease = .established) ∧
    ((art47FactoryQualityRelease.expected f).factoryReleasePermitted = .negated ↔
      f.qualityInspectedByManufacturer = .negated ∨ f.meetsNationalDrugStandard = .negated ∨
      f.establishedFactoryReleaseSop = .negated ∨ f.meetsFactoryReleaseCriteria = .negated ∨
      f.signedByQualifiedPersonBeforeRelease = .negated) := by
  simp [art47FactoryQualityRelease, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff]

/-! ## 第 48 至 50 条：包装发运中药材、标签说明书与直接接触人员健康禁入 -/

/-- 第 48 条：药品包装适宜性及发运中药材每件包装标识要件。 -/
@[legal_model] structure Art48Facts where
  packagingSuitableForQualityStorageTransportMedicalUse : FactStatus
  isShippingChineseHerbalMaterials : FactStatus
  everyPackageHasPackaging : FactStatus
  marksNameOriginDateSupplier : FactStatus
  attachesQualityQualifiedMark : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art48PackagingAndHerbalShipping : LegalModel (Art48Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 48) "1"
      "药品包装应当适合药品质量的要求，方便储存、运输和医疗使用。")
    "药品包装须适合质量要求并方便储运与医疗使用；发运中药材时每件包装还须注明品名、产地、日期、供货单位并附有质量合格标志。"
    "零售中药材标明产地的专门义务另见第58条第2款。"
    (fun f =>
      let herbalOk := f.isShippingChineseHerbalMaterials.not.or
        (FactStatus.all
          [f.everyPackageHasPackaging, f.marksNameOriginDateSupplier, f.attachesQualityQualifiedMark])
      f.packagingSuitableForQualityStorageTransportMedicalUse.and herbalOk)
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 48) "2"
        "发运中药材应当有包装。在每件包装上，应当注明品名、产地、日期、供货单位，并附有质量合格的标志。")
        "第2款明确发运中药材包装强制四项标注及质量合格标志。"
    ])
    (externalFacts := ["包装是否适合药品质量与储运医疗使用", "是否发运中药材", "每件包装是否注明品名/产地/日期/供货单位并附合格标志"])

theorem art48_herbal_shipping_iff (f : Art48Facts) :
    (art48PackagingAndHerbalShipping.expected f = .established ↔
      f.packagingSuitableForQualityStorageTransportMedicalUse = .established ∧
      (f.isShippingChineseHerbalMaterials = .negated ∨
       (f.everyPackageHasPackaging = .established ∧ f.marksNameOriginDateSupplier = .established ∧
        f.attachesQualityQualifiedMark = .established))) ∧
    (art48PackagingAndHerbalShipping.expected f = .negated ↔
      f.packagingSuitableForQualityStorageTransportMedicalUse = .negated ∨
      (f.isShippingChineseHerbalMaterials = .established ∧
       (f.everyPackageHasPackaging = .negated ∨ f.marksNameOriginDateSupplier = .negated ∨
        f.attachesQualityQualifiedMark = .negated))) := by
  simp [art48PackagingAndHerbalShipping, LegalModel.literal, fs_and_eq_established_iff, fs_or_eq_established_iff, fs_not_eq_established_iff, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff, fs_and_eq_negated_iff, fs_or_eq_negated_iff, fs_not_eq_negated_iff]

/-- 第 49 条：药品标签、说明书法定载明与六类特殊药品专用标志要件。 -/
@[legal_model] structure Art49Facts where
  hasPrintedOrAffixedLabelAndInsert : FactStatus
  containsAllRequiredStatutoryItems : FactStatus
  textClearAndDatesProminentlyLegible : FactStatus
  isSpecialMarkedCategory : FactStatus
  printsPrescribedSpecialMark : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art49LabelAndPackageInsert : LegalModel (Art49Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 49) "1"
      "药品包装应当按照规定印有或者贴有标签并附有说明书。")
    "药品包装须按规定印贴标签并附说明书，清晰载明通用名称、成份、规格、持有人、生产企业、批准文号、批号、生产日期、有效期、适应症/功能主治、用法用量、禁忌、不良反应及注意事项，显著标注生产日期与有效期；麻醉/精神/毒性/放射性/外用/非处方六类药品还须印有规定专用标志。"
    "违反标签说明书规定的行政责任见第125条第3项（未经核准）与第128条（未按规定印贴注明标志）。"
    (fun f =>
      let specialOk := f.isSpecialMarkedCategory.not.or f.printsPrescribedSpecialMark
      FactStatus.all
        [f.hasPrintedOrAffixedLabelAndInsert, f.containsAllRequiredStatutoryItems,
         f.textClearAndDatesProminentlyLegible, specialOk])
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 49) "2"
        "标签或者说明书应当注明药品的通用名称、成份、规格、上市许可持有人及其地址、生产企业及其地址、批准文号、产品批号、生产日期、有效期、适应症或者功能主治、用法、用量、禁忌、不良反应和注意事项。标签、说明书中的文字应当清晰，生产日期、有效期等事项应当显著标注，容易辨识。")
        "第2款明列标签或说明书必须载明的全部法定事项与清晰显著要求。",
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 49) "3"
        "麻醉药品、精神药品、医疗用毒性药品、放射性药品、外用药品和非处方药的标签、说明书，应当印有规定的标志。")
        "第3款规定六类药品标签说明书专用标志强制印制义务。"
    ])
    (externalFacts := ["是否印贴标签并附说明书", "是否载明全部法定事项", "文字清晰且生产日期有效期显著易辨识", "是否属六类特殊标志药品及是否印有规定标志"])

theorem art49_label_insert_iff (f : Art49Facts) :
    (art49LabelAndPackageInsert.expected f = .established ↔
      f.hasPrintedOrAffixedLabelAndInsert = .established ∧
      f.containsAllRequiredStatutoryItems = .established ∧
      f.textClearAndDatesProminentlyLegible = .established ∧
      (f.isSpecialMarkedCategory = .negated ∨ f.printsPrescribedSpecialMark = .established)) ∧
    (art49LabelAndPackageInsert.expected f = .negated ↔
      f.hasPrintedOrAffixedLabelAndInsert = .negated ∨
      f.containsAllRequiredStatutoryItems = .negated ∨
      f.textClearAndDatesProminentlyLegible = .negated ∨
      (f.isSpecialMarkedCategory = .established ∧ f.printsPrescribedSpecialMark = .negated)) := by
  simp [art49LabelAndPackageInsert, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_or_eq_established_iff, fs_not_eq_established_iff, fs_all_cons_negated_iff, fs_or_eq_negated_iff, fs_not_eq_negated_iff]

/-- 第 50 条：直接接触药品工作人员年度健康检查与污染疾病禁入要件。 -/
@[legal_model] structure Art50Facts where
  directlyContactsDrugs : FactStatus
  completedAnnualHealthCheck : FactStatus
  hasInfectiousOrDrugContaminatingDisease : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art50Outcome where
  barredFromDirectContactWork : FactStatus
  employmentCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art50DirectContactHealthGate : LegalModel (Art50Facts → Art50Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 50) "1"
      "药品上市许可持有人、药品生产企业、药品经营企业和医疗机构中直接接触药品的工作人员，应当每年进行健康检查。患有传染病或者其他可能污染药品的疾病的，不得从事直接接触药品的工作。")
    "持有人、生产企业、经营企业与医疗机构中直接接触药品的工作人员须每年体检，患有传染病或其他可能污染药品疾病的绝对禁止从事直接接触药品工作。"
    "违反本法规定聘用人员的责令解聘与五万元至二十万元罚款见第140条。"
    (fun f =>
      let barred := f.hasInfectiousOrDrugContaminatingDisease
      let ok := f.directlyContactsDrugs.not.or
        (f.completedAnnualHealthCheck.and barred.not)
      ⟨barred, ok⟩)
    (externalFacts := ["是否直接接触药品", "是否完成年度健康检查", "是否患有传染病或其他可能污染药品的疾病"])

theorem art50_disease_bars_direct_contact (f : Art50Facts) :
    ((art50DirectContactHealthGate.expected f).employmentCompliant = .established ↔
      f.directlyContactsDrugs = .negated ∨
      (f.completedAnnualHealthCheck = .established ∧
       f.hasInfectiousOrDrugContaminatingDisease = .negated)) ∧
    ((art50DirectContactHealthGate.expected f).employmentCompliant = .negated ↔
      f.directlyContactsDrugs = .established ∧
      (f.completedAnnualHealthCheck = .negated ∨
       f.hasInfectiousOrDrugContaminatingDisease = .established)) := by
  simp [art50DirectContactHealthGate, LegalModel.literal, fs_or_eq_established_iff, fs_and_eq_established_iff, fs_not_eq_established_iff, fs_and_eq_negated_iff, fs_or_eq_negated_iff, fs_not_eq_negated_iff]

/-! ## 全输出字段三态普遍刻画定理（第 41 至 50 条） -/

theorem art41_to_art50_full_tristate_spec
    (f41 : Art41Facts) (f42 : Art42Facts) (f43 : Art43Facts) (f44 : Art44Facts)
    (f45 : Art45Facts) (f46 : Art46Facts) (f47 : Art47Facts) (f48 : Art48Facts)
    (f49 : Art49Facts) (f50 : Art50Facts) :
    (art41ManufacturingLicenseGate.expected f41 = .negated ↔
      f41.approvedByProvincialDrugAdmin = .negated ∨ f41.holdsDrugManufacturingLicense = .negated ∨
      f41.licenseSpecifiesValidityAndScope = .negated ∨
      f41.withinValidityOrRenewedUponExpiry = .negated ∨ f41.withinLicensedScope = .negated) ∧
    (art42ManufacturingConditions.expected f42 = .negated ↔
      f42.hasCertifiedPharmaEngTechsAndWorkers = .negated ∨
      f42.hasCommensuratePlantFacilitiesSanitation = .negated ∨
      f42.hasQaQcOrgStaffAndInstruments = .negated ∨ f42.hasQualityRegsConformingToGmp = .negated) ∧
    (art43ManufacturingGmpAndLeadership.expected f43 = .negated ↔
      f43.compliesWithGmp = .negated ∨ f43.establishedSoundManufacturingQms = .negated ∨
      f43.continuousStatutoryCompliance = .negated ∨
      f43.legalRepAndPrincipalLeadFullResponsibility = .negated) ∧
    ((art44ProductionProcessAndDecoctionStandards.expected f44).generalProductionCompliant = .established ↔
      f44.conformsToNationalStandard = .established ∧ f44.conformsToApprovedProcess = .established ∧
      f44.recordsCompleteAccurateAndNotFabricated = .established) ∧
    ((art44ProductionProcessAndDecoctionStandards.expected f44).generalProductionCompliant = .negated ↔
      f44.conformsToNationalStandard = .negated ∨ f44.conformsToApprovedProcess = .negated ∨
      f44.recordsCompleteAccurateAndNotFabricated = .negated) ∧
    ((art44ProductionProcessAndDecoctionStandards.expected f44).decoctionPieceReleaseAllowed = .established ↔
      f44.isDecoctionPiece = .negated ∨
      (((f44.hasNationalStandard = .established ∧ f44.conformsToNationalStandard = .established) ∨
        (f44.hasNationalStandard = .negated ∧ f44.conformsToProvincialProcessingNorm = .established ∧
         f44.provincialNormFiledWithStateCouncil = .established)) ∧
       f44.recordsCompleteAccurateAndNotFabricated = .established)) ∧
    ((art44ProductionProcessAndDecoctionStandards.expected f44).decoctionPieceReleaseAllowed = .negated ↔
      f44.isDecoctionPiece = .established ∧
      (((f44.hasNationalStandard = .negated ∨ f44.conformsToNationalStandard = .negated) ∧
        (f44.hasNationalStandard = .established ∨ f44.conformsToProvincialProcessingNorm = .negated ∨
         f44.provincialNormFiledWithStateCouncil = .negated)) ∨
       f44.recordsCompleteAccurateAndNotFabricated = .negated)) ∧
    (art45RawMaterialsAndSupplierAudit.expected f45 = .negated ↔
      f45.rawMaterialsExcipientsMeetPharmaUse = .negated ∨
      f45.rawMaterialsExcipientsMeetGmp = .negated ∨ f45.supplierAuditedAsPrescribed = .negated) ∧
    ((art46DirectContactPackaging.expected f46).packagingQualified = .established ↔
      f46.meetsPharmaceuticalUseRequirement = .established ∧
      f46.meetsHumanHealthSafetyStandards = .established) ∧
    ((art46DirectContactPackaging.expected f46).packagingQualified = .negated ↔
      f46.meetsPharmaceuticalUseRequirement = .negated ∨
      f46.meetsHumanHealthSafetyStandards = .negated) ∧
    ((art46DirectContactPackaging.expected f46).mustOrderStopUse = .negated ↔
      f46.meetsPharmaceuticalUseRequirement = .established ∧
      f46.meetsHumanHealthSafetyStandards = .established) ∧
    ((art47FactoryQualityRelease.expected f47).factoryReleasePermitted = .negated ↔
      f47.qualityInspectedByManufacturer = .negated ∨ f47.meetsNationalDrugStandard = .negated ∨
      f47.establishedFactoryReleaseSop = .negated ∨ f47.meetsFactoryReleaseCriteria = .negated ∨
      f47.signedByQualifiedPersonBeforeRelease = .negated) ∧
    ((art47FactoryQualityRelease.expected f47).standardNonConformityVeto =
      f47.meetsNationalDrugStandard.not) ∧
    (art48PackagingAndHerbalShipping.expected f48 = .negated ↔
      f48.packagingSuitableForQualityStorageTransportMedicalUse = .negated ∨
      (f48.isShippingChineseHerbalMaterials = .established ∧
       (f48.everyPackageHasPackaging = .negated ∨ f48.marksNameOriginDateSupplier = .negated ∨
        f48.attachesQualityQualifiedMark = .negated))) ∧
    (art49LabelAndPackageInsert.expected f49 = .negated ↔
      f49.hasPrintedOrAffixedLabelAndInsert = .negated ∨
      f49.containsAllRequiredStatutoryItems = .negated ∨
      f49.textClearAndDatesProminentlyLegible = .negated ∨
      (f49.isSpecialMarkedCategory = .established ∧ f49.printsPrescribedSpecialMark = .negated)) ∧
    ((art50DirectContactHealthGate.expected f50).barredFromDirectContactWork =
      f50.hasInfectiousOrDrugContaminatingDisease) ∧
    ((art50DirectContactHealthGate.expected f50).employmentCompliant = .negated ↔
      f50.directlyContactsDrugs = .established ∧
      (f50.completedAnnualHealthCheck = .negated ∨
       f50.hasInfectiousOrDrugContaminatingDisease = .established)) := by
  simp [art41ManufacturingLicenseGate, art42ManufacturingConditions,
    art43ManufacturingGmpAndLeadership, art44ProductionProcessAndDecoctionStandards,
    art45RawMaterialsAndSupplierAudit, art46DirectContactPackaging,
    art47FactoryQualityRelease, art48PackagingAndHerbalShipping,
    art49LabelAndPackageInsert, art50DirectContactHealthGate, LegalModel.literal,
    fs_all_cons_established_iff, fs_all_cons_negated_iff, fs_all_nil_established, fs_all_nil_negated,
    fs_and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

end CnLaw.Semantics.Administrative.DrugAdministrationDisjoint.Manufacturing
