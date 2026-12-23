import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders

/-!
# 《中华人民共和国政府采购法》（2014-08-31 修正）第五至六章 NormVerify 对照模型

覆盖第五章「政府采购合同」（第 43—50 条）、第六章「质疑与投诉」（第 51—58 条）及
第七章前段「监督检查」（第 59—65 条），共 23 条法定条文。

本模块仅就 `cn_05_032`（`2014-08-31`）上述条文建立类型化条款模型、明列映射与
`EnumerationProjection` 投影对照；不改动 `GovernmentProcurement` 目录下的既有规则模型，
不跨法外推概念或推定个案违法与责任。
-/

namespace CnLaw.Semantics.Economic.GovernmentProcurement.NormVerifyCh5To6

open CnLaw CnLaw.LawSource CnLaw.LegalModel

/-! ## 第 43 条：政府采购合同适用合同法与委托签订 -/

@[legal_model, legal_non_action] inductive Art43ContractLawRule where
  | applyContractLaw
  deriving DecidableEq, Repr

@[legal_model] def art43ContractLawModel : LegalModel (List Art43ContractLawRule) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 43) "1"
    "政府采购合同适用合同法。").literalModel
    "政府采购合同适用合同法。"
    "限第43条第1款第1句，不替代具体合同效力审查。"
    [.applyContractLaw]

@[legal_model] def art43ContractLawMap : EnumerationMapping art43ContractLawModel :=
  art43ContractLawModel.mapSingle "政府采购合同适用合同法。"

@[norm_projection] def art43ContractLawProj : EnumerationProjection art43ContractLawModel :=
  art43ContractLawMap.statement .other "政府采购合同"
    (decode := art43ContractLawMap.decodeWrapped "政府采购合同" "。")

@[legal_model, legal_non_action] inductive Art43EqualityDuty where
  | agreeRightsAndObligationsEqually
  deriving DecidableEq, Repr

@[legal_model] def art43EqualityModel : LegalModel (List Art43EqualityDuty) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 43) "1"
    "采购人和供应商之间的权利和义务，应当按照平等、自愿的原则以合同方式约定。").literalModel
    "采购人和供应商之间的权利义务须按平等自愿原则以合同约定。"
    "限第43条第1款第2句。"
    [.agreeRightsAndObligationsEqually]

@[legal_model] def art43EqualityMap : EnumerationMapping art43EqualityModel :=
  art43EqualityModel.mapSingle "采购人和供应商之间的权利和义务，应当按照平等、自愿的原则以合同方式约定。"

@[norm_projection] def art43EqualityProj : EnumerationProjection art43EqualityModel :=
  art43EqualityMap.statement .duty "采购人和供应商"
    (decode := art43EqualityMap.decodeExact
      "按照平等、自愿的原则以合同方式约定权利和义务"
      "采购人和供应商之间的权利和义务，应当按照平等、自愿的原则以合同方式约定。")

@[legal_model, legal_non_action] inductive Art43DelegatedSigningPermission where
  | delegateAgencyToSignContract
  deriving DecidableEq, Repr

@[legal_model] def art43DelegatedSigningModel : LegalModel (List Art43DelegatedSigningPermission) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 43) "2"
    "采购人可以委托采购代理机构代表其与供应商签订政府采购合同。").literalModel
    "采购人可以委托采购代理机构代表其与供应商签订政府采购合同。"
    "限第43条第2款第1句。"
    [.delegateAgencyToSignContract]

@[legal_model] def art43DelegatedSigningMap : EnumerationMapping art43DelegatedSigningModel :=
  art43DelegatedSigningModel.mapSingle "采购人可以委托采购代理机构代表其与供应商签订政府采购合同。"

@[norm_projection] def art43DelegatedSigningProj : EnumerationProjection art43DelegatedSigningModel :=
  art43DelegatedSigningMap.statement .permission "采购人"
    (decode := art43DelegatedSigningMap.decodeWrapped "采购人可以" "。")

@[legal_model, legal_non_action] inductive Art43PowerOfAttorneyDuty where
  | submitAuthorizationAsAttachment
  deriving DecidableEq, Repr

@[legal_model] def art43PowerOfAttorneyModel : LegalModel (List Art43PowerOfAttorneyDuty) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 43) "2"
    "由采购代理机构以采购人名义签订合同的，应当提交采购人的授权委托书，作为合同附件。").literalModel
    "以采购人名义签订合同时须提交授权委托书作为合同附件。"
    "限第43条第2款第2句。"
    [.submitAuthorizationAsAttachment]

@[legal_model] def art43PowerOfAttorneyMap : EnumerationMapping art43PowerOfAttorneyModel :=
  art43PowerOfAttorneyModel.mapSingle "由采购代理机构以采购人名义签订合同的，应当提交采购人的授权委托书，作为合同附件。"

@[norm_projection] def art43PowerOfAttorneyProj : EnumerationProjection art43PowerOfAttorneyModel :=
  art43PowerOfAttorneyMap.statement .duty "采购代理机构"
    (decode := art43PowerOfAttorneyMap.decodeWrapped "由采购代理机构以采购人名义签订合同的，应当" "。")
    (prerequisites := ["由采购代理机构以采购人名义签订合同"])

/-! ## 第 44 条：政府采购合同书面形式 -/

@[legal_model, legal_non_action] inductive Art44WrittenFormDuty where
  | adoptWrittenForm
  deriving DecidableEq, Repr

@[legal_model] def art44WrittenFormModel : LegalModel (List Art44WrittenFormDuty) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 44) "1"
    "政府采购合同应当采用书面形式。").literalModel
    "政府采购合同应当采用书面形式。"
    "限第44条形式要求，不涵盖电子书面认定规则。"
    [.adoptWrittenForm]

@[legal_model] def art44WrittenFormMap : EnumerationMapping art44WrittenFormModel :=
  art44WrittenFormModel.mapSingle "政府采购合同应当采用书面形式。"

@[norm_projection] def art44WrittenFormProj : EnumerationProjection art44WrittenFormModel :=
  art44WrittenFormMap.statement .duty "政府采购合同"
    (decode := art44WrittenFormMap.decodeWrapped "政府采购合同" "。")

/-! ## 第 45 条：政府采购合同必备条款制定 -/

@[legal_model, legal_non_action] inductive Art45MandatoryTermsDuty where
  | prescribeMandatoryContractTerms
  deriving DecidableEq, Repr

@[legal_model] def art45MandatoryTermsModel : LegalModel (List Art45MandatoryTermsDuty) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 45) "1"
    "国务院政府采购监督管理部门应当会同国务院有关部门，规定政府采购合同必须具备的条款。").literalModel
    "国务院政府采购监督管理部门应当会同有关部门规定政府采购合同必备条款。"
    "限第45条授权与职责。"
    [.prescribeMandatoryContractTerms]

@[legal_model] def art45MandatoryTermsMap : EnumerationMapping art45MandatoryTermsModel :=
  art45MandatoryTermsModel.mapSingle "国务院政府采购监督管理部门应当会同国务院有关部门，规定政府采购合同必须具备的条款。"

@[norm_projection] def art45MandatoryTermsProj : EnumerationProjection art45MandatoryTermsModel :=
  art45MandatoryTermsMap.statement .duty "国务院政府采购监督管理部门"
    (decode := art45MandatoryTermsMap.decodeWrapped "国务院政府采购监督管理部门应当" "。")

/-! ## 第 46 条：合同签订期限与中标成交通知书效力 -/

@[legal_model, legal_non_action] inductive Art46SigningDeadlineDuty where
  | signContractPerProcurementDocs
  deriving DecidableEq, Repr

@[legal_model] def art46SigningDeadlineModel : LegalModel (List Art46SigningDeadlineDuty) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 46) "1"
    "采购人与中标、成交供应商应当在中标、成交通知书发出之日起三十日内，按照采购文件确定的事项签订政府采购合同。").literalModel
    "采购人与中标、成交供应商须自通知书发出之日起三十日内按采购文件签订合同。"
    "限第46条第1款签约期限与内容依据。"
    [.signContractPerProcurementDocs]

@[legal_model] def art46SigningDeadlineMap : EnumerationMapping art46SigningDeadlineModel :=
  art46SigningDeadlineModel.mapSingle "采购人与中标、成交供应商应当在中标、成交通知书发出之日起三十日内，按照采购文件确定的事项签订政府采购合同。"

@[norm_projection] def art46SigningDeadlineProj : EnumerationProjection art46SigningDeadlineModel :=
  art46SigningDeadlineMap.statement .duty "采购人与中标、成交供应商"
    (decode := art46SigningDeadlineMap.decodeWrapped
      "采购人与中标、成交供应商应当在中标、成交通知书发出之日起三十日内，" "。")
    (proceduralTiming := some "在中标、成交通知书发出之日起三十日内")
    (quantityConstraint := some "三十日")

@[legal_model, legal_non_action] inductive Art46NoticeEffect where
  | legallyBindingOnBothParties
  deriving DecidableEq, Repr

@[legal_model] def art46NoticeEffectModel : LegalModel (List Art46NoticeEffect) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 46) "2"
    "中标、成交通知书对采购人和中标、成交供应商均具有法律效力。").literalModel
    "中标、成交通知书对采购人和中标、成交供应商均具有法律效力。"
    "限第46条第2款第1句。"
    [.legallyBindingOnBothParties]

@[legal_model] def art46NoticeEffectMap : EnumerationMapping art46NoticeEffectModel :=
  art46NoticeEffectModel.mapSingle "中标、成交通知书对采购人和中标、成交供应商均具有法律效力。"

@[norm_projection] def art46NoticeEffectProj : EnumerationProjection art46NoticeEffectModel :=
  art46NoticeEffectMap.statement .effect "中标、成交通知书"
    (decode := art46NoticeEffectMap.decodeWrapped "中标、成交通知书" "。")

@[legal_model, legal_non_action] inductive Art46ChangeOrAbandonLiability where
  | bearLegalLiabilityAccordingToLaw
  deriving DecidableEq, Repr

@[legal_model] def art46ChangeOrAbandonModel : LegalModel (List Art46ChangeOrAbandonLiability) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 46) "2"
    "中标、成交通知书发出后，采购人改变中标、成交结果的，或者中标、成交供应商放弃中标、成交项目的，应当依法承担法律责任。").literalModel
    "通知书发出后采购人改变结果或中标成交供应商放弃项目的，应当依法承担法律责任。"
    "限第46条第2款第2句。"
    [.bearLegalLiabilityAccordingToLaw]

@[legal_model] def art46ChangeOrAbandonMap : EnumerationMapping art46ChangeOrAbandonModel :=
  art46ChangeOrAbandonModel.mapSingle "中标、成交通知书发出后，采购人改变中标、成交结果的，或者中标、成交供应商放弃中标、成交项目的，应当依法承担法律责任。"

@[norm_projection] def art46ChangeOrAbandonProj : EnumerationProjection art46ChangeOrAbandonModel :=
  art46ChangeOrAbandonMap.statement .penalty "采购人"
    (decode := art46ChangeOrAbandonMap.decodeWrapped
      "中标、成交通知书发出后，采购人改变中标、成交结果的，或者中标、成交供应商放弃中标、成交项目的，应当" "。")
    (prerequisites := ["中标、成交通知书发出后", "采购人改变中标、成交结果"])

/-! ## 第 47 条：政府采购合同副本备案 -/

@[legal_model, legal_non_action] inductive Art47ContractFilingDuty where
  | fileContractCopyWithSupervisors
  deriving DecidableEq, Repr

@[legal_model] def art47ContractFilingModel : LegalModel (List Art47ContractFilingDuty) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 47) "1"
    "政府采购项目的采购合同自签订之日起七个工作日内，采购人应当将合同副本报同级政府采购监督管理部门和有关部门备案。").literalModel
    "采购人须自合同签订之日起七个工作日内将合同副本报同级监管部门和有关部门备案。"
    "限第47条备案义务与期限。"
    [.fileContractCopyWithSupervisors]

@[legal_model] def art47ContractFilingMap : EnumerationMapping art47ContractFilingModel :=
  art47ContractFilingModel.mapSingle "政府采购项目的采购合同自签订之日起七个工作日内，采购人应当将合同副本报同级政府采购监督管理部门和有关部门备案。"

@[norm_projection] def art47ContractFilingProj : EnumerationProjection art47ContractFilingModel :=
  art47ContractFilingMap.statement .duty "采购人"
    (decode := art47ContractFilingMap.decodeWrapped
      "政府采购项目的采购合同自签订之日起七个工作日内，采购人应当" "。")
    (proceduralTiming := some "自签订之日起七个工作日内")
    (quantityConstraint := some "七个工作日")

/-! ## 第 48 条：政府采购合同分包履行与责任 -/

@[legal_model, legal_non_action] inductive Art48SubcontractPermission where
  | performBySubcontracting
  deriving DecidableEq, Repr

@[legal_model] def art48SubcontractModel : LegalModel (List Art48SubcontractPermission) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 48) "1"
    "经采购人同意，中标、成交供应商可以依法采取分包方式履行合同。").literalModel
    "经采购人同意，中标、成交供应商可以依法采取分包方式履行合同。"
    "限第48条第1款分包许可条件。"
    [.performBySubcontracting]

@[legal_model] def art48SubcontractMap : EnumerationMapping art48SubcontractModel :=
  art48SubcontractModel.mapSingle "经采购人同意，中标、成交供应商可以依法采取分包方式履行合同。"

@[norm_projection] def art48SubcontractProj : EnumerationProjection art48SubcontractModel :=
  art48SubcontractMap.statement .permission "中标、成交供应商"
    (decode := art48SubcontractMap.decodeWrapped "经采购人同意，中标、成交供应商可以" "。")
    (prerequisites := ["经采购人同意"])

@[legal_model, legal_non_action] inductive Art48PrimarySupplierDuty where
  | responsibleForWholeAndSubcontract
  deriving DecidableEq, Repr

@[legal_model] def art48PrimarySupplierModel : LegalModel (List Art48PrimarySupplierDuty) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 48) "2"
    "政府采购合同分包履行的，中标、成交供应商就采购项目和分包项目向采购人负责，").literalModel
    "分包履行时中标、成交供应商就采购项目和分包项目向采购人负责。"
    "限第48条第2款前段。"
    [.responsibleForWholeAndSubcontract]

@[legal_model] def art48PrimarySupplierMap : EnumerationMapping art48PrimarySupplierModel :=
  art48PrimarySupplierModel.mapSingle "政府采购合同分包履行的，中标、成交供应商就采购项目和分包项目向采购人负责，"

@[norm_projection] def art48PrimarySupplierProj : EnumerationProjection art48PrimarySupplierModel :=
  art48PrimarySupplierMap.statement .duty "中标、成交供应商"
    (decode := art48PrimarySupplierMap.decodeWrapped "政府采购合同分包履行的，中标、成交供应商" "，")
    (prerequisites := ["政府采购合同分包履行"])

@[legal_model, legal_non_action] inductive Art48SubcontractorDuty where
  | responsibleForSubcontractPart
  deriving DecidableEq, Repr

@[legal_model] def art48SubcontractorModel : LegalModel (List Art48SubcontractorDuty) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 48) "2"
    "分包供应商就分包项目承担责任。").literalModel
    "分包履行时分包供应商就分包项目承担责任。"
    "限第48条第2款后段。"
    [.responsibleForSubcontractPart]

@[legal_model] def art48SubcontractorMap : EnumerationMapping art48SubcontractorModel :=
  art48SubcontractorModel.mapSingle "分包供应商就分包项目承担责任。"

@[norm_projection] def art48SubcontractorProj : EnumerationProjection art48SubcontractorModel :=
  art48SubcontractorMap.statement .duty "分包供应商"
    (decode := art48SubcontractorMap.decodeWrapped "分包供应商" "。")
    (prerequisites := ["政府采购合同分包履行"])

/-! ## 第 49 条：追加采购与补充合同上限 -/

@[legal_model, legal_non_action] inductive Art49SupplementalContractPermission where
  | negotiateSupplementalContract
  deriving DecidableEq, Repr

@[legal_model] def art49SupplementalContractModel : LegalModel (List Art49SupplementalContractPermission) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 49) "1"
    "政府采购合同履行中，采购人需追加与合同标的相同的货物、工程或者服务的，在不改变合同其他条款的前提下，可以与供应商协商签订补充合同，但所有补充合同的采购金额不得超过原合同采购金额的百分之十。").literalModel
    "履行中需追加相同标的的，在不改变其他条款前提下可协商签订不超过原合同额百分之十的补充合同。"
    "限第49条补充合同条件与金额比例上限。"
    [.negotiateSupplementalContract]

@[legal_model] def art49SupplementalContractMap : EnumerationMapping art49SupplementalContractModel :=
  art49SupplementalContractModel.mapSingle
    "政府采购合同履行中，采购人需追加与合同标的相同的货物、工程或者服务的，在不改变合同其他条款的前提下，可以与供应商协商签订补充合同，但所有补充合同的采购金额不得超过原合同采购金额的百分之十。"

@[norm_projection] def art49SupplementalContractProj : EnumerationProjection art49SupplementalContractModel :=
  art49SupplementalContractMap.statement .permission "采购人"
    (decode := art49SupplementalContractMap.decodeWrapped
      "政府采购合同履行中，采购人需追加与合同标的相同的货物、工程或者服务的，在不改变合同其他条款的前提下，可以"
      "，但所有补充合同的采购金额不得超过原合同采购金额的百分之十。")
    (prerequisites := ["政府采购合同履行中", "需追加与合同标的相同的货物、工程或者服务", "不改变合同其他条款"])
    (quantityConstraint := some "所有补充合同的采购金额不得超过原合同采购金额的百分之十")

/-! ## 第 50 条：合同变更、中止与终止限制及过错赔偿 -/

@[legal_model, legal_non_action] inductive Art50UnauthorizedChangeProhibition where
  | arbitrarilyModifySuspendOrTerminate
  deriving DecidableEq, Repr

@[legal_model] def art50UnauthorizedChangeModel : LegalModel (List Art50UnauthorizedChangeProhibition) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 50) "1"
    "政府采购合同的双方当事人不得擅自变更、中止或者终止合同。").literalModel
    "政府采购合同的双方当事人不得擅自变更、中止或者终止合同。"
    "限第50条第1款禁止规则。"
    [.arbitrarilyModifySuspendOrTerminate]

@[legal_model] def art50UnauthorizedChangeMap : EnumerationMapping art50UnauthorizedChangeModel :=
  art50UnauthorizedChangeModel.mapSingle "政府采购合同的双方当事人不得擅自变更、中止或者终止合同。"

@[norm_projection] def art50UnauthorizedChangeProj : EnumerationProjection art50UnauthorizedChangeModel :=
  art50UnauthorizedChangeMap.statement .prohibition "政府采购合同的双方当事人"
    (decode := art50UnauthorizedChangeMap.decodeWrapped "政府采购合同的双方当事人不得" "。")

@[legal_model, legal_non_action] inductive Art50PublicInterestChangeDuty where
  | modifySuspendOrTerminateContract
  deriving DecidableEq, Repr

@[legal_model] def art50PublicInterestChangeModel : LegalModel (List Art50PublicInterestChangeDuty) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 50) "2"
    "政府采购合同继续履行将损害国家利益和社会公共利益的，双方当事人应当变更、中止或者终止合同。").literalModel
    "继续履行将损害国家利益和社会公共利益的，双方当事人应当变更、中止或者终止合同。"
    "限第50条第2款第1句。"
    [.modifySuspendOrTerminateContract]

@[legal_model] def art50PublicInterestChangeMap : EnumerationMapping art50PublicInterestChangeModel :=
  art50PublicInterestChangeModel.mapSingle "政府采购合同继续履行将损害国家利益和社会公共利益的，双方当事人应当变更、中止或者终止合同。"

@[norm_projection] def art50PublicInterestChangeProj : EnumerationProjection art50PublicInterestChangeModel :=
  art50PublicInterestChangeMap.statement .duty "政府采购合同的双方当事人"
    (decode := art50PublicInterestChangeMap.decodeWrapped
      "政府采购合同继续履行将损害国家利益和社会公共利益的，双方当事人应当" "。")
    (prerequisites := ["政府采购合同继续履行将损害国家利益和社会公共利益"])

@[legal_model, legal_non_action] inductive Art50FaultCompensationLiability where
  | bearCompensationLiability
  deriving DecidableEq, Repr

@[legal_model] def art50FaultCompensationModel : LegalModel (List Art50FaultCompensationLiability) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 50) "2"
    "有过错的一方应当承担赔偿责任，双方都有过错的，各自承担相应的责任。").literalModel
    "合同变更、中止或终止中有过错的一方承担赔偿责任，双方有过错的各自承担相应责任。"
    "限第50条第2款第2句。"
    [.bearCompensationLiability]

@[legal_model] def art50FaultCompensationMap : EnumerationMapping art50FaultCompensationModel :=
  art50FaultCompensationModel.mapSingle "有过错的一方应当承担赔偿责任，双方都有过错的，各自承担相应的责任。"

@[norm_projection] def art50FaultCompensationProj : EnumerationProjection art50FaultCompensationModel :=
  art50FaultCompensationMap.statement .penalty "有过错的一方"
    (decode := art50FaultCompensationMap.decodeWrapped
      "有过错的一方应当" "，双方都有过错的，各自承担相应的责任。")
    (prerequisites := ["合同变更、中止或者终止造成损失", "一方有过错"])

/-! ## 第 51 条：供应商询问权、及时答复义务与商业秘密保密 -/

@[legal_model, legal_non_action] inductive Art51InquiryRight where
  | raiseInquiryToPurchaser
  deriving DecidableEq, Repr

@[legal_model] def art51InquiryModel : LegalModel (List Art51InquiryRight) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 51) "1"
    "供应商对政府采购活动事项有疑问的，可以向采购人提出询问").literalModel
    "供应商对政府采购活动事项有疑问的，可以向采购人提出询问。"
    "限第51条第1分句。"
    [.raiseInquiryToPurchaser]

@[legal_model] def art51InquiryMap : EnumerationMapping art51InquiryModel :=
  art51InquiryModel.mapSingle "供应商对政府采购活动事项有疑问的，可以向采购人提出询问"

@[norm_projection] def art51InquiryProj : EnumerationProjection art51InquiryModel :=
  art51InquiryMap.statement .right "供应商"
    (decode := art51InquiryMap.decodeWrapped "供应商对政府采购活动事项有疑问的，可以" "")
    (prerequisites := ["对政府采购活动事项有疑问"])

@[legal_model, legal_non_action] inductive Art51ReplyDuty where
  | replyTimely
  deriving DecidableEq, Repr

@[legal_model] def art51ReplyModel : LegalModel (List Art51ReplyDuty) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 51) "1"
    "采购人应当及时作出答复").literalModel
    "采购人应当对供应商询问及时作出答复。"
    "限第51条第2分句。"
    [.replyTimely]

@[legal_model] def art51ReplyMap : EnumerationMapping art51ReplyModel :=
  art51ReplyModel.mapSingle "采购人应当及时作出答复"

@[norm_projection] def art51ReplyProj : EnumerationProjection art51ReplyModel :=
  art51ReplyMap.statement .duty "采购人"
    (decode := art51ReplyMap.decodeWrapped "采购人应当" "")
    (prerequisites := ["供应商提出询问"])
    (proceduralTiming := some "及时")

@[legal_model, legal_non_action] inductive Art51TradeSecretProhibition where
  | discloseTradeSecretsInReply
  deriving DecidableEq, Repr

@[legal_model] def art51TradeSecretModel : LegalModel (List Art51TradeSecretProhibition) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 51) "1"
    "但答复的内容不得涉及商业秘密。").literalModel
    "询问答复的内容不得涉及商业秘密。"
    "限第51条但书。"
    [.discloseTradeSecretsInReply]

@[legal_model] def art51TradeSecretMap : EnumerationMapping art51TradeSecretModel :=
  art51TradeSecretModel.mapSingle "但答复的内容不得涉及商业秘密。"

@[norm_projection] def art51TradeSecretProj : EnumerationProjection art51TradeSecretModel :=
  art51TradeSecretMap.statement .prohibition "采购人"
    (decode := art51TradeSecretMap.decodeExact
      "答复内容涉及商业秘密"
      "但答复的内容不得涉及商业秘密。")

/-! ## 第 52 条：供应商书面质疑权与期限 -/

@[legal_model, legal_non_action] inductive Art52ChallengeRight where
  | submitWrittenChallengeToPurchaser
  deriving DecidableEq, Repr

@[legal_model] def art52ChallengeModel : LegalModel (List Art52ChallengeRight) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 52) "1"
    "供应商认为采购文件、采购过程和中标、成交结果使自己的权益受到损害的，可以在知道或者应知其权益受到损害之日起七个工作日内，以书面形式向采购人提出质疑。").literalModel
    "供应商认为权益受损的，可在知道或应知之日起七个工作日内书面提出质疑。"
    "限第52条质疑权与法定期限。"
    [.submitWrittenChallengeToPurchaser]

@[legal_model] def art52ChallengeMap : EnumerationMapping art52ChallengeModel :=
  art52ChallengeModel.mapSingle
    "供应商认为采购文件、采购过程和中标、成交结果使自己的权益受到损害的，可以在知道或者应知其权益受到损害之日起七个工作日内，以书面形式向采购人提出质疑。"

@[norm_projection] def art52ChallengeProj : EnumerationProjection art52ChallengeModel :=
  art52ChallengeMap.statement .right "供应商"
    (decode := art52ChallengeMap.decodeWrapped
      "供应商认为采购文件、采购过程和中标、成交结果使自己的权益受到损害的，可以在知道或者应知其权益受到损害之日起七个工作日内，" "。")
    (prerequisites := ["认为采购文件、采购过程和中标、成交结果使自己的权益受到损害"])
    (proceduralTiming := some "自知道或者应知其权益受到损害之日起七个工作日内")

/-! ## 第 53 条：质疑答复期限、书面通知与商业秘密保密 -/

@[legal_model, legal_non_action] inductive Art53ChallengeReplyDuty where
  | replyAndNotifySuppliersInWriting
  deriving DecidableEq, Repr

@[legal_model] def art53ChallengeReplyModel : LegalModel (List Art53ChallengeReplyDuty) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 53) "1"
    "采购人应当在收到供应商的书面质疑后七个工作日内作出答复，并以书面形式通知质疑供应商和其他有关供应商").literalModel
    "采购人须在收到书面质疑后七个工作日内答复并书面通知质疑及相关供应商。"
    "限第53条前段答复与通知义务。"
    [.replyAndNotifySuppliersInWriting]

@[legal_model] def art53ChallengeReplyMap : EnumerationMapping art53ChallengeReplyModel :=
  art53ChallengeReplyModel.mapSingle
    "采购人应当在收到供应商的书面质疑后七个工作日内作出答复，并以书面形式通知质疑供应商和其他有关供应商"

@[norm_projection] def art53ChallengeReplyProj : EnumerationProjection art53ChallengeReplyModel :=
  art53ChallengeReplyMap.statement .duty "采购人"
    (decode := art53ChallengeReplyMap.decodeExact
      "作出答复并书面通知质疑供应商和其他有关供应商"
      "采购人应当在收到供应商的书面质疑后七个工作日内作出答复，并以书面形式通知质疑供应商和其他有关供应商")
    (prerequisites := ["收到供应商的书面质疑"])
    (proceduralTiming := some "收到书面质疑后七个工作日内")

@[legal_model, legal_non_action] inductive Art53TradeSecretProhibition where
  | discloseTradeSecretsInChallengeReply
  deriving DecidableEq, Repr

@[legal_model] def art53TradeSecretModel : LegalModel (List Art53TradeSecretProhibition) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 53) "1"
    "但答复的内容不得涉及商业秘密。").literalModel
    "质疑答复的内容不得涉及商业秘密。"
    "限第53条但书。"
    [.discloseTradeSecretsInChallengeReply]

@[legal_model] def art53TradeSecretMap : EnumerationMapping art53TradeSecretModel :=
  art53TradeSecretModel.mapSingle "但答复的内容不得涉及商业秘密。"

@[norm_projection] def art53TradeSecretProj : EnumerationProjection art53TradeSecretModel :=
  art53TradeSecretMap.statement .prohibition "采购人"
    (decode := art53TradeSecretMap.decodeExact
      "答复内容涉及商业秘密"
      "但答复的内容不得涉及商业秘密。")

/-! ## 第 54 条：向采购代理机构询问质疑及授权范围答复 -/

@[legal_model, legal_non_action] inductive Art54AgencyChallengeRight where
  | inquireOrChallengeAgency
  deriving DecidableEq, Repr

@[legal_model] def art54AgencyChallengeModel : LegalModel (List Art54AgencyChallengeRight) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 54) "1"
    "采购人委托采购代理机构采购的，供应商可以向采购代理机构提出询问或者质疑").literalModel
    "采购人委托采购代理机构采购的，供应商可向采购代理机构提出询问或质疑。"
    "限第54条前段。"
    [.inquireOrChallengeAgency]

@[legal_model] def art54AgencyChallengeMap : EnumerationMapping art54AgencyChallengeModel :=
  art54AgencyChallengeModel.mapSingle "采购人委托采购代理机构采购的，供应商可以向采购代理机构提出询问或者质疑"

@[norm_projection] def art54AgencyChallengeProj : EnumerationProjection art54AgencyChallengeModel :=
  art54AgencyChallengeMap.statement .right "供应商"
    (decode := art54AgencyChallengeMap.decodeWrapped "采购人委托采购代理机构采购的，供应商可以" "")
    (prerequisites := ["采购人委托采购代理机构采购"])

@[legal_model, legal_non_action] inductive Art54AgencyReplyDuty where
  | replyWithinAuthorizedScope
  deriving DecidableEq, Repr

@[legal_model] def art54AgencyReplyModel : LegalModel (List Art54AgencyReplyDuty) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 54) "1"
    "采购代理机构应当依照本法第五十一条、第五十三条的规定就采购人委托授权范围内的事项作出答复。").literalModel
    "采购代理机构应当依照第51条、第53条就委托授权范围内事项作出答复。"
    "限第54条后段。"
    [.replyWithinAuthorizedScope]

@[legal_model] def art54AgencyReplyMap : EnumerationMapping art54AgencyReplyModel :=
  art54AgencyReplyModel.mapSingle
    "采购代理机构应当依照本法第五十一条、第五十三条的规定就采购人委托授权范围内的事项作出答复。"

@[norm_projection] def art54AgencyReplyProj : EnumerationProjection art54AgencyReplyModel :=
  art54AgencyReplyMap.statement .duty "采购代理机构"
    (decode := art54AgencyReplyMap.decodeWrapped
      "采购代理机构应当依照本法第五十一条、第五十三条的规定" "。")
    (prerequisites := ["供应商提出询问或者质疑", "事项在采购人委托授权范围内"])
    (territorialScope := some "依照本法第五十一条、第五十三条的规定")

/-! ## 第 55 条：向政府采购监督管理部门投诉权 -/

@[legal_model, legal_non_action] inductive Art55ComplaintRight where
  | complainToSameLevelSupervisor
  deriving DecidableEq, Repr

@[legal_model] def art55ComplaintModel : LegalModel (List Art55ComplaintRight) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 55) "1"
    "质疑供应商对采购人、采购代理机构的答复不满意或者采购人、采购代理机构未在规定的时间内作出答复的，可以在答复期满后十五个工作日内向同级政府采购监督管理部门投诉。").literalModel
    "质疑供应商对答复不满或未按期答复的，可在答复期满后十五个工作日内向同级监管部门投诉。"
    "限第55条投诉条件与期限。"
    [.complainToSameLevelSupervisor]

@[legal_model] def art55ComplaintMap : EnumerationMapping art55ComplaintModel :=
  art55ComplaintModel.mapSingle
    "质疑供应商对采购人、采购代理机构的答复不满意或者采购人、采购代理机构未在规定的时间内作出答复的，可以在答复期满后十五个工作日内向同级政府采购监督管理部门投诉。"

@[norm_projection] def art55ComplaintProj : EnumerationProjection art55ComplaintModel :=
  art55ComplaintMap.statement .right "质疑供应商"
    (decode := art55ComplaintMap.decodeWrapped
      "质疑供应商对采购人、采购代理机构的答复不满意或者采购人、采购代理机构未在规定的时间内作出答复的，可以在答复期满后十五个工作日内" "。")
    (prerequisites := ["对采购人、采购代理机构的答复不满意或者采购人、采购代理机构未在规定的时间内作出答复"])
    (proceduralTiming := some "答复期满后十五个工作日内")

/-! ## 第 56 条：投诉处理决定与书面通知期限 -/

@[legal_model, legal_non_action] inductive Art56ComplaintDecisionDuty where
  | decideAndNotifyInWriting
  deriving DecidableEq, Repr

@[legal_model] def art56ComplaintDecisionModel : LegalModel (List Art56ComplaintDecisionDuty) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 56) "1"
    "政府采购监督管理部门应当在收到投诉后三十个工作日内，对投诉事项作出处理决定，并以书面形式通知投诉人和与投诉事项有关的当事人。").literalModel
    "政府采购监督管理部门须在收到投诉后三十个工作日内作出处理决定并书面通知相关当事人。"
    "限第56条投诉处理期限与通知义务。"
    [.decideAndNotifyInWriting]

@[legal_model] def art56ComplaintDecisionMap : EnumerationMapping art56ComplaintDecisionModel :=
  art56ComplaintDecisionModel.mapSingle
    "政府采购监督管理部门应当在收到投诉后三十个工作日内，对投诉事项作出处理决定，并以书面形式通知投诉人和与投诉事项有关的当事人。"

@[norm_projection] def art56ComplaintDecisionProj : EnumerationProjection art56ComplaintDecisionModel :=
  art56ComplaintDecisionMap.statement .duty "政府采购监督管理部门"
    (decode := art56ComplaintDecisionMap.decodeExact
      "对投诉事项作出处理决定并书面通知投诉人和与投诉事项有关的当事人"
      "政府采购监督管理部门应当在收到投诉后三十个工作日内，对投诉事项作出处理决定，并以书面形式通知投诉人和与投诉事项有关的当事人。")
    (prerequisites := ["收到投诉"])
    (proceduralTiming := some "收到投诉后三十个工作日内")

/-! ## 第 57 条：投诉处理期间暂停采购活动 -/

@[legal_model, legal_non_action] inductive Art57SuspensionPower where
  | notifyPurchaserToSuspendProcurement
  deriving DecidableEq, Repr

@[legal_model] def art57SuspensionModel : LegalModel (List Art57SuspensionPower) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 57) "1"
    "政府采购监督管理部门在处理投诉事项期间，可以视具体情况书面通知采购人暂停采购活动，但暂停时间最长不得超过三十日。").literalModel
    "监管部门处理投诉期间可视情况书面通知暂停采购活动，暂停最长不超过三十日。"
    "限第57条暂停权限与最长期限。"
    [.notifyPurchaserToSuspendProcurement]

@[legal_model] def art57SuspensionMap : EnumerationMapping art57SuspensionModel :=
  art57SuspensionModel.mapSingle
    "政府采购监督管理部门在处理投诉事项期间，可以视具体情况书面通知采购人暂停采购活动，但暂停时间最长不得超过三十日。"

@[norm_projection] def art57SuspensionProj : EnumerationProjection art57SuspensionModel :=
  art57SuspensionMap.statement .authority "政府采购监督管理部门"
    (decode := art57SuspensionMap.decodeWrapped
      "政府采购监督管理部门在处理投诉事项期间，可以视具体情况" "，但暂停时间最长不得超过三十日。")
    (prerequisites := ["在处理投诉事项期间", "视具体情况"])
    (quantityConstraint := some "暂停时间最长不得超过三十日")

/-! ## 第 58 条：投诉人不服或逾期未处理的救济权 -/

@[legal_model, legal_non_action] inductive Art58RemedyRight where
  | applyReconsiderationOrFileLitigation
  deriving DecidableEq, Repr

@[legal_model] def art58RemedyModel : LegalModel (List Art58RemedyRight) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 58) "1"
    "投诉人对政府采购监督管理部门的投诉处理决定不服或者政府采购监督管理部门逾期未作处理的，可以依法申请行政复议或者向人民法院提起行政诉讼。").literalModel
    "投诉人对处理决定不服或监管部门逾期未作处理的，可依法申请行政复议或提起行政诉讼。"
    "限第58条行政救济途径。"
    [.applyReconsiderationOrFileLitigation]

@[legal_model] def art58RemedyMap : EnumerationMapping art58RemedyModel :=
  art58RemedyModel.mapSingle
    "投诉人对政府采购监督管理部门的投诉处理决定不服或者政府采购监督管理部门逾期未作处理的，可以依法申请行政复议或者向人民法院提起行政诉讼。"

@[norm_projection] def art58RemedyProj : EnumerationProjection art58RemedyModel :=
  art58RemedyMap.statement .right "投诉人"
    (decode := art58RemedyMap.decodeWrapped
      "投诉人对政府采购监督管理部门的投诉处理决定不服或者政府采购监督管理部门逾期未作处理的，可以" "。")
    (prerequisites := ["对政府采购监督管理部门的投诉处理决定不服或者政府采购监督管理部门逾期未作处理"])

/-! ## 第 59 条：政府采购监督检查职责与主要内容 -/

@[legal_model, legal_non_action] inductive Art59SupervisionDuty where
  | strengthenSupervisionAndInspection
  deriving DecidableEq, Repr

@[legal_model] def art59SupervisionModel : LegalModel (List Art59SupervisionDuty) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 59) "1"
    "政府采购监督管理部门应当加强对政府采购活动及集中采购机构的监督检查。").literalModel
    "政府采购监督管理部门应当加强对政府采购活动及集中采购机构的监督检查。"
    "限第59条第1款。"
    [.strengthenSupervisionAndInspection]

@[legal_model] def art59SupervisionMap : EnumerationMapping art59SupervisionModel :=
  art59SupervisionModel.mapSingle "政府采购监督管理部门应当加强对政府采购活动及集中采购机构的监督检查。"

@[norm_projection] def art59SupervisionProj : EnumerationProjection art59SupervisionModel :=
  art59SupervisionMap.statement .duty "政府采购监督管理部门"
    (decode := art59SupervisionMap.decodeWrapped "政府采购监督管理部门应当" "。")

@[legal_model, legal_non_action] inductive Art59InspectionContentItem where
  | scopeHeading
  | legalExecution
  | scopeMethodProcedure
  | staffQualification
  deriving DecidableEq, Repr

@[legal_model] def art59InspectionContentModel : LegalModel (List Art59InspectionContentItem) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 59) "2"
    "监督检查的主要内容是：\n（一）有关政府采购的法律、行政法规和规章的执行情况；\n（二）采购范围、采购方式和采购程序的执行情况；\n（三）政府采购人员的职业素质和专业技能。").literalModel
    "监督检查的主要内容包括法规执行、采购范围方式程序执行及人员素质技能三项。"
    "限第59条第2款统领句与明列三项监督检查内容。"
    [.scopeHeading, .legalExecution, .scopeMethodProcedure, .staffQualification]

@[legal_model] def art59InspectionContentMap : EnumerationMapping art59InspectionContentModel :=
  art59InspectionContentModel.mapAtoms [
    ("监督检查的主要内容是：", .scopeHeading),
    ("（一）有关政府采购的法律、行政法规和规章的执行情况；", .legalExecution),
    ("（二）采购范围、采购方式和采购程序的执行情况；", .scopeMethodProcedure),
    ("（三）政府采购人员的职业素质和专业技能。", .staffQualification)
  ]

theorem art59InspectionContentMap_decode_pinned :
    art59InspectionContentMap.decode "监督检查的主要内容是：" = some [.scopeHeading] ∧
    art59InspectionContentMap.decode "（一）有关政府采购的法律、行政法规和规章的执行情况；" = some [.legalExecution] ∧
    art59InspectionContentMap.decode "（二）采购范围、采购方式和采购程序的执行情况；" = some [.scopeMethodProcedure] ∧
    art59InspectionContentMap.decode "（三）政府采购人员的职业素质和专业技能。" = some [.staffQualification] := by
  simp [art59InspectionContentMap, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]


@[norm_projection] def art59InspectionContentProj : EnumerationProjection art59InspectionContentModel :=
  art59InspectionContentMap.statement .other "政府采购监督管理部门"
    (decode := art59InspectionContentMap.decodeChain [
      "监督检查的主要内容是：",
      "（一）有关政府采购的法律、行政法规和规章的执行情况；",
      "（二）采购范围、采购方式和采购程序的执行情况；"
    ])
    (joinPrintedLines := true)

/-! ## 第 60 条：管采分离与政企分开禁令 -/

@[legal_model, legal_non_action] inductive Art60SupervisorProhibition where
  | establishCentralAgency
  | participateInProcurement
  deriving DecidableEq, Repr

@[legal_model] def art60SupervisorModel : LegalModel (List Art60SupervisorProhibition) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 60) "1"
    "政府采购监督管理部门不得设置集中采购机构，不得参与政府采购项目的采购活动。").literalModel
    "政府采购监督管理部门不得设置集中采购机构，不得参与政府采购项目的采购活动。"
    "限第60条第1款管采分离禁令。"
    [.establishCentralAgency, .participateInProcurement]

@[legal_model] def art60SupervisorMap : EnumerationMapping art60SupervisorModel :=
  art60SupervisorModel.mapAtoms [
    ("政府采购监督管理部门不得设置集中采购机构", .establishCentralAgency),
    ("不得参与政府采购项目的采购活动。", .participateInProcurement)
  ]

theorem art60SupervisorMap_decode_pinned :
    art60SupervisorMap.decode "政府采购监督管理部门不得设置集中采购机构" = some [.establishCentralAgency] ∧
    art60SupervisorMap.decode "不得参与政府采购项目的采购活动。" = some [.participateInProcurement] := by
  simp [art60SupervisorMap, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]


@[norm_projection] def art60SupervisorProj : EnumerationProjection art60SupervisorModel :=
  art60SupervisorMap.statement .prohibition "政府采购监督管理部门"
    (decode := art60SupervisorMap.decodeWrappedParts "，"
      [("政府采购监督管理部门不得", ""), ("不得", "。")])

@[legal_model, legal_non_action] inductive Art60AffiliationProhibition where
  | maintainSubordinationOrInterestRelationship
  deriving DecidableEq, Repr

@[legal_model] def art60AffiliationModel : LegalModel (List Art60AffiliationProhibition) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 60) "2"
    "采购代理机构与行政机关不得存在隶属关系或者其他利益关系。").literalModel
    "采购代理机构与行政机关不得存在隶属关系或者其他利益关系。"
    "限第60条第2款。"
    [.maintainSubordinationOrInterestRelationship]

@[legal_model] def art60AffiliationMap : EnumerationMapping art60AffiliationModel :=
  art60AffiliationModel.mapSingle "采购代理机构与行政机关不得存在隶属关系或者其他利益关系。"

@[norm_projection] def art60AffiliationProj : EnumerationProjection art60AffiliationModel :=
  art60AffiliationMap.statement .prohibition "采购代理机构与行政机关"
    (decode := art60AffiliationMap.decodeWrapped "采购代理机构与行政机关不得" "。")

/-! ## 第 61 条：集中采购机构内部监督与岗位分离 -/

@[legal_model, legal_non_action] inductive Art61InternalSystemDuty where
  | establishInternalSupervisionSystem
  deriving DecidableEq, Repr

@[legal_model] def art61InternalSystemModel : LegalModel (List Art61InternalSystemDuty) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 61) "1"
    "集中采购机构应当建立健全内部监督管理制度。").literalModel
    "集中采购机构应当建立健全内部监督管理制度。"
    "限第61条第1句。"
    [.establishInternalSupervisionSystem]

@[legal_model] def art61InternalSystemMap : EnumerationMapping art61InternalSystemModel :=
  art61InternalSystemModel.mapSingle "集中采购机构应当建立健全内部监督管理制度。"

@[norm_projection] def art61InternalSystemProj : EnumerationProjection art61InternalSystemModel :=
  art61InternalSystemMap.statement .duty "集中采购机构"
    (decode := art61InternalSystemMap.decodeWrapped "集中采购机构应当" "。")

@[legal_model, legal_non_action] inductive Art61DecisionExecutionDuty where
  | separateDecisionAndExecutionProcedures
  deriving DecidableEq, Repr

@[legal_model] def art61DecisionExecutionModel : LegalModel (List Art61DecisionExecutionDuty) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 61) "1"
    "采购活动的决策和执行程序应当明确，并相互监督、相互制约。").literalModel
    "采购活动的决策和执行程序应当明确，并相互监督、相互制约。"
    "限第61条第2句。"
    [.separateDecisionAndExecutionProcedures]

@[legal_model] def art61DecisionExecutionMap : EnumerationMapping art61DecisionExecutionModel :=
  art61DecisionExecutionModel.mapSingle "采购活动的决策和执行程序应当明确，并相互监督、相互制约。"

@[norm_projection] def art61DecisionExecutionProj : EnumerationProjection art61DecisionExecutionModel :=
  art61DecisionExecutionMap.statement .duty "集中采购机构"
    (decode := art61DecisionExecutionMap.decodeWrapped "" "。")

@[legal_model, legal_non_action] inductive Art61RoleSeparationDuty where
  | separateHandlingAndAuditAcceptanceRoles
  deriving DecidableEq, Repr

@[legal_model] def art61RoleSeparationModel : LegalModel (List Art61RoleSeparationDuty) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 61) "1"
    "经办采购的人员与负责采购合同审核、验收人员的职责权限应当明确，并相互分离。").literalModel
    "经办采购的人员与负责采购合同审核、验收人员的职责权限应当明确，并相互分离。"
    "限第61条第3句。"
    [.separateHandlingAndAuditAcceptanceRoles]

@[legal_model] def art61RoleSeparationMap : EnumerationMapping art61RoleSeparationModel :=
  art61RoleSeparationModel.mapSingle "经办采购的人员与负责采购合同审核、验收人员的职责权限应当明确，并相互分离。"

@[norm_projection] def art61RoleSeparationProj : EnumerationProjection art61RoleSeparationModel :=
  art61RoleSeparationMap.statement .duty "集中采购机构"
    (decode := art61RoleSeparationMap.decodeWrapped "" "。")

/-! ## 第 62 条：集中采购机构人员素质、培训与定期考核 -/

@[legal_model, legal_non_action] inductive Art62StaffQualificationDuty where
  | meetProfessionalQualificationRequirements
  deriving DecidableEq, Repr

@[legal_model] def art62StaffQualificationModel : LegalModel (List Art62StaffQualificationDuty) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 62) "1"
    "集中采购机构的采购人员应当具有相关职业素质和专业技能，符合政府采购监督管理部门规定的专业岗位任职要求。").literalModel
    "集中采购机构采购人员应当具备相应职业素质、专业技能并符合岗位任职要求。"
    "限第62条第1款。"
    [.meetProfessionalQualificationRequirements]

@[legal_model] def art62StaffQualificationMap : EnumerationMapping art62StaffQualificationModel :=
  art62StaffQualificationModel.mapSingle
    "集中采购机构的采购人员应当具有相关职业素质和专业技能，符合政府采购监督管理部门规定的专业岗位任职要求。"

@[norm_projection] def art62StaffQualificationProj : EnumerationProjection art62StaffQualificationModel :=
  art62StaffQualificationMap.statement .duty "集中采购机构的采购人员"
    (decode := art62StaffQualificationMap.decodeWrapped "集中采购机构的采购人员" "。")

@[legal_model, legal_non_action] inductive Art62TrainingAssessmentDuty where
  | strengthenTrainingAndConductPeriodicAssessment
  deriving DecidableEq, Repr

@[legal_model] def art62TrainingAssessmentModel : LegalModel (List Art62TrainingAssessmentDuty) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 62) "2"
    "集中采购机构对其工作人员应当加强教育和培训；对采购人员的专业水平、工作实绩和职业道德状况定期进行考核。").literalModel
    "集中采购机构应当加强人员教育培训并对采购人员定期进行考核。"
    "限第62条第2款第1句。"
    [.strengthenTrainingAndConductPeriodicAssessment]

@[legal_model] def art62TrainingAssessmentMap : EnumerationMapping art62TrainingAssessmentModel :=
  art62TrainingAssessmentModel.mapSingle
    "集中采购机构对其工作人员应当加强教育和培训；对采购人员的专业水平、工作实绩和职业道德状况定期进行考核。"

@[norm_projection] def art62TrainingAssessmentProj : EnumerationProjection art62TrainingAssessmentModel :=
  art62TrainingAssessmentMap.statement .duty "集中采购机构"
    (decode := art62TrainingAssessmentMap.decodeWrapped "集中采购机构" "。")
    (proceduralTiming := some "定期")

@[legal_model, legal_non_action] inductive Art62FailedAssessmentProhibition where
  | continueHoldingPost
  deriving DecidableEq, Repr

@[legal_model] def art62FailedAssessmentModel : LegalModel (List Art62FailedAssessmentProhibition) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 62) "2"
    "采购人员经考核不合格的，不得继续任职。").literalModel
    "采购人员经考核不合格的，不得继续任职。"
    "限第62条第2款第2句。"
    [.continueHoldingPost]

@[legal_model] def art62FailedAssessmentMap : EnumerationMapping art62FailedAssessmentModel :=
  art62FailedAssessmentModel.mapSingle "采购人员经考核不合格的，不得继续任职。"

@[norm_projection] def art62FailedAssessmentProj : EnumerationProjection art62FailedAssessmentModel :=
  art62FailedAssessmentMap.statement .prohibition "采购人员"
    (decode := art62FailedAssessmentMap.decodeWrapped "采购人员经考核不合格的，" "。")
    (prerequisites := ["经考核不合格"])

/-! ## 第 63 条：采购标准公开与采购结果公布 -/

@[legal_model, legal_non_action] inductive Art63StandardDisclosureDuty where
  | discloseProcurementStandards
  deriving DecidableEq, Repr

@[legal_model] def art63StandardDisclosureModel : LegalModel (List Art63StandardDisclosureDuty) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 63) "1"
    "政府采购项目的采购标准应当公开。").literalModel
    "政府采购项目的采购标准应当公开。"
    "限第63条第1款。"
    [.discloseProcurementStandards]

@[legal_model] def art63StandardDisclosureMap : EnumerationMapping art63StandardDisclosureModel :=
  art63StandardDisclosureModel.mapSingle "政府采购项目的采购标准应当公开。"

@[norm_projection] def art63StandardDisclosureProj : EnumerationProjection art63StandardDisclosureModel :=
  art63StandardDisclosureMap.statement .duty "政府采购项目相关主体"
    (decode := art63StandardDisclosureMap.decodeWrapped "政府采购项目的" "。")

@[legal_model, legal_non_action] inductive Art63ResultPublicationDuty where
  | publishProcurementResult
  deriving DecidableEq, Repr

@[legal_model] def art63ResultPublicationModel : LegalModel (List Art63ResultPublicationDuty) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 63) "2"
    "采用本法规定的采购方式的，采购人在采购活动完成后，应当将采购结果予以公布。").literalModel
    "采用法定采购方式的，采购人在采购活动完成后应当公布采购结果。"
    "限第63条第2款。"
    [.publishProcurementResult]

@[legal_model] def art63ResultPublicationMap : EnumerationMapping art63ResultPublicationModel :=
  art63ResultPublicationModel.mapSingle "采用本法规定的采购方式的，采购人在采购活动完成后，应当将采购结果予以公布。"

@[norm_projection] def art63ResultPublicationProj : EnumerationProjection art63ResultPublicationModel :=
  art63ResultPublicationMap.statement .duty "采购人"
    (decode := art63ResultPublicationMap.decodeWrapped "采用本法规定的采购方式的，采购人在采购活动完成后，" "。")
    (prerequisites := ["采用本法规定的采购方式", "采购活动完成后"])
    (proceduralTiming := some "采购活动完成后")

/-! ## 第 64 条：依法定方式程序采购与禁止非法指定供应商 -/

@[legal_model, legal_non_action] inductive Art64LawfulProcedureDuty where
  | procureByStatutoryMethodAndProcedure
  deriving DecidableEq, Repr

@[legal_model] def art64LawfulProcedureModel : LegalModel (List Art64LawfulProcedureDuty) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 64) "1"
    "采购人必须按照本法规定的采购方式和采购程序进行采购。").literalModel
    "采购人必须按照本法规定的采购方式和采购程序进行采购。"
    "限第64条第1款。"
    [.procureByStatutoryMethodAndProcedure]

@[legal_model] def art64LawfulProcedureMap : EnumerationMapping art64LawfulProcedureModel :=
  art64LawfulProcedureModel.mapSingle "采购人必须按照本法规定的采购方式和采购程序进行采购。"

@[norm_projection] def art64LawfulProcedureProj : EnumerationProjection art64LawfulProcedureModel :=
  art64LawfulProcedureMap.statement .duty "采购人"
    (decode := art64LawfulProcedureMap.decodeWrapped "采购人" "。")

@[legal_model, legal_non_action] inductive Art64DesignatedSupplierProhibition where
  | unlawfullyDesignateSupplier
  deriving DecidableEq, Repr

@[legal_model] def art64DesignatedSupplierModel : LegalModel (List Art64DesignatedSupplierProhibition) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 64) "2"
    "任何单位和个人不得违反本法规定，要求采购人或者采购工作人员向其指定的供应商进行采购。").literalModel
    "任何单位和个人不得违反本法要求采购人或工作人员向指定供应商采购。"
    "限第64条第2款。"
    [.unlawfullyDesignateSupplier]

@[legal_model] def art64DesignatedSupplierMap : EnumerationMapping art64DesignatedSupplierModel :=
  art64DesignatedSupplierModel.mapSingle "任何单位和个人不得违反本法规定，要求采购人或者采购工作人员向其指定的供应商进行采购。"

@[norm_projection] def art64DesignatedSupplierProj : EnumerationProjection art64DesignatedSupplierModel :=
  art64DesignatedSupplierMap.statement .prohibition "任何单位和个人"
    (decode := art64DesignatedSupplierMap.decodeWrapped "任何单位和个人" "。")

/-! ## 第 65 条：采购项目检查与当事人配合义务 -/

@[legal_model, legal_non_action] inductive Art65InspectionDuty where
  | inspectProcurementActivities
  deriving DecidableEq, Repr

@[legal_model] def art65InspectionModel : LegalModel (List Art65InspectionDuty) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 65) "1"
    "政府采购监督管理部门应当对政府采购项目的采购活动进行检查").literalModel
    "政府采购监督管理部门应当对政府采购项目的采购活动进行检查。"
    "限第65条前段。"
    [.inspectProcurementActivities]

@[legal_model] def art65InspectionMap : EnumerationMapping art65InspectionModel :=
  art65InspectionModel.mapSingle "政府采购监督管理部门应当对政府采购项目的采购活动进行检查"

@[norm_projection] def art65InspectionProj : EnumerationProjection art65InspectionModel :=
  art65InspectionMap.statement .duty "政府采购监督管理部门"
    (decode := art65InspectionMap.decodeWrapped "政府采购监督管理部门" "")

@[legal_model, legal_non_action] inductive Art65CooperationDuty where
  | reportTruthfullyAndProvideMaterials
  deriving DecidableEq, Repr

@[legal_model] def art65CooperationModel : LegalModel (List Art65CooperationDuty) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 65) "1"
    "政府采购当事人应当如实反映情况，提供有关材料。").literalModel
    "政府采购当事人应当如实反映情况，提供有关材料。"
    "限第65条后段。"
    [.reportTruthfullyAndProvideMaterials]

@[legal_model] def art65CooperationMap : EnumerationMapping art65CooperationModel :=
  art65CooperationModel.mapSingle "政府采购当事人应当如实反映情况，提供有关材料。"

@[norm_projection] def art65CooperationProj : EnumerationProjection art65CooperationModel :=
  art65CooperationMap.statement .duty "政府采购当事人"
    (decode := art65CooperationMap.decodeWrapped "政府采购当事人" "。")

end CnLaw.Semantics.Economic.GovernmentProcurement.NormVerifyCh5To6
