import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Administrative.FoodSafety.GeneralAndRiskStandards
import CnLaw.Semantics.Administrative.FoodSafety.ProductionAndProcessControl
import CnLaw.Semantics.Administrative.FoodSafety.InspectionReports

/-!
# 《中华人民共和国食品安全法》食品检验与食品进出口（第84–86、89–101条）

2025 年 9 月 12 日修正，自 2025 年 12 月 1 日起施行（全国目录 `cn_04_052`）。
本模块严格避开主分支既有第 87–88 条（抽检与复检），独立覆盖第五章与第六章其余 16 条实质规则：

1. **第五章 食品检验（第84–86、89–90条）**：
   - 第84条：食品检验机构资质认定准入与法律另有规定例外、检验报告同等效力与资源共享；
   - 第85–86条：指定检验人独立检验、严禁虚假报告，以及机构与检验人负责制（公章加签名或盖章双签要件）；
   - 第89–90条：食品生产企业自检或委托合规机构双路径、协会与消费者委托必选合规机构及食品添加剂检验准用规则。
2. **第六章 食品进出口（第91–101条）**：
   - 第91–93条：国家出入境检验检疫部门监管、进口符合国标与检验随附证明、无国标食品暂予适用标准审查及涉“三新”进口直接衔接第37条；
   - 第94–95条：境外出口商/生产企业合规与进口商审核（审核不合格不得进口）、发现不达标或危害证据立即停进召回、境内外严重问题双向通报控制；
   - 第96–98条：境外出口商/代理商与进口商备案 vs 境外食品生产企业注册及虚假材料/重大事故撤销注册并公告、进口预包装食品强制中文标签说明书（不符不得进口）及进口商销售记录直接衔接第50条第2款保存期；
   - 第99–101条：出口食品符合进口国标准或合同要求及企业/种养殖场备案、四类信息汇总通报与不良信用记录加强检疫、境外体系评估审查。
-/

namespace CnLaw.Semantics.Administrative.FoodSafety.InspectionImportExport

open CnLaw CnLaw.Organization CnLaw.LegalModel CnLaw.TimePeriod
open CnLaw.Semantics.Administrative.FoodSafety.GeneralAndRiskStandards
open CnLaw.Semantics.Administrative.FoodSafety.ProductionAndProcessControl

/-! ## 第五章 食品检验（第84–86、89–90条） -/

/-- 第84条食品检验机构资质认定与效力核查输入。 -/
@[legal_model] structure Art84TestingAgencyFacts where
  obtainedAccreditation : FactStatus
  statutoryExceptionApplies : FactStatus
  meetsCentralAccreditationAndSpecRules : FactStatus
  deriving DecidableEq, Repr

/-- 第84条双输出：`(可依法从事食品检验活动, 出具检验报告具有同等法定效力)`。 -/
@[legal_model] structure Art84TestingAgencyResult where
  permittedToConductTesting : FactStatus
  reportHasEqualLegalForce : FactStatus
  deriving DecidableEq, Repr

/-- 第84条：食品检验机构须取得资质认定（法律另有规定除外）方可从业；符合本法规定的机构出具的检验报告具有同等效力。 -/
@[legal_model] def art84TestingAgencyModel :
    LegalModel (Art84TestingAgencyFacts → Art84TestingAgencyResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 84) "1"
    "食品检验机构按照国家有关认证认可的规定取得资质认定后，方可从事食品检验活动。但是，法律另有规定的除外。").literalModel
    "食品检验机构取得资质认定或符合法律另有规定例外时方得从事检验；且须符合国务院食安监管部门规定条件规范方使报告具同等效力。"
    "未取得资质认定且无法律另有规定例外时禁止从事食品检验。"
    (fun f =>
      let perm := f.obtainedAccreditation.or f.statutoryExceptionApplies
      { permittedToConductTesting := perm
        reportHasEqualLegalForce := perm.and f.meetsCentralAccreditationAndSpecRules })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 84) "2"
        "食品检验机构的资质认定条件和检验规范，由国务院食品安全监督管理部门规定。")
        "第84条第2款规定资质认定条件和检验规范制定主体。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 84) "3"
        "符合本法规定的食品检验机构出具的检验报告具有同等效力。")
        "第84条第3款确立合规机构检验报告同等效力。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 84) "4"
        "县级以上人民政府应当整合食品检验资源，实现资源共享。")
        "第84条第4款规定检验资源整合共享。"])

theorem art84_testing_agency_iff (f : Art84TestingAgencyFacts) :
    ((art84TestingAgencyModel.expected f).permittedToConductTesting = .established ↔
      f.obtainedAccreditation = .established ∨ f.statutoryExceptionApplies = .established) ∧
    ((art84TestingAgencyModel.expected f).permittedToConductTesting = .negated ↔
      f.obtainedAccreditation = .negated ∧ f.statutoryExceptionApplies = .negated) ∧
    ((art84TestingAgencyModel.expected f).reportHasEqualLegalForce = .established ↔
      (f.obtainedAccreditation = .established ∨ f.statutoryExceptionApplies = .established) ∧
      f.meetsCentralAccreditationAndSpecRules = .established) ∧
    ((art84TestingAgencyModel.expected f).reportHasEqualLegalForce = .negated ↔
      (f.obtainedAccreditation = .negated ∧ f.statutoryExceptionApplies = .negated) ∨
      f.meetsCentralAccreditationAndSpecRules = .negated) := by
  rcases f with ⟨a, b, c⟩
  simp [art84TestingAgencyModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_or_established_iff, fs_and_negated_iff,
    FactStatus.or_eq_negated_iff]

/-- 第85条独立检验与禁虚假报告核查输入。 -/
@[legal_model] structure Art85InspectorDutyFacts where
  conductedIndependentlyByDesignatedInspector : FactStatus
  followedLawStandardAndTestSpec : FactStatus
  dataAndConclusionObjectiveFair : FactStatus
  issuedFalseReport : FactStatus
  deriving DecidableEq, Repr

/-- 第85条：由指定检验人独立依法依标检验，保证数据和结论客观公正，严禁出具虚假检验报告。 -/
@[legal_model] def art85InspectorDutyModel : LegalModel (Art85InspectorDutyFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 85) "2"
    "检验人应当依照有关法律、法规的规定，并按照食品安全标准和检验规范对食品进行检验，尊重科学，恪守职业道德，保证出具的检验数据和结论客观、公正，不得出具虚假检验报告。").literalModel
    "食品检验须由机构指定检验人独立进行、依法依标客观公正，且绝对禁止出具虚假检验报告。"
    "出具虚假检验报告直接破坏第85条合规，并衔接第138条法律责任。"
    (fun f => FactStatus.all
      [f.conductedIndependentlyByDesignatedInspector, f.followedLawStandardAndTestSpec,
       f.dataAndConclusionObjectiveFair, f.issuedFalseReport.not])
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 85) "1" "食品检验由食品检验机构指定的检验人独立进行。")
        "第85条第1款确立检验人独立检验原则。"])

theorem art85_inspector_duty_iff (f : Art85InspectorDutyFacts) :
    (art85InspectorDutyModel.expected f = .established ↔
      f.conductedIndependentlyByDesignatedInspector = .established ∧
      f.followedLawStandardAndTestSpec = .established ∧
      f.dataAndConclusionObjectiveFair = .established ∧
      f.issuedFalseReport = .negated) ∧
    (art85InspectorDutyModel.expected f = .negated ↔
      f.conductedIndependentlyByDesignatedInspector = .negated ∨
      f.followedLawStandardAndTestSpec = .negated ∨
      f.dataAndConclusionObjectiveFair = .negated ∨
      f.issuedFalseReport = .established) := by
  rcases f with ⟨a, b, c, d⟩
  simp [art85InspectorDutyModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_not_established_iff,
    fs_and_negated_iff, fs_not_negated_iff]

/-- 第86条食品检验报告双签负责制核查输入。 -/
@[legal_model] structure Art86ReportSignatureFacts where
  hasAgencyOfficialSeal : FactStatus
  hasInspectorSignature : FactStatus
  hasInspectorSeal : FactStatus
  deriving DecidableEq, Repr

/-- 第86条：食品检验报告须加盖机构公章，并有检验人的签名或者盖章；机构与检验人共同负责。 -/
@[legal_model] def art86ReportSignatureModel : LegalModel (Art86ReportSignatureFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 86) "1"
    "食品检验实行食品检验机构与检验人负责制。食品检验报告应当加盖食品检验机构公章，并有检验人的签名或者盖章。食品检验机构和检验人对出具的食品检验报告负责。").literalModel
    "食品检验报告形式合法须同时具备检验机构公章以及检验人签名或盖章（二选一），缺任一即不合本条形式要件。"
    "区分机构公章（必具）与检验人签名/盖章（择一即可）。"
    (fun f => f.hasAgencyOfficialSeal.and (f.hasInspectorSignature.or f.hasInspectorSeal))

theorem art86_report_signature_iff (f : Art86ReportSignatureFacts) :
    (art86ReportSignatureModel.expected f = .established ↔
      f.hasAgencyOfficialSeal = .established ∧
      (f.hasInspectorSignature = .established ∨ f.hasInspectorSeal = .established)) ∧
    (art86ReportSignatureModel.expected f = .negated ↔
      f.hasAgencyOfficialSeal = .negated ∨
      (f.hasInspectorSignature = .negated ∧ f.hasInspectorSeal = .negated)) := by
  rcases f with ⟨a, b, c⟩
  simp [art86ReportSignatureModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_or_established_iff, fs_and_negated_iff,
    FactStatus.or_eq_negated_iff]

/-- 第89条企业自检委托与社会组织/消费者委托检验核查输入。 -/
@[legal_model] structure Art89EntrustedTestingFacts where
  enterpriseSelfTested : FactStatus
  enterpriseEntrustedCompliantAgency : FactStatus
  assocOrConsumerEntrustsTesting : FactStatus
  assocOrConsumerChoseCompliantAgency : FactStatus
  deriving DecidableEq, Repr

/-- 第89条双输出：`(食品生产企业检验途径合规, 协会/消费者委托检验机构资质合规)`。 -/
@[legal_model] structure Art89EntrustedTestingResult where
  enterpriseTestingValid : FactStatus
  publicEntrustmentValid : FactStatus
  deriving DecidableEq, Repr

/-- 第89条：食品生产企业可自检或委托合规机构检验；协会与消费者委托检验须委托符合本法规定的食品检验机构。 -/
@[legal_model] def art89EntrustedTestingModel :
    LegalModel (Art89EntrustedTestingFacts → Art89EntrustedTestingResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 89) "1"
    "食品生产企业可以自行对所生产的食品进行检验，也可以委托符合本法规定的食品检验机构进行检验。").literalModel
    "食品生产企业可择一采用自检或委托合规检验机构；行业协会、消费者协会等组织及消费者需要委托检验时，必须委托符合本法规定的食品检验机构。"
    "两款主体义务分轨核查。"
    (fun f =>
      { enterpriseTestingValid := f.enterpriseSelfTested.or f.enterpriseEntrustedCompliantAgency
        publicEntrustmentValid :=
          f.assocOrConsumerEntrustsTesting.not.or f.assocOrConsumerChoseCompliantAgency })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 89) "2"
        "食品行业协会和消费者协会等组织、消费者需要委托食品检验机构对食品进行检验的，应当委托符合本法规定的食品检验机构进行。")
        "第89条第2款规定协会及消费者须委托合规食品检验机构。"])

theorem art89_entrusted_testing_iff (f : Art89EntrustedTestingFacts) :
    ((art89EntrustedTestingModel.expected f).enterpriseTestingValid = .established ↔
      f.enterpriseSelfTested = .established ∨ f.enterpriseEntrustedCompliantAgency = .established) ∧
    ((art89EntrustedTestingModel.expected f).enterpriseTestingValid = .negated ↔
      f.enterpriseSelfTested = .negated ∧ f.enterpriseEntrustedCompliantAgency = .negated) ∧
    ((art89EntrustedTestingModel.expected f).publicEntrustmentValid = .established ↔
      f.assocOrConsumerEntrustsTesting = .negated ∨
      f.assocOrConsumerChoseCompliantAgency = .established) ∧
    ((art89EntrustedTestingModel.expected f).publicEntrustmentValid = .negated ↔
      f.assocOrConsumerEntrustsTesting = .established ∧
      f.assocOrConsumerChoseCompliantAgency = .negated) := by
  rcases f with ⟨a, b, c, d⟩
  simp [art89EntrustedTestingModel, LawSource.SourceText.literalModel, LegalModel.literal,
    fs_or_established_iff, fs_not_established_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第90条食品添加剂检验准用核查输入。 -/
@[legal_model] structure Art90AdditiveTestingFacts where
  isFoodAdditiveTesting : FactStatus
  compliesWithFoodTestingRules : FactStatus
  deriving DecidableEq, Repr

/-- 第90条：食品添加剂的检验适用本法有关食品检验的规定。 -/
@[legal_model] def art90AdditiveTestingModel : LegalModel (Art90AdditiveTestingFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 90) "1" "食品添加剂的检验，适用本法有关食品检验的规定。").literalModel
    "食品添加剂检验全面准用本法第五章关于食品检验的资质、独立性、双签负责与抽复检等规定。"
    "非食品添加剂检验不触发本条准用规则。"
    (fun f => f.isFoodAdditiveTesting.not.or f.compliesWithFoodTestingRules)

theorem art90_additive_testing_iff (f : Art90AdditiveTestingFacts) :
    (art90AdditiveTestingModel.expected f = .established ↔
      f.isFoodAdditiveTesting = .negated ∨ f.compliesWithFoodTestingRules = .established) ∧
    (art90AdditiveTestingModel.expected f = .negated ↔
      f.isFoodAdditiveTesting = .established ∧ f.compliesWithFoodTestingRules = .negated) := by
  rcases f with ⟨a, b⟩
  simp [art90AdditiveTestingModel, LawSource.SourceText.literalModel, LegalModel.literal,
    fs_or_established_iff, fs_not_established_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-! ## 第六章 食品进出口（第91–101条） -/

/-- 第91条进出口食品安全监管权限核查输入。 -/
@[legal_model] structure Art91ImportExportAuthorityFacts where
  isImportOrExportFoodSafetyMatter : FactStatus
  supervisedByNationalCiqAuthority : FactStatus
  deriving DecidableEq, Repr

/-- 第91条：国家出入境检验检疫部门对进出口食品安全实施监督管理。 -/
@[legal_model] def art91ImportExportAuthorityModel :
    LegalModel (Art91ImportExportAuthorityFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 91) "1" "国家出入境检验检疫部门对进出口食品安全实施监督管理。").literalModel
    "进出口食品安全监管由国家出入境检验检疫部门依法实施。"
    "属进出口食品安全事项时校验监管主体归属。"
    (fun f => f.isImportOrExportFoodSafetyMatter.not.or f.supervisedByNationalCiqAuthority)

theorem art91_import_export_authority_iff (f : Art91ImportExportAuthorityFacts) :
    (art91ImportExportAuthorityModel.expected f = .established ↔
      f.isImportOrExportFoodSafetyMatter = .negated ∨
      f.supervisedByNationalCiqAuthority = .established) ∧
    (art91ImportExportAuthorityModel.expected f = .negated ↔
      f.isImportOrExportFoodSafetyMatter = .established ∧
      f.supervisedByNationalCiqAuthority = .negated) := by
  rcases f with ⟨a, b⟩
  simp [art91ImportExportAuthorityModel, LawSource.SourceText.literalModel, LegalModel.literal,
    fs_or_established_iff, fs_not_established_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第92条进口食品国标与口岸检验合格证明核查输入。 -/
@[legal_model] structure Art92ImportComplianceFacts where
  meetsChineseNationalStandard : FactStatus
  isFoodOrAdditive : FactStatus
  passedCiqInspection : FactStatus
  attachedRequiredConformityDocs : FactStatus
  deriving DecidableEq, Repr

/-- 第92条：进口食品、添加剂、食品相关产品须符合我国国标；进口食品和添加剂另须经出入境检验检疫机构检验合格并随附合格证明材料。 -/
@[legal_model] def art92ImportComplianceModel :
    LegalModel (Art92ImportComplianceFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 92) "1" "进口的食品、食品添加剂、食品相关产品应当符合我国食品安全国家标准。").literalModel
    "三类进口物品均须符合我国食品安全国家标准；其中进口食品与食品添加剂还须经出入境检验检疫机构检验合格并按要求随附合格证明材料。"
    "食品相关产品适用第1款国标要求，第2、3款特指食品和食品添加剂。"
    (fun f => f.meetsChineseNationalStandard.and
      (f.isFoodOrAdditive.not.or (f.passedCiqInspection.and f.attachedRequiredConformityDocs)))
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 92) "2"
        "进口的食品、食品添加剂应当经出入境检验检疫机构依照进出口商品检验相关法律、行政法规的规定检验合格。")
        "第92条第2款规定进口食品和添加剂检验合格要件。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 92) "3"
        "进口的食品、食品添加剂应当按照国家出入境检验检疫部门的要求随附合格证明材料。")
        "第92条第3款规定随附合格证明材料。"])

theorem art92_import_compliance_iff (f : Art92ImportComplianceFacts) :
    (art92ImportComplianceModel.expected f = .established ↔
      f.meetsChineseNationalStandard = .established ∧
      (f.isFoodOrAdditive = .negated ∨
       (f.passedCiqInspection = .established ∧ f.attachedRequiredConformityDocs = .established))) ∧
    (art92ImportComplianceModel.expected f = .negated ↔
      f.meetsChineseNationalStandard = .negated ∨
      (f.isFoodOrAdditive = .established ∧
       (f.passedCiqInspection = .negated ∨ f.attachedRequiredConformityDocs = .negated))) := by
  rcases f with ⟨a, b, c, d⟩
  simp [art92ImportComplianceModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_or_established_iff, fs_not_established_iff,
    fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第93条无国标食品进口与涉三新进口核查输入（直接衔接第37条）。 -/
@[legal_model] structure Art93NoNationalStdImportFacts where
  lacksChineseNationalStandard : FactStatus
  submittedForeignOrIntlStdToNHC : FactStatus
  nhcDecidedTemporaryApplication : FactStatus
  isNovelFoodOrNewAdditiveOrRelated : FactStatus
  art37ReviewFacts : Art37NovelProductReviewFacts
  ciqInspectedPerNHCAndPublishedResult : FactStatus
  deriving DecidableEq, Repr

/-- 第93条：进口尚无国标食品须提交境外或国际标准经国务院卫生行政部门审查暂予适用；涉三新进口依第37条办理；出入境检验检疫机构按卫生部门要求检验并公开结果。 -/
@[legal_model] def art93NoNationalStdImportModel :
    LegalModel (Art93NoNationalStdImportFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 93) "1"
    "进口尚无食品安全国家标准的食品，由境外出口商、境外生产企业或者其委托的进口商向国务院卫生行政部门提交所执行的相关国家（地区）标准或者国际标准。国务院卫生行政部门对相关标准进行审查，认为符合食品安全要求的，决定暂予适用，并及时制定相应的食品安全国家标准。进口利用新的食品原料生产的食品或者进口食品添加剂新品种、食品相关产品新品种，依照本法第三十七条的规定办理。").literalModel
    "进口无国标食品须经国务院卫生行政部门审查决定暂予适用标准；涉新食品原料、添加剂新品种或食品相关产品新品种的直接适用第37条审查许可程序；且均须由出入境检验检疫机构按要求检验并公开结果。"
    "涉三新进口直接复用 `art37NovelProductReviewModel.expected` 核查许可决定合规性。"
    (fun f =>
      let noStdOk := f.lacksChineseNationalStandard.not.or
        (f.submittedForeignOrIntlStdToNHC.and f.nhcDecidedTemporaryApplication)
      let novelOk := f.isNovelFoodOrNewAdditiveOrRelated.not.or
        (art37NovelProductReviewModel.expected f.art37ReviewFacts).decisionProcedureValid
      FactStatus.all
        [noStdOk, novelOk,
         (f.lacksChineseNationalStandard.or f.isNovelFoodOrNewAdditiveOrRelated).not.or
           f.ciqInspectedPerNHCAndPublishedResult])
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 93) "2"
        "出入境检验检疫机构按照国务院卫生行政部门的要求，对前款规定的食品、食品添加剂、食品相关产品进行检验。检验结果应当公开。")
        "第93条第2款规定按卫生部门要求检验并公开结果。",
       .related art37NovelProductReviewModel.reading.source
        "第93条第1款末句明文转致第37条办理三新进口。"])

theorem art93_no_national_std_import_iff (f : Art93NoNationalStdImportFacts) :
    (art93NoNationalStdImportModel.expected f = .established ↔
      (f.lacksChineseNationalStandard = .negated ∨
       (f.submittedForeignOrIntlStdToNHC = .established ∧
        f.nhcDecidedTemporaryApplication = .established)) ∧
      (f.isNovelFoodOrNewAdditiveOrRelated = .negated ∨
       (art37NovelProductReviewModel.expected f.art37ReviewFacts).decisionProcedureValid = .established) ∧
      ((f.lacksChineseNationalStandard = .negated ∧
        f.isNovelFoodOrNewAdditiveOrRelated = .negated) ∨
       f.ciqInspectedPerNHCAndPublishedResult = .established)) ∧
    (art93NoNationalStdImportModel.expected f = .negated ↔
      (f.lacksChineseNationalStandard = .established ∧
       (f.submittedForeignOrIntlStdToNHC = .negated ∨
        f.nhcDecidedTemporaryApplication = .negated)) ∨
      (f.isNovelFoodOrNewAdditiveOrRelated = .established ∧
       (art37NovelProductReviewModel.expected f.art37ReviewFacts).decisionProcedureValid = .negated) ∨
      ((f.lacksChineseNationalStandard = .established ∨
        f.isNovelFoodOrNewAdditiveOrRelated = .established) ∧
       f.ciqInspectedPerNHCAndPublishedResult = .negated)) := by
  rcases f with ⟨a, b, c, d, r37, e⟩
  simp [art93NoNationalStdImportModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_or_established_iff,
    fs_not_established_iff, fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第94条境外出口商保证、进口商审核与停进召回核查输入。 -/
@[legal_model] structure Art94ImporterAuditFacts where
  overseasMeetsChineseLawStdAndLabel : FactStatus
  importerEstablishedAuditSystem : FactStatus
  auditPassed : FactStatus
  discoveredSubstandardOrHealthHazard : FactStatus
  immediatelyStoppedImportAndRecalled : FactStatus
  deriving DecidableEq, Repr

/-- 第94条双输出：`(允许进口——审核不合格不得进口, 发现风险立即停进并依第63条召回合规)`。 -/
@[legal_model] structure Art94ImporterAuditResult where
  importPermitted : FactStatus
  hazardStopAndRecallValid : FactStatus
  deriving DecidableEq, Repr

/-- 第94条：境外保证合规并对标签说明书负责，进口商建立审核制度（审核不合格不得进口），发现不达标或有危害证据立即停止进口并依第63条召回。 -/
@[legal_model] def art94ImporterAuditModel :
    LegalModel (Art94ImporterAuditFacts → Art94ImporterAuditResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 94) "2"
    "进口商应当建立境外出口商、境外生产企业审核制度，重点审核前款规定的内容；审核不合格的，不得进口。").literalModel
    "境外出口商与生产企业保证合规且进口商审核合格方可进口，审核不合格严禁进口；发现不达标或有危害证据须立即停止进口并依法召回。"
    "审核准入与事后发现风险停进召回分项判定。"
    (fun f =>
      { importPermitted := FactStatus.all
          [f.overseasMeetsChineseLawStdAndLabel, f.importerEstablishedAuditSystem, f.auditPassed]
        hazardStopAndRecallValid :=
          f.discoveredSubstandardOrHealthHazard.not.or f.immediatelyStoppedImportAndRecalled })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 94) "1"
        "境外出口商、境外生产企业应当保证向我国出口的食品、食品添加剂、食品相关产品符合本法以及我国其他有关法律、行政法规的规定和食品安全国家标准的要求，并对标签、说明书的内容负责。")
        "第94条第1款规定境外出口商与生产企业合规及标签责任。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 94) "3"
        "发现进口食品不符合我国食品安全国家标准或者有证据证明可能危害人体健康的，进口商应当立即停止进口，并依照本法第六十三条的规定召回。")
        "第94条第3款规定发现风险立即停止进口并依第63条召回。"])

theorem art94_importer_audit_iff (f : Art94ImporterAuditFacts) :
    ((art94ImporterAuditModel.expected f).importPermitted = .established ↔
      f.overseasMeetsChineseLawStdAndLabel = .established ∧
      f.importerEstablishedAuditSystem = .established ∧
      f.auditPassed = .established) ∧
    ((art94ImporterAuditModel.expected f).importPermitted = .negated ↔
      f.overseasMeetsChineseLawStdAndLabel = .negated ∨
      f.importerEstablishedAuditSystem = .negated ∨
      f.auditPassed = .negated) ∧
    ((art94ImporterAuditModel.expected f).hazardStopAndRecallValid = .established ↔
      f.discoveredSubstandardOrHealthHazard = .negated ∨
      f.immediatelyStoppedImportAndRecalled = .established) ∧
    ((art94ImporterAuditModel.expected f).hazardStopAndRecallValid = .negated ↔
      f.discoveredSubstandardOrHealthHazard = .established ∧
      f.immediatelyStoppedImportAndRecalled = .negated) := by
  rcases f with ⟨a, b, c, d, e⟩
  simp [art94ImporterAuditModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_or_established_iff,
    fs_not_established_iff, fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第95条境内外进口食品严重风险双向预警通报核查输入。 -/
@[legal_model] structure Art95ImportEmergencyFacts where
  overseasIncidentAffectsChina : FactStatus
  seriousProblemInImportPort : FactStatus
  ciqTookControlAndNotifiedMinistries : FactStatus
  notifiedMinistriesRespondedTimely : FactStatus
  seriousProblemInDomesticImportedFood : FactStatus
  centralFoodSafetyNotifiedCiq : FactStatus
  ciqRespondedToDomesticNoticeTimely : FactStatus
  deriving DecidableEq, Repr

/-- 第95条双输出：`(口岸/境外事件出入境预警通报响应合规, 国内市场发现严重问题双向通报响应合规)`。 -/
@[legal_model] structure Art95ImportEmergencyResult where
  portAndOverseasResponseValid : FactStatus
  domesticMarketResponseValid : FactStatus
  deriving DecidableEq, Repr

/-- 第95条：境外事件影响境内或进口发现严重问题，出入境检验检疫部门及时预警控制并通报食安/卫生/农业部门；国内市场发现进口食品严重问题，国务院食安部门通报出入境部门并采取措施。 -/
@[legal_model] def art95ImportEmergencyModel :
    LegalModel (Art95ImportEmergencyFacts → Art95ImportEmergencyResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 95) "1"
    "境外发生的食品安全事件可能对我国境内造成影响，或者在进口食品、食品添加剂、食品相关产品中发现严重食品安全问题的，国家出入境检验检疫部门应当及时采取风险预警或者控制措施，并向国务院食品安全监督管理、卫生行政、农业行政部门通报。接到通报的部门应当及时采取相应措施。").literalModel
    "建立口岸向国内部委、国内市场向口岸出入境部门的双向严重风险通报与及时处置闭环。"
    "两款双向机制独立判定。"
    (fun f =>
      { portAndOverseasResponseValid :=
          (f.overseasIncidentAffectsChina.or f.seriousProblemInImportPort).not.or
            (f.ciqTookControlAndNotifiedMinistries.and f.notifiedMinistriesRespondedTimely)
        domesticMarketResponseValid :=
          f.seriousProblemInDomesticImportedFood.not.or
            (f.centralFoodSafetyNotifiedCiq.and f.ciqRespondedToDomesticNoticeTimely) })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 95) "2"
        "县级以上人民政府食品安全监督管理部门对国内市场上销售的进口食品、食品添加剂实施监督管理。发现存在严重食品安全问题的，国务院食品安全监督管理部门应当及时向国家出入境检验检疫部门通报。国家出入境检验检疫部门应当及时采取相应措施。")
        "第95条第2款规定国内市场发现严重问题向出入境部门通报与处置。"])

theorem art95_import_emergency_iff (f : Art95ImportEmergencyFacts) :
    ((art95ImportEmergencyModel.expected f).portAndOverseasResponseValid = .established ↔
      (f.overseasIncidentAffectsChina = .negated ∧ f.seriousProblemInImportPort = .negated) ∨
      (f.ciqTookControlAndNotifiedMinistries = .established ∧
       f.notifiedMinistriesRespondedTimely = .established)) ∧
    ((art95ImportEmergencyModel.expected f).portAndOverseasResponseValid = .negated ↔
      (f.overseasIncidentAffectsChina = .established ∨ f.seriousProblemInImportPort = .established) ∧
      (f.ciqTookControlAndNotifiedMinistries = .negated ∨
       f.notifiedMinistriesRespondedTimely = .negated)) ∧
    ((art95ImportEmergencyModel.expected f).domesticMarketResponseValid = .established ↔
      f.seriousProblemInDomesticImportedFood = .negated ∨
      (f.centralFoodSafetyNotifiedCiq = .established ∧
       f.ciqRespondedToDomesticNoticeTimely = .established)) ∧
    ((art95ImportEmergencyModel.expected f).domesticMarketResponseValid = .negated ↔
      f.seriousProblemInDomesticImportedFood = .established ∧
      (f.centralFoodSafetyNotifiedCiq = .negated ∨
       f.ciqRespondedToDomesticNoticeTimely = .negated)) := by
  rcases f with ⟨a, b, c, d, e, g, h⟩
  simp [art95ImportEmergencyModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_or_established_iff, fs_not_established_iff,
    fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第96条境外主体备案与注册及强制撤销核查输入。 -/
@[legal_model] structure Art96OverseasRegistrationFacts where
  isExporterAgentOrImporter : FactStatus
  filedWithNationalCiq : FactStatus
  isOverseasFoodProducer : FactStatus
  registeredWithNationalCiq : FactStatus
  providedFalseMaterials : FactStatus
  causedMajorAccidentByOwnFault : FactStatus
  ciqRevokedRegistrationAndAnnounced : FactStatus
  deriving DecidableEq, Repr

/-- 第96条三输出：`(出口商/代理商/进口商备案合规, 境外食品生产企业注册合规, 虚假材料或自身原因致重大事故强制撤销注册并公告合规)`。 -/
@[legal_model] structure Art96OverseasRegistrationResult where
  traderFilingValid : FactStatus
  producerRegistrationValid : FactStatus
  mandatoryRevocationValid : FactStatus
  deriving DecidableEq, Repr

/-- 第96条：境外出口商/代理商与进口商备案；境外食品生产企业注册；已注册企业提供虚假材料或自身原因致重大食品安全事故的，须撤销注册并公告。 -/
@[legal_model] def art96OverseasRegistrationModel :
    LegalModel (Art96OverseasRegistrationFacts → Art96OverseasRegistrationResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 96) "1"
    "向我国境内出口食品的境外出口商或者代理商、进口食品的进口商应当向国家出入境检验检疫部门备案。向我国境内出口食品的境外食品生产企业应当经国家出入境检验检疫部门注册。已经注册的境外食品生产企业提供虚假材料，或者因其自身的原因致使进口食品发生重大食品安全事故的，国家出入境检验检疫部门应当撤销注册并公告。").literalModel
    "贸易商（境外出口商/代理商、进口商）实行备案，境外食品生产企业实行注册；已注册境外生产企业提供虚假材料或因自身原因引发重大事故的，强制撤销注册并公告。"
    "清晰区分贸易商备案与生产企业注册，并锁死双项法定强制撤销触发。"
    (fun f =>
      let revokeTrigger := f.registeredWithNationalCiq.and
        (f.providedFalseMaterials.or f.causedMajorAccidentByOwnFault)
      { traderFilingValid := f.isExporterAgentOrImporter.not.or f.filedWithNationalCiq
        producerRegistrationValid := f.isOverseasFoodProducer.not.or f.registeredWithNationalCiq
        mandatoryRevocationValid := revokeTrigger.not.or f.ciqRevokedRegistrationAndAnnounced })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 96) "2"
        "国家出入境检验检疫部门应当定期公布已经备案的境外出口商、代理商、进口商和已经注册的境外食品生产企业名单。")
        "第96条第2款规定定期公布备案与注册名单。"])

theorem art96_overseas_registration_iff (f : Art96OverseasRegistrationFacts) :
    ((art96OverseasRegistrationModel.expected f).traderFilingValid = .established ↔
      f.isExporterAgentOrImporter = .negated ∨ f.filedWithNationalCiq = .established) ∧
    ((art96OverseasRegistrationModel.expected f).traderFilingValid = .negated ↔
      f.isExporterAgentOrImporter = .established ∧ f.filedWithNationalCiq = .negated) ∧
    ((art96OverseasRegistrationModel.expected f).producerRegistrationValid = .established ↔
      f.isOverseasFoodProducer = .negated ∨ f.registeredWithNationalCiq = .established) ∧
    ((art96OverseasRegistrationModel.expected f).producerRegistrationValid = .negated ↔
      f.isOverseasFoodProducer = .established ∧ f.registeredWithNationalCiq = .negated) ∧
    ((art96OverseasRegistrationModel.expected f).mandatoryRevocationValid = .established ↔
      (f.registeredWithNationalCiq = .negated ∨
       (f.providedFalseMaterials = .negated ∧ f.causedMajorAccidentByOwnFault = .negated)) ∨
      f.ciqRevokedRegistrationAndAnnounced = .established) ∧
    ((art96OverseasRegistrationModel.expected f).mandatoryRevocationValid = .negated ↔
      f.registeredWithNationalCiq = .established ∧
      (f.providedFalseMaterials = .established ∨ f.causedMajorAccidentByOwnFault = .established) ∧
      f.ciqRevokedRegistrationAndAnnounced = .negated) := by
  rcases f with ⟨a, b, c, d, e, g, h⟩
  simp [art96OverseasRegistrationModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_or_established_iff, fs_not_established_iff,
    fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff, and_assoc, or_assoc]

/-- 第97条进口预包装食品和添加剂强制中文标签与说明书核查输入。 -/
@[legal_model] structure Art97ImportChineseLabelFacts where
  hasChineseLabel : FactStatus
  manualRequiredByLaw : FactStatus
  hasChineseManual : FactStatus
  meetsChineseLawAndNationalStd : FactStatus
  statesOriginAndDomesticAgentInfo : FactStatus
  deriving DecidableEq, Repr

/-- 第97条：进口预包装食品和添加剂须有中文标签（依法须有说明书的还须有中文说明书）、符合我国法律法规国标并载明原产地与境内代理商名称地址联系方式，否则不得进口。 -/
@[legal_model] def art97ImportChineseLabelModel :
    LegalModel (Art97ImportChineseLabelFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 97) "1"
    "进口的预包装食品、食品添加剂应当有中文标签；依法应当有说明书的，还应当有中文说明书。标签、说明书应当符合本法以及我国其他有关法律、行政法规的规定和食品安全国家标准的要求，并载明食品的原产地以及境内代理商的名称、地址、联系方式。预包装食品没有中文标签、中文说明书或者标签、说明书不符合本条规定的，不得进口。").literalModel
    "进口预包装食品和食品添加剂须有中文标签（依法须配说明书的须有中文说明书）、符合我国法律和国标并载明原产地及境内代理商信息，缺任一即禁止进口。"
    "无需说明书品类免除中文说明书要件，其余四项均强制。"
    (fun f => FactStatus.all
      [f.hasChineseLabel, f.manualRequiredByLaw.not.or f.hasChineseManual,
       f.meetsChineseLawAndNationalStd, f.statesOriginAndDomesticAgentInfo])

theorem art97_import_chinese_label_iff (f : Art97ImportChineseLabelFacts) :
    (art97ImportChineseLabelModel.expected f = .established ↔
      f.hasChineseLabel = .established ∧
      (f.manualRequiredByLaw = .negated ∨ f.hasChineseManual = .established) ∧
      f.meetsChineseLawAndNationalStd = .established ∧
      f.statesOriginAndDomesticAgentInfo = .established) ∧
    (art97ImportChineseLabelModel.expected f = .negated ↔
      f.hasChineseLabel = .negated ∨
      (f.manualRequiredByLaw = .established ∧ f.hasChineseManual = .negated) ∨
      f.meetsChineseLawAndNationalStd = .negated ∨
      f.statesOriginAndDomesticAgentInfo = .negated) := by
  rcases f with ⟨a, b, c, d, e⟩
  simp [art97ImportChineseLabelModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_or_established_iff,
    fs_not_established_iff, fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第98条进口商进口与销售记录制度核查输入（直接衔接第50条第2款保存期）。 -/
@[legal_model] structure Art98ImporterRecordsFacts where
  recordedAllRequiredImportSalesFields : FactStatus
  savedRelatedVouchers : FactStatus
  retention : Art50RetentionFacts
  deriving DecidableEq, Repr

/-- 第98条：进口商建立食品、食品添加剂进口和销售记录制度并保存凭证，保存期限符合第50条第2款规定。 -/
@[legal_model] def art98ImporterRecordsModel : LegalModel (Art98ImporterRecordsFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 98) "1"
    "进口商应当建立食品、食品添加剂进口和销售记录制度，如实记录食品、食品添加剂的名称、规格、数量、生产日期、生产或者进口批号、保质期、境外出口商和购货者名称、地址及联系方式、交货日期等内容，并保存相关凭证。记录和凭证保存期限应当符合本法第五十条第二款的规定。").literalModel
    "进口商须如实记录进口和销售全要素信息、保存凭证，并直接遵守第50条第2款保质期满后6个自然月/无明确保质期2个自然年保存期。"
    "保存期直接复用 `art50RetentionCompliant`。"
    (fun f => FactStatus.all
      [f.recordedAllRequiredImportSalesFields, f.savedRelatedVouchers,
       art50RetentionCompliant f.retention])
    (supporting :=
      [.related art50IncomingCheckModel.reading.source "第98条明文转致第50条第2款保存期限。"])

theorem art98_importer_records_iff (f : Art98ImporterRecordsFacts) :
    (art98ImporterRecordsModel.expected f = .established ↔
      f.recordedAllRequiredImportSalesFields = .established ∧
      f.savedRelatedVouchers = .established ∧
      art50RetentionCompliant f.retention = .established) ∧
    (art98ImporterRecordsModel.expected f = .negated ↔
      f.recordedAllRequiredImportSalesFields = .negated ∨
      f.savedRelatedVouchers = .negated ∨
      art50RetentionCompliant f.retention = .negated) := by
  rcases f with ⟨a, b, r⟩
  simp [art98ImporterRecordsModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_and_negated_iff]

/-- 第99条出口食品合规与备案核查输入。 -/
@[legal_model] structure Art99ExportFoodFacts where
  meetsImportingCountryStandard : FactStatus
  meetsContractRequirements : FactStatus
  producerAndRawMaterialFarmFiledWithCiq : FactStatus
  deriving DecidableEq, Repr

/-- 第99条：出口食品生产企业保证出口食品符合进口国（地区）标准或者合同要求，且企业及原料种养殖场向出入境检验检疫部门备案。 -/
@[legal_model] def art99ExportFoodModel : LegalModel (Art99ExportFoodFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 99) "1"
    "出口食品生产企业应当保证其出口食品符合进口国（地区）的标准或者合同要求。").literalModel
    "出口食品须符合进口国（地区）标准或合同要求（二者择一），且出口食品生产企业和出口食品原料种植、养殖场须向国家出入境检验检疫部门备案。"
    "第1款采用标准或合同要求析取条件，第2款叠加出入境备案义务。"
    (fun f => (f.meetsImportingCountryStandard.or f.meetsContractRequirements).and
      f.producerAndRawMaterialFarmFiledWithCiq)
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 99) "2"
        "出口食品生产企业和出口食品原料种植、养殖场应当向国家出入境检验检疫部门备案。")
        "第99条第2款规定出口食品生产企业与原料种养殖场备案。"])

theorem art99_export_food_iff (f : Art99ExportFoodFacts) :
    (art99ExportFoodModel.expected f = .established ↔
      (f.meetsImportingCountryStandard = .established ∨ f.meetsContractRequirements = .established) ∧
      f.producerAndRawMaterialFarmFiledWithCiq = .established) ∧
    (art99ExportFoodModel.expected f = .negated ↔
      (f.meetsImportingCountryStandard = .negated ∧ f.meetsContractRequirements = .negated) ∨
      f.producerAndRawMaterialFarmFiledWithCiq = .negated) := by
  rcases f with ⟨a, b, c⟩
  simp [art99ExportFoodModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_or_established_iff, fs_and_negated_iff,
    FactStatus.or_eq_negated_iff]

/-- 第100条进出口食品安全信息汇总通报与信用管理核查输入。 -/
@[legal_model] structure Art100ImportExportInfoCreditFacts where
  collectedAndNotifiedFourInfoSources : FactStatus
  establishedAndPublishedCreditRecords : FactStatus
  entityHasAdverseCreditRecord : FactStatus
  tightenedInspectionAndQuarantine : FactStatus
  deriving DecidableEq, Repr

/-- 第100条：收集汇总四类进出口食品安全信息并及时通报；实施信用管理并公布信用记录；对有不良记录者加强检验检疫。 -/
@[legal_model] def art100ImportExportInfoCreditModel :
    LegalModel (Art100ImportExportInfoCreditFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 100) "2"
    "国家出入境检验检疫部门应当对进出口食品的进口商、出口商和出口食品生产企业实施信用管理，建立信用记录，并依法向社会公布。对有不良记录的进口商、出口商和出口食品生产企业，应当加强对其进出口食品的检验检疫。").literalModel
    "国家出入境检验检疫部门须收集汇总四类信息并及时通报、建立公布进出口主体信用记录，并对存在不良记录的主体强制加强检验检疫。"
    "无不良信用记录时不触发加强检疫强制义务。"
    (fun f => FactStatus.all
      [f.collectedAndNotifiedFourInfoSources, f.establishedAndPublishedCreditRecords,
       f.entityHasAdverseCreditRecord.not.or f.tightenedInspectionAndQuarantine])
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 100) "1"
        "国家出入境检验检疫部门应当收集、汇总下列进出口食品安全信息，并及时通报相关部门、机构和企业：\n\n（一）出入境检验检疫机构对进出口食品实施检验检疫发现的食品安全信息；\n\n（二）食品行业协会和消费者协会等组织、消费者反映的进口食品安全信息；\n\n（三）国际组织、境外政府机构发布的风险预警信息及其他食品安全信息，以及境外食品行业协会等组织、消费者反映的食品安全信息；\n\n（四）其他食品安全信息。")
        "第100条第1款列举四类进出口食品安全信息收集汇总与通报。"])

theorem art100_import_export_info_credit_iff (f : Art100ImportExportInfoCreditFacts) :
    (art100ImportExportInfoCreditModel.expected f = .established ↔
      f.collectedAndNotifiedFourInfoSources = .established ∧
      f.establishedAndPublishedCreditRecords = .established ∧
      (f.entityHasAdverseCreditRecord = .negated ∨
       f.tightenedInspectionAndQuarantine = .established)) ∧
    (art100ImportExportInfoCreditModel.expected f = .negated ↔
      f.collectedAndNotifiedFourInfoSources = .negated ∨
      f.establishedAndPublishedCreditRecords = .negated ∨
      (f.entityHasAdverseCreditRecord = .established ∧
       f.tightenedInspectionAndQuarantine = .negated)) := by
  rcases f with ⟨a, b, c, d⟩
  simp [art100ImportExportInfoCreditModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_or_established_iff,
    fs_not_established_iff, fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第101条出口国食品安全管理体系评估审查核查输入。 -/
@[legal_model] structure Art101ForeignSystemEvalFacts where
  conductedForeignSystemAssessment : FactStatus
  determinedQuarantineRequirementsPerEval : FactStatus
  deriving DecidableEq, Repr

/-- 第101条：国家出入境检验检疫部门可对出口国（地区）食品安全管理体系和状况评估审查，并据此确定相应检验检疫要求。 -/
@[legal_model] def art101ForeignSystemEvalModel :
    LegalModel (Art101ForeignSystemEvalFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 101) "1"
    "国家出入境检验检疫部门可以对向我国境内出口食品的国家（地区）的食品安全管理体系和食品安全状况进行评估和审查，并根据评估和审查结果，确定相应检验检疫要求。").literalModel
    "开展对向我国出口食品国家（地区）体系评估审查后，须依据评估审查结果确定相应检验检疫要求。"
    "评估审查属授权性权能，未开展评估时不触发依评估定标义务。"
    (fun f => f.conductedForeignSystemAssessment.not.or f.determinedQuarantineRequirementsPerEval)

theorem art101_foreign_system_eval_iff (f : Art101ForeignSystemEvalFacts) :
    (art101ForeignSystemEvalModel.expected f = .established ↔
      f.conductedForeignSystemAssessment = .negated ∨
      f.determinedQuarantineRequirementsPerEval = .established) ∧
    (art101ForeignSystemEvalModel.expected f = .negated ↔
      f.conductedForeignSystemAssessment = .established ∧
      f.determinedQuarantineRequirementsPerEval = .negated) := by
  rcases f with ⟨a, b⟩
  simp [art101ForeignSystemEvalModel, LawSource.SourceText.literalModel, LegalModel.literal,
    fs_or_established_iff, fs_not_established_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

end CnLaw.Semantics.Administrative.FoodSafety.InspectionImportExport
