import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Ecology.EcologyCodeBook1.Common

/-!
# 《中华人民共和国生态环境法典》第一编总则：标准和监测（第68至81条）

- **正式法名**：《中华人民共和国生态环境法典》（全国目录 `cn_07_001`）
- **版本与施行**：2026年3月12日通过，2026年8月15日施行；逐字核对固定镜像
  `lexifina/china-law@8cfb75cfc5/法律/生态环境法典`（第68至81条）。
- **已建模条款**：第四章全部14条（第68至81条），涵盖标准体系协调、
  **第69条国家与省级地方生态环境质量标准制定权边界（未作规定项目可定 vs 已作规定项目仅可严于国家标准之精确数值比较及备案义务）**、
  国务院有关部门分领域标准制定、标准宗旨与科学合理原则、专家审查与多方征求意见、
  标准全文网站免费公开、定期评估与修订废止、生态环境基准研究与制定、
  国家生态环境监测网络与部门分工、监测站点与设备合规及不合格设备绝对禁止、
  监测数据质量管理与真实准确完整三项责任、监测机构资质与备案、
  监测数据弄虚作假与破坏干扰监测设施双重禁止（含六类弄虚作假手段枚举）、
  省级以上政府生态环境状况调查评价与承载能力监测预警机制。
-/

namespace CnLaw.Semantics.Ecology.EcologyCodeBook1.StandardsAndMonitoring

open CnLaw CnLaw.Organization CnLaw.LegalModel
open CnLaw.Semantics.Ecology.EcologyCodeBook1

/-- 第68条：生态环境领域标准体系衔接与支撑要件。 -/
@[legal_model] structure Art68Facts where
  standardsCoordinated : FactStatus
  supportsEcoProtection : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art68StandardSystem : LegalModel (Art68Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 68) "1"
      "国家推进生态环境领域标准体系建设，加强标准之间的衔接协调，发挥标准对生态环境保护的支撑作用。")
    "生态环境标准体系建设要求标准间衔接协调并发挥生态环境保护支撑作用。"
    "具体强制性/推荐性标准效力由标准化法与相关条款规范。"
    (fun f => f.standardsCoordinated.and f.supportsEcoProtection)
    (externalFacts := ["标准体系衔接协调与保护支撑落实事实"])

theorem art68_standard_system_full_spec (f : Art68Facts) :
    (art68StandardSystem.expected f = .established ↔
      f.standardsCoordinated = .established ∧ f.supportsEcoProtection = .established) ∧
    (art68StandardSystem.expected f = .negated ↔
      f.standardsCoordinated = .negated ∨ f.supportsEcoProtection = .negated) := by
  simp [art68StandardSystem, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第69条：省级地方生态环境质量标准制定权限、严格性数值门槛与备案要件。
其中 `localMaxLimit` 与 `nationalMaxLimit` 采用同一计量单位下的精确整数上限（值越小越严格）。 -/
@[legal_model] structure Art69Facts where
  isProvincialGov : FactStatus
  itemRegulatedByNationalStandard : FactStatus
  localMaxLimit : Option Nat
  nationalMaxLimit : Option Nat
  filedWithStateCouncilEcoDept : FactStatus
  deriving DecidableEq, Repr

/-- 第69条双输出：`(省级地方标准实体权限合法, 含备案程序之整体合法性)`。 -/
@[legal_model] structure Art69Outcome where
  substantiveAuthorityValid : FactStatus
  fullyCompliantWithFiling : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art69LocalQualityStandard : LegalModel (Art69Facts → Art69Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 69) "2"
      "省、自治区、直辖市人民政府对国家生态环境质量标准中未作规定的项目，可以制定地方生态环境质量标准；对国家生态环境质量标准中已作规定的项目，可以制定严于国家生态环境质量标准的地方生态环境质量标准。地方生态环境质量标准应当报国务院生态环境主管部门备案。")
    "省级政府对国家未规定项目可制定地方标准；对国家已规定项目仅可制定严格更严（`localMaxLimit < nationalMaxLimit`）的地方标准，等同或宽松均不合法；且两类地方标准均须报国务院生态环境主管部门备案。"
    "此处对上限型指标以整数严格小于表示“严于”；下限型指标可经取反或对偶尺度转换，缺限值时保持 `.undetermined`。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 69) "1" "国务院生态环境主管部门制定国家生态环境质量标准。") "第69条第1款国家生态环境质量标准制定权。"
    ])
    (fun f =>
      let stricter := strictlyTighterStatus f.localMaxLimit f.nationalMaxLimit
      let auth := f.isProvincialGov.and
        (f.itemRegulatedByNationalStandard.not.or stricter)
      ⟨auth, auth.and f.filedWithStateCouncilEcoDept⟩)
    (externalFacts := ["制定主体是否为省级政府", "该项目是否已有国家质量标准", "同尺度限值数值", "是否报国务院生态环境主管部门备案"])

theorem art69_local_quality_standard_full_spec (f : Art69Facts) :
    ((art69LocalQualityStandard.expected f).substantiveAuthorityValid = .established ↔
      f.isProvincialGov = .established ∧
      (f.itemRegulatedByNationalStandard = .negated ∨
       ∃ lv nv, f.localMaxLimit = some lv ∧ f.nationalMaxLimit = some nv ∧ lv < nv)) ∧
    ((art69LocalQualityStandard.expected f).substantiveAuthorityValid = .negated ↔
      f.isProvincialGov = .negated ∨
      (f.itemRegulatedByNationalStandard = .established ∧
       ∃ lv nv, f.localMaxLimit = some lv ∧ f.nationalMaxLimit = some nv ∧ nv ≤ lv)) ∧
    ((art69LocalQualityStandard.expected f).fullyCompliantWithFiling = .established ↔
      f.isProvincialGov = .established ∧
      (f.itemRegulatedByNationalStandard = .negated ∨
       ∃ lv nv, f.localMaxLimit = some lv ∧ f.nationalMaxLimit = some nv ∧ lv < nv) ∧
      f.filedWithStateCouncilEcoDept = .established) ∧
    ((art69LocalQualityStandard.expected f).fullyCompliantWithFiling = .negated ↔
      f.isProvincialGov = .negated ∨
      (f.itemRegulatedByNationalStandard = .established ∧
       ∃ lv nv, f.localMaxLimit = some lv ∧ f.nationalMaxLimit = some nv ∧ nv ≤ lv) ∨
      f.filedWithStateCouncilEcoDept = .negated) := by
  simp [art69LocalQualityStandard, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff,
    strictlyTighterStatus_est, strictlyTighterStatus_neg, and_assoc, or_assoc]

theorem art69_strictness_boundary_witnesses :
    (art69LocalQualityStandard.expected ⟨.established, .established, some 40, some 50, .established⟩) =
      ⟨.established, .established⟩ ∧
    (art69LocalQualityStandard.expected ⟨.established, .established, some 50, some 50, .established⟩) =
      ⟨.negated, .negated⟩ ∧
    (art69LocalQualityStandard.expected ⟨.established, .established, some 60, some 50, .established⟩) =
      ⟨.negated, .negated⟩ ∧
    (art69LocalQualityStandard.expected ⟨.established, .established, none, some 50, .established⟩) =
      ⟨.undetermined, .undetermined⟩ := by
  decide

/-- 第70条：国务院有关部门分领域标准制定权限要件。 -/
@[legal_model] structure Art70Facts where
  isEnumeratedStateCouncilDept : FactStatus
  withinStatutoryDuties : FactStatus
  relatesToPollutionEcoOrLowCarbon : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art70SectoralStandards : LegalModel (Art70Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 70) "1"
      "国务院生态环境、发展改革、工业和信息化、自然资源、住房城乡建设、交通运输、水行政、农业农村、林业草原、标准化等有关部门，在各自职责范围内依法制定有关污染防治、生态保护、绿色低碳发展等方面的标准。")
    "国务院有关部门仅在各自职责范围内依法制定污染防治、生态保护或绿色低碳发展等方面的标准。"
    "越出部门职责范围的制定行为不受本条授权。"
    (fun f => fsAnd3 f.isEnumeratedStateCouncilDept f.withinStatutoryDuties
      f.relatesToPollutionEcoOrLowCarbon)
    (externalFacts := ["是否为国务院有关部门、是否在职责范围内及标准主题归属"])

theorem art70_sectoral_standards_full_spec (f : Art70Facts) :
    (art70SectoralStandards.expected f = .established ↔
      f.isEnumeratedStateCouncilDept = .established ∧
      f.withinStatutoryDuties = .established ∧
      f.relatesToPollutionEcoOrLowCarbon = .established) ∧
    (art70SectoralStandards.expected f = .negated ↔
      f.isEnumeratedStateCouncilDept = .negated ∨
      f.withinStatutoryDuties = .negated ∨
      f.relatesToPollutionEcoOrLowCarbon = .negated) := by
  simp [art70SectoralStandards, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-- 第71条：制定生态环境领域标准的宗旨与适应性要件。 -/
@[legal_model] structure Art71Facts where
  aimsAtPublicHealthAndEcoProtection : FactStatus
  fitsEconSocialDevelopment : FactStatus
  scientificAndRational : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art71StandardPrinciples : LegalModel (Art71Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 71) "1" "制定生态环境领域的标准，应当以保障公众健康、保护生态环境为宗旨，与经济社会发展相适应，做到科学合理。")
    "制定生态环境领域标准须兼顾保障公众健康与保护生态环境宗旨、适应经济社会发展以及科学合理三要件。"
    "属标准实质性制定原则。"
    (fun f => fsAnd3 f.aimsAtPublicHealthAndEcoProtection f.fitsEconSocialDevelopment
      f.scientificAndRational)
    (externalFacts := ["标准是否以公众健康与生态保护为宗旨、适应经济社会发展且科学合理"])

theorem art71_standard_principles_full_spec (f : Art71Facts) :
    (art71StandardPrinciples.expected f = .established ↔
      f.aimsAtPublicHealthAndEcoProtection = .established ∧
      f.fitsEconSocialDevelopment = .established ∧
      f.scientificAndRational = .established) ∧
    (art71StandardPrinciples.expected f = .negated ↔
      f.aimsAtPublicHealthAndEcoProtection = .negated ∨
      f.fitsEconSocialDevelopment = .negated ∨
      f.scientificAndRational = .negated) := by
  simp [art71StandardPrinciples, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-- 第72条：制定标准之专家审查论证与多方征求意见程序要件。 -/
@[legal_model] structure Art72Facts where
  expertReviewAndDemonstrationHeld : FactStatus
  solicitedDeptsAssociationsEnterprisesPublic : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art72StandardProcedure : LegalModel (Art72Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 72) "1"
      "制定生态环境领域的标准，应当组织专家进行审查和论证，并征求有关部门、行业协会、企业事业单位和公众等方面的意见，提高标准的科学性。")
    "制定生态环境标准须同时完成专家审查论证与向有关部门、行业协会、企业事业单位及公众征求意见两项法定程序。"
    "与第143条公众参与条款互相呼应。"
    (fun f => f.expertReviewAndDemonstrationHeld.and f.solicitedDeptsAssociationsEnterprisesPublic)
    (externalFacts := ["是否组织专家审查论证并征求有关部门、行业协会、企业事业单位及公众意见"])

theorem art72_standard_procedure_full_spec (f : Art72Facts) :
    (art72StandardProcedure.expected f = .established ↔
      f.expertReviewAndDemonstrationHeld = .established ∧
      f.solicitedDeptsAssociationsEnterprisesPublic = .established) ∧
    (art72StandardProcedure.expected f = .negated ↔
      f.expertReviewAndDemonstrationHeld = .negated ∨
      f.solicitedDeptsAssociationsEnterprisesPublic = .negated) := by
  simp [art72StandardProcedure, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第73条：标准全文网站及时公布与免费查阅下载要件。 -/
@[legal_model] structure Art73Facts where
  publishedFullTextOnWebsiteTimely : FactStatus
  freeToView : FactStatus
  freeToDownload : FactStatus
  deriving DecidableEq, Repr

/-- 第73条双输出：`(及时全文上网公布, 免费查阅下载合规)`。 -/
@[legal_model] structure Art73Outcome where
  publishedFullTextTimely : FactStatus
  freeAccessMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art73StandardFreePublication : LegalModel (Art73Facts → Art73Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 73) "1" "生态环境领域标准的制定机关，应当在其网站上及时公布标准全文，供公众免费查阅、下载。")
    "标准制定机关不仅须及时在其网站公布标准全文，且须同时提供免费查阅与免费下载（仅免费在线预览而收费下载不符合本条）。"
    "仅刻画官方公开义务，不涉第三方出版物版权。"
    (fun f => ⟨f.publishedFullTextOnWebsiteTimely,
      fsAnd3 f.publishedFullTextOnWebsiteTimely f.freeToView f.freeToDownload⟩)
    (externalFacts := ["是否在制定机关网站及时公布全文", "是否同时允许公众免费查阅与免费下载"])

theorem art73_standard_free_publication_full_spec (f : Art73Facts) :
    ((art73StandardFreePublication.expected f).publishedFullTextTimely = .established ↔
      f.publishedFullTextOnWebsiteTimely = .established) ∧
    ((art73StandardFreePublication.expected f).publishedFullTextTimely = .negated ↔
      f.publishedFullTextOnWebsiteTimely = .negated) ∧
    ((art73StandardFreePublication.expected f).freeAccessMet = .established ↔
      f.publishedFullTextOnWebsiteTimely = .established ∧
      f.freeToView = .established ∧ f.freeToDownload = .established) ∧
    ((art73StandardFreePublication.expected f).freeAccessMet = .negated ↔
      f.publishedFullTextOnWebsiteTimely = .negated ∨
      f.freeToView = .negated ∨ f.freeToDownload = .negated) := by
  simp [art73StandardFreePublication, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-- 第74条：标准执行情况定期评估与适时修订废止要件。 -/
@[legal_model] structure Art74Facts where
  periodicEvaluationConducted : FactStatus
  evalShowsRevisionOrRepealNeeded : FactStatus
  timelyRevisedOrRepealed : FactStatus
  deriving DecidableEq, Repr

/-- 第74条双输出：`(定期评估履行, 评估触发后适时修订或废止合规)`。 -/
@[legal_model] structure Art74Outcome where
  periodicEvalMet : FactStatus
  revisionOrRepealMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art74StandardLifecycle : LegalModel (Art74Facts → Art74Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 74) "1" "生态环境领域标准的执行情况应当定期进行评估，根据评估结果对标准适时进行修订、废止。")
    "标准执行情况须定期评估；评估结论显示需修订或废止的，应当适时修订或废止。"
    "原文未固定统一评估年限周期，具体周期依国务院及标准化部门规范。"
    (fun f => ⟨f.periodicEvaluationConducted,
      f.evalShowsRevisionOrRepealNeeded.not.or f.timelyRevisedOrRepealed⟩)
    (externalFacts := ["是否定期评估", "评估结果是否表明需要修订或废止", "是否适时修订或废止"])

theorem art74_standard_lifecycle_full_spec (f : Art74Facts) :
    ((art74StandardLifecycle.expected f).periodicEvalMet = .established ↔
      f.periodicEvaluationConducted = .established) ∧
    ((art74StandardLifecycle.expected f).periodicEvalMet = .negated ↔
      f.periodicEvaluationConducted = .negated) ∧
    ((art74StandardLifecycle.expected f).revisionOrRepealMet = .established ↔
      f.evalShowsRevisionOrRepealNeeded = .negated ∨ f.timelyRevisedOrRepealed = .established) ∧
    ((art74StandardLifecycle.expected f).revisionOrRepealMet = .negated ↔
      f.evalShowsRevisionOrRepealNeeded = .established ∧ f.timelyRevisedOrRepealed = .negated) := by
  simp [art74StandardLifecycle, LegalModel.literal, fs_or_eq_established_iff,
    fs_or_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第75条：生态环境基准研究支持与国务院生态环境主管部门制定权要件。 -/
@[legal_model] structure Art75Facts where
  isStateCouncilEcoDept : FactStatus
  neededForHealthAndEcoProtection : FactStatus
  criteriaFormulated : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art75EcoCriteria : LegalModel (Art75Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 75) "2" "国务院生态环境主管部门根据保障公众健康、保护生态环境的需要，制定生态环境基准。")
    "生态环境基准由国务院生态环境主管部门依据保障公众健康和保护生态环境的需要专属制定。"
    "基准属科学依据，区别于第69条强制执行的生态环境质量标准。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 75) "1" "国家鼓励、支持开展生态环境基准研究。") "第75条第1款基准研究支持。"
    ])
    (fun f => fsAnd3 f.isStateCouncilEcoDept f.neededForHealthAndEcoProtection f.criteriaFormulated)
    (externalFacts := ["制定主体是否为国务院生态环境主管部门", "是否基于公众健康与生态保护需要制定"])

theorem art75_eco_criteria_full_spec (f : Art75Facts) :
    (art75EcoCriteria.expected f = .established ↔
      f.isStateCouncilEcoDept = .established ∧
      f.neededForHealthAndEcoProtection = .established ∧
      f.criteriaFormulated = .established) ∧
    (art75EcoCriteria.expected f = .negated ↔
      f.isStateCouncilEcoDept = .negated ∨
      f.neededForHealthAndEcoProtection = .negated ∨
      f.criteriaFormulated = .negated) := by
  simp [art75EcoCriteria, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-- 第76条：国家生态环境监测网络、统一站点规划与部门分责监测要件。 -/
@[legal_model] structure Art76Facts where
  normsAndNetworkAndUnifiedSitePlanInPlace : FactStatus
  dataSharingMechanismActive : FactStatus
  sectoralDeptMonitorsWithinDuties : FactStatus
  deriving DecidableEq, Repr

/-- 第76条双输出：`(国家监测规范网络与共享机制完备, 有关部门职责内监测合规)`。 -/
@[legal_model] structure Art76Outcome where
  nationalNetworkAndSharingMet : FactStatus
  sectoralMonitoringMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art76MonitoringSystem : LegalModel (Art76Facts → Art76Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 76) "2"
      "国务院生态环境主管部门会同有关部门制定生态环境监测规范，构建陆海统筹、天地一体、上下协同、信息共享的生态环境监测网络，统一规划国家生态环境质量监测站点的设置，推进综合监测、协同监测和常态化监测，建立健全监测数据共享机制，加强对生态环境监测的管理。")
    "第76条第2款要求国务院生态环境主管部门会同有关部门构建监测规范、网络、统一站点规划与数据共享机制；第3款明确生态环境、自然资源、气象、疾控等部门在各自职责范围内开展监测。"
    "国家站点设置由国务院生态环境主管部门统一规划。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 76) "1" "国家建立健全生态环境监测制度。") "第76条第1款监测制度总则。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 76) "3" "生态环境、自然资源、住房城乡建设、交通运输、水行政、农业农村、气象、林业草原、疾病预防控制等有关部门，在各自职责范围内做好生态环境监测相关工作。") "第76条第3款部门监测分工。"
    ])
    (fun f => ⟨f.normsAndNetworkAndUnifiedSitePlanInPlace.and f.dataSharingMechanismActive,
      f.sectoralDeptMonitorsWithinDuties⟩)
    (externalFacts := ["国家监测规范、站点统一规划及数据共享机制建设情况", "有关部门职责内监测情况"])

theorem art76_monitoring_system_full_spec (f : Art76Facts) :
    ((art76MonitoringSystem.expected f).nationalNetworkAndSharingMet = .established ↔
      f.normsAndNetworkAndUnifiedSitePlanInPlace = .established ∧
      f.dataSharingMechanismActive = .established) ∧
    ((art76MonitoringSystem.expected f).nationalNetworkAndSharingMet = .negated ↔
      f.normsAndNetworkAndUnifiedSitePlanInPlace = .negated ∨
      f.dataSharingMechanismActive = .negated) ∧
    ((art76MonitoringSystem.expected f).sectoralMonitoringMet = .established ↔
      f.sectoralDeptMonitorsWithinDuties = .established) ∧
    ((art76MonitoringSystem.expected f).sectoralMonitoringMet = .negated ↔
      f.sectoralDeptMonitorsWithinDuties = .negated) := by
  simp [art76MonitoringSystem, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第77条：监测站点合规、监测设备合规与不合格设备生产进口销售使用禁令要件。 -/
@[legal_model] structure Art77Facts where
  siteCompliesWithLawAndNorms : FactStatus
  equipmentMeetsLawRegAndNationalStd : FactStatus
  followsMonitoringNorms : FactStatus
  producesImportsSellsOrUsesEquipment : FactStatus
  deriving DecidableEq, Repr

/-- 第77条双输出：`(监测站点与监测作业合规, 触发第3款不合格设备生产进口销售使用禁令)`。 -/
@[legal_model] structure Art77Outcome where
  monitoringActivityCompliant : FactStatus
  prohibitedNonCompliantEquipmentAct : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art77MonitoringSitesAndEquipment : LegalModel (Art77Facts → Art77Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 77) "3" "禁止生产、进口、销售或者使用不符合法律、行政法规规定和国家标准的监测设施、设备。")
    "第77条第1、2款要求监测站点设置、设备及作业均符合法律法规、国家标准和监测规范；第3款绝对禁止生产、进口、销售或者使用不符合规定的监测设施设备。"
    "设备符合性未查明时，合规性与禁令触发均保持 `.undetermined`。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 77) "1" "各类生态环境监测站点的设置应当符合法律法规规定和有关监测规范的要求。") "第77条第1款站点设置合规。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 77) "2" "生态环境监测应当使用符合法律、行政法规规定和国家标准的监测设施、设备，遵守有关监测规范。") "第77条第2款监测设备与规范遵守。"
    ])
    (fun f =>
      ⟨fsAnd3 f.siteCompliesWithLawAndNorms f.equipmentMeetsLawRegAndNationalStd f.followsMonitoringNorms,
       f.producesImportsSellsOrUsesEquipment.and f.equipmentMeetsLawRegAndNationalStd.not⟩)
    (externalFacts := ["站点合规性、设备是否符合法律法规与国家标准、作业规范性以及是否实施生产进口销售使用行为"])

theorem art77_sites_equipment_full_spec (f : Art77Facts) :
    ((art77MonitoringSitesAndEquipment.expected f).monitoringActivityCompliant = .established ↔
      f.siteCompliesWithLawAndNorms = .established ∧
      f.equipmentMeetsLawRegAndNationalStd = .established ∧
      f.followsMonitoringNorms = .established) ∧
    ((art77MonitoringSitesAndEquipment.expected f).monitoringActivityCompliant = .negated ↔
      f.siteCompliesWithLawAndNorms = .negated ∨
      f.equipmentMeetsLawRegAndNationalStd = .negated ∨
      f.followsMonitoringNorms = .negated) ∧
    ((art77MonitoringSitesAndEquipment.expected f).prohibitedNonCompliantEquipmentAct = .established ↔
      f.producesImportsSellsOrUsesEquipment = .established ∧
      f.equipmentMeetsLawRegAndNationalStd = .negated) ∧
    ((art77MonitoringSitesAndEquipment.expected f).prohibitedNonCompliantEquipmentAct = .negated ↔
      f.producesImportsSellsOrUsesEquipment = .negated ∨
      f.equipmentMeetsLawRegAndNationalStd = .established) := by
  simp [art77MonitoringSitesAndEquipment, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    fs_and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第78条：监测数据质量管理制度与真实性、准确性、完整性三项法定责任要件。 -/
@[legal_model] structure Art78Facts where
  isMonitoringAgencyOrStatutoryObligor : FactStatus
  qualityManagementSystemInPlace : FactStatus
  dataAuthentic : FactStatus
  dataAccurate : FactStatus
  dataComplete : FactStatus
  deriving DecidableEq, Repr

/-- 第78条双输出：`(第1款质量管理制度义务履行, 第2款机构及负责人数据三性责任达标)`。 -/
@[legal_model] structure Art78Outcome where
  qualitySystemMet : FactStatus
  dataIntegrityMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art78DataQualityResponsibility : LegalModel (Art78Facts → Art78Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 78) "2" "前款规定的监测机构和企业事业单位及其负责人应当对监测数据的真实性、准确性和完整性负责。")
    "生态环境监测机构、排污许可管理企业及其他负有法定监测义务的企业事业单位须建立质量管理制度，且单位及其负责人须共同确保监测数据真实、准确、完整。"
    "三性缺任一项即不达标，且责任同时及于单位及其负责人。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 78) "1" "生态环境监测机构、实行排污许可管理和其他负有法定监测义务的企业事业单位应当依法建立健全监测数据质量管理制度。") "第78条第1款监测数据质量管理制度义务。"
    ])
    (fun f =>
      ⟨f.isMonitoringAgencyOrStatutoryObligor.and f.qualityManagementSystemInPlace,
       fsAnd4 f.isMonitoringAgencyOrStatutoryObligor f.dataAuthentic f.dataAccurate f.dataComplete⟩)
    (externalFacts := ["主体身份", "质量管理制度建立情况", "监测数据真实性、准确性、完整性核验事实"])

theorem art78_data_quality_full_spec (f : Art78Facts) :
    ((art78DataQualityResponsibility.expected f).qualitySystemMet = .established ↔
      f.isMonitoringAgencyOrStatutoryObligor = .established ∧
      f.qualityManagementSystemInPlace = .established) ∧
    ((art78DataQualityResponsibility.expected f).qualitySystemMet = .negated ↔
      f.isMonitoringAgencyOrStatutoryObligor = .negated ∨
      f.qualityManagementSystemInPlace = .negated) ∧
    ((art78DataQualityResponsibility.expected f).dataIntegrityMet = .established ↔
      f.isMonitoringAgencyOrStatutoryObligor = .established ∧
      f.dataAuthentic = .established ∧ f.dataAccurate = .established ∧ f.dataComplete = .established) ∧
    ((art78DataQualityResponsibility.expected f).dataIntegrityMet = .negated ↔
      f.isMonitoringAgencyOrStatutoryObligor = .negated ∨
      f.dataAuthentic = .negated ∨ f.dataAccurate = .negated ∨ f.dataComplete = .negated) := by
  simp [art78DataQualityResponsibility, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fsAnd4_est, fsAnd4_neg]

/-- 第79条：生态环境监测机构五项能力条件与法定备案要件。 -/
@[legal_model] structure Art79Facts where
  hasFacilitiesAndEquipment : FactStatus
  hasTechnicalPersonnel : FactStatus
  hasTechnicalCapability : FactStatus
  hasManagementCapability : FactStatus
  filedWithCompetentDept : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art79MonitoringAgencyQualification : LegalModel (Art79Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 79) "1"
      "生态环境监测机构应当具备相应的设施、设备、技术人员、技术能力和管理能力，并依法报有关部门备案。")
    "生态环境监测机构须同时具备设施设备、技术人员、技术能力、管理能力四类实质条件，并依法报有关部门备案。"
    "未备案即使技术能力达标亦不满足第79条完整要件。"
    (fun f => fsAnd5 f.hasFacilitiesAndEquipment f.hasTechnicalPersonnel
      f.hasTechnicalCapability f.hasManagementCapability f.filedWithCompetentDept)
    (externalFacts := ["监测机构设施设备、技术人员、技术与管理能力以及备案事实"])

theorem art79_monitoring_agency_qual_full_spec (f : Art79Facts) :
    (art79MonitoringAgencyQualification.expected f = .established ↔
      f.hasFacilitiesAndEquipment = .established ∧
      f.hasTechnicalPersonnel = .established ∧
      f.hasTechnicalCapability = .established ∧
      f.hasManagementCapability = .established ∧
      f.filedWithCompetentDept = .established) ∧
    (art79MonitoringAgencyQualification.expected f = .negated ↔
      f.hasFacilitiesAndEquipment = .negated ∨
      f.hasTechnicalPersonnel = .negated ∨
      f.hasTechnicalCapability = .negated ∨
      f.hasManagementCapability = .negated ∨
      f.filedWithCompetentDept = .negated) := by
  simp [art79MonitoringAgencyQualification, LegalModel.literal, fsAnd5_est, fsAnd5_neg]

/-- 第80条第1款明列的监测数据弄虚作假典型手段类别（含“等”开放兜底）。 -/
@[legal_model, legal_non_action] inductive DataFalsificationMode where
  | interfereSampling
  | swapSample
  | alterConditions
  | fakeMonitoring
  | tamperOrForgeRecords
  | otherFalsification
  deriving DecidableEq, Repr

@[legal_model] def art80FalsificationModes : LegalModel (List DataFalsificationMode) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 80) "1"
      "禁止通过干扰采样、调换样品、改变监测条件、虚假监测、篡改或者伪造记录等方式对生态环境监测数据弄虚作假或者指使对生态环境监测数据弄虚作假。")
    "第80条第1款列举干扰采样、调换样品、改变监测条件、虚假监测、篡改或者伪造记录并保留“等”兜底，且同步禁止指使弄虚作假。"
    "任何直接实施或指使行为均构成第1款禁止。"
    [.interfereSampling, .swapSample, .alterConditions, .fakeMonitoring,
     .tamperOrForgeRecords, .otherFalsification]

@[legal_model] def art80FalsificationModeTerms : LegalModel.EnumerationMapping art80FalsificationModes :=
  art80FalsificationModes.mapAtoms [
    ("干扰采样", .interfereSampling),
    ("调换样品", .swapSample),
    ("改变监测条件", .alterConditions),
    ("虚假监测", .fakeMonitoring),
    ("篡改或者伪造记录", .tamperOrForgeRecords),
    ("等", .otherFalsification)
  ]

/-- 第80条：数据弄虚作假与干扰破坏监测设施（含直接实施与指使）双重禁止要件。 -/
@[legal_model] structure Art80Facts where
  mode : DataFalsificationMode
  commitsDataFalsification : FactStatus
  instigatesDataFalsification : FactStatus
  interferesOrDamagesFacility : FactStatus
  instigatesFacilityInterference : FactStatus
  deriving DecidableEq, Repr

/-- 第80条双输出：`(违反第1款数据弄虚作假禁令, 违反第2款干扰破坏监测设施设备禁令)`。 -/
@[legal_model] structure Art80Outcome where
  dataFalsificationProhibited : FactStatus
  facilityTamperingProhibited : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art80AntiTamperingProhibitions : LegalModel (Art80Facts → Art80Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 80) "2"
      "禁止通过侵占、损毁或者擅自移动、改变等方式干扰、破坏生态环境监测设施、设备或者指使干扰、破坏生态环境监测设施、设备。")
    "第80条两款均将“直接实施”与“指使实施”置于同等法定禁止地位，分别涵盖监测数据弄虚作假与干扰破坏监测设施设备。"
    "具体行政处罚与刑事责任（破坏计算机信息系统罪/提供虚假证明文件罪等）另依法律责任编与刑法认定。"
    (supporting := [.related art80FalsificationModes.reading.source "第80条第1款数据弄虚作假及指使禁令。"])
    (fun f =>
      ⟨f.commitsDataFalsification.or f.instigatesDataFalsification,
       f.interferesOrDamagesFacility.or f.instigatesFacilityInterference⟩)
    (externalFacts := ["是否实施或指使监测数据弄虚作假", "是否实施或指使干扰破坏监测设施设备"])

theorem art80_anti_tampering_full_spec (f : Art80Facts) :
    ((art80AntiTamperingProhibitions.expected f).dataFalsificationProhibited = .established ↔
      f.commitsDataFalsification = .established ∨ f.instigatesDataFalsification = .established) ∧
    ((art80AntiTamperingProhibitions.expected f).dataFalsificationProhibited = .negated ↔
      f.commitsDataFalsification = .negated ∧ f.instigatesDataFalsification = .negated) ∧
    ((art80AntiTamperingProhibitions.expected f).facilityTamperingProhibited = .established ↔
      f.interferesOrDamagesFacility = .established ∨ f.instigatesFacilityInterference = .established) ∧
    ((art80AntiTamperingProhibitions.expected f).facilityTamperingProhibited = .negated ↔
      f.interferesOrDamagesFacility = .negated ∧ f.instigatesFacilityInterference = .negated) := by
  simp [art80AntiTamperingProhibitions, LegalModel.literal, fs_or_eq_established_iff,
    fs_or_eq_negated_iff]

/-- 第81条：省级以上人民政府生态环境状况调查评价与承载能力监测预警要件。 -/
@[legal_model] structure Art81Facts where
  isProvincialOrAboveGov : FactStatus
  organizesDeptsForSurveyEval : FactStatus
  entrustsProAgencyForSurveyEval : FactStatus
  carryingCapacityWarningMechanismBuilt : FactStatus
  deriving DecidableEq, Repr

/-- 第81条双输出：`(完成法定主体途径的调查评价, 建成承载能力监测预警机制)`。 -/
@[legal_model] structure Art81Outcome where
  surveyAndEvalMet : FactStatus
  carryingCapacityWarningMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art81SurveyAndCarryingCapacity : LegalModel (Art81Facts → Art81Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 81) "1"
      "省级以上人民政府应当组织有关部门或者委托专业机构，对生态环境状况进行调查、评价，建立健全生态环境的承载能力监测预警机制。")
    "省级以上人民政府可通过组织有关部门或者委托专业机构两种途径开展生态环境状况调查评价，并须同步建立健全承载能力监测预警机制。"
    "设区的市级及县级政府不在本条强制主体之列。"
    (fun f =>
      ⟨f.isProvincialOrAboveGov.and (f.organizesDeptsForSurveyEval.or f.entrustsProAgencyForSurveyEval),
       f.isProvincialOrAboveGov.and f.carryingCapacityWarningMechanismBuilt⟩)
    (externalFacts := ["是否为省级以上政府", "是否组织部门或委托专业机构调查评价", "是否建立承载能力监测预警机制"])

theorem art81_survey_carrying_capacity_full_spec (f : Art81Facts) :
    ((art81SurveyAndCarryingCapacity.expected f).surveyAndEvalMet = .established ↔
      f.isProvincialOrAboveGov = .established ∧
      (f.organizesDeptsForSurveyEval = .established ∨ f.entrustsProAgencyForSurveyEval = .established)) ∧
    ((art81SurveyAndCarryingCapacity.expected f).surveyAndEvalMet = .negated ↔
      f.isProvincialOrAboveGov = .negated ∨
      (f.organizesDeptsForSurveyEval = .negated ∧ f.entrustsProAgencyForSurveyEval = .negated)) ∧
    ((art81SurveyAndCarryingCapacity.expected f).carryingCapacityWarningMet = .established ↔
      f.isProvincialOrAboveGov = .established ∧
      f.carryingCapacityWarningMechanismBuilt = .established) ∧
    ((art81SurveyAndCarryingCapacity.expected f).carryingCapacityWarningMet = .negated ↔
      f.isProvincialOrAboveGov = .negated ∨
      f.carryingCapacityWarningMechanismBuilt = .negated) := by
  simp [art81SurveyAndCarryingCapacity, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff]

end CnLaw.Semantics.Ecology.EcologyCodeBook1.StandardsAndMonitoring
