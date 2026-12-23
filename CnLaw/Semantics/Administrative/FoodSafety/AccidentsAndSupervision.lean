import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Administrative.FoodSafety.GeneralAndRiskStandards

/-!
# 《中华人民共和国食品安全法》食品安全事故处置与监督管理（第102、106–121条）

2025 年 9 月 12 日修正，自 2025 年 12 月 1 日起施行（全国目录 `cn_04_052`）。
本模块严格避开主分支既有第 103–105 条（事故应急处置与流行病学调查），独立覆盖第七章与第八章其余 17 条实质规则：

1. **第七章 食品安全事故处置（第102、106–108条）**：
   - 第102条：国家与地方应急预案及备案、五项法定预案要素、企业处置方案与定期隐患排查；
   - 第106条：一般事故设区的市级以上调查报告与跨两省以上（`provincesInvolved ≥ 2`）重大事故由国务院食安监管部门组织调查的管辖分流；
   - 第107–108条：实事求是科学调查及“事故单位 + 监管/检验/认证机构人员”双轨追责、配合提供资料样品义务及禁止阻挠干涉。
2. **第八章 监督管理（第109–121条）**：
   - 第109–111条：风险分级管理、年度监管计划公布与四项法定重点、五项监督检查与有证据查封扣押权限、标准制修订前临时限量与临时检验方法；
   - 第112–114条：国家规定快速检测方法（可能不达标须依第87条检验、确定不达标可作处罚依据）、食品安全信用档案公开更新与不良记录增频/严重违法通报金融证券、隐患未消责任约谈与双项入档；
   - 第115–117条：投诉举报受理分流（本部门法定期限处理 vs 非本部门移交并书面通知）、查证属实奖励与举报人保密及企业反打击报复保护、执法人员考核准入与不规范执法投诉核查、部门与地方政府责任约谈及纳入考核；
   - 第118–121条：统一信息平台与中央/特定区域省级排他发布权（未经授权禁止发布）、需要统一公布信息逐级或必要时直报国务院与三部门互通、禁编造散布虚假信息与误导信息立即核实澄清、行刑双向衔接（涉嫌犯罪移送公安 + 无罪/显著轻微免刑但应追行政责反向移送监管与监察机关 + 检验认定无害化处理协助）。
-/

namespace CnLaw.Semantics.Administrative.FoodSafety.AccidentsAndSupervision

open CnLaw CnLaw.Organization CnLaw.LegalModel
open CnLaw.Semantics.Administrative.FoodSafety.GeneralAndRiskStandards

/-! ## 第七章 食品安全事故处置（第102、106–108条） -/

/-- 第102条食品安全事故应急预案与企业处置方案核查输入。 -/
@[legal_model] structure Art102EmergencyPlanFacts where
  localPlanFormulatedAndFiledHigher : FactStatus
  planCoversFiveStatutoryElements : FactStatus
  enterpriseHasDisposalPlan : FactStatus
  enterpriseRegularlyChecksAndEliminatesHazards : FactStatus
  deriving DecidableEq, Repr

/-- 第102条双输出：`(地方政府应急预案及五要素备案合规, 食品生产经营企业处置方案与定期排查合规)`。 -/
@[legal_model] structure Art102EmergencyPlanResult where
  govtPlanValid : FactStatus
  enterprisePlanValid : FactStatus
  deriving DecidableEq, Repr

/-- 第102条：县级以上地方政府制定包含五项法定内容的应急预案并报上级备案；食品生产经营企业制定事故处置方案并定期检查消除隐患。 -/
@[legal_model] def art102EmergencyPlanModel :
    LegalModel (Art102EmergencyPlanFacts → Art102EmergencyPlanResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 102) "2"
    "县级以上地方人民政府应当根据有关法律、法规的规定和上级人民政府的食品安全事故应急预案以及本行政区域的实际情况，制定本行政区域的食品安全事故应急预案，并报上一级人民政府备案。").literalModel
    "县级以上地方政府须制定覆盖事故分级、指挥体系、预防预警、处置程序、应急保障五要素的预案并报上级备案；食品生产经营企业须制定处置方案并定期检查消除隐患。"
    "政府预案与企业处置方案双轨核查。"
    (fun f =>
      { govtPlanValid := f.localPlanFormulatedAndFiledHigher.and f.planCoversFiveStatutoryElements
        enterprisePlanValid :=
          f.enterpriseHasDisposalPlan.and f.enterpriseRegularlyChecksAndEliminatesHazards })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 102) "1" "国务院组织制定国家食品安全事故应急预案。")
        "第102条第1款规定国家食品安全事故应急预案。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 102) "3"
        "食品安全事故应急预案应当对食品安全事故分级、事故处置组织指挥体系与职责、预防预警机制、处置程序、应急保障措施等作出规定。")
        "第102条第3款列举应急预案五项法定必备内容。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 102) "4"
        "食品生产经营企业应当制定食品安全事故处置方案，定期检查本企业各项食品安全防范措施的落实情况，及时消除事故隐患。")
        "第102条第4款规定企业处置方案与定期排查义务。"])

theorem art102_emergency_plan_iff (f : Art102EmergencyPlanFacts) :
    ((art102EmergencyPlanModel.expected f).govtPlanValid = .established ↔
      f.localPlanFormulatedAndFiledHigher = .established ∧
      f.planCoversFiveStatutoryElements = .established) ∧
    ((art102EmergencyPlanModel.expected f).govtPlanValid = .negated ↔
      f.localPlanFormulatedAndFiledHigher = .negated ∨
      f.planCoversFiveStatutoryElements = .negated) ∧
    ((art102EmergencyPlanModel.expected f).enterprisePlanValid = .established ↔
      f.enterpriseHasDisposalPlan = .established ∧
      f.enterpriseRegularlyChecksAndEliminatesHazards = .established) ∧
    ((art102EmergencyPlanModel.expected f).enterprisePlanValid = .negated ↔
      f.enterpriseHasDisposalPlan = .negated ∨
      f.enterpriseRegularlyChecksAndEliminatesHazards = .negated) := by
  rcases f with ⟨a, b, c, d⟩
  simp [art102EmergencyPlanModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_negated_iff]

/-- 第106条事故责任调查管辖与报告核查输入。 -/
@[legal_model] structure Art106AccidentInvestigationFacts where
  accidentOccurred : FactStatus
  isMajorAccident : FactStatus
  provincesInvolved : Option Nat
  ledByStateCouncilFoodSafetyAdmin : FactStatus
  ledByMunicipalOrAboveFoodSafetyAdmin : FactStatus
  submittedReportToSameGovtAndHigherAdmin : FactStatus
  deriving DecidableEq, Repr

/-- 第106条：发生食品安全事故由设区的市级以上食安监管部门立即会同调查并双报；涉及两个以上省级行政区的重大事故由国务院食安监管部门组织调查。 -/
@[legal_model] def art106AccidentInvestigationModel :
    LegalModel (Art106AccidentInvestigationFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 106) "2"
    "涉及两个以上省、自治区、直辖市的重大食品安全事故由国务院食品安全监督管理部门依照前款规定组织事故责任调查。").literalModel
    "发生食品安全事故须立即启动责任调查并向本级政府和上级食安监管部门提交报告；若属重大事故且涉及省份数 ≥ 2，专属国务院食安监管部门组织调查，否则由设区的市级以上食安监管部门组织。"
    "涉及省份数未核定（none）且属重大事故时失败关闭为 `.undetermined`；精确区分 `provincesInvolved ≥ 2` 临界点。"
    (fun f =>
      let multiProv : FactStatus :=
        match f.provincesInvolved with
        | none => .undetermined
        | some n => FactStatus.ofBool (decide (2 ≤ n))
      let centralRequired := f.isMajorAccident.and multiProv
      let authorityOk : FactStatus :=
        match centralRequired with
        | .established => f.ledByStateCouncilFoodSafetyAdmin
        | .negated => f.ledByMunicipalOrAboveFoodSafetyAdmin
        | .undetermined => .undetermined
      f.accidentOccurred.not.or (authorityOk.and f.submittedReportToSameGovtAndHigherAdmin))
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 106) "1"
        "发生食品安全事故，设区的市级以上人民政府食品安全监督管理部门应当立即会同有关部门进行事故责任调查，督促有关部门履行职责，向本级人民政府和上一级人民政府食品安全监督管理部门提出事故责任调查处理报告。")
        "第106条第1款规定设区的市级以上事故责任调查与双报程序。"])

theorem art106_accident_investigation_iff (f : Art106AccidentInvestigationFacts) :
    (art106AccidentInvestigationModel.expected f = .established ↔
      f.accidentOccurred = .negated ∨
      (f.submittedReportToSameGovtAndHigherAdmin = .established ∧
       ((f.isMajorAccident = .established ∧ (∃ n, f.provincesInvolved = some n ∧ 2 ≤ n) ∧
         f.ledByStateCouncilFoodSafetyAdmin = .established) ∨
        ((f.isMajorAccident = .negated ∨ (∃ n, f.provincesInvolved = some n ∧ ¬ 2 ≤ n)) ∧
         f.ledByMunicipalOrAboveFoodSafetyAdmin = .established)))) ∧
    (art106AccidentInvestigationModel.expected f = .negated ↔
      f.accidentOccurred = .established ∧
      (f.submittedReportToSameGovtAndHigherAdmin = .negated ∨
       (f.isMajorAccident = .established ∧ (∃ n, f.provincesInvolved = some n ∧ 2 ≤ n) ∧
        f.ledByStateCouncilFoodSafetyAdmin = .negated) ∨
       ((f.isMajorAccident = .negated ∨ (∃ n, f.provincesInvolved = some n ∧ ¬ 2 ≤ n)) ∧
        f.ledByMunicipalOrAboveFoodSafetyAdmin = .negated))) := by
  rcases f with ⟨occ, maj, prov, sc, mun, rep⟩
  cases prov with
  | none =>
    cases occ <;> cases maj <;> cases sc <;> cases mun <;> cases rep <;> decide
  | some n =>
    by_cases h2 : 2 ≤ n
    · simp only [art106AccidentInvestigationModel, LawSource.SourceText.literalModel, LegalModel.literal,
        h2, decide_true, Option.some.injEq, exists_eq_left']
      cases occ <;> cases maj <;> cases sc <;> cases mun <;> cases rep <;> simp <;> decide
    · simp only [art106AccidentInvestigationModel, LawSource.SourceText.literalModel, LegalModel.literal,
        h2, decide_false, Option.some.injEq, exists_eq_left']
      cases occ <;> cases maj <;> cases sc <;> cases mun <;> cases rep <;> simp <;> decide

/-- 第107条事故双轨追责调查核查输入。 -/
@[legal_model] structure Art107InvestigationScopeFacts where
  truthSeekingAndScientific : FactStatus
  ascertainedNatureCauseAndRectification : FactStatus
  investigatedAccidentEntityLiability : FactStatus
  investigatedRegulatorTestingCertAgencyLiability : FactStatus
  deriving DecidableEq, Repr

/-- 第107条：实事求是尊重科学查清性质原因并提出整改措施，且须同时查明事故单位及监管、检验、认证机构和工作人员责任。 -/
@[legal_model] def art107InvestigationScopeModel :
    LegalModel (Art107InvestigationScopeFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 107) "2"
    "调查食品安全事故，除了查明事故单位的责任，还应当查明有关监督管理部门、食品检验机构、认证机构及其工作人员的责任。").literalModel
    "食品安全事故调查须坚持实事求是、尊重科学查清性质原因并提出整改，且必须覆盖事故单位与监管、检验、认证机构及其工作人员双重责任主体。"
    "仅查企业而不查监管/检验/认证机构责任即违反第2款强制要求。"
    (fun f => FactStatus.all
      [f.truthSeekingAndScientific, f.ascertainedNatureCauseAndRectification,
       f.investigatedAccidentEntityLiability, f.investigatedRegulatorTestingCertAgencyLiability])
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 107) "1"
        "调查食品安全事故，应当坚持实事求是、尊重科学的原则，及时、准确查清事故性质和原因，认定事故责任，提出整改措施。")
        "第107条第1款规定事故调查原则与基本任务。"])

theorem art107_investigation_scope_iff (f : Art107InvestigationScopeFacts) :
    (art107InvestigationScopeModel.expected f = .established ↔
      f.truthSeekingAndScientific = .established ∧
      f.ascertainedNatureCauseAndRectification = .established ∧
      f.investigatedAccidentEntityLiability = .established ∧
      f.investigatedRegulatorTestingCertAgencyLiability = .established) ∧
    (art107InvestigationScopeModel.expected f = .negated ↔
      f.truthSeekingAndScientific = .negated ∨
      f.ascertainedNatureCauseAndRectification = .negated ∨
      f.investigatedAccidentEntityLiability = .negated ∨
      f.investigatedRegulatorTestingCertAgencyLiability = .negated) := by
  rcases f with ⟨a, b, c, d⟩
  simp [art107InvestigationScopeModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_and_negated_iff]

/-- 第108条事故调查配合与禁止阻挠核查输入。 -/
@[legal_model] structure Art108InvestigationCoopFacts where
  requestedInfoMaterialsOrSamples : FactStatus
  cooperatedAndProvidedAsRequired : FactStatus
  obstructedOrInterferedInvestigation : FactStatus
  deriving DecidableEq, Repr

/-- 第108条：有关单位和个人须配合按要求提供资料样品不得拒绝，且任何单位和个人不得阻挠干涉事故调查处理。 -/
@[legal_model] def art108InvestigationCoopModel :
    LegalModel (Art108InvestigationCoopFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 108) "1"
    "食品安全事故调查部门有权向有关单位和个人了解与事故有关的情况，并要求提供相关资料和样品。有关单位和个人应当予以配合，按照要求提供相关资料和样品，不得拒绝。").literalModel
    "被调查部门要求提供资料样品时不得拒绝，且任何情形下均禁止阻挠或干涉事故调查处理。"
    "禁止阻挠干涉为无条件义务，配合提供以调查部门提出要求为触发前提。"
    (fun f => (f.requestedInfoMaterialsOrSamples.not.or f.cooperatedAndProvidedAsRequired).and
      f.obstructedOrInterferedInvestigation.not)
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 108) "2" "任何单位和个人不得阻挠、干涉食品安全事故的调查处理。")
        "第108条第2款规定禁止阻挠干涉调查处理。"])

theorem art108_investigation_coop_iff (f : Art108InvestigationCoopFacts) :
    (art108InvestigationCoopModel.expected f = .established ↔
      (f.requestedInfoMaterialsOrSamples = .negated ∨
       f.cooperatedAndProvidedAsRequired = .established) ∧
      f.obstructedOrInterferedInvestigation = .negated) ∧
    (art108InvestigationCoopModel.expected f = .negated ↔
      (f.requestedInfoMaterialsOrSamples = .established ∧
       f.cooperatedAndProvidedAsRequired = .negated) ∨
      f.obstructedOrInterferedInvestigation = .established) := by
  rcases f with ⟨a, b, c⟩
  simp [art108InvestigationCoopModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_or_established_iff, fs_not_established_iff,
    fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-! ## 第八章 监督管理（第109–121条） -/

/-- 第109条风险分级管理与年度监督管理计划四重点核查输入。 -/
@[legal_model] structure Art109AnnualSupervisionPlanFacts where
  implementedRiskTieredManagement : FactStatus
  annualPlanPublishedAndImplemented : FactStatus
  focus1InfantAndSpecialGroupFoods : FactStatus
  focus2HealthFoodAddingProcessAndClaims : FactStatus
  focus3HighAccidentRiskOperators : FactStatus
  focus4RiskMonitoringPotentialHazards : FactStatus
  deriving DecidableEq, Repr

/-- 第109条：实行风险分级管理，向社会公布年度监管计划并将四项法定事项列为重点。 -/
@[legal_model] def art109AnnualSupervisionPlanModel :
    LegalModel (Art109AnnualSupervisionPlanFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 109) "3"
    "食品安全年度监督管理计划应当将下列事项作为监督管理的重点：\n\n（一）专供婴幼儿和其他特定人群的主辅食品；\n\n（二）保健食品生产过程中的添加行为和按照注册或者备案的技术要求组织生产的情况，保健食品标签、说明书以及宣传材料中有关功能宣传的情况；\n\n（三）发生食品安全事故风险较高的食品生产经营者；\n\n（四）食品安全风险监测结果表明可能存在食品安全隐患的事项。").literalModel
    "县级以上地方政府及监管部门须落实风险分级管理、公开实施年度监管计划，且年度计划须完整纳入全部四项法定重点。"
    "缺任一法定重点即不满足第3款强制要求。"
    (fun f => FactStatus.all
      [f.implementedRiskTieredManagement, f.annualPlanPublishedAndImplemented,
       f.focus1InfantAndSpecialGroupFoods, f.focus2HealthFoodAddingProcessAndClaims,
       f.focus3HighAccidentRiskOperators, f.focus4RiskMonitoringPotentialHazards])
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 109) "1"
        "县级以上人民政府食品安全监督管理部门根据食品安全风险监测、风险评估结果和食品安全状况等，确定监督管理的重点、方式和频次，实施风险分级管理。")
        "第109条第1款规定风险分级管理。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 109) "2"
        "县级以上地方人民政府组织本级食品安全监督管理、农业行政等部门制定本行政区域的食品安全年度监督管理计划，向社会公布并组织实施。")
        "第109条第2款规定年度监管计划公布与实施。"])

theorem art109_annual_supervision_plan_iff (f : Art109AnnualSupervisionPlanFacts) :
    (art109AnnualSupervisionPlanModel.expected f = .established ↔
      f.implementedRiskTieredManagement = .established ∧
      f.annualPlanPublishedAndImplemented = .established ∧
      f.focus1InfantAndSpecialGroupFoods = .established ∧
      f.focus2HealthFoodAddingProcessAndClaims = .established ∧
      f.focus3HighAccidentRiskOperators = .established ∧
      f.focus4RiskMonitoringPotentialHazards = .established) ∧
    (art109AnnualSupervisionPlanModel.expected f = .negated ↔
      f.implementedRiskTieredManagement = .negated ∨
      f.annualPlanPublishedAndImplemented = .negated ∨
      f.focus1InfantAndSpecialGroupFoods = .negated ∨
      f.focus2HealthFoodAddingProcessAndClaims = .negated ∨
      f.focus3HighAccidentRiskOperators = .negated ∨
      f.focus4RiskMonitoringPotentialHazards = .negated) := by
  rcases f with ⟨a, b, c, d, e, g⟩
  simp [art109AnnualSupervisionPlanModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_and_negated_iff]

/-- 第110条五项法定监督检查措施类别。 -/
@[legal_model, legal_non_action] inductive InspectionMeasure where
  | onsiteInspection
  | samplingInspection
  | reviewCopyRecords
  | sealSeizeProducts
  | sealUnlawfulPremises
  deriving DecidableEq, Repr

/-- 第110条监督检查措施合法性核查输入。 -/
@[legal_model] structure Art110InspectionPowersFacts where
  isCountyOrAboveFoodSafetyAdmin : FactStatus
  measure : InspectionMeasure
  hasEvidenceSubstandardHazardOrUnlawfulUse : FactStatus
  premisesUsedForUnlawfulActivity : FactStatus
  deriving DecidableEq, Repr

/-- 第110条：县级以上食安监管部门行使五项法定监督检查权；查封扣押产品须“有证据证明”不达标、存隐患或用于违法生产经营，查封场所须属违法生产经营场所。 -/
@[legal_model] def art110InspectionPowersModel :
    LegalModel (Art110InspectionPowersFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 110) "1"
    "县级以上人民政府食品安全监督管理部门履行食品安全监督管理职责，有权采取下列措施，对生产经营者遵守本法的情况进行监督检查：\n\n（一）进入生产经营场所实施现场检查；\n\n（二）对生产经营的食品、食品添加剂、食品相关产品进行抽样检验；\n\n（三）查阅、复制有关合同、票据、账簿以及其他有关资料；\n\n（四）查封、扣押有证据证明不符合食品安全标准或者有证据证明存在安全隐患以及用于违法生产经营的食品、食品添加剂、食品相关产品；\n\n（五）查封违法从事生产经营活动的场所。").literalModel
    "县级以上食安监管部门可依法采取现场检查、抽检、查阅复制资料三项一般措施；采第4项查封扣押物品须具备法定证据前提，采第5项查封场所须针对违法生产经营场所。"
    "对强制性查封扣押措施明确区分证据与违法场所要件，防止越权适用。"
    (fun f =>
      let cond : FactStatus :=
        match f.measure with
        | .onsiteInspection | .samplingInspection | .reviewCopyRecords => .established
        | .sealSeizeProducts => f.hasEvidenceSubstandardHazardOrUnlawfulUse
        | .sealUnlawfulPremises => f.premisesUsedForUnlawfulActivity
      f.isCountyOrAboveFoodSafetyAdmin.and cond)

theorem art110_inspection_powers_iff (f : Art110InspectionPowersFacts) :
    (art110InspectionPowersModel.expected f = .established ↔
      f.isCountyOrAboveFoodSafetyAdmin = .established ∧
      ((f.measure = .onsiteInspection ∨ f.measure = .samplingInspection ∨
        f.measure = .reviewCopyRecords) ∨
       (f.measure = .sealSeizeProducts ∧ f.hasEvidenceSubstandardHazardOrUnlawfulUse = .established) ∨
       (f.measure = .sealUnlawfulPremises ∧ f.premisesUsedForUnlawfulActivity = .established))) ∧
    (art110InspectionPowersModel.expected f = .negated ↔
      f.isCountyOrAboveFoodSafetyAdmin = .negated ∨
      (f.measure = .sealSeizeProducts ∧ f.hasEvidenceSubstandardHazardOrUnlawfulUse = .negated) ∨
      (f.measure = .sealUnlawfulPremises ∧ f.premisesUsedForUnlawfulActivity = .negated)) := by
  rcases f with ⟨a, m, ev, unl⟩
  cases m <;>
    simp [art110InspectionPowersModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.and_eq_established_iff, fs_and_negated_iff]

@[legal_model] def art110InspectionMeasureListModel : LegalModel (List InspectionMeasure) :=
  art110InspectionPowersModel.withExpected
    [.onsiteInspection, .samplingInspection, .reviewCopyRecords,
     .sealSeizeProducts, .sealUnlawfulPremises]

@[legal_model] def art110InspectionMeasureMapping : EnumerationMapping art110InspectionMeasureListModel :=
  art110InspectionMeasureListModel.mapAtoms
    [("进入生产经营场所实施现场检查", .onsiteInspection),
     ("对生产经营的食品、食品添加剂、食品相关产品进行抽样检验", .samplingInspection),
     ("查阅、复制有关合同、票据、账簿以及其他有关资料", .reviewCopyRecords),
     ("查封、扣押有证据证明不符合食品安全标准或者有证据证明存在安全隐患以及用于违法生产经营的食品、食品添加剂、食品相关产品", .sealSeizeProducts),
     ("查封违法从事生产经营活动的场所", .sealUnlawfulPremises)]

/-- 第111条临时限量值与临时检验方法核查输入。 -/
@[legal_model] structure Art111InterimLimitsFacts where
  riskAssessmentProvedHazardNeedingStd : FactStatus
  standardNotYetFormulatedOrRevised : FactStatus
  nhcJointlySetInterimLimitsAndMethods : FactStatus
  deriving DecidableEq, Repr

/-- 第111条：风险评估证明存在安全隐患且需制修订标准而尚未完成前，国务院卫生行政部门及时会同有关部门规定临时限量值与临时检验方法。 -/
@[legal_model] def art111InterimLimitsModel : LegalModel (Art111InterimLimitsFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 111) "1"
    "对食品安全风险评估结果证明食品存在安全隐患，需要制定、修订食品安全标准的，在制定、修订食品安全标准前，国务院卫生行政部门应当及时会同国务院有关部门规定食品中有害物质的临时限量值和临时检验方法，作为生产经营和监督管理的依据。").literalModel
    "风险评估证实安全隐患需制修订标准且正式标准尚未出台时，国务院卫生行政部门须及时会同有关部门规定临时限量值与临时检验方法。"
    "无此过渡空窗期时不触发临时限量义务。"
    (fun f => (f.riskAssessmentProvedHazardNeedingStd.and f.standardNotYetFormulatedOrRevised).not.or
      f.nhcJointlySetInterimLimitsAndMethods)

theorem art111_interim_limits_iff (f : Art111InterimLimitsFacts) :
    (art111InterimLimitsModel.expected f = .established ↔
      f.riskAssessmentProvedHazardNeedingStd = .negated ∨
      f.standardNotYetFormulatedOrRevised = .negated ∨
      f.nhcJointlySetInterimLimitsAndMethods = .established) ∧
    (art111InterimLimitsModel.expected f = .negated ↔
      f.riskAssessmentProvedHazardNeedingStd = .established ∧
      f.standardNotYetFormulatedOrRevised = .established ∧
      f.nhcJointlySetInterimLimitsAndMethods = .negated) := by
  rcases f with ⟨a, b, c⟩
  simp [art111InterimLimitsModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_or_established_iff, fs_not_established_iff,
    fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff, and_assoc, or_assoc]

/-- 第112条快速检测方法与二阶段证据效力核查输入。 -/
@[legal_model] structure Art112RapidTestingFacts where
  usedStatePrescribedRapidMethod : FactStatus
  rapidTestShowsPossibleNonCompliance : FactStatus
  conductedArt87FormalInspection : FactStatus
  formalOrConfirmedResultShowsNonCompliance : FactStatus
  deriving DecidableEq, Repr

/-- 第112条双输出：`(快检及疑似不达标送第87条正式检验程序合规, 可依法作为行政处罚依据)`。 -/
@[legal_model] structure Art112RapidTestingResult where
  rapidTestingProcedureValid : FactStatus
  usableAsPenaltyBasis : FactStatus
  deriving DecidableEq, Repr

/-- 第112条：采用国家规定快检方法抽查检测；表明可能不达标的须依第87条检验；确定不符合食品安全标准的方可作为行政处罚依据。 -/
@[legal_model] def art112RapidTestingModel :
    LegalModel (Art112RapidTestingFacts → Art112RapidTestingResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 112) "2"
    "对抽查检测结果表明可能不符合食品安全标准的食品，应当依照本法第八十七条的规定进行检验。抽查检测结果确定有关食品不符合食品安全标准的，可以作为行政处罚的依据。").literalModel
    "快检须采用国家规定方法，快检提示可能不达标时须依第87条检验；仅在检测结果确定不符合食品安全标准时方可作为行政处罚依据。"
    "明确区分“可能不符合（触发第87条检验）”与“确定不符合（可作处罚依据）”。"
    (fun f =>
      { rapidTestingProcedureValid := f.usedStatePrescribedRapidMethod.and
          (f.rapidTestShowsPossibleNonCompliance.not.or f.conductedArt87FormalInspection)
        usableAsPenaltyBasis :=
          f.usedStatePrescribedRapidMethod.and f.formalOrConfirmedResultShowsNonCompliance })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 112) "1"
        "县级以上人民政府食品安全监督管理部门在食品安全监督管理工作中可以采用国家规定的快速检测方法对食品进行抽查检测。")
        "第112条第1款规定采用国家规定的快速检测方法。"])

theorem art112_rapid_testing_iff (f : Art112RapidTestingFacts) :
    ((art112RapidTestingModel.expected f).rapidTestingProcedureValid = .established ↔
      f.usedStatePrescribedRapidMethod = .established ∧
      (f.rapidTestShowsPossibleNonCompliance = .negated ∨
       f.conductedArt87FormalInspection = .established)) ∧
    ((art112RapidTestingModel.expected f).rapidTestingProcedureValid = .negated ↔
      f.usedStatePrescribedRapidMethod = .negated ∨
      (f.rapidTestShowsPossibleNonCompliance = .established ∧
       f.conductedArt87FormalInspection = .negated)) ∧
    ((art112RapidTestingModel.expected f).usableAsPenaltyBasis = .established ↔
      f.usedStatePrescribedRapidMethod = .established ∧
      f.formalOrConfirmedResultShowsNonCompliance = .established) ∧
    ((art112RapidTestingModel.expected f).usableAsPenaltyBasis = .negated ↔
      f.usedStatePrescribedRapidMethod = .negated ∨
      f.formalOrConfirmedResultShowsNonCompliance = .negated) := by
  rcases f with ⟨a, b, c, d⟩
  simp [art112RapidTestingModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_or_established_iff, fs_not_established_iff,
    fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第113条食品安全信用档案与分级联合惩戒核查输入。 -/
@[legal_model] structure Art113CreditArchiveFacts where
  establishedPublicRealtimeCreditFile : FactStatus
  hasAdverseCreditRecord : FactStatus
  increasedInspectionFrequency : FactStatus
  violationCircumstancesSerious : FactStatus
  deriving DecidableEq, Repr

/-- 第113条双输出：`(建档公开更新及不良记录增加频次合规, 可通报投资/证券/金融机构)`。 -/
@[legal_model] structure Art113CreditArchiveResult where
  creditArchiveAndFreqValid : FactStatus
  financialReferralEligible : FactStatus
  deriving DecidableEq, Repr

/-- 第113条：建立公开实时更新的食品安全信用档案，对不良记录者强制增加检查频次，对情节严重者可通报投资、证券与金融机构。 -/
@[legal_model] def art113CreditArchiveModel :
    LegalModel (Art113CreditArchiveFacts → Art113CreditArchiveResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 113) "1"
    "县级以上人民政府食品安全监督管理部门应当建立食品生产经营者食品安全信用档案，记录许可颁发、日常监督检查结果、违法行为查处等情况，依法向社会公布并实时更新；对有不良信用记录的食品生产经营者增加监督检查频次，对违法行为情节严重的食品生产经营者，可以通报投资主管部门、证券监督管理机构和有关的金融机构。").literalModel
    "监管部门须建立并公开实时更新信用档案，对有不良记录者强制提高检查频次；仅对违法行为情节严重者方具备向投资、证券与金融机构通报的裁量资格。"
    "严格区分不良信用强制增频与情节严重可通报金融机构两档触发。"
    (fun f =>
      { creditArchiveAndFreqValid := f.establishedPublicRealtimeCreditFile.and
          (f.hasAdverseCreditRecord.not.or f.increasedInspectionFrequency)
        financialReferralEligible := f.violationCircumstancesSerious })

theorem art113_credit_archive_iff (f : Art113CreditArchiveFacts) :
    ((art113CreditArchiveModel.expected f).creditArchiveAndFreqValid = .established ↔
      f.establishedPublicRealtimeCreditFile = .established ∧
      (f.hasAdverseCreditRecord = .negated ∨ f.increasedInspectionFrequency = .established)) ∧
    ((art113CreditArchiveModel.expected f).creditArchiveAndFreqValid = .negated ↔
      f.establishedPublicRealtimeCreditFile = .negated ∨
      (f.hasAdverseCreditRecord = .established ∧ f.increasedInspectionFrequency = .negated)) ∧
    ((art113CreditArchiveModel.expected f).financialReferralEligible = .established ↔
      f.violationCircumstancesSerious = .established) ∧
    ((art113CreditArchiveModel.expected f).financialReferralEligible = .negated ↔
      f.violationCircumstancesSerious = .negated) := by
  rcases f with ⟨a, b, c, d⟩
  simp [art113CreditArchiveModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_or_established_iff, fs_not_established_iff,
    fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第114条企业责任约谈、立即整改与纳入信用档案核查输入。 -/
@[legal_model] structure Art114OperatorInterviewFacts where
  uneliminatedHazardExists : FactStatus
  interviewConducted : FactStatus
  operatorImmediatelyRectifiedHazard : FactStatus
  interviewAndRectificationEnteredCreditFile : FactStatus
  deriving DecidableEq, Repr

/-- 第114条双输出：`(可对法定代表人或主要负责人实施责任约谈, 约谈后立即整改与双项纳入信用档案合规)`。 -/
@[legal_model] structure Art114OperatorInterviewResult where
  interviewEligible : FactStatus
  postInterviewHandlingValid : FactStatus
  deriving DecidableEq, Repr

/-- 第114条：存在安全隐患未及时消除的，县级以上监管部门可约谈法定代表人或主要负责人；企业须立即整改消除隐患，约谈与整改情况均须纳入信用档案。 -/
@[legal_model] def art114OperatorInterviewModel :
    LegalModel (Art114OperatorInterviewFacts → Art114OperatorInterviewResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 114) "1"
    "食品生产经营过程中存在食品安全隐患，未及时采取措施消除的，县级以上人民政府食品安全监督管理部门可以对食品生产经营者的法定代表人或者主要负责人进行责任约谈。食品生产经营者应当立即采取措施，进行整改，消除隐患。责任约谈情况和整改情况应当纳入食品生产经营者食品安全信用档案。").literalModel
    "存在未及时消除的安全隐患时具备责任约谈前提；一经实施责任约谈，生产经营者须立即整改消除隐患且约谈与整改情况均须纳入食品安全信用档案。"
    "区分约谈授权前提与约谈后强制整改入档义务。"
    (fun f =>
      { interviewEligible := f.uneliminatedHazardExists
        postInterviewHandlingValid := f.interviewConducted.not.or
          (f.operatorImmediatelyRectifiedHazard.and f.interviewAndRectificationEnteredCreditFile) })

theorem art114_operator_interview_iff (f : Art114OperatorInterviewFacts) :
    ((art114OperatorInterviewModel.expected f).interviewEligible = .established ↔
      f.uneliminatedHazardExists = .established) ∧
    ((art114OperatorInterviewModel.expected f).interviewEligible = .negated ↔
      f.uneliminatedHazardExists = .negated) ∧
    ((art114OperatorInterviewModel.expected f).postInterviewHandlingValid = .established ↔
      f.interviewConducted = .negated ∨
      (f.operatorImmediatelyRectifiedHazard = .established ∧
       f.interviewAndRectificationEnteredCreditFile = .established)) ∧
    ((art114OperatorInterviewModel.expected f).postInterviewHandlingValid = .negated ↔
      f.interviewConducted = .established ∧
      (f.operatorImmediatelyRectifiedHazard = .negated ∨
       f.interviewAndRectificationEnteredCreditFile = .negated)) := by
  rcases f with ⟨a, b, c, d⟩
  simp [art114OperatorInterviewModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_or_established_iff, fs_not_established_iff,
    fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第115条咨询投诉举报受理移交、奖励保密与反打击报复核查输入。 -/
@[legal_model] structure Art115ComplaintWhistleblowerFacts where
  publishedEmailOrPhone : FactStatus
  withinDeptJurisdiction : FactStatus
  acceptedAndHandledInStatutoryLimit : FactStatus
  transferredToCompetentAndNotifiedInWriting : FactStatus
  reportVerifiedTrue : FactStatus
  whistleblowerRewarded : FactStatus
  reporterInfoKeptConfidential : FactStatus
  employeeReportedOwnEnterprise : FactStatus
  enterpriseRetaliatedAgainstReporter : FactStatus
  deriving DecidableEq, Repr

/-- 第115条三输出：`(渠道公布及分流受理/移交通知合规, 查证属实奖励与信息保密合规, 内部举报人反打击报复保护合规)`。 -/
@[legal_model] structure Art115ComplaintWhistleblowerResult where
  intakeAndRoutingValid : FactStatus
  rewardAndConfidentialityValid : FactStatus
  antiRetaliationValid : FactStatus
  deriving DecidableEq, Repr

/-- 第115条：公布邮箱电话、本部门职责法定期限处理、非本部门移交并书面通知、查证属实奖励、保密及严禁企业对内部举报人解除变更劳动合同等方式打击报复。 -/
@[legal_model] def art115ComplaintWhistleblowerModel :
    LegalModel (Art115ComplaintWhistleblowerFacts → Art115ComplaintWhistleblowerResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 115) "1"
    "县级以上人民政府食品安全监督管理等部门应当公布本部门的电子邮件地址或者电话，接受咨询、投诉、举报。接到咨询、投诉、举报，对属于本部门职责的，应当受理并在法定期限内及时答复、核实、处理；对不属于本部门职责的，应当移交有权处理的部门并书面通知咨询、投诉、举报人。有权处理的部门应当在法定期限内及时处理，不得推诿。对查证属实的举报，给予举报人奖励。").literalModel
    "按是否属于本部门职责严格分轨（本部门法定期限受理处理 vs 非本部门移交并书面通知）；举报查证属实须予奖励、举报人信息全程保密；企业严禁对内部举报人采取解除或变更劳动合同等方式打击报复。"
    "三项输出分别锁定受理分流、奖励保密及内部举报人反打击报复保护。"
    (fun f =>
      let routeOk : FactStatus :=
        match f.withinDeptJurisdiction with
        | .established => f.acceptedAndHandledInStatutoryLimit
        | .negated => f.transferredToCompetentAndNotifiedInWriting
        | .undetermined => .undetermined
      { intakeAndRoutingValid := f.publishedEmailOrPhone.and routeOk
        rewardAndConfidentialityValid :=
          (f.reportVerifiedTrue.not.or f.whistleblowerRewarded).and f.reporterInfoKeptConfidential
        antiRetaliationValid :=
          (f.employeeReportedOwnEnterprise.and f.enterpriseRetaliatedAgainstReporter).not })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 115) "2"
        "有关部门应当对举报人的信息予以保密，保护举报人的合法权益。举报人举报所在企业的，该企业不得以解除、变更劳动合同或者其他方式对举报人进行打击报复。")
        "第115条第2款规定举报人保密与企业反打击报复禁令。"])

theorem art115_complaint_whistleblower_iff (f : Art115ComplaintWhistleblowerFacts) :
    ((art115ComplaintWhistleblowerModel.expected f).intakeAndRoutingValid = .established ↔
      f.publishedEmailOrPhone = .established ∧
      ((f.withinDeptJurisdiction = .established ∧
        f.acceptedAndHandledInStatutoryLimit = .established) ∨
       (f.withinDeptJurisdiction = .negated ∧
        f.transferredToCompetentAndNotifiedInWriting = .established))) ∧
    ((art115ComplaintWhistleblowerModel.expected f).intakeAndRoutingValid = .negated ↔
      f.publishedEmailOrPhone = .negated ∨
      (f.withinDeptJurisdiction = .established ∧
       f.acceptedAndHandledInStatutoryLimit = .negated) ∨
      (f.withinDeptJurisdiction = .negated ∧
       f.transferredToCompetentAndNotifiedInWriting = .negated)) ∧
    ((art115ComplaintWhistleblowerModel.expected f).rewardAndConfidentialityValid = .established ↔
      (f.reportVerifiedTrue = .negated ∨ f.whistleblowerRewarded = .established) ∧
      f.reporterInfoKeptConfidential = .established) ∧
    ((art115ComplaintWhistleblowerModel.expected f).rewardAndConfidentialityValid = .negated ↔
      (f.reportVerifiedTrue = .established ∧ f.whistleblowerRewarded = .negated) ∨
      f.reporterInfoKeptConfidential = .negated) ∧
    ((art115ComplaintWhistleblowerModel.expected f).antiRetaliationValid = .established ↔
      f.employeeReportedOwnEnterprise = .negated ∨
      f.enterpriseRetaliatedAgainstReporter = .negated) ∧
    ((art115ComplaintWhistleblowerModel.expected f).antiRetaliationValid = .negated ↔
      f.employeeReportedOwnEnterprise = .established ∧
      f.enterpriseRetaliatedAgainstReporter = .established) := by
  rcases f with ⟨a, jur, acc, tr, ver, rew, conf, emp, ret⟩
  cases jur <;>
    simp [art115ComplaintWhistleblowerModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.and_eq_established_iff, fs_or_established_iff, fs_not_established_iff,
      fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第116条执法人员考核准入与不规范执法投诉核查输入。 -/
@[legal_model] structure Art116EnforcementStaffFacts where
  trainedAndAssessed : FactStatus
  hasRequiredKnowledgeAndAbility : FactStatus
  complaintFiledOnUnlawfulEnforcement : FactStatus
  verifiedAndNotifiedStaffDept : FactStatus
  deriving DecidableEq, Repr

/-- 第116条双输出：`(执法人员上岗适格——不具备知识和能力不得执法, 执法投诉核实通报合规)`。 -/
@[legal_model] structure Art116EnforcementStaffResult where
  eligibleForEnforcement : FactStatus
  complaintVerificationValid : FactStatus
  deriving DecidableEq, Repr

/-- 第116条：加强执法人员培训考核，不具备相应知识和能力不得从事食安执法；接到不规范执法投诉举报须核实并通报所在部门。 -/
@[legal_model] def art116EnforcementStaffModel :
    LegalModel (Art116EnforcementStaffFacts → Art116EnforcementStaffResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 116) "1"
    "县级以上人民政府食品安全监督管理等部门应当加强对执法人员食品安全法律、法规、标准和专业知识与执法能力等的培训，并组织考核。不具备相应知识和能力的，不得从事食品安全执法工作。").literalModel
    "执法人员须经培训考核且具备相应专业知识与执法能力方可从事食安执法；接到违法或不规范执法投诉举报的部门或监察机关须核实并向其所在部门通报。"
    "两款分项校验上岗资格与执法监督。"
    (fun f =>
      { eligibleForEnforcement := f.trainedAndAssessed.and f.hasRequiredKnowledgeAndAbility
        complaintVerificationValid :=
          f.complaintFiledOnUnlawfulEnforcement.not.or f.verifiedAndNotifiedStaffDept })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 116) "2"
        "食品生产经营者、食品行业协会、消费者协会等发现食品安全执法人员在执法过程中有违反法律、法规规定的行为以及不规范执法行为的，可以向本级或者上级人民政府食品安全监督管理等部门或者监察机关投诉、举报。接到投诉、举报的部门或者机关应当进行核实，并将经核实的情况向食品安全执法人员所在部门通报；涉嫌违法违纪的，按照本法和有关规定处理。")
        "第116条第2款规定执法违法不规范投诉核实通报与追责。"])

theorem art116_enforcement_staff_iff (f : Art116EnforcementStaffFacts) :
    ((art116EnforcementStaffModel.expected f).eligibleForEnforcement = .established ↔
      f.trainedAndAssessed = .established ∧ f.hasRequiredKnowledgeAndAbility = .established) ∧
    ((art116EnforcementStaffModel.expected f).eligibleForEnforcement = .negated ↔
      f.trainedAndAssessed = .negated ∨ f.hasRequiredKnowledgeAndAbility = .negated) ∧
    ((art116EnforcementStaffModel.expected f).complaintVerificationValid = .established ↔
      f.complaintFiledOnUnlawfulEnforcement = .negated ∨
      f.verifiedAndNotifiedStaffDept = .established) ∧
    ((art116EnforcementStaffModel.expected f).complaintVerificationValid = .negated ↔
      f.complaintFiledOnUnlawfulEnforcement = .established ∧
      f.verifiedAndNotifiedStaffDept = .negated) := by
  rcases f with ⟨a, b, c, d⟩
  simp [art116EnforcementStaffModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_or_established_iff, fs_not_established_iff,
    fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第117条政府及监管部门责任约谈核查输入。 -/
@[legal_model] structure Art117GovtInterviewFacts where
  deptMissedSystemicRiskOrHazard : FactStatus
  localGovtFailedDutyOrRegionalMajorHazard : FactStatus
  interviewConducted : FactStatus
  immediatelyRectifiedWork : FactStatus
  enteredIntoEvaluationRecord : FactStatus
  deriving DecidableEq, Repr

/-- 第117条三输出：`(本级政府可约谈部门主要负责人, 上级政府可约谈地方政府主要负责人, 被约谈后立即整改并纳入评议考核记录合规)`。 -/
@[legal_model] structure Art117GovtInterviewResult where
  sameLevelCanInterviewDeptHead : FactStatus
  higherGovtCanInterviewLocalGovtHead : FactStatus
  postInterviewRectificationAndRecordValid : FactStatus
  deriving DecidableEq, Repr

/-- 第117条：监管部门未及时发现系统性风险或消除隐患由本级政府约谈，地方政府失职未消区域重大隐患由上级政府约谈；被约谈方立即整改并纳入评议考核记录。 -/
@[legal_model] def art117GovtInterviewModel :
    LegalModel (Art117GovtInterviewFacts → Art117GovtInterviewResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 117) "1"
    "县级以上人民政府食品安全监督管理等部门未及时发现食品安全系统性风险，未及时消除监督管理区域内的食品安全隐患的，本级人民政府可以对其主要负责人进行责任约谈。").literalModel
    "本级政府约谈部门负责人与上级政府约谈地方政府负责人分设两套触发前提；一经约谈须立即整改并将约谈及整改情况纳入评议考核记录。"
    "衔接第7条评议考核责任制。"
    (fun f =>
      { sameLevelCanInterviewDeptHead := f.deptMissedSystemicRiskOrHazard
        higherGovtCanInterviewLocalGovtHead := f.localGovtFailedDutyOrRegionalMajorHazard
        postInterviewRectificationAndRecordValid := f.interviewConducted.not.or
          (f.immediatelyRectifiedWork.and f.enteredIntoEvaluationRecord) })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 117) "2"
        "地方人民政府未履行食品安全职责，未及时消除区域性重大食品安全隐患的，上级人民政府可以对其主要负责人进行责任约谈。")
        "第117条第2款规定上级政府约谈地方政府主要负责人。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 117) "3"
        "被约谈的食品安全监督管理等部门、地方人民政府应当立即采取措施，对食品安全监督管理工作进行整改。")
        "第117条第3款规定被约谈方立即整改义务。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 117) "4"
        "责任约谈情况和整改情况应当纳入地方人民政府和有关部门食品安全监督管理工作评议、考核记录。")
        "第117条第4款规定纳入评议考核记录。"])

theorem art117_govt_interview_iff (f : Art117GovtInterviewFacts) :
    ((art117GovtInterviewModel.expected f).sameLevelCanInterviewDeptHead = .established ↔
      f.deptMissedSystemicRiskOrHazard = .established) ∧
    ((art117GovtInterviewModel.expected f).sameLevelCanInterviewDeptHead = .negated ↔
      f.deptMissedSystemicRiskOrHazard = .negated) ∧
    ((art117GovtInterviewModel.expected f).higherGovtCanInterviewLocalGovtHead = .established ↔
      f.localGovtFailedDutyOrRegionalMajorHazard = .established) ∧
    ((art117GovtInterviewModel.expected f).higherGovtCanInterviewLocalGovtHead = .negated ↔
      f.localGovtFailedDutyOrRegionalMajorHazard = .negated) ∧
    ((art117GovtInterviewModel.expected f).postInterviewRectificationAndRecordValid = .established ↔
      f.interviewConducted = .negated ∨
      (f.immediatelyRectifiedWork = .established ∧
       f.enteredIntoEvaluationRecord = .established)) ∧
    ((art117GovtInterviewModel.expected f).postInterviewRectificationAndRecordValid = .negated ↔
      f.interviewConducted = .established ∧
      (f.immediatelyRectifiedWork = .negated ∨
       f.enteredIntoEvaluationRecord = .negated)) := by
  rcases f with ⟨a, b, c, d, e⟩
  simp [art117GovtInterviewModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_or_established_iff, fs_not_established_iff,
    fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第118条信息公布类别。 -/
@[legal_model, legal_non_action] inductive FoodSafetyInfoCategory where
  | nationalOverallOrCouncilUnified
  | riskWarningOrMajorAccident
  | dailySupervisionInfo
  deriving DecidableEq, Repr

/-- 第118条公布主体层级。 -/
@[legal_model, legal_non_action] inductive InfoPublisherLevel where
  | stateCouncilFoodSafetyAdmin
  | provincialFoodSafetyAdmin
  | countyOrAboveFoodSafetyOrAgriDept
  | unauthorizedEntity
  deriving DecidableEq, Repr

/-- 第118条食品安全信息统一公布制度核查输入。 -/
@[legal_model] structure Art118InfoPublicationFacts where
  category : FoodSafetyInfoCategory
  publisher : InfoPublisherLevel
  impactLimitedToSpecificRegion : FactStatus
  authorizedByLaw : FactStatus
  accurateTimelyWithNecessaryExplanation : FactStatus
  deriving DecidableEq, Repr

/-- 第118条：统一公布信息专属国务院食安监管部门，但影响限于特定区域的风险警示与重大事故信息可由省级食安监管部门公布；未经授权不得发布；公布须准确及时并作必要解释说明。 -/
@[legal_model] def art118InfoPublicationModel :
    LegalModel (Art118InfoPublicationFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 118) "1"
    "国家建立统一的食品安全信息平台，实行食品安全信息统一公布制度。国家食品安全总体情况、食品安全风险警示信息、重大食品安全事故及其调查处理信息和国务院确定需要统一公布的其他信息由国务院食品安全监督管理部门统一公布。食品安全风险警示信息和重大食品安全事故及其调查处理信息的影响限于特定区域的，也可以由有关省、自治区、直辖市人民政府食品安全监督管理部门公布。未经授权不得发布上述信息。").literalModel
    "严格区分国家总体/指定统一信息（仅国务院食安监管部门发布）、风险警示与重大事故信息（国务院或影响限于特定区域时省级食安监管部门发布）及日常监管信息（县级以上食安或农业部门依职权发布）；未经授权发布一律否定，且全部发布须准确及时并作必要说明。"
    "精确锁定省级公布仅限“风险警示信息或重大事故信息”且“影响限于特定区域”双条件。"
    (fun f =>
      let pubOk : FactStatus :=
        match f.category, f.publisher with
        | .nationalOverallOrCouncilUnified, .stateCouncilFoodSafetyAdmin => .established
        | .riskWarningOrMajorAccident, .stateCouncilFoodSafetyAdmin => .established
        | .riskWarningOrMajorAccident, .provincialFoodSafetyAdmin => f.impactLimitedToSpecificRegion
        | .dailySupervisionInfo, .stateCouncilFoodSafetyAdmin => .established
        | .dailySupervisionInfo, .provincialFoodSafetyAdmin => .established
        | .dailySupervisionInfo, .countyOrAboveFoodSafetyOrAgriDept => .established
        | _, _ => .negated
      FactStatus.all [pubOk, f.authorizedByLaw, f.accurateTimelyWithNecessaryExplanation])
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 118) "2"
        "县级以上人民政府食品安全监督管理、农业行政部门依据各自职责公布食品安全日常监督管理信息。")
        "第118条第2款规定日常监管信息公布主体。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 118) "3"
        "公布食品安全信息，应当做到准确、及时，并进行必要的解释说明，避免误导消费者和社会舆论。")
        "第118条第3款规定准确及时与必要解释说明要求。"])

theorem art118_info_publication_iff (f : Art118InfoPublicationFacts) :
    (art118InfoPublicationModel.expected f = .established ↔
      f.authorizedByLaw = .established ∧
      f.accurateTimelyWithNecessaryExplanation = .established ∧
      ((f.category = .nationalOverallOrCouncilUnified ∧
        f.publisher = .stateCouncilFoodSafetyAdmin) ∨
       (f.category = .riskWarningOrMajorAccident ∧
        (f.publisher = .stateCouncilFoodSafetyAdmin ∨
         (f.publisher = .provincialFoodSafetyAdmin ∧
          f.impactLimitedToSpecificRegion = .established))) ∨
       (f.category = .dailySupervisionInfo ∧ f.publisher ≠ .unauthorizedEntity))) ∧
    (art118InfoPublicationModel.expected f = .negated ↔
      f.authorizedByLaw = .negated ∨
      f.accurateTimelyWithNecessaryExplanation = .negated ∨
      (f.category = .nationalOverallOrCouncilUnified ∧
       f.publisher ≠ .stateCouncilFoodSafetyAdmin) ∨
      (f.category = .riskWarningOrMajorAccident ∧
       ((f.publisher = .provincialFoodSafetyAdmin ∧
         f.impactLimitedToSpecificRegion = .negated) ∨
        f.publisher = .countyOrAboveFoodSafetyOrAgriDept ∨
        f.publisher = .unauthorizedEntity)) ∨
      (f.category = .dailySupervisionInfo ∧ f.publisher = .unauthorizedEntity)) := by
  rcases f with ⟨cat, pub, reg, auth, acc⟩
  cases cat <;> cases pub <;> cases reg <;> cases auth <;> cases acc <;> decide

@[legal_model] def art118InfoCategoryListModel : LegalModel (List FoodSafetyInfoCategory) :=
  art118InfoPublicationModel.withExpected
    [.nationalOverallOrCouncilUnified, .riskWarningOrMajorAccident, .dailySupervisionInfo]

@[legal_model] def art118InfoCategoryMapping : EnumerationMapping art118InfoCategoryListModel :=
  art118InfoCategoryListModel.mapAtoms
    [("国家食品安全总体情况", .nationalOverallOrCouncilUnified),
     ("食品安全风险警示信息和重大食品安全事故及其调查处理信息", .riskWarningOrMajorAccident),
     ("食品安全日常监督管理信息", .dailySupervisionInfo)]

@[legal_model] def art118PublisherLevelListModel : LegalModel (List InfoPublisherLevel) :=
  art118InfoPublicationModel.withExpected
    [.stateCouncilFoodSafetyAdmin, .provincialFoodSafetyAdmin,
     .countyOrAboveFoodSafetyOrAgriDept, .unauthorizedEntity]

@[legal_model] def art118PublisherLevelMapping : EnumerationMapping art118PublisherLevelListModel :=
  art118PublisherLevelListModel.mapAtoms
    [("国务院食品安全监督管理部门", .stateCouncilFoodSafetyAdmin),
     ("省、自治区、直辖市人民政府食品安全监督管理部门", .provincialFoodSafetyAdmin),
     ("县级以上人民政府食品安全监督管理、农业行政部门", .countyOrAboveFoodSafetyOrAgriDept),
     ("未经授权", .unauthorizedEntity)]

/-- 第119条统一公布信息上报与三部门互通核查输入。 -/
@[legal_model] structure Art119InfoReportingFacts where
  learnedUnifiedReleaseInfo : FactStatus
  reportedToSuperiorThenImmediatelyCentral : FactStatus
  directReportNecessary : FactStatus
  directlyReportedToStateCouncilAdmin : FactStatus
  mutualNoticeAmongFoodSafetyHealthAgri : FactStatus
  deriving DecidableEq, Repr

/-- 第119条：获知需统一公布信息逐级上报至国务院食安监管部门（必要时直报），且食安、卫生、农业部门相互通报信息。 -/
@[legal_model] def art119InfoReportingModel : LegalModel (Art119InfoReportingFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 119) "1"
    "县级以上地方人民政府食品安全监督管理、卫生行政、农业行政部门获知本法规定需要统一公布的信息，应当向上级主管部门报告，由上级主管部门立即报告国务院食品安全监督管理部门；必要时，可以直接向国务院食品安全监督管理部门报告。").literalModel
    "地方三部门获知须统一公布信息须逐级上报（必要时可直报国务院食安监管部门），同时同级三部门之间须常态相互通报获知的食安信息。"
    "逐级上报与必要时直报为合法并行途径。"
    (fun f =>
      let upwardOk := f.reportedToSuperiorThenImmediatelyCentral.or
        (f.directReportNecessary.and f.directlyReportedToStateCouncilAdmin)
      (f.learnedUnifiedReleaseInfo.not.or upwardOk).and f.mutualNoticeAmongFoodSafetyHealthAgri)
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 119) "2"
        "县级以上人民政府食品安全监督管理、卫生行政、农业行政部门应当相互通报获知的食品安全信息。")
        "第119条第2款规定三部门相互通报获知的食品安全信息。"])

theorem art119_info_reporting_iff (f : Art119InfoReportingFacts) :
    (art119InfoReportingModel.expected f = .established ↔
      (f.learnedUnifiedReleaseInfo = .negated ∨
       f.reportedToSuperiorThenImmediatelyCentral = .established ∨
       (f.directReportNecessary = .established ∧
        f.directlyReportedToStateCouncilAdmin = .established)) ∧
      f.mutualNoticeAmongFoodSafetyHealthAgri = .established) ∧
    (art119InfoReportingModel.expected f = .negated ↔
      (f.learnedUnifiedReleaseInfo = .established ∧
       f.reportedToSuperiorThenImmediatelyCentral = .negated ∧
       (f.directReportNecessary = .negated ∨
        f.directlyReportedToStateCouncilAdmin = .negated)) ∨
      f.mutualNoticeAmongFoodSafetyHealthAgri = .negated) := by
  rcases f with ⟨a, b, c, d, e⟩
  simp [art119InfoReportingModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_or_established_iff, fs_not_established_iff,
    fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第120条禁止编造散布虚假信息与误导信息核实澄清核查输入。 -/
@[legal_model] structure Art120FalseInfoControlFacts where
  fabricatedOrSpreadFalseFoodSafetyInfo : FactStatus
  misleadingInfoDetectedByRegulator : FactStatus
  regulatorImmediatelyVerifiedAndPublished : FactStatus
  deriving DecidableEq, Repr

/-- 第120条双输出：`(未违反禁编造散布虚假信息禁令, 发现误导信息立即核实分析并公布结果合规)`。 -/
@[legal_model] structure Art120FalseInfoControlResult where
  noFalseInfoViolation : FactStatus
  regulatorVerificationValid : FactStatus
  deriving DecidableEq, Repr

/-- 第120条：任何单位和个人不得编造、散布虚假食品安全信息；监管部门发现可能误导公众的信息须立即组织核实分析并及时公布结果。 -/
@[legal_model] def art120FalseInfoControlModel :
    LegalModel (Art120FalseInfoControlFacts → Art120FalseInfoControlResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 120) "2"
    "县级以上人民政府食品安全监督管理部门发现可能误导消费者和社会舆论的食品安全信息，应当立即组织有关部门、专业机构、相关食品生产经营者等进行核实、分析，并及时公布结果。").literalModel
    "任何单位和个人严禁编造散布虚假食安信息（衔接第141条责任）；县级以上食安监管部门发现可能误导公众的信息时须立即组织核实分析并及时公布结果。"
    "两款分项输出禁止性义务与监管澄清职责。"
    (fun f =>
      { noFalseInfoViolation := f.fabricatedOrSpreadFalseFoodSafetyInfo.not
        regulatorVerificationValid :=
          f.misleadingInfoDetectedByRegulator.not.or f.regulatorImmediatelyVerifiedAndPublished })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 120) "1" "任何单位和个人不得编造、散布虚假食品安全信息。")
        "第120条第1款禁止编造散布虚假食品安全信息。"])

theorem art120_false_info_control_iff (f : Art120FalseInfoControlFacts) :
    ((art120FalseInfoControlModel.expected f).noFalseInfoViolation = .established ↔
      f.fabricatedOrSpreadFalseFoodSafetyInfo = .negated) ∧
    ((art120FalseInfoControlModel.expected f).noFalseInfoViolation = .negated ↔
      f.fabricatedOrSpreadFalseFoodSafetyInfo = .established) ∧
    ((art120FalseInfoControlModel.expected f).regulatorVerificationValid = .established ↔
      f.misleadingInfoDetectedByRegulator = .negated ∨
      f.regulatorImmediatelyVerifiedAndPublished = .established) ∧
    ((art120FalseInfoControlModel.expected f).regulatorVerificationValid = .negated ↔
      f.misleadingInfoDetectedByRegulator = .established ∧
      f.regulatorImmediatelyVerifiedAndPublished = .negated) := by
  rcases f with ⟨a, b, c⟩
  simp [art120FalseInfoControlModel, LawSource.SourceText.literalModel, LegalModel.literal,
    fs_or_established_iff, fs_not_established_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第121条行刑双向衔接与技术协助核查输入。 -/
@[legal_model] structure Art121CriminalAdminBridgeFacts where
  adminFoundSuspectedCrime : FactStatus
  adminTimelyTransferredToPolice : FactStatus
  policeReviewedAndFiledIfCriminalFacts : FactStatus
  policeFoundNoOrMinorCrimeButAdminLiability : FactStatus
  policeReverseTransferredToAdminAndSupervisory : FactStatus
  policeRequestedTestOpinionOrDisposalHelp : FactStatus
  deptsTimelyProvidedAssistance : FactStatus
  deriving DecidableEq, Repr

/-- 第121条三输出：`(行移刑合规, 刑移行反向衔接合规, 检验认定与无害化处理协助合规)`。 -/
@[legal_model] structure Art121CriminalAdminBridgeResult where
  adminToPoliceValid : FactStatus
  policeToAdminReverseValid : FactStatus
  technicalAssistanceValid : FactStatus
  deriving DecidableEq, Repr

/-- 第121条：涉嫌犯罪及时移送公安并审查立案；无犯罪事实或显著轻微不追刑责但应追行政责的反向移送监管与监察机关；公安商请检验认定与无害化处理相关部门及时协助。 -/
@[legal_model] def art121CriminalAdminBridgeModel :
    LegalModel (Art121CriminalAdminBridgeFacts → Art121CriminalAdminBridgeResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 121) "1"
    "县级以上人民政府食品安全监督管理等部门发现涉嫌食品安全犯罪的，应当按照有关规定及时将案件移送公安机关。对移送的案件，公安机关应当及时审查；认为有犯罪事实需要追究刑事责任的，应当立案侦查。").literalModel
    "构建行移刑、刑移行（含监察机关）及检验认定与无害化处理协助三轨行刑衔接闭环。"
    "三款衔接通道各自独立触发并核验。"
    (fun f =>
      { adminToPoliceValid := f.adminFoundSuspectedCrime.not.or
          (f.adminTimelyTransferredToPolice.and f.policeReviewedAndFiledIfCriminalFacts)
        policeToAdminReverseValid :=
          f.policeFoundNoOrMinorCrimeButAdminLiability.not.or
            f.policeReverseTransferredToAdminAndSupervisory
        technicalAssistanceValid :=
          f.policeRequestedTestOpinionOrDisposalHelp.not.or f.deptsTimelyProvidedAssistance })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 121) "2"
        "公安机关在食品安全犯罪案件侦查过程中认为没有犯罪事实，或者犯罪事实显著轻微，不需要追究刑事责任，但依法应当追究行政责任的，应当及时将案件移送食品安全监督管理等部门和监察机关，有关部门应当依法处理。")
        "第121条第2款规定公安反向移送行政与监察机关。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 121) "3"
        "公安机关商请食品安全监督管理、生态环境等部门提供检验结论、认定意见以及对涉案物品进行无害化处理等协助的，有关部门应当及时提供，予以协助。")
        "第121条第3款规定相关部门检验认定及无害化处理协助义务。"])

theorem art121_criminal_admin_bridge_iff (f : Art121CriminalAdminBridgeFacts) :
    ((art121CriminalAdminBridgeModel.expected f).adminToPoliceValid = .established ↔
      f.adminFoundSuspectedCrime = .negated ∨
      (f.adminTimelyTransferredToPolice = .established ∧
       f.policeReviewedAndFiledIfCriminalFacts = .established)) ∧
    ((art121CriminalAdminBridgeModel.expected f).adminToPoliceValid = .negated ↔
      f.adminFoundSuspectedCrime = .established ∧
      (f.adminTimelyTransferredToPolice = .negated ∨
       f.policeReviewedAndFiledIfCriminalFacts = .negated)) ∧
    ((art121CriminalAdminBridgeModel.expected f).policeToAdminReverseValid = .established ↔
      f.policeFoundNoOrMinorCrimeButAdminLiability = .negated ∨
      f.policeReverseTransferredToAdminAndSupervisory = .established) ∧
    ((art121CriminalAdminBridgeModel.expected f).policeToAdminReverseValid = .negated ↔
      f.policeFoundNoOrMinorCrimeButAdminLiability = .established ∧
      f.policeReverseTransferredToAdminAndSupervisory = .negated) ∧
    ((art121CriminalAdminBridgeModel.expected f).technicalAssistanceValid = .established ↔
      f.policeRequestedTestOpinionOrDisposalHelp = .negated ∨
      f.deptsTimelyProvidedAssistance = .established) ∧
    ((art121CriminalAdminBridgeModel.expected f).technicalAssistanceValid = .negated ↔
      f.policeRequestedTestOpinionOrDisposalHelp = .established ∧
      f.deptsTimelyProvidedAssistance = .negated) := by
  rcases f with ⟨a, b, c, d, e, g, h⟩
  simp [art121CriminalAdminBridgeModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_or_established_iff, fs_not_established_iff,
    fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

end CnLaw.Semantics.Administrative.FoodSafety.AccidentsAndSupervision
