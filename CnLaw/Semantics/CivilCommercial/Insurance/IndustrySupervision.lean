import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.CivilCommercial.Insurance.Common

/-!
# 《中华人民共和国保险法》第六章保险业监督管理（第133至157条）

- **正式法名**：《中华人民共和国保险法》（全国目录 `cn_03_010`）
- **版本与施行**：2015 年 4 月 24 日第三次修正并施行（逐字核对固定镜像
  `lexifina/china-law@8cfb75cfc5/法律/保险法`，共 25 条，全部属于未覆盖目标条款）。
- **已建模条款**（25 条）：第 133 条依法公开公正监管原则、第 134 条监管规章制定权、
  第 135 条险种条款费率审批制与备案制双轨分流、第 136 条违规条款费率停用限改与禁报新产品、
  第 137 条偿付能力监管体系监控、第 138 条偿付能力不足重点监管与十项纠偏措施（含明列词表映射）、
  第 139 条准备金/再保险/资金运用违规限期改正与调整负责人、第 140 至 143 条整顿组设立公告、日常监督、原有业务延续与暂停及终止公告、
  第 144 至 147 条接管事由与债权债务不变原则、接管公告、**精确公历二年最长接管上限（`Ymd.addYearsClamped? 2`）**及恢复终止公告、
  第 148 条整顿接管期间申请重整或破产清算、第 149 条依法撤销公告及组织清算组、
  第 150 条股东及实控人限期报送信息、第 151 条违规关联交易股东限权与拒不改正强制转让股权、
  第 152 条董监高监管谈话、第 153 条重大风险期间阻止出境与司法查封财产、
  **第 154 条七项监督检查调查措施（含明列词表映射）、分层审批不对称（第1/2/5项机构负责人、第6项国务院保监机构负责人、第7项主要负责人加法院申请、第3/4项无须负责人审批）与不足二人或未出示证件通知书拒绝权**、
  第 155 条被检查调查配合义务、第 156 条监管人员忠于职守与商业秘密保密、第 157 条金融监管信息共享与部门配合。
-/

namespace CnLaw.Semantics.CivilCommercial.InsuranceLawDisjoint.IndustrySupervision

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.LegalModel CnLaw.Interpretation
open CnLaw.Semantics.CivilCommercial.InsuranceLawDisjoint

/-- 第133条：保险业监管职责与依法、公开、公正原则。 -/
@[legal_model] structure Art133Facts where
  actsWithinStatutoryAndStateCouncilDuties : FactStatus
  followsLawfulOpenImpartialPrinciples : FactStatus
  protectsMarketOrderAndClaimantRights : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art133SupervisionPrinciples : LegalModel (Art133Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 133) "1"
      "保险监督管理机构依照本法和国务院规定的职责，遵循依法、公开、公正的原则，对保险业实施监督管理，维护保险市场秩序，保护投保人、被保险人和受益人的合法权益。")
    "保险监管机构须依照法定与国务院职责，遵循依法、公开、公正原则实施监管并维护市场秩序与投保人、被保险人、受益人合法权益。"
    "监管工作人员廉洁与保密纪律另由第156条规范。"
    (fun f => fsAnd3 f.actsWithinStatutoryAndStateCouncilDuties
      f.followsLawfulOpenImpartialPrinciples f.protectsMarketOrderAndClaimantRights)
    (externalFacts := ["是否依职责履职、遵循依法公开公正原则及维护市场秩序与当事人权益"])

theorem art133_supervision_principles_full_spec (f : Art133Facts) :
    (art133SupervisionPrinciples.expected f = .established ↔
      f.actsWithinStatutoryAndStateCouncilDuties = .established ∧
      f.followsLawfulOpenImpartialPrinciples = .established ∧
      f.protectsMarketOrderAndClaimantRights = .established) ∧
    (art133SupervisionPrinciples.expected f = .negated ↔
      f.actsWithinStatutoryAndStateCouncilDuties = .negated ∨
      f.followsLawfulOpenImpartialPrinciples = .negated ∨
      f.protectsMarketOrderAndClaimantRights = .negated) := by
  simp [art133SupervisionPrinciples, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-- 第134条：国务院保险监管机构依照法律、行政法规制定并发布监管规章。 -/
@[legal_model] structure Art134Facts where
  issuedByStateCouncilInsuranceRegulator : FactStatus
  conformsToLawsAndAdminRegs : FactStatus
  promulgatedAsSupervisionRule : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art134RegulatoryRulemaking : LegalModel (Art134Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 134) "1"
      "国务院保险监督管理机构依照法律、行政法规制定并发布有关保险业监督管理的规章。")
    "监管规章须由国务院保险监督管理机构依照法律和行政法规制定并发布（派出机构不享有部门规章制定权）。"
    "部门规章制定程序另衔接《立法法》。"
    (fun f => fsAnd3 f.issuedByStateCouncilInsuranceRegulator f.conformsToLawsAndAdminRegs
      f.promulgatedAsSupervisionRule)
    (externalFacts := ["制定主体、是否符合法律行政法规及是否作为规章发布"])

theorem art134_rulemaking_full_spec (f : Art134Facts) :
    (art134RegulatoryRulemaking.expected f = .established ↔
      f.issuedByStateCouncilInsuranceRegulator = .established ∧
      f.conformsToLawsAndAdminRegs = .established ∧
      f.promulgatedAsSupervisionRule = .established) ∧
    (art134RegulatoryRulemaking.expected f = .negated ↔
      f.issuedByStateCouncilInsuranceRegulator = .negated ∨
      f.conformsToLawsAndAdminRegs = .negated ∨
      f.promulgatedAsSupervisionRule = .negated) := by
  simp [art134RegulatoryRulemaking, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-- 第135条：保险条款和费率审批制（社会公众利益/强制/新开发人寿）与备案制（其他险种）双轨分流。 -/
@[legal_model] structure Art135Facts where
  involvesPublicInterestCompulsoryOrNewLifeLine : FactStatus
  approvedByStateCouncilRegulator : FactStatus
  filedWithInsuranceRegulator : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art135Outcome where
  requiresApprovalTrack : FactStatus
  requiresFilingTrack : FactStatus
  productComplianceMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art135ClausesAndRatesTracks : LegalModel (Art135Facts → Art135Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 135) "1"
      "关系社会公众利益的保险险种、依法实行强制保险的险种和新开发的人寿保险险种等的保险条款和保险费率，应当报国务院保险监督管理机构批准。国务院保险监督管理机构审批时，应当遵循保护社会公众利益和防止不正当竞争的原则。其他保险险种的保险条款和保险费率，应当报保险监督管理机构备案。")
    "关系社会公众利益、依法强制或新开发人寿险种须报国务院保险监管机构批准；其他险种报保险监管机构备案。"
    "未按规定报批处罚见第164条第（七）项，未报备处罚见第169条第（二）项，未按批准或备案条款费率使用处罚见第170条第（三）项。"
    (fun f =>
      let appTrack := f.involvesPublicInterestCompulsoryOrNewLifeLine
      let fileTrack := appTrack.not
      let ok := (appTrack.and f.approvedByStateCouncilRegulator).or
        (fileTrack.and f.filedWithInsuranceRegulator)
      ⟨appTrack, fileTrack, ok⟩)
    (supporting := [.related
      (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 135) "2"
        "保险条款和保险费率审批、备案的具体办法，由国务院保险监督管理机构依照前款规定制定。")
      "第135条第2款审批备案具体办法授权"])
    (externalFacts := ["是否属应审批险种、是否已获批准及是否已办理备案"])

theorem art135_clauses_rates_tracks_full_spec (f : Art135Facts) :
    ((art135ClausesAndRatesTracks.expected f).requiresApprovalTrack = .established ↔
      f.involvesPublicInterestCompulsoryOrNewLifeLine = .established) ∧
    ((art135ClausesAndRatesTracks.expected f).requiresApprovalTrack = .negated ↔
      f.involvesPublicInterestCompulsoryOrNewLifeLine = .negated) ∧
    ((art135ClausesAndRatesTracks.expected f).requiresFilingTrack = .established ↔
      f.involvesPublicInterestCompulsoryOrNewLifeLine = .negated) ∧
    ((art135ClausesAndRatesTracks.expected f).requiresFilingTrack = .negated ↔
      f.involvesPublicInterestCompulsoryOrNewLifeLine = .established) ∧
    ((art135ClausesAndRatesTracks.expected f).productComplianceMet = .established ↔
      (f.involvesPublicInterestCompulsoryOrNewLifeLine = .established ∧
       f.approvedByStateCouncilRegulator = .established) ∨
      (f.involvesPublicInterestCompulsoryOrNewLifeLine = .negated ∧
       f.filedWithInsuranceRegulator = .established)) ∧
    ((art135ClausesAndRatesTracks.expected f).productComplianceMet = .negated ↔
      (f.involvesPublicInterestCompulsoryOrNewLifeLine = .negated ∨
       f.approvedByStateCouncilRegulator = .negated) ∧
      (f.involvesPublicInterestCompulsoryOrNewLifeLine = .established ∨
       f.filedWithInsuranceRegulator = .negated)) := by
  simp [art135ClausesAndRatesTracks, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第136条：违规条款费率责令停用、限期修改及情节严重时一定期限内禁止申报新条款费率。 -/
@[legal_model] structure Art136Facts where
  clausesOrRatesViolateLawOrRules : FactStatus
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art136Outcome where
  orderStopUseAndAmend : FactStatus
  mayBanNewFilingsTemporarily : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art136IllegalClausesRemedies : LegalModel (Art136Facts → Art136Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 136) "1"
      "保险公司使用的保险条款和保险费率违反法律、行政法规或者国务院保险监督管理机构的有关规定的，由保险监督管理机构责令停止使用，限期修改；情节严重的，可以在一定期限内禁止申报新的保险条款和保险费率。")
    "使用违规条款费率的，须责令停用并限期修改；情节严重的，可并处一定期限内禁止申报新条款费率。"
    "一定期限的具体月数由监管机关裁量确定。"
    (fun f =>
      ⟨f.clausesOrRatesViolateLawOrRules,
       f.clausesOrRatesViolateLawOrRules.and f.seriousCircumstances⟩)
    (externalFacts := ["条款费率是否违规及是否情节严重"])

theorem art136_illegal_clauses_full_spec (f : Art136Facts) :
    ((art136IllegalClausesRemedies.expected f).orderStopUseAndAmend = .established ↔
      f.clausesOrRatesViolateLawOrRules = .established) ∧
    ((art136IllegalClausesRemedies.expected f).orderStopUseAndAmend = .negated ↔
      f.clausesOrRatesViolateLawOrRules = .negated) ∧
    ((art136IllegalClausesRemedies.expected f).mayBanNewFilingsTemporarily = .established ↔
      f.clausesOrRatesViolateLawOrRules = .established ∧ f.seriousCircumstances = .established) ∧
    ((art136IllegalClausesRemedies.expected f).mayBanNewFilingsTemporarily = .negated ↔
      f.clausesOrRatesViolateLawOrRules = .negated ∨ f.seriousCircumstances = .negated) := by
  simp [art136IllegalClausesRemedies, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第137条：建立健全偿付能力监管体系并实施监控。 -/
@[legal_model] structure Art137Facts where
  establishedSolvencySupervisionSystem : FactStatus
  monitorsCompanySolvency : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art137SolvencyMonitoringSystem : LegalModel (Art137Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 137) "1"
      "国务院保险监督管理机构应当建立健全保险公司偿付能力监管体系，对保险公司的偿付能力实施监控。")
    "国务院保险监管机构负有建立健全偿付能力监管体系并持续监控各保险公司偿付能力的职责。"
    "偿付能力最低数额标准见第101条，不足时的干预措施见第138条。"
    (fun f => f.establishedSolvencySupervisionSystem.and f.monitorsCompanySolvency)
    (externalFacts := ["是否建立健全偿付能力监管体系并实施监控"])

theorem art137_solvency_monitoring_full_spec (f : Art137Facts) :
    (art137SolvencyMonitoringSystem.expected f = .established ↔
      f.establishedSolvencySupervisionSystem = .established ∧
      f.monitorsCompanySolvency = .established) ∧
    (art137SolvencyMonitoringSystem.expected f = .negated ↔
      f.establishedSolvencySupervisionSystem = .negated ∨
      f.monitorsCompanySolvency = .negated) := by
  simp [art137SolvencyMonitoringSystem, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第138条明列的偿付能力不足保险公司十项监管干预措施。 -/
@[legal_model, legal_non_action] inductive Art138SolvencyMeasure where
  | increaseCapitalOrReinsure
  | restrictBusinessScope
  | restrictShareholderDividends
  | restrictFixedAssetsOrExpenses
  | restrictFundUseFormsAndRatios
  | restrictNewBranches
  | auctionBadAssetsOrTransferBusiness
  | capExecutiveCompensation
  | restrictCommercialAdvertising
  | stopAcceptingNewBusiness
  deriving DecidableEq, Repr

@[legal_model] def art138SolvencyMeasures : LegalModel (List Art138SolvencyMeasure) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 138) "1"
      "对偿付能力不足的保险公司，国务院保险监督管理机构应当将其列为重点监管对象，并可以根据具体情况采取下列措施：\n（一）责令增加资本金、办理再保险；\n（二）限制业务范围；\n（三）限制向股东分红；\n（四）限制固定资产购置或者经营费用规模；\n（五）限制资金运用的形式、比例；\n（六）限制增设分支机构；\n（七）责令拍卖不良资产、转让保险业务；\n（八）限制董事、监事、高级管理人员的薪酬水平；\n（九）限制商业性广告；\n（十）责令停止接受新业务。")
    "第138条完整明列国务院保险监管机构针对偿付能力不足保险公司可酌情采取的十项监管措施。"
    "列为重点监管对象为羁束义务（应当），十项具体措施为裁量授权（可以根据具体情况采取）。"
    [.increaseCapitalOrReinsure, .restrictBusinessScope, .restrictShareholderDividends,
     .restrictFixedAssetsOrExpenses, .restrictFundUseFormsAndRatios, .restrictNewBranches,
     .auctionBadAssetsOrTransferBusiness, .capExecutiveCompensation,
     .restrictCommercialAdvertising, .stopAcceptingNewBusiness]

@[legal_model] def art138SolvencyMeasuresMap : EnumerationMapping art138SolvencyMeasures :=
  art138SolvencyMeasures.mapAtoms
    [("责令增加资本金、办理再保险", .increaseCapitalOrReinsure),
     ("限制业务范围", .restrictBusinessScope),
     ("限制向股东分红", .restrictShareholderDividends),
     ("限制固定资产购置或者经营费用规模", .restrictFixedAssetsOrExpenses),
     ("限制资金运用的形式、比例", .restrictFundUseFormsAndRatios),
     ("限制增设分支机构", .restrictNewBranches),
     ("责令拍卖不良资产、转让保险业务", .auctionBadAssetsOrTransferBusiness),
     ("限制董事、监事、高级管理人员的薪酬水平", .capExecutiveCompensation),
     ("限制商业性广告", .restrictCommercialAdvertising),
     ("责令停止接受新业务", .stopAcceptingNewBusiness)]

@[legal_model] structure Art138Facts where
  solvencyInsufficient : FactStatus
  designatedAsKeySupervisionTarget : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art138Outcome where
  mustBeKeySupervisionTarget : FactStatus
  tenDiscretionaryMeasuresAvailable : FactStatus
  keySupervisionObligationMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art138SolvencyDeficiencyAction : LegalModel (Art138Facts → Art138Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 138) "1"
      "对偿付能力不足的保险公司，国务院保险监督管理机构应当将其列为重点监管对象，并可以根据具体情况采取下列措施：\n（一）责令增加资本金、办理再保险；\n（二）限制业务范围；\n（三）限制向股东分红；\n（四）限制固定资产购置或者经营费用规模；\n（五）限制资金运用的形式、比例；\n（六）限制增设分支机构；\n（七）责令拍卖不良资产、转让保险业务；\n（八）限制董事、监事、高级管理人员的薪酬水平；\n（九）限制商业性广告；\n（十）责令停止接受新业务。")
    "偿付能力不足时，国务院保险监管机构必须将其列为重点监管对象，并依法取得采取十项监管措施的裁量权。"
    "偿付能力严重不足时可进一步依第144条接管。"
    (fun f =>
      ⟨f.solvencyInsufficient,
       f.solvencyInsufficient,
       f.solvencyInsufficient.not.or f.designatedAsKeySupervisionTarget⟩)
    (externalFacts := ["公司是否偿付能力不足及监管机构是否已将其列为重点监管对象"])

theorem art138_solvency_deficiency_full_spec (f : Art138Facts) :
    ((art138SolvencyDeficiencyAction.expected f).mustBeKeySupervisionTarget = .established ↔
      f.solvencyInsufficient = .established) ∧
    ((art138SolvencyDeficiencyAction.expected f).mustBeKeySupervisionTarget = .negated ↔
      f.solvencyInsufficient = .negated) ∧
    ((art138SolvencyDeficiencyAction.expected f).tenDiscretionaryMeasuresAvailable = .established ↔
      f.solvencyInsufficient = .established) ∧
    ((art138SolvencyDeficiencyAction.expected f).tenDiscretionaryMeasuresAvailable = .negated ↔
      f.solvencyInsufficient = .negated) ∧
    ((art138SolvencyDeficiencyAction.expected f).keySupervisionObligationMet = .established ↔
      f.solvencyInsufficient = .negated ∨ f.designatedAsKeySupervisionTarget = .established) ∧
    ((art138SolvencyDeficiencyAction.expected f).keySupervisionObligationMet = .negated ↔
      f.solvencyInsufficient = .established ∧ f.designatedAsKeySupervisionTarget = .negated) := by
  simp [art138SolvencyDeficiencyAction, LegalModel.literal, fs_or_eq_established_iff,
    fs_or_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第139条：未提/结转准备金、未办理再保险或严重违规资金运用的限期改正与调整负责人。 -/
@[legal_model] structure Art139Facts where
  failedReservesExtractionOrCarryforward : FactStatus
  failedStatutoryReinsurance : FactStatus
  seriouslyViolatedFundUtilizationRules : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art139CorrectiveOrderTrigger : LegalModel (Art139Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 139) "1"
      "保险公司未依照本法规定提取或者结转各项责任准备金，或者未依照本法规定办理再保险，或者严重违反本法关于资金运用的规定的，由保险监督管理机构责令限期改正，并可以责令调整负责人及有关管理人员。")
    "存在未按规定提取结转准备金、未按规定办理再保险或严重违反资金运用规定之一的，触发限期改正及可责令调整负责人/管理人员。"
    "逾期未改正的，依第140条转入整顿程序。"
    (fun f => fsOr3 f.failedReservesExtractionOrCarryforward f.failedStatutoryReinsurance
      f.seriouslyViolatedFundUtilizationRules)
    (externalFacts := ["三类违规情形是否发生其一"])

theorem art139_corrective_order_full_spec (f : Art139Facts) :
    (art139CorrectiveOrderTrigger.expected f = .established ↔
      f.failedReservesExtractionOrCarryforward = .established ∨
      f.failedStatutoryReinsurance = .established ∨
      f.seriouslyViolatedFundUtilizationRules = .established) ∧
    (art139CorrectiveOrderTrigger.expected f = .negated ↔
      f.failedReservesExtractionOrCarryforward = .negated ∧
      f.failedStatutoryReinsurance = .negated ∧
      f.seriouslyViolatedFundUtilizationRules = .negated) := by
  simp [art139CorrectiveOrderTrigger, LegalModel.literal, fsOr3_est, fsOr3_neg]

/-- 第140条：依第139条限期改正逾期未改正时设立整顿组及整顿决定四要素公告。 -/
@[legal_model] structure Art140Facts where
  art139CorrectiveOrderIssued : FactStatus
  failedToRectifyByDeadline : FactStatus
  decisionStatesNameReasonMembersDuration : FactStatus
  decisionPubliclyAnnounced : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art140Outcome where
  rectificationGroupAuthorized : FactStatus
  rectificationDecisionCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art140RectificationGroup : LegalModel (Art140Facts → Art140Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 140) "1"
      "保险监督管理机构依照本法第一百三十九条的规定作出限期改正的决定后，保险公司逾期未改正的，国务院保险监督管理机构可以决定选派保险专业人员和指定该保险公司的有关人员组成整顿组，对公司进行整顿。")
    "第139条限期改正逾期未改的，国务院保险监管机构可设立整顿组；整顿决定须载明被整顿公司名称、理由、成员和期限并公告。"
    "整顿组须同时包含选派之专业人员与指定之公司有关人员。"
    (fun f =>
      let auth := f.art139CorrectiveOrderIssued.and f.failedToRectifyByDeadline
      ⟨auth, fsAnd3 auth f.decisionStatesNameReasonMembersDuration f.decisionPubliclyAnnounced⟩)
    (supporting := [.related
      (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 140) "2"
        "整顿决定应当载明被整顿公司的名称、整顿理由、整顿组成员和整顿期限，并予以公告。")
      "第140条第2款整顿决定四项载明要素及公告"])
    (externalFacts := ["是否作出第139条限改决定、是否逾期未改及整顿决定要素与公告情况"])

theorem art140_rectification_group_full_spec (f : Art140Facts) :
    ((art140RectificationGroup.expected f).rectificationGroupAuthorized = .established ↔
      f.art139CorrectiveOrderIssued = .established ∧ f.failedToRectifyByDeadline = .established) ∧
    ((art140RectificationGroup.expected f).rectificationGroupAuthorized = .negated ↔
      f.art139CorrectiveOrderIssued = .negated ∨ f.failedToRectifyByDeadline = .negated) ∧
    ((art140RectificationGroup.expected f).rectificationDecisionCompliant = .established ↔
      f.art139CorrectiveOrderIssued = .established ∧
      f.failedToRectifyByDeadline = .established ∧
      f.decisionStatesNameReasonMembersDuration = .established ∧
      f.decisionPubliclyAnnounced = .established) ∧
    ((art140RectificationGroup.expected f).rectificationDecisionCompliant = .negated ↔
      f.art139CorrectiveOrderIssued = .negated ∨
      f.failedToRectifyByDeadline = .negated ∨
      f.decisionStatesNameReasonMembersDuration = .negated ∨
      f.decisionPubliclyAnnounced = .negated) := by
  simp [art140RectificationGroup, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fsAnd3_est, fsAnd3_neg, and_assoc, or_assoc]

/-- 第141条：整顿组监督日常业务，公司负责人及管理人员在整顿组监督下行使职权。 -/
@[legal_model] structure Art141Facts where
  underRectification : FactStatus
  officersExercisePowersUnderGroupSupervision : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art141RectificationSupervision : LegalModel (Art141Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 141) "1"
      "整顿组有权监督被整顿保险公司的日常业务。被整顿公司的负责人及有关管理人员应当在整顿组的监督下行使职权。")
    "整顿期间，整顿组监督日常业务，被整顿公司负责人及有关管理人员必须在整顿组监督下行使职权。"
    "整顿不替代公司法人主体地位。"
    (fun f => f.underRectification.not.or f.officersExercisePowersUnderGroupSupervision)
    (externalFacts := ["是否处于整顿期及负责人管理人员是否在整顿组监督下行权"])

theorem art141_rectification_supervision_full_spec (f : Art141Facts) :
    (art141RectificationSupervision.expected f = .established ↔
      f.underRectification = .negated ∨
      f.officersExercisePowersUnderGroupSupervision = .established) ∧
    (art141RectificationSupervision.expected f = .negated ↔
      f.underRectification = .established ∧
      f.officersExercisePowersUnderGroupSupervision = .negated) := by
  simp [art141RectificationSupervision, LegalModel.literal, fs_or_eq_established_iff,
    fs_or_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第142条：整顿期间原有业务原则继续，国务院保险监管机构可责令停部分原有业务、停新业务或调整资金运用。 -/
@[legal_model] structure Art142Facts where
  underRectification : FactStatus
  regulatorOrderedPartialExistingStop : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art142Outcome where
  existingBusinessContinuesByDefault : FactStatus
  regulatorRestrictionPowersAvailable : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art142RectificationBusinessContinuity : LegalModel (Art142Facts → Art142Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 142) "1"
      "整顿过程中，被整顿保险公司的原有业务继续进行。但是，国务院保险监督管理机构可以责令被整顿公司停止部分原有业务、停止接受新业务，调整资金运用。")
    "整顿期间未受监管停止令限制的原有业务继续进行，且国务院保险监管机构享有责令停止部分原有业务、停止接受新业务及调整资金运用的裁量权。"
    "整顿期间停止新业务或调整资金运用须以国务院保险监管机构正式责令为据。"
    (fun f =>
      ⟨f.underRectification.and f.regulatorOrderedPartialExistingStop.not,
       f.underRectification⟩)
    (externalFacts := ["是否处于整顿期及国务院保险监管机构是否责令停止部分原有业务"])

theorem art142_rectification_business_full_spec (f : Art142Facts) :
    ((art142RectificationBusinessContinuity.expected f).existingBusinessContinuesByDefault = .established ↔
      f.underRectification = .established ∧ f.regulatorOrderedPartialExistingStop = .negated) ∧
    ((art142RectificationBusinessContinuity.expected f).existingBusinessContinuesByDefault = .negated ↔
      f.underRectification = .negated ∨ f.regulatorOrderedPartialExistingStop = .established) ∧
    ((art142RectificationBusinessContinuity.expected f).regulatorRestrictionPowersAvailable = .established ↔
      f.underRectification = .established) ∧
    ((art142RectificationBusinessContinuity.expected f).regulatorRestrictionPowersAvailable = .negated ↔
      f.underRectification = .negated) := by
  simp [art142RectificationBusinessContinuity, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第143条：纠正违法并恢复正常经营后，由整顿组报告、国务院保险监管机构批准并公告结束整顿。 -/
@[legal_model] structure Art143Facts where
  correctedViolationsAndRestoredNormalOps : FactStatus
  rectificationGroupSubmittedReport : FactStatus
  approvedByStateCouncilRegulator : FactStatus
  publiclyAnnouncedByStateCouncilRegulator : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art143RectificationTermination : LegalModel (Art143Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 143) "1"
      "被整顿保险公司经整顿已纠正其违反本法规定的行为，恢复正常经营状况的，由整顿组提出报告，经国务院保险监督管理机构批准，结束整顿，并由国务院保险监督管理机构予以公告。")
    "结束整顿须齐备纠正违法并恢复正常经营、整顿组报告、国务院保险监管机构批准及公告四要件。"
    "未能恢复正常经营的，可依第144条接管或第148条申请破产。"
    (fun f => fsAnd4 f.correctedViolationsAndRestoredNormalOps f.rectificationGroupSubmittedReport
      f.approvedByStateCouncilRegulator f.publiclyAnnouncedByStateCouncilRegulator)
    (externalFacts := ["纠正违法恢复正常经营、整顿组报告、监管批准与公告事实"])

theorem art143_rectification_termination_full_spec (f : Art143Facts) :
    (art143RectificationTermination.expected f = .established ↔
      f.correctedViolationsAndRestoredNormalOps = .established ∧
      f.rectificationGroupSubmittedReport = .established ∧
      f.approvedByStateCouncilRegulator = .established ∧
      f.publiclyAnnouncedByStateCouncilRegulator = .established) ∧
    (art143RectificationTermination.expected f = .negated ↔
      f.correctedViolationsAndRestoredNormalOps = .negated ∨
      f.rectificationGroupSubmittedReport = .negated ∨
      f.approvedByStateCouncilRegulator = .negated ∨
      f.publiclyAnnouncedByStateCouncilRegulator = .negated) := by
  simp [art143RectificationTermination, LegalModel.literal, fsAnd4_est, fsAnd4_neg]

/-- 第144条：保险公司接管两项法定事由及被接管公司债权债务关系不变原则。 -/
@[legal_model] structure Art144Facts where
  solvencySeverelyInsufficient : FactStatus
  violatedLawHarmingPublicInterestAndEndangeringSolvency : FactStatus
  companyUnderTakeover : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art144Outcome where
  takeoverAuthorized : FactStatus
  creditorDebtorRelationsUnchanged : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art144TakeoverGroundsAndContinuity : LegalModel (Art144Facts → Art144Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 144) "1"
      "保险公司有下列情形之一的，国务院保险监督管理机构可以对其实行接管：\n（一）公司的偿付能力严重不足的；\n（二）违反本法规定，损害社会公共利益，可能严重危及或者已经严重危及公司的偿付能力的。")
    "偿付能力严重不足，或违反本法损害社会公共利益且可能或已经严重危及偿付能力的，国务院保险监管机构可实行接管；被接管公司的债权债务关系不因接管而变化。"
    "接管最长期间上限由第146条限定。"
    (fun f =>
      ⟨f.solvencySeverelyInsufficient.or
         f.violatedLawHarmingPublicInterestAndEndangeringSolvency,
       f.companyUnderTakeover⟩)
    (supporting := [.related
      (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 144) "2"
        "被接管的保险公司的债权债务关系不因接管而变化。")
      "第144条第2款债权债务关系不变"])
    (externalFacts := ["是否偿付能力严重不足、是否违法危及偿付能力及是否处于接管状态"])

theorem art144_takeover_grounds_full_spec (f : Art144Facts) :
    ((art144TakeoverGroundsAndContinuity.expected f).takeoverAuthorized = .established ↔
      f.solvencySeverelyInsufficient = .established ∨
      f.violatedLawHarmingPublicInterestAndEndangeringSolvency = .established) ∧
    ((art144TakeoverGroundsAndContinuity.expected f).takeoverAuthorized = .negated ↔
      f.solvencySeverelyInsufficient = .negated ∧
      f.violatedLawHarmingPublicInterestAndEndangeringSolvency = .negated) ∧
    ((art144TakeoverGroundsAndContinuity.expected f).creditorDebtorRelationsUnchanged = .established ↔
      f.companyUnderTakeover = .established) ∧
    ((art144TakeoverGroundsAndContinuity.expected f).creditorDebtorRelationsUnchanged = .negated ↔
      f.companyUnderTakeover = .negated) := by
  simp [art144TakeoverGroundsAndContinuity, LegalModel.literal, fs_or_eq_established_iff,
    fs_or_eq_negated_iff]

/-- 第145条：接管组组成与接管实施办法由国务院保险监管机构决定并公告。 -/
@[legal_model] structure Art145Facts where
  groupAndMeasuresDecidedByStateCouncilRegulator : FactStatus
  publiclyAnnounced : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art145TakeoverAnnouncement : LegalModel (Art145Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 145) "1"
      "接管组的组成和接管的实施办法，由国务院保险监督管理机构决定，并予以公告。")
    "接管组组成与接管实施办法须由国务院保险监管机构决定并予公告。"
    "接管组具体人员构成依国务院保险监管机构决定核定。"
    (fun f => f.groupAndMeasuresDecidedByStateCouncilRegulator.and f.publiclyAnnounced)
    (externalFacts := ["是否由国务院保险监管机构决定并公告"])

theorem art145_takeover_announcement_full_spec (f : Art145Facts) :
    (art145TakeoverAnnouncement.expected f = .established ↔
      f.groupAndMeasuresDecidedByStateCouncilRegulator = .established ∧
      f.publiclyAnnounced = .established) ∧
    (art145TakeoverAnnouncement.expected f = .negated ↔
      f.groupAndMeasuresDecidedByStateCouncilRegulator = .negated ∨
      f.publiclyAnnounced = .negated) := by
  simp [art145TakeoverAnnouncement, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第146条：接管期限届满可延长，但总接管期限最长不得超过精确公历二年。 -/
@[legal_model] structure Art146Facts where
  takeoverStartDate : Ymd
  proposedTakeoverEndDate : Ymd
  extendedByStateCouncilRegulator : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art146TakeoverTwoYearMaxDuration : LegalModel (Art146Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 146) "1"
      "接管期限届满，国务院保险监督管理机构可以决定延长接管期限，但接管期限最长不得超过二年。")
    "延长接管期限须由国务院保险监管机构决定，且自接管起始日起至延长后届满日止总接管期不得超过精确公历二年（`withinYearsStatus start end 2`）。"
    "采用 `Ymd.addYearsClamped? 2` 精确公历校验，杜绝730天硬编码误差。"
    (fun f =>
      f.extendedByStateCouncilRegulator.and
        (withinYearsStatus f.takeoverStartDate f.proposedTakeoverEndDate 2))
    (externalFacts := ["接管起始公历日、拟定届满公历日及国务院保险监管机构延长决定"])

theorem art146_takeover_max_two_years_full_spec (f : Art146Facts) :
    (art146TakeoverTwoYearMaxDuration.expected f = .established ↔
      f.extendedByStateCouncilRegulator = .established ∧
      ∃ maxEnd, f.takeoverStartDate.addYearsClamped? 2 = some maxEnd ∧
        f.proposedTakeoverEndDate.valid = true ∧
        f.takeoverStartDate.toOrdinal ≤ f.proposedTakeoverEndDate.toOrdinal ∧
        f.proposedTakeoverEndDate.toOrdinal ≤ maxEnd.toOrdinal) ∧
    (art146TakeoverTwoYearMaxDuration.expected f = .negated ↔
      f.extendedByStateCouncilRegulator = .negated ∨
      ∃ maxEnd, f.takeoverStartDate.addYearsClamped? 2 = some maxEnd ∧
        f.proposedTakeoverEndDate.valid = true ∧
        ¬ (f.takeoverStartDate.toOrdinal ≤ f.proposedTakeoverEndDate.toOrdinal ∧
           f.proposedTakeoverEndDate.toOrdinal ≤ maxEnd.toOrdinal)) := by
  simp [art146TakeoverTwoYearMaxDuration, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, withinYearsStatus_est, withinYearsStatus_neg]

/-- 第147条：接管期限届满且恢复正常经营能力时由国务院保险监管机构决定终止接管并公告。 -/
@[legal_model] structure Art147Facts where
  takeoverTermExpired : FactStatus
  restoredNormalOperatingCapability : FactStatus
  terminationDecidedAndAnnouncedByStateCouncilRegulator : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art147TakeoverTermination : LegalModel (Art147Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 147) "1"
      "接管期限届满，被接管的保险公司已恢复正常经营能力的，由国务院保险监督管理机构决定终止接管，并予以公告。")
    "接管期满且公司恢复正常经营能力时，由国务院保险监管机构决定终止接管并予公告。"
    "期满仍未恢复正常经营能力的，可衔接第148条申请破产或第149条撤销清算。"
    (fun f => fsAnd3 f.takeoverTermExpired f.restoredNormalOperatingCapability
      f.terminationDecidedAndAnnouncedByStateCouncilRegulator)
    (externalFacts := ["接管期满、恢复正常经营能力及监管终止决定与公告"])

theorem art147_takeover_termination_full_spec (f : Art147Facts) :
    (art147TakeoverTermination.expected f = .established ↔
      f.takeoverTermExpired = .established ∧
      f.restoredNormalOperatingCapability = .established ∧
      f.terminationDecidedAndAnnouncedByStateCouncilRegulator = .established) ∧
    (art147TakeoverTermination.expected f = .negated ↔
      f.takeoverTermExpired = .negated ∨
      f.restoredNormalOperatingCapability = .negated ∨
      f.terminationDecidedAndAnnouncedByStateCouncilRegulator = .negated) := by
  simp [art147TakeoverTermination, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-- 第148条：被整顿或被接管保险公司具备企业破产法第2条情形时，国务院保险监管机构可向法院申请重整或破产清算。 -/
@[legal_model] structure Art148Facts where
  underRectificationOrTakeover : FactStatus
  meetsBankruptcyLawArt2 : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art148RegulatorBankruptcyFiling : LegalModel (Art148Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 148) "1"
      "被整顿、被接管的保险公司有《中华人民共和国企业破产法》第二条规定情形的，国务院保险监督管理机构可以依法向人民法院申请对该保险公司进行重整或者破产清算。")
    "处于整顿或接管状态的保险公司具备企业破产法第2条情形的，国务院保险监管机构有权直接向人民法院申请重整或破产清算。"
    "与第90条保持一致：监管机构申请范围限于重整或破产清算，不含和解。"
    (fun f => f.underRectificationOrTakeover.and f.meetsBankruptcyLawArt2)
    (externalFacts := ["是否处于整顿或接管状态及是否具备企业破产法第2条情形"])

theorem art148_regulator_bankruptcy_full_spec (f : Art148Facts) :
    (art148RegulatorBankruptcyFiling.expected f = .established ↔
      f.underRectificationOrTakeover = .established ∧ f.meetsBankruptcyLawArt2 = .established) ∧
    (art148RegulatorBankruptcyFiling.expected f = .negated ↔
      f.underRectificationOrTakeover = .negated ∨ f.meetsBankruptcyLawArt2 = .negated) := by
  simp [art148RegulatorBankruptcyFiling, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第149条：吊销许可证或偿付能力不达标且不撤销严重危害市场与公益的，依法撤销、公告并及时组织清算组。 -/
@[legal_model] structure Art149Facts where
  licenseRevokedForIllegalOps : FactStatus
  solvencyBelowStandardAndNonRevocationSeverelyHarmsOrderAndPublic : FactStatus
  revokedAnnouncedAndLiquidationGroupOrganized : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art149Outcome where
  revocationTriggered : FactStatus
  revocationAndLiquidationProcedureMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art149CompanyRevocationAndLiquidation : LegalModel (Art149Facts → Art149Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 149) "1"
      "保险公司因违法经营被依法吊销经营保险业务许可证的，或者偿付能力低于国务院保险监督管理机构规定标准，不予撤销将严重危害保险市场秩序、损害公共利益的，由国务院保险监督管理机构予以撤销并公告，依法及时组织清算组进行清算。")
    "被依法吊销许可证，或者偿付能力低于标准且不撤销将严重危害市场秩序与公共利益的，由国务院保险监管机构予以撤销、公告并依法及时组织清算组清算。"
    "若属寿险公司被撤销，须同步执行第92条寿险合同及责任准备金强制转让。"
    (fun f =>
      let trig :=
        f.licenseRevokedForIllegalOps.or
          f.solvencyBelowStandardAndNonRevocationSeverelyHarmsOrderAndPublic
      ⟨trig, trig.not.or f.revokedAnnouncedAndLiquidationGroupOrganized⟩)
    (externalFacts := ["是否被吊销许可证、是否偿付能力不达标且严重危害公益及是否撤销公告并组织清算"])

theorem art149_revocation_liquidation_full_spec (f : Art149Facts) :
    ((art149CompanyRevocationAndLiquidation.expected f).revocationTriggered = .established ↔
      f.licenseRevokedForIllegalOps = .established ∨
      f.solvencyBelowStandardAndNonRevocationSeverelyHarmsOrderAndPublic = .established) ∧
    ((art149CompanyRevocationAndLiquidation.expected f).revocationTriggered = .negated ↔
      f.licenseRevokedForIllegalOps = .negated ∧
      f.solvencyBelowStandardAndNonRevocationSeverelyHarmsOrderAndPublic = .negated) ∧
    ((art149CompanyRevocationAndLiquidation.expected f).revocationAndLiquidationProcedureMet = .established ↔
      (f.licenseRevokedForIllegalOps = .negated ∧
       f.solvencyBelowStandardAndNonRevocationSeverelyHarmsOrderAndPublic = .negated) ∨
      f.revokedAnnouncedAndLiquidationGroupOrganized = .established) ∧
    ((art149CompanyRevocationAndLiquidation.expected f).revocationAndLiquidationProcedureMet = .negated ↔
      (f.licenseRevokedForIllegalOps = .established ∨
       f.solvencyBelowStandardAndNonRevocationSeverelyHarmsOrderAndPublic = .established) ∧
      f.revokedAnnouncedAndLiquidationGroupOrganized = .negated) := by
  simp [art149CompanyRevocationAndLiquidation, LegalModel.literal, fs_or_eq_established_iff,
    fs_or_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第150条：要求保险公司股东、实际控制人在指定期限内提供有关信息和资料。 -/
@[legal_model] structure Art150Facts where
  requestedByStateCouncilRegulator : FactStatus
  isShareholderOrActualController : FactStatus
  deadlineDate : Ymd
  submissionDate : Ymd
  providedRequiredInfo : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art150ShareholderInfoSubmission : LegalModel (Art150Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 150) "1"
      "国务院保险监督管理机构有权要求保险公司股东、实际控制人在指定的期限内提供有关信息和资料。")
    "经国务院保险监管机构要求，股东或实际控制人须在指定公历期限届满日（含）前提供有关信息和资料。"
    "逾期未提供或提供虚假资料衔接第169、170条处罚。"
    (fun f =>
      (f.requestedByStateCouncilRegulator.and f.isShareholderOrActualController).not.or
        (f.providedRequiredInfo.and (ymdLeStatus f.submissionDate f.deadlineDate)))
    (externalFacts := ["是否提出监管要求、股东/实控人身份、指定期限日、提交日及资料是否提供"])

theorem art150_shareholder_info_full_spec (f : Art150Facts) :
    (art150ShareholderInfoSubmission.expected f = .established ↔
      (f.requestedByStateCouncilRegulator = .negated ∨ f.isShareholderOrActualController = .negated) ∨
      (f.providedRequiredInfo = .established ∧ f.submissionDate.valid = true ∧
       f.deadlineDate.valid = true ∧ f.submissionDate.toOrdinal ≤ f.deadlineDate.toOrdinal)) ∧
    (art150ShareholderInfoSubmission.expected f = .negated ↔
      f.requestedByStateCouncilRegulator = .established ∧
      f.isShareholderOrActualController = .established ∧
      (f.providedRequiredInfo = .negated ∨
       (f.submissionDate.valid = true ∧ f.deadlineDate.valid = true ∧
        f.deadlineDate.toOrdinal < f.submissionDate.toOrdinal))) := by
  simp [art150ShareholderInfoSubmission, LegalModel.literal, fs_or_eq_established_iff,
    fs_or_eq_negated_iff, fs_and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff, ymdLeStatus_est, ymdLeStatus_neg, and_assoc]

/-- 第151条：股东利用关联交易严重损害公司利益危及偿付能力的责令改正、限制股东权利与强制转让股权。 -/
@[legal_model] structure Art151Facts where
  shareholderAbusedRelatedPartyTransaction : FactStatus
  severelyHarmedCompanyAndEndangeredSolvency : FactStatus
  rectifiedPerRegulatorRequirement : FactStatus
  refusedToRectify : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art151Outcome where
  orderCorrectionTriggered : FactStatus
  mayRestrictShareholderRights : FactStatus
  mayOrderForcedEquityTransfer : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art151AbusiveShareholderSanctions : LegalModel (Art151Facts → Art151Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 151) "1"
      "保险公司的股东利用关联交易严重损害公司利益，危及公司偿付能力的，由国务院保险监督管理机构责令改正。在按照要求改正前，国务院保险监督管理机构可以限制其股东权利；拒不改正的，可以责令其转让所持的保险公司股权。")
    "股东利用关联交易严重损害公司利益并危及偿付能力的，责令改正；改正前可限制股东权利；拒不改正的可责令转让所持股权。"
    "一般关联交易损害公司利益的一般禁止规范见第109条。"
    (fun f =>
      let trig :=
        f.shareholderAbusedRelatedPartyTransaction.and f.severelyHarmedCompanyAndEndangeredSolvency
      ⟨trig, trig.and f.rectifiedPerRegulatorRequirement.not, trig.and f.refusedToRectify⟩)
    (externalFacts := ["股东违规关联交易、严重损害并危及偿付能力、是否按要求改正及是否拒不改正"])

theorem art151_abusive_shareholder_full_spec (f : Art151Facts) :
    ((art151AbusiveShareholderSanctions.expected f).orderCorrectionTriggered = .established ↔
      f.shareholderAbusedRelatedPartyTransaction = .established ∧
      f.severelyHarmedCompanyAndEndangeredSolvency = .established) ∧
    ((art151AbusiveShareholderSanctions.expected f).orderCorrectionTriggered = .negated ↔
      f.shareholderAbusedRelatedPartyTransaction = .negated ∨
      f.severelyHarmedCompanyAndEndangeredSolvency = .negated) ∧
    ((art151AbusiveShareholderSanctions.expected f).mayRestrictShareholderRights = .established ↔
      f.shareholderAbusedRelatedPartyTransaction = .established ∧
      f.severelyHarmedCompanyAndEndangeredSolvency = .established ∧
      f.rectifiedPerRegulatorRequirement = .negated) ∧
    ((art151AbusiveShareholderSanctions.expected f).mayRestrictShareholderRights = .negated ↔
      f.shareholderAbusedRelatedPartyTransaction = .negated ∨
      f.severelyHarmedCompanyAndEndangeredSolvency = .negated ∨
      f.rectifiedPerRegulatorRequirement = .established) ∧
    ((art151AbusiveShareholderSanctions.expected f).mayOrderForcedEquityTransfer = .established ↔
      f.shareholderAbusedRelatedPartyTransaction = .established ∧
      f.severelyHarmedCompanyAndEndangeredSolvency = .established ∧
      f.refusedToRectify = .established) ∧
    ((art151AbusiveShareholderSanctions.expected f).mayOrderForcedEquityTransfer = .negated ↔
      f.shareholderAbusedRelatedPartyTransaction = .negated ∨
      f.severelyHarmedCompanyAndEndangeredSolvency = .negated ∨
      f.refusedToRectify = .negated) := by
  simp [art151AbusiveShareholderSanctions, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff, and_assoc, or_assoc]

/-- 第152条：对保险公司董监高进行监督管理谈话并要求就重大业务及风控事项作出说明。 -/
@[legal_model] structure Art152Facts where
  neededForSupervisoryDuties : FactStatus
  targetIsDirectorSupervisorOrOfficer : FactStatus
  concernsMajorBusinessOrRiskMatters : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art152SupervisoryInterview : LegalModel (Art152Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 152) "1"
      "保险监督管理机构根据履行监督管理职责的需要，可以与保险公司董事、监事和高级管理人员进行监督管理谈话，要求其就公司的业务活动和风险管理的重大事项作出说明。")
    "因履职需要，保险监管机构可与保险公司董监高开展监管谈话并要求就重大业务活动与风险管理事项说明。"
    "监管谈话属非惩罚性审慎监管工具。"
    (fun f => fsAnd3 f.neededForSupervisoryDuties f.targetIsDirectorSupervisorOrOfficer
      f.concernsMajorBusinessOrRiskMatters)
    (externalFacts := ["履职需要、谈话对象身份及事项是否涉及重大业务与风险管理"])

theorem art152_supervisory_interview_full_spec (f : Art152Facts) :
    (art152SupervisoryInterview.expected f = .established ↔
      f.neededForSupervisoryDuties = .established ∧
      f.targetIsDirectorSupervisorOrOfficer = .established ∧
      f.concernsMajorBusinessOrRiskMatters = .established) ∧
    (art152SupervisoryInterview.expected f = .negated ↔
      f.neededForSupervisoryDuties = .negated ∨
      f.targetIsDirectorSupervisorOrOfficer = .negated ∨
      f.concernsMajorBusinessOrRiskMatters = .negated) := by
  simp [art152SupervisoryInterview, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-- 第153条：整顿、接管、撤销清算期间或重大风险时对直接责任人员采取阻止出境与司法财产保全措施。 -/
@[legal_model] structure Art153Facts where
  inRectificationTakeoverLiquidationOrMajorRisk : FactStatus
  targetIsDirectlyResponsibleOfficerOrPerson : FactStatus
  decidedByStateCouncilRegulator : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art153ExitBanAndAssetFreezeAuthority : LegalModel (Art153Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 153) "1"
      "保险公司在整顿、接管、撤销清算期间，或者出现重大风险时，国务院保险监督管理机构可以对该公司直接负责的董事、监事、高级管理人员和其他直接责任人员采取以下措施：\n（一）通知出境管理机关依法阻止其出境；\n（二）申请司法机关禁止其转移、转让或者以其他方式处分财产，或者在财产上设定其他权利。")
    "保险公司处于整顿、接管、撤销清算期间或出现重大风险时，国务院保险监管机构有权对直接负责董监高及其他直接责任人员通知边控阻止出境或申请司法机关禁止处分财产。"
    "本条措施主体限于国务院保险监管机构且须通过出境管理机关/司法机关依法执行。"
    (fun f => fsAnd3 f.inRectificationTakeoverLiquidationOrMajorRisk
      f.targetIsDirectlyResponsibleOfficerOrPerson f.decidedByStateCouncilRegulator)
    (externalFacts := ["风险/危机状态、对象是否直接责任人员及是否由国务院保险监管机构决定"])

theorem art153_exit_ban_asset_freeze_full_spec (f : Art153Facts) :
    (art153ExitBanAndAssetFreezeAuthority.expected f = .established ↔
      f.inRectificationTakeoverLiquidationOrMajorRisk = .established ∧
      f.targetIsDirectlyResponsibleOfficerOrPerson = .established ∧
      f.decidedByStateCouncilRegulator = .established) ∧
    (art153ExitBanAndAssetFreezeAuthority.expected f = .negated ↔
      f.inRectificationTakeoverLiquidationOrMajorRisk = .negated ∨
      f.targetIsDirectlyResponsibleOfficerOrPerson = .negated ∨
      f.decidedByStateCouncilRegulator = .negated) := by
  simp [art153ExitBanAndAssetFreezeAuthority, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-- 第154条第1款明列的七项保险监督检查与调查措施。 -/
@[legal_model, legal_non_action] inductive Art154SupervisoryMeasure where
  | onsiteInspection
  | enterSuspectedViolationSite
  | questionPartiesAndRelatedPersons
  | inspectCopyPropertyRegistries
  | inspectCopySealFinancialDocs
  | queryBankAccounts
  | applyCourtFreezeOrSeizure
  deriving DecidableEq, Repr

@[legal_model] def art154Measures : LegalModel (List Art154SupervisoryMeasure) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 154) "1"
      "保险监督管理机构依法履行职责，可以采取下列措施：\n（一）对保险公司、保险代理人、保险经纪人、保险资产管理公司、外国保险机构的代表机构进行现场检查；\n（二）进入涉嫌违法行为发生场所调查取证；\n（三）询问当事人及与被调查事件有关的单位和个人，要求其对与被调查事件有关的事项作出说明；\n（四）查阅、复制与被调查事件有关的财产权登记等资料；\n（五）查阅、复制保险公司、保险代理人、保险经纪人、保险资产管理公司、外国保险机构的代表机构以及与被调查事件有关的单位和个人的财务会计资料及其他相关文件和资料；对可能被转移、隐匿或者毁损的文件和资料予以封存；\n（六）查询涉嫌违法经营的保险公司、保险代理人、保险经纪人、保险资产管理公司、外国保险机构的代表机构以及与涉嫌违法事项有关的单位和个人的银行账户；\n（七）对有证据证明已经或者可能转移、隐匿违法资金等涉案财产或者隐匿、伪造、毁损重要证据的，经保险监督管理机构主要负责人批准，申请人民法院予以冻结或者查封。")
    "第154条第1款完整明列保险监管机构七项监督检查与调查措施，并按侵入强度设置四级审批门槛（第3/4项无负责人前置审批，第1/2/5项须机构负责人批准，第6项须国务院保险监管机构负责人批准，第7项须主要负责人批准并申请人民法院执行）。"
    "第154条第3款对全部检查调查施加“不少于二人 + 出示合法证件和检查调查通知书”程序底线。"
    [.onsiteInspection, .enterSuspectedViolationSite, .questionPartiesAndRelatedPersons,
     .inspectCopyPropertyRegistries, .inspectCopySealFinancialDocs, .queryBankAccounts,
     .applyCourtFreezeOrSeizure]

@[legal_model] def art154MeasuresMap : EnumerationMapping art154Measures :=
  art154Measures.mapAtoms
    [("进行现场检查", .onsiteInspection),
     ("进入涉嫌违法行为发生场所调查取证", .enterSuspectedViolationSite),
     ("询问当事人及与被调查事件有关的单位和个人，要求其对与被调查事件有关的事项作出说明",
      .questionPartiesAndRelatedPersons),
     ("查阅、复制与被调查事件有关的财产权登记等资料", .inspectCopyPropertyRegistries),
     ("对可能被转移、隐匿或者毁损的文件和资料予以封存", .inspectCopySealFinancialDocs),
     ("银行账户", .queryBankAccounts),
     ("申请人民法院予以冻结或者查封", .applyCourtFreezeOrSeizure)]

/-- 第154条：七项措施分级审批权限与检查调查人员不少于二人及亮证出示通知书拒绝权。 -/
@[legal_model] structure Art154Facts where
  measure : Art154SupervisoryMeasure
  agencyHeadApproved : FactStatus
  stateCouncilRegulatorHeadApproved : FactStatus
  principalHeadApprovedAndEvidenceOfTransferDestruction : FactStatus
  inspectorCount : Option Nat
  showedLegalCredentials : FactStatus
  showedInspectionNotice : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art154Outcome where
  approvalRequirementMet : FactStatus
  proceduralCredentialsMet : FactStatus
  inspectedPartyHasRightToRefuse : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art154SupervisoryInvestigation : LegalModel (Art154Facts → Art154Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 154) "3"
      "保险监督管理机构依法进行监督检查或者调查，其监督检查、调查的人员不得少于二人，并应当出示合法证件和监督检查、调查通知书；监督检查、调查的人员少于二人或者未出示合法证件和监督检查、调查通知书的，被检查、调查的单位和个人有权拒绝。")
    "第154条确立分级审批（第1/2/5项须机构负责人批准，第6项须国务院保险监管机构负责人批准，第7项须主要负责人批准且有转移毁损证据，第3/4项无负责人审批前提）与程序亮证底线（人员不少于2人且出示合法证件与通知书，缺一即赋予被检查人法定拒绝权）。"
    "检查人数未核定时保持未定，不默认放行。"
    (fun f =>
      let appOk : FactStatus :=
        match f.measure with
        | .onsiteInspection | .enterSuspectedViolationSite | .inspectCopySealFinancialDocs =>
          f.agencyHeadApproved
        | .queryBankAccounts => f.stateCouncilRegulatorHeadApproved
        | .applyCourtFreezeOrSeizure => f.principalHeadApprovedAndEvidenceOfTransferDestruction
        | .questionPartiesAndRelatedPersons | .inspectCopyPropertyRegistries => .established
      let procOk :=
        fsAnd3 (optNatGeStatus f.inspectorCount (some 2)) f.showedLegalCredentials
          f.showedInspectionNotice
      ⟨appOk, procOk, procOk.not⟩)
    (supporting := [.related
      (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 154) "2"
        "保险监督管理机构采取前款第（一）项、第（二）项、第（五）项措施的，应当经保险监督管理机构负责人批准；采取第（六）项措施的，应当经国务院保险监督管理机构负责人批准。")
      "第154条第2款第1/2/5项与第6项差异化审批层级"])
    (externalFacts := ["所采取措施类别、相应层级负责人批准、检查人数及出示合法证件与通知书情况"])

theorem art154_supervisory_investigation_full_spec (f : Art154Facts) :
    ((art154SupervisoryInvestigation.expected f).approvalRequirementMet = .established ↔
      ((f.measure = .onsiteInspection ∨ f.measure = .enterSuspectedViolationSite ∨
        f.measure = .inspectCopySealFinancialDocs) ∧ f.agencyHeadApproved = .established) ∨
      (f.measure = .queryBankAccounts ∧ f.stateCouncilRegulatorHeadApproved = .established) ∨
      (f.measure = .applyCourtFreezeOrSeizure ∧
        f.principalHeadApprovedAndEvidenceOfTransferDestruction = .established) ∨
      f.measure = .questionPartiesAndRelatedPersons ∨
      f.measure = .inspectCopyPropertyRegistries) ∧
    ((art154SupervisoryInvestigation.expected f).approvalRequirementMet = .negated ↔
      ((f.measure = .onsiteInspection ∨ f.measure = .enterSuspectedViolationSite ∨
        f.measure = .inspectCopySealFinancialDocs) ∧ f.agencyHeadApproved = .negated) ∨
      (f.measure = .queryBankAccounts ∧ f.stateCouncilRegulatorHeadApproved = .negated) ∨
      (f.measure = .applyCourtFreezeOrSeizure ∧
        f.principalHeadApprovedAndEvidenceOfTransferDestruction = .negated)) ∧
    ((art154SupervisoryInvestigation.expected f).proceduralCredentialsMet = .established ↔
      (∃ n, f.inspectorCount = some n ∧ 2 ≤ n) ∧
      f.showedLegalCredentials = .established ∧
      f.showedInspectionNotice = .established) ∧
    ((art154SupervisoryInvestigation.expected f).proceduralCredentialsMet = .negated ↔
      (∃ n, f.inspectorCount = some n ∧ n < 2) ∨
      f.showedLegalCredentials = .negated ∨
      f.showedInspectionNotice = .negated) ∧
    ((art154SupervisoryInvestigation.expected f).inspectedPartyHasRightToRefuse = .established ↔
      (∃ n, f.inspectorCount = some n ∧ n < 2) ∨
      f.showedLegalCredentials = .negated ∨
      f.showedInspectionNotice = .negated) ∧
    ((art154SupervisoryInvestigation.expected f).inspectedPartyHasRightToRefuse = .negated ↔
      (∃ n, f.inspectorCount = some n ∧ 2 ≤ n) ∧
      f.showedLegalCredentials = .established ∧
      f.showedInspectionNotice = .established) := by
  cases hm : f.measure <;>
    simp [art154SupervisoryInvestigation, LegalModel.literal, hm, fsAnd3_est, fsAnd3_neg,
      fs_not_eq_established_iff, fs_not_eq_negated_iff, optNatGeStatus_est, optNatGeStatus_neg]

/-- 第155条：监管机构依法履职时被检查调查单位和个人的配合义务。 -/
@[legal_model] structure Art155Facts where
  regulatorLawfullyPerformingDuties : FactStatus
  inspectedPartyCooperates : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art155CooperationDuty : LegalModel (Art155Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 155) "1"
      "保险监督管理机构依法履行职责，被检查、调查的单位和个人应当配合。")
    "监管机构依法履职（满足第154条程序要件）时，被检查调查单位和个人负有配合义务。"
    "拒绝妨碍依法监督检查的行政处罚见第170条第（二）项与第176条。"
    (fun f => f.regulatorLawfullyPerformingDuties.not.or f.inspectedPartyCooperates)
    (externalFacts := ["监管机构是否依法履职及被检查调查方是否配合"])

theorem art155_cooperation_duty_full_spec (f : Art155Facts) :
    (art155CooperationDuty.expected f = .established ↔
      f.regulatorLawfullyPerformingDuties = .negated ∨ f.inspectedPartyCooperates = .established) ∧
    (art155CooperationDuty.expected f = .negated ↔
      f.regulatorLawfullyPerformingDuties = .established ∧ f.inspectedPartyCooperates = .negated) := by
  simp [art155CooperationDuty, LegalModel.literal, fs_or_eq_established_iff,
    fs_or_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第156条：监管机构工作人员忠于职守、依法公正廉洁及禁止牟私利与泄露商业秘密。 -/
@[legal_model] structure Art156Facts where
  devotedLawfulImpartialAndClean : FactStatus
  abusesPositionForImproperGain : FactStatus
  disclosesTradeSecrets : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art156RegulatorStaffIntegrity : LegalModel (Art156Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 156) "1"
      "保险监督管理机构工作人员应当忠于职守，依法办事，公正廉洁，不得利用职务便利牟取不正当利益，不得泄露所知悉的有关单位和个人的商业秘密。")
    "保险监管机构工作人员须忠于职守、依法公正廉洁，严禁利用职务便利牟取不正当利益或泄露知悉之商业秘密。"
    "监管人员违法失职的处分事由由第178条列举。"
    (fun f => fsAnd3 f.devotedLawfulImpartialAndClean f.abusesPositionForImproperGain.not
      f.disclosesTradeSecrets.not)
    (externalFacts := ["是否依法公正廉洁履职及是否存在牟取不正当利益或泄露商业秘密行为"])

theorem art156_regulator_staff_integrity_full_spec (f : Art156Facts) :
    (art156RegulatorStaffIntegrity.expected f = .established ↔
      f.devotedLawfulImpartialAndClean = .established ∧
      f.abusesPositionForImproperGain = .negated ∧
      f.disclosesTradeSecrets = .negated) ∧
    (art156RegulatorStaffIntegrity.expected f = .negated ↔
      f.devotedLawfulImpartialAndClean = .negated ∨
      f.abusesPositionForImproperGain = .established ∨
      f.disclosesTradeSecrets = .established) := by
  simp [art156RegulatorStaffIntegrity, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第157条：与中国人民银行及其他金融监管机构建立信息共享机制以及监督检查时有关部门配合。 -/
@[legal_model] structure Art157Facts where
  infoSharingEstablishedWithPbocAndFinancialRegulators : FactStatus
  regulatorConductingLawfulInspection : FactStatus
  relevantDepartmentsCooperate : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art157Outcome where
  interAgencyInfoSharingMet : FactStatus
  departmentalCooperationMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art157InterAgencyCoordination : LegalModel (Art157Facts → Art157Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 157) "1"
      "国务院保险监督管理机构应当与中国人民银行、国务院其他金融监督管理机构建立监督管理信息共享机制。")
    "国务院保险监管机构须与央行及其他国务院金融监管机构建立监管信息共享机制；监管检查调查时有关部门应当配合。"
    "跨部门信息共享具体边界依金融稳定协调机制规定核定。"
    (fun f =>
      ⟨f.infoSharingEstablishedWithPbocAndFinancialRegulators,
       f.regulatorConductingLawfulInspection.not.or f.relevantDepartmentsCooperate⟩)
    (supporting := [.related
      (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 157) "2"
        "保险监督管理机构依法履行职责，进行监督检查、调查时，有关部门应当予以配合。")
      "第157条第2款有关部门配合义务"])
    (externalFacts := ["是否建立跨金融监管信息共享机制及检查调查时有关部门是否配合"])

theorem art157_inter_agency_coord_full_spec (f : Art157Facts) :
    ((art157InterAgencyCoordination.expected f).interAgencyInfoSharingMet = .established ↔
      f.infoSharingEstablishedWithPbocAndFinancialRegulators = .established) ∧
    ((art157InterAgencyCoordination.expected f).interAgencyInfoSharingMet = .negated ↔
      f.infoSharingEstablishedWithPbocAndFinancialRegulators = .negated) ∧
    ((art157InterAgencyCoordination.expected f).departmentalCooperationMet = .established ↔
      f.regulatorConductingLawfulInspection = .negated ∨
      f.relevantDepartmentsCooperate = .established) ∧
    ((art157InterAgencyCoordination.expected f).departmentalCooperationMet = .negated ↔
      f.regulatorConductingLawfulInspection = .established ∧
      f.relevantDepartmentsCooperate = .negated) := by
  simp [art157InterAgencyCoordination, LegalModel.literal, fs_or_eq_established_iff,
    fs_or_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

end CnLaw.Semantics.CivilCommercial.InsuranceLawDisjoint.IndustrySupervision
