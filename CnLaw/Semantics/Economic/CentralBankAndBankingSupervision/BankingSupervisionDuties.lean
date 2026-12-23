import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation
import CnLaw.Semantics.Economic.CentralBankAndBankingSupervision.BankingSupervisionOrg

/-!
# 《中华人民共和国银行业监督管理法》监督管理职责与常规监管措施形式化模型

- **正式法名**：《中华人民共和国银行业监督管理法》（`cn_05_035`）
- **文本版别**：2006 年 10 月 31 日修正，2007 年 1 月 1 日起施行
- **本模块覆盖条款**：
  - 第三章（监督管理职责）未覆盖全部 15 条：第 15、16、19、20、21、23、24、25、26、27、28、29、30、31、32 条
    （第 17、18、22 条已见既有模块 `BankingSupervision.Intervention`）
  - 第四章（监督管理措施）未覆盖全部 3 条：第 33、35、36 条
    （第 34 条已见 `MarketDuties.Supervision`，第 37–42 条已见 `BankingSupervision.Intervention`）
- **核心建模内容与边界**：
  1. 规章规则制定权、四类机构/范围许可审查、无照设立与非法经营绝对禁令、董事高管任职资格管理；
  2. 第 21 条审慎经营规则八大核心维度明列（含 `EnumerationMapping`）与强制遵守义务；
  3. 非现场监管、现场检查及其程序规范、并表监管、对央行检查建议 30 日回复精确期限边界（与《中国人民银行法》第 33 条对齐）；
  4. 监管评级与风险预警、第 28 条突发事件双层级报告链（含“可能引发系统性风险、严重影响社会稳定”顿号并列的多解释分歧定理 `Interpretation.DisagreeOn`）、
     多部门突发事件处置预案、全国银行业统计、自律组织监督与章程备案、国际交流合作；
  5. 第 33 条财务与注册会计师审计报告报送、第 35 条监管谈话权、第 36 条四类社会公众信息披露责令义务。
-/

namespace CnLaw.Semantics.Economic.CentralBankAndBankingSupervision.BankingSupervisionDuties

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Economic.CentralBankAndBankingSupervision.BankingSupervisionOrg

@[legal_auxiliary "按外部解释选择组合两个三值后果：true 为累积合取，false 为择一析取"]
def combineConsequences (both : Bool) (a b : FactStatus) : FactStatus :=
  if both then a.and b else a.or b

@[legal_auxiliary "自然数闭上界天数核验：缺值返回未定"]
def withinDays (limit : Nat) : Option Nat → FactStatus
  | none => .undetermined
  | some d => FactStatus.ofBool (decide (d ≤ limit))

/-! ## 第三章 监督管理职责（第 15、16、19–21、23–32 条） -/

/-- 第 15 条：国务院银行业监督管理机构依照法律、行政法规制定并发布规章、规则。 -/
@[legal_model] def rulemakingAuthority :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 15) "1"
        "国务院银行业监督管理机构依照法律、行政法规制定并发布对银行业金融机构及其业务活动监督管理的规章、规则。"
     methods := [.literal]
     conclusion := "制定并发布监管规章、规则的权限归属于国务院银行业监督管理机构，且须依照法律、行政法规并公开发布。"
     scopeNote := "地方派出机构不享有本条全国性规章制定权。"
     externalFacts := ["是否系国务院银行业监督管理机构、是否依照法律和行政法规、是否依法发布。"] },
   fun isNationalRegulator compliesLawAndReg published =>
     FactStatus.all [isNationalRegulator, compliesLawAndReg, published]⟩

theorem art15_rulemaking_requires_national_and_law (n l p : FactStatus) :
    (rulemakingAuthority.expected n l p = .established ↔
      n = .established ∧ l = .established ∧ p = .established) ∧
    (rulemakingAuthority.expected n l p = .negated ↔
      n = .negated ∨ l = .negated ∨ p = .negated) := by
  simp [rulemakingAuthority, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第 16 条明列的四类银行业金融机构行政许可审查批准事项。 -/
@[legal_model, legal_non_action] inductive LicensingMatter where
  | establishment
  | change
  | termination
  | businessScope
  deriving DecidableEq, Repr

@[legal_model] def licensingMatters : LegalModel (List LicensingMatter) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 16) "1"
        "国务院银行业监督管理机构依照法律、行政法规规定的条件和程序，审查批准银行业金融机构的设立、变更、终止以及业务范围。"
     methods := [.literal]
     conclusion := "设立、变更、终止以及业务范围四类事项均须由国务院银行业监督管理机构依照法定条件和程序审查批准。"
     scopeNote := "审批期限与书面说理义务另见既有模块建模的第 22 条。" },
   [.establishment, .change, .termination, .businessScope]⟩

@[legal_model] def licensingMattersMapping :
    LegalModel.EnumerationMapping licensingMatters :=
  { entries := [
      ("设立", [.establishment]),
      ("变更", [.change]),
      ("终止", [.termination]),
      ("业务范围", [.businessScope])
    ] }

/-- 第 16 条：对四类事项审查批准的法定权限与条件程序合规检验。 -/
@[legal_model] def licensingApprovalCompliance :
    LegalModel (LicensingMatter → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := licensingMatters.reading.source
     methods := [.literal]
     conclusion := "任一明列事项的许可均须由国务院银行业监督管理机构实施，并同时满足法律、行政法规规定的实体条件与法定程序。"
     scopeNote := "不替代具体单行法（如《商业银行法》）对注册资本或分支机构的具体门槛。"
     externalFacts := ["审批机关是否为国务院银行业监督管理机构、是否符合法定条件、是否遵循法定程序。"] },
   fun _ isNationalRegulator meetsConditions followsProcedure =>
     FactStatus.all [isNationalRegulator, meetsConditions, followsProcedure]⟩

theorem art16_licensing_requires_all_three (m : LicensingMatter) (n c p : FactStatus) :
    (licensingApprovalCompliance.expected m n c p = .established ↔
      n = .established ∧ c = .established ∧ p = .established) ∧
    (licensingApprovalCompliance.expected m n c p = .negated ↔
      n = .negated ∨ c = .negated ∨ p = .negated) := by
  simp [licensingApprovalCompliance, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第 19 条：未经国务院银行业监督管理机构批准，任何单位或者个人不得设立银行业金融机构或者从事银行业金融机构的业务活动。
返回是否构成第 19 条禁止的非法设立或非法经营行为。 -/
@[legal_model] def unauthorizedBankingProhibition :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 19) "1"
        "未经国务院银行业监督管理机构批准，任何单位或者个人不得设立银行业金融机构或者从事银行业金融机构的业务活动。"
     methods := [.literal]
     conclusion := "设立银行业金融机构或从事银行业金融机构业务活动任一行为，凡未经国务院银行业监督管理机构批准即构成违禁。"
     scopeNote := "地方政府或其他非银监部门的批文不能替代国务院银行业监督管理机构的法定批准；法律责任见第 44 条。"
     externalFacts := ["是否设立银行业金融机构、是否从事银行业金融机构业务活动、是否已获国务院银行业监督管理机构批准。"] },
   fun establishes engagesBusiness approvedByNationalReg =>
     (establishes.or engagesBusiness).and approvedByNationalReg.not⟩

theorem art19_unapproved_conduct_prohibited (e b : FactStatus) :
    (unauthorizedBankingProhibition.expected e b .negated = .established ↔
      e = .established ∨ b = .established) ∧
    (unauthorizedBankingProhibition.expected e b .negated = .negated ↔
      e = .negated ∧ b = .negated) ∧
    unauthorizedBankingProhibition.expected e b .established = .negated := by
  cases e <;> cases b <;> decide

/-- 第 20 条：对银行业金融机构董事和高级管理人员实行任职资格管理。 -/
@[legal_model] def executiveQualificationRegime :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 20) "1"
        "国务院银行业监督管理机构对银行业金融机构的董事和高级管理人员实行任职资格管理。具体办法由国务院银行业监督管理机构制定。"
     methods := [.literal]
     conclusion := "任命董事或高级管理人员须经过国务院银行业监督管理机构依具体办法进行的任职资格审查管理。"
     scopeNote := "30 日审查期限见第 22 条第 1 款第 3 项，未经审查任命的处罚见第 46 条第 1 款第 1 项。"
     externalFacts := ["拟任职务是否属董事或高级管理人员、是否经国务院银行业监督管理机构任职资格审查、是否符合其制定的具体办法。"] },
   fun isDirectorOrExecutive reviewedByRegulator compliesRules =>
     inScope isDirectorOrExecutive (reviewedByRegulator.and compliesRules)⟩

theorem art20_qualification_required_for_directors_and_executives (r c : FactStatus) :
    (executiveQualificationRegime.expected .established r c = .established ↔
      r = .established ∧ c = .established) ∧
    (executiveQualificationRegime.expected .established r c = .negated ↔
      r = .negated ∨ c = .negated) ∧
    executiveQualificationRegime.expected .negated r c = .undetermined := by
  exact ⟨FactStatus.and_eq_established_iff r c, FactStatus.and_eq_negated_iff r c, rfl⟩

/-- 第 21 条第 2 款明列的审慎经营规则八大核心维度。 -/
@[legal_model, legal_non_action] inductive PrudentialPillar where
  | riskManagement
  | internalControl
  | capitalAdequacy
  | assetQuality
  | lossReserves
  | riskConcentration
  | relatedPartyTransactions
  | assetLiquidity
  deriving DecidableEq, Repr

@[legal_model] def prudentialPillars : LegalModel (List PrudentialPillar) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 21) "2"
        "前款规定的审慎经营规则，包括风险管理、内部控制、资本充足率、资产质量、损失准备金、风险集中、关联交易、资产流动性等内容。"
     methods := [.literal]
     conclusion := "审慎经营规则明列八项核心内容（含“等内容”开放兜底，不限于此八项）。"
     scopeNote := "仅明列第 21 条第 2 款八大核心内容，具体量化比率由配套审慎监管规章规定。" },
   [.riskManagement, .internalControl, .capitalAdequacy, .assetQuality,
    .lossReserves, .riskConcentration, .relatedPartyTransactions, .assetLiquidity]⟩

@[legal_model] def prudentialPillarsMapping :
    LegalModel.EnumerationMapping prudentialPillars :=
  { entries := [
      ("风险管理", [.riskManagement]),
      ("内部控制", [.internalControl]),
      ("资本充足率", [.capitalAdequacy]),
      ("资产质量", [.assetQuality]),
      ("损失准备金", [.lossReserves]),
      ("风险集中", [.riskConcentration]),
      ("关联交易", [.relatedPartyTransactions]),
      ("资产流动性", [.assetLiquidity])
    ] }

/-- 第 21 条第 1–3 款：审慎经营规则的法源有效性及银行业金融机构严格遵守义务。
返回 `(规则法源是否有效, 机构是否全面遵守八项审慎规则及其他审慎规则)`。 -/
@[legal_model] def prudentialRuleCompliance :
    LegalModel (FactStatus → FactStatus → (PrudentialPillar → FactStatus) → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 21) "3"
        "银行业金融机构应当严格遵守审慎经营规则。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 21) "1"
          "银行业金融机构的审慎经营规则，由法律、行政法规规定，也可以由国务院银行业监督管理机构依照法律、行政法规制定。",
          .relatedProvision, "第 21 条第 1 款限定审慎经营规则的制定主体与层级。"⟩,
       ⟨prudentialPillars.reading.source, .relatedProvision, "第 21 条第 2 款列明八项核心内容及开放兜底。"⟩]
     conclusion := "审慎经营规则须由法律、行政法规规定，或由国务院银行业监督管理机构依照法律、行政法规制定；银行业金融机构须严格遵守八项明列维度及其他法定审慎规则，违反任一维度即不合规。"
     scopeNote := "违反审慎经营规则的纠正措施见第 37 条，严重违反的罚款与停业吊销见第 46 条第 1 款第 5 项。"
     externalFacts := ["规则是否由法律或行政法规规定、是否由中央监管机构依法制定、八项维度遵守情况及其他适用审慎规则遵守情况。"] },
   fun byLawOrAdminReg byRegulatorUnderLaw pillarStatus otherPrudential =>
     let validSource := byLawOrAdminReg.or byRegulatorUnderLaw
     let allPillars := FactStatus.all (prudentialPillars.expected.map pillarStatus)
     (validSource, validSource.and (allPillars.and otherPrudential))⟩

theorem art21_single_pillar_breach_fails_compliance (p : PrudentialPillar) (o : FactStatus) :
    (prudentialRuleCompliance.expected .established .negated
      (fun x => if x = p then .negated else .established) o).2 = .negated := by
  cases p <;> cases o <;> decide

/-- 第 23 条：非现场监管、监管信息系统建设与风险分析评价义务。 -/
@[legal_model] def offsiteSupervisionDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 23) "1"
        "银行业监督管理机构应当对银行业金融机构的业务活动及其风险状况进行非现场监管，建立银行业金融机构监督管理信息系统，分析、评价银行业金融机构的风险状况。"
     methods := [.literal]
     conclusion := "非现场监管包含开展持续非现场监管、建立监管信息系统、分析评价风险状况三项连带法定义务。"
     scopeNote := "拒绝或阻碍非现场监管的法律责任见第 46 条第 1 款第 2 项。"
     externalFacts := ["是否开展非现场监管、是否建立监管信息系统、是否分析评价风险状况。"] },
   fun conductsOffsite builtInfoSystem analyzesRisk =>
     FactStatus.all [conductsOffsite, builtInfoSystem, analyzesRisk]⟩

theorem art23_offsite_requires_all_three (a b c : FactStatus) :
    (offsiteSupervisionDuty.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established) ∧
    (offsiteSupervisionDuty.expected a b c = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated) := by
  simp [offsiteSupervisionDuty, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第 24 条第 1–2 款：现场检查法定职责与中央监管机构制定现场检查程序规范义务。 -/
@[legal_model] def onsiteInspectionFramework :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 24) "1"
        "银行业监督管理机构应当对银行业金融机构的业务活动及其风险状况进行现场检查。"
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 24) "2"
        "国务院银行业监督管理机构应当制定现场检查程序，规范现场检查行为。",
        .relatedProvision, "第 24 条第 2 款要求国务院银行业监督管理机构制定现场检查程序。"⟩]
     conclusion := "各级银行业监督管理机构负有现场检查职责；统一现场检查程序由国务院银行业监督管理机构制定以规范检查行为。"
     scopeNote := "现场检查具体措施、审批与二人出示证件通知书手续见既有模块建模的第 34 条。"
     externalFacts := ["是否开展业务活动及风险状况现场检查、国务院银行业监督管理机构是否制定现场检查程序。"] },
   fun conductsInspection procedureFormulated => (conductsInspection, procedureFormulated)⟩

theorem art24_framework_exact (i p : FactStatus) :
    onsiteInspectionFramework.expected i p = (i, p) := rfl

/-- 第 25 条：国务院银行业监督管理机构对银行业金融机构实行并表监督管理。 -/
@[legal_model] def consolidatedSupervisionDuty :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 25) "1"
        "国务院银行业监督管理机构应当对银行业金融机构实行并表监督管理。"
     methods := [.literal]
     conclusion := "对属于并表监管范围的银行业金融机构，国务院银行业监督管理机构应当实行并表监督管理。"
     scopeNote := "仅核定第 25 条并表监管义务，不替代具体并表会计准则与并表范围细则。"
     externalFacts := ["是否系国务院银行业监督管理机构履职、是否对适用机构实行并表监督管理。"] },
   fun isNationalRegulator implementsConsolidated =>
     isNationalRegulator.and implementsConsolidated⟩

theorem art25_consolidated_iff (n c : FactStatus) :
    (consolidatedSupervisionDuty.expected n c = .established ↔
      n = .established ∧ c = .established) ∧
    (consolidatedSupervisionDuty.expected n c = .negated ↔
      n = .negated ∨ c = .negated) :=
  ⟨FactStatus.and_eq_established_iff n c, FactStatus.and_eq_negated_iff n c⟩

/-- 第 26 条：国务院银行业监督管理机构收到中国人民银行检查建议之日起三十日内予以回复。
与《中国人民银行法》第 33 条严格对称：含第 30 日（`elapsed ≤ 30` 及时，`31 ≤ elapsed` 逾期，`none` 未定）。 -/
@[legal_model] def pbocSuggestionReplyTimeliness :
    LegalModel (FactStatus → FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 26) "1"
        "国务院银行业监督管理机构对中国人民银行提出的检查银行业金融机构的建议，应当自收到建议之日起三十日内予以回复。"
     methods := [.literal]
     conclusion := "国务院银行业监督管理机构收到央行检查建议后，自收到之日起 30 日内（含第 30 日）作出回复方属合规；第 31 日逾期。"
     scopeNote := "仅核对回复时限，不要求 30 日内即完成全部检查；具体起算、扣除与节假日顺延由外部核定后传入计入日数。"
     externalFacts := ["收件机关是否为国务院银行业监督管理机构、是否收到央行检查建议、自收到建议至回复依法计入的日数。"] },
   fun isNationalRegulator receivedSuggestion elapsedDays =>
     inScope (isNationalRegulator.and receivedSuggestion) (withinDays 30 elapsedDays)⟩

theorem art26_reply_exact_boundary (d : Nat) :
    (pbocSuggestionReplyTimeliness.expected .established .established (some d) = .established ↔
      d ≤ 30) ∧
    (pbocSuggestionReplyTimeliness.expected .established .established (some d) = .negated ↔
      30 < d) ∧
    pbocSuggestionReplyTimeliness.expected .established .established none = .undetermined := by
  by_cases h : d ≤ 30 <;>
    simp [pbocSuggestionReplyTimeliness, inScope, withinDays, h, FactStatus.ofBool, FactStatus.and] <;>
    omega

/-- 第 27 条：监督管理评级体系和风险预警机制驱动现场检查频率、范围及其他措施。 -/
@[legal_model] def ratingAndRiskWarningSystem :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 27) "1"
        "国务院银行业监督管理机构应当建立银行业金融机构监督管理评级体系和风险预警机制，根据银行业金融机构的评级情况和风险状况，确定对其现场检查的频率、范围和需要采取的其他措施。"
     methods := [.literal]
     conclusion := "须建立监管评级体系与风险预警机制，并基于机构的评级情况和风险状况差异化确定现场检查频率、范围与其他措施。"
     scopeNote := "仅刻画体系建立与风险导向配置要件，不预设具体监管评级档位数字。"
     externalFacts := ["是否建立监管评级体系、是否建立风险预警机制、检查频率范围及措施是否基于评级和风险状况确定。"] },
   fun ratingSystem warningMechanism riskDrivenAllocation =>
     FactStatus.all [ratingSystem, warningMechanism, riskDrivenAllocation]⟩

theorem art27_rating_system_iff (r w a : FactStatus) :
    (ratingAndRiskWarningSystem.expected r w a = .established ↔
      r = .established ∧ w = .established ∧ a = .established) ∧
    (ratingAndRiskWarningSystem.expected r w a = .negated ↔
      r = .negated ∨ w = .negated ∨ a = .negated) := by
  simp [ratingAndRiskWarningSystem, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第 28 条第 1–2 款：银行业突发事件发现报告岗位责任制与双层级报告及通报链。
参数 `requireBothTriggers` 测试第 2 款顿号连接的“可能引发系统性银行业风险、严重影响社会稳定”两要件：
- `true`：累积读法（两项须同时成立）；
- `false`：择一读法（成立其一即触发立即报告义务）。
返回 `(向国务院银行业监督管理机构负责人立即报告义务, 向国务院报告并告知央行及财政部等部门义务)`。 -/
@[legal_model] def emergencyReportingChain :
    LegalModel (Bool → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 28) "2"
        "银行业监督管理机构发现可能引发系统性银行业风险、严重影响社会稳定的突发事件的，应当立即向国务院银行业监督管理机构负责人报告；国务院银行业监督管理机构负责人认为需要向国务院报告的，应当立即向国务院报告，并告知中国人民银行、国务院财政部门等有关部门。"
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 28) "1"
        "国务院银行业监督管理机构应当建立银行业突发事件的发现、报告岗位责任制度。",
        .relatedProvision, "第 28 条第 1 款确立岗位责任制基础。"⟩]
     conclusion := "第一层级为发现满足风险门槛的突发事件即须立即向中央监管机构负责人报告；第二层级在负责人认为需要报国务院时，须同时立即报国务院并告知央行、财政部等有关部门。顿号连接的两个触发条件并列保留累积与择一读法。"
     scopeNote := "未依第 28 条报告突发事件的监管人员追责见第 43 条第 1 款第 3 项。"
     externalFacts := ["是否建立岗位责任制、是否发现可能引发系统性风险、是否严重影响社会稳定、中央监管机构负责人是否认为需要向国务院报告。"] },
   fun requireBothTriggers postSystemReady systemicRisk socialInstability headDeemsStateCouncilNeeded =>
     let tier1 := combineConsequences requireBothTriggers systemicRisk socialInstability
     let tier2 := tier1.and headDeemsStateCouncilNeeded
     (inScope postSystemReady tier1, inScope postSystemReady tier2)⟩

/-- **多解释分歧定理（第 28 条第 2 款顿号触发门槛）**：当突发事件已确立“可能引发系统性银行业风险”，
但“严重影响社会稳定”已被否定时，累积读法与择一读法对是否触发立即向负责人报告义务给出相反结论。 -/
theorem art28_emergency_trigger_dunhao_divergence (headNeeds : FactStatus) :
    Interpretation.DisagreeOn (fun r : FactStatus => r = .established)
      (fun r => (emergencyReportingChain.expected false .established r .negated headNeeds).1 = .established)
      (fun r => (emergencyReportingChain.expected true .established r .negated headNeeds).1 = .established) := by
  cases headNeeds <;> exact ⟨.established, rfl, Or.inl ⟨by decide, by decide⟩⟩

theorem art28_tier2_requires_head_determination (b : Bool) :
    (emergencyReportingChain.expected b .established .established .established .negated) =
      (.established, .negated) ∧
    (emergencyReportingChain.expected b .established .established .established .established) =
      (.established, .established) := by
  cases b <;> decide

/-- 第 29 条：会同中国人民银行、国务院财政部门等有关部门建立银行业突发事件处置制度并制定处置预案。 -/
@[legal_model] def emergencyDisposalPlanDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 29) "1"
        "国务院银行业监督管理机构应当会同中国人民银行、国务院财政部门等有关部门建立银行业突发事件处置制度，制定银行业突发事件处置预案，明确处置机构和人员及其职责、处置措施和处置程序，及时、有效地处置银行业突发事件。"
     methods := [.literal]
     conclusion := "处置制度与处置预案须由中央银行业监管机构会同央行、财政部等部门联合制定，且预案须同时明确处置机构人员职责、处置措施与处置程序。"
     scopeNote := "仅核跨部门协同与预案核心要素完整性。"
     externalFacts := ["是否会同央行和财政部等部门、是否明确处置机构和人员职责、是否明确处置措施、是否明确处置程序。"] },
   fun jointWithPbocAndMof definesOrgAndDuties definesMeasures definesProcedures =>
     FactStatus.all [jointWithPbocAndMof, definesOrgAndDuties, definesMeasures, definesProcedures]⟩

theorem art29_disposal_plan_requires_all_four (j o m p : FactStatus) :
    (emergencyDisposalPlanDuty.expected j o m p = .established ↔
      j = .established ∧ o = .established ∧ m = .established ∧ p = .established) ∧
    (emergencyDisposalPlanDuty.expected j o m p = .negated ↔
      j = .negated ∨ o = .negated ∨ m = .negated ∨ p = .negated) := by
  simp [emergencyDisposalPlanDuty, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第 30 条：国务院银行业监督管理机构统一编制全国银行业金融机构统计数据、报表并按国家规定公布。 -/
@[legal_model] def nationalBankingStatisticsDuty :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 30) "1"
        "国务院银行业监督管理机构负责统一编制全国银行业金融机构的统计数据、报表，并按照国家有关规定予以公布。"
     methods := [.literal]
     conclusion := "全国银行业金融机构统计数据、报表由国务院银行业监督管理机构统一编制并依国家规定公布。"
     scopeNote := "与《中国人民银行法》第 36 条全国金融统计分工并行。"
     externalFacts := ["是否由中央银行业监管机构统一编制、是否按国家有关规定公布。"] },
   fun unifiedByNationalReg publishedPerRules => unifiedByNationalReg.and publishedPerRules⟩

theorem art30_statistics_iff (u p : FactStatus) :
    (nationalBankingStatisticsDuty.expected u p = .established ↔
      u = .established ∧ p = .established) ∧
    (nationalBankingStatisticsDuty.expected u p = .negated ↔
      u = .negated ∨ p = .negated) :=
  ⟨FactStatus.and_eq_established_iff u p, FactStatus.and_eq_negated_iff u p⟩

/-- 第 31 条第 1–2 款：对银行业自律组织的指导监督与自律组织章程强制备案义务。 -/
@[legal_model] def selfRegulatoryOrganizationOversight :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 31) "2"
        "银行业自律组织的章程应当报国务院银行业监督管理机构备案。"
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 31) "1"
        "国务院银行业监督管理机构对银行业自律组织的活动进行指导和监督。",
        .relatedProvision, "第 31 条第 1 款确立对自律组织的指导监督权。"⟩]
     conclusion := "中央银行业监管机构指导监督自律组织活动；自律组织章程依法须报中央监管机构备案（非前置审批）。"
     scopeNote := "备案义务主体为银行业自律组织，收件主体为国务院银行业监督管理机构。"
     externalFacts := ["是否系银行业自律组织、章程是否已报国务院银行业监督管理机构备案。"] },
   fun isSro charterFiled => (isSro, inScope isSro charterFiled)⟩

theorem art31_sro_charter_filing_required (f : FactStatus) :
    (selfRegulatoryOrganizationOversight.expected .established f).2 = f ∧
    (selfRegulatoryOrganizationOversight.expected .negated f).2 = .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 第 32 条：国务院银行业监督管理机构开展银行业监管相关国际交流、合作活动。 -/
@[legal_model] def internationalExchangeAuthority :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 32) "1"
        "国务院银行业监督管理机构可以开展与银行业监督管理有关的国际交流、合作活动。"
     methods := [.literal]
     conclusion := "开展国际交流与合作活动须由国务院银行业监督管理机构实施且与银行业监督管理事务相关。"
     scopeNote := "“可以”为裁量授权；涉跨境监管信息交换仍须遵守第 11 条第 2 款保密安排。"
     externalFacts := ["是否系国务院银行业监督管理机构、活动是否与银行业监督管理有关。"] },
   fun isNationalRegulator relatedToSupervision =>
     isNationalRegulator.and relatedToSupervision⟩

theorem art32_international_exchange_iff (n r : FactStatus) :
    (internationalExchangeAuthority.expected n r = .established ↔
      n = .established ∧ r = .established) ∧
    (internationalExchangeAuthority.expected n r = .negated ↔
      n = .negated ∨ r = .negated) :=
  ⟨FactStatus.and_eq_established_iff n r, FactStatus.and_eq_negated_iff n r⟩

/-! ## 第四章 监督管理措施（第 33、35、36 条） -/

/-- 第 33 条：要求银行业金融机构按规定报送财务报表、经营管理资料及注册会计师审计报告。 -/
@[legal_model] def periodicReportSubmissionPower :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 33) "1"
        "银行业监督管理机构根据履行职责的需要，有权要求银行业金融机构按照规定报送资产负债表、利润表和其他财务会计、统计报表、经营管理资料以及注册会计师出具的审计报告。"
     methods := [.literal]
     conclusion := "监管机构在履职需要范围内，可要求受监管机构按规定报送财务统计报表、经营管理资料以及注册会计师出具的审计报告。"
     scopeNote := "不按规定提供报表资料的罚则见第 47 条，提供虚假或隐瞒重要事实报表资料的罚则见第 46 条第 1 款第 3 项。"
     externalFacts := ["对象是否属第 2 条受监管机构、是否系履职需要、要求报送内容是否符合规定（含审计报告等）。"] },
   fun coveredInstitution dutyNeed followsRules includesRequestedDocs =>
     inScope coveredInstitution (FactStatus.all [dutyNeed, followsRules, includesRequestedDocs])⟩

theorem art33_reporting_power_iff (n r d : FactStatus) :
    (periodicReportSubmissionPower.expected .established n r d = .established ↔
      n = .established ∧ r = .established ∧ d = .established) ∧
    (periodicReportSubmissionPower.expected .established n r d = .negated ↔
      n = .negated ∨ r = .negated ∨ d = .negated) ∧
    periodicReportSubmissionPower.expected .negated n r d = .undetermined := by
  refine ⟨?_, ?_, rfl⟩
  · simp [periodicReportSubmissionPower, inScope, FactStatus.all, FactStatus.and_eq_established_iff]
  · simp [periodicReportSubmissionPower, inScope, FactStatus.all, FactStatus.and_eq_negated_iff]

/-- 第 35 条：监管谈话权（约谈董事、高级管理人员就业务活动和风险管理重大事项作出说明）。 -/
@[legal_model] def supervisoryInterviewPower :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 35) "1"
        "银行业监督管理机构根据履行职责的需要，可以与银行业金融机构董事、高级管理人员进行监督管理谈话，要求银行业金融机构董事、高级管理人员就银行业金融机构的业务活动和风险管理的重大事项作出说明。"
     methods := [.literal]
     conclusion := "监管谈话对象限定为受监管银行业金融机构的董事和高级管理人员，事项限于履职需要下的业务活动和风险管理重大事项。"
     scopeNote := "仅限本条谈话与说明要求权，普通员工或外部单位人员调查另依第 34 条或第 42 条。"
     externalFacts := ["对象是否属受监管机构董事或高级管理人员、是否基于履职需要、谈话事项是否属业务活动和风险管理重大事项。"] },
   fun coveredInstitution isDirectorOrExec dutyNeed majorBusinessOrRiskMatter =>
     inScope (coveredInstitution.and isDirectorOrExec) (dutyNeed.and majorBusinessOrRiskMatter)⟩

theorem art35_interview_requires_director_or_exec (n m : FactStatus) :
    supervisoryInterviewPower.expected .established .negated n m = .undetermined ∧
    (supervisoryInterviewPower.expected .established .established n m = .established ↔
      n = .established ∧ m = .established) ∧
    (supervisoryInterviewPower.expected .established .established n m = .negated ↔
      n = .negated ∨ m = .negated) := by
  exact ⟨rfl, FactStatus.and_eq_established_iff n m, FactStatus.and_eq_negated_iff n m⟩

/-- 第 36 条明列的银行业金融机构须向社会公众如实披露的四类信息。 -/
@[legal_model, legal_non_action] inductive PublicDisclosureCategory where
  | financialAccountingReport
  | riskManagementStatus
  | directorAndExecutiveChanges
  | otherMajorMatters
  deriving DecidableEq, Repr

@[legal_model] def publicDisclosureCategories : LegalModel (List PublicDisclosureCategory) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 36) "1"
        "银行业监督管理机构应当责令银行业金融机构按照规定，如实向社会公众披露财务会计报告、风险管理状况、董事和高级管理人员变更以及其他重大事项等信息。"
     methods := [.literal]
     conclusion := "财务会计报告、风险管理状况、董事和高管变更以及其他重大事项均属法定强制公众披露范围，且须“如实”向社会公众披露。"
     scopeNote := "未按照规定进行信息披露的处罚见第 46 条第 1 款第 4 项。" },
   [.financialAccountingReport, .riskManagementStatus,
    .directorAndExecutiveChanges, .otherMajorMatters]⟩

@[legal_model] def publicDisclosureCategoriesMapping :
    LegalModel.EnumerationMapping publicDisclosureCategories :=
  { entries := [
      ("财务会计报告", [.financialAccountingReport]),
      ("风险管理状况", [.riskManagementStatus]),
      ("董事和高级管理人员变更", [.directorAndExecutiveChanges]),
      ("其他重大事项", [.otherMajorMatters])
    ] }

/-- 第 36 条：检验银行业金融机构是否按规定如实向社会公众披露全部四类信息。 -/
@[legal_model] def publicDisclosureCompliance :
    LegalModel (FactStatus → FactStatus → (PublicDisclosureCategory → FactStatus) → FactStatus) :=
  ⟨{ source := publicDisclosureCategories.reading.source
     methods := [.literal]
     conclusion := "受监管机构须同时满足“如实”要件及四类信息全面披露要件，任一类别缺失或虚假均构成不合规。"
     scopeNote := "不替代商业银行信息披露具体豁免或延迟披露细则。"
     externalFacts := ["是否属受监管机构、披露内容是否如实、四类信息各自是否已按规定向社会公众披露。"] },
   fun coveredInstitution truthful disclosed =>
     inScope coveredInstitution
       (truthful.and (FactStatus.all (publicDisclosureCategories.expected.map disclosed)))⟩

theorem art36_disclosure_requires_truthful_and_all_categories (t : FactStatus)
    (d : PublicDisclosureCategory → FactStatus) :
    (publicDisclosureCompliance.expected .established t d = .established ↔
      t = .established ∧ ∀ c : PublicDisclosureCategory, d c = .established) ∧
    (publicDisclosureCompliance.expected .established t d = .negated ↔
      t = .negated ∨ ∃ c : PublicDisclosureCategory, d c = .negated) := by
  constructor
  · simp [publicDisclosureCompliance, inScope, publicDisclosureCategories,
      FactStatus.all, FactStatus.and_eq_established_iff]
    intro _
    constructor
    · rintro ⟨h1, h2, h3, h4⟩ c
      cases c <;> assumption
    · intro h
      exact ⟨h _, h _, h _, h _⟩
  · simp [publicDisclosureCompliance, inScope, publicDisclosureCategories,
      FactStatus.all, FactStatus.and_eq_negated_iff]
    constructor
    · rintro (ht | h1 | h2 | h3 | h4)
      · exact Or.inl ht
      · exact Or.inr ⟨_, h1⟩
      · exact Or.inr ⟨_, h2⟩
      · exact Or.inr ⟨_, h3⟩
      · exact Or.inr ⟨_, h4⟩
    · rintro (ht | ⟨c, hc⟩)
      · exact Or.inl ht
      · cases c <;> simp [hc]

end CnLaw.Semantics.Economic.CentralBankAndBankingSupervision.BankingSupervisionDuties
