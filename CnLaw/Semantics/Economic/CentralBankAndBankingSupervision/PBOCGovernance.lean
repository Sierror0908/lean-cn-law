import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation
import CnLaw.Semantics.Constitution.StateInstitutions.CentralMilitaryCommission
import CnLaw.Semantics.Constitution.StateInstitutions.HistoricalCentralInstitutions
import CnLaw.Semantics.Constitution.StateInstitutions.IndependentPowers
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国中国人民银行法》总则、组织机构与附则形式化模型

- **正式法名**：《中华人民共和国中国人民银行法》（`cn_05_023`）
- **文本版别**：2003 年 12 月 27 日修正，2004 年 2 月 1 日起施行
- **本模块覆盖条款**：第一章（第 1–4、6–9 条）、第二章（第 10–15 条）、第八章（第 52–53 条）
  （第 5、18、20、26、28、30、32–34 条已由既有模块处理，本模块不重复修改）
- **核心建模内容与边界**：
  1. 央行地位、货币政策双重目标层级、十三项法定职责明列（含 `EnumerationMapping`）及第四章业务衔接；
  2. 向全国人大常委会报告制度、防外部干涉独立性、国有资本属性、国务院金融监管协调机制；
  3. 行长与副行长任免程序（全国人大与闭会期间全国人大常委会决定分工 + 国家主席任免 vs 总理任免）、
     行长负责制、货币政策委员会备案、分支机构授权边界、兼职禁令（含基金会）与双轨保密义务；
  4. 第 52 条银行业金融机构及准用机构外延划分，以及第 53 条文本留存施行日（1995 年公布施行）与
     2003 年修正决定施行日（2004-02-01）的版别时间效力区分。
- **事实处理口径**：所有外部事实均采用三值 `FactStatus`，事实未核定时保持 `undetermined`，
  不将证据缺失推定为成立或否定。
-/

namespace CnLaw.Semantics.Economic.CentralBankAndBankingSupervision.PBOCGovernance

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Shared.ActionVocabulary

@[legal_auxiliary "通用三值作用域守卫：主体或适用前提未确立时保持未定"]
def inScope (scope result : FactStatus) : FactStatus :=
  match scope with
  | .established => result
  | _ => .undetermined

/-! ## 第一章 总则（第 1–4、6–9 条） -/

/-- 第 1 条：立法目的五要件（确立地位、明确职责、保证货币政策、完善宏观调控体系、维护金融稳定）。 -/
@[legal_model] def legislativePurpose :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2004-02-01"⟩ (.ordinary 1) "1"
        "为了确立中国人民银行的地位，明确其职责，保证国家货币政策的正确制定和执行，建立和完善中央银行宏观调控体系，维护金融稳定，制定本法。"
     methods := [.literal, .purposive]
     conclusion := "五项目标共同构成全法目的解释基准，任一要件缺失不能认定完整契合全部立法目的。"
     scopeNote := "仅刻画第 1 条目的条款的合取结构，不直接创设具体监管权限或罚则。"
     externalFacts := ["待评措施是否服务于确立央行地位、明确职责、货币政策、宏观调控体系与金融稳定。"] },
   fun status duties policy macroControl stability =>
     FactStatus.all [status, duties, policy, macroControl, stability]⟩

theorem art1_purpose_all_elements (s d p m f : FactStatus) :
    (legislativePurpose.expected s d p m f = .established ↔
      s = .established ∧ d = .established ∧ p = .established ∧
      m = .established ∧ f = .established) ∧
    (legislativePurpose.expected s d p m f = .negated ↔
      s = .negated ∨ d = .negated ∨ p = .negated ∨
      m = .negated ∨ f = .negated) := by
  simp [legislativePurpose, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第 2 条第 1–2 款：中央银行法律地位及在国务院领导下的三项核心使命。
返回 `(是否中央银行地位成立, 是否满足国务院领导下的三项核心使命)`。 -/
@[legal_model] def centralBankMandate :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2004-02-01"⟩ (.ordinary 2) "2"
        "中国人民银行在国务院领导下，制定和执行货币政策，防范和化解金融风险，维护金融稳定。"
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_05_023", "2004-02-01"⟩ (.ordinary 2) "1"
        "中国人民银行是中华人民共和国的中央银行。", .relatedProvision, "第 2 条第 1 款确立中央银行地位。"⟩]
     conclusion := "第一款确立央行身份；第二款要求在国务院领导下同时具备制定执行货币政策、防范化解金融风险与维护金融稳定三项职能导向。"
     scopeNote := "仅核对法定职能框架，不替代具体货币政策审批（第 5 条）或检查权限（第 32–34 条）。"
     externalFacts := ["主体身份核定、是否在国务院领导下履职、三项职能事实。"] },
   fun isPboc underStateCouncil monetaryPolicy riskPrevention stability =>
     (isPboc, inScope isPboc (FactStatus.all [underStateCouncil, monetaryPolicy, riskPrevention, stability]))⟩

theorem art2_mandate_requires_state_council_leadership (p m r s : FactStatus) :
    (centralBankMandate.expected .established .negated m r s).2 = .negated ∧
    ((centralBankMandate.expected .established p m r s).2 = .established ↔
      p = .established ∧ m = .established ∧ r = .established ∧ s = .established) ∧
    ((centralBankMandate.expected .established p m r s).2 = .negated ↔
      p = .negated ∨ m = .negated ∨ r = .negated ∨ s = .negated) := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [centralBankMandate, inScope, FactStatus.all, FactStatus.and_eq_established_iff]
  · simp [centralBankMandate, inScope, FactStatus.all, FactStatus.and_eq_negated_iff]

/-- 第 3 条：货币政策目标的层级结构（以保持币值稳定为前提，并以此促进经济增长）。
返回 `(币值稳定目标是否成立, 完整货币政策目标是否成立)`。 -/
@[legal_model] def monetaryPolicyObjective :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2004-02-01"⟩ (.ordinary 3) "1"
        "货币政策目标是保持货币币值的稳定，并以此促进经济增长。"
     methods := [.literal, .purposive]
     conclusion := "保持货币币值稳定为首要前提，“并以此”表明促进经济增长须建立在币值稳定之上，不能以牺牲币值稳定单方面宣称符合法定目标。"
     scopeNote := "仅刻画第 3 条目标约束关系，不定量规定通胀率或增长率指标。"
     externalFacts := ["政策措施是否有助于保持币值稳定、是否以此促进经济增长。"] },
   fun currencyStability economicGrowth =>
     (currencyStability, currencyStability.and economicGrowth)⟩

theorem art3_stability_prerequisite_for_goal (g : FactStatus) :
    (monetaryPolicyObjective.expected .negated g).2 = .negated ∧
    ((monetaryPolicyObjective.expected .established g).2 = .established ↔ g = .established) ∧
    ((monetaryPolicyObjective.expected .established g).2 = .negated ↔ g = .negated) := by
  cases g <;> decide

/-- 第 4 条第 1 款明列的中国人民银行十三项法定职责类别。 -/
@[legal_model, legal_non_action] inductive PBOCDuty where
  | issueOrdersAndRules
  | monetaryPolicy
  | rmbIssuanceAndCirculation
  | interbankLendingAndBondMarket
  | foreignExchangeControl
  | goldMarketSupervision
  | foreignExchangeAndGoldReserves
  | manageTreasury
  | paymentAndClearingSystems
  | antiMoneyLaundering
  | financialStatisticsAndAnalysis
  | internationalFinancialActivity
  | otherStateCouncilDuties
  deriving DecidableEq, Repr

@[legal_model] def enumeratedDuties : LegalModel (List PBOCDuty) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2004-02-01"⟩ (.ordinary 4) "1"
        "中国人民银行履行下列职责：（一）发布与履行其职责有关的命令和规章；（二）依法制定和执行货币政策；（三）发行人民币，管理人民币流通；（四）监督管理银行间同业拆借市场和银行间债券市场；（五）实施外汇管理，监督管理银行间外汇市场；（六）监督管理黄金市场；（七）持有、管理、经营国家外汇储备、黄金储备；（八）经理国库；（九）维护支付、清算系统的正常运行；（十）指导、部署金融业反洗钱工作，负责反洗钱的资金监测；（十一）负责金融业的统计、调查、分析和预测；（十二）作为国家的中央银行，从事有关的国际金融活动；（十三）国务院规定的其他职责。"
     methods := [.literal]
     conclusion := "第 4 条第 1 款前十二项为明列职责，第十三项为经国务院明确规定的兜底职责。"
     scopeNote := "仅列明第 4 条第 1 款职责清单，具体业务权限与禁令受第四章、第五章约束。" },
   [.issueOrdersAndRules, .monetaryPolicy, .rmbIssuanceAndCirculation,
    .interbankLendingAndBondMarket, .foreignExchangeControl, .goldMarketSupervision,
    .foreignExchangeAndGoldReserves, .manageTreasury, .paymentAndClearingSystems,
    .antiMoneyLaundering, .financialStatisticsAndAnalysis, .internationalFinancialActivity,
    .otherStateCouncilDuties]⟩

@[legal_model] def enumeratedDutiesMapping : LegalModel.EnumerationMapping enumeratedDuties :=
  { entries := [
      ("发布与履行其职责有关的命令和规章", [.issueOrdersAndRules]),
      ("依法制定和执行货币政策", [.monetaryPolicy]),
      ("发行人民币，管理人民币流通", [.rmbIssuanceAndCirculation]),
      ("监督管理银行间同业拆借市场和银行间债券市场", [.interbankLendingAndBondMarket]),
      ("实施外汇管理，监督管理银行间外汇市场", [.foreignExchangeControl]),
      ("监督管理黄金市场", [.goldMarketSupervision]),
      ("持有、管理、经营国家外汇储备、黄金储备", [.foreignExchangeAndGoldReserves]),
      ("经理国库", [.manageTreasury]),
      ("维护支付、清算系统的正常运行", [.paymentAndClearingSystems]),
      ("指导、部署金融业反洗钱工作，负责反洗钱的资金监测", [.antiMoneyLaundering]),
      ("负责金融业的统计、调查、分析和预测", [.financialStatisticsAndAnalysis]),
      ("作为国家的中央银行，从事有关的国际金融活动", [.internationalFinancialActivity]),
      ("国务院规定的其他职责", [.otherStateCouncilDuties])
    ] }

@[legal_model, legal_organization_use] def art4DutyStateCouncilRef :
    OrganizationReferences enumeratedDutiesMapping :=
  ⟨fun d => match d with
    | .otherStateCouncilDuties => some (.organization stateCouncilOrgId)
    | _ => none⟩

/-- 第 4 条第 1 款第 13 项兜底职责授权检验与第 4 条第 2 款金融业务活动准入检验。
返回 `(该项职责是否具备法定依据, 第 2 款金融业务活动是否合宪合法)`。 -/
@[legal_model] def dutyAndChapter4Business :
    LegalModel (PBOCDuty → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2004-02-01"⟩ (.ordinary 4) "2"
        "中国人民银行为执行货币政策，可以依照本法第四章的有关规定从事金融业务活动。"
     methods := [.literal, .systematic]
     supporting := [⟨enumeratedDuties.reading.source, .relatedProvision, "结合第 4 条第 1 款区分直接法定职责与国务院另行规定职责。"⟩]
     conclusion := "前十二项职责由本法直接授予；第十三项须另行核验国务院规定。从事金融业务活动须同时具备执行货币政策目的与第四章授权依据。"
     scopeNote := "第 2 款不豁免第四章第 26、28–30 条的具体禁止性规范。"
     externalFacts := ["国务院是否明确规定该兜底职责、是否出于执行货币政策目的、是否符合第四章有关规定。"] },
   fun duty stateCouncilPrescribed forMonetaryPolicy compliesChapter4 =>
     let dutyAuth := match duty with
       | .otherStateCouncilDuties => stateCouncilPrescribed
       | _ => .established
     (dutyAuth, forMonetaryPolicy.and compliesChapter4)⟩

theorem art4_residual_duty_requires_state_council (sc m c : FactStatus) :
    (dutyAndChapter4Business.expected .otherStateCouncilDuties sc m c).1 = sc ∧
    (dutyAndChapter4Business.expected .monetaryPolicy sc m c).1 = .established ∧
    ((dutyAndChapter4Business.expected .monetaryPolicy sc m c).2 = .established ↔
      m = .established ∧ c = .established) ∧
    ((dutyAndChapter4Business.expected .monetaryPolicy sc m c).2 = .negated ↔
      m = .negated ∨ c = .negated) := by
  exact ⟨rfl, rfl, FactStatus.and_eq_established_iff m c, FactStatus.and_eq_negated_iff m c⟩

/-- 第 6 条：中国人民银行向全国人民代表大会常务委员会提出工作报告义务。 -/
@[legal_model] def npcscWorkReportDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2004-02-01"⟩ (.ordinary 6) "1"
        "中国人民银行应当向全国人民代表大会常务委员会提出有关货币政策情况和金融业运行情况的工作报告。"
     methods := [.literal]
     conclusion := "向全国人大常委会提交的工作报告须同时涵盖货币政策情况与金融业运行情况，缺任一项均未完整履职。"
     scopeNote := "仅核报告对象与两项法定内容，不替代人大常委会的具体议事排期规则。"
     externalFacts := ["报告对象是否为全国人大常委会、报告是否涵盖货币政策情况、是否涵盖金融业运行情况。"] },
   fun toNpcsc coversMonetary coversFinancialSector =>
     FactStatus.all [toNpcsc, coversMonetary, coversFinancialSector]⟩

theorem art6_report_requires_both_topics (t m f : FactStatus) :
    (npcscWorkReportDuty.expected t m f = .established ↔
      t = .established ∧ m = .established ∧ f = .established) ∧
    (npcscWorkReportDuty.expected t m f = .negated ↔
      t = .negated ∨ m = .negated ∨ f = .negated) := by
  simp [npcscWorkReportDuty, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第 7 条明列的四类不得干涉中国人民银行独立履职的外部主体。 -/
@[legal_model, legal_non_action] inductive ExternalInterferer where
  | localGovernment
  | governmentDepartment
  | socialOrganization
  | individual
  deriving DecidableEq, Repr

@[legal_model] def prohibitedInterferers : LegalModel (List ExternalInterferer) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2004-02-01"⟩ (.ordinary 7) "1"
        "中国人民银行在国务院领导下依法独立执行货币政策，履行职责，开展业务，不受地方政府、各级政府部门、社会团体和个人的干涉。"
     methods := [.literal]
     conclusion := "地方政府、各级政府部门、社会团体与个人四类主体均不得干涉中国人民银行依法独立履职。"
     scopeNote := "仅列明第 7 条禁止干涉的外部主体，不含国务院依法实施的法定领导。" },
   [.localGovernment, .governmentDepartment, .socialOrganization, .individual]⟩

@[legal_model] def prohibitedInterferersMapping :
    LegalModel.EnumerationMapping prohibitedInterferers :=
  { entries := [
      ("地方政府", [.localGovernment]),
      ("各级政府部门", [.governmentDepartment]),
      ("社会团体", [.socialOrganization]),
      ("个人", [.individual])
    ] }

@[legal_model, legal_organization_use] def prohibitedInterferersOrgRef :
    OrganizationReferences prohibitedInterferersMapping :=
  ⟨fun
    | .socialOrganization => some (.organizationType CnLaw.Semantics.Constitution.IndependentPowers.socialGroupType)
    | _ => none⟩

/-- 第 7 条：央行独立性与反外部干涉判断。
返回 `(是否处于国务院依法领导框架下, 外部主体干预行为是否构成第 7 条禁止的干涉)`。 -/
@[legal_model] def independenceGuarantee :
    LegalModel (FactStatus → (ExternalInterferer → FactStatus) → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2004-02-01"⟩ (.ordinary 7) "1"
        "中国人民银行在国务院领导下依法独立执行货币政策，履行职责，开展业务，不受地方政府、各级政府部门、社会团体和个人的干涉。"
     methods := [.literal]
     conclusion := "四类外部主体中任一主体实施干涉即违反第 7 条；国务院的法定领导不归入上述外部干涉。"
     scopeNote := "仅判定干涉违禁性，强令提供贷款或担保的追责另依第 49 条处理。"
     externalFacts := ["央行是否在国务院领导下依法履职、四类主体是否实施干涉行为。"] },
   fun underStateCouncil interferes =>
     let anyInterference := (prohibitedInterferers.expected.map interferes).foldr FactStatus.or .negated
     (underStateCouncil, anyInterference)⟩

theorem art7_any_external_interference_prohibited (sc : FactStatus)
    (interferes : ExternalInterferer → FactStatus) :
    ((independenceGuarantee.expected sc interferes).2 = .established ↔
      ∃ a : ExternalInterferer, interferes a = .established) ∧
    ((independenceGuarantee.expected sc interferes).2 = .negated ↔
      ∀ a : ExternalInterferer, interferes a = .negated) := by
  constructor
  · simp [independenceGuarantee, prohibitedInterferers, FactStatus.or_eq_established_iff]
    constructor
    · rintro (h | h | h | h) <;> exact ⟨_, h⟩
    · rintro ⟨a, ha⟩
      cases a <;> simp [ha]
  · simp [independenceGuarantee, prohibitedInterferers, FactStatus.or_eq_negated_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩ a
      cases a <;> assumption
    · intro h
      exact ⟨h _, h _, h _, h _⟩

/-- 第 8 条：中国人民银行资本的完全国家出资与国家所有规则。 -/
@[legal_model] def stateCapitalOwnership : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2004-02-01"⟩ (.ordinary 8) "1"
        "中国人民银行的全部资本由国家出资，属于国家所有。"
     methods := [.literal]
     conclusion := "全部资本须同时满足国家出资与国家所有两项权属要件，排斥非国家资本入股。"
     scopeNote := "仅核定资本归属要件，不涉及央行年度财务盈亏核算（第 39 条）。"
     externalFacts := ["全部资本是否由国家出资、权属是否完全属于国家所有。"] },
   fun fundedByState ownedByState => fundedByState.and ownedByState⟩

theorem art8_capital_state_owned_iff (f o : FactStatus) :
    (stateCapitalOwnership.expected f o = .established ↔
      f = .established ∧ o = .established) ∧
    (stateCapitalOwnership.expected f o = .negated ↔
      f = .negated ∨ o = .negated) :=
  ⟨FactStatus.and_eq_established_iff f o, FactStatus.and_eq_negated_iff f o⟩

/-- 第 9 条：国务院建立金融监督管理协调机制并规定具体办法。 -/
@[legal_model] def coordinationMechanismAuthority :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2004-02-01"⟩ (.ordinary 9) "1"
        "国务院建立金融监督管理协调机制，具体办法由国务院规定。"
     methods := [.literal]
     conclusion := "金融监管协调机制的设立权与具体办法制定权均归属于国务院。"
     scopeNote := "仅核对法定建立与规定主体，不涵盖具体协调会议制度的细节。"
     externalFacts := ["协调机制是否由国务院建立、具体办法是否由国务院规定。"] },
   fun establishedBySC rulesBySC => establishedBySC.and rulesBySC⟩

theorem art9_coordination_requires_state_council (e r : FactStatus) :
    (coordinationMechanismAuthority.expected e r = .established ↔
      e = .established ∧ r = .established) ∧
    (coordinationMechanismAuthority.expected e r = .negated ↔
      e = .negated ∨ r = .negated) :=
  ⟨FactStatus.and_eq_established_iff e r, FactStatus.and_eq_negated_iff e r⟩

/-! ## 第二章 组织机构（第 10–15 条） -/

/-- 第 10 条第 1 款：行长职数唯一性（行长一人）与副行长设置（若干人）。 -/
@[legal_model] def leadershipComposition : LegalModel (Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2004-02-01"⟩ (.ordinary 10) "1"
        "中国人民银行设行长一人，副行长若干人。"
     methods := [.literal]
     conclusion := "行长职数严格为 1 人（0 人或 2 人以上均不符合）；副行长人数为若干人，至少设 1 人即不违背“若干人”文义。"
     scopeNote := "仅检验法定职数配置，不推定在任人员具体名额上限。"
     externalFacts := ["核定的行长设置人数与副行长设置人数。"] },
   fun governorCount deputyCount =>
     match governorCount, deputyCount with
     | some g, some d => FactStatus.ofBool (decide (g = 1 ∧ 1 ≤ d))
     | some g, none => if g ≠ 1 then .negated else .undetermined
     | none, some d => if d = 0 then .negated else .undetermined
     | none, none => .undetermined⟩

theorem art10_single_governor_boundary (g d : Nat) :
    (leadershipComposition.expected (some g) (some d) = .established ↔ g = 1 ∧ 1 ≤ d) ∧
    (leadershipComposition.expected (some g) (some d) = .negated ↔ ¬ (g = 1 ∧ 1 ≤ d)) := by
  by_cases h1 : g = 1 <;> by_cases h2 : 1 ≤ d <;>
    simp [leadershipComposition, h1, h2, FactStatus.ofBool]

/-- 第 10 条第 2 款：行长与副行长的法定提名、决定与任免程序。
`npcInSession = .established` 时须由全国人大决定，`npcInSession = .negated`（全国人大闭会期间）时须由全国人大常委会决定；
无论闭会与否，均须国务院总理提名并由中华人民共和国主席任免。副行长直接由国务院总理任免。
返回 `(行长任免程序是否完备, 副行长任免程序是否完备)`。 -/
@[legal_model] def governorAndDeputyAppointment :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2004-02-01"⟩ (.ordinary 10) "2"
        "中国人民银行行长的人选，根据国务院总理的提名，由全国人民代表大会决定；全国人民代表大会闭会期间，由全国人民代表大会常务委员会决定，由中华人民共和国主席任免。中国人民银行副行长由国务院总理任免。"
     methods := [.literal]
     conclusion := "行长须经总理提名、按全国人大是否闭会分别由全国人大或全国人大常委会决定，再由国家主席任免；全国人大开会期间不得以常委会决定替代。副行长由国务院总理任免。"
     scopeNote := "仅核程序链条完备性，不审查候选人实质任职资格。"
     externalFacts := ["全国人大是否处于开会期间、总理是否提名、全国人大是否决定、全国人大常委会是否决定、国家主席是否任免、总理是否任免副行长。"] },
   fun npcInSession premierNominated npcDecided npcscDecided presidentActed premierDeputyActed =>
     let decisionValid := match npcInSession with
       | .established => npcDecided
       | .negated => npcscDecided
       | .undetermined => .undetermined
     (FactStatus.all [premierNominated, decisionValid, presidentActed], premierDeputyActed)⟩

theorem art10_npcsc_cannot_replace_npc_in_session (p d : FactStatus) :
    (governorAndDeputyAppointment.expected .established .established .negated .established p d).1 =
      .negated ∧
    ((governorAndDeputyAppointment.expected .negated .established .negated .established p d).1 =
      .established ↔ p = .established) ∧
    ((governorAndDeputyAppointment.expected .negated .established .negated .established p d).1 =
      .negated ↔ p = .negated) := by
  cases p <;> cases d <;> decide

theorem art10_governor_requires_president_and_premier (s n c d : FactStatus) :
    (governorAndDeputyAppointment.expected s .negated n c .established d).1 = .negated ∧
    (governorAndDeputyAppointment.expected s .established n c .negated d).1 = .negated := by
  cases s <;> cases n <;> cases c <;> cases d <;> decide

/-- 第 11 条：行长负责制与副行长协助分工。 -/
@[legal_model] def governorResponsibilitySystem :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2004-02-01"⟩ (.ordinary 11) "1"
        "中国人民银行实行行长负责制。行长领导中国人民银行的工作，副行长协助行长工作。"
     methods := [.literal]
     conclusion := "内部治理实行行长负责制，行长行使全面领导职责，副行长处于协助地位。"
     scopeNote := "仅刻画行长与副行长的法定领导协助结构，不涉及外部宏观决策报批。"
     externalFacts := ["行长是否依法领导工作、副行长是否处于协助行长工作的地位。"] },
   fun governorLeads deputyAssists => governorLeads.and deputyAssists⟩

theorem art11_responsibility_iff (l a : FactStatus) :
    (governorResponsibilitySystem.expected l a = .established ↔
      l = .established ∧ a = .established) ∧
    (governorResponsibilitySystem.expected l a = .negated ↔
      l = .negated ∨ a = .negated) :=
  ⟨FactStatus.and_eq_established_iff l a, FactStatus.and_eq_negated_iff l a⟩

/-- 第 12 条：货币政策委员会的设立、国务院规定与全国人大常委会备案、宏观调控作用。 -/
@[legal_model] def monetaryPolicyCommitteeSetup :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2004-02-01"⟩ (.ordinary 12) "1"
        "中国人民银行设立货币政策委员会。货币政策委员会的职责、组成和工作程序，由国务院规定，报全国人民代表大会常务委员会备案。"
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_05_023", "2004-02-01"⟩ (.ordinary 12) "2"
        "中国人民银行货币政策委员会应当在国家宏观调控、货币政策制定和调整中，发挥重要作用。", .relatedProvision, "第 12 条第 2 款规定委员会的法定职能定位。"⟩]
     conclusion := "委员会职责、组成和工作程序须由国务院规定，且须报全国人大常委会备案；同时确认设立与法定作用发挥。"
     scopeNote := "仅核第 12 条组织设立与备案要求，不直接列举国务院条例中的具体委员席位。"
     externalFacts := ["是否设立货币政策委员会、规则是否由国务院规定、是否已报全国人大常委会备案、是否在宏观调控与货币政策中发挥作用。"] },
   fun isSetUp rulesBySC filedWithNpcsc playsRole =>
     (FactStatus.all [isSetUp, rulesBySC, filedWithNpcsc], isSetUp.and playsRole)⟩

theorem art12_committee_requires_sc_rules_and_npcsc_filing (e r f p : FactStatus) :
    ((monetaryPolicyCommitteeSetup.expected e r f p).1 = .established ↔
      e = .established ∧ r = .established ∧ f = .established) ∧
    ((monetaryPolicyCommitteeSetup.expected e r f p).1 = .negated ↔
      e = .negated ∨ r = .negated ∨ f = .negated) := by
  simp [monetaryPolicyCommitteeSetup, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第 13 条：分支机构作为派出机构的统一领导管理及授权行事边界。
返回 `(设立与统一管理是否合规, 分支机构具体履职是否具授权依据)`。 -/
@[legal_model] def branchAuthority :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2004-02-01"⟩ (.ordinary 13) "2"
        "中国人民银行的分支机构根据中国人民银行的授权，维护本辖区的金融稳定，承办有关业务。"
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_05_023", "2004-02-01"⟩ (.ordinary 13) "1"
        "中国人民银行根据履行职责的需要设立分支机构，作为中国人民银行的派出机构。中国人民银行对分支机构实行统一领导和管理。", .relatedProvision, "第 13 条第 1 款界定派出机构属性与统一领导。"⟩]
     conclusion := "分支机构系央行派出机构，实行统一领导管理；其维护本辖区金融稳定及承办业务须在总行明确授权及本辖区范围内进行。"
     scopeNote := "分支机构越权或跨辖区履职不能由第 13 条授权成立。"
     externalFacts := ["是否依法设立并受统一领导、是否获总行明确授权、行为是否限于本辖区及授权业务范围。"] },
   fun unifiedLeadership hasAuthorization withinJurisdiction withinBusiness =>
     (unifiedLeadership, FactStatus.all [unifiedLeadership, hasAuthorization, withinJurisdiction, withinBusiness])⟩

theorem art13_branch_cannot_act_without_authorization (u j b : FactStatus) :
    (branchAuthority.expected u .negated j b).2 = .negated ∧
    ((branchAuthority.expected .established .established j b).2 = .established ↔
      j = .established ∧ b = .established) ∧
    ((branchAuthority.expected .established .established j b).2 = .negated ↔
      j = .negated ∨ b = .negated) := by
  refine ⟨?_, ?_, ?_⟩
  · cases u <;> cases j <;> cases b <;> decide
  · simp [branchAuthority, FactStatus.all, FactStatus.and_eq_established_iff]
  · simp [branchAuthority, FactStatus.all, FactStatus.and_eq_negated_iff]

/-- 第 14 条明列禁止央行工作人员兼职的三类实体。 -/
@[legal_model, legal_non_action] inductive ProhibitedConcurrentEntity where
  | financialInstitution
  | enterprise
  | foundation
  deriving DecidableEq, Repr

@[legal_model] def prohibitedConcurrentEntities : LegalModel (List ProhibitedConcurrentEntity) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2004-02-01"⟩ (.ordinary 14) "1"
        "中国人民银行的行长、副行长及其他工作人员应当恪尽职守，不得滥用职权、徇私舞弊，不得在任何金融机构、企业、基金会兼职。"
     methods := [.literal]
     conclusion := "央行工作人员禁止在任何金融机构、企业或基金会兼职；本法明确将基金会与金融机构、企业并列禁止。"
     scopeNote := "仅限本条明列的兼职禁止实体类别，不自动推广至无明文列举的学术或公益兼职。" },
   [.financialInstitution, .enterprise, .foundation]⟩

@[legal_model] def prohibitedConcurrentEntitiesMapping :
    LegalModel.EnumerationMapping prohibitedConcurrentEntities :=
  { entries := [
      ("金融机构", [.financialInstitution]),
      ("企业", [.enterprise]),
      ("基金会", [.foundation])
    ] }

/-- 第 14 条：央行工作人员勤勉廉洁与禁止兼职义务检验。
返回 `(是否违反职务廉洁禁令, 是否违反禁止兼职禁令)`。 -/
@[legal_model] def staffIntegrityAndMoonlighting :
    LegalModel (FactStatus → FactStatus → FactStatus →
      (ProhibitedConcurrentEntity → FactStatus) → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2004-02-01"⟩ (.ordinary 14) "1"
        "中国人民银行的行长、副行长及其他工作人员应当恪尽职守，不得滥用职权、徇私舞弊，不得在任何金融机构、企业、基金会兼职。"
     methods := [.literal]
     conclusion := "行长、副行长及其他工作人员滥用职权或徇私舞弊即违反职务廉洁禁令；在金融机构、企业、基金会任一类实体兼职即违反兼职禁令。"
     scopeNote := "仅判断第 14 条行为禁令违背，具体行政处分或刑事追责另依第 51 条处理。"
     externalFacts := ["主体是否属于央行行长/副行长或其他工作人员、是否滥用职权、是否徇私舞弊、是否在三类实体兼职。"] },
   fun isPbocStaff abusePower favoritism holdsConcurrent =>
     let concurrentBreach :=
       (prohibitedConcurrentEntities.expected.map holdsConcurrent).foldr FactStatus.or .negated
     (inScope isPbocStaff (abusePower.or favoritism), inScope isPbocStaff concurrentBreach)⟩

theorem art14_foundation_moonlighting_prohibited (a f : FactStatus) :
    (staffIntegrityAndMoonlighting.expected .established a f
      (fun e => if e = .foundation then .established else .negated)).2 = .established := by
  rfl

theorem art14_concurrent_breach_iff (a f : FactStatus)
    (holds : ProhibitedConcurrentEntity → FactStatus) :
    ((staffIntegrityAndMoonlighting.expected .established a f holds).2 = .established ↔
      ∃ e : ProhibitedConcurrentEntity, holds e = .established) ∧
    ((staffIntegrityAndMoonlighting.expected .established a f holds).2 = .negated ↔
      ∀ e : ProhibitedConcurrentEntity, holds e = .negated) := by
  constructor
  · simp [staffIntegrityAndMoonlighting, inScope, prohibitedConcurrentEntities,
      FactStatus.or_eq_established_iff]
    constructor
    · rintro (h | h | h) <;> exact ⟨_, h⟩
    · rintro ⟨e, he⟩
      cases e <;> simp [he]
  · simp [staffIntegrityAndMoonlighting, inScope, prohibitedConcurrentEntities,
      FactStatus.or_eq_negated_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩ e
      cases e <;> assumption
    · intro h
      exact ⟨h _, h _, h _⟩

/-- 第 15 条：央行工作人员保守国家秘密与履职相关金融机构及当事人秘密的双轨保密义务。 -/
@[legal_model] def staffSecrecyObligation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2004-02-01"⟩ (.ordinary 15) "1"
        "中国人民银行的行长、副行长及其他工作人员，应当依法保守国家秘密，并有责任为与履行其职责有关的金融机构及当事人保守秘密。"
     methods := [.literal]
     conclusion := "工作人员同时负有保守国家秘密和保守履职相关金融机构及当事人秘密两项义务，缺一即未满足保密义务。"
     scopeNote := "仅判定第 15 条保密义务是否全面遵守，泄密追责另依第 50 条处理。"
     externalFacts := ["主体是否属于央行工作人员、是否保守国家秘密、是否保守履职相关金融机构及当事人秘密。"] },
   fun isPbocStaff keepsStateSecret keepsClientSecret =>
     inScope isPbocStaff (keepsStateSecret.and keepsClientSecret)⟩

theorem art15_secrecy_requires_both (s c : FactStatus) :
    (staffSecrecyObligation.expected .established s c = .established ↔
      s = .established ∧ c = .established) ∧
    (staffSecrecyObligation.expected .established s c = .negated ↔
      s = .negated ∨ c = .negated) :=
  ⟨FactStatus.and_eq_established_iff s c, FactStatus.and_eq_negated_iff s c⟩

/-! ## 第八章 附则（第 52–53 条） -/

/-- 第 52 条第 1 款明列的银行业金融机构类别。 -/
@[legal_model, legal_non_action] inductive BankingEntityKind where
  | commercialBank
  | urbanCreditCooperative
  | ruralCreditCooperative
  | otherDepositTakingInstitution
  | policyBank
  deriving DecidableEq, Repr

@[legal_model] def bankingEntityKinds : LegalModel (List BankingEntityKind) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2004-02-01"⟩ (.ordinary 52) "1"
        "本法所称银行业金融机构，是指在中华人民共和国境内设立的商业银行、城市信用合作社、农村信用合作社等吸收公众存款的金融机构以及政策性银行。"
     methods := [.literal]
     conclusion := "境内设立的商业银行、城市信用合作社、农村信用合作社、其他吸收公众存款的金融机构及政策性银行均属本法所称银行业金融机构。"
     scopeNote := "仅界定《中国人民银行法》第 52 条第 1 款意义上的银行业金融机构，须同时满足境内设立要件。" },
   [.commercialBank, .urbanCreditCooperative, .ruralCreditCooperative,
    .otherDepositTakingInstitution, .policyBank]⟩

@[legal_model] def bankingEntityKindsMapping :
    LegalModel.EnumerationMapping bankingEntityKinds :=
  { entries := [
      ("商业银行", [.commercialBank]),
      ("城市信用合作社", [.urbanCreditCooperative]),
      ("农村信用合作社", [.ruralCreditCooperative]),
      ("吸收公众存款的金融机构", [.otherDepositTakingInstitution]),
      ("政策性银行", [.policyBank])
    ] }

/-- 第 52 条第 2 款准用本法对银行业金融机构规定的非银金融机构类别。 -/
@[legal_model, legal_non_action] inductive ExtendedFinancialEntityKind where
  | assetManagementCompany
  | trustInvestmentCompany
  | financeCompany
  | financialLeasingCompany
  | otherApprovedFinancialInstitution
  deriving DecidableEq, Repr

@[legal_model] def extendedFinancialEntityKinds : LegalModel (List ExtendedFinancialEntityKind) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2004-02-01"⟩ (.ordinary 52) "2"
        "在中华人民共和国境内设立的金融资产管理公司、信托投资公司、财务公司、金融租赁公司以及经国务院银行业监督管理机构批准设立的其他金融机构，适用本法对银行业金融机构的规定。"
     methods := [.literal]
     conclusion := "境内设立的金融资产管理公司、信托投资公司、财务公司、金融租赁公司及经国务院银行业监管机构批准设立的其他金融机构，准用本法关于银行业金融机构的规定。"
     scopeNote := "准用范围不含境外设立机构；第五类须另核国务院银行业监督管理机构批准设立事实。" },
   [.assetManagementCompany, .trustInvestmentCompany, .financeCompany,
    .financialLeasingCompany, .otherApprovedFinancialInstitution]⟩

@[legal_model] def extendedFinancialEntityKindsMapping :
    LegalModel.EnumerationMapping extendedFinancialEntityKinds :=
  { entries := [
      ("金融资产管理公司", [.assetManagementCompany]),
      ("信托投资公司", [.trustInvestmentCompany]),
      ("财务公司", [.financeCompany]),
      ("金融租赁公司", [.financialLeasingCompany]),
      ("经国务院银行业监督管理机构批准设立的其他金融机构", [.otherApprovedFinancialInstitution])
    ] }

/-- 第 52 条第 1–2 款：判断境内设立机构是否属于本法银行业金融机构或准用范围。
第一款对象只核境内设立；第二款对象除境内设立外，兜底项还须核国务院银行业监督管理机构批准。 -/
@[legal_model] def art52Coverage :
    LegalModel (FactStatus → Sum BankingEntityKind ExtendedFinancialEntityKind →
      FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2004-02-01"⟩ (.ordinary 52) "1"
        "本法所称银行业金融机构，是指在中华人民共和国境内设立的商业银行、城市信用合作社、农村信用合作社等吸收公众存款的金融机构以及政策性银行。"
     methods := [.literal, .systematic]
     supporting := [⟨extendedFinancialEntityKinds.reading.source, .relatedProvision, "第 52 条第 2 款扩展准用范围。"⟩]
     conclusion := "两款均以在中华人民共和国境内设立为前提；第二款兜底机构还须核定经国务院银行业监督管理机构批准设立。"
     scopeNote := "仅判定《中国人民银行法》语境下是否适用银行业金融机构条款，不替代第 23 条第 4 项及第 28 条对“商业银行”的狭义限定。"
     externalFacts := ["机构是否在中华人民共和国境内设立、机构类型归属、兜底机构是否经国务院银行业监督管理机构批准设立。"] },
   fun domestic kind regulatorApproved =>
     match kind with
     | .inl _ => domestic
     | .inr .otherApprovedFinancialInstitution => domestic.and regulatorApproved
     | .inr _ => domestic⟩

theorem art52_domestic_required (k : Sum BankingEntityKind ExtendedFinancialEntityKind)
    (app : FactStatus) :
    art52Coverage.expected .negated k app = .negated ∧
    art52Coverage.expected .established (.inl .policyBank) app = .established ∧
    (art52Coverage.expected .established (.inr .otherApprovedFinancialInstitution) app = .established ↔
      app = .established) ∧
    (art52Coverage.expected .established (.inr .otherApprovedFinancialInstitution) app = .negated ↔
      app = .negated) := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · cases k with
    | inl _ => rfl
    | inr e => cases e <;> rfl
  · cases app <;> decide
  · cases app <;> decide

/-- 第 53 条：文本末条施行日期条款与 2003 年修正决定施行日的区分检验。
输入查询日（`YYYYMMDD` 格式整数）。返回：
- 分量 1：按 1995 年原法公布施行日（`19950318`）文本字面判断；
- 分量 2：按 2003 年修正决定明示施行日（`20040201`）对修正新增/修改条款的生效判断。 -/
@[legal_model] def art53EffectiveDateContrast : LegalModel (Nat → Bool × Bool) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2004-02-01"⟩ (.ordinary 53) "1"
        "本法自公布之日起施行。"
     methods := [.literal, .historical]
     conclusion := "2003 年修正文本末条保留 1995 年 3 月 18 日原法“自公布之日起施行”字句，而 2003 年 12 月 27 日修正决定规定自 2004 年 2 月 1 日起施行；对 2003 年新增或修改条款，机械套用第 53 条原公布日会产生溯及错判。"
     scopeNote := "仅对比原法公布施行日与 2003 年修正决定施行日的时间边界，不自动决定具体个案溯及力。"
     assumptions := ["日期采用 YYYYMMDD 整数表示：19950318 为原法公布施行日，20040201 为 2003 年修正决定施行日。"] },
   fun day => (decide (19950318 ≤ day), decide (20040201 ≤ day))⟩

/-- 在 1995-03-18 至 2004-01-31 之间（包括 2003-12-27 修正公布日至 2004-01-31 缓冲期），
仅凭第 53 条正文与按 2003 年修正决定施行日得出相反生效结论。 -/
theorem art53_amendment_window_divergence (day : Nat)
    (h1 : 19950318 ≤ day) (h2 : day < 20040201) :
    Interpretation.DisagreeOn (fun d : Nat => d = day)
      (fun d => (art53EffectiveDateContrast.expected d).1 = true)
      (fun d => (art53EffectiveDateContrast.expected d).2 = true) := by
  refine ⟨day, rfl, Or.inl ⟨?_, ?_⟩⟩
  · simp [art53EffectiveDateContrast, h1]
  · simp [art53EffectiveDateContrast]
    omega

example : (art53EffectiveDateContrast.expected 20031227) = (true, false) ∧
    (art53EffectiveDateContrast.expected 20040131) = (true, false) ∧
    (art53EffectiveDateContrast.expected 20040201) = (true, true) := by decide

example : art4DutyStateCouncilRef.referent .otherStateCouncilDuties =
    some (.organization stateCouncilOrgId) := by decide

end CnLaw.Semantics.Economic.CentralBankAndBankingSupervision.PBOCGovernance
