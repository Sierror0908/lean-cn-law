import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation
import CnLaw.Semantics.Constitution.StateInstitutions.CentralMilitaryCommission
import CnLaw.Semantics.Constitution.StateInstitutions.HistoricalCentralInstitutions
import CnLaw.Semantics.Constitution.StateInstitutions.IndependentPowers

/-!
# 《中华人民共和国银行业监督管理法》总则、监督管理机构与附则形式化模型

- **正式法名**：《中华人民共和国银行业监督管理法》（`cn_05_035`）
- **文本版别**：2006 年 10 月 31 日修正，2007 年 1 月 1 日起施行
- **本模块覆盖条款**：第一章（第 1–7 条）、第二章（第 8–14 条）、第六章（第 50–52 条）
- **核心建模内容与边界**：
  1. 立法目的、四款监管管辖权结构（全国银行业金融机构 + 境内非银准用机构 + 经批准境外机构及境外业务活动）、
     监管目标（合法稳健运行、公众信心、公平竞争）、依法公开公正效率四原则；
  2. 监管独立性及防外部干涉、与央行及其他金融监管机构信息共享机制（与《中国人民银行法》第 35 条第 2 款对称）、
     跨境监管合作机制；
  3. 派出机构统一领导与授权边界、人员专业资质、廉洁与“金融机构等企业”兼职禁令、双轨保密与跨境信息保密安排、
     程序公开与责任内监制度、地方政府配合协助义务、审计监察等机关监督；
  4. 第 50–51 条政策性银行/金融资产管理公司与外资银行业金融机构的特别法优先条款；
  5. 第 52 条文本留存原施行日（2004-02-01）与 2006 年修正决定施行日（2007-01-01）的时间边界分歧证明。
- **机构改革说明**：2023 年国务院机构改革在原银保监会基础上组建国家金融监督管理总局；
  本模块保留现行有效法律条文中的法定职能称谓，具体案发时点之主管机构与派出层级由外部按案核定。
-/

namespace CnLaw.Semantics.Economic.CentralBankAndBankingSupervision.BankingSupervisionOrg

open CnLaw CnLaw.Organization

@[legal_auxiliary "通用三值作用域守卫：前提未确立时保持未定"]
def inScope (scope result : FactStatus) : FactStatus :=
  match scope with
  | .established => result
  | _ => .undetermined

/-! ## 第一章 总则（第 1–7 条） -/

/-- 第 1 条：加强监管、规范监管行为、防范化解风险、保护存款人和其他客户合法权益、促进健康发展五项目标。 -/
@[legal_model] def legislativePurpose :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 1) "1"
        "为了加强对银行业的监督管理，规范监督管理行为，防范和化解银行业风险，保护存款人和其他客户的合法权益，促进银行业健康发展，制定本法。"
     methods := [.literal, .purposive]
     conclusion := "五项目标共同构成银行业监督管理法的目的解释框架。"
     scopeNote := "仅作第 1 条目的要件合取刻画，不直接创设具体监管措施。"
     externalFacts := ["待评措施是否契合五项法定目的。"] },
   fun strengthen standardize preventRisk protectCustomers healthyDev =>
     FactStatus.all [strengthen, standardize, preventRisk, protectCustomers, healthyDev]⟩

theorem art1_purpose_iff (a b c d e : FactStatus) :
    (legislativePurpose.expected a b c d e = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧
      d = .established ∧ e = .established) ∧
    (legislativePurpose.expected a b c d e = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated ∨
      d = .negated ∨ e = .negated) := by
  simp [legislativePurpose, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第 2 条第 2 款明列的银行业金融机构类别。 -/
@[legal_model, legal_non_action] inductive BankingInstitutionKind where
  | commercialBank
  | urbanCreditCooperative
  | ruralCreditCooperative
  | otherDepositTakingInstitution
  | policyBank
  deriving DecidableEq, Repr

@[legal_model] def bankingInstitutionKinds : LegalModel (List BankingInstitutionKind) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 2) "2"
        "本法所称银行业金融机构，是指在中华人民共和国境内设立的商业银行、城市信用合作社、农村信用合作社等吸收公众存款的金融机构以及政策性银行。"
     methods := [.literal]
     conclusion := "第 2 条第 2 款界定境内设立的银行业金融机构范围，与《中国人民银行法》第 52 条第 1 款文字一致。"
     scopeNote := "政策性银行另受第 50 条特别法优先条款衔接。" },
   [.commercialBank, .urbanCreditCooperative, .ruralCreditCooperative,
    .otherDepositTakingInstitution, .policyBank]⟩

@[legal_model] def bankingInstitutionKindsMapping :
    LegalModel.EnumerationMapping bankingInstitutionKinds :=
  { entries := [
      ("商业银行", [.commercialBank]),
      ("城市信用合作社", [.urbanCreditCooperative]),
      ("农村信用合作社", [.ruralCreditCooperative]),
      ("吸收公众存款的金融机构", [.otherDepositTakingInstitution]),
      ("政策性银行", [.policyBank])
    ] }

/-- 第 2 条第 3 款准用本法监督管理规定的境内其他金融机构类别。 -/
@[legal_model, legal_non_action] inductive QuasiBankingKind where
  | assetManagementCompany
  | trustInvestmentCompany
  | financeCompany
  | financialLeasingCompany
  | otherApprovedFinancialInstitution
  deriving DecidableEq, Repr

@[legal_model] def quasiBankingKinds : LegalModel (List QuasiBankingKind) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 2) "3"
        "对在中华人民共和国境内设立的金融资产管理公司、信托投资公司、财务公司、金融租赁公司以及经国务院银行业监督管理机构批准设立的其他金融机构的监督管理，适用本法对银行业金融机构监督管理的规定。"
     methods := [.literal]
     conclusion := "五类境内非银金融机构准用本法对银行业金融机构的监管规定；第五类须核实经国务院银行业监督管理机构批准设立。"
     scopeNote := "金融资产管理公司另受第 50 条特别法优先条款衔接。" },
   [.assetManagementCompany, .trustInvestmentCompany, .financeCompany,
    .financialLeasingCompany, .otherApprovedFinancialInstitution]⟩

@[legal_model] def quasiBankingKindsMapping :
    LegalModel.EnumerationMapping quasiBankingKinds :=
  { entries := [
      ("金融资产管理公司", [.assetManagementCompany]),
      ("信托投资公司", [.trustInvestmentCompany]),
      ("财务公司", [.financeCompany]),
      ("金融租赁公司", [.financialLeasingCompany]),
      ("经国务院银行业监督管理机构批准设立的其他金融机构", [.otherApprovedFinancialInstitution])
    ] }

/-- 第 2 条第 1–4 款：完整监管管辖范围（境内银行业金融机构、境内准用机构、经批准境外设立机构、及前两类机构的境外业务活动）。
输入：`domestic`、`approved`（用于第 3 款兜底机构或第 4 款境外设立机构）、
`isOverseasEntity`（是否系经批准在境外设立的金融机构）、`isOverseasBusiness`（是否系第 2/3 款境内机构的境外业务活动）、
`kind`（若属第 2/3 款机构或其境外业务则标明类别）。 -/
@[legal_model] def supervisoryJurisdiction :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      Option (Sum BankingInstitutionKind QuasiBankingKind) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 2) "4"
        "国务院银行业监督管理机构依照本法有关规定，对经其批准在境外设立的金融机构以及前二款金融机构在境外的业务活动实施监督管理。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 2) "1"
          "国务院银行业监督管理机构负责对全国银行业金融机构及其业务活动监督管理的工作。",
          .relatedProvision, "第 2 条第 1 款确立全国总管辖权。"⟩,
       ⟨bankingInstitutionKinds.reading.source, .relatedProvision, "第 2 条第 2 款界定境内银行业金融机构。"⟩,
       ⟨quasiBankingKinds.reading.source, .relatedProvision, "第 2 条第 3 款界定境内准用金融机构。"⟩]
     conclusion := "监管管辖覆盖三类路径：（1）境内第 2、3 款机构及其境内业务；（2）第 2、3 款境内机构的境外业务活动；（3）经国务院银行业监督管理机构批准在境外设立的金融机构。未经批准在境外设立且非境内机构境外业务的实体不落入第 4 款。"
     scopeNote := "具体个案适用仍须结合第 50、51 条核查法律、行政法规是否另有规定。"
     externalFacts := ["是否境内设立、是否获国务院银行业监督管理机构批准、是否属境外设立机构、是否属境内机构境外业务及机构类型。"] },
   fun domestic approved isOverseasEntity isOverseasBusiness kind =>
     let domesticBase := match kind with
       | some (.inl _) => domestic
       | some (.inr .otherApprovedFinancialInstitution) => domestic.and approved
       | some (.inr _) => domestic
       | none => .negated
     let overseasEntityPath := isOverseasEntity.and approved
     let overseasBizPath := domesticBase.and isOverseasBusiness
     (domesticBase.or overseasEntityPath).or overseasBizPath⟩

theorem art2_overseas_jurisdiction_bounds (app : FactStatus) :
    supervisoryJurisdiction.expected .negated app .established .negated none = app ∧
    supervisoryJurisdiction.expected .established .established .negated .established
      (some (.inl .commercialBank)) = .established ∧
    supervisoryJurisdiction.expected .negated .negated .established .negated none = .negated := by
  cases app <;> decide

/-- 第 3 条第 1–2 款：促进合法稳健运行、维护公众信心、保护公平竞争与提高竞争能力。 -/
@[legal_model] def supervisoryObjectives :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 3) "1"
        "银行业监督管理的目标是促进银行业的合法、稳健运行，维护公众对银行业的信心。"
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 3) "2"
        "银行业监督管理应当保护银行业公平竞争，提高银行业竞争能力。", .relatedProvision, "第 3 条第 2 款补充公平竞争与竞争力义务。"⟩]
     conclusion := "第 1 款确立合法稳健运行与维护公众信心两项目标，第 2 款并列要求保护公平竞争与提高竞争能力。"
     scopeNote := "仅作两款法定目标的分项核验。"
     externalFacts := ["是否促进合法稳健运行、是否维护公众信心、是否保护公平竞争、是否提高竞争能力。"] },
   fun lawfulSound publicConfidence fairCompetition competitiveness =>
     (lawfulSound.and publicConfidence, fairCompetition.and competitiveness)⟩

theorem art3_objectives_iff (a b c d : FactStatus) :
    ((supervisoryObjectives.expected a b c d).1 = .established ↔
      a = .established ∧ b = .established) ∧
    ((supervisoryObjectives.expected a b c d).1 = .negated ↔
      a = .negated ∨ b = .negated) ∧
    ((supervisoryObjectives.expected a b c d).2 = .established ↔
      c = .established ∧ d = .established) ∧
    ((supervisoryObjectives.expected a b c d).2 = .negated ↔
      c = .negated ∨ d = .negated) := by
  exact ⟨FactStatus.and_eq_established_iff a b, FactStatus.and_eq_negated_iff a b,
    FactStatus.and_eq_established_iff c d, FactStatus.and_eq_negated_iff c d⟩

/-- 第 4 条明列的四项银行业监督管理基本原则。 -/
@[legal_model, legal_non_action] inductive SupervisoryPrinciple where
  | legality
  | openness
  | fairness
  | efficiency
  deriving DecidableEq, Repr

@[legal_model] def supervisoryPrinciples : LegalModel (List SupervisoryPrinciple) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 4) "1"
        "银行业监督管理机构对银行业实施监督管理，应当遵循依法、公开、公正和效率的原则。"
     methods := [.literal]
     conclusion := "依法、公开、公正、效率四项原则共同约束一切银行业监督管理活动。"
     scopeNote := "仅列明第 4 条原则清单。" },
   [.legality, .openness, .fairness, .efficiency]⟩

@[legal_model] def supervisoryPrinciplesMapping :
    LegalModel.EnumerationMapping supervisoryPrinciples :=
  { entries := [
      ("依法", [.legality]),
      ("公开", [.openness]),
      ("公正", [.fairness]),
      ("效率", [.efficiency])
    ] }

/-- 第 4 条：检验监管行为是否全面遵循四项法定原则。 -/
@[legal_model] def adheresToPrinciples :
    LegalModel ((SupervisoryPrinciple → FactStatus) → FactStatus) :=
  ⟨{ source := supervisoryPrinciples.reading.source
     methods := [.literal]
     conclusion := "四项原则须全部遵循，任一原则违背即不满足第 4 条整体要求。"
     scopeNote := "事实未核定时保留未定。"
     externalFacts := ["该监管行为是否符合依法、公开、公正和效率原则。"] },
   fun complies => FactStatus.all (supervisoryPrinciples.expected.map complies)⟩

theorem art4_all_four_principles_required (c : SupervisoryPrinciple → FactStatus) :
    (adheresToPrinciples.expected c = .established ↔
      ∀ p : SupervisoryPrinciple, c p = .established) ∧
    (adheresToPrinciples.expected c = .negated ↔
      ∃ p : SupervisoryPrinciple, c p = .negated) := by
  constructor
  · simp [adheresToPrinciples, supervisoryPrinciples, FactStatus.all, FactStatus.and_eq_established_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩ p
      cases p <;> assumption
    · intro h
      exact ⟨h _, h _, h _, h _⟩
  · simp [adheresToPrinciples, supervisoryPrinciples, FactStatus.all, FactStatus.and_eq_negated_iff]
    constructor
    · rintro (h | h | h | h) <;> exact ⟨_, h⟩
    · rintro ⟨p, hp⟩
      cases p <;> simp [hp]

/-- 第 5 条明列不得干涉银行业监督管理机构依法履职的四类外部主体。 -/
@[legal_model, legal_non_action] inductive BankingInterferer where
  | localGovernment
  | governmentDepartment
  | socialOrganization
  | individual
  deriving DecidableEq, Repr

@[legal_model] def bankingInterferers : LegalModel (List BankingInterferer) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 5) "1"
        "银行业监督管理机构及其从事监督管理工作的人员依法履行监督管理职责，受法律保护。地方政府、各级政府部门、社会团体和个人不得干涉。"
     methods := [.literal]
     conclusion := "依法履职受法律保护；地方政府、各级政府部门、社会团体与个人四类主体均不得干涉。"
     scopeNote := "与《中国人民银行法》第 7 条外部干涉主体清单完全一致，但本法保护对象扩展至机构及其监管工作人员。" },
   [.localGovernment, .governmentDepartment, .socialOrganization, .individual]⟩

@[legal_model] def bankingInterferersMapping :
    LegalModel.EnumerationMapping bankingInterferers :=
  { entries := [
      ("地方政府", [.localGovernment]),
      ("各级政府部门", [.governmentDepartment]),
      ("社会团体", [.socialOrganization]),
      ("个人", [.individual])
    ] }

@[legal_model, legal_organization_use] def bankingInterferersOrgRef :
    OrganizationReferences bankingInterferersMapping :=
  ⟨fun
    | .socialOrganization => some (.organizationType CnLaw.Semantics.Constitution.IndependentPowers.socialGroupType)
    | _ => none⟩

/-- 第 5 条：监管机构及人员依法履职受保护状态与外部干涉违禁判断。 -/
@[legal_model] def supervisoryIndependence :
    LegalModel (FactStatus → (BankingInterferer → FactStatus) → FactStatus × FactStatus) :=
  ⟨{ source := bankingInterferers.reading.source
     methods := [.literal]
     conclusion := "依法履职即受法律保护；任一明列外部主体实施干涉即违反第 5 条禁令。"
     scopeNote := "越权或违法履职不因本条获得受保护地位。"
     externalFacts := ["监管机构或人员是否依法履职、四类外部主体是否实施干涉。"] },
   fun lawfulDuty interferes =>
     let anyInterf := (bankingInterferers.expected.map interferes).foldr FactStatus.or .negated
     (lawfulDuty, anyInterf)⟩

theorem art5_interference_prohibited_iff (l : FactStatus)
    (interferes : BankingInterferer → FactStatus) :
    ((supervisoryIndependence.expected l interferes).2 = .established ↔
      ∃ a : BankingInterferer, interferes a = .established) ∧
    ((supervisoryIndependence.expected l interferes).2 = .negated ↔
      ∀ a : BankingInterferer, interferes a = .negated) := by
  constructor
  · simp [supervisoryIndependence, bankingInterferers, FactStatus.or_eq_established_iff]
    constructor
    · rintro (h | h | h | h) <;> exact ⟨_, h⟩
    · rintro ⟨a, ha⟩
      cases a <;> simp [ha]
  · simp [supervisoryIndependence, bankingInterferers, FactStatus.or_eq_negated_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩ a
      cases a <;> assumption
    · intro h
      exact ⟨h _, h _, h _, h _⟩

/-- 第 6 条：国务院银行业监督管理机构与中国人民银行、国务院其他金融监督管理机构建立信息共享机制。 -/
@[legal_model] def bankingInfoSharingDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 6) "1"
        "国务院银行业监督管理机构应当和中国人民银行、国务院其他金融监督管理机构建立监督管理信息共享机制。"
     methods := [.literal]
     conclusion := "须同时与中国人民银行及国务院其他金融监督管理机构建立监督管理信息共享机制。"
     scopeNote := "与《中国人民银行法》第 35 条第 2 款构成双向对称法定义务。"
     externalFacts := ["是否与中国人民银行建立信息共享机制、是否与国务院其他金融监管机构建立信息共享机制。"] },
   fun withPboc withOtherFinRegs => withPboc.and withOtherFinRegs⟩

theorem art6_info_sharing_iff (p o : FactStatus) :
    (bankingInfoSharingDuty.expected p o = .established ↔
      p = .established ∧ o = .established) ∧
    (bankingInfoSharingDuty.expected p o = .negated ↔
      p = .negated ∨ o = .negated) :=
  ⟨FactStatus.and_eq_established_iff p o, FactStatus.and_eq_negated_iff p o⟩

/-- 第 7 条：跨境监督管理合作机制的裁量授权与实施前提。 -/
@[legal_model] def crossBorderCooperationPower :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 7) "1"
        "国务院银行业监督管理机构可以和其他国家或者地区的银行业监督管理机构建立监督管理合作机制，实施跨境监督管理。"
     methods := [.literal]
     conclusion := "本条授予中央银行业监管机构与境外同类监管机构建立合作机制并实施跨境监管的裁量权；实际交换信息时须同时遵守第 11 条第 2 款保密安排。"
     scopeNote := "“可以”表示裁量授权而非强制缔约义务；主体限于国务院银行业监督管理机构。"
     externalFacts := ["是否系国务院银行业监督管理机构行使、合作对象是否为其他国家或地区银行业监管机构。"] },
   fun isNationalRegulator foreignBankingRegulator =>
     isNationalRegulator.and foreignBankingRegulator⟩

theorem art7_cross_border_requires_national_regulator (f : FactStatus) :
    crossBorderCooperationPower.expected .negated f = .negated ∧
    (crossBorderCooperationPower.expected .established f = .established ↔ f = .established) ∧
    (crossBorderCooperationPower.expected .established f = .negated ↔ f = .negated) := by
  cases f <;> decide

/-! ## 第二章 监督管理机构（第 8–14 条） -/

/-- 第 8 条第 1–2 款：派出机构的统一领导管理与授权范围边界。
返回 `(是否处于统一领导管理下, 派出机构具体监管行为是否具授权依据)`。 -/
@[legal_model] def dispatchedOfficeAuthority :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 8) "2"
        "国务院银行业监督管理机构的派出机构在国务院银行业监督管理机构的授权范围内，履行监督管理职责。"
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 8) "1"
        "国务院银行业监督管理机构根据履行职责的需要设立派出机构。国务院银行业监督管理机构对派出机构实行统一领导和管理。",
        .relatedProvision, "第 8 条第 1 款规定派出机构设立与统一领导管理。"⟩]
     conclusion := "派出机构实行统一领导管理，其履职合法性严格限定在国务院银行业监督管理机构的授权范围内。"
     scopeNote := "省级与设区的市级派出机构的特别审批权限另受第 37、41、42 条层级约束。"
     externalFacts := ["派出机构是否受统一领导管理、该项履职行为是否落在中央监管机构授权范围内。"] },
   fun unifiedLeadership withinAuthorization =>
     (unifiedLeadership, unifiedLeadership.and withinAuthorization)⟩

theorem art8_dispatched_office_cannot_exceed_authorization (u : FactStatus) :
    (dispatchedOfficeAuthority.expected u .negated).2 = .negated ∧
    (dispatchedOfficeAuthority.expected .established .established).2 = .established := by
  cases u <;> decide

/-- 第 9 条：从事监督管理工作人员的专业知识与业务工作经验双重要件。 -/
@[legal_model] def staffQualification : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 9) "1"
        "银行业监督管理机构从事监督管理工作的人员，应当具备与其任职相适应的专业知识和业务工作经验。"
     methods := [.literal]
     conclusion := "专业知识与业务工作经验须同时具备且与所任职务相适应，缺一不可。"
     scopeNote := "仅作第 9 条任职适格双要件刻画，不预设具体学历或年限数字。"
     externalFacts := ["是否具备与任职相适应的专业知识、是否具备与任职相适应的业务工作经验。"] },
   fun professionalKnowledge businessExperience =>
     professionalKnowledge.and businessExperience⟩

theorem art9_qualification_requires_both (k e : FactStatus) :
    (staffQualification.expected k e = .established ↔
      k = .established ∧ e = .established) ∧
    (staffQualification.expected k e = .negated ↔
      k = .negated ∨ e = .negated) :=
  ⟨FactStatus.and_eq_established_iff k e, FactStatus.and_eq_negated_iff k e⟩

/-- 第 10 条：监管工作人员勤勉廉洁义务与“金融机构等企业”兼职禁令。
返回 `(是否违反职务廉洁禁令, 是否违反兼职禁令)`。 -/
@[legal_model] def staffIntegrityAndMoonlighting :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 10) "1"
        "银行业监督管理机构工作人员，应当忠于职守，依法办事，公正廉洁，不得利用职务便利牟取不正当的利益，不得在金融机构等企业中兼任职务。"
     methods := [.literal]
     conclusion := "监管工作人员不得利用职务便利牟取不正当利益，亦不得在金融机构等企业中兼任职务。"
     scopeNote := "与《中国人民银行法》第 14 条不同，本条使用“金融机构等企业”而未明列非企业性质的“基金会”；两者范围差异在跨法专题定理中显性对照。"
     externalFacts := ["是否系银行业监督管理机构工作人员、是否利用职务便利牟取不正当利益、是否在金融机构等企业兼任职务。"] },
   fun isRegulatorStaff seeksImproperBenefit moonlightsInEnterprise =>
     (inScope isRegulatorStaff seeksImproperBenefit, inScope isRegulatorStaff moonlightsInEnterprise)⟩

theorem art10_integrity_and_moonlighting_bounds (i m : FactStatus) :
    staffIntegrityAndMoonlighting.expected .established i m = (i, m) ∧
    staffIntegrityAndMoonlighting.expected .negated i m = (.undetermined, .undetermined) := by
  exact ⟨rfl, rfl⟩

/-- 第 11 条第 1–2 款：工作人员双轨保密义务及跨境监管信息交流保密安排前置义务。
返回 `(第 1 款工作人员保密是否合规, 第 2 款跨境信息交流保密安排是否完备)`。 -/
@[legal_model] def confidentialityObligations :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 11) "1"
        "银行业监督管理机构工作人员，应当依法保守国家秘密，并有责任为其监督管理的银行业金融机构及当事人保守秘密。"
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 11) "2"
        "国务院银行业监督管理机构同其他国家或者地区的银行业监督管理机构交流监督管理信息，应当就信息保密作出安排。",
        .relatedProvision, "第 11 条第 2 款要求跨境信息交流必设保密安排。"⟩]
     conclusion := "工作人员同时负有保守国家秘密和监管对象及当事人秘密两项义务；跨境交流监管信息须事先或同步作出信息保密安排。"
     scopeNote := "第 1 款违背之追责见第 43 条第 2 款（并增列“个人隐私”）。"
     externalFacts := ["是否系监管工作人员、是否保守国家秘密、是否保守机构及当事人秘密、是否存在跨境监管信息交流、是否已就信息保密作出安排。"] },
   fun isStaff keepsState keepsClient crossBorderExchange hasSecrecyArrangement =>
     (inScope isStaff (keepsState.and keepsClient),
      inScope crossBorderExchange hasSecrecyArrangement)⟩

theorem art11_cross_border_requires_secrecy_arrangement (s c : FactStatus) :
    (confidentialityObligations.expected .established s c .established .negated).2 = .negated ∧
    (confidentialityObligations.expected .established s c .established .established).2 = .established := by
  exact ⟨rfl, rfl⟩

/-- 第 12 条：公开监督管理程序、建立监督管理责任制度和内部监督制度三项治理义务。 -/
@[legal_model] def institutionalTransparencyAndAccountability :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 12) "1"
        "国务院银行业监督管理机构应当公开监督管理程序，建立监督管理责任制度和内部监督制度。"
     methods := [.literal]
     conclusion := "公开监管程序、建立监管责任制度与建立内部监督制度三项义务并列且缺一不可。"
     scopeNote := "义务主体为国务院银行业监督管理机构。"
     externalFacts := ["是否公开监管程序、是否建立监管责任制度、是否建立内部监督制度。"] },
   fun openProcedures accountabilitySystem internalSupervision =>
     FactStatus.all [openProcedures, accountabilitySystem, internalSupervision]⟩

theorem art12_all_three_required (a b c : FactStatus) :
    (institutionalTransparencyAndAccountability.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established) ∧
    (institutionalTransparencyAndAccountability.expected a b c = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated) := by
  simp [institutionalTransparencyAndAccountability, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第 13 条：地方政府与各级有关部门在风险处置、查处金融违法等监管活动中的配合协助义务。 -/
@[legal_model] def localGovernmentCooperationDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 13) "1"
        "银行业监督管理机构在处置银行业金融机构风险、查处有关金融违法行为等监督管理活动中，地方政府、各级有关部门应当予以配合和协助。"
     methods := [.literal]
     conclusion := "在处置风险、查处违法或其他同类监管活动中，地方政府与各级有关部门负有法定配合与协助义务。"
     scopeNote := "开放词“等监督管理活动”由外部核定是否属于同类监管活动，不擅自封闭。"
     externalFacts := ["是否属于风险处置、查处金融违法或同类监管活动、地方政府是否配合协助、各级有关部门是否配合协助。"] },
   fun inSupervisoryActivity localGovCooperated deptsCooperated =>
     inScope inSupervisoryActivity (localGovCooperated.and deptsCooperated)⟩

theorem art13_cooperation_iff (l d : FactStatus) :
    (localGovernmentCooperationDuty.expected .established l d = .established ↔
      l = .established ∧ d = .established) ∧
    (localGovernmentCooperationDuty.expected .established l d = .negated ↔
      l = .negated ∨ d = .negated) :=
  ⟨FactStatus.and_eq_established_iff l d, FactStatus.and_eq_negated_iff l d⟩

/-- 第 14 条：国务院审计、监察等机关依法对国务院银行业监督管理机构活动的外部监督。 -/
@[legal_model] def externalOversightOfRegulator :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 14) "1"
        "国务院审计、监察等机关，应当依照法律规定对国务院银行业监督管理机构的活动进行监督。"
     methods := [.literal]
     conclusion := "国务院审计、监察等机关依法负有对中央银行业监管机构活动的监督职责。"
     scopeNote := "2018 年国家监察体制改革后“监察机关”对应监察委员会体系，具体监督主体按案发时法律核定。"
     externalFacts := ["监督主体是否属国务院审计、监察等法定监督机关、是否依照法律规定实施监督。"] },
   fun competentOversightOrgan lawfulSupervision =>
     competentOversightOrgan.and lawfulSupervision⟩

theorem art14_oversight_iff (o l : FactStatus) :
    (externalOversightOfRegulator.expected o l = .established ↔
      o = .established ∧ l = .established) ∧
    (externalOversightOfRegulator.expected o l = .negated ↔
      o = .negated ∨ l = .negated) :=
  ⟨FactStatus.and_eq_established_iff o l, FactStatus.and_eq_negated_iff o l⟩

/-! ## 第六章 附则（第 50–52 条） -/

/-- 第 50 条：政策性银行与金融资产管理公司的特别法优先规则。
返回 `true` 表示应优先依照其他法律、行政法规的特别规定，返回 `false` 表示继续适用本法一般规定。 -/
@[legal_model] def art50PolicyBankAmcLexSpecialis :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 50) "1"
        "对在中华人民共和国境内设立的政策性银行、金融资产管理公司的监督管理，法律、行政法规另有规定的，依照其规定。"
     methods := [.literal]
     conclusion := "仅当对象为境内设立的政策性银行或金融资产管理公司，且其他法律或行政法规存在特别规定时，优先适用该特别规定；无另有规定时仍适用本法。"
     scopeNote := "部门规章或规范性文件不足以触发本条“法律、行政法规另有规定”的优先排除。"
     externalFacts := ["是否境内设立、是否属政策性银行或金融资产管理公司、法律或行政法规是否另有规定。"] },
   fun domestic isPolicyBankOrAmc hasSpecialLawOrAdminReg =>
     inScope (domestic.and isPolicyBankOrAmc) hasSpecialLawOrAdminReg⟩

theorem art50_lex_specialis_bounds (h : FactStatus) :
    art50PolicyBankAmcLexSpecialis.expected .established .established h = h ∧
    art50PolicyBankAmcLexSpecialis.expected .established .negated .established = .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 第 51 条明列的三类涉外银行业金融机构。 -/
@[legal_model, legal_non_action] inductive ForeignBankingEntityKind where
  | whollyForeignBankingInstitution
  | sinoForeignJointVentureBankingInstitution
  | foreignBankingInstitutionBranch
  deriving DecidableEq, Repr

@[legal_model] def foreignBankingEntityKinds : LegalModel (List ForeignBankingEntityKind) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 51) "1"
        "对在中华人民共和国境内设立的外资银行业金融机构、中外合资银行业金融机构、外国银行业金融机构的分支机构的监督管理，法律、行政法规另有规定的，依照其规定。"
     methods := [.literal]
     conclusion := "三类在中华人民共和国境内设立的涉外银行业机构适用特别法律、行政法规优先规则。"
     scopeNote := "无另有规定时仍适用本法一般规定。" },
   [.whollyForeignBankingInstitution, .sinoForeignJointVentureBankingInstitution,
    .foreignBankingInstitutionBranch]⟩

@[legal_model] def foreignBankingEntityKindsMapping :
    LegalModel.EnumerationMapping foreignBankingEntityKinds :=
  { entries := [
      ("外资银行业金融机构", [.whollyForeignBankingInstitution]),
      ("中外合资银行业金融机构", [.sinoForeignJointVentureBankingInstitution]),
      ("外国银行业金融机构的分支机构", [.foreignBankingInstitutionBranch])
    ] }

/-- 第 51 条：三类境内涉外银行业金融机构的特别法优先判断。 -/
@[legal_model] def art51ForeignBankLexSpecialis :
    LegalModel (FactStatus → ForeignBankingEntityKind → FactStatus → FactStatus) :=
  ⟨{ source := foreignBankingEntityKinds.reading.source
     methods := [.literal]
     conclusion := "对境内设立的三类涉外银行业金融机构，法律或行政法规另有规定的优先适用，否则适用本法。"
     scopeNote := "境外设立的中资机构归第 2 条第 4 款，不属于本条境内涉外机构。"
     externalFacts := ["是否在中华人民共和国境内设立、机构类型归属、法律或行政法规是否另有规定。"] },
   fun domestic _ hasSpecialLawOrAdminReg =>
     inScope domestic hasSpecialLawOrAdminReg⟩

theorem art51_foreign_lex_specialis_bounds (k : ForeignBankingEntityKind) (h : FactStatus) :
    art51ForeignBankLexSpecialis.expected .established k h = h ∧
    art51ForeignBankLexSpecialis.expected .negated k .established = .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 第 52 条：文本末条留存原法施行日（2004-02-01）与 2006 年修正决定施行日（2007-01-01）对比模型。
输入查询日期（`YYYYMMDD` 格式整数）。
- 分量 1：机械照搬第 52 条字面日期 `20040201`；
- 分量 2：按 2006 年 10 月 31 日修正决定明示施行日 `20070101` 判断 2006 年新增/修改条款（如第 42 条调查权）的生效状态。 -/
@[legal_model] def art52EffectiveDateContrast : LegalModel (Nat → Bool × Bool) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 52) "1"
        "本法自2004年2月1日起施行。"
     methods := [.literal, .historical]
     conclusion := "2006 年修正后的合并文本末条仍保留 2003 年原法“自 2004 年 2 月 1 日起施行”字句，而 2006 年 10 月 31 日修正决定明确自 2007 年 1 月 1 日起施行；对 2006 年新增的第 42 条调查权及相应第 43 条第 6 项、第 49 条修改内容，不可机械套用 2004-02-01。"
     scopeNote := "仅刻画原法施行日与 2006 年修正决定施行日的生效窗口分歧。"
     assumptions := ["日期采用 YYYYMMDD 整数表示：20040201 为原法施行日，20070101 为 2006 年修正决定施行日。"] },
   fun day => (decide (20040201 ≤ day), decide (20070101 ≤ day))⟩

/-- **修正文本末条施行日错位证明**：在 2004-02-01 至 2006-12-31 之间（涵盖 2006-10-31 修正通过至 2006-12-31 待施行期），
照搬第 52 条字面日期与依据 2006 年修正决定生效日对 2006 年新增条款得出相反结论。 -/
theorem art52_2006_amendment_window_divergence (day : Nat)
    (h1 : 20040201 ≤ day) (h2 : day < 20070101) :
    Interpretation.DisagreeOn (fun d : Nat => d = day)
      (fun d => (art52EffectiveDateContrast.expected d).1 = true)
      (fun d => (art52EffectiveDateContrast.expected d).2 = true) := by
  refine ⟨day, rfl, Or.inl ⟨?_, ?_⟩⟩
  · simp [art52EffectiveDateContrast, h1]
  · simp [art52EffectiveDateContrast]
    omega

example : art52EffectiveDateContrast.expected 20061031 = (true, false) ∧
    art52EffectiveDateContrast.expected 20061231 = (true, false) ∧
    art52EffectiveDateContrast.expected 20070101 = (true, true) := by decide

end CnLaw.Semantics.Economic.CentralBankAndBankingSupervision.BankingSupervisionOrg
