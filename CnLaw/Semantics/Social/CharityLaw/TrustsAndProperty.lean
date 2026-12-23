import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.VotingThreshold
import CnLaw.Kernel.Interpretation
import CnLaw.Semantics.Social.Charity.Fundraising

/-!
# 《中华人民共和国慈善法》慈善信托与慈善财产全章语义模型

法源：`cn_06_024`（2023-12-29 修正，2024-09-05 施行），复用
`CnLaw.Semantics.CharityFundraising.family`，覆盖第五章慈善信托未覆盖条款及补充款项
（第 44、45 条第 2 款、46–47、49–51 条）与第六章慈善财产全章（第 52–55、57–61 条），
并结合配套规范《关于慈善信托年度支出和管理费用的规定》（民发〔2024〕76 号，2025-01-01 施行）
对第 61 条第 4 款慈善信托阶梯比例标准作出精确至“分”的算术边界与非单调断崖证明。

核心建模与证明亮点：
1. **慈善信托设立、备案与税收门禁、受托人资格、报告与监察人独立诉权**（第 44–47、49–51 条）：
   证成未按第 45 条七日备案即丧失税收优惠、受托人严格限定为慈善组织或信托公司、
   受托人年度至少一次向备案民政部门报告并公开、监察人以自己名义起诉权，以及两级法律适用顺位；
2. **慈善财产非分配约束、实物变卖净收益与重大投资三分之二表决门槛**（第 52–55 条）：
   复用 `CnLaw.Kernel.VotingThreshold.atLeastTwoThirds` 精确刻画重大投资须经决策机构组成人员
   三分之二以上同意（对总人数为 0 或赞成票超总人数失败关闭），证成政府资助财产与捐赠协议
   禁止投资财产不得投资及负责人/工作人员不得在被投企业兼职取酬；
3. **第 58 条项目终止剩余财产“或者”德摩根冲突与双文件优先顺位空白**：
   在完整 `LegalModel` 绑定下，使用 `CnLaw.Kernel.Interpretation` 并列建模字面析取兜底读法与
   体系合取兜底读法，证成单方有约定时构成 `DisagreeOn`，同时证明双文件约定冲突时缺乏法定优先规则；
4. **第 61 条第 4 款 × 民发〔2024〕76 号精确至“分”的非单调断崖定理**：
   全称证成资金类慈善信托在 100 万元、500 万元、1000 万元三处全额适用阶梯临界点上，
   上年末净资产每多 1 分，法定最低年度支出分别骤降 1 万元、5 万元与 10 万元，年度管理费用
   上限亦分别骤降 1 万元、2.5 万元与 5 万元；同时刻画第 10 条 1 万元以下管理费用豁免临界点。
-/

namespace CnLaw.Semantics.Social.CharityLaw.TrustsAndProperty

open CnLaw CnLaw.Organization CnLaw.VotingThreshold CnLaw.Interpretation
open CnLaw.Semantics.CharityFundraising

@[legal_auxiliary "三值逻辑否定等价引理"]
private theorem factStatus_not_established_iff (s : FactStatus) :
    s.not = .established ↔ s = .negated := by
  cases s <;> decide

@[legal_auxiliary "三值逻辑析取成立等价引理"]
private theorem factStatus_or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定为否等价引理"]
private theorem factStatus_not_negated_iff (s : FactStatus) :
    s.not = .negated ↔ s = .established := by
  cases s <;> decide

@[legal_auxiliary "三值逻辑析取为否等价引理"]
private theorem factStatus_or_negated_iff (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

/-! ## 第五章 慈善信托（第 44、45.2、46–47、49–51 条） -/

/-- 第 44 条慈善信托法律特征。 -/
@[legal_model] structure CharityTrustDefInput where
  charitablePurpose : FactStatus
  lawfulEntrustment : FactStatus
  trusteeActsInOwnNamePerIntent : FactStatus
  conductsCharityActivities : FactStatus

@[legal_model] def charityTrustDefinition : LegalModel (CharityTrustDefInput → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 44 "1",
        "本法所称慈善信托属于公益信托，是指委托人基于慈善目的，依法将其财产委托给受托人，由受托人按照委托人意愿以受托人名义进行管理和处分，开展慈善活动的行为。"⟩
     methods := [.literal]
     conclusion := "慈善信托属于公益信托，须同时满足慈善目的、依法委托财产、受托人按委托人意愿以自己名义管理处分及开展慈善活动四项要件。"
     scopeNote := "仅判定定义要件，书面形式与七日备案另见第45条。"
     externalFacts := ["慈善目的、依法委托、受托人以自己名义按意愿管理处分及开展慈善活动。"] },
   fun x => FactStatus.all [x.charitablePurpose, x.lawfulEntrustment,
     x.trusteeActsInOwnNamePerIntent, x.conductsCharityActivities]⟩

theorem charity_trust_def_iff (x : CharityTrustDefInput) :
    (charityTrustDefinition.expected x = .established ↔
      x.charitablePurpose = .established ∧ x.lawfulEntrustment = .established ∧
      x.trusteeActsInOwnNamePerIntent = .established ∧ x.conductsCharityActivities = .established) ∧
    (charityTrustDefinition.expected x = .negated ↔
      x.charitablePurpose = .negated ∨ x.lawfulEntrustment = .negated ∨
      x.trusteeActsInOwnNamePerIntent = .negated ∨ x.conductsCharityActivities = .negated) := by
  constructor <;> simp [charityTrustDefinition, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第 45 条第 1–2 款：书面形式要求与未备案不得享受税收优惠的门禁。 -/
@[legal_model] structure TrustFilingTaxInput where
  writtenForm : FactStatus
  filedToTrusteeLocalMca : FactStatus
  daysFromSigning : Option Nat

@[legal_model] structure TrustFilingTaxOutcome where
  formalEstablishmentAndFilingMet : FactStatus
  eligibleForTaxPreference : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def trustWrittenAndTaxGate :
    LegalModel (TrustFilingTaxInput → TrustFilingTaxOutcome) :=
  ⟨{ source := ⟨.fromFamily family .v2023 45 "2",
        "未按照前款规定将相关文件报民政部门备案的，不享受税收优惠。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 45 "1",
         "设立慈善信托、确定受托人和监察人，应当采取书面形式。受托人应当在慈善信托文件签订之日起七日内，将相关文件向受托人所在地县级以上人民政府民政部门备案。"⟩,
        .relatedProvision, "第1款书面形式与七日备案要件。"⟩]
     methods := [.literal, .systematic]
     conclusion := "按第45条第1款采取书面形式并在签订起7日内向受托人所在地县级以上民政部门备案，方满足第2款享受税收优惠的前置备案条件；未按期备案的明确不享受税收优惠。"
     scopeNote := "备案与否决定税收优惠资格，不据此推定信托合同本身无效。"
     externalFacts := ["书面形式、向受托人所在地县级以上民政部门备案、签订至备案计入日数。"] },
   fun x =>
     let timely := match x.daysFromSigning with
       | none => .undetermined
       | some d => .ofBool (decide (d ≤ 7))
     let filedOk := x.filedToTrusteeLocalMca.and timely
     ⟨x.writtenForm.and filedOk, filedOk⟩⟩

theorem trust_tax_gate_requires_timely_filing (w : FactStatus) (d : Nat) :
    ((trustWrittenAndTaxGate.expected ⟨w, .established, some d⟩).eligibleForTaxPreference = .established ↔ d ≤ 7) ∧
    ((trustWrittenAndTaxGate.expected ⟨w, .established, some d⟩).eligibleForTaxPreference = .negated ↔ 7 < d) := by
  constructor
  · by_cases h : d ≤ 7 <;> simp [trustWrittenAndTaxGate, h, FactStatus.ofBool] <;> decide
  · by_cases h : d ≤ 7
    · have hnot : ¬ 7 < d := by omega
      simp [trustWrittenAndTaxGate, h, hnot, FactStatus.ofBool]; decide
    · have hgt : 7 < d := by omega
      simp [trustWrittenAndTaxGate, h, hgt, FactStatus.ofBool]; decide

theorem trust_written_and_tax_gate_complete_iff (x : TrustFilingTaxInput) :
    ((trustWrittenAndTaxGate.expected x).formalEstablishmentAndFilingMet = .established ↔
      x.writtenForm = .established ∧ x.filedToTrusteeLocalMca = .established ∧
      ∃ d, x.daysFromSigning = some d ∧ d ≤ 7) ∧
    ((trustWrittenAndTaxGate.expected x).eligibleForTaxPreference = .established ↔
      x.filedToTrusteeLocalMca = .established ∧ ∃ d, x.daysFromSigning = some d ∧ d ≤ 7) ∧
    ((trustWrittenAndTaxGate.expected x).eligibleForTaxPreference = .negated ↔
      x.filedToTrusteeLocalMca = .negated ∨ ∃ d, x.daysFromSigning = some d ∧ 7 < d) := by
  rcases x with ⟨w, f, days⟩
  cases days with
  | none =>
    cases w <;> cases f <;> simp [trustWrittenAndTaxGate, FactStatus.and]
  | some d =>
    by_cases h : d ≤ 7
    · have hnotlt : ¬ 7 < d := by omega
      cases w <;> cases f <;> simp [trustWrittenAndTaxGate, h, hnotlt, FactStatus.and, FactStatus.ofBool]
    · have hlt : 7 < d := by omega
      cases w <;> cases f <;> simp [trustWrittenAndTaxGate, h, hlt, FactStatus.and, FactStatus.ofBool]

/-- 第 46 条慈善信托委托人与受托人确定受益人的关联回避与公开公平公正原则。 -/
@[legal_model] structure TrustBeneficiarySelectionInput where
  settlorDesignatesRelated : FactStatus
  trusteeOpenFairJust : FactStatus
  trusteeDesignatesRelatedOrStaffRelated : FactStatus

@[legal_model] def trustBeneficiaryCompliance :
    LegalModel (TrustBeneficiarySelectionInput → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 46 "2",
        "慈善信托的受托人确定受益人，应当坚持公开、公平、公正的原则，不得指定或者变相指定受托人及其工作人员的利害关系人作为受益人。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 46 "1",
         "慈善信托的委托人不得指定或者变相指定其利害关系人作为受益人。"⟩,
        .relatedProvision, "第1款委托人禁止指定利害关系人。"⟩]
     methods := [.literal]
     conclusion := "委托人不得指定或变相指定其利害关系人，受托人须坚持公开公平公正原则且不得指定或变相指定受托人及其工作人员的利害关系人为受益人。"
     scopeNote := "违反本条对应第118条第（二）项行政处罚。"
     externalFacts := ["委托人及受托人（含工作人员）是否直接或变相指定利害关系人、受托人确定受益人是否公开公平公正。"] },
   fun x => FactStatus.all [x.settlorDesignatesRelated.not, x.trusteeOpenFairJust,
     x.trusteeDesignatesRelatedOrStaffRelated.not]⟩

theorem trust_beneficiary_compliance_iff (x : TrustBeneficiarySelectionInput) :
    (trustBeneficiaryCompliance.expected x = .established ↔
      x.settlorDesignatesRelated = .negated ∧
      x.trusteeOpenFairJust = .established ∧
      x.trusteeDesignatesRelatedOrStaffRelated = .negated) ∧
    (trustBeneficiaryCompliance.expected x = .negated ↔
      x.settlorDesignatesRelated = .established ∨
      x.trusteeOpenFairJust = .negated ∨
      x.trusteeDesignatesRelatedOrStaffRelated = .established) := by
  constructor <;> simp [trustBeneficiaryCompliance, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    factStatus_not_established_iff, factStatus_not_negated_iff]

/-- 第 47 条慈善信托受托人封闭资格清单（仅慈善组织或信托公司）。 -/
@[legal_model, legal_non_action] inductive EligibleTrusteeKind where
  | charityOrganization
  | trustCompany
  deriving DecidableEq, Repr

@[legal_model] def eligibleTrustees : LegalModel (List EligibleTrusteeKind) :=
  ⟨{ source := ⟨.fromFamily family .v2023 47 "1",
        "慈善信托的受托人，可以由委托人确定其信赖的慈善组织或者信托公司担任。"⟩
     methods := [.literal]
     conclusion := "慈善信托受托人仅限定为慈善组织或信托公司两类法定主体。"
     scopeNote := "不含普通自然人或非慈善、非信托类的其他法人组织。" },
   [.charityOrganization, .trustCompany]⟩

@[legal_model] def eligibleTrusteeTerms : LegalModel.EnumerationMapping eligibleTrustees where
  entries := [
    ("慈善组织", [.charityOrganization]),
    ("信托公司", [.trustCompany])]

@[legal_model] def trusteeQualificationCheck :
    LegalModel (Option EligibleTrusteeKind → FactStatus → FactStatus) :=
  ⟨{ source := eligibleTrustees.reading.source
     methods := [.literal]
     conclusion := "受托人属于慈善组织或信托公司且经委托人确定信赖的，方符合第47条资格；非此两类主体（none）直接排除。"
     scopeNote := "受托人变更及七日重新备案另见 Charity.Governance 第48条。"
     externalFacts := ["拟任受托人是否属慈善组织或信托公司、是否经委托人确定。"] },
   fun kind designatedBySettlor =>
     match kind with
     | none => .negated
     | some k => if eligibleTrustees.expected.contains k then designatedBySettlor else .negated⟩

theorem non_statutory_trustee_rejected (d : FactStatus) :
    trusteeQualificationCheck.expected none d = .negated ∧
    trusteeQualificationCheck.expected (some .charityOrganization) .established = .established ∧
    trusteeQualificationCheck.expected (some .trustCompany) .established = .established := by
  cases d <;> decide

theorem trustee_qualification_complete_iff (k : Option EligibleTrusteeKind) (d : FactStatus) :
    (trusteeQualificationCheck.expected k d = .established ↔ k.isSome ∧ d = .established) ∧
    (trusteeQualificationCheck.expected k d = .negated ↔ k = none ∨ d = .negated) := by
  cases k with
  | none => cases d <;> decide
  | some tk => cases tk <;> cases d <;> decide

/-- 第 49 条受托人信义管理义务与至少每年一次向原备案民政部门报告并公开。 -/
@[legal_model] structure TrusteeDutyInput where
  actsPerPurposeDiligentHonestPrudent : FactStatus
  timelyReportsToSettlor : FactStatus
  annualMcaReportCount : Nat
  disclosedToPublic : FactStatus

@[legal_model] def trusteeFiduciaryAndReporting : LegalModel (TrusteeDutyInput → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 49 "2",
        "慈善信托的受托人应当根据信托文件和委托人的要求，及时向委托人报告信托事务处理情况、信托财产管理使用情况。慈善信托的受托人应当每年至少一次将信托事务处理情况及财务状况向办理其备案的民政部门报告，并向社会公开。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 49 "1",
         "慈善信托的受托人管理和处分信托财产，应当按照信托目的，恪尽职守，履行诚信、谨慎管理的义务。"⟩,
        .relatedProvision, "第1款受托人信义管理义务。"⟩]
     methods := [.literal]
     conclusion := "受托人须履行信义管理、依约及时向委托人报告、每年至少一次（≥ 1）向原备案民政部门报告并向社会公开。"
     scopeNote := "年度向民政部门报告次数为 0 时直接构成违规（对应第118条第3、5项）。"
     externalFacts := ["信义管理履职、向委托人报告、年度向备案民政部门报告次数及向社会公开状态。"] },
   fun x => FactStatus.all [x.actsPerPurposeDiligentHonestPrudent, x.timelyReportsToSettlor,
     .ofBool (decide (1 ≤ x.annualMcaReportCount)), x.disclosedToPublic]⟩

theorem trustee_annual_report_at_least_once (n : Nat) :
    (trusteeFiduciaryAndReporting.expected ⟨.established, .established, n, .established⟩ = .established ↔
      1 ≤ n) ∧
    (trusteeFiduciaryAndReporting.expected ⟨.established, .established, n, .established⟩ = .negated ↔
      n = 0) := by
  constructor
  · by_cases h : 1 ≤ n <;> simp [trusteeFiduciaryAndReporting, h, FactStatus.all, FactStatus.ofBool] <;> decide
  · by_cases h : 1 ≤ n
    · have hne : n ≠ 0 := by omega
      simp [trusteeFiduciaryAndReporting, h, hne, FactStatus.all, FactStatus.ofBool]; decide
    · have h0 : n = 0 := by omega
      simp [trusteeFiduciaryAndReporting, h0, FactStatus.all, FactStatus.ofBool]; decide

theorem trustee_fiduciary_and_reporting_complete_iff (x : TrusteeDutyInput) :
    (trusteeFiduciaryAndReporting.expected x = .established ↔
      x.actsPerPurposeDiligentHonestPrudent = .established ∧
      x.timelyReportsToSettlor = .established ∧
      1 ≤ x.annualMcaReportCount ∧
      x.disclosedToPublic = .established) ∧
    (trusteeFiduciaryAndReporting.expected x = .negated ↔
      x.actsPerPurposeDiligentHonestPrudent = .negated ∨
      x.timelyReportsToSettlor = .negated ∨
      x.annualMcaReportCount = 0 ∨
      x.disclosedToPublic = .negated) := by
  rcases x with ⟨a, t, n, d⟩
  constructor
  · by_cases h : 1 ≤ n <;> simp [trusteeFiduciaryAndReporting, h, FactStatus.all, FactStatus.ofBool,
      FactStatus.and_eq_established_iff]
  · by_cases h : 1 ≤ n
    · have hne : n ≠ 0 := by omega
      simp [trusteeFiduciaryAndReporting, h, hne, FactStatus.all, FactStatus.ofBool,
        FactStatus.and_eq_negated_iff]
    · have h0 : n = 0 := by omega
      simp [trusteeFiduciaryAndReporting, h0, FactStatus.all, FactStatus.ofBool,
        FactStatus.and_eq_negated_iff]

/-- 第 50 条信托监察人监督职责与以自己名义起诉权。 -/
@[legal_model] structure TrustSupervisorInput where
  supervisorDesignated : FactStatus
  trusteeBreachOrDifficulty : FactStatus

@[legal_model] structure TrustSupervisorPowers where
  mustReportToSettlor : FactStatus
  maySueInOwnName : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def trustSupervisorPowers :
    LegalModel (TrustSupervisorInput → TrustSupervisorPowers) :=
  ⟨{ source := ⟨.fromFamily family .v2023 50 "2",
        "信托监察人对受托人的行为进行监督，依法维护委托人和受益人的权益。信托监察人发现受托人违反信托义务或者难以履行职责的，应当向委托人报告，并有权以自己的名义向人民法院提起诉讼。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 50 "1",
         "慈善信托的委托人根据需要，可以确定信托监察人。"⟩,
        .relatedProvision, "第1款监察人属任意设立机制。"⟩]
     methods := [.literal]
     conclusion := "在委托人确定了信托监察人且发现受托人违反信托义务或难以履职时，监察人负有向委托人报告义务并享有以自己名义向法院起诉的独立诉权。"
     scopeNote := "委托人未设立监察人时，不产生监察人职权。"
     externalFacts := ["是否依法确定信托监察人、是否发现受托人违反信托义务或难以履行职责。"] },
   fun x =>
     let trig := x.supervisorDesignated.and x.trusteeBreachOrDifficulty
     ⟨trig, trig⟩⟩

theorem supervisor_independent_standing_iff (x : TrustSupervisorInput) :
    ((trustSupervisorPowers.expected x).maySueInOwnName = .established ↔
      x.supervisorDesignated = .established ∧ x.trusteeBreachOrDifficulty = .established) ∧
    ((trustSupervisorPowers.expected x).maySueInOwnName = .negated ↔
      x.supervisorDesignated = .negated ∨ x.trusteeBreachOrDifficulty = .negated) :=
  ⟨FactStatus.and_eq_established_iff x.supervisorDesignated x.trusteeBreachOrDifficulty,
   FactStatus.and_eq_negated_iff x.supervisorDesignated x.trusteeBreachOrDifficulty⟩

theorem trust_supervisor_powers_complete_iff (x : TrustSupervisorInput) :
    ((trustSupervisorPowers.expected x).mustReportToSettlor = .established ↔
      x.supervisorDesignated = .established ∧ x.trusteeBreachOrDifficulty = .established) ∧
    ((trustSupervisorPowers.expected x).mustReportToSettlor = .negated ↔
      x.supervisorDesignated = .negated ∨ x.trusteeBreachOrDifficulty = .negated) ∧
    ((trustSupervisorPowers.expected x).maySueInOwnName = .established ↔
      x.supervisorDesignated = .established ∧ x.trusteeBreachOrDifficulty = .established) ∧
    ((trustSupervisorPowers.expected x).maySueInOwnName = .negated ↔
      x.supervisorDesignated = .negated ∨ x.trusteeBreachOrDifficulty = .negated) ∧
    ((trustSupervisorPowers.expected x).mustReportToSettlor = (trustSupervisorPowers.expected x).maySueInOwnName) := by
  refine ⟨FactStatus.and_eq_established_iff _ _, FactStatus.and_eq_negated_iff _ _,
    FactStatus.and_eq_established_iff _ _, FactStatus.and_eq_negated_iff _ _, rfl⟩

/-- 第 51 条慈善信托两级法律适用衔接（第五章 → 慈善法其他条款 → 信托法）。 -/
@[legal_model] structure TrustLawCascadeInput where
  coveredByChapter5 : Bool
  coveredByOtherCharityLaw : Bool

@[legal_model] structure TrustLawCascadeResult where
  applyChapter5 : Bool
  applyOtherCharityLaw : Bool
  applyTrustLaw : Bool
  deriving DecidableEq, Repr

@[legal_model] def trustGapFillingCascade :
    LegalModel (TrustLawCascadeInput → TrustLawCascadeResult) :=
  ⟨{ source := ⟨.fromFamily family .v2023 51 "1",
        "慈善信托的设立、信托财产的管理、信托当事人、信托的终止和清算等事项，本章未规定的，适用本法其他有关规定；本法未规定的，适用《中华人民共和国信托法》的有关规定。"⟩
     methods := [.literal, .systematic]
     conclusion := "形成严格互斥完备的三级适用顺序：优先适用慈善法第五章，其次适用慈善法其他有关规定，最后补充适用《中华人民共和国信托法》。"
     scopeNote := "仅确定规范适用顺位，不替代具体《信托法》条文的要件审查。" },
   fun x =>
     if x.coveredByChapter5 then ⟨true, false, false⟩
     else if x.coveredByOtherCharityLaw then ⟨false, true, false⟩
     else ⟨false, false, true⟩⟩

theorem trust_cascade_partition (x : TrustLawCascadeInput) :
    let r := trustGapFillingCascade.expected x
    (r.applyChapter5 = true ∧ r.applyOtherCharityLaw = false ∧ r.applyTrustLaw = false) ∨
    (r.applyChapter5 = false ∧ r.applyOtherCharityLaw = true ∧ r.applyTrustLaw = false) ∨
    (r.applyChapter5 = false ∧ r.applyOtherCharityLaw = false ∧ r.applyTrustLaw = true) := by
  cases x with | mk c5 co => cases c5 <;> cases co <;> decide

theorem trust_cascade_complete_iff (x : TrustLawCascadeInput) :
    ((trustGapFillingCascade.expected x).applyChapter5 = true ↔ x.coveredByChapter5 = true) ∧
    ((trustGapFillingCascade.expected x).applyOtherCharityLaw = true ↔
      x.coveredByChapter5 = false ∧ x.coveredByOtherCharityLaw = true) ∧
    ((trustGapFillingCascade.expected x).applyTrustLaw = true ↔
      x.coveredByChapter5 = false ∧ x.coveredByOtherCharityLaw = false) := by
  cases x with | mk c5 co => cases c5 <;> cases co <;> decide

/-! ## 第六章 慈善财产（第 52–55、57–61 条及民发〔2024〕76 号） -/

@[legal_model, legal_non_action] inductive CharityPropertySource where
  | founderInitialAssets
  | fundraisedAssets
  | otherLawfulAssets
  deriving DecidableEq, Repr

@[legal_model] def charityPropertySources : LegalModel (List CharityPropertySource) :=
  ⟨{ source := ⟨.fromFamily family .v2023 52 "1",
        "慈善组织的财产包括："⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 52 "1.1", "（一）发起人捐赠、资助的创始财产；"⟩, .relatedProvision, "第1项创始财产。"⟩,
       ⟨⟨.fromFamily family .v2023 52 "1.2", "（二）募集的财产；"⟩, .relatedProvision, "第2项募集财产。"⟩,
       ⟨⟨.fromFamily family .v2023 52 "1.3", "（三）其他合法财产。"⟩, .relatedProvision, "第3项其他合法财产。"⟩]
     methods := [.literal]
     conclusion := "慈善组织财产由创始财产、募集财产与其他合法财产三类构成。"
     scopeNote := "全部三类财产均受第53条慈善目的专用与非分配约束。" },
   [.founderInitialAssets, .fundraisedAssets, .otherLawfulAssets]⟩

@[legal_model] def charityPropertySourceTerms :
    LegalModel.EnumerationMapping charityPropertySources where
  entries := [
    ("发起人捐赠、资助的创始财产", [.founderInitialAssets]),
    ("募集的财产", [.fundraisedAssets]),
    ("其他合法财产", [.otherLawfulAssets])]

/-- 第 53 条慈善财产全部用于慈善目的、严禁内部成员分配及禁止私分挪用截留侵占。 -/
@[legal_model] structure PropertyExclusivityInput where
  source : CharityPropertySource
  allUsedForCharityPerCharterAndAgreement : FactStatus
  distributedToFounderDonorOrMember : FactStatus
  dividedMisappropriatedWithheldOrEmbezzled : FactStatus

@[legal_model] def propertyExclusivityCompliance :
    LegalModel (PropertyExclusivityInput → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 53 "1",
        "慈善组织的财产应当根据章程和捐赠协议的规定全部用于慈善目的，不得在发起人、捐赠人以及慈善组织成员中分配。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 53 "2",
         "任何组织和个人不得私分、挪用、截留或者侵占慈善财产。"⟩,
        .relatedProvision, "第2款普遍禁侵占条款。"⟩,
       ⟨charityPropertySources.reading.source, .relatedProvision, "第52条三类慈善财产来源。"⟩]
     methods := [.literal]
     conclusion := "无论财产属于创始财产、募集财产还是其他合法财产，均须全部用于慈善目的，禁止在发起人、捐赠人或成员间分配，且禁止任何组织或个人私分、挪用、截留、侵占。"
     scopeNote := "违反本条第2款对应第109条第（二）项行政处罚。"
     externalFacts := ["财产用途是否全部符合章程与协议慈善目的、是否存在内部分配或私分挪用截留侵占。"] },
   fun x =>
     if charityPropertySources.expected.contains x.source then
       FactStatus.all [x.allUsedForCharityPerCharterAndAgreement,
         x.distributedToFounderDonorOrMember.not,
         x.dividedMisappropriatedWithheldOrEmbezzled.not]
     else .negated⟩

theorem art52_all_three_property_sources_covered (s : CharityPropertySource) :
    s ∈ charityPropertySources.expected ∧
    propertyExclusivityCompliance.expected ⟨s, .established, .negated, .negated⟩ = .established := by
  cases s <;> decide

theorem property_exclusivity_iff (x : PropertyExclusivityInput) :
    (propertyExclusivityCompliance.expected x = .established ↔
      x.allUsedForCharityPerCharterAndAgreement = .established ∧
      x.distributedToFounderDonorOrMember = .negated ∧
      x.dividedMisappropriatedWithheldOrEmbezzled = .negated) ∧
    (propertyExclusivityCompliance.expected x = .negated ↔
      x.allUsedForCharityPerCharterAndAgreement = .negated ∨
      x.distributedToFounderDonorOrMember = .established ∨
      x.dividedMisappropriatedWithheldOrEmbezzled = .established) := by
  cases x with | mk src u d m =>
    cases src <;> constructor <;> simp [propertyExclusivityCompliance, charityPropertySources,
      FactStatus.all, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
      factStatus_not_established_iff, factStatus_not_negated_iff]

/-- 第 54 条募集财产登记造册专款专用，以及不易储存运输实物的依法拍卖变卖净收入核算（整数分）。 -/
@[legal_model] structure InKindAuctionInput where
  hardToStoreTransportOrDirectlyUse : Bool
  lawfulAuctionOrSale : Bool
  grossProceedsFen : Nat
  necessaryExpenseFen : Nat
  allocatedToCharityFen : Nat

@[legal_model] def inKindAuctionCompliance : LegalModel (InKindAuctionInput → Option Bool) :=
  ⟨{ source := ⟨.fromFamily family .v2023 54 "2",
        "捐赠人捐赠的实物不易储存、运输或者难以直接用于慈善目的的，慈善组织可以依法拍卖或者变卖，所得收入扣除必要费用后，应当全部用于慈善目的。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 54 "1",
         "慈善组织对募集的财产，应当登记造册，严格管理，专款专用。"⟩,
        .relatedProvision, "第1款登记造册与专款专用基础义务。"⟩]
     methods := [.literal]
     conclusion := "当必要费用不超过拍卖变卖毛收入时，净收入（毛收入减必要费用）必须全部（≥ 净收入）用于慈善目的；费用大于毛收入时数据异常返回 none。"
     scopeNote := "金额单位为人民币分；净收入低于毛收入扣除必要费用部分即不合规。"
     externalFacts := ["实物是否不易储运或难直接用于慈善、是否依法拍卖变卖、毛收入、必要费用与投入慈善金额（分）。"] },
   fun x =>
     if x.grossProceedsFen < x.necessaryExpenseFen then none
     else
       let netProceeds := x.grossProceedsFen - x.necessaryExpenseFen
       some (x.hardToStoreTransportOrDirectlyUse && x.lawfulAuctionOrSale &&
         decide (netProceeds ≤ x.allocatedToCharityFen))⟩

theorem inkind_auction_net_proceeds_iff (gross exp alloc : Nat) (hle : exp ≤ gross) :
    inKindAuctionCompliance.expected ⟨true, true, gross, exp, alloc⟩ = some true ↔
      gross - exp ≤ alloc := by
  have hnotlt : ¬ gross < exp := by omega
  simp [inKindAuctionCompliance, hnotlt]

theorem inkind_auction_complete_iff (x : InKindAuctionInput) :
    (inKindAuctionCompliance.expected x = none ↔ x.grossProceedsFen < x.necessaryExpenseFen) ∧
    (inKindAuctionCompliance.expected x = some true ↔
      x.necessaryExpenseFen ≤ x.grossProceedsFen ∧
      x.hardToStoreTransportOrDirectlyUse = true ∧
      x.lawfulAuctionOrSale = true ∧
      x.grossProceedsFen - x.necessaryExpenseFen ≤ x.allocatedToCharityFen) := by
  rcases x with ⟨ht, law, g, e, a⟩
  by_cases hlt : g < e
  · have hnotle : ¬ e ≤ g := by omega
    simp [inKindAuctionCompliance, hlt, hnotle]
  · have hle : e ≤ g := by omega
    cases ht <;> cases law <;> simp [inKindAuctionCompliance, hlt, hle]

/-- 第 55 条慈善组织保值增值投资治理：三分之二表决门槛（复用 `VotingThreshold.atLeastTwoThirds`）、
两类禁止投资财产及负责人/工作人员不得在被投企业兼职取酬。 -/
@[legal_model] structure InvestmentGovernanceInput where
  legalSafeEffective : Bool
  returnsAllForCharity : Bool
  isMajorInvestment : Bool
  decisionBodyTotalMembers : Nat
  votesFor : Nat
  includesGovFundedAssets : Bool
  includesAgreementRestrictedAssets : Bool
  officerOrStaffHoldsOfficeOrPayInInvestee : Bool

@[legal_model] def investmentGovernance : LegalModel (InvestmentGovernanceInput → Option Bool) :=
  ⟨{ source := ⟨.fromFamily family .v2023 55 "1",
        "慈善组织为实现财产保值、增值进行投资的，应当遵循合法、安全、有效的原则，投资取得的收益应当全部用于慈善目的。慈善组织的重大投资方案应当经决策机构组成人员三分之二以上同意。政府资助的财产和捐赠协议约定不得投资的财产，不得用于投资。慈善组织的负责人和工作人员不得在慈善组织投资的企业兼职或者领取报酬。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 55 "2",
         "前款规定事项的具体办法，由国务院民政部门制定。"⟩,
        .relatedProvision, "第2款国务院民政部门投资细则授权。"⟩]
     methods := [.literal]
     conclusion := "重大投资须经决策机构全体组成人员三分之二以上（精确交叉相乘 2 * total ≤ 3 * votesFor）同意，总人数为 0 或赞成票超总人数时返回 none；同时严格排除政府资助财产、协议禁投财产及负责人/工作人员在被投企业兼职取酬。"
     scopeNote := "重大投资表决基数为决策机构组成人员全体，非仅到会人数。"
     assumptions := ["复用内核 VotingThreshold.atLeastTwoThirds 精确判断三分之二以上，杜绝浮点与整除截断误差。"]
     externalFacts := ["投资合规性、收益去向、是否重大投资、决策机构总人数与赞成票数、资金来源性质及人员兼职取酬情况。"] },
   fun x =>
     if x.isMajorInvestment && (x.decisionBodyTotalMembers == 0 || x.decisionBodyTotalMembers < x.votesFor) then
       none
     else
       let voteOk := if x.isMajorInvestment then
         atLeastTwoThirds.meets x.votesFor x.decisionBodyTotalMembers
       else true
       some (x.legalSafeEffective && x.returnsAllForCharity && voteOk &&
         !x.includesGovFundedAssets && !x.includesAgreementRestrictedAssets &&
         !x.officerOrStaffHoldsOfficeOrPayInInvestee)⟩

/-- 精确三分之二边界全称定理：总人数 `total > 0` 且 `votes ≤ total` 时，重大投资审批当且仅当 `2 * total ≤ 3 * votes`；
对 4 人决策机构，2 票失败、3 票方可通过；总人数为 0 时失败关闭返回 `none`。 -/
theorem art55_major_investment_two_thirds_iff (total votes : Nat)
    (hpos : 0 < total) (hle : votes ≤ total) :
    (investmentGovernance.expected ⟨true, true, true, total, votes, false, false, false⟩ = some true ↔
      2 * total ≤ 3 * votes) ∧
    (investmentGovernance.expected ⟨true, true, true, 4, 2, false, false, false⟩ = some false) ∧
    (investmentGovernance.expected ⟨true, true, true, 4, 3, false, false, false⟩ = some true) ∧
    (investmentGovernance.expected ⟨true, true, true, 0, 0, false, false, false⟩ = none) := by
  refine ⟨?_, by decide, by decide, by decide⟩
  have hne : total ≠ 0 := by omega
  have hnotlt : ¬ total < votes := by omega
  simp [investmentGovernance, hne, hnotlt, atLeastTwoThirds, RatioThreshold.meets]
  by_cases hc : 2 * total ≤ 3 * votes <;> simp [hc]

theorem art55_investment_governance_complete_iff (x : InvestmentGovernanceInput) :
    (investmentGovernance.expected x = none ↔
      x.isMajorInvestment = true ∧ (x.decisionBodyTotalMembers = 0 ∨ x.decisionBodyTotalMembers < x.votesFor)) ∧
    (investmentGovernance.expected x = some true ↔
      x.legalSafeEffective = true ∧ x.returnsAllForCharity = true ∧
      x.includesGovFundedAssets = false ∧ x.includesAgreementRestrictedAssets = false ∧
      x.officerOrStaffHoldsOfficeOrPayInInvestee = false ∧
      (x.isMajorInvestment = true →
        0 < x.decisionBodyTotalMembers ∧ x.votesFor ≤ x.decisionBodyTotalMembers ∧
        2 * x.decisionBodyTotalMembers ≤ 3 * x.votesFor)) := by
  rcases x with ⟨lse, ret, maj, tot, votes, gov, agr, off⟩
  cases maj
  · cases lse <;> cases ret <;> cases gov <;> cases agr <;> cases off <;>
      simp [investmentGovernance]
  · by_cases hbad : tot = 0 ∨ tot < votes
    · rcases hbad with rfl | hlt
      · simp [investmentGovernance]
      · have hnotle : ¬ votes ≤ tot := by omega
        simp [investmentGovernance, hlt, hnotle]
    · have hne : tot ≠ 0 := fun h => hbad (Or.inl h)
      have hpos : 0 < tot := by omega
      have hnotlt : ¬ tot < votes := fun h => hbad (Or.inr h)
      have hle : votes ≤ tot := by omega
      cases lse <;> cases ret <;> cases gov <;> cases agr <;> cases off <;>
        (simp [investmentGovernance, hne, hpos, hnotlt, hle, atLeastTwoThirds, RatioThreshold.meets];
         try (by_cases hc : 2 * tot ≤ 3 * votes <;> simp [hc]))

/-- 第 57 条慈善项目合理设计与全过程跟踪监督义务。 -/
@[legal_model] structure ProjectManagementInput where
  rationallyDesigned : FactStatus
  optimizedAndLowCost : FactStatus
  hasManagementSystem : FactStatus
  tracksAndSupervises : FactStatus

@[legal_model] def projectManagementCompliance : LegalModel (ProjectManagementInput → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 57 "1",
        "慈善组织应当合理设计慈善项目，优化实施流程，降低运行成本，提高慈善财产使用效益。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 57 "2",
         "慈善组织应当建立项目管理制度，对项目实施情况进行跟踪监督。"⟩,
        .relatedProvision, "第2款项目管理制度与跟踪监督。"⟩]
     methods := [.literal]
     conclusion := "慈善组织须同时满足项目合理设计降本增效及建立制度跟踪监督四项要求。"
     scopeNote := "仅作制度与履职要素检查，不直接量化具体成本比率。"
     externalFacts := ["项目设计、流程与成本优化、管理制度建设及实施跟踪监督状态。"] },
   fun x => FactStatus.all [x.rationallyDesigned, x.optimizedAndLowCost,
     x.hasManagementSystem, x.tracksAndSupervises]⟩

theorem project_management_iff (x : ProjectManagementInput) :
    (projectManagementCompliance.expected x = .established ↔
      x.rationallyDesigned = .established ∧ x.optimizedAndLowCost = .established ∧
      x.hasManagementSystem = .established ∧ x.tracksAndSupervises = .established) ∧
    (projectManagementCompliance.expected x = .negated ↔
      x.rationallyDesigned = .negated ∨ x.optimizedAndLowCost = .negated ∨
      x.hasManagementSystem = .negated ∨ x.tracksAndSupervises = .negated) := by
  constructor <;> simp [projectManagementCompliance, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第 58 条慈善项目终止后剩余捐赠财产处理：完整 `LegalModel` 绑定及“或者”德摩根冲突与双文件冲突的多解释证明（复核线索 `ef5a6e5e51ca`）。 -/
@[legal_model] structure ProjectRemainderCase where
  hasRemainder : Bool
  planSpecifiesDisposal : Bool
  agreementSpecifiesDisposal : Bool
  planAndAgreementConflict : Bool

@[legal_model] structure Art58DiversionReadings where
  literalDisjunctive : Bool
  systematicConjunctive : Bool

/-- 第 58 条“或者”德摩根多解释并列模型：字面分支按析取（`¬plan ∨ ¬agreement`）触发强制转用，
体系/修法补丁分支按合取（`¬plan ∧ ¬agreement`）仅在两份文件均未规定或约定时触发兜底转用。 -/
@[legal_model] def art58DiversionReadings : LegalModel (ProjectRemainderCase → Art58DiversionReadings) :=
  ⟨{ source := ⟨.fromFamily family .v2023 58 "1",
        "慈善项目终止后捐赠财产有剩余的，按照募捐方案或者捐赠协议处理；募捐方案未规定或者捐赠协议未约定的，慈善组织应当将剩余财产用于目的相同或者相近的其他慈善项目，并向社会公开。"⟩
     methods := [.literal, .systematic, .purposive]
     conclusion := "并列对比次句字面析取读法（任一文件未定即强制转用）与体系合取读法（两份文件均未定方兜底转用）；字面析取在单方有约定时与首句冲突，体系合取与首句严格互斥完备。"
     scopeNote := "当两份文件均作规定但内容矛盾时，条文未规定优先顺位（复核线索 ef5a6e5e51ca）。" },
   fun c =>
     ⟨c.hasRemainder && (!c.planSpecifiesDisposal || !c.agreementSpecifiesDisposal),
      c.hasRemainder && (!c.planSpecifiesDisposal && !c.agreementSpecifiesDisposal)⟩⟩

/-- 证成第 58 条字面分支与体系分支在单方有约定时构成 `DisagreeOn`，且体系分支对任意输入与首句按约处理严格互斥完备。 -/
theorem art58_disjunctive_vs_conjunctive_divergence :
    DisagreeOn (fun c : ProjectRemainderCase => c.hasRemainder = true)
      (fun c => (art58DiversionReadings.expected c).literalDisjunctive = true)
      (fun c => (art58DiversionReadings.expected c).systematicConjunctive = true) ∧
    (∀ p a conf : Bool,
      let followDoc := p || a
      let sysDiv := (art58DiversionReadings.expected ⟨true, p, a, conf⟩).systematicConjunctive
      (followDoc = true ∨ sysDiv = true) ∧ ¬ (followDoc = true ∧ sysDiv = true)) := by
  refine ⟨?_, ?_⟩
  · refine ⟨⟨true, true, false, false⟩, rfl, Or.inl ⟨by decide, by decide⟩⟩
  · intro p a conf
    cases p <;> cases a <;> cases conf <;> decide

/-- 第 59 条慈善组织确定受益人的公开公平公正原则与管理人员利害关系人回避。 -/
@[legal_model] def charityBeneficiarySelection :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 59 "1",
        "慈善组织确定慈善受益人，应当坚持公开、公平、公正的原则，不得指定或者变相指定慈善组织管理人员的利害关系人作为受益人。"⟩
     methods := [.literal]
     conclusion := "确定受益人须同时坚持公开、公平、公正原则，且不得直接或变相指定慈善组织管理人员的利害关系人。"
     scopeNote := "违反本条对应第110条第1款第（二）项行政处罚。"
     externalFacts := ["是否坚持公开公平公正原则、是否直接或变相指定管理人员利害关系人。"] },
   fun openFairJust designatesManagerRelated =>
     openFairJust.and designatesManagerRelated.not⟩

theorem art59_beneficiary_selection_iff (o d : FactStatus) :
    (charityBeneficiarySelection.expected o d = .established ↔
      o = .established ∧ d = .negated) ∧
    (charityBeneficiarySelection.expected o d = .negated ↔
      o = .negated ∨ d = .established) := by
  constructor <;> simp [charityBeneficiarySelection,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    factStatus_not_established_iff, factStatus_not_negated_iff]

/-- 第 60 条受益人资助协议违约改正请求权与拒不改正后的解除及返还财产请求权。 -/
@[legal_model] structure BeneficiaryAgreementBreachInput where
  hasAgreement : FactStatus
  misusedProperty : FactStatus
  otherSeriousBreach : FactStatus
  refusedToCure : FactStatus

@[legal_model] def beneficiaryAgreementRemedy :
    LegalModel (BeneficiaryAgreementBreachInput → FactStatus × FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 60 "2",
        "受益人应当珍惜慈善资助，按照协议使用慈善财产。受益人未按照协议使用慈善财产或者有其他严重违反协议情形的，慈善组织有权要求其改正；受益人拒不改正的，慈善组织有权解除协议并要求受益人返还财产。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 60 "1",
         "慈善组织根据需要可以与受益人签订协议，明确双方权利义务，约定慈善财产的用途、数额和使用方式等内容。"⟩,
        .relatedProvision, "第1款受益人协议订立权。"⟩]
     methods := [.literal]
     conclusion := "依次输出要求改正权、以及拒不改正后的解除协议并要求返还财产请求权；未按约使用或有其他严重违约即触发要求改正权，拒不改正方进一步触发解除与返还。"
     scopeNote := "仅在存在有效受益人协议时适用本条两阶救济。"
     externalFacts := ["是否签订受益人协议、是否未按约使用财产、是否有其他严重违约、是否拒不改正。"] },
   fun x =>
     let cureRight := x.hasAgreement.and (x.misusedProperty.or x.otherSeriousBreach)
     (cureRight, cureRight.and x.refusedToCure)⟩

theorem beneficiary_remedy_two_stage_iff (x : BeneficiaryAgreementBreachInput) :
    ((beneficiaryAgreementRemedy.expected x).2 = .established ↔
      x.hasAgreement = .established ∧
      (x.misusedProperty = .established ∨ x.otherSeriousBreach = .established) ∧
      x.refusedToCure = .established) ∧
    ((beneficiaryAgreementRemedy.expected x).2 = .negated ↔
      x.hasAgreement = .negated ∨
      (x.misusedProperty = .negated ∧ x.otherSeriousBreach = .negated) ∨
      x.refusedToCure = .negated) := by
  constructor <;> simp only [beneficiaryAgreementRemedy,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    factStatus_or_established_iff, factStatus_or_negated_iff, and_assoc, or_assoc]

theorem beneficiary_remedy_complete_iff (x : BeneficiaryAgreementBreachInput) :
    ((beneficiaryAgreementRemedy.expected x).1 = .established ↔
      x.hasAgreement = .established ∧
      (x.misusedProperty = .established ∨ x.otherSeriousBreach = .established)) ∧
    ((beneficiaryAgreementRemedy.expected x).1 = .negated ↔
      x.hasAgreement = .negated ∨
      (x.misusedProperty = .negated ∧ x.otherSeriousBreach = .negated)) ∧
    ((beneficiaryAgreementRemedy.expected x).2 = .established ↔
      x.hasAgreement = .established ∧
      (x.misusedProperty = .established ∨ x.otherSeriousBreach = .established) ∧
      x.refusedToCure = .established) ∧
    ((beneficiaryAgreementRemedy.expected x).2 = .negated ↔
      x.hasAgreement = .negated ∨
      (x.misusedProperty = .negated ∧ x.otherSeriousBreach = .negated) ∨
      x.refusedToCure = .negated) := by
  refine ⟨?_, ?_, (beneficiary_remedy_two_stage_iff x).1, (beneficiary_remedy_two_stage_iff x).2⟩
  · simp only [beneficiaryAgreementRemedy, FactStatus.and_eq_established_iff,
      factStatus_or_established_iff]
  · simp only [beneficiaryAgreementRemedy, FactStatus.and_eq_negated_iff,
      factStatus_or_negated_iff]

/-! ## 第 61 条第 1–4 款 × 民发〔2024〕76 号：慈善信托年度支出与管理费用阶梯断崖精确证明 -/

/-- 第 61 条第 1、3 款：特殊情况报告并向社会公开说明的程序义务履职核验，以及第 3 款单项捐赠协议优先路径触发与遵循核验。
- 输出分量 `.1` 刻画一般年度比例达标，或在特殊情况下难以符合前述规定时是否履行第 61 条第 1 款
  “报告办理其登记的民政部门并向社会公开说明情况”的法定程序义务（该分量仅表征程序义务履行，
  不推定报告公开即自动获得对法定比例要求的实体豁免）；
- 输出分量 `.2` 刻画第 61 条第 3 款单项捐赠协议优先路径是否触发且依约履行：
  当存在单项捐赠协议约定（`hasSingleDonationAgreementTerms = .established`）时，精确保留三态
  `followsSingleDonationAgreement`（依约 `.established` / 违约 `.negated` / 待定 `.undetermined`）；
  当不存在单项捐赠协议约定（`hasSingleDonationAgreementTerms = .negated`）时返回 `.negated`，
  仅表示第 61 条第 3 款协议优先路径未触发，而非构成违约。 -/
@[legal_model] structure Art61EscapeAndOverrideInput where
  meetsGeneralRatio : FactStatus
  specialCircumstanceDifficult : FactStatus
  reportedToRegisteringMca : FactStatus
  explainedPublicly : FactStatus
  hasSingleDonationAgreementTerms : FactStatus
  followsSingleDonationAgreement : FactStatus

@[legal_model] def art61EscapeAndOverride :
    LegalModel (Art61EscapeAndOverrideInput → FactStatus × FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 61 "1",
        "慈善组织应当积极开展慈善活动，遵循管理费用、募捐成本等最必要原则，厉行节约，减少不必要的开支，充分、高效运用慈善财产。具有公开募捐资格的基金会开展慈善活动的年度支出，不得低于上一年总收入的百分之七十或者前三年收入平均数额的百分之七十；年度管理费用不得超过当年总支出的百分之十；特殊情况下，年度支出和管理费用难以符合前述规定的，应当报告办理其登记的民政部门并向社会公开说明情况。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 61 "2",
         "慈善组织开展慈善活动的年度支出、管理费用和募捐成本的标准由国务院民政部门会同财政、税务等部门制定。"⟩,
        .relatedProvision, "第2款非公募基金会及社会团体、社会服务机构标准授权。"⟩,
       ⟨⟨.fromFamily family .v2023 61 "3",
         "捐赠协议对单项捐赠财产的慈善活动支出和管理费用有约定的，按照其约定。"⟩,
        .relatedProvision, "第3款单项捐赠协议约定优先规则。"⟩]
     methods := [.literal, .systematic]
     conclusion := "依次输出：（1）一般年度比例达标，或特殊情况下难以符合规定时已履行第61条第1款向原登记民政部门报告并向社会公开说明的程序义务（不直接等同于自动实体豁免）；（2）第61条第3款单项捐赠协议优先路径是否触发且依约履行（无单项协议约定时返回 negated 仅表示第3款路径未触发，不代表违约；存在单项协议约定时保留遵循/违约/待定三态）。"
     scopeNote := "公募基金会 70%/10% 精确算术细节已由 FoundationSpending 建模；此处补全第1款特殊情况报告并公开说明程序义务核验（是否因此免予行政责任仍须结合监管审查，不作自动实体豁免推定）以及第3款单项协议约定路径（无协议时不触发第3款路径，有协议时完整保留三态遵循结果）。"
     externalFacts := ["一般比例达标状态、是否特殊情况难以符合、是否报告原登记民政部门并向社会公开说明、是否存在单项协议约定及遵循情况。"] },
   fun x =>
     let generalOrEscape := x.meetsGeneralRatio.or
       (x.specialCircumstanceDifficult.and (x.reportedToRegisteringMca.and x.explainedPublicly))
     let singleOverride := x.hasSingleDonationAgreementTerms.and x.followsSingleDonationAgreement
     (generalOrEscape, singleOverride)⟩

theorem art61_escape_requires_both_report_and_public_notice (r e : FactStatus) :
    (art61EscapeAndOverride.expected ⟨.negated, .established, r, e, .negated, .negated⟩).1 = r.and e := by
  cases r <;> cases e <;> decide

/-- 第 61 条第 1、3 款全称双分量刻画定理：对任意六维三态输入 `x`，同时锁定 `.1`（一般比例达标或特殊情况报告公开程序义务）
的成立与否定充要条件，以及 `.2`（第 3 款单项捐赠协议优先路径触发与遵循）的精确公式、成立与否定充要条件。 -/
theorem art61_escape_and_override_complete_iff (x : Art61EscapeAndOverrideInput) :
    ((art61EscapeAndOverride.expected x).1 = .established ↔
      x.meetsGeneralRatio = .established ∨
      (x.specialCircumstanceDifficult = .established ∧
       x.reportedToRegisteringMca = .established ∧
       x.explainedPublicly = .established)) ∧
    ((art61EscapeAndOverride.expected x).1 = .negated ↔
      x.meetsGeneralRatio = .negated ∧
      (x.specialCircumstanceDifficult = .negated ∨
       x.reportedToRegisteringMca = .negated ∨
       x.explainedPublicly = .negated)) ∧
    ((art61EscapeAndOverride.expected x).2 =
      x.hasSingleDonationAgreementTerms.and x.followsSingleDonationAgreement) ∧
    ((art61EscapeAndOverride.expected x).2 = .established ↔
      x.hasSingleDonationAgreementTerms = .established ∧
      x.followsSingleDonationAgreement = .established) ∧
    ((art61EscapeAndOverride.expected x).2 = .negated ↔
      x.hasSingleDonationAgreementTerms = .negated ∨
      x.followsSingleDonationAgreement = .negated) := by
  rcases x with ⟨g, s, r, e, h, f⟩
  cases g <;> cases s <;> cases r <;> cases e <;> cases h <;> cases f <;> decide

/-- 第 61 条第 3 款单项捐赠协议三态与无协议语义定理：
1. 当存在单项协议约定（`hasSingleDonationAgreementTerms = .established`）时，输出 `.2` 精确等于 `followsSingleDonationAgreement`，
   完整保留依约（`.established`）、违约（`.negated`）与待定（`.undetermined`）三态；
2. 当不存在单项协议约定（`hasSingleDonationAgreementTerms = .negated`）时，输出 `.2` 恒为 `.negated`（表征第 3 款路径未触发而非违约），
   且独立于其他输入字段。 -/
theorem art61_single_agreement_three_states (g s r e f : FactStatus) :
    (art61EscapeAndOverride.expected ⟨g, s, r, e, .established, f⟩).2 = f ∧
    (art61EscapeAndOverride.expected ⟨g, s, r, e, .negated, f⟩).2 = .negated ∧
    (art61EscapeAndOverride.expected ⟨.negated, .negated, .negated, .negated, .established, .established⟩).2 = .established ∧
    (art61EscapeAndOverride.expected ⟨.negated, .negated, .negated, .negated, .established, .negated⟩).2 = .negated ∧
    (art61EscapeAndOverride.expected ⟨.negated, .negated, .negated, .negated, .established, .undetermined⟩).2 = .undetermined := by
  cases g <;> cases s <;> cases r <;> cases e <;> cases f <;> decide

@[legal_model] structure CharityTrustCashThresholds where
  minSpendFen : Nat
  maxManagementFeeFen : Nat
  deriving DecidableEq, Repr

/-- 慈善法第 61 条第 4 款配套规则《关于慈善信托年度支出和管理费用的规定》（民发〔2024〕76 号）第 5、9、10 条：
按上年末净资产（单位：人民币分）分四档同时计算资金类慈善信托年度最低慈善支出（向上取整到分）与年度管理费用法定上限（向下取整到分）。
- `≥ 1000 万元`（`1_000_000_000` 分）：支出 ≥ 3%、管理费 ≤ 1.0%
- `[500 万元, 1000 万元)`：支出 ≥ 4%、管理费 ≤ 1.5%
- `[100 万元, 500 万元)`：支出 ≥ 5%、管理费 ≤ 2.0%
- `< 100 万元`：支出 ≥ 6%、管理费 ≤ 3.0% -/
@[legal_model] def charityTrustCashSchedule : LegalModel (Nat → CharityTrustCashThresholds) :=
  ⟨{ source := ⟨.fromFamily family .v2023 61 "4",
        "慈善信托的年度支出和管理费用标准，由国务院民政部门会同财政、税务和金融监督管理等部门制定。"⟩
     supporting := [
       ⟨⟨⟨.pending "mca_2024_76" "关于慈善信托年度支出和管理费用的规定", "2024-12-18", 5, "1"⟩,
         "上年末信托财产为资金财产的慈善信托，年度支出按照以下标准执行：（一）上年末净资产高于1000万元（含本数）人民币的，年度支出不得低于上年末净资产的百分之三；（二）上年末净资产低于1000万元高于500万元（含本数）人民币的，年度支出不得低于上年末净资产的百分之四；（三）上年末净资产低于500万元高于100万元（含本数）人民币的，年度支出不得低于上年末净资产的百分之五；（四）上年末净资产低于100万元人民币的，年度支出不得低于上年末净资产的百分之六。"⟩,
        .companionNorm, "民发〔2024〕76号第5条（2025-01-01施行）确立四档全额比例最低年度支出。"⟩,
       ⟨⟨⟨.pending "mca_2024_76" "关于慈善信托年度支出和管理费用的规定", "2024-12-18", 9, "1"⟩,
         "慈善信托的年度管理费用按照以下标准执行：（一）上年末净资产高于1000万元（含本数）人民币的，管理费用不得高于上年末净资产的百分之一；（二）上年末净资产低于1000万元高于500万元（含本数）人民币的，管理费用不得高于上年末净资产的百分之一点五；（三）上年末净资产低于500万元高于100万元（含本数）人民币的，管理费用不得高于上年末净资产的百分之二；（四）上年末净资产低于100万元人民币的，管理费用不得高于上年末净资产的百分之三。"⟩,
        .companionNorm, "民发〔2024〕76号第9条四档管理费用上限。"⟩,
       ⟨⟨⟨.pending "mca_2024_76" "关于慈善信托年度支出和管理费用的规定", "2024-12-18", 10, "1"⟩,
         "慈善信托的年度管理费用低于一万元人民币的，不受本规定第九条规定的年度管理费用比例的限制。"⟩,
        .companionNorm, "民发〔2024〕76号第10条一万元以下比例豁免。"⟩]
     methods := [.literal, .systematic]
     conclusion := "按民发〔2024〕76号第5、9条四档全额比例同步计算资金类慈善信托年度最低支出（向上取整）与年度管理费用法定上限（向下取整）；因采用全额分档而非超额累退，在 100 万、500 万、1000 万元分界增加 1 分即产生大幅非单调骤降。"
     scopeNote := "输入为上年末净资产或前三年年末净资产平均数（人民币分）；非资金财产另依该规定第6条适用70%资金总收入标准；第10条低于1万元豁免由下文 charityTrustManagementFeeCompliant 核验。"
     assumptions := ["金额统一以人民币分为整数单位；最低支出按向上取整 (p * net + 99) / 100，最高管理费按向下取整。"] },
   fun netFen =>
     let minSpend :=
       if 1_000_000_000 ≤ netFen then (3 * netFen + 99) / 100
       else if 500_000_000 ≤ netFen then (4 * netFen + 99) / 100
       else if 100_000_000 ≤ netFen then (5 * netFen + 99) / 100
       else (6 * netFen + 99) / 100
     let maxFee :=
       if 1_000_000_000 ≤ netFen then netFen / 100
       else if 500_000_000 ≤ netFen then (3 * netFen) / 200
       else if 100_000_000 ≤ netFen then netFen / 50
       else (3 * netFen) / 100
     ⟨minSpend, maxFee⟩⟩

@[legal_model] def charityTrustManagementFeeCompliant : LegalModel (Nat → Nat → Bool) :=
  ⟨{ source := charityTrustCashSchedule.reading.source
     supporting := charityTrustCashSchedule.reading.supporting
     methods := [.literal, .systematic]
     conclusion := "年度管理费用低于 1 万元（< 1,000,000 分）直接豁免比例限制；达到 1 万元（≥ 1,000,000 分）时须不超过第9条对应档位上限。"
     scopeNote := "输入为 (上年末净资产分, 当年管理费用分)。" },
   fun netFen feeFen =>
     decide (feeFen < 1_000_000) || decide (feeFen ≤ (charityTrustCashSchedule.expected netFen).maxManagementFeeFen)⟩

/-- 精确至“分”的非单调断崖定理（慈善法第 61 条第 4 款 × 民发〔2024〕76 号第 5、9、10 条）：
1. 资金类慈善信托上年末净资产由 9,999,999.99 元增加 1 分至 10,000,000.00 元时，
   法定最低年度慈善支出从 400,000.00 元骤降至 300,000.00 元（骤降整 10 万元），
   且在 500 万元和 100 万元分界亦分别骤降 5 万元与 1 万元；
2. 同一 1 分增量使年度管理费用法定上限在 1000 万、500 万、100 万元处分别骤降约 5 万元、2.5 万元与 1 万元；
3. 对净资产 20 万元的小额慈善信托，管理费用 9,999.99 元（豁免）合规，增加 1 分至 10,000.00 元即骤然违规（上限仅 6,000 元）。 -/
theorem art61_trust_spending_and_fee_cliffs :
    ((charityTrustCashSchedule.expected 999_999_999).minSpendFen = 40_000_000 ∧
     (charityTrustCashSchedule.expected 1_000_000_000).minSpendFen = 30_000_000 ∧
     (charityTrustCashSchedule.expected 499_999_999).minSpendFen = 25_000_000 ∧
     (charityTrustCashSchedule.expected 500_000_000).minSpendFen = 20_000_000 ∧
     (charityTrustCashSchedule.expected 99_999_999).minSpendFen = 6_000_000 ∧
     (charityTrustCashSchedule.expected 100_000_000).minSpendFen = 5_000_000) ∧
    ((charityTrustCashSchedule.expected 999_999_999).maxManagementFeeFen = 14_999_999 ∧
     (charityTrustCashSchedule.expected 1_000_000_000).maxManagementFeeFen = 10_000_000 ∧
     (charityTrustCashSchedule.expected 499_999_999).maxManagementFeeFen = 9_999_999 ∧
     (charityTrustCashSchedule.expected 500_000_000).maxManagementFeeFen = 7_500_000 ∧
     (charityTrustCashSchedule.expected 99_999_999).maxManagementFeeFen = 2_999_999 ∧
     (charityTrustCashSchedule.expected 100_000_000).maxManagementFeeFen = 2_000_000) ∧
    (charityTrustManagementFeeCompliant.expected 20_000_000 999_999 = true ∧
     charityTrustManagementFeeCompliant.expected 20_000_000 1_000_000 = false) := by
  decide

theorem art61_trust_cash_schedule_complete (netFen feeFen : Nat) :
    (charityTrustManagementFeeCompliant.expected netFen feeFen = true ↔
      feeFen < 1_000_000 ∨ feeFen ≤ (charityTrustCashSchedule.expected netFen).maxManagementFeeFen) ∧
    (1_000_000_000 ≤ netFen →
      charityTrustCashSchedule.expected netFen = ⟨(3 * netFen + 99) / 100, netFen / 100⟩) ∧
    (500_000_000 ≤ netFen ∧ netFen < 1_000_000_000 →
      charityTrustCashSchedule.expected netFen = ⟨(4 * netFen + 99) / 100, (3 * netFen) / 200⟩) ∧
    (100_000_000 ≤ netFen ∧ netFen < 500_000_000 →
      charityTrustCashSchedule.expected netFen = ⟨(5 * netFen + 99) / 100, netFen / 50⟩) ∧
    (netFen < 100_000_000 →
      charityTrustCashSchedule.expected netFen = ⟨(6 * netFen + 99) / 100, (3 * netFen) / 100⟩) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [charityTrustManagementFeeCompliant]
  · intro h; simp [charityTrustCashSchedule, h]
  · intro ⟨h1, h2⟩
    have hnot : ¬ 1_000_000_000 ≤ netFen := by omega
    simp [charityTrustCashSchedule, hnot, h1]
  · intro ⟨h1, h2⟩
    have hnot1 : ¬ 1_000_000_000 ≤ netFen := by omega
    have hnot2 : ¬ 500_000_000 ≤ netFen := by omega
    simp [charityTrustCashSchedule, hnot1, hnot2, h1]
  · intro h
    have hnot1 : ¬ 1_000_000_000 ≤ netFen := by omega
    have hnot2 : ¬ 500_000_000 ≤ netFen := by omega
    have hnot3 : ¬ 100_000_000 ≤ netFen := by omega
    simp [charityTrustCashSchedule, hnot1, hnot2, hnot3]

-- 纯内核回归验证
example : inKindAuctionCompliance.expected ⟨true, true, 10000, 1500, 8500⟩ = some true ∧
    inKindAuctionCompliance.expected ⟨true, true, 10000, 1500, 8499⟩ = some false ∧
    inKindAuctionCompliance.expected ⟨true, true, 1000, 1500, 0⟩ = none := by decide

end CnLaw.Semantics.Social.CharityLaw.TrustsAndProperty
