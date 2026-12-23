import Std
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 物业服务的转委托与履行（民法典第941–943条）

**法源与版别**：《中华人民共和国民法典》，全国库版别键 2020-05-28（通过日），
2021-01-01 施行，第941、942、943条；第285条第1款只作支持依据。

**已建模条款**：
- 第941条：部分专项服务委托后对业主负责；禁止全部转委托及支解后分别转委托；
- 第942条第1款：维修、养护、清洁、绿化、经营管理、维护基本秩序及合理安全措施；
- 第942条第2款：对违反治安、环保、消防等法律法规行为的制止、报告与协助处理；
- 第943条：定期向业主公开、向业主大会和业主委员会报告的信息与渠道。

**阅读导航**：
1. 共用口径：三值事实与“条件触发的义务”评估；
2. S1 第941条：法源与解释 → 受托人与整体安排 → 绑定 → 性质定理；
3. S2 第942条：法源与解释 → 第1款服务与安全 → 第2款违法行为应对及领域细化 → 绑定定理 → 回归；
4. S3 第943条：法源与解释 → 信息项 → 公开与报告渠道 → 绑定定理 → 回归。
每条的法源与解释在该条开头首次绑定；同条两款的解释相互引用，故一并给出。

**计量口径**：外部认定的事实以三值表示（成立 / 不成立 / 未查明）；条件义务另分
“已履行 / 未履行 / 待定 / 未触发”，未触发不等于已履行。不设外包比例或报告周期阈值。

**模型边界**：只评估外部已认定的事实；不认定损害赔偿、连带责任、合同无效、
行政执法权限或有争议的证明标准。共享动作词表仅作描述，不授予权限或救济。
-/

namespace CnLaw.Semantics.PropertyDelegation

open CnLaw.LawSource CnLaw.Interpretation
open CnLaw.Semantics.Shared.ActionVocabulary (Action)

/-! ## 共用口径：三值事实与条件义务评估 -/

/-- 外部认定的事实：已证成、已证否或尚未查明。 -/
@[legal_auxiliary "Generic evidence truth status, not a statutory enumeration."]
inductive Fact where
  | yes
  | no
  | unknown
  deriving Repr, DecidableEq

/-- 三值合取：明确不成立优先于未查明。 -/
@[legal_auxiliary "Generic three-valued conjunction, not a legal judgment."]
def both : Fact → Fact → Fact
  | .no, _ => .no
  | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

/-- 有限列表的三值合取；空列表为成立。 -/
@[legal_auxiliary "Generic finite conjunction, not a legal judgment."]
def conjoin : List Fact → Fact
  | [] => .yes
  | x :: xs => both x (conjoin xs)

@[legal_auxiliary "Logical property of generic three-valued conjunction."]
theorem both_yes_iff (a b : Fact) :
    both a b = .yes ↔ a = .yes ∧ b = .yes := by
  cases a <;> cases b <;> decide

/-- 条件义务的评估结果，区别于“已肯定履行”：已履行、未履行、待定、未触发。 -/
@[legal_auxiliary "Generic conditional assessment status, not a statutory enumeration."]
inductive DutyCheck where
  | met
  | unmet
  | undetermined
  | notTriggered
  deriving Repr, DecidableEq

/-- 先看触发条件再看履行：未触发即“未触发”，触发未查明即“待定”。 -/
@[legal_auxiliary "Generic conditional evaluation of supplied findings."]
def checkWhen : Fact → Fact → DutyCheck
  | .no, _ => .notTriggered
  | .unknown, _ => .undetermined
  | .yes, .yes => .met
  | .yes, .no => .unmet
  | .yes, .unknown => .undetermined

@[legal_auxiliary "Logical property of generic conditional evaluation."]
theorem checkWhen_met_iff (trigger performance : Fact) :
    checkWhen trigger performance = .met ↔
      trigger = .yes ∧ performance = .yes := by
  cases trigger <;> cases performance <;> decide

@[legal_auxiliary "Logical boundary of generic conditional evaluation."]
theorem checkWhen_boundary (performance : Fact) :
    checkWhen .no performance = .notTriggered ∧
    checkWhen .unknown performance = .undetermined := by
  constructor <;> rfl

/-! ## S1 — 第941条 -/

/-- 民法典第941条第1款：部分专项服务委托后，就该部分事项向业主负责。 -/
@[legal_source] def source941First : SourceText :=
  ⟨⟨.registered "cn_03_001", "2020-05-28", .ordinary 941, "1"⟩,
   "物业服务人将物业服务区域内的部分专项服务事项委托给专业性服务组织或者其他第三人的，应当就该部分专项服务事项向业主负责。"⟩

/-- 民法典第941条第2款：禁止全部转委托或支解后分别转委托。 -/
@[legal_source] def source941Second : SourceText :=
  ⟨⟨.registered "cn_03_001", "2020-05-28", .ordinary 941, "2"⟩,
   "物业服务人不得将其应当提供的全部物业服务转委托给第三人，或者将全部物业服务支解后分别转委托给第三人。"⟩

/-- 第1款解释：无论受托人属于哪一类明列第三人，物业服务人均就委托的部分专项服务对业主负责；
不认定外包有效、连带责任或赔偿，第2款另行判断。 -/
def reading941First : Reading SourceText where
  source := source941First
  methods := [.literal, .systematic]
  conclusion := "The provider remains responsible to owners for delegated partial specialized services, regardless of either listed third-party recipient category."
  scopeNote := "Article 941(1), without a finding of valid outsourcing, joint liability, or damages; paragraph 2 is independently checked."
  supporting := [⟨source941Second, .relatedProvision, "The whole-arrangement prohibition remains distinct from retained responsibility."⟩]
  assumptions := ["SpecialPart and recipient classification are independent of the overall arrangement."]
  externalFacts := ["Scope of the particular service and actual third-party identity; contractual and sector-specific requirements."]

/-- 第2款解释：全部转委托与支解后分别转委托均被禁止；不设外包比例或合同数量门槛，
分类结论不决定合同效力或其他责任。 -/
def reading941Second : Reading SourceText where
  source := source941Second
  methods := [.literal, .systematic]
  conclusion := "Both total and split-total transfer of required services to third parties are prohibited."
  scopeNote := "Article 941(2); classification does not decide contract invalidity or other liability."
  supporting := [⟨source941First, .relatedProvision, "The particular delegated matter remains subject to the responsibility inquiry."⟩]
  assumptions := ["No outsourcing percentage or contract-count threshold."]
  externalFacts := ["Complete required service scope, allocation of work and substantive duties retained by the provider."]

/-- 所审查的那项委托服务的受托人：专业性服务组织、其他第三人（第1款明列），
以及“非第三人”对照与身份未查明两种输入。 -/
@[legal_model, legal_non_action]
inductive Recipient where
  | professionalOrganization
  | otherThirdParty
  | notThirdParty
  | unknown
  deriving Repr, DecidableEq

attribute [legal_auxiliary "Non-third-party contrast; not a listed recipient."] Recipient.notThirdParty
attribute [legal_auxiliary "Unresolved recipient identity; not a listed recipient."] Recipient.unknown

/-- 受托人是否属于第三人：两类明列受托人均是。 -/
@[legal_model]
def thirdParty : Recipient → Fact
  | .professionalOrganization => .yes
  | .otherThirdParty => .yes
  | .notThirdParty => .no
  | .unknown => .unknown

/-- 对物业服务人应当提供的全部服务的整体安排认定。两种被禁止的形式已包含转委托给第三人；
分类由外部认定，不设比例门槛。 -/
@[legal_model, legal_action]
inductive OverallArrangement where
  | notTotalDelegation
  | totalDelegation
  | splitTotalDelegation
  | unknown
  deriving Repr, DecidableEq

attribute [legal_auxiliary "Negative arrangement finding; not a prohibited action."] OverallArrangement.notTotalDelegation
attribute [legal_auxiliary "Unresolved arrangement finding; not a prohibited action."] OverallArrangement.unknown

/-- 第941条第1款是否确立物业服务人就该委托事项对业主的责任。
`specialPart` 包含“该事项属于物业服务区域内部分专项服务”的认定；
结果为否并不排除其他责任依据。 -/
@[legal_model]
def responsibilityToOwners
    (specialPart : Fact) (recipient : Recipient) : Fact :=
  both specialPart (thirdParty recipient)

/-- 整体安排是否落入第941条第2款的禁止。 -/
@[legal_model]
def totalDelegationProhibited : OverallArrangement → Fact
  | .notTotalDelegation => .no
  | .totalDelegation => .yes
  | .splitTotalDelegation => .yes
  | .unknown => .unknown

@[legal_model] def specialResponsibilityModel : LegalModel (Fact → Recipient → Fact) :=
  ⟨reading941First, responsibilityToOwners⟩

@[legal_model] def thirdPartyModel : LegalModel (Recipient → Fact) :=
  ⟨reading941First, thirdParty⟩

@[legal_model] def totalProhibitionModel : LegalModel (OverallArrangement → Fact) :=
  ⟨reading941Second, totalDelegationProhibited⟩

/-- 第1款明列的两类受托人。 -/
@[legal_model] def delegationRecipients : LegalModel (List Recipient) :=
  ⟨reading941First, [.professionalOrganization, .otherThirdParty]⟩

@[legal_model] def delegationRecipientsMapping : LegalModel.EnumerationMapping delegationRecipients where
  entries := [
    ("专业性服务组织", [.professionalOrganization]),
    ("其他第三人", [.otherThirdParty])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

/-- 第2款明列的两种被禁止安排。 -/
@[legal_model] def prohibitedArrangements : LegalModel (List OverallArrangement) :=
  ⟨reading941Second, [.totalDelegation, .splitTotalDelegation]⟩

@[legal_model] def prohibitedArrangementsMapping : LegalModel.EnumerationMapping prohibitedArrangements where
  entries := [
    ("将其应当提供的全部物业服务转委托给第三人", [.totalDelegation]),
    ("将全部物业服务支解后分别转委托给第三人", [.splitTotalDelegation])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

/-- 共享动作适配：全部转委托为“转交”，支解转委托为“分割”加“转交”；仅作描述。 -/
@[legal_model] def arrangementActionAdapter : LegalModel (OverallArrangement → List Action) :=
  ⟨reading941Second, fun
    | .totalDelegation => [.assign]
    | .splitTotalDelegation => [.divide, .assign]
    | .notTotalDelegation => []
    | .unknown => []⟩

/-- 单项委托事项的责任与整体安排的禁止是两项相互独立的法定审查。 -/
theorem art941_rules
    (specialPart : Fact)
    (recipient : Recipient)
    (arrangement : OverallArrangement) :
    (responsibilityToOwners specialPart recipient = .yes ↔
      specialPart = .yes ∧
      (recipient = .professionalOrganization ∨
       recipient = .otherThirdParty)) ∧
    (totalDelegationProhibited arrangement = .yes ↔
      arrangement = .totalDelegation ∨
      arrangement = .splitTotalDelegation) := by
  cases specialPart <;> cases recipient <;>
    cases arrangement <;> decide

/-- 整体安排被禁止，并不抹除单项委托事项的责任。 -/
theorem art941_split_preserves_responsibility
    (recipient : Recipient) :
    thirdParty recipient = .yes →
      responsibilityToOwners .yes recipient = .yes ∧
      totalDelegationProhibited .splitTotalDelegation = .yes := by
  cases recipient <;> decide

/-- 单变量对照与未查明证据的边界。 -/
theorem art941_cases :
    responsibilityToOwners .yes .professionalOrganization = .yes ∧
    responsibilityToOwners .yes .otherThirdParty = .yes ∧
    responsibilityToOwners .yes .notThirdParty = .no ∧
    responsibilityToOwners .no .professionalOrganization = .no ∧
    responsibilityToOwners .unknown .professionalOrganization = .unknown ∧
    responsibilityToOwners .yes .unknown = .unknown ∧
    totalDelegationProhibited .notTotalDelegation = .no ∧
    totalDelegationProhibited .totalDelegation = .yes ∧
    totalDelegationProhibited .splitTotalDelegation = .yes ∧
    totalDelegationProhibited .unknown = .unknown := by
  decide

/-- 两份明列名单经实际判断函数逐项得到成立结论。 -/
theorem art941_bound_slices :
    delegationRecipients.expected.map (responsibilityToOwners .yes) = [.yes, .yes] ∧
    prohibitedArrangements.expected.map totalDelegationProhibited = [.yes, .yes] := by
  decide

/-- 第941条代表命题绑定到第1款解释。 -/
@[legal_model] def art941RuleStatementModel : LegalModel Prop where
  reading := reading941First
  expected := ∀ (specialPart : Fact)
    (recipient : Recipient)
    (arrangement : OverallArrangement),
    (responsibilityToOwners specialPart recipient = .yes ↔
      specialPart = .yes ∧
      (recipient = .professionalOrganization ∨
       recipient = .otherThirdParty)) ∧
    (totalDelegationProhibited arrangement = .yes ↔
      arrangement = .totalDelegation ∨
      arrangement = .splitTotalDelegation)

theorem art941_bound_rule_statement : art941RuleStatementModel.expected :=
  art941_rules

/-! ## S2 — 第942条 -/

/-- 民法典第942条第1款：共有部分维护、基本秩序与合理安全措施。 -/
@[legal_source] def source942First : SourceText :=
  ⟨⟨.registered "cn_03_001", "2020-05-28", .ordinary 942, "1"⟩,
   "物业服务人应当按照约定和物业的使用性质，妥善维修、养护、清洁、绿化和经营管理物业服务区域内的业主共有部分，维护物业服务区域内的基本秩序，采取合理措施保护业主的人身、财产安全。"⟩

/-- 民法典第942条第2款：对违法行为的制止、报告与协助处理。 -/
@[legal_source] def source942Second : SourceText :=
  ⟨⟨.registered "cn_03_001", "2020-05-28", .ordinary 942, "2"⟩,
   "对物业服务区域内违反有关治安、环保、消防等法律法规的行为，物业服务人应当及时采取合理措施制止、向有关行政主管部门报告并协助处理。"⟩

/-- 第1款解释：逐项评估维护与秩序义务，以及对人身、财产安全的合理措施；
不是结果担保，第2款有各自的触发条件与义务。 -/
def reading942First : Reading SourceText where
  source := source942First
  methods := [.literal, .systematic]
  conclusion := "Assess each maintenance and order obligation and reasonable measures for both personal and property safety."
  scopeNote := "Article 942(1), not an outcome guarantee; paragraph 2 has its own trigger and duties."
  supporting := [⟨source942Second, .relatedProvision, "Unlawful conduct response is a distinct conditional assessment."⟩]
  assumptions := ["Each supplied finding concerns appropriate treatment of the obligation, not just existence of a work record."]
  externalFacts := ["Agreement, property use, applicable law, foreseeable risk, control and adequacy of measures."]

/-- 第2款解释：对服务区域内的违法行为，制止、向行政主管部门报告与协助处理分别评估；
治安、环保、消防是开放列举，不是封闭触发条件，也不授予执法权。 -/
def reading942Second : Reading SourceText where
  source := source942Second
  methods := [.literal, .systematic]
  conclusion := "For covered unlawful conduct in the service area, stopping measures, administrative reporting and assistance are separately assessed."
  scopeNote := "Article 942(2); public security, environmental protection and fire safety are open examples, not a closed trigger or a grant of enforcement authority."
  supporting := [⟨source942First, .relatedProvision, "Ordinary maintenance and reasonable safety measures remain independently applicable."⟩]
  assumptions := ["The three response findings are independent; absence of a trigger is not completed performance.", "Domain-specific findings concern actual violations of applicable laws or regulations, not mere domain membership. Any established covered violation suffices; a negative aggregate finding requires negative findings for all listed domains and other applicable violations."]
  externalFacts := ["Location, legal violation, timely and reasonable stopping measures, competent authority and feasibility of assistance.", "Independent legal findings for the listed domains and for other applicable violations; absence of an assessment is unknown, not negative."]

/-! ### 第1款：服务履行与安全措施 -/

/-- 每个字段记录相应义务是否已按约定、物业使用性质和适用法律妥善处理。
某类服务“无可做之事”须外部论证；缺证为未查明。安全指合理措施，不是结果担保。 -/
@[legal_model]
structure ServiceEvidence where
  repair : Fact
  upkeep : Fact
  cleaning : Fact
  greening : Fact
  commonPropertyOperation : Fact
  basicOrder : Fact
  personalSafety : Fact
  propertySafety : Fact
  deriving Repr, DecidableEq

/-- 合理安全措施须同时覆盖人身与财产安全。 -/
@[legal_model]
def safetyMeasures (s : ServiceEvidence) : Fact :=
  both s.personalSafety s.propertySafety

/-- 第1款全部服务义务的合取。 -/
@[legal_model]
def serviceCheck (s : ServiceEvidence) : Fact :=
  conjoin [
    s.repair,
    s.upkeep,
    s.cleaning,
    s.greening,
    s.commonPropertyOperation,
    s.basicOrder,
    s.personalSafety,
    s.propertySafety
  ]

@[legal_model] def servicePerformanceModel : LegalModel (ServiceEvidence → Fact) :=
  ⟨reading942First, serviceCheck⟩

@[legal_model] def safetyMeasuresModel : LegalModel (ServiceEvidence → Fact) :=
  ⟨reading942First, safetyMeasures⟩

/-- 第1款明列的七项服务行为。 -/
@[legal_model, legal_action]
inductive ServiceAction where
  | repair
  | upkeep
  | cleaning
  | greening
  | operation
  | maintainOrder
  | protectSafety
  deriving Repr, DecidableEq

@[legal_model] def serviceActions : LegalModel (List ServiceAction) :=
  ⟨reading942First, [.repair, .upkeep, .cleaning, .greening, .operation, .maintainOrder, .protectSafety]⟩

@[legal_model] def serviceActionsMapping : LegalModel.EnumerationMapping serviceActions where
  entries := [
    ("维修", [.repair]),
    ("养护", [.upkeep]),
    ("清洁", [.cleaning]),
    ("绿化", [.greening]),
    ("经营管理", [.operation]),
    ("维护物业服务区域内的基本秩序", [.maintainOrder]),
    ("采取合理措施保护", [.protectSafety])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

/-- 共享动作适配：维护类服务统一为“管理”，安全保护为“采取措施”加“保护”。 -/
@[legal_model] def serviceActionAdapter : LegalModel (ServiceAction → List Action) :=
  ⟨reading942First, fun
    | .repair => [.manage]
    | .upkeep => [.manage]
    | .cleaning => [.manage]
    | .greening => [.manage]
    | .operation => [.manage]
    | .maintainOrder => [.manage]
    | .protectSafety => [.takeMeasure, .protect]⟩

/-- 每项服务行为读取对应的证据字段；安全保护读取合并的安全措施判断。 -/
@[legal_model] def serviceActionEvidence (s : ServiceEvidence) : ServiceAction → Fact
  | .repair => s.repair
  | .upkeep => s.upkeep
  | .cleaning => s.cleaning
  | .greening => s.greening
  | .operation => s.commonPropertyOperation
  | .maintainOrder => s.basicOrder
  | .protectSafety => safetyMeasures s

@[legal_model] def serviceActionEvidenceModel : LegalModel (ServiceEvidence → ServiceAction → Fact) :=
  ⟨reading942First, serviceActionEvidence⟩

/-- 第1款明列的两类受保护安全利益。 -/
@[legal_model, legal_non_action]
inductive SafetyInterest where
  | personal
  | property
  deriving Repr, DecidableEq

@[legal_model] def safetyInterests : LegalModel (List SafetyInterest) :=
  ⟨reading942First, [.personal, .property]⟩

@[legal_model] def safetyInterestsMapping : LegalModel.EnumerationMapping safetyInterests where
  entries := [
    ("人身", [.personal]),
    ("财产", [.property])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

@[legal_model] def safetyInterestEvidence (s : ServiceEvidence) : SafetyInterest → Fact
  | .personal => s.personalSafety
  | .property => s.propertySafety

@[legal_model] def safetyInterestEvidenceModel : LegalModel (ServiceEvidence → SafetyInterest → Fact) :=
  ⟨reading942First, safetyInterestEvidence⟩

/-- 安全措施成立恰为人身、财产两项安全措施均成立。 -/
theorem art942_safety (s : ServiceEvidence) :
    safetyMeasures s = .yes ↔
      s.personalSafety = .yes ∧ s.propertySafety = .yes := by
  simp [safetyMeasures, both_yes_iff]

/-- 按明列服务行为逐项合取，与原服务判断完全一致。 -/
theorem art942_service_slice (s : ServiceEvidence) :
    conjoin (serviceActions.expected.map (serviceActionEvidence s)) = serviceCheck s := by
  cases s with
  | mk repair upkeep cleaning greening operation order personal property =>
    cases personal <;> cases property <;> rfl

/-- 按明列安全利益逐项合取，与原安全措施判断完全一致。 -/
theorem art942_safety_slice (s : ServiceEvidence) :
    conjoin (safetyInterests.expected.map (safetyInterestEvidence s)) = safetyMeasures s := by
  cases s with
  | mk repair upkeep cleaning greening operation order personal property =>
    cases personal <;> cases property <;> rfl

/-! ### 第2款：违法行为的制止、报告与协助处理 -/

/-- 违法行为应对的证据：是否在服务区域内、是否属于所涉违法行为，以及三项应对各自的履行。 -/
@[legal_model]
structure ViolationEvidence where
  inServiceArea : Fact
  coveredViolation : Fact
  timelyReasonableStopping : Fact
  reportToCompetentAuthority : Fact
  assistHandling : Fact
  deriving Repr, DecidableEq

/-- 触发条件：服务区域内发生违反有关法律法规的行为（含治安、环保、消防等要求，
不限于这三个例示）。 -/
@[legal_model]
def violationTrigger (v : ViolationEvidence) : Fact :=
  both v.inServiceArea v.coveredViolation

/-- 及时采取合理措施制止的条件义务。 -/
@[legal_model]
def stoppingCheck (v : ViolationEvidence) : DutyCheck :=
  checkWhen (violationTrigger v) v.timelyReasonableStopping

/-- 向有关行政主管部门报告的条件义务。 -/
@[legal_model]
def authorityReportCheck (v : ViolationEvidence) : DutyCheck :=
  checkWhen (violationTrigger v) v.reportToCompetentAuthority

/-- 协助处理的条件义务。 -/
@[legal_model]
def assistanceCheck (v : ViolationEvidence) : DutyCheck :=
  checkWhen (violationTrigger v) v.assistHandling

/-- 三项应对的整体评估。 -/
@[legal_model]
def violationResponse (v : ViolationEvidence) : DutyCheck :=
  checkWhen (violationTrigger v)
    (conjoin [
      v.timelyReasonableStopping,
      v.reportToCompetentAuthority,
      v.assistHandling
    ])

@[legal_model] def violationResponseModel : LegalModel (ViolationEvidence → DutyCheck) :=
  ⟨reading942Second, violationResponse⟩

@[legal_model] def violationTriggerModel : LegalModel (ViolationEvidence → Fact) :=
  ⟨reading942Second, violationTrigger⟩

/-- 第2款明列的三项应对行为。 -/
@[legal_model, legal_action]
inductive ResponseAction where
  | stop
  | report
  | assist
  deriving Repr, DecidableEq

@[legal_model] def responseActions : LegalModel (List ResponseAction) :=
  ⟨reading942Second, [.stop, .report, .assist]⟩

@[legal_model] def responseActionsMapping : LegalModel.EnumerationMapping responseActions where
  entries := [
    ("及时采取合理措施制止", [.stop]),
    ("向有关行政主管部门报告", [.report]),
    ("协助处理", [.assist])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

@[legal_model] def responseActionAdapter : LegalModel (ResponseAction → List Action) :=
  ⟨reading942Second, fun
    | .stop => [.takeMeasure]
    | .report => [.report]
    | .assist => [.assist]⟩

/-- 每项应对行为对应其单独的条件义务评估。 -/
@[legal_model] def responseActionCheck (v : ViolationEvidence) : ResponseAction → DutyCheck
  | .stop => stoppingCheck v
  | .report => authorityReportCheck v
  | .assist => assistanceCheck v

@[legal_model] def responseActionCheckModel : LegalModel (ViolationEvidence → ResponseAction → DutyCheck) :=
  ⟨reading942Second, responseActionCheck⟩

/-- 每项应对行为读取其履行证据。 -/
@[legal_model] def responseActionEvidence (v : ViolationEvidence) : ResponseAction → Fact
  | .stop => v.timelyReasonableStopping
  | .report => v.reportToCompetentAuthority
  | .assist => v.assistHandling

@[legal_model] def responseActionEvidenceModel : LegalModel (ViolationEvidence → ResponseAction → Fact) :=
  ⟨reading942Second, responseActionEvidence⟩

/-- 第2款明列的三个违法领域（开放列举中的例示）。 -/
@[legal_model, legal_non_action]
inductive ViolationDomain where
  | publicSecurity
  | environmentalProtection
  | fireSafety
  deriving Repr, DecidableEq

@[legal_model] def listedViolationDomains : LegalModel (List ViolationDomain) :=
  ⟨reading942Second, [.publicSecurity, .environmentalProtection, .fireSafety]⟩

@[legal_model] def listedViolationDomainsMapping : LegalModel.EnumerationMapping listedViolationDomains where
  entries := [
    ("治安", [.publicSecurity]),
    ("环保", [.environmentalProtection]),
    ("消防", [.fireSafety])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

/-- 对所审查的同一行为，各领域是否实际违反适用法律法规的外部认定；字段不是领域归属认定。
`otherApplicable` 承接第2款“等”字的开放部分。未评估为未查明；
否定结论须外部确认其范围内不存在所涉违法行为。 -/
@[legal_model]
structure ViolationDomainFindings where
  publicSecurity : Fact
  environmentalProtection : Fact
  fireSafety : Fact
  otherApplicable : Fact
  deriving Repr, DecidableEq

/-- 读取每个明列领域的外部法律认定。 -/
@[legal_model] def domainViolationFinding (d : ViolationDomainFindings) : ViolationDomain → Fact
  | .publicSecurity => d.publicSecurity
  | .environmentalProtection => d.environmentalProtection
  | .fireSafety => d.fireSafety

@[legal_model] def domainViolationFindingModel : LegalModel (ViolationDomainFindings → ViolationDomain → Fact) :=
  ⟨reading942Second, domainViolationFinding⟩

/-- 所涉违法行为的存在性三值评估：明列领域加开放的其他领域。任一成立即成立，
即使其他领域未查明；四项均否定才为否定；领域标签本身不提供肯定结论。 -/
@[legal_model] def domainCoveredViolation (d : ViolationDomainFindings) : Fact :=
  let findings := listedViolationDomains.expected.map (domainViolationFinding d) ++
    [d.otherApplicable]
  if Fact.yes ∈ findings then .yes
  else if Fact.unknown ∈ findings then .unknown
  else .no

@[legal_model] def domainCoveredViolationModel : LegalModel (ViolationDomainFindings → Fact) :=
  ⟨reading942Second, domainCoveredViolation⟩

/-- 只把合并的违法认定替换为按领域评估的结果，区域与三项履行认定保持不变；
`v` 原有的合并认定既不是第二个前提，也不覆盖新结果。 -/
@[legal_model] def violationEvidenceForDomains (v : ViolationEvidence)
    (d : ViolationDomainFindings) : ViolationEvidence :=
  { v with coveredViolation := domainCoveredViolation d }

@[legal_model] def violationEvidenceForDomainsModel : LegalModel (ViolationEvidence → ViolationDomainFindings → ViolationEvidence) :=
  ⟨reading942Second, violationEvidenceForDomains⟩

/-- 按领域入口调用原第942条第2款评估。 -/
@[legal_model] def violationResponseForDomains (v : ViolationEvidence)
    (d : ViolationDomainFindings) : DutyCheck :=
  violationResponse (violationEvidenceForDomains v d)

@[legal_model] def violationResponseForDomainsModel : LegalModel (ViolationEvidence → ViolationDomainFindings → DutyCheck) :=
  ⟨reading942Second, violationResponseForDomains⟩

/-! ### 第942条性质定理 -/

/-- 三项应对义务各有不同的履行条件。 -/
theorem art942_individual (v : ViolationEvidence) :
    (stoppingCheck v = .met ↔
      v.inServiceArea = .yes ∧
      v.coveredViolation = .yes ∧
      v.timelyReasonableStopping = .yes) ∧
    (authorityReportCheck v = .met ↔
      v.inServiceArea = .yes ∧
      v.coveredViolation = .yes ∧
      v.reportToCompetentAuthority = .yes) ∧
    (assistanceCheck v = .met ↔
      v.inServiceArea = .yes ∧
      v.coveredViolation = .yes ∧
      v.assistHandling = .yes) := by
  simp [stoppingCheck, authorityReportCheck, assistanceCheck,
    violationTrigger, checkWhen_met_iff, both_yes_iff, and_assoc]

/-- 覆盖第942条两款的代表定理。 -/
theorem art942_rules
    (s : ServiceEvidence) (v : ViolationEvidence) :
    (serviceCheck s = .yes ↔
      s.repair = .yes ∧
      s.upkeep = .yes ∧
      s.cleaning = .yes ∧
      s.greening = .yes ∧
      s.commonPropertyOperation = .yes ∧
      s.basicOrder = .yes ∧
      s.personalSafety = .yes ∧
      s.propertySafety = .yes) ∧
    (violationResponse v = .met ↔
      v.inServiceArea = .yes ∧
      v.coveredViolation = .yes ∧
      v.timelyReasonableStopping = .yes ∧
      v.reportToCompetentAuthority = .yes ∧
      v.assistHandling = .yes) := by
  simp [serviceCheck, violationResponse, violationTrigger,
    conjoin, both_yes_iff, checkWhen_met_iff, and_assoc]

/-- 不存在所涉违法行为时，不得报告为已肯定履行。 -/
theorem art942_response_boundary (v : ViolationEvidence) :
    violationResponse { v with inServiceArea := .no } =
      .notTriggered ∧
    violationResponse { v with coveredViolation := .no } =
      .notTriggered := by
  cases v.inServiceArea <;> simp [violationResponse, violationTrigger, both, checkWhen]

/-- 按明列应对行为计算，与原整体评估及三项单独评估一致。 -/
theorem art942_response_slice (v : ViolationEvidence) :
    checkWhen (violationTrigger v)
      (conjoin (responseActions.expected.map (responseActionEvidence v))) =
      violationResponse v ∧
    responseActions.expected.map (responseActionCheck v) =
      [stoppingCheck v, authorityReportCheck v, assistanceCheck v] := by
  constructor <;> rfl

/-- 按领域的桥接保留原应对条件，只是改用新的违法认定。 -/
theorem art942_domain_response_iff (v : ViolationEvidence) (d : ViolationDomainFindings) :
    violationResponseForDomains v d = .met ↔
      v.inServiceArea = .yes ∧
      domainCoveredViolation d = .yes ∧
      v.timelyReasonableStopping = .yes ∧
      v.reportToCompetentAuthority = .yes ∧
      v.assistHandling = .yes := by
  simp [violationResponseForDomains, violationEvidenceForDomains,
    violationResponse, violationTrigger, conjoin, both_yes_iff,
    checkWhen_met_iff, and_assoc]

/-- 合并认定相同时，每种应对结果都保持不变，不限于“已履行”。 -/
theorem art942_domain_response_preserved (v : ViolationEvidence)
    (d : ViolationDomainFindings) (h : domainCoveredViolation d = v.coveredViolation) :
    violationResponseForDomains v d = violationResponse v := by
  simp [violationResponseForDomains, violationEvidenceForDomains,
    violationResponse, violationTrigger, h]

/-- 每个原输入仍可表示。该存在性见证只是对开放剩余项的逻辑检验，不是对任何领域的实际认定。 -/
theorem art942_domain_legacy_coverage (v : ViolationEvidence) :
    ∃ d : ViolationDomainFindings,
      domainCoveredViolation d = v.coveredViolation ∧
      violationResponseForDomains v d = violationResponse v := by
  have h : ∀ f : Fact, domainCoveredViolation ⟨.no, .no, .no, f⟩ = f := by
    intro f
    cases f <;> decide
  exact ⟨⟨.no, .no, .no, v.coveredViolation⟩, h v.coveredViolation,
    art942_domain_response_preserved v _ (h v.coveredViolation)⟩

/-- 第942条代表命题绑定到第1款解释。 -/
@[legal_model] def art942RuleStatementModel : LegalModel Prop where
  reading := reading942First
  expected := ∀ (s : ServiceEvidence) (v : ViolationEvidence),
    (serviceCheck s = .yes ↔
      s.repair = .yes ∧
      s.upkeep = .yes ∧
      s.cleaning = .yes ∧
      s.greening = .yes ∧
      s.commonPropertyOperation = .yes ∧
      s.basicOrder = .yes ∧
      s.personalSafety = .yes ∧
      s.propertySafety = .yes) ∧
    (violationResponse v = .met ↔
      v.inServiceArea = .yes ∧
      v.coveredViolation = .yes ∧
      v.timelyReasonableStopping = .yes ∧
      v.reportToCompetentAuthority = .yes ∧
      v.assistHandling = .yes)

theorem art942_bound_rule_statement : art942RuleStatementModel.expected :=
  art942_rules

/-! ### 第942条回归 -/

@[legal_auxiliary "Synthetic all-affirmative regression fixture, not a legal rule."]
def completeService : ServiceEvidence :=
  ⟨.yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes⟩

@[legal_auxiliary "Synthetic all-affirmative regression fixture, not a legal rule."]
def completeResponse : ViolationEvidence :=
  ⟨.yes, .yes, .yes, .yes, .yes⟩

/-- 第1款单变量回归：任一服务或安全项否定、未查明时的结果。 -/
theorem art942_service_cases :
    serviceCheck completeService = .yes ∧
    serviceCheck
      { completeService with repair := .no } = .no ∧
    serviceCheck
      { completeService with personalSafety := .no } = .no ∧
    safetyMeasures
      { completeService with propertySafety := .no } = .no ∧
    safetyMeasures
      { completeService with personalSafety := .unknown } = .unknown ∧
    serviceCheck
      { completeService with basicOrder := .unknown } = .unknown := by
  decide

/-- 第2款单变量回归：单项应对缺失、未触发与待定，以及三项义务的相互独立。 -/
theorem art942_response_cases :
    violationResponse completeResponse = .met ∧
    violationResponse
      { completeResponse with timelyReasonableStopping := .no } =
        .unmet ∧
    violationResponse
      { completeResponse with reportToCompetentAuthority := .no } =
        .unmet ∧
    violationResponse
      { completeResponse with assistHandling := .no } =
        .unmet ∧
    authorityReportCheck
      { completeResponse with timelyReasonableStopping := .no } =
        .met ∧
    stoppingCheck
      { completeResponse with reportToCompetentAuthority := .no } =
        .met ∧
    violationResponse
      { completeResponse with inServiceArea := .no } =
        .notTriggered ∧
    violationResponse
      { completeResponse with coveredViolation := .no } =
        .notTriggered ∧
    violationResponse
      { completeResponse with coveredViolation := .unknown } =
        .undetermined ∧
    violationResponse
      { completeResponse with assistHandling := .unknown } =
        .undetermined := by
  decide

/-- 每个类型化领域选取它自己的外部认定，而不是仅凭标签。 -/
theorem art942_domain_selection_cases :
    domainViolationFinding ⟨.no, .yes, .unknown, .no⟩ .publicSecurity = .no ∧
    domainViolationFinding ⟨.no, .yes, .unknown, .no⟩ .environmentalProtection = .yes ∧
    domainViolationFinding ⟨.no, .yes, .unknown, .no⟩ .fireSafety = .unknown := by
  decide

/-- 单项认定对照传到原应对评估；其他领域违法、未查明认定、区域与各项独立义务均保持可见。 -/
theorem art942_domain_response_cases :
    violationResponseForDomains completeResponse ⟨.no, .no, .no, .no⟩ = .notTriggered ∧
    violationResponseForDomains completeResponse ⟨.yes, .no, .no, .no⟩ = .met ∧
    violationResponseForDomains completeResponse ⟨.no, .yes, .no, .no⟩ = .met ∧
    violationResponseForDomains completeResponse ⟨.no, .no, .yes, .no⟩ = .met ∧
    violationResponseForDomains completeResponse ⟨.no, .no, .no, .yes⟩ = .met ∧
    violationResponseForDomains completeResponse ⟨.unknown, .no, .no, .no⟩ = .undetermined ∧
    violationResponseForDomains completeResponse ⟨.no, .unknown, .no, .no⟩ = .undetermined ∧
    violationResponseForDomains completeResponse ⟨.no, .no, .unknown, .no⟩ = .undetermined ∧
    violationResponseForDomains completeResponse ⟨.no, .no, .no, .unknown⟩ = .undetermined ∧
    violationResponseForDomains completeResponse ⟨.yes, .unknown, .no, .no⟩ = .met ∧
    violationResponseForDomains completeResponse ⟨.unknown, .unknown, .unknown, .yes⟩ = .met ∧
    violationResponseForDomains { completeResponse with coveredViolation := .no }
      ⟨.no, .no, .no, .yes⟩ = .met ∧
    violationResponseForDomains { completeResponse with inServiceArea := .no }
      ⟨.no, .no, .no, .yes⟩ = .notTriggered ∧
    violationResponseForDomains { completeResponse with inServiceArea := .unknown }
      ⟨.no, .no, .no, .yes⟩ = .undetermined ∧
    violationResponseForDomains { completeResponse with timelyReasonableStopping := .no }
      ⟨.no, .no, .no, .yes⟩ = .unmet ∧
    violationResponseForDomains { completeResponse with reportToCompetentAuthority := .no }
      ⟨.no, .no, .no, .yes⟩ = .unmet ∧
    violationResponseForDomains { completeResponse with assistHandling := .no }
      ⟨.no, .no, .no, .yes⟩ = .unmet ∧
    violationResponseForDomains { completeResponse with assistHandling := .unknown }
      ⟨.no, .no, .no, .yes⟩ = .undetermined := by
  decide

/-! ## S3 — 第943条 -/

/-- 民法典第943条：定期公开与报告的信息及渠道。 -/
@[legal_source] def source943 : SourceText :=
  ⟨⟨.registered "cn_03_001", "2020-05-28", .ordinary 943, "1"⟩,
   "物业服务人应当定期将服务的事项、负责人员、质量要求、收费项目、收费标准、履行情况，以及维修资金使用情况、业主共有部分的经营与收益情况等以合理方式向业主公开并向业主大会、业主委员会报告。"⟩

/-- 民法典第285条第1款：业主监督及及时答复询问，作为第943条的背景支持依据。 -/
@[legal_source] def source285First : SourceText :=
  ⟨⟨.registered "cn_03_001", "2020-05-28", .ordinary 285, "1"⟩,
   "物业服务企业或者其他管理人根据业主的委托，依照本法第三编有关物业服务合同的规定管理建筑区划内的建筑物及其附属设施，接受业主的监督，并及时答复业主对物业服务情况提出的询问。"⟩

/-- 第943条解释：向业主定期合理公开，与向业主大会、业主委员会报告是不同渠道，
信息为明列项加其他应公开信息；不设固定报告周期、自动替代对象、扣费或赔偿结论。 -/
def reading943 : Reading SourceText where
  source := source943
  methods := [.literal, .systematic]
  conclusion := "Periodic reasonable disclosure to owners and reporting to the two owners organizations are distinct channels with the listed information and other applicable information."
  scopeNote := "Article 943; no fixed reporting interval, automatic substitute recipient, fee withholding or damages conclusion."
  supporting := [⟨source285First, .relatedProvision,
    "Owner supervision and timely replies provide context; this model does not decide the separate reply duty under Article 285."⟩]
  assumptions := ["The combined operation and revenue phrase is split into two evidence fields; the list remains open.", "Reporting periodicity and recipient applicability are externally assessed; the same channel cannot substitute for another."]
  externalFacts := ["Actual information, access, periodicity, method, recipient obligations and possible alternatives where organizations do not exist."]

/-! ### 应公开与报告的信息 -/

/-- 法定信息类别是开放的，`otherApplicableInformation` 承接“等”字的剩余类别。
每个字段记录经所审查渠道实际提供的信息是否充分。 -/
@[legal_model]
structure InformationEvidence where
  serviceItems : Fact
  responsiblePersonnel : Fact
  qualityRequirements : Fact
  feeItems : Fact
  feeStandards : Fact
  performance : Fact
  maintenanceFundUse : Fact
  commonPropertyOperation : Fact
  commonPropertyRevenue : Fact
  otherApplicableInformation : Fact
  deriving Repr, DecidableEq

/-- 全部信息项（含开放剩余项）的合取。 -/
@[legal_model]
def informationComplete (i : InformationEvidence) : Fact :=
  conjoin [
    i.serviceItems,
    i.responsiblePersonnel,
    i.qualityRequirements,
    i.feeItems,
    i.feeStandards,
    i.performance,
    i.maintenanceFundUse,
    i.commonPropertyOperation,
    i.commonPropertyRevenue,
    i.otherApplicableInformation
  ]

/-- 第943条明列的信息项；“经营与收益情况”拆为两项。 -/
@[legal_model, legal_non_action]
inductive InformationItem where
  | serviceItems
  | responsiblePersonnel
  | qualityRequirements
  | feeItems
  | feeStandards
  | performance
  | maintenanceFundUse
  | commonPropertyOperation
  | commonPropertyRevenue
  deriving Repr, DecidableEq

@[legal_model] def listedInformation : LegalModel (List InformationItem) :=
  ⟨reading943, [.serviceItems, .responsiblePersonnel, .qualityRequirements, .feeItems, .feeStandards, .performance, .maintenanceFundUse, .commonPropertyOperation, .commonPropertyRevenue]⟩

@[legal_model] def listedInformationMapping : LegalModel.EnumerationMapping listedInformation where
  entries := [
    ("服务的事项", [.serviceItems]),
    ("负责人员", [.responsiblePersonnel]),
    ("质量要求", [.qualityRequirements]),
    ("收费项目", [.feeItems]),
    ("收费标准", [.feeStandards]),
    ("履行情况", [.performance]),
    ("维修资金使用情况", [.maintenanceFundUse]),
    ("业主共有部分的经营与收益情况", [.commonPropertyOperation, .commonPropertyRevenue])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

/-- 每个明列信息项读取对应证据字段。 -/
@[legal_model] def informationItemEvidence (i : InformationEvidence) : InformationItem → Fact
  | .serviceItems => i.serviceItems
  | .responsiblePersonnel => i.responsiblePersonnel
  | .qualityRequirements => i.qualityRequirements
  | .feeItems => i.feeItems
  | .feeStandards => i.feeStandards
  | .performance => i.performance
  | .maintenanceFundUse => i.maintenanceFundUse
  | .commonPropertyOperation => i.commonPropertyOperation
  | .commonPropertyRevenue => i.commonPropertyRevenue

@[legal_model] def informationItemEvidenceModel : LegalModel (InformationEvidence → InformationItem → Fact) :=
  ⟨reading943, informationItemEvidence⟩

@[legal_model] def informationCompletenessModel : LegalModel (InformationEvidence → Fact) :=
  ⟨reading943, informationComplete⟩

/-! ### 公开与报告渠道 -/

/-- 向业主公开的证据：是否定期、方式是否合理、所提供的信息。 -/
@[legal_model]
structure DisclosureEvidence where
  periodic : Fact
  reasonableMethod : Fact
  information : InformationEvidence
  deriving Repr, DecidableEq

/-- 向某一业主组织报告的证据：该组织是否须接收报告（外部认定）、是否定期、所提供的信息。 -/
@[legal_model]
structure OrganizationReportEvidence where
  recipientRequired : Fact
  periodic : Fact
  information : InformationEvidence
  deriving Repr, DecidableEq

/-- 向业主公开，而不是向业主组织报告。 -/
@[legal_model]
def ownerDisclosure (d : DisclosureEvidence) : Fact :=
  both d.periodic
    (both d.reasonableMethod (informationComplete d.information))

/-- `recipientRequired` 是针对特定组织的外部法律认定；组织不存在本身不构成否定认定。
此处不创设自动替代的接收对象或豁免。 -/
@[legal_model]
def organizationReport (r : OrganizationReportEvidence) : DutyCheck :=
  checkWhen r.recipientRequired
    (both r.periodic (informationComplete r.information))

/-- 第943条的三个接收渠道。 -/
@[legal_model, legal_non_action]
inductive DisclosureChannel where
  | owners
  | assembly
  | committee
  deriving Repr, DecidableEq

@[legal_model] def disclosureChannels : LegalModel (List DisclosureChannel) :=
  ⟨reading943, [.owners, .assembly, .committee]⟩

@[legal_model] def disclosureChannelsMapping : LegalModel.EnumerationMapping disclosureChannels where
  entries := [
    ("业主", [.owners]),
    ("业主大会", [.assembly]),
    ("业主委员会", [.committee])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

/-- 第943条的两种行为：公开与报告。 -/
@[legal_model, legal_action]
inductive DisclosureAction where
  | publish
  | report
  deriving Repr, DecidableEq

@[legal_model] def disclosureActions : LegalModel (List DisclosureAction) :=
  ⟨reading943, [.publish, .report]⟩

@[legal_model] def disclosureActionsMapping : LegalModel.EnumerationMapping disclosureActions where
  entries := [
    ("公开", [.publish]),
    ("报告", [.report])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

@[legal_model] def disclosureActionAdapter : LegalModel (DisclosureAction → List Action) :=
  ⟨reading943, fun
    | .publish => [.publish]
    | .report => [.report]⟩

/-- 渠道与行为的对应：向业主公开，向业主大会、业主委员会报告。 -/
@[legal_model] def channelAction : DisclosureChannel → DisclosureAction
  | .owners => .publish
  | .assembly => .report
  | .committee => .report

@[legal_model] def channelActionModel : LegalModel (DisclosureChannel → DisclosureAction) :=
  ⟨reading943, channelAction⟩

@[legal_model] def ownerDisclosureModel : LegalModel (DisclosureEvidence → Fact) :=
  ⟨reading943, ownerDisclosure⟩

@[legal_model] def organizationReportModel : LegalModel (OrganizationReportEvidence → DutyCheck) :=
  ⟨reading943, organizationReport⟩

/-- 按渠道分别评估：业主公开恒为触发，两个业主组织各用自己的证据记录。 -/
@[legal_model] def disclosureChannelCheck (d : DisclosureEvidence)
    (assembly committee : OrganizationReportEvidence) : DisclosureChannel → DutyCheck
  | .owners => checkWhen .yes (ownerDisclosure d)
  | .assembly => organizationReport assembly
  | .committee => organizationReport committee

@[legal_model] def disclosureChannelCheckModel : LegalModel (DisclosureEvidence → OrganizationReportEvidence → OrganizationReportEvidence → DisclosureChannel → DutyCheck) :=
  ⟨reading943, disclosureChannelCheck⟩

/-! ### 第943条性质定理 -/

/-- 信息完整恰为全部信息项（含开放剩余项）均成立。 -/
theorem art943_information (i : InformationEvidence) :
    informationComplete i = .yes ↔
      i.serviceItems = .yes ∧
      i.responsiblePersonnel = .yes ∧
      i.qualityRequirements = .yes ∧
      i.feeItems = .yes ∧
      i.feeStandards = .yes ∧
      i.performance = .yes ∧
      i.maintenanceFundUse = .yes ∧
      i.commonPropertyOperation = .yes ∧
      i.commonPropertyRevenue = .yes ∧
      i.otherApplicableInformation = .yes := by
  simp [informationComplete, conjoin, both_yes_iff]

/-- 业主大会与业主委员会分别使用各自的证据记录评估。 -/
theorem art943_rules
    (d : DisclosureEvidence)
    (assembly committee : OrganizationReportEvidence) :
    (ownerDisclosure d = .yes ↔
      d.periodic = .yes ∧
      d.reasonableMethod = .yes ∧
      informationComplete d.information = .yes) ∧
    (organizationReport assembly = .met ↔
      assembly.recipientRequired = .yes ∧
      assembly.periodic = .yes ∧
      informationComplete assembly.information = .yes) ∧
    (organizationReport committee = .met ↔
      committee.recipientRequired = .yes ∧
      committee.periodic = .yes ∧
      informationComplete committee.information = .yes) := by
  simp [ownerDisclosure, organizationReport, checkWhen_met_iff,
    both_yes_iff]

/-- 接收义务未查明时不能算作已完成报告。 -/
theorem art943_recipient_boundary
    (r : OrganizationReportEvidence) :
    organizationReport { r with recipientRequired := .unknown } =
      .undetermined ∧
    organizationReport { r with recipientRequired := .no } =
      .notTriggered := by
  constructor <;> rfl

/-- 按明列信息项加剩余项计算，与原完整性判断一致。 -/
theorem art943_information_slice (i : InformationEvidence) :
    conjoin (listedInformation.expected.map (informationItemEvidence i) ++
      [i.otherApplicableInformation]) = informationComplete i := by
  rfl

/-- 按明列渠道计算的行为与评估，与原各渠道判断一致。 -/
theorem art943_channel_slice (d : DisclosureEvidence)
    (assembly committee : OrganizationReportEvidence) :
    disclosureChannels.expected.map channelAction = [.publish, .report, .report] ∧
    disclosureChannels.expected.map (disclosureChannelCheck d assembly committee) =
      [checkWhen .yes (ownerDisclosure d), organizationReport assembly,
        organizationReport committee] := by
  constructor <;> rfl

/-- 第943条代表命题绑定到本条解释。 -/
@[legal_model] def art943RuleStatementModel : LegalModel Prop where
  reading := reading943
  expected := ∀ (d : DisclosureEvidence)
    (assembly committee : OrganizationReportEvidence),
    (ownerDisclosure d = .yes ↔
      d.periodic = .yes ∧
      d.reasonableMethod = .yes ∧
      informationComplete d.information = .yes) ∧
    (organizationReport assembly = .met ↔
      assembly.recipientRequired = .yes ∧
      assembly.periodic = .yes ∧
      informationComplete assembly.information = .yes) ∧
    (organizationReport committee = .met ↔
      committee.recipientRequired = .yes ∧
      committee.periodic = .yes ∧
      informationComplete committee.information = .yes)

theorem art943_bound_rule_statement : art943RuleStatementModel.expected :=
  art943_rules

/-! ### 第943条回归 -/

@[legal_auxiliary "Synthetic all-affirmative regression fixture, not a legal rule."]
def completeInformation : InformationEvidence :=
  ⟨.yes, .yes, .yes, .yes, .yes,
   .yes, .yes, .yes, .yes, .yes⟩

@[legal_auxiliary "Synthetic all-affirmative regression fixture, not a legal rule."]
def completeDisclosure : DisclosureEvidence :=
  ⟨.yes, .yes, completeInformation⟩

@[legal_auxiliary "Synthetic all-affirmative regression fixture, not a legal rule."]
def completeOrganizationReport : OrganizationReportEvidence :=
  ⟨.yes, .yes, completeInformation⟩

/-- 信息项单变量回归：任一项否定或未查明时的结果。 -/
theorem art943_information_cases :
    informationComplete completeInformation = .yes ∧
    informationComplete
      { completeInformation with feeItems := .no } = .no ∧
    informationComplete
      { completeInformation with feeStandards := .no } = .no ∧
    informationComplete
      { completeInformation with commonPropertyRevenue := .no } = .no ∧
    informationComplete
      { completeInformation with maintenanceFundUse := .unknown } =
        .unknown ∧
    informationComplete
      { completeInformation with otherApplicableInformation := .unknown } =
        .unknown := by
  decide

/-- 渠道单变量回归：公开方式、报告周期、信息缺失与接收义务。 -/
theorem art943_channel_cases :
    ownerDisclosure completeDisclosure = .yes ∧
    ownerDisclosure
      { completeDisclosure with periodic := .no } = .no ∧
    ownerDisclosure
      { completeDisclosure with reasonableMethod := .no } = .no ∧
    ownerDisclosure
      { completeDisclosure with reasonableMethod := .unknown } = .unknown ∧
    organizationReport completeOrganizationReport = .met ∧
    organizationReport
      { completeOrganizationReport with periodic := .no } = .unmet ∧
    organizationReport
      { completeOrganizationReport with periodic := .unknown } =
        .undetermined ∧
    organizationReport
      { completeOrganizationReport with information :=
        { completeInformation with commonPropertyRevenue := .no } } =
        .unmet ∧
    organizationReport
      { completeOrganizationReport with recipientRequired := .unknown } =
        .undetermined ∧
    organizationReport
      { completeOrganizationReport with recipientRequired := .no } =
        .notTriggered := by
  decide

/-- 向业主公开、向业主大会报告，均不能替代向业主委员会报告。 -/
theorem art943_independent_channel_case :
    disclosureChannelCheck completeDisclosure completeOrganizationReport
      { completeOrganizationReport with periodic := .no } .owners = .met ∧
    disclosureChannelCheck completeDisclosure completeOrganizationReport
      { completeOrganizationReport with periodic := .no } .assembly = .met ∧
    disclosureChannelCheck completeDisclosure completeOrganizationReport
      { completeOrganizationReport with periodic := .no } .committee = .unmet ∧
    disclosureChannelCheck completeDisclosure completeOrganizationReport
      { completeOrganizationReport with periodic := .unknown } .committee = .undetermined := by
  decide

/-! ## 第941至943条逐条原文—规则机器核验（NormVerify）

以原有五款解释为准。分句映射保留主体、范围、条件与连接词，简写仅在对应字段按指定措辞核对。
“等”保留开放列举的含义，不把未列名事项推定为不适用。 -/

open CnLaw.LegalModel

/-- 各款中须分别核对的规范片段。动作、受托人、信息和渠道仍由上文各自的类型表达。 -/
@[legal_model, legal_non_action] inductive PropertyServiceClause where
  | partialDelegation | responsibilityToOwners
  | entireTransferBar | splitTransferBar
  | termsAndUse | commonAreaCare | basicOrder | reasonableSafety
  | violationInArea | timelyIntervention | authorityReport | assistance
  | periodicServiceDetails | fundUse | commonOperationAndRevenue
  | disclosureToOwners | reportToOrganizations
  deriving DecidableEq, Repr

@[legal_model] def partialDelegationClauses : LegalModel (List PropertyServiceClause) :=
  ⟨reading941First, [.partialDelegation, .responsibilityToOwners]⟩

@[legal_model] def partialDelegationMapping : EnumerationMapping partialDelegationClauses :=
  partialDelegationClauses.mapAtoms
    [("物业服务人将物业服务区域内的部分专项服务事项委托给专业性服务组织或者其他第三人的", .partialDelegation),
     ("应当就该部分专项服务事项向业主负责", .responsibilityToOwners)]

@[norm_projection] def partialDelegationProjection : EnumerationProjection partialDelegationClauses :=
  let condition := "将部分专项服务事项委托给专业性服务组织或者其他第三人"
  partialDelegationMapping.statement .duty "物业服务人"
    (prerequisites := [condition])
    (territorialScope := some "物业服务区域内的部分专项服务事项")
    (decode := fun text => do
      let recipients ← delegationRecipientsMapping.decodeStrippedSplit "或者"
        (dropPre := "将部分专项服务事项委托给") (text := condition)
      guard (decide (recipients.Perm delegationRecipients.expected))
      let transfer ← partialDelegationMapping.decodeStripped "将" "" "物业服务人将物业服务区域内的" "的" condition
      let duty ← partialDelegationMapping.decodeExact
        "就委托的专项服务事项向业主负责" "应当就该部分专项服务事项向业主负责" text
      return transfer ++ duty)
    (variants := [(fun s => s.replace "向业主" "向受托人", none)])
    (wrongActors := ["专业性服务组织", "其他第三人"])

@[legal_model] def totalDelegationClauses : LegalModel (List PropertyServiceClause) :=
  ⟨reading941Second, [.entireTransferBar, .splitTransferBar]⟩

@[legal_model] def totalDelegationMapping : EnumerationMapping totalDelegationClauses :=
  totalDelegationClauses.mapAtoms
    [("物业服务人不得将其应当提供的全部物业服务转委托给第三人", .entireTransferBar),
     ("或者将全部物业服务支解后分别转委托给第三人", .splitTransferBar)]

/-- 结构化记录第一项省略“其应当提供的”。只在该物业服务人、完整引文和下列两项同时相符时核验。 -/
@[norm_projection] def totalDelegationProjection : EnumerationProjection totalDelegationClauses :=
  totalDelegationMapping.statement .prohibition "物业服务人"
    (decode := fun text => do
      let [whole, split] := text.splitOn "，" | none
      let first ← totalDelegationMapping.decodeExact
        "不得将全部物业服务转委托给第三人" "物业服务人不得将其应当提供的全部物业服务转委托给第三人" whole
      let second ← totalDelegationMapping.decode split
      guard (second == [.splitTransferBar])
      return first ++ second)
    (variants := [(fun s => s.replace "不得" "可以", none),
                  (fun s => s.replace "或者" "并且", none),
                  (fun s => s.replace "支解后分别" "", none)])
    (wrongActors := ["业主"])

@[legal_model] def commonAreaClauses : LegalModel (List PropertyServiceClause) :=
  ⟨reading942First, [.termsAndUse, .commonAreaCare, .basicOrder, .reasonableSafety]⟩

@[legal_model] def commonAreaMapping : EnumerationMapping commonAreaClauses :=
  commonAreaClauses.mapAtoms
    [("物业服务人应当按照约定和物业的使用性质", .termsAndUse),
     ("妥善维修、养护、清洁、绿化和经营管理物业服务区域内的业主共有部分", .commonAreaCare),
     ("维护物业服务区域内的基本秩序", .basicOrder),
     ("采取合理措施保护业主的人身、财产安全", .reasonableSafety)]

@[norm_projection] def commonAreaProjection : EnumerationProjection commonAreaClauses :=
  let condition := "按照约定和物业的使用性质"
  commonAreaMapping.statement .duty "物业服务人"
    (prerequisites := [condition]) (territorialScope := some "物业服务区域内")
    (decode := fun text => do
      let [care, order, safety] := text.splitOn "，" | none
      let basis ← commonAreaMapping.decodeWrapped "物业服务人应当" "" condition
      let maintenance ← commonAreaMapping.decodeStripped "" "业主共有部分" "" "物业服务区域内的业主共有部分" care
      let publicOrder ← commonAreaMapping.decodeExact "维护基本秩序" "维护物业服务区域内的基本秩序" order
      let measures ← commonAreaMapping.decodeStripped "采取合理措施保护业主" "" "采取合理措施保护业主的" "" safety
      return basis ++ maintenance ++ publicOrder ++ measures)
    (variants := [(fun s => s.replace "、绿化" "", none),
                  (fun s => s.replace "合理措施" "", none),
                  (fun s => s.replace "、财产" "", none)])
    (wrongActors := ["业主委员会"])

@[legal_model] def responseClauses : LegalModel (List PropertyServiceClause) :=
  ⟨reading942Second, [.violationInArea, .timelyIntervention, .authorityReport, .assistance]⟩

@[legal_model] def responseMapping : EnumerationMapping responseClauses :=
  responseClauses.mapAtoms
    [("对物业服务区域内违反有关治安、环保、消防等法律法规的行为", .violationInArea),
     ("物业服务人应当及时采取合理措施制止", .timelyIntervention),
     ("向有关行政主管部门报告", .authorityReport),
     ("并协助处理", .assistance)]

@[norm_projection] def responseProjection : EnumerationProjection responseClauses :=
  let trigger := "物业服务区域内存在违反有关治安、环保、消防等法律法规的行为"
  responseMapping.statement .duty "物业服务人"
    (prerequisites := [trigger]) (territorialScope := some "物业服务区域内")
    (proceduralTiming := some "及时")
    (decode := fun text => do
      let [stop, followUp] := text.splitOn "、" | none
      let [report, assist] := followUp.splitOn "并" | none
      let condition ← responseMapping.decodeStripped "物业服务区域内存在" "" "对物业服务区域内" "" trigger
      let intervention ← responseMapping.decodeWrapped "物业服务人应当" "" stop
      let notify ← responseMapping.decode report
      let help ← responseMapping.decodeWrapped "并" "" assist
      guard (notify == [.authorityReport])
      return condition ++ intervention ++ notify ++ help)
    (variants := [(fun s => s.replace "及时" "", none),
                  (fun s => s.replace "有关行政主管部门" "业主大会", none),
                  (fun s => s.replace "并协助处理" "", none)])
    (wrongActors := ["有关行政主管部门"])

@[legal_model] def disclosureClauses : LegalModel (List PropertyServiceClause) :=
  ⟨reading943, [.periodicServiceDetails, .fundUse, .commonOperationAndRevenue,
                .disclosureToOwners, .reportToOrganizations]⟩

@[legal_model] def disclosureMapping : EnumerationMapping disclosureClauses :=
  disclosureClauses.mapAtoms
    [("物业服务人应当定期将服务的事项、负责人员、质量要求、收费项目、收费标准、履行情况", .periodicServiceDetails),
     ("以及维修资金使用情况", .fundUse),
     ("业主共有部分的经营与收益情况等", .commonOperationAndRevenue),
     ("以合理方式向业主公开", .disclosureToOwners),
     ("并向业主大会、业主委员会报告", .reportToOrganizations)]

@[norm_projection] def disclosureProjection : EnumerationProjection disclosureClauses :=
  disclosureMapping.statement .duty "物业服务人"
    (proceduralTiming := some "定期")
    (decode := fun text => do
      let [details, channels] := text.splitOn "以合理方式" | none
      let [service, funds] := details.splitOn "、维修资金" | none
      let [use, revenue] := funds.splitOn "、" | none
      let [owners, organizations] := channels.splitOn "并" | none
      let regular ← disclosureMapping.decodeStripped "定期将服务事项" "" "物业服务人应当定期将服务的事项" "" service
      let maintenance ← disclosureMapping.decodeWrapped "以及维修资金" "" use
      let common ← disclosureMapping.decode revenue
      let publish ← disclosureMapping.decodeWrapped "以合理方式" "" owners
      let report ← disclosureMapping.decodeWrapped "并" "" organizations
      guard (common == [.commonOperationAndRevenue])
      return regular ++ maintenance ++ common ++ publish ++ report)
    (variants := [(fun s => s.replace "等以合理方式" "以合理方式", none),
                  (fun s => s.replace "公开并向" "公开或者向", none),
                  (fun s => s.replace "、业主委员会" "", none)])
    (wrongActors := ["业主委员会"])

/-- 核验原信息模型的九项明列字段。经营和收益在原文共用一个词组，缺一不算完整。 -/
@[norm_projection] def listedInformationProjection : EnumerationProjection listedInformation :=
  listedInformationMapping.statement .duty "物业服务人"
    (proceduralTiming := some "定期")
    (decode := fun text => do
      let tail ← text.dropPrefix? "定期将"
      let details ← tail.toString.dropSuffix? "等以合理方式向业主公开并向业主大会、业主委员会报告"
      let first :: rest := details.toString.splitOn "、" | none
      let service ← listedInformationMapping.decodeExact "服务事项" "服务的事项" first
      let other ← rest.mapM listedInformationMapping.decode
      return service ++ other.flatten)
    (variants := [(fun s => s.replace "、收费标准" "", some false),
                  (fun s => s.replace "、业主共有部分的经营与收益情况" "", some false),
                  (fun s => s.replace "经营与收益" "经营", none)])

end CnLaw.Semantics.PropertyDelegation
