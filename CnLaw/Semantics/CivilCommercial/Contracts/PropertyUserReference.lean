import Std
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.LegalModel.Attributes

/-!
# PropertyUserReference

《最高人民法院关于审理物业服务纠纷案件适用法律若干问题的解释》
第4条，2020-12-23修正，2021-01-01施行。

Source:
https://www.court.gov.cn/zixun/xiangqing/282621.html

Corpus: corpus/property_service_interp.md

S1: distinguish owners, tenants, borrowers, other property users
    and persons outside the user category.

S2: distinguish violation, causal connection, eligibility for
    reference and the court's actual decision.

Neither debt transfer nor joint liability follows automatically
from eligibility or actual reference under Article 4.
-/

namespace CnLaw.Semantics.PropertyUserReference

/-- Established, disproved and unresolved facts. -/
@[legal_auxiliary "Generic three-valued evidence carrier; it does not identify a statutory class or decide a legal issue."]
inductive Fact where
  | yes
  | no
  | unknown
  deriving DecidableEq, Repr

/-- A confirmed negative defeats a conjunction. -/
@[legal_auxiliary "Generic conjunction of established, disproved and unresolved facts; no particular legal condition is selected here."]
def both : Fact → Fact → Fact
  | .no, _ => .no
  | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

/-- A confirmed positive establishes a disjunction. -/
@[legal_auxiliary "Generic disjunction of established, disproved and unresolved facts; no particular legal condition is selected here."]
def either : Fact → Fact → Fact
  | .yes, _ => .yes
  | _, .yes => .yes
  | .no, .no => .no
  | _, _ => .unknown

@[legal_auxiliary "Truth-table lemma for generic three-valued conjunction."]
private theorem both_yes_iff (a b : Fact) :
    both a b = .yes ↔
      a = .yes ∧ b = .yes := by
  cases a <;> cases b <;> simp [both]

@[legal_auxiliary "Truth-table lemma for generic three-valued conjunction."]
private theorem both_no_iff (a b : Fact) :
    both a b = .no ↔
      a = .no ∨ b = .no := by
  cases a <;> cases b <;> simp [both]

@[legal_auxiliary "Truth-table lemma for generic three-valued disjunction."]
private theorem either_yes_iff (a b : Fact) :
    either a b = .yes ↔
      a = .yes ∨ b = .yes := by
  cases a <;> cases b <;> simp [either]

@[legal_auxiliary "Truth-table lemma for generic three-valued disjunction."]
private theorem either_no_iff (a b : Fact) :
    either a b = .no ↔
      a = .no ∧ b = .no := by
  cases a <;> cases b <;> simp [either]

@[legal_auxiliary "Exhaustiveness lemma for generic three-valued evidence."]
private theorem fact_unknown_iff (f : Fact) :
    f = .unknown ↔
      ¬ (f = .yes) ∧ ¬ (f = .no) := by
  cases f <;> simp

/-! ## S1: identity and scope -/

/-- Role relative to the property and conduct in dispute.
An owner of another property is not thereby an owner here. -/
@[legal_model, legal_non_action]
inductive Role where
  | owner
  | tenant
  | borrower
  | otherUser
  | nonUser
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "Outside the statutory user list; a different liability route remains possible."] Role.nonUser
attribute [legal_auxiliary "Unresolved identity evidence, not a statutory user category."] Role.unknown

/-- This gate concerns Article 4 reference only.
A negative result does not exclude direct owner rules,
tort liability or another independent legal route. -/
@[legal_model]
def roleGate : Role → Fact
  | .tenant => .yes
  | .borrower => .yes
  | .otherUser => .yes
  | .owner => .no
  | .nonUser => .no
  | .unknown => .unknown

theorem user_role_iff (r : Role) :
    roleGate r = .yes ↔
      r = .tenant ∨
      r = .borrower ∨
      r = .otherUser := by
  cases r <;> simp [roleGate]

theorem excluded_role_iff (r : Role) :
    roleGate r = .no ↔
      r = .owner ∨ r = .nonUser := by
  cases r <;> simp [roleGate]

theorem unknown_role_iff (r : Role) :
    roleGate r = .unknown ↔
      r = .unknown := by
  cases r <;> simp [roleGate]

/-! ## S2: violation, causation and judicial discretion -/

/-- Alternative readings of the conjunction between
contractual and normative violations.

Neither candidate is represented as an authoritative
resolution of the interpretive question. -/
@[legal_model, legal_non_action]
inductive Reading where
  | inclusive
  | cumulative
  deriving DecidableEq, Repr

attribute [legal_auxiliary "Selector for the inclusive unverified interpretation, not a statutory enumeration item."] Reading.inclusive
attribute [legal_auxiliary "Selector for the cumulative unverified interpretation, not a statutory enumeration item."] Reading.cumulative

@[legal_model]
structure CaseFacts where
  role : Role

  /-- Applicability of the revised text, externally established.
  This is not inferred solely from the date of litigation. -/
  versionApplicable : Fact

  /-- All four violation facts concern the same disputed conduct,
  and presuppose the applicability of the relevant obligation. -/
  contractViolation : Fact
  lawViolation : Fact
  regulationViolation : Fact
  covenantViolation : Fact

  /-- Whether that conduct caused the property service dispute.
  Not merely the existence of an unrelated dispute. -/
  causedDispute : Fact

  deriving DecidableEq, Repr

/-- Article 4 enumerates sources of obligations, not actions.
The contract source is distinct from the three normative sources. -/
@[legal_model, legal_non_action]
inductive ViolationGround where
  | contract
  | law
  | regulation
  | covenant
  deriving DecidableEq, Repr

/-- The evidence of a violation is specific to its source and the same conduct. -/
@[legal_model]
def violationFact (c : CaseFacts) : ViolationGround → Fact
  | .contract => c.contractViolation
  | .law => c.lawViolation
  | .regulation => c.regulationViolation
  | .covenant => c.covenantViolation

@[legal_model]
def normViolation (c : CaseFacts) : Fact :=
  either (violationFact c .law)
    (either (violationFact c .regulation) (violationFact c .covenant))

@[legal_model]
def violation (reading : Reading) (c : CaseFacts) : Fact :=
  match reading with
  | .inclusive =>
      either (violationFact c .contract) (normViolation c)
  | .cumulative =>
      both (violationFact c .contract) (normViolation c)

/-- Positive evidence establishes permission to consider
reference, not mandatory reference or substantive liability. -/
@[legal_model]
def eligibility (reading : Reading) (c : CaseFacts) : Fact :=
  both (roleGate c.role)
    (both c.versionApplicable
      (both (violation reading c) c.causedDispute))

theorem inclusive_violation_iff (c : CaseFacts) :
    violation .inclusive c = .yes ↔
      c.contractViolation = .yes ∨
      c.lawViolation = .yes ∨
      c.regulationViolation = .yes ∨
      c.covenantViolation = .yes := by
  simp only [violation, normViolation, violationFact, either_yes_iff]

theorem cumulative_violation_iff (c : CaseFacts) :
    violation .cumulative c = .yes ↔
      c.contractViolation = .yes ∧
        (c.lawViolation = .yes ∨
         c.regulationViolation = .yes ∨
         c.covenantViolation = .yes) := by
  simp only [
    violation, normViolation, violationFact,
    both_yes_iff, either_yes_iff
  ]

theorem inclusive_violation_excluded_iff (c : CaseFacts) :
    violation .inclusive c = .no ↔
      c.contractViolation = .no ∧
      c.lawViolation = .no ∧
      c.regulationViolation = .no ∧
      c.covenantViolation = .no := by
  simp only [violation, normViolation, violationFact, either_no_iff]

/-- Representative theorem for Article 4 registration. -/
theorem reference_eligible_iff
    (reading : Reading) (c : CaseFacts) :
    eligibility reading c = .yes ↔
      roleGate c.role = .yes ∧
      c.versionApplicable = .yes ∧
      violation reading c = .yes ∧
      c.causedDispute = .yes := by
  simp only [eligibility, both_yes_iff]

theorem reference_excluded_iff
    (reading : Reading) (c : CaseFacts) :
    eligibility reading c = .no ↔
      roleGate c.role = .no ∨
      c.versionApplicable = .no ∨
      violation reading c = .no ∨
      c.causedDispute = .no := by
  simp only [eligibility, both_no_iff]

theorem reference_pending_iff
    (reading : Reading) (c : CaseFacts) :
    eligibility reading c = .unknown ↔
      ¬ (roleGate c.role = .yes ∧
         c.versionApplicable = .yes ∧
         violation reading c = .yes ∧
         c.causedDispute = .yes) ∧
      ¬ (roleGate c.role = .no ∨
         c.versionApplicable = .no ∨
         violation reading c = .no ∨
         c.causedDispute = .no) := by
  rw [
    fact_unknown_iff,
    reference_eligible_iff,
    reference_excluded_iff
  ]

/-- Both readings agree that an established cumulative
violation is sufficient for the inclusive violation gate. -/
theorem cumulative_implies_inclusive
    (c : CaseFacts)
    (h : eligibility .cumulative c = .yes) :
    eligibility .inclusive c = .yes := by
  rcases (reference_eligible_iff .cumulative c).mp h with
    ⟨hr, hv, hb, hk⟩
  have hc := (cumulative_violation_iff c).mp hb
  have hi : violation .inclusive c = .yes :=
    (inclusive_violation_iff c).mpr (Or.inl hc.1)
  exact (reference_eligible_iff .inclusive c).mpr
    ⟨hr, hv, hi, hk⟩

/-- Explicitly distinguish eligibility and recorded judicial
choice. A recorded choice cannot override a failed or
unresolved eligibility gate in this model. -/
@[legal_model, legal_non_action]
inductive Disposition where
  | unavailable
  | pendingEligibility
  | pendingChoice
  | referred
  | notReferred
  deriving DecidableEq, Repr

attribute [legal_auxiliary "Derived status for a failed eligibility gate, not a statutory action."] Disposition.unavailable
attribute [legal_auxiliary "Derived status for unresolved eligibility, not a statutory action."] Disposition.pendingEligibility
attribute [legal_auxiliary "Derived status for an unestablished judicial choice, not a statutory action."] Disposition.pendingChoice
attribute [legal_auxiliary "Recorded result of choosing reference, not a separate statutory action category."] Disposition.referred
attribute [legal_auxiliary "Recorded result of choosing non-reference, not a statutory action category."] Disposition.notReferred

/-- choice=yes: court elects reference;
choice=no: court elects not to reference;
choice=unknown: choice has not been established.

No substantive outcome of the referenced rule is inferred. -/
@[legal_model]
def disposition
    (reading : Reading)
    (c : CaseFacts)
    (choice : Fact) : Disposition :=
  match eligibility reading c with
  | .no => .unavailable
  | .unknown => .pendingEligibility
  | .yes =>
      match choice with
      | .yes => .referred
      | .no => .notReferred
      | .unknown => .pendingChoice

theorem disposition_iff
    (reading : Reading) (c : CaseFacts) (choice : Fact) :
    (disposition reading c choice = .referred ↔
      eligibility reading c = .yes ∧ choice = .yes) ∧
    (disposition reading c choice = .notReferred ↔
      eligibility reading c = .yes ∧ choice = .no) ∧
    (disposition reading c choice = .pendingChoice ↔
      eligibility reading c = .yes ∧ choice = .unknown) ∧
    (disposition reading c choice = .unavailable ↔
      eligibility reading c = .no) ∧
    (disposition reading c choice = .pendingEligibility ↔
      eligibility reading c = .unknown) := by
  cases h : eligibility reading c <;>
    cases choice <;>
    simp [disposition, h]

theorem eligible_choice_independent
    (reading : Reading) (c : CaseFacts)
    (h : eligibility reading c = .yes) :
    disposition reading c .yes = .referred ∧
    disposition reading c .no = .notReferred ∧
    disposition reading c .unknown = .pendingChoice := by
  simp [disposition, h]

theorem no_causation_excludes
    (reading : Reading) (c : CaseFacts)
    (h : c.causedDispute = .no) :
    eligibility reading c = .no := by
  exact (reference_excluded_iff reading c).mpr
    (Or.inr (Or.inr (Or.inr h)))

theorem wrong_version_excludes
    (reading : Reading) (c : CaseFacts)
    (h : c.versionApplicable = .no) :
    eligibility reading c = .no := by
  exact (reference_excluded_iff reading c).mpr
    (Or.inr (Or.inl h))

/-! ## Parallel interpretive candidates

The alternatives are deliberately unverified candidates.
Their mathematical difference is not a finding of a legal
conflict, nor a claim that both are settled judicial doctrine.
-/

@[legal_model]
def interpretationBasis :
    CnLaw.Interpretation.AuthorityBasis :=
  {
    kind := .judicialInterpretation
    sourceTitle :=
      "SPC Interpretation on Property Service Disputes, Article 4"
    documentNumber := "法释〔2020〕17号"
    effectiveDate := some 20210101
    scopeNote :=
      "Revised Article 4; temporal applicability separately established."
  }

@[legal_model]
def interpretationCandidate
    (reading : Reading) :
    CnLaw.Interpretation.Candidate CaseFacts :=
  {
    id :=
      match reading with
      | .inclusive => "property-user-reference-inclusive"
      | .cumulative => "property-user-reference-cumulative"
    provisionId := "property_service_interp#art4"
    methods := [.literal, .systematic]
    basis := interpretationBasis
    status := .unverified
    applies := fun c => c.versionApplicable = .yes
    holds := fun c => eligibility reading c = .yes
  }

/-! ## Executable regression witnesses

Synthetic cases only. These are not representations of facts
from published judgments.
-/

/-- A tenant with established contractual and legal violations
of the same conduct, causing a property service dispute. -/
@[legal_auxiliary "Synthetic regression input, not a normative judgment or an adjudicated fact."]
def baseCase : CaseFacts :=
  {
    role := .tenant
    versionApplicable := .yes
    contractViolation := .yes
    lawViolation := .yes
    regulationViolation := .no
    covenantViolation := .no
    causedDispute := .yes
  }

theorem s1_role_switches (reading : Reading) :
    eligibility reading baseCase = .yes ∧
    eligibility reading
      { baseCase with role := .borrower } = .yes ∧
    eligibility reading
      { baseCase with role := .otherUser } = .yes ∧
    eligibility reading
      { baseCase with role := .owner } = .no ∧
    eligibility reading
      { baseCase with role := .nonUser } = .no ∧
    eligibility reading
      { baseCase with role := .unknown } = .unknown := by
  cases reading <;> decide

/-- Each case differs from baseCase in one input only. -/
theorem s2_causation_and_version_switches
    (reading : Reading) :
    eligibility reading baseCase = .yes ∧
    eligibility reading
      { baseCase with causedDispute := .no } = .no ∧
    eligibility reading
      { baseCase with causedDispute := .unknown } = .unknown ∧
    eligibility reading
      { baseCase with versionApplicable := .no } = .no ∧
    eligibility reading
      { baseCase with versionApplicable := .unknown } =
        .unknown := by
  cases reading <;> decide

/-- Changing only the court's choice does not change eligibility. -/
theorem s2_discretion_switches (reading : Reading) :
    disposition reading baseCase .yes = .referred ∧
    disposition reading baseCase .no = .notReferred ∧
    disposition reading baseCase .unknown =
      .pendingChoice ∧
    disposition reading
      { baseCase with causedDispute := .no }
      .yes = .unavailable ∧
    disposition reading
      { baseCase with causedDispute := .unknown }
      .yes = .pendingEligibility := by
  cases reading <;> decide

/-- Contract-only conduct, obtained by changing one field. -/
@[legal_auxiliary "Synthetic single-field regression input, not a normative judgment or an adjudicated fact."]
def contractOnly : CaseFacts :=
  { baseCase with lawViolation := .no }

/-- Norm-only conduct, obtained by changing one field. -/
@[legal_auxiliary "Synthetic single-field regression input, not a normative judgment or an adjudicated fact."]
def normOnly : CaseFacts :=
  { baseCase with contractViolation := .no }

theorem s2_single_violation_switches :
    eligibility .inclusive contractOnly = .yes ∧
    eligibility .cumulative contractOnly = .no ∧
    eligibility .inclusive normOnly = .yes ∧
    eligibility .cumulative normOnly = .no ∧
    eligibility .inclusive
      { contractOnly with contractViolation := .no } =
        .no ∧
    eligibility .cumulative
      { contractOnly with contractViolation := .no } =
        .no := by
  decide

theorem s2_each_norm_source :
    eligibility .inclusive
      { normOnly with lawViolation := .no } = .no ∧
    eligibility .inclusive
      { contractOnly with contractViolation := .no,
                          regulationViolation := .yes } =
        .yes ∧
    eligibility .inclusive
      { contractOnly with contractViolation := .no,
                          covenantViolation := .yes } =
        .yes := by
  decide

theorem s2_missing_violation_evidence :
    eligibility .inclusive
      { contractOnly with contractViolation := .unknown } =
        .unknown ∧
    eligibility .inclusive
      { baseCase with contractViolation := .unknown } =
        .yes ∧
    eligibility .cumulative
      { baseCase with contractViolation := .unknown } =
        .unknown ∧
    eligibility .inclusive
      { baseCase with lawViolation := .unknown } =
        .yes ∧
    eligibility .cumulative
      { baseCase with lawViolation := .unknown } =
        .unknown := by
  decide

/-- 第4条待复核的解释分歧：适用版本及其他事实相同，物业使用人仅违反合同、
未违反其他列明依据时，择一与累积口径对参照资格的结论不同。
两候选均为 unverified；资格成立不等于法院已选择参照，更不等于实体责任成立。
A concrete disagreement in a common temporal scope, not an authoritative legal contradiction. -/
theorem art4_interpretation_divergence :
    CnLaw.Interpretation.DisagreeOn
      (fun c : CaseFacts => c.versionApplicable = .yes)
      (interpretationCandidate .inclusive).holds
      (interpretationCandidate .cumulative).holds := by
  refine ⟨contractOnly, rfl, Or.inl ⟨rfl, ?_⟩⟩
  change ¬ eligibility .cumulative contractOnly = .yes
  decide

/-- Neither unverified reading is a confirmed current interpretation. -/
theorem candidates_not_current :
    (interpretationCandidate .inclusive).isCurrent = false ∧
    (interpretationCandidate .cumulative).isCurrent = false := by
  decide

/-! ## Versioned source, interpretation and concrete model bindings

`property_service_interp` is the existing topic/corpus key, not a newly
invented national law ID. The revised text is anchored by the amendment date;
2021-01-01 is its commencement, not the edition identifier. The source remains
pending formal registration in the new law-source catalog.
-/

@[legal_source]
def article4Source : CnLaw.LawSource.SourceText :=
  ⟨⟨.pending "property_service_interp"
      "最高人民法院关于审理物业服务纠纷案件适用法律若干问题的解释",
    "2020-12-23", .ordinary 4, "1"⟩,
    "因物业的承租人、借用人或者其他物业使用人实施违反物业服务合同，以及法律、法规或者管理规约的行为引起的物业服务纠纷，人民法院可以参照关于业主的规定处理。"⟩

@[legal_source]
def article1Source : CnLaw.LawSource.SourceText :=
  ⟨⟨article4Source.provision.law, "2020-12-23", .ordinary 1, "1"⟩,
    "业主违反物业服务合同或者法律、法规、管理规约，实施妨碍物业服务与管理的行为，物业服务人请求业主承担停止侵害、排除妨碍、恢复原状等相应民事责任的，人民法院应予支持。"⟩

/-- Article 4's three user categories; the owner is a separate comparator. -/
def roleReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText :=
  { source := article4Source
    methods := [.literal, .systematic]
    conclusion := "Tenants, borrowers and other property users are the listed user categories; owners are the reference comparator, not a fourth user category."
    scopeNote := "Only the personal scope of revised Article 4, not direct owner liability or liability under other rules."
    assumptions := ["Role is relative to the property and disputed conduct; otherUser remains open-textured."]
    externalFacts := ["Identity and actual use of the disputed property; missing identity evidence remains unresolved."] }

@[legal_model]
def userRolesModel : CnLaw.LegalModel (List Role) :=
  ⟨roleReading, [.tenant, .borrower, .otherUser]⟩

@[legal_model]
def userRolesMapping : CnLaw.LegalModel.EnumerationMapping userRolesModel :=
  { entries := [("承租人", [.tenant]), ("借用人", [.borrower]),
                ("其他物业使用人", [.otherUser])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := List.Perm.refl _ }

/-- Separate binding of the expressly mentioned comparator; not a user list. -/
@[legal_model]
def ownerRoleModel : CnLaw.LegalModel (List Role) :=
  ⟨{ roleReading with conclusion := "Owner is the comparator expressly named in Article 4, outside the three user categories." },
    [.owner]⟩

@[legal_model]
def ownerRoleMapping : CnLaw.LegalModel.EnumerationMapping ownerRoleModel :=
  { entries := [("业主", [.owner])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := List.Perm.refl _ }

@[legal_model]
def roleGateModel : CnLaw.LegalModel (Role → Fact) :=
  ⟨roleReading, roleGate⟩

/-- Contractual and normative sources are enumerated without deciding whether
Article 4 connects those two groups inclusively or cumulatively. -/
def groundReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText :=
  { source := article4Source
    methods := [.literal]
    conclusion := "The disputed conduct may be assessed against the property service contract, law, regulation and management covenant; the contract is a separate source from the three normative grounds."
    scopeNote := "Source classification and violation evidence only; not a conclusion that any obligation applies or that the contract binds every user."
    assumptions := ["All grounds concern the same disputed conduct; a confirmed violation presupposes an applicable obligation."]
    externalFacts := ["Applicability and violation of each contractual or normative obligation, determined independently."] }

@[legal_model]
def violationGroundsModel : CnLaw.LegalModel (List ViolationGround) :=
  ⟨groundReading, [.contract, .law, .regulation, .covenant]⟩

@[legal_model]
def violationGroundsMapping : CnLaw.LegalModel.EnumerationMapping violationGroundsModel :=
  { entries := [("物业服务合同", [.contract]), ("法律", [.law]),
                ("法规", [.regulation]), ("管理规约", [.covenant])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := List.Perm.refl _ }

@[legal_model]
def violationFactModel : CnLaw.LegalModel (CaseFacts → ViolationGround → Fact) :=
  ⟨groundReading, violationFact⟩

@[legal_model]
def normViolationModel : CnLaw.LegalModel (CaseFacts → Fact) :=
  ⟨{ groundReading with conclusion := "A confirmed violation of any of law, regulation or management covenant establishes normative violation; contractual violation alone does not." },
    normViolation⟩

/-- Article 1's disjunction is contextual support only for the inclusive
branch, not an authority resolving Article 4's different wording. The methods
and explanation record both candidates, while `Reading` selects the actual
judgment. -/
def violationReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText :=
  { groundReading with
    methods := [.literal, .systematic, .purposive]
    conclusion := "Unverified inclusive reading: established contractual OR normative violation satisfies the violation gate. Unverified cumulative reading: established contractual AND at least one normative violation satisfies the violation gate."
    scopeNote := "Parallel candidates for the connection between contractual and normative violation in revised Article 4; neither is an adopted interpretation. Both use literal and systematic interpretation; the purposive argument for the inclusive reading is not a basis for the cumulative reading."
    supporting := [⟨article1Source, .relatedProvision,
      "For the inclusive branch only: Article 1 expressly uses an alternative connection for owner obstruction; it provides contextual support only, not a binding resolution of Article 4 or support for the cumulative branch."⟩] }

/-- One source-bound violation judgment, with the original interpretation
selector as a real input, not two overlapping bindings of the same function. -/
@[legal_model]
def violationModel : CnLaw.LegalModel (Reading → CaseFacts → Fact) :=
  ⟨violationReading, violation⟩

/-- The eligibility gate records permission only; neither branch changes the
original causal or temporal requirements. -/
def eligibilityReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText :=
  { violationReading with
    conclusion := "Under the unverified inclusive reading, user status, applicable revised text, contractual OR normative violation and causation establish eligibility to consider reference. Under the unverified cumulative reading, the same conditions apply but both contractual AND normative violation must be established."
    scopeNote := "Article 4 permission to refer to owner rules only; not mandatory reference, transfer of an owner's debt or joint and several liability. Article 1 and the purposive argument support only the inclusive candidate contextually; neither candidate is adopted."
    assumptions := ["One disputed conduct; the positive gate is not an adjudication of the referenced claim.",
      "A confirmed negative necessary condition defeats eligibility; unresolved necessary conditions without a defeating fact remain pending."]
    externalFacts := ["Identity and actual use of the disputed property.",
      "Temporal applicability of the 2020 revision, separately established (not inferred from filing date).",
      "Applicability and violation of the particular obligations and causal connection to the property service dispute."] }

/-- One distinct eligibility judgment. The interpretation selector is retained
for both branches, along with all original gates. -/
@[legal_model]
def eligibilityModel : CnLaw.LegalModel (Reading → CaseFacts → Fact) :=
  ⟨eligibilityReading, eligibility⟩

/-- Both projections agree with the original violation judgment for every
case and interpretation, including negative and unresolved evidence. -/
theorem violation_model_projection (reading : Reading) (c : CaseFacts) :
    violationModel.expected reading c = violation reading c := rfl

/-- Both projections agree with the original eligibility judgment for every
case and interpretation, without assuming the necessary conditions hold. -/
theorem eligibility_model_projection (reading : Reading) (c : CaseFacts) :
    eligibilityModel.expected reading c = eligibility reading c := rfl

@[legal_model]
def dispositionModel : CnLaw.LegalModel (Reading → CaseFacts → Fact → Disposition) :=
  ⟨{ source := article4Source
     methods := [.literal, .systematic]
     conclusion := "Permission is distinct from actual judicial reference; after eligibility, the recorded choice can be positive, negative or unresolved."
     scopeNote := "The five output constructors are derived decision states, not statutory actions. Reference does not decide the substantive claim."
     assumptions := ["The supplied Reading selects an unverified interpretation; a recorded choice cannot override a defeated or unresolved gate."]
     externalFacts := ["All eligibility inputs and the actual judicial choice, independently established."] },
    disposition⟩

/-- The existing Candidate values and their status remain the authority for
comparison. This binding describes them, without independently assigning status. -/
@[legal_model]
def candidateModel : CnLaw.LegalModel (Reading → CnLaw.Interpretation.Candidate CaseFacts) :=
  ⟨{ source := article4Source
     methods := [.literal, .systematic]
     conclusion := "The two alternative readings remain unverified candidates; their disagreement is a review question, not an authoritative legal contradiction."
     scopeNote := "The original candidate identifiers, temporal scope and status are preserved."
     assumptions := ["Neither candidate is adopted as a current rule by the model."]
     externalFacts := ["Applicability of the revised text and legal review of the connection between violation sources."] },
    interpretationCandidate⟩

/-- The listed user slice is exactly the original positive role gate. -/
theorem mapped_user_roles_iff (r : Role) :
    r ∈ userRolesModel.expected ↔ roleGateModel.expected r = .yes := by
  cases r <;> decide

/-- The distinct owner comparator never enters the user gate. -/
theorem owner_comparator_excluded :
    ownerRoleModel.expected = [.owner] ∧
    roleGateModel.expected .owner = .no := by decide

/-- Each typed ground is connected to its original evidence field. -/
theorem mapped_ground_facts (c : CaseFacts) :
    violationFactModel.expected c .contract = c.contractViolation ∧
    violationFactModel.expected c .law = c.lawViolation ∧
    violationFactModel.expected c .regulation = c.regulationViolation ∧
    violationFactModel.expected c .covenant = c.covenantViolation := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The typed source accessor preserves the original formulas for every input,
including negative and unresolved evidence. -/
theorem violation_formula_unchanged (reading : Reading) (c : CaseFacts) :
    normViolation c = either c.lawViolation
      (either c.regulationViolation c.covenantViolation) ∧
    violation reading c = (match reading with
      | .inclusive => either c.contractViolation
          (either c.lawViolation (either c.regulationViolation c.covenantViolation))
      | .cumulative => both c.contractViolation
          (either c.lawViolation (either c.regulationViolation c.covenantViolation))) := by
  cases reading <;> exact ⟨rfl, rfl⟩

/-- Test the actual bound judgments on contract-only, norm-only and unresolved
identity cases, rather than only testing the unbound original functions. -/
theorem bound_reference_regression :
    normViolationModel.expected contractOnly = .no ∧
    normViolationModel.expected normOnly = .yes ∧
    violationModel.expected .inclusive contractOnly = .yes ∧
    violationModel.expected .cumulative contractOnly = .no ∧
    eligibilityModel.expected .inclusive contractOnly = .yes ∧
    eligibilityModel.expected .cumulative contractOnly = .no ∧
    eligibilityModel.expected .inclusive normOnly = .yes ∧
    eligibilityModel.expected .cumulative normOnly = .no ∧
    eligibilityModel.expected .inclusive { baseCase with role := .unknown } = .unknown ∧
    eligibilityModel.expected .cumulative { baseCase with role := .unknown } = .unknown ∧
    dispositionModel.expected .inclusive { baseCase with role := .unknown } .yes =
      .pendingEligibility ∧
    dispositionModel.expected .inclusive baseCase .yes = .referred ∧
    dispositionModel.expected .inclusive baseCase .no = .notReferred := by
  decide

/-- The two branches remain observably different in the same bound model.
A known violation does not fill missing identity or causation evidence. -/
theorem bound_branch_regression :
    violationModel.expected .inclusive normOnly = .yes ∧
    violationModel.expected .cumulative normOnly = .no ∧
    violationModel.expected .inclusive
      { contractOnly with contractViolation := .unknown } = .unknown ∧
    violationModel.expected .cumulative
      { baseCase with lawViolation := .unknown } = .unknown ∧
    eligibilityModel.expected .inclusive
      { baseCase with causedDispute := .unknown } = .unknown ∧
    eligibilityModel.expected .cumulative
      { baseCase with causedDispute := .unknown } = .unknown ∧
    eligibilityModel.expected .inclusive
      { baseCase with causedDispute := .no } = .no ∧
    eligibilityModel.expected .cumulative
      { baseCase with causedDispute := .no } = .no ∧
    eligibilityModel.expected .inclusive baseCase = .yes ∧
    eligibilityModel.expected .cumulative baseCase = .yes := by
  decide

end CnLaw.Semantics.PropertyUserReference
