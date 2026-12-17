## Reference to Owner Rules in Disputes Caused by Property Users

### Authority and Version

- Law identifier: `property_service_interp`.
- Provision: Article 4.
- Authority: SPC Interpretation on Several Issues Concerning
  the Application of Law in the Trial of Property Service Disputes.
- Original adoption: 20 April 2009.
- Original commencement: 1 October 2009.
- Amendment: 23 December 2020.
- Revised text effective: 1 January 2021.
- Amending decision: SPC Judicial Interpretation No. 17 of 2020.
- [Official SPC amending decision](https://www.court.gov.cn/zixun/xiangqing/282621.html).
- [Original and revised texts](https://962121.fgj.sh.gov.cn/wyweb/web/UploadFiles/pdf/230317155537793.pdf).
- [Repository corpus, Article 4](../../../../corpus/property_service_interp.md#L19).
- [Lean model](../../../../CnLaw/Semantics/CivilCommercial/Contracts/PropertyUserReference.lean).

The revised Article 4 permits reference to the rules for owners.

This module addresses only the revised text.
Temporal applicability must be established separately.
The filing date alone does not determine the applicable version.

The module does not duplicate the final-judgment and retrial
rules under Article 5.

### S1: Classification of Property Users

Neutral review question:

When a party to a property service dispute is a tenant,
borrower, other property user, owner or non-user,
which parties satisfy the personal scope of Article 4?
How should unresolved identity evidence be treated?

`Role` refers to the property and conduct in dispute,
rather than ownership or use of another property.

Tenants, borrowers and other property users satisfy
the personal-scope gate.

Owners are assessed under the directly applicable owner rules,
rather than through this Article 4 reference route.

A non-user falls outside this particular route.
Other contractual, tortious or statutory grounds remain open.

Unresolved identity evidence returns `unknown`.
It does not establish either ownership or user status.

Relevant theorems:

- `user_role_iff`
- `excluded_role_iff`
- `unknown_role_iff`
- `s1_role_switches`

#### S1 Single-variable Comparisons

Hold temporal applicability, contractual violation,
legal violation and causation constant as established.

| Sole changed fact: role | Eligibility |
| --- | --- |
| Tenant | Established |
| Borrower | Established |
| Other property user | Established |
| Owner | Outside this route |
| Non-user | Outside this route |
| Unresolved role | Pending |

Changing only the role from tenant to owner demonstrates
that actual property use does not necessarily require
the Article 4 reference route.

Classification is relative to the property in dispute.

### S2: Violation, Causation and Judicial Discretion

Neutral review question:

Where a property user's conduct violates the property
service contract or an applicable law, regulation
or management covenant and causes a property service dispute,
may the court refer to the owner rules?
Does that permission require actual reference?

The model evaluates separately:

1. Applicability of the revised text.
2. Personal scope under Article 4.
3. Violation of an applicable obligation by the disputed conduct.
4. Causal connection between that conduct and the dispute.
5. The court's actual choice regarding reference.

All violation facts concern the same disputed conduct.
Applicability of the relevant obligation is externally established.

User status alone does not establish contractual liability.

`Fact` distinguishes established, disproved and unresolved facts.

A confirmed negative necessary condition defeats this route.
An unresolved necessary condition without a confirmed
defeating condition leaves eligibility pending.

Even when eligibility is established, the court's actual
choice remains an independent input.

Non-reference does not establish immunity.
Actual reference does not establish success on the merits.

### Parallel Candidate Interpretations

Two readings of the relationship between contractual
and normative violations are preserved:

- `inclusive`: contractual or normative violation
  satisfies the violation gate.
- `cumulative`: contractual violation together with
  at least one normative violation satisfies the gate.

The cumulative reading is a stricter textual candidate.
The inclusive reading considers the purpose of maintaining
property order and the expressly alternative structure
of Article 1.

Both candidates are recorded as `unverified`.
Neither is presented as settled judicial doctrine.

`art4_interpretation_divergence` establishes a concrete difference
within a common temporal scope using a contract-only violation.

This is an interpretive question for legal review,
not an established legislative defect.

`cumulative_implies_inclusive` proves that established
eligibility under the cumulative reading entails eligibility
under the inclusive reading.

[Legal review](https://github.com/orgs/lean-cn-law/projects/1/views/1?pane=issue&itemId=339811331)

### S2 Single-variable Counterexamples

Use a tenant with established temporal applicability,
contractual violation, legal violation and causation.

| Sole changed fact | Inclusive | Cumulative |
| --- | --- | --- |
| No change | Established | Established |
| No legal or other normative violation | Established | Excluded |
| No contractual violation | Established | Excluded |
| No causal connection | Excluded | Excluded |
| Unresolved causation | Pending | Pending |
| Revised text inapplicable | Excluded | Excluded |
| Unresolved temporal applicability | Pending | Pending |
| Unresolved contract violation; law violation established | Established | Pending |
| Unresolved law violation; contract violation established | Established | Pending |

Additional comparisons start from a case without
contractual or normative violations.

Changing only the regulation violation or only the management
covenant violation independently establishes the inclusive
violation gate.

Missing contractual evidence need not defeat an already
established normative violation under the inclusive reading.

However, absent another established violation,
unresolved contractual evidence does not establish a violation.

### Independence of Actual Judicial Choice

Hold all eligibility conditions established.

| Recorded judicial choice | Output |
| --- | --- |
| Elects reference | `referred` |
| Elects non-reference | `notReferred` |
| Choice unresolved | `pendingChoice` |

A positive choice input does not override confirmed
absence of causation: the output remains `unavailable`.

If causation is unresolved, the output is
`pendingEligibility`.

The model assesses this particular reference route.
It does not exhaust the legal constraints on judicial
discretion or imply that discretion is arbitrary.

### Versioned Sources, Readings and Actual Model Bindings

`article4Source` binds the verbatim first paragraph of Article 4 in the
23 December 2020 revision; `article1Source` binds Article 1, paragraph 1,
of the same edition. The edition date is distinct from commencement on
1 January 2021. SPC Judicial Interpretation No. 17 of 2020 identifies the
amending decision, not a newly invented identifier for the interpretation.
`property_service_interp` is the existing corpus key; formal registration
under the new source catalog is unconfirmed, so the source uses `.pending`
with the official title rather than claiming a registered national law ID.

The following typed source slices are non-action categories:

| Canonical source phrase | Typed value | Model and item mapping |
| --- | --- | --- |
| 承租人 (tenant) | `Role.tenant` | `userRolesModel` / `userRolesMapping` |
| 借用人 (borrower) | `Role.borrower` | `userRolesModel` / `userRolesMapping` |
| 其他物业使用人 (other property user) | `Role.otherUser` | `userRolesModel` / `userRolesMapping` |
| 业主 (owner; separate comparator) | `Role.owner` | `ownerRoleModel` / `ownerRoleMapping` |
| 物业服务合同 (property service contract) | `ViolationGround.contract` | `violationGroundsModel` / `violationGroundsMapping` |
| 法律 (law) | `ViolationGround.law` | `violationGroundsModel` / `violationGroundsMapping` |
| 法规 (regulation) | `ViolationGround.regulation` | `violationGroundsModel` / `violationGroundsMapping` |
| 管理规约 (management covenant) | `ViolationGround.covenant` | `violationGroundsModel` / `violationGroundsMapping` |

Other property users remain an open-ended category; the owner is not a
fourth user category. `Role.nonUser` and `Role.unknown` are out-of-scope and
unresolved-evidence comparisons, not statutory enumeration items.
`Reading` selects between the two interpretations; `Disposition` records
five eligibility and judicial-choice states, not statutory actions.
Article 4 provides one permission to refer to owner rules; the module
neither invents a list of actions nor introduces a shared action adapter.

| Actual `LegalModel.expected` binding | Reading and decision boundary |
| --- | --- |
| `roleGateModel` → `roleGate` | Personal scope and unresolved identity; `mapped_user_roles_iff` checks that the listed user slice equals the positive gate |
| `violationFactModel` → `violationFact` | Reads the original evidence field for each source, distinguishing contract from the three normative grounds |
| `normViolationModel` → `normViolation` | Any violation of law, regulation or covenant; contract-only violation is not normative violation |
| `violationModel` → `violation` | One violation binding indexed by `Reading`, preserving `.inclusive` and `.cumulative`; Article 1 is systematic contextual support (`relatedProvision`) only for the inclusive reading, not an authoritative resolution of Article 4 |
| `eligibilityModel` → `eligibility` | One eligibility binding indexed by `Reading`; each branch still checks personal scope, temporal applicability, violation and causation; permission is not mandatory reference |
| `dispositionModel` → `disposition` | Separates eligibility from actual choice under either reading, without presuming substantive liability |
| `candidateModel` → `interpretationCandidate` | Preserves `property-user-reference-inclusive` / `property-user-reference-cumulative`, `.unverified` and the original scope; no parallel adoption status |

The two unified bindings use the original `Reading → CaseFacts → Fact`
judgment signature and directly reference `violation` and `eligibility`,
respectively. The two branches of one substantive function are not registered
as overlapping models. Applying `.inclusive` or `.cumulative` selects the
branch without changing the legal meaning, source or edition.
`violation_model_projection` and `eligibility_model_projection` prove for every
reading and case (including negative and unresolved evidence) that each bound
projection equals the original judgment. The combined reading descriptions
preserve both conclusions and explicitly restrict purposive reasoning and the
Article 1 contextual support to the inclusive branch, not the cumulative one.
The original candidate identifiers, status and disagreement remain unchanged.
Each `Reading` describes source, methods, conclusion and scope, and separates
model assumptions from externally established facts. `CaseFacts`, intermediate
judgments and the disposition type are connected through actual model
dependencies. Only generic three-valued logic, pure logic lemmas, synthetic
inputs and constructors that are not source enumerations are classified as
auxiliary with reasons; substantive judgments and the interpretive disagreement
are not auxiliary. `violation_formula_unchanged` states the original formulas
for every input after introducing the typed source accessor.
`bound_reference_regression` directly tests the bound judgments for contract-only
violation, normative-only violation, unresolved identity and judicial choice.
`bound_branch_regression` additionally compares the bound branches for
normative-only violation, unresolved violation evidence, unresolved/negative
causation and established dual violation.

### Theorem Mapping

| Theorem | Proven property |
| --- | --- |
| `user_role_iff` | Personal scope of the three user categories |
| `excluded_role_iff` | Owners and non-users outside this reference route |
| `unknown_role_iff` | Exact unresolved-role condition |
| `inclusive_violation_iff` | Inclusive violation gate |
| `cumulative_violation_iff` | Cumulative violation gate |
| `inclusive_violation_excluded_iff` | Exclusion when all violation grounds are disproved |
| `reference_eligible_iff` | Exact positive eligibility conditions |
| `reference_excluded_iff` | Exact exclusion conditions |
| `reference_pending_iff` | Exact unresolved eligibility conditions |
| `cumulative_implies_inclusive` | Implication between candidate readings |
| `disposition_iff` | Exact conditions for all five disposition states |
| `eligible_choice_independent` | Separation of eligibility and actual choice |
| `no_causation_excludes` | Absence of causation defeats this route |
| `wrong_version_excludes` | Inapplicable version defeats this model's route |
| `s1_role_switches` | Single-variable role comparisons |
| `s2_causation_and_version_switches` | Causation and version comparisons |
| `s2_discretion_switches` | Actual choice and eligibility barriers |
| `s2_single_violation_switches` | Single violations and absence of violations |
| `s2_each_norm_source` | Distinct sources of normative violations |
| `s2_missing_violation_evidence` | Interaction of missing and established evidence |
| `art4_interpretation_divergence` | Concrete interpretive disagreement |
| `candidates_not_current` | Neither unverified candidate is a confirmed current interpretation. |
| `mapped_user_roles_iff` | Universal equivalence of the three listed users and the actual positive role gate |
| `owner_comparator_excluded` | Separate owner mapping, outside the reference user gate |
| `mapped_ground_facts` | Each of the four sources selects the original evidence field |
| `violation_formula_unchanged` | Universal preservation of the original violation formulas after typed source access |
| `bound_reference_regression` | Bound contract/norm, unresolved identity and judicial-choice counterexamples; all 13 original conjuncts retained |
| `violation_model_projection` | For every reading and case, the unified violation-model projection equals the original violation judgment |
| `eligibility_model_projection` | For every reading and case, the unified eligibility-model projection equals the original eligibility judgment |
| `bound_branch_regression` | Bound comparisons for normative-only violation, missing evidence, causation and dual violation |

All theorems are in
`CnLaw.Semantics.PropertyUserReference`.

### Interaction with the Civil Code and Related Rules

The [Civil Code of the People's Republic of China](https://www.court.gov.cn/zixun/xiangqing/233181.html)
was adopted on 28 May 2020 and took effect on 1 January 2021.

- Article 286: compliance duties and independent claims
  against persons engaging in specified conduct.
  Property users do not automatically become owners.
- Article 939: binding effect of lawfully concluded
  property service contracts on owners.
  Article 4 reference does not automatically make users
  parties to those contracts.
- Article 942: order maintenance and reasonable intervention.
  User violations do not authorize every intervention.
- Article 944: owner payment obligations and lawful collection.
  Tenancy does not automatically transfer the owner's debt.
- Article 945: notification obligations concerning leases
  and other specified changes.
  Notification does not discharge owner liability.
- Articles 465, 518 and 551: contractual binding effect,
  grounds of joint and several obligations and debt transfer
  require separate assessment.

Articles 41 and 47 of the
[Property Management Regulations](https://xzfg.moj.gov.cn/front/law/detail?LawID=1440)
(2018 revised text) provide independent grounds of potential
liability requiring separate examination.

Article 4 does not itself automatically transfer an owner's
debt or establish joint and several liability.

Neither does this module exclude liability established
under another applicable rule and verified facts.

Interaction with other articles of the Interpretation:

- Article 1: actual obstruction, claim type and corresponding
  civil remedies must still be examined.
- Article 2: independent requirements for excessive-fee
  objections and restitution remain unchanged.
- Article 3: termination, prepayment and periods of
  unperformed services require separate examination.
- Article 5: temporal applicability is assessed independently.

The module remains separate from the existing
`PropertyFeeCollection`, `CoOwnerTerminatePropertyMgmt`,
`OwnersVoting` and `OwnersBallots` modules.

It does not duplicate ordinary fee collection, owner voting,
termination or handover rules.

Tenant status does not establish owner voting rights.

### Case Calibration

The following published SPC case collections were examined:

- [Second batch of typical property dispute cases, 4 December 2026](https://www.court.gov.cn/zixun/xiangqing/519391.html).
- [Typical property service contract dispute cases, 8 December 2025](https://www.court.gov.cn/zixun/xiangqing/483521.html).

The two collections contain ten published cases.

Cases 3 and 4 of the second batch provide contextual
calibration concerning reasonable intervention,
property order and independent grounds of liability.

Cases 1 and 2 of the first batch provide contextual
calibration concerning lawful collection and distinct
legal relationships.

No direct published sample was identified that establishes
all relevant Article 4 facts concerning property-user status,
violation, causation and the actual reference decision.

### Unified candidate ledger registration

Candidate `bd34e9bf26c0` records the alternative-versus-cumulative Article 4 eligibility
readings as `candidate_to_review`. `interpretation_disagrees` was renamed to
`art4_interpretation_divergence`, with its statement and proof unchanged, to avoid
the positive `agree` name filter. Judicial discretion to apply by reference remains;
the candidate establishes neither automatic liability nor a confirmed legislative defect.
