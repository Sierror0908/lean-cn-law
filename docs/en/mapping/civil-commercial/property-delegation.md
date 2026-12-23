---

## Property service delegation, performance and disclosure (Civil Code Articles 941–943)

- Module: `CnLaw.Semantics.CivilCommercial.Contracts.PropertyDelegation`
- Namespace: `CnLaw.Semantics.PropertyDelegation`
- Law ID: `cn_03_001`

### 1. Legal sources and versions

1. Civil Code of the People's Republic of China, Articles 941–943.
   Adopted on 2020-05-28 and effective from 2021-01-01.
   [Official text published by the Supreme People's Court](https://www.court.gov.cn/zixun/xiangqing/233181.html),
   published on 2020-06-01.

2. Supreme People's Court decision amending 27 civil judicial
   interpretations, Fa Shi [2020] No. 17.
   Adopted on 2020-12-23, promulgated on 2020-12-29,
   and effective from 2021-01-01.
   [Official amendment](https://www.court.gov.cn/zixun/xiangqing/282621.html).

3. Part XIV of the amendment concerns the judicial interpretation
   on property service disputes. Former Article 2, concerning
   the validity of total delegation contracts, and former Article 3,
   concerning property service performance and contractual liability,
   were deleted. They are not treated as independently operative
   judicial interpretation provisions after the amendment.

4. [Original 2009 judicial interpretation](https://www.court.gov.cn/zixun/xiangqing/67.html),
   consulted for historical comparison only.

This module is a semantic abstraction rather than a verbatim
reproduction or authoritative translation of the legislation.
Temporal applicability to pre-Code facts is outside its scope.

### 2. Evidence and interpretation principles

`Fact` distinguishes three evidentiary findings:

| State | Meaning |
| --- | --- |
| `yes` | An affirmative finding has been established |
| `no` | A negative finding has been established |
| `unknown` | Evidence or legal assessment remains unresolved |

Conjunction gives priority to established negative findings.
If no negative finding exists but some conditions remain unresolved,
the combined finding is unknown.

`DutyCheck` distinguishes satisfied, unsatisfied, undetermined
and not triggered.

A duty that is not triggered must not be described as performed.
Missing evidence does not establish breach.

All input fields represent externally established factual
or legal assessments. The model does not replace evidentiary
evaluation, allocation of burdens of proof or judicial discretion.

### 3. S1: Specialized and total delegation (Article 941)

#### S1.1 Responsibility for a particular delegated service

Article 941 paragraph 1 concerns a particular delegated matter.

The model separately examines:

- Whether the matter is a partial specialized service within
  the property service area.
- Whether its recipient is a professional service organization
  or another third party.
- Whether the original provider consequently retains
  responsibility to owners for that matter.

Both professional organizations and other third parties
fall within the statutory responsibility pathway.

Delegation of actual work does not by itself discharge the
original provider's corresponding responsibility to owners.

A negative `responsibilityToOwners` result concerns this paragraph
only. Other contractual or tort grounds remain possible.

**Neutral review question:**

Does the specialized nature of delegated work establish
that the original provider has ceased to be responsible to owners?

**Counterexamples and boundaries:**

| Specialized matter | Recipient | Article 941(1) finding |
| --- | --- | --- |
| Yes | Professional organization | Affirmative |
| Yes | Other third party | Affirmative |
| Yes | Not a third party | Negative |
| No | Professional organization | Negative |
| Unknown | Professional organization | Unknown |
| Yes | Unknown | Unknown |

Professional status is not the exclusive recipient category.
The third and fourth rows each change one relevant condition.
The final two rows preserve unresolved evidence.

**Other reasonable interpretations and review issues:**

The scope of specialized services, applicable qualifications
and third-party status depend on actual work, contractual
arrangements and applicable sector-specific requirements.

Retention of responsibility does not establish unconditional
legality of every outsourcing arrangement.

No joint and several liability is inferred.

Theorems: `art941_rules`, `art941_cases`.

#### S1.2 Total delegation and split total delegation

Article 941 paragraph 2 prohibits two arrangement-wide forms:

- Delegation to third parties of all services which the provider
  is obliged to provide.
- Division of all such services followed by separate delegation
  to third parties.

The comparison concerns the provider's complete service obligations,
not the number or labels of outsourcing contracts.

**Neutral review question:**

If each outsourcing contract appears to concern only a specialized
service but together the contracts cover all required services,
must the arrangement still be examined under Article 941(2)?

**Counterexamples and boundaries:**

| Overall arrangement | Prohibition finding |
| --- | --- |
| Established not to constitute total delegation | Negative |
| Total delegation | Affirmative |
| Split total delegation | Affirmative |
| Overall scope unresolved | Unknown |

A particular delegated service within a prohibited split-total
arrangement may still satisfy paragraph 1's responsibility conditions.
The arrangement-wide prohibition does not erase that responsibility.

**Other reasonable interpretations and review issues:**

Where nominal management remains with the provider but actual
work is outsourced, contractual allocation and actual performance
may require separate examination.

Where substantive management duties are retained, classification
depends on the actual scope of the provider's obligations.

No outsourcing percentage or contract-count threshold is imposed.
Contract invalidity is not directly inferred.

Theorems: `art941_rules`,
`art941_split_preserves_responsibility`, `art941_cases`.

### 4. S2a: Property maintenance and reasonable safety measures (Article 942(1))

The model separately examines eight obligation categories:

1. Repair of common property.
2. Upkeep.
3. Cleaning.
4. Greening.
5. Operation and management of common property.
6. Maintenance of basic order.
7. Reasonable measures protecting personal safety.
8. Reasonable measures protecting property safety.

Each assessment considers the agreement, property use
and applicable legal requirements.

If a particular service category requires no work for the property
concerned, appropriate treatment of that obligation must be
externally established. Missing work records alone do not prove
insufficient performance.

Safety measures are evaluated independently of actual accidents.

**Neutral review question:**

Where other property services are adequately performed,
must reasonable personal and property safety measures
still be examined independently?

**Counterexamples and boundaries:**

- All eight conditions satisfied: affirmative combined finding.
- Only repair insufficient: negative combined finding.
- Only personal safety measures insufficient: negative combined finding.
- Only property safety measures insufficient: negative safety finding.
- Only personal safety evidence unresolved: unknown safety finding.
- Only basic-order evidence unresolved: unknown combined finding.

**Other reasonable interpretations and review issues:**

Reasonable measures may vary with foreseeable risks,
contractual terms, property use, actual control and
professional standards.

An accident alone does not establish inadequate measures.
Absence of accidents alone does not establish adequate measures.

No damages, tort causation, guaranteed safety outcome
or joint and several liability are determined.

Theorems: `art942_safety`, `art942_rules`,
`art942_service_cases`.

### 5. S2b: Response to unlawful conduct (Article 942(2))

Trigger conditions:

- Conduct occurs within the property service area.
- Conduct violates relevant laws or regulations.

Public security, environmental protection and fire safety
are statutory examples, not an exhaustive enumeration.

When triggered, three duties are examined independently:

- Taking timely and reasonable measures to stop the conduct.
- Reporting to the competent administrative authority.
- Assisting the handling of the matter.

One action does not substitute for the others.
Timing, feasibility and appropriateness are externally assessed.

**Neutral review question:**

If reasonable measures to stop unlawful conduct have already
been taken, must reporting and assistance still be examined?

**Single-variable counterexamples:**

| In area | Unlawful | Stopping | Report | Assist | Overall |
| --- | --- | --- | --- | --- | --- |
| Yes | Yes | Yes | Yes | Yes | Met |
| Yes | Yes | No | Yes | Yes | Unmet |
| Yes | Yes | Yes | No | Yes | Unmet |
| Yes | Yes | Yes | Yes | No | Unmet |
| No | Yes | Yes | Yes | Yes | Not triggered |
| Yes | No | Yes | Yes | Yes | Not triggered |
| Yes | Unknown | Yes | Yes | Yes | Undetermined |
| Yes | Yes | Yes | Yes | Unknown | Undetermined |

Reporting may independently be adequate where stopping is inadequate.
Stopping may independently be adequate where reporting is inadequate.

**Other reasonable interpretations and review issues:**

Reasonable stopping measures need not guarantee actual cessation.
Competent authority, reporting time, existing administrative handling
and practical feasibility may affect the assessment.

Immediate cessation or objective impossibility of a particular
measure requires legal assessment in context, rather than an
automatic model-generated exemption.

The provision does not confer administrative coercive
or penalty powers upon property service providers.

Theorems: `art942_individual`, `art942_rules`,
`art942_response_boundary`, `art942_response_cases`.

### 6. S2c: Disclosure and reporting (Article 943)

#### Information content

Ten information conditions are distinguished:

1. Service items.
2. Responsible personnel.
3. Quality requirements.
4. Fee items.
5. Fee standards.
6. Performance.
7. Use of maintenance funds.
8. Operation of owners' common property.
9. Revenue from owners' common property.
10. Other legally applicable information.

The final condition preserves the open-ended statutory list.
The existence of further applicable information obligations
is externally assessed.

#### Three independent channels

| Channel | Assessment conditions |
| --- | --- |
| Disclosure to owners | Periodicity, reasonable method, information |
| Report to owners' assembly | Recipient obligation, periodicity, information |
| Report to owners' committee | Recipient obligation, periodicity, information |

Each channel uses evidence of information actually supplied
through that channel.

Complete disclosure to owners does not establish complete
organizational reporting. Reporting to one organization does
not establish reporting to the other.

**Neutral review question:**

If fee standards have been disclosed but common-property revenue
has not, or if the owners' assembly has received a report but
the owners' committee has not, is full Article 943 performance
established?

**Counterexamples and boundaries:**

| Single changed condition | Corresponding finding |
| --- | --- |
| All information complete | Affirmative |
| Only fee items incomplete | Negative |
| Only fee standards incomplete | Negative |
| Only common-property revenue incomplete | Negative |
| Only maintenance-fund information unresolved | Unknown |
| Other applicable information unresolved | Unknown |
| Only disclosure periodicity insufficient | Negative |
| Only disclosure method unreasonable | Negative |
| Only disclosure method unresolved | Unknown |
| Only organizational reporting periodicity insufficient | Unmet |
| Only organizational reporting periodicity unresolved | Undetermined |
| Only organizational reporting revenue information incomplete | Unmet |
| Recipient obligation unresolved | Undetermined |
| Recipient obligation established not to be triggered | Not triggered |

**Other reasonable interpretations and review issues:**

- Disclosure intervals depend on applicable requirements
  and contractual arrangements. No universal monthly,
  quarterly or annual interval is imposed.
- Online or offline disclosure methods require assessment
  of owners' practical access to information.
- Where the owners' assembly or committee has not been formed,
  substitute reporting channels, deferred performance and
  other applicable requirements may require legal review.
- Nonexistence alone is not converted into
  `recipientRequired = no`. An unresolved legal assessment
  remains `unknown`.

No right to withhold fees, fee-reduction ratio, termination right
or damages amount is directly inferred from Article 943.

Theorems: `art943_information`, `art943_rules`,
`art943_recipient_boundary`, `art943_information_cases`,
`art943_channel_cases`.

### Comparing the five paragraphs with the structured records

The [Civil Code, Articles 941–943](https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250312_1958939.html), was adopted on 28 May 2020 and took effect on 1 January 2021. The article-by-article checks (NormVerify) compare the full quotation, actor, type of rule and operative clauses for each paragraph. The table explains how shortened fields are read.

| Provision | Comparison | Example of a detectable change |
| --- | --- | --- |
| 941(1) | Check the service area, the specific work delegated and both categories of recipients. The provider remains responsible to the owners for that work. | Substitute the delegate for the provider or for the owners. |
| 941(2) | Check the two prohibitions separately. The first structured clause shortens the scope to “全部物业服务”. The full quotation ties that scope to the services the provider owes. | Require both forms of delegation at once or omit the split transfer. |
| 942(1) | Check the service area separately, then the agreement, property use, common areas, order and reasonable measures for personal and property safety. | Drop landscaping, the requirement of reasonable measures or property safety. |
| 942(2) | Keep the area, open list of violations and timing. Check intervention, reporting to the competent authority and assistance. | Redirect reports to the owners’ assembly or omit assistance. |
| 943 | Match the abbreviated “服务事项” to “服务的事项”. Compare nine express information fields and check the open list, periodic disclosure to owners and reporting to both organizations. | Drop fee rates, offer disclosure and reporting as alternatives or omit the owners’ committee. |

When fee rates are missing under Article 943, the remaining items can still be identified and the comparison finds a different list. An unrecognized reformulation remains unresolved. For Article 941(2), the abbreviated field alone cannot establish the scope of the provider’s obligations. That assessment requires the full text and the contract facts. The checks leave contract validity and the reporting interval open.

### 7. Complete theorem mapping

All names below have the prefix
`CnLaw.Semantics.PropertyDelegation.`.

| Theorem | Verified proposition represented |
| --- | --- |
| `both_yes_iff` | Affirmative conditions for three-valued conjunction |
| `checkWhen_met_iff` | Necessary and sufficient conditions for conditional satisfaction |
| `checkWhen_boundary` | Universal non-trigger and unresolved-trigger boundaries |
| `art941_rules` | Specialized responsibility and arrangement-wide prohibition |
| `art941_split_preserves_responsibility` | Split total delegation preserves the particular responsibility |
| `art941_cases` | Delegation, recipient and missing-evidence cases |
| `art942_safety` | Personal and property safety measures |
| `art942_individual` | Independent stopping, reporting and assistance duties |
| `art942_rules` | Universal rules for both paragraphs of Article 942 |
| `art942_response_boundary` | Universal outside-area and non-violation boundaries |
| `art942_service_cases` | Single-variable maintenance and safety counterexamples |
| `art942_response_cases` | Single-variable unlawful-conduct response counterexamples |
| `art943_information` | Completeness of listed and other applicable information |
| `art943_rules` | Separate owner disclosure, assembly reporting and committee reporting |
| `art943_recipient_boundary` | Unresolved and non-triggered recipient boundaries |
| `art943_information_cases` | Inadequate and unresolved information cases |
| `art943_channel_cases` | Disclosure and reporting performance counterexamples |

Coverage registration uses `art941_rules`, `art942_rules`
and `art943_rules`, one representative theorem per article.

### 8. #1864 source, reading and actual model associations

This architecture revision follows public head `2dd960b3096f739f3bc180291f53ff777b5148c8`
and the verification interfaces at `b87ece69ba37b53ddc4fd0ae3b78a38a76542f92`.
All original theorems, counterexamples, unresolved-evidence branches and
alternative interpretations above are retained without changing their premises,
conclusions or calculations.

- `source941First` / `source941Second`, `source942First` / `source942Second`,
  `source943` (the sole paragraph of Article 943), and `source285First` all use
  `cn_03_001` with edition key `2020-05-28`; the effective date remains
  `2021-01-01`. These dates are distinct: `NormSemanticsPilot.civilCode` and
  the immediately following effective-date check in
  `CnLaw/Generated/CivilCommercial/NormVerify.lean` at fixed main
  `b87ece69ba37b53ddc4fd0ae3b78a38a76542f92` confirm them separately.
  All six quotations were checked paragraph by paragraph against the official
  Civil Code text linked above. `source285First` is contextual support for Article 943:
  Article 285(1) separately requires acceptance of owner supervision and timely
  replies to inquiries. This topic does not adjudicate that separate reply duty,
  equate supervision with completed disclosure/reporting, or substitute supervision
  of a delegate for Article 941 responsibility to owners.
- `reading941First`, `reading941Second`, `reading942First`, `reading942Second`
  and `reading943` record literal and systematic interpretation, scope,
  modeling assumptions and external findings. The two paragraphs of Articles
  941 and 942 are related provisions, not substitute conditions.
  Part XIV, item 3 of Fa Shi [2020] No. 17 expressly deletes former Articles 2
  and 3, among others. The decision remains historical amendment context as
  explained above; no invented pending identifier or operative provision is introduced.
- `specialResponsibilityModel`, `thirdPartyModel`, `totalProhibitionModel`,
  `servicePerformanceModel`, `safetyMeasuresModel`, `violationTriggerModel`,
  `violationResponseModel`, `informationCompletenessModel`, `ownerDisclosureModel`
  and `organizationReportModel` use the actual original functions as `expected`,
  thereby associating their input structures, intermediate judgments and original
  theorem propositions. `art941RuleStatementModel`, `art942RuleStatementModel`
  and `art943RuleStatementModel` carry the complete original universal representative
  propositions, proved by reusing the original proofs in `art941_bound_rule_statement`,
  `art942_bound_rule_statement` and `art943_bound_rule_statement` respectively.

| Express statutory enumeration | Actual model and its `EnumerationMapping` (suffix `Mapping`) | Role |
| --- | --- | --- |
| 941(1) Professional service organization and other third party | `delegationRecipients` | Non-action (recipient) |
| 941(2) Total and split total delegation | `prohibitedArrangements` | Action |
| 942(1) Repair, upkeep, cleaning, greening, operation/management, basic-order maintenance and reasonable protective measures | `serviceActions` | Action |
| 942(1) Personal and property safety interests | `safetyInterests` | Non-action (protected interest) |
| 942(2) Public security, environmental protection, fire safety | `listedViolationDomains` | Non-action (open examples of domains) |
| 942(2) Stopping, reporting and assistance | `responseActions` | Action |
| 943 Listed information (operation and revenue phrase maps to two fields) | `listedInformation` | Non-action (information object) |
| 943 Owners, owners' assembly and owners' committee | `disclosureChannels` | Non-action (recipient) |
| 943 Disclosure and reporting | `disclosureActions` | Action |

Each of the nine mappings refers to its exact actual list model, with canonical
terms from the same edition and paragraph. `Recipient.notThirdParty`,
`Recipient.unknown`, `OverallArrangement.notTotalDelegation` and
`OverallArrangement.unknown` are negative or unresolved evidence contrasts,
not invented statutory items. Other applicable information remains represented
by `otherApplicableInformation`; violation domains remain open, and the new
list does not restrict `coveredViolation` to three domains. `Fact`, `DutyCheck`,
generic conjunction and conditional evaluation, their purely logical theorems,
and synthetic all-affirmative fixtures are non-normative auxiliaries; actual
legal judgments are associated with models.

`arrangementActionAdapter`, `serviceActionAdapter`, `responseActionAdapter` and
`disclosureActionAdapter` are source-bound shared action adapters. The shared
vocabulary is an abstract conceptual layer: repair, upkeep, cleaning and greening
remain distinct topic duties even when abstracted to management, and split total
transfer records division and assignment concepts. The abstract lists do not
establish authorization, synonym substitution, execution order or legal effects.

Additional regression and evidence-bridge theorems:

| Theorem (same namespace as above) | Review subject |
| --- | --- |
| `art941_bound_slices` | Both listed third-party recipients and prohibited arrangements enter the original judgments |
| `art942_service_slice` | Universal: conjunction of evidence for seven actions equals the original eight-condition performance check |
| `art942_safety_slice` | Universal: the two protected interests correspond to the original reasonable-measures check |
| `art942_response_slice` | Universal: the listed response conjunction and independent checks equal the original functions |
| `art943_information_slice` | Universal: listed information plus the open residual equals the original ten-condition completeness check |
| `art943_channel_slice` | Universal: each channel's action and assessment correspond to the original disclosure and reporting functions |
| `art943_independent_channel_case` | Adequate disclosure and assembly reporting do not cure deficient or unresolved committee reporting |

All original alternative readings and open review issues remain: nominal versus
substantive management, reasonable measures versus accident outcomes, actual
cessation versus reasonable action, method and interval of reporting, and
substitute channels for unformed organizations require external assessment.
Structural conformance is not adoption of a legal interpretation.


### v3 supplement: Connecting the express domains in Article 942(2) to actual violation findings

`listedViolationDomains` and its existing `listedViolationDomainsMapping` retain
only the express terms for public security, environmental protection and fire
safety. Neither the open-ended wording nor any other domain is invented as a
listed item. The new `ViolationDomainFindings` records external findings of
actual violations for the same conduct in each listed domain and in
`otherApplicable` (other unlawful conduct covered by applicable law).
All four findings concern actual legal violations, not domain membership or an
administrative penalty label. Fire-safety-related conduct, for example, is not
necessarily unlawful. A negative finding must be externally established;
unassessed matters are unknown, and the residual must not default to negative.
The applicable legal scope of other domains remains an external assessment.

Actual evaluation chain: `listedViolationDomains.expected` is mapped through
`domainViolationFinding` to the respective external findings, then supplemented
by `otherApplicable`. `domainCoveredViolation` evaluates their three-valued
existential combination: any affirmative finding suffices, all negative
findings are required for a negative result, and otherwise the result is unknown.
`violationEvidenceForDomains` replaces only the original `coveredViolation`
field with that combined finding, preserving location, timely and reasonable
stopping, competent administrative reporting and assistance findings.
`violationResponseForDomains` then actually invokes the original
`violationResponse`, rather than merely returning a domain list.
The old aggregate input is neither an extra prerequisite nor an override of the
new findings. The original five-field interface, theorems, conditions and legal
effects remain unchanged. The converted evidence can also be supplied to each
of the three original independent response checks.
`domainViolationFindingModel`, `domainCoveredViolationModel`,
`violationEvidenceForDomainsModel` and `violationResponseForDomainsModel`
bind the actual functions to the same versioned source and `reading942Second`.

Neutral review question: Does classification as fire-safety-related conduct
alone trigger the three response duties without an established violation?
Where other covered unlawful conduct is established but none of the three
listed domains yields a violation, can the express list alone exclude the
response duties? Disputed domain classification and applicability of relevant
laws or regulations remain matters for external assessment.

The following contrasts assume conduct in the service area and adequate
performance of all three response duties, except where noted:

| Public security violation | Environmental violation | Fire safety violation | Other applicable violation | Change or result |
| --- | --- | --- | --- | --- |
| No | No | No | No | Not triggered (domain membership is not a violation) |
| Yes | No | No | No | Met |
| No | Yes | No | No | Met |
| No | No | Yes | No | Met |
| No | No | No | Yes | Met; residual finding independently triggers the duties |
| Unknown | No | No | No | Undetermined |
| No | Unknown | No | No | Undetermined |
| No | No | Unknown | No | Undetermined |
| No | No | No | Unknown | Undetermined |
| Yes | Unknown | No | No | Met; uncertainty elsewhere does not erase an affirmative finding |
| Unknown | Unknown | Unknown | Yes | Met |
| No | No | No | Yes | Only location changed to no: not triggered; to unknown: undetermined |
| No | No | No | Yes | Only stopping, reporting or assistance changed to no: unmet; assistance to unknown: undetermined |

New theorems (same namespace): `art942_domain_response_iff` (universal actual
response conditions), `art942_domain_response_preserved` (equal aggregates
preserve all four response outcomes), `art942_domain_legacy_coverage` (each
original input has a representable combination; an existential logical witness,
not a finding of actual domain facts), `art942_domain_selection_cases`
(selection of distinct external findings by typed domain), and
`art942_domain_response_cases` (the contrasts above).
All prior disagreements and review boundaries remain; no coercive administrative
power, damages, joint liability or new exemption condition is inferred.
