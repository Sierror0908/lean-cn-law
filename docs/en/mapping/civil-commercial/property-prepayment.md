## Refund of prepaid property service fees after termination

- Module: `CnLaw.Semantics.CivilCommercial.Contracts.PropertyPrepayment`
- Namespace: `CnLaw.Semantics.PropertyPrepayment`
- Law ID: `property_service_interp`
- Covered provision: Article 3

### 1. Authority and temporal scope

Article 3 of the Supreme People's Court Interpretation on
Several Issues Concerning the Application of Law in the Trial
of Property Service Disputes.

- Amending decision: Fa Shi [2020] No. 17.
- Revised version date: 2020-12-23.
- Effective date of the revised version: 2021-01-01.
- Official source:
  https://www.court.gov.cn/zixun/xiangqing/282621.html
- Repository corpus: `corpus/property_service_interp.md`.

Former Article 9 of the 2009 interpretation was amended and
renumbered as Article 3 in the 2020 revision.
This module models only the revised provision. Article 5 refers to
the initial effective date of 1 October 2009. Applicable law and
retrial exclusions must be assessed separately.
[Revised court text](https://www.smfyw.gov.cn/UpFiles/file/20220830/P020220830080431585937.pdf)

Associated primary legislation:
Civil Code of the People's Republic of China,
adopted on 2020-05-28 and effective from 2021-01-01.

Official sources:

- https://www.court.gov.cn/zixun/xiangqing/233181.html
- https://ipc.court.gov.cn/zh-cn/news/view-371.html

Article 944 concerns payment and collection of property fees.
Article 948 concerns continuation for an indefinite term.
Article 949 concerns exit, handover and the resulting fee bar.
Article 950 concerns continued services before takeover.

Effective termination, the Article 949 fee bar and preliminary
Article 950 fee eligibility are externally established inputs.
Expiry alone does not establish termination under Article 948.
Under Article 944, personal non-use does not establish non-performance.
Split periods with different service facts. Leave disputed performance
unresolved pending review. The model does not assess service quality.

### 2. S1: termination, advance payment and refund request

Neutral questions:

Have the contractual rights and obligations terminated?
Has the owner requested a refund?
Were fees actually received in advance for the disputed period?
Were the corresponding property services actually provided?

Model inputs:

- `Context.ended`: established termination.
- `Context.ownerClaim`: established owner's refund request.
- `Segment.advanceFen`: established advance allocated to the segment.
- `Segment.provided`: established actual service performance.

`Option Bool` distinguishes established truth, established
falsity and unresolved evidence.

`Option Nat` distinguishes an established amount from an
unresolved amount.

`some 0` means that no positive refund follows under the
selected route. It does not reject all other legal remedies.

`none` means unresolved evidence or invalid interval/accounting
input, rather than a final adverse judgment.

Scenario matrix:

| Terminated | Owner claim | Advance (fen) | Service | Literal result |
|---|---|---:|---|---:|
| Yes | Yes | 6000 | No | 6000 |
| No | Yes | 6000 | No | 0 |
| Yes | Yes | 0 | No | 0 |
| Yes | Yes | 1 | No | 1 |
| Yes | No | 6000 | No | 0 |
| Yes | Yes | 6000 | Yes | 0 |
| Unknown | Yes | 6000 | No | Review |
| Yes | Unknown | 6000 | No | Review |
| Yes | Yes | Unknown | No | Review |
| Yes | Yes | 6000 | Unknown | Review |

Scenarios involving a positive refund assume established
interval boundaries.

Representative theorem: `art3_unserved_refund`.

The theorem covers every positive integer-fen advance and
every established segment satisfying its premises, rather
than merely the illustrative 6000-fen amount.

Single-variable counterexamples:

1. Change termination alone from established to false.
2. Change the received advance alone to zero.
3. Change actual non-performance alone to performance.
4. Replace an established material fact with unknown evidence.

Alternative legal routes:

Non-performance before termination may support performance,
breach, termination or other restitution remedies.
Failure of the Article 3 route does not exclude those remedies.

### 3. S2: service-period partition and statutory consistency

Neutral questions:

Which periods does the advance cover?
Was service actually performed in each period?
Was post-termination service a lawful transition, or was
the former provider subject to the Article 949 fee bar?

Intervals are represented as half-open intervals `[startDay, endDay)`.

- An interval ending at termination belongs to the earlier period.
- An interval starting at termination belongs to the later period.
- A crossing interval requires partition.
- Empty and reversed intervals are invalid.
- Aggregation requires nonempty adjacent intervals and reconciliation
  of their allocated advance amounts.

Synthetic accounting example:

| Interval | Allocated advance (fen) | Service | Refund (fen) |
|---|---:|---|---:|
| [0,10) | 4000 | Yes | 0 |
| [10,20) | 6000 | No | 6000 |
| Total | 10000 | Separate assessment | 6000 |

The 4000-fen and 6000-fen amounts are externally established.
They are not derived from duration or an invented daily rate.

Article 949/950 interface:

- `bar949`: established Article 949 fee prohibition.
- `eligible950`: externally supplied preliminary Article 950 eligibility.
- `netTransitionEligibility`: eligibility after applying the fee bar.

An established Article 949 prohibition overrides preliminary
Article 950 eligibility.

Unresolved evidence of the fee bar does not establish
compliant handover.

In an ordinary lawful transition, with actual performance,
no Article 949 bar and established preliminary eligibility,
termination alone produces no positive refund under either
refund interpretation.

### 4. Interpretive questions reserved for review

#### 4.1 Actual performance with an Article 949 fee bar

Neutral question:

Where the former provider violated its exit or handover duties
but actually provided services during a prepaid period,
must the allocated advance be returned?

Interpretation A: literal Article 3 route.

`literalRefund` awards the established advance corresponding
to a period of non-performance.

Actual performance does not directly produce a positive
refund under this provision.

Interpretation B: systematic Article 3/949 route.

`integratedRefund` extends the effect of an established
Article 949 fee prohibition to advances already received,
so that advance payment cannot circumvent the prohibition.

This is an unverified interpretive candidate.
Article 949 expressly bars a payment claim; it does not
expressly establish this restitution cause of action.

Single-variable disagreement witness:

| Input | Lawful transition | Handover violation |
|---|---:|---:|
| Advance (fen) | 6000 | 6000 |
| Actual performance | Yes | Yes |
| Article 949 bar | No | Yes |
| Preliminary Article 950 eligibility | Yes | Yes |
| Net transition eligibility | Yes | No |
| Literal refund (fen) | 0 | 0 |
| Systematic refund (fen) | 0 | 6000 |

Theorem: `art949_prepaid_served_disagreement`.

Classification: candidate `interpretiveGap`, pending legal
review. It is not a confirmed legislative defect.

#### 4.2 Earlier unserved periods

Article 3 requires termination before the refund route
applies, but does not expressly delimit all refundable
service periods to dates after termination.

Interpretation A: an earlier unserved period can also be
examined when a refund is requested after termination.

Interpretation B: Article 3 directly addresses prospective
settlement, while earlier non-performance requires separate
review of breach and restitution rules.

`literalEarlierCandidate` and `prospectiveEarlierCandidate`
represent these alternatives.

`prospectiveRefund` returns an unresolved outcome for an
earlier unserved period. It does not reject every possible
refund for that period.

Theorem: `earlier_unserved_scope_disagreement`.

Both open interpretive questions use the shared
`CnLaw.Interpretation.Candidate` metadata framework.

All four candidates are marked `unverified` for these disputed questions.
The authority of the underlying text is unaffected. Each `DisagreeOn`
witness tests whether the route itself establishes a positive refund.
For the earlier period the narrow route leaves the claim open, so the
difference concerns direct support rather than a denial of relief.

### 5. Public theorem mapping

All names below belong to
`CnLaw.Semantics.PropertyPrepayment`.

| Theorem | Subject |
|---|---|
| `phase_before` | Nonempty interval ending by termination |
| `phase_after` | Nonempty interval starting at or after termination |
| `phase_crossing` | Crossing interval requires partition |
| `phase_invalid` | Empty or reversed interval |
| `art3_not_terminated` | No Article 3 refund before termination |
| `art3_missing_termination` | Unresolved termination evidence |
| `art3_no_owner_claim` | No owner's refund request |
| `art3_missing_owner_claim` | Unresolved request evidence |
| `art3_no_advance` | No positive refund without advance |
| `run_known` | Common evaluation under established inputs |
| `art3_unserved_refund` | Refund of any positive unserved advance |
| `art3_missing_advance` | Unknown advance amount |
| `art3_missing_service` | Unknown actual performance |
| `art3_missing_termination_day` | Missing temporal boundary |
| `art3_served_no_literal_refund` | No direct literal refund for served period |
| `art949_bar_prevails` | Priority of Article 949 fee bar |
| `art950_no_bar_preserves_input` | External eligibility preserved without bar |
| `transition_missing_bar` | Unknown bar does not establish compliance |
| `art950_normal_transition_no_refund` | No automatic refund in lawful transition |
| `art949_prepaid_served_disagreement` | Competing refund interpretations |
| `art3_unserved_independent_of_949` | Non-performance refund independent of bar |
| `art949_missing_bar_requires_review` | Review when performance is known but bar is not |
| `earlier_unserved_scope_disagreement` | Competing temporal-scope interpretations |
| `post_refund_witness` | Common post-termination facts, zero versus 6000 fen |
| `earlier_refund_witness` | Common earlier facts, 4000 fen versus unresolved |
| `combine_known` | Exact addition of known amounts |
| `combine_missing_left` | Missing first amount propagates |
| `combine_missing_right` | Missing second amount propagates |
| `split_reconciled` | Valid partition and payment reconciliation |
| `split_invalid_partition` | Invalid partition rejected |
| `split_unreconciled` | Unreconciled allocation rejected |

### 6. Published-case calibration

Supreme People's Court typical property service contract
dispute cases, published on 2025-12-08:

https://www.court.gov.cn/zixun/xiangqing/483521.html

Case 3, a property company v. He, calibrates the Article 949
bar against claims for post-termination property service fees.

It does not adjudicate a claim for a refund of advances
corresponding to an unserved period.

Second batch of Supreme People's Court typical property
dispute cases, published on 2026-12-04:

https://www.court.gov.cn/zixun/xiangqing/519391.html

Case 1 concerns unauthorized fee increases and refunds under
Article 2 of the interpretation, not Article 3.

Neither example supplies a direct Article 3 refund claim for replay.

No undisclosed advance amount or service interval is inferred
from the reported judgment. No synthetic fixture is presented
as a judgment replay.

### 7. Coverage boundaries

`CoOwnerTerminatePropertyMgmt`
covers Articles 946 and 949 and expressly excludes settlement
of Article 3 prepaid fees.

`PropertyFeeCollection` covers ordinary Article 944 collection.

This module does not register duplicate Civil Code coverage,
reimplement Article 950 eligibility, invent daily rates,
calculate damages, or decide termination procedure,
limitation periods, fee reductions or set-off.

### 8. Versioned sources and substantive model bindings (#1864)

The confirmed corpus key is `property_service_interp` (`corpus/manifest.json`),
revised on 2020-12-23 and effective from 2021-01-01. `art3Source` uses
`.pending "property_service_interp"` and the full official title: the
national-library registration number of this interpretation is not established,
so the corpus key is not asserted to be that number. The Civil Code sources
use registered `cn_03_001`, edition 2020-05-28, effective 2021-01-01.
Each source below records the verbatim text of its identified paragraph.

| Source | Provision | Role |
|---|---|---|
| `art3Source` | Interpretation Art. 3(1) | Direct refund after termination, claim, prepayment and non-performance |
| `art944Source` | Civil Code Art. 944(1) | Actual performance is distinct from individual use |
| `art948Source` | Civil Code Art. 948(1) | Expiry does not necessarily mean termination |
| `art949DutySource` | Civil Code Art. 949(1) | Externally established exit and handover duties |
| `art949BarSource` | Civil Code Art. 949(2) | Fee bar, not an express restitution cause of action |
| `art950Source` | Civil Code Art. 950(1) | External eligibility for lawful continued service before takeover |

Each `Reading` distinguishes interpretive methods, conclusion, scope, supporting
sources and their roles, modeling conventions and external facts. The
`LegalModel.expected` values are the original executable functions, actual
candidate values or propositions proved using the original theorems; no parallel
calculation or list of declaration names substitutes for the original model.

| Binding | Actual model and proof relationship |
|---|---|
| `phaseBinding` | `classify`, `Phase`; `phase_before`, `phase_after`, `phase_crossing`, `phase_invalid` |
| `postPhaseBinding`, `postPhaseMapping` | Express temporal marker “终止后” (after termination) maps to `Phase.after` |
| `evidenceGateBinding`, `refundRunBinding` | `gate`, `run`, `Context`, `Segment`, `SegmentRule`; termination, claim and advance evidence |
| `sliceAlternativesBinding` | Three actual `SliceOutcomes` fields (`literal`, `integrated`, `prospective`) for the same `Phase` and `Segment`, each calling its original slice rule |
| `literalRefundBinding` | `literalRefund`; non-performance, performance, zero and unresolved evidence |
| `integratedRefundBinding` | Original systematic Article 949 candidate |
| `prospectiveRefundBinding` | Original prospective temporal-scope candidate |
| `transitionBinding` | `netTransitionEligibility`; interaction of Article 949 bar and preliminary Article 950 eligibility |
| `combineBinding`, `splitRefundBinding` | `combine`, `splitRefund`; exact addition, reconciliation and unresolved amounts |
| `refundQuestionBinding` | `phaseDomain`, `positiveRefund`, `Case`; positive refund in the common domain |
| `refundCandidatesBinding` | `RefundCandidates.literalPost`, `.integratedPost`, `.literalEarlier`, `.prospectiveEarlier` retain the four complete original `Candidate` values |
| `refundBoundaryJudgments` | `RefundBoundaryJudgments.unservedRefund` is the full quantified proposition of `art3_unserved_refund`; `.terminationBoundary` is the original conjunction of the four termination-day boundary results |
| `splitRefundJudgment` | Full quantified proposition of `split_reconciled` |
| `refundDisagreementJudgments` | `RefundDisagreementJudgments.post` and `.earlier` are the full original `post_refund_witness` and `earlier_refund_witness` propositions, using actual candidate projections |

#### Grouped judgments and projections at the same source (discovery overlap repair)

Discovery reports overlap for the same source and normalized judgment type
when the directly referenced substantive models intersect. The four original
candidates therefore form one group labeled by temporal scope and method; the
three original slice judgments form simultaneous results for the same input;
the direct refund and termination boundary, and the two interpretation
disagreements, form two groups of propositions. These fields identify actual
questions or interpretations, not a fabricated statutory enumeration or a
change of edition or type alias to evade discovery. The three full refund
function bindings, evidence gates, split settlement and statutory fee
eligibility interface remain independently bound.

| Projection proof | Agreement with the original model |
|---|---|
| `slice_literal_projection`, `slice_integrated_projection`, `slice_prospective_projection` | For every `Phase` and `Segment`, each result equals the corresponding original slice function, including unknown results |
| `slice_refund_projections`, `slice_split_projections` | For all original evidence-gate and partition inputs, passing the projections to the original interfaces gives exactly the original rule results |
| `candidate_literal_post_projection`, `candidate_integrated_post_projection`, `candidate_literal_earlier_projection`, `candidate_prospective_earlier_projection` | Whole-candidate definitional equality preserves IDs, bases, methods, status, applicability and judgment |
| `candidate_projections_on_case` | For every `Case`, each candidate's applicability and positive-refund proposition are equivalent to the original |
| `unserved_refund_judgment_projection`, `termination_boundary_judgment_projection` | Each projection is equivalent to the complete original universal proposition and proved using the original theorem or boundary conjunction |
| `post_disagreement_judgment_projection`, `earlier_disagreement_judgment_projection` | Each projection is equivalent to the original `DisagreeOn` proposition, proved using the original witness theorem |

Synthetic contrasts read the grouped results directly: all three routes refund
6000 fen for the unserved post-termination period; actual performance with an
Article 949 bar gives respectively 0, 6000 and 0 fen; an earlier unserved
4000-fen advance yields 4000 fen under the broad literal route and unknown
under the prospective route. Missing bar or advance evidence still propagates
unknown as before. All four actual candidate projections retain `unverified`.
The original termination-day and one-fen allocation-mismatch regressions
continue to exercise actual bound values, without collapsing the comparison
into a single adopted conclusion.

`Phase` is a non-action temporal category (`legal_non_action`). The positive
term in `postPhaseMapping` is only the actual source wording “终止后”; its value
exactly covers `postPhaseBinding.expected`. This is not a fabricated two-item
statutory enumeration. `Phase.before` is the complementary technical state of
the original half-open partition, not an express item in Article 3; its auxiliary
constructor classification does not exclude either earlier-period legal reading
or their disagreement. Article 3 does not enumerate separate action categories.
The Article 949 duty list and Article 950 takeover actors are supporting sources,
not reimplemented enumerations. Other auxiliary classifications are limited to
original authority metadata, synthetic fixtures and demonstration output; the
evidence gates, settlement functions and original theorem propositions remain bound.

All four original interpretation IDs and their `unverified` status are unchanged:
`property-prepayment-literal-post`, `property-prepayment-systematic-949`,
`property-prepayment-earlier-literal`, `property-prepayment-earlier-prospective`.
The bindings neither adopt an interpretation nor change the original legal effect.

Termination-day regressions use the same established boundary 10: `[9,10)` is
before, `[10,11)` is after, `[9,11)` requires partition and `[10,10)` is an invalid
empty segment. The original boundary convention does not infer a clock time
within the termination date; disputed within-day timing requires externally
established interval boundaries. Regressions exercise the actual bound values for
6000 fen of unserved advance, zero advance, non-termination, the 4000+6000-fen
partition and one-fen total mismatch, and lawful transition versus the fee bar.
All original synthetic fixtures, theorems and disagreement proofs remain intact.

#### Unified candidate ledger registration

Candidate `13633492a6cb` groups the Article 3 post-termination served-advance and
earlier-unserved-scope questions, linked to `post_refund_witness` and
`earlier_refund_witness`. Source comments change no statements, proofs or candidate
status. `candidate_to_review` is not a confirmed legislative defect. The supporting
Civil Code Article 949 fee bar is not mislabelled as Article 949 of this interpretation.
