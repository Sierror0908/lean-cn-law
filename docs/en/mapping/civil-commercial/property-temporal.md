## Property Service Interpretation: Temporal Effect and Retrial Exclusion

### 1. Legal sources and versions

- Corpus key / pending source key: `property_service_interp` (not a registered national-catalog ID).
- Title: SPC Interpretation on the Application of Law
  in Property Service Disputes.
- Coverage: Article 5, paragraphs 1 and 2.
- Original interpretation: SPC Interpretation on the Specific Application of Law
  in Property Service Disputes (最高人民法院关于审理物业服务纠纷案件具体应用法律若干问题的解释),
  Fa Shi [2009] No. 8, adopted on 2009-04-20, effective on 2009-10-01,
  formerly Article 13.
- Amendment: Fa Shi [2020] No. 17,
  adopted on 2020-12-23, promulgated on 2020-12-29,
  effective on 2021-01-01.
- Fixed corpus: `corpus/property_service_interp.md`.
- Lean module:
  `CnLaw.Semantics.CivilCommercial.Contracts.PropertyTemporal`
- Theorem namespace: `CnLaw.Semantics.PropertyTemporal`.

Official sources:

1. Original interpretation:
   https://www.court.gov.cn/zixun/xiangqing/67.html
2. Amendment decision:
   https://www.court.gov.cn/zixun/xiangqing/282621.html
3. Civil Code of the People's Republic of China:
   https://www.court.gov.cn/zixun/xiangqing/233181.html
4. SPC Provisions on the Temporal Effect of the Civil Code,
   Fa Shi [2020] No. 15:
   https://www.court.gov.cn/shenpan/xiangqing/282051.html

The corpus records 2021-01-01 as
the effective date of the amended version.

Former Article 13 became Article 5 through renumbering.
It retained the original commencement date, 2009-10-01.

The amended version's effective date does not replace
the exclusion threshold specified by Article 5.

### 2. Provision-to-model mapping

| Provision | Normative summary | Lean definitions | Representative theorem |
|---|---|---|---|
| Article 5(1) | Original commencement on 2009-10-01 | `originalEffective` | `effective_dates_distinct` |
| Article 5(2) | Exclusion for pre-commencement final judgments followed by specified retrial procedures | `qualifies`, `routeAt`, `art5` | `art5_excluded_iff` |
| Amendment commencement clause | Amended text effective on 2021-01-01 | `revisedEffective`, `textPeriodAt` | `revised_period_iff` |
| Main-law temporal coordination | Absence of the property-specific exclusion does not establish an applicable substantive legal basis or text version | `preCodeFinalFlag`, `meritsGate` | `merits_gate_iff` |

These are normative summaries rather than verbatim quotations.
The official Chinese texts and fixed corpus control.

### 3. S1: Finality-date boundary

#### Neutral question

If a judgment became final on either 2009-09-30
or 2009-10-01, and the party applied for retrial on
2009-10-02, would Article 5(2) trigger its exclusion?

#### Scenarios

| Finality | Application for retrial | Supervisory retrial decision | Result |
|---|---|---|---|
| 2009-09-30 | 2009-10-02 | Established absence | `excluded` |
| 2009-10-01 | 2009-10-02 | Established absence | `notTriggered` |

The counterexample changes only the finality date.

Finality before commencement is represented by a strict
less-than comparison. Finality on the commencement day
does not satisfy that constituent condition.

`notTriggered` means only that this exclusion does not
trigger. It does not establish positive applicability.

#### Theorems

- `CnLaw.Semantics.PropertyTemporal.art5_excluded_iff`
- `CnLaw.Semantics.PropertyTemporal.final_on_or_after_not_triggered`
- `CnLaw.Semantics.PropertyTemporal.s1_finality_boundary`

#### Other reasonable interpretations

Legal finality may depend on when the judgment actually
acquired legal effect, rather than the date written on
the judgment document.

The model requires an externally verified legal finality
date. It does not infer that date from document preparation,
pronouncement, service or enforcement.

### 4. S2: Two retrial routes and the amended version

#### Neutral question

For a case finally adjudicated before 2009-10-01,
does Article 5 exclude the interpretation when either
a party's application for retrial or a decision to retry
under adjudication supervision occurs before, on,
or after commencement?

#### Party's application for retrial

The finality date is fixed at 2009-09-29.

| Application | Supervisory retrial decision | Result |
|---|---|---|
| 2009-09-30 | Established absence | `notTriggered` |
| 2009-10-01 | Established absence | `excluded` |
| 2009-10-02 | Established absence | `excluded` |

#### Decision to retry under adjudication supervision

The finality date is fixed at 2009-09-29.

| Application | Supervisory retrial decision | Result |
|---|---|---|
| Established absence | 2009-09-30 | `notTriggered` |
| Established absence | 2009-10-01 | `excluded` |
| Established absence | 2009-10-02 | `excluded` |

Each comparison changes only the date of the relevant
procedural event.

The two procedural routes are independently sufficient.
They are not cumulative requirements.

The application date is not the date of a retrial order.
The supervisory retrial decision date is not the date
of a judgment delivered upon retrial.

#### Theorems

- `CnLaw.Semantics.PropertyTemporal.application_sufficient`
- `CnLaw.Semantics.PropertyTemporal.supervision_sufficient`
- `CnLaw.Semantics.PropertyTemporal.event_before_not_triggered`
- `CnLaw.Semantics.PropertyTemporal.s2_application_boundary`
- `CnLaw.Semantics.PropertyTemporal.s2_supervision_boundary`
- `CnLaw.Semantics.PropertyTemporal.s2_independent_routes`

### 5. Parallel readings and distinguishing counterexamples

#### 5.1 Whether commencement day is included

The primary model treats the interpretation as effective
from the commencement day itself.

The relevant procedural date must therefore be on or
after 2009-10-01.

The alternative `strictAfterDiagnostic` models a literal
reading requiring the procedural date to be strictly
later than commencement.

Finality is fixed at 2009-09-30.
A supervisory retrial decision is established to be absent.

| Application | Primary model | Strict-after model |
|---|---|---|
| 2009-10-01 | `excluded` | `notTriggered` |
| 2009-10-02 | `excluded` | `excluded` |

This comparison exposes a linguistic boundary.
The two batches of cases in section 8 do not establish a split in practice.

It is not registered as a confirmed legislative defect.

Theorems:

- `CnLaw.Semantics.PropertyTemporal.strict_after_disagreement_iff`
- `CnLaw.Semantics.PropertyTemporal.strict_after_counterexamples`

Legal review queue. In `CnLaw.Kernel.Interpretation`, both
`inclusiveCandidate` and `strictAfterCandidate` are `unverified`.
They compare only affirmative exclusion under Article 5 using
the same `RetrialRecord` with known finality in `comparisonDomain`.
`art5_commencement_interpretation_divergence` proves `DisagreeOn` using the
first application scenario above. A difference on one route need
not affect the combined result if the other route independently
establishes exclusion.

#### 5.2 Whether amendment commencement resets the threshold

The primary model retains the date expressly specified
by Article 5: 2009-10-01.

`amendmentResetDiagnostic` compares the results produced
by incorrectly resetting the threshold to 2021-01-01.

| Finality | Application | Primary model | Reset-threshold model |
|---|---|---|---|
| 2020-12-31 | 2021-01-02 | `notTriggered` | `excluded` |
| 2009-09-30 | 2009-10-02 | `excluded` | `notTriggered` |

Each row changes only the selected legal threshold,
not the underlying case facts.

The reset-threshold model is not endorsed as an equally
supported legal interpretation. The original provision
and amendment decision support retention of the 2009 date.

Theorems:

- `CnLaw.Semantics.PropertyTemporal.effective_dates_distinct`
- `CnLaw.Semantics.PropertyTemporal.version_boundaries`
- `CnLaw.Semantics.PropertyTemporal.amendment_reset_counterexamples`

`resetCandidate` has status `counterfactual`.
`amendment_reset_disagreement` uses the first row in the same domain
to show how resetting the date changes exclusion.
`comparison_candidates_not_current` proves that none of the three
comparison candidates enters the current rule set.

### 6. Missing evidence and inconsistent chronology

`DayEvidence` distinguishes three states:

- `missing`: evidence is unavailable;
- `absent`: absence has been established;
- `known day`: the date has been verified.

| Scenario | Result |
|---|---|
| Finality-date evidence missing | `needsReview` |
| Application evidence missing, supervision established absent | `needsReview` |
| Supervision evidence missing, application established absent | `needsReview` |
| Both procedures established absent, finality date known | `notTriggered` |
| No final judgment established, but retrial event supplied | `needsReview` |
| Retrial event predates finality | `needsReview` |
| One qualifying route established, other route unknown | `excluded` |
| Version observation date missing | `needsReview` |

The two routes use three-valued aggregation.

An independently established qualifying route is sufficient
for exclusion. Otherwise, unresolved evidence requires review.
A definitive negative aggregate result requires both
routes not to trigger.

Aggregation is confined to the exclusion conditions of
Article 5. It does not adjudicate every procedural fact.

Dates are externally validated, order-preserving YYYYMMDD
integer keys. No date arithmetic or floating-point
calculation is performed.

Disputed ordering within the same calendar day requires
external factual verification.

Theorems:

- `CnLaw.Semantics.PropertyTemporal.route_excluded_iff`
- `CnLaw.Semantics.PropertyTemporal.merge_excluded_iff`
- `CnLaw.Semantics.PropertyTemporal.merge_not_triggered_iff`
- `CnLaw.Semantics.PropertyTemporal.missing_finality_needs_review`
- `CnLaw.Semantics.PropertyTemporal.missing_application_needs_review`
- `CnLaw.Semantics.PropertyTemporal.missing_supervision_needs_review`
- `CnLaw.Semantics.PropertyTemporal.no_retrial_not_triggered`
- `CnLaw.Semantics.PropertyTemporal.invalid_chronology_needs_review`
- `CnLaw.Semantics.PropertyTemporal.missing_version_date_needs_review`
- `CnLaw.Semantics.PropertyTemporal.evidence_examples`

### 7. Main-law and cross-provision consistency

#### 7.1 Temporal effect of the Civil Code

Article 1260 of the Civil Code and Fa Shi [2020] No. 15
use the commencement date 2021-01-01.

Article 5 of Fa Shi [2020] No. 15 excludes the Civil Code when
a judgment became final before its commencement and a party
applies for retrial or a retrial is ordered under adjudication
supervision. That provision does not expressly require the
procedural event to occur after commencement.

That restriction is distinct from Article 5 of the
property service interpretation.

Example:

- Finality: 2020-12-31.
- Application for retrial: 2021-01-02.
- Property-specific Article 5: `notTriggered`.
- Pre-Civil-Code finality premise: `some true`.

`preCodeFinalFlag` provides only the date-based premise.
It does not reimplement the Civil Code temporal rules.

The existing main-law models remain responsible for
their own temporal-effect decisions:

- `CnLaw.Semantics.CivilCodeTimeEffect.resolveGeneral`
- `CnLaw.Semantics.CivilProcedureAndCompensation.ordinaryTimeBasis`

Unknown retrial facts must not be converted into a
known procedural stage. Unknown finality dates must not
be converted into Boolean false.

#### 7.2 Coordination with Articles 1–4

Article 5 operates as a temporal exclusion layer.

| Article 5 result | Verified legal and version basis | Downstream result |
|---|---|---|
| `excluded` | Any | `blockedByArt5` |
| `needsReview` | Any | `needsReview` |
| `notTriggered` | Missing | `needsReview` |
| `notTriggered` | Unavailable | `legalBasisUnavailable` |
| `notTriggered` | Available | `reviewMerits` |

`reviewMerits` permits further examination of the
substantive constituent conditions only.

It does not establish a right, a valid claim,
or an entitlement to a favorable judgment.

The screen concerns the property service interpretation alone.
It does not exclude other legal bases.

Theorems:

- `CnLaw.Semantics.PropertyTemporal.pre_code_final_flag_iff`
- `CnLaw.Semantics.PropertyTemporal.cross_law_examples`
- `CnLaw.Semantics.PropertyTemporal.merits_gate_iff`
- `CnLaw.Semantics.PropertyTemporal.exclusion_blocks_merits`
- `CnLaw.Semantics.PropertyTemporal.no_reverse_inference_examples`

### 8. Published-case calibration

Sources checked on 2026-12-13:

1. SPC Typical Cases on Property Service Contract Disputes,
   published on 2025-12-08:
   https://www.court.gov.cn/zixun/xiangqing/483521.html

2. SPC Second Batch of Typical Cases on Property Disputes,
   published on 2026-12-04:
   https://www.court.gov.cn/zixun/xiangqing/519391.html

The two batches contain ten published cases in total.

No directly matching case was identified that establishes
both finality before 2009-10-01 and a qualifying retrial
procedure occurring after commencement.

Service periods, payment dates, filing dates, case
publication dates and substantive adjudication results
are not used to infer finality or retrial dates.

All boundary examples in this module are synthetic
normative tests, not actual judgment replays.

### 9. Versioned sources, readings and actual model bindings (architecture revision)

This revision changes source and model associations only. Existing exclusion
results, evidence branches, theorems, comparison domain and candidate statuses
are retained. The current provision is Article 5; the historical one is Article 13.

| Source object | Edition locator (version date, not effective date) | Text location |
|---|---|---|
| `art5CommencementSource` | Pending `property_service_interp` / 2020-12-23 | Article 5(1) |
| `art5ExclusionSource` | Pending `property_service_interp` / 2020-12-23 | Article 5(2) |
| `formerArt13CommencementSource` | Pending `property_service_interp` / 2009-04-20 | Former Article 13(1) |
| `formerArt13ExclusionSource` | Pending `property_service_interp` / 2009-04-20 | Former Article 13(2) |
| `amendmentCommencementSource` | Pending `spc_2020_amendment_17` / 2020-12-23 | Final unnumbered commencement sentence of the amending decision |
| `codeFinalitySource` | Pending `civil_code_time_effect` / 2020-12-14 | Article 5(1) |
| `codeCommencementSource` | Registered `cn_03_001` / 2020-05-28 | First sentence of Article 1260(1) |

A corpus key in `corpus/manifest.json` is not a national extraction-catalog
registration. `scripts/generation/build_norm_verify.py` uses
`reports/national_300_skeleton_index.json`. The property interpretation is not
registered in that national index. All four property interpretation sources use
`.pending "property_service_interp" "最高人民法院关于审理物业服务纠纷案件适用法律若干问题的解释"`.
The shared identity and revised official title do not merge the editions:
revised Article 5 is dated 2020-12-23, whereas former Article 13 is dated
2009-04-20 and its original official title included 具体应用 (specific application).
Pending registration does not mean that the norm is ineffective, and does not
alter the original candidate IDs, scope, status or exclusion results.

The amending decision is a separate instrument, using pending identity
`spc_2020_amendment_17` and its actual title rather than inventing a registered ID.
Base 0 of `ArticleId` and paragraph locator `body` locate its unnumbered commencement
sentence; this is not an assertion of an Article 0. Former Article 13 is historical
support, not a replacement for the current Article 5 number. Both editions and
the amendment commencement sentence were checked verbatim. The consolidated revised
text is also reproduced by the Shandong courts:
https://www.sdcourt.gov.cn/bzzhfy/373858/373864/6722096/index.html .
Article 5(1) of the Civil Code temporal-effect provisions (Fa Shi [2020] No. 15)
retains its separate 2020-12-14 edition and uses the pending corpus key
`civil_code_time_effect` with its official title, without asserting national-catalog
registration in the absence of evidence. The Civil Code uses the national key
`.registered "cn_03_001"`, edition 2020-05-28; `codeCommencementSource` quotes only
the first sentence of Article 1260(1), not its subsequent enumeration of repealed laws.
The corpus shard key for supplementary provisions is not a national law ID.

| Actual `LegalModel` binding | Reading and boundary |
|---|---|
| `originalCommencementModel` → `originalEffective` | Article 5(1) retains the 2009 threshold, supported by former Article 13 |
| `textPeriodModel` → `revisedEffective`, `textPeriodAt` | Amendment commences in 2021; calendar observation periods only |
| `routeConditionsModel` → `qualifies`, `routeAt` | Two temporal conditions and verified dates; unknown or inconsistent evidence retained |
| `art5Model` → `art5`, `retrialActionScreen` | Either procedural route suffices; actual `merge` is unchanged |
| `mainLawFinalityModel` → `preCodeFinalFlag` | Independent 2021 main-law finality premise, not retrial eligibility |
| `meritsGateModel` → `meritsGate` | Non-trigger does not imply applicability; external legal basis checked separately |
| `inclusiveReadingModel` → `inclusiveCandidate` | Existing unverified candidate including commencement day |
| `strictAfterReadingModel` → `routeStrictAfter`, `strictAfterDiagnostic`, `strictAfterCandidate` | Existing unverified strict-after comparison |
| `resetReadingModel` → `amendmentResetDiagnostic`, `resetCandidate` | Existing counterfactual, not a current reading |
| `retrialActionsModel`, `retrialActionAdapter` | Two expressly named actions and shared abstractions, not a grant of procedural authority |
| `exclusionEffectModel` | Corresponding values for the express exclusion at both screening layers |

Each `expected` carries an actual judgment function, candidate, date or typed
source slice, not a parallel string-based rule. `RetrialRecord`, `comparisonDomain`
and the candidate constructor are associated through the actual candidates. The
substantive date, evidence, screening and downstream representations and intermediate
functions retain `legal_model` classification. The original theorem statements still
refer to the actual functions or typed candidates; proof-body-only references do not
substitute for statement-level associations.

#### 9.1 Express statutory actions and non-actions

| Exact Article 5(2) phrase | `RetrialAction` | Shared action |
|---|---|---|
| 当事人申请再审 (party applies for retrial) | `partyApplication` | `request` |
| 按照审判监督程序决定再审 (decision to retry under adjudication supervision) | `supervisoryDecision` | `decide` |

`retrialActionsMapping` maps each item to `retrialActionsModel.expected`;
`retrialActionAdapter` uses the identical Article 5(2) source. Adjudication supervision
is the procedural context of the latter action, not an additional independent power
to supervise. `retrialActionScreen` uses the existing `routeAt`; the universal theorem
`retrial_action_screen_aggregate` establishes equality of the two typed routes'
aggregation with the original `art5`, without a parallel rule engine.

`DayEvidence`, `Screen`, `TextPeriod` and `MeritsGate` are substantive non-action
types. `exclusionEffectMapping` maps 不适用本解释 (the interpretation does not apply)
to the same exclusion effect at `Screen.excluded` and `MeritsGate.blockedByArt5`,
not an invented statutory enumeration. The remaining constructors are evidence
states, derived calendar periods or review workflow states, with individual
`legal_auxiliary` reasons; no entire substantive type, rule function or original
proof is marked auxiliary.

#### 9.2 Original counterexamples and interpretive disagreements preserved

S1: with application on 2009-10-02 and no supervisory decision, finality on
2009-09-30 triggers exclusion, whereas finality on 2009-10-01 does not; the same
contrast is checked through `art5Model.expected.1`. S2: each retrial action on
2009-10-01 triggers exclusion, checked separately through the typed routes of
`art5Model.expected.2`. The separate main-law premise is checked for 2020-12-31
and 2021-01-01. The commencement-day theorem is now named
`art5_commencement_interpretation_divergence`; its statement and proof,
`amendment_reset_disagreement`, `comparison_candidates_not_current` and candidate
IDs `property-temporal-inclusive`, `property-temporal-strict-after`,
`property-temporal-reset` are retained. This revision changes no legal adoption
status and does not present synthetic tests as actual judgments.

#### Unified candidate ledger registration

Candidate `be3f68113452` records the Article 5(2) commencement-day boundary as
`candidate_to_review`. `commencement_day_disagreement` was renamed to
`art5_commencement_interpretation_divergence`, with its statement and proof unchanged,
to avoid the positive `agree` name filter. Resetting the cutoff to the 2021 amendment
date remains counterfactual, not another current-law interpretive divergence.
