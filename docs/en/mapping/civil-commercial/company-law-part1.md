## PRC Company Law (2023 Revision) Semantic Mapping — Chapters I–V (Arts. 1–115, 117–133)

- **Statute & Edition**: Company Law of the People's Republic of China (`cn_03_007`, second revision adopted on 2023-12-29 by the 7th Session of the 14th NPC Standing Committee, effective 2024-07-01, edition key `2023-12-29`).
- **Scope (Semantic Coverage Ledger Basis)**: Completes uniform tri-state semantic modeling for all **132** articles not yet registered in `data/semantic_coverage/` across Chapters I–IV and Chapter V Sections 1–4 (Arts. 1–115 and 117–133; 136 registered public theorems). Art. 116 is already registered in `data/semantic_coverage/reduction-repurchase.json` by `CnLaw/Semantics/CivilCommercial/Company/ReductionRepurchase.lean` and is excluded from duplication here. Several articles in this range also have pre-existing, unregistered specialized models under `CnLaw/Semantics/CivilCommercial/Company/`; see the dedicated cross-reference and coexistence section below for an exhaustive inventory and unit reconciliation.
- **Shared Conventions & Boundaries**: Unverified factual inputs remain `Organization.FactStatus.undetermined` without collapsing to `.negated`; all calendar day, month, and year deadlines use fail-closed `CnLaw.TimePeriod.Ymd` arithmetic (`addMonthsClamped?`, `addYearsClamped?`, `addYearsInclusive?`) together with the holiday-rollover helper `withinStatutoryPeriodWithHolidayRollover` (explicitly separating raw calendar-day spans from statutory deadlines adjusted for public holidays); all monetary amounts and voting ratios use exact integer fen and cross-multiplication. All modules reside in the canonical Company Law directory `CnLaw/Semantics/CivilCommercial/Company/` under non-colliding filenames (keeping the declared namespace `CnLaw.Semantics.CivilCommercial.CompanyLawGeneralAndGovernance.*`).

### Module Overview

| Semantic Module | Articles Covered | Core Rules & Representative Theorems |
|---|---|---|
| `CnLaw/Semantics/CivilCommercial/Company/Part1Common.lean` | Shared auxiliaries | `fsImplies`, `fsAny`, strong Kleene tri-state biconditionals, `calendarDaysBetween?`, `withinCalendarDays` (raw unadjusted calendar span), `withinStatutoryPeriodWithHolidayRollover` (holiday-rollover statutory deadline with chronology and missing-calendar fail-closed checks), `meetsAdvanceNoticeDays`, `withinCalendarMonths`, `withinCalendarYears`, `withinCalendarYearsInclusive`, `meetsAdvanceNoticeDays_exact_disagreement_iff` |
| `CnLaw/Semantics/CivilCommercial/Company/GeneralProvisions.lean` | Arts. 1–28 (28 arts) | Corporate personality & limited liability, charter/name/domicile/scope, legal representative 30-day replacement & bona fide third-party protection, form conversion, subsidiary vs. branch, Art. 15 related-party guarantee recusal & all-interested deadlock (`art15_all_interested_recusal_deadlock`, cross-referenced with `Company/Basic.lean`), labor/union/CSR duties, Art. 23 vertical/horizontal veil piercing (para. 2 explicitly separating common control from actual use of two or more controlled companies to carry out the para. 1 abuse: `art23_veil_piercing_iff`, `art23_horizontal_requires_actual_use_not_mere_control`, cross-referenced with `Company/CompanyVeil.lean`) & single-shareholder reversed burden, Arts. 24–28 resolution invalidity/rescission (60-day/1-year clocks and minor-defect proviso limited to procedure `art26_minor_defect_does_not_excuse_charter_content_violation`)/non-existence & third-party protection (cross-referenced with `Company/ResolutionRemedies.lean`) |
| `CnLaw/Semantics/CivilCommercial/Company/Registration.lean` | Arts. 29–41 (13 arts) | Pre-registration approval & one-time deficiency notice, classified registration, six statutory registration items & publicity, business license issuance date as establishment date & equal effect of electronic licenses, change registration opposability, Art. 35(3) new legal representative signing rule (`art35_change_filing_iff`), license reissue, deregistration, fraudulent registration revocation, and Art. 40 four-category enterprise publicity |
| `CnLaw/Semantics/CivilCommercial/Company/LlcFormation.lean` | Arts. 42–57 (16 arts) | 1–50 shareholder bounds (`art42_boundary_counts`), optional formation agreement, four-paragraph pre-incorporation liability, eight charter items, Art. 47 five-year full capital payment cap (`Ymd.addYearsClamped?` leap-day clamping & start-excluded vs. start-included dual candidates `art47_calendar_leap_day_and_candidate_disagreement`, `art47_candidates_exact_disagreement_iff`), non-monetary valuation, founders' joint liability, board capital verification & call, Art. 52 forfeiture (≥60-day grace, effective on issuance, 6-month disposal window, 30-day suit from receipt explicitly separating raw calendar span `objectionSuitRawCalendarWithin30` from Civil Code Art. 203 holiday-adjusted timeliness `objectionSuitTimelyWithHolidayRollover`: `art52_forfeiture_iff`, `art52_grace_and_6month_clamping_boundaries`), capital withdrawal bar, Art. 54 accelerated maturity, contribution certificates, register, and Art. 57 LLC inspection & wholly-owned subsidiary penetration (`art57_inspection_right_iff`) |
| `CnLaw/Semantics/CivilCommercial/Company/LlcGovernance.lean` | Arts. 58–83 (26 arts) | LLC shareholders' meeting powers, bond delegation & unanimous written decision, single-shareholder company, first meeting, extraordinary meeting triggers (1/10 votes, 1/3 directors, supervisory board), three-tier convocation ladder, Art. 64 15-day advance notice dual-candidate divergence (`art64_15day_candidates_exact_disagreement_iff`, `art64_15day_candidates_disagree_witness`), ordinary majority & 2/3 supermajority thresholds, ≥3 directors & 300-employee representative director trigger, Art. 69 LLC audit committee, director ≤3-year term vs. supervisor fixed 3-year term (`art70_vs_art77_term_asymmetry`), removal compensation, board quorum & voting, optional manager, small LLC sole director, supervisory board (≥3, ≥1/3 employee reps), and Art. 83 small LLC unanimous supervisor waiver |
| `CnLaw/Semantics/CivilCommercial/Company/LlcEquityTransfer.lean` | Arts. 84–90 (7 arts) | Art. 84 free internal transfer & external written notice with 30-day deemed preemption waiver, Art. 85 judicial enforcement 20-day deemed waiver (both primary models unified on Civil Code Arts. 201/203 start-day-excluded `withinCalendarDays ... false`, i.e., `d ≥ 31` / `d ≥ 21`, paired with `.unverified` start-included/elapsed-days candidates `d ≥ 30` / `d ≥ 20`, proving `art84_30day_candidates_exact_disagreement_iff`, `art84_30day_candidates_disagree_witness`, `art85_20day_candidates_exact_disagreement_iff`, `art85_20day_candidates_disagree_witness`, 6-point boundary check `art84_art85_six_boundary_points`, and `art84_vs_art85_preemption_period_asymmetry`, with explicit day-unit conversion against `Company/EquityPreemption.lean`), Art. 86 shareholder register trigger for exercising rights, Art. 87 charter update exempt from meeting vote, Art. 88 unmatured transfer supplementary liability vs. defective transfer joint liability with bona fide transferee exemption (`art88_transfer_contribution_liability_iff`), Art. 89 dissenting & oppression buyout rights (60/90-day and 6-month windows), and Art. 90 natural-person heir succession |
| `CnLaw/Semantics/CivilCommercial/Company/JscFormation.lean` | Arts. 91–110 (20 arts) | Promoter vs. offering incorporation, Art. 92 1–200 promoters with ≥1/2 PRC domicile (`art92_promoter_boundaries`), mandatory promoter agreement, 13 JSC charter items, full-payment bar before offering, Art. 97 ≥35% promoter subscription floor (`art97_35pct_exact_boundaries`), pre-establishment full payment & joint liability, public offering prospectus & verification, shareholder register, organizational meeting (30-day convening, 15-day notice, >1/2 quorum & >1/2 vote), refund with bank deposit interest & withdrawal exceptions, 30-day post-meeting registration, Art. 108 LLC-to-JSC net asset cap, document placement, and Art. 110 JSC 180-day + 3% accounting-book inspection threshold (`art110_jsc_inspection_iff`) |
| `CnLaw/Semantics/CivilCommercial/Company/JscGovernance.lean` | Arts. 111–115, 117–133 (22 arts) | JSC shareholders' meeting & single-shareholder JSC cross-reference, Art. 113 2-month extraordinary meeting six triggers, Art. 114 continuous 90-day 10% self-convening & 10-day written reply, Art. 115 20-day/15-day notice dual-candidate divergence (`art115_20day_candidates_exact_disagreement_iff`, `art115_20day_candidates_disagree_witness`) & 1% 10-day shareholder proposal (ban on raising ratio), cumulative voting, proxy, minutes, board cross-reference, Art. 121 JSC audit committee (≥3 members, majority non-executive independent), board chair election, twice-yearly board meetings & 10-day notice, quorum/majority, dissent-in-minutes exemption, Art. 126 mandatory manager (`art74_vs_art126_manager_mandatory_asymmetry`), sole director, remuneration disclosure, JSC supervisory board semi-annual meetings, and Art. 133 small JSC sole supervisor without zero-supervisor waiver (`art83_vs_art133_zero_supervisor_asymmetry`) |
| `CnLaw/Semantics/CivilCommercial/Company/NormVerifySupplementPart1.lean` | Arts. 1–115, 117–133 verbatim NormVerify alignment | Binds all 132 articles (259 paragraphs) verbatim against `corpus/company_law.md` via `LegalModel.mapSingleExplicit`, paired with `nvP1_first_clause_decode_sound` for complete `cn_03_007` NormVerify coverage |

### Key Cross-Article Contrasts & Open Doctrinal Boundaries

1. **Art. 15(3) All-Interested-Shareholder Recusal Deadlock (Interpretive Gap / Companion Judicial Interpretation Needed)**: `art15_all_interested_recusal_deadlock` proves that when all attending shareholders are interested (`otherAttendingVotes = 0`), no valid vote count (`yesVotesFromOthers ≤ otherAttendingVotes`) satisfies the literal `> 1/2` of remaining attending voting rights; this aligns with Finding 4 in pre-existing `Company/Basic.lean`, and practice relies on Art. 10 of the SPC Civil Code Security System Interpretation (see also `Company/UltraViresCorporateSurety.lean`).
2. **Five Calendar & Day-Counting Dual Candidates (Arts. 47(1), 64(1), 84(2), 85(1), 115(1) — Open `.unverified` Candidates)**: All five statutory endpoints are modeled as `.unverified` `Interpretation.Candidate` pairs with exact universal disagreement-domain theorems and non-empty `DisagreeOn` witnesses. For Arts. 84 and 85 specifically, both primary models unify on Civil Code Arts. 201/203 start-day-excluded `withinCalendarDays ... false` (`d ≥ 31` / `d ≥ 21`), paired with start-included/elapsed-days candidates (`d ≥ 30` / `d ≥ 20`) and verified across all six boundary points (`d = 19/20/21` and `d = 29/30/31`) in `art84_art85_six_boundary_points`.
3. **Four Intentional LLC vs. JSC Institutional Asymmetries (`constructiveLeave`)**: `art70_vs_art77_term_asymmetry` (director ≤3-year cap vs. supervisor fixed 3-year term), `art74_vs_art126_manager_mandatory_asymmetry` (optional LLC manager vs. mandatory JSC manager), `art83_vs_art133_zero_supervisor_asymmetry` (small LLC unanimous zero-supervisor waiver vs. small JSC sole-supervisor floor), and `art84_vs_art85_preemption_period_asymmetry` (30-day voluntary transfer preemption vs. 20-day judicial enforcement preemption, cleanly separated at `d = 25` under both endpoint conventions).

### Cross-Reference with Existing Unregistered `Company/` Models & Coexistence Strategy

The `main` branch already hosts specialized models under `CnLaw/Semantics/CivilCommercial/Company/`. Apart from `ReductionRepurchase.lean` (Arts. 116, 146, 162, 224 in `data/semantic_coverage/reduction-repurchase.json`) and `Transactions.lean` (Art. 146 in `data/semantic_coverage/baseline.json`), none of the existing modules overlapping Arts. 1–115 and 117–133 were previously registered in `data/semantic_coverage/`. This PR **preserves all pre-existing `Company/` modules untouched (no edits, removals, or deprecations)** while registering the uniform tri-state chapter-wide theorems in `data/semantic_coverage/company-law-part1.json`:

| Pre-Existing Module (`CnLaw/Semantics/CivilCommercial/Company/`) | Overlapping Articles (Arts. 1–133) | Prior Ledger Status | Coexistence & Reconciliation Policy |
|---|---|---|---|
| `Basic.lean` | Arts. 10, 15, 52, 58–60, 65–66, 92, 103–104, 112, 115, 116 (incl. Art. 15 all-interested deadlock at `:868`) | Unregistered | Preserved intact; `GeneralProvisions.lean` (`art15_all_interested_recusal_deadlock`) and governance modules register uniform tri-state proofs corroborating `Basic.lean`. |
| `CompanyVeil.lean` | Art. 23 (vertical/horizontal veil piercing & single-shareholder burden) | Unregistered | Preserved intact; `GeneralProvisions.lean` (`art23_veil_piercing_iff`) supplies registered tri-state coverage alongside the multi-shareholder roster model. |
| `ResolutionRemedies.lean` | Arts. 25–28 (resolution invalidity, rescission, non-existence, third parties) | Unregistered | Preserved intact; `GeneralProvisions.lean` registers exact `Ymd` calendar & tri-state coverage alongside the specialized remedy state model. |
| `ForfeitureLifecycle.lean` | Arts. 47, 49, 50, 51, 52, 66, 98, 107 (capital call & forfeiture lifecycle) | Unregistered | Preserved intact; `LlcFormation.lean` / `JscFormation.lean` register per-article tri-state theorems while the lifecycle state machine remains available. |
| `Formation.lean` | Art. 50 (founder contribution shortfall joint liability) | Unregistered | Preserved intact; `LlcFormation.lean` (`art50_founder_joint_liability_iff`) registers tri-state coverage while `Formation.lean` keeps fen-level shortfall accounting. |
| `CompanyAcceleratedCapital.lean`, `CompanyAcceleratedCapitalTiming.lean` | Art. 54 (accelerated capital allocation & trigger timing readings) | Unregistered | Preserved intact; `LlcFormation.lean` (`art54_accelerated_maturity_iff`) registers tri-state trigger coverage while both specialized models retain multi-creditor allocation and timing-reading analysis. |
| `ShareholderInspection.lean` | Arts. 57, 110 (LLC & JSC shareholder inspection rights) | Unregistered | Preserved intact; `LlcFormation.lean` (`art57_inspection_right_iff`) and `JscFormation.lean` (`art110_jsc_inspection_iff`) register tri-state coverage alongside it. |
| `Meeting.lean` | Arts. 61–63 (LLC extraordinary meeting trigger & convocation) | Unregistered | Preserved intact; `LlcGovernance.lean` registers tri-state coverage alongside the specialized convocation workflow. |
| `CompanyEmployeeDirector.lean`, `EmployeeRepresentativeDirector.lean` | Arts. 68, 69, 120, 121 (300-employee representative director threshold) | Unregistered | Preserved intact; `LlcGovernance.lean` and `JscGovernance.lean` register tri-state coverage alongside the seat-conservation proofs. |
| `BoardRecusal.lean` | Arts. 68, 73, 120, 124, 125 (general board double-majority quorum/voting; also Art. 139) | Unregistered | Preserved intact; `LlcGovernance.lean` and `JscGovernance.lean` register tri-state coverage alongside the deadlock/recusal specialty proofs. |
| `EquityPreemption.lean` | Arts. 84, 85 (30-day voluntary & 20-day enforcement preemption waiver) | Unregistered | Preserved intact; **unit reconciliation**: `EquityPreemption.lean:4` defines `days : Nat` as completed statutory days elapsed after the start point, so `days ≥ 30` / `days ≥ 20` maps to calendar ordinal gap `d ≥ 31` / `d ≥ 21` under Civil Code Arts. 201/203 start-day exclusion (primary models & Candidate A in `LlcEquityTransfer.lean`) or `d ≥ 30` / `d ≥ 20` under start-included counting (Candidate B). Both candidates and all six boundary points are formally reconciled and registered here. |
| `EquityTransfer.lean` | Art. 88 (equity transfer contribution liability) | Unregistered | Preserved intact; `LlcEquityTransfer.lean` (`art88_transfer_contribution_liability_iff`) registers tri-state coverage alongside it. |
| `Transactions.lean` | Arts. 116, 124 (plus Part 2 Arts. 146, 162, 266) | Only Art. 146 in `baseline.json` | Preserved intact; Art. 116 stays in `reduction-repurchase.json` (excluded here), while Art. 124 is registered by `JscGovernance.lean`. |
| `CompanyAuditCommittee.lean` | Art. 121 (non-listed JSC audit committee) | Unregistered | Preserved intact; `JscGovernance.lean` (`art121_jsc_audit_committee_iff`) registers tri-state coverage alongside it. |
| `ReductionRepurchase.lean` | Art. 116 (plus Part 2 Arts. 146, 162, 224) | Registered in `reduction-repurchase.json` | Preserved intact; Art. 116 is explicitly excluded from this shard and cross-referenced at `JscGovernance.lean:11`. |
| `UltraViresCorporateSurety.lean` | Companion SPC Security Interpretation Arts. 7–9, 17 (linked to Company Law Arts. 15–16) | Unregistered (judicial interp. topic) | Preserved intact; complements `GeneralProvisions.lean` Arts. 15–16 on external contract validity and liability caps. |

> Any future consolidation or migration of pre-existing `Company/` modules is intentionally deferred to a separate maintainer refactoring PR; all new modules in this topic reside in canonical `CnLaw/Semantics/CivilCommercial/Company/` under non-colliding filenames, leaving every pre-existing `Company/` file untouched.

### Per-Article Corpus Concordance Table (132 Articles vs. `corpus/company_law.md`, Offline-Reproducible)

All **269** statutory quotations in this topic are programmatically verified verbatim against the in-repo corpus `corpus/company_law.md` (`269/269` exact matches, 0 discrepancies; 132 articles with 136 registered public theorems including the four Art. 84/85 dual-candidate disagreement theorems):

| Article | In-Repo Corpus `path:line` | Module & Registered Public Theorem(s) (`file:line`) | Verbatim Audit |
| --- | --- | --- | --- |
| Art. 1 | `corpus/company_law.md:L21` | `GeneralProvisions.lean:49` (`art1_purpose_iff`) | 1/1 verbatim match |
| Art. 2 | `corpus/company_law.md:L23` | `GeneralProvisions.lean:75` (`art2_scope_iff`) | 1/1 verbatim match |
| Art. 3 | `corpus/company_law.md:L25-L27` | `GeneralProvisions.lean:104` (`art3_personality_iff`) | 2/2 verbatim match |
| Art. 4 | `corpus/company_law.md:L29-L31` | `GeneralProvisions.lean:141` (`art4_liability_and_rights_iff`) | 2/2 verbatim match |
| Art. 5 | `corpus/company_law.md:L33` | `GeneralProvisions.lean:169` (`art5_charter_binding_iff`) | 1/1 verbatim match |
| Art. 6 | `corpus/company_law.md:L35-L37` | `GeneralProvisions.lean:192` (`art6_company_name_iff`) | 2/2 verbatim match |
| Art. 7 | `corpus/company_law.md:L39-L41` | `GeneralProvisions.lean:218` (`art7_name_suffix_iff`) | 2/2 verbatim match |
| Art. 8 | `corpus/company_law.md:L43` | `GeneralProvisions.lean:240` (`art8_domicile_iff`) | 1/1 verbatim match |
| Art. 9 | `corpus/company_law.md:L45-L47` | `GeneralProvisions.lean:263` (`art9_business_scope_iff`) | 2/2 verbatim match |
| Art. 10 | `corpus/company_law.md:L49-L53` | `GeneralProvisions.lean:306` (`art10_legal_rep_iff`) | 3/3 verbatim match |
| Art. 11 | `corpus/company_law.md:L55-L59` | `GeneralProvisions.lean:363` (`art11_legal_rep_effects_iff`) | 3/3 verbatim match |
| Art. 12 | `corpus/company_law.md:L61-L63` | `GeneralProvisions.lean:414` (`art12_form_conversion_iff`) | 2/2 verbatim match |
| Art. 13 | `corpus/company_law.md:L65-L67` | `GeneralProvisions.lean:452` (`art13_subsidiary_vs_branch_iff`) | 2/2 verbatim match |
| Art. 14 | `corpus/company_law.md:L69-L71` | `GeneralProvisions.lean:479` (`art14_investment_iff`) | 2/2 verbatim match |
| Art. 15 | `corpus/company_law.md:L73-L77` | `GeneralProvisions.lean:524` (`art15_investment_and_guarantee_iff`) | 3/3 verbatim match |
| Art. 16 | `corpus/company_law.md:L79-L81` | `GeneralProvisions.lean:583` (`art16_employee_protection_iff`) | 2/2 verbatim match |
| Art. 17 | `corpus/company_law.md:L83-L87` | `GeneralProvisions.lean:618` (`art17_union_and_democracy_iff`) | 3/3 verbatim match |
| Art. 18 | `corpus/company_law.md:L89` | `GeneralProvisions.lean:644` (`art18_party_org_iff`) | 1/1 verbatim match |
| Art. 19 | `corpus/company_law.md:L91` | `GeneralProvisions.lean:666` (`art19_good_faith_iff`) | 1/1 verbatim match |
| Art. 20 | `corpus/company_law.md:L93-L95` | `GeneralProvisions.lean:698` (`art20_social_responsibility_iff`) | 2/2 verbatim match |
| Art. 21 | `corpus/company_law.md:L97-L99` | `GeneralProvisions.lean:728` (`art21_abuse_liability_iff`) | 2/2 verbatim match |
| Art. 22 | `corpus/company_law.md:L101-L103` | `GeneralProvisions.lean:752` (`art22_related_party_harm_iff`) | 2/2 verbatim match |
| Art. 23 | `corpus/company_law.md:L105-L109` | `GeneralProvisions.lean:799` (`art23_veil_piercing_iff`); `GeneralProvisions.lean:823` (`art23_horizontal_requires_actual_use_not_mere_control`) | 3/3 verbatim match |
| Art. 24 | `corpus/company_law.md:L111` | `GeneralProvisions.lean:847` (`art24_electronic_meetings_iff`) | 1/1 verbatim match |
| Art. 25 | `corpus/company_law.md:L113` | `GeneralProvisions.lean:864` (`art25_resolution_void_iff`) | 1/1 verbatim match |
| Art. 26 | `corpus/company_law.md:L115-L117` | `GeneralProvisions.lean:908` (`art26_revocable_iff`) | 2/2 verbatim match |
| Art. 27 | `corpus/company_law.md:L119-L127` | `GeneralProvisions.lean:960` (`art27_non_existent_iff`) | 1/1 verbatim match |
| Art. 28 | `corpus/company_law.md:L129-L131` | `GeneralProvisions.lean:996` (`art28_post_invalidation_iff`) | 2/2 verbatim match |
| Art. 29 | `corpus/company_law.md:L135-L137` | `Registration.lean:41` (`art29_incorporation_application_iff`) | 2/2 verbatim match |
| Art. 30 | `corpus/company_law.md:L139-L141` | `Registration.lean:79` (`art30_filing_materials_iff`) | 2/2 verbatim match |
| Art. 31 | `corpus/company_law.md:L143` | `Registration.lean:113` (`art31_registration_decision_iff`) | 1/1 verbatim match |
| Art. 32 | `corpus/company_law.md:L145-L159` | `Registration.lean:152` (`art32_registration_items_iff`) | 2/2 verbatim match |
| Art. 33 | `corpus/company_law.md:L161-L165` | `Registration.lean:197` (`art33_business_license_iff`) | 3/3 verbatim match |
| Art. 34 | `corpus/company_law.md:L167-L169` | `Registration.lean:232` (`art34_change_registration_iff`) | 2/2 verbatim match |
| Art. 35 | `corpus/company_law.md:L171-L175` | `Registration.lean:271` (`art35_change_filing_iff`) | 3/3 verbatim match |
| Art. 36 | `corpus/company_law.md:L177` | `Registration.lean:300` (`art36_license_reissue_iff`) | 1/1 verbatim match |
| Art. 37 | `corpus/company_law.md:L179` | `Registration.lean:329` (`art37_deregistration_iff`) | 1/1 verbatim match |
| Art. 38 | `corpus/company_law.md:L181` | `Registration.lean:355` (`art38_branch_registration_iff`) | 1/1 verbatim match |
| Art. 39 | `corpus/company_law.md:L183` | `Registration.lean:382` (`art39_fraud_revocation_iff`) | 1/1 verbatim match |
| Art. 40 | `corpus/company_law.md:L185-L195` | `Registration.lean:415` (`art40_enterprise_publicity_iff`) | 2/2 verbatim match |
| Art. 41 | `corpus/company_law.md:L197-L199` | `Registration.lean:451` (`art41_digital_service_iff`) | 2/2 verbatim match |
| Art. 42 | `corpus/company_law.md:L205` | `LlcFormation.lean:36` (`art42_shareholder_cap_iff`) | 1/1 verbatim match |
| Art. 43 | `corpus/company_law.md:L207` | `LlcFormation.lean:68` (`art43_formation_agreement_iff`) | 1/1 verbatim match |
| Art. 44 | `corpus/company_law.md:L209-L215` | `LlcFormation.lean:119` (`art44_pre_incorporation_iff`) | 4/4 verbatim match |
| Art. 45 | `corpus/company_law.md:L217` | `LlcFormation.lean:157` (`art45_joint_charter_iff`) | 1/1 verbatim match |
| Art. 46 | `corpus/company_law.md:L219-L237` | `LlcFormation.lean:190` (`art46_charter_contents_iff`) | 2/2 verbatim match |
| Art. 47 | `corpus/company_law.md:L239-L241` | `LlcFormation.lean:234` (`art47_five_year_limit_iff`) | 4/4 verbatim match |
| Art. 48 | `corpus/company_law.md:L243-L245` | `LlcFormation.lean:350` (`art48_contribution_forms_iff`) | 2/2 verbatim match |
| Art. 49 | `corpus/company_law.md:L247-L251` | `LlcFormation.lean:396` (`art49_contribution_default_iff`) | 3/3 verbatim match |
| Art. 50 | `corpus/company_law.md:L253` | `LlcFormation.lean:442` (`art50_founders_joint_liability_iff`) | 1/1 verbatim match |
| Art. 51 | `corpus/company_law.md:L255-L257` | `LlcFormation.lean:485` (`art51_board_call_iff`) | 2/2 verbatim match |
| Art. 52 | `corpus/company_law.md:L259-L263` | `LlcFormation.lean:558` (`art52_forfeiture_iff`) | 3/3 verbatim match |
| Art. 53 | `corpus/company_law.md:L265-L267` | `LlcFormation.lean:657` (`art53_capital_withdrawal_iff`) | 2/2 verbatim match |
| Art. 54 | `corpus/company_law.md:L269` | `LlcFormation.lean:689` (`art54_accelerated_contribution_iff`) | 1/1 verbatim match |
| Art. 55 | `corpus/company_law.md:L271-L283` | `LlcFormation.lean:727` (`art55_contribution_cert_iff`) | 2/2 verbatim match |
| Art. 56 | `corpus/company_law.md:L285-L295` | `LlcFormation.lean:766` (`art56_shareholder_register_iff`) | 2/2 verbatim match |
| Art. 57 | `corpus/company_law.md:L297-L305` | `LlcFormation.lean:831` (`art57_inspection_right_iff`) | 5/5 verbatim match |
| Art. 58 | `corpus/company_law.md:L309` | `LlcGovernance.lean:35` (`art58_shareholders_meeting_iff`) | 1/1 verbatim match |
| Art. 59 | `corpus/company_law.md:L311-L333` | `LlcGovernance.lean:72` (`art59_meeting_powers_iff`) | 3/3 verbatim match |
| Art. 60 | `corpus/company_law.md:L335` | `LlcGovernance.lean:104` (`art60_single_shareholder_iff`) | 1/1 verbatim match |
| Art. 61 | `corpus/company_law.md:L337` | `LlcGovernance.lean:127` (`art61_first_meeting_iff`) | 1/1 verbatim match |
| Art. 62 | `corpus/company_law.md:L339-L341` | `LlcGovernance.lean:160` (`art62_extraordinary_trigger_iff`) | 2/2 verbatim match |
| Art. 63 | `corpus/company_law.md:L343-L345` | `LlcGovernance.lean:214` (`art63_convocation_ladder_iff`) | 2/2 verbatim match |
| Art. 64 | `corpus/company_law.md:L347-L349` | `LlcGovernance.lean:270` (`art64_notice_and_minutes_iff`) | 4/4 verbatim match |
| Art. 65 | `corpus/company_law.md:L351` | `LlcGovernance.lean:359` (`art65_voting_weight_iff`) | 1/1 verbatim match |
| Art. 66 | `corpus/company_law.md:L353-L357` | `LlcGovernance.lean:405` (`art66_resolution_thresholds_iff`) | 3/3 verbatim match |
| Art. 67 | `corpus/company_law.md:L359-L383` | `LlcGovernance.lean:466` (`art67_board_powers_iff`) | 3/3 verbatim match |
| Art. 68 | `corpus/company_law.md:L385-L387` | `LlcGovernance.lean:510` (`art68_board_composition_iff`) | 2/2 verbatim match |
| Art. 69 | `corpus/company_law.md:L389` | `LlcGovernance.lean:539` (`art69_llc_audit_committee_iff`) | 1/1 verbatim match |
| Art. 70 | `corpus/company_law.md:L391-L395` | `LlcGovernance.lean:578` (`art70_director_term_iff`) | 3/3 verbatim match |
| Art. 71 | `corpus/company_law.md:L397-L399` | `LlcGovernance.lean:619` (`art71_director_removal_iff`) | 2/2 verbatim match |
| Art. 72 | `corpus/company_law.md:L401` | `LlcGovernance.lean:658` (`art72_board_convocation_iff`) | 1/1 verbatim match |
| Art. 73 | `corpus/company_law.md:L403-L409` | `LlcGovernance.lean:707` (`art73_llc_board_voting_iff`) | 4/4 verbatim match |
| Art. 74 | `corpus/company_law.md:L411-L413` | `LlcGovernance.lean:756` (`art74_llc_manager_iff`) | 2/2 verbatim match |
| Art. 75 | `corpus/company_law.md:L415` | `LlcGovernance.lean:785` (`art75_llc_sole_director_iff`) | 1/1 verbatim match |
| Art. 76 | `corpus/company_law.md:L417-L423` | `LlcGovernance.lean:832` (`art76_llc_supervisory_board_iff`) | 4/4 verbatim match |
| Art. 77 | `corpus/company_law.md:L425-L427` | `LlcGovernance.lean:876` (`art77_supervisor_term_iff`) | 2/2 verbatim match |
| Art. 78 | `corpus/company_law.md:L429-L443` | `LlcGovernance.lean:910` (`art78_supervisory_powers_iff`) | 1/1 verbatim match |
| Art. 79 | `corpus/company_law.md:L445-L447` | `LlcGovernance.lean:941` (`art79_supervisor_investigation_iff`) | 2/2 verbatim match |
| Art. 80 | `corpus/company_law.md:L449-L451` | `LlcGovernance.lean:974` (`art80_officer_cooperation_iff`) | 2/2 verbatim match |
| Art. 81 | `corpus/company_law.md:L453-L461` | `LlcGovernance.lean:1019` (`art81_llc_supervisory_meetings_iff`) | 5/5 verbatim match |
| Art. 82 | `corpus/company_law.md:L463` | `LlcGovernance.lean:1056` (`art82_supervisory_expenses_iff`) | 1/1 verbatim match |
| Art. 83 | `corpus/company_law.md:L465` | `LlcGovernance.lean:1082` (`art83_small_llc_supervisor_iff`) | 1/1 verbatim match |
| Art. 84 | `corpus/company_law.md:L469-L473` | `LlcEquityTransfer.lean:63` (`art84_transfer_and_preemption_iff`); `LlcEquityTransfer.lean:117` (`art84_30day_candidates_exact_disagreement_iff`); `LlcEquityTransfer.lean:129` (`art84_30day_candidates_disagree_witness`) | 5/5 verbatim match |
| Art. 85 | `corpus/company_law.md:L475` | `LlcEquityTransfer.lean:164` (`art85_enforcement_transfer_iff`); `LlcEquityTransfer.lean:211` (`art85_20day_candidates_exact_disagreement_iff`); `LlcEquityTransfer.lean:223` (`art85_20day_candidates_disagree_witness`) | 3/3 verbatim match |
| Art. 86 | `corpus/company_law.md:L477-L479` | `LlcEquityTransfer.lean:297` (`art86_register_effect_iff`) | 2/2 verbatim match |
| Art. 87 | `corpus/company_law.md:L481` | `LlcEquityTransfer.lean:332` (`art87_post_transfer_docs_iff`) | 1/1 verbatim match |
| Art. 88 | `corpus/company_law.md:L483-L485` | `LlcEquityTransfer.lean:382` (`art88_transfer_contribution_liability_iff`) | 2/2 verbatim match |
| Art. 89 | `corpus/company_law.md:L487-L499` | `LlcEquityTransfer.lean:452` (`art89_buyout_right_iff`) | 4/4 verbatim match |
| Art. 90 | `corpus/company_law.md:L501` | `LlcEquityTransfer.lean:494` (`art90_inheritance_iff`) | 1/1 verbatim match |
| Art. 91 | `corpus/company_law.md:L507-L511` | `JscFormation.lean:51` (`art91_incorporation_modes_iff`) | 3/3 verbatim match |
| Art. 92 | `corpus/company_law.md:L513` | `JscFormation.lean:81` (`art92_promoter_count_iff`) | 1/1 verbatim match |
| Art. 93 | `corpus/company_law.md:L515-L517` | `JscFormation.lean:119` (`art93_promoter_agreement_iff`) | 2/2 verbatim match |
| Art. 94 | `corpus/company_law.md:L519` | `JscFormation.lean:140` (`art94_promoter_charter_iff`) | 1/1 verbatim match |
| Art. 95 | `corpus/company_law.md:L521-L547` | `JscFormation.lean:165` (`art95_jsc_charter_iff`) | 1/1 verbatim match |
| Art. 96 | `corpus/company_law.md:L549-L551` | `JscFormation.lean:200` (`art96_offering_bar_iff`) | 2/2 verbatim match |
| Art. 97 | `corpus/company_law.md:L553-L555` | `JscFormation.lean:239` (`art97_promoter_subscription_iff`) | 2/2 verbatim match |
| Art. 98 | `corpus/company_law.md:L557-L559` | `JscFormation.lean:283` (`art98_pre_establishment_payment_iff`) | 2/2 verbatim match |
| Art. 99 | `corpus/company_law.md:L561` | `JscFormation.lean:312` (`art99_promoters_joint_liability_iff`) | 1/1 verbatim match |
| Art. 100 | `corpus/company_law.md:L563` | `JscFormation.lean:338` (`art100_public_offering_iff`) | 1/1 verbatim match |
| Art. 101 | `corpus/company_law.md:L565` | `JscFormation.lean:363` (`art101_capital_verification_iff`) | 1/1 verbatim match |
| Art. 102 | `corpus/company_law.md:L567-L575` | `JscFormation.lean:390` (`art102_jsc_register_iff`) | 1/1 verbatim match |
| Art. 103 | `corpus/company_law.md:L577-L579` | `JscFormation.lean:438` (`art103_organizational_meeting_iff`) | 2/2 verbatim match |
| Art. 104 | `corpus/company_law.md:L581-L595` | `JscFormation.lean:480` (`art104_org_meeting_vote_iff`) | 2/2 verbatim match |
| Art. 105 | `corpus/company_law.md:L597-L599` | `JscFormation.lean:515` (`art105_refund_and_withdrawal_iff`) | 2/2 verbatim match |
| Art. 106 | `corpus/company_law.md:L601` | `JscFormation.lean:545` (`art106_post_meeting_registration_iff`) | 1/1 verbatim match |
| Art. 107 | `corpus/company_law.md:L603` | `JscFormation.lean:570` (`art107_cross_ref_iff`) | 1/1 verbatim match |
| Art. 108 | `corpus/company_law.md:L605` | `JscFormation.lean:599` (`art108_net_asset_cap_iff`) | 1/1 verbatim match |
| Art. 109 | `corpus/company_law.md:L607` | `JscFormation.lean:625` (`art109_doc_placement_iff`) | 1/1 verbatim match |
| Art. 110 | `corpus/company_law.md:L609-L615` | `JscFormation.lean:681` (`art110_jsc_inspection_iff`) | 4/4 verbatim match |
| Art. 111 | `corpus/company_law.md:L619` | `JscGovernance.lean:37` (`art111_jsc_meeting_iff`) | 1/1 verbatim match |
| Art. 112 | `corpus/company_law.md:L621-L623` | `JscGovernance.lean:68` (`art112_jsc_powers_iff`) | 2/2 verbatim match |
| Art. 113 | `corpus/company_law.md:L625-L637` | `JscGovernance.lean:116` (`art113_extraordinary_meeting_iff`) | 1/1 verbatim match |
| Art. 114 | `corpus/company_law.md:L639-L643` | `JscGovernance.lean:173` (`art114_jsc_convocation_iff`) | 3/3 verbatim match |
| Art. 115 | `corpus/company_law.md:L645-L651` | `JscGovernance.lean:253` (`art115_notice_and_proposal_iff`) | 6/6 verbatim match |
| Art. 117 | `corpus/company_law.md:L659-L661` | `JscGovernance.lean:370` (`art117_cumulative_voting_iff`) | 2/2 verbatim match |
| Art. 118 | `corpus/company_law.md:L663` | `JscGovernance.lean:398` (`art118_proxy_iff`) | 1/1 verbatim match |
| Art. 119 | `corpus/company_law.md:L665` | `JscGovernance.lean:423` (`art119_jsc_minutes_iff`) | 1/1 verbatim match |
| Art. 120 | `corpus/company_law.md:L669-L671` | `JscGovernance.lean:451` (`art120_jsc_board_iff`) | 2/2 verbatim match |
| Art. 121 | `corpus/company_law.md:L673-L683` | `JscGovernance.lean:502` (`art121_jsc_audit_committee_iff`) | 6/6 verbatim match |
| Art. 122 | `corpus/company_law.md:L685-L687` | `JscGovernance.lean:547` (`art122_jsc_chair_iff`) | 2/2 verbatim match |
| Art. 123 | `corpus/company_law.md:L689-L693` | `JscGovernance.lean:617` (`art123_jsc_board_meetings_iff`) | 3/3 verbatim match |
| Art. 124 | `corpus/company_law.md:L695-L699` | `JscGovernance.lean:678` (`art124_jsc_board_voting_iff`) | 3/3 verbatim match |
| Art. 125 | `corpus/company_law.md:L701-L703` | `JscGovernance.lean:738` (`art125_board_proxy_and_dissent_iff`) | 2/2 verbatim match |
| Art. 126 | `corpus/company_law.md:L705-L707` | `JscGovernance.lean:778` (`art126_jsc_manager_iff`) | 2/2 verbatim match |
| Art. 127 | `corpus/company_law.md:L709` | `JscGovernance.lean:806` (`art127_concurrent_manager_iff`) | 1/1 verbatim match |
| Art. 128 | `corpus/company_law.md:L711` | `JscGovernance.lean:830` (`art128_jsc_sole_director_iff`) | 1/1 verbatim match |
| Art. 129 | `corpus/company_law.md:L713` | `JscGovernance.lean:854` (`art129_remuneration_disclosure_iff`) | 1/1 verbatim match |
| Art. 130 | `corpus/company_law.md:L717-L725` | `JscGovernance.lean:900` (`art130_jsc_supervisory_board_iff`) | 5/5 verbatim match |
| Art. 131 | `corpus/company_law.md:L727-L729` | `JscGovernance.lean:939` (`art131_jsc_supervisory_powers_iff`) | 2/2 verbatim match |
| Art. 132 | `corpus/company_law.md:L731-L739` | `JscGovernance.lean:984` (`art132_jsc_supervisory_meetings_iff`) | 5/5 verbatim match |
| Art. 133 | `corpus/company_law.md:L741` | `JscGovernance.lean:1022` (`art133_small_jsc_supervisor_iff`) | 1/1 verbatim match |
