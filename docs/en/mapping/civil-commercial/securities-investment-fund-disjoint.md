## PRC Securities Investment Fund Law — Disjoint Unclaimed Articles Semantic Mapping (141 Articles)

- **Statute & Edition**: Securities Investment Fund Law of the People's Republic of China (`cn_03_018`, revised on 2012-12-28 by the 30th Session of the 11th NPC Standing Committee, amended and effective 2015-04-24 by the 14th Session of the 12th NPC Standing Committee, edition key `2015-04-24`).
- **Scope & Zero-Overlap Isolation**: Completes substantive semantic modeling for all **141** unclaimed articles across all 15 chapters (Arts. 1–57, 61–71, 74–82, 88–118, 120–128, and 131–154). The remaining 13 articles are strictly excluded for zero duplication and zero conflict:
  - 8 articles already covered on `main`: Arts. 58–60 (`SecuritiesFunds/PublicOffering.lean`), Arts. 83–86 (`SecuritiesFunds/HolderMeeting.lean`), and Art. 119 (`Findings`);
  - 5 articles covered by open community PRs: Arts. 72, 73, 87, 129, and 130.
- **Shared Conventions & Pure-Kernel Guarantees**: Unverified facts remain `Organization.FactStatus.undetermined` without collapsing to `.negated`; all statutory day/month/year deadlines use fail-closed `CnLaw.TimePeriod.Ymd` calendar arithmetic; all capital thresholds, raising floors, NAV pricing, priority waterfalls, and administrative fines use exact integer fen and division-free cross-multiplication; edition provenance uses inline `LawSource.SourceText.inEdition` (no global `@[legal_edition_family]` claim) so parallel PRs merge cleanly in any order.

### Module Overview

| Semantic Module | Articles Covered | Core Rules & Representative Theorems |
|---|---|---|
| `CnLaw/Semantics/CivilCommercial/SecuritiesFunds/Common.lean` | Shared auxiliaries | `fsImplies`, `fsAny`, `fsIf`, `fsOfOptionBool`, strong Kleene tri-state biconditionals, `calendarDaysBetween?`, `withinCalendarDays`, `meetsAdvanceNoticeDays`, `withinCalendarMonths`, `withinCalendarYears`, `hasReachedCalendarYears`, `onOrAfterEffectiveDate`, `inFineRange`, `dualTierFineValid` |
| `CnLaw/Semantics/CivilCommercial/SecuritiesFunds/GeneralProvisions.lean` | Arts. 1–11 (11 arts) | Legislative purpose, PRC territorial scope and fallback to Trust Law / Securities Law (`art2_scope_and_fallback_iff`), public pro-rata vs. private contractual risk/return allocation (`art3_rights_and_risk_iff`), Arts. 5–7 fund property independence, contribution cap, liquidation/bankruptcy ring-fencing, bidirectional setoff bar, and enforcement immunity (`art5_independence_iff`, `art6_setoff_prohibition_iff`, `art7_enforcement_immunity_iff`), tax withholding, fiduciary prudence, industry association formation, and CSRC/local-office supervision |
| `CnLaw/Semantics/CivilCommercial/SecuritiesFunds/FundManagers.lean` | Arts. 12–31 (20 arts) | General vs. public fund manager eligibility, Art. 13 eight establishment conditions (≥ RMB 100M paid-in monetary capital & 3-year clean record `art13_establishment_iff`), Art. 14 6-month establishment & 60-day ≥5% shareholder/controller change approval (separating substantive company implementation permission `changeImplementationPermitted` from CSRC 60-day decision/notice/reason-explanation procedural compliance `changeAgencyProcedureCompliant`, `art14_approval_timelines_iff`, `art14_change_review_iff`, `art14_denial_reason_and_five_percent_witnesses`), Art. 15 six disqualifications (5-year bankruptcy/revocation window), Art. 16 3-year experience & senior-executive qualification asymmetry (`art16_officer_qualifications_iff`), Arts. 17–22 investment declarations, non-compete, 12 duties, 8 prohibitions, holder-interest priority, and risk-reserve conservation (`art22_risk_reserve_iff_and_conservation`), Arts. 23–27 shareholder restrictions, two-step supervision & 3-day lift, crisis exit-ban/asset-freeze, Arts. 28–31 termination, 6-month succession, exit audit, and private-manager rulemaking |
| `CnLaw/Semantics/CivilCommercial/SecuritiesFunds/FundCustodians.lean` | Arts. 32–43 (12 arts) | Art. 32 dual-track approval (commercial banks jointly approved by CSRC & banking regulator vs. other financial institutions solely by CSRC `art32_custodian_approval_iff`), eight custody conditions, Art. 34 cross-reference scope asymmetry (`art34_cross_reference_iff`), Art. 35 strict manager-custodian separation, 11 custodian duties, Art. 37 dual-track handling of unlawful instructions before vs. after trading-procedure effect (`art37_instruction_handling_iff`), Arts. 20/22 cross-reference, Arts. 39–43 two-step supervision & 3-day lift, 3-year inactivity revocation, termination, 6-month succession, and exit audit |
| `CnLaw/Semantics/CivilCommercial/SecuritiesFunds/OperationAndPublicOffering.lean` | Arts. 44–57 (14 arts) | Closed-end vs. open-end definitions & mutual exclusivity (`art45_closed_and_open_mutually_exclusive`), 7 holder rights & public/private inspection split (`art46_holder_rights_iff`), holder meeting & standing body powers and non-interference rule, Art. 50 public offering threshold (>200 specific targets `art50_public_offering_iff`), 6 registration filings, 17 contract items, 9 prospectus items, 6-month review, Art. 56 3-day pre-sale publication dual-candidate divergence (`art56_advance_3days_candidates_disagree_iff`, `art56_advance_3days_disagreement_witness`), and Art. 57 6-month launch window with post-6-month filing vs. re-registration split |
| `CnLaw/Semantics/CivilCommercial/SecuritiesFunds/TradingAndDisclosure.lean` | Arts. 61–71, 74–77 (15 arts) | Art. 62 five listing conditions (≥5-year contract, ≥RMB 200M raised, ≥1,000 holders `art62_listing_conditions_iff`), exchange listing rules & four delisting triggers, Art. 66 default business-day schedule vs. contractual-schedule compliance (preserving `.undetermined` when override is known but compliance is unverified) and subscription/redemption formation vs. effectiveness split (`art66_formation_effectiveness_iff`, `art66_contract_schedule_regression`), Art. 67 timely payout, three statutory exceptions, and independent same-day CSRC filing duty conjoined into overall compliance while preserving the no-exception timely-payout baseline (`art67_redemption_payment_iff`, `art67_same_day_filing_regression`), Art. 68 generic CSRC-delegated liquidity reserve check over externally verified qualifying liquid assets & ratio base with open-end and special-variety exemption—machine-verified to align with `SecuritiesFunds/InvestmentLimits.lean` Measures Art. 28 (NAV base, cash + ≤1-year government bonds, 5% boundary, and special-variety exemption; `art68_liquidity_reserve_iff`, `art68_measures_art28_alignment_and_boundaries`), Art. 69 fail-closed integer-fen pricing, Art. 70 0.5% NAV error threshold & dual-candidate divergence (`art70_half_percent_candidates_disagree_iff`, `art70_half_percent_disagreement_witness`), Art. 71 portfolio investment, and Arts. 74–77 disclosure quality, timing, 11 categories, and 5 prohibitions |
| `CnLaw/Semantics/CivilCommercial/SecuritiesFunds/ContractChangeAndPrivateFunds.lean` | Arts. 78–82, 88–96 (14 arts) | Mode conversion/merger, Art. 79 closed-end expansion/extension (2-year clean penalty window), Art. 80 four contract termination triggers (6-month succession failure), liquidation procedure & Art. 82 exact pro-rata distribution bounds (`art82_distribution_bounds`), Arts. 88–96 default private custody with contractual opt-out, association registration, unregistered "fund" name bar, non-qualified investor & public promotion bars, 11 private contract terms & transfer compliance, Art. 93 unlimited-joint private fund deficit conservation (`art93_unlimited_joint_iff_and_conservation`), post-raising filing & investment scope, contractual info provision, and private-to-public approval |
| `CnLaw/Semantics/CivilCommercial/SecuritiesFunds/ServiceProvidersAndAssociation.lean` | Arts. 97–118 (22 arts) | Registration/filing for 7 public fund service categories, risk disclosure & suitability, payment settlement, Art. 100 settlement-fund bankruptcy/enforcement ring-fencing & anti-misappropriation, Art. 101 delegation scope & statutory non-exemption (`art101_delegation_non_exemption_iff`), Art. 102 pledge registration & ≥20-year post-closure retention (`art102_registration_retention_iff`), advisory/rating/IT/law-and-accounting firm joint liability (`art106_intermediary_liability_iff`)/disaster recovery & confidentiality, Arts. 108–111 mandatory vs. optional association membership, governance, charter & 8 duties, Arts. 112–118 CSRC duties, 7 enforcement measures (chief approval & 15+15 trading-day cap `art113_enforcement_measures_iff`), ≥2-inspector rule, integrity, cooperation, criminal referral, and revolving-door bar |
| `CnLaw/Semantics/CivilCommercial/SecuritiesFunds/LegalLiabilityCore.lean` | Arts. 120–128, 131–137 (16 arts) | Art. 120 dual-paragraph Art. 17 penalties, Arts. 121/123/124/125/133/135 RMB 1M dual-tier 1x–5x vs. RMB 100k–1M bands & responsible-person sanctions (including Art. 123(2) disgorgement to fund property with statutory proviso `art123_penalty_and_disgorgement_iff`), Art. 122 segregation penalty, Arts. 126/132 discretionary fine ceilings, Art. 127 unauthorized public raising refund-with-interest & 1%–5% exact cross-multiplied fine (`art127_penalty_iff`), Art. 128 RMB 500k dual-tier band, Arts. 131/134/137 disclosure/unfiled-private/misleading-sales penalties, and Art. 136 RMB 300k dual-tier band |
| `CnLaw/Semantics/CivilCommercial/SecuritiesFunds/LegalLiabilityAndSupplementary.lean` | Arts. 138–154 (17 arts) | Arts. 138–139 payment & misappropriation penalties, Art. 140 two-tier registrar escalation (conditional vs. mandatory stop-business `art140_registrar_penalties_iff`), Arts. 141–142/144 advisory/rating/IT/leak penalties, Art. 143 1x–5x revenue fine without fixed fallback & zero-revenue boundary (`art143_zero_revenue_positive_fine_rejected`), Art. 145 separate vs. joint fiduciary civil liability (`art145_civil_liability_iff`), Arts. 146–149 disciplinary, non-violent public-security, market-ban & criminal referral rules, Art. 150 civil-compensation priority waterfall conservation (`art150_waterfall_conservation_and_priority`) & confiscation-priority dual-candidate divergence (`art150_confiscation_priority_candidates_disagree_iff`), Art. 151 own-assets-only & treasury remittance, and Arts. 152–154 QDII/QFII approval, corporate/partnership funds, and 2013-06-01 effective-date boundary |

### Key Open Boundaries & Candidate Readings

1. **Art. 56(1) Three-Day Pre-Sale Publication Gap (`.unverified` `interpretiveGap` candidate)**: `art56Advance3DaysInclusiveCandidate` (`d ≥ 3`) vs. `art56Advance3DaysStrictCandidate` (`d > 3`), proven to disagree if and only if `saleDate.toOrdinal - pubDate.toOrdinal = 3` (`art56_advance_3days_candidates_disagree_iff`, `art56_advance_3days_disagreement_witness`).
2. **Art. 70(1) 0.5% NAV Valuation Error Threshold (`.unverified` `interpretiveGap` candidate)**: `art70HalfPercentInclusiveCandidate` (`nav ≤ 200 * err`) vs. `art70HalfPercentStrictCandidate` (`nav < 200 * err`), proven to disagree on positive NAV if and only if `nav = 200 * err` (`art70_half_percent_candidates_disagree_iff`).
3. **Art. 143 Absence of Fixed Fallback Fine Band for Zero-Revenue Intermediaries (Open Review Signal)**: Unlike Arts. 121, 123–125, 128, 133, 135–136, and 139, Art. 143 prescribes only 1x–5x business revenue without a fixed-amount fallback; `art143_zero_revenue_positive_fine_rejected` faithfully proves that any positive institutional fine falls outside `1x..5x` when `businessRevenueFen = 0`.
4. **Art. 150 Civil Priority vs. Confiscation of Illegal Gains (`.unverified` `interpretiveGap` candidate)**: Contrasting Art. 150 ("罚款、罚金") against Art. 151(2) ("罚款、罚金和没收的违法所得"), the non-tautological candidates `art150LiteralFinesOnlyCandidate` (`0 < finesDue ∧ assets < civilDue + finesDue`) and `art150SystematicIncludesConfiscationCandidate` (`assets < civilDue + finesDue + confiscationDue`) agree when fines already exceed residual assets or total assets cover all claims, and disagree if and only if `(finesDue = 0 ∨ civilDue + finesDue ≤ assets) ∧ assets < civilDue + finesDue + confiscationDue` (`art150_confiscation_priority_candidates_disagree_iff`, `art150_confiscation_priority_disagreement_witness`).
5. **Art. 154 Retained Historical Effective Date (Non-Defect Statutory Provenance)**: The 2015-04-24 amendment took effect upon promulgation while preserving the 2012 revision's Art. 154 text ("2013-06-01"); the model faithfully encodes the 2013-06-01 textual boundary while distinguishing 2015 amended provisions.

### Complete 141-Article / 200-Quote Concordance & In-Repo `S018` Diff Breakdown

- **Reproducible 200-quote count**: Counts every inline `LawSource.SourceText.inEdition` literal across the 9 chapter modules (`Common.lean`: 0): `ContractChangeAndPrivateFunds.lean` 19 + `FundCustodians.lean` 17 + `FundManagers.lean` 30 + `GeneralProvisions.lean` 18 + `LegalLiabilityAndSupplementary.lean` 22 + `LegalLiabilityCore.lean` 18 + `OperationAndPublicOffering.lean` 26 + `ServiceProvidersAndAssociation.lean` 27 + `TradingAndDisclosure.lean` 23 = **200**.
- **In-repo `S018` programmatic diff breakdown**: All 200 quotations represent the full official text anchored to pinned mirror `lexifina/china-law@8cfb75cfc5/法律/证券投资基金法` (`corpus/catalog/mirror_8cfb75c.json`, `sha256: e72bf4ccf175c48c...`) and audited against `CnLawNational/N/CivilCommercial/S018/Part001.lean` (`L8–L135`) and `Part002.lean` (`L8–L98`):
  1. **Exact verbatim (125)**: Zero character difference against in-repo `S018` `quote` field(s) (single norm or multi-norm concatenation).
  2. **Punctuation / layout normalization only, 0 character diff (25)**: 8 trailing-period omissions in `S018` (Arts. 65, 66(1), 67(2)–(3), 69, 70(2), 71(1)–(2)), 15 multi-norm joining-punctuation normalizations (explicitly including `TradingAndDisclosure.lean:607`, `:704`, `:723` at Art. 70(1) ↔ `S018/Part001.lean:114`, plus Arts. 61, 63, 66(2)–(3), 68, 100(2), 101, 102(3), 103, 104, 107, 108(2)), and 2 paragraph-newline layout differences (Art. 13 `FundManagers.lean:84`, Art. 77 `TradingAndDisclosure.lean:875`).
  3. **Verbatim first sentence + responsible-person second sentence stored in structured `what`/`amt` fields (13)**: In Chapter 14 penalties, `S018/Part002.lean` places only the institutional-penalty sentence in `quote` while recording the responsible-person sanction sentence in structured `what`/`amt` fields; our models quote the complete official two-sentence text across all 13 instances: Art. 133 (`LegalLiabilityCore.lean:544` ↔ `Part002.lean:74`), **Art. 134** (`LegalLiabilityCore.lean:586` ↔ `Part002.lean:75`), Art. 135 (`:624` ↔ `:76`), **Art. 136** (`LegalLiabilityCore.lean:668` ↔ `Part002.lean:77`), Art. 137 (`:712` ↔ `:78`), Arts. 138–142 (`LegalLiabilityAndSupplementary.lean:36, :78, :133, :154, :202, :243` ↔ `Part002.lean:79–84`), **Art. 143** (`LegalLiabilityAndSupplementary.lean:285` ↔ `Part002.lean:85`), and Art. 144 (`:335` ↔ `:86`).
  4. **Verbatim skeleton lead + enumerated sub-items in `cond`/mirror (24)** and **full text containing verbatim skeleton clause (13)** (Arts. 121–124, 126, 97, 106 store the statutory subject in `who` while starting `quote` at the predicate; Arts. 39, 46–48, 64 store lead/items across structured fields and the pinned mirror).

| Article | Model Quote Lines | In-Repo `S018` Lines & Verification Tier |
| --- | --- | --- |
| Art. 1 | `GeneralProvisions.lean`: `L33` | `S018/Part001.lean:8` (1: exact verbatim) |
| Art. 2 | `GeneralProvisions.lean`: `L71` | `S018/Part001.lean:9` (1: exact verbatim) |
| Art. 3 | `GeneralProvisions.lean`: `L133`/`L143`/`L146` | `S018/Part001.lean:10`, `S018/Part001.lean:11`, `S018/Part001.lean:12` (3: exact verbatim) |
| Art. 4 | `GeneralProvisions.lean`: `L180` | `S018/Part001.lean:13` (1: exact verbatim) |
| Art. 5 | `GeneralProvisions.lean`: `L218`/`L230`/`L233`/`L236` | `S018/Part001.lean:14`, `S018/Part001.lean:15`, `S018/Part001.lean:16`, `S018/Part001.lean:17` (4: exact verbatim) |
| Art. 6 | `GeneralProvisions.lean`: `L276` | `S018/Part001.lean:18` (1: exact verbatim) |
| Art. 7 | `GeneralProvisions.lean`: `L305` | `S018/Part001.lean:19` (1: exact verbatim) |
| Art. 8 | `GeneralProvisions.lean`: `L335` | `S018/Part001.lean:20` (1: exact verbatim) |
| Art. 9 | `GeneralProvisions.lean`: `L372`/`L384`/`L387` | `S018/Part001.lean:21`, `S018/Part001.lean:22`, `S018/Part001.lean:23` (3: exact verbatim) |
| Art. 10 | `GeneralProvisions.lean`: `L426` | `S018/Part001.lean:24` (1: exact verbatim) |
| Art. 11 | `GeneralProvisions.lean`: `L457` | `S018/Part001.lean:25` (1: exact verbatim) |
| Art. 12 | `FundManagers.lean`: `L40`/`L49` | `S018/Part001.lean:26`, `S018/Part001.lean:27` (2: exact verbatim) |
| Art. 13 | `FundManagers.lean`: `L84` | `S018/Part001.lean:28` (1: newline layout normalized) |
| Art. 14 | `FundManagers.lean`: `L177`/`L197` | `S018/Part001.lean:29`, `S018/Part001.lean:30` (1×exact verbatim; 1×exact verbatim (multi-norm concat)) |
| Art. 15 | `FundManagers.lean`: `L323` | `S018/Part001.lean:31` (1: verbatim lead + sub-items in cond/mirror) |
| Art. 16 | `FundManagers.lean`: `L383` | `S018/Part001.lean:32` (1: exact verbatim) |
| Art. 17 | `FundManagers.lean`: `L425`/`L435` | `S018/Part001.lean:33`, `S018/Part001.lean:34` (2: exact verbatim) |
| Art. 18 | `FundManagers.lean`: `L464` | `S018/Part001.lean:35` (1: exact verbatim) |
| Art. 19 | `FundManagers.lean`: `L499` | `S018/Part001.lean:36` (1: verbatim lead + sub-items in cond/mirror) |
| Art. 20 | `FundManagers.lean`: `L543` | `S018/Part001.lean:37` (1: verbatim lead + sub-items in cond/mirror) |
| Art. 21 | `FundManagers.lean`: `L581`/`L590`/`L593` | `S018/Part001.lean:38`, `S018/Part001.lean:39`, `S018/Part001.lean:40` (3: exact verbatim) |
| Art. 22 | `FundManagers.lean`: `L629`/`L640` | `S018/Part001.lean:41`, `S018/Part001.lean:42` (2: exact verbatim) |
| Art. 23 | `FundManagers.lean`: `L682`/`L696`/`L699` | `S018/Part001.lean:43`, `S018/Part001.lean:44`, `S018/Part001.lean:45` (1×verbatim lead + sub-items in cond/mirror; 2×exact verbatim) |
| Art. 24 | `FundManagers.lean`: `L755`/`L768` | `S018/Part001.lean:46`, `S018/Part001.lean:47` (1×verbatim lead + sub-items in cond/mirror; 1×exact verbatim (multi-norm concat)) |
| Art. 25 | `FundManagers.lean`: `L804` | `S018/Part001.lean:48` (1: exact verbatim) |
| Art. 26 | `FundManagers.lean`: `L825` | `S018/Part001.lean:49` (1: exact verbatim) |
| Art. 27 | `FundManagers.lean`: `L849` | `S018/Part001.lean:50` (1: verbatim lead + sub-items in cond/mirror) |
| Art. 28 | `FundManagers.lean`: `L876` | `S018/Part001.lean:51` (1: verbatim lead + sub-items in cond/mirror) |
| Art. 29 | `FundManagers.lean`: `L905`/`L916` | `S018/Part001.lean:52`, `S018/Part001.lean:53` (2: exact verbatim (multi-norm)) |
| Art. 30 | `FundManagers.lean`: `L948` | `S018/Part001.lean:54` (1: exact verbatim) |
| Art. 31 | `FundManagers.lean`: `L977` | `S018/Part001.lean:55` (1: exact verbatim) |
| Art. 32 | `FundCustodians.lean`: `L33`/`L45` | `S018/Part001.lean:56`, `S018/Part001.lean:57` (1×exact verbatim; 1×exact verbatim (multi-norm)) |
| Art. 33 | `FundCustodians.lean`: `L80` | `S018/Part001.lean:58` (1: verbatim lead + sub-items in cond/mirror) |
| Art. 34 | `FundCustodians.lean`: `L120`/`L129` | `S018/Part001.lean:59`, `S018/Part001.lean:60` (2: exact verbatim) |
| Art. 35 | `FundCustodians.lean`: `L159` | `S018/Part001.lean:61` (1: exact verbatim) |
| Art. 36 | `FundCustodians.lean`: `L195` | `S018/Part001.lean:62` (1: verbatim lead + sub-items in cond/mirror) |
| Art. 37 | `FundCustodians.lean`: `L240`/`L252` | `S018/Part001.lean:63`, `S018/Part001.lean:64` (2: exact verbatim) |
| Art. 38 | `FundCustodians.lean`: `L285` | `S018/Part001.lean:65` (1: exact verbatim) |
| Art. 39 | `FundCustodians.lean`: `L320`/`L333` | `S018/Part001.lean:66`, `S018/Part001.lean:67` (1×contains verbatim N-quote + items/context (mirror); 1×exact verbatim (multi-norm)) |
| Art. 40 | `FundCustodians.lean`: `L371` | `S018/Part001.lean:68` (1: verbatim lead + sub-items in cond/mirror) |
| Art. 41 | `FundCustodians.lean`: `L415` | `S018/Part001.lean:69` (1: verbatim lead + sub-items in cond/mirror) |
| Art. 42 | `FundCustodians.lean`: `L444`/`L455` | `S018/Part001.lean:70`, `S018/Part001.lean:71` (2: exact verbatim (multi-norm)) |
| Art. 43 | `FundCustodians.lean`: `L487` | `S018/Part001.lean:72` (1: exact verbatim) |
| Art. 44 | `OperationAndPublicOffering.lean`: `L32` | `S018/Part001.lean:73` (1: exact verbatim) |
| Art. 45 | `OperationAndPublicOffering.lean`: `L61`/`L71`/`L74` | `S018/Part001.lean:74`, `S018/Part001.lean:75`, `S018/Part001.lean:76` (2×exact verbatim; 1×exact verbatim (multi-norm)) |
| Art. 46 | `OperationAndPublicOffering.lean`: `L126`/`L136` | `S018/Part001.lean:77`, `S018/Part001.lean:78` (1×contains verbatim N-quote + items/context (mirror); 1×exact verbatim (multi-norm)) |
| Art. 47 | `OperationAndPublicOffering.lean`: `L170` | `S018/Part001.lean:79` (1: contains verbatim N-quote + items/context (mirror)) |
| Art. 48 | `OperationAndPublicOffering.lean`: `L209`/`L220` | `S018/Part001.lean:80`, `S018/Part001.lean:81` (1×contains verbatim N-quote + items/context (mirror); 1×exact verbatim) |
| Art. 49 | `OperationAndPublicOffering.lean`: `L252` | `S018/Part001.lean:82` (1: exact verbatim) |
| Art. 50 | `OperationAndPublicOffering.lean`: `L292`/`L303`/`L306` | `S018/Part001.lean:83`, `S018/Part001.lean:84`, `S018/Part001.lean:85` (1×exact verbatim (multi-norm); 2×exact verbatim) |
| Art. 51 | `OperationAndPublicOffering.lean`: `L345` | `S018/Part001.lean:86` (1: verbatim lead + sub-items in cond/mirror) |
| Art. 52 | `OperationAndPublicOffering.lean`: `L380` | `S018/Part001.lean:87` (1: verbatim lead + sub-items in cond/mirror) |
| Art. 53 | `OperationAndPublicOffering.lean`: `L421` | `S018/Part001.lean:88` (1: verbatim lead + sub-items in cond/mirror) |
| Art. 54 | `OperationAndPublicOffering.lean`: `L452` | `S018/Part001.lean:89` (1: exact verbatim) |
| Art. 55 | `OperationAndPublicOffering.lean`: `L485`/`L492` | `S018/Part001.lean:90`, `S018/Part001.lean:91` (2: exact verbatim) |
| Art. 56 | `OperationAndPublicOffering.lean`: `L518`/`L528`/`L531`/`L555`/`L574` | `S018/Part001.lean:92`, `S018/Part001.lean:93`, `S018/Part001.lean:94` (5: exact verbatim) |
| Art. 57 | `OperationAndPublicOffering.lean`: `L631`/`L644` | `S018/Part001.lean:95`, `S018/Part001.lean:96` (2: exact verbatim (multi-norm)) |
| Art. 61 | `TradingAndDisclosure.lean`: `L35` | `S018/Part001.lean:101` (1: multi-norm punctuation normalized) |
| Art. 62 | `TradingAndDisclosure.lean`: `L64` | `S018/Part001.lean:102` (1: verbatim lead + sub-items in cond/mirror) |
| Art. 63 | `TradingAndDisclosure.lean`: `L103` | `S018/Part001.lean:103` (1: multi-norm punctuation normalized) |
| Art. 64 | `TradingAndDisclosure.lean`: `L133` | `S018/Part001.lean:104` (1: contains verbatim N-quote + items/context (mirror)) |
| Art. 65 | `TradingAndDisclosure.lean`: `L174` | `S018/Part001.lean:105` (1: trailing period normalized) |
| Art. 66 | `TradingAndDisclosure.lean`: `L211`/`L227`/`L230` | `S018/Part001.lean:106`, `S018/Part001.lean:107`, `S018/Part001.lean:108` (1×trailing period normalized; 2×multi-norm punctuation normalized) |
| Art. 67 | `TradingAndDisclosure.lean`: `L305`/`L320`/`L323` | `S018/Part001.lean:109`, `S018/Part001.lean:110`, `S018/Part001.lean:111` (1×verbatim lead + sub-items in cond/mirror; 2×trailing period normalized) |
| Art. 68 | `TradingAndDisclosure.lean`: `L408` | `S018/Part001.lean:112` (1: multi-norm punctuation normalized) |
| Art. 69 | `TradingAndDisclosure.lean`: `L556` | `S018/Part001.lean:113` (1: trailing period normalized) |
| Art. 70 | `TradingAndDisclosure.lean`: `L607`/`L625`/`L704`/`L723` | `S018/Part001.lean:114`, `S018/Part001.lean:115` (3×multi-norm punctuation normalized; 1×trailing period normalized) |
| Art. 71 | `TradingAndDisclosure.lean`: `L766`/`L773` | `S018/Part001.lean:116`, `S018/Part001.lean:117` (2: trailing period normalized) |
| Art. 74 | `TradingAndDisclosure.lean`: `L797` | `S018/Part001.lean:121` (1: exact verbatim) |
| Art. 75 | `TradingAndDisclosure.lean`: `L820` | `S018/Part001.lean:122` (1: exact verbatim) |
| Art. 76 | `TradingAndDisclosure.lean`: `L845` | `S018/Part001.lean:123` (1: verbatim lead + sub-items in cond/mirror) |
| Art. 77 | `TradingAndDisclosure.lean`: `L875` | `S018/Part001.lean:124` (1: newline layout normalized) |
| Art. 78 | `ContractChangeAndPrivateFunds.lean`: `L32` | `S018/Part001.lean:125` (1: exact verbatim) |
| Art. 79 | `ContractChangeAndPrivateFunds.lean`: `L57` | `S018/Part001.lean:126` (1: verbatim lead + sub-items in cond/mirror) |
| Art. 80 | `ContractChangeAndPrivateFunds.lean`: `L110` | `S018/Part001.lean:127` (1: verbatim lead + sub-items in cond/mirror) |
| Art. 81 | `ContractChangeAndPrivateFunds.lean`: `L151`/`L162`/`L165` | `S018/Part001.lean:128`, `S018/Part001.lean:129`, `S018/Part001.lean:130` (3: exact verbatim) |
| Art. 82 | `ContractChangeAndPrivateFunds.lean`: `L197` | `S018/Part001.lean:131` (1: exact verbatim) |
| Art. 88 | `ContractChangeAndPrivateFunds.lean`: `L252` | `S018/Part002.lean:17` (1: exact verbatim) |
| Art. 89 | `ContractChangeAndPrivateFunds.lean`: `L273` | `S018/Part002.lean:18` (1: exact verbatim) |
| Art. 90 | `ContractChangeAndPrivateFunds.lean`: `L295` | `S018/Part002.lean:19` (1: exact verbatim) |
| Art. 91 | `ContractChangeAndPrivateFunds.lean`: `L323` | `S018/Part002.lean:20` (1: exact verbatim) |
| Art. 92 | `ContractChangeAndPrivateFunds.lean`: `L360`/`L371` | `S018/Part002.lean:21`, `S018/Part002.lean:22` (1×verbatim lead + sub-items in cond/mirror; 1×exact verbatim) |
| Art. 93 | `ContractChangeAndPrivateFunds.lean`: `L413`/`L427` | `S018/Part002.lean:23`, `S018/Part002.lean:24` (1×exact verbatim; 1×verbatim lead + sub-items in cond/mirror) |
| Art. 94 | `ContractChangeAndPrivateFunds.lean`: `L468`/`L479` | `S018/Part002.lean:25`, `S018/Part002.lean:26` (2: exact verbatim) |
| Art. 95 | `ContractChangeAndPrivateFunds.lean`: `L510` | `S018/Part002.lean:27` (1: exact verbatim) |
| Art. 96 | `ContractChangeAndPrivateFunds.lean`: `L535` | `S018/Part002.lean:28` (1: exact verbatim) |
| Art. 97 | `ServiceProvidersAndAssociation.lean`: `L33` | `S018/Part002.lean:29` (1: contains verbatim N-quote + subject/context (fields & mirror)) |
| Art. 98 | `ServiceProvidersAndAssociation.lean`: `L56` | `S018/Part002.lean:30` (1: exact verbatim) |
| Art. 99 | `ServiceProvidersAndAssociation.lean`: `L79` | `S018/Part002.lean:31` (1: exact verbatim) |
| Art. 100 | `ServiceProvidersAndAssociation.lean`: `L108`/`L118` | `S018/Part002.lean:32`, `S018/Part002.lean:33` (1×exact verbatim (multi-norm); 1×multi-norm punctuation normalized) |
| Art. 101 | `ServiceProvidersAndAssociation.lean`: `L153` | `S018/Part002.lean:34` (1: multi-norm punctuation normalized) |
| Art. 102 | `ServiceProvidersAndAssociation.lean`: `L197`/`L208`/`L211` | `S018/Part002.lean:35`, `S018/Part002.lean:36`, `S018/Part002.lean:37` (2×exact verbatim (multi-norm); 1×multi-norm punctuation normalized) |
| Art. 103 | `ServiceProvidersAndAssociation.lean`: `L243` | `S018/Part002.lean:38` (1: multi-norm punctuation normalized) |
| Art. 104 | `ServiceProvidersAndAssociation.lean`: `L270` | `S018/Part002.lean:39` (1: multi-norm punctuation normalized) |
| Art. 105 | `ServiceProvidersAndAssociation.lean`: `L296` | `S018/Part002.lean:40` (1: exact verbatim (multi-norm)) |
| Art. 106 | `ServiceProvidersAndAssociation.lean`: `L331` | `S018/Part002.lean:41` (1: contains verbatim N-quote + subject/context (fields & mirror)) |
| Art. 107 | `ServiceProvidersAndAssociation.lean`: `L362` | `S018/Part002.lean:42` (1: multi-norm punctuation normalized) |
| Art. 108 | `ServiceProvidersAndAssociation.lean`: `L399`/`L408` | `S018/Part002.lean:43`, `S018/Part002.lean:44` (1×exact verbatim; 1×multi-norm punctuation normalized) |
| Art. 109 | `ServiceProvidersAndAssociation.lean`: `L435`/`L441` | `S018/Part002.lean:45`, `S018/Part002.lean:46` (2: exact verbatim) |
| Art. 110 | `ServiceProvidersAndAssociation.lean`: `L462` | `S018/Part002.lean:47` (1: exact verbatim) |
| Art. 111 | `ServiceProvidersAndAssociation.lean`: `L486` | `S018/Part002.lean:48` (1: verbatim lead + sub-items in cond/mirror) |
| Art. 112 | `ServiceProvidersAndAssociation.lean`: `L522` | `S018/Part002.lean:49` (1: verbatim lead + sub-items in cond/mirror) |
| Art. 113 | `ServiceProvidersAndAssociation.lean`: `L562` | `S018/Part002.lean:50` (1: verbatim lead + sub-items in cond/mirror) |
| Art. 114 | `ServiceProvidersAndAssociation.lean`: `L615` | `S018/Part002.lean:51` (1: exact verbatim) |
| Art. 115 | `ServiceProvidersAndAssociation.lean`: `L645` | `S018/Part002.lean:52` (1: exact verbatim) |
| Art. 116 | `ServiceProvidersAndAssociation.lean`: `L670` | `S018/Part002.lean:53` (1: exact verbatim) |
| Art. 117 | `ServiceProvidersAndAssociation.lean`: `L692` | `S018/Part002.lean:54` (1: exact verbatim) |
| Art. 118 | `ServiceProvidersAndAssociation.lean`: `L714` | `S018/Part002.lean:55` (1: exact verbatim) |
| Art. 120 | `LegalLiabilityCore.lean`: `L47`/`L63` | `S018/Part002.lean:58`, `S018/Part002.lean:59` (2: exact verbatim) |
| Art. 121 | `LegalLiabilityCore.lean`: `L105` | `S018/Part002.lean:60` (1: contains verbatim N-quote + subject/context (fields & mirror)) |
| Art. 122 | `LegalLiabilityCore.lean`: `L145` | `S018/Part002.lean:61` (1: contains verbatim N-quote + subject/context (fields & mirror)) |
| Art. 123 | `LegalLiabilityCore.lean`: `L195`/`L214` | `S018/Part002.lean:62`, `S018/Part002.lean:63` (2: contains verbatim N-quote + subject/context (fields & mirror)) |
| Art. 124 | `LegalLiabilityCore.lean`: `L261` | `S018/Part002.lean:64` (1: contains verbatim N-quote + subject/context (fields & mirror)) |
| Art. 125 | `LegalLiabilityCore.lean`: `L306` | `S018/Part002.lean:65` (1: exact verbatim) |
| Art. 126 | `LegalLiabilityCore.lean`: `L348` | `S018/Part002.lean:66` (1: contains verbatim N-quote + subject/context (fields & mirror)) |
| Art. 127 | `LegalLiabilityCore.lean`: `L382` | `S018/Part002.lean:67` (1: exact verbatim) |
| Art. 128 | `LegalLiabilityCore.lean`: `L425` | `S018/Part002.lean:68` (1: exact verbatim) |
| Art. 131 | `LegalLiabilityCore.lean`: `L468` | `S018/Part002.lean:72` (1: exact verbatim) |
| Art. 132 | `LegalLiabilityCore.lean`: `L508` | `S018/Part002.lean:73` (1: exact verbatim) |
| Art. 133 | `LegalLiabilityCore.lean`: `L544` | `S018/Part002.lean:74` (1: verbatim 1st sentence + responsible-person sentence in what/amt & mirror) |
| Art. 134 | `LegalLiabilityCore.lean`: `L586` | `S018/Part002.lean:75` (1: verbatim 1st sentence + responsible-person sentence in what/amt & mirror) |
| Art. 135 | `LegalLiabilityCore.lean`: `L624` | `S018/Part002.lean:76` (1: verbatim 1st sentence + responsible-person sentence in what/amt & mirror) |
| Art. 136 | `LegalLiabilityCore.lean`: `L668` | `S018/Part002.lean:77` (1: verbatim 1st sentence + responsible-person sentence in what/amt & mirror) |
| Art. 137 | `LegalLiabilityCore.lean`: `L712` | `S018/Part002.lean:78` (1: verbatim 1st sentence + responsible-person sentence in what/amt & mirror) |
| Art. 138 | `LegalLiabilityAndSupplementary.lean`: `L36` | `S018/Part002.lean:79` (1: verbatim 1st sentence + responsible-person sentence in what/amt & mirror) |
| Art. 139 | `LegalLiabilityAndSupplementary.lean`: `L78` | `S018/Part002.lean:80` (1: verbatim 1st sentence + responsible-person sentence in what/amt & mirror) |
| Art. 140 | `LegalLiabilityAndSupplementary.lean`: `L133`/`L154` | `S018/Part002.lean:81`, `S018/Part002.lean:82` (2: verbatim 1st sentence + responsible-person sentence in what/amt & mirror) |
| Art. 141 | `LegalLiabilityAndSupplementary.lean`: `L202` | `S018/Part002.lean:83` (1: verbatim 1st sentence + responsible-person sentence in what/amt & mirror) |
| Art. 142 | `LegalLiabilityAndSupplementary.lean`: `L243` | `S018/Part002.lean:84` (1: verbatim 1st sentence + responsible-person sentence in what/amt & mirror) |
| Art. 143 | `LegalLiabilityAndSupplementary.lean`: `L285` | `S018/Part002.lean:85` (1: verbatim 1st sentence + responsible-person sentence in what/amt & mirror) |
| Art. 144 | `LegalLiabilityAndSupplementary.lean`: `L335` | `S018/Part002.lean:86` (1: verbatim 1st sentence + responsible-person sentence in what/amt & mirror) |
| Art. 145 | `LegalLiabilityAndSupplementary.lean`: `L384`/`L394` | `S018/Part002.lean:87`, `S018/Part002.lean:88` (1×exact verbatim; 1×exact verbatim (multi-norm)) |
| Art. 146 | `LegalLiabilityAndSupplementary.lean`: `L430` | `S018/Part002.lean:89` (1: exact verbatim) |
| Art. 147 | `LegalLiabilityAndSupplementary.lean`: `L459` | `S018/Part002.lean:90` (1: exact verbatim) |
| Art. 148 | `LegalLiabilityAndSupplementary.lean`: `L481` | `S018/Part002.lean:91` (1: exact verbatim) |
| Art. 149 | `LegalLiabilityAndSupplementary.lean`: `L502` | `S018/Part002.lean:92` (1: exact verbatim) |
| Art. 150 | `LegalLiabilityAndSupplementary.lean`: `L532`/`L570`/`L590` | `S018/Part002.lean:93` (3: exact verbatim) |
| Art. 151 | `LegalLiabilityAndSupplementary.lean`: `L651`/`L659` | `S018/Part002.lean:94`, `S018/Part002.lean:95` (2: exact verbatim) |
| Art. 152 | `LegalLiabilityAndSupplementary.lean`: `L686` | `S018/Part002.lean:96` (1: exact verbatim) |
| Art. 153 | `LegalLiabilityAndSupplementary.lean`: `L717` | `S018/Part002.lean:97` (1: exact verbatim) |
| Art. 154 | `LegalLiabilityAndSupplementary.lean`: `L746` | `S018/Part002.lean:98` (1: exact verbatim) |
