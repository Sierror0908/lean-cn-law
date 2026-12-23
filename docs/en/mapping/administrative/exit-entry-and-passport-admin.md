## Comprehensive Formalization of the Exit and Entry Administration Law and Passport Law

This topic completes all **97 previously uncovered articles** across two core Chinese administrative statutes with zero overlap against the existing modules (`EntryExit.StayAndResidence`, `EntryExit.DetentionAndRepatriation`, `Passport.Issuance`, and `PublicServices.Identity`), bringing both statutes to 100% substantive formal coverage:

- [Exit and Entry Administration Law of the People's Republic of China](https://www.nia.gov.cn/n741440/n741547/c1013311/content.html) (`cn_04_058`), adopted 2012-06-30 and effective 2013-07-01: adds all 80 remaining articles (Arts. 1–14, 15–28, 31, 35–38, 40–49, 50–57, 65–88, and 89–93), reaching 93/93 live articles.
- [Passport Law of the People's Republic of China](https://www.nia.gov.cn/n741440/n741547/c1014017/content.html) (`cn_04_048`), adopted 2006-04-29 and effective 2007-01-01: adds all 17 remaining articles (Arts. 1, 2, 5, 8, 9, 12, 15, and 17–26), reaching 26/26 live articles.

All **157** `.registered` statutory quotations (Exit-Entry Law: 131, Passport Law: 26) are programmatically audited against the in-repo generated statutory text (`CnLawNational/N/Administrative/S048.lean:15-59`, `S058/Part001.lean:8-135`, `S058/Part002.lean:8-38`) and the pinned official mirror `lexifina/china-law@8cfb75cfc5` (`corpus/catalog/mirror_8cfb75c.json`: `法律/出境入境管理法` `sha256: 49aeedb670e38e31...`, `法律/护照法` `sha256: 6f38f498cdd39d48...`): **131** exact verbatim matches to in-repo `quote` fields (including multi-norm concatenations and Art. 16(2) reordered norms), **3** multi-norm punctuation-only normalizations (0 char diff; Arts. 13, 37, 46), **18** verbatim skeleton leads with enumerated items in `cond`/mirror, and **5** full-paragraph quotes containing the verbatim skeleton sentence (Exit-Entry Arts. 14, 19, 20, 87 and Passport Art. 26), with 0 mismatches; see Section 4 below for the complete 97-article / 157-quote concordance. Companion-norm verification covers the Implementing Regulations on Entry and Exit of Foreigners (Arts. 21 and 29) and the Ministry of Public Security Measures for Issuing Ordinary Passports and Exit-Entry Permits (Arts. 17 and 27). All new Lean modules live under `CnLaw.Semantics.Administrative.ExitEntryAndPassport.*`.

### 1. Module and Provision Map

| Module | Statutes & Articles | Core Rules & Boundaries | Representative Proofs |
| --- | --- | --- | --- |
| `GeneralAndCitizens` | Exit-Entry Law Arts. 1–14, 89–93 (19 articles) | Four statutory domains, MPS/MFA/border-inspection/local-police competence and delegation, open-port rule with special-location exception and mandatory customs notice for cargo inspection, citizen passport/visa-exemption/seafarer duties, six citizen exit-ban grounds, dual-channel return settlement and seven domestic identity-proof affairs for overseas-settled citizens, statute-scoped definitions of exit/entry/foreigner, diplomatic special-law precedence, and 2013-07-01 commencement repealing the two 1985 laws | `art2Applicability_iff`, `art6PortBorderControl_spec`, `art9DestinationPermit_iff`, `art12CitizenExitBan_iff`, `art89StatutoryTerms_spec`, `art91DiplomaticPrecedence_iff`, `art93Commencement_boundary` |
| `ForeignerVisaAndEntry` | Exit-Entry Law Arts. 15–28 (14 articles) | Four visa categories with separated MFA vs. State Council rulemaking authority, port visas limited to single entry and 30-day stay, six visa refusal grounds with no-reasons rule (and systematic precedence across Arts. 16, 21, and 91), 24-hour in-port transit visa exemption, 15-day temporary entry permit with three-party guarantees, Art. 24 foreigner entry clearance with full established and negated biconditionals preserving undetermined status (aligned across all swept tri-state theorems in this topic), Art. 25 entry refusal cross-referencing strictly Art. 21(1)(1)–(4) (excluding items 5–6), and Art. 28 foreigner exit bans including the prisoner-transfer treaty exception and unpaid-wages ban | `art16Rulemaking_partition`, `art16_art21_art91_tension_resolved`, `art20PortVisa_boundary`, `art22Transit24h_boundary`, `art23TemporaryEntry_boundary`, `art24ForeignerEntryClearance_iff`, `art25_excludes_art21_items5_and_6`, `art28TreatyTransfer_exception` |
| `StayWorkAndPermanentResidence` | Exit-Entry Law Arts. 31, 35–38, 40–49 (15 articles) | Five residence-permit refusal grounds and Art. 31(2) stay-to-residence conversion requiring prefecture-level-city or higher police approval (waiving item 1 visa mismatch only, never fraud or items 2–5), five final refusal categories under Art. 36, purpose consistency and timely departure linked to the Art. 29(3) cumulative extension cap, age-16 carrying duty, 60-day newborn registration, dual work-permit plus work-residence requirement (contrasted with Art. 48 permanent resident work rights), three illegal-employment grounds, restricted zones, two-stage refugee documents, and MPS permanent-residence approval and revocation | `art31Conversion_scope_and_limits`, `art30_art31_filing_does_not_override_refusal`, `art36IsFinalDecision_iff`, `art37_art29_cap_reached_forces_departure`, `art38CarryDuty_age16_boundary`, `art40BirthReg_60day_boundary`, `art41WorkDualPermit_requires_both`, `art41WorkDualPermit_spec`, `art48PermanentResidentRights_spec`, `art49PermanentResidenceRevoke_iff` |
| `TransportAndInvestigation` | Exit-Entry Law Arts. 50–57, 65–69 (13 articles) | First-arrival/last-departure inspection and sealed-window prohibition, advance reporting, inbound carrier duty to remove inadmissible passengers, three border-supervision triggers, foreign-vessel boarding and berthing permits, force-majeure emergency three-element defense for non-open ports, transport exit-entry prohibition with mandatory immediate release once grounds clear, two-tier agency filing, ban notice and revocation duty, Art. 66 body-search safeguard requiring two same-gender officers, document cancellation/nullity/impersonation confiscation, discretionary vs. mandatory seizure, three-organ authenticity competence, plus Art. 61 unidentified-person restriction cap defeat and Art. 63 unbounded pre-repatriation custody | `art50TransportInspection_spec`, `art55NonOpenPort_emergency_iff`, `art56Release_complement`, `art65BanNotice_revocation_requires_both`, `art66BodySearch_safeguards`, `art67Impersonated_confiscable_even_if_valid`, `art68PoliceSeizure_distinction`, `art61_unidentified_restriction_defeats_60day_cap`, `art63_pre_repatriation_custody_unbounded_for_all_days` |
| `LegalLiabilityAndDefects` | Exit-Entry Law Arts. 70–88 (19 articles) | Default county-level police and border-inspection penalty competence vs. the 5,000-yuan delegation ceiling for police exit-entry administrations, exact integer-cent penalty models across Arts. 71–85 (including Art. 71 optional serious-tier fine floor dropping to 0 and full-component universal spec, Art. 75 calendar 6-month to 3-year ban and scope narrowing, Art. 78 500-yuan/day 20-day cap, 10-day competence crossover, and universal spec, Art. 80 universal formulas locking all three per-person capped fines over arbitrary person counts, worker ordinary/severe fine and detention bounds over arbitrary severity, and confiscation conditioned on tri-state illegal gains without assuming gains exist, Art. 81 MPS final expulsion and calendar 10-year entry ban including the `2024-02-29` leap-day boundary, and Art. 83(2) uncapped per-person carrier liability with universal spec), Art. 86 universal tri-state trigger/exclusion/undetermined specification over arbitrary organ and fine amount plus chapter-wide reachability, and Art. 87 15-day bank payment with on-the-spot collection distinct from Art. 86 on-the-spot decisions | `art70ExitEntryAdmin_5000yuan_boundary`, `art71_serious_optional_fine_floor_below_normal`, `art71IllegalCrossingPenalty_spec`, `art75_calendar_boundaries_and_scope_narrowing`, `art78_saturation_competence_and_guardian_boundaries`, `art78IllegalStayPenalty_spec`, `art80_saturation_and_single_person_contrast`, `art80_boundary_transitions_and_severe_toggle`, `art81_ten_year_calendar_and_mps_exclusivity`, `art82_detention_restricted_to_item1`, `art83_para2_unbounded_linear_growth`, `art83TransportPenalties_spec`, `art86_on_site_500yuan_reachability`, `art86_decision_distinct_from_art87_on_site_collection` |
| `PassportAdministration` | Passport Law Arts. 1, 2, 5, 8, 9, 12, 15, 17–26 (17 articles) | Five prohibited passport interferences, ordinary passport filing, diplomatic/service passport holders and seven registration fields (omitting place of issue compared with Art. 7(1) ordinary passports), visual/machine readability and confidentiality, five case-handling seizing organs (noting the 2018 Supervision Law transition), cross-statute multi-reading divergence between Art. 17 and Exit-Entry Law Art. 73, supplying forged or selling passports, Art. 19 explicit routing to Exit-Entry Law Art. 71 (universally locking tri-state routing, tri-state passport confiscation, and independent normal/serious band bounds while separating `.undetermined` from `.negated`), six staff misconduct grounds, design/production split, treasury remittance of fees, travel documents / border permits / seafarer certificates, 2007-01-01 transition, and cross-statute finality contrast | `art2PassportProtection_iff`, `art9OfficialPassportItems_count_is_7`, `art15CaseSeizure_spec`, `art17_vs_art73_cross_law_divergence`, `art18SupplyOrSellPassport_spec`, `art19_routes_cleanly_to_art71`, `art21DesignAndProduction_partition`, `art26Commencement_boundaries`, `cross_statute_finality_contrast` |

### 2. Formally Proved Structural Findings and Open Doctrinal Questions

Following the no-hiding rule, all proofs record the literal statutory structure without inserting extra-statutory conditions, leaving final doctrinal classification (legislative technical defect, interpretive gap, or deliberate legislative design) to legal reviewers:

1. **Cross-statute divergence on serious fraudulent passport acquisition (Passport Law Art. 17 vs. Exit-Entry Law Art. 73)** (`art17_vs_art73_cross_law_divergence`): For non-criminal serious fraudulent acquisition of a PRC passport, the lex specialis reading (Passport Law Art. 17, echoed by Art. 27 of the MPS Ordinary Passport Measures) caps the fine at 5,000 yuan with 0 detention days, whereas the lex posterior reading (Exit-Entry Law Arts. 11 and 73 covering exit-entry documents generally) authorizes 10–15 days of detention plus a mandatory 5,000–20,000 yuan fine. Both open readings are encoded in `CnLaw.Kernel.Interpretation` and proved to disagree on the shared domain.
2. **Repatriation scope asymmetry across Exit-Entry Law Arts. 12(4), 75 and Passport Law Art. 14** (`art75_calendar_boundaries_and_scope_narrowing`): Both Art. 12(4) and Passport Law Art. 14 cover repatriation for illegal exit, illegal residence, or illegal employment, whereas Art. 75 literally covers only citizens repatriated after traveling illegally abroad (`出境后非法前往`), leaving a textual gap for citizens who exited lawfully and were later repatriated solely for illegal stay or work abroad.
3. **Unidentified-person cap defeat under Art. 61 and unbounded pre-repatriation custody under Art. 63** (`art61_unidentified_restriction_defeats_60day_cap`, `art63_pre_repatriation_custody_unbounded_for_all_days`): Cross-checking Art. 29(3) of the Implementing Regulations confirms that neither the statute nor the implementing regulation states a maximum duration or periodic review interval for pre-repatriation custody, contrasting with the mandatory immediate release/revocation loops in Arts. 56(2) and 65.
4. **Chapter 7 arithmetic and competence thresholds** (`art71_serious_optional_fine_floor_below_normal`, `art78_saturation_competence_and_guardian_boundaries`, `art80_saturation_and_single_person_contrast`, `art86_on_site_500yuan_reachability`): Formally characterizes the 0-cent mandatory monetary floor in Art. 71's serious tier (where detention is primary and fine is optional), Art. 78's 20-day fine saturation and 10/11-day split across Art. 70's 5,000-yuan ceiling, Art. 80's 10/20-person caps and 1-person worker-vs-employer ceiling contrast, and the exact reachability set of Art. 86's 500-yuan on-the-spot penalty.
5. **Resolution of automated norm-tension candidates**: Explicitly characterizes the systematic interactions across Arts. 16(2)–(3) / 21 / 91, Arts. 30(1) / 31, Arts. 34(1) / 31 (cross-referenced with Implementing Regulations Art. 21 for stay-permit refusal), and Arts. 37 / 29(3), showing hierarchical ordering rather than logical deadlock.

### 3. Calculation Conventions and Model Boundaries

- All monetary amounts use exact integer cents (`1 yuan = 100 fen`). All statutory calendar-month and calendar-year periods (Art. 75 six months to three years; Art. 81(3) ten years) use `CnLaw.Kernel.TimePeriod.Ymd` (`addMonthsInclusive?` and `addYearsInclusive?`) with zero hardcoded day-count approximations.
- Historical organ names in the unamended 2006 Passport Law (Art. 15 administrative supervision organs and Art. 25 Ministry of Communications) are modeled verbatim with scope notes recording the 2018 Supervision Law and 2008 State Council restructuring.
- External factual determinations, approvals, and discretionary severity findings remain three-valued (`FactStatus`) or `Option` so unresolved facts never collapse to premature approvals or violations.

### 4. Complete 97-Article / 157-Quote In-Repo `S048`/`S058` Concordance

- **Reproducible 157-quote count**: Counts every inline `.registered` quotation literal across the 6 modules: `ForeignerVisaAndEntry.lean` 24 + `GeneralAndCitizens.lean` 29 + `LegalLiabilityAndDefects.lean` 32 + `PassportAdministration.lean` 27 + `StayWorkAndPermanentResidence.lean` 24 + `TransportAndInvestigation.lean` 21 = **157**.
- **In-repo `S048`/`S058` tier summary**: 131 exact verbatim + 3 multi-norm punctuation-normalized (0 char diff) + 18 verbatim lead + sub-items in `cond`/mirror + 5 full paragraph containing verbatim N-quote (mirror) = **157/157 (0 mismatches)**.

| Article | Model Quote Lines | In-Repo `S048`/`S058` Lines & Verification Tier |
| --- | --- | --- |
| Exit-Entry Law Art. 1 | `GeneralAndCitizens.lean`: `L75` | `S058/Part001.lean:8` (1: exact verbatim) |
| Exit-Entry Law Art. 2 | `GeneralAndCitizens.lean`: `L105` | `S058/Part001.lean:9` (1: exact verbatim) |
| Exit-Entry Law Art. 3 | `GeneralAndCitizens.lean`: `L162`/`L166` | `S058/Part001.lean:11`, `S058/Part001.lean:10` (1×exact verbatim (multi-norm); 1×exact verbatim) |
| Exit-Entry Law Art. 4 | `GeneralAndCitizens.lean`: `L211`/`L215`/`L218`/`L221` | `S058/Part001.lean:13`, `S058/Part001.lean:12`, `S058/Part001.lean:14`, `S058/Part001.lean:15` (1×exact verbatim (multi-norm); 3×exact verbatim) |
| Exit-Entry Law Art. 5 | `GeneralAndCitizens.lean`: `L250` | `S058/Part001.lean:16` (1: exact verbatim) |
| Exit-Entry Law Art. 6 | `GeneralAndCitizens.lean`: `L280`/`L284`/`L287` | `S058/Part001.lean:18`, `S058/Part001.lean:17`, `S058/Part001.lean:19` (3: exact verbatim) |
| Exit-Entry Law Art. 7 | `GeneralAndCitizens.lean`: `L331`/`L335` | `S058/Part001.lean:20`, `S058/Part001.lean:21` (2: exact verbatim) |
| Exit-Entry Law Art. 8 | `GeneralAndCitizens.lean`: `L362` | `S058/Part001.lean:22` (1: exact verbatim) |
| Exit-Entry Law Art. 9 | `GeneralAndCitizens.lean`: `L397`/`L401`/`L404` | `S058/Part001.lean:24`, `S058/Part001.lean:23`, `S058/Part001.lean:25` (3: exact verbatim) |
| Exit-Entry Law Art. 10 | `GeneralAndCitizens.lean`: `L441` | `S058/Part001.lean:26` (1: exact verbatim) |
| Exit-Entry Law Art. 11 | `GeneralAndCitizens.lean`: `L472`/`L476`; `PassportAdministration.lean`: `L410` | `S058/Part001.lean:27`, `S058/Part001.lean:28` (3: exact verbatim) |
| Exit-Entry Law Art. 12 | `GeneralAndCitizens.lean`: `L519` | `S058/Part001.lean:29` (1: verbatim lead + sub-items in cond/mirror) |
| Exit-Entry Law Art. 13 | `GeneralAndCitizens.lean`: `L565` | `S058/Part001.lean:30` (1: multi-norm punctuation normalized) |
| Exit-Entry Law Art. 14 | `GeneralAndCitizens.lean`: `L604` | `S058/Part001.lean:31` (1: contains verbatim N-quote + subject/context (fields & mirror)) |
| Exit-Entry Law Art. 15 | `ForeignerVisaAndEntry.lean`: `L73` | `S058/Part001.lean:32` (1: exact verbatim) |
| Exit-Entry Law Art. 16 | `ForeignerVisaAndEntry.lean`: `L98`/`L121`/`L125`/`L371` | `S058/Part001.lean:33`, `S058/Part001.lean:34`, `S058/Part001.lean:35` (1×exact verbatim; 1×exact verbatim (multi-norm concat); 2×exact verbatim (multi-norm)) |
| Exit-Entry Law Art. 17 | `ForeignerVisaAndEntry.lean`: `L155` | `S058/Part001.lean:36` (1: exact verbatim) |
| Exit-Entry Law Art. 18 | `ForeignerVisaAndEntry.lean`: `L188` | `S058/Part001.lean:37` (1: exact verbatim) |
| Exit-Entry Law Art. 19 | `ForeignerVisaAndEntry.lean`: `L218` | `S058/Part001.lean:38` (1: contains verbatim N-quote + subject/context (fields & mirror)) |
| Exit-Entry Law Art. 20 | `ForeignerVisaAndEntry.lean`: `L260`/`L264`/`L267`/`L270` | `S058/Part001.lean:42`, `S058/Part001.lean:39`, `S058/Part001.lean:40`, `S058/Part001.lean:41` (3×exact verbatim; 1×contains verbatim N-quote + subject/context (fields & mirror)) |
| Exit-Entry Law Art. 21 | `ForeignerVisaAndEntry.lean`: `L327`/`L331` | `S058/Part001.lean:43`, `S058/Part001.lean:44` (1×verbatim lead + sub-items in cond/mirror; 1×exact verbatim) |
| Exit-Entry Law Art. 22 | `ForeignerVisaAndEntry.lean`: `L407` | `S058/Part001.lean:45` (1: verbatim lead + sub-items in cond/mirror) |
| Exit-Entry Law Art. 23 | `ForeignerVisaAndEntry.lean`: `L452`/`L456`/`L459` | `S058/Part001.lean:46`, `S058/Part001.lean:47`, `S058/Part001.lean:48` (1×verbatim lead + sub-items in cond/mirror; 2×exact verbatim) |
| Exit-Entry Law Art. 24 | `ForeignerVisaAndEntry.lean`: `L487` | `S058/Part001.lean:49` (1: exact verbatim) |
| Exit-Entry Law Art. 25 | `ForeignerVisaAndEntry.lean`: `L517`/`L521` | `S058/Part001.lean:50`, `S058/Part001.lean:51` (1×verbatim lead + sub-items in cond/mirror; 1×exact verbatim) |
| Exit-Entry Law Art. 26 | `ForeignerVisaAndEntry.lean`: `L560` | `S058/Part001.lean:52` (1: exact verbatim (multi-norm)) |
| Exit-Entry Law Art. 27 | `ForeignerVisaAndEntry.lean`: `L591` | `S058/Part001.lean:53` (1: exact verbatim) |
| Exit-Entry Law Art. 28 | `ForeignerVisaAndEntry.lean`: `L618` | `S058/Part001.lean:54` (1: verbatim lead + sub-items in cond/mirror) |
| Exit-Entry Law Art. 31 | `StayWorkAndPermanentResidence.lean`: `L95`/`L99` | `S058/Part001.lean:61`, `S058/Part001.lean:62` (1×verbatim lead + sub-items in cond/mirror; 1×exact verbatim) |
| Exit-Entry Law Art. 35 | `StayWorkAndPermanentResidence.lean`: `L158` | `S058/Part001.lean:68` (1: exact verbatim) |
| Exit-Entry Law Art. 36 | `StayWorkAndPermanentResidence.lean`: `L189` | `S058/Part001.lean:69` (1: exact verbatim) |
| Exit-Entry Law Art. 37 | `StayWorkAndPermanentResidence.lean`: `L231` | `S058/Part001.lean:70` (1: multi-norm punctuation normalized) |
| Exit-Entry Law Art. 38 | `StayWorkAndPermanentResidence.lean`: `L281`/`L285` | `S058/Part001.lean:71`, `S058/Part001.lean:72` (2: exact verbatim) |
| Exit-Entry Law Art. 40 | `StayWorkAndPermanentResidence.lean`: `L329`/`L333` | `S058/Part001.lean:75`, `S058/Part001.lean:76` (2: exact verbatim) |
| Exit-Entry Law Art. 41 | `StayWorkAndPermanentResidence.lean`: `L374`/`L378` | `S058/Part001.lean:77`, `S058/Part001.lean:78` (1×exact verbatim (multi-norm); 1×exact verbatim) |
| Exit-Entry Law Art. 42 | `StayWorkAndPermanentResidence.lean`: `L438`/`L442` | `S058/Part001.lean:79`, `S058/Part001.lean:80` (2: exact verbatim) |
| Exit-Entry Law Art. 43 | `StayWorkAndPermanentResidence.lean`: `L472` | `S058/Part001.lean:81` (1: verbatim lead + sub-items in cond/mirror) |
| Exit-Entry Law Art. 44 | `StayWorkAndPermanentResidence.lean`: `L513`/`L517` | `S058/Part001.lean:82`, `S058/Part001.lean:83` (2: exact verbatim) |
| Exit-Entry Law Art. 45 | `StayWorkAndPermanentResidence.lean`: `L551`/`L555` | `S058/Part001.lean:84`, `S058/Part001.lean:85` (2: exact verbatim) |
| Exit-Entry Law Art. 46 | `StayWorkAndPermanentResidence.lean`: `L598` | `S058/Part001.lean:86` (1: multi-norm punctuation normalized) |
| Exit-Entry Law Art. 47 | `StayWorkAndPermanentResidence.lean`: `L634`/`L638` | `S058/Part001.lean:87`, `S058/Part001.lean:88` (2: exact verbatim) |
| Exit-Entry Law Art. 48 | `StayWorkAndPermanentResidence.lean`: `L381`/`L673` | `S058/Part001.lean:89` (2: exact verbatim) |
| Exit-Entry Law Art. 49 | `StayWorkAndPermanentResidence.lean`: `L708` | `S058/Part001.lean:90` (1: verbatim lead + sub-items in cond/mirror) |
| Exit-Entry Law Art. 50 | `TransportAndInvestigation.lean`: `L97`/`L101` | `S058/Part001.lean:91`, `S058/Part001.lean:92` (1×exact verbatim (multi-norm); 1×exact verbatim) |
| Exit-Entry Law Art. 51 | `TransportAndInvestigation.lean`: `L142` | `S058/Part001.lean:93` (1: exact verbatim) |
| Exit-Entry Law Art. 52 | `TransportAndInvestigation.lean`: `L178`/`L182` | `S058/Part001.lean:94`, `S058/Part001.lean:95` (2: exact verbatim) |
| Exit-Entry Law Art. 53 | `TransportAndInvestigation.lean`: `L209` | `S058/Part001.lean:96` (1: verbatim lead + sub-items in cond/mirror) |
| Exit-Entry Law Art. 54 | `TransportAndInvestigation.lean`: `L242`/`L246` | `S058/Part001.lean:97`, `S058/Part001.lean:98` (2: exact verbatim) |
| Exit-Entry Law Art. 55 | `TransportAndInvestigation.lean`: `L281`/`L285` | `S058/Part001.lean:100`, `S058/Part001.lean:99` (1×exact verbatim (multi-norm); 1×exact verbatim) |
| Exit-Entry Law Art. 56 | `TransportAndInvestigation.lean`: `L330`/`L334` | `S058/Part001.lean:101`, `S058/Part001.lean:102` (1×verbatim lead + sub-items in cond/mirror; 1×exact verbatim) |
| Exit-Entry Law Art. 57 | `TransportAndInvestigation.lean`: `L372` | `S058/Part001.lean:103` (1: exact verbatim (multi-norm)) |
| Exit-Entry Law Art. 65 | `TransportAndInvestigation.lean`: `L417` | `S058/Part001.lean:119` (1: exact verbatim) |
| Exit-Entry Law Art. 66 | `TransportAndInvestigation.lean`: `L448` | `S058/Part001.lean:120` (1: exact verbatim (multi-norm)) |
| Exit-Entry Law Art. 67 | `TransportAndInvestigation.lean`: `L487`/`L491`/`L494` | `S058/Part001.lean:121`, `S058/Part001.lean:122`, `S058/Part001.lean:123` (3: exact verbatim) |
| Exit-Entry Law Art. 68 | `TransportAndInvestigation.lean`: `L530`/`L534` | `S058/Part001.lean:124`, `S058/Part001.lean:125` (2: exact verbatim) |
| Exit-Entry Law Art. 69 | `TransportAndInvestigation.lean`: `L567` | `S058/Part001.lean:126` (1: exact verbatim) |
| Exit-Entry Law Art. 70 | `LegalLiabilityAndDefects.lean`: `L100` | `S058/Part001.lean:127` (1: exact verbatim) |
| Exit-Entry Law Art. 71 | `LegalLiabilityAndDefects.lean`: `L137` | `S058/Part001.lean:128` (1: verbatim lead + sub-items in cond/mirror) |
| Exit-Entry Law Art. 72 | `LegalLiabilityAndDefects.lean`: `L204`/`L208` | `S058/Part001.lean:129`, `S058/Part001.lean:130` (2: exact verbatim) |
| Exit-Entry Law Art. 73 | `LegalLiabilityAndDefects.lean`: `L246`/`L250` | `S058/Part001.lean:131`, `S058/Part001.lean:132` (2: exact verbatim) |
| Exit-Entry Law Art. 74 | `LegalLiabilityAndDefects.lean`: `L295`/`L299` | `S058/Part001.lean:133`, `S058/Part001.lean:134` (2: exact verbatim) |
| Exit-Entry Law Art. 75 | `LegalLiabilityAndDefects.lean`: `L364` | `S058/Part001.lean:135` (1: exact verbatim) |
| Exit-Entry Law Art. 76 | `LegalLiabilityAndDefects.lean`: `L411`/`L415` | `S058/Part002.lean:8`, `S058/Part002.lean:9` (1×verbatim lead + sub-items in cond/mirror; 1×exact verbatim) |
| Exit-Entry Law Art. 77 | `LegalLiabilityAndDefects.lean`: `L470`/`L474` | `S058/Part002.lean:10`, `S058/Part002.lean:11` (2: exact verbatim) |
| Exit-Entry Law Art. 78 | `LegalLiabilityAndDefects.lean`: `L519`/`L523` | `S058/Part002.lean:12`, `S058/Part002.lean:13` (2: exact verbatim) |
| Exit-Entry Law Art. 79 | `LegalLiabilityAndDefects.lean`: `L571`/`L575` | `S058/Part002.lean:14`, `S058/Part002.lean:15` (2: exact verbatim) |
| Exit-Entry Law Art. 80 | `LegalLiabilityAndDefects.lean`: `L619`/`L623`/`L626` | `S058/Part002.lean:16`, `S058/Part002.lean:17`, `S058/Part002.lean:18` (3: exact verbatim) |
| Exit-Entry Law Art. 81 | `LegalLiabilityAndDefects.lean`: `L733`/`L737`/`L740` | `S058/Part002.lean:21`, `S058/Part002.lean:19`, `S058/Part002.lean:20` (3: exact verbatim) |
| Exit-Entry Law Art. 82 | `LegalLiabilityAndDefects.lean`: `L779`/`L783` | `S058/Part002.lean:22`, `S058/Part002.lean:23` (1×verbatim lead + sub-items in cond/mirror; 1×exact verbatim) |
| Exit-Entry Law Art. 83 | `LegalLiabilityAndDefects.lean`: `L827`/`L831` | `S058/Part002.lean:24`, `S058/Part002.lean:25` (1×verbatim lead + sub-items in cond/mirror; 1×exact verbatim) |
| Exit-Entry Law Art. 84 | `LegalLiabilityAndDefects.lean`: `L885` | `S058/Part002.lean:26` (1: verbatim lead + sub-items in cond/mirror) |
| Exit-Entry Law Art. 85 | `LegalLiabilityAndDefects.lean`: `L923` | `S058/Part002.lean:27` (1: verbatim lead + sub-items in cond/mirror) |
| Exit-Entry Law Art. 86 | `LegalLiabilityAndDefects.lean`: `L962` | `S058/Part002.lean:28` (1: exact verbatim) |
| Exit-Entry Law Art. 87 | `LegalLiabilityAndDefects.lean`: `L1031` | `S058/Part002.lean:29` (1: contains verbatim N-quote + subject/context (fields & mirror)) |
| Exit-Entry Law Art. 88 | `LegalLiabilityAndDefects.lean`: `L1064` | `S058/Part002.lean:30` (1: exact verbatim) |
| Exit-Entry Law Art. 89 | `GeneralAndCitizens.lean`: `L659` | `S058/Part002.lean:31`, `S058/Part002.lean:32`, `S058/Part002.lean:33`, `S058/Part002.lean:34` (1: exact verbatim (multi-para)) |
| Exit-Entry Law Art. 90 | `GeneralAndCitizens.lean`: `L684` | `S058/Part002.lean:35` (1: exact verbatim) |
| Exit-Entry Law Art. 91 | `GeneralAndCitizens.lean`: `L712` | `S058/Part002.lean:36` (1: exact verbatim) |
| Exit-Entry Law Art. 92 | `GeneralAndCitizens.lean`: `L738` | `S058/Part002.lean:37` (1: exact verbatim) |
| Exit-Entry Law Art. 93 | `GeneralAndCitizens.lean`: `L758` | `S058/Part002.lean:38` (1: exact verbatim) |
| Passport Law Art. 1 | `PassportAdministration.lean`: `L79` | `S048.lean:15` (1: exact verbatim) |
| Passport Law Art. 2 | `PassportAdministration.lean`: `L105`/`L109` | `S048.lean:17`, `S048.lean:16` (2: exact verbatim) |
| Passport Law Art. 5 | `PassportAdministration.lean`: `L155` | `S048.lean:23` (1: exact verbatim) |
| Passport Law Art. 7 (supporting cross-ref) | `PassportAdministration.lean`: `L237` | `S048.lean:28` (1: exact verbatim) |
| Passport Law Art. 8 | `PassportAdministration.lean`: `L189`/`L193`/`L196` | `S048.lean:31`, `S048.lean:32`, `S048.lean:33` (3: exact verbatim) |
| Passport Law Art. 9 | `PassportAdministration.lean`: `L230`/`L234` | `S048.lean:34`, `S048.lean:35` (2: exact verbatim) |
| Passport Law Art. 12 | `PassportAdministration.lean`: `L275`/`L279`/`L282` | `S048.lean:42`, `S048.lean:40`, `S048.lean:41` (3: exact verbatim) |
| Passport Law Art. 15 | `PassportAdministration.lean`: `L324`/`L328` | `S048.lean:45`, `S048.lean:46` (2: exact verbatim) |
| Passport Law Art. 17 | `PassportAdministration.lean`: `L377` | `S048.lean:49` (1: exact verbatim) |
| Passport Law Art. 18 | `PassportAdministration.lean`: `L484` | `S048.lean:50` (1: exact verbatim) |
| Passport Law Art. 19 | `PassportAdministration.lean`: `L519` | `S048.lean:51` (1: exact verbatim) |
| Passport Law Art. 20 | `PassportAdministration.lean`: `L596` | `S048.lean:52` (1: verbatim lead + sub-items in cond/mirror) |
| Passport Law Art. 21 | `PassportAdministration.lean`: `L642` | `S048.lean:53` (1: exact verbatim) |
| Passport Law Art. 22 | `PassportAdministration.lean`: `L665`/`L669` | `S048.lean:54`, `S048.lean:55` (2: exact verbatim) |
| Passport Law Art. 23 | `PassportAdministration.lean`: `L696` | `S048.lean:56` (1: exact verbatim) |
| Passport Law Art. 24 | `PassportAdministration.lean`: `L723` | `S048.lean:57` (1: exact verbatim) |
| Passport Law Art. 25 | `PassportAdministration.lean`: `L747` | `S048.lean:58` (1: exact verbatim) |
| Passport Law Art. 26 | `PassportAdministration.lean`: `L772` | `S048.lean:59` (1: contains verbatim N-quote + subject/context (fields & mirror)) |
