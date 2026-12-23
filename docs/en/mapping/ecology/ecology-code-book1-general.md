---

## Ecological Environment Code of the PRC — Book 1 (General Provisions) Substantive Rule Modeling

[Ecological Environment Code of the People's Republic of China](http://www.npc.gov.cn/npc/c2/c30834/202604/P020260417343768024693.pdf) · `cn_07_001` · Enacted on 2026-03-12 at the 4th Session of the 14th National People's Congress (Presidential Order No. 70), effective 2026-08-15. In-repo structured norm baselines reside in `CnLawNational/N/Ecology/S001/Part001.lean` and `Part002.lean`, with pinned mirror provenance indexed at `corpus/catalog/mirror_8cfb75c.json:L3476–L3483` (`path: 法律/生态环境法典`, `articles: 1242`, `sha256: 3d835a166433024fc70056605a801aff75bf7692382392c4302975302b53e1e6`); full-text Markdown is not separately onboarded in `corpus/`. The complete 254-quote per-file and verification-tier receipt is tabulated below.

This shard formalizes the 142 specified articles of Book 1 (which totals 147 articles; Book 2 begins at Art. 148): Articles 1–101, 103–105, and 108–145, strictly excluding Articles 102, 106, and 107 (under concurrent review), pre-existing Article 1226, and Book 1 Articles 146–147 (not included in this batch). Across 10 pure-kernel modules, it provides 180 explicit public theorems (154 in the 9 substantive chapter modules plus 26 `@[legal_auxiliary]` theorems in `Common.lean`).

| Module & Namespace | Articles | Core Rules, Boundaries & Cross-Article Proofs | Representative Theorems |
| --- | --- | --- | --- |
| `CnLaw.Semantics.Ecology.EcologyCodeBook1.GeneralAndGovernance` | Arts. 1–23 | Ch. 1 General Provisions & Ch. 2 Sec. 1 Governance Regime: statutory scope of ecological environment with open catch-all (Art. 2), domestic and extraterritorial effects applicability (Art. 3), six guiding principles (Art. 6), safety-gated digital and AI deployment (Art. 11), exact Gregorian August 15 National Ecology Day check (Art. 15), three-track supervision by ecology, natural resources, and sectoral/military departments (Art. 17), four-tier River/Lake and Forest Chief systems (Art. 19), and dual-track cross-regional coordination (Art. 21). | `art2_definition_full_spec`, `art3_territorial_scope_full_spec`, `art11_scitech_ai_safety_full_spec`, `art15_national_ecology_day_full_spec`, `art17_supervision_regime_full_spec`, `art21_cross_region_full_spec` |
| `CnLaw.Semantics.Ecology.EcologyCodeBook1.SupervisionSystemsA` | Arts. 24–39 | Ch. 2 Sec. 2 Supervision Systems (Arts. 24–39): ecological consideration and consultation for economic/technical policies (Art. 26), target evaluation and mandatory public disclosure (Art. 27), central and provincial two-tier inspection system (Art. 28), five mandatory rectification plan elements and accountability (Art. 29), reporting-organ asymmetry between annual reports (People's Congress or Standing Committee) and major incidents (Standing Committee) (Art. 30), four-organ coordination (Art. 33), and natural resource departure audits (Art. 34). | `art26_policy_consideration_full_spec`, `art27_target_evaluation_full_spec`, `art28_eco_inspection_full_spec`, `art29_inspection_rectification_full_spec`, `art30_congress_reporting_full_spec`, `art33_inter_organ_coord_full_spec` |
| `CnLaw.Semantics.Ecology.EcologyCodeBook1.SupervisionSystemsB` | Arts. 40–55 | Ch. 2 Sec. 2 Supervision Systems (Arts. 40–55): rigid four-dimensional water constraints (Art. 41), alien species and biotech safeguards (Art. 42), State Council approval of key sea areas and coastal prefectural implementation plans (Art. 45), Art. 49 exact calendar phase-out deadlines and full three-valued dual-candidate divergence proof on transfer-ban timing, on-site inspection and trade-secret/privacy/personal-info confidentiality (Art. 51), seizure and detention triggers (Art. 52), five own-name powers of prefectural ecology dispatched offices (Art. 53), credit records and four-condition credit repair (Art. 54), and Art. 3 ¶2 ↔ Art. 55 extraterritorial alignment. | `art41_water_constraint_full_spec`, `art49_phaseout_enforcement_full_spec`, `art49_transfer_ban_dual_eval_full_spec`, `art49_transfer_ban_dual_disagreement_full_spec`, `art49_transfer_ban_nontautological_witnesses`, `art51_onsite_inspection_full_spec`, `art53_dispatched_authority_full_spec`, `art3_art55_extraterritorial_alignment` |
| `CnLaw.Semantics.Ecology.EcologyCodeBook1.PlanningAndZoning` | Arts. 56–67 | Ch. 3 Planning and Ecological Zoning Control: four-tier national planning hierarchy (Art. 56), dual spatial use control and planning permit gate (Art. 58), three zones / three control lines and spatial alignment of special plans (Art. 59), ecological redline non-damage duty and provincial supervision (Art. 60), mandatory attainment plans for non-attainment key areas (Art. 62), superior-department filing strictly prior to publishing zoning plans (Art. 66), and three control units with strict access-list prohibition (Art. 67). | `art58_spatial_use_permit_full_spec`, `art59_spatial_planning_full_spec`, `art60_ecological_redline_full_spec`, `art62_attainment_plan_full_spec`, `art66_zoning_control_plan_full_spec`, `art66_filing_before_publication_order_spec`, `art67_access_list_full_spec` |
| `CnLaw.Semantics.Ecology.EcologyCodeBook1.StandardsAndMonitoring` | Arts. 68–81 | Ch. 4 Standards and Monitoring: Art. 69 provincial local eco-quality standard authority (unregulated items permitted; regulated items must be strictly stricter with exact numerical threshold and State Council filing), expert review and public comment (Art. 72), free online full-text viewing and downloading (Art. 73), ban on non-compliant monitoring equipment (Art. 77), authenticity/accuracy/completeness data liability (Art. 78), monitoring agency qualification and filing (Art. 79), and dual bans on data falsification and facility tampering including instigation (Art. 80). | `art69_local_quality_standard_full_spec`, `art69_strictness_boundary_witnesses`, `art73_standard_free_publication_full_spec`, `art77_sites_equipment_full_spec`, `art78_data_quality_full_spec`, `art80_anti_tampering_full_spec` |
| `CnLaw.Semantics.Ecology.EcologyCodeBook1.ImpactAssessmentGeneralAndPlan` | Arts. 82–94 | Ch. 5 Sec. 1–2 EIA General Provisions & Plan EIA: mandatory pre-implementation and pre-construction EIA gate (Art. 83), separation of Art. 84 ¶1 individual EIA principles from ¶2 state encouragement of participation, comprehensive plan EIA chapter/explanation and mandatory disapproval if omitted (Art. 86), nine special plan sectors vs. guiding-plan redirect to Art. 86 (Art. 87), provincial opt-in for county plans (Art. 88), public consultation and state non-disclosure exception (Art. 90), randomly drawn review panel experts (Art. 92), separation of Art. 93 ¶2 important decision basis from ¶3 actual adoption plus full three-valued dual-candidate divergence proof on disjunctive vs. conjunctive non-adoption triggers, and post-implementation tracking evaluation (Art. 94). | `art83_mandatory_eia_gate_full_spec`, `art84_eia_principles_full_spec`, `art84_para1_independent_of_para2`, `art86_comprehensive_plan_eia_full_spec`, `art87_guiding_plan_track_exclusivity`, `art90_public_consultation_full_spec`, `art92_review_panel_full_spec`, `art93_review_adoption_full_spec`, `art93_basis_independent_of_adoption`, `art93_non_adoption_dual_disagreement_full_spec`, `art93_non_adoption_nontautological_witnesses` |
| `CnLaw.Semantics.Ecology.EcologyCodeBook1.ImpactAssessmentProjects` | Arts. 95–101, 103–105, 108–110 | Ch. 5 Sec. 3 Construction Project EIA (strictly excluding Arts. 102, 106, 107): three-tier classified EIA documents (Art. 95), eight mandatory report-book items (Art. 96), integrated-project exemption from plan EIA and simplification under evaluated plans (Art. 97), entrusted vs. technically capable self-preparation (Art. 98), five independence/credit/no-conflict/staff/filing rules for technical units (Art. 99), ban on designating technical units (Art. 100), Art. 95 ↔ Art. 101 consultation tier asymmetry and full Art. 101 procedure compliance (pre-submission explanation to affected public, consultation of relevant units, experts, and public, plus adoption/non-adoption explanation), full-text disclosure and remediation order (Art. 103), three-track final approval jurisdiction interpretation with cross-region dispute escalation (Art. 104), five mandatory disapproval grounds (Art. 105), implementation and dual-filed post-evaluation (Arts. 108–109), and post-commissioning tracking (Art. 110). | `art95_classified_eia_full_spec`, `art101_project_consultation_full_spec`, `art95_art101_consultation_tier_asymmetry`, `art97_anti_duplication_full_spec`, `art99_technical_unit_qual_full_spec`, `art104_approval_jurisdiction_full_spec`, `art105_mandatory_disapproval_full_spec`, `art109_post_evaluation_full_spec` |
| `CnLaw.Semantics.Ecology.EcologyCodeBook1.CompensationAndEmergency` | Arts. 111–126 | Ch. 6 Ecological Compensation & Ch. 7 Ecological Emergency Response: three mechanisms and six compensation forms (Art. 111), vertical fiscal transfers and earmarked use (Art. 113), horizontal inter-regional compensation and central/provincial guidance support (Art. 114), market purchases and social funds (Art. 115), five emergency lifecycle stages (Art. 117), four severity grades with State Council-approved criteria (Art. 118), operator preparedness and five-step immediate incident response (Art. 121), secondary eco-harm prevention (Art. 122), three-tier emergency plans and filing (Art. 123), early warning and departmental advice (Art. 124), adjacent-region notification and linked response (Art. 125), and immediate post-event impact assessment and disclosure (Art. 126). | `art111_compensation_eligibility_full_spec`, `art113_vertical_compensation_full_spec`, `art114_horizontal_compensation_full_spec`, `art118_emergency_grading_full_spec`, `art121_operator_emergency_full_spec`, `art125_cross_region_notice_full_spec`, `art126_post_assessment_full_spec` |
| `CnLaw.Semantics.Ecology.EcologyCodeBook1.GuaranteesAndPublicParticipation` | Arts. 127–145 | Ch. 8 Guarantee Measures & Ch. 9 Information Disclosure and Public Participation (excluding Arts. 146–147): state adoption of eco-favorable policy instruments across six listed categories plus catch-all (Art. 127), budget matching (Art. 128), participant and donor tax incentives (Art. 129), differentiated pricing for high-consumption/high-pollution industries (Art. 130), green priority procurement for fiscal-funded public institutions (Art. 131), four green finance products (Art. 132), government support for lawful eco-motivated transition/relocation/closure (Art. 136), three-tier official disclosure authority (Art. 138), inter-departmental data consistency (Art. 139), dual voluntary vs. mandatory enterprise disclosure (Art. 140), public participation in plans/standards/EIA (Art. 143), and dual-channel public reporting for pollution violations vs. agency nonfeasance (Art. 145). | `art127_guarantee_policies_full_spec`, `art128_fiscal_budget_full_spec`, `art131_green_procurement_full_spec`, `art136_transition_support_full_spec`, `art138_official_disclosure_full_spec`, `art140_enterprise_disclosure_full_spec`, `art143_rulemaking_participation_full_spec`, `art145_reporting_rights_full_spec` |

### Interpretive Divergences and Model Boundaries

1. **Three-valued epistemic preservation for `FactStatus` inputs**: All external factual inputs typed as `FactStatus` remain unresolved (`undetermined`) when unverified and never collapse silently into negation or approval (articles whose parameters take a pre-classified enum, such as Art. 95's `ProjectImpactDegree`, expect an already-classified tier rather than an unclassified option). Art. 104's mutually exclusive three-track split models an interpretation of final statutory approval authority; it neither excludes the factual existence of cross-regional disputes on ¶1 projects nor infers actual delegated handling agencies.
2. **Two non-tautological textual divergences retained as `.unverified` candidate pairs for independent legal review**:
   - **Art. 49 ¶3–4 (transfer ban timing for phased-out equipment, materials, and products)**: Whether "phased-out" items may not be transferred for use immediately upon listing in the national phase-out catalog or only after the prescribed phase-out deadline expires. Both candidate outputs are universally characterized across all three values from raw facts—including invalid dates keeping only the date-dependent `bannedOnlyAfterDeadline` output `.undetermined` (`art49_transfer_ban_dual_eval_full_spec`)—and strictly diverge with opposite outcomes for transfers of listed tangible items on or before a valid deadline (`art49_transfer_ban_dual_disagreement_full_spec`). Where an industrial catalog phrases a deadline as "before" a date, the caller must first supply the last permitted day as `deadlineDate`.
   - **Art. 93 ¶3 (special plan non-adoption explanation and archival trigger)**: Whether failing to adopt "the EIA report conclusions and review opinions" triggers the explanation-and-archival duty disjunctively (if either is rejected) or conjunctively (only if both are rejected). Both candidate outputs are universally characterized across all three values from raw adoption facts: on the known-facts domain (both adoption facts resolved), they produce strictly opposite outcomes whenever one is adopted and the other is rejected, while on the unresolved domain each preserves `.undetermined` per strong Kleene logic (`art93_non_adoption_dual_disagreement_full_spec`).
3. **Scope boundary**: This Book 1 formalization does not substitute for book-specific penalty provisions, implementing regulations, or authoritative judicial interpretations; both divergence leads remain open for doctrinal and practical legal review alongside Article 22 of the *Regulation on Planning Environmental Impact Assessment* and national industrial catalog rules.

### Full 254-Quote In-Repo Verification and Concordance Receipt (All 142 Covered Articles)

Programmatic extraction across all 10 `.lean` files under `CnLaw/Semantics/Ecology/EcologyCodeBook1/` confirms exactly **254** `.inEdition ⟨"cn_07_001", "2026-08-15"⟩` quotations spanning all 142 covered articles, verified against in-repo `CnLawNational/N/Ecology/S001/Part001–002.lean` and pinned mirror `corpus/catalog/mirror_8cfb75c.json:L3476–L3483` (`articles: 1242`, `sha256: 3d835a166433024fc70056605a801aff75bf7692382392c4302975302b53e1e6`) with **0 textual wording mismatches**:
- Verbatim exact against `S001` `Norm.quote`: **225** (206 single `Norm.quote` + 19 multi-clause joined);
- Punctuation / split-clause normalized verbatim exact (zero wording diff): **18**;
- Skeleton truncated/lead subset or structured-field match in `S001`, full text anchored to pinned mirror `8cfb75cfc5` and NPC Gazette PDF: **10** (9 truncated/lead subsets + 1 item at `ImpactAssessmentProjects.lean:L561` Art. 105(1)(4) matched in `S001/Part002.lean:L53` structured `cond`);
- Beyond `S001` `Norm.quote` truncation, anchored to pinned mirror `8cfb75cfc5` and NPC Gazette PDF: **1** (`ImpactAssessmentProjects.lean:L562`, Art. 105(1)(5), where `S001/Part002.lean:L53` truncates `Norm.quote` inside item (4) while recording item (5)'s condition in `cond`).

#### Per-File Quotation Breakdown (Total: 254)

| Module File | Article Scope | `.inEdition` Quotes |
| --- | --- | --- |
| `Common.lean` | Shared helpers | 0 |
| `GeneralAndGovernance.lean` | Arts. 1–23 | 33 |
| `SupervisionSystemsA.lean` | Arts. 24–39 | 20 |
| `SupervisionSystemsB.lean` | Arts. 40–55 | 26 |
| `PlanningAndZoning.lean` | Arts. 56–67 | 19 |
| `StandardsAndMonitoring.lean` | Arts. 68–81 | 22 |
| `ImpactAssessmentGeneralAndPlan.lean` | Arts. 82–94 | 30 |
| `ImpactAssessmentProjects.lean` | Arts. 95–101, 103–105, 108–110 | 51 |
| `CompensationAndEmergency.lean` | Arts. 111–126 | 28 |
| `GuaranteesAndPublicParticipation.lean` | Arts. 127–145 | 25 |
| **Total** | **142 articles** | **254** |

#### Per-Quote Verification Receipt (254 Quotes)

| # | Article & Para/Item | Lean Module & Line | In-Repo `S001` Baseline | Verification Tier |
| --- | --- | --- | --- | --- |
| 1 | Art. 1 p1 | `GeneralAndGovernance.lean:L47` | `S001/Part001.lean:L8` (`i_0`) | Verbatim exact (in-repo N) |
| 2 | Art. 2 p1 | `GeneralAndGovernance.lean:L77` | `S001/Part001.lean:L9` (`i_1`) | Verbatim exact (in-repo N) |
| 3 | Art. 3 p1 | `GeneralAndGovernance.lean:L154` | `S001/Part001.lean:L10` (`i_2`) | Verbatim exact (in-repo N) |
| 4 | Art. 3 p2 | `GeneralAndGovernance.lean:L160` | `S001/Part001.lean:L11` (`i_3`) | Verbatim exact (in-repo N) |
| 5 | Art. 4 p1 | `GeneralAndGovernance.lean:L202` | `S001/Part001.lean:L12` (`i_4`) | Verbatim exact (in-repo N) |
| 6 | Art. 5 p1 | `GeneralAndGovernance.lean:L239` | `S001/Part001.lean:L13` (`i_5`) | Verbatim exact (in-repo N) |
| 7 | Art. 5 p2 | `GeneralAndGovernance.lean:L244` | `S001/Part001.lean:L14` (`i_6`) | Verbatim exact (in-repo N) |
| 8 | Art. 6 p1 | `GeneralAndGovernance.lean:L279` | `S001/Part001.lean:L15` (`i_7`) | Verbatim exact (in-repo N) |
| 9 | Art. 7 p1 | `GeneralAndGovernance.lean:L338` | `S001/Part001.lean:L16` (`i_8`) | Verbatim exact (in-repo N) |
| 10 | Art. 8 p1 | `GeneralAndGovernance.lean:L372` | `S001/Part001.lean:L17` (`i_9`) | Verbatim exact (in-repo N) |
| 11 | Art. 8 p2 | `GeneralAndGovernance.lean:L378` | `S001/Part001.lean:L18` (`i_10`) | Verbatim exact (in-repo N) |
| 12 | Art. 9 p1 | `GeneralAndGovernance.lean:L423` | `S001/Part001.lean:L19` (`i_11`) | Verbatim exact (in-repo N) |
| 13 | Art. 10 p1 | `GeneralAndGovernance.lean:L457` | `S001/Part001.lean:L20` (`i_12`) | Verbatim exact (in-repo N) |
| 14 | Art. 11 p1 | `GeneralAndGovernance.lean:L489` | `S001/Part001.lean:L21` (`i_13`) | Verbatim exact (in-repo N) |
| 15 | Art. 12 p1 | `GeneralAndGovernance.lean:L528` | `S001/Part001.lean:L22` (`i_14`) | Verbatim exact (in-repo N) |
| 16 | Art. 12 p2 | `GeneralAndGovernance.lean:L533` | `S001/Part001.lean:L23` (`i_15`) | Verbatim exact (in-repo N) |
| 17 | Art. 12 p3 | `GeneralAndGovernance.lean:L534` | `S001/Part001.lean:L24` (`i_16`) | Verbatim exact (in-repo N) |
| 18 | Art. 12 p4 | `GeneralAndGovernance.lean:L535` | `S001/Part001.lean:L25` (`i_17`) | Verbatim exact (in-repo N) |
| 19 | Art. 13 p1 | `GeneralAndGovernance.lean:L572` | `S001/Part001.lean:L26` (`i_18`) | Verbatim exact (in-repo N) |
| 20 | Art. 14 p1 | `GeneralAndGovernance.lean:L605` | `S001/Part001.lean:L27` (`i_19`) | Skeleton lead/truncated subset + mirror `8cfb75cfc5` |
| 21 | Art. 15 p1 | `GeneralAndGovernance.lean:L628` | `S001/Part001.lean:L28` | Verbatim joined (in-repo N) |
| 22 | Art. 16 p1 | `GeneralAndGovernance.lean:L673` | `S001/Part001.lean:L29` (`i_21`) | Verbatim exact (in-repo N) |
| 23 | Art. 17 p1 | `GeneralAndGovernance.lean:L702` | `S001/Part001.lean:L30–L32` | Verbatim joined (in-repo N) |
| 24 | Art. 17 p2 | `GeneralAndGovernance.lean:L736` | `S001/Part001.lean:L30–L32` | Verbatim joined (in-repo N) |
| 25 | Art. 17 p3 | `GeneralAndGovernance.lean:L743` | `S001/Part001.lean:L32` (`i_24`) | Verbatim exact (in-repo N) |
| 26 | Art. 18 p1 | `GeneralAndGovernance.lean:L778` | `S001/Part001.lean:L33` (`i_25`) | Verbatim exact (in-repo N) |
| 27 | Art. 19 p1 | `GeneralAndGovernance.lean:L803` | `S001/Part001.lean:L34` | Verbatim joined (in-repo N) |
| 28 | Art. 20 p1 | `GeneralAndGovernance.lean:L860` | `S001/Part001.lean:L35` (`i_27`) | Verbatim exact (in-repo N) |
| 29 | Art. 21 p1 | `GeneralAndGovernance.lean:L888` | `S001/Part001.lean:L36` (`i_28`) | Verbatim exact (in-repo N) |
| 30 | Art. 21 p2 | `GeneralAndGovernance.lean:L919` | `S001/Part001.lean:L37` (`i_29`) | Verbatim exact (in-repo N) |
| 31 | Art. 22 p1 | `GeneralAndGovernance.lean:L961` | `S001/Part001.lean:L38` (`i_30`) | Verbatim exact (in-repo N) |
| 32 | Art. 23 p2 | `GeneralAndGovernance.lean:L998` | `S001/Part001.lean:L39–L40` | Verbatim joined (in-repo N) |
| 33 | Art. 23 p1 | `GeneralAndGovernance.lean:L1004` | `S001/Part001.lean:L39` (`i_31`) | Verbatim exact (in-repo N) |
| 34 | Art. 24 p1 | `SupervisionSystemsA.lean:L34` | `S001/Part001.lean:L41` (`i_33`) | Verbatim exact (in-repo N) |
| 35 | Art. 25 p1 | `SupervisionSystemsA.lean:L62` | `S001/Part001.lean:L42` (`i_34`) | Verbatim exact (in-repo N) |
| 36 | Art. 26 p1 | `SupervisionSystemsA.lean:L96` | `S001/Part001.lean:L43` (`i_35`) | Verbatim exact (in-repo N) |
| 37 | Art. 27 p1 | `SupervisionSystemsA.lean:L140` | `S001/Part001.lean:L44` | Verbatim joined (in-repo N) |
| 38 | Art. 28 p1 | `SupervisionSystemsA.lean:L168` | `S001/Part001.lean:L45` | Verbatim joined (in-repo N) |
| 39 | Art. 29 p2 | `SupervisionSystemsA.lean:L213` | `S001/Part001.lean:L47` (`i_39`) | Verbatim exact (in-repo N) |
| 40 | Art. 29 p1 | `SupervisionSystemsA.lean:L251` | `S001/Part001.lean:L46` (`i_38`) | Verbatim exact (in-repo N) |
| 41 | Art. 29 p3 | `SupervisionSystemsA.lean:L257` | `S001/Part001.lean:L48` (`i_40`) | Verbatim exact (in-repo N) |
| 42 | Art. 30 p1 | `SupervisionSystemsA.lean:L304` | `S001/Part001.lean:L49` (`i_41`) | Punctuation/split-normalized exact (0 wording diff) |
| 43 | Art. 31 p2 | `SupervisionSystemsA.lean:L349` | `S001/Part001.lean:L51` (`i_43`) | Verbatim exact (in-repo N) |
| 44 | Art. 31 p1 | `SupervisionSystemsA.lean:L353` | `S001/Part001.lean:L50` (`i_42`) | Verbatim exact (in-repo N) |
| 45 | Art. 31 p3 | `SupervisionSystemsA.lean:L354` | `S001/Part001.lean:L52` (`i_44`) | Verbatim exact (in-repo N) |
| 46 | Art. 32 p1 | `SupervisionSystemsA.lean:L379` | `S001/Part001.lean:L53` (`i_45`) | Verbatim exact (in-repo N) |
| 47 | Art. 33 p1 | `SupervisionSystemsA.lean:L406` | `S001/Part001.lean:L54` (`i_46`) | Verbatim exact (in-repo N) |
| 48 | Art. 34 p1 | `SupervisionSystemsA.lean:L470` | `S001/Part001.lean:L55` (`i_47`) | Verbatim exact (in-repo N) |
| 49 | Art. 35 p1 | `SupervisionSystemsA.lean:L504` | `S001/Part001.lean:L56` (`i_48`) | Verbatim exact (in-repo N) |
| 50 | Art. 36 p1 | `SupervisionSystemsA.lean:L533` | `S001/Part001.lean:L57` (`i_49`) | Verbatim exact (in-repo N) |
| 51 | Art. 37 p1 | `SupervisionSystemsA.lean:L577` | `S001/Part001.lean:L58` (`i_50`) | Verbatim exact (in-repo N) |
| 52 | Art. 38 p1 | `SupervisionSystemsA.lean:L603` | `S001/Part001.lean:L59` (`i_51`) | Verbatim exact (in-repo N) |
| 53 | Art. 39 p1 | `SupervisionSystemsA.lean:L630` | `S001/Part001.lean:L60` (`i_52`) | Verbatim exact (in-repo N) |
| 54 | Art. 40 p1 | `SupervisionSystemsB.lean:L39` | `S001/Part001.lean:L61` (`i_53`) | Verbatim exact (in-repo N) |
| 55 | Art. 41 p2 | `SupervisionSystemsB.lean:L72` | `S001/Part001.lean:L63` (`i_55`) | Verbatim exact (in-repo N) |
| 56 | Art. 41 p1 | `SupervisionSystemsB.lean:L103` | `S001/Part001.lean:L62` (`i_54`) | Verbatim exact (in-repo N) |
| 57 | Art. 42 p2 | `SupervisionSystemsB.lean:L141` | `S001/Part001.lean:L65` (`i_57`) | Verbatim exact (in-repo N) |
| 58 | Art. 42 p1 | `SupervisionSystemsB.lean:L146` | `S001/Part001.lean:L64` (`i_56`) | Verbatim exact (in-repo N) |
| 59 | Art. 43 p1 | `SupervisionSystemsB.lean:L177` | `S001/Part001.lean:L66` (`i_58`) | Verbatim exact (in-repo N) |
| 60 | Art. 44 p1 | `SupervisionSystemsB.lean:L221` | `S001/Part001.lean:L67` (`i_59`) | Verbatim exact (in-repo N) |
| 61 | Art. 45 p1 | `SupervisionSystemsB.lean:L255` | `S001/Part001.lean:L68` (`i_60`) | Verbatim exact (in-repo N) |
| 62 | Art. 45 p2 | `SupervisionSystemsB.lean:L261` | `S001/Part001.lean:L69` (`i_61`) | Verbatim exact (in-repo N) |
| 63 | Art. 46 p1 | `SupervisionSystemsB.lean:L305` | `S001/Part001.lean:L70` (`i_62`) | Verbatim exact (in-repo N) |
| 64 | Art. 46 p2 | `SupervisionSystemsB.lean:L311` | `S001/Part001.lean:L71` (`i_63`) | Verbatim exact (in-repo N) |
| 65 | Art. 47 p1 | `SupervisionSystemsB.lean:L342` | `S001/Part001.lean:L72` (`i_64`) | Verbatim exact (in-repo N) |
| 66 | Art. 48 p1 | `SupervisionSystemsB.lean:L370` | `S001/Part001.lean:L73` (`i_65`) | Verbatim exact (in-repo N) |
| 67 | Art. 49 p1 | `SupervisionSystemsB.lean:L402` | `S001/Part001.lean:L74` (`i_66`) | Verbatim exact (in-repo N) |
| 68 | Art. 49 p3 | `SupervisionSystemsB.lean:L434` | `S001/Part001.lean:L74–L77` | Verbatim joined (in-repo N) |
| 69 | Art. 49 p2 | `SupervisionSystemsB.lean:L440` | `S001/Part001.lean:L75` (`i_67`) | Verbatim exact (in-repo N) |
| 70 | Art. 49 p4 | `SupervisionSystemsB.lean:L443` | `S001/Part001.lean:L77` (`i_69`) | Verbatim exact (in-repo N) |
| 71 | Art. 49 p4 | `SupervisionSystemsB.lean:L487` | `S001/Part001.lean:L77` (`i_69`) | Verbatim exact (in-repo N) |
| 72 | Art. 50 p1 | `SupervisionSystemsB.lean:L696` | `S001/Part001.lean:L78` (`i_70`) | Verbatim exact (in-repo N) |
| 73 | Art. 51 p1 | `SupervisionSystemsB.lean:L734` | `S001/Part001.lean:L79` | Verbatim joined (in-repo N) |
| 74 | Art. 52 p1 | `SupervisionSystemsB.lean:L777` | `S001/Part001.lean:L80` (`i_72`) | Verbatim exact (in-repo N) |
| 75 | Art. 53 p1 | `SupervisionSystemsB.lean:L810` | `S001/Part001.lean:L81` (`i_73`) | Verbatim exact (in-repo N) |
| 76 | Art. 54 p2 | `SupervisionSystemsB.lean:L863` | `S001/Part001.lean:L83` (`i_75`) | Verbatim exact (in-repo N) |
| 77 | Art. 54 p1 | `SupervisionSystemsB.lean:L868` | `S001/Part001.lean:L82` (`i_74`) | Verbatim exact (in-repo N) |
| 78 | Art. 54 p3 | `SupervisionSystemsB.lean:L870` | `S001/Part001.lean:L84` (`i_76`) | Verbatim exact (in-repo N) |
| 79 | Art. 55 p1 | `SupervisionSystemsB.lean:L905` | `S001/Part001.lean:L85` (`i_77`) | Verbatim exact (in-repo N) |
| 80 | Art. 56 p1 | `PlanningAndZoning.lean:L35` | `S001/Part001.lean:L86` (`i_78`) | Verbatim exact (in-repo N) |
| 81 | Art. 57 p1 | `PlanningAndZoning.lean:L78` | `S001/Part001.lean:L87` (`i_79`) | Verbatim exact (in-repo N) |
| 82 | Art. 58 p1 | `PlanningAndZoning.lean:L101` | `S001/Part001.lean:L88` (`i_80`) | Verbatim exact (in-repo N) |
| 83 | Art. 59 p1 | `PlanningAndZoning.lean:L129` | `S001/Part001.lean:L89` (`i_81`) | Verbatim exact (in-repo N) |
| 84 | Art. 59 p2 | `PlanningAndZoning.lean:L158` | `S001/Part001.lean:L90` (`i_82`) | Verbatim exact (in-repo N) |
| 85 | Art. 60 p2 | `PlanningAndZoning.lean:L199` | `S001/Part001.lean:L92` (`i_84`) | Verbatim exact (in-repo N) |
| 86 | Art. 60 p1 | `PlanningAndZoning.lean:L203` | `S001/Part001.lean:L91` (`i_83`) | Verbatim exact (in-repo N) |
| 87 | Art. 60 p3 | `PlanningAndZoning.lean:L204` | `S001/Part001.lean:L93` (`i_85`) | Verbatim exact (in-repo N) |
| 88 | Art. 61 p3 | `PlanningAndZoning.lean:L242` | `S001/Part001.lean:L96` (`i_88`) | Verbatim exact (in-repo N) |
| 89 | Art. 61 p1 | `PlanningAndZoning.lean:L246` | `S001/Part001.lean:L94` (`i_86`) | Verbatim exact (in-repo N) |
| 90 | Art. 61 p2 | `PlanningAndZoning.lean:L247` | `S001/Part001.lean:L95` (`i_87`) | Verbatim exact (in-repo N) |
| 91 | Art. 62 p1 | `PlanningAndZoning.lean:L282` | `S001/Part001.lean:L97` | Verbatim joined (in-repo N) |
| 92 | Art. 63 p1 | `PlanningAndZoning.lean:L315` | `S001/Part001.lean:L98` (`i_90`) | Verbatim exact (in-repo N) |
| 93 | Art. 64 p1 | `PlanningAndZoning.lean:L343` | `S001/Part001.lean:L99` (`i_91`) | Verbatim exact (in-repo N) |
| 94 | Art. 65 p1 | `PlanningAndZoning.lean:L380` | `S001/Part001.lean:L100` | Verbatim joined (in-repo N) |
| 95 | Art. 66 p2 | `PlanningAndZoning.lean:L411` | `S001/Part001.lean:L102` (`i_94`) | Verbatim exact (in-repo N) |
| 96 | Art. 66 p1 | `PlanningAndZoning.lean:L416` | `S001/Part001.lean:L101` (`i_93`) | Verbatim exact (in-repo N) |
| 97 | Art. 66 p3 | `PlanningAndZoning.lean:L417` | `S001/Part001.lean:L103` (`i_95`) | Verbatim exact (in-repo N) |
| 98 | Art. 67 p1 | `PlanningAndZoning.lean:L465` | `S001/Part001.lean:L104` | Verbatim joined (in-repo N) |
| 99 | Art. 68 p1 | `StandardsAndMonitoring.lean:L35` | `S001/Part001.lean:L105` (`i_97`) | Verbatim exact (in-repo N) |
| 100 | Art. 69 p2 | `StandardsAndMonitoring.lean:L68` | `S001/Part001.lean:L106–L107` | Verbatim joined (in-repo N) |
| 101 | Art. 69 p1 | `StandardsAndMonitoring.lean:L73` | `S001/Part001.lean:L106` (`i_98`) | Verbatim exact (in-repo N) |
| 102 | Art. 70 p1 | `StandardsAndMonitoring.lean:L126` | `S001/Part001.lean:L108` (`i_100`) | Verbatim exact (in-repo N) |
| 103 | Art. 71 p1 | `StandardsAndMonitoring.lean:L154` | `S001/Part001.lean:L109` (`i_101`) | Verbatim exact (in-repo N) |
| 104 | Art. 72 p1 | `StandardsAndMonitoring.lean:L180` | `S001/Part001.lean:L110` (`i_102`) | Verbatim exact (in-repo N) |
| 105 | Art. 73 p1 | `StandardsAndMonitoring.lean:L212` | `S001/Part001.lean:L111` (`i_103`) | Verbatim exact (in-repo N) |
| 106 | Art. 74 p1 | `StandardsAndMonitoring.lean:L247` | `S001/Part001.lean:L112` (`i_104`) | Verbatim exact (in-repo N) |
| 107 | Art. 75 p2 | `StandardsAndMonitoring.lean:L275` | `S001/Part001.lean:L114` (`i_106`) | Verbatim exact (in-repo N) |
| 108 | Art. 75 p1 | `StandardsAndMonitoring.lean:L279` | `S001/Part001.lean:L113` (`i_105`) | Verbatim exact (in-repo N) |
| 109 | Art. 76 p2 | `StandardsAndMonitoring.lean:L310` | `S001/Part001.lean:L116` (`i_108`) | Verbatim exact (in-repo N) |
| 110 | Art. 76 p1 | `StandardsAndMonitoring.lean:L315` | `S001/Part001.lean:L115` (`i_107`) | Verbatim exact (in-repo N) |
| 111 | Art. 76 p3 | `StandardsAndMonitoring.lean:L316` | `S001/Part001.lean:L117` (`i_109`) | Verbatim exact (in-repo N) |
| 112 | Art. 77 p3 | `StandardsAndMonitoring.lean:L352` | `S001/Part001.lean:L120` (`i_112`) | Verbatim exact (in-repo N) |
| 113 | Art. 77 p1 | `StandardsAndMonitoring.lean:L356` | `S001/Part001.lean:L118` (`i_110`) | Verbatim exact (in-repo N) |
| 114 | Art. 77 p2 | `StandardsAndMonitoring.lean:L357` | `S001/Part001.lean:L119` (`i_111`) | Verbatim exact (in-repo N) |
| 115 | Art. 78 p2 | `StandardsAndMonitoring.lean:L400` | `S001/Part001.lean:L122` (`i_114`) | Verbatim exact (in-repo N) |
| 116 | Art. 78 p1 | `StandardsAndMonitoring.lean:L404` | `S001/Part001.lean:L121` (`i_113`) | Verbatim exact (in-repo N) |
| 117 | Art. 79 p1 | `StandardsAndMonitoring.lean:L438` | `S001/Part001.lean:L123` (`i_115`) | Verbatim exact (in-repo N) |
| 118 | Art. 80 p1 | `StandardsAndMonitoring.lean:L473` | `S001/Part001.lean:L124` (`i_116`) | Verbatim exact (in-repo N) |
| 119 | Art. 80 p2 | `StandardsAndMonitoring.lean:L507` | `S001/Part001.lean:L125` (`i_117`) | Verbatim exact (in-repo N) |
| 120 | Art. 81 p1 | `StandardsAndMonitoring.lean:L545` | `S001/Part001.lean:L126` (`i_118`) | Verbatim exact (in-repo N) |
| 121 | Art. 82 p1 | `ImpactAssessmentGeneralAndPlan.lean:L44` | `S001/Part001.lean:L127` (`i_119`) | Verbatim exact (in-repo N) |
| 122 | Art. 82 p2 | `ImpactAssessmentGeneralAndPlan.lean:L49` | `S001/Part001.lean:L128` (`i_120`) | Verbatim exact (in-repo N) |
| 123 | Art. 83 p2 | `ImpactAssessmentGeneralAndPlan.lean:L88` | `S001/Part001.lean:L130` (`i_122`) | Verbatim exact (in-repo N) |
| 124 | Art. 83 p1 | `ImpactAssessmentGeneralAndPlan.lean:L93` | `S001/Part001.lean:L129` (`i_121`) | Verbatim exact (in-repo N) |
| 125 | Art. 84 p1 | `ImpactAssessmentGeneralAndPlan.lean:L127` | `S001/Part001.lean:L131` (`i_123`) | Verbatim exact (in-repo N) |
| 126 | Art. 84 p2 | `ImpactAssessmentGeneralAndPlan.lean:L132` | `S001/Part001.lean:L132` (`i_124`) | Verbatim exact (in-repo N) |
| 127 | Art. 85 p2 | `ImpactAssessmentGeneralAndPlan.lean:L168` | `S001/Part001.lean:L134` (`i_126`) | Verbatim exact (in-repo N) |
| 128 | Art. 85 p1 | `ImpactAssessmentGeneralAndPlan.lean:L172` | `S001/Part001.lean:L133` (`i_125`) | Verbatim exact (in-repo N) |
| 129 | Art. 86 p1 | `ImpactAssessmentGeneralAndPlan.lean:L205` | `S001/Part001.lean:L135` (`i_127`) | Skeleton lead/truncated subset + mirror `8cfb75cfc5` |
| 130 | Art. 86 p2 | `ImpactAssessmentGeneralAndPlan.lean:L210` | `S001/Part001.lean:L135..S001/Part002.lean:L9` | Punctuation/split-normalized exact (0 wording diff) |
| 131 | Art. 86 p3 | `ImpactAssessmentGeneralAndPlan.lean:L211` | `S001/Part002.lean:L9` (`i_129`) | Verbatim exact (in-repo N) |
| 132 | Art. 87 p1 | `ImpactAssessmentGeneralAndPlan.lean:L250` | `S001/Part002.lean:L10` (`i_130`) | Skeleton lead/truncated subset + mirror `8cfb75cfc5` |
| 133 | Art. 87 p2 | `ImpactAssessmentGeneralAndPlan.lean:L287` | `S001/Part002.lean:L11` (`i_131`) | Verbatim exact (in-repo N) |
| 134 | Art. 88 p2 | `ImpactAssessmentGeneralAndPlan.lean:L332` | `S001/Part002.lean:L12–L13` | Verbatim joined (in-repo N) |
| 135 | Art. 88 p1 | `ImpactAssessmentGeneralAndPlan.lean:L337` | `S001/Part002.lean:L12` (`i_132`) | Verbatim exact (in-repo N) |
| 136 | Art. 89 p1 | `ImpactAssessmentGeneralAndPlan.lean:L364` | `S001/Part002.lean:L14` (`i_134`) | Verbatim exact (in-repo N) |
| 137 | Art. 89 p1.1 | `ImpactAssessmentGeneralAndPlan.lean:L368` | `S001/Part002.lean:L14` (`i_134`) | Verbatim exact (in-repo N) |
| 138 | Art. 89 p1.2 | `ImpactAssessmentGeneralAndPlan.lean:L369` | `S001/Part002.lean:L14` (`i_134`) | Verbatim exact (in-repo N) |
| 139 | Art. 89 p1.3 | `ImpactAssessmentGeneralAndPlan.lean:L370` | `S001/Part002.lean:L14` (`i_134`) | Verbatim exact (in-repo N) |
| 140 | Art. 90 p1 | `ImpactAssessmentGeneralAndPlan.lean:L422` | `S001/Part002.lean:L15` (`i_135`) | Skeleton lead/truncated subset + mirror `8cfb75cfc5` |
| 141 | Art. 90 p2 | `ImpactAssessmentGeneralAndPlan.lean:L427` | `S001/Part002.lean:L16` (`i_136`) | Verbatim exact (in-repo N) |
| 142 | Art. 91 p1 | `ImpactAssessmentGeneralAndPlan.lean:L473` | `S001/Part002.lean:L17` (`i_137`) | Skeleton lead/truncated subset + mirror `8cfb75cfc5` |
| 143 | Art. 92 p1 | `ImpactAssessmentGeneralAndPlan.lean:L503` | `S001/Part002.lean:L18` (`i_138`) | Verbatim exact (in-repo N) |
| 144 | Art. 92 p2 | `ImpactAssessmentGeneralAndPlan.lean:L508` | `S001/Part002.lean:L19` (`i_139`) | Verbatim exact (in-repo N) |
| 145 | Art. 92 p3 | `ImpactAssessmentGeneralAndPlan.lean:L509` | `S001/Part002.lean:L20` (`i_140`) | Verbatim exact (in-repo N) |
| 146 | Art. 93 p1 | `ImpactAssessmentGeneralAndPlan.lean:L549` | `S001/Part002.lean:L21` (`i_141`) | Verbatim exact (in-repo N) |
| 147 | Art. 93 p2 | `ImpactAssessmentGeneralAndPlan.lean:L554` | `S001/Part002.lean:L22` (`i_142`) | Verbatim exact (in-repo N) |
| 148 | Art. 93 p3 | `ImpactAssessmentGeneralAndPlan.lean:L555` | `S001/Part002.lean:L23` (`i_143`) | Verbatim exact (in-repo N) |
| 149 | Art. 93 p3 | `ImpactAssessmentGeneralAndPlan.lean:L595` | `S001/Part002.lean:L23` (`i_143`) | Verbatim exact (in-repo N) |
| 150 | Art. 94 p1 | `ImpactAssessmentGeneralAndPlan.lean:L720` | `S001/Part002.lean:L24` (`i_144`) | Verbatim exact (in-repo N) |
| 151 | Art. 95 p2 | `ImpactAssessmentProjects.lean:L35` | `S001/Part002.lean:L26` (`i_146`) | Verbatim exact (in-repo N) |
| 152 | Art. 95 p1 | `ImpactAssessmentProjects.lean:L39` | `S001/Part002.lean:L25` (`i_145`) | Verbatim exact (in-repo N) |
| 153 | Art. 95 p2.1 | `ImpactAssessmentProjects.lean:L40` | `S001/Part002.lean:L26` (`i_146`) | Verbatim exact (in-repo N) |
| 154 | Art. 95 p2.2 | `ImpactAssessmentProjects.lean:L41` | `S001/Part002.lean:L26` (`i_146`) | Verbatim exact (in-repo N) |
| 155 | Art. 95 p2.3 | `ImpactAssessmentProjects.lean:L42` | `S001/Part002.lean:L26` (`i_146`) | Verbatim exact (in-repo N) |
| 156 | Art. 95 p3 | `ImpactAssessmentProjects.lean:L43` | `S001/Part002.lean:L27` (`i_147`) | Verbatim exact (in-repo N) |
| 157 | Art. 95 p2.1 | `ImpactAssessmentProjects.lean:L63` | `S001/Part002.lean:L26` (`i_146`) | Verbatim exact (in-repo N) |
| 158 | Art. 95 p2.2 | `ImpactAssessmentProjects.lean:L67` | `S001/Part002.lean:L26` (`i_146`) | Verbatim exact (in-repo N) |
| 159 | Art. 95 p2.3 | `ImpactAssessmentProjects.lean:L68` | `S001/Part002.lean:L26` (`i_146`) | Verbatim exact (in-repo N) |
| 160 | Art. 96 p1 | `ImpactAssessmentProjects.lean:L110` | `S001/Part002.lean:L28` (`i_148`) | Verbatim exact (in-repo N) |
| 161 | Art. 96 p1.1 | `ImpactAssessmentProjects.lean:L114` | `S001/Part002.lean:L28` (`i_148`) | Verbatim exact (in-repo N) |
| 162 | Art. 96 p1.2 | `ImpactAssessmentProjects.lean:L115` | `S001/Part002.lean:L28` (`i_148`) | Verbatim exact (in-repo N) |
| 163 | Art. 96 p1.3 | `ImpactAssessmentProjects.lean:L116` | `S001/Part002.lean:L28` (`i_148`) | Verbatim exact (in-repo N) |
| 164 | Art. 96 p1.4 | `ImpactAssessmentProjects.lean:L117` | `S001/Part002.lean:L28` (`i_148`) | Verbatim exact (in-repo N) |
| 165 | Art. 96 p1.5 | `ImpactAssessmentProjects.lean:L118` | `S001/Part002.lean:L28` (`i_148`) | Verbatim exact (in-repo N) |
| 166 | Art. 96 p1.6 | `ImpactAssessmentProjects.lean:L119` | `S001/Part002.lean:L28` (`i_148`) | Verbatim exact (in-repo N) |
| 167 | Art. 96 p1.7 | `ImpactAssessmentProjects.lean:L120` | `S001/Part002.lean:L28` (`i_148`) | Verbatim exact (in-repo N) |
| 168 | Art. 96 p1.8 | `ImpactAssessmentProjects.lean:L121` | `S001/Part002.lean:L28` (`i_148`) | Verbatim exact (in-repo N) |
| 169 | Art. 96 p2 | `ImpactAssessmentProjects.lean:L122` | `S001/Part002.lean:L29` (`i_149`) | Verbatim exact (in-repo N) |
| 170 | Art. 97 p2 | `ImpactAssessmentProjects.lean:L185` | `S001/Part002.lean:L31` (`i_151`) | Verbatim exact (in-repo N) |
| 171 | Art. 97 p1 | `ImpactAssessmentProjects.lean:L189` | `S001/Part002.lean:L30` (`i_150`) | Verbatim exact (in-repo N) |
| 172 | Art. 97 p3 | `ImpactAssessmentProjects.lean:L190` | `S001/Part002.lean:L32` (`i_152`) | Skeleton lead/truncated subset + mirror `8cfb75cfc5` |
| 173 | Art. 98 p1 | `ImpactAssessmentProjects.lean:L224` | `S001/Part002.lean:L33` (`i_153`) | Verbatim exact (in-repo N) |
| 174 | Art. 98 p2 | `ImpactAssessmentProjects.lean:L229` | `S001/Part002.lean:L34` (`i_154`) | Verbatim exact (in-repo N) |
| 175 | Art. 98 p3 | `ImpactAssessmentProjects.lean:L230` | `S001/Part002.lean:L35` (`i_155`) | Verbatim exact (in-repo N) |
| 176 | Art. 99 p2 | `ImpactAssessmentProjects.lean:L266` | `S001/Part002.lean:L37` (`i_157`) | Verbatim exact (in-repo N) |
| 177 | Art. 99 p1 | `ImpactAssessmentProjects.lean:L271` | `S001/Part002.lean:L36` (`i_156`) | Verbatim exact (in-repo N) |
| 178 | Art. 99 p3 | `ImpactAssessmentProjects.lean:L272` | `S001/Part002.lean:L38` (`i_158`) | Verbatim exact (in-repo N) |
| 179 | Art. 100 p1 | `ImpactAssessmentProjects.lean:L311` | `S001/Part002.lean:L39` (`i_159`) | Verbatim exact (in-repo N) |
| 180 | Art. 100 p2 | `ImpactAssessmentProjects.lean:L316` | `S001/Part002.lean:L40` (`i_160`) | Verbatim exact (in-repo N) |
| 181 | Art. 100 p3 | `ImpactAssessmentProjects.lean:L317` | `S001/Part002.lean:L41` (`i_161`) | Verbatim exact (in-repo N) |
| 182 | Art. 100 p4 | `ImpactAssessmentProjects.lean:L318` | `S001/Part002.lean:L42` (`i_162`) | Verbatim exact (in-repo N) |
| 183 | Art. 101 p1 | `ImpactAssessmentProjects.lean:L365` | `S001/Part002.lean:L43` (`i_163`) | Verbatim exact (in-repo N) |
| 184 | Art. 101 p2 | `ImpactAssessmentProjects.lean:L370` | `S001/Part002.lean:L44` (`i_164`) | Verbatim exact (in-repo N) |
| 185 | Art. 103 p1 | `ImpactAssessmentProjects.lean:L430` | `S001/Part002.lean:L49` (`i_169`) | Verbatim exact (in-repo N) |
| 186 | Art. 104 p1 | `ImpactAssessmentProjects.lean:L461` | `S001/Part002.lean:L50` (`i_170`) | Verbatim exact (in-repo N) |
| 187 | Art. 104 p1.1 | `ImpactAssessmentProjects.lean:L465` | `S001/Part002.lean:L50` (`i_170`) | Verbatim exact (in-repo N) |
| 188 | Art. 104 p1.2 | `ImpactAssessmentProjects.lean:L466` | `S001/Part002.lean:L50` (`i_170`) | Verbatim exact (in-repo N) |
| 189 | Art. 104 p1.3 | `ImpactAssessmentProjects.lean:L467` | `S001/Part002.lean:L50` (`i_170`) | Verbatim exact (in-repo N) |
| 190 | Art. 104 p1.4 | `ImpactAssessmentProjects.lean:L468` | `S001/Part002.lean:L50` (`i_170`) | Verbatim exact (in-repo N) |
| 191 | Art. 104 p3 | `ImpactAssessmentProjects.lean:L501` | `S001/Part002.lean:L52` (`i_172`) | Verbatim exact (in-repo N) |
| 192 | Art. 104 p2 | `ImpactAssessmentProjects.lean:L507` | `S001/Part002.lean:L51` (`i_171`) | Verbatim exact (in-repo N) |
| 193 | Art. 105 p1 | `ImpactAssessmentProjects.lean:L554` | `S001/Part002.lean:L53` (`i_173`) | Verbatim exact (in-repo N) |
| 194 | Art. 105 p1.1 | `ImpactAssessmentProjects.lean:L558` | `S001/Part002.lean:L53` (`i_173`) | Verbatim exact (in-repo N) |
| 195 | Art. 105 p1.2 | `ImpactAssessmentProjects.lean:L559` | `S001/Part002.lean:L53` (`i_173`) | Verbatim exact (in-repo N) |
| 196 | Art. 105 p1.3 | `ImpactAssessmentProjects.lean:L560` | `S001/Part002.lean:L53` (`i_173`) | Verbatim exact (in-repo N) |
| 197 | Art. 105 p1.4 | `ImpactAssessmentProjects.lean:L561` | `S001/Part002.lean:L53` | Skeleton lead & field match + mirror `8cfb75cfc5` |
| 198 | Art. 105 p1.5 | `ImpactAssessmentProjects.lean:L562` | `S001/Part002.lean:L53` | N stores lead only; item anchored to mirror `8cfb75cfc5` |
| 199 | Art. 108 p1 | `ImpactAssessmentProjects.lean:L628` | `S001/Part002.lean:L57` (`i_177`) | Verbatim exact (in-repo N) |
| 200 | Art. 109 p1 | `ImpactAssessmentProjects.lean:L663` | `S001/Part002.lean:L58` (`i_178`) | Skeleton lead/truncated subset + mirror `8cfb75cfc5` |
| 201 | Art. 110 p1 | `ImpactAssessmentProjects.lean:L709` | `S001/Part002.lean:L59` (`i_179`) | Punctuation/split-normalized exact (0 wording diff) |
| 202 | Art. 111 p1 | `CompensationAndEmergency.lean:L38` | `S001/Part002.lean:L60` (`i_180`) | Skeleton lead/truncated subset + mirror `8cfb75cfc5` |
| 203 | Art. 111 p2 | `CompensationAndEmergency.lean:L63` | `S001/Part002.lean:L61` (`i_181`) | Punctuation/split-normalized exact (0 wording diff) |
| 204 | Art. 112 p1 | `CompensationAndEmergency.lean:L113` | `S001/Part002.lean:L62` (`i_182`) | Punctuation/split-normalized exact (0 wording diff) |
| 205 | Art. 113 p1 | `CompensationAndEmergency.lean:L147` | `S001/Part002.lean:L63` (`i_183`) | Punctuation/split-normalized exact (0 wording diff) |
| 206 | Art. 113 p2 | `CompensationAndEmergency.lean:L152` | `S001/Part002.lean:L64` (`i_184`) | Punctuation/split-normalized exact (0 wording diff) |
| 207 | Art. 113 p3 | `CompensationAndEmergency.lean:L153` | `S001/Part002.lean:L65` (`i_185`) | Punctuation/split-normalized exact (0 wording diff) |
| 208 | Art. 113 p4 | `CompensationAndEmergency.lean:L154` | `S001/Part002.lean:L66` (`i_186`) | Punctuation/split-normalized exact (0 wording diff) |
| 209 | Art. 114 p1 | `CompensationAndEmergency.lean:L191` | `S001/Part002.lean:L67` (`i_187`) | Punctuation/split-normalized exact (0 wording diff) |
| 210 | Art. 114 p2 | `CompensationAndEmergency.lean:L196` | `S001/Part002.lean:L68` (`i_188`) | Punctuation/split-normalized exact (0 wording diff) |
| 211 | Art. 115 p2 | `CompensationAndEmergency.lean:L238` | `S001/Part002.lean:L70` (`i_190`) | Punctuation/split-normalized exact (0 wording diff) |
| 212 | Art. 115 p1 | `CompensationAndEmergency.lean:L243` | `S001/Part002.lean:L69` (`i_189`) | Punctuation/split-normalized exact (0 wording diff) |
| 213 | Art. 115 p3 | `CompensationAndEmergency.lean:L244` | `S001/Part002.lean:L71` (`i_191`) | Punctuation/split-normalized exact (0 wording diff) |
| 214 | Art. 116 p1 | `CompensationAndEmergency.lean:L271` | `S001/Part002.lean:L72` (`i_192`) | Punctuation/split-normalized exact (0 wording diff) |
| 215 | Art. 117 p1 | `CompensationAndEmergency.lean:L302` | `S001/Part002.lean:L73` (`i_193`) | Punctuation/split-normalized exact (0 wording diff) |
| 216 | Art. 118 p1 | `CompensationAndEmergency.lean:L349` | `S001/Part002.lean:L74` (`i_194`) | Skeleton lead/truncated subset + mirror `8cfb75cfc5` |
| 217 | Art. 119 p1 | `CompensationAndEmergency.lean:L395` | `S001/Part002.lean:L75` (`i_195`) | Punctuation/split-normalized exact (0 wording diff) |
| 218 | Art. 120 p1 | `CompensationAndEmergency.lean:L422` | `S001/Part002.lean:L76` (`i_196`) | Punctuation/split-normalized exact (0 wording diff) |
| 219 | Art. 121 p2 | `CompensationAndEmergency.lean:L456` | `S001/Part002.lean:L77–L78` | Verbatim joined (in-repo N) |
| 220 | Art. 121 p1 | `CompensationAndEmergency.lean:L461` | `S001/Part002.lean:L77` (`i_197`) | Verbatim exact (in-repo N) |
| 221 | Art. 122 p1 | `CompensationAndEmergency.lean:L500` | `S001/Part002.lean:L79` (`i_199`) | Verbatim exact (in-repo N) |
| 222 | Art. 123 p1 | `CompensationAndEmergency.lean:L553` | `S001/Part002.lean:L80–L81` | Verbatim joined (in-repo N) |
| 223 | Art. 123 p2 | `CompensationAndEmergency.lean:L558` | `S001/Part002.lean:L81` (`i_201`) | Verbatim exact (in-repo N) |
| 224 | Art. 124 p1 | `CompensationAndEmergency.lean:L597` | `S001/Part002.lean:L82–L83` | Verbatim joined (in-repo N) |
| 225 | Art. 124 p2 | `CompensationAndEmergency.lean:L602` | `S001/Part002.lean:L82–L83` | Verbatim joined (in-repo N) |
| 226 | Art. 125 p1 | `CompensationAndEmergency.lean:L643` | `S001/Part002.lean:L84` (`i_204`) | Verbatim exact (in-repo N) |
| 227 | Art. 125 p2 | `CompensationAndEmergency.lean:L648` | `S001/Part002.lean:L85` (`i_205`) | Verbatim exact (in-repo N) |
| 228 | Art. 126 p1 | `CompensationAndEmergency.lean:L687` | `S001/Part002.lean:L86` (`i_206`) | Verbatim exact (in-repo N) |
| 229 | Art. 126 p2 | `CompensationAndEmergency.lean:L692` | `S001/Part002.lean:L87` (`i_207`) | Verbatim exact (in-repo N) |
| 230 | Art. 127 p1 | `GuaranteesAndPublicParticipation.lean:L44` | `S001/Part002.lean:L88` (`i_208`) | Verbatim exact (in-repo N) |
| 231 | Art. 128 p1 | `GuaranteesAndPublicParticipation.lean:L106` | `S001/Part002.lean:L89` (`i_209`) | Verbatim exact (in-repo N) |
| 232 | Art. 129 p1 | `GuaranteesAndPublicParticipation.lean:L142` | `S001/Part002.lean:L90` (`i_210`) | Verbatim exact (in-repo N) |
| 233 | Art. 129 p2 | `GuaranteesAndPublicParticipation.lean:L146` | `S001/Part002.lean:L91` (`i_211`) | Verbatim exact (in-repo N) |
| 234 | Art. 130 p1 | `GuaranteesAndPublicParticipation.lean:L172` | `S001/Part002.lean:L92` (`i_212`) | Verbatim exact (in-repo N) |
| 235 | Art. 131 p1 | `GuaranteesAndPublicParticipation.lean:L199` | `S001/Part002.lean:L93` (`i_213`) | Verbatim exact (in-repo N) |
| 236 | Art. 132 p1 | `GuaranteesAndPublicParticipation.lean:L230` | `S001/Part002.lean:L94` (`i_214`) | Verbatim exact (in-repo N) |
| 237 | Art. 133 p1 | `GuaranteesAndPublicParticipation.lean:L275` | `S001/Part002.lean:L95` (`i_215`) | Verbatim exact (in-repo N) |
| 238 | Art. 134 p1 | `GuaranteesAndPublicParticipation.lean:L301` | `S001/Part002.lean:L96` (`i_216`) | Verbatim exact (in-repo N) |
| 239 | Art. 135 p1 | `GuaranteesAndPublicParticipation.lean:L324` | `S001/Part002.lean:L97` (`i_217`) | Verbatim exact (in-repo N) |
| 240 | Art. 136 p1 | `GuaranteesAndPublicParticipation.lean:L355` | `S001/Part002.lean:L98` (`i_218`) | Verbatim exact (in-repo N) |
| 241 | Art. 137 p1 | `GuaranteesAndPublicParticipation.lean:L394` | `S001/Part002.lean:L99` (`i_219`) | Verbatim exact (in-repo N) |
| 242 | Art. 137 p2 | `GuaranteesAndPublicParticipation.lean:L398` | `S001/Part002.lean:L100` (`i_220`) | Verbatim exact (in-repo N) |
| 243 | Art. 138 p1 | `GuaranteesAndPublicParticipation.lean:L435` | `S001/Part002.lean:L101–L102` | Verbatim joined (in-repo N) |
| 244 | Art. 138 p2 | `GuaranteesAndPublicParticipation.lean:L440` | `S001/Part002.lean:L102` (`i_222`) | Verbatim exact (in-repo N) |
| 245 | Art. 139 p1 | `GuaranteesAndPublicParticipation.lean:L475` | `S001/Part002.lean:L103` (`i_223`) | Verbatim exact (in-repo N) |
| 246 | Art. 140 p2 | `GuaranteesAndPublicParticipation.lean:L510` | `S001/Part002.lean:L105` (`i_225`) | Verbatim exact (in-repo N) |
| 247 | Art. 140 p1 | `GuaranteesAndPublicParticipation.lean:L515` | `S001/Part002.lean:L104` (`i_224`) | Verbatim exact (in-repo N) |
| 248 | Art. 141 p1 | `GuaranteesAndPublicParticipation.lean:L553` | `S001/Part002.lean:L106` (`i_226`) | Verbatim exact (in-repo N) |
| 249 | Art. 142 p1 | `GuaranteesAndPublicParticipation.lean:L599` | `S001/Part002.lean:L107` (`i_227`) | Verbatim exact (in-repo N) |
| 250 | Art. 143 p1 | `GuaranteesAndPublicParticipation.lean:L633` | `S001/Part002.lean:L108` (`i_228`) | Verbatim exact (in-repo N) |
| 251 | Art. 144 p1 | `GuaranteesAndPublicParticipation.lean:L665` | `S001/Part002.lean:L109` (`i_229`) | Verbatim exact (in-repo N) |
| 252 | Art. 145 p1 | `GuaranteesAndPublicParticipation.lean:L696` | `S001/Part002.lean:L110` (`i_230`) | Verbatim exact (in-repo N) |
| 253 | Art. 145 p2 | `GuaranteesAndPublicParticipation.lean:L700` | `S001/Part002.lean:L111` (`i_231`) | Verbatim exact (in-repo N) |
| 254 | Art. 145 p3 | `GuaranteesAndPublicParticipation.lean:L701` | `S001/Part002.lean:L112` (`i_232`) | Verbatim exact (in-repo N) |
