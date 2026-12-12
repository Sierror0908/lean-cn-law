# Multi-Round Independent Adversarial Audit & Convergence Log

To ensure verbatim statutory fidelity, Lean 4 formalization and engineering rigor, and adherence to legislative drafting norms and public readability, the project completed four independent cross-verification rounds and closed-loop remediations across all three dimensions prior to public release.

---

## Round 1: Independent Adversarial Audit (2 Parallel Tracks)

- **Legal Fidelity Auditor** + **Formalization & Engineering Rigor Auditor** cross-examined the entire codebase, statutory corpora, exported tables, and documentation, identifying and fully resolving the following core issues (see Commit `a20853c`):
  1. **Maximum annual-bonus cliff discrepancy**: Fixed a legacy `85,249.45` RMB figure in `scripts/build_skeleton.py`, aligning it with **`87,999.45` RMB** (`631,160.00 - 543,160.55`) as strictly proved by Lean 4 theorem `bonus_cliff_960k`.
  2. **Verbatim regulatory quotation normalization**: Replaced the stitched `words` field of `tax-bonus-six-cliffs` with verbatim excerpts from Articles 1 and 3 of *MOF & STA Announcement No. 30 of 2023* (separated by `……`) and set `provision_id` to `/cn/norm/mof_sta_2023_30/art1`.
  3. **Parsing precision for IIT Implementing Regulations Art. 6**: Fixed `ITEM_RE` so third-level sub-items (`1．`–`4．`) under business income are no longer misparsed as standalone paragraphs, correcting the total corpus paragraph count from `414` to the exact **`410` paragraphs** (`income_tax_impl` `56 -> 52`), and deduplicated `SkeletonProofs` cross-references (`94 -> 90` unique live in-corpus references).
  4. **Civil Code Book VI (Succession) boundary corrections**: Fixed a comment on `LinealDescendant` in `Succession.lean` that inaccurately listed forfeiture or renunciation of inheritance rights as triggering subrogation (restoring strict fidelity to Art. 1128 "predeceasing the decedent" and *Succession Interpretation I* Arts. 14 & 17); renamed and refined Art. 1124 `silenceOutcomeAfterDeadline` to distinguish "prior to estate disposition" from "within 60 days of learning of the legacy"; and strengthened the per-stirpes subrogation conservation theorem `subrogation_per_stirpes_conserved` (`1/3` and `1/6 + 1/6`) along with its universal corollary `subrogation_branch_sum_eq_share`.
  5. **IIT and engineering completeness hardening**: Added `optimalBonusChoice_spec`, `combined_zero_when_total_le_deduction`, and `notice_pay_patched_eq_severance_base`; registered all **89** public theorems in `CnLaw/AxiomAudit.lean`; added SHA-256 corpus verification and declaration-coverage checks in `scripts/verify.py`; split out `NOTICE` so `LICENSE` remains pure Apache-2.0; and added `.gitattributes` enforcing `eol=lf`.

---

## Round 2: Independent Multi-Perspective Audit (3 Fresh Parallel Tracks)

Following Round 1 remediation, three new independent auditors sharing no context (**Legal Fidelity**, **Formalization & Engineering Rigor**, and **Legislative Technique & Public Readability**) conducted a comprehensive review of Commit `a20853c`, surfacing and resolving the following deeper issues:

1. **Deep audit of legislative technique and systematic coherence (5 core revisions)**:
   - **Civil Code Art. 1142(3) same-day wills proposal**: Removed "notarized wills or wills bearing objective timestamps take precedence" from the draft to eliminate any disguised revival of notarized-will supremacy abolished by the *Civil Code*; restored the "lawfully valid" precondition, fallback to statutory succession under Art. 1154 when same-day execution order cannot be ascertained, and the rule that previously revoked wills are not revived.
   - **Civil Code Art. 1121(2) amendment draft**: Generalized binary phrasing ("one party ... while the other ...") to multi-party wording covering three or more decedents ("where some have no other heirs while others have other heirs ..."); strictly separated the **NPC Standing Committee statutory amendment draft** from **SPC judicial-interpretation application rules** (observing the *Legislation Law*'s allocation of authority); and presented side-by-side the two doctrinal approaches when *none* of the decedents have other heirs ("presume simultaneous death" vs. "presume order by generation/seniority").
   - **Civil Code Art. 1124(2) proposal**: Strictly respected *Civil Code* General Provisions Art. 199 ("peremptory periods are not subject to suspension, interruption, or extension"), restructuring the judicial-interpretation proposal into "estate administrator's Art. 1147 written-notification duty + burden of proof on the legatee's actual time of knowledge + Art. 1148 liability for malicious concealment."
   - **Labor Contract Law & Implementing Regulations multi-option comparison**: Removed the self-contradictory parenthetical fallback in Art. 47(2), presenting side-by-side **Option A (removing the 12-year tenure cap)** and **Option B (retaining a uniform 36× local-average-wage total cap `severancePatchedTotalCapFen`)**, both formally proved globally monotone; revised the deletion-style draft for Art. 14(2)(iii) per the *Legislative Drafting Specifications (Trial)* while citing *Implementing Regulations* Art. 11; and aligned the *Implementing Regulations* Art. 20 proposal directly with *Labor Contract Law* Art. 47(3) and *Implementing Regulations* Art. 27 while accommodating Art. 40(i) medical-treatment-period cases.
   - **Annual-bonus tax preference & annual settlement**: Moved statutory calculation formulas into an annexed schedule per the *Legislative Drafting Specifications (Trial)*, preserved the "once per calendar year" limit, and objectively contrasted post-2027 sunset paths between "integrating into comprehensive income" (ability-to-pay and horizontal equity) and "adopting an annual quick deduction" (fiscal trade-off of additional tax relief); placed the annual-settlement "pre-filled default with taxpayer confirmation prompt" (without unauthorized silent override) into STA departmental rules and noted boundary conditions for Art. 6(3) charitable-donation caps and Art. 7 foreign tax credits.
2. **Legal fidelity refinements**:
   - Corrected single-paragraph citation labels (*Individual Income Tax Law* Art. 3(i) contains no "Paragraph 1"); fixed an inaccurate comment in `LaborContract.lean` labeling Art. 40 no-fault termination as "fault" (renamed to `noArt39Or40Exclusion`); refined Art. 1125(iii) scope ("abandoning the decedent, or abusing the decedent under serious circumstances"); documented the Art. 1130(1) equal-share baseline boundary in `Succession.lean`; aligned the 11 numbered findings across `README.md` and `findings-for-public.md`; and synchronized the `90` in-corpus reference count in `ROADMAP.md`.
3. **Formalization and engineering pipeline hardening**:
   - Fixed a latent bug in `scripts/parsers.py` `extract_refs_for_corpus` that queried `art_map` instead of `target_map` when detecting cross-book *Civil Code* external references; hardened `SUBITEM_RE` against false matches on decimals such as `1.5` and extended recognition of Chinese book-title marks `《》`, chained multiple paragraphs, the range marker `至`, and `前条第X款` ("Paragraph X of the preceding article"); preserved original parsed order in `build_skeleton.py` so potential duplicate article numbers remain visible to Lean checks and corrected the `mechanical_faults` declaration name; implemented strict `{propext, Classical.choice, Quot.sound}` axiom-whitelist parsing in `scripts/verify.py`; added `~/.elan` caching in CI; and added scope boundaries, disclaimers, and case-anonymization reminders to the public report, amendment proposals, and Issue templates.

---

## Round 3 Convergence Review & Round 4 Confirmation (Round 3 -> Round 4)

1. **Round 3 results (3 fresh independent reviewers)**:
   - **R3 Formalization & Engineering Reviewer**: Inspected all 91 public theorems, the Python parsing/verification pipeline, cross-document links, and CI, issuing a formal **`CONVERGED`** verdict (`0 CRITICAL / 0 MAJOR / 0 substantive MINOR`).
   - **R3 Legal Fidelity Reviewer** and **R3 Legislative & Public Readability Reviewer**: Both independently caught a lingering "notarized-will priority" comment at `CnLaw/Semantics/Succession.lean:791` contradicting Art. 1142's abolition of notarized-will supremacy and Round 2's documentation updates, and noted 5 wording and formula-boundary refinements (the Option B applicability threshold `w > (36/N)A` for *Labor Contract Law* Art. 47(2), exact statutory terminology "economic compensation" / `经济补偿` and parallel trailing particle `的` in Art. 14(2)(iii), unidirectionality note on Art. 1129, wording "each group with mutual inheritance relations" / `各相互有继承关系的组` in Art. 1121, and clarifying Art. 1148 damages positioning along with standard phrasing "calculated from the date of actual knowledge" / `自实际知悉之日起计算`).
2. **Round 3 closed-loop remediation and Round 4 targeted convergence sign-off**:
   - All 6 items were resolved one by one (Commit `9166af7`) and re-verified with `python -u scripts/verify.py` (all 91 public theorems passed strict axiom-whitelist checks with zero errors).
   - A fresh read-only independent Round 4 review was then launched for the two perspectives not yet converged in Round 3: **R4 Legal Fidelity Reviewer** and **R4 Legislative & Public Readability Reviewer** both issued formal **`CONVERGED`** verdicts (`0 CRITICAL / 0 MAJOR / 0 substantive MINOR`). Together with the already-converged **R3 Formalization & Engineering Reviewer**, all three independent audit tracks reached unanimous convergence at Commit `9166af7`.

---

## Stage II (v0.2) PR #4 Review & Convergence Log (*Enterprise Bankruptcy Law*)

- **Scope Reviewed**: Community contributor `Zhen Fan (Zhen1999)` submitted PR #4 adding the 2006 *Enterprise Bankruptcy Law* currently in force (136 articles, 231 paragraphs, 105 items, 49 in-corpus cross-references), `CnLaw/Semantics/Bankruptcy.lean` (36 semantic theorems plus 2 skeleton theorems after review refinement, bringing the repository total to 129 public theorems), and 4 catalogued findings (`results/` expanding from 11 to 15 entries).
- **Multi-Perspective Independent Audit & Remediation**: Prior to merge, three independent subagent tracks (**Statutory Fidelity**, **Formalization & Engineering**, and **Legislative & Bilingual Site**) performed iterative adversarial audits and convergence reviews, confirming byte-identical normalized corpus SHA-256 against upstream and complete mathematical soundness across all bankruptcy theorems, and drove the following closed-loop refinements:
  1. **Bilingual Phase-1 / Phase-2 Site Separation**: Separated v0.2 additions under `<!-- phase:v0.2 -->` markers in `docs/*.md` and `docs/en/*.md`, preserving `site/research/phase-1.html` as a pure Phase-1 archive while generating `site/research/phase-2.html` and `site/en/research/phase-2.html`, eliminating nested heading-number collisions, adding contributor `<meta name="author">` attribution, and reconciling incremental theorem counts (`91 + 38 = 129`).
  2. **Statutory Fidelity, Modeling & Drafting Refinements**: Narrowed the paraphrase of Article 24(3) of SPC *Provisions (II)* strictly to wage-type abnormal income under Article 24(1)(2) with permissive `"may"` wording; restored the verbatim exception sentence of Article 32 in `scripts/build_skeleton.py` (regenerating `results/`); refined the Chinese phrasing for Article 64(1); updated the Arts. 31–32 filing-date policy alternative and `withinAvoidanceWindowPatched` (adding `avoidance_patched_covers_review_period`) so the window runs continuously from one year / six months prior to filing through court acceptance without leaving a pre-acceptance review-period blind spot; and normalized `scripts/build_site.py` to LF line endings.

---

## Stage II (v0.2) PR #5 Review & Convergence Log (6 Labor & Public-Institution Judicial Interpretations)

- **Scope Reviewed**: Community contributor `Albert` submitted PR #5 adding six Supreme People's Court labor and public-institution judicial interpretations, provisions, and replies (96 numbered articles plus 1 unnumbered reply `Fa Shi [2026] No. 14` preserving sections `一、` and `二、`, bringing cumulative repository coverage to 13 texts, 516 numbered articles plus 1 unnumbered reply, and 163 public theorems), `CnLaw/Semantics/LaborDispute.lean` (18 public theorems), and `Status.repealed` partial-repeal and historical-reference tracking.
- **Multi-Perspective Independent Audit & Remediation**: Prior to merge, three independent read-only subagent tracks (**Statutory Fidelity**, **Formalization & Engineering**, and **Legislative & Bilingual Site**) conducted adversarial audits and verified full convergence after the following closed-loop fixes:
  1. **Statutory Fidelity & Semantic Modeling**: Aligned `socialContributionCompensationReturn` literally with Article 19(2) of *Interpretation (II)* (“under the circumstances of the preceding paragraph”) by requiring `employeeInvokes38_1_3AndRequestsCompensation` and separating `employerPaidContributionCompensation`; separated mutual-fault judicial apportionment (`ContinuationWageResult`) and per-forum queries (`LimitationDefenseQuery`, checking the new-evidence exception ahead of prior-omission rejection at first/second instance); returned `none` for pre-effective dates before `2021-01-01` rather than `.reserved`; documented Article 23 of the *Regulation on Personnel Management in Public Institutions*; and added universal quantified theorems across all branches.
  2. **Cross-Reference Extraction & Engineering Checks**: Added `劳动合同法实施条例` to `CROSS_STATUTE_PREFIXES` and `CLAUSE_GROUP_RE` in `scripts/parsers.py` (capturing `labor_dispute_interp2` Art. 8(2) citing Implementing Regulation Art. 17, increasing verified live in-corpus references from 170 to 171) alongside `本规定` self-scope handling; generated `all_historical_refs_sound`, `labor_interp1_hierarchy_ok`, and `labor_interp2_hierarchy_ok` in `SkeletonProofs.lean`; added Section `[6]` to `Main.lean`; and expanded `scripts/test_labor_corpus.py` for URL/redirect/HTML-parser edge cases.
  3. **Phase-1 Archival Isolation & Bilingual Site Sync**: Moved all PR #5 links in `docs/legal-mapping.md` and `docs/en/legal-mapping.md` below `<!-- phase:v0.2 -->` so `site/research/phase-1.html` and `site/en/research/phase-1.html` remain byte-identical to `main`, fixed `strip_leading_section_number(..., flags=re.M)` and `doc_map` routing in `scripts/build_site.py`, reconciled cumulative v0.2 counts on `phase-2.html` and portal homepages, and aligned ZH/EN descriptions.

---

## Stage II (v0.2) PR #6 Review & Convergence Log (26 *Civil Code* & Related Civil Judicial Interpretations)

- **Scope Reviewed**: Community contributor `Albert` submitted PR #6 ingesting 26 officially promulgated *Civil Code* and related civil judicial interpretations and provisions (753 numbered articles, retaining Book VI *Interpretation (I)* without duplication and excluding the draft *Interpretation (II)* on Succession, bringing cumulative repository coverage to 39 official texts, 1,269 numbered articles plus 1 unnumbered reply, 240 public theorems, and 53 `.lean` files), paired with `CnLaw/Semantics/CivilCommercial/JudicialInterpretations/CivilProcedureAndCompensation.lean` (strengthened during audit to 25 public theorems).
- **Multi-Perspective Independent Audit & Remediation**: Prior to merge, three independent read-only subagent tracks (**Statutory Fidelity**, **Formalization & Engineering**, and **Legislative & Bilingual Site**) performed adversarial audits and verified unanimous convergence after the following closed-loop fixes:
  1. **Cross-Reference Extraction**: Added `最高人民法院关于适用〈中华人民共和国民法典〉有关担保制度的解释` and `最高人民法院关于审理人身损害赔偿案件适用法律问题的解释` to `CROSS_STATUTE_PREFIXES` and `CLAUSE_GROUP_RE` in `scripts/parsers.py` (capturing 5 live cross-interpretation edges from *Contract General Provisions Interpretation* Arts. 28 & 30 and *Traffic Interpretation (II)* Art. 7, increasing verified live in-corpus references from 269 to 274 alongside 1 historical repealed location and 329 external *Civil Code* references).
  2. **Timeline Guard, Universal Theorems & Unit Tests**: Added a `retrialFinal < factEnd` timeline-consistency check returning `.needsReview` in `ordinaryTimeBasis`; proved 12 additional universally quantified theorems across temporal effect and transitional cutoffs, 10-day purchase-money registration gates, strict registration-order priority, Traffic II receipt saturation, and personal-injury age antitonicity & `deathCompensationBaseline` bounds (bringing `CivilProcedureAndCompensation.lean` from 13 to 25 public theorems); replaced raw `KeyError` with explicit `ValueError` in `scripts/civil_sources.py` and added unit tests covering `verify_civil_corpus` fail-closed guards and list self-scopes in `scripts/tests/test_court_sources.py` (10 Python regression tests total passing); and verified localized `set_option maxRecDepth 4096 in` strictly on `all_resolved_refs_ok` with kernel `by decide` and clean `#print axioms` audit.
  3. **Phase-1 Purity & Bilingual Portal Sync**: Restored everything above `<!-- phase:v0.2 -->` in `docs/legal-mapping.md` and `docs/en/legal-mapping.md` verbatim against `main` (guaranteeing zero diff on `site/research/phase-1.html` and `site/en/research/phase-1.html`), placed the 26-instrument register summary below `<!-- phase:v0.2 -->`, refined `scripts/build_site.py` routing and Chinese page description, and synchronized cumulative 39-corpus / 240-theorem counts across `phase-2.html` (+ EN), `docs/findings-for-public.md` (+ EN, v0.2 section only), portal homepages, and `AGENTS.md`.

---

## Stage II (v0.2) PR #9 Review & Convergence Log (*Enterprise Bankruptcy Law* Art. 87(2)(3) Ordinary-Claim Recovery Floor)

- **Scope Reviewed**: Community contributor `Xinyuan (weartem13)` submitted PR #9 extending `CnLaw/Semantics/Bankruptcy.lean` with `art87OrdinaryCondition` (reusing `art84GroupPasses` under Article 84(2) and `liquidate` under Article 113), companion theorems, and a `Main.lean` worked-example audit printout for Article 87(2)(3) of the *Enterprise Bankruptcy Law* (strengthened during audit to 5 universally quantified theorems, bringing the Bankruptcy module to 43 public theorems = 41 semantic + 2 skeleton, Stage II v0.2 increment to 154 theorems, and cumulative repository total to 245 public theorems across 53 `.lean` files with zero `sorry` or custom axioms).
- **Multi-Perspective Independent Audit & Remediation**: After syncing with `main` and resolving merge conflicts, three independent read-only subagent tracks (**Statutory Fidelity**, **Formalization & Engineering**, and **Legislative & Bilingual Site**) performed adversarial audits and verified unanimous convergence after the following closed-loop fixes:
  1. **Voting-Class Separation & Defensive Roster Guards**: Hardened `art87OrdinaryCondition` so its `none` guard rejects not only zero ordinary claims and total-amount mismatches, but also any unwaived secured creditor (`v.secured = true`, belonging to the Art. 82(1)(1) secured voting group rather than Art. 82(1)(4)) and any zero-claim entry (`v.claimFen = 0`), adding matching hypotheses (`∀ v ∈ vs, v.secured = false` and `∀ v ∈ vs, 0 < v.claimFen`) across all positive-branch theorems.
  2. **Complete Boundary Specification**: Added universal theorems `art87_none_iff` (characterizing all four invalid-roster `none` branches) and `art87_zero_liquidation_floor` (explicitly proving the `0% ≥ 0%` zero-liquidation-floor edge case), registering all five Article 87(2)(3) theorems in `CnLaw/AxiomAudit.lean`.
  3. **Statutory Text, Scope Boundaries & Bilingual Portal Sync**: Added the verbatim Article 87(2)(3) quotation, zero-floor note, and Article 86 vs. Article 87 relationship in `docs/findings-for-public.md` (+ EN) with proper `####` nesting under Topic 4; updated `docs/legal-mapping.md` (+ EN) with all 5 theorem names and explicit non-modeled boundaries (Art. 82(2) small-claims subgroups and tiered/deferred/non-cash valuation); synchronized the 43 / 154 / 245 theorem counts and equal contributor wall across `scripts/build_site.py`, `site/research/phase-2.html` (+ EN), and portal homepages while preserving Phase-1 archive purity.

---

## Stage II (v0.2) PR #16 Review & Convergence Log (*Labor Contract Law* Art. 20 vs. *Implementing Regulation* Art. 15 Probationary Wage Floor)

- **Scope Reviewed**: Community contributor `WenjieChenfromChina` submitted PR #16 following up on the Phase-1 note by formalizing the four readings and conjunctive patch for the probationary wage floor across Article 20 of the *Labor Contract Law* and Article 15 of its *Implementing Regulation* in `CnLaw/Semantics/LaborContract.lean`, adding 1 cataloged finding (`results/` expanding from 15 to 16 entries; strengthened during audit to 11 public theorems, bringing the repository total—together with the kernel `allRefsOk_append` lemma—to **257 public theorems** across 53 `.lean` files with zero `sorry` or custom axioms).
- **Multi-Perspective Independent Audit & Remediation**: Three independent read-only subagent tracks (**Statutory Fidelity**, **Formalization & Engineering**, and **Legislative & Bilingual Site**) performed adversarial audits and verified unanimous convergence after the following closed-loop fixes:
  1. **Phase-1 Archival Purity & Bilingual Portal Sync**: Relocated all PR #16 findings, amendment drafts, and mapping entries strictly below `<!-- phase:v0.2 -->` (Topic 5 / Finding 16 / Section VIII), restoring byte-identical zero diff on `site/research/phase-1.html` and `site/en/research/phase-1.html`; added dynamic `labor_contract_v02` tracking in `scripts/build_site.py`, separated attribution of `allRefsOk_append`, and synchronized `lead_html`, `<meta name="description">`, and portal homepages.
  2. **`Option Nat` No-Same-Position Guard & Exact Ceiling-to-Fen Lower Bounds**: Modeled `samePostMinFen : Option Nat` (`none` representing no same position, proved via `probation_wage_no_same_post` across all 4 regimes and the patch to prevent `min 0` floor collapse); switched to exact ceiling-to-fen `ceilEightyPercentFen` (`(w * 4 + 4) / 5`) so `probation_wage_patched_exact_bounds_and_minimal` proves exact statutory inequalities (`w * 80 ≤ floor * 100`) and minimality; added legacy compatibility (`probation_wage_legacy_agrees_when_div5`), universal `Max`-downgrade (`probation_wage_hierarchy_downgrade_max`), and universal `"or"`-separation theorems (`probation_wage_min_le_max`, `probation_wage_or_ambiguity_impl`, `probation_wage_or_ambiguity_statute`).
  3. **Doctrinal Precision & Legislative Drafting Polish**: Qualified the Art. 20 vs. Impl. Reg. Art. 15 downgrade strictly relative to Art. 20's narrow-scope literal reading (aligning with the archived Phase-1 note); reordered the proposed amendment's semicolon clauses so the location minimum-wage floor sits unconditionally before the conditional same-position clause; added competing Option A (`max`, noting the `80% samePost > agreed` inversion trade-off) vs. Option B (`min`) policy analysis with full verbatim quotations and modeling boundaries.

---

## Stage II (v0.2) PR #13 Review & Convergence Log (*Company Law of the PRC*, 2023 Revision)

- **Scope Reviewed**: Community contributor `Jiayi Fang (asecond001)` submitted PR #13 ingesting the 2023 Second Revision of the *Company Law of the PRC* (effective 1 July 2024: 266 articles, 490 paragraphs, 170 items, 103 open-textured articles, 84 intra-statute and 1 cross-statute live in-corpus cross-references, 0 bracket/numbering errors; bringing cumulative repository totals to 40 official texts, 1,535 numbered articles plus 1 unnumbered reply, 55 `.lean` files, and 359 live in-corpus cross-references plus 1 historical repealed location and 329 external *Civil Code* references), authoring `CnLaw/Semantics/CompanyLaw.lean` (strengthened during audit to 49 semantic theorems plus 2 skeleton theorems, paired with `articlesContiguousFrom_append` and `articlesStrictlyIncreasing_of_numbering_ok` in `CnLaw/Kernel/Index.lean`, bringing the repository total to **310** public theorems), and registering 6 proved findings in `results/` (2 `legislativeDefect`, 3 `interpretiveGap`, 1 `constructiveLeave`; **22** cumulative cataloged faults) alongside an uncataloged Arts. 115/159 scheduling note.
- **Multi-Perspective Independent Audit & Remediation**: Combining automated review findings with three independent read-only subagent tracks (**Statutory Fidelity**, **Formalization & Engineering**, and **Legislative & Bilingual Site**), the following closed-loop refinements were completed prior to merge:
  1. **Cross-Statute Reference Completeness & Generator Hardening**: Added `"公司法": "company_law"` to `CROSS_STATUTE_PREFIXES` and `CLAUSE_GROUP_RE` in `scripts/parsers.py`, capturing the live cross-statute edge from *Ecological Tort Interpretation* Art. 14 to *Company Law* Art. 21 (bringing verified live refs to **359**); unified section-count sourcing (`parsed_articles`) across `render_statute_module` and `render_skeleton_proofs` in `scripts/build_skeleton.py`, eliminating the unused `hne` binding and large-chunk `simp` unfolding via case analysis on `sections_chunk_0` using `hne`; strengthened `art52_backfill_empty_others_impossible` to cover `backfillExactFen []` alongside `backfillFloorFen []`; and added regression tests in `scripts/tests/test_repo_infra.py`.
  2. **Universal Art. 152 Rejection Boundary, Statutory Fidelity & *Legislation Law* Track Separation**: Added `art152_dynamic_tranches_some_eq`, `art152_dynamic_tranches_append`, and `art152_dynamic_tranches_none_iff` in `CnLaw/Semantics/CompanyLaw.lean` and registered all three in `CnLaw/AxiomAudit.lean`; separated verbatim Art. 116(2) (`more than half`) and Art. 116(3) (`two thirds or more`, inclusive) quotations and corrected JSC charter-quorum authority from Art. 116(1) to **Articles 5, 27(3), and 95(13)** (alongside Arts. 103(1) and 104(2) and explicit policy trade-offs); split Arts. 15(3) and 152(1) proposals cleanly along PRC *Legislation Law* competence boundaries (NPCSC statutory amendment vs. SPC judicial interpretation, adding creditor-protection guardrails under Arts. 21–23 & *Security System Interp.* Art. 10); and refined 2018 Art. 216(2) historical phrasing, Art. 15(3) verbatim voting-rights wording, Art. 9 listed-company & controlled-subsidiary scope, clean Art. 252 statutory drafting, and normalized `provision_id` paths.
  3. **Scalable Zero-`maxRecDepth` Build & Phase-1 Purity**: Chunked 266-article `CompanyLaw` sections into 64-article blocks (`sections_chunk_0..4`) composed via `articlesContiguousFrom_append` and `articlesStrictlyIncreasing_of_numbering_ok` with **zero `maxRecDepth`** overrides in `CnLaw/Generated/SkeletonProofs.lean`; verified all 310 public theorems in pure Lean 4.36.0 with zero `sorry`/`admit`/`native_decide`/custom `axiom` and dependencies restricted to `{propext, Classical.choice, Quot.sound}`; reconciled Topic 6 (Findings 17–22), Section VI proposals, Section IX mapping, and portal metrics after PR #16 while keeping `site/research/phase-1.html` and `site/en/research/phase-1.html` byte-identical to the archived Phase-1 snapshot.

---

## Stage II (v0.2) PR #11 Review & Convergence Log (*Criminal Law* General Provisions, Inserted `ArticleId`, and Art. 69 Combined-Punishment Range)

- **Scope Reviewed**: Community contributor `LianghongMo` submitted PR #11 (a strict superset of PR #12's inserted-article commit `acb28b2` plus Article 69 commit `e4a1b80`), adding `ArticleId` (`base`, `suffix`) to `CnLaw/Kernel/Basic.lean` for inserted PRC article numbers (such as Articles 17-1 and 37-1), ingesting Part I (General Provisions) of the 2023 amended *Criminal Law of the PRC* (103 official article numbers, 169 paragraphs, 52 items, 33 open-textured articles, 16 live in-corpus cross-references, and 1 external reference to Specific Provisions Art. 313; bringing cumulative repository totals to 41 official texts, 1,638 numbered articles plus 1 unnumbered reply, 57 `.lean` files, and 375 live in-corpus cross-references plus 1 historical location and 330 external references), and authoring `CnLaw/Semantics/CriminalLaw.lean` (6 semantic theorems + 2 skeleton theorems, alongside kernel lemmas `ArticleId.followedBy_before` and `articlesContiguousFrom_go_append`, bringing the repository total to **320** public theorems while keeping 22 cataloged findings).
- **Multi-Perspective Independent Audit & Remediation**: After merging latest `main`, three independent read-only subagent tracks (**Statutory Fidelity**, **Formalization & Engineering**, and **Legislative & Bilingual Site**) performed Round 1 adversarial audits, and all findings were resolved and re-verified to convergence:
  1. **Unifying `ArticleId` with Zero-`maxRecDepth` Large-Statute Chunking**: Generalized `articlesContiguousFrom_append` and `articlesStrictlyIncreasing_of_numbering_ok` in `CnLaw/Kernel/Index.lean` (adding `articlesContiguousFrom_go_append` and deriving strict monotonicity from `ArticleId.followedBy_before`) so >150-article statutes (`CompanyLaw`, upcoming *Civil Code* Books, and full *Criminal Law*) retain zero-`maxRecDepth` chunked proofs while supporting inserted article suffixes; fixed the first-article inserted-suffix edge case in `check_article_numbering` (`scripts/build_skeleton.py`) to match Lean's `articlesContiguousFrom` head check, and expanded `scripts/tests/test_article_ids.py` to test first-article suffix rejection and 64-article chunk-boundary inserted-article proof generation.
  2. **Art. 69 Doctrinal Precision & Complete Bilingual Site Parity**: Verified all 6 integer-month Article 69 theorems (`art69_supported_iff`, `art69_range_spec`, `art69_range_nonempty`, `art69_range_perm`, `art69_35_year_boundary`, `art69_pairwise_cap_loses_total`) and `cnlaw-audit` runtime output; refined non-modeled statutory exclusion terminology in `CnLaw/Semantics/CriminalLaw.lean` and `docs/legal-mapping.md` (+ EN) (distinguishing Art. 69(1)–(2) absorption, homogeneous detention/surveillance caps, and mixed principal punishments, Arts. 50/78/80 commutations, Art. 69(3) supplementary punishments, Arts. 70–71 omitted/new offenses, and Art. 47 pre-judgment detention credit) and corrected `Sec` / `ArticleId` (`base` + `suffix`) field references; added Topic 7 to Section IV's Version Note and summary in `docs/findings-for-public.md` (+ EN), updated `README.md` / `README_EN.md` with cumulative Stage II metrics and Phase-2 report links, refined bilingual lead/portal phrasing (`scripts/build_site.py`, `site/index.html`, `site/en/index.html`), and preserved zero diff on `site/research/phase-1.html` (+ EN).

---

## Stage II (v0.2) review of Security Interpretation Article 57(1) and (3)

On 2026-12-10, all three independent read-only reviews returned `VERDICT: CONVERGED`. The statutory review checked the three claimant categories, asset identity and prior registered floating mortgage against Fa Shi [2020] No. 28. The formal review checked six new universal theorems and independently exercised 13 examples covering both registration orders, ties, different assets, late registration and missing eligibility or registry information. The bilingual review requested an explicit citation to the interpretation and paragraphs in the public example, then verified the revision. The initial audit covered 263 public theorems. With the Company Law increment integrated, the audit covers 316 public theorems. Both Phase-1 archives match the main branch.

After integration with the Criminal Law General Provisions in PR #11, the axiom audit covers 326 public theorems. Verification includes the six new Article 57 theorems and the Article 69 sentencing interval proofs.

The integration with PR #18 rechecked the statutory scope, registration deadline and registry order under Article 57. The bilingual overview counts were corrected and the registration example is indexed as Topic 8. The integrated axiom audit covers 331 public theorems.

## Civil Code Arts. 586–588: Earnest Money and Cross-Book References

The Contracts Book contains 526 articles (463–988). Article text and punctuation match the [officially published Civil Code](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_60fb3863b7364b759123a42d1df568ca.html) with layout whitespace ignored. Numbering and references use the existing 64-entry kernel proof chunks. Routing tests cover loaded targets, missing paragraphs, unloaded books and supplementary provisions. Seventeen public deposit theorems verify the exact 20% cap, separation of principal from penalty, election of remedies and recovery of excess loss, once ordinary default earnest money and applicability have been established.

The statutory review clarified the coexistence of the two remedies and the request for excess loss under Article 588. The bilingual review clarified the two parties’ roles in Article 68(1) of the SPC Contracts Interpretation: the claimant committed a minor breach and the other party’s breach defeated the purpose of the contract. The engineering review checked the exact fifth-of-a-fen unit, the 17 deposit theorems and rejection of invalid cross-book references.

---

## Stage II · Civil Code Articles 560–561: ordinary payment allocation

The statutory entry points require insufficient payment. Article 560 also requires two outstanding balances; either zero balance returns the case for review. The arithmetic layer independently accounts for full and excess payments. Twenty-five theorems cover selecting and allocating between two debts; twenty cover costs, interest and principal within one debt. All 45 declarations are registered in the kernel audit.

Engineering review identified that an actual payment must be positive. Both statutory entry points and their general specifications now exclude zero payments, with dedicated zero-payment regression proofs. The arithmetic functions still represent zero and overpayment. Legal review also identified that both Article 560 balances must be outstanding; zero in either position now returns the case for assessment.

## Stage II · Real Rights Book and Article 278

Compared Articles 205–462 against the official Civil Code, including punctuation. All 258 articles match after whitespace normalization. The 21 public voting theorems cover both area and headcount, including the positive, negative and invalid outcomes. The cross-reference checks cover Articles 7–9 of the SPC Condominium Ownership Interpretation.

The integration keeps the positive-payment requirement for Articles 560–561 and the two-positive-balances requirement for Article 560. It also retains the conditions on Article 588 claims. The complete audit with both Civil Code Books covers 418 public theorems.

Three independent reviews checked the integrated Article 278 model. The statutory review compared all nine matters and the distinct denominators for participation and consent. Engineering regression tests verified that Article 7 of the condominium interpretation refers to Article 278(1), and Articles 8 and 9 to Article 278(2). The bilingual review checked the worked examples using 120, 80, 45 and 60, distinguished using maintenance funds from raising them, and verified that the Phase 1 archives matched the default branch.

## Stage II · Counting consecutive labor contracts and checking renewal conditions

On 11 December 2026, all three independent read-only reviews returned `VERDICT: CONVERGED`. The statutory review checked Labor Contract Law Articles 14 and 97, Labor Dispute Interpretation (II) Articles 8, 10 and 21, and the SPC's bus company case. It clarified the starting point for contracts still in force when the Law took effect in 2008 and limited the inputs to the continuous employment history at issue. The bilingual review clarified that an agreed automatic extension must itself expire and checked all four grounds, the examples and their sources on both pages.

The engineering review independently checked 210 boundary cases, including all conditions on a change of contracting entity, 11 and 12 months, expiry within the same event, and both readings of the renewal clause. The original count-based entry point agrees for every input it previously accepted. All 12 new theorems were registered for axiom auditing. Verification passed for all 430 public theorems, 43 corpus hashes and 52 Python tests. Both Phase I research reports match their main-branch archives.

---

## Stage II (v0.2) review of Enterprise Bankruptcy Law Article 87(2)(2)

- **Statutory fidelity**. The review checked Articles 82–87 against the 2006 statute in the corpus and the official text. It confirmed separate group votes, claim-by-claim nominal cash coverage in a group that has not adopted the plan, and the exclusion of other social insurance contributions under Article 83. An empty roster means the absence of claims has been confirmed. The conclusion concerns only item (2).
- **Formalization and engineering**. An independent run checked 100 Lean examples. The condition held in 22 cases, failed in 66, and rejected 12 invalid rosters. Cases covered attendance, voting weight, multiple claims per creditor, and one-fen shortfalls. All seven new public theorems are registered, bringing the repository-wide axiom audit to 467 after integration.
- **Legislative drafting and bilingual site**. The first review led to corrections to the voting thresholds in both roadmaps and to a theorem comment. A second check confirmed agreement between the wording, cash amounts and executable examples. Both Phase-1 research reports match the main branch byte for byte. All three reviews returned `VERDICT: CONVERGED`.

## Stage II · Priority Between Two Mortgages under Civil Code Article 414(1)

The counts below describe the original review snapshot at `af330b3`.

On 2026-12-11, `CnLaw/Semantics/CivilCommercial/Property/MortgagePriority.lean` added 22 public theorems for two mortgages under Article 414(1): chronological registration order, registered-over-unregistered priority and proportional distribution between unregistered claims. The proofs cover exact conservation, per-claim caps, strict priority, monotonicity in proceeds and proportional symmetry. Equal sequence numbers, unconfirmed applicability and zero claims return `none`; no legal-defect finding or amendment proposal is added. The repository audit now covers 440 public theorems across 67 `.lean` files, with 22 cataloged findings unchanged.

All three independent read-only reviewers were initially blocked by unavailable file-reading tools in their review environment; those blocked attempts were not counted as approval. The same three reviewers then received read-only material tailored to their review tracks: the statutory reviewer received the frozen statutory text, legal definitions and entry points, examples and new bilingual explanations, with arithmetic proofs omitted; the formal reviewer received the complete line-numbered module; and the bilingual reviewer received the Chinese and English prose, mappings, implementation constraints and generated-page excerpts. Each reviewed the supplied material within that scope, and all three returned `VERDICT: CONVERGED` (0 critical / 0 major / 0 substantive minor). Statutory review confirmed the three rules, Paragraph 1 versus Paragraph 2 boundary, external applicability premises and treatment of excess proceeds. Formal review checked all four registration combinations, every `none` branch, natural-number truncated subtraction, positive denominators, conservation and non-vacuity. Bilingual review checked the 22-theorem mapping, the RMB 6,000/4,000/5,000 and 3,000 examples, the one-third-fen boundary, the 440/67 metrics and consistency of the generated Chinese and English pages.

The main agent actually ran the complete `python scripts/verify.py`: SHA-256 checks for 43 corpora and edition locks for 26 civil interpretations, 32 infrastructure tests, 20 corpus regression tests, forbidden-construct scanning across 67 Lean files, audit coverage for 440 public theorems, `lake build`, `lake exe cnlaw-audit` and the axiom whitelist all passed. The three independent synchronization checks and `git diff --check` also passed. Both Phase-1 research archives remain byte-identical to `main`; neither `site/public/` nor `SEMANTIC_FAULTS` changed. Reviewers performed semantic review over the supplied read-only material and did not claim to have rerun those commands themselves.

---

## Stage II (v0.2) review of capital reduction votes under Company Law Article 146(1)

- **Statutory fidelity**. The review checked Articles 116 and 144–146 of the 2023 revision. Both tallies concern the same reduction, the rights of exactly one class may be affected, and applicable voting weights have already been established. Each meeting uses its own voting rights present as its denominator. A recorded zero attendance and a missing tally produce distinct outcomes.
- **Formalization and engineering**. An independent Lean proof established that extracting the shared threshold preserves the original Article 116 function for all inputs. A separate exact rational comparison generated 1,369 pairs of meeting tallies. Both thresholds were met in 361 cases, 600 fell short and 408 had missing or inconsistent data. All six new theorems were registered in the repository-wide audit, which covered 473 public theorems at commit `40c0581`.
- **Legislative drafting and bilingual site**. The review checked the 210/300 general vote, the 59/90 and 60/90 class votes and the misleading pooled result of 269/390 against the executable example and both language editions. Both Phase-1 research reports match the main branch byte for byte. All three independent reviews returned `VERDICT: CONVERGED`.

### Stage III review · When the refund is due after notice on day seven

Review checked four statutory exclusions, per-order confirmation, necessary inspection and both clocks. A replay with seller receipt preceding dispatch was rejected. `VERDICT: CONVERGED`. [#229](https://github.com/lean-cn-law/lean-cn-law/issues/229)

Review identified both clocks treating every action on the last day as timely. The new regressions cover before, exactly at and after closing, missing time evidence, holiday extensions and preselected versus actively confirmed choices. [PR #259](https://github.com/lean-cn-law/lean-cn-law/pull/259)

## Civil Code Article 1121(2) · correction following community review

[Issue #19](https://github.com/YinkaiYu/lean-cn-law/issues/19) identified that the Phase 1 precedence predicate ignored the other person. [PR #25](https://github.com/YinkaiYu/lean-cn-law/pull/25) preserves the earlier theorem to reproduce the error and checks all four paired inputs in the revised model. If neither person has another heir, this textual reading produces no order. Other-heir scopes in a three-decedent family lead to different presumptions for the spouses; the example does not distribute their estates. Finding `a74b04053355` retains its ID and is under legal review. The next review concerns the interpretive basis for the unresolved branch. [Current report](findings-for-public.md) · [Finding registry](../../results/faults.json)

### Stage III review · Who initiated an insolvency set-off matters

Review distinguished the petition and acceptance dates, the objection period, administrator initiation and shareholder debts. The statutory three-month period uses calendar months. `VERDICT: CONVERGED`. [#228](https://github.com/lean-cn-law/lean-cn-law/issues/228)

## Enterprise bankruptcy · joint verification of two SPC interpretations

[Community review #27](https://github.com/YinkaiYu/lean-cn-law/issues/27) and [issue #21](https://github.com/YinkaiYu/lean-cn-law/issues/21) led to pinning all 48 articles of Interpretation II as amended in 2020 and the 16 articles on cases pending when the 2006 Act took effect. Article 24(3) explicitly addresses claims formed by returning abnormal income: the model distinguishes the income categories and checks the Article 113(3) wage reference and the amount eligible as ordinary debt. Transitional Article 15 is restricted to executive wages in the specified pending cases. Article 10 supplies two special avoidance reference dates. The model reuses the original statutory window and checks the chosen date, the supported period and the uncertainty branches. Below-reference returned wages, other ordinary wage arrears and conduct on or after the reference date remain outside these particular proofs. [Provision-to-proof mapping](legal-mapping.md)

### Stage III review · How successive receipts discharge both debts

Independent review covered protected earnings, the recipient and proportional distribution. A cumulative receipt of 12 fen is rejected under an award of 10 fen. `VERDICT: CONVERGED`. [#227](https://github.com/lean-cn-law/lean-cn-law/issues/227)

## Company Law forfeiture voting denominator doctrinal review & multi-interpretation kernel (2026-12-11)

Following [doctrinal review #160](https://github.com/lean-cn-law/lean-cn-law/issues/160) and [multi-interpretation architecture #169](https://github.com/lean-cn-law/lean-cn-law/issues/169), we reviewed and corrected finding `98879a7ec5f6` (*Company Law* Arts. 52(2) and 66(3)): SAMR Notice GuoshijianzhuFa (2026) No. 5 Annex 2 (p. 9, item 3(7)③, effective 1 May 2026) expressly excludes forfeited equity and computes the two-thirds capital-reduction threshold over remaining voting rights unless the articles provide otherwise. By human maintainer decision (see [Project Decisions](../decisions.md)): (1) the original unadjusted-denominator theorem is retained as a conditional contrast while `98879a7ec5f6` is moved to `underReview` (removed from confirmed totals); (2) a generic multi-interpretation kernel `CnLaw/Kernel/Interpretation.lean` (12 general theorems including scope isolation `out_of_scope_branch_isolated`) and Section 12 of `CompanyLaw.lean` (13 theorems) add tally well-formedness guards, zero-remaining and below-two-thirds rejection boundaries, separate voting rights from registered capital, commencement dates, and charter overrides, and prove the single-branch deadlock is not robust under active registration practice (`art52_art66_deadlock_not_robust`); and (3) the maintainer playbook now requires cross-checking administrative normative documents and registration rules, and the README flagship example has been updated to the *Enterprise Bankruptcy Law* Arts. 59(3) & 64(1) logical mismatch alongside the August 2026 second-reading draft Art. 81 comparison. [Provision-to-proof mapping](legal-mapping.md)

### Stage III review · Where Article 65(4) of the Legislation Law came from

Review checked decision items 1, 19 and 24. Item 19 adds Article 65(4). Former Article 72(1) has one formal successor. The sole paragraph of new Article 80 can also be addressed directly. `VERDICT: CONVERGED`. [#137](https://github.com/lean-cn-law/lean-cn-law/issues/137)

## Insurance Law Article 56 · double insurance and allocation of indemnity

[PR #199](https://github.com/lean-cn-law/lean-cn-law/pull/199) checks the number of effective contracts, the number of insurers and the interest covered at the time of loss under Article 56(2) and (4). In the Shanghai case, six insurers issued one policy jointly. The known shares of two distinct insurers totaled 130% of the equipment value, establishing excess cover. Calculating each insurer’s payment still requires the complete roster. In Dehui, the replay checks double insurance for the house and separately reproduces RMB 86,708.03 using the court’s multi-item formula.

An independent pre-submission review covered the statutory basis, Lean proofs and bilingual guidance at [c04cacc](https://github.com/zaenzhang/lean-cn-law/commit/c04cacc68d062a7a04cbe072fece79713e92e318). All seven checks across the two cases passed, as did the axiom audit of 882 public theorems.

## Third-party work injuries: recognition and payment of medical expenses

[PR #200](https://github.com/lean-cn-law/lean-cn-law/pull/200) separates acceptance of an application, recognition of a work injury and assessment of benefits under Article 8 of the SPC provisions on administrative cases concerning work-injury insurance. The Zaozhuang case checks whether payment of individual medical bills still requires evidence. In Jinchuan, the agency deducted civil compensation from disability benefits. Its stated ground falls outside the paragraph 3 model.

An independent review of [commit `a9bd195`](https://github.com/lean-cn-law/lean-cn-law/pull/200/commits/a9bd1956671c482abb80c38fd937519dfd983884) covered the statutory basis, Lean proofs, scope of both case comparisons and bilingual guidance. All 15 new theorems were registered. The repository-wide axiom audit covered 868 public theorems and all 77 Python tests passed. Changing the expected result for either case made the replay fail.

The standard verification command runs the private-lending, tax-notice and work-injury case replays. The Chinese and English Phase 3 reports retain the statutory mapping for all three topics. Both language versions of the Phase 1 and Phase 2 reports match `v0.2.0` byte for byte.

## Establishing a statutory deposit and recovering it

Lawfully depositing 40 of 100 units counts as delivery of 40. Other checks cover sale proceeds, security upon collection and statutory exceptions after five years without exercise of the right to collect. [#187](https://github.com/lean-cn-law/lean-cn-law/issues/187) · [Civil Code, Arts. 570–574](https://www.court.gov.cn/zixun/xiangqing/233181.html) · [Rules, examples and assumptions](https://github.com/lean-cn-law/lean-cn-law/blob/main/docs/en/legal-mapping.md#establishing-a-statutory-deposit-and-recovering-it)

## Five boundaries in lease terms and subletting

An independent reviewer checked Civil Code Articles 705, 707 and 716–718 and Article 3 of the urban house lease interpretation as amended in 2020. The review reproduced a twelve-month sublet with eight months left on the head lease and identified ambiguity between missing objection records and confirmed silence. The revision distinguishes those states and checks an objection at business closing time against one made a minute later on the same day. The reviewer also verified the requirements for extending a temporary building's use period, the audit registration of all 15 public theorems and both language editions. The review concluded with `VERDICT: CONVERGED`. [Issue #165](https://github.com/lean-cn-law/lean-cn-law/issues/165) · [Provision-to-proof mapping](https://github.com/lean-cn-law/lean-cn-law/blob/main/docs/en/legal-mapping.md#lease-terms-and-subletting)

## Dividing the estate, protecting necessary shares and paying debts

An independent reviewer compared Civil Code Articles 1153, 1159 and 1161–1163 with Succession Interpretation I and the Supreme People's Court's second estate-administration case. The initial review found that using the heir's entire receipt to compute compulsory payment could consume the necessary reserve. The revised rule takes the debt allocated to that heir and the reserve included in the receipt. If the whole receipt is protected, the compulsory charge is zero. The reviewer checked fractional-fen allocations, insufficient assets, unresolved renunciation, voluntary payments, all 15 theorem registrations and both language editions. The review concluded with `VERDICT: CONVERGED`. [Issue #166](https://github.com/lean-cn-law/lean-cn-law/issues/166) · [Provision-to-proof mapping](https://github.com/lean-cn-law/lean-cn-law/blob/main/docs/en/legal-mapping.md#dividing-an-estate-and-paying-its-taxes-and-debts)

## Eligibility and remainders across employers

The checks separate continuous service, credited service and annual exclusions. A 151/214-day split gives 4 and 5 days in the 10-day band, and 6 and 8 in the 15-day band. Across the three statutory bands, splits at 73, 146, 219 and 292 days retain the whole-year total. Transferring the old remainder once restores the arithmetic total. If the former employer arranged 8 against its prorated 6, adding the 9 in the hypothetical second segment gives 17. [Issue #170](https://github.com/lean-cn-law/lean-cn-law/issues/170) · [Phase 3 provision mapping](https://github.com/lean-cn-law/lean-cn-law/blob/main/docs/en/legal-mapping.md#annual-leave-bands-and-remainders-across-employers) · [Lean proofs](https://github.com/lean-cn-law/lean-cn-law/blob/main/CnLaw/Semantics/Social/LaborContract/AnnualLeaveTransfer.lean)

An independent review checked the statutes, proved agreement with the formulas in the community's five-day contribution for all three bands, and rechecked a midyear band change, leave already arranged in excess, first and last cuts and both archived language editions. The review returned `VERDICT: CONVERGED`.

## Phase 3 · consumer-fraud additional compensation (2026-12-11, claim #189)

Scope: Consumer Rights Protection Law Art. 55(1) and Implementing Regulations Art. 49. The contribution adds official full-text skeletons of 63 and 53 articles and 21 semantic theorems, with no new defect classification or illustrated public report. Fresh official-body SHA-256 digests are `5038038e417a6521fde53645642f96dff64285885d4c2c7a2da78fabab81f07a` and `0174b36229325afcc1dde1061776ab280bc361de4243067b7639f35bffe234c7`.

One independent read-only reviewer, uninvolved in authorship, reviewed the full changes for source fidelity, formal/engineering rigor and bilingual expression. The first review required two corrections:

1. Narrow the material-defect condition to `soleMaterialDefectBasis`, meaning THIS claim relies solely on that defect. An unrelated harmless typo in the same transaction must not suppress an independent fraud claim. A universal theorem and a retained-compensation example were added.
2. Preserve the official typography while parsing 36 paired ASCII Chinese item labels as items rather than paragraphs. Real-corpus regressions verify 63 articles, 103 paragraphs and 36 items; the preceding-paragraph references in Arts. 25 and 56 both target paragraph 1. The same fix corrects existing Contract General Interpretation Art. 16 to three paragraphs/five items and its overall structure to 152 paragraphs/28 items, without changing its wording.

Post-correction validation includes 12 new regressions, the full pipeline, 878 public-theorem axiom audits, existing Z3 boundary reproduction and 1,536 fact/amount comparisons generated by an independent integer algorithm and checked by the Lean kernel. The reviewer freshly fetched both official texts and confirmed body-byte equality, and independently recomputed all 31 phase-2 snapshot metrics. Both languages of both published research reports match baseline `69f8f9d75b94818fa7c3e977c619a88ca2c79cae` byte for byte. Archive isolation follows the approach in [PR #177](https://github.com/lean-cn-law/lean-cn-law/pull/177), with a separately recorded source commit. After checking all final changes, the 12 targeted regressions, generation checks and bilingual logs, the independent reviewer returned `VERDICT: CONVERGED`. Maintainers decide merging and authorization of external-fork CI.

## Owner registers and unreturned ballots

Checks cover ownership grouping, priority of area evidence, abstention and silence under Dongguan rules, locally adopted Shanghai options and both Article 278 thresholds. The 100-owner roll yields participation/approval counts of 60/35, 100/75 and 100/35. A split among headcount, area and original paper-ballot majorities leaves a majority-following result unresolved. Missing identity, area, ballot or delivery evidence for a silent owner anywhere in the roll blocks the count. [Issue #174](https://github.com/lean-cn-law/lean-cn-law/issues/174) · [Phase 3 provision mapping](https://github.com/lean-cn-law/lean-cn-law/blob/main/docs/en/legal-mapping.md#owner-registers-and-unreturned-ballots) · [Lean proofs](https://github.com/lean-cn-law/lean-cn-law/blob/main/CnLaw/Semantics/CivilCommercial/Property/OwnersBallots.lean)

An independent review checked the legal sources, the 2–3 paper count opposing the two other majorities and the proof covering missing evidence anywhere in the roll. All 31 archived metrics were reproduced, and the two research reports in both languages matched the originals byte for byte. The review returned `VERDICT: CONVERGED`.

## Post-employment non-compete compensation

The Shanghai case yields an eleven-month shortfall of 120,010 yuan. The model separates the national fallback, the Shenzhen floor and eligibility to seek release after nonpayment. [#175](https://github.com/lean-cn-law/lean-cn-law/issues/175) · [SPC Interpretation I, Arts. 36–38](https://www.court.gov.cn/zixun/xiangqing/282121.html) · [Interpretation II, Art. 13](https://www.court.gov.cn/fabu/xiangqing/472691.html) · [Shanghai court account](https://m.thepaper.cn/newsDetail_forward_27013295) · [Shenzhen Regulation, Arts. 2 and 24](https://www.sz.gov.cn/zfgb/2020/gb1164/content/post_8047987.html) · [Rules, examples and assumptions](https://github.com/lean-cn-law/lean-cn-law/blob/main/docs/en/legal-mapping.md#post-employment-non-compete-compensation)

## Legacy acceptance and parties to proceedings

In the hypothetical 75-day delay, the same 27 March declaration has opposite outcomes under the two anchor readings. If the gift was known before death but the notice-of-death date is missing, the case reading still uses death and the draft reading remains unresolved. [#172](https://github.com/lean-cn-law/lean-cn-law/issues/172) · [Civil Code, Arts. 201, 203, 1121, 1124 and 1133](https://www.court.gov.cn/zixun/xiangqing/233181.html) · [Interpretation I, Art. 44](https://www.court.gov.cn/zixun/xiangqing/282091.html) · [Shijingshan case](https://sjsqfy.bjcourt.gov.cn/article/detail/2024/02/id/7818576.shtml) · [consultation draft, Art. 12](https://www.court.gov.cn/hudong/xiangqing/516691.html) · [Rules, examples and assumptions](https://github.com/lean-cn-law/lean-cn-law/blob/main/docs/en/legal-mapping.md#legacy-acceptance-and-parties-to-proceedings)

## Phase 3 · Specialized training service period penalties

Independent review compared Labor Contract Law Art. 22 and Regulations Arts. 16 and 26 with two related SPC texts. Following first-round review, the training-cost ceiling on the agreed amount became a separate check, and the five grounds in Regulations Art. 26(2) were expressly limited to a claim for this penalty based on employer termination. Re-review passed 696 independently generated Lean checks and the axiom audit of all 21 added theorems, confirmed parity between the two languages and confirmed that both Phase 1 and Phase 2 reports in both languages match v0.2.0 byte for byte. The reviewer concluded `VERDICT: CONVERGED`. [Issue #340](https://github.com/lean-cn-law/lean-cn-law/issues/340) · [Provisions and proofs](https://github.com/lean-cn-law/lean-cn-law/blob/main/docs/en/legal-mapping.md#remaining-share-cap-on-specialized-training-service-period-penalties)

## Phase 3 · Full-time monthly minimum wage across localities

An independent read-only review checked Article 14 of the Implementing Regulation of the Labor Contract Law and Articles 5 and 7 of the Provisions on Minimum Wages, the selection and unresolved branches, the one-fen boundary, five public theorems, and both language mappings. The first review led to an explicit exclusion of the special rule for cross-region agency dispatch under Article 61 of the Labor Contract Law and a clearer distinction between an unknown agreement and a verified absence of one. After the revisions, the reviewer confirmed that the historical archives were unchanged and returned `VERDICT: CONVERGED`. [Issue #367](https://github.com/lean-cn-law/lean-cn-law/issues/367)

## Split Opinions in a Three-Member Labor Arbitration Tribunal

[Issue #727](https://github.com/lean-cn-law/lean-cn-law/issues/727) checks Articles 31, 45 and 46 against Articles 52–53 of Order 33. The proofs separate the majority decision from the fallback and distinguish recording a dissent from signing the award. No defect is asserted. [Scope and examples](https://github.com/lean-cn-law/lean-cn-law/blob/main/docs/en/legal-mapping.md#split-opinions-in-a-three-member-labor-arbitration-tribunal)

## Per-Item Amount Cap for Final Labor Arbitration Awards

An independent read-only review compared Arbitration Law Art. 47(1), Order No. 33 Art. 50, points 10–12 of the joint Opinion (I), and Arts. 19–20 of SPC Interpretation (I). It checked all 81 articles of the official text, the ten semantic theorem registrations, and both generated language editions. In response, the model uses labor remuneration rather than wages as the category and limits its scope to claims by workers. The bilingual mapping distinguishes separate award documents at arbitration from court treatment of a single mixed award as non-final. [Issue #337](https://github.com/lean-cn-law/lean-cn-law/issues/337) · [Provision-to-proof mapping](https://github.com/lean-cn-law/lean-cn-law/blob/main/docs/en/legal-mapping.md#per-item-amount-cap-for-final-labor-arbitration-awards)

## Employee personal-account pension payment months

Rule verification for the second paragraph of Section VI and the appendix of State Council Document Guo Fa [2005] No. 38. All 31 pairs in the original schedule were checked against a government reprint. The body and table have separate SHA-256 pins. The model verifies the whole-age range, positive divisors, missing facts, exact amounts and two worked examples. It adds no defect classification or amendment proposal. [Issue #361](https://github.com/lean-cn-law/lean-cn-law/issues/361) · [Phase 3 provision mapping](https://github.com/lean-cn-law/lean-cn-law/blob/main/docs/en/legal-mapping.md#employee-personal-account-pension-payment-months)

The independent reviewer used exact fractions as a separate oracle and checked all 31 divisors, 93 amounts and six boundary cases with the Lean kernel. The initial review found two generated skeleton theorems missing from the audit list. Both are now registered.

## Territorial jurisdiction in labor arbitration

The independent read-only review for [issue #508](https://github.com/lean-cn-law/lean-cn-law/issues/508) checked Article 21 of the Labor Dispute Mediation and Arbitration Law and Article 8 of the Labor and Personnel Dispute Arbitration Case Handling Rules. It covered the separate Beijing and Shanghai filings, earliest acceptance, relocation, missing evidence, audit registration of all 13 theorems and bilingual mapping. The review found no substantive issues. The model compares acceptance times among workplace commissions and assumes lawful acceptance before relocation.

## Enterprise annuity fund managers and conflicting roles

The institutional checks under Articles 5–6 of the 2015 revision distinguish entity counts, prohibited overlaps and corporate trustee qualifications within one plan. Staff appointments, the appropriate number of investment managers and collective plan requirements need separate review.

## Enterprise annuity fund account fees (Article 56)

Independent initial review checked the version, both paragraphs, adjustment authority and scope exceptions against pages 1, 22, 23 and 32 of the ministry text. It covered seven theorems, their axiom audit entries, bilingual mappings and examples. The total ceiling assumes consolidated monthly charges per account and cannot replace individual checks. This is a rule verification.

## Employee enterprise annuity deduction (#596)

Checked Article 1 items 2–4 of [Cai Shui (2013) No. 103](https://fgk.chinatax.gov.cn/zcfgk/c102416/c5204162/content.html) for employee contributions to enterprise annuities. [Lean](../../CnLaw/Semantics/Economic/Taxation/EnterpriseAnnuityDeduction.lean) covers the triple-wage cap, the 4% limit, whole-fen boundaries, zero payment, zero personal average and conservation of the contribution. This is a rule check.

## The 15-day objection period for enterprise annuity plans

[Issue #586](https://github.com/lean-cn-law/lean-cn-law/issues/586) checks Article 10 of the Enterprise Annuity Measures. Independent initial review covered the current text, competent recipients, resubmission after amendment and the bilingual examples. An additional universal theorem derives expiry from receipt. Objections on either day 14 or day 15 block effectiveness by silence for that filing. This rule check adds no defect classification.

## Enterprise annuity make-up contributions under Article 16

The independent review of [#592](https://github.com/lean-cn-law/lean-cn-law/issues/592) identified ambiguity about who may make up contributions. The revised mapping names both employer and employees and identifies cumulative totals and counting covered periods once as input conventions. The two caps are checked separately. Item 3 of [MOHRSS et al. Document No. 77 of 2025](https://rbj.jiyuan.gov.cn/14194/14380/20895/20898/t996022.html) refers make-up payments to the applicable rules.

## Domestic work injury insurance during an overseas posting

Checked the full text of Article 44 against the Ministry of Justice database. The proofs cover both domestic outcomes, exclusions, cases requiring review and the 18-month example. This is rule verification without a defect finding. [Issue #584](https://github.com/lean-cn-law/lean-cn-law/issues/584)

## Work injury insurance during secondment ([issue #590](https://github.com/lean-cn-law/lean-cn-law/issues/590))

All four paragraphs of Article 43 of the Work Injury Insurance Regulations were checked and the excerpt digest pinned. The paragraph 3 model checks timing, accident injury and compensation arrangements separately, including negated and unresolved premises. This rule check adds no defect or amendment proposal.

## Basic medical insurance advances after a third-party tort

Article 30 rule check covering third-party payment, self-payment, actual disbursement and the alternative refund and recovery routes. No new defect classification. [#649](https://github.com/lean-cn-law/lean-cn-law/issues/649) · [Lean](../../CnLaw/Semantics/Social/MedicalInsurance/Advance.lean)

## Monthly pay after return to a dispatch agency

[Issue #674](https://github.com/lean-cn-law/lean-cn-law/issues/674) checks Article 12(2) of the Interim Provisions on Labor Dispatch. `DispatchMonthlyPay.equal_totals_still_short` proves that matching totals can conceal a monthly shortfall even when the minimum changes. No change to registered findings.

## On-the-spot administrative decisions and fine collection

An independent read-only review compared Articles 51, 53, 57 and 67–70 of the Administrative Penalty Law (2021 revision) with the official text and repository corpus. It checked the bilingual documentation, generated pages and axiom dependencies of all 13 theorems. Nine additional checks per party type covered the RMB 100 threshold, each decision ceiling and one fen above it, the actual procedure, the collector and the regional exception. All passed. The review confirmed that the model distinguishes authority to decide from authority to collect.

## Bankruptcy acceptance and takeover of property

[Issue #861](https://github.com/lean-cn-law/lean-cn-law/issues/861) checks Articles 19–20 of the Enterprise Bankruptcy Law against Articles 5–8 and 21–23 of SPC Bankruptcy Interpretation II. The same freeze, enforcement proceeding and arbitration are evaluated at both stages. The check distinguishes existing and new preservation measures and excludes special suits and independent grounds for reinstatement. It makes no defect finding.

## Domestic mandates of the National Social Security Fund (Order No. 117)

[Issue #916](https://github.com/lean-cn-law/lean-cn-law/issues/916) covers Arts. 28, 29, 35, 36 and 59. Following independent review, the mapping distinguishes the date on the order from its online publication date and clarifies that item 3 of each of Arts. 28 and 35 supplies an independent ground. The model separates grounds for departure, assumption of duties and filing. No new defect is classified.

## Changes after registration in bigamy and marriageable age cases

[Issue #949](https://github.com/lean-cn-law/lean-cn-law/issues/949) checks Civil Code Article 1051, Article 10 of Marriage and Family Interpretation I and Article 1 of Interpretation II. The model separates the defense of subsequent validity from the invalidity claim and checks single grounds, attainment of age on filing and the timing of termination of the prior marriage. No new defect is asserted.

## LLC contribution shortfalls at formation

Article 50 rule check. The model fixes membership at formation, distinguishes unresolved significance from a negative finding, and caps total recovery across all payment sequences. The example checks the same balance after another founder pays. No defect is asserted. [Lean](../../CnLaw/Semantics/CivilCommercial/Company/Formation.lean)

## Phase 3 · Suspension, resumption and termination of administrative enforcement

An independent review checked Arts. 39–40 of the Administrative Compulsion Law against 11 public theorems and their audit entries, the 35- and 36-month boundary, the effect of any number of reviews after termination and the bilingual pages. The revised wording makes suspension mandatory on any qualifying ground and distinguishes the end of a legal person’s or other organization’s existence under Art. 40(2) from dissolution.

## Lawful source of patent-infringing products

Independent review covered Article 77 of the Patent Law, Articles 25 and 26 of Patent Infringement Interpretation II and Article 4 of the provisions on evidence in civil IP litigation. All seven universal theorems have matching axiom audits. The review confirmed that a business’s own use and resale require separate assessments. Proof of payment of reasonable consideration affects only the request to stop use. No correction to the conclusions was needed.

## Compulsory medical treatment and release

[#980](https://github.com/lean-cn-law/lean-cn-law/issues/980) checks Criminal Procedure Law arts. 302–306 against Fa Shi [2021] No. 1, arts. 630, 637–639 and 645–647. The model checks the criminal threshold and future risk separately and distinguishes institutional recommendations and applications by the person or close relatives from release orders issued by the original court. No defect is claimed.

## Burden of proof for disputed defects in durable goods and covered services

The independent read-only review for [issue #1010](https://github.com/lean-cn-law/lean-cn-law/issues/1010) checked Arts. 2, 23 and 62 of the Consumer Rights Protection Law, the Civil Code period rules, eight theorems and their audit entries, bilingual notes and rendered pages. Review prompted clearer identification of the statutory basis in the example and the assumption for same-day discovery after acceptance. Late discovery only excludes this allocation. No legislative defect is claimed.

## Direct claims under liability insurance

The independent review for [issue #987](https://github.com/lean-cn-law/lean-cn-law/issues/987) checked Insurance Law arts. 18(4) and 65 and SPC Interpretation IV arts. 14, 15 and 21. The English example now identifies both co-defendants explicitly. Both mappings clarify that the full-claim theorem assumes the art. 15 conditions and a judicial finding of neglect on that basis.

## Lump-sum early retirement subsidy (#608)

[Formula checks](../../CnLaw/Semantics/Economic/Taxation/EarlyRetirementTax.lean) cover Caishui [2018] No. 164, V(2). They compare quick deductions with marginal rates and check allocation remainders, zero tax and zero years. No new defect is claimed.

## Assignment and employment terms (Article 5)

[Issue 675](https://github.com/lean-cn-law/lean-cn-law/issues/675) checks Article 5 of Ministry Order No. 22. For a six-month assignment, shortening the written fixed-term employment contract from 24 to 23 months changes the result from meeting the minimum to falling short. Varying the assignment duration never changes the result. Unresolved facts, excluded cases and zero-month inputs are handled explicitly.

## Social insurance for cross-regional labor dispatch (Articles 18–19) ([#672](https://github.com/lean-cn-law/lean-cn-law/issues/672))

Checked the enrollment location, contribution rules and handler under Article 18 and both paragraphs of Article 19. Six universally quantified theorems distinguish unresolved scope from uncertain local branch status.

## Suits and applications to set aside labour arbitration awards

Review of Articles 48–50 distinguished the award, a ruling on dismissal or withdrawal of the worker’s suit, and a ruling setting the award aside. Independent review clarified that a party who originally accepted the award may also sue after annulment. The revised mapping distinguishes denial of a procedural challenge under paragraph 17 of Coordination Opinion I from refusal to accept an application under Article 21 of Interpretation I.

## Employee insurance for residents of Hong Kong, Macao and Taiwan

Checked the employee route under Order No. 41, Articles 1, 2(1), 11 and 12. The proofs distinguish a terminated relationship from missing information and restrict the election to two schemes. This is a rule check with no defect claim. [#741](https://github.com/lean-cn-law/lean-cn-law/issues/741)

## Employment traineeship subsidy (#739)

Independent review covered Articles 5(i), 9 and 10 of Cai She (2026) No. 1 and eight theorems. Following review, the bilingual mapping lists the three uses in Article 5 and limits the exception for subsequent use of funds to Article 10. Meeting the retention threshold permits a discretionary increase.

## Concurrent enforcement and set-aside applications for a final labor award

Checked all three paragraphs of Article 25 of Labor Dispute Interpretation (I) against `LaborAwardEnforcement`. After suspension, withdrawal and rejection of the employer's application both require resumption. Only rejection satisfies the prior rejection condition in paragraph 3. The check also covers termination when the award is set aside and leaves different grounds undecided under paragraph 3. This is a procedural rule check only.

## Impossibility of continued performance after unlawful dismissal or termination

The independent read-only review for [issue #767](https://github.com/lean-cn-law/lean-cn-law/issues/767) checked Articles 16 and 21 of [SPC Interpretation No. 12 of 2025](https://www.court.gov.cn/fabu/xiangqing/472691.html), ten public theorems and the bilingual pages. Mandatory renewal or extension and dissolution required for a merger or division each affect only their respective ground. Lawful commencement of basic pension benefits remains an independent ground for a discretionary finding. This check adds no defect finding.

## Occupational health checks on departure (Art. 17)

Against [Labor Disputes Interpretation (II), Arts. 17 and 21](https://www.court.gov.cn/fabu/xiangqing/472691.html), the [model](../../CnLaw/Semantics/Social/LaborContract/ExitHealthCheck.lean) separates commencement from the close of first-instance oral argument. Holding the arrangement fixed, the proofs place the result before, at and after the close and compare justified and unjustified refusals followed by a late check. This review concerns the rule alone.

## Disability employment fund relief and deferral limits

[Issue #795](https://github.com/lean-cn-law/lean-cn-law/issues/795) checks Article 17 of Cai Shui [2015] No. 72. The model tests the event, resulting major direct economic loss and separate application limits, including an annual assessment of CNY 80,000 and a six-month deferral. It makes no prediction of local approval and records no new defect.

## Monthly pay for workers past retirement age

Independent review of [issue #805](https://github.com/lean-cn-law/lean-cn-law/issues/805) found that checking only the final month could include earlier months before commencement in the frequency test. The complete series must now fall within the applicable period starting in July 2026. The model also distinguishes unpriced goods used in lieu of pay from the absence of substitution. Follow-up review confirmed both corrections.

## Counting direct hires with disabilities across regions

Independent review against Articles 4, 7 and 12 of Cai Shui [2015] No. 72 distinguished contractual eligibility, double credit and filing review. The pay field and bilingual notes now clarify that Luoding includes employee social insurance contributions under section IV(1) of its 2026 notice. Using take-home pay alone could change the result at the minimum wage threshold.

## Disputes involving workers past retirement age

[Issue #806](https://github.com/lean-cn-law/lean-cn-law/issues/806) checks Arts. 19–21 of joint Order No. 56 within the scope of Arts. 2, 23 and 24. A combined pay and termination example tests claim independence. The rule check distinguishes worker complaints from regulators' duties.

Following independent review, the model documentation specifies that flags concern breaches by the employer relevant to each claim and clarifies the scope of supervision under Art. 21.

## Reference years for Guangdong work injury death benefits

Initial review of [Article 35, #823](https://github.com/lean-cn-law/lean-cn-law/issues/823) identified an equal-wage assumption. Following checks against [粤人社规〔2025〕21号](https://www.shantou.gov.cn/stsshbxjj/zwgk/sbzc/gfxwj/content/post_2455534.html), Articles 147 and 149, the theorem now takes separate wages for the years preceding injury and death. The mapping also explains the monthly disability allowance condition and the choice between overlapping schemes.

## Phase 3 · Debt transfer and accession

The independent initial review for [Issue #853](https://github.com/lean-cn-law/lean-cn-law/issues/853) checked Civil Code Arts. 140, 518, 520, 551, 552 and 697, two related judicial interpretations, the audit entries for ten theorems and both language versions. The review concerns the creditor’s claims and discharge of the joint portion. It makes no defect finding.

## Incidental review in administrative reconsideration

Checked both paragraphs of Regulations Art. 53 for lack of knowledge at filing, the strict pre-decision cutoff and periods running from suspension. Checked Law Arts. 13, 56, 58, 59 and 88 for rule exclusions, competence and the separate triggers for notice and reply. This procedural verification records no defect.

## Juvenile record sealing and reporting

Checked Criminal Procedure Law Art. 286, Criminal Law Arts. 99–100 and the joint sealing measures. Review points include the inclusive 60-month limit, age at offence versus judgment, and confidentiality after query approval. Absence of a sealing duty does not authorize disclosure to recruiters.

## Phase 3 · Cancellation of social insurance registration (#581)

[Article 10 verification](../../CnLaw/Semantics/Social/SocialInsurance/Registration.lean) separates the three balances before employer cancellation from the processing deadline for all four applications. Regression cases cover a CNY 100 fine alone and working days 10 and 11. No new defect classification.

## Migrant workers’ wage arrears before a merger or division

The [Article 21 check](https://github.com/lean-cn-law/lean-cn-law/issues/583) compared the corpus wording with the National Database of Administrative Regulations. Six universal theorems cover no arrears, review, prior settlement, permission for the successor to pay, oral agreements and the one-fen boundary. The CNY 30,000 examples hold succession fixed and vary only whether the worker agreed in writing.

## Occupational annuities on moving to an enterprise

Checked Article 8 against the Ministry of Finance text and Articles 15 and 17 of the 2017 procedures. Six proofs cover both destinations, unresolved facts, conservation in fen and the CNY 80,000 example. Rule verification only. [#593](https://github.com/lean-cn-law/lean-cn-law/issues/593)

## Wage accounts after project completion

[Issue #598](https://github.com/lean-cn-law/lean-cn-law/issues/598) checks Article 27(2) of the wage payment regulation against Articles 9 and 10 of MOHRSS et al. No. 53 of 2021. WageAccountClosure separates the 30-day threshold, bars to application and completed bank closure. This rule check covers 29 and 30 days, one fen in arrears and balances of zero and one fen.

## Shanghai basic resident pension increases

[Issue #643](https://github.com/lean-cn-law/lean-cn-law/issues/643) checks Articles 11, 13 and 28 of Hu Fu Gui [2023] No. 18 alongside sections V and IX of Hu Ren She Gui [2024] No. 4. The proofs cover combined contribution and age increases and preserve the age supplement for qualifying transitional recipients with no contributions. Existing findings remain unchanged.

## Phase 3 · Bank guarantees for wage deposits

[Issue #631](https://github.com/lean-cn-law/lean-cn-law/issues/631) checks Articles 15 and 17 of 人社部发〔2021〕65号. The rule check separates shortfalls in fen and whole months and excludes grandfathered and exempt cases.

## Wages and living allowance during a stoppage in Shenzhen

[The Article 28 check](https://github.com/lean-cn-law/lean-cn-law/issues/639) uses the fourth amendment effective on promulgation on 5 December 2025. Independent read-only review covered scope, employee fault and the occupational injury exception, the pay cycle and the whole-fen floor. The revised bilingual explanation clarifies when new terms may apply after the limit, the assumptions in the no-assignment example and the floor of 80% of Shenzhen’s minimum wage.

## Shenzhen rest pay within a comprehensive working hours cycle (#678)

Checked the pre-rest threshold against Articles 2, 19, 26 and 58 of the Shenzhen Employee Wage Payment Regulations. Falling short limits only the inference under Article 26. This rule check adds no defect finding.

## Cash collection by proxy and bank disbursement in Shenzhen

The Article 16 check under the fourth amendment to the Shenzhen Employee Wage Payment Regulations compares the same spouse as cash collector and as bank account holder. It separately checks the employee’s signature, the identity of the authorized collector and eligibility after death. No new defect was registered.

## Shenzhen arbitration hearings and paid time for witnesses（`CnLaw/Semantics/Social/WagePayment/ShenzhenWitnessPay.lean`）

Checked the intersection of activity and working hours under Article 27(3). The comparison of 120 minutes for an arbitration witness with 0 for an observer concerns this item alone. No new defect is claimed. [#679](https://github.com/lean-cn-law/lean-cn-law/issues/679)

## Annual caps on two basic pension fund fees

Checked Articles 41–43 and 72 of Guo Fa [2015] No. 48. `BasicPensionFees` separates both net values and applicable rates and proves whole-fen boundaries and no offset in either direction. `one_yuan_over` verifies that the custody fee can exceed its cap by CNY 1 at a combined CNY 550,000. This is a rule check only.

## Trade Union Law Article 44 (#687)

Checked the judicial interpretation’s reference to former Article 43 against current Article 44. Separate checks for payment orders and enforcement cover absent, ineffective and satisfied orders, an unexpired period, objections barring enforcement and refusal to comply. No finding was reclassified.

## Trade union contribution base

[Issue #680](https://github.com/lean-cn-law/lean-cn-law/issues/680) traces Article 43 of the Trade Union Law to the earlier numbering in the judicial interpretation. The check covers all employees’ monthly wages, separate dues and the shortfall. No new defect is classified.

## Dismissal remedies under Article 53 of the Trade Union Law

Independent review checked the two dismissal grounds and alternative administrative orders against the 2021 amendment and distinguished economic compensation under Article 6 of the Supreme People's Court interpretation. Review of the six theorems, axiom audit entries, bilingual mapping and example confirmed that zero or equal amounts and overlapping grounds do not combine the two payments.

## Normal operation for the first-time startup subsidy

[Issue #737](https://github.com/lean-cn-law/lean-cn-law/issues/737) checks registration and normal operation separately under Cai She No. 1 of 2026, Arts. 5(2), 9 and 10. The comparison of 11 and 12 operating months at the first registration anniversary concerns eligibility for consideration only. It adds no defect finding.

## Only confessions remain after exclusion

The independent read-only review for [Issue #860](https://github.com/lean-cn-law/lean-cn-law/issues/860) checked Criminal Procedure Law Articles 55, 56 and 60, SPC Interpretation Articles 123–126 and 137, both exceptions for repeated confessions, the eight theorem registrations and both language editions. The revised comment on `passes_iff` clarifies that surviving evidence other than a confession can take forms other than witness testimony. This entry verifies an existing rule.

## Phase 3 · Homebuyer objections to enforcement

[Article 11 checks](https://github.com/lean-cn-law/lean-cn-law/issues/876) cover both excluded endpoints for instalments, actual sums delivered to the court and dismissal by judgment. Testing the same one-yuan shortfall with and without dismissal guards against inferring a duty to return funds from a shortfall alone. Independent review also confirmed six cases covering split payments, payment exactly at seizure or at the close of argument, return of late payments on dismissal, full prepayment and zero prepayment.

## Phase 3 · Direct administrative filing periods

[Issue #885](https://github.com/lean-cn-law/lean-cn-law/issues/885) applies Arts. 2, 3 and 11 of Fa Shi (2026) No. 3. The ordinary six months and annual cap account for knowledge of both the contents and the implementing authority. The twenty-year limit requires the specified changes to rights in immovables. This is a rule check only.

## Preparation, attempt and voluntary discontinuation

Checked both paragraphs of each of Articles 22–24 of the Criminal Law. The checks distinguish voluntary abandonment during preparation, failure beyond the actor’s will after commencement, and voluntary effective prevention. Separate checks for unresolved causes and unknown harm prevent treating missing evidence of harm as a finding of no harm. This topic verifies classification and penalty rules only. No defect is recorded.

## Voting and judicial recognition of a bankruptcy compromise

The independent read-only review of [#956](https://github.com/lean-cn-law/lean-cn-law/issues/956) checked Arts. 59, 61(1)(7) and 97–99 of the Enterprise Bankruptcy Law, the axiom dependencies of 11 theorems and both language versions. Additional tests covered an empty roll, a roll consisting solely of secured creditors retaining priority, exactly half in favor with sufficient value, and the exact value threshold including an absentee. Following review, the executable example reports attendance and votes in favor separately.

## Phase 3 · Property insurance subrogation

Insurance Law, Articles 60–62. The checks use the time of insurance payment. A CNY 100,000 loss and CNY 60,000 payment illustrate ordinary liability and a negligent family member. Adding CNY 50,000 in prior third-party compensation lowers the ordinary subrogation cap to CNY 50,000. The excess payment tests the boundary without determining repayment liability.

## Platform liability under Article 38 of the E-Commerce Law

[Issue #991](https://github.com/lean-cn-law/lean-cn-law/issues/991) checks independent and concurrent grounds, exclusions and the distinction between a missed qualification check and consumer harm caused by that breach. Rule verification only. No defect registered.

## Personal Information Protection Law, Article 24(2)–(3)

Independent review covered choices for pushes and marketing, both rights for significant decisions, the scope of refusal of solely automated processes, the proofs, the axiom inventory and both language versions. The revision clarifies separate checks for independent channels and updates the official link for Article 42 of the Network Data Security Management Regulations.

## Deadline for processing basic pension applications (Article 18)

The independent read-only review for [issue 485](https://github.com/lean-cn-law/lean-cn-law/issues/485) checked Article 18 of the Regulations on Social Insurance Administration against the Ministry of Justice text, the version, corpus digest and bilingual mapping. Additional Lean checks covered exclusion of the receipt date, receipt on a day off and calendar length mismatches. The author also checked the generated skeleton and registered the numbering and increasing-order theorems. Whether the receipt date counts remains an external input.

## Individual income tax on quarterly retirement annuities

[Issue #534](https://github.com/lean-cn-law/lean-cn-law/issues/534). Independent read-only review covered the text of Caishui (2018) No. 164, all seven rates and quick deductions in its annex, 11 semantic theorems and two skeleton theorems and their audit entries, bilingual mappings and archive boundaries. Nested brackets left three English source links as raw Markdown. The reviewer confirmed that replacing the inner brackets with parentheses and regenerating the site fixed all three. This entry verifies a calculation rule.

## Processing deadlines for maternity expenses and maternity allowance

[Issue #582](https://github.com/lean-cn-law/lean-cn-law/issues/582) checks all three paragraphs of Article 20 of State Council Order No. 765 and pins the excerpt’s digest. For pending applications received on the same day, the checks cover zero days, missing facts, the 10- and 30-working-day limits and the different outcomes on working day 11. This verifies the existing rule only.

## Shenzhen Regulations on Payment of Employee Wages, Article 14(2)

[Issue #587](https://github.com/lean-cn-law/lean-cn-law/issues/587). Checked both paragraphs against the gazette HTML and PDF following the fourth amendment. The rule check covers source priority, unresolved facts and exact proration, separating cycle expiry from work performed. No defect is claimed.

[Gazette](https://www.sz.gov.cn/zfgb/2026/gb1402/content/post_12621646.html) · [Article 14](../../corpus/shenzhen_wage_payment.md) · [Lean](../../CnLaw/Semantics/Social/WagePayment/ShenzhenBonus.lean)

## Fines and provider measures for fraudulent social insurance fund expenditure

Independent read-only review covered Article 55 of the Regulations on Social Insurance Administration, monetary bounds, service agreements and both language versions. The model leaves the application of Social Insurance Law Article 87 open and infers no exemption from termination from suspension. The reviewer identified two missing generated numbering proofs in the axiom audit and confirmed their registration alongside nine semantic theorems, for eleven additions.

## Shenzhen sick pay floor

The calculation uses Article 23 of the fourth amended edition of the Shenzhen Regulations on Payment of Employee Wages. Independent read-only review found that the initial audit list covered all eight semantic theorems but omitted the generated proofs of consecutive and strictly increasing article numbers. Both proofs were added to the axiom audit and the bilingual counts were synchronized.

## Phase 3 · Vocational training subsidy certificates

The three paragraphs of Article 24 were checked against [the official text](https://app.www.gov.cn/govdata/gov/202309/01/506777/article.html). Paragraph 3 governs the certificates. The model separates provision, review and completion, and checks both sides of the ten-working-day limit from receipt. No new defect is registered. [Article 24(3)](../../corpus/social_insurance_administration_article_24.md#L13) · [Lean](../../CnLaw/Semantics/Social/Employment/TrainingSubsidy.lean)

## Identification for purchases of medicine by proxy (#619)

Checked the effective date in Article 50 and the scope of Article 17(1)–(2) of State Council Order No. 735. The model distinguishes personal credential duties, proxy identification and established impersonation. Article 21 of NHSA Order No. 3 separately specifies identity cards at designated retail pharmacies. Two skeleton theorems and five semantic theorems cover structure, missing proof, supplementation and scope.

## Public institution personnel regulations, Articles 12 and 13 (#628)

Checked [State Council Order No. 652](https://xzfg.moj.gov.cn/front/law/detail?LawID=414) (effective 1 July 2014) and pinned the digest of both articles. The model separates the general term from first employment and checks zero input, the 35-to-36-month boundary and prior employment. This rule verification adds no defect classification.


## Shanghai resident pension transfers (Issue #610)

The 28 article captions in 沪府规〔2023〕18号 are part of the headings. Tests locate both paragraphs of Art. 18 and check the first and last effective days and their immediate neighbors against Art. 28. The proofs separate permission to apply from completion and cover zero and one fen.

Independent review found that the numbering and strict increase proofs were missing from the axiom audit. A second check confirmed both entries after registration and regeneration of the bilingual counts.

## Public institution contracts through retirement (Article 14)

[Rule check](../../CnLaw/Semantics/Administrative/PublicInstitutionPersonnel/ContractUntilRetirement.lean) covers both ten-year boundaries, the specific request and the exclusion of cases at or beyond statutory retirement age. The [excerpt](../../corpus/public_institution_personnel_article_14.md) matches the [official text](https://xzfg.moj.gov.cn/front/law/detail?LawID=414).

## Unauthorized absence at public institutions

Article 15 of the Regulations on Personnel Management of Public Institutions uses separate consecutive and cumulative working-day tests. `two_short_runs` covers two spells of at most 15 days each. `separate_extra_day` covers an additional isolated day after 30 days in short spells. This is rule verification with no finding of legislative defect.

## Unsatisfactory annual assessments and termination by public institutions · [#636](https://github.com/lean-cn-law/lean-cn-law/issues/636)

Checked Article 16 of State Council Order No. 652 against Article 30(5) of MOHRSS [2023] No. 6. The proofs cover the role of disagreement in each route and the shared written notice period. No new defect is registered.

## Authority for each social insurance document request

[Issue #669](https://github.com/lean-cn-law/lean-cn-law/issues/669) cross-checks the State Council text against the national administrative regulations database and pins the Article 31 digest. Checks cover identity documents, authority per request, empty lists and incomplete versus negative reviews. The mixed application flags only B. No new defect is registered.

## Futures hedging by basic pension insurance funds

Checked Article 38 of Guo Fa [2015] No. 48 against both official texts. The model separates purpose, exchange rules and the closing cap. It covers equality, one fen over, zero and unresolved facts. Rule verification only. [#685](https://github.com/lean-cn-law/lean-cn-law/issues/685)

## Employee seats on an enterprise annuity council

Article 26(1) rule check covering required roles, the tight integer minimum and the effect of one additional outside member. Seven theorems registered for axiom audit. [#641](https://github.com/lean-cn-law/lean-cn-law/issues/641)

An independent review used exact fractions to check all 29,791 combinations with each role count from 0 to 30. The minimum, the requirement for both sides to be represented and the boundary for adding one outside member agreed with the model.

## Security and applications for court enforcement of social insurance arrears

[Issue #657](https://github.com/lean-cn-law/lean-cn-law/issues/657) checks Social Insurance Law Art. 63(2)–(3). Separate tests for an insufficient balance and for underpayment without security cover partial payment, a one-fen difference and unknown facts. This rule check makes no prediction about court decisions.

## Seven-day prepaid refunds ([issue #1178](https://github.com/lean-cn-law/lean-cn-law/issues/1178))

Checked Articles 1, 14, 26 and 27 of SPC Fa Shi [2025] No. 4 for both sources of prior receipt at signing, the period from payment and more favourable terms. This rule check makes no defect finding.

## Settlement after termination of prepaid contracts ([issue #1135](https://github.com/lean-cn-law/lean-cn-law/issues/1135))

Under SPC Fa Shi [2025] No. 4, Articles 15(1) and 18–20, we checked the principal balance and limits on recovery at original prices for discounts and bonus credit after termination. Outside Article 20’s protected range, the model leaves liability open. A separate module assesses eligibility under Article 14.

## Enforcement against trust property ([Issue #1048](https://github.com/lean-cn-law/lean-cn-law/issues/1048))

The review checked each item of Article 17 of the Trust Law against the allocation of liabilities in Article 37. Independent review covered timing and lawful exercise of priority, the creditor’s demand, tax liability, other statutory grounds and objections after unlawful enforcement. Both language versions now preserve the official URL without double escaping. This rule check records no defect.

## Separability, supplementary agreements and objections to validity

The independent read-only review for [issue #1030](https://github.com/lean-cn-law/lean-cn-law/issues/1030) checked Articles 27–31 of the revised Arbitration Law and the original SPC interpretation against the validity checks, procedural routes, axiom entries and bilingual pages. In response, two universal theorems now specify exactly which inputs constitute failed supplementation or determine a term. Both mappings identify the limit of one combined objection and request per party as a modelling assumption.

## Limits on relief for late notice of an insured event

The independent read-only review for [Issue #1043](https://github.com/lean-cn-law/lean-cn-law/issues/1043) checked the duty to notify, the amount unascertainable due to delay and the exceptions for timely actual or constructive knowledge through other channels against Article 21 of the Insurance Law (2015 amendment). It also checked the audit entries for all ten theorems and the examples in both languages. The review found no substantive issues. This work verifies rule boundaries and adds no defect classification.

## Harm in performing duties and instructions from controllers

[Issue #1050](https://github.com/lean-cn-law/lean-cn-law/issues/1050) checks Arts. 191 and 192 of the Company Law (2023 revision, effective 1 July 2024). The proofs cover changes in fault, instructions concerning another person or act, and losses confined to a customer. This records rule verification without a new defect finding.

## Sentencing recommendations in guilty plea cases ([Issue #1039](https://github.com/lean-cn-law/lean-cn-law/issues/1039))

Checked Criminal Procedure Law Art. 201 and Arts. 353–354 of the Supreme People’s Court Interpretation. Separate checks cover exceptions to adoption, permission to revise and the judgment rule following the procuratorate’s response. In the one-year example only counsel objects and the defendant accepts the facts. The mapping separately describes the procedures in points 47–49 of Gao Jian Fa [2026] No. 5.

## Special authority in civil litigation ([issue #1068](https://github.com/lean-cn-law/lean-cn-law/issues/1068))

Checked Civil Procedure Law Articles 62 and 63 and SPC Interpretation Article 89. For every act, `settlement_only` and `settlement_and_counterclaim` characterize the two lists of grants. This rule check tracks notice duties separately and leaves the effect of missing notice open.

## Three years and criminal summary procedure ([issue #1079](https://github.com/lean-cn-law/lean-cn-law/issues/1079))

Independent review checked Criminal Procedure Law Arts. 214–216 and 220, Supreme People's Court interpretation Arts. 359, 360 and 366, the eight `CriminalSummary` theorems, their axiom dependencies and the bilingual mapping. The 36- and 37-month examples distinguish a mandatory panel from a discretionary extension. The penalty assessment is external.

## Modification and termination of administrative agreements ([issue #1110](https://github.com/lean-cn-law/lean-cn-law/issues/1110))

Checked both paragraphs of Article 71 of the Administrative Reconsideration Law alongside Articles 10 and 62 of its Implementing Regulations. The model separates liability for unlawful acts, compensation review for lawful acts and unresolved external findings. No defect or amendment proposal was added.

## Close relatives and the deceased’s personality interests ([Issue #1116](https://github.com/lean-cn-law/lean-cn-law/issues/1116))

Checked both claimant groups under Civil Code Articles 994 and 1045(2). Assume the deceased has no spouse or children and the father has died. The younger brother is ineligible under Article 994 if the living mother refuses to sue, eligible if she has died, and awaiting verification if her survival is unknown. This is a rule check only.

## Audiovisual ownership and separate exercise of rights ([Issue #1115](https://github.com/lean-cn-law/lean-cn-law/issues/1115))

Checked all three paragraphs of Article 17 of the Copyright Law against the National Copyright Administration text (2020 amendment effective 1 June 2021). For other audiovisual works the model distinguishes unclear terms from unknown agreement facts. Changing ownership of the whole preserves the conditions for the composer to exercise rights in a separately usable score. No defect or amendment proposal was added.

## Employee directors and democratic election ([Issue #1146](https://github.com/lean-cn-law/lean-cn-law/issues/1146))

Checked the change from 299 to 300 employees under Company Law Articles 68(1), 69, 120 and 121. The supervisory board exception and democratic election are assessed separately. Companies without a board of directors and special regimes are excluded. This is a rule check only.

## Fluctuating security deposits ([issue #1136](https://github.com/lean-cn-law/lean-cn-law/issues/1136))

Review of all three paragraphs of Article 70 of the SPC security interpretation clarified that the creditor exercises actual control and distinguished both routes from the fluctuation-only objection. The example converts yuan to fen. A zero cap describes current coverage and leaves survival of rights after repayment open.

## Unfiled claims in composition ([issue #1155](https://github.com/lean-cn-law/lean-cn-law/issues/1155))

Checked Enterprise Bankruptcy Law Arts. 100–106 and Art. 24 of the SPC Civil Code Security Interpretation. The CNY 100 example separates the bar during performance from the CNY 40 claim and CNY 60 release upon completion. Six theorems cover scope, timing, exact amounts and existing third-party rights.

## Criminal appeals and hearings ([#1148](https://github.com/lean-cn-law/lean-cn-law/issues/1148))

Checked Articles 393, 394, 400 and the commencement clause in Article 655 of Fa Shi [2021] No. 1. Nine audited theorems cover hearing decisions, co-defendant appeals and duties when a hearing is lawfully omitted. No defect is alleged.

## Emergency self-help ([#1204](https://github.com/lean-cn-law/lean-cn-law/issues/1204))

Checked both paragraphs of Civil Code Article 1177. A permitted act followed by an omitted immediate request and no harm to another yields a duty breach alone under this article. An immediate request cannot cure harm caused by an improper measure.

## Consent to death cover and notice of withdrawal

The independent read-only review for [issue #1171](https://github.com/lean-cn-law/lean-cn-law/issues/1171) checked Insurance Law Articles 33–34, Interpretation III Articles 1–3 and the scope of its amendment, nine theorems and their audit entries, bilingual notes and phase-three pages. It confirmed the distinction between oral ratification and written withdrawal and the court’s discretion after notice to both parties. The result was `VERDICT: CONVERGED`.

## Responsibility for ascertaining foreign law and further inquiries

[Issue #1173](https://github.com/lean-cn-law/lean-cn-law/issues/1173) checks Articles 1, 2, 9 and 10 of Fa Shi [2023] No. 12. Independent read-only review covered the official text and scope, ten theorems and their axiom audit, bilingual notes and generated pages. Failure to assist alone cannot justify a finding of inability to ascertain the law. Unjustified failure to provide chosen law by the deadline leaves the court discretion. No new defect classification was added.

## Timing and scope of continued use of a prior trademark

The independent read-only review for [issue #1200](https://github.com/lean-cn-law/lean-cn-law/issues/1200) covered Article 59(3) of the Trademark Law as amended in 2019, edition boundaries, the 2021 CNIPA reply, seven theorems and their audit entries, bilingual notes and rendered pages. Review clarified when units of use can be grouped. Reassessment confirmed that original and expanded uses are evaluated separately. No legislative defect is claimed.

## Delegation under a contract for work

The independent review for [issue #1199](https://github.com/lean-cn-law/lean-cn-law/issues/1199) checked Civil Code Articles 772 and 773 paragraph by paragraph, distinguished changes to resource requirements from consent to delegate, and checked empty lists, repeated work and responsibility for each result. The English example now specifies authorization to delegate machining.

## Ratification and the emergency exception for subdelegation

The independent read-only review for [issue #1194](https://github.com/lean-cn-law/lean-cn-law/issues/1194) checked Civil Code Article 923, its effective date, seven theorems and their audit entries, and the bilingual topic notes. Of the 32 combinations of five Boolean facts, 24 involve consent or ratification, seven trigger default liability for the third party’s acts and one falls under the emergency exception. The review confirmed that the exception implies neither direct authority to instruct nor blanket immunity in the model.

## Notice to appear again as an agency head

Independent read-only review of [issue #1190](https://github.com/lean-cn-law/lean-cn-law/issues/1190) identified an Article 7 case under Fa Shi [2020] No. 3. A court’s first notice can require a second appearance if the first was voluntary. The model now checks whether the court called for attendance at the current hearing. The revision adds `first_call_after_voluntary` and updates both language versions of the mapping. Recognition of performance remains discretionary.

## Buyer default after an online judicial auction

The independent read-only review for [issue #1179](https://github.com/lean-cn-law/lean-cn-law/issues/1179) checked the four uses of the deposit, the unapplied balance and the bar on the original buyer against [Article 24 of the online judicial auction provisions](https://www.court.gov.cn/zixun/xiangqing/24391.html). The revision distinguishes a pending decision from a reauction in progress. The arithmetic example now specifies the opening price and a separate example meets the Article 17 percentage limit. The reviewer rechecked all nine theorems, their audit entries and the bilingual pages.
