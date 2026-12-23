# Investor Suitability: classification by numbers, asymmetric conversion, and the boundaries of a mismatched sale

This module formalizes the [Measures for the Administration of Investor Suitability in Securities and Futures](https://neris.csrc.gov.cn/falvfagui/rdqsHeader/mainbody?navbarId=3&secFutrsLawId=b139ee3b6fea460a818840e0a982cb98&body=) (CSRC Order No. 130, promulgated 12 December 2016, effective 1 July 2017; first amended on 30 October 2020 by Order No. 177 and second amended on 12 August 2022 by Order No. 202; 43 articles). The superior laws are the [Securities Law](https://www.npc.gov.cn/c2/c30834/201912/t20191231_304436.html) (revised 28 December 2019, effective 1 March 2020), Articles 88–89, and the [Securities Investment Fund Law](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202307/t20230707_3157218.html) (amended 24 April 2015). The 2020 amended text is on the [old CSRC rule-library page](https://www.csrc.gov.cn/csrc/c106256/c1653849/content.shtml), and the 2022 amendment decision is on the [Order No. 202 page](https://www.csrc.gov.cn/csrc/c101953/c5359211/content.shtml) with [Attachment 1.1](https://www.csrc.gov.cn/csrc/c101953/c5359211/5359211/files/%E9%99%84%E4%BB%B61.1%EF%BC%9A%E4%B8%AD%E5%9B%BD%E8%AF%81%E7%9B%91%E4%BC%9A%E5%86%B3%E5%AE%9A%E4%BF%AE%E6%94%B9%E7%9A%84%E8%A7%84%E7%AB%A0.pdf). The Measures are a departmental rule, so the national-corpus article numbering does not apply and this module carries no per-article in-force check; version questions are recorded in the note instead.

The model covers five things: how the two investor classes are divided, how conversion works, why the association catalogue is a floor for risk grading, the boundaries between specific prohibitions and statutory permission in a mismatched sale, and which obligation articles the penalty provisions reach. Risk-assessment questionnaires, disclosure and recording (Arts. 23–25), and internal control and self-inspection (Arts. 29–32) are outside the model.

## 1. The two classes are complementary, but the numeric tests are not symmetric

Article 7 splits investors into ordinary and professional; Article 10 adds that any investor who is not a professional investor is an ordinary one. So this is one cut, not two lists: `professional_or_ordinary` shows every investor falls on one side, `not_both` shows no investor falls on both. Article 8 provides five gates, the first three by status and the last two by numbers.

**Status gates (Art. 8(1)–(3)).** Licensed financial institutions and registered managers, the products they issue, and pension, charitable and qualified foreign funds are professional investors regardless of any number: `status_ignores_numbers` gives an entity with zero assets and `status_only_not_numeric` shows it satisfies no numeric test at all.

**Numeric gates (Art. 8(4)–(5)).**

| Gate | Test | Theorem |
| --- | --- | --- |
| Art. 8(4) | entity: net assets ≥ 20m ∧ financial assets ≥ 10m ∧ ≥ 2 years' investment experience | `entity_at_floor` |
| Art. 8(5) | individual: (financial assets ≥ 5m ∨ 3-year average income ≥ 500k) ∧ one of three experience routes | `individual_assets_at_floor`, `individual_income_path` |

"Not less than" includes the boundary. One yuan short fails: `entity_net_assets_one_yuan_short`, `entity_fin_assets_one_yuan_short`.

## 2. Wrong measure, however large the number

| Subject | Net assets | Financial assets | 3-yr avg income | Experience | Result | Theorem |
| --- | --- | --- | --- | --- | --- | --- |
| Individual | 50m | 4,999,999 | 499,999 | 2 yrs | not professional | `individual_net_worth_irrelevant_witness` |
| Entity | 19,999,999 | 50m | 100m | 2 yrs | not professional | `entity_fin_assets_irrelevant_witness` |
| Individual | — | — | — | 30 yrs + CPA | not professional | `individual_experience_not_enough_alone` |

Net assets never enters the individual test (`individual_net_assets_irrelevant`); income never enters the entity test (`entity_income_irrelevant`). Work experience in finance does not replace investment experience for an entity (`entity_finance_work_irrelevant`), and the senior-officer / CPA / lawyer route exists only in the individual gate (`entity_senior_irrelevant`). For an individual that route does replace experience (`individual_senior_substitutes_experience`) but not the financial test (`individual_senior_needs_financial`).

## 3. Conversion runs one way easily and the other way only with consent

Article 11(2): a professional investor qualifying under Art. 8(4) or (5) may choose to become ordinary "by written notice", and the institution "shall" apply the corresponding obligations. There is no consent right; `downgraded` takes only the notice.

Article 11(3) and Article 12: an ordinary investor applying to become professional must meet lower thresholds, apply in writing and accept the risk, and "the institution has the right to decide whether to agree". The model keeps three things separate: `conversionApplication` is numeric threshold eligibility only, `ordinary` is ordinary-investor status only, and `converted` requires ordinary status, numeric eligibility, an actual application and the institution's consent. The combined `suitabilityRule` now takes the actual application, consent and written-notice states from `ConversionState` rather than hard-coding them. `conversion_needs_application_and_approval` lists the four conjuncts, `no_approval_no_conversion` shows that absent consent no conversion occurs, and `professional_never_converted` shows that someone already professional is not counted as upgraded even after applying and obtaining consent.

`conversion_asymmetric` places the two boundary cases side by side: the Art. 8(4) entity `entityAtFloor` is downgraded by written notice alone, but it is already professional and cannot be counted as upgraded even with application and consent; the ordinary investor `convEntityWitness` meeting the numeric threshold does not convert without consent, and does convert with application plus consent (`ordinary_witness_can_convert`, `professional_with_application_not_converted`).

The thresholds also run one way. Art. 8(4) (20m / 10m / 2 yrs) is stricter than Art. 11(3)(1) (10m / 5m / 1 yr), so existing professional status always suffices to satisfy the numeric application test (`entity_professional_implies_application`); the converse fails, as `convEntityWitness` (10m, 5m, 1 yr) meets the numeric test but is not a professional investor (`application_not_professional`). That test still says nothing about ordinary status, an actual application or consent; those come from `ordinary` and `ConversionState`.

Two narrow readings worth recording:

- Article 11(2) names only items (4) and (5). A status-based professional investor **who does not also meet the numeric tests** in items (4)–(5) cannot choose to become ordinary through it (`institutional_cannot_choose_ordinary`), and is not an ordinary investor either, so the upgrade route in Art. 11(3) is equally closed (`professional_cannot_apply_upgrade`, `professional_never_converted`). Overlapping inputs are preserved, however: an entity that is a licensed financial institution and also meets the Art. 8(4) numeric thresholds may still downgrade by written notice under item (4) (`status_and_numeric_can_downgrade`, `canDowngrade_iff_numeric`). The model does not claim status excludes overlap absolutely; any separate status bar is left for legal review.
- Article 11(3)(2) requires one year of investment or finance-related work experience and does **not** repeat the senior-officer / CPA / lawyer route from Art. 8(5). A CPA who is a professional investor by status therefore fails the experience requirement for applying back (`senior_professional_cannot_apply`). This is the literal text, not a modelling choice, and is flagged for legal review.

## 4. The catalogue level is a floor

Article 36(2), last sentence: an institution's assessed risk level "shall not be lower" than the level in the industry catalogue. The model takes `catalogueFloor assessed catalog = max assessed catalog` (`catalogue_floor_binds`).

`catalogue_floor_flips_verdict` shows why the sentence has teeth. For an investor with capacity level 2 and a product the institution grades 2, the sale is directly allowed; once the catalogue floor of 3 applies, the same product exceeds capacity and Article 19's written warning procedure becomes mandatory. Grading one notch low turns "warn first" into "sell now".

## 5. Outcomes of a mismatched sale: specific prohibitions, statutory permission and non-prohibition

Article 18 requires a two-way judgement, Article 19 provides the procedure when the investor asks, and Article 22 lists six prohibitions. Together they yield four coded results (`verdict`): **`allowed` (within capacity and no specific prohibition hit), `allowedAfterWarning` (statutory permission after the complete Article 19 procedure), `forbidden` (a specific prohibition is hit), and `noSpecificProhibition` (no Article 22 specific prohibition is hit, but no statutory permission either)**. The last one must not be described as freely sellable.

The order follows the articles, not the amounts:

1. Art. 22(1): failing the admission requirements forbids the sale. `admission_blocks` shows there is no exception, and `admission_short_witness` walks through the full procedure plus insistence and still forbids.
2. Within capacity: `allowed`, unless the sale is an active recommendation to an ordinary investor of a product outside their investment objective (Art. 22(4), `objective_mismatch_forbidden`).
3. Above capacity, four branches:
   - active recommendation to an ordinary investor: forbidden (Art. 22(3)), and a complete Article 19 procedure does not rescue it (`recommend_forbidden_request_saved`, first conjunct);
   - the investor is in the lowest capacity category: forbidden (Art. 22(5)), independent of channel (`lowest_blocks`), and not rescued by warning plus insistence (`lowest_never_saved`);
   - the investor actively requests, the institution gave **prior notice of unsuitability**, confirmed the investor is not in the lowest category, gave a **special written risk warning**, and the investor **still insists**: only then does the Article 19 permission `allowedAfterWarning` apply (`request_full_procedure_allowed`, `recommend_forbidden_request_saved`, second conjunct); omitting prior notice, special warning or insistence yields `noSpecificProhibition` (`request_without_prior_notice`, `request_without_warning`, `request_without_insistence`);
   - active recommendation of an above-capacity product to a professional investor: Art. 22(3) covers ordinary investors only, so no Article 22 prohibition is hit, but that is not a statutory permission; the result is `noSpecificProhibition` (`professional_recommend_no_specific_prohibition`, `professional_recommend_sale_rule_no_specific_prohibition`).

The practically important one is `recommend_forbidden_request_saved`: the same ordinary investor, the same level-3 product and the same facts are forbidden when the institution recommends and allowed after warning when the investor asks and completes the procedure. The difference is who spoke first and whether the procedure is complete.

Article 19's procedure is consumed as external inputs: `RequestProcedure.priorNotice` records that the institution first told the investor the product does not suit them, `specialWrittenWarning` records the special written risk warning, and `insisted` records that the investor still insisted on buying. "Confirmed not in the lowest capacity category" is checked separately through `lowest`. Prior notice precedes the investor's request in the text; exceeding capacity is no longer treated as equivalent to prior notice. Which investors fall in the lowest category is set by the industry association's catalogue (Art. 36(2)), not computed here. `saleRule_matches_verdict` proves the integrated sale entry and the standalone `verdict` entry share one logic.

## 6. Which obligation articles the penalties reach

Articles 39 to 41 assign violations to three bases. The model registers both the 2020 first amendment and the 2022 second amendment separately: `penaltyRule` takes a `PenaltyEdition` and returns the corresponding `PenaltyCoverage`.

The obligation-article coverage is the same in both editions: Article 22 is split, with items (1)–(2) going to Article 40 and items (3)–(6) to Article 39, with no overlap (`art22_items_split`); `penalty_articles_same_across_editions` proves all six article/item lists are identical across the two editions. Article 40 cites "Article 22(1)–(2)" in both editions, fixed by `art40_cross_reference_stable`. The review's report that page 89 of the 2022 amendment decision prints "Article 23(1)–(2)" did not reproduce when I inspected the PDF page image: Article 40 on that same page reads "Article 22(1)–(2)". The CSRC rule library's consolidated 2022 text, the BSE public PDF and the Ministry of Justice's published amendment decision also all read Article 22. The model therefore does not encode a "Article 23" reading and does not silently alter any source text; if another version really prints Article 23, it should be retained as a textual variant for legal review.

The only difference between the editions is the enforcement bases: the 2022 Article 39 adds Article 135 of the Futures and Derivatives Law after Article 137 of the Securities Investment Fund Law; Article 40 adds Article 135 of that Law after Article 135 of the Fund Law; and Article 41(10) adds it after Articles 135 and 137 of the Fund Law. `penalty_2022_adds_futures_law` proves the 2022 lists contain that basis and the 2020 lists do not, while the covered obligation-article lists are unchanged.

Article 41(10) is the residual: its list is Articles 6, 18–24, 26, 27 and 33, which `residual_covers_union` shows is exactly the union of the articles named by Articles 39 and 40 plus Article 22 itself.

Among Articles 6 to 33, `articles_without_penalty` computes the six that no penalty basis names: 7, 8, 9, 14, 28 and 31. Four are definitions or delegations and Article 31 merely "encourages" disclosure. **Article 28 is not directly named** among the delegated-sale duties: Articles 26–28 govern consignment and delegation, and Articles 26 and 27 are expressly listed as penalty bases in Article 40, so delegated-sale conduct violating either of them may still enter the penalty provisions. Article 28 is neither named in Articles 39–40 nor in the Article 41 residual list. The only supportable conclusion is that Article 28 is not directly named by Articles 39–41; one cannot infer from that alone that it falls back on contract and civil liability only. The model displays the structure (`articles_without_penalty`) and leaves other liability paths for legal review.

## 7. What the model does not cover

- Substantive assessment of risk recognition and risk tolerance (Arts. 10 and 18), which is professional judgement rather than a numeric threshold.
- The grading factors of products or services in Articles 15–17 (nine factors plus seven prudential factors): Article 16 lists product/service risk-grading factors, not an investor questionnaire; there is no decidable score, so the model takes the resulting level only.
- The heightened duties for ordinary investors in Article 20, the disclosure and recording rules in Articles 23–25, consignment in Articles 26–28, internal control, self-inspection, disclosure and 20-year retention in Articles 29–32, the reversed burden of proof in Article 34, and supervisory measures in Articles 35–38.
- The penalty amounts of Articles 37–42 (Article 41 is a warning plus a fine of up to 30,000 yuan); only the coverage relation is modelled.
- **Version note.** The classification, conversion and mismatched-sale rules are identical in the 2020 first amendment and the 2022 second amendment; the penalty model registers both editions separately. CSRC Order No. 202 (12 August 2022) amended Articles 1, 2(2), 38–40 and 41(10); the modelled Articles 39, 40 and 41(10) in the 2022 text add Article 135 of the Futures and Derivatives Law as an enforcement basis, while the covered obligation-article lists remain unchanged. The 2022 text used here was cross-checked against the CSRC rule library's consolidated 2022 text, the Order No. 202 amendment decision and the page 89–91 images of Attachment 1.1; the "Article 23" print variant mentioned in review was not found in those official texts and was not written into the model.

## 8. Reproducing the results

```
lake build CnLaw.Semantics.CivilCommercial.SecuritiesFunds.InvestorSuitability
lake env lean CnLaw/Semantics/CivilCommercial/SecuritiesFunds/InvestorSuitability.lean
```

All theorems compile with no `sorry`, no `native_decide` and no custom axioms; `#print axioms` normally reaches `propext` and `Quot.sound`, while the three cross-edition penalty theorems also rely on the permitted `Classical.choice`. Three numbers can be checked by hand: 20m net assets with 10m financial assets and two years; 5m financial assets or 500k average income; and the 3m / 300k conversion thresholds.