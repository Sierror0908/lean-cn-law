# Qualified investors in private funds: CNY 1 million is one of three elements, and the 200-person cap depends on legal form

The model rests on [Article 87 of the Securities Investment Fund Law](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202307/t20230707_3157218.html) (2015 amendment), [Article 18 of the Regulations on the Supervision and Administration of Private Investment Funds](https://www.gov.cn/zhengce/zhengceku/202307/content_6890739.htm) (State Council Order No. 762, in force 1 September 2023), and [Articles 11 to 13 of the Interim Measures for the Supervision and Administration of Private Investment Funds](https://www.csrc.gov.cn/csrc/c106256/c1653981/1653981/files/9400b6098c8349ccaafed70c2c48d9a8.pdf) (CSRC Order No. 105, in force 21 August 2014). Investor ceilings also depend on legal form: [Article 61 of the Partnership Enterprise Law](https://www.gov.cn/gongbao/content/2006/content_413955.htm) and [Article 42 of the Company Law](http://www.npc.gov.cn/c2/c30834/202312/t20231229_433999.html).

The three instruments sit at different levels: a law, an administrative regulation, and a departmental rule. The law supplies the definition and the 200-person figure, the regulation prohibits splitting and multi-fund structures, and the interim measures turn "asset size or income level" into numbers. The model covers amounts and headcounts only; risk questionnaires, filing, custody, and offering methods stay outside.

## 1. CNY 1 million is one element, not the test

Article 87 states three elements: the investor reaches the prescribed asset size or income level, has the corresponding risk identification ability and risk tolerance, and subscribes for no less than the prescribed amount. Article 12 of the interim measures operationalises the quantifiable part:

> A qualified investor is one that has the corresponding risk identification ability and risk tolerance, invests no less than CNY 1 million in a single private fund, and meets the following standards: (1) an entity with net assets of no less than CNY 10 million; (2) an individual with financial assets of no less than CNY 3 million or average annual income over the last three years of no less than CNY 500,000.

So the test is "amount AND (assets OR income)", never amount alone. `statutory_iff_numeric` fixes that structure and `subscription_necessary` isolates the amount requirement.

| Investor | Subscription | Net assets | Financial assets | 3-year average income | Result | Theorem |
| --- | --- | --- | --- | --- | --- | --- |
| entity | CNY 999,999 | CNY 50m | — | — | not qualified | `subscription_999999_not_qualified` |
| entity | CNY 1,000,000 | CNY 50m | — | — | qualified | `subscription_1000000_qualified` |
| individual | CNY 1,000,000 | — | CNY 2,999,999 | CNY 500,000 | qualified | `individual_income_path` |
| individual | CNY 1,000,000 | — | CNY 2,999,999 | CNY 499,999 | not qualified | `individual_neither_path` |
| individual | CNY 999,999 | — | CNY 10m | CNY 1m | not qualified | `individual_amount_short` |

Rows one and four carry the same message: being one yuan short and being a million short are the same outcome. `one_yuan_cliff` merges rows one and two — the threshold is hard, with no rounding.

## 2. Entity and individual tests are asymmetric

An entity is measured by net assets alone; its financial assets and income are irrelevant. An individual is measured by financial assets or income alone; net assets — including real estate — never enter. `individual_net_worth_irrelevant` gives a person with CNY 50 million of net assets, one yuan short on financial assets and income: not qualified. `entity_fin_assets_irrelevant` gives the mirror image. `standards_exclusive` shows the two tests cannot both hold, so an entity cannot pass on the individual test.

This misreading is not hypothetical. A [court explainer from the Nanjing Jianye District People's Court](http://www.njjyfy.gov.cn/YFJS/yfjs-5/e809060a-1515-4457-8124-17a9b7cdd9a2) (4 September 2024) records a dispute in which the investor said he was not a qualified investor, the salesperson asked "do you have one million", and on hearing yes, answered "then it's fine, we'll sort it out for you". The court allocated the loss between the parties. That piece is an official explainer, not a judgment, so it evidences practice only, not the norm; but it names exactly the misreading `statutory_iff_numeric` dismantles.

## 3. "Three-year average" is not any single year

The text says average annual income over the last three years, not last year's income and not "one good year". The model takes the average as input and pins two arithmetic facts: CNY 800,000, 200,000, 200,000 averages 400,000 and fails (`avg3_lumpy`, `single_year_high_not_enough`), even though one year clears the threshold on its own; CNY 600,000, 500,000, 400,000 averages exactly 500,000 and passes (`avg3_even_ok`). How income is measured — pre- or post-tax, whether investment gains count — is left to evidence in individual cases.

## 4. The 200-person cap applies to contractual funds only

Article 11 of the interim measures does not give a number: it says the count may not exceed the specific number prescribed by the Securities Investment Fund Law, the Company Law, the Partnership Enterprise Law, and other laws. The ceiling therefore varies with form.

| Form | Ceiling | Source | Theorem |
| --- | --- | --- | --- |
| contractual | 200 | Fund Law Art. 87 | `contractual_ceiling` |
| limited partnership | 50 | Partnership Enterprise Law Art. 61 | `partnership_ceiling` |
| limited liability company | 50 | Company Law Art. 42 | `company_ceiling` |

`form_changes_verdict` runs the same 100 investors through two forms and gets opposite answers; `ceiling_is_form_relative` states that 200 is not a universal constant. Inside the contractual form, `ceiling_200_ok` and `ceiling_201_not` fix the boundary. The joint stock company form is not modelled; its article number is unverified.

## 5. Two things counting cannot catch: multiple funds and look-through

**Multiple funds.** One fund with 200 investors is compliant; two funds are 400. `split_breaks_ceiling` shows any fund count of two or more exceeds the ceiling in aggregate, and `per_fund_ok_total_bad` puts both conclusions side by side. Article 18(2) of the regulation therefore bans conduct rather than counting it: no establishing multiple funds for a single financing project to break the statutory headcount. The ban is keyed to "a single financing project" — separate projects each with their own 200 investors are not prohibited. That is the structural point of this model: what can be counted is counted, what cannot be counted is banned.

**Split shares.** Dividing a CNY 1 million subscription into ten parts gives CNY 100,000 each (`split_ten`). A buyer of one part fails the amount test even with CNY 50 million of financial assets (`split_share_below_floor`) — precisely what the second limb of Article 18(2) targets, which prohibits splitting shares or beneficial rights to lower the qualified-investor standard.

**Look-through.** Article 13(2) of the interim measures requires look-through verification of the ultimate investors and aggregation of headcounts where a partnership or contractual vehicle pools funds from multiple investors and invests directly or indirectly. The model parameterises both algorithms: with look-through the count is the real number, without it the vehicle counts as one (`pooled_fifty`, `pooled_one`, `non_penetration_hides`). The gap is large: 200 vehicles of 50 investors each count as 200 without look-through and as 10,000 with it (`penetration_capacity`).

**Transfers.** `transferOK form n buyers` evaluates the form, pre-transfer headcount and transferee list together: the transferor exits completely and at least one existing investor is required, the transferee list must be non-empty with each buyer checked individually, and the count is `n - 1 + uniqueCount buyers`, deduplicated by the stable anonymous subject ID `subjectId` rather than by the whole financial record (`transfer_one_keeps_count`, `transfer_duplicate_buyer_count`). `Investor` separates the subject identifier from financial facts such as amount, assets and income, and `statutory_ignores_subject_id` shows qualification does not depend on the identifier; two different subjects with identical financial data count as two (`distinct_subjects_same_financials_count_two`), while one subject with changed financial data counts once (`transfer_same_subject_changed_facts_count_once`). A missing transferor or empty transferee list is rejected rather than passing through truncated subtraction (`transfer_no_transferor_rejected`, `transfer_no_transferee_rejected`). On the same facts, a 50-investor limited partnership with one exit and two distinct qualified buyers becomes 51 and fails (`transfer_partnership_two_at_cap_not_ok`), while two distinct subjects with identical financial data are accepted by a 200-person contractual fund (`transfer_distinct_same_financials_contractual_ok`). A qualified first buyer followed by an unqualified second is rejected even below the ceiling (`transfer_second_buyer_unqualified_rejected`), and a repeated subject is rejected if any one of its records fails qualification (`transfer_duplicate_subject_unqualified_record_rejected`); repeating the same subject or changing its financial data still counts once and remains compliant at the partnership cap (`transfer_duplicate_buyer_at_partnership_cap_ok`, `transfer_same_subject_changed_facts_partnership_ok`). The comprehensive entry `qualifiedRule` takes the form, transferee list, look-through facts and exemption category directly, and re-checks these cases through that entry (`qualified_entry_partnership_transfer_rejected`, `qualified_entry_second_buyer_rejected`, `qualified_entry_form_and_penetration_inputs`).

## 6. Two places the text leaves open

**First: does a deemed qualified investor still need CNY 1 million?** Article 13 lists four categories as "deemed qualified investors" without saying whether the amount element is waived too. Reading A (`qualifiedA`) waives the asset and income tests but keeps the amount; reading B (`qualifiedB`) deems the investor qualified outright. `deemed_amount_readings_diverge` gives the divergence: a manager's employee subscribing CNY 500,000 is qualified under B and not under A. This matters in practice, since employee co-investment often sits around that figure. The divergence also reaches transfers: `deemed_transfer_statutory_rejected` rejects the CNY 1 million manager-and-staff transfer at 15 investors on the statutory test, while `deemed_transfer_readings_accept` accepts it under readings A and B; `qualified_entry_deemed_transfer_readings` re-checks this through the comprehensive entry. `deemedTransferHalfCase` keeps the same status, 15-investor contractual fund and complete exit but lowers the sole buyer's subscription to CNY 500,000; `qualified_entry_deemed_half_amount_readings` proves the comprehensive entry rejects under reading A, accepts under reading B, and gives true on both columns at the full CNY 1 million. `qualifiedRule_transfer_readings_bound` binds the comprehensive entry's readings A and B to the per-buyer `qualifiedA` and `qualifiedB` predicates for any buyer list satisfying party presence and the headcount ceiling, so wiring reading B to `transferOKA` is excluded.

**Second: does category (3) require look-through?** Article 13(2) expressly exempts categories (1), (2) and (4) from look-through and aggregation; category (3) — the manager and its staff — is absent from that list (`exempt_three`, `manager_staff_not_exempt`). Yet category (3) describes a manager's own money, with no pooling structure to look through, so the literal and purposive readings can diverge where staff invest through a holding vehicle. That is only a textual discussion pending review; the model does not derive a look-through duty for category (3), and the actual count in `pooledCount` is determined entirely by the external `penetrate` input.

Both readings are marked open. The model does not use them to find compliance or violation.

## 7. What the model does not cover

Risk identification ability and tolerance are handled by the questionnaire and written undertaking procedures (Article 16, Article 18 of the interim measures), not by a numeric test. Offering methods, nominee-holding bans and publicity limits (Regulation Article 20) and penalties (Article 48: disgorgement plus a fine of one to five times the illegal gain, or CNY 100,000 to CNY 1,000,000 where there is no gain or it is below CNY 1 million) appear in the documentation only. Paid-in capital requirements in the association's self-regulatory rules are outside the model.

Version note: the CSRC's [draft Measures for the Supervision and Administration of Private Investment Funds](https://www.csrc.gov.cn/csrc/c101981/c7448123/7448123/files/8b99685b5bf54d4895081c44855a8f75.pdf), Articles 39 to 42, would raise the whole scale (two years of investment experience plus family financial assets of CNY 5 million, family net financial assets of CNY 3 million, or average income of CNY 400,000; CNY 3 million paid-in for equity funds). It is a **draft for comment, not in force**; its publication date and document number are unverified, so it is neither modelled nor used in any theorem.

## 8. Reproducing the results

```
lake build CnLaw.Semantics.Economic.PrivateFund.QualifiedInvestors
lake env lean CnLaw/Semantics/Economic/PrivateFund/QualifiedInvestors.lean
```

All theorems compile; `#print axioms` reports no axioms at all — not even `propext` — and there is no `sorry`. Two facts you can check by hand: `1200000 / 3 = 400000` and `200 × 50 = 10000`.

Note on numbering: Article 87 was Article 88 in the 2012 original; the 2015 amendment shifted it by one, so check the version when citing.