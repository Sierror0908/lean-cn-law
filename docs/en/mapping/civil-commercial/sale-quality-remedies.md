## Retained price, repair costs, price reduction and liability for defects in sales

Module `CnLaw.Semantics.CivilCommercial.Contracts.SaleQualityRemedies`, namespace `CnLaw.Semantics.SaleQualityRemedies`.

Articles 15–17 and 24 of the [Supreme People's Court interpretation on sales contract disputes](https://cicc.court.gov.cn/html/1/380/385/12840.html), revised on 23 December 2020 with effect from 1 January 2021. Article 17 refers to Article 582 of the [PRC Civil Code](https://www.court.gov.cn/zixun/xiangqing/233181.html), adopted on 28 May 2020 and effective from 1 January 2021. Temporal applicability is assessed separately.

Each test addresses a particular ground for granting or rejecting a claim. A disproved prerequisite defeats a conjunction. One established alternative suffices for a disjunction. Where the evidence settles neither outcome, the result remains undetermined. Failure to establish one ground does not decide the case in the opposite direction.

| Provision | Boundary to check | Theorems |
| --- | --- | --- |
| Art. 15 | The buyer retains part of the price by agreement as security for quality. If the seller's failure to resolve a quality problem promptly during the warranty period affects either value or use, the seller's claim for that sum fails on this ground. Value loss caused solely by a third party is excluded. Unknown causation remains unresolved. | `withhold_iff`, `withhold_negated_iff`, `unrelated_value_loss` |
| Art. 16 | After a timely quality objection, the seller's failure to repair as requested or an emergency can justify repairs by the buyer or through a third party. The buyer must claim reasonable costs caused by the repair. In an emergency the seller's response can be unknown, but the timing of the objection still matters. | `repair_costs_iff`, `repair_costs_negated_iff`, `emergency_preserves_objection` |
| Art. 17(1) | Where quality falls short and the buyer seeks a reduction under Article 582, the ground for reduction can stand even if neither party invokes the market-value method. The difference between conforming and delivered values at delivery retains its sign. | `reduction_iff`, `reduction_without_method`, `gap_exact` |
| Art. 17(2) | Paying CNY 100.01 against a reduced price of CNY 100 leaves one fen overpaid. A refund claim is a separate fact. A known zero payment rules out excess even if the amount due is unknown. | `refund_positive`, `refund_one_fen`, `refund_no_excess`, `zero_paid`, `refund_missing`, `refund_amount_missing_iff` |
| Art. 24 | Actual or constructive knowledge of a defect at formation is distinct from actual awareness that it would substantially impair basic utility. Where that impairment would occur, proven ignorance of the consequence defeats this bar. Uncertain awareness remains unresolved. | `warranty_bar_iff`, `warranty_bar_negated_iff`, `unknown_effect` |
| Source references | Check both paragraphs on price reduction and the reference to Article 582 against adjacent provisions. | `provision_locations` |

Article 16 covers objections within the applicable period. The choice of inspection, warranty or reasonable period and exceptions to notice limits are assessed separately. Under Article 17, the contractual or statutory basis for choosing reduction, delivery-date values and the resulting price require external findings. A negative gap does not itself require an additional payment. Whether Article 24 applies to a given remedy, whether remedies can be combined and the final award remain questions for the case.
