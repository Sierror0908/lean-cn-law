## Who faces the consumer's claim in livestream sales and online catering?

Module `CnLaw.Semantics.CivilCommercial.ConsumerProtection.OnlinePlatformLiability`, namespace `CnLaw.Semantics.OnlinePlatformLiability`.

Articles 15–19 of the [Supreme People's Court provisions on online consumer disputes (I)](https://www.court.gov.cn/zixun/xiangqing/348031.html), Judicial Interpretation No. 8 of 2022, adopted on 15 February 2022 and effective from 15 March 2022. See [livestream disclosures](livestream-disclosure.md) for Articles 12–14 on identification, direct sales and recourse.

For the same purchase, distinguish the marketing platform, channel operator and supplier before assessing conduct and causation. Articles 15–18 require a consumer claim for joint and several liability against the relevant pair. Article 19 addresses a particular defence.

| Article | Fact that changes the result | Proofs |
| --- | --- | --- |
| 15 | The channel legally requires a food business permit. The platform breached its duty to review qualifications and thereby caused harm. A missing permit alone does not establish a failure to review. | `food_review_iff`, `food_review_negated_iff` |
| 16 | Within a single record, the platform knew or should have known of unsafe goods or another infringement and failed to take necessary measures. Knowledge of one incident that was addressed cannot be combined with inaction on a second incident of which the platform neither knew nor should have known. The claim concerns the platform and channel operator. | `platform_iff`, `platform_negated_iff`, `common_witness`, `no_borrowed_knowledge` |
| 17 | The channel operator knew or should have known of the supplier's conduct, continued promotion and thereby caused harm. Unresolved causation for that promotion does not change the separate Article 16 test. | `promotion_iff`, `promotion_negated_iff`, `promotion_causation_separate` |
| 18 | For real-name registration, permit review, reporting, suspension and other applicable duties, check applicability, performance and harm from each omission separately. Reporting cannot discharge a duty to suspend. One harmful breach can support the claim against the platform and food service provider. | `omission_iff`, `omission_negated_iff`, `catering_iff`, `catering_negated_iff`, `reporting_does_not_replace_stopping` |
| 19 | Where the food caused harm and the consumer claims against the food service provider as operator, outsourcing preparation cannot serve as a defence even if the platform breached no duty under Article 18. | `defence_rejected_iff`, `defence_not_rejected_here_iff`, `catering_independent` |
| Sources | Check the five provision references individually. | `provision_locations` |

Applicability, requirements of the referenced statutes, knowledge, injury and causation require external findings. One negative defeats a conjunction and one positive suffices for a disjunction. Evidence that settles neither outcome leaves the result undetermined. Failure of one ground leaves other claims open. The model does not apportion damages or determine the contractor's liability.
