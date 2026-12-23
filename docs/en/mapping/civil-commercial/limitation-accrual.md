## Limitation periods for performance without a fixed term, avoidance, unjust enrichment and management without mandate

Module `CnLaw.Semantics.CivilCommercial.GeneralProvisions.LimitationAccrual`, namespace `CnLaw.Semantics.LimitationAccrual`.

Articles 4–7 of the [Supreme People’s Court provisions on limitation periods in civil cases](https://www.court.gov.cn/zixun/xiangqing/282621.html), revised on 23 December 2020 with effect from 1 January 2021. Each date identifies the triggering event. Temporal applicability is assessed separately.

| Provision | Scope and boundary | Theorems |
| --- | --- | --- |
| Dates | A missing or invalid Gregorian date cannot supply a starting point. | `checked_iff`, `checked_none` |
| 4 | Where no term was agreed, first ask whether one can be determined by law. Missing evidence of an ascertainable due date leaves the result open. If no term can be determined, express refusal on the first demand selects the refusal date. Otherwise use the end of the grace period. Uncertainty about refusal does not select the latter. | `performance_iff`, `performance_none`, `no_fallback` |
| 5(1) | A right holder seeking avoidance is subject to a period of extinction. That period applies whether or not the other party raises a limitation defence. If raised, the court must reject the defence. | `avoidance_components`, `raised_defence`, `no_defence` |
| 5(2) | Restitution and damages after avoidance both use the date of avoidance. Filing the request alone does not supply that date. | `after_avoidance_iff`, `after_avoidance_none` |
| Arts. 6–7 knowledge | For each fact use the earlier valid date of actual or constructive knowledge. If an earlier date remains possible, actual knowledge alone cannot settle the start. | `first_unresolved`, `first_single`, `first_pair`, `actual_alone_insufficient` |
| 6, 7 | Restitution for unjust enrichment requires awareness of the enrichment and the other party. The manager needs both the end of management and awareness of the principal. The principal claiming damages for improper management needs awareness of the manager and the harm. Each pair uses the later date, including ties. | `joint_none`, `joint_exact`, `joint_later`, `joint_models` |
| Arts. 6–7 dates | The principal has both findings on 29 February 2024. The manager already knows the principal but finishes on 1 March. The starts differ by a day. In 2023, 29 February is invalid. | `different_starts` |
| Sources | Check the two paragraphs each of Articles 5 and 7 and the other references. | `provision_locations` |

Awareness means the earliest established date of actual or constructive knowledge. An actual date alone cannot settle an unresolved earlier constructive date. The manager’s claims cover necessary expenses and damages only. First-day counting, expiry, suspension and interruption are separate questions.
