## Injury after unauthorized entry. May the manager obtain relief, and does a statutory cap apply?

A visitor has permission to enter an office. The visitor then enters an area used to store highly hazardous materials and is injured. The manager proves adequate safety measures, but the adequacy of warnings is still under review. Does the office permission cover this entry? If the manager ultimately owes compensation, whose fault matters for a statutory cap?

Module `CnLaw.Semantics.CivilCommercial.Tort.HazardousEntryLimits` · namespace `CnLaw.Semantics.CivilCommercial.Tort.HazardousEntryLimits`.
[Lean model](../../../../CnLaw/Semantics/CivilCommercial/Tort/HazardousEntryLimits.lean) · [Civil Code coverage](../../../../data/semantic_coverage/civil-tort-hazardous-entry-limits.json) · [中文](../../../mapping/civil-commercial/civil-tort-hazardous-entry-limits.md)

The source is Articles 1243 and 1244 in Chapter 8 of the Tort Liability Book of the [Civil Code of the People’s Republic of China](https://www.court.gov.cn/zixun/xiangqing/233181.html), adopted on 28 May 2020 and effective from 1 January 2021. See the [Chinese text](../../../../corpus/civil_code_tort.md#L249-L251).

### Discretionary relief under Article 1243

| Question | Effect | Proofs |
| --- | --- | --- |
| Location, entry and injury | The location must be an area for highly hazardous activities or for storing highly hazardous materials. Either classification suffices. The person must have entered without permission and suffered harm in connection with that entry. Excluding both classifications, entry itself or the associated harm defeats this route. | `relief_iff`, `relief_negated_iff`, `area_boundary` |
| Scope of permission | Check permission for this person, location and occasion. Permission rules out relief under this provision. If all other conditions hold, unresolved permission leaves the result open. | `permission_boundary` |
| Evidence from the manager | The same manager must prove both adequate safety measures and fulfilment of the duty to give sufficient warning. Failure to prove either after review defeats this route even if the other remains open. | `both_proofs` |

Suppose harm from entry into the storage area is established. The office permission expressly excludes this entry and there is no other permission. The storage classification suffices even if the site's use for hazardous activities remains unresolved. With safety measures proved but warnings under review, relief remains open. If adequate warning is also proved, the decision maker may reduce liability or relieve the manager of it. The choice remains discretionary. Failure to meet these conditions alone cannot establish full liability.

### Statutory caps and exceptions under Article 1244

| Question | Effect | Proofs |
| --- | --- | --- |
| Does liability remain? | Assume the manager is also the actor in this case. If liability for highly hazardous activities remains after any relief, check the cap. If liability is fully removed, this calculation does not apply. Availability of relief under Article 1243 alone leaves the outcome under Article 1244 open. | `separate_decisions` |
| Statutory basis and the actor’s fault | A cap applies under this provision only when liability remains, a statute sets a cap for the claim and both intent and gross negligence on the actor’s part are ruled out. Either exception defeats the cap even if the other remains unresolved. | `limit_iff`, `limit_negated_iff`, `fault_exception` |
| Computation for a fixed ceiling | Once applicability and both amounts are established, take the smaller of the amount before this cap and the statutory ceiling for the same claim. The result cannot exceed either input. | `amount_iff`, `amount_bounded`, `one_fen_boundary` |
| Zero and missing values | A known zero for either amount can yield zero. A missing amount, inapplicability or unresolved applicability yields no capped figure. Consult the applicability result separately to distinguish the reasons. | `amount_missing_iff`, `zero_and_unknown` |

Gross negligence by the visitor does not establish gross negligence by the actor. Assume liability and a statutory ceiling are established and intent is ruled out. If the actor’s gross negligence remains unresolved, so does applicability. Proven gross negligence by the actor excludes this cap. Any other basis for compensation requires separate assessment.

Consider a hypothetical ceiling of 100 fen. When it applies, amounts of 99, 100 and 101 fen before the cap give 99, 100 and 100 fen respectively. Article 1244 does not prescribe a uniform monetary amount. The governing statute, coverage, amount after other adjustments and exercise of discretion are external inputs. The calculation covers one fixed ceiling for a single claim. Allocation among claimants, tiered limits and different units of measure fall outside it.
