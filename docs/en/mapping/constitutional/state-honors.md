---

## Lifetime enjoyment and revocation of state medals and state honorary titles

The [PRC Law on State Medals and State Honorary Titles](https://hrss.qingdao.gov.cn/zcfg_47/flfggz_47/202206/t20220613_6133385.shtml) (`cn_02_041`) was adopted and promulgated on 27 December 2015. Under Article 21 it took effect on 1 January 2016.
Module `CnLaw.Semantics.Constitutional.StateHonors.Revocation`, namespace `CnLaw.Semantics.StateHonors`.

Both checks concern the same honor held by a living recipient. Each input uses `Organization.FactStatus` to distinguish unresolved facts from those ruled out.

| Provision | Question tested | Theorems |
| --- | --- | --- |
| Article 18 | The substantive grounds for the NPC Standing Committee to decide on and announce revocation require either a criminal sentence lawfully imposed or other serious misconduct such as violations of law or discipline. In either case, continued enjoyment must also seriously harm the reputation of the country's highest honors. | `grounds_iff`, `grounds_negated_iff`, `harm_pending` |
| Article 13 | The exception to lifetime enjoyment applies upon lawful revocation. If revocation remains unresolved, so does continued enjoyment. | `enjoyment_cases`, `grounds_do_not_end_enjoyment` |

**Boundary checks**. A criminal sentence with serious reputational harm ruled out fails the test. Without a sentence, other qualifying conduct and serious harm suffice. With a sentence and serious harm established, unresolved other conduct does not affect the result. If revocation has yet to occur, the recipient still enjoys the honor.

The conduct, prospective harm and legal status of revocation require external assessment. The model leaves the effective timing of the decision or announcement and custody after death outside its scope.
