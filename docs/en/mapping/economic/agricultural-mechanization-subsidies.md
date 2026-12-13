---

## Agricultural mechanization: purchase subsidies, fuel subsidies and misuse of funds

[PRC Law on Promotion of Agricultural Mechanization](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_9871703936d2418bb4a931fd52d463b6.html) (originally effective 2004-11-01, using the amendment effective 2018-10-26, `cn_05_036`).
Module and namespace: `CnLaw.Semantics.Economic.AgriculturalMechanization.Subsidies`. The three bindings record quotations, readings and external facts.

| Provision | Scope | Public theorems |
| --- | --- | --- |
| Art. 27 | A farmer or agricultural production and business organization buys advanced, suitable machinery whose promotion the state supports. Only the interest subsidy route additionally checks for a financial institution's loan for that purchase. | `purchase_routes_iff`, `loan_only_affects_interest` |
| Art. 28(2) | Where fuel support has been arranged, either recipient class must directly perform agricultural machinery operations. The fuel must serve agricultural production using that machinery. | `fuel_recipient_iff`, `purchase_does_not_settle_fuel` |
| Art. 34 | A breach of the corresponding purchase or fuel provision and withholding or diversion of the same funds. Tax relief alone or improper payment alone is insufficient. | `misuse_iff`, `violation_without_act` |
| Art. 34 | The superior competent authority orders return within a time limit. Confiscation of unlawful gains is separate. Both amounts use verified integer fen and are withheld from output until the trigger is established. | `recovery_iff`, `zero_gains_preserves_principal`, `recovery_none_iff`, `one_fen_boundary` |
| Art. 34 | The superior competent authority, supervisory organ or employing unit disciplines directly responsible supervisors and other directly responsible personnel. Criminal referral under the provision separately depends on an offense being established. | `personal_iff` |

**Synthetic checks.** An organization may satisfy both purchase routes yet fail the fuel test if it does not operate directly. Unverified direct operation leaves that test open. If the same 1 fen of fuel support in breach of Art. 28 is both withheld and diverted with 0 fen in gains, return is 1 fen and confiscation is 0 fen. If withholding is ruled out and diversion is unresolved, the trigger remains unresolved and no amounts are returned. Pass the result of `misuse` to `recovery` and `personal`. Never encode unknown amounts as zero.

**For review.** Check the scope of machinery in the first sentence of Art. 27 for interest subsidies and the treatment of outsourced operations under implementing measures. The model does not determine actual payment, concurrent use of routes, a specific deadline or guilt. No statutory defect is claimed.
