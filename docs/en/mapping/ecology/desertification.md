---

## Desertification prevention and control · Treatment plans, inspection and additional fines

[PRC Law on Prevention and Control of Desertification](https://www.mee.gov.cn/ywgz/fgbz/fl/201811/t20181114_673626.shtml) (effective 2002-01-01, amended version effective 2018-10-26, `cn_07_012`).
Module `CnLaw.Semantics.Ecology.Desertification.Treatment`, namespace `CnLaw.Semantics.Desertification`.

| Provision | Rule and scope of proof | Public theorems |
|---|---|---|
| Art. 28(1) | An entity or individual conducting treatment for profit departs from the plan. This establishes the first ground. | `planBreach_iff` |
| Art. 29 | Completion triggers the duty to apply for inspection. On a pass the receiving department must issue a certificate. On failure the operator must continue treatment. Pending inspection and unknown status are distinct. | `duties_spec` |
| Art. 41 | Either the first ground or failure to continue as required after a failed inspection suffices. The local government department at or above county level responsible for receiving for-profit treatment applications orders cessation and correction within a time limit. | `violation_iff`, `order_iff` |
| Art. 41 | An optional additional fine ranges from one to three times treatment costs, inclusive. An unknown cost cannot establish compliance with the range. | `fine_iff`, `unverified_cost`, `fine_boundaries`, `zero_cost` |

**Synthetic comparison** A for-profit operator follows the plan but fails inspection. Continuing as required leaves both grounds unmet. Failure to continue as required establishes the second ground. Unknown compliance leaves the result undetermined. At a cost of 1 fen, 1, 2 and 3 fen fall inside the range, while 0 and 4 fall outside. At 0 cost only 0 satisfies the arithmetic. This does not establish authority to impose a zero fine.

**Pending review** The second ground follows the wording of Article 29 without importing a profit requirement from the description of the receiving authority. Its reach, cost assessment and discretion require review.
For Article 46 see national scan `e1244cc168b9` (the [PR #380 snapshot](https://github.com/lean-cn-law/lean-cn-law/pull/380) already contained `CnLaw.Generated.NationalAudit310.all_repealed_citations_verified`). That batch proof checks the repeal date of the target statute and is excluded from this registration.
