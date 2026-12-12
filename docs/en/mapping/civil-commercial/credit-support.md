## Four routes for credit support undertakings

Article 36 of the [SPC security interpretation](https://www.court.gov.cn/zixun/xiangqing/282721.html) (Fa Shi [2020] No. 28) and Articles 552 and 686 of the [Civil Code](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html) (adopted 28 May 2020) took effect on 1 January 2021. See `corpus/civil_code_security_interp.md` and `corpus/civil_code_contracts.md`.

`CnLaw.Semantics.CreditSupport` covers one undertaking in a third party’s credit support letter to a creditor, such as shortfall coverage or liquidity support. The inputs record which readings survive interpretation. Both may remain only if the choice is confined to suretyship and accession and cannot be resolved. Excluding both requires an affirmative finding. Incomplete evidence, compound promises, validity and corporate authority (Article 12 of the interpretation) require separate review. `unique_route` proves exactly one paragraph matches. Under `title_independent`, renaming the letter leaves the route unchanged for fixed findings.

| Article 36 | Interpreted intent | Treatment and proof |
|---|---|---|
| Para. 1 | Clear intent to provide security | Apply surety rules on a creditor’s claim for surety liability (`suretyClaim_iff`) |
| Para. 2 | Clear intent to join or share the debt | Debt accession. For a direct declaration under Article 552, the claim requires no express refusal within a reasonable time and stays within the undertaking. A pending response yields no positive finding (`jointDebtClaim_iff`) |
| Para. 3 | Only these two readings remain unresolved | Treat as suretyship and exclude direct accession from this promise (`ambiguity`) |
| Para. 4 | Neither applies | Reject surety or joint and several liability claims while preserving claims for performance or corresponding civil liability (`residual_iff`, `residual_claims`) |

For paragraphs 1 and 3, assess the terms on form separately under Article 25 of the interpretation before applying `SuretyshipContract.resolveGuaranteeMode`. The model decides neither ultimate payment nor accession by agreement with the debtor followed by notice to the creditor.
