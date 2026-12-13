---

## Cryptography Law · Optional additional fines based on unlawful gains

[Cryptography Law of the PRC](https://www.oscca.gov.cn/sca/xxgk/2023-06/04/content_1057225.shtml) (adopted in 2019, effective 2020-01-01 under Art. 44). Module `CnLaw.Semantics.Administrative.Cryptography.AdditionalFines`. Theorems under `CnLaw.Semantics.Cryptography.AdditionalFines`.

| Articles | Facts to establish for the same conduct | Characterization and test cases |
| --- | --- | --- |
| 35 → 25(2)–(3) | A commercial cryptography testing or certification body conducts those activities in breach of qualification, conduct or confidentiality requirements. Either paragraph suffices under this reading. | `art35_iff`, `agency_cases` |
| 36 → 26(1)–(2) | Establish mandatory coverage separately. A product is sold or supplied, or a service supplied, with the applicable testing and certification (certification for services) missing or failed. | `art36_iff`, `supply_cases` |
| 39 → 29 | Electronic certification services for e-government using commercial cryptography without recognition. Unknown recognition status remains unresolved. | `art39_iff`, `recognition_cases` |

The check covers only the additional fine under each article. Amounts use integer fen. Zero means confirmed absence of gains. Missing gain evidence prevents approval of a proposed amount (`missing_gain`). Where the provision applies, omitting the fine is permitted (`omission`), whereas a proposed zero fine fails. For an imposed fine, `amount_iff` and `endpoints` establish inclusive endpoints and rejection one fen beyond either end. Warnings, confiscation, revocation, enforcement authority and case-specific relief require separate review.

### Screening leads for legal review

| Screening ID | Articles | Threshold (CNY) | Fine range from one fen below to exactly at threshold (CNY) |
| --- | --- | ---: | --- |
| `5ed3161833a9` | 35, 39 | 300,000 | [100,000, 300,000] → [300,000, 900,000] |
| `a23b9f128b45` | 36 | 100,000 | [30,000, 100,000] → [100,000, 300,000] |

`positive_jumps` and `crossing` establish increases of CNY 200,000 and 70,000 in the minimum positive fine. The two adjacent ranges intersect only at the threshold amount. One fen further, that amount falls below one times the gains. Neither a mandatory fine nor an inevitable increase in actual burden follows. Review the policy rationale and whether either referenced paragraph independently triggers Art. 35. [Commercial Cryptography Regulations](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_10e1c1e13f6d49bda70487902a92112d.html) (effective 2023-07-01), Arts. 50–53, were consulted for amounts. Specific testing and certification violations and enforcement roles require separate review.

Art. 37(1) is credited to [PR #1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771). Where a critical information infrastructure operator breaches use or assessment requirements and refuses correction or causes the specified consequences, its fine range and that of the directly responsible supervisor overlap only at CNY 100,000. The unchanged module `CnLaw.Semantics.Administrative.FixedFines.Administrative` supplies `admissible_iff`, `edges1`, `edges2` and `common_positive_iff` under `CnLaw.Semantics.FixedFine.CommercialCrypto`.
