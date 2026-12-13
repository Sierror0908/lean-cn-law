---

## Tobacco Monopoly Law | Mailing, carrying between localities and personal entry

[PRC Tobacco Monopoly Law](https://www.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_e3403edbcb0d4b469b4d430191d10030.html) (cn_05_010, third amendment of 2015-04-24) and [Implementing Regulations](https://xzfg.moj.gov.cn/mobile/law/detail?LawID=1679) (fourth revision of 2023-07-20, Ministry of Justice LawID 1679). The [quantity model](../../../../CnLaw/Semantics/Economic/TobaccoMonopoly/QuantityLimits.lean) uses namespace `CnLaw.Semantics.TobaccoMonopoly`.

| Provision | Question tested | Theorems |
|---|---|---|
| Art. 2(1)–(2) | Of nine monopoly goods, cigarettes, cigars, cut tobacco and redried leaf are the four listed tobacco products. | `product_iff` |
| Art. 22 | Mailing and carrying between localities each use their own limit. Leaf or products must strictly exceed it. | `excess_iff`, `breach22_iff` |
| Art. 23 | Personal carriage into China covers products only and uses a separate entry limit. | `breach23_iff` |
| Art. 29(3) | Referral to paragraph 1 requires carriage between localities, excess and a large quantity. Once excess is established, uncertainty about the last condition leaves referral unresolved. | `refer29_iff`, `carry_large_decides` |
| Regulations Art. 52(4) | Both modes are listed. Reading the excess as at least one full limit gives referral to item (1) upon strict excess and a total of at least twice the limit. | `refer52_iff`, `below_double`, `mail_split` |
| Evidence and endpoints | Missing limits remain unresolved. For a synthetic limit of 10, mailed leaf at 9 or 10 stays within it, 11 exceeds it, 19 misses the regulatory threshold and 20 and 21 meet it. At zero limit, 0 and 1 test arithmetic only. | `missing_limit`, `boundaries` |

Classification, conduct, applicable limits and quantities in common units require external verification. Comparison across instruments assumes the same verified limit. Entry and carriage between localities can be assessed separately. The model does not decide customs consequences, penalty amounts or analogous application to novel products.

### Questions for legal review

[Earlier screening](../../../../reports/national_300_semantic_audit/all_screened.jsonl) records `d14ffa0245a4` and `1b4acd17759e` discuss mailing penalties. For any positive limit, mailed leaf at exactly twice that limit triggers the regulatory referral but falls outside Art. 29(3). Silence in that paragraph cannot establish a general absence of penalties. Art. 38 cited in the latter record concerns inspection and obstruction. Review the authority for including mail, the multiplier and its relation to a large quantity. The proof establishes different scopes of referral and leaves defect classification open.

### Existing evidence for Art. 41(1)

[PR #1517](https://github.com/lean-cn-law/lean-cn-law/pull/1517) supplied the unchanged [national sweep proofs](../../../../CnLaw/Findings/NationalZ3Discoveries.lean). `reconsideration_15day_clashes_with_art20` compares reconsideration deadlines for identical day counts from day 16 through 60 (existing record `3d4b281cbd25`). `reconsideration_patched_consistent` tests a hypothetical alignment to 60 days only. Starting events, temporal applicability and individual remedies remain outside this comparison.
