---

## Burdens of proof for trade secret status and infringement (`CnLaw/Semantics/CivilCommercial/IntellectualProperty/TradeSecretBurdens.lean`)

[PRC Anti-Unfair Competition Law](https://www.cnipa.gov.cn/art/2026/5/20/art_104_206437.html), Arts. 39 and 41 (revised 27 June 2025, effective 15 October 2025). National corpus references: `Economic.S016`, `s_39`, `i_67`, `i_68`. The model covers civil trade secret infringement proceedings governed by this version. Evidence inputs record whether the right holder meets each evidentiary threshold. Failure to meet one leaves the underlying fact open.

`allocate` uses `RulePair`. The left burden requires the alleged infringer to prove that the claimed information does not qualify as a statutory trade secret. The right burden requires proof that the alleged infringer committed no infringing act. Both require preliminary evidence reasonably indicating infringement.

| Provision | Test and boundary | Theorems |
|---|---|---|
| Art. 39(1)–(2) | Neither burden arises outside scope or without the common showing. Given both prerequisites, preliminary proof of measures taken to protect the claimed secret controls the left burden. Paragraph 2 evidence controls the right. The model characterizes all four combinations in both directions. | `outside_or_missing_showing`, `allocation_iff` |
| Art. 39(2)(i)–(iii) | A channel or opportunity to obtain the secret must be coupled with substantial identity of the information used. Independent alternatives include disclosure or use by the alleged infringer, risk of either, or other evidence indicating infringement by that party. | `access_test`, `alternative_suffices` |
| Both paragraphs | The common showing and proof of protective measures alone trigger only the left burden. Adding opportunity and substantial identity of the information used triggers both. The common showing plus only evidence of risk of use triggers the right burden alone. | `supplement_opportunity`, `independent` |

Courts assess the evidence. Arts. 5, 6, 12 and 13 of the [SPC provisions on civil trade secret cases](https://www.court.gov.cn/zixun/xiangqing/254751.html) address protective measures, access by current or former employees and substantial identity, using earlier statutory numbering. Art. 14 addresses independent development and reverse engineering on the merits, including the restriction after improper acquisition. The model leaves Art. 10 status and infringement undecided and makes no defect finding.
