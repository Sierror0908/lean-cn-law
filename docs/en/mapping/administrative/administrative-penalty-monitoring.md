## Electronic monitoring under Article 41 of the Administrative Penalty Law

`CnLaw/Semantics/Administrative/AdministrativePenalty/AdministrativePenaltyMonitoring.lean` covers all three paragraphs of Article 41 of the [Administrative Penalty Law of the PRC, revised on 22 January 2021 and effective from 15 July 2021](https://www.miit.gov.cn/zwgk/zcwj/flfg/art/2022/art_76d37c09bd594d67b80ec2aa6fababcc.html). It covers administrative authorities using electronic monitoring equipment to collect and preserve facts of violations. For one device and one party, `check` reports the three results separately.

| Paragraph | Test | Theorems |
|---|---|---|
| 1 | At least one provision authorizing this use must be a law or an administrative regulation. An empty list or departmental rules alone fail. The device must undergo legal and technical review, meet standards, be reasonably placed and clearly marked, and have its location publicly announced. | `device_iff` |
| 2 | Each record is unreviewed, reviewed and deficient, or reviewed and truthful, clear, complete and accurate. Only the last group passes. Inserting a record from either excluded group anywhere preserves the contents, order and multiplicity of the retained list. | `unreviewed_iff`, `deficient_iff`, `passing_iff`, `excluded_insert` |
| 3 | Promptly notify the party of the facts of the violation. Use digital or other measures to facilitate queries, statements and defenses. Neither the right to make statements nor the right to present a defense may be restricted directly or indirectly. | `safeguards_iff`, `three_records` |

Actual authorization, reasonable placement, quality and timeliness are external assessments. Review is assumed to reflect the four quality facts faithfully. Article 41 states no review exemption. The model draws no automatic exclusion under paragraph 2 from a defect under paragraph 1 or 3 alone. Verification and illegal collection under Article 46 and the ultimate validity of a penalty remain outside scope.
