## Deemed surrender and confession of another offence

In `CnLaw.Semantics.OtherOffenceDisclosure`, `article_live` checks that Article 67(2) and (3) of the [Criminal Law](https://czt.ln.gov.cn/czt/attachDir/2026/05/2026050715041524122.pdf) (2023 revision effective 1 March 2024) are marked in force. `basis` records Articles 2 and 4 of the [Supreme People's Court interpretation on voluntary surrender and meritorious service](https://wb.flk.npc.gov.cn/sfjs/PDF/d8c117cba58444b2b6df1c7aee834017.pdf) (Fa Shi [1998] No. 8, effective 9 May 1998).

The suspect discloses another offence of their own to the judicial authorities while under criminal compulsory measures. The original allegations must be substantiated and independent grounds for surrender, including voluntary presentation, excluded. By `outside_iff`, the result is `none` exactly when a scope condition fails. Defendants, sentenced persons and [special cases involving unsubstantiated leads in public office offences](https://www.court.gov.cn/fabu/xiangqing/379.html) fall outside this inquiry. Within scope, `untruthful_iff` identifies failure to disclose truthfully.

Under [Part III of the 2010 SPC Opinions](https://www.court.gov.cn/fabu/xiangqing/2484.html) (Fa Fa [2010] No. 60), prior knowledge depends on factors including the circulation of a wanted notice, entry in the national fugitive database and actual knowledge. Classification generally follows the offence name. Even with different names, statutory alternatives or offences closely related in law or fact must be treated as offences of the same kind. Supply judicial findings to `assess`. An unresolved question of knowledge cannot establish lack of knowledge.

| Truthfully disclosed offence | Article 67 | Proof |
|---|---|---|
| Previously unknown, different kind | Paragraph 2 deems this surrender even under compulsory measures | `surrender_iff` |
| Already known, either kind | Paragraph 3 permits a lighter punishment and allows mitigation if the disclosure prevented especially serious consequences | `confession_iff` |
| Previously unknown, same kind | Paragraph 3 plus separate Article 4 review for discretionary leniency, generally expected for a more serious same-kind offence | `knowledge_switch` |

By `prevention_changes_iff`, changing that causal finding changes the output exactly on the confession route. The model neither computes nor stacks sentence reductions and leaves the exercise of discretion to the court.
