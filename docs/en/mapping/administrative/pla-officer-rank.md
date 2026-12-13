---

## Regulations on the Military Ranks of Officers of the Chinese People's Liberation Army, Articles 27–28

The [Ministry of Justice text](https://xzfy.moj.gov.cn/c/2021-01-06/487602.shtml) was adopted on 1 July 1988 and amended on 12 May 1994, the catalogue version date for `cn_04_012`.
The [NPC list of laws in force](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=10) lists this edition.
The [NPC Standing Committee decision on temporary adjustments](https://www.hengqin.gov.cn/lab/flfg/fl/content/post_3523309.html) took effect on 1 January 2017. Application during reform requires separate review of the Central Military Commission's measures and pilot scope. This model checks the statutory text only.

Module `CnLaw.Semantics.Administrative.PlaOfficerRank.RankLoss`, namespace `CnLaw.Semantics.PlaOfficerRank`.
`FactStatus` distinguishes established, negated and undetermined facts about the same person and relevant event.

| Provision | Rule and public theorems | Effect |
|---|---|---|
| Art. 27(1)–(2) | `cancellationRule`, `cancellation_iff` | Removal from office together with loss of officer status triggers cancellation under the authority for initial conferral of that rank. Expulsion from military service triggers cancellation under the authority for expulsion. |
| Art. 27(1)–(2) | `both_bases_iff`, `cancellation_cases` | Removal alone is insufficient. Unverified loss of status can leave the first ground unresolved. Expulsion alone suffices for the second. All three facts establish both grounds. |
| Art. 28(1)–(2) | `courtRule`, `deprivation_iff`, `deprivation_negated_iff`, `retirement_preserves` | An officer's crime and a lawful sentence imposing deprivation of political rights or at least three years of fixed-term imprisonment trigger judicial deprivation of rank. A negative finding requires ruling out the crime or both penalty conditions. The entire test carries over to retired officers. The crime field alone in extracted item i_56 is insufficient. |
| Art. 28(1)–(2) | `unknown_term`, `court_cases` | Given an officer's crime without deprivation of political rights, 35 months falls short and 36 or 37 qualifies. Deprivation of political rights suffices even with an unknown term. An unknown officer identity still prevents an affirmative finding. |
| Art. 28(3) | `referralRule`, `referral_iff`, `court_cases` | Referral to Article 16 requires actual deprivation for crime, completion of the sentence and a need both for military service and for conferral of officer rank. No referral before completion. With all else established, unknown actual deprivation leaves referral unresolved. |

Synthetic cases compare whole months imposed, independent of time served. `absent` means no fixed-term imprisonment and `unknown` denotes missing evidence. The model neither validates sentences nor infers political-rights penalties from other sentences. It excludes reserve ranks and does not infer automatic restoration or identify the approving official under Article 16.

Legal review remains open on coordination of concurrent approval grounds and the sequence of cancellation and judicial deprivation. The model assumes no priority, distinct authorities or double approval. Overlap alone does not establish a conflict.
