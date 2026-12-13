---

## Diplomatic posts, ranks and authority to confer ranks abroad

[PRC Law on Diplomatic Personnel Stationed Abroad](https://www.mfa.gov.cn/wjb_673085/zfxxgk_674865/zcfg/fl/201802/t20180214_9276668.shtml), Chapter III, adopted and promulgated on 31 October 2009, effective 1 January 2010. Module `CnLaw.Semantics.Administrative.DiplomaticPersonnel.RankAuthority`, theorem namespace `CnLaw.Semantics.DiplomaticPersonnel`.

Article 11(2)–(3) and Article 12(2)–(3) supply ten diplomatic posts, five consular posts and seven ranks. Look up the basic correspondence first, then use the independently established proposed rank and stage to determine the procedure. Actual rank selection also takes account of civil service grade and diplomatic needs. Missing facts supply no default rank or stage.

| Provision | Executable rule and result | Theorems |
| --- | --- | --- |
| Art. 13, items 1–8 | In `diplomaticRanks`, the ambassador extraordinary and plenipotentiary, representative and deputy representative all correspond to ambassador rank. Only the first has this rank alone. Among diplomatic posts, only first and second secretaries correspond to ranks requiring the mission’s opinion under Art. 17 item 3 while abroad. | `diplomaticAmbassador_iff`, `diplomaticOpinion_iff` |
| Art. 14, items 1–5 | In `consularRanks`, a vice consul corresponds to third secretary and attaché ranks, a consular attaché only to attaché rank. These are the only consular posts whose corresponding ranks the mission directly approves and confers while abroad. | `consularJunior_iff`, `consularMission_iff` |
| Art. 17, items 1–4 | `procedure` distinguishes approval and conferral by the Premier, approval by the foreign ministry or another sending department followed by conferral by the foreign minister, and three further routes through the sending department, that department acting on the mission’s opinion, or the mission itself. Only first through third secretary and attaché ranks change procedure by stage. | `seniorAuthority_iff`, `missionRoles_iff`, `stageChange_iff` |

Synthetic tests show that the sending department handles both second and third secretary ranks at dispatch. While abroad, it acts on the mission’s opinion for the former, while the mission handles the latter. A consul faces different procedures for counsellor and second secretary ranks. A minister-counsellor corresponds to minister rank and excludes counsellor rank from the basic list.

The model leaves appointment authority under Art. 16, promotion eligibility and actual completion outside scope. The practical requirements for relying on the mission’s opinion under Art. 17 item 3 await legal review.
