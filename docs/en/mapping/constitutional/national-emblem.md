---

## National Emblem Law | Manufacture, sizes and bars to display

The [National Emblem Law of the PRC](https://wb.flk.npc.gov.cn/flfg/PDF/c42d9adfc948404c993f5587a800b67a.pdf) (`cn_02_021`) was amended for the second time on 2020-10-17. The [amending decision](https://www.court.gov.cn/xinshidai/xiangqing/263741.html) took effect on 2021-01-01. The module quotes the Chinese text and uses the amendment date for the edition.

Module `CnLaw.Semantics.Constitutional.NationalEmblem.Display`, namespace `CnLaw.Semantics.NationalEmblem`.

| Provision | Question tested | Rules and theorems |
|---|---|---|
| Art. 14 | Damage, soiling or failure to meet specifications independently bars display. Exclusion requires ruling out all three | `prohibited`, `prohibited_iff`, `excluded_iff` |
| Art. 16 para. 1 | For every size, check state designation and actual centralized manufacture by that same enterprise | `production`, `production_iff` |
| Art. 16 para. 1 items 1–3 | The three standard diameters are 100, 80 and 60 cm. Compare positive rational measurements by cross multiplication | `standard`, `standard_iff`, `unclassified_iff`, `diameter_examples` |
| Art. 16 para. 2 | A confirmed need for a nonstandard size triggers four cumulative requirements. Scale appropriately in proportion to a standard size and suit the purpose, building and surroundings | `specialDuty`, `specialFailure`, `duty_iff`, `failure_iff`, `missing_size`, `special_examples` |
| Arts. 14 and 16 | Damage can bar display even when scaling and suitability requirements are met | `display_examples` |

### Synthetic controls and review limits

- Of nominal diameters 79.9, 80 and 80.1 cm, only 80 is standard. 800/10 equals 80. A missing record, zero diameter or zero denominator leaves classification open.
- At 90 cm with confirmed need and the other three requirements met, changing environmental suitability from confirmed to denied establishes failure under paragraph 2. Missing evidence on suitability leaves failure open. Denied need removes the trigger. With need unknown and unsuitable surroundings, failure remains open.
- At the same 90 cm with all four requirements met and no damage or soiling, missing specification evidence leaves the bar unresolved. Confirmed conformity excludes the Art. 14 grounds. Changing only damage to present bars display. Exclusion confers no permission.
- On 2026-12-13 we checked the listing for [GB 15093-2025, National emblem](https://openstd.samr.gov.cn/bzgk/std/newGbInfo?hcno=997D1DA5948EAAFDFA486CB9904BC8BF). The model compares nominal dimensions only. Tolerances, conformity and need require separate findings. A nonstandard diameter alone cannot establish nonconformity.

### Extraction discrepancy awaiting review

`CnLawNational.N.Constitutional.S021.i_25` quotes “应当” (shall) but records `.permission` and “可以” (may) in the action. The module models a conditional duty. Review the modality and action, and check quotation coverage for the three items absent from the quotation in `i_24`. Independent NormVerify comparison is pending. No legislative defect is claimed.
