## Designation review, passenger transport duties and limits on measures

The [Counterterrorism Law of the People's Republic of China](https://gzca.miit.gov.cn/zwgk/wlxxaq/zcfg/art/2022/art_a44502d34da84e4c8a635f90b096a062.html) (`cn_04_060`) took effect on 2016-01-01. The [amendment](https://renda.bjtzh.gov.cn/renda/zlk/flfg/2026052215393447568/index.shtml) took effect on 2018-04-27. The [NPC list of laws in force](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=14) records that edition. The excerpts match the fixed mirror. Module `CnLaw.Semantics.Administrative.Counterterrorism.Measures`.

| Provision | Test and effect | Proof |
| --- | --- | --- |
| 12 | The national counterterrorism leading body makes the administrative designation. Its office issues the announcement. Both steps require evidence. | `announcement_iff` |
| 15(1) | A designated party contesting the designation may apply. Filing through the office triggers timely review by the national body. Both confirmation and revocation are final. | `petition_steps`, `right_before_filing`, `finality_iff`, `missing_result` |
| 21 | Long-distance passenger service providers must verify customer identity. Either unclear identity or refusal triggers denial of service. Missing evidence alone does not establish unclear identity. | `refusal_iff` |
| 34 | The duty examined here concerns the manager of a designated long-distance bus station and people entering it. | `station_iff` |
| 35 | Public transport operators must meet all staffing, equipment and facility requirements. The test covers only this provision of resources. | `provision_iff` |
| 53(1) | In a police investigation of suspected terrorist activity, approval by the head of a county-level police authority suffices for rank. Lower approval alone fails. At least one listed measure must be chosen according to danger. | `order_iff`, `county_boundary` |
| 53(3) | The inclusive cap admits 0, 2 and 3 whole months. An extra 1 day after 3 months or a term of 4 months exceeds it. Unknown duration stays unresolved. | `within_limit`, `over_limit`, `missing_duration` |
| 53(3), 54 | Release is required promptly once continuation is unnecessary, and also on expiry without a case being opened for investigation. At 3 months the cap can be met while release is due. | `release_iff`, `at_cap_release`, `early_release` |
| 61(2) | Items 3 through 5 require a decision or approval at provincial level or above. Item 6 requires a decision at or above the level of a city divided into districts. Provincial approval alone cannot replace it. Time, geographic scope and public notice are checked separately. | `split_authority`, `provincial_decision`, `unknown_group`, `publicity_iff` |

The model treats eligibility, filing and finality separately. A filing recorded despite confirmed absence of an objection leaves the petition assessment unresolved. A missing outcome leaves finality unresolved. See the [asset freeze model](counterterrorism.md) for Article 15(2).

The inputs identify the relevant actor for each duty. The model draws no exemption from a mismatch. For Article 53, supply verified whole calendar months and whether any days remain. Dates, month-end calculations and actual expiry are external facts. Article 54 supplies no authorization here to continue after filing. Article 61 tests each measure separately and leaves an unknown group unresolved. No penalty or legislative defect is inferred.
