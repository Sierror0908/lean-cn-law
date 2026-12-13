---

## Institutional fines for vaccine storage and transport violations

[PRC Vaccine Administration Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_dde03480953841a5912c864dc29003d0.html) (adopted 2019-06-29, effective 2019-12-01, `cn_04_069`). Module `CnLaw.Semantics.Administrative.VaccineAdministration.StorageFines`, namespace `CnLaw.Semantics.VaccineAdministration`.

| Provision | Single breach | Refusal to rectify | Serious circumstances | Public theorems |
| --- | --- | --- | --- | --- |
| Art. 85(1) | Cold-chain requirement | CNY 200,000–1,000,000 | 10–30 times the base | `cold_triggers`, `cold_bands`, `both_conditions` |
| Art. 86(1) | Storage or transport breach outside Art. 85 | CNY 100,000–300,000 | 3–10 times the base | `other_triggers`, `other_bands`, `exclusive`, `unknown_cold` |

Drug regulators at or above county level enforce both provisions. Orders to rectify, warnings and confiscation of unlawful proceeds cover four roles. The fine clauses list vaccination units, vaccine marketing authorization holders and vaccine distributors. Disease control institutions acting solely in that capacity remain subject to the basic measures (`disease_control`). Roles are assessed separately. Liability for multiple roles remains open.

Check each fine trigger independently. Use an inclusive range only when its trigger is established. Unknown value leaves the trigger intact and the multiplier range unavailable (`missing_value`). Unresolved cold-chain status cannot establish Art. 86. In a synthetic example, a distributor commits a serious cold-chain violation and refuses to rectify it. Both triggers hold. Selection for the same act awaits legal review. The model neither adds the fines nor assigns priority.

The base is the greater of the value of the unlawfully stored or transported vaccines and CNY 100,000. At 0, 1, 9,999,999 or 10,000,000 fen, the serious minimum equals the refusal maximum. At 10,000,001 fen, the serious ranges are 100,000,010–300,000,030 and 30,000,003–100,000,010 fen respectively. The ranges never reverse. Other measures, second paragraphs and Art. 73 reporting duties are outside scope. Independent Norm comparison is pending.
