---

## Electric Power Law · Tariffs, billing and administrative liability

[PRC Electric Power Law, National Energy Administration](https://www.nea.gov.cn/2021-01/01/c_136723002.htm), third amendment effective 2018-12-29, `cn_05_025`.
New module `CnLaw.Semantics.Economic.ElectricPower.Billing`, theorem namespace `CnLaw.Semantics.ElectricPower.Billing`. Facts may be established, negated or undetermined.

| Article | Test | Theorems |
| --- | --- | --- |
| 33(1) | When a supplier bills a user, a known departure from either the approved tariff or the meter record establishes a breach. | `misbilling_iff` |
| 43 | Distinguish an entity setting tariffs beyond its powers from a supplier making unauthorized changes. | `pricing_iff` |
| 44(1), (3) | Check whether a surcharge complies with a special provision of law or administrative regulation. Unverified exceptions remain unresolved. Check supplier collection on behalf of others separately. | `charges_iff`, `exception_pending` |
| 66 | Misbilling, excess of tariff authority or unlawful surcharges trigger a warning and a return order. Serious cases also entail disciplinary action against responsible supervisors and directly responsible personnel. | `trigger_iff`, `measures_iff` |
| 66 | With the other two grounds excluded, the exception controls the surcharge outcome. Unauthorized changes or third-party collection alone do not establish a listed act. | `surcharge_path`, `separate_prohibitions` |
| 66 | An additional fine is optional. An unlawful collection of 0 fen leaves no positive fine available. For 1 fen, 5 fen is within the cap and 6 exceeds it. | `fineFits_iff`, `fine_edges` |
| 62(2), backfill | [#1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771) checked the mandatory fine for officially phased-out equipment and technology in power construction. Range 1 to 5,000,000 fen, with 0 an omission. | `CnLaw.Semantics.FixedFine.ElectricityEquipment.admissible_iff`, `edges1` |

Article 44(2) points to separate measures for locally financed projects. Articles 17 and 84 of the [Electricity Supply Business Rules](https://zfxxgk.ndrc.gov.cn/web/iteminfo.jsp?id=20347), effective 2024-06-01, provide context on non-grid suppliers and metering. The model derives no surcharge exception from departmental rules. Legal review should address overlap with listed acts and calculation of unlawful collections. No legislative defect is claimed.
