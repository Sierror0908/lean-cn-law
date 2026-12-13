## Must a school hoist the national flag when a major holiday falls on a rest day?

The [National Flag Law of the People's Republic of China](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_5e1206b52a484dfdba6ea8b76d75a7f0.html) was amended for the second time on 2020-10-17. The [amending decision](https://www.court.gov.cn/xinshidai/xiangqing/263741.html) took effect on 2021-01-01. The [Lean model](../../../../CnLaw/Semantics/Constitutional/NationalFlag/School.lean) uses namespace `CnLaw.Semantics.NationalFlag`. Unverified facts remain undetermined. Absence of a duty under one provision implies no prohibition.

| Provision | Test and limits | Public theorems |
|---|---|---|
| Art. 6(2), first sentence | A school has a routine daily duty outside winter vacation, summer vacation and rest days. Any one exception defeats this ground. Kindergarten application by reference is outside scope. | `daily_iff` |
| Art. 7(1) | Major holidays and anniversaries extend beyond the five named dates. The first group, including state organs, requires no separate finding of capacity. The second, including enterprises and public institutions, requires suitable conditions. Memberships are independent inputs. | `festive_iff` |
| Art. 13(2) | Combine the two grounds. Severe weather permits omission where a duty applies. If the duty is established but weather is unknown, both the remaining duty and permission to omit on weather grounds are undetermined. | `weather_cases`, `rest_and_festival` |
| Art. 14(4) | For a completed school week outside vacation, 0 ceremonies means a shortfall, 1 suffices for this test and a missing count leaves it undetermined. During vacation 0 triggers no shortfall. The model leaves the propriety of extra ceremonies open. | `weekly_iff`, `missing_count` |

Suppose National Day falls on a school rest day. The school belongs only to the second group, conditions permit hoisting and the weather is normal. Article 6 supplies no routine duty, but Article 7 requires hoisting. Change only capacity to absent and neither ground applies. Change only the weather to severe and omission is permitted. A daily exception alone does not settle the weekly ceremony count.

Reviewers should check institutional status, suitable conditions, severe weather and weeks straddling vacations. The model leaves timing, ceremony quality and liability open. No legislative defect is claimed.
