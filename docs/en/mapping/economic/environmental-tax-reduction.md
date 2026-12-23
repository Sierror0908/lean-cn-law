## How can equal monthly means produce different environmental tax relief?

[Environmental Protection Tax Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5193032/content.html), Article 13 (second amendment on 2025-10-28, `cn_05_049`).

Module and namespace `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxReduction`.

Suppose the applicable limit is 100. Two valid agency readings of 100 and 1 average 50.5. Neither exceeds the limit. If the remaining conditions are satisfied, the collection percentage is 75. Readings of 101 and 0 give the same mean, yet the first exceeds the limit and rules out this relief. Truncating 50.5 to 50 or treating equality with the limit as excess would change the result.

### Separate averages and a check across discharges

Articles 8, 10 and 11 of the [Implementing Regulations](https://www.mee.gov.cn/ywgz/fgbz/xzfg/202303/t20230316_1019789.shtml) (State Council Order 693, effective 2018-01-01) govern outlet identification and monitoring. Group by taxpayer, month, outlet and pollutant. Where a discharge permit exists, check the outlets against it. Use hourly averages for automatic air monitoring, daily averages for automatic water monitoring and individual readings for agency monitoring. Determine the applicable national and local limits externally for each group. Convert readings and limit to integers on the same scale. A zero limit flags an unavailable comparison.

Part II of [Cai Shui 117 of 2018](https://m.mof.gov.cn/zcfb/201810/t20181030_3057460.htm) (2018-10-25) covers any outlet and air emissions without an outlet. The [Zhejiang tax authority's response](https://zhejiang.chinatax.gov.cn/zxft/home/site/1/104/message.html) cites it for air and water across separate outlets. This model treats a confirmed excess in any relevant group of the same taxpayer and month as a bar to relief. A smaller reduction in another group's monthly mean does not affect the target rate. Under Part III(2), confirmed absence of current-month agency data precludes relief based on agency monitoring. Incomplete records remain subject to verification.

| Provision | Test | Theorems |
|---|---|---|
| Article 13 tiers | Let `n` be the group's sum and `d` the limit times its sample count. For positive denominators compare `2n` with `d` and `10n` with `7d`, testing the greater reduction first. | `rate_iff`, `readings_differ`, `agreed_iff` |
| Article 13 and Regulations Article 10 | One known excess rules out compliance even with incomplete records. Confirmation requires a positive limit, complete nonempty records and no excess. | `within_iff`, `concentrations` |
| Article 13 and Regulations Article 11 | Calculate the target mean separately. Confirmed absence of current-month agency data bars that relief. Other groups enter only the excess check. | `individual_exact`, `other_groups_iff`, `no_pooling` |
| Article 13 and Cai Shui 117 | If the target is already ineligible or another group exceeds its limit, return 100. Applying a reduced rate requires all other groups to have been checked and cleared. | `review_iff` |

### Exact cutoffs

The statute and the pinned full text contain both sentences. The structured extraction `CnLawNational.N.Economic.S049.i_17` contains only the first sentence's 75% tier. The model takes the 50% tier from the second sentence of the full text. The [Liaoning tax authority's response](https://liaoning.chinatax.gov.cn/art/2026/5/22/art_99_166954.html) lists the two tiers and the no-excess rule without separately resolving equality at each reduction threshold. Both readings are unverified `Interpretation.Candidate` values. Assume the remaining conditions are met.

| Mean as a share of limit | Reaching the reduction suffices | Must exceed the reduction | Agreed result |
|---|---|---|---|
| Below 50% | 50 | 50 | 50 |
| Exactly 50% | 50 | 75 | Pending |
| Between 50% and 70% | 75 | 75 | 75 |
| Exactly 70% | 75 | 100 | Pending |
| Above 70% | 100 | 100 | 100 |

Numbers are percentages of the original tax collected. A result of 100 excludes only Article 13 relief. `none` leaves the result unresolved. The taxpayer, taxable air or water pollutant and monitoring method must already be established. Check Article 12 exemptions, Article 27 pilots, ranking of taxable items, monitoring validity, amounts and rounding separately.
