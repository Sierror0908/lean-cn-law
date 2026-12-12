# From two offenses to the parole bar

[中文](../criminal-recidivism.md) · [Lean rules and proofs](../../CnLaw/Semantics/Criminal/Sentencing/Recidivism.lean)

Consider two ordinary offenses committed intentionally by the same adult. The first sentence imposed was fixed-term imprisonment and the later offense warrants fixed-term imprisonment. Parole supervision ended successfully after two years. A new offense six years after release on parole falls only four years after expiry, so general recidivism applies. Six years after expiry, neither form applies. This clears only the recidivism flag for this pair. Other parole bars still require review.

## Rules and scope

The [General Provisions](../../corpus/criminal_law_general.md) follow the [official Criminal Law](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) as amended on 29 December 2023, effective 1 March 2024. Applicability of this version is assumed. Historical cases require separate review under [Article 3 of the Supreme People's Court interpretation on Amendment VIII](https://www.court.gov.cn/zixun/xiangqing/2595.html).

- Articles 65(1) and 99. Use age in completed years and intent at each offense. Negligence or age below 18 at either offense excludes general recidivism. Both the sentence imposed for the first offense and the sentence warranted for the second must reach fixed-term imprisonment. The five-year limit is inclusive. The model determines status and leaves the degree of heavier punishment open.
- Articles 65(2) and 85–86. The [Supreme People's Procuratorate reply](https://www.spp.gov.cn/zdgz/201812/t20181230_403918.shtml), effective 30 December 2018, starts the period on the day of release upon completion. For a pardon, use time since pardon. Absent grounds for revocation, `fromParole` starts the clock at expiry. Neither route applies while execution remains incomplete without a pardon. Reassess execution after revocation.
- Article 66. Each offense may belong to any of three categories covering crimes endangering national security, terrorist activities and mafia-type organizations. For two intentional adult offenses where the second follows completion of the prior sentence or pardon, `listed_pair` covers every interval and penalty tier, within and across categories. Article 66 does not expressly repeat the age and negligence exceptions in Article 65. When all other conditions hold outside the adult intentional scope, `none` reserves judgment.
- Article 81. `parole` replaces the original flag with the union of both routes. With known time served for an active fixed term within the existing module's bounds or a life sentence, recidivism bars parole even with special approval from the Supreme People's Court. Unresolved status or an undefined underlying result yields `none`. Verify actual sentencing and execution records and their correspondence to the later offense externally.

## Time inputs

With `scale = k`, all intervals share a unit of `1/(k + 1)` year. In `fromParole d t`, supervision lasts `d + 1` units and `t` units have elapsed since release on parole. Given the other requirements, `parole_window` proves the exact general recidivism interval `d + 1 ≤ t ≤ d + 1 + 5 × (k + 1)`. The example uses `k = 0`, `d = 1` and `t = 6` or `8`. Use legally established start and end dates without truncating fractions or assuming the fifth anniversary is the last day. Zero represents the start event having occurred with no positive interval elapsed. Calendar conversion, classification, criminal liability and aggregation across prior convictions remain external.
