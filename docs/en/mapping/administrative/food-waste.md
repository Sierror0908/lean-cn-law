---

## Anti-Food Waste Law · Canteens and food business operators

The [PRC Anti-Food Waste Law](https://www.ggj.gov.cn/shswgl/zcfg/202105/t20210528_32520.htm)
(`cn_04_074`) was adopted and promulgated on 2021-04-29 and took effect that day under Article 32.
The [new module](../../../../CnLaw/Semantics/Administrative/FoodWaste/Enforcement.lean)
uses `CnLaw.Semantics.FoodWaste`. Each query concerns one party, one act and one prospective
enforcement department. Facts may be established, negated or undetermined.

| Provision | Test and limits | Theorems |
|---|---|---|
| Art. 8(1) | An entity with a canteen must both adopt and implement measures. Either confirmed omission breaches this duty. | `measures_breach_iff` |
| Art. 8(3) | The canteen may post or place signs in a conspicuous location. Wasteful conduct calls for both timely reminders and timely correction. | `canteen_breaches_iff` |
| Art. 29 | A department designated by a local government at or above county level orders correction and issues a warning. Given the entity and designation, adoption with unknown implementation leaves the result open. Confirmed non-implementation suffices even if adoption is unknown. | `warning_iff`, `implementation_boundary` |
| Art. 28(3) | If a food operator causes serious food waste during production or business operations, the market regulator or a designated department of a local government at or above county level orders correction. Only refusal triggers a fine of CNY 5,000 to 50,000. | `correction_iff`, `fine_iff`, `fine_edges` |
| Art. 28(2), backfill | Inducing or misleading consumers into excessive orders causing obvious waste, followed by refusal to correct, carries an ordinary fine of CNY 1,000 to 10,000. | [Existing proofs](../../../../CnLaw/Semantics/Administrative/FixedFines/Administrative.lean) from [#1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771) in `CnLaw.Semantics.FixedFine.FoodWaste` include `admissible_iff` and `edges1`. |

Synthetic Article 28(3) tests use fen. With designation alone and all fine conditions met, 0 (omission), 1, 499999 and 5000001 fail, while 500000, 500001, 4999999 and 5000000 pass. With market-regulator status alone and the underlying violation established, unknown or negated refusal leaves the minimum proposal undetermined or negated respectively. The correction order stands in both cases.

**Review limits** Whether a signage or intervention lapse shows failure to implement measures depends on the measures and evidence of execution. Severity, causation and refusal require external findings. Separate results do not settle cumulative penalties or relief. Other Article 8 duties are outside scope. The existing [Articles 10 and 28 lead](../../../../reports/national_300_semantic_audit/04_administrative.md#L992) and [Articles 22 and 30 lead](../../../../reports/national_300_semantic_audit/04_administrative.md#L416) remain open for review.
