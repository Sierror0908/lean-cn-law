## Earthquake disaster mitigation · Seismic safety assessment and fines

[PRC Law on Protecting Against and Mitigating Earthquake Disasters](https://www.fmx.gov.cn/content/2025/789409.html), revised in 2008, effective 2009-05-01 under Article 93 (`cn_04_033`).
The [model](../../../../CnLaw/Semantics/Administrative/EarthquakeMitigation/SeismicAssessment.lean) uses `CnLaw.Semantics.EarthquakeMitigation`. Facts may be established, negated or undetermined.

| Provision | Rule and limits | Public theorems |
| --- | --- | --- |
| Art. 92(3) | Either major social value or major social impact qualifies a project as major under this law. | `major_iff` |
| Art. 35 para. 2, first sentence | Major projects and projects at risk of serious secondary disasters each require assessment and seismic protection based on the reviewed and approved report. Exclusion requires all three facts to be negated. | `assessment_iff`, `assessment_excluded_iff` |
| Art. 87 | The State Council department responsible for earthquake work or a local government department or agency responsible for that work at county level or above. This checks the category of authority only. | `competent_iff` |
| Art. 87 | Failure to assess lawfully or to meet the report's seismic requirements triggers an order to correct within a time limit. The ordinary fine requires failure to correct by the deadline. | `correction_iff`, `fine_iff`, `stage_examples` |
| Art. 87 | An unresolved trigger yields `none`, a negated trigger yields `some .outside`. Once triggered, zero denotes omission and the inclusive range is 3,000,000 to 30,000,000 fen. | `pending_iff`, `outside_iff`, `omission_iff_required`, `within_iff`, `fine_edges` |

In a synthetic case only the report breach is established. A proposed CNY 30,000 fine is outside the rule before expiry, pending if overdue noncompliance is unknown, and within range if it is established. Tests also cover 0, 1 fen, both endpoints and one fen on either side of each.
Classification requires external findings under Article 92(4) and [Article 8 of the seismic safety assessment regulations](https://xzfg.moj.gov.cn/law/download?LawID=568&type=pdf).
Article 35 coverage alone cannot establish an Article 87 breach. Report validity, performance, deadlines and individual relief require separate review. Assessment providers' quality duties and Article 35 para. 3 are outside scope.

### Previously proved results registered here

- Art. 29 para. 2, [#1716](https://github.com/lean-cn-law/lean-cn-law/pull/1716), `earthquake_art29_cross_province_short_term_no_publisher`. The original model groups cross-province and nationwide forecasts and returns no publisher for short-term or imminent forecasts in that group. Finding `3a5474962fa5` awaits review under [Articles 14–15 of the earthquake forecast regulations](https://www.fuzhou.gov.cn/zgfzzt/fzjzzl/fzjzzl/zhyf/202412/t20241205_4939293.htm). The result alone cannot establish a lack of legal authority.
- Art. 85, [#1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771), `SeismicMonitoring.admissible_iff`, `edges1`. Failure to add required interference protection or build new seismic monitoring facilities carries a CNY 20,000–200,000 fine if uncorrected by the deadline.
