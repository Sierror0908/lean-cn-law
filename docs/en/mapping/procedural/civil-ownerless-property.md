---

## Civil Procedure Law, Arts. 186 and 202–204 · Notice, termination and reversal in ownerless property proceedings

[Statutory text](https://ipc.court.gov.cn/zh-cn/news/view-6231.html) (cn_09_003), effective 2024-01-01, checked 2026-12-15.

Module `CnLaw.Semantics.Procedural.CivilProcedure.OwnerlessProperty`, namespace `CnLaw.Semantics.CivilProcedure.OwnerlessProperty`.

| Article | Facts, result and boundaries | Theorems |
| --- | --- | --- |
| 202 | A citizen, legal person or other organization applies to the basic court at the property location, stating kind, quantity and grounds. The third category suffices. Wrong court fails, unverified quantity alone leaves the result open. | `filing_iff`, `local_court_and_contents` |
| 203 | Acceptance, verification and no finding of a dispute requiring termination trigger notice. A complete application does not establish acceptance. | `issue_iff` |
| 186 | A civil rights dispute triggers termination and advice to interested persons about separate litigation. A request during notice independently triggers termination and advice to the applicant to sue separately under ordinary procedure. The second output tracks only the latter advice. | `exit_iff`, `distinct_addressees`, `claim_suffices` |
| 203 | After acceptance, verification and a full year of public notice with no request and no civil dispute found, the court declares the property ownerless for the state or a collective. Termination and this route exclude each other. At the start of the last day it is too early, the next day suffices. Missing expiry evidence leaves timing open. An in-period request blocks this route. | `declaration_iff`, `no_parallel_exit`, `end_of_notice`, `missing_end`, `request_blocks` |
| 204 | After judgment the original owner or an heir may claim within the applicable limitation period. A claim actually filed and judicially confirmed then requires a new judgment revoking the old one. An heir awaiting review has no confirmed reversal yet, and an owner outside the period fails this combination. | `eligibility_iff`, `new_judgment_iff`, `heir_awaits_review` |

Evaluate one property and proceeding, taking fresh evidence at each stage. [Supreme People's Court Interpretation, Art. 348](https://www.court.gov.cn/zixun/xiangqing/353651.html) (revision effective 2022-04-10) covers requests during notice without prior proof of title. A claim of ownership during notice counts as a request. For a pending case with actual notice, compare the start of the observation day with the externally verified final day of the one-year period under Art. 85 and applicable rules. No fixed 365-day assumption. Art. 187 adjudication periods, post-expiry claims before judgment and the choice between state and collective title require separate analysis.

The limitation period under the [Civil Code](https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250312_1958939.html) is independently verified. Limitation defences, return and damages are outside scope. Lost-property notices under Art. 318 are distinct from judicial notices.
