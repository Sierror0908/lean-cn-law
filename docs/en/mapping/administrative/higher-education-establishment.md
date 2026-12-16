---

## Higher Education Law of the PRC · Formation, approval powers and subsequent changes

[Statutory text](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201901/t20190117_780649.html) (`cn_04_035`, effective 2018-12-29, checked 2026-12-15).

Module `CnLaw.Semantics.Administrative.HigherEducation.Establishment` · Namespace `CnLaw.Semantics.HigherEducation.Establishment`

Article 29 returns three parallel results for schools providing undergraduate or higher education, junior colleges and other higher education institutions, in that order. Select the externally verified category. Approvals do not determine the category. Other national requirements are separate. For a split, merger, termination, renaming, reclassification or other major change accompanied by a charter amendment, check both procedures. The applicable category in a transition needs independent determination.

[Articles 23, 28, 29 and 32 of the provisional charter measures](https://www.moe.gov.cn/jyb_xxgk/xxgk/zhengce/guizhang/202112/P020211208559933423954.pdf) address jurisdiction for state-run schools, clearance by the original charter authority, republication and new schools. Approval of the original charter does not prove clearance of an amendment. Substantive establishment conditions, naming rules and decision validity are outside the model.

| Article | Inputs | Result and limits | Public theorems |
|---|---|---|---|
| 27 | Application report, feasibility materials, charter and extra requests | The first three are mandatory. Lawfully requested extras must be supplied. Missing extras with an unverified request leave the result open. | `additional_documents`, `uncertain_request`, `cannot_replace_charter` |
| 28 | Check charter provisions item by item | Revision procedure is mandatory. Check further required matters separately. Funding does not replace property and finance rules or reciprocal rights and duties. | `revision_required`, `funding_not_enough` |
| 28 | Charter filed without the address | Submission may pass while content fails. | `submitted_with_missing_address` |
| 29 | Establishing a degree-level school or junior college | The former needs central education approval. The latter needs provincial government approval and filing with the central education authority. Both require commissioned expert review. | `degree_review`, `junior_requirements` |
| 29 | Provincial education department approval only, or missing filing evidence | That department suffices for other institutions but cannot substitute for government approval of junior colleges. Otherwise complete junior college paperwork with filing unverified remains open. | `department_not_government`, `missing_filing` |
| 29(3) | Major change plus amendment | Article 29(1) identifies the authority for the change. Charter approval follows central or provincial educational jurisdiction. One clearance with jurisdiction unknown is inconclusive. | `local_charter_for_degree`, `junior_change`, `authority_unknown` |
| 30(1) | Compare the school’s effective approval and observation dates using a common day index | Acquisition starts on approval day, excluding the day before. An unknown approval date stays open. Continuing status is outside scope. | `first_day`, `after_approval`, `unknown_approval_day` |
