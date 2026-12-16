---

## 《中华人民共和国高等教育法》设置申请、审批分工与变更

[法条原文](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201901/t20190117_780649.html)（`cn_04_035`，本版 2018-12-29 施行，2026-12-15 核对）。

模块 `CnLaw.Semantics.Administrative.HigherEducation.Establishment` · 命名空间 `CnLaw.Semantics.HigherEducation.Establishment`

第29条两个模型均按本科及以上高校、专科高校、其他高等教育机构排列三项输出。按已核定类别选取对应分量，不从审批记录反推类别。设立时核对机关及明列程序，其他国家规定另查。分立、合并、终止、更名、变更类别等重大事项与修章同时发生时另核两套手续。跨类别案件的审批归属须先由外部确定。

[高等学校章程制定暂行办法第23、28、29、32条](https://www.moe.gov.cn/jyb_xxgk/xxgk/zhengce/guizhang/202112/P020211208559933423954.pdf)对国家举办高校的管理权限、修订案报原核准机关核准、重新发布及新设高校另有规定。这里不将新设时的章程审批当作后来修订案已获核准。只判断手续证据，设立条件、命名、实际批复效力另核。

| 条款 | 事实与前提 | 结论与边界 | 公开定理 |
|---|---|---|---|
| 第27条 | 申办报告、可行性论证、章程与其他要求 | 前三项必交。依法要求的其他材料须交齐。要求待核且未交时结果未定。 | `additional_documents`, `uncertain_request`, `cannot_replace_charter` |
| 第28条 | 逐项查章程内容 | 修改程序必备，其他必备事项另核。经费来源不能替代财产财务制度及举办者与学校间的权利义务。 | `revision_required`, `funding_not_enough` |
| 第28条 | 已提交章程，章程遗漏校址 | 材料提交可通过，内容核对仍失败。 | `submitted_with_missing_address` |
| 第29条 | 本科及以上高校或专科高校设立 | 前者由国务院教育行政部门审批。后者由省级政府审批并报国务院教育行政部门备案。均须委托专家组成的评议机构评议。 | `degree_review`, `junior_requirements` |
| 第29条 | 只有省级教育行政部门审批或备案缺证 | 前者符合其他高等教育机构的机关条件，不能替代专科高校的省级政府审批。专科高校另缺备案证据则程序待核。 | `department_not_government`, `missing_filing` |
| 第29条第3款 | 重大变更并修章 | 重大事项仍报第一款机关审批。修章按管理权限另报中央或省级教育行政部门核准。权限未知且仅一方核准时仍待核。 | `local_charter_for_degree`, `junior_change`, `authority_unknown` |
| 第30条第1款 | 高校有效批准设立日与观察日按同一自然日序号比较 | 批准当日已到取得起点，前一日未到，批准日缺证保留未定。不判断后续存续。 | `first_day`, `after_approval`, `unknown_approval_day` |
