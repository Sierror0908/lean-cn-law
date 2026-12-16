---

## 民事诉讼法第202–204条与第186条 · 财产无主的公告、程序终结与撤销判决

[法律原文](https://ipc.court.gov.cn/zh-cn/news/view-6231.html)（cn_09_003），2024-01-01 施行，2026-12-15 核对。

模块 `CnLaw.Semantics.Procedural.CivilProcedure.OwnerlessProperty`，命名空间 `CnLaw.Semantics.CivilProcedure.OwnerlessProperty`。

| 条文 | 前提、结论与边界 | 定理 |
| --- | --- | --- |
| 202 | 公民、法人、其他组织之一向财产所在地基层法院申请，须写明种类、数量、根据。其他组织可单独满足主体项，法院不符为否，单缺数量证据则未定。 | `filing_iff`、`local_court_and_contents` |
| 203 | 受理后审查核实且未发现须终结的争议才进入应公告阶段。申请齐备不能证明已经受理。 | `issue_iff` |
| 186 | 发现民事权益争议须终结特别程序，告知利害关系人可另诉。公告期内有人请求也足以终结，并需告知申请人另行起诉，适用普通程序。第二个输出只跟踪后一告知。 | `exit_iff`、`distinct_addressees`、`claim_suffices` |
| 203 | 受理核实、公告一年期满、期间无人请求且未发现争议时，判决认定无主，收归国家或集体。与终结路径互斥。末日当天尚早，次日起时间条件成立，末日待核则保留未定。期内请求阻断该路径。 | `declaration_iff`、`no_parallel_exit`、`end_of_notice`、`missing_end`、`request_blocks` |
| 204 | 判后原所有人或继承人在时效内可请求。还须实际提出并经审查属实才应作新判决撤销原判决。继承人请求待核无法推出撤销，时效条件已否的原主不满足本条组合。 | `eligibility_iff`、`new_judgment_iff`、`heir_awaits_review` |

按同一财产、同一程序分阶段取证。[民诉法解释第348条](https://www.court.gov.cn/zixun/xiangqing/353651.html)（2022-04-10 修正施行）覆盖公告期内对财产提出的请求，不要求先证明权属。公告期内认领计入此类请求。对已公告的在审案件，以观察日开始为准，比对依第85条等核定的一年公告末日，不固定为365日。第187条审限、期后判前另有主张的实体处理、国家与集体间的具体归属均另核。

[民法典](https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250312_1958939.html)所涉时效另行查明，本模型未判断时效抗辩、返还或损害赔偿。第318条遗失物招领公告另有适用条件，不与法院公告混用。
