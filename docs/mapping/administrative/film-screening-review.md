## 公映审查、专家人数与变更重报

[《中华人民共和国电影产业促进法》](https://www.chinafilm.gov.cn/xxgk/zcfg/flfg/201611/t20161107_1460.html)（2017-03-01 施行，`cn_04_062`）。模块 `CnLaw.Semantics.Administrative.Film.ScreeningReview`，命名空间 `CnLaw.Semantics.Film.ScreeningReview`。

| 条款 | 事实与法律效果 | 证明 |
| --- | --- | --- |
| 17(1) | 法人或其他组织的完成片送国务院或省级电影主管部门。送审不证明已经受理。 | `destination_iff` |
| 17(2) | 自受理起，依法计入的30日合限，31日逾期，计入日数未核则待定。 | `late_iff`、`last_counted_day` |
| 17(2) | 合规须准予、发证、公布。不符合须拒绝、书面通知并说明理由。 | `grant_steps`、`refusal_steps`、`no_reasons` |
| 18 | 4人确证、1人待核时，补证一人即可使人数结论从未定变为满足。最多4人即不足。 | `not_enough`、`pivotal`、`qualify_one` |
| 18(1) | 足5人仍须专家提出意见且作为决定重要依据。合格异议仅给有权机关再次组织评审的选择。 | `review_iff`、`review_controls`、`reassessment_iff` |
| 19 | 持证后需变更内容即应重报。异议与变更分别核实。 | `resubmit_iff`、`separate_routes`、`objection_without_permit` |

每轮用完整名册按人去重，来自专家库和按题材特聘的同一人只计一次。未核实完整名册时，人数项保留未定。第18条讨论针对意见的异议，不推断对最终决定的救济或原许可证效力。

[国家电影局电影片审查事项](https://www.chinafilm.gov.cn/bsfw/xzspsxqd/27026dyjbbhybtcbahzhdypsc/27026002dypsc/)列出30个工作日承诺，并提示专家评审、相关部委协审等用时另计。[行政许可法](https://www.samr.gov.cn/tzsbj/zcfg/flfg/art/2021/art_df78c16b57a842b2acb3dcc9e2ec303b.html)第42、45、82条各有适用范围。模型只比较外部已核实的计入日数，未直接套用办事承诺、通用期间或以自然日推算。
