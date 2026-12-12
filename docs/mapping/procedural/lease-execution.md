## 承租人排除不带租执行的双重顺位

[《最高人民法院关于审理执行异议之诉案件适用法律问题的解释》](https://www.court.gov.cn/zixun/xiangqing/471731.html)（法释〔2025〕10号，依第二十三条自 2025 年 7 月 24 日起施行）第二十条第一款，对应 `CnLaw/Semantics/Procedural/CivilProcedure/LeaseExecution.lean`。

| 已查明事实与时间边界 | 核验定理 |
| --- | --- |
| 案外人请求限于租赁期内，与被执行人签订合法有效书面租赁合同，合法占有使用同一标的，已依约付租。付租不另设查封前付清门槛 | `missing_condition` |
| 一般债权要求签约、占有使用均在查封前。任一与查封同时或更晚，两类条件均不齐备 | `ordinary_iff`、`at_or_after_seizure` |
| 抵押权另要求两事均在抵押权设立前。查封不晚于设立时，两种测试等价 | `mortgage_iff`、`mortgage_implies_ordinary`、`same_when_seized_first` |
| 共同要件齐备时，仅满足一般债权条件当且仅当抵押权设立 ≤ 两事中较晚时点 < 查封 | `ordinary_only_iff`、`converse_fails`、`possession_boundary` |

限案外人已就不带租拍卖、变卖等提起执行异议之诉。时点以保留真实顺序的自然数表示，抵押权设立时间由外部认定。第二十条第二、三款的带租执行异议及后续诉讼、第二十一条虚假诉讼审查另行处理。`qualifies` 返回假仅表示第一款支持条件未齐备，不推定裁判结果或立法缺陷。
