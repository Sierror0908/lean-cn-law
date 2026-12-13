---

## 国境卫生检疫法 · 交通运输工具负责人在口岸的责任

《中华人民共和国国境卫生检疫法》（cn_04_009）于 2024-06-28 修订，2025-01-01 施行。核对[辽宁省卫生健康委全文](https://wsjk.ln.gov.cn/wsjk/zfxxgk/fdzdgknr/lzyj/fl/2025102214401822065/index.shtml)和[教育部全国青少年普法网全文](https://qspfw.moe.gov.cn/html/sublaws/20240701/21890.html)。[模型与逐字引文](../../../CnLaw/Semantics/Administrative/FrontierHealthQuarantine/Carrier.lean)位于命名空间 `CnLaw.Semantics.FrontierHealthQuarantine`。

| 条款 | 核验场景与边界 | 公开定理 |
| --- | --- | --- |
| 第14条第2款 | 进境查验结束前，或出境查验结束后至出境前，非紧急且未经海关准许时，禁止驶离指定查验地点、装卸货物物品、上下非引航员。混合人员逐人判断。 | `movement_iff` |
| 第17条 | 已实施查验且在口岸停留时，发现检疫传染病染疫人或疑似染疫人均须立即向海关报告。死亡分支须同一人非因意外伤害死亡且死因不明。缺少死因材料不能直接认定死因不明。 | `reportDue_iff` |
| 第45条第1款第（四）（五）项 | 按款首“违反本法规定”回接前述义务。仅引航员上下或紧急驶离不触发本专题第（四）项；第（五）项还须未立即报告。主体限交通运输工具负责人。 | `exceptions`、`failure_iff`、`pending_iff`、`penalty_iff` |
| 第45条第1款罚款 | 海关责令改正、给予警告。普通档可不并罚或并处不超过5万元，严重档必须并处5万至30万元。情节待核仍保留改正和警告，罚款档次待定。 | `fine_iff`、`fine_edges` |

提案以分计，0 表示不并罚。普通档 1 分符合本条金额限制，5,000,001 分超限；严重档 4,999,999 分不足，30,000,000 分合格，30,000,001 分超限。5,000,000 分两档均可，不能据此倒推情节。仅逐项判断，不涵盖口岸外紧急停靠、其他违法事由、减免与竞合。待复核第（四）项回接范围及“立即”“情节严重”的个案认定，未认定立法缺陷。

**存量补登记**　[PR #1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771) 的[第46条货物物品罚款](../../../CnLaw/Semantics/Administrative/FixedFines/Administrative.lean)沿用 `CnLaw.Semantics.FixedFine.BorderGoods` 下的 `admissible_iff`、`edges1`、`edges2`、`common_positive_iff`。普通档1万至50万元，严重档50万至200万元，共同正额仅50万元。本次未改动该模型。
