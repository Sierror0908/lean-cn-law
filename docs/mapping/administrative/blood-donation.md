## 《献血法》买卖禁令与可并处罚款

[《中华人民共和国献血法》](https://www.nhc.gov.cn/fzs/c100048/201808/ea9fb73f399d4cedb1b3438825646505.shtml)（1997-12-29 通过并公布，1998-10-01 施行，`cn_04_032`）。
[新增模型](../../../CnLaw/Semantics/Administrative/BloodDonation/Trading.lean)按同一行为人和事件判断。血液来源、交易性质、双方身份及两项非法行为由外部核定。不能仅凭付费推断买卖。

| 条款 | 判断范围 | 公开定理 |
| --- | --- | --- |
| 第11条 | 买入或卖出无偿献血的血液均触发一般禁令。第二句另列血站、医疗机构向单采血浆站或血液制品生产单位出售的情形 | `trade_iff`、`namedSale_iff` |
| 第18条第（一）至（三）项 | 非法采集、血站或医疗机构出售无偿献血的血液、非法组织他人出卖血液，任一成立即可。第（二）项未限定买方 | `grounds_iff`、`namedSale_implies_both` |
| 第18条罚款 | 0 分表示不并处罚款。1、9,999,999、10,000,000 分在范围内，10,000,001 分超限。事由未定保留待定 | `fine_status`、`fine_edges`、`unresolved_seller` |
| 第20条（补登记） | 临床用血包装、储存、运输任一卫生违规，可并处不超过 1,000,000 分的罚款 | `ClinicalBlood.admissible_iff`、`ClinicalBlood.edges1` |

合成反例均排除其他事由。仅买入触发第11条一般禁令，不能据此适用第18条（`purchase_only`）。医疗机构向两类以外的买方出售仍触发第18条第（二）项（`other_buyer`）。请复核两条的主体和行为范围差异，暂不认定漏洞。

第20条沿用 [PR #1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771) 的[既有定额罚款模型](../../../CnLaw/Semantics/Administrative/FixedFines/Administrative.lean#L217)，仅补录该条的罚款证据。未建模第11条临床用途义务、非罚款措施、刑责及个案裁量。新增模型尚待独立 Norm 对照与法学复核。
