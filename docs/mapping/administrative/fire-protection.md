---

## 消防法 · 设施、通道与拒不改正

[《中华人民共和国消防法》](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202307/t20230726_3207767.html)（`cn_04_034`）采用 2021-04-29 第二次修正文本。[修正决定](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/ggjgs/art/2023/art_655fd17913dd49aab919b09fbca2c795.html)自公布之日起施行。仅检验该版本。

[新增模块](../../../CnLaw/Semantics/Administrative/FireProtection/Obstructions.lean)的定理位于 `CnLaw.Semantics.FireProtection`。对同一行为人和事件逐项检验，允许多项同时成立。主体由调用方核定后选择单位或个人规则。事实分成立、否定、未定。

| 条款 | 判断与边界 | 定理 |
|---|---|---|
| 第28条 | 单位、个人的设施、消火栓或防火间距、通道等禁令。门窗障碍物须结合人员密集场所认定。 | `prohibited_iff` |
| 第60条第1款第3、5项 | 第3项保留其他妨碍安全疏散行为。占用消防车通道即触及第28条，第5项还要求妨碍通行。该事实未核，不能据此项确认处罚。 | `passage_iff`、`lane_distinction`、`lane_edges` |
| 第60条第1款其余项 | 第1项配置设置或维护任一不合要求。第2、4项分别对应设施侵害、消火栓或间距。第6项须结合场所和障碍物，第7项须有通知及未及时采取措施。 | `other_items_iff` |
| 第60条第1、2款 | 单位七项均为责令改正并处 5,000 至 50,000 元。个人仅第2至5项，警告或不超过 500 元的罚款。 | `unit_iff`、`personal_iff`、`fine_edges` |
| 第60条第3款 | 第3至6项经责令改正拒不改正才触发强制执行及违法行为人承担所需费用。第2项只在个人处罚清单内，第6项只在执行清单内（比较第2、3款）。 | `enforcement_iff`、`distinct_lists` |

合成回归按分计。单位 499999、500000、5000000、5000001 分依次为低于、下限、上限、超出。个人 0、1、50000、50001 分依次为未罚款、范围内、上限、超出。正数表示实际罚款，1 分不是法定最低额。警告单列。模型不决定裁量、并罚、其他责任或完整执行程序。妨碍通行和有效责令等事实须外部核定。列举差异本身不足以认定漏洞。

### 既有成果补登记

- 第49条 [PR #1716](https://github.com/lean-cn-law/lean-cn-law/pull/1716) 的 [`fireLaw_art46_art49_non_fire_rescue_compensation_gap`](../../../CnLaw/Findings/NationalAudit/Administrative.lean#L848) 检验非火灾救援免费与该条损耗补偿范围的文义差别。第46条仅为背景。候选 `8c2a4f921ed1` 仍待复核，不能据此排除其他补偿依据。
- 第65条第2款 [PR #1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771) 的 [`FireProducts.admissible_iff`](../../../CnLaw/Semantics/Administrative/FixedFines/Administrative.lean#L270) 检验人员密集场所使用不合格或国家明令淘汰消防产品、逾期不改正的两档罚款。场所与直接责任人员分别检验，不覆盖严重情节停产停业。
