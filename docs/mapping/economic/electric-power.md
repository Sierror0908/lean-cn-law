---

## 电力法 · 电价、电费与行政责任

[国家能源局公布的《中华人民共和国电力法》](https://www.nea.gov.cn/2021-01/01/c_136723002.htm)（2018-12-29 第三次修正并施行，`cn_05_025`）。
新模块 `CnLaw.Semantics.Economic.ElectricPower.Billing`，定理命名空间 `CnLaw.Semantics.ElectricPower.Billing`。事实分为成立、否定、未定。

| 条款 | 核验问题 | 定理 |
| --- | --- | --- |
| 33 第1款 | 供电企业向用户计费，核准电价与计量记录任一已知不符即违反本款。 | `misbilling_iff` |
| 43 | 分别判断单位越权定价与供电企业擅改电价。 | `pricing_iff` |
| 44 第1、3款 | 加收须查法律、行政法规另有规定且本次符合。例外未核实保持未定。供电企业收电费时代收另判。 | `charges_iff`、`exception_pending` |
| 66 | 违规计费、越权定价或违法加收触发警告及责令返还，情节严重另对有关主管人员和直接责任人员给予行政处分。 | `trigger_iff`、`measures_iff` |
| 66 | 其他两项排除时，特别依据改变加收结论。仅有擅改或代收标签不足以证明明列行为。 | `surcharge_path`、`separate_prohibitions` |
| 66 | 可不并罚。以违法收取额为基数，0 分时无正额空间，1 分时可并罚至 5 分，6 分越界。 | `fineFits_iff`、`fine_edges` |
| 62 第2款（补登记） | [#1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771) 已核验电力建设使用明令淘汰设备和技术的并罚，1 至 5,000,000 分，0 分为漏罚。 | `CnLaw.Semantics.FixedFine.ElectricityEquipment.admissible_iff`、`edges1` |

第44条第2款仅作配套指引，地方集资办电须另查办法。参照[《供电营业规则》](https://zfxxgk.ndrc.gov.cn/web/iteminfo.jsp?id=20347)（2024-06-01 施行）第17、84条核对非电网供电主体和计量背景。未据部门规章创设加收例外。待复核擅改、代收与明列行为在个案中的重叠及违法收取额认定。未认定立法缺陷。
