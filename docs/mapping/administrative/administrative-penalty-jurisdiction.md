## 行政处罚由哪个机关管辖（`CnLaw/Semantics/Administrative/AdministrativePenalty/AdministrativePenaltyJurisdiction.lean`）

[《中华人民共和国行政处罚法》](https://www.miit.gov.cn/zwgk/zcwj/flfg/art/2022/art_76d37c09bd594d67b80ec2aa6fababcc.html)第 22–25 条，2021 年 1 月 22 日修订，依第 86 条自 2021 年 7 月 15 日施行。库内原文见 `corpus/administrative_penalty_law/第022条.md` 至 `第025条.md`。

| 条款 | 可执行规则与证明 |
|---|---|
| 第 22、23 条 | `competent` 同时检查地域与职权。通常要求违法行为发生地、县级以上地方人民政府的行政机关且具有相应处罚权。法律、行政法规可分别另定两项，部门规章仅进入地域例外（`ordinary_power_iff`、`department_rule_limit`）。 |
| 第 24 条第 1、2 款 | `transfer_iff` 核对地域、省级决定、基层管理迫切需要的县级政府部门处罚权、能够有效承接的乡镇政府或街道办事处、决定公布和规定范围。未公布时模型不据此确认职权，不判断决定效力。 |
| 第 25 条第 1 款 | 无争议时，`resolve` 先过滤再交给 `ordinary`。`no_authority`、`single_authority`、`duplicate_rejected`、`no_filing` 区分无已确认机关、唯一机关、重复有权标识和竞合但均未立案。`leads_iff`、`first_iff` 证明在至少两个不同且不重复的有权机关中，胜出当且仅当已立案并严格早于其余已立案者。 |
| 第 25 条第 2 款 | `dispute_routes` 区分应当协商、协商解决、协商不成须报请指定、报请后指定和直接指定。后两项均须核实指定者是共同的上一级行政机关。直接指定不以协商失败为前提。 |

`insert_incompetent` 允许在名单任意位置加入无权机关。甲无权第 1 日立案，乙、丙有权分别第 2、3 日立案，归乙（`filing_example`）。若乙、丙同日最早且先后不明，交换顺序也不能选出机关（`tied_earliest`、`tie_example`）。这表示证据精度不足，不自动推定争议或法律漏洞。

输入假定同一违法行为的机关名单完整，按内核 `OrgId` 唯一取事实。立案序号为统一精度的自然数，`none` 仅表示尚未立案。具体职权、特别规定适用及争议程序阶段由外部核定。模型不审查第 24 条第 1 款的定期评估、第 2 款的能力建设与执法程序和第 3 款的组织协调与监督义务，也不决定协商或指定的具体归属。
