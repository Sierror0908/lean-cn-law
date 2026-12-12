## 企业跨法律关系留置与第三人动产返还（`CnLaw/Semantics/CivilCommercial/Property/LienReturn.lean`）

[《中华人民共和国民法典》](https://www.moj.gov.cn/pub/sfbgw/zwgkztzl/2025nianzhuanti/2025mfdxcy/)（2020 年 5 月 28 日通过）第 447–450 条与[最高人民法院关于适用《中华人民共和国民法典》有关担保制度的解释](https://www.court.gov.cn/zixun/xiangqing/282721.html)（法释〔2020〕28 号）第 62 条，均自 2021 年 1 月 1 日起施行。每次输入一笔债权及拟留置的一份动产。除价值相当性外，各项事实须先查明。

| 依据 | `assess` 核对的边界 | 定理 |
|---|---|---|
| 第 447、449 条 | 到期未履行、已经合法占有、无法律或约定禁留。任一条件缺失即停止本专题判断，不裁判其他返还依据 | `excluded` |
| 第 448 条、解释第 62 条第 1 款 | 同一法律关系下，第三人所有不妨碍留置并优先受偿，第三人仅以所有权请求返还不获支持。非企业之间不能跨关系适用例外 | `same_relation_third_party`、`noncommercial_cross_relation` |
| 第 448 条、解释第 62 条第 2、3 款 | 企业跨关系时，债务人可就非持续经营所生债权请求返还，第三人可请求返还自己的动产。两项支持条件可并存。限于本组规则，只有债务人所有且债权发生于持续经营中才通过跨关系审查 | `debtor_return_iff`、`owner_return_iff`、`debtor_owned_cross_relation`、`return_blocks_priority` |
| 第 450 条 | 可分物另查拟留置部分的价值与债务金额是否相当。其他条件满足时，相当性未决则该范围的优先受偿判断未决 | `priority_iff`、`divisible_scope` |

`third_party_switch` 与 `repair_example` 对照本次修理费和另一独立法律关系下的旧债。两项返还输出均假定提出相应请求，支持条件之外不推断其他事由的裁判结果。价值不相当仅排除肯定所选范围，不推断全部留置权消灭。模型不设估价容差，不处理实现期限或竞合顺位。
