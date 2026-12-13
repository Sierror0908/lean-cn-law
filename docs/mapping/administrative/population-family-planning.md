---

## 人口与计划生育法的禁止行为与罚款分档

[《中华人民共和国人口与计划生育法》及修正决定](https://www.xinxing.gov.cn/yfxxwsj/gkmlpt/content/1/1937/post_1937759.html)（2021-08-20 第二次修正并施行，`cn_04_039`）。新模块为 `CnLaw.Semantics.Administrative.PopulationFamilyPlanning.Sanctions`。按同一行为核定事实，缺证保留未定。

| 条款 | 输入与法律效果 | 公开定理 |
| --- | --- | --- |
| 第39条 | 技术鉴定胎儿性别或选择性别人工终止妊娠，均以非医学需要为限。 | `prohibited_iff` |
| 第40条第（一）、（二）项 | 为他人非法施行计划生育手术，或为他人实施上述技术行为。仅命中第39条不能代替“为他人”的认定。 | `covered_iff`、`for_others_boundary` |
| 第40条 | 卫生健康主管部门依职权责令改正、警告、没收违法所得并处罚款。情节严重由原发证机关吊证，构成犯罪另追刑责。 | `assessment_range`、`additional_effects` |
| 第40条 | 适用未成立或金额未核定不报区间。已知无所得按零计。没收与罚款分列。 | `no_range_iff`、`fine_permitted_iff`、`endpoints_monotone`、`threshold_jump` |

**临界复算（整数分）**。所得为 0、1 或 999999 时，罚款为 [1000000, 3000000]。所得 1000000 时为 [2000000, 6000000]，1000001 时为 [2000002, 6000006]。两端点单调，跨档仍可选择相同金额。未确定具体罚额或竞合处理。

**法学复核队列**。第40条在一万元处上下限同时跳升，暂按政策性阶梯（`constructiveLeave` 候选）送审。请复核第（二）项中非医学需要对两类行为的限定及“为他人”的认定。参看[2016 年第 9 号令第 2 条](https://www.nhc.gov.cn/wjw/c100221/202201/f8cfceffaf1847db863ccc8a89b7684f/files/e4204699529f49f4a9dd040ac0afbf18.pdf)，医学需要由外部核定，未建模诊断流程。

**第25条第1款补登记**。[PR #1765](https://github.com/lean-cn-law/lean-cn-law/pull/1765) 的 `CnLaw.Semantics.Social.LocalComparison.SixProvinceFamilyLeave` 在六省市规则已生效且至少一名婴儿时，以 `compliant_birth_strictly_exceeds_national_floor` 证明合规第一至三孩至少比国家基准多 30 天，以 `noncompliant_birth_keeps_national_floor` 证明非合规情形仍保留基准及适用的地方难产增量。天数来自配套规则，第25条本身未规定全国统一延长天数。
