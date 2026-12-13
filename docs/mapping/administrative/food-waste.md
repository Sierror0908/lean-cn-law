---

## 反食品浪费法 · 单位食堂与食品生产经营责任

[《中华人民共和国反食品浪费法》](https://www.ggj.gov.cn/shswgl/zcfg/202105/t20210528_32520.htm)
（`cn_04_074`，2021-04-29 通过、公布，依第32条当日施行）。
[新模块](../../../CnLaw/Semantics/Administrative/FoodWaste/Enforcement.lean) 使用
`CnLaw.Semantics.FoodWaste`。每次只查一个主体、一次行为及一个拟执法部门。
事实有成立、否定、未定三种状态。未定不作否定处理。

| 条款 | 判断与边界 | 定理 |
|---|---|---|
| 第8条第1款 | 设有食堂的单位须制定并实施措施。任一项确定欠缺即违反该项义务。 | `measures_breach_iff` |
| 第8条第3款 | 单位食堂在醒目位置张贴或摆放标识即可满足标识要求。对有浪费行为者须及时提醒并纠正。 | `canteen_breaches_iff` |
| 第29条 | 县级以上地方人民政府指定的部门责令改正并警告。已制定、实施待查时保留未定，已查明未实施时即使制定情况未知也触发处理（主体和指定均已确认）。 | `warning_iff`、`implementation_boundary` |
| 第28条第3款 | 食品生产经营者在生产经营过程中造成严重食品浪费，县级以上地方人民政府的市场监管部门或该级政府指定的部门责令改正。拒不改正才处 5,000 至 50,000 元罚款。 | `correction_iff`、`fine_iff`、`fine_edges` |
| 第28条第2款（补登记） | 诱导或误导超量点餐造成明显浪费且拒不改正，普通罚款为 1,000 至 10,000 元。 | [#1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771) 的[原证明](../../../CnLaw/Semantics/Administrative/FixedFines/Administrative.lean)（`CnLaw.Semantics.FixedFine.FoodWaste`）中 `admissible_iff`、`edges1` |

第28条第3款的合成算例以分计。仅有指定资格且处罚条件已满足时，0（省略罚款）、1、499999、5000001 均不通过，500000、500001、4999999、5000000 均通过。仅有市场监管资格、其余基础事实成立时，拒不改正待查与已否定分别使下限方案未定与不成立，均不影响责令改正。

**复核边界**　标识或现场干预失误能否证明单位未实施措施，须结合实际措施和执行证据。严重程度、因果关系及拒不改正须另行认定。各款分别求值，不推断处罚可累加或排除减免。未覆盖第8条其他要求。既有[第10、28条线索](../../../reports/national_300_semantic_audit/04_administrative.md#L992)与[第22、30条线索](../../../reports/national_300_semantic_audit/04_administrative.md#L416)仍待复核，本专题未就其作出缺陷判断。
