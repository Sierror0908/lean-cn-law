## 《民法典》第1248至1250条的动物致害责任

[《中华人民共和国民法典》](https://www.court.gov.cn/zixun/xiangqing/233181.html)于 2020-05-28 通过，2021-01-01 施行（`cn_03_001`）。[侵权责任编原文](../../../corpus/civil_code_tort.md)与 [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/Tort/AnimalSpecialLiability.lean)逐条对应。

模块 `CnLaw.Semantics.CivilCommercial.Tort.AnimalSpecialLiability` · 命名空间 `CnLaw.Semantics.CivilCommercial.Tort.AnimalSpecialLiability`。

| 条款 | 模型如何判断 | 证明 |
| --- | --- | --- |
| 第一千二百四十八条 | 动物园的动物致害，审查后未能证明尽到管理职责，动物园承担侵权责任。能够证明时，动物园依本条免责。责任和免责分别判断。 | `art1248_liability_iff`, `art1248_liability_negated_iff`, `art1248_exemption_iff`, `art1248_exemption_negated_iff` |
| 第一千二百四十八条的举证边界 | 确认动物园的动物致害后，举证结果待查时两项均待定。动物身份不符时两项均否定。 | `art1248_proof_outcomes`, `art1248_outside_zoo` |
| 第一千二百四十九条 | 对同一人，分别核对遗弃和逃逸两种情形。动物致害发生在相应期间，且该人是对应的动物原饲养人或者管理人，才由该人承担本条责任。 | `art1249_former_keeper_iff`, `art1249_former_keeper_negated_iff` |
| 第一千二百四十九条的期间边界 | 一次事件中的身份不能与另一次事件中的期间拼接。任一情形已经满足时，另一情形待查不影响结论。 | `art1249_no_cross_match`, `art1249_period_edges` |
| 第一千二百五十条第一句 | 第三人的过错致使动物造成他人损害时，被侵权人可以向动物饲养人或者管理人请求赔偿，也可以向第三人请求赔偿。两条途径有相同的发生条件。 | `art1250_claims_iff`, `art1250_claims_negated_iff` |
| 第一千二百五十条第二句 | 同一损害的追偿另需主张追偿的饲养人或者管理人已赔偿。赔偿不能补足缺失的因果关系。 | `art1250_recourse_iff`, `art1250_recourse_negated_iff`, `art1250_before_payment`, `art1250_payment_effect`, `art1250_causation` |

动物身份、举证评价、期间起止、当事人身份、过错、因果关系和赔偿事实由审理者核定。模型只记录各条的适用结果，不判断不同条款间的优先顺序、未清偿余额或追偿数额。

[阅读算例](../../topics/civil-commercial/civil-tort-animal-special.md) · [覆盖登记](../../../data/semantic_coverage/civil-tort-animal-special.json) · [English](../../en/mapping/civil-commercial/civil-tort-animal-special.md)
