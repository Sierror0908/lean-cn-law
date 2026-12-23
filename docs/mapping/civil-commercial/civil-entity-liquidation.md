## 《民法典》第68至73条 · 法人解散、清算义务与终止时点

[《中华人民共和国民法典》](https://www.court.gov.cn/zixun/xiangqing/233181.html)（`cn_03_001`，2020 年 5 月 28 日通过，2021 年 1 月 1 日施行）。

模块 `CnLaw.Semantics.CivilCommercial.GeneralProvisions.LegalPersonLiquidation` · 命名空间 `CnLaw.Semantics.CivilCommercial.LegalPersonLiquidation`。

分别核对解散原因、清算组组建、迟延致损、剩余财产和终止条件。清算中的法人仍存续，注销与依法免登记分两条路径处理。

| 条款 | 判断对象与适用边界 | 证明 |
| --- | --- | --- |
| 第68条 | 通常登记路径要求有终止原因、完成相应清算和注销并满足适用的批准要求。只适用于需要登记且须清算的情形，第72条免登记路径另核。 | `art68_registered_termination_established_iff`, `art68_registered_termination_negated_iff` |
| 第69条 | 法定五类事由中至少一类成立即发生解散。仅有合并意向不足以认定因合并需要解散，决议效力和行政处分效力另核。 | `art69_dissolution_ground_established_iff`, `art69_dissolution_ground_negated_iff` |
| 第70条 | 解散且不属合并或分立时清算义务人应及时组建清算组清算。核对义务触发，不以已经组建作为条件。 | `art70_liquidation_group_duty_established_iff`, `art70_liquidation_group_duty_negated_iff` |
| 第70条第2款 | 无特别规定时执行机构或决策机构成员属于默认清算义务人。适用特别规定时只排除本条默认认定路径，实际人选另查。 | `art70_default_liquidator_established_iff`, `art70_default_liquidator_negated_iff` |
| 第70条第3款 | 清算义务人未及时履职并因此造成损害时承担民事责任。应先确定义务主体，损害与迟延须有因果关系。 | `art70_liquidator_liability_established_iff`, `art70_liquidator_liability_negated_iff` |
| 第70条第3款 | 主管机关或利害关系人在清算义务人迟延履职时可以申请法院指定人员组建清算组。按本款分句单独核对申请，不另要求证明损害，未判断法院准许结果。 | `art70_seek_judicial_appointment_established_iff`, `art70_seek_judicial_appointment_negated_iff` |
| 第71条 | 清算程序或清算组职权没有相应法律规定时参照公司法律。仅就指定事项判断参照入口，不直接适用具体公司规则。 | `art71_company_law_reference_established_iff`, `art71_company_law_reference_negated_iff` |
| 第72条 | 法人在清算期间存续，但不得从事与清算无关的活动。输出判断本款禁止是否适用于所核活动，不判断交易效力。 | `art72_unrelated_activity_established_iff`, `art72_unrelated_activity_negated_iff` |
| 第72条第2款 | 清算后有剩余财产且法律无特别规定时，依章程或权力机构决议处理。仅核一般依据，公益目的非营利法人等特别规则仍须适用。 | `art72_residual_default_established_iff`, `art72_residual_default_negated_iff` |
| 第72条第3款 | 清算结束且已注销或依法免登记时满足本款终止时点条件。以成立的终止事由和适用的批准要件均已具备为前提，免登记时不要求注销。 | `art72_completion_route_established_iff`, `art72_completion_route_negated_iff` |
| 第73条 | 破产终止路径须有破产宣告、依法完成破产清算及注销登记。假定适用的批准要件已具备，受理破产申请不能替代破产宣告。 | `art73_bankruptcy_end_established_iff`, `art73_bankruptcy_end_negated_iff` |

每组定理分别给出成立与否定的充要条件，其余输入为待核。必要条件中有一项被明确否定时，其他条件待核也不改变否定结果。备选条件中有一项成立时，其他条件待核也不改变成立结果。否定待核事实仍得到待核。

10 份类型化词表沿用相应判断的引文。Lean 核查 26 个词项的出处和解码。词表保留明示例举的开放性。例如，`art68EndGroundTermsMap` 将“法人解散”解码为 `.dissolution`。

第68条只核通常登记路径，第72条另核免登记例外。合并分立后的权利承受、破产程序细节和特别法对清算义务人的规定另核。

[源码](../../../CnLaw/Semantics/CivilCommercial/GeneralProvisions/LegalPersonLiquidation.lean) · [覆盖登记](../../../data/semantic_coverage/civil-entity-liquidation.json) · [专题算例](../../topics/civil-commercial/civil-entity-liquidation.md)

本地全量变异生成 148 个候选，其中 15 个无效，133 个有效，有效变异全部拦截，存活 0 个。

```sh
python3 scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/GeneralProvisions/LegalPersonLiquidation.lean --max-mutants-per-module 0 --check-downstream --fail-on-survived
```
