## 《民法典》第40至45条 · 宣告失踪、财产代管与撤销

[《中华人民共和国民法典》](https://www.court.gov.cn/zixun/xiangqing/233181.html)（`cn_03_001`，2020 年 5 月 28 日通过，2021 年 1 月 1 日施行）。

模块 `CnLaw.Semantics.CivilCommercial.GeneralProvisions.MissingPersonCustody` · 命名空间 `CnLaw.Semantics.CivilCommercial.MissingPersonCustody`。

把失踪申请、法院指定、代管赔偿、变更代管人与撤销宣告分开核对。失踪人重新出现后即可主张移交和报告，法院撤销还需要申请。

| 条款 | 判断对象与适用边界 | 证明 |
| --- | --- | --- |
| 第40条 | 自然人下落不明满二年时利害关系人可以申请宣告失踪。核对申请资格，期间起算依第41条另核，未确认起算点时暂缓录入年数。 | `art40_absence_application_established_iff`, `art40_absence_application_negated_iff` |
| 第41条 | 非战时核对失去音讯日，战时核对战争结束日或有关机关确定的下落不明日。核对指定候选日的依据，两种战时依据的具体选用另核。 | `art41_absence_start_established_iff`, `art41_absence_start_negated_iff` |
| 第42条第2款 | 代管有争议、无人选或法定范围内的人无代管能力，任一事由可触发法院指定。第一款人选包含其他愿意担任代管人的人，不作亲属内部排序。 | `art42_court_custodian_established_iff`, `art42_court_custodian_negated_iff` |
| 第43条第2款 | 代管人应从失踪人财产中支付所欠税款、债务和应付的其他费用。只核指定款项的支付来源，不核财产不足时的顺序。 | `art43_custody_payment_established_iff`, `art43_custody_payment_negated_iff` |
| 第43条第3款 | 代管人因故意或者重大过失造成失踪人财产损失时承担赔偿责任。因果关系须指向同一过错行为，普通过失不单独触发本款。 | `art43_custody_loss_established_iff`, `art43_custody_loss_negated_iff` |
| 第44条 | 利害关系人可因不履职、侵害财产权益或丧失代管能力申请变更代管人。法院实际变更与提出申请分开核对。 | `art44_interested_replacement_established_iff`, `art44_interested_replacement_negated_iff` |
| 第44条第2款 | 代管人有正当理由可自行申请变更。无需将本人申请与利害关系人的三种事由叠加。 | `art44_custodian_replacement_established_iff`, `art44_custodian_replacement_negated_iff` |
| 第44条第3款 | 法院变更后新代管人可请求原代管人及时移交财产并报告代管情况。只提出变更申请尚未发生本款效果。 | `art44_successor_account_established_iff`, `art44_successor_account_negated_iff` |
| 第45条 | 重新出现且本人或利害关系人申请时法院应撤销宣告。以存在失踪宣告为前提，不核法院是否已执行。 | `art45_revoke_absence_established_iff`, `art45_revoke_absence_negated_iff` |
| 第45条第2款 | 重新出现的本人有权请求代管人及时移交财产并报告。此项权利不附加已申请撤销或已取得撤销裁判的条件。 | `art45_return_account_established_iff`, `art45_return_account_negated_iff` |

每组定理分别给出成立与否定的充要条件，其余输入为待核。必要条件中有一项被明确否定时，其他条件待核也不改变否定结果。备选条件中有一项成立时，其他条件待核也不改变成立结果。否定待核事实仍得到待核。

10 份类型化词表沿用相应判断的引文。Lean 核查 26 个词项的出处和解码。词表保留明示例举的开放性。例如，`art40AbsenceRequestTermsMap` 将“自然人下落不明”解码为 `.missing`。

年数是依第41条等核定的完整法定年数。仅核对起算依据，不代算日历，不在两种战时依据之间设先后。其他失踪条件、宣告死亡与特别程序另核。

[源码](../../../CnLaw/Semantics/CivilCommercial/GeneralProvisions/MissingPersonCustody.lean) · [覆盖登记](../../../data/semantic_coverage/civil-missing-property.json) · [专题算例](../../topics/civil-commercial/civil-missing-property.md)

本地全量变异生成 119 个候选，其中 7 个无效，112 个有效，有效变异全部拦截，存活 0 个。

```sh
python3 scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/GeneralProvisions/MissingPersonCustody.lean --max-mutants-per-module 0 --check-downstream --fail-on-survived
```
