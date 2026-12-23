## 《民法典》第87至95条 · 非营利法人资格、捐助人救济与剩余财产

[《中华人民共和国民法典》](https://www.court.gov.cn/zixun/xiangqing/233181.html)（`cn_03_001`，2020 年 5 月 28 日通过，2021 年 1 月 1 日施行）。

模块 `CnLaw.Semantics.CivilCommercial.GeneralProvisions.NonprofitLegalPersons` · 命名空间 `CnLaw.Semantics.CivilCommercial.NonprofitLegalPersons`。

区分事业单位、社会团体与捐助法人的资格条件，分别检验机构设置、捐助决定撤销请求、善意关系保护及公益剩余财产的去向。

| 条款 | 判断对象与适用边界 | 证明 |
| --- | --- | --- |
| 第87条 | 以公益或其他非营利目的成立的法人，不向出资人、设立人或会员分配利润时符合本条定义。取得收入本身不等于分配利润，终止时的剩余财产另核。 | `art87_nonprofit_status_established_iff`, `art87_nonprofit_status_negated_iff` |
| 第88条 | 满足法定条件与公益服务目的的事业单位经依法登记成立取得资格，免登的自成立之日起取得。核验截至指定时点是否已成立并符合相应登记路径。 | `art88_public_institution_status_established_iff`, `art88_public_institution_status_negated_iff` |
| 第89条 | 事业单位法人设理事会且法律无特别规定时理事会为决策机构。此项不判定应否设理事会或法定代表人的产生。 | `art89_council_decision_body_established_iff`, `art89_council_decision_body_negated_iff` |
| 第90条 | 社会团体取得法人资格还要求会员共同意愿和非营利目的，依法免登的自成立之日起取得。共同意愿与会员共同利益分别核定。 | `art90_association_status_established_iff`, `art90_association_status_negated_iff` |
| 第91条 | 核验社会团体法人章程、权力机构和执行机构三项是否齐备。权力机构与执行机构不可相互替代，法定代表人的产生另核。 | `art91_association_organs_established_iff`, `art91_association_organs_negated_iff` |
| 第92条 | 公益目的、捐助财产设立、法人条件与依法登记成立均具备时取得本款捐助法人资格。不得直接套用第90条的免登记路径。 | `art92_endowed_status_established_iff`, `art92_endowed_status_negated_iff` |
| 第92条第2款 | 依法设立的宗教活动场所具备法人条件且无另行规定时可以依本款申请登记。仅检验一般申请路径，特别规定与实际取得资格另核。 | `art92_religious_venue_application_established_iff`, `art92_religious_venue_application_negated_iff` |
| 第93条 | 核验捐助法人章程、决策、执行及监督机构是否齐备。监督机构单独核对，负责人的代表资格另核。 | `art93_endowed_organs_established_iff`, `art93_endowed_organs_negated_iff` |
| 第94条 | 捐助人就捐助财产使用管理情况查询时捐助法人应及时如实答复。仅核答复义务触发，不以已答复作为输入，意见建议另核。 | `art94_donor_reply_established_iff`, `art94_donor_reply_negated_iff` |
| 第94条第2款 | 捐助人等利害关系人或主管机关可针对法定主体作出的程序违法违规或内容违反章程的决定请求法院撤销。只核请求资格与所列事由，不自动撤销，不推广到社会团体或事业单位。 | `art94_challenge_decision_established_iff`, `art94_challenge_decision_negated_iff` |
| 第94条第2款 | 捐助法人依据该决定与善意相对人形成的民事法律关系不受影响。未满足本句保护条件不当然导致合同无效。 | `art94_good_faith_relation_established_iff`, `art94_good_faith_relation_negated_iff` |
| 第95条 | 公益目的非营利法人终止时不得向出资人、设立人或会员分配剩余财产。仅判断拟议分配是否落入本条禁止，其他情形仍须核对其他规定。 | `art95_residual_ban_established_iff`, `art95_residual_ban_negated_iff` |
| 第95条 | 公益目的非营利法人终止有剩余财产且两条内部途径均不可行时，由主管机关主持转给宗旨相同或相近的法人并向社会公告。只核该法定后备程序的启动，受让人适格与实际公告另核。 | `art95_residual_transfer_established_iff`, `art95_residual_transfer_negated_iff` |

每组定理分别给出成立与否定的充要条件，其余输入为待核。必要条件中有一项被明确否定时，其他条件待核也不改变否定结果。备选条件中有一项成立时，其他条件待核也不改变成立结果。否定待核事实仍得到待核。

11 份类型化词表沿用相应判断的引文。Lean 核查 31 个词项的出处和解码。词表保留明示例举的开放性。例如，`art87ProfitRecipientTermsMap` 将“出资人”解码为 `.contributor`。

限本节明文路径。第94条第二款的撤销请求不类推到其他法人，对其他法人能否另循救济不作判断。特别法、决议效力与登记事实由外部核定。

[源码](../../../CnLaw/Semantics/CivilCommercial/GeneralProvisions/NonprofitLegalPersons.lean) · [覆盖登记](../../../data/semantic_coverage/civil-nonprofit-governance.json) · [专题算例](../../topics/civil-commercial/civil-nonprofit-governance.md)

本地全量变异生成 186 个候选，其中 21 个无效，165 个有效，有效变异全部拦截，存活 0 个。

```sh
python3 scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/GeneralProvisions/NonprofitLegalPersons.lean --max-mutants-per-module 0 --check-downstream --fail-on-survived
```
