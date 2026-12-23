## 《刑法》第二十一条：紧急避险的成立、过当与特定责任人员排除

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二十一条：为避免正在发生的危险不得已采取紧急避险造成损害的不负刑事责任；超过必要限度造成不应有损害的应当负刑事责任，但是应当减轻或者免除处罚；职务上、业务上负有特定责任的人不适用第一款关于避免本人危险的规定。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.Necessity` · 命名空间 `CnLaw.Semantics.CriminalNecessity`。与第20条正当防卫专题互补，不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第二十一条第一款、第二款、第三款（正当避险） | 保护国家、公共利益、本人或他人的人身、财产和其他权利；危险正在发生；不得已；造成损害；且“超过必要限度”与“造成不应有的损害”中至少一项明确为否；又不属于特定责任人员为避免本人危险。全部满足时不负刑事责任。 | `art21_justification_iff`, `art21_justification_negated_iff`, `art21_justification_edges`, `art21_excess_undetermined_edges`, `art21_excess_general_classification`, `art21_beyond_without_undue_remains_justified` |
| 第二十一条第二款（过当避险） | 具备避险基本要素，超过必要限度且造成不应有的损害，且不属于特定责任人员为避免本人危险的，应当负刑事责任。 | `art21_excessive_liability_iff`, `art21_excessive_liability_negated_iff`, `art21_excessive_edges` |
| 第二十一条第二款（处罚范围） | 过当紧急避险应当负刑事责任，并应当在减轻处罚或者免除处罚之间选择；第二款未列从轻处罚。过当责任待核时，减轻与免除两项均待核。 | `art21_excessive_disposition_iff`, `art21_excessive_disposition_exact` |
| 正当与过当互斥 | 同一事实输入下，正当紧急避险的不负刑事责任与过当紧急避险的刑事责任不能同时成立。 | `art21_justification_not_excessive` |
| 第二十一条第三款 | 职务上、业务上负有特定责任的人，为避免本人危险时，不适用第一款关于避免本人危险的规定；两项须同时成立。 | `art21_special_duty_iff`, `art21_special_duty_negated_iff`, `art21_special_duty_edges` |

正当避险、过当责任和特定责任人员排除各有一对充要条件，分别刻画成立和否定。其余情形均待核。四项基本要素成立且第三款排除明确不触发时，超限和不应有损害两项均待核，或一项成立、另一项待核，正当避险与过当责任就都待核。

**未纳入本模块。** 危险来源与危险是否正在发生的具体判断、保护利益的衡量、“不得已”与“必要限度”的具体标准、“职务上、业务上负有特定责任的人”的职业范围、损害对象是否限于第三人、避险行为与正当防卫的竞合，以及个案裁量均由外部规范或事实核定。

**适用说明。** 模型把第二款的“超过必要限度”与“造成不应有的损害”作为两个独立要件，只有二者同时成立才进入过当责任；一项明确否定即可排除过当，仅一项未定且另一项成立时仍待核；仅超过必要限度但未造成不应有损害的，仍不落入第二款（见 `art21_beyond_without_undue_remains_justified`）。过当避险的处罚范围只列减轻与免除，未把从轻写入第二款；特定责任人员排除只针对“避免本人危险”，不扩张到避免他人危险；将第三款障碍延及第二款属于本模型的体系解释，混合目的由外部认定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.Necessity`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）。`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/Necessity.lean --max-mutants-per-module 0 --check-downstream` 本地不限数量，共生成 60 个候选，2 个无效，58 个有效，拦截 58 个，存活 0 个。 公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/criminal_law_general.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-necessity.json`](../../../data/semantic_coverage/criminal-necessity.json)。
