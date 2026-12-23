## 《民法典》第一百七十六、一百七十九条：民事义务依据与民事责任承担方式

[《中华人民共和国民法典》](https://www.npc.gov.cn/npc/c30834/202006/75ba6483b8344591abd07917e1d25cc8.shtml)（2020-05-28 通过，2021-01-01 施行，`cn_03_001`）第一百七十六条、第一百七十九条：民事主体依照法律规定或者当事人约定履行民事义务、承担民事责任；承担民事责任的十一种主要方式；法律规定惩罚性赔偿的依照其规定；本条责任方式可以单独适用或合并适用。既有物业服务与妨害排除专题引用第179条作为辅助来源，本模块只作一般规则枚举与适用方式建模，不重复具体判断。

模块 `CnLaw.Semantics.CivilCommercial.GeneralProvisions.CivilLiabilityGeneralForms` · 命名空间 `CnLaw.Semantics.CivilCommercial.CivilLiabilityGeneralForms`。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第一百七十六条（民事义务依据） | 民事主体依照法律规定或者按照当事人约定履行民事义务、承担民事责任；法律规定与当事人约定任一成立即有义务依据，均否定则无本条依据，存在待查且无成立项时保持待定。 | `art176_obligation_basis_exact`, `art176_obligation_basis_iff`, `art176_obligation_basis_negated_iff`, `art176_edges` |
| 第一百七十九条第一款（责任方式枚举） | 承担民事责任的方式主要有停止侵害、排除妨碍、消除危险、返还财产、恢复原状、修理重作更换、继续履行、赔偿损失、支付违约金、消除影响恢复名誉、赔礼道歉十一项；以枚举与映射固定。 | `art179_methods_exact` |
| 第一百七十九条第二款（惩罚性赔偿） | 法律规定惩罚性赔偿的，依照其规定；本模型只核法定依据是否存在，不自行创设惩罚性赔偿或计算数额。 | `art179_punitive_basis_exact`, `art179_punitive_basis_iff`, `art179_punitive_basis_negated_iff`, `art179_punitive_edges` |
| 第一百七十九条第三款（单独或合并适用） | 第179条所列责任方式可以单独适用，也可以合并适用；空列表不产生适用，非空列表（一项或多项）符合适用方式要求，但不推定各责任方式实体成立。 | `art179_method_selection_exact`, `art179_method_selection_iff`, `art179_method_selection_negated_iff`, `art179_edges` |

**未纳入本模块。** 具体民事义务的内容、是否履行或违反义务、损害与责任范围；各责任方式的实体构成、是否应予支持及执行方式；惩罚性赔偿的具体法定条件、计算基数、倍数与上限；物业服务、妨害排除等具体场景判断由外部规范或审理者核定。

**适用说明。** 第176条只核民事义务的法定或约定依据；第179条分别核十一种责任方式的枚举、惩罚性赔偿的法定依据以及单独或合并适用的方式要求；合并适用不等于任一责任方式当然成立。以上均不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.GeneralProvisions.CivilLiabilityGeneralForms`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）。`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/GeneralProvisions/CivilLiabilityGeneralForms.lean --max-mutants-per-module 0 --check-downstream` 本地不限数量，共生成 17 个候选，0 个无效，17 个有效，拦截 17 个，存活 0 个。 公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/civil_code_general.md`；全国覆盖登记见 [`data/semantic_coverage/civil-liability-general-forms.json`](../../../data/semantic_coverage/civil-liability-general-forms.json)。
