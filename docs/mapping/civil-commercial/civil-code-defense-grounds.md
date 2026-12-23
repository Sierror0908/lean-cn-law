## 《民法典》第一百八十至一百八十二条：不可抗力、正当防卫与紧急避险

[《中华人民共和国民法典》](https://www.npc.gov.cn/npc/c30834/202006/75ba6483b8344591abd07917e1d25cc8.shtml)（2020-05-28 通过，2021-01-01 施行，`cn_03_001`）第一百八十至一百八十二条：不可抗力的构成与免责、正当防卫及过当责任、紧急避险引起的险情引发人责任、自然原因下的免责与适当补偿以及紧急避险过当或措施不当的适当责任。

模块 `CnLaw.Semantics.CivilCommercial.GeneralProvisions.CivilCodeDefenses` · 命名空间 `CnLaw.Semantics.CivilCommercial.CivilCodeDefenses`。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第一百八十条（不可抗力） | 不可抗力须同时具备客观情况、不能预见、不能避免且不能克服；因不可抗力不能履行民事义务且法律未另作规定的，不承担民事责任。任一要素被否定即排除不可抗力。只有四项要素均未被排除且至少一项待核时，不可抗力才待核。 | `art180_force_majeure_exact`, `art180_force_majeure_iff`, `art180_force_majeure_negated_iff`, `art180_exemption_iff`, `art180_exemption_negated_iff`, `art180_edges` |
| 第一百八十一条（正当防卫） | 因正当防卫造成损害且未超过必要限度或未造成不应有损害的，不承担民事责任；超过必要限度并造成不应有损害的，正当防卫人承担适当民事责任；两分量互斥。 | `art181_self_defense_exact`, `art181_no_liability_iff`, `art181_excessive_liability_iff`, `art181_mutual_exclusion`, `art181_edges` |
| 第一百八十二条（紧急避险） | 四个分量依次记录引起险情人的责任、紧急避险人的适当责任、紧急避险人不承担责任、自然原因下可以给予适当补偿；紧急避险人适当责任须措施不当或超过必要限度并造成不应有损害；自然原因下的免责与补偿以不落入第三款适当责任为前提。 | `art182_necessity_liability_exact`, `art182_danger_creator_iff`, `art182_danger_creator_negated_iff`, `art182_actor_liability_iff`, `art182_actor_no_liability_iff`, `art182_actor_no_liability_negated_iff`, `art182_natural_compensation_iff`, `art182_edges` |

**未纳入本模块。** 不可抗力四个要素的具体认定、不能履行与不可抗力之间的因果、法律另有规定的具体内容；正当防卫的防卫意图与必要限度、损害程度与“适当”责任幅度；紧急避险危险来源、措施是否适当、是否超过必要限度、损害与补偿数额、第三人过错及多主体责任分配等，由外部规范或审理者核定。

**适用说明。** 本模块将不可抗力成立、不能履行和法律另有规定分别写入免责条件；第181条将正当防卫不承担责任与过当适当责任互为对照并证明互斥；第182条将引起险情人责任、紧急避险人适当责任、紧急避险人不承担责任与自然原因下适当补偿分列，明确自然原因免责与补偿以不落入第三款适当责任为前提。以上均不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.GeneralProvisions.CivilCodeDefenses`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）。`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/GeneralProvisions/CivilCodeDefenses.lean --max-mutants-per-module 0 --check-downstream` 本地不限数量，共生成 73 个候选，4 个无效，69 个有效，拦截 69 个，存活 0 个。 公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/civil_code_general.md`；全国覆盖登记见 [`data/semantic_coverage/civil-code-defense-grounds.json`](../../../data/semantic_coverage/civil-code-defense-grounds.json)。
