## 《民法典》第一百七十七、一百七十八条：按份责任与连带责任

[《中华人民共和国民法典》](https://www.npc.gov.cn/npc/c30834/202006/75ba6483b8344591abd07917e1d25cc8.shtml)（2020-05-28 通过，2021-01-01 施行，`cn_03_001`）第一百七十七、一百七十八条：按份责任的相应责任与平均责任分配规则；连带责任的法定或约定依据、权利人请求部分或全部连带责任人承担、责任份额确定、难以确定时平均承担以及超额承担后的追偿权。

模块 `CnLaw.Semantics.CivilCommercial.GeneralProvisions.CivilJointSeveralLiability` · 命名空间 `CnLaw.Semantics.CivilCommercial.CivilJointSeveralLiability`。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第一百七十七条（按份责任） | 二人以上依法承担按份责任的，能够确定责任大小的各自承担相应责任，难以确定责任大小的平均承担责任；两项分配规则在按份责任成立时互补。 | `art177_several_allocation_exact`, `art177_proportional_rule_iff`, `art177_proportional_rule_negated_iff`, `art177_equal_rule_iff`, `art177_equal_rule_negated_iff`, `art177_rules_complementary`, `art177_edges` |
| 第一百七十八条第三款（连带责任依据） | 连带责任由法律规定或者当事人约定，并须二人以上主体；法律规定或约定任一成立且主体为二人以上时连带责任成立。 | `art178_joint_basis_exact`, `art178_joint_basis_iff`, `art178_joint_basis_negated_iff`, `art178_joint_basis_edges` |
| 第一百七十八条第一、二款（请求、份额与追偿） | 连带责任成立时权利人可请求部分或全部连带责任人承担；责任大小能够确定的按各自责任大小确定份额，难以确定的平均承担；实际承担超过自己责任份额的有权向其他连带责任人追偿。 | `art178_joint_effects_exact`, `art178_claim_part_or_all_iff`, `art178_claim_part_or_all_negated_iff`, `art178_share_by_size_iff`, `art178_equal_share_iff`, `art178_recourse_iff`, `art178_recourse_negated_iff`, `art178_edges` |

**未纳入本模块。** 按份责任、连带责任的具体发生依据与适用范围，责任大小的具体计算、份额比例、实际支付数额、追偿范围、内部关系及与外部债权人、保证或其他责任的衔接，由外部规范或审理者核定。

**适用说明。** 第177条将“能够确定责任大小”的相应责任规则与“难以确定责任大小”的平均责任规则分列，并证明按份责任成立时两项规则互补；第178条将连带责任的法定或约定依据与二人以上主体前提合并，并将请求部分或全部承担、按责任大小确定份额、平均承担与超额追偿分别建模。以上均不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.GeneralProvisions.CivilJointSeveralLiability`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）。`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/GeneralProvisions/CivilJointSeveralLiability.lean --max-mutants-per-module 0 --check-downstream` 本地不限数量，共生成 47 个候选，0 个无效，47 个有效，拦截 47 个，存活 0 个。 公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/civil_code_general.md`；全国覆盖登记见 [`data/semantic_coverage/civil-joint-several-liability.json`](../../../data/semantic_coverage/civil-joint-several-liability.json)。
