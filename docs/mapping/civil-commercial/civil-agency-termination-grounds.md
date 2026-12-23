## 《民法典》第一百七十三、一百七十五条：委托代理与法定代理的终止事由

[《中华人民共和国民法典》](https://www.npc.gov.cn/npc/c30834/202006/75ba6483b8344591abd07917e1d25cc8.shtml)（2020-05-28 通过，2021-01-01 施行，`cn_03_001`）第一百七十三条、第一百七十五条：委托代理终止的五类事由；法定代理终止的四类事由。被代理人死亡后代理行为是否有效（第174条）另见既有 `AgencyAfterDeath` 专题，本模块只核终止事由本身，不重复死亡后效力判断。

模块 `CnLaw.Semantics.CivilCommercial.GeneralProvisions.AgencyTerminationGrounds` · 命名空间 `CnLaw.Semantics.CivilCommercial.AgencyTerminationGrounds`。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第一百七十三条（委托代理终止事由） | 委托代理因代理期限届满或代理事务完成、被代理人取消委托或代理人辞去委托、代理人丧失民事行为能力、代理人或被代理人死亡、作为代理人或被代理人的法人或非法人组织终止五类事由之一而终止；任一成立即终止，全部否定时不终止，待查且无成立项时保持待定。 | `art173_grounds_exact`, `art173_termination_exact`, `art173_termination_iff`, `art173_termination_negated_iff`, `art173_edges` |
| 第一百七十五条（法定代理终止事由） | 法定代理因被代理人取得或恢复完全民事行为能力、代理人丧失民事行为能力、代理人或被代理人死亡、法律规定的其他情形四类之一而终止；任一成立即终止，全部否定时不终止，待查且无成立项时保持待定。 | `art175_grounds_exact`, `art175_termination_exact`, `art175_termination_iff`, `art175_termination_negated_iff`, `art175_edges` |

**未纳入本模块。** 各终止事由的具体事实认定、代理终止的具体时间点、被代理人死亡后代理行为效力（第174条）及法人、非法人组织终止的参照适用、法定代理中“法律规定的其他情形”的具体范围，由外部规范、既有专题或审理者核定。

**适用说明。** 本模块将委托代理与法定代理的终止事由分别枚举并逐项合并为终止状态：委托代理五类事由内部包含期限届满/事务完成、取消/辞去等并列选项；法定代理四类事由包含开放的其他法定情形。死亡作为终止事由之一被保留，但死亡后代理行为是否有效不在此重复判断。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.GeneralProvisions.AgencyTerminationGrounds`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）。`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/GeneralProvisions/AgencyTerminationGrounds.lean --max-mutants-per-module 0 --check-downstream` 本地不限数量，共生成 10 个候选，0 个无效，10 个有效，拦截 10 个，存活 0 个。 公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/civil_code_general.md`；全国覆盖登记见 [`data/semantic_coverage/civil-agency-termination-grounds.json`](../../../data/semantic_coverage/civil-agency-termination-grounds.json)。
