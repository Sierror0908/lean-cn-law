## 《民法典》第一千一百七十三至一千一百七十五、一千一百七十八条：侵权责任的减轻与免责事由

[《中华人民共和国民法典》](https://www.npc.gov.cn/npc/c30834/202006/75ba6483b8344591abd07917e1d25cc8.shtml)（2020-05-28 通过，2021-01-01 施行，`cn_03_001`）第一千一百七十三条、第一千一百七十四条、第一千一百七十五条、第一千一百七十八条：被侵权人过错可以减轻责任；受害人故意致害时行为人不承担责任；损害因第三人造成时第三人承担侵权责任；其他法定免责或减责规定依照其规定。

模块 `CnLaw.Semantics.CivilCommercial.Tort.MitigationAndExemptions` · 命名空间 `CnLaw.Semantics.CivilCommercial.Tort.MitigationAndExemptions`。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第一千一百七十三条 | 被侵权人对同一损害的发生或者扩大有过错的，可以减轻侵权人责任；对发生或扩大任一有过错即产生减轻许可，二者均否定时无许可，没有成立项且至少一项待查时才待定。 | `art1173_mitigation_exact`, `art1173_mitigation_iff`, `art1173_mitigation_negated_iff`, `art1173_edges` |
| 第一千一百七十四条 | 损害因受害人故意造成的，行为人不承担责任；须受害人故意且损害系因该故意造成。 | `art1174_victim_intent_exact`, `art1174_victim_intent_iff`, `art1174_victim_intent_negated_iff`, `art1174_edges` |
| 第一千一百七十五条 | 损害因第三人造成的，第三人承担侵权责任；须有损害且损害系因第三人造成；不直接免除其他主体责任，其他责任路径另行判断。 | `art1175_third_party_exact`, `art1175_third_party_iff`, `art1175_third_party_negated_iff`, `art1175_edges` |
| 第一千一百七十八条 | 本法和其他法律对不承担责任或者减轻责任另有规定的，依照其规定；两个分量分别记录法定免责规定与法定减责规定是否适用。 | `art1178_statutory_defences_exact`, `art1178_exemption_iff`, `art1178_exemption_negated_iff`, `art1178_mitigation_iff`, `art1178_mitigation_negated_iff`, `art1178_edges` |

**未纳入本模块。** 被侵权人过错、同一损害、受害人故意、第三人原因及其他法定免责减责规定的具体认定与因果关系；减轻幅度、与其他责任路径的关系及具体法律条文内容由外部规范或审理者核定。

**适用说明。** 第1173条只核减轻侵权人责任的许可前提；第1174条要求受害人故意与因果关系；第1175条只确定第三人责任路径，不自行排除其他主体责任；第1178条将其他法定免责与法定减责规定分列。以上均不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.Tort.MitigationAndExemptions`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）。`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Tort/MitigationAndExemptions.lean --max-mutants-per-module 0 --check-downstream` 本地不限数量，共生成 23 个候选，0 个无效，23 个有效，拦截 23 个，存活 0 个。 公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/civil_code_tort.md`；全国覆盖登记见 [`data/semantic_coverage/civil-tort-mitigation-exemptions.json`](../../../data/semantic_coverage/civil-tort-mitigation-exemptions.json)。
