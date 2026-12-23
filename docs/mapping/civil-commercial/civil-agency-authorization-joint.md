## 《民法典》第一百六十五至一百六十七条：委托授权形式、共同代理与违法代理连带责任

[《中华人民共和国民法典》](https://www.npc.gov.cn/npc/c30834/202006/75ba6483b8344591abd07917e1d25cc8.shtml)（2020-05-28 通过，2021-01-01 施行，`cn_03_001`）第一百六十五至一百六十七条：书面授权委托书的记载事项与签章、数人共同代理及当事人另有约定例外、代理事项违法或被代理人未反对时的连带责任。第161至164条及第168至173条相邻代理规则另核，本专题不重复。

模块 `CnLaw.Semantics.CivilCommercial.GeneralProvisions.AgencyAuthorizationJoint` · 命名空间 `CnLaw.Semantics.CivilCommercial.AgencyAuthorizationJoint`。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第一百六十五条 | 委托代理授权采用书面形式的，授权委托书应当载明代理人姓名或者名称、代理事项、权限和期限，并由被代理人签名或者盖章；未采用书面形式时本条书面记载要求不触发。第一分量记录书面形式是否触发，第二分量记录形式合规状态。采用书面形式时，任一要件明确缺失即不合规。未发现缺项且仍有要件待核时，合规性才待核。 | `art165_written_authorization_exact`, `art165_written_form_triggered_iff`, `art165_written_form_triggered_negated_iff`, `art165_written_compliance_iff`, `art165_written_compliance_negated_iff`, `art165_written_edges` |
| 第一百六十六条 | 数人为同一代理事项的代理人的，应当共同行使代理权；当事人另有约定的除外。仅在数人为同一事项代理人且当事人未另作约定时共同行使义务成立，明确不属于共同代理或已有相反约定时不成立，其余情形待核。 | `art166_joint_requirement_exact`, `art166_joint_requirement_iff`, `art166_joint_requirement_negated_iff`, `art166_joint_requirement_edges` |
| 第一百六十七条 | 代理人知道或者应当知道代理事项违法仍然实施代理行为，或者被代理人知道或者应当知道代理人的代理行为违法未作反对表示的，被代理人和代理人承担连带责任；两条路径任一成立即两者连带责任成立，两个责任分量始终一致。 | `art167_joint_liability_exact`, `art167_joint_liability_components_equal`, `art167_joint_liability_iff`, `art167_joint_liability_negated_iff`, `art167_joint_liability_edges` |

**未纳入本模块。** 第161至164条代理适用范围、效果归属及代理人不履职和恶意串通责任，第168条自己代理与双方代理、第169条转委托、第170条职务代理、第171条无权代理、第172条表见代理、第173条代理终止；以及授权是否必须采用书面形式、授权是否真实有效、各项记载与签章的具体认定、共同代理未共同行使的后果、代理事项是否违法、知道或者应当知道、反对表示、责任范围、内部份额及追偿等，由外部规范或审理者核定。

**适用说明。** 本模块区分第165条书面形式是否触发与书面授权是否合规，避免把未采用书面形式直接写成违反书面记载要求；第166条只核共同行使代理权义务的成立与当事人另有约定例外，不自行创设未共同行使的效力后果；第167条两条违法代理路径各自完整刻画并合并为连带责任，两个责任分量始终相同。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.GeneralProvisions.AgencyAuthorizationJoint`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）。`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/GeneralProvisions/AgencyAuthorizationJoint.lean --max-mutants-per-module 0 --check-downstream` 本地不限数量，共生成 30 个候选，2 个无效，28 个有效，拦截 28 个，存活 0 个。 公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/civil_code_general.md`；全国覆盖登记见 [`data/semantic_coverage/civil-agency-authorization-joint.json`](../../../data/semantic_coverage/civil-agency-authorization-joint.json)。
