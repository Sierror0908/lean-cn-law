## 《民法典》第一百六十一至一百六十四条：代理适用范围、代理效果归属与代理人责任

[《中华人民共和国民法典》](https://www.npc.gov.cn/npc/c30834/202006/75ba6483b8344591abd07917e1d25cc8.shtml)（2020-05-28 通过，2021-01-01 施行，`cn_03_001`）第一百六十一至一百六十四条：可以通过代理人实施民事法律行为及本人亲自实施例外；代理人在代理权限内以被代理人名义实施民事法律行为的效果归属；委托代理与法定代理的代理权依据；代理人不履行或者不完全履行职责的民事责任及代理人和相对人恶意串通时的连带责任。第168条自己代理、第169条转委托、第171条无权代理、第172条表见代理等相邻模块另核，本专题不重复。

模块 `CnLaw.Semantics.CivilCommercial.GeneralProvisions.AgencyGeneralRules` · 命名空间 `CnLaw.Semantics.CivilCommercial.AgencyGeneralRules`。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第一百六十一条第二款（本人亲自实施要求） | 依照法律规定、当事人约定或者民事法律行为性质，应当由本人亲自实施的民事法律行为，不得代理；三类事由任一成立即触发，全部否定时才不触发，存在待查且无成立项时保持待定。 | `art161_personal_required_exact`, `art161_personal_required_iff`, `art161_personal_required_negated_iff`, `art161_scope_edges` |
| 第一百六十一条第一、二款（代理许可） | 不存在三类本人亲自实施事由时，民事主体可以通过代理人实施民事法律行为；与本人亲自实施要求在强三值逻辑下精确互补。 | `art161_agency_permitted_exact`, `art161_agency_permitted_iff`, `art161_agency_permitted_negated_iff`, `art161_permitted_iff_not_required`, `art161_scope_edges` |
| 第一百六十二条 | 第162条要求事项允许代理、行为在代理权限内、代理人以被代理人名义实施。三项都成立才直接对被代理人发生效力。任一项被否定就排除本条的直接归属。只有没有否定项且至少一项待核时，结论才待核。 | `art162_effect_attribution_exact`, `art162_effect_attribution_iff`, `art162_effect_attribution_negated_iff`, `art162_effect_edges` |
| 第一百六十三条（代理类型） | 代理包括委托代理和法定代理两类；以枚举及映射固定两类范围。 | `art163_agency_kinds_exact` |
| 第一百六十三条（代理权依据） | 委托代理人按照被代理人的委托行使代理权；法定代理人依照法律规定行使代理权；异类依据不能互相替代，依据待查时保持待定。 | `art163_authority_basis_exact`, `art163_authority_basis_iff`, `art163_authority_basis_negated_iff`, `art163_authority_edges` |
| 第一百六十四条第一款（不履行或不完全履职责任） | 第164条第1款要求代理人不履行或不完全履行职责，并因此造成被代理人损害。任一失职事由及其致损成立即承担民事责任，另一事由被否定或待核均不影响结论。两种失职均被排除，或已排除失职致损时，本款责任不成立。其余情形待核。 | `art164_breach_liability_exact`, `art164_breach_liability_iff`, `art164_breach_liability_negated_iff`, `art164_breach_edges` |
| 第一百六十四条第二款（恶意串通连带责任） | 代理人和相对人恶意串通并损害被代理人合法权益的，代理人和相对人均承担连带责任；两个责任分量始终一致。 | `art164_joint_liability_exact`, `art164_joint_liability_components_equal`, `art164_joint_liability_iff`, `art164_joint_liability_negated_iff`, `art164_joint_liability_edges` |

**未纳入本模块。** 委托授权委托书的记载事项（第165条）、数人共同代理（第166条）、违法代理事项的连带责任（第167条）、自己代理与双方代理（第168条）、转委托（第169条）、职务代理（第170条）、无权代理（第171条）、表见代理（第172条）、代理终止（第173条），以及具体行为是否属于三类本人亲自实施事由、代理权具体范围与期限、损害数额、责任范围、恶意串通的认定、内部份额与追偿等，由外部规范或审理者核定。

**适用说明。** 本模块把第161条的一般许可与三类本人亲自实施例外分开，并证明二者在成立、否定与待定三态下互补；第162条只核权限内并以被代理人名义实施时的直接效果归属，不把表见代理、间接代理或职务代理混入；第163条区分委托授权与法律规定两类依据，不允许以异类依据替代；第164条区分不履行或不完全履职的民事责任与恶意串通的连带责任。以上均不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.GeneralProvisions.AgencyGeneralRules`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）。`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/GeneralProvisions/AgencyGeneralRules.lean --max-mutants-per-module 0 --check-downstream` 本地不限数量，共生成 41 个候选，0 个无效，41 个有效，拦截 41 个，存活 0 个。 公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/civil_code_general.md`；全国覆盖登记见 [`data/semantic_coverage/civil-agency-general-rules.json`](../../../data/semantic_coverage/civil-agency-general-rules.json)。
