## 《民法典》第一百八十三、一百八十五、一百八十七条：民事责任特别规则

[《中华人民共和国民法典》](https://www.npc.gov.cn/npc/c30834/202006/75ba6483b8344591abd07917e1d25cc8.shtml)（2020-05-28 通过，2021-01-01 施行，`cn_03_001`）第一百八十三条、第一百八十五条、第一百八十七条：保护他人民事权益受损时的侵权人责任与受益人补偿；侵害英雄烈士等的姓名、肖像、名誉、荣誉并损害社会公共利益的责任；同一行为下行政责任、刑事责任不影响民事责任及财产不足时民事责任的优先承担。第184条自愿紧急救助免责与第186条违约责任、侵权责任竞合另见既有模块，本专题不重复。

模块 `CnLaw.Semantics.CivilCommercial.GeneralProvisions.CivilLiabilitySpecialRules` · 命名空间 `CnLaw.Semantics.CivilCommercial.CivilLiabilitySpecialRules`。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第一百八十三条 | 因保护他人民事权益使自己受到损害的，侵权人承担民事责任，受益人可以给予适当补偿；没有侵权人、侵权人逃逸或者无力承担民事责任且受害人请求补偿的，受益人应当给予适当补偿。 | `art183_protective_rescue_exact`, `art183_tortfeasor_liability_iff`, `art183_tortfeasor_liability_negated_iff`, `art183_beneficiary_may_compensate_iff`, `art183_beneficiary_must_compensate_iff`, `art183_beneficiary_must_compensate_negated_iff`, `art183_edges` |
| 第一百八十五条 | 侵害英雄烈士等的姓名、肖像、名誉、荣誉四项中任一并损害社会公共利益的，应当承担民事责任；四项人格利益均未受侵害或已排除公共利益损害时不成立。两个要件均未被排除且至少一个待核时，责任才待核。 | `art185_hero_martyr_exact`, `art185_hero_martyr_iff`, `art185_hero_martyr_negated_iff`, `art185_edges` |
| 第一百八十七条 | 同一行为应承担民事责任的，承担行政责任或者刑事责任不影响民事责任；同时存在行政责任或刑事责任且财产不足以支付时，民事责任优先承担。 | `art187_civil_priority_exact`, `art187_civil_retained_iff`, `art187_civil_retained_negated_iff`, `art187_civil_priority_iff`, `art187_civil_priority_negated_iff`, `art187_edges` |

**未纳入本模块。** 保护他人民事权益的认定、侵权人是否承担民事责任、逃逸或无力承担的判断、受益人范围与补偿数额；英雄烈士等的主体范围、侵害行为与损害社会公共利益的认定、责任方式与范围；财产不足以支付的具体认定、行政责任与刑事责任范围、不同民事责任之间的顺位等，由外部规范或审理者核定。

**适用说明。** 本模块把第183条侵权人责任、受益人裁量补偿与应当补偿分列，明确应当补偿须同时具备没有侵权人、逃逸或无力承担之一及受害人请求；第185条将四项人格利益侵害作为选择结构并与损害社会公共利益合并；第187条区分民事责任不受行政、刑事责任影响与财产不足时民事责任优先承担。以上均不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.GeneralProvisions.CivilLiabilitySpecialRules`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）。`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/GeneralProvisions/CivilLiabilitySpecialRules.lean --max-mutants-per-module 0 --check-downstream` 本地不限数量，共生成 60 个候选，2 个无效，58 个有效，拦截 58 个，存活 0 个。此前 `4b1335f1` 的 CI 从 60 个候选中分层抽取 6 个，样本内拦截 6 个，存活 0 个。 公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/civil_code_general.md`；全国覆盖登记见 [`data/semantic_coverage/civil-liability-special-rules.json`](../../../data/semantic_coverage/civil-liability-special-rules.json)。
