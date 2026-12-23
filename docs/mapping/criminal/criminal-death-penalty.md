## 《刑法》第四十八至五十一条：死刑适用、死缓变更与期间起算

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四十八条至第五十一条：死刑适用条件、死缓适用与核准路径、不适用死刑的主体、死缓期间的结果变更与限制减刑、死缓期间及减为有期徒刑刑期的起算。

模块 `CnLaw.Semantics.Criminal.Sentencing.DeathPenalty` · 命名空间 `CnLaw.Semantics.CriminalDeathPenalty`。与既有 `CommutationParole`（第78、79、81条最低实际执行刑期与假释）互补，不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第四十八条第一款（死刑适用） | 死刑只适用于罪行极其严重的犯罪分子；不是必须立即执行的，可以判处死刑同时宣告缓期二年执行。 | `art48_death_eligibility_iff`, `art48_reprieve_permitted_iff` |
| 第四十八条第二款（核准路径） | 死刑立即执行除依法由最高人民法院判决外，须报请最高人民法院核准；死缓可以由高级人民法院判决或者核准。 | `art48_approval_routes_iff`, `art48_approval_edges` |
| 第四十九条（不适用死刑） | 犯罪时不满十八周岁、审判时怀孕的妇女不适用死刑；审判时已满七十五周岁的人不适用死刑，但以特别残忍手段致人死亡的除外。 | `art49_death_penalty_bar_iff`, `art49_death_penalty_bar_edges` |
| 第五十条第一款（死缓变更） | 死缓期间没有故意犯罪且二年期满的减为无期徒刑；确有重大立功且二年期满的减为二十五年有期徒刑；故意犯罪情节恶劣的报请最高人民法院核准后执行死刑；故意犯罪后已依法确定不予执行死刑的重新计算死缓期间（待核准时重算未定；已核准应执行但尚未执行时不能重算）。 | `art50_outcome_iff`, `art50_outcome_edges`, `art50_recalculation_exact`, `art50_recalculation_stage_edges` |
| 第五十条第二款（限制减刑） | 被判处死缓的累犯，以及因故意杀人、强奸、抢劫、绑架、放火、爆炸、投放危险物质或者有组织的暴力性犯罪被判死缓的，人民法院可以根据犯罪情节等同时决定限制减刑。 | `art50_restriction_iff`, `art50_restriction_edges` |
| 第五十一条（期间起算） | 死刑缓期执行期间从判决确定之日起计算；死缓减为有期徒刑的刑期从死缓期满之日起计算。 | `art51_reprieve_start_iff`, `art51_reduced_term_start_iff`, `art51_start_edges` |

**未纳入本模块。** “罪行极其严重”“不是必须立即执行”的具体标准、应当判处死刑的判断、最高人民法院核准程序与高级人民法院死缓核准权限、怀孕及已满七十五周岁的认定时点、特别残忍手段致人死亡的认定、死缓期间故意犯罪/情节恶劣/重大立功的认定、限制减刑的裁量、判决确定日与死缓期满日的确定、死刑执行程序及与前科、数罪并罚等衔接，均由外部规范或事实核定。

**适用说明。** 模型把第48条死刑适用与死缓适用分开记录，死缓为“可以”而非应当；第49条把不满18周岁、怀孕、年满75周岁并排除特别残忍手段致死合并为不适用死刑条件；第50条四个分量分别记录减为无期徒刑、减为二十五年有期徒刑、报请执行死刑与重新计算期间，并将重大立功减刑置于没有故意犯罪且二年期满的路径下（该解释前提见假设）；第50条重算分支区分程序决定与执行事实：待核准时未定，确定不予执行时成立，已核准应执行但尚未执行时否定；第51条以日序号核对起算日。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.Sentencing.DeathPenalty`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）。`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/Sentencing/DeathPenalty.lean --max-mutants-per-module 0 --check-downstream` 本地不限数量，共生成 83 个候选，9 个无效，74 个有效，拦截 74 个，存活 0 个。 公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/criminal_law_general.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-death-penalty.json`](../../../data/semantic_coverage/criminal-death-penalty.json)。
