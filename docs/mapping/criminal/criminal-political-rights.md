## 《刑法》第五十四至五十八条：剥夺政治权利的范围、期限与执行

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第五十四条至第五十八条：剥夺政治权利的四项权利范围、一般期限与管制附加期限、危害国家安全罪犯应当附加/严重破坏社会秩序罪犯可以附加/独立适用依据、死刑无期徒刑终身剥夺与减刑后改期、附加刑期起算与主刑执行期间效力、执行期间监督管理与禁止行使权利。

模块 `CnLaw.Semantics.Criminal.Sentencing.PoliticalRights` · 命名空间 `CnLaw.Semantics.CriminalPoliticalRights`。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第五十四条 | 剥夺政治权利包括选举权和被选举权、言论出版集会结社游行示威自由的权利、担任国家机关职务的权利、担任国有公司企业事业单位和人民团体领导职务的权利四项；逐项枚举映射已登记。 | `political_rights_exact` |
| 第五十五条第一款 | 除第五十七条规定的情形外，剥夺政治权利期限为一年以上五年以下（12至60个月，含端点）；属于第五十七条情形时本款不适用。 | `art55_general_term_iff`, `art55_general_term_edges` |
| 第五十五条第二款 | 判处管制附加剥夺政治权利的，剥夺政治权利期限须与管制期限相等并同时执行；期限不等或未同时执行即不符合。 | `art55_control_attachment_iff`, `art55_control_attachment_edges` |
| 第五十六条第一款 | 危害国家安全罪犯应当附加剥夺政治权利；故意杀人、强奸、放火、爆炸、投毒、抢劫等严重破坏社会秩序罪犯可以附加；前一分量记录应当附加，后一分量记录可以附加的许可范围。 | `art56_attachment_iff`, `art56_attachment_exact`, `art56_national_security_undetermined`, `art56_attachment_edges` |
| 第五十六条第二款 | 独立适用剥夺政治权利须依照本法分则规定；分则具体条文授权时独立适用依据才成立。 | `art56_independent_iff`, `art56_independent_edges` |
| 第五十七条第一款 | 被判处死刑或者无期徒刑的犯罪分子，应当剥夺政治权利终身；死刑、无期徒刑任一成立即触发。 | `art57_life_iff` |
| 第五十七条第二款 | 死刑缓期执行减为有期徒刑或者无期徒刑减为有期徒刑时，附加剥夺政治权利期限改为三年以上十年以下（36至120个月，含端点）。 | `art57_commuted_term_iff`, `art57_commuted_term_edges` |
| 第五十八条第一款 | 附加剥夺政治权利刑期从徒刑、拘役执行完毕之日或者假释之日起计算；从假释起算取假释日，否则取执行完毕日；起算路径未定且两日相同时可确定，两日不同时起算日未定。剥夺政治权利效力当然施用于主刑执行期间。 | `art58_start_day_iff`, `art58_effect_during_main_iff` |
| 第五十八条第二款 | 执行期间应当遵守法律、行政法规和国务院公安部门有关监督管理规定并服从监督，不得行使第五十四条规定的各项权利；两项义务任一不满足即不符合。 | `art58_compliance_iff`, `art58_compliance_exact`, `art58_compliance_negated_iff`, `art58_compliance_edges` |

**未纳入本模块。** 具体罪名认定、是否属于“等严重破坏社会秩序”的兜底范围、分则独立适用剥夺政治权利的具体罪名、死刑立即执行/死缓的认定、主刑执行完毕日与假释日的认定、缓刑或管制附加剥夺政治权利的衔接、监督管理规定的具体内容、违反义务的法律后果与个案裁量，均由外部规范或事实核定。

**适用说明。** 第五十五条一般期限以第五十七条情形为例外；第五十六条将“应当附加”与“可以附加”分列，未把可以附加写成必须；第五十八条起算日以日序号表示，不自行换算日历；第五十八条第二款区分“应当遵守并服从监督”与“不得行使第五十四条权利”两项义务。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.Sentencing.PoliticalRights`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）。`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/Sentencing/PoliticalRights.lean --max-mutants-per-module 0 --check-downstream` 本地不限数量，共生成 73 个候选，0 个无效，73 个有效，拦截 73 个，存活 0 个。 公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/criminal_law_general.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-political-rights.json`](../../../data/semantic_coverage/criminal-political-rights.json)。
