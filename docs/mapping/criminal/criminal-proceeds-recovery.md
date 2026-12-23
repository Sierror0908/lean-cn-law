## 《刑法》第三十六、六十四条：被害人赔偿优先与违法所得追缴退赔

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三十六条、第六十四条：因犯罪行为使被害人遭受经济损失的应当根据情况判处赔偿经济损失；承担民事赔偿责任同时被判处罚金而财产不足以全部支付，或者被判处没收财产的，应当先承担对被害人的民事赔偿责任；违法所得的一切财物应当追缴或者责令退赔，被害人的合法财产应当及时返还，违禁品和供犯罪所用的本人财物应当予以没收，没收的财物和罚金一律上缴国库，不得挪用和自行处理。

模块 `CnLaw.Semantics.Criminal.Sentencing.ProceedsRecovery` · 命名空间 `CnLaw.Semantics.CriminalProceedsRecovery`。与既有 `CriminalFine`（第52、53条）、`CriminalConfiscation`（第59、60条）互补，不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第三十六条第一款 | 因犯罪行为使被害人遭受经济损失的，除依法给予刑事处罚外，还应当根据情况判处赔偿经济损失；损失事实成立即产生赔偿判处义务。 | `art36_compensation_iff` |
| 第三十六条第二款 | 承担民事赔偿责任，同时被判处罚金且财产不足以全部支付，或者被判处没收财产的，应当先承担对被害人的民事赔偿责任；仅罚金但财产足够且无没收财产时不触发本条优先。 | `art36_civil_priority_iff`, `art36_civil_priority_exact`, `art36_civil_priority_negated_iff`, `art36_civil_priority_edges` |
| 第六十四条前段 | 违法所得的一切财物应当追缴或者责令退赔；被害人的合法财产应当及时返还；违禁品或者供犯罪所用的本人财物应当予以没收。三个分量分别记录三项处理义务，可同时成立。 | `art64_disposition_iff`, `art64_disposition_exact`, `art64_disposition_negated_iff`, `art64_disposition_edges`, `art64_confiscation_undetermined_edges`, `art64_illegal_gain_and_victim_return_coexist` |
| 第六十四条后段 | 没收的财物和罚金一律上缴国库，不得挪用和自行处理；属于该标的、已上缴且未挪用未自行处理的，遵守本句。 | `art64_treasury_compliance_iff`, `art64_treasury_compliance_exact`, `art64_treasury_compliance_negated_iff`, `art64_treasury_compliance_edges` |

**未纳入本模块。** 第36条“根据情况”的赔偿范围与数额（直接损失、间接损失、精神损害等）、刑事附带民事诉讼与另行民事诉讼衔接、第64条违法所得范围（孳息、收益、转化物、混合财产）、追缴与责令退赔的选择、退赔范围、善意第三人权利、被害人合法财产返还程序、违禁品及供犯罪所用本人财物的具体认定、上缴期限机关、罚金执行程序与违反义务后果、与其他民事债权的竞合及个案裁量。

**适用说明。** 第36条第二款将“同时被判处罚金且财产不足以全部支付”与“被判处没收财产”作为两条并列触发路径；第64条前段把追缴/责令退赔、返还、没收分列，允许同一财物同时触发不同义务而不自行确定先后；第64条后段以“上缴国库且未挪用未自行处理”刻画合规。第64条对犯罪工具的没收不能自动给第36条第二款的没收财产刑事实赋真，二者由不同事实字段输入。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.Sentencing.ProceedsRecovery`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）。`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/Sentencing/ProceedsRecovery.lean --max-mutants-per-module 0 --check-downstream` 本地不限数量，共生成 37 个候选，1 个无效，36 个有效，拦截 36 个，存活 0 个。 公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/criminal_law_general.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-proceeds-recovery.json`](../../../data/semantic_coverage/criminal-proceeds-recovery.json)。
