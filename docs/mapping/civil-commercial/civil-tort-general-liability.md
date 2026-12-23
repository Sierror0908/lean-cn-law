## 《民法典》第一千一百六十五至一千一百六十七条：过错责任、无过错责任与预防性侵权责任

[《中华人民共和国民法典》](https://www.npc.gov.cn/npc/c30834/202006/75ba6483b8344591abd07917e1d25cc8.shtml)（2020-05-28 通过，2021-01-01 施行，`cn_03_001`）第一千一百六十五至一千一百六十七条：一般过错责任与法定过错推定；法定无过错责任；侵权行为危及人身、财产安全时的预防性侵权责任。

模块 `CnLaw.Semantics.CivilCommercial.Tort.GeneralLiabilityRules` · 命名空间 `CnLaw.Semantics.CivilCommercial.Tort.GeneralLiabilityRules`。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第一千一百六十五条 | 一般过错责任须有过错、侵害他人民事权益并造成损害；法定过错推定路径须有法律规定推定过错、行为人不能证明自己没有过错、侵害民事权益并造成损害；两个分量分别记录。 | `art1165_fault_liability_exact`, `art1165_ordinary_fault_iff`, `art1165_ordinary_fault_negated_iff`, `art1165_presumed_fault_iff`, `art1165_presumed_fault_negated_iff`, `art1165_edges` |
| 第一千一百六十六条 | 行为人造成他人民事权益损害，且法律规定不论有无过错应承担侵权责任的，无过错责任成立；不以过错为要件。 | `art1166_no_fault_exact`, `art1166_no_fault_iff`, `art1166_no_fault_negated_iff`, `art1166_edges` |
| 第一千一百六十七条 | 侵权行为与危及他人人身或财产安全须同时成立，方可依本条请求停止侵害、排除妨碍、消除危险等。侵权行为待查时，危险已排除则为否，危险已确认则待核。 | `art1167_preventive_claim_exact`, `art1167_preventive_claim_iff`, `art1167_preventive_claim_negated_iff`, `art1167_edges` |

**未纳入本模块。** 过错、侵害民事权益、损害与因果关系的具体认定，法定过错推定与无过错责任的具体法律条文、免责事由，危及人身财产安全的具体判断及停止侵害、排除妨碍、消除危险等措施的适用与执行，由外部规范或审理者核定。

**适用说明。** 本模块区分一般过错责任与法定过错推定两条路径；无过错责任须有法律明确规定；预防性侵权责任以侵权行为危及人身财产安全为前提，不要求已造成实际损害。以上均不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.Tort.GeneralLiabilityRules`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）。`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Tort/GeneralLiabilityRules.lean --max-mutants-per-module 0 --check-downstream` 本地不限数量，共生成 35 个候选，2 个无效，33 个有效，拦截 33 个，存活 0 个。 公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/civil_code_tort.md`；全国覆盖登记见 [`data/semantic_coverage/civil-tort-general-liability.json`](../../../data/semantic_coverage/civil-tort-general-liability.json)。
