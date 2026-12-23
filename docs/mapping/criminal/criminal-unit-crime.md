## 《刑法》第三十、三十一条：单位犯罪主体范围与双罚制例外

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三十条、第三十一条：公司、企业、事业单位、机关、团体实施的危害社会行为，法律规定为单位犯罪的，应当负刑事责任；单位犯罪的，对单位判处罚金，并对直接负责的主管人员和其他直接责任人员判处刑罚；本法分则和其他法律另有规定的，依照规定。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.UnitCrime` · 命名空间 `CnLaw.Semantics.CriminalUnitCrime`。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第三十条（主体类型） | 单位犯罪主体类型包括公司、企业、事业单位、机关、团体五类；已使用 `UnitKind` 枚举与 `EnumerationMapping` 逐项绑定。 | `unit_subjects_exact` |
| 第三十条（责任成立） | 属于所列单位之一、实施危害社会的行为，且法律规定为单位犯罪的，应当负刑事责任；任一要件不成立即不成立本条单位犯罪责任。 | `art30_unit_liability_iff`, `art30_unit_liability_exact`, `art30_unit_liability_undetermined_edges`, `art30_unit_liability_edges` |
| 第三十一条（一般双罚制） | 单位犯罪成立且本法分则和其他法律未另有规定的，对单位判处罚金，并对直接负责的主管人员和其他直接责任人员判处刑罚。 | `art31_punishment_iff`, `art31_punishment_exact`, `art31_punishment_undetermined_edges`, `art31_punishment_edges` |
| 第三十一条（特别规定优先） | 本法分则和其他法律另有规定时，一般双罚制不直接适用，特别规定优先。 | `art31_special_displaces_general`, `art31_no_unit_crime` |

**未纳入本模块。** 单位人格认定、单位内部机构与分支机构的单位犯罪主体资格、村民委员会等组织是否属于所列五类主体、危害社会行为的具体罪名、直接负责的主管人员和其他直接责任人员的具体范围、分则或其他法律特别规定的具体内容、单位变更或注销后的责任承继、单位自首与合规从宽，以及个案裁量。

**适用说明。** 第30条的主体范围以枚举映射固定为五类；第31条将一般双罚制（单位罚金、直接责任人员刑罚）与“本法分则和其他法律另有规定的，依照规定”分列，未把特别规定的具体内容写入模型，也不把分则未规定的其他处罚方式推定为例外；以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.UnitCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）。`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/UnitCrime.lean --max-mutants-per-module 0 --check-downstream` 本地不限数量，共生成 27 个候选，0 个无效，27 个有效，拦截 27 个，存活 0 个。 公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/criminal_law_general.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-unit-crime.json`](../../../data/semantic_coverage/criminal-unit-crime.json)。
