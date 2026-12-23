## 《民法典》第一百八十九、一百九十三、一百九十八条：诉讼时效特别规则

[《中华人民共和国民法典》](https://www.npc.gov.cn/npc/c30834/202006/75ba6483b8344591abd07917e1d25cc8.shtml)（2020-05-28 通过，2021-01-01 施行，`cn_03_001`）第一百八十九条、第一百九十三条、第一百九十八条：同一债务分期履行的最后一期起算；人民法院不得主动适用诉讼时效；仲裁时效特别规定与诉讼时效规定的适用关系。第188、192、195、199条等既有 `CivilTimeLimits` 及第190、191、194、196、197条既有专题另核，本专题不重复。

模块 `CnLaw.Semantics.CivilCommercial.GeneralProvisions.CivilPrescriptionSpecialRules` · 命名空间 `CnLaw.Semantics.CivilCommercial.CivilPrescriptionSpecialRules`。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第一百八十九条 | 当事人约定同一债务分期履行的，诉讼时效期间自最后一期履行期限届满之日起计算；第一分量记录规则是否触发，第二分量记录起算日是否等于最后一期届满日，未约定分期履行时不以最后一期为锚点。 | `art189_installment_start_exact`, `art189_rule_applicable_iff`, `art189_rule_applicable_negated_iff`, `art189_start_compliant_iff`, `art189_start_compliant_negated_iff`, `art189_edges` |
| 第一百九十三条 | 对同一请求，在同一判断时点，依次核对是否提出时效抗辩、法院是否在无抗辩时主动适用时效。抗辩待查且法院明确未主动适用时，前者待核，后者为否。 | `art193_limitation_application_exact`, `art193_court_may_apply_iff`, `art193_court_may_apply_negated_iff`, `art193_active_violation_iff`, `art193_active_violation_negated_iff`, `art193_edges` |
| 第一百九十八条 | 法律对仲裁时效有规定的依照其规定；没有规定的适用诉讼时效规定；两分量在成立、否定与待定三态下互补。 | `art198_arbitration_limitation_exact`, `art198_special_rule_iff`, `art198_special_rule_negated_iff`, `art198_general_rule_iff`, `art198_general_rule_negated_iff`, `art198_components_complementary`, `art198_edges` |

**未纳入本模块。** 同一债务分期履行约定的存在与同一债务判断、各期期限及最后一期届满日计算；当事人是否提出时效抗辩、法院是否主动适用；法律是否规定仲裁时效、具体仲裁时效期间与起算、是否适用诉讼时效及具体期间计算，由外部规范或审理者核定。

**适用说明。** 本模块只核第189条分期履行起算规则与锚点合规、第193条法院适用前提及主动适用违反状态、第198条特别规定与一般规定适用关系；不重复已有诉讼时效期间计算模块。以上均不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.GeneralProvisions.CivilPrescriptionSpecialRules`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）。`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/GeneralProvisions/CivilPrescriptionSpecialRules.lean --max-mutants-per-module 0 --check-downstream` 本地不限数量，共生成 23 个候选，0 个无效，23 个有效，拦截 23 个，存活 0 个。 公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/civil_code_general.md`；全国覆盖登记见 [`data/semantic_coverage/civil-prescription-special-rules.json`](../../../data/semantic_coverage/civil-prescription-special-rules.json)。
