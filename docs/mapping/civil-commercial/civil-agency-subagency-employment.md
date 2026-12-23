## 《民法典》第一百六十九、一百七十条：转委托代理与职务代理

[《中华人民共和国民法典》](https://www.npc.gov.cn/npc/c30834/202006/75ba6483b8344591abd07917e1d25cc8.shtml)（2020-05-28 通过，2021-01-01 施行，`cn_03_001`）第一百六十九条、第一百七十条：转委托第三人代理应取得被代理人同意或追认；经同意或追认后的直接指示与选任、指示责任；未经同意或追认时原代理人对第三人行为的责任及紧急例外；执行工作任务人员职权范围内以组织名义实施行为的效力及职权限制不得对抗善意相对人。第168条自己代理、第171条无权代理、第172条表见代理等另核，本专题不重复。

模块 `CnLaw.Semantics.CivilCommercial.GeneralProvisions.AgencySubagencyEmployment` · 命名空间 `CnLaw.Semantics.CivilCommercial.AgencySubagencyEmployment`。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第一百六十九条第一款（转委托授权） | 代理人需要转委托第三人代理的，应当取得被代理人的同意或者追认；同意与追认任一成立即有授权，二者均否定则未取得授权，存在待查且无成立项时保持待定。 | `art169_subagency_authorization_exact`, `art169_subagency_authorization_iff`, `art169_subagency_authorization_negated_iff`, `art169_subagency_authorization_edges` |
| 第一百六十九条第二款（授权转委托后果） | 转委托经同意或追认的，被代理人可以就代理事务直接指示转委托第三人；原代理人仅就第三人的选任与指示承担责任，责任根据限于选任或指示存在过失或不当。 | `art169_authorized_subagency_exact`, `art169_authorized_subagency_direct_instruction_iff`, `art169_authorized_subagency_liability_iff`, `art169_authorized_subagency_liability_negated_iff`, `art169_authorized_subagency_edges` |
| 第一百六十九条第三款（未授权转委托责任与紧急例外） | 转委托未经同意或追认的，代理人对转委托第三人的行为承担责任；但紧急情况下为维护被代理人利益需要转委托的除外。仅未经授权且不具备紧急例外时本条责任基础成立。 | `art169_unauthorized_subagency_exact`, `art169_unauthorized_subagency_iff`, `art169_unauthorized_subagency_negated_iff`, `art169_unauthorized_subagency_edges` |
| 第一百七十条第一款（职务代理直接效果） | 第170条第1款要求人员执行组织工作任务，事项属于其通常职权，且以组织名义办事。三项成立时，未超出适用的内部限制，或相对人对限制善意，行为才依本路径直接对组织发生效力。 | `art170_employment_agency_exact`, `art170_employment_direct_effect_iff`, `art170_employment_direct_effect_negated_iff`, `art170_employment_edges` |
| 第一百七十条第二款（职权限制不得对抗善意相对人） | 第170条第2款单独判断组织能否主张内部限制。人员执行组织工作任务、本次行为超出适用的内部限制、相对人善意，三项成立时该限制不得对抗相对人。任一项被否定就排除这一结论。无否定项且有待核项时结论待核。该结果不能证明事项属于通常职权。 | `art170_employment_agency_exact`, `art170_restriction_nonassertable_iff`, `art170_restriction_nonassertable_negated_iff`, `art170_restriction_subject_exact`, `art170_employment_edges` |

**未纳入本模块。** 转委托是否符合“需要”、同意或追认的具体意思表示、第三人的选任与指示是否存在过失或不当、紧急情况及维护被代理人利益的认定、第三人行为的具体责任与损害、是否执行工作任务、职权范围与限制的具体边界、相对人善意的认定与举证，以及第168条自己代理、第171条无权代理、第172条表见代理等，由外部规范或审理者核定。

订约时，按[最高法合同编通则解释第21条](https://www.court.gov.cn/zixun/xiangqing/419382.html)（法释〔2023〕13号，2023年12月5日起施行）先判断事项是否属于通常职权，再看本次交易是否违反内部限制。组织负担证明相对人知道或应当知道限制的举证责任。模型接收审理者核定的事实，表见代理另按第172条判断。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.GeneralProvisions.AgencySubagencyEmployment`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）。`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/GeneralProvisions/AgencySubagencyEmployment.lean --max-mutants-per-module 0 --check-downstream` 本地不限数量，共生成 48 个候选，0 个无效，48 个有效，拦截 48 个，存活 0 个。 公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/civil_code_general.md` 与 `corpus/civil_code_contract_general_interp.md`；全国覆盖登记见 [`data/semantic_coverage/civil-agency-subagency-employment.json`](../../../data/semantic_coverage/civil-agency-subagency-employment.json)。
