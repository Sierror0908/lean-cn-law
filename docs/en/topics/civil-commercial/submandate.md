# Direct instructions and liability after subdelegation

[中文](../../../topics/civil-commercial/submandate.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/Contracts/Submandate.lean) · [Contracts corpus](../../../../corpus/civil_code_contracts.md)

[Article 923 of the Civil Code of the People’s Republic of China](https://ipc.court.gov.cn/zh-cn/news/view-371.html) applies here in the text adopted on 28 May 2020 and effective from 1 January 2021 under Article 1260. The mandatary must generally handle the matter personally and may delegate it with the principal’s consent. The model starts after subdelegation and examines the principal’s authority under this article to instruct the third party directly on the entrusted matter and the scope of the original mandatary’s liability.

| Established facts | Express authority under this article | Original mandatary’s liability |
|---|---|---|
| Prior consent or subsequent ratification | Yes | Only for selecting the third party and for the mandatary’s instructions to that party |
| Neither, with at least one exception requirement absent | No inference | Responsible for the third party’s acts |
| Neither, with all three requirements met | No inference | The preceding default rule is excluded. Other liability remains open. |

Suppose the mandatary asks a third party to handle a matter at short notice. Even in an emergency, acting to protect the principal’s interests does not suffice if delegation was unnecessary. Without consent or ratification, the second row applies. If delegation was necessary for that purpose, the third row applies. Subsequent ratification moves either case to the first row.

## Scope of the proofs

All five inputs to `evaluate` must be established. The last three cover an emergency, the purpose of protecting the principal’s interests and the need to delegate for that purpose. A false value means the condition is known to be absent. Keep separate scenarios for unresolved facts.

`direct_iff` and `limited_iff` characterize the first row. `thirdPartyActs_iff` and `excluded_iff` give necessary and sufficient conditions for the other two rows. `emergency_without_approval` checks both outputs under the exception. `ratification_transition_iff` characterizes the move from the second row to the first. `ratification_eq_consent` establishes equivalence only for the two outputs. The model leaves retroactivity, external agency effects and damages open and makes no finding of a legislative defect.
