## Two effects of subdelegation under Civil Code Article 923

[Text and scope](../../topics/civil-commercial/submandate.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/Contracts/Submandate.lean)

| Article 923 | Outputs of `Submandate.evaluate` | Universal theorems |
|---|---|---|
| Sentence 3 | The principal may instruct the third party directly. The mandatary answers only for selection and the instructions given to that party. | `direct_iff`, `limited_iff`, `ratification_eq_consent` |
| Sentence 4, main rule, and subsequent ratification | Liability for the third party’s acts shifts to the scope in sentence 3 upon ratification. | `thirdPartyActs_iff`, `ratification_transition_iff` |
| Sentence 4, exception | The default rule is excluded. No direct authority to instruct follows from the exception alone. | `excluded_iff`, `emergency_without_approval` |
