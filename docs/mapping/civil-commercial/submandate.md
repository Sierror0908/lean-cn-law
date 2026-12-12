## 民法典第 923 条转委托的两项效果

[条文与适用边界](../../topics/civil-commercial/submandate.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/Contracts/Submandate.lean)

| 第九百二十三条 | `Submandate.evaluate` 的输出 | 全称定理 |
|---|---|---|
| 第三句 | 委托人可直接指示第三人，受托人仅就选任及其对第三人的指示负责 | `direct_iff`、`limited_iff`、`ratification_eq_consent` |
| 第四句前段及追认后的变化 | 对第三人行为负责，获追认后进入第三句 | `thirdPartyActs_iff`、`ratification_transition_iff` |
| 第四句但书 | 排除前段一般归责，未据此推出直接指示权 | `excluded_iff`、`emergency_without_approval` |
