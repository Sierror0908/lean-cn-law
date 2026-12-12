## 人身安全保护令代申请与发令

[专题说明](https://github.com/lean-cn-law/lean-cn-law/blob/main/docs/topics/civil-commercial/protection-order.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/Family/ProtectionOrder.lean)

| 依据 | 核验内容 | 定理 |
|---|---|---|
| 反家庭暴力法第 23 条、法释〔2022〕17 号第 1、2 条 | 因年老、残疾、重病等无法申请时的主体、意愿和申请事由，独立于离婚起诉及发令审查 | `accept_iff`、`proxy_boundary`、`divorce_irrelevant`、`review_independent_acceptance` |
| 同法第 27 条、同规定第 3、6 条 | 家庭成员间经常性跟踪造成身体或精神侵害，法院对家暴或现实危险的较大可能性评价与其他发令条件 | `stalking_iff`、`issue_iff`、`danger_boundary`、`illness_stalking_boundary` |
