## Personal safety protection orders — filing for another person and issuance

[Scope and examples](https://github.com/lean-cn-law/lean-cn-law/blob/main/docs/en/topics/civil-commercial/protection-order.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/Family/ProtectionOrder.lean)

| Source | Verified scope | Theorems |
|---|---|---|
| Anti-Domestic Violence Law Art. 23 and Fa Shi [2022] No. 17 Arts. 1–2 | Eligible filer, wishes and grounds when old age, disability, serious illness or another qualifying reason prevents filing. Acceptance is independent of divorce filing and issuance review. | `accept_iff`, `proxy_boundary`, `divorce_irrelevant`, `review_independent_acceptance` |
| Law Art. 27 and provisions Arts. 3 and 6 | Repeated stalking between family members causing physical or psychological harm, judicial assessment of substantial likelihood of abuse or real danger, and other issuance conditions | `stalking_iff`, `issue_iff`, `danger_boundary`, `illness_stalking_boundary` |
