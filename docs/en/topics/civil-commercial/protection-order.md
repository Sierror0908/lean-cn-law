# Personal safety protection orders — filing for another person and proof of danger

[中文](../../../topics/civil-commercial/protection-order.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/Family/ProtectionOrder.lean)

A seriously ill person cannot apply and wants a close relative to apply on their behalf. Repeated stalking by a family member causes psychological harm. Assuming the other filing requirements are met, the court must accept the application even without divorce proceedings. With an identifiable respondent and a specific request, the court may issue an order if it finds a substantial likelihood of that abuse on the evidence.

## Two decisions

1. **Must the court accept the application?** Article 23 of the [PRC Anti-Domestic Violence Law](https://sfj.lf.gov.cn/system/2025/12/01/030367636.shtml) (adopted in 2015, effective 1 March 2016) and Articles 1–2 of the [Supreme People's Court provisions on personal safety protection order cases](https://www.court.gov.cn/zixun/xiangqing/366021.html) (Fa Shi [2022] No. 17, effective 1 August 2022) require an application based on domestic violence or real danger of it. Form and jurisdiction are checked separately under Articles 24–25 of the Law. Old age, disability, serious illness or another qualifying reason must prevent filing. An eligible filer must act in accordance with the person's wishes. Listed filers include close relatives, public security organs, civil affairs departments, women's federations, residents' and villagers' committees, disabled persons' federations, lawfully established organizations for older people and relief management agencies. Other reasons and filers require separate external assessments.
2. **May the court issue an order?** Article 27 of the Law requires an identifiable respondent, a specific request and domestic violence or real danger of it. The model singles out one sufficient case under Article 3 of the provisions, repeated stalking between family members causing physical or psychological harm. The court assesses evidence such as statements and police receipts under Article 6(2). The stalking branch requires the court's substantial likelihood assessment under Article 6(1) for the abusive conduct as a whole. Other domestic violence or real danger can independently meet the standard. No evidence count or numerical probability determines the outcome.

## Scope of verification

The model covers only the Article 2 route while both texts apply. Independent grounds under Article 23(2), including lack of or limited capacity for civil conduct and inability to apply due to coercion or intimidation, require separate assessment. Application by analogy under Article 37 and Article 4 of the provisions is outside scope. The three values indicate that this route's conditions are established, negated or undetermined. Failure here does not imply dismissal across all routes. Permission to issue does not predict the ruling.

`accept_iff` and `issue_iff` characterize both stages. `proxy_boundary` shows that with all other conditions met, a negated proxy requirement defeats both stages. If none is negated and at least one is undetermined, both stages remain undetermined. `divorce_irrelevant` proves that changing only the divorce filing flag leaves both results intact. `review_independent_acceptance` proves that changing the issuance review leaves acceptance intact.

| Court assessment of stalking in the serious illness example (no alternative basis) | Must accept | May issue |
|---|---|---|
| Standard met | Yes | Yes |
| Standard unmet | Yes | No |
| Undetermined | Yes | Undetermined |

`illness_stalking_boundary` covers the table. `danger_boundary` shows that when both past violence branches fail and all other conditions hold, permission follows the assessment of real danger. This study makes no finding of legislative defect.
