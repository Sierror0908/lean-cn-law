## Whose consent is needed to convert a home to business use?

Module `CnLaw.Semantics.CivilCommercial.Property.ResidentialConversion`, namespace `CnLaw.Semantics.ResidentialConversion`.

[Civil Code Article 279](https://www.court.gov.cn/zixun/xiangqing/233181.html), adopted on 28 May 2020, and Articles 10 and 11 of the [Supreme People’s Court interpretation on condominium ownership](https://www.court.gov.cn/zixun/xiangqing/282621.html), revised on 23 December 2020. Both texts took effect on 1 January 2021. The scope is an owner converting a home to business use. Temporal applicability is assessed separately.

| Provision | Scope and boundary | Theorems |
| --- | --- | --- |
| Interpretation Art. 11 | Other owners in the building qualify directly. An owner elsewhere in the same development asserting an interest must prove actual or potential adverse effects on property value or quality of life. The burden and its discharge are distinct. Failure to establish interest on this route leaves it open and cannot exclude that owner. | `interest_iff`, `same_building`, `outside_proof`, `unproven_interest` |
| Civil Code Art. 279 | On a complete, nonempty roll, each person must be confirmed outside the interested group or have consented. One known interested dissenter rules out unanimity. An incomplete roll without such a dissenter leaves it unresolved. | `unanimity_iff`, `opposition_iff`, `empty_roll`, `incomplete_without_opposition` |
| Other Art. 279 conditions | Unanimity cannot cure a violation of law, regulations or management rules. | `conditions_iff`, `covenant_still_binds` |
| Interpretation Art. 10 | Where unanimity is absent, assess each interested owner’s request for removal of obstruction or danger, restoration or damages separately. A majority defence fails. Missing evidence of consent does not establish dissent. | `remedies_iff`, `one_dissenter`, `missing_consent` |
| Sources | Keep the two paragraphs of Article 10 and the evidence question in Article 11 distinct. | `provision_locations` |

Completeness and a nonempty roll are safeguards for a positive finding. An empty roll leaves the legal effect of having no other interested owners open. Failure of one Article 11 route does not foreclose other evidence. Actual interest, valid consent, the relief sought and damages require external findings.
