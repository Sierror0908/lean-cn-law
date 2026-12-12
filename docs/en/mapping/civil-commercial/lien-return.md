## Enterprise liens across legal relationships and return of third-party movables (`CnLaw/Semantics/CivilCommercial/Property/LienReturn.lean`)

[PRC Civil Code](https://www.moj.gov.cn/pub/sfbgw/zwgkztzl/2025nianzhuanti/2025mfdxcy/) (adopted 28 May 2020), Arts. 447–450, and the [Supreme People's Court Interpretation on the Security System of the Civil Code](https://www.court.gov.cn/zixun/xiangqing/282721.html) (Fa Shi [2020] No. 28), Art. 62, both took effect on 1 January 2021. Each assessment covers one claim and the proposed portion of a movable. All facts except commensurateness must be settled first.

| Authority | Boundary checked by `assess` | Theorems |
|---|---|---|
| Arts. 447, 449 | The due debt remains unpaid, possession is already lawful and neither law nor agreement bars retention. A failed prerequisite stops this inquiry without deciding other grounds for return | `excluded` |
| Art. 448 and Art. 62(1) | Within the same legal relationship, third-party ownership does not preclude retention and priority. Ownership alone fails as a ground for return. The exception across relationships requires two enterprises | `same_relation_third_party`, `noncommercial_cross_relation` |
| Art. 448 and Art. 62(2)–(3) | Across relationships between enterprises, the debtor can seek return for a claim outside ongoing business and the third party can seek return of its own property. Both grounds may apply. Under these provisions only debtor ownership together with an ongoing-business claim passes this cross-relationship test | `debtor_return_iff`, `owner_return_iff`, `debtor_owned_cross_relation`, `return_blocks_priority` |
| Art. 450 | For divisible property, the value of the proposed portion must be commensurate with the debt. If otherwise eligible, an unresolved valuation leaves priority over that portion unresolved | `priority_iff`, `divisible_scope` |

`third_party_switch` and `repair_example` compare the current repair bill with an old debt from an independent legal relationship. Each return outcome assumes the corresponding request and leaves other grounds open. A disproportionate portion fails the scope check without implying extinction of the entire lien. Valuation tolerances, realization periods and competing ranks are outside scope.
