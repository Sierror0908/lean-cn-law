## Hunting permits, breeding, trade and the consumption ban

[Wildlife Protection Law of the People’s Republic of China](https://www.forestry.gov.cn/c/www/gklcfl/300028.jhtml), revised 2022-12-30 and effective 2023-05-01 under Article 64. The [catalogue of laws in force](https://www.samr.gov.cn/fgs/sjdt/art/2026/art_90e35faa8fc8479eb86162a3bcfaca14.html) lists this edition. Articles 2, 10, 20–22, 25, 28, 29, 31 and 64 matched the pinned mirror paragraph by paragraph.

Each check concerns one stage for the same object. Application does not establish issuance. Satisfying a procedural check does not establish lawful trade or consumption.

`cn_07_008` · Module `CnLaw.Semantics.Ecology.WildlifeProtection.Permits` · Namespace `CnLaw.Semantics.WildlifeProtection.Permits`

| Article | Conditions and effects | Proofs |
| --- | --- | --- |
| 20(1)–(2) | A protected area, a closed zone or a closed season can each trigger the first ban. Its exception does not displace the separate ban in migration corridors outside those areas during migration. | `corridor_independent`, `period_exception` |
| 21(1)–(2) | Against the general prohibition, a special ground such as research and a need to hunt trigger a special permit application to the wildlife authority under the State Council for Class I or the provincial government for Class II. An unknown class cannot establish either destination. | `application_split`, `grade_unknown` |
| 22 | Terrestrial wildlife of important ecological, scientific or social value and locally protected wildlife may overlap. Either listing requires both a hunting licence from a local wildlife authority at or above county level and compliance with quotas. | `certificate_and_quota` |
| 25(2)–(3) | Check approval and a breeding permit for nationally protected wildlife separately from filing with the county wildlife authority for the terrestrial value category. A different approving authority designated by the State Council does not waive the permit. Local listing alone does not establish the filing requirement. | `changed_authority`, `filing_cannot_replace_permit` |
| 28(1)–(4) | Sale or use of either category in Article 22 or its products triggers a lawful origin check. For nationally protected wildlife and products the ordinary route checks special need, competent approval, marking as prescribed and traceability. All three readings require traceability. | `local_source_duty`, `missing_trace` |
| 29(1)–(2) | Direct marking requires breeding list inclusion, the matching document and coverage by the annual quantity verified by the provincial authority or its delegate. Removal from the protection list retains the permit or filing requirement for the original category. | `verified_output`, `distinct_credentials` |
| 28(2) × 29(1) | For sale and use, assume list inclusion, a matching permit, verified annual quantity covering the batch, actual use of the mark, traceability and no separate approval. Without special need, only reading 1 passes. With special need, readings 1 and 2 pass. Purchase is unaffected. | `purchase_invariant`, `special_need_matters`, `separate_approval_matters` |
| 31(1)–(2) | Captive-bred terrestrial wildlife outside the wild growth and reproduction condition remains subject to the consumption ban. Hunting, trading or transporting for food requires that additional condition for the second ban. National protection determines coverage for aquatic wildlife. | `captive_land`, `aquatic_split`, `supply_iff`, `scope_unresolved` |

### Scope and question for legal review

For nationally protected wildlife and products, the model compares three readings of Articles 28(2) and 29(1).

1. Article 29(1) provides for sale and use with the mark without repeating either condition. On this reading, neither special need nor separate approval is required for this route.
2. The mark replaces separate approval as evidence of authorization. The substantive requirement of special need under Article 28(2) remains.
3. “Directly” modifies obtaining the mark. Only that procedure changes, so both special need and approval remain necessary.

Purchase follows Article 28(2) alone in this comparison. All three readings await legal review. No legislative defect has been established. I found no binding rule from the National Forestry and Grassland Administration resolving both questions. Its [2023 consultation draft, Article 3](https://www.forestry.gov.cn/html/main/main_4461/20230412120654676405892/file/20230412120734413890352.pdf) lists licensing and annual verification as alternatives and is cited only for background.

The [Standing Committee decision of 2020-02-24](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_e9b61eef79254e4a99a78ca3be56b676.html), points 2 and 3, includes captive-bred and captive-raised terrestrial wildlife and refers listed livestock and poultry to animal husbandry law. Possible listing under Article 29(3) does not prove actual listing. Unconfirmed or excluded wildlife status leaves both food checks unresolved. Other aquatic wildlife requires separate review under Article 2(4). Article 31(3)–(4) on food production, business and illegal purchase remains separate.

List status, authority, annual verification, purpose and origin require external evidence. Conflicting evidence for a fact is recorded as unknown. Independent facts may still settle a condition. The model does not decide quarantine under Article 28(5), other permit conditions or penalties.
