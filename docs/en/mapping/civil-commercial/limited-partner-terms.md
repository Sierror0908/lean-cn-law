# Can two partners' notice periods be averaged for an outside transfer?

The [PRC Partnership Enterprise Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_28f19c7b1d204e69a131292d0b793078.html) was revised on 2006-08-27 and took effect on 2007-06-01. Apply Chapter III first under Article 60. Article 69 addresses the limited partnership. Articles 70–73 concern its limited partners. Distribution proposals assume positive profits and beneficiaries. Count distinct recipients against one roster.

Lean · `CnLaw.Semantics.CivilCommercial.Partnership.LimitedPartnerTerms`

| Article and proof | Check | Theorem |
|---|---|---|
| [69](../../../../CnLaw/Semantics/CivilCommercial/Partnership/LimitedPartnerTerms.lean#L50) | The bar requires all profits going to a proper subset and no contrary term | `profit_bar_iff` |
| [69](../../../../CnLaw/Semantics/CivilCommercial/Partnership/LimitedPartnerTerms.lean#L63) | For n recipients among n+1 partners, an exception or partial distribution removes the bar | `profit_scope` |
| [69](../../../../CnLaw/Semantics/CivilCommercial/Partnership/LimitedPartnerTerms.lean#L69) | Zero or excess recipients leave the subset test open | `malformed_profit_tally` |
| [70](../../../../CnLaw/Semantics/CivilCommercial/Partnership/LimitedPartnerTerms.lean#L107) | Dealing with the firm is allowed by default. Check any variation. Articles 71 and 72 use the same test | `CnLaw.Semantics.CivilCommercial.Partnership.LimitedPartnerTerms.permission_iff` |
| [70](../../../../CnLaw/Semantics/CivilCommercial/Partnership/LimitedPartnerTerms.lean#L114) | Uncertainty about the existence of a variation remains open | `uncertain_clause` |
| [71](../../../../CnLaw/Semantics/CivilCommercial/Partnership/LimitedPartnerTerms.lean#L134) | Check competing business operated alone or jointly against the applicable term | `competition_iff` |
| [70](../../../../CnLaw/Semantics/CivilCommercial/Partnership/LimitedPartnerTerms.lean#L141) | Varying only the dealing term cannot change competition or pledge checks | `trade_terms_independent` |
| [72](../../../../CnLaw/Semantics/CivilCommercial/Partnership/LimitedPartnerTerms.lean#L144) | Varying only the pledge term cannot change dealing or competition checks | `pledge_terms_independent` |
| [72](../../../../CnLaw/Semantics/CivilCommercial/Partnership/LimitedPartnerTerms.lean#L149) | Contrast a satisfied pledge condition with a restriction, independently of Articles 70 and 71 | `mixed_terms` |
| [73](../../../../CnLaw/Semantics/CivilCommercial/Partnership/LimitedPartnerTerms.lean#L178) | Each person must have notice at least 30 days in advance | `CnLaw.Semantics.CivilCommercial.Partnership.LimitedPartnerTerms.timely_iff` |
| [73](../../../../CnLaw/Semantics/CivilCommercial/Partnership/LimitedPartnerTerms.lean#L200) | Compliance requires an agreement-compliant proposal, complete nonempty records and timely notice to each person | `CnLaw.Semantics.CivilCommercial.Partnership.LimitedPartnerTerms.transfer_iff` |
| [73](../../../../CnLaw/Semantics/CivilCommercial/Partnership/LimitedPartnerTerms.lean#L208) | 31 and 30 days suffice together. 31 and 29 do not | `transfer_days` |
| [73](../../../../CnLaw/Semantics/CivilCommercial/Partnership/LimitedPartnerTerms.lean#L214) | Distinguish a missing date, confirmed failure to notify and an empty roster | `missing_vs_no_notice` |
| [73](../../../../CnLaw/Semantics/CivilCommercial/Partnership/LimitedPartnerTerms.lean#L219) | Known lateness remains decisive on an incomplete roster | `incomplete_register` |
| [73](../../../../CnLaw/Semantics/CivilCommercial/Partnership/LimitedPartnerTerms.lean#L224) | Notice cannot cure an established breach of the agreement | `notice_cannot_cure` |

Article 70 concerns dealing with the same firm, Article 71 competing business and Article 72 pledging a share in that firm. The second check can also fail for lack of competition, so failure alone cannot establish a prohibition. Determine term validity and effect externally. Permission establishes neither authority to represent the firm nor creation of a pledge or contract validity.

Article 73 covers voluntary transfer to an outsider. Record every other partner, including unnotified partners. Supply legally determined advance days, using zero for same-day or later notice. Incomplete records alone indicate missing evidence. Gap filling, pre-emption, divorce, enforcement and the effects of deficient notice remain outside the model.
