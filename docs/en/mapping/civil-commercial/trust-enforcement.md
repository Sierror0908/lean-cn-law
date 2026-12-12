## Enforcement against trust property and statutory exceptions (`CnLaw/Semantics/CivilCommercial/Trust/TrustEnforcement.lean`)

Article 17 of the Trust Law of the People’s Republic of China (adopted and promulgated on 28 April 2001, effective 1 October 2001) corresponds to national law `CivilCommercial.S016` entries `i_28` and `i_29`. Each assessment concerns one asset of a valid, subsisting trust and one positive monetary claim. Establish the facts first. Unknown facts cannot be entered as false. Both queries return `none` if the trust is outside that scope, the asset falls outside that trust or the amount is zero (`none_iff`, `objection_none_iff`).

`excepted_iff` and `barred_iff` characterize both outcomes under paragraph 1. Any one of the following grounds for this enforcement lifts the Article 17 bar. Other enforcement requirements remain open.

1. The creditor acquired priority over this asset before the trust was established and lawfully exercises that right. Equal timestamps on the common timeline fail the strict test (`priority_only`).
2. The debt arose from the trustee’s administration of this trust and the creditor demands repayment of that debt (`administration_only`). Reading both paragraphs of Article 37 together, `maladministration` separates third-party debts borne by the trustee’s own assets for breach of management duties or improper administration. A connection to trust business alone cannot bring them within this item.
3. The tax must be chargeable to the trust property itself. The trustee’s own unpaid taxes do not qualify under this item.
4. Any other ground requires external confirmation that a statutory provision applies to this enforcement.

Absent other grounds, Article 17 bars enforcement for the trustee’s ordinary personal debt of CNY 1 million (100,000,000 fen). A tax of the same amount chargeable to the asset falls within item 3. Both conclusions hold for every positive amount (`ordinary_vs_tax`). Changing only the positive amount preserves the assessment (`amount_invariant`).

Under paragraph 2, once enforcement takes place in violation of paragraph 1, the settlor, trustee and beneficiary may each object to the people’s court (`objection_iff`, `personal_objections`). The model addresses only this basis for objection. It leaves the outcome and other remedies open.

Official text hosted by the National Financial Regulatory Administration

`https://www.nfra.gov.cn/cbircweb/download/downloadPdf?docId=879933&itemId=927&zcfg=0`
