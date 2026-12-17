---

## Vehicle Purchase Tax Law, Arts. 2, 6 and 7 — acquisition modes and missing tax-base price cases

[PRC Vehicle Purchase Tax Law](https://flk.npc.gov.cn/), adopted 29 December 2018 and effective on 1 July 2019 (`cn_05_054`; checked 15 December 2026).
Module `CnLaw.Semantics.Economic.Taxation.VehiclePurchaseTaxBase`, theorem namespace `CnLaw.Semantics.VehiclePurchaseTaxBase`.
Linked to [legal review claim #445](https://github.com/lean-cn-law/lean-cn-law/issues/445).

| Provision | Scenario and result | Public theorems |
| --- | --- | --- |
| Art. 2 | Acquisition includes purchase, import, self-production, gift, award or other means of obtaining and self-using a taxable vehicle; the six acquisition modes cover the type enumeration. | `acquisitionModes_cover` |
| Art. 6 | Under the introductory sentence “the taxable price shall be determined as follows”, items (1) to (4) respectively provide: purchase uses the total price actually paid, import uses the duty-paid value plus tariff and consumption tax, self-production uses the sale price of the taxpayer’s same-kind taxable vehicles, and gift, award or other means use the price stated in the relevant voucher. Where self-production has no same-kind sale price or a gift-type acquisition has no voucher price, Art. 6 yields no tax-base price (not encoded as zero). | `taxBase6_cases`, `missing_base_cases` |
| Arts. 6, 7 | Where self-production has no same-kind sale price and a justified reason exists, Art. 6 yields no tax-base price and Art. 7’s low-price adjustment trigger is negated; Art. 7 is triggered only by an obviously low declared price without justified reason and does not fill the missing price. | `missing_base_no_trigger` |
| Art. 7 | An obviously low declared price without justified reason triggers assessment; a justified reason negates the trigger. | `art7_iff` |
| Arts. 6, 7, 17 | Compares a reading resting only on the text of Arts. 6 and 7 with a reading under which the general assessment power of the Tax Collection Administration Law fills the missing price. Both are `unverified`, do not enter the current rule set, and disagree in a synthetic self-production case with no same-kind price and a declared price not obviously low. | `missingBaseCandidates_disagree_and_pending` |

Model boundary: the Art. 6 citation now follows the official current text in full, including the introductory sentence and items (1) to (4); the existing `AcquisitionMode` six-constructor enumeration and Art. 2 citation have been rechecked, with item (4) corresponding to gift, award and other means. Prices are in fen; VAT exclusion, exchange-rate conversion, “obviously low” and “justified reason” are external determinations, and no low-price ratio threshold is invented. Missing-price cases retain two parallel candidate readings, all `unverified` and excluded from the current rule set, and are not classified as legislative defects, interpretive gaps or constructive leave. All theorems are anti-false-positive checks, not defects entered into the ledger, and await legal review. Independent Norm comparison and legal review remain pending.
