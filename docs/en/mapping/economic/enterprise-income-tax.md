---

## Enterprise income tax from income attribution to annual settlement

[Enterprise Income Tax Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5193018/content.html) · cn_05_040 · in force from 2008-01-01 · [second amendment](https://hbj.nea.gov.cn/xxgk/fdzdgknr/hbjgfl/flwj/202311/t20231105_196016.html) effective 2018-12-29. The cited statutory passages match the pinned mirror against the official web text checked on 2026-12-17.

Module and namespace · `CnLaw.Semantics.Economic.EnterpriseIncomeTax.AnnualAssessment` · `CnLaw.Semantics.EnterpriseIncomeTax.AnnualAssessment`

| Provision | Conditions and limits | Theorems |
| --- | --- | --- |
| 2.1–3 | Domestic formation suffices. For foreign formation, check actual management. If both are abroad, a domestic establishment or China-source income is required. Insufficient facts or neither category yields no classification. | `resident_iff`, `nonresident_iff`, `unclassified_iff` |
| 3.1–3 | Residents cover worldwide income. For nonresidents with a domestic establishment, test acquisition by it for domestic income and actual connection for foreign income. Claiming acquisition or connection without an establishment leaves both outputs unresolved. | `resident_worldwide`, `foreign_connection`, `inconsistent_office` |
| 37.1 | Article 3(3) requires domestic source and either no establishment or no actual connection to it. The payer’s duty under Article 37 also requires tax due. | `no_office`, `domestic_routes` |
| 9 | Prior balances take priority within a shared 12% cap on annual accounting profit. Nonpositive profit gives zero capacity. Test the whole-fen residual limit and 1 fen either side. Unused eligible amounts enter years 1 to 3 and leave in year 4. | `shared_cap`, `priority_and_fen`, `no_room`, `donation_years` |
| 10.1.5 | Donations outside Article 9 are barred. Unverified eligibility leaves the bar unresolved. Exceeding the cap alone does not trigger it. | `outside_donation` |
| 18 | Years 1 to 5 follow the loss. Years 6 to 10 require high-tech enterprise or technology-based SME status in at least one of the first 5 years after the loss, in 2018 or later. Evidence may be inconclusive. Year 11 is outside both windows. | `loss_limits`, `extension_iff`, `missing_qualification` |
| 54.1–3 | Filing and prepayment are due by day 15 after the assigned month or quarter ends. Annual filing, reconciliation and settlement are due by the end of month 5 after year-end. Missing required periods leave the result open. | `advance_limits`, `missing_period` |
| 55.1 | Midyear cessation switches reconciliation to 60 days from actual cessation. Day 61 is outside even if the ordinary comparison would indicate month 2. | `settlement_limits` |

**Whose income?** Check Article 1 applicability first. Under the [Implementing Regulations](https://fgk.chinatax.gov.cn/zcfgk/c100010/c5194417/content.html) (2024 revision), Articles 2–5, 7 and 8 guide formation, substantive management and control, establishment, source and connection. An address alone cannot establish management. Uncertain formation stays open. Include other domestic income when classifying the enterprise. Article 3 tests the item separately under paragraphs 2 and 3. Neither priority nor double taxation follows if both tests pass. Tax amounts, treaty relief, withholding dates and Article 38 designations require separate checks.

**Which balance?** Verify eligibility under regulations 51–53 and apply [Caishui 〔2018〕 No. 15, points 2–4](https://fgk.chinatax.gov.cn/zcfgk/c102416/c5202480/content.html). Amounts enter in integer fen. Multiply profit by 12 and expenditure by 100 to compare hundredths of a fen without rounding. With 100 fen profit, 10 fen carried and 3 fen new, the cap allows 10 plus 2. No special full deductions or ordering among older balances is inferred.

Use a verified outstanding tax loss under regulation 10 and consecutive calendar tax years. Under [Caishui 〔2018〕 No. 76](https://12366.chinatax.gov.cn/bzds/059/059-5-5.html) and the [tax authority’s example](https://fgk.chinatax.gov.cn/zcfgk/c100015/c5193623/content.html), qualification in 2018 can carry a 2013 loss through 2023. Qualification in the loss year alone cannot extend that loss. The existing five-year ledger handles amounts. Reorganizations, relocation and other special policies are outside this test.

**Which clock?** Regulations 127–128 govern cycle assignment and filing even at a loss. For completed acts supply the latest applicable day or calendar month ordinal after the trigger, with extensions already accounted for. Count a partial month as the current month. No dates, holiday adjustments, attachments or liquidation filings are computed. Article 28 is unchanged. Independent text-to-model comparison and legal review remain pending. No statutory defect is asserted.
