---

## Charitable donations, delivery and use restrictions

[Charity Law of the PRC](https://mzt.fj.gov.cn/mgj/flfg/202409/t20240906_6513071.htm) · cn_06_024 · effective 2024-09-05 · checked 2026-12-15

Module `CnLaw.Semantics.Social.Charity.DonationAgreement` · namespace `CnLaw.Semantics.Charity.DonationAgreement`

| Article | Assumptions, result and limits | Theorems |
| --- | --- | --- |
| 39.1 | Acceptance by a charity and a donor request trigger the duty to sign a written agreement. Uncertainty about signature does not prove nonperformance. | `signature_pending`, `uncertain_signature` |
| 40.1 | When agreeing on use and beneficiaries, both direct and disguised designation of a person with a relevant interest in relation to the donor are prohibited. | `indirect_counts`, `relationship_needed` |
| 41.2 | Marked deterioration after a public pledge or written agreement must seriously affect business or family life. Stopping performance under this paragraph also requires a report to county-level or higher civil affairs authorities at the pledge or signing location and a public explanation. | `hardship_iff`, `report_without_explanation`, `neither_location`, `earlier_deterioration` |
| 41.1 | An eligible recipient needs breach and overdue nondelivery plus a public media pledge or a written agreement for an Art. 3 item 1–3 purpose. Educational promotion alone falls outside that purpose test. Judicial remedies additionally require refusal. | `delivery_iff`, `refusal_step`, `written_alone`, `independent_media`, `no_breach` |
| 41.1 | Read with Civil Procedure Law Art. 225. Payment orders require money or securities, no other debt dispute and possible service. A claim for specific goods fails this screen. | `order_iff`, `specific_goods` |
| 56 | Where necessary changes concern both the fundraising plan and agreement, filing with the original authority cannot substitute for donor consent. | `filing_and_consent`, `both_changes` |
| 42.2 | A charity’s breach of agreed use and misuse allow the donor to demand correction. Refusal opens complaints or reports to civil affairs authorities at or above county level, or a court action. | `escalation_iff`, `unresolved_refusal` |

Check one donation at a time. Permission to stop is distinct from its exercise. Verify breach after applicable defenses. Other grounds under [Civil Code Arts. 660 and 666](https://www.court.gov.cn/zixun/xiangqing/233181.html) remain open. Jurisdiction of the basic court, application materials and admission under the [Civil Procedure Law, Art. 225](https://www.jyg.gov.cn/fgj/zwxxgk/zc/zcfg/art/2023/art_d1d69a3a8b09493197dbe412a37115fb.html) require separate review.

These checks await independent Norm comparison and legal review. They do not assert a legislative defect.
