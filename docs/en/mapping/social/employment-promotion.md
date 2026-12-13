---

## Employment Promotion Law: documents and deposits held by employment agencies

The [PRC Employment Promotion Law](https://www.jyg.gov.cn/rsj/zwxxgk/zc/gjfg/jycy/art/2022/art_e4fecc8f78e7429ab0c267e397024588.html) (`cn_06_019`) took effect on 2008-01-01. This model uses the amendment effective 2015-04-24.
Module `CnLaw.Semantics.Social.EmploymentPromotion.AgencyLiability`, namespace `CnLaw.Semantics.EmploymentPromotion`.

| Provision | Test and limits | Public theorems |
| --- | --- | --- |
| Art. 41(4) | An employment agency violates this item by withholding a worker’s documents or collecting a deposit from a worker. Agency status and each act can be undetermined. | `prohibited_iff`, `unresolved_conduct` |
| Art. 66, paras. 1–2 | The labour authority orders return to the worker within a specified period. Other laws govern penalties for withholding documents. Collecting deposits also triggers a fine. Both paragraphs can apply. Neither specifies the number of days. | `prohibition_split`, `orders_when_agency`, `both_orders_iff` |
| Art. 66, para. 2 | The range is CNY 500 to 2000 per person, inclusive. For a verified positive count n, an accepted total lies between 50000 × n and 200000 × n fen. | `fine_iff`, `rejected_iff`, `total_bounds`, `single_fine_iff` |

Two amounts of 50000 fen pass. Changing them to 49999 and 50001 preserves the total of 100000 fen but puts the first below the minimum. For one person, 200000 fen passes and 200001 fails. Withholding documents alone does not trigger the deposit fine.

`checkFine` tests the ordinary range. An unknown or zero headcount, a count mismatch or unresolved agency status yields `none`. This leaves the schedule uncertified and implies no exemption. One entry per affected worker is externally verified. Payments are not counted separately. The model imposes no itemisation requirement on the written decision.

[Human Resources Service Agency Regulations](https://chinajob.mohrss.gov.cn/h5/c/2023-07-03/381610.shtml) (effective 2023-08-01), Art. 27 para. 2 and Art. 45, address disguised deposits and penalty referrals. The scope of commercial human resources service providers requires separate verification. Review remains open on repeated payments by one worker and the classification of disguised deposits. No conclusion is drawn on overlapping penalties, individual relief or legislative defects.
