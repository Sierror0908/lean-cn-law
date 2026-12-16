## Protection orders · filing, venue, ruling times and reconsideration

[Anti-Domestic Violence Law of the PRC](https://www.szgm.gov.cn/xxgk/qbmbscxxgkml/qtgzb_118011/xxgk/zcfg_118017/gjsszcfg_118018/content/post_4536164.html) (adopted 2015-12-27, effective 2016-03-01, `cn_06_023`). Module and namespace `CnLaw.Semantics.Social.ProtectionOrders.FilingAndReview`.

| Provision | Facts, results and boundaries | Theorems |
| --- | --- | --- |
| Art. 24 | A written request suffices as to form. Genuine difficulty permits an oral request and triggers the court’s recording duty. Failure to record is separate. Uncertain difficulty leaves the oral route unresolved. | `oral_route`, `omission_iff`, `written_suffices` |
| Art. 25 | A primary court needs a link to either residence or the place of the incident. The last link suffices even when both residences are unknown. | `venue_iff`, `occurrence_alone` |
| Art. 28 | From acceptance to grant or rejection, allow up to 24 hours if urgent and 72 otherwise. Uncertain urgency matters only above 24 and through 72 hours. | `timely_iff`, `late_iff`, `urgency_matters` |
| Art. 26 | An order must also take the form of a court ruling. Beyond 72 hours the combined test fails even if form remains unknown. | `order_iff`, `late_regardless_of_form` |
| Art. 31 | An applicant opposing rejection or respondent opposing the order may apply once to the original court within five days of effect. A respondent opposing rejection falls outside these routes. | `reconsider_iff`, `spent_right`, `respondent_against_rejection`, `applicant_against_rejection` |
| Art. 31 | Eligibility does not establish pending review. Reconsideration does not stay enforcement of a lawfully issued order during review. | `non_suspension_iff`, `review_and_execution` |

Use the same case, court, ruling and objector throughout. Determine acceptance and decision times externally and supply exact counted seconds under the applicable procedural rules. The endpoints are 86400 and 259200 seconds. One more second exceeds each respective limit. Do not discard partial hours. Determine the five-day window from legal effect, including the final day and any lawful adjustment, independently of service. Unknown facts remain unresolved. Failure to establish the non-stay rule does not imply a stay.

The [SPC procedural note](https://www.court.gov.cn/zixun/xiangqing/23441.html) and [2022 provisions](https://www.court.gov.cn/fabu/xiangqing/366021.html), Arts. 1, 6 and 7, inform scope. Proxy filing, proof, competing venues, merits and the validity of rulings are outside this model. Examples are synthetic. No independent Norm comparison was performed.
