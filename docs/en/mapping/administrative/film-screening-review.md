## Film release decisions, expert review and resubmission

[Film Industry Promotion Law of the PRC](https://www.chinafilm.gov.cn/xxgk/zcfg/flfg/201611/t20161107_1460.html) (version in force from 2017-03-01, `cn_04_062`). Module `CnLaw.Semantics.Administrative.Film.ScreeningReview`, namespace `CnLaw.Semantics.Film.ScreeningReview`.

| Article | Facts and consequences | Theorems |
| --- | --- | --- |
| 17(1) | A legal person or other organization sends its completed film to the national or provincial film authority. Submission does not prove acceptance. | `destination_iff` |
| 17(2) | Count from acceptance. Day 30 is within the limit, day 31 is late and an unknown count remains unresolved. | `late_iff`, `last_counted_day` |
| 17(2) | Compliance requires approval, permit and publication. Noncompliance calls for refusal, written notice and reasons. | `grant_steps`, `refusal_steps`, `no_reasons` |
| 18 | With 4 confirmed and 1 pending, confirming that expert establishes the minimum. At most 4 is insufficient. | `not_enough`, `pivotal`, `qualify_one` |
| 18(1) | At least 5 experts, an opinion and material reliance on it are all required. A qualifying objection gives the competent authority discretion to arrange another review. | `review_iff`, `review_controls`, `reassessment_iff` |
| 19 | A licensed film needing a content change must be resubmitted. Objection and change are independent. | `resubmit_iff`, `separate_routes`, `objection_without_permit` |

Use a complete roster for each round. An expert from the pool also hired for the subject counts once. If the roster is incomplete, the headcount is unresolved. Article 18 concerns objections to opinions. Remedies against final decisions and the original permit’s validity are outside scope.

The [China Film Administration service entry](https://www.chinafilm.gov.cn/bsfw/xzspsxqd/27026dyjbbhybtcbahzhdypsc/27026002dypsc/) gives a 30-working-day commitment excluding expert review and relevant interdepartmental review. Articles 42, 45 and 82 of the [Administrative Licensing Law](https://www.samr.gov.cn/tzsbj/zcfg/flfg/art/2021/art_df78c16b57a842b2acb3dcc9e2ec303b.html) each have their own scope. Only independently verified elapsed units are compared. The model does not automatically apply a service commitment, default deadline or calendar-day count.
