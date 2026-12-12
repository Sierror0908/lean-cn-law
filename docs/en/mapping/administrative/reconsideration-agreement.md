## Reconsideration of modification or termination of an administrative agreement (ReconsiderationAgreement)

[Administrative Reconsideration Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_70518816df484be18f6b38fa295750bb.html), revised 1 September 2023 and effective 1 January 2024, Article 71 paragraphs 1 and 2, corresponds to national library S036 entries `i_127` and `i_128`. The agreement and scope of reconsideration are established externally. The same function `review` covers a single modification or termination by the respondent.

| External findings | Result and theorem |
|---|---|
| Unlawful act, regardless of payment | Impose liability under paragraph 1, leaving the remedy open (`liability_iff`) |
| Lawful act, compensation legally due but unpaid | Order the respondent to provide reasonable compensation according to law under paragraph 2 (`unpaid_iff`) |
| Lawful act, payment fails statutory requirements or is unreasonable | Same order. Either finding suffices even if the other remains open (`paid_iff`, `compensation_iff`) |
| Lawful act, no payment and none due, or lawful and reasonable payment | No trigger on this ground (`noTrigger_iff`, `paid_noTrigger_iff`) |
| Lawfulness unresolved, or lawful act with unresolved grounds for compensation | Withhold judgment in the model (`pending_iff`) |

`Payment.defect` uses the kernel's `FactStatus`. A wholly unknown payment history remains unresolved. By `payment_matters_iff`, two payment histories can yield different outcomes exactly when lawfulness is established. Neither a pending assessment nor lack of a trigger implies dismissal.

The [Implementing Regulations of the Administrative Reconsideration Law](https://www.beijing.gov.cn/zhengce/gwywj/202611/t20261117_4949299.html) (revised by State Council Order No. 836, effective 1 July 2026) list agreement types in Article 10. Article 62 items 2–5 distinguish performance, revoking the act of modification or termination or declaring it unlawful, revoking or terminating the agreement itself, and remedial measures, damages or reasonable compensation. The model leaves open continued performance, remedial measures, damages and other forms of liability under paragraph 1. It selects no combination or amount. Separate formation or performance disputes require separate review. No defect is registered.
