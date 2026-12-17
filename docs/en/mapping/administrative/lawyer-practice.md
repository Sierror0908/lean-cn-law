---

## Lawyer licensing, evidence gathering and restrictions on practice

The [Lawyers Law of the PRC](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=107061) (cn_04_027) was amended for the fourth time on 2026-08-28, effective 2026-09-01 under [Presidential Order 84](https://www.court.gov.cn/zixun/xiangqing/510011.html). On 2026-12-17 the quoted text matched the Ministry of Commerce republication and the pinned mirror.

Module `CnLaw.Semantics.Administrative.Lawyer.Practice`, namespace `CnLaw.Semantics.Lawyer.Practice`. Each row tests the stated conditions only. No single result determines licensing, a penalty or liability.

| Provision | Facts that change the result | Proof |
| --- | --- | --- |
| 8 | All ordinary requirements apply. Either recognized prior credential suffices for the qualification check. A full year at a law firm meets the 1-year minimum. | `ordinary_iff` |
| 9.3 | Review within 20 days of acceptance and decision within 10 days of receipt each include the last day. A split of 21 and 9 days totals 30 but misses the first deadline. | `separate_limits`, `no_pooling` |
| 9.3 | Both the review opinion and all application materials must go to the justice department of a province, autonomous region or centrally administered municipality. Dispatch does not establish receipt. | `forwarding_iff` |
| 10 | Incapacity or limited capacity, dismissal from public office and revocation of either professional certificate each suffice for refusal. Disregard negligent offences individually. A punished non-negligent offence still counts. | `negligence_only`, `independent_bars` |
| 11 | Both senior title and equivalent expertise routes require relevant legal knowledge, at least a bachelor’s degree, 15 full years in a shortage field, full-time application and a successful assessment by the State Council’s justice department. | `specialist_iff` |
| 12 | After approval, improper procurement of the certificate or ineligibility at approval triggers both provincial duties. Revoking the decision alone leaves cancellation of the certificate outstanding. | `both_steps` |
| 14 | Civil servants cannot concurrently practise as lawyers. Lawyers serving on a people’s congress standing committee may neither act as litigation agents nor conduct a defence during their term. | `distinct_restrictions` |
| 38 | Personal inquiry requires a practising certificate, firm documentation and relevance. An instructed lawyer with a case-related need may ask either body to obtain evidence. Only a court is named for requesting witness attendance. | `inquiry_requirements`, `witness_route` |
| 40.2 | Protection for courtroom representation or defence opinions requires ruling out danger to national security, malicious defamation and serious disruption of courtroom order. | `protected_iff` |
| 41.2 | For information learned in practice that a client or another person wants withheld, the exception requires a planned or ongoing crime endangering national or public security or seriously endangering another person’s physical safety. Property loss alone does not suffice. | `property_alone`, `danger_and_stage`, `confidentiality_subject` |
| 51.1.4 | For litigation agency or defence after leaving a court or procuratorate, the final day of the 2-year period counts. Compare requiring prior judicial or prosecutorial office with the text alone. Unconfirmed lawyer status or sequence leaves the result open. | `last_day`, `role_difference`, `missing_period`, `outside_subject`, `departure_required` |

**Assumptions and counterexamples**

- Facts can be established, negated or undetermined. Record conflicting evidence as undetermined. An independent ground for refusal can still control. For Article 10 an empty list confirms no punished offences. Include an unknown entry if records are incomplete.
- Years are completed years. Article 9 covers forwarding and the two limits in paragraph 3 only. Counting conventions, calendars, exclusions and extensions are external. Article 51 uses the signed distance from the independently determined final day of the 2-year period. The preceding, final and following days have offsets −1, 0 and 1. No civil dates or fixed year-to-day conversion enter the model.
- Article 11 identifies the assessing authority. The model leaves the issuer open. Article 12 distinguishes revocation from cancellation. Article 38 does not guarantee approval. Article 40 exceptions do not establish liability. An exception under Article 41 paragraph 2 neither displaces paragraph 1 nor establishes a reporting duty.
- **For legal review**. A former court employee who never served as judge or prosecutor represents a litigant as a lawyer on the last day of the 2-year period. Article 51 paragraph 1 item 4 reaches the case on the departure reading. Importing the office requirement of Article 44 paragraph 1 excludes it. Unknown prior office leaves the latter reading open. The model selects neither reading and imposes no sanction.
- [Judges Law, Article 36](https://wb.flk.npc.gov.cn/flfg/PDF/2806a7bac49440149371565183ee27e3.pdf) and [Prosecutors Law, Article 37](https://www.ah.jcy.gov.cn/jwgk/fgsd/201904/t20190424_2550919.shtml) restrict representation and defence as a lawyer for 2 years for the respective officeholders. Cases handled by the former institution and guardian or close-relative exceptions require separate review. [Joint opinion, Articles 2 and 3](https://www.court.gov.cn/fabu/xiangqing/329931.html) also covers other departing court and procuratorate staff who were civil servants at departure. Lack of judicial or prosecutorial office alone cannot establish freedom to act. The opinion does not cover everyone. These sources provide context only for existing review item `bac8945dd692`. No legislative defect is asserted.
