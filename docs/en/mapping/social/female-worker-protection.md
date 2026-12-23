## Can an employer assign grade III physical work before seven months of pregnancy?

[Labor Law of the PRC](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_d9aa750028b14b99a776cb93726a360d.html), Articles 59–63, as amended and effective on 2018-12-29 (`cn_06_010`).

Module and namespace `CnLaw.Semantics.Social.WorkingHours.FemaleWorkerProtection`.

No. At six months of pregnancy, assigning grade III work on a night shift breaches the task restriction in the first sentence of Article 61. The second sentence's seven-month threshold has yet to be reached. At seven months the same assignment also breaches the night-work restriction. If pregnancy is confirmed but its duration is unknown, the task restriction remains clear and the night-work finding is pending. Other restrictions need separate checks.

| Provision | Test | Theorems |
|---|---|---|
| Article 59 | Underground mining, grade IV physical work or any other generally prohibited work suffices. | `general_iff` |
| Article 60 | During menstruation, any work at height, at low temperatures, in cold water or at grade III triggers the restriction. | `menstrual_iff` |
| Article 61 | Task protection covers pregnancy throughout. From seven months, extended hours and night work are each prohibited. | `pregnancy_iff`, `seventh_month` |
| Article 62 | A verified birth and at least ninety days of leave meet this floor. Unknown days remain unresolved. | `leave_iff` |
| Article 62 and Special Provisions Article 7(1) | Compare `MaternityLeave.totalDays`. Its birth leave meets the statutory floor for every positive infant count. For an uncomplicated singleton birth, ninety to ninety-seven days still fall below the special provision's ninety-eight days. | `special_leave_meets_floor`, `singleton_gap_iff` |
| Article 63 | Nursing any infant under one triggers scheduling protection. Task restrictions additionally require grade III or other work prohibited during nursing. For one infant with complete records, cross-check scheduling against `BreastfeedingProtection.assess` under Special Provisions Article 9. | `nursing_iff`, `single_infant_agreement`, `nursing_records` |
| Articles 59, 60, 61 and 63 | Any applicable task restriction suffices. Either pregnancy or nursing can trigger scheduling protection. Check actual assignment of tasks, extended hours and night work separately. | `review_exact` |

Assess a single assignment at a single point in time. If only part was assigned, check that part separately. Record whether the assignment includes any grade III or IV tasks. Verify each of the three residual work categories under the applicable standards. Menstruation and pregnancy are mutually exclusive here. Check nursing independently. Only include verified completed ages in months for infants actually nursed. Twelve months marks the first birthday. One known infant below that age suffices even with an incomplete list. A list containing only older children must be complete to rule out the protection.

The employer and female employee must fall within the Labor Law. Both comparisons assume that the [Special Provisions on Labor Protection of Female Employees](https://xzfg.moj.gov.cn/front/law/detail?LawID=343) (State Council Order 619, effective 2012-04-28) also apply. The model leaves local extensions, miscarriage leave, nursing hours, penalties and other legal restrictions to separate checks.

### Checking the structured records against the text

Articles 59 and 60 cover three general categories and four kinds of work during menstruation. Articles 61 and 63 each contain two prohibitions addressed to the employer. Separate clauses identify task and scheduling restrictions. The scheduling checks also verify which employees the pronoun refers to. Article 62 checks the right holder, childbirth condition, leave and the minimum of ninety days. The seven projections test the relevant actors, conditions, terms and quantities. Omitting a residual category, changing at least seven months to over seven months, reversing the first-birthday cutoff or substituting the special provisions’ leave period prevents a match.
