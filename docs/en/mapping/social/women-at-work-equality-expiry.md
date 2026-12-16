## Equal treatment at work, maternity and contract expiry

[Law of the PRC on Protection of Women’s Rights and Interests](https://gzca.miit.gov.cn/zwgk/zcwj/zcfg/art/2022/art_47b4c78a8f52484587e1b198c52fa909.html) (revised 2022-10-30, effective 2023-01-01, `cn_06_007`). Module and namespace `CnLaw.Semantics.Social.WomenAtWork.EqualityAndExpiry`.

| Provision | Facts, results and boundaries | Theorems |
| --- | --- | --- |
| Art. 45 | Unequal remuneration for equal work triggers the first rule. Unequal benefit rights can be established independently of equal work. | `pay_gap_iff`, `benefits_independent` |
| Art. 46 | Check promotion, grade, technical titles and positions, training or another confirmed matter. Known training with unresolved discrimination remains unresolved. | `discrimination_iff`, `training` |
| Art. 47(2) | Menstruation, pregnancy, childbirth or nursing independently trigger protection. | `special_iff` |
| Art. 48(1) | Check a reduction in pay or benefits, limits on advancement or appointments, dismissal or unilateral rescission against its cause. A pay cut during pregnancy alone cannot establish causation. | `adverse_iff`, `pay_cut_needs_cause` |
| Art. 48(2) | Expiry during pregnancy or lawful maternity leave triggers extension to the end of leave, subject to lawful employer rescission or termination or the worker’s lawful request for either. A disputed exception can leave extension unresolved. | `extension_iff`, `requested_end`, `uncertain_exception` |
| Art. 45 | This row concerns the Labor Contract Law. Pregnancy, childbirth or nursing triggers Art. 42(4). With no exceptions both laws cover overlapping childbirth and maternity leave. Nursing alone after leave still supplies a Labor Contract Law ground. The Art. 42(2) injury referral remains separate. | `labor_ground_iff`, `nursing_after_leave`, `leave_and_childbirth` |

The final row uses [Labor Contract Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_0abfdd261c03417b949df19d869add8d.html) (amended 2012, effective 2013-07-01, `cn_06_018`), Arts. 42(4) and 45. Verify an active labor contract reaching expiry at the same instant. Extension runs to cessation of the relevant circumstance. Do not automatically apply it to appointment or service agreements. Only the three specified periods are modeled. Check other grounds and the work-injury referral separately. Loss of one statutory ground cannot by itself authorize termination.

Verify the woman worker and employer, the periods and the actual cause of each measure separately. Open categories require independent support. Ordinary expiry alone cannot serve as proof of a lawful exception. Leave length, actual termination date, damages and retirement discrimination under Article 48(3) are outside scope. Scenarios are synthetic. No independent Norm comparison was performed.
