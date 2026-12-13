---

## Prison Law, Articles 85, 86 and 111 — Family visits and special leave

[PRC Prison Law](https://sfj.sjz.gov.cn/columns/0e9966b3-edd0-4175-bd87-231efafe3778/202606/18/9265f6f2-b2f9-432e-9eaa-0acc6ad4c10c.html) (`cn_04_022`, revised 2026-04-30, effective 2026-11-01).
The [model and quotations](../../../../CnLaw/Semantics/Administrative/Prison/Leave.lean) use three-valued facts. Meeting the conditions gives the prison discretion. Actual approval is assessed separately.

| Provision | Scope and boundaries | Theorems |
| --- | --- | --- |
| Art. 85 para. 1 | A fixed term imposed directly or by commutation, at least half served, consistently good conduct, no risk of reoffending, a personal written undertaking and a relative’s guarantee. With all other conditions met, an unverified guarantee leaves the result open. | `visit_iff`, `guarantee_status` |
| Art. 85 para. 1 | In common exact units, 4/10 and 5/11 fall short while 5/10 and 6/11 qualify. A zero total or service beyond the total leaves the ratio undetermined. The applicable term and credits require external assessment. | `half_iff`, `half_invalid_iff` |
| Art. 85 para. 2 and end of Art. 86 | Approval triggers prompt notice by the prison to the public security organ at the destination, prompt reporting by the prisoner and active submission to supervision there. Prison police escort prisoners on special leave. Performance and the reasonableness of frequency and duration are outside scope. | `duties_iff` |
| Art. 86 | The same two sentence categories and a personal written application. A spouse, lineal relative or guardian is critically ill or has died, or a major family event requires personal attention outside prison. A critically ill guardian may qualify even at 4/10 served. | `special_iff` |
| Art. 111 (leave only) | Conditions may be relaxed appropriately for juveniles. If the baseline fails, verify whether an appropriate relaxation applies and its conditions are met. Missing evidence leaves this open. The adult baseline is unchanged. | `relaxation_iff`, `adult_unchanged` |

### Prior evidence for Article 31 paragraph 2 and questions for review

The [existing proof](../../../../CnLaw/Findings/NationalAudit/Administrative.lean#L299) comes from [#1716](https://github.com/lean-cn-law/lean-cn-law/pull/1716), review item `ccfc919e5a09`.
`prison_art31_fugitive_capture_after_30days_unsat` proves that capture more than 30 days after receipt followed by delivery at or after capture misses a fixed 30-day limit. The statute specifies one month. The arithmetic result alone cannot determine statutory expiry. The proof and review status remain unchanged.

Review the scope of necessity in Article 86, the basis for relaxation in Article 111 and how to count months and time spent in pursuit under Article 31. No legislative defect is asserted.
