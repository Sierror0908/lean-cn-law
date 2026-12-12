## Tenant priority in enforcement free of a lease

[Supreme People's Court interpretation on enforcement objection suits](https://www.court.gov.cn/zixun/xiangqing/471731.html), Fa Shi [2025] No. 10, effective 24 July 2025 under Article 23. Article 20(1) maps to `CnLaw/Semantics/Procedural/CivilProcedure/LeaseExecution.lean`.

| Established facts and timing | Theorems |
| --- | --- |
| Relief is confined to the lease term. The outsider signed a valid written lease with the judgment debtor, lawfully possesses and uses the same asset, and paid rent as agreed. No additional requirement to prepay all rent before seizure applies in the model. | `missing_condition` |
| For an ordinary claim, signing and possession with use must both precede seizure. Either event at or after seizure defeats both tests. | `ordinary_iff`, `at_or_after_seizure` |
| Both events must also precede creation of the mortgage to prevail against it. The tests coincide if seizure occurs at or before creation. | `mortgage_iff`, `mortgage_implies_ordinary`, `same_when_seized_first` |
| Given the common conditions, only the ordinary test passes exactly when mortgage creation ≤ later event < seizure. | `ordinary_only_iff`, `converse_fails`, `possession_boundary` |

The outsider has brought an objection suit over enforcement free of the lease, including sale by auction or private sale. Natural numbers preserve actual order. Mortgage creation is determined externally. Objections to enforcement subject to a lease and subsequent suits under Article 20(2)–(3), and sham litigation under Article 21, require separate review. A false result from `qualifies` establishes only that the paragraph 1 test fails. It implies neither a final disposition nor a legislative defect.
