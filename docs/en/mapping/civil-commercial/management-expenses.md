## Necessary expenses and the benefit cap in management without mandate (`CnLaw/Semantics/CivilCommercial/Contracts/ManagementExpenses.lean`)

[PRC Civil Code](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html), adopted on 28 May 2020 and effective from 1 January 2021, checked against `corpus/civil_code_contracts.md`. The model covers only necessary expenses incurred in managing another's affairs, in whole nonnegative fen. Necessity, preventive purpose, true wishes and the benefit received require external findings. Compensation for the manager's losses and allocation among multiple claims are excluded.

| Provision | Boundary in `assess` | Theorems |
|---|---|---|
| Art. 979(1)–(2) | Either a statutory or an agreed duty puts the case outside scope. Without either duty or ratification, full reimbursement requires a loss prevention purpose and conformity with the beneficiary's true wishes, subject to the exception for wishes that violate law or offend public order or good morals. The amount of benefit does not cap this route. | `duty_excludes`, `full_iff` |
| Art. 980 | In the same unratified, duty-free setting, the lesser amount applies only when Article 979 fails, Article 980 is separately established and the benefit is positive. A missing finding or zero benefit leaves this route unavailable without deciding other claims. | `limited_iff`, `no_basis_iff` |
| Art. 980 amount | The cap is the greatest amount within both constraints. A reduction occurs exactly when the benefit falls below expenses. Equal amounts yield no reduction and zero expenses give a zero cap. | `limited_greatest`, `limited_boundary` |
| Art. 984 | Absent either duty, subsequent ratification invokes the relevant mandate contract provisions from the start of management. A different intention expressed by the manager triggers a separate exception. Neither route computes an amount. | `ratification_routes` |
