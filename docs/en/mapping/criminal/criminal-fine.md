## Fine instalments and hardship relief

[Model](../../../../CnLaw/Semantics/Criminal/Sentencing/CriminalFine.lean) · [Sources and input boundaries](../../topics/criminal/criminal-fine.md)

| Provisions | Scope | Theorems |
|---|---|---|
| Criminal Law Art. 53(1), Criminal Procedure Law Interpretation Art. 523(1) | Maturity and compulsory collection, grouped by enforcement stage | `due_positive_iff`, `expired_accounting`, `no_acceleration`, `compel_iff`, `no_arrears_iff` |
| Same provisions | Residual debt, completion of the principal sentence and cumulative recovery cap | `follow_up`, `collect_exact`, `collect_conservation`, `completion_and_application` |
| Criminal Law Art. 53(2), Criminal Procedure Law Interpretation Art. 524 | Evidence, ruling within one month of receipt, effects of extension and remission | `review_duties`, `timely_iff`, `extension_preserves_debt`, `credit_exact` |
