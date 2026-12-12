## Termination of reorganization and declaration of bankruptcy (`CnLaw/Semantics/CivilCommercial/Bankruptcy/ReorganizationTermination.lean`)

[Enterprise Bankruptcy Law Art. 78 (2007-06-01)](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_d60b9e67b65240e4a739143cca5b57a6.html) During reorganization as defined by Art. 72, a request by the administrator or an interested party and any one ground require the court to order termination of reorganization and declare the debtor bankrupt. Item (1) requires continued deterioration in both operations and assets with no prospect of rescue. Item (2) covers debtor fraud, malicious depletion of the debtor’s assets or other conduct significantly adverse to creditors. Item (3) requires debtor conduct that prevents the administrator from performing duties. Items (2) and (3) apply even if rescue remains possible. Deteriorating operations alone do not suffice. Other grounds such as Arts. 79(3) and 88 remain separate.

The model takes judicial findings as inputs. Restoring the prospect of rescue changes the duty exactly when the period and request requirements hold and item (1) was the sole ground.

| Model | Theorems |
|---|---|
| `Art78Facts`, `art78Duty` | `art78_trigger_iff`, `art78_missing_prerequisite`, `art78_deterioration_only`, `art78_rescuable`, `art78_debtor_prevents_performance`, `art78_rescue_changes_duty_iff` |
