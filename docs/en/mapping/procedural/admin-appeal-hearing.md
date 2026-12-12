## Administrative Litigation Law, Articles 86 and 87 on appeal proceedings

[AdminAppealHearing](../../../../CnLaw/Semantics/Procedural/AdministrativeLitigation/AdminAppealHearing.lean) uses three-valued facts for lawfully accepted administrative appeals. [Sources and scope](../../topics/procedural/admin-appeal-hearing.md)

| Provision and question | Function | Theorems |
|---|---|---|
| Article 86 permits omission under cumulative conditions. Any new matter, including new grounds alone, blocks it. | `mayOmit` | `mayOmit_iff`, `hearingRequired_iff`, `newMatter_requires_hearing`, `groundsOnly` |
| Articles 86 and 87 require a panel and full review in either mode. | `check` | `check_iff`, `missingDuty_rejected`, `bothModes_iff`, `unresolved_iff` |
