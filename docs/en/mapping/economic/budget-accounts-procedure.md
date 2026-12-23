## Reviewing draft final accounts and distinguishing the two filings

Module `CnLaw.Semantics.Economic.Budget.AccountsProcedure`, namespace `CnLaw.Semantics.Budget.AccountsProcedure`.

[Budget Law of the PRC](https://sjt.ln.gov.cn/sjt/sjzc/flfg/2026092410042787974/index.shtml) (`cn_05_019`), [second amendment effective on promulgation](https://www.sdcourt.gov.cn/jningweisfy/385991/385992/7106187/index.html) on 2018-12-29. The passages checked on 2026-12-22 match the pinned mirror `CnLawNational/N/Economic/S019/Part002.lean`.

| Article | Scope and boundary | Theorems |
| --- | --- | --- |
| 74(1) | A department must prepare its draft after the budget year closes and within the time prescribed by the State Council. If only the first fact is known, timing remains unresolved. | `department_closing_time` |
| 75(2) | Second sentence only. General public budget expenditure must reach 项 by function and 款 by economic nature. Meeting the functional requirement alone fails if the economic detail is inadequate. | `accounts_dual_classification` |
| 76(1) | Departments must review subordinate drafts, consolidate their own draft and submit it on time to the same-level finance department. Timely delivery cannot cure omitted review. | `accounts_department_return` |
| 76(2) | The finance department has grounds to correct a same-level departmental draft if its review reveals a breach of law or administrative regulation. A late return may reveal a breach and a timely one need not. | `accounts_correction_power`, `accounts_return_vs_power` |
| 77(2) | For local finance departments at county level or above, the same-level government audit department must finish auditing before submission to that government. Submission offsets of −1, 0 and +1 give failure, failure and success. Either missing position leaves the order unresolved. | `accounts_audit_sequence` |
| 79(2) | Standing committees at county level or above must consider the same-level government's audit report on prior-year budget execution and other fiscal receipts and expenditure when reviewing the draft. Correct sequencing cannot cure omission of the report. | `accounts_report_considered`, `accounts_audit_vs_report` |
| 81(1) | A local government filing with the next higher government must include its own approved accounts and those filed by the next lower level. Delivery without its own accounts fails. | `accounts_upward_contents` |
| 81(2) | Governments at county level or above must aggregate lower-level filings and then file with their own standing committee. Upward filing cannot replace this step. This paragraph does not require including their own accounts. | `accounts_committee_filing`, `accounts_filing_independence` |

Each check concerns one year and one subject matter. An inapplicable actor or matter, uncertain scope or conflicting evidence leaves the result unresolved. For example, a finding attributed to a review that records say never occurred requires verification. Within a confirmed scope and with consistent evidence, any failed requirement defeats the test, all must hold for success, and other cases remain unresolved. Authority to correct implies neither a duty nor actual correction.

Prescribed timing and timely delivery require external evidence. Positions encode order only. Equal positions mean simultaneous events. Leave positions missing if the order within a day is unknown. Filing comparisons assume a lower-level filing exists. Article 77 covers only the order before government scrutiny, leaving township reconsideration after revocation under Article 82 outside scope. The existing statutory periods topic covers Article 80 reply deadlines.
