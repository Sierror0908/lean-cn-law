## Can a restriction on assignment be invoked against the assignee? (`CnLaw/Semantics/CivilCommercial/Contracts/AssignmentRestriction.lean`)

[Article 545(1)–(2) of the Civil Code of the People’s Republic of China](https://www.court.gov.cn/zixun/xiangqing/233181.html) (adopted 28 May 2020, effective 1 January 2021, see `corpus/civil_code_contracts.md`) covers assignments in whole or in part. This model considers the assignee as the third party.

`assess` first checks whether the nature of the claim or the law bars assignment (paragraph 1, items 1 and 3). Paragraph 2 cannot displace either bar even if a contractual restriction also applies. The assessment stops if the remaining requirements have not been confirmed. A separate result records the absence of an applicable contractual restriction (item 2).

Where the agreement is the only restriction, `money_cannotInvoke` proves that it cannot be invoked against the assignee of a monetary claim for any positive number of fen, even if good faith is unresolved. An assignee who knew of the restriction and was found to lack good faith remains protected for a purchase price claim of CNY 100,000 (10,000,000 fen). For an otherwise assignable claim for delivery, the same assignee lacks paragraph 2 protection. A good-faith assignee is protected, and an unresolved finding leaves the question open. Good faith is determined externally. `faith_changes_result_iff` proves that changing this finding changes the result exactly for non-monetary claims restricted solely by agreement.

Lack of protection does not establish invalidity. Protection does not discharge potential liability for breach. See `DebtAssignmentNotice` for notice under Article 546. No defect is registered.

---
