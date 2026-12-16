---

## Leaving a farmers’ specialized cooperative

[Law on Farmers’ Specialized Cooperatives](https://nyncw.sh.gov.cn/fl/20190621/0009-117708.html) · cn_03_021 · effective 2018-07-01 · checked 2026-12-15

Module `CnLaw.Semantics.CivilCommercial.Cooperative.MembershipExit` · namespace `CnLaw.Semantics.Cooperative.MembershipExit`

| Article | Assumptions, result and limits | Theorems |
| --- | --- | --- |
| 25 | Absent a charter variation, a written request goes to the chair or board. Meeting only the three-month lead time suffices for a citizen but fails the six-month rule for enterprises, public institutions and social organizations. Unknown class leaves the result open. Missing both deadlines fails. A controlling charter variation selects the complete adjusted test. | `different_notice`, `special_controls`, `missed_both` |
| 51 | Processing also requires ruling out dissolution under Art. 48(1) and court acceptance of a bankruptcy petition. Acceptance bars processing. Filing alone leaves acceptance unresolved. | `processing_iff`, `acceptance_blocks`, `unresolved_petition` |
| 26.1–3 | A breach of the charter or a members’ or delegates’ resolution, or serious harm to other members and the cooperative, supplies a ground. Either competent assembly may approve. An opportunity to speak remains necessary. Expulsion is discretionary. | `hearing_necessary`, `vote_alone`, `delegates_can_approve` |
| 26.4 | Read with Art. 25. Confirmed withdrawal or expulsion ends membership at the close of the accounting year. Neither ends it earlier. | `before_close`, `either_at_close` |
| 27 | Pre-exit contracts with the cooperative continue by default. Either the charter or a separate agreement can displace this rule. An unresolved exception can keep the result open. | `continuation_iff`, `agreement_overrides` |
| 28.1 | At year-end a confirmed expulsion feeds the settlement test. Recorded contributions and reserve shares are returned under charter terms. Pre-exit distributable surplus follows Art. 44 even if losses remain unresolved. | `account_entries`, `allocation_at_close`, `independent_balances` |
| 28.2 | Internal allocation under the charter covers the cooperative’s pre-exit losses and debts separately. Later debts fall outside this paragraph. | `debt_scope` |

Ordinary cooperatives only. Art. 62 separately governs unions. Supply verified accounting years, calendar-month cutoffs and charter coverage. Withdrawal and expulsion are independently established. The procedural screen does not decide validity. Amounts, maturity, setoff and external liability are outside the settlement test.

These checks await independent Norm comparison and legal review. They do not assert a legislative defect.
