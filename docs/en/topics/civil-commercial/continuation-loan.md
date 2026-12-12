# Priority of operating loans after acceptance of a bankruptcy petition

[中文](../../../topics/civil-commercial/continuation-loan.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/Bankruptcy/ContinuationLoan.lean)

## Which authorization was in place when the loan was taken?

The [Supreme People's Court Interpretation III on the Enterprise Bankruptcy Law](https://www.court.gov.cn/zixun/xiangqing/148662.html) took effect on 28 March 2019. The model applies Article 2(1) as [amended by Fa Shi [2020] No. 18](https://www.court.gov.cn/fabu/xiangqing/282631.html), effective 1 January 2021, with reference to Article 42(4) of the [PRC Enterprise Bankruptcy Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_d60b9e67b65240e4a739143cca5b57a6.html), effective 1 June 2007.

Only the administrator or a debtor in possession borrowing to continue the debtor's operations qualifies. Event numbers distinguish events even on the same day. At least one authorization covering this loan must follow acceptance and precede borrowing.

- The creditors' meeting adopted a resolution at or after the opening of the first meeting.
- The court granted permission strictly before the first meeting opened. Permission at opening fails this test. If the meeting has yet to open, use a marker beyond the observation period.

`permission_window` compares the grant with the meeting. For borrowing after the meeting, the continued applicability of earlier permission must be established separately. The debtor's authority to manage, the decision to continue operations and procedural requirements including approvals and reporting under Articles 26, 69 and 73 are external checks. Subsequent ratification is outside scope.

## How much of 100 fen in proceeds can the lender recover?

For a qualifying loan, the court supports a claim to priority over ordinary bankruptcy claims. It denies priority based solely on this loan status over a claim already secured on specific property. If the conditions fail, `none` leaves validity and other grounds for recovery open. Article 2(2) permits a separate mortgage. Where the property was already mortgaged before acceptance, Civil Code Article 414 governs mortgage ranking separately.

`payments` models liquidation of a single asset with the earlier security exercised. There are no other assets, expenses, competing common-benefit debts, employee claims, taxes or similar claims. The Article 132 transition, new security and suspension of enforcement during reorganization are excluded. Under Articles 109 and 110 the earlier secured creditor recovers first. Any deficiency joins the ordinary pool, in which case proceeds are exhausted.

Before the first meeting the administrator obtains permission and borrows 30 fen. With proceeds of 100 fen and a secured claim of 80 fen, the lender receives the remaining 20 fen and ordinary creditors receive zero. `maximal_recovery` proves that no allocation preserving secured recovery and respecting the proceeds and loan caps can pay the lender more. With proceeds of 111 fen, a debtor in possession borrowing 30 fen after a resolution, the same secured claim of 80 fen and ordinary claims of 5 fen, the lender recovers in full and ordinary creditors receive 1 fen. Both examples test priority and make no finding of a legislative defect.
