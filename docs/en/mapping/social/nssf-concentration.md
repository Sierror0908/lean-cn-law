## Three concentration limits for domestic investment by the National Social Security Fund

[Ministry of Finance and Ministry of Human Resources and Social Security Order No. 117](https://tfs.mof.gov.cn/caizhengbuling/202612/t20261207_4006050.htm) was signed on 27 November 2026. Under Article 59 the measures take effect on 1 January 2027, when the interim measures under Order No. 12 are repealed. The [Lean model](../../../../CnLaw/Semantics/Social/SocialInsurance/NssfConcentration.lean) takes a validated YYYYMMDD date. Before commencement, `assess` returns `beforeCommencement` first and leaves the former regime unevaluated.

### One manager and one investment target

Article 19(1) uses cost. Supply all relevant portfolios of one entrusted manager, one entry per portfolio, including zero positions. The target is a company issuing only one homogeneous security or a single securities investment fund. Units must be countable in a common integer denomination with the same acquisition cost in whole fen. Comparing units held with units issued for the company is a restricted modeling assumption. It does not cover multiple securities, varying acquisition prices or market valuation.

Let S denote issuance or total fund units, x each portfolio holding, H the sum, c cost per unit and A total National Social Security Fund assets managed by this manager. Amounts are in fen. In order, `checks` tests the following conditions.

- Aggregate holdings are at most 10% of issuance, 10H ≤ S.
- Aggregate cost is at most 10% of managed assets, 10Hc ≤ A.
- Each portfolio holds at most 5% of issuance, 20x ≤ S for every entry.
- Under paragraph 2, investment in a fund managed by the same manager requires written recognition by the National Council for Social Security Fund. Other targets do not trigger this requirement.

From commencement, zero S, c, A or H (including an empty list), or H above S yields `invalidSnapshot`. These input restrictions define the positive-position model. Recognition and completeness of the portfolio list require external verification. The model covers Article 19 of this edition only. Other provisions, sector rules, subsequent adjustments under Article 22 and permission to transfer are outside scope.

### Why each portfolio matters

A company issues 1 billion units. At 100 fen per unit and A of 125 billion fen, two portfolios holding 50 million units each reach 10% together, cost 8% of managed assets and each reach 5%. At 50,000,001 and 49,999,999 units only the recipient exceeds its limit.

Starting with all four checks satisfied, `transfer` proves that for any transfer within the donor balance, keeping all other portfolios fixed, only the recipient’s resulting 5% test determines continued success. For two portfolios within their limits, `two_portfolios` proves the aggregate issuance test holds and reaching its ceiling requires equal holdings. With three portfolios holding 5, 5 and 1 units out of 100, every portfolio passes while their sum exceeds the ceiling. The checks serve distinct purposes. No legislative defect is inferred.

In `CnLaw.Semantics.NssfConcentration`, `before_iff`, `invalid_iff` and `assessed_iff` characterize the three outcomes. `all_checks_iff` gives necessary and sufficient conditions for all four checks.
