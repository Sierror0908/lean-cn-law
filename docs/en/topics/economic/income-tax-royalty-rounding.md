# When can a fraction of a fen affect annual tax on authors’ remuneration?

See [Individual Income Tax Law](https://guangxi.chinatax.gov.cn/xxgk/zfxxgk_22500/fdzdgknr/zcfg_22514/zcwj_22515/201809/t20180914_295115.html) (2018 amendment, effective 1 January 2019), Article 6(1)(1), Article 6(2) and Schedule 1. Compare the [corpus](../../../../corpus/income_tax_law.md#L103) and [existing model](../../../../CnLaw/Semantics/Economic/Taxation/IncomeTax.lean#L31-L35).

Let `n` be a resident's annual gross remuneration for published works in fen. The model takes `⌊4n/5⌋` and floors again after multiplying by 70%. The comparison floors once at `⌊14n/25⌋`. Both use the same deductions and tax schedule.

| [Lean theorem](../../../../CnLaw/Examples/IncomeTaxRoyaltyRounding.lean) | Result |
|---|---|
| `income_gap` | The model yields one fen less exactly for residues 2, 6, 9, 11, 18 and 22 modulo 25. Otherwise the amounts agree. |
| `taxable_gap` | Given this difference, both bases vanish if modeled income falls below deductions. At equality and above, the gap survives. |
| `tax_step`, `tax_gap` | Across all seven brackets, including transitions, adding one fen to the base adds zero or one fen to tax. The same bound holds for the difference. |
| `first_tax_cent` | Salary CNY 59,944.33, authors’ remuneration CNY 100.02 and only the CNY 60,000 basic deduction give CNY 56.00 versus 56.01 in recognized remuneration, taxable bases of 33 versus 34 fen and modeled tax of 0 versus 1 fen. |

The residues give no population estimate. Article 6 supplies the rates. Intermediate precision and rounding in annual filing require further evidence. Per-payment withholding, aggregation of separately rounded payments, exemptions from filing and actual collection are outside scope.

In the [tax authority's annual filing forms](https://12366.chinatax.gov.cn/UserFiles/0000000002020010200023.html), Form A line 6 takes 20% of combined service income, authors’ remuneration and licensing income. Line 8 exempts 80% × 30% of authors’ remuneration. Question 30 of the questionnaire uses 80% × 70% directly. With only CNY 100.02 in authors’ remuneration besides salary, the exact line values are CNY 20.004 and 24.0048. Display precision alone does not establish intermediate rounding. Rounding each line before subtraction would require a separate proof.

Run `lake build CnLaw.Examples.IncomeTaxRoyaltyRounding` from the repository root.
