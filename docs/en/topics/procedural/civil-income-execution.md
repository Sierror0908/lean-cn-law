# How much income can a court collect this period?

[中文](../../../topics/procedural/civil-income-execution.md) · [Lean proofs](../../../../CnLaw/Semantics/Procedural/CivilProcedure/CivilIncomeExecution.lean) · [Issue](https://github.com/lean-cn-law/lean-cn-law/issues/953)

Income is CNY 9,000. The court has assessed necessary living expenses for the debtor and supported family members at CNY 5,000 in total. With CNY 6,000 outstanding, at most **CNY 4,000** can come from income. If a separate deposit first pays CNY 3,000 toward the same debt, the income ceiling falls to **CNY 3,000**. Freezing a deposit alone gives no credit. Outstanding restraints require separate review.

## Scope

The model applies the [Civil Procedure Law of the PRC as amended in 2023](https://ipc.court.gov.cn/zh-cn/news/view-6231.html), [effective 1 January 2024](https://www.court.gov.cn/xinshidai/xiangqing/410562.html). The following descriptions summarize its scope.

- Both paragraphs of Article 253 govern the extent and procedure of property enforcement. Only independently available deposits distinct from this income qualify. Check the ruling, notice to assist enforcement and available balance for each transfer separately.
- Both paragraphs of Article 254 concern failure to perform the obligation in the legal instrument as directed by the enforcement notice. Withholding or collecting income requires a court ruling and a notice to assist enforcement. The court may collect less than the ceiling. The model takes the assessed expenses for the particular case as input.
- Both paragraphs of Article 255 address property measures, a ruling and preservation of essential goods. The model gives no cash credit for those goods. Under [the Supreme People's Court provisions on sealing, seizure and freezing](https://www.court.gov.cn/fabu/xiangqing/282661.html) (2020 revision, effective 1 January 2021), Article 3(2) uses the local minimum living standard where available to determine necessary expenses for those measures. The model infers no uniform income exemption from that rule.

Assume one period of divisible cash income and a single fixed monetary debt. Special priority distributions, separate exemptions, changes across periods and unresolved concurrent measures are excluded. Withholding and then collecting the same money counts once upon actual credit. This arithmetic check makes no claim of a legislative defect.

## Checking successive payments

Amounts are natural numbers in fen. Missing procedural prerequisites or unknown expenses yield `none` from `assess`. Otherwise the ceiling is the lesser of outstanding debt and income above expenses, floored at zero. Full payment or income at or below expenses yields `some 0`. A shortfall protects all available income.

`cap_iff` characterizes all feasible amounts. By `accepts_iff`, any finite sequence passes stepwise checks exactly when total credits stay within initial debt and cumulative income collections plus the lesser of expenses and initial income stay within initial income. By `append_income_iff`, after every accepted sequence the court can collect precisely the recalculated ceiling using remaining debt, remaining income and unchanged expenses. One fen more fails.
