# A106000 普通五年亏损结转 / Ordinary five-year loss carryforward

本模型依据[企业所得税法第18条](https://12366.chinatax.gov.cn/bzds/058/058-5-1.html)和[税务总局 A106000 填报说明](https://12366.chinatax.gov.cn/bzds/063/063-2-9.html)。仅处理同一企业连续普通纳税年度、境内所得和普通五年期限。期初余额须已按税法核定，长期限、境外弥补、政策性搬迁停产年度、重组、清算和追溯更正均不纳入。

A106000 第11行第2列承接 A100000 第24行减第25行；第11行第10列境内弥补合计回填 A100000 第26行。五年统一期限下，先到期等于先发生。以前五年度发生的亏损可在本年度用最后一次，本年未使用部分不得结至下一年。以前四年度发生的剩余亏损下年进入第五年槽，本年新亏损下一年才可使用。
本衔接使用自2024纳税年度起的主表行次。第24、25行须使用已核定主表最终金额；调用前应满足 0 ≤ 第25行 ≤ max(第24行, 0)，不得让未封顶的 A107020 附表额产生或扩大亏损。本接口不自行核定第25行。

模型证明：所用余额不超过本年非负可用所得，使用余额、到期金额与次年结转余额之和等于期初余额与本年新亏损之和。合成例中，前五年与前四年余额分别为500元和400元，若本年有300元可弥补所得，则第26行填300元；老余额剩下的200元期满，只有400元进入次年。[Lean 模型](../../../CnLaw/Semantics/Economic/Taxation/FiveYearLossCarryforward.lean)

This model covers the ordinary domestic five-year window for the same enterprise across successive tax years. A106000 line 11 column 2 uses A100000 lines 24 minus 25; the domestic offset total goes back to A100000 line 26. At a uniform five-year duration, the earliest-expiring balance is the oldest. A fifth-year balance can be used in the current year but any remainder expires before the next year. The model verifies conservation of current income and loss balances in integer fen. Eligibility, filing and the listed special regimes remain outside the model.

The line references apply from tax year 2024. The caller verifies the finalized main-return inputs, including 0 ≤ line 25 ≤ max(line 24, 0); the uncapped A107020 total is not admissible.
