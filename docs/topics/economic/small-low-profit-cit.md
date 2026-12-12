# 小型微利企业年度企业所得税边界 / Small low-profit enterprise income tax

依据[《企业所得税法》第4、28条](https://wb.flk.npc.gov.cn/flfg/PDF/2a4852c0632c4575af73e37f122a4cb9.pdf)及[财政部、税务总局公告2023年第12号第三、五项](https://tianjin.chinatax.gov.cn/11244000000/8000/800001/80000102/p20230808170409679.shtml)。模型只覆盖2023至2027年度的该项优惠与无其他优惠时的25%一般税率，不用于实际申报。输入是已依法核定的年度应纳税所得额、行业事实、从业人数与资产总额的法定口径平均值。人数包含公告所列的劳务派遣用工；模型接受精确分数，不把300.5人舍入成300人。开业、终止经营与季度平均值的核定、预缴、亏损结转、抵免和申报取整均不在范围内。

`one_yuan_boundary`：其他资格条件满足时，所得额300万元与300万零1元的模型税额分别为15万元与750,000.25元。`post_threshold_residual_lower_iff`：若其他事实保持不变，从300万元起增加正数金额，则“应纳税所得额减模型税额”低于门槛处的值，当且仅当增长额小于80万元。这不是会计利润，也不对该门槛作立法缺陷定性。[Lean 模型与证明](../../../CnLaw/Semantics/Economic/Taxation/SmallLowProfitCIT.lean)

Under Articles 4 and 28 and Announcement No. 12 (2023), the model compares the specified 2023–2027 relief with the 25% general rate in the absence of other relief. Eligibility uses the verified annual taxable income, industry classification and exact annual quarterly averages. No rounding is applied to those averages or to the model tax. Filing rules, prepayments, losses, credits, and assessment of partial-year averages are out of scope.

With other conditions fixed, raising the taxable base from CNY 3,000,000 to CNY 3,000,001 changes model tax from CNY 150,000 to CNY 750,000.25. The residual (tax base less model tax) stays below its threshold value precisely when the positive increase is less than CNY 800,000. The residual is not accounting profit.

适用前提：已核实为适用政策的居民企业。设有不具法人资格的分支机构时，从业人数、资产总额及年度应纳税所得额均按总分机构汇总，以汇总数判断，不对单一分支独立套用门槛。依据[税务总局公告2023年第6号](https://app.www.gov.cn/govdata/gov/202303/29/498537/article.html)。`qualifies` 仅比较门槛，不能脱离 `supported` 和上述适用前提作资格判断。

The caller confirms resident-enterprise applicability and uses consolidated head-office and non-legal-person branch indicators. The threshold predicate alone is not an eligibility decision.
