## 企业所得税税率、应纳税所得额与应纳税额

《中华人民共和国企业所得税法》 · cn_05_040 · 2018-12-29 第二次修正施行 · 核对 2026-12-17

模块 `CnLaw.Semantics.Economic.EnterpriseIncomeTax.BaseAndRate` · 命名空间 `CnLaw.Semantics.Economic.EnterpriseIncomeTax.BaseAndRate`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 4 | 非居民企业取得第3条第3款规定的所得适用税率20％，不属于该情形的适用一般税率25％，是否属于未定时不给出税率；20％严格低于25％。第28条等优惠税率不在本专题内。 | `article4Rate_established`, `article4Rate_negated`, `article4Rate_undetermined`, `article4Rate_special_below_general` |
| 5 | 应纳税所得额等于收入总额减除不征税收入、免税收入、各项扣除与允许弥补的以前年度亏损，守恒式为余额加四项减除等于收入总额；减除合计超过收入总额时余额为负，恰相等时余额为零；收入总额不减则余额不减；任一金额入参为负不产生结果。 | `taxableIncome_formula`, `taxableIncome_conservation`, `taxableIncome_negative_iff`, `taxableIncome_zero_boundary`, `taxableIncome_monotonic_in_total`, `taxableIncome_negative_input_none` |
| 6 | 收入总额等于销售货物、提供劳务、转让财产、股息红利等权益性投资收益、利息、租金、特许权使用费、接受捐赠与其他收入九项之和，每项不超过合计，合计为零当且仅当九项均为零；任一项为负不产生合计。 | `incomeTotal_formula`, `incomeTotal_each_le_total`, `incomeTotal_zero_iff`, `incomeTotal_negative_input_none` |
| 7 | 财政拨款、依法收取并纳入财政管理的行政事业性收费和政府性基金、国务院规定的其他不征税收入任一项成立即为不征税收入，三项均被否定时不是不征税收入；一项成立时其余未定不影响结论，无一成立且有未定时保留未定。 | `nontaxableIncome_established_iff`, `nontaxableIncome_negated_iff`, `nontaxableIncome_undetermined_cases` |
| 8 | 支出实际发生、与取得收入有关且合理三要件同时成立才准予扣除；任一要件被否定时不准予扣除，即使其余未定；无要件被否定且至少一要件未定时保留未定（如实际发生、关联性待核、合理性已证仍为未定，不得当作确定不合条件）。 | `deductibleExpense_established_iff`, `deductibleExpense_negated_iff`, `deductibleExpense_undetermined_iff`, `deductibleExpense_negated_cases` |
| 22 | 应纳税额等于应纳税所得额乘以适用税率减除减免和抵免税额；一般税率下为所得额的四分之一减减免抵免，20％税率下为五分之一减减免抵免；所得额不减则应纳税额不减；减免抵免超过乘积时余额为负；税率为负或超过百分之百、减免抵免为负不产生结果。 | `taxPayable_formula`, `taxPayable_general_rate`, `taxPayable_special_rate`, `taxPayable_monotonic_in_taxable`, `taxPayable_relief_exceeds_negative`, `taxPayable_invalid_none` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Economic.S040）。第2、3、9、10、18、37、54、55条已有既有登记，本专题不重证；第19条镜像仅存引言句、项文缺失，本专题不建模该条。金额以人民币元精确有理数计，应纳税所得额与应纳税额余额为负时按公式如实给出、不钳制为零。待法学复核：负余额的征管处理（亏损结转与退税口径）；收入九项金额非负的核定口径；第4条两档之外优惠税率的衔接。
