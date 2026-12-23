## 国家赔偿人身自由与生命健康赔偿金额、被扶养人生活费与请求时效

《中华人民共和国国家赔偿法》 · cn_02_025 · 2013-01-01 施行（2012-10-26 第二次修正） · 核对 2026-12-18

模块 `CnLaw.Semantics.Constitutional.StateCompensation.AmountsAndLimitation` · 命名空间 `CnLaw.Semantics.Constitutional.StateCompensation.AmountsAndLimitation`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 33 | 侵犯公民人身自由成立时，每日赔偿金按照国家上年度职工日平均工资计算，赔偿金总额为侵权天数乘以日平均工资；侵权被否定或未定时不产生金额，不编码为零；日平均工资为负属非法输入，不产生结果；结果恒非负。边界值：日平均工资300.5元、侵权2日总额601元，侵权0日为零。 | `libertyCompensationTotal_formula`, `libertyCompensationTotal_none_cases`, `libertyCompensationTotal_result_nonneg`, `libertyCompensationTotal_boundary` |
| 34.1第1项 | 侵犯公民生命健康权造成身体伤害成立时，因误工减少收入的赔偿金每日按照国家上年度职工日平均工资计算，未达最高额时为误工天数乘以日平均工资，达到或者超过最高额时为国家上年度职工年平均工资的五倍；结果恒非负且不超过误工天数乘以日平均工资、也不超过五倍年平均工资；伤害被否定或未定、工资为负时不产生金额。边界值：日平均工资100元、年平均工资1000元时误工50日与51日均为5000元，日平均工资100.5元误工10日为1005元。医疗费、护理费不在本专题内。 | `lostIncomeCompensation_below_cap`, `lostIncomeCompensation_above_cap`, `lostIncomeCompensation_result_bounds`, `lostIncomeCompensation_none_cases`, `lostIncomeCompensation_boundary` |
| 34.1第2项 | 侵犯公民生命健康权造成部分或者全部丧失劳动能力成立时，根据丧失劳动能力的程度按照国家规定的伤残等级确定的残疾赔偿金未超过国家上年度职工年平均工资二十倍时给出该金额，超过二十倍时钳制为二十倍上限金额，不把超过上限编码为赔偿整体不成立；结果恒非负且不超过确定金额与二十倍年平均工资。边界值：年平均工资1000元时残疾赔偿金恰20000元在上限内，20000.5元钳制为20000元。医疗费、护理费、残疾生活辅助具费、康复费等其他项目不在本专题内。 | `disabilityCompensationWithinCap_within`, `disabilityCompensationWithinCap_exceeds_clamped`, `disabilityCompensationWithinCap_result_bounds`, `disabilityCompensationWithinCap_boundary` |
| 34.1第2项 | 侵犯公民生命健康权造成全部丧失劳动能力，且被扶养人为受害人扶养的无劳动能力的人时，还应当支付生活费；任一要件被否定即不依本项支付，要件未定且可能影响结果时保留未定，要件被否定时即使另一要件未定也否定。生活费金额与发放标准不在本专题内。 | `totalLossDependentLivingExpense_established_iff`, `totalLossDependentLivingExpense_negated_iff`, `totalLossDependentLivingExpense_undetermined_cases` |
| 34.1第3项 | 侵犯公民生命健康权造成死亡成立时，死亡赔偿金与丧葬费总额为国家上年度职工年平均工资的二十倍，不拆分两项各自数额；死亡被否定或未定、年平均工资为负时不产生金额；总额随年平均工资单调不减。边界值：年平均工资1000元总额20000元，年平均工资5000.5元总额100010元。对死者生前扶养的无劳动能力的人支付生活费不在本专题内。 | `deathCompensationAndFuneralTotal_formula`, `deathCompensationAndFuneralTotal_none_cases`, `deathCompensationAndFuneralTotal_monotone`, `deathCompensationAndFuneralTotal_boundary` |
| 34.2 | 被扶养的人是未成年人且年龄大于等于零、小于十八周岁时，仍在生活费给付至十八周岁的区间内；年龄恰为十八周岁时不再依本句给付；被扶养人非未成年人且年龄非负时否定；被扶养人是否为未成年人未定但年龄已达十八周岁时否定，身份未定且年龄在零至十八周岁之间（不含十八）时对任意年龄恒为未定，未定只在可能影响结果时传播；年龄为负属非法输入，先于未成年人资格分支校验，保留未定不落入否定分支（被扶养人非未成年人而年龄为负时亦然）。边界值：十七周岁半仍在区间内，十八周岁半不在区间内。生活费金额、参照当地最低生活保障标准的发放标准与其他无劳动能力的人给付至死亡时止不在本专题内。 | `minorDependentLivingExpenseUntil18_established_iff`, `minorDependentLivingExpenseUntil18_negated_cases`, `minorDependentLivingExpenseUntil18_undetermined_iff`, `minorDependentLivingExpenseUntil18_invalid_age`, `minorDependentLivingExpenseUntil18_boundary` |
| 39.1 | 请求国家赔偿的时效为两年，自知道或者应当知道侵权之日起计算，被羁押等限制人身自由期间不计算在内：总年数减去限制人身自由期间年数得到的计入时效年数不超过两年时仍在时效内，超过两年时不在时效内；年数为负或者限制人身自由期间超过总期间属非法输入，保留未定。边界值：总期间两年半、限制人身自由期间半年时计入时效恰两年仍在时效内，同一总期间无限制人身自由期间时不在时效内。在申请行政复议或者提起行政诉讼时一并提出赔偿请求的时效与第39条第2款时效中止不在本专题内。 | `limitationWithinTwoYears_established_iff`, `limitationWithinTwoYears_negated_iff`, `limitationWithinTwoYears_detention_excluded`, `limitationWithinTwoYears_invalid_undetermined`, `limitationWithinTwoYears_boundary` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Constitutional.S025），全法共42条。第34条各入参已编码该条第1款引言「侵犯公民生命健康权」的限定。既有登记第13、14、23、24、25、29、36条不重证；第32条赔偿方式、第35条精神损害不在本专题内。资格类判断一律三态（强克莱尼语义），未定只在可能影响结果时传播；金额、工资与年数用有理数表示。待法学复核：第33条侵权天数与第34条误工天数的起止认定、第39条两年时效的历法起算与届满日（恰满两年是否仍在时效内）、残疾赔偿金按伤残等级确定金额的核定口径。
