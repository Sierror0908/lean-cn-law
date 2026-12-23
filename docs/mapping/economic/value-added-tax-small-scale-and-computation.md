## 增值税小规模纳税人标准、简易与一般计税、进口组成计税价格、混合税率从高与起征点

《中华人民共和国增值税法》 · cn_05_067 · 2026-01-01 施行 · 核对 2026-12-18

模块 `CnLaw.Semantics.Economic.ValueAddedTax.SmallScaleAndComputation` · 命名空间 `CnLaw.Semantics.Economic.ValueAddedTax.SmallScaleAndComputation`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 9.1 | 年应征增值税销售额未超过五百万元（恰为五百万元仍在内）的是小规模纳税人，超过五百万元的不是；销售额为负属非法输入，不产生结果。金额以分整数计，五百万元与五百万元加一分钱为两侧边界。 | `smallScaleStatus_established_iff`, `smallScaleStatus_negated_iff`, `smallScaleStatus_negative_none`, `smallScaleStatus_boundary` |
| 8.2、11、14.2 | 适用简易计税方法的小规模纳税人应纳税额等于当期销售额乘以百分之三征收率；资格与适用分列，已登记选择一般计税（第9条第2款）者不适用简易计税。销售额以分整数计，税额为以分计的舍入前精确值；销售额为零时税额为零，销售额越大税额不减。非小规模、不适用简易计税、任一事实未定或者销售额为负时不产生结果，不编码为零税额。 | `simplifiedTax_formula`, `simplifiedTax_not_applicable`, `simplifiedTax_requires_smallScale_and_applies`, `simplifiedTax_rate_three_percent`, `simplifiedTax_negative_none`, `simplifiedTax_zero_iff`, `simplifiedTax_monotone`, `simplifiedTax_example` |
| 14.1、21 | 一般计税余额等于当期销项税额减经第22条不得抵扣规则过滤后可抵扣的当期进项税额，守恒式为余额加可抵扣进项等于销项；可抵扣进项大于销项时余额为负、超出部分等于可抵扣进项减销项且可选择结转下期继续抵扣或者申请退还，两者相等时余额与超出部分均为零。销项或者进项为负不产生结果。 | `generalTax_formula`, `generalTax_conservation`, `generalTax_excess_positive_iff`, `generalTax_negative_balance_iff`, `generalTax_equal_boundary`, `generalTax_negative_input_none`, `generalTax_excess_election_amount` |
| 14.3 | 进口货物组成计税价格等于关税计税价格加关税加消费税（以分整数计），应纳税额等于组成计税价格乘以适用税率（以分计的舍入前精确值），两字段分列；组成计税价格不小于任一组成部分，税率为零时税额为零。任一金额或者税率为负不产生结果。 | `importTax_formula`, `importTax_composed_ge_components`, `importTax_zero_rate`, `importTax_negative_none`, `importTax_example` |
| 12 | 两项以上应税交易涉及不同税率、征收率且未分别核算的，从高适用税率，结果为两项税率或者征收率的较高者且不小于任一项；已分别核算、本条情形不成立或者任一事实未定（包括两项同时未定）时不给出单一适用税率，有值必有本条情形确立且未分别核算、两率非负不等且结果为较高者；两项税率相等与「涉及不同税率、征收率」前提矛盾，不产生结果，税率为负亦不产生结果。 | `mixedRate_formula`, `mixedRate_ge_each`, `mixedRate_not_applicable`, `mixedRate_negative_none`, `mixedRate_equal_none`, `mixedRate_requires_applicable_and_not_separatelyAccounted`, `mixedRate_both_undetermined_none`, `mixedRate_example` |
| 23.1 | 小规模纳税人销售额未达到起征点的免征增值税，达到起征点（恰等于起征点亦在内）的全额计算缴纳；起征点为外部参数且须为正。非小规模纳税人本条不适用、资格未定时不产生结果，不编码为不免征；资格确立时销售额为负或起征点非正精确为无结果。起征点下方一分钱仍免征、恰达起征点即在适用简易计税时按全额销售额乘以百分之三计税，呈断崖。 | `thresholdExemption_established_iff`, `thresholdExemption_negated_iff`, `thresholdExemption_not_applicable`, `thresholdExemption_boundary`, `thresholdExemption_invalid_none`, `thresholdExemption_cliff` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Economic.S067），全法共38条。第10条税率已有既有登记，第24条免税项目另有在审专题，本专题不重证、不触碰；第9条第3款国务院调整小规模纳税人标准与第23条第2款起征点标准属外部事项。金额以人民币分整数计，按比例算出的税额为以分计的舍入前精确有理数，实际缴纳的舍入边界不在模型内；资格未定或者条文不适用时不产生确定结果。待法学复核：年应征增值税销售额的核定口径与标准调整后的衔接；一般计税负余额的申报处理与结转、退还选择条件；进口货物适用税率档次与国务院另有规定；三项以上混合税率从高取全体最高者的推广；起征点标准数值与销售额期间口径。
