## 关税措施货物较高税率、税率适用日锚点与计征方式

《中华人民共和国关税法》 · cn_05_066 · 2024-04-26 通过，2024-12-01 施行 · 核对 2026-12-17

模块 `CnLaw.Semantics.Economic.CustomsDuty.RateTimingAndAssessment` · 命名空间 `CnLaw.Semantics.Economic.CustomsDuty.RateTimingAndAssessment`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 19 | 涉及第16至18条规定措施的进口货物，纳税人未提供证明材料，或者提供了但经海关审核仍无法排除原产于被采取措施的国家或者地区的，适用两项税率中较高者：措施最高税率与第12至14条适用税率之和、普通税率；结果不低于两项，任一分支占优时取该分支，措施最高税率越大结果不减；门控未定或被否定、任一税率为负时本条不产生税率结论，不推定适用普通税率。 | `measureHigherRate_established`, `measureHigherRate_ge_both`, `measureHigherRate_sum_branch`, `measureHigherRate_ordinary_branch`, `measureHigherRate_monotone_measure`, `measureHigherRate_unestablished_none`, `measureHigherRate_negative_none` |
| 20 | 进出口货物、进境物品适用完成申报之日实施的税率；进口货物到达前经海关核准先行申报的，适用运输工具申报进境之日实施的税率；核准未定时锚点未定，不推定为完成申报之日。 | `generalRateAnchor_preApproved`, `generalRateAnchor_not_preApproved`, `generalRateAnchor_undetermined_none` |
| 21 | 保税货物不复运出境转为内销、减免税货物经批准转让移作他用或者进行其他处置、暂时进境货物不复运出境或者暂时出境货物不复运进境、租赁进口货物留购或者分期缴纳税款，任一成立时适用办理纳税手续之日实施的税率；四类均被否定时本条不适用、锚点缺失，不编码为完成申报之日；任一未定且无一成立时适用与否未定。 | `specialRateAnchor_any_established`, `specialRateAnchor_all_negated`, `specialRateAnchor_undetermined_propagates` |
| 22 | 补征或者退还沿用第20条或第21条锚点：第21条情形之一成立时为办理纳税手续之日，均不成立时回到第20条一般锚点，四类均未确立且至少一项待核时无论先行申报核准状态如何锚点恒缺失、不沿用一般锚点，补征退还本身未定或被否定时锚点缺失；因违反规定追征时以违反规定行为发生之日为锚点，该日不能确定时以海关发现之日为锚点，能否确定本身未定时锚点未定，不推定为发现之日。 | `supplementaryRateAnchor_special`, `supplementaryRateAnchor_general`, `supplementaryRateAnchor_unestablished_none`, `supplementaryRateAnchor_special_undetermined_none`, `recoveryRateAnchor_violationDay`, `recoveryRateAnchor_discoveryDay`, `recoveryRateAnchor_undetermined_none` |
| 23 | 从价计征应纳税额为计税价格乘以比例税率，从量计征为货物数量乘以定额税率，复合计征为两者之和且不低于任一组成部分；计税价格与货物数量均为零时三种方式税额均为零，计税价格越大复合税额不减；只校验参与所选公式的输入：从价仅校验计税价格与比例税率、从量仅校验货物数量与定额税率、复合校验四项，参与输入为负时不产生应纳税额，不参与公式的无关输入（含负数）不影响结果。 | `taxAssessment_adValorem`, `taxAssessment_adValorem_irrelevant_inputs`, `taxAssessment_specific`, `taxAssessment_specific_irrelevant_inputs`, `taxAssessment_compound`, `taxAssessment_compound_eq_sum`, `taxAssessment_compound_ge_components`, `taxAssessment_zero_price_quantity`, `taxAssessment_monotone_price`, `taxAssessment_negative_none` |

所引原文逐字核对仓库固定镜像逐条规范层。第11至14条原产地与税率选择、第44、50、51、66条已有既有模块登记，本专题不重证。第19条三项税率按比例税率同量纲建模，定额税率相加口径待法学复核；计税价格按第24至30条另核，货物数量单位与定额税率单位一致性由外部核定，未主张立法缺陷。
