## 特种设备安全法罚款档次与处罚触发

《中华人民共和国特种设备安全法》 · cn_06_022 · 2013-06-29 通过 · 2014-01-01 施行 · 核对 2026-12-18

模块 `CnLaw.Semantics.Social.SpecialEquipment.PenaltyTiers` · 命名空间 `CnLaw.Semantics.SpecialEquipment.PenaltyTiers`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 74 | 未经许可从事生产活动时罚款十万元以上五十万元以下；有违法所得与已经实施安装、改造、修理逐项独立，分别触发没收违法所得与恢复原状或者重新安装改造修理，互不污染；罚款区间与两项触发均有成立全称充要刻画，两项触发另有否定与未定全称等价：行为已实而所得或安装改造修理未定时对应触发保留未定、被否定时不成立，完整结果对照锁定。 | `article74_established, article74_gates, article74_fine_characterization, article74_confiscation_iff, article74_restoration_iff, article74_confiscation_negated_iff, article74_confiscation_undetermined_iff, article74_restoration_negated_iff, article74_restoration_undetermined_iff, article74_review_counterexamples` |
| 75 | 设计文件未经鉴定擅自用于制造时罚款五万元以上五十万元以下；行为被否定或者未定时区间无结果；区间有全称充要刻画与上下限界定。 | `article75_established, article75_gates, article75_fine_characterization, article75_fine_bounds` |
| 76 | 未进行型式试验且责令限期改正后逾期未改正时罚款三万元以上三十万元以下；未逾期或者逾期未定时区间无结果，不编码为零；区间有全称充要刻画。 | `article76_established, article76_gates, article76_fine_characterization, article76_fine_bounds` |
| 77 | 出厂未随附技术资料和文件且逾期未改正时罚款二万元以上二十万元以下；区间有全称充要刻画。 | `article77_established, article77_gates, article77_fine_characterization, article77_fine_bounds` |
| 78 | 施工前未书面告知即行施工与验收后三十日内未移交资料逐项独立，任一确立且逾期未改正时罚款一万元以上十万元以下；区间有全称充要刻画。 | `article78_established, article78_gates, article78_fine_characterization, article78_fine_bounds` |
| 79 | 制造、安装、改造、重大修理、锅炉清洗五类过程未经监督检验逐项独立，任一确立且逾期未改正时罚款五万元以上二十万元以下，情节严重另触发吊销生产许可证；区间与触发均有成立全称充要刻画，吊销触发另有否定与未定全称等价：仅锅炉清洗已实且逾期未改正、严重真/否/未知逐支完整结果对照，严重未定时吊销保留未定而罚款不变。 | `article79_established, article79_gates, article79_fine_characterization, article79_additional_iff, article79_additional_negated_iff, article79_additional_undetermined_iff, article79_review_counterexamples` |
| 81.2 | 生产、销售、交付国家明令淘汰设备逐项独立，任一确立时罚款三万元以上三十万元以下；区间有全称充要刻画。 | `article81Paragraph2_established, article81Paragraph2_gates, article81Paragraph2_fine_characterization, article81Paragraph2_fine_bounds` |
| 81.3 | 涂改、倒卖、出租、出借生产许可证逐项独立，任一确立时罚款五万元以上五十万元以下，情节严重另触发吊销生产许可证；区间与触发均有成立全称充要刻画，吊销触发另有否定与未定全称等价：仅出借已实、严重真/否/未知逐支完整结果对照，严重未定时吊销保留未定而罚款不变。 | `article81Paragraph3_established, article81Paragraph3_gates, article81Paragraph3_fine_characterization, article81Paragraph3_additional_iff, article81Paragraph3_additional_negated_iff, article81Paragraph3_additional_undetermined_iff, article81Paragraph3_review_counterexamples` |
| 85.2 | 未经许可擅自从事移动式压力容器与气瓶充装逐项独立，任一确立时罚款十万元以上五十万元以下；区间有全称充要刻画。 | `article85Paragraph2_established, article85Paragraph2_gates, article85Paragraph2_fine_characterization, article85Paragraph2_fine_bounds` |
| 88.1 | 未经许可擅自从事电梯维护保养时罚款一万元以上十万元以下；区间有全称充要刻画。 | `article88Paragraph1_established, article88Paragraph1_gates, article88Paragraph1_fine_characterization, article88Paragraph1_fine_bounds` |
| 88.2 | 维护保养单位未按规定与安全技术规范要求维保时转致处罚触发成立，且成立当且仅当该行为确立；被否定时不成立；未定保留未定。 | `article88Paragraph2_established, article88Paragraph2_gates, article88Paragraph2_established_iff, article88Paragraph2_negated_iff, article88Paragraph2_undetermined_iff` |
| 93.2 | 检验、检测人员同时在两个以上机构执业时罚款五千元以上五万元以下，情节严重另触发吊销资格；区间与触发均有成立全称充要刻画，吊销资格触发另有否定与未定全称等价：多机构执业已实、严重真/否/未知逐支完整结果对照，严重未定时吊资格保留未定而罚款不变。 | `article93Paragraph2_established, article93Paragraph2_gates, article93Paragraph2_fine_characterization, article93Paragraph2_additional_iff, article93Paragraph2_additional_negated_iff, article93Paragraph2_additional_undetermined_iff, article93Paragraph2_review_counterexamples` |
| 95.1 | 生产、经营、使用单位与检验检测机构拒不接受监督检查逐项独立，任一确立且逾期未改正时罚款二万元以上二十万元以下；区间有全称充要刻画。 | `article95Paragraph1_established, article95Paragraph1_gates, article95Paragraph1_fine_characterization, article95Paragraph1_fine_bounds` |
| 95.2 | 擅自动用、调换、转移、损毁被查封扣押设备或者主要部件逐项独立，任一确立时罚款五万元以上二十万元以下，情节严重另触发吊销生产许可证、注销使用登记证书；区间与触发均有成立全称充要刻画，吊销注销触发另有否定与未定全称等价：仅转移已实、严重真/否/未知逐支完整结果对照，严重未定时吊销注销保留未定而罚款不变。 | `article95Paragraph2_established, article95Paragraph2_gates, article95Paragraph2_fine_characterization, article95Paragraph2_additional_iff, article95Paragraph2_additional_negated_iff, article95Paragraph2_additional_undetermined_iff, article95Paragraph2_review_counterexamples` |
| 96 | 被依法吊销许可证且自吊销之日起三年内申请新许可时不予受理触发成立，且成立当且仅当两项均确立；任一被否定时不成立；未定保留未定。 | `article96_established, article96_gates, article96_established_iff, article96_negated_iff, article96_undetermined_iff` |
| 97.2 | 应当承担民事赔偿责任、应当缴纳罚款罚金且财产不足以同时支付时民事赔偿优先触发成立，且成立当且仅当三项均确立；任一被否定时不成立；未定保留未定。 | `article97Paragraph2_established, article97Paragraph2_gates, article97Paragraph2_established_iff, article97Paragraph2_negated_iff, article97Paragraph2_undetermined_iff` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Social.S022），全法共101条。既有登记第21、27、30、31、33、38、40、42、47、48、69、72、82条不重证，本专题不含该十三条；第80条、第81条第1款、第83、84条、第85条第1款、第86、87条、第89、90、91条、第93条第1款、第94条镜像引文止于冒号、列举项原文未逐项给出，收窄不建模。罚款界限以整数分计、档次含本数。责令改正或者限期改正、责令停止生产销售使用、没收违法制造经营的特种设备与违法所得（第74条没收违法所得触发除外）、予以取缔、停产停业整顿不在结论内；吊销许可证或者资格、注销使用登记证书、转致处罚、不予受理新许可申请、民事赔偿优先只核触发。逾期未改正、情节严重未定时随之变化的区间无结果或者触发保留未定，不把未定当作已改正或者不严重；并列行为与并列主体独立入参；区间无结果不编码为零。待法学复核：冒号列举条列举项原文补齐后建模、第79条吊销触发与逾期未改正的衔接、第95条第2款吊销与注销对不同主体的适用分工、第96条三年期间起算、第78条三十日期限起算。
