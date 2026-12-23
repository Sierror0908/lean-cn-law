## 煤炭法监督检查、罚款倍数与处罚触发

《中华人民共和国煤炭法》 · cn_07_010 · 2016-11-07 第四次修正施行 · 核对 2026-12-21

模块 `CnLaw.Semantics.Ecology.CoalLaw.SupervisionAndPenalty` · 命名空间 `CnLaw.Semantics.Ecology.CoalLaw.SupervisionAndPenalty`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 53 | 煤炭管理部门与有关部门、煤矿企业与煤炭经营企业逐项独立，两类企业的监督检查触发互不替代，两分量各有肯定与否定充要，未定不塌陷为否定。 | `article53_established, article53_gates, article53_firstTrigger_iff, article53_secondTrigger_iff, article53_firstTrigger_negated_iff, article53_secondTrigger_negated_iff` |
| 54 | 熟悉煤炭法律、法规，掌握有关煤炭专业技术，公正廉洁，秉公执法四项合取，任一否定即不满足，任一未定且其余确立时保留未定。 | `article54_established, article54_gates, article54_established_iff, article54_negated_iff` |
| 55.1 | 进行监督检查时向煤矿企业、煤炭经营企业或者用户了解情况的权力以三类对象任一确立为要件；查阅有关资料、进入现场检查只以进行监督检查为要件；两分量各有肯定与否定充要，对象身份待核保留未定。 | `article55Paragraph1_established, article55Paragraph1_gates, article55Paragraph1_firstTrigger_iff, article55Paragraph1_secondTrigger_iff, article55Paragraph1_firstTrigger_negated_iff, article55Paragraph1_secondTrigger_negated_iff` |
| 55.2 | 煤矿企业、煤炭经营企业、用户逐项独立，任一确立且监督检查人员依法执行监督检查任务时提供方便义务触发成立。 | `article55Paragraph2_established, article55Paragraph2_gates, article55Paragraph2_established_iff, article55Paragraph2_negated_iff` |
| 56.1 | 煤矿企业与煤炭经营企业违反煤炭法律、法规的行为逐项独立，任一确立时监督检查人员要求依法改正的权力触发成立。 | `article56Paragraph1_established, article56Paragraph1_gates, article56Paragraph1_established_iff, article56Paragraph1_negated_iff` |
| 56.2 | 监督检查人员进行监督检查时应当出示证件；未进行监督检查时本款义务不触发。 | `article56Paragraph2_established, article56Paragraph2_gates, article56Paragraph2_established_iff, article56Paragraph2_negated_iff` |
| 59 | 第59条经明文转引第43条第2款，主体限煤矿企业与煤炭经营企业，两类主体资格逐项独立入参，任一确立且掺杂、掺假、以次充好任一确立时并处违法所得一倍以上五倍以下罚款；两类企业均非（如仅受托运输的承运人）时罚款区间与刑事转致均不肯定，身份待核保留未定；违法所得负数时区间无结果但不污染刑事责任触发，零时区间退化为仅含零，一分时区间为一至五分，构成犯罪未定不污染罚款区间且刑事转致保留未定。 | `article59_established, article59_gates, article59_fine_characterization, article59_trigger_iff, article59_trigger_negated_iff` |
| 63 | 列举行为以单一外部事实入参，第一分量明确为依照治安管理处罚法处罚的转致核查入口，不是实体治安处罚认定：已构成犯罪时不得读成同一行为应予治安处罚，实体适用尚须核尚不够刑事处罚等治安管理处罚法条件；构成犯罪时第二分量刑事责任转致触发成立，构成犯罪未定不污染转致核查入口，两分量各有肯定与否定充要。 | `article63_established, article63_gates, article63_firstTrigger_iff, article63_secondTrigger_iff, article63_firstTrigger_negated_iff, article63_secondTrigger_negated_iff` |
| 64 | 违章指挥与强令职工冒险作业逐项独立，任一确立且发生重大伤亡事故时刑事责任转致触发成立。 | `article64_established, article64_gates, article64_established_iff, article64_negated_iff` |
| 65 | 主体、煤矿事故隐患、不采取措施予以消除、发生重大伤亡事故四项合取，缺一不触发。 | `article65_established, article65_gates, article65_established_iff, article65_negated_iff` |
| 66 | 玩忽职守、徇私舞弊、滥用职权逐项独立，任一确立时行政处分触发成立；构成犯罪时刑事责任转致触发成立且未定不污染行政处分触发、刑事转致保留未定；两分量各有肯定与否定充要。 | `article66_established, article66_gates, article66_firstTrigger_iff, article66_secondTrigger_iff, article66_firstTrigger_negated_iff, article66_secondTrigger_negated_iff` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Ecology.S010），全法共67条。既有登记第57条、第58条、第60条、第61条、第62条不重证；第67条施行日期不在本专题内，不另写本地日期比较。第63条冒号后列举行为镜像未逐项给出原文，以单一外部事实入参。罚款与违法所得以整数分计、档次含本数，违法所得负数区间无结果、零时区间退化为仅含零。第59条主体限定源于明文转引的第43条第2款「煤矿企业和煤炭经营企业不得在煤炭中掺杂、掺假，以次充好。」，该支撑引文已登记于模型。第63条第一分量仅为治安管理处罚转致核查入口，不认定实体治安处罚。责令停止销售、没收违法所得不在结论内；监督检查、要求改正、行政处分与转致只核触发。待法学复核：第63条列举行为补齐与逐项拆分、违法所得核定口径、重大伤亡事故与煤矿事故隐患认定口径、第54条四项要求的具体考核标准、监督检查人员与执法机关沿革衔接。
