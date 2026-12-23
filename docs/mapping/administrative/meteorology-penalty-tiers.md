## 气象法罚款档次与处罚触发

《中华人民共和国气象法》 · cn_04_037 · 2016-11-07 第三次修正并施行 · 核对 2026-12-18

模块 `CnLaw.Semantics.Administrative.Meteorology.PenaltyTiers` · 命名空间 `CnLaw.Semantics.Meteorology.PenaltyTiers`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 35.1 | 侵占、损毁或者未经批准擅自移动气象设施与在气象探测环境保护范围内从事危害气象探测环境活动逐项独立，任一确立时可以并处五万元以下罚款；造成损失与构成犯罪分别触发赔偿责任与刑事责任，互不污染；罚款区间有全称充要刻画，两项触发均有成立与否定的全称充要刻画（行为均否定或附加事实否定时触发否定）。 | `article35Paragraph1_established, article35Paragraph1_gates, article35Paragraph1_fine_characterization, article35Paragraph1_compensationTrigger_iff, article35Paragraph1_criminalTrigger_iff` |
| 35.2 | 违法批准占用土地与非法占用土地新建建筑物或者其他设施逐项独立，任一确立时转致处罚触发成立；两项均被否定时不成立；一确立一未定时仍成立，一否定一未定时才保留未定。 | `article35Paragraph2_established, article35Paragraph2_gates, article35Paragraph2_established_iff, article35Paragraph2_negated_iff` |
| 36 | 使用不符合技术要求的气象专用技术装备并造成危害时可以并处五万元以下罚款；任一要件未确立时区间无结果，不编码为零；区间有全称充要刻画与上下限界定。 | `article36_established, article36_gates, article36_fine_characterization, article36_fine_bounds` |
| 39 | 不具备规定条件实施人工影响天气作业与使用不符合要求技术标准的作业设备逐项独立，任一确立时可以并处十万元以下罚款；给他人造成损失与构成犯罪分别触发赔偿责任与刑事责任；罚款区间有全称充要刻画，两项触发均有成立与否定的全称充要刻画（行为均否定或附加事实否定时触发否定）。 | `article39_established, article39_gates, article39_fine_characterization, article39_compensationTrigger_iff, article39_criminalTrigger_iff` |
| 40 | 工作人员由于玩忽职守导致列明事故时行政处分触发成立；在此基础上致使国家利益和人民生命财产遭受重大损失并构成犯罪时刑事责任触发成立；两项触发均有成立与否定的全称充要刻画（处分看前两项任一否定，追刑看四项任一否定）。 | `article40_established, article40_gates, article40_sanctionTrigger_iff, article40_criminalTrigger_iff` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Administrative.S037），全法共45条。既有登记第12、20、21、22、24、25、30、31、34、37、38条不重证，本专题不含该十一条；第41条用语定义、第45条施行日期不在本专题内（第42条为有偿服务管理）。罚款界限以整数分计、档次含本数，「以下」下限为零。责令停止违法行为、限期恢复原状或者采取其他补救措施、责令改正、给予警告不在结论内；赔偿责任、刑事责任、转致处罚、行政处分只核触发。并列行为独立入参，已确立分支不被另一分支未定污染；造成损失、构成犯罪未定时，只有基础行为已确立且未定可能影响结果时相应触发才保留未定，基础行为均被否定或附加事实被否定时触发为否定；区间无结果不编码为零。待法学复核：第35条第1款列举项与第20条危害行为的衔接、第40条重大损失与事故之间的因果口径、罚款裁量幅度。
