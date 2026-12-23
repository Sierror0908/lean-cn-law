## 矿产资源法罚款档次与处罚触发

《中华人民共和国矿产资源法》 · cn_07_005 · 2024-11-08 修订通过、2025-07-01 施行 · 核对 2026-12-21

模块 `CnLaw.Semantics.Ecology.MineralResources.PenaltyTiers` · 命名空间 `CnLaw.Semantics.Ecology.MineralResources.PenaltyTiers`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 62 | 监督管理工作场景与滥用职权、玩忽职守、徇私舞弊逐项独立，任一行为确立且在监督管理工作中时处分触发成立。 | `article62_established`, `article62_gates`, `article62_established_iff`, `article62_negated_iff` |
| 63.1 | 未取得探矿权勘查矿产资源且不属于第28条无需取得探矿权情形（国家出资勘查、采矿权人在登记的开采区域内为开采活动需要进行勘查、国务院和国务院自然资源主管部门规定的其他情形）时并处十万元以上一百万元以下罚款；拒不停止违法行为时停业整顿资格触发成立，拒不停止未定不污染罚款区间。依法免权时无罚款区间且停业整顿不触发；无权勘查成立而是否免权未定时区间无结果，此时已明确未拒不停止的停业整顿资格为否定，拒不停止成立或者未定时资格才保留未定。 | `article63Paragraph1_established`, `article63Paragraph1_gates`, `article63Paragraph1_fine_characterization`, `article63Paragraph1_trigger_iff`, `article63Paragraph1_trigger_negated_iff` |
| 63.2 | 超出探矿权登记的勘查区域勘查时依照前款处十万元以上一百万元以下罚款，区间与第1款相同；拒不停止且情节严重时吊销勘查许可证资格触发成立。 | `article63Paragraph2_established`, `article63Paragraph2_gates`, `article63Paragraph2_fine_characterization`, `article63Paragraph2_trigger_iff`, `article63Paragraph2_trigger_negated_iff` |
| 65 | 建设项目未经批准压覆战略性矿产资源时处十万元以上一百万元以下罚款并触发责令改正；未定或者否定不产生区间。 | `article65_established`, `article65_gates`, `article65_fine_characterization`, `article65_trigger_iff`, `article65_trigger_negated_iff` |
| 66 | 探矿权人未取得勘查许可证作业且拒不改正时处十万元以上五十万元以下罚款并触发可以停业整顿；拒不改正未定时区间无结果。 | `article66_established`, `article66_gates`, `article66_fine_characterization`, `article66_trigger_iff`, `article66_trigger_negated_iff` |
| 67.1 | 采矿权人未取得采矿许可证作业且拒不改正时：市场价值恰十万元落一倍至三倍档（十万元至三十万元），不足十万元或者没有采出矿产品落十万元至五十万元固定档；没有采出时市场价值入参不参与、为负亦不影响；市场价值为负或者是否采出未定时区间无结果。 | `article67Paragraph1_established`, `article67Paragraph1_gates`, `article67Paragraph1_fine_characterization`, `article67Paragraph1_trigger_iff`, `article67Paragraph1_trigger_negated_iff` |
| 67.2 | 石油、天然气等勘查活动未在规定期限内取得采矿许可证开采且拒不改正时依照前款处罚，区间与第1款相同。 | `article67Paragraph2_established`, `article67Paragraph2_gates`, `article67Paragraph2_fine_characterization`, `article67Paragraph2_trigger_iff`, `article67Paragraph2_trigger_negated_iff` |
| 68.1 | 三项列举情形任一确立并造成矿产资源破坏时处十万元以上五十万元以下罚款；拒不改正、情节严重分别触发停业整顿与吊销许可证资格，未定不污染罚款区间。 | `article68Paragraph1_established`, `article68Paragraph1_gates`, `article68Paragraph1_fine_characterization`, `article68Paragraph1_firstTrigger_iff`, `article68Paragraph1_secondTrigger_iff`, `article68Paragraph1_firstTrigger_negated_iff`, `article68Paragraph1_secondTrigger_negated_iff` |
| 68.2 | 未按照保护性开采要求开采特定战略性矿产资源且法律、行政法规没有另有规定时依照前款处罚；另有规定成立时本款不适用、未定时区间无结果。 | `article68Paragraph2_established`, `article68Paragraph2_gates`, `article68Paragraph2_fine_characterization`, `article68Paragraph2_firstTrigger_iff`, `article68Paragraph2_secondTrigger_iff`, `article68Paragraph2_firstTrigger_negated_iff`, `article68Paragraph2_secondTrigger_negated_iff` |
| 69 | 未及时清理或者未及时恢复地表植被时可以处五万元以下罚款（下限为零），拒不改正时处五万元以上十万元以下罚款并触发代为清理、恢复；拒不改正未定时区间无结果，两档仅在五万元一点相接。 | `article69_established`, `article69_gates`, `article69_fine_characterization`, `article69_trigger_iff`, `article69_trigger_negated_iff` |
| 70.1 | 未汇交地质资料或者未编制报送储量报告时处二万元以上十万元以下罚款，情节严重时处十万元以上五十万元以下罚款；情节严重未定时区间无结果，两档仅在十万元一点相接。 | `article70Paragraph1_established`, `article70Paragraph1_gates`, `article70Paragraph1_fine_characterization`, `article70Paragraph1_trigger_iff`, `article70Paragraph1_trigger_negated_iff` |
| 70.2 | 故意报送虚假储量报告（故意针对报告虚假，即故意虚报，非仅主动报送而不知有误）时并处二十万元以上一百万元以下罚款；情节严重时收回矿业权资格触发成立，未定不污染罚款区间。 | `article70Paragraph2_established`, `article70Paragraph2_gates`, `article70Paragraph2_fine_characterization`, `article70Paragraph2_trigger_iff`, `article70Paragraph2_trigger_negated_iff` |
| 71 | 不履行生态修复义务或者未按照批准方案修复时可以处所需费用二倍以下罚款（下限为零），拒不改正时处二倍以上五倍以下罚款并触发代为修复；费用为零时两档同为零、拒不改正未定不影响区间，费用为正而拒不改正未定时区间无结果，费用为负区间无结果。 | `article71_established`, `article71_gates`, `article71_fine_characterization`, `article71_trigger_iff`, `article71_trigger_negated_iff` |
| 72 | 应急状态下三类不配合行为任一确立且拒不改正时，对单位处十万元以上五十万元以下罚款并触发停业整顿或者吊销许可证件资格，对个人处一万元以上五万元以下罚款；主体类别未定时区间无结果。 | `article72_established`, `article72_gates`, `article72_fine_characterization`, `article72_trigger_iff`, `article72_trigger_negated_iff` |
| 73 | 拒绝、阻碍监督检查或者弄虚作假且拒不改正时处二万元以上十万元以下罚款；拒不改正未定时区间无结果但责令改正触发成立。 | `article73_established`, `article73_gates`, `article73_fine_characterization`, `article73_trigger_iff`, `article73_trigger_negated_iff` |
| 74 | 破坏矿产资源或者污染环境、破坏生态并损害国家利益、社会公共利益时，人民检察院、法律规定的机关和有关组织任一确立即触发可以提起诉讼。 | `article74_established`, `article74_gates`, `article74_established_iff`, `article74_negated_iff` |
| 75 | 违反本法规定并造成人身财产损害或者生态环境损害时民事责任触发成立；构成违反治安管理行为、构成犯罪分别触发治安管理处罚与刑事责任，未定不污染民事责任触发。 | `article75_established`, `article75_gates`, `article75_firstTrigger_iff`, `article75_firstTrigger_negated_iff`, `article75_secondTrigger_iff`, `article75_secondTrigger_negated_iff`, `article75_thirdTrigger_iff`, `article75_thirdTrigger_negated_iff` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Ecology.S005），全法共80条。第63条第1款合读第28条免取探矿权例外，免权事实独立入参并门控罚款区间与停业整顿资格。各触发分量均有肯定与否定充要定理（第62、74条原有肯否两向），仅单侧成立、另一侧否定或者未定的完整结果对照锁定停业/吊证与治安/刑事等分量不错派。既有登记第17、22、24、25、26、28、29、33条与第64条倒挂发现不重证；第76至80条不在本专题内，第80条施行日期不另写本地日期比较。第68条第1款三项列举情形据镜像条件层逐项入参，引文止于冒号。罚款、市场价值与生态修复费用以整数分计、档次含本数；裁量档下限为零表示可以不处；市场价值或者费用为负区间无结果；没有采出矿产品时市场价值入参不参与。责令停止、没收不在结论内，责令改正、停业整顿、吊销许可证、收回矿业权、代为清理恢复、处分与转致只核触发或者资格。待法学复核：市场价值与生态修复所需费用核定口径、情节严重与拒不改正认定、战略性矿产资源与保护性开采要求范围、第75条治安管理与刑事触发是否以损害为要件、吊销与停业整顿裁量衔接。
