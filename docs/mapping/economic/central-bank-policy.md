## 人民银行的决定程序、人民币管理与检查权限

[《中华人民共和国中国人民银行法》](https://haikou.pbc.gov.cn/eportal/fileDir/image_public/UserFiles/haikou/upload/File/%E4%B8%AD%E5%8D%8E%E4%BA%BA%E6%B0%91%E5%85%B1%E5%92%8C%E5%9B%BD%E4%B8%AD%E5%9B%BD%E4%BA%BA%E6%B0%91%E9%93%B6%E8%A1%8C%E6%B3%95.pdf) · `cn_05_023` · [2003-12-27 修正，2004-02-01 施行](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202308/t20230810_3219571.html)。[全国人大现行有效法律目录](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=18)列为 2003 年修正。2026-12-17 核对人民银行公布的 PDF 与固定镜像，本专题引句一致。[修订草案](https://v.npc.gov.cn/cwhhy/)未纳入。

模块 `CnLaw.Semantics.Economic.CentralBank.PolicyAndInspection` · 命名空间 `CnLaw.Semantics.CentralBank.PolicyAndInspection`

| 条款 | 判断与边界 | 证明 |
| --- | --- | --- |
| 5(1)–(2) | 年度货币供应量、利率、汇率或国务院规定的其他重要事项须先获批。其余货币政策决定即予执行并备案。前三类均排除、第四类未核时，不能径走备案程序。 | `approval_iff`、`immediate_iff`、`residual_filing` |
| 18(1)–(2) | 人民银行统一印制、发行须分别核实。发行新版时，发行时间、面额、图案、式样、规格中任一项确定未公告，即可确认缺项。 | `unified_iff`、`missing_detail` |
| 20 | 同一单位或个人印制或发售代币票券，且目的在于替代人民币在市场上流通。目的未核、行为已证时待定。 | `substitution_iff` |
| 26 | 适格机构有开户需要时人民银行可开户。无论该需要如何，其账户均不得透支。 | `account_limits` |
| 30(1) | 对已核为非银行金融机构的借款人，逐份核对国务院决定是否指定该对象且许可范围涵盖该笔贷款。 | `exception_iff` |
| 32 第1款第2项及第2款 | 国务院决定、人民银行向金融机构发放、特定目的共同界定特种贷款。还须查行为关联。即使第30条例外成立，缺特定目的仍不能据本项检查。 | `inspection_iff`、`permission_without_purpose` |
| 33 | 对适格对象，按执行货币政策和维护金融稳定的需要判断建议权。主管机关收到建议后计至回复，计入0、29、30日均合限，31日超限。主管资格不符或日数未知时待定。 | `recommendation_iff`、`reply_iff`、`late_iff`、`reply_edges` |
| 34 | 适格机构支付困难、可能引发金融风险、维护金融稳定目的和国务院批准须同时具备。第33条建议权不能代替批准。 | `direct_iff`、`outside_scope`、`recommendation_without_approval` |

**适用前提**　事实未核时保留未定，其他事实已足以决定结果的除外。否定某项依据只限该项。第26、33、34条按第52条两款在模型外核实对象资格，包括第二款规定适用的机构。资格不符或未核时，开户与两种检查路径均待定。第33条只查已作回复，起算、日历和顺延由外部核定。三十日内包含本数，期限约束回复，不要求限内完成检查。

**机构改革**　[2023年机构改革方案](https://app.www.gov.cn/govdata/gov/202303/16/498041/article.html)在原银保监会基础上组建国家金融监督管理总局，划入人民银行对金融控股公司等金融集团的日常监管职责、有关金融消费者保护职责。模型保留法定机关称谓，按事发时分工核实收件机关，不推定全部职权转移。

**既有证明**　`MarketDuties.Supervision` 已处理第28至30条。商业银行整月贷款有货币政策需要时12个月合限，13个月超限。对政府财政透支、向地方政府或各级政府部门贷款均受禁。本次仅细化其中非银行贷款例外。第45条罚款仍见 `FixedFines.Economic`。逐条原文—规则机器核验（NormVerify）缺少该版本唯一已审快照，以上证明不代表整条核验完成，也未认定立法缺陷。
