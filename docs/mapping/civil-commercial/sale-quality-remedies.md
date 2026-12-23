## 买卖合同质量争议中的质保金、修理费用、减价和瑕疵担保

模块 `CnLaw.Semantics.CivilCommercial.Contracts.SaleQualityRemedies`，命名空间 `CnLaw.Semantics.SaleQualityRemedies`。

[《最高人民法院关于审理买卖合同纠纷案件适用法律问题的解释》](https://cicc.court.gov.cn/html/1/380/385/12840.html)第15至17条、第24条，2020年12月23日修正，修正文本自2021年1月1日起施行。第17条转引[《中华人民共和国民法典》](https://www.court.gov.cn/zixun/xiangqing/233181.html)第582条（2020年5月28日通过，2021年1月1日起施行）。个案适用版本另核。

下表逐项判断特定请求的支持或不支持事由。必要条件有一项确定不成立，合取即不成立。任选条件有一项确定成立，析取即成立。其余证据不足以判定时保留未定。不能由一项事由不成立推出相反裁判。

| 条款 | 可核对的边界 | 定理 |
| --- | --- | --- |
| 第15条 | 买受人依约留存质保金。出卖人在质保期内未及时解决质量问题，因而影响价值或使用效果之一，就该部分的付款请求不获支持。仅由第三方造成的价值下降不计入，原因未明时保留未定。 | `withhold_iff`、`withhold_negated_iff`、`unrelated_value_loss` |
| 第16条 | 及时提出质量异议后，出卖人未按要求修理或情况紧急，买受人自行或经第三人修理，才进一步核对其请求的费用是否由此发生且合理。紧急情形下，卖方回应待核不妨碍判断，异议是否及时仍影响结果。 | `repair_costs_iff`、`repair_costs_negated_iff`、`emergency_preserves_objection` |
| 第17条第1款 | 质量不符且买受人依第582条请求减价时，即使当事人没有主张按交付时市场差价计算，减价事由仍可成立。合约状态和实交状态的市场价值之差保留正负号。 | `reduction_iff`、`reduction_without_method`、`gap_exact` |
| 第17条第2款 | 核定减价后应付100元，已付100.01元，账面超付1分。是否请求返还另查。已付为零时即便应付待核，也无超付。 | `refund_positive`、`refund_one_fen`、`refund_no_excess`、`zero_paid`、`refund_missing`、`refund_amount_missing_iff` |
| 第24条 | 买受人缔约时知道或应当知道瑕疵，还要区分是否知道该瑕疵会显著降低基本效用。对此后果确实不知时，排除本条的不支持事由。认识状态待核不能当作确实不知。 | `warranty_bar_iff`、`warranty_bar_negated_iff`、`unknown_effect` |
| 法源定位 | 分别核对两款减价规则和第582条转引，防止错引邻条。 | `provision_locations` |

第16条只核验在适用期限内提出异议的情形。检验期限、质量保证期或合理期限的适用及通知限制的排除另核。第17条依约或依法合理选择减价的条件、交付时估值和减价后应付价款均由外部核定。负差额不能自动转成补价义务。是否构成第24条的瑕疵担保责任、各请求能否并用及最终给付数额留待个案审查。
