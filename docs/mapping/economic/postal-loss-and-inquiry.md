## 邮政普遍服务中的邮件损失、查询和汇款退费

[《中华人民共和国邮政法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_4a75c57f63864fc88e8ccfcca0e8c352.html)（2015-04-24 第二次修正，2015-04-24 施行，`cn_05_006`）。模块及命名空间 `CnLaw.Semantics.Economic.PostalServices.LossAndInquiry`。

| 条文与证明 | 核验问题与边界 | 定理 |
| --- | --- | --- |
| [第45条](../../../CnLaw/Semantics/Economic/PostalServices/LossAndInquiry.lean#L54) | 邮件丢失、损毁或内件短少才进入本条损失分流。普遍服务范围内适用本章，范围外转民事法。 | `chapter_iff`、`routes_exclusive` |
| [第46条](../../../CnLaw/Semantics/Economic/PostalServices/LossAndInquiry.lean#L75) | 平常邮件原则免责。故意或重大过失致损，任一可排除该免责。 | `CnLaw.Semantics.Economic.PostalServices.LossAndInquiry.ordinary_iff`、`gross_defeats_exemption` |
| [第47条](../../../CnLaw/Semantics/Economic/PostalServices/LossAndInquiry.lean#L97) | 给据邮件限制赔偿责任的抗辩，受企业故意或重大过失致损、营业场所和单据双重提示义务约束。漏单据提示即可阻却限责。 | `limit_bar_iff`、`missing_slip` |
| [第47条](../../../CnLaw/Semantics/Economic/PostalServices/LossAndInquiry.lean#L123) | 保价件丢失或全损按保价额。部分损毁或短少用保价额乘实际损失再除全部价值，保留半分等精确分数。 | `full_loss_independent`、`half_fen_preserved` |
| [第47条](../../../CnLaw/Semantics/Economic/PostalServices/LossAndInquiry.lean#L142) | 未保价一般取实际损失与资费三倍的较小值。挂号信件丢失、损毁取固定三倍。仅在实际损失小于三倍时两算式有别。 | `formulas_differ_iff`、`CnLaw.Semantics.Economic.PostalServices.LossAndInquiry.cap_boundary` |
| [第48条](../../../CnLaw/Semantics/Economic/PostalServices/LossAndInquiry.lean#L175) | 保价排除不可抗力这一免责。物品自然性质、合理损耗、寄件人或收件人过错致损仍分别核对。 | `CnLaw.Semantics.Economic.PostalServices.LossAndInquiry.exemption_iff`、`force_alone` |
| [第49条](../../../CnLaw/Semantics/Economic/PostalServices/LossAndInquiry.lean#L196) | 自交寄起持收据查询，国内一年，国际180日。超过180日仍在一年内可分流。 | `after_180_within_year` |
| [第49条](../../../CnLaw/Semantics/Economic/PostalServices/LossAndInquiry.lean#L215) | 自查询起，国际或规定边远地区为60日，其他为30日。查复期满未查到，转第47条。 | `longer_reply_iff`、`domestic_reply`、`CnLaw.Semantics.Economic.PostalServices.LossAndInquiry.referral_iff` |
| [第49条](../../../CnLaw/Semantics/Economic/PostalServices/LossAndInquiry.lean#L238) | 查询期满时，期内查询和索赔都缺失才触发本款。已索赔但未查询不满足。 | `CnLaw.Semantics.Economic.PostalServices.LossAndInquiry.lapse_iff`、`claim_without_inquiry` |
| [第50条](../../../CnLaw/Semantics/Economic/PostalServices/LossAndInquiry.lean#L267) | 汇款人自汇款起一年内持收据查询，查询起20日内告知。查复期满未查到，退还款项及费用。 | `CnLaw.Semantics.Economic.PostalServices.LossAndInquiry.refund_iff`、`includes_fee` |

第15、59、84条另核业务范围与术语。平常、给据按收寄和签收规则区分，给据不限于挂号信件。快件不套用本章给据件算式。除第45条本身的分流外，以下各规则均以普遍服务范围及相应邮件类型或汇款已核定为前提。国际业务须另核特别规则及条约适用。参核[《邮政普遍服务监督管理办法》](https://xxgk.mot.gov.cn/2020/jigou/fgs/202401/t20240110_3981558.html)第38、39条，责任确定后七日的赔付期限不混入查复期。

逐项检查适用路径、免责、期限和限责禁止后才能讨论算式适用。第47条输出单列的第一款算式，不把禁止限责推成全额赔偿。仅内件短少不满足挂号信件丢失、损毁的固定额条件。金额均为分，保价算式要求邮件全部价值为正，损失分类和金额须由外部核实，不作分数分舍入。不裁断混合原因、抗辩冲突或最终赔款。

查询期与查复期分开。是否持收据、期内行动、相应期限届满及期满查获状态可待核。计期、顺延和具体截止日由外部按所选期间核定，一年不换算成固定日数。第50条汇款金额字段只在该路径触发时适用。例子均为合成输入，未做独立 Norm 对照。
