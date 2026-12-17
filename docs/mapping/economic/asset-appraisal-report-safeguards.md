## 资产评估的承办与签章、方法例外、内部审核和档案期限

[《中华人民共和国资产评估法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_4a57124de6414b9eb2db48bfcdaef0c3.html)（2016-07-02 通过，2016-12-01 施行，`cn_05_047`）。模块及命名空间 `CnLaw.Semantics.Economic.AssetAppraisal.ReportSafeguards`。

| 条文与证明 | 核验问题与边界 | 定理 |
| --- | --- | --- |
| [第24条](../../../CnLaw/Semantics/Economic/AssetAppraisal/ReportSafeguards.lean#L40) | 同一受理业务，按相应专业类别评估师人数计算还需指定多少评估专业人员。签名多也不能补足指定人数。 | `assignment_shortfall`、`signatures_cannot_replace_assignment` |
| [第27条](../../../CnLaw/Semantics/Economic/AssetAppraisal/ReportSafeguards.lean#L58) | 一般签章要求同时看承办人员签名与机构印章。仅一人签名时，有章仍不够。 | `CnLaw.Semantics.Economic.AssetAppraisal.ReportSafeguards.report_iff`、`seal_alone_insufficient` |
| [第28条](../../../CnLaw/Semantics/Economic/AssetAppraisal/ReportSafeguards.lean#L89) | 法定评估在指定和签名阶段分别查验评估师资格。两关都过且有章，必满足一般人数与签章要求。 | `statutory_team_iff`、`ordinary_team_iff`、`statutory_implies_ordinary` |
| [第28条](../../../CnLaw/Semantics/Economic/AssetAppraisal/ReportSafeguards.lean#L123) | 仅一名相应专业类别的指定评估师，或仅一名承办评估师签名，均可出现一般要求已满足而法定要求未满足。业务属性待定时保留待定。 | `one_specialist`、`one_appraiser_signature` |
| [第26条](../../../CnLaw/Semantics/Economic/AssetAppraisal/ReportSafeguards.lean#L138) | 准则确实只允许一种时，零种仍不行，两种也与该限制不符。无此限制则至少两种。 | `methods_iff`、`sole_is_not_waiver` |
| [第26条](../../../CnLaw/Semantics/Economic/AssetAppraisal/ReportSafeguards.lean#L160) | 只选一种时，须有准则例外并完成内部审核才能通过该组检查。 | `no_review`、`sole_and_review` |
| [第29条](../../../CnLaw/Semantics/Economic/AssetAppraisal/ReportSafeguards.lean#L178) | 最低保存期分别为15年与30年。仅在满15年而未满30年时，业务属性待定才影响该下限的判断。 | `CnLaw.Semantics.Economic.AssetAppraisal.ReportSafeguards.archive_iff`、`archive_uncertain_iff`、`archive_endpoints` |

第3条第2款和第8条第1款提供业务及人员口径。法定评估由外部依适用法律、行政法规核定，不能只看国有资产标签。各组人数按已核实名单去重，未知人数不能填零。指定阶段将相应专业类别评估师与其余评估专业人员分开。签名阶段只数实际承办本业务并签名的评估师和其他评估专业人员。两阶段不推定同一名单。第28条在指定句明列专业类别，签名句仅写承办该业务的评估师，两者分开核对。

另核[《资产评估行业财政监督管理办法》](https://www.mof.gov.cn/gkml/caizhengwengao/wg201901/wg201910/202005/t20200521_3517521.htm)第2、3、11、14、15条和[《资产评估基本准则》发布通知](https://www.mof.gov.cn/gp/xxgkml/zcgls/201709/t20170901_2689557.htm)。在该办法适用范围内，未取得资产评估师资格者签署法定业务报告还涉及报告无效，盖章前须履行内部程序。即使两名合格者签名，另有违规签字也要单查。本模型只验证法律所列人数、签章、方法数、是否内部审核和拟定保存期限下限。方法按已选不同种类计，准则限制单独认定。保存期按安排覆盖的完整周年计算。不判断方法是否恰当、综合分析、回避、出具顺序、报告效力、责任或销毁日期。算例为合成事实，未做独立 Norm 对照。
