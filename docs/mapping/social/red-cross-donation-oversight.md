## 红十字会捐赠票据、专项监督、独立审计和信息公开

[《中华人民共和国红十字会法》](https://wjw.wuxi.gov.cn/doc/2023/02/03/3874847.shtml)（2017-02-24 修订，2017-05-08 施行，`cn_06_009`）。模块及命名空间 `CnLaw.Semantics.Social.RedCross.DonationOversight`。

| 法条与证明 | 事实与结论 | 定理 |
| --- | --- | --- |
| [第20条](../../../CnLaw/Semantics/Social/RedCross/DonationOversight.lean#L52) | 匿名或放弃接受票据，任一成立须记录。放弃但未记，即使开票也有记录缺口。匿名已记可满足该项。 | `missing_record_iff`, `waiver_requires_record`, `anonymous_recorded` |
| [第20条](../../../CnLaw/Semantics/Social/RedCross/DonationOversight.lean#L58) | 普通开票缺口要求非匿名、未放弃且未依法开票。实名未记录、未开票，放弃情况不明则两条缺口都待定。 | `ordinary_lapse_iff`, `waiver_unresolved` |
| [第22条](../../../CnLaw/Semantics/Social/RedCross/DonationOversight.lean#L92) | 已接受境外捐赠须设专项审查监督制度。即使审计与结果传达均合规，专项制度仍可缺失。 | `special_lapse_iff`, `audit_does_not_cure_overseas` |
| [第22条](../../../CnLaw/Semantics/Social/RedCross/DonationOversight.lean#L125) | 及时聘请依法设立的独立第三方，审计收入与使用，结果报告理事会、监事会并向社会公布。内部审计不能单独达标，漏报监事会也不达标。 | `audit_iff`, `internal_only`, `council_and_public` |
| [第23条](../../../CnLaw/Semantics/Social/RedCross/DonationOversight.lean#L161) | 统一信息平台须及时向社会公布收入和使用情况。已公开审计结果但未在平台公开款物使用，仍有缺口。 | `CnLaw.Semantics.Social.RedCross.DonationOversight.platform_iff`, `publishing_result_insufficient` |
| [第24条](../../../CnLaw/Semantics/Social/RedCross/DonationOversight.lean#L185) | 政府审计等部门监督财产收入与使用，民政部门监督接受、使用社会捐赠。两类对象可重叠。仅涉及其他财产收入时，只有第一款适用。 | `concurrent_supervision_iff`, `other_income` |
| [第26条](../../../CnLaw/Semantics/Social/RedCross/DonationOversight.lean#L228) | 第三至五项任一成立，同级政府审计、民政等部门责令改正。普通实名捐赠仅记录未依法开票，情节不严重仍应改正。 | `CnLaw.Semantics.Social.RedCross.DonationOversight.correction_iff`, `ordinary_record_no_substitute` |
| [第26条](../../../CnLaw/Semantics/Social/RedCross/DonationOversight.lean#L236) | 对直接负责的主管人员及其他直接责任人员的处分还须情节严重。已认定的严重审计违法可独立触发。 | `CnLaw.Semantics.Social.RedCross.DonationOversight.discipline_iff`, `serious_audit_failure` |

第20条第一款限依法接受的一笔捐赠，合格票据指财政部门统一监（印）制的公益事业捐赠票据。对照[《中国红十字会捐赠工作管理办法》](https://redcross.wenzhou.gov.cn/art/2024/9/24/art_1268764_58604400.html)第18条及[财政部票据办法](https://www.mof.gov.cn/jrttts/202401/t20240126_3927483.htm)。普通路径排除不等于免票，匿名或放弃情形下其他开票违法另核。不涉及税收优惠。

第22条限第三、四款，按相同审计范围和结果核定机构独立性、聘请是否及时、两项审计内容及三个传达对象。第23条只检查平台公布环节。第24条按同一事项依法核定各部门监督对象，不裁定权限冲突。第26条第三至五项限红十字会及其工作人员。除普通开票缺口外，反馈、其他开票、审计和信息公开违法均作外部法律评价。漏报监事会等事实不能径行认作第四项违法。未核实保留待定，其他项、民事和刑事责任另核。示例为合成输入，未作独立 Norm 对照。
