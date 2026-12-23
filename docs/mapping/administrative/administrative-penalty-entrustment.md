## 行政处罚的授权、委托与机关协作

模块 `CnLaw.Semantics.Administrative.AdministrativePenalty.EntrustmentAndCooperation`，命名空间 `CnLaw.Semantics.AdministrativePenalty.EntrustmentAndCooperation`。

[《中华人民共和国行政处罚法》](https://www.miit.gov.cn/zwgk/zcwj/flfg/art/2022/art_76d37c09bd594d67b80ec2aa6fababcc.html)（`cn_04_026`）于 2021-01-22 修订并[公布](https://www.spp.gov.cn/spp/zdgz/202101/t20210122_507274.shtml)，2021-07-15 施行。2026-12-19 核对工信部全文，以下六条与固定镜像 `lexifina/china-law@8cfb75cf/法律/行政处罚法` 一致。检索全国人大网和政府网站，未查到 2026-08-28 后通过的新修订或修改决定。

每次核对同一事项，按表中主体分别提问。授权、资格、职权、人员知识与执法资格等由外部核实。事实未核定或证据冲突时输入待核。必要条件已有一项明确不符时，其余待核不妨碍否定该项根据。结论不决定个案处罚效力或免责。

| 条款 | 判断与边界 | 证明 |
| --- | --- | --- |
| 19 | 组织有公共事务管理职能，还须有法律或法规授权且事项在授权范围内。仅有规章依据不足。 | `penalty_direct_power_test` |
| 20(1) | 行政机关须有法律、法规或规章依据，在法定权限内书面委托合格组织。个人不能受托。只缺书面形式时，合格组织仍合格，但委托条件不齐。 | `penalty_written_entrustment` `penalty_entrustment_denial` `penalty_individual_bar` `penalty_unverified_appraisal` |
| 20(2) | 对已出具的委托书，检查具体事项、权限、期限，不穷尽其他内容。事项已载明、权限待核时，期限尚未查明则结论待核，确认漏写期限则判为不齐备。即使漏写期限，双方仍各须公布。机关已公布，组织仍可能未公布。 | `penalty_mandate_contents` `penalty_mandate_contents_status` `penalty_mandate_publication` |
| 20(3) | 监督履行与后果归属分查。委托机关已经监督，仍对受托实施行为产生的后果承担法律责任。因果关系待核时责任归属待核。 | `penalty_oversight_independent` |
| 20(4) | 受托组织须在范围内以委托机关名义实施。任一项明确不符即判为不符合，无明确不符但有未知项则待核。无论范围和名义如何，再委托禁令是否违反只取决于再委托事实。 | `penalty_entrusted_execution` `penalty_execution_scope_name_status` `penalty_redelegation_independent` |
| 21(1.1–1.3) | 组织须依法成立、有公共事务管理职能，并有同时熟悉有关法律、法规、规章和业务且具执法资格的人员。检查、鉴定按需分别核对。其余均满足，能检查但不能鉴定时，鉴定从无需、待核到必需，资格依次为符合、待核、不符合。 | `penalty_technical_task_test` `penalty_entrustee_requirements` `penalty_entrustee_disqualified` |
| 26 | 行政机关因实施处罚需要可向有关机关请求协助。另查有关机关实际收到本条请求且事项属其职权时的协助义务。只知有需要，不能推定已经收到请求。 | `penalty_assistance_trigger` |
| 27(1) | 涉嫌犯罪即须及时移送司法机关。司法机关依法不需追究刑责或免予刑罚时，还须应予行政处罚才须及时移回有关行政机关。仅免予刑罚，是否应罚待核，反向移送义务待核。 | `penalty_two_way_referral` |
| 34 | 行政机关可依法制定裁量基准。已制定就须公布，公布后义务已履行。记录称未制定却已公布时，公布义务及其缺漏均待核。 | `penalty_benchmark_conflict` `penalty_benchmark_disclosure` |

协助请求的效力另核。移送按同案不同阶段分别判断，涉嫌不等于有罪。模型不计算“及时”的天数，也不核验第27条第2款的制度建设。
