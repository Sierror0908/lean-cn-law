## 反恐怖主义法 · 安置教育的评估、解除与监督

[《中华人民共和国反恐怖主义法》](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201912/t20191211_1055941.html)（`cn_04_060`）2015 年 12 月 27 日通过，2016 年 1 月 1 日起施行。本专题只用[2018 年 4 月 27 日修正、当日施行的版本](https://renda.bjtzh.gov.cn/renda/zlk/flfg/2026052215393447568/index.shtml)，第 30 条四款正文与北京市人民政府法规库刊载文本、正义网刊载文本逐字一致，含标点。

模块 `CnLaw.Semantics.Administrative.Counterterrorism.PlacementEducation`，定理前缀 `CnLaw.Semantics.Counterterrorism.PlacementEducation`。每次查询同一被安置教育人员、同一安置教育决定和同一年度评估。年度为连续整年序，不折算实际日历。

| 条款 | 条件与判断 | 证明 |
| --- | --- | --- |
| 第 1 款 | 适格人员与责任监所确定时，监所须在释放前评估，评估中须听取基层组织和原办案机关。迟评或漏听改变履行，不取消义务。 | `assessmentDuty_iff`、`assessmentDuty_negated_iff`、`assessmentPerformance_iff`、`assessmentPerformance_negated_iff`、`hearingDuty_iff`、`hearingDuty_negated_iff`、`hearingPerformance_iff`、`hearingPerformance_negated_iff` |
| 第 1 款 | 评估认定有社会危险性，责任监所须向服刑地中院提出建议并抄送同级检察院。建议的受文机关及两项动作分别核对；漏抄不令抄送义务消失。 | `recommendationDuty_iff`、`recommendationDuty_negated_iff`、`recommendationPerformance_iff`、`recommendationPerformance_negated_iff`、`recommendationCopyDuty_iff`、`recommendationCopyDuty_negated_iff`、`recommendationCopyPerformance_iff`、`recommendationCopyPerformance_negated_iff` |
| 第 2 款 | 确有危险且法院适格时，须在释放前作决定，并抄送决定书。被决定人不服即有向上一级法院申请复议的资格；有没有实际申请、投向哪个法院分别核对。 | `decisionDuty_iff`、`decisionDuty_negated_iff`、`decisionPerformance_iff`、`decisionPerformance_negated_iff`、`decisionCopyDuty_iff`、`decisionCopyDuty_negated_iff`、`decisionCopyPerformance_iff`、`decisionCopyPerformance_negated_iff`、`reconsiderationRight_iff`、`reconsiderationRight_negated_iff`、`reconsiderationExercise_iff`、`reconsiderationExercise_negated_iff` |
| 第 3 款 | 省级政府负责组织。适格机构对在安置人员每年负评估义务；每年的实际评估事实单独记录，漏评不会消灭义务。 | `provincialOrganization_iff`、`provincialOrganization_negated_iff`、`annualEvaluationDuty_iff`、`annualEvaluationDuty_negated_iff`、`annualEvaluationPerformance_iff`、`annualEvaluationPerformance_negated_iff` |
| 第 3 款 | 对在安置人员，机构在悔改和不致再危害社会均成立时须及时提出意见。该意见路径匹配原决定中院，不预判法院准否。 | `releaseOpinionDuty_iff`、`releaseOpinionDuty_negated_iff`、`releaseDecisionAuthority_iff`、`releaseDecisionAuthority_negated_iff` |
| 第 3 款末句 | 在安置人员有权申请解除；尚未申请、已经申请和申请事实未核不改变资格，均不等同于准予解除。 | `applicationRight_iff`、`applicationRight_negated_iff`、`applicationExercise_iff`、`applicationExercise_negated_iff` |
| 第 4 款 | 决定和执行的监督职责及履行分别核。合并检查只核两方面均已履行，一侧漏监督不取消另一侧的结果。 | `decisionSupervisionDuty_iff`、`decisionSupervisionDuty_negated_iff`、`executionSupervisionDuty_iff`、`executionSupervisionDuty_negated_iff`、`decisionSupervisionPerformance_iff`、`decisionSupervisionPerformance_negated_iff`、`executionSupervisionPerformance_iff`、`executionSupervisionPerformance_negated_iff`、`procuratorateSupervision_iff`、`procuratorateSupervision_negated_iff` |
| 第 3 款年度序列 | 两项实质条件可逐年交替；实际评估与年度义务分开。 | `no_release_across_any_number_of_years`、`annual_duty_holds_every_year` |
| 第 1 至 3 款回归 | 固定权利或义务的前提，仅改变行使或履行。 | `application_right_not_lost_by_nonexercise`、`assessment_duty_not_lost_by_delay`、`copy_duties_not_lost_by_nonperformance` |

每条成立侧 `_iff` 均有对应 `_negated_iff`。并列条件有已知否定即返回否定；没有否定但有待核项则保留未决。履行检查的否定不等于不存在义务。抄送要求随建议或决定的法定路径产生；要核实抄送已经履行，另须有实际书面文件。

`no_release_across_any_number_of_years` 在机构适格且当事人仍处安置的前提下，核对任意给定年度序列，允许两项实质条件交替为否。`annual_duty_holds_every_year` 将各年度评估义务和该年实际履行分开。上述结论不证明持续安置合法。第 30 条未明定最长期限或「及时」的固定天数；具体日历、其他规则与解除裁决另核。

候选 `5468195e0c91` 和 `cbbb4de9c2bf` 的定性仍待法学复核。
