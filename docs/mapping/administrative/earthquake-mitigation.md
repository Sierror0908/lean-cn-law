## 防震减灾法 · 建设工程地震安全性评价与罚款

[《中华人民共和国防震减灾法》](https://www.fmx.gov.cn/content/2025/789409.html)（2008 年修订，依第 93 条自 2009-05-01 施行，`cn_04_033`）。
[模型](../../../CnLaw/Semantics/Administrative/EarthquakeMitigation/SeismicAssessment.lean)使用命名空间 `CnLaw.Semantics.EarthquakeMitigation`。事实分为已成立、已否定和未定。

| 条款 | 判断与边界 | 公开定理 |
| --- | --- | --- |
| 第 92 条第 3 项 | 对社会有重大价值或重大影响，任一成立即属本法重大建设工程。 | `major_iff` |
| 第 35 条第 2 款第 1 句 | 重大工程与可能发生严重次生灾害的工程各自触发评价及按经审定报告设防的义务。三项事实均否定才排除本句。 | `assessment_iff`、`assessment_excluded_iff` |
| 第 87 条 | 国务院地震工作主管部门，或县级以上地方政府负责管理地震工作的部门、机构。仅核对机关类别。 | `competent_iff` |
| 第 87 条 | 未依法评价、未按报告要求设防，任一成立即应责令限期改正。逾期不改正才触发通常罚款。 | `correction_iff`、`fine_iff`、`stage_examples` |
| 第 87 条 | 未定返回 `none`，确定未触发返回 `some .outside`。触发后零表示漏罚，合规金额为 3,000,000 至 30,000,000 分，含两端。 | `pending_iff`、`outside_iff`、`omission_iff_required`、`within_iff`、`fine_edges` |

合成对照中，仅未按报告设防已成立，拟罚 3 万元。改正期内不适用，逾期事实不明时待核，逾期不改正时金额合规。另验 0、1 分、上下限及各自相邻 1 分。
工程分类须结合第 92 条第 4 项和[《地震安全性评价管理条例》第 8 条](https://xzfg.moj.gov.cn/law/download?LawID=568&type=pdf)核定。
第 35 条的适用范围不能直接证明第 87 条违法。报告效力、履行情况、改正期限、个案减免另核。未覆盖评价单位质量责任和第 35 条第 3 款。

### 存量证明补登记

- 第 29 条第 2 款，[#1716](https://github.com/lean-cn-law/lean-cn-law/pull/1716) 的 `earthquake_art29_cross_province_short_term_no_publisher`。旧模型合并跨省与全国范围，短期或临震分支返回空值。线索 `3a5474962fa5` 仍待结合[《地震预报管理条例》第 14、15 条](https://www.fuzhou.gov.cn/zgfzzt/fzjzzl/fzjzzl/zhyf/202412/t20241205_4939293.htm)复核，不能据此断言无机关可发布。
- 第 85 条，[#1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771) 的 `SeismicMonitoring.admissible_iff`、`edges1`。未按要求增建抗干扰设施或新建地震监测设施，逾期不改正时罚款 2 万至 20 万元。
