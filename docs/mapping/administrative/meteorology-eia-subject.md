---

## 《中华人民共和国气象法》第 34、38 条：大气环境影响评价资料义务与处罚对象衔接

[《中华人民共和国气象法》](https://flk.npc.gov.cn/)（`cn_04_037`，2016-11-07 施行，核对日期 2026-12-15）。
本案对应法学复核认领 [#444](https://github.com/lean-cn-law/lean-cn-law/issues/444) 与线索 `21fb88910902`。
模块 `CnLaw.Semantics.Administrative.Meteorology.AssessmentSubjects`，命名空间 `CnLaw.Semantics.Meteorology.AssessmentSubjects`。
第 24、25、38 条第 2 项由既有 `Meteorology/Media.lean` 建模，本模块不修改该文件。

| 条款 | 核验场景与结论 | 公开定理 |
| --- | --- | --- |
| 第 34 条第 1 款 | 城市规划、国家重点建设工程、重大区域性经济开发项目和大型太阳能、风能等气候资源开发利用项目属于论证范围；属于范围时应由各级气象主管机构组织气候可行性论证。 | `climateProject_covered_iff`、`demonstrationChain_iff` |
| 第 34 条第 2 款 | 形式资质主体义务要求从事工程建设项目大气环境影响评价、具有大气环境影响评价资质并使用符合国家气象技术标准的气象资料；`formalDutyViolation_iff` 与 `capabilityDutyViolation_iff` 核对的是义务违反（主体条件具备而所用资料不符合标准），不是义务本身的正面履行。将“资质”替换为技术能力仅为并列候选读法；无形式资质而具备技术能力时，两种义务违反读法相反，此处不涉及第 38 条处罚对象。 | `formalDutyViolation_iff`、`capabilityDutyViolation_iff`、`capability_reading_disagree` |
| 第 38 条第 3 项、引言 | 字面处罚对象为从事环评且使用不符合国家气象技术标准资料的单位；限缩衔接候选读法借入第 34 条第 2 款资质条件。无形式资质时，第 34 条第 2 款义务不成立而第 38 条第 3 项字面要件可成立。行政处罚权限为责令改正、给予警告，并可以并处五万元以下的罚款；五万元折算 5,000,000 分，零元不表示已作出处罚。 | `penalty38Literal_iff`、`penalty38Linked_iff`、`subject_scope_separation`、`penalty_scope_readings_disagree`、`finePermissible_iff`、`fine_boundary`、`readingCandidates_pending` |

合成回归：在“从事环评、无形式资质、所用资料不符合标准”的场景中，第 34 条第 2 款义务违反为否定，第 38 条第 3 项字面要件为肯定；限缩衔接读法则为否定，两项处罚对象读法出现相反结果。若单位具备技术能力但无形式资质，形式资质义务读法与能力替代读法亦相反。罚款上限方面，5,000,000 分可触发、5,000,001 分越界，且零元不表示已作出处罚。四项候选解释均标为 `unverified`，不进入现行规则集。

金额以整数“分”计，“具有资质”“具备技术能力”“符合标准”等均为外部核定事实。建设项目环境影响评价资质行政许可已由 2018 年 12 月 29 日公布的《环境影响评价法》修改取消，参见[生态环境部《关于取消建设项目环境影响评价资质行政许可事项后续相关工作要求的公告（暂行）》](https://www.mee.gov.cn/xxgk2018/xxgk/xxgk01/201901/t20190122_690420.html)（公告 2019 年第 2 号）；本模块仍按现行气象法条文建模，资质事实的现行认定口径及解释适用仍待复核。本模块只证明条文列明条件和候选解释差异，不判断环评资质取消后的制度状态、不认定 `legislativeDefect`、`interpretiveGap` 或 `constructiveLeave`。请复核第 34 条第 2 款的资质主体条件与第 38 条第 3 项处罚对象是否衔接、是否存在其他法律或配套规范处罚，以及“违反本法规定”是否要求先违反第 34 条第 2 款义务。尚未进行独立 Norm 对照与法学复核定性。
