---

## 劳动法中的工作时间和休息休假：标准工时、计件定额、每周休息、其他工作休息办法、法定节日休假、加班例外、禁止违法延长与带薪年休假

[《中华人民共和国劳动法》](https://flk.npc.gov.cn/)（1994-07-05 通过，2018-12-29 修正施行，`cn_06_010`；官方来源：国家法律法规数据库，核对日期 2026-12-18）。固定镜像 `lexifina/china-law@8cfb75cf/法律/劳动法` 所载条文与本专题引文一致。本专题涵盖第36条（每日工作时间不超过八小时、平均每周工作时间不超过四十四小时）、第37条（计件工作合理确定劳动定额和计件报酬标准）、第38条（每周至少休息一日）、第39条（经劳动行政部门批准实行其他工作和休息办法）、第40条（法定节日期间依法安排劳动者休假）、第42条（延长工作时间不受第41条限制的例外情形）、第43条（不得违反本法规定延长劳动者的工作时间）与第45条（劳动者连续工作一年以上享受带薪年休假）。第41条延长工作时间上限与第44条延长工作时间工资报酬已由本仓既有专题（`CnLaw/Semantics/Social/LaborContract/OvertimeHoursCap.lean`、`CnLaw/Semantics/Social/LaborContract/Overtime.lean`）覆盖，本专题不重复纳入；第1条至第35条、第41条、第44条、第46条至第107条不在本专题范围。

模块与命名空间均为 `CnLaw.Semantics.Social.WorkingHours.WorkingHoursAndRest`，覆盖记录见 [working-hours-and-rest.json](../../../data/semantic_coverage/working-hours-and-rest.json)。

| 条款 | 前提、结论与边界 | 定理 |
| --- | --- | --- |
| 36 | 每日工作时间（`dailyHours`）不超过八小时且平均每周工作时间（`weeklyAverageHours`）不超过四十四小时的，标准工时制度下的合规状态成立；任一项明确超过的，状态否定；一项明确超过而另一项未提供的，状态否定；一项未超过而另一项未提供的，或者两项都未提供的，状态未定。`averageWeeklyHours` 的统计周期和平均口径、国务院《关于职工工作时间的规定》关于每周四十小时标准工时的规定与第36条的关系及适用顺序不在模型范围。 | `art36_spec_none`, `art36_spec_both`, `art36_spec_daily_only`, `art36_spec_weekly_only`, `art36_boundaries`, `art36_unknown_boundaries`, `art36_over_daily`, `art36_within_daily`, `art36_over_weekly`, `art36_within_weekly`, `art36_within_both`, `art36_over_daily_both`, `art36_over_weekly_both` |
| 37 | 对实行计件工作的劳动者（`pieceRateWorkApplies`），用人单位根据第36条工时制度合理确定劳动定额和计件报酬标准的义务（`dutyApplies`）成立；义务成立而未合理确定（`reasonableQuotaAndRateDetermined` 为否定）的，违反（`violated`）成立；义务成立而是否合理确定未定时未定。是否“合理”、是否符合第36条工时制度作为外部评价事实提供，本模型不自行计算定额或报酬标准。 | `art37_duty_iff`, `art37_duty_negated_iff`, `art37_duty_undetermined_iff`, `art37_violation_iff`, `art37_violation_negated_iff`, `art37_violation_undetermined_iff`, `art37_boundaries`, `art37_unknown_boundaries` |
| 38 | `weeklyRestDays` 为每周休息日数，达到一日以上的，保证每周至少休息一日的状态成立；不足一日的，状态否定；未提供（`none`）的，状态未定。休息是否连续满一日、休息日的具体安排以及第39条经批准实行其他工作和休息办法的情形不在模型范围。 | `art38_none`, `art38_boundaries`, `art38_spec_none`, `art38_spec_some`, `art38_rest_met`, `art38_rest_short` |
| 39 | 企业因生产特点不能实行第36条、第38条规定（`cannotApplyStandardRules`）且经劳动行政部门批准（`approvedByLaborAdministration`）的，实行其他工作和休息办法的状态成立；任一前提否定的，状态否定；前提未定的，状态未定。两项前提是否成立及批准是否有效作为外部事实提供，批准程序、期限和“其他工作和休息办法”的具体内容不在模型范围。 | `art39_iff`, `art39_negated_iff`, `art39_undetermined_iff`, `art39_boundaries`, `art39_unknown_boundaries` |
| 40 | 在法定休假节日期间（`statutoryHoliday`），用人单位依法安排劳动者休假的义务（`dutyApplies`）成立；义务成立而未依法安排休假（`arrangedHolidayLeave` 为否定）的，违反（`violated`）成立；义务成立而是否依法安排休假未定时未定。某日是否属于第40条所列法定休假节日及是否“依法安排”作为外部事实提供；劳动者在法定休假日提供劳动时是否仍构成违反第40条以及第44条第3项加班工资的适用，依相关法律法规另行判断，本模型不评价。 | `art40_duty_iff`, `art40_duty_negated_iff`, `art40_duty_undetermined_iff`, `art40_violation_iff`, `art40_violation_negated_iff`, `art40_violation_undetermined_iff`, `art40_boundaries`, `art40_unknown_boundaries` |
| 42 | 属于第42条所列情形之一（`exemptCircumstance`）的，延长工作时间不受本法第41条规定的限制的状态成立；不属于的，状态否定；是否属于所列情形未定的，状态未定。是否属于第（一）项至第（三）项所列情形由适用者核实后作为外部事实提供。适用第42条不排除第43条禁止性规定与第44条工资报酬标准的适用，本模型不评价其他条款或其他法律的规定。 | `art42_iff`, `art42_negated_iff`, `art42_undetermined_iff`, `art42_boundaries`, `art42_unknown_boundaries` |
| 43 | 用人单位延长了劳动者的工作时间（`extendedWorkingHours`）且该延长不符合本法规定（`extensionCompliesWithThisLaw` 为否定）的，违反第43条禁止性规定的状态成立；未延长或者延长符合本法规定的，状态否定；任一事实未定的，状态未定。“该延长符合本法规定”由适用者依本法相关条款（包括第41条、第42条、第44条等）判断后作为外部事实提供，本模型不自动组合其他模型结论；本法以外的其他法律、行政法规的限制不在模型范围。 | `art43_iff`, `art43_negated_iff`, `art43_undetermined_iff`, `art43_boundaries`, `art43_unknown_boundaries` |
| 45 | 劳动者连续工作一年以上（`continuousWorkAtLeastOneYear`）的，享受带薪年休假的状态成立；未连续工作一年以上的，状态否定；连续工作年限未定的，状态未定。“连续工作一年以上”的起算、中断和累计工龄认定作为外部事实提供；年休假天数、未休年休假工资报酬以及不享受年休假的情形由国务院《职工带薪年休假条例》等具体规定另行处理，不在模型范围。 | `art45_iff`, `art45_negated_iff`, `art45_undetermined_iff`, `art45_boundaries`, `art45_unknown_boundaries` |

第36条与第38条分别针对每日和平均每周工时上限、每周休息日下限；第37条是计件工作下依第36条工时制度确定劳动定额和计件报酬标准的义务；第39条是经批准实行其他工作和休息办法的两项前提；第40条是法定节日期间依法安排休假的义务；第42条是延长工作时间不受第41条限制的例外情形；第43条是不得违反本法规定延长工作时间的禁止性规定；第45条是连续工作一年以上享受带薪年休假的享受条件。第41条延长工作时间上限与第44条延长工作时间工资报酬（百分之一百五十、百分之二百、百分之三百）已有既有专题，未在本专题重复建模。

三态取值说明：明确确认（是）为 `.established`，明确否定（否）为 `.negated`，未核实为 `.undetermined`。义务与禁止模型按强 Kleene 逻辑取三态，合取中出现明确否定即为否定，“未定”只保留在没有明确否定而仍有未核实项的格子。第36条与第38条以 `Option Nat` 工时或休息日数（`none` 表示未核定）加阈值判定：明确超过上限（第38条为不足一日）即否定，未超过而另一项未核实的按强 Kleene 逻辑保留合理结果。全称规格定理 `art36_spec_none`、`art36_spec_both`、`art36_spec_daily_only`、`art36_spec_weekly_only` 与 `art38_spec_none`、`art38_spec_some` 对任意 `Nat` 输入固定输出形式，边界与未定区间由 `art36_boundaries`、`art36_unknown_boundaries`、`art38_boundaries` 逐项锁定。

条文抽取结果与模型的独立对照、法学复核均待开展。
