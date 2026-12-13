# 法条与 Lean 4 声明映射：多年度法定节假日历内核钩子（`StatutoryHolidayCalendar`）

> 本分片由 `python scripts/sync_registry.py --sync-mapping` 自动汇总至 [`docs/legal-mapping.md`](../../legal-mapping.md)。

## 通用多年度法定节假日历组合钩子（`CnLaw/Kernel/StatutoryHolidayCalendar.lean`）与国务院办公厅 2024–2025 公有领域通知实例化（`CnLaw/Examples/PrcStateCouncilHolidays2024To2025.lean`）

在 [`CnLaw/Kernel/TimePeriod.lean`](../../../CnLaw/Kernel/TimePeriod.lean)（#1311）的单区间 `RangeSchedule` 之上，本专题新增法域无关的多年度节假日历组合内核 [`CnLaw/Kernel/StatutoryHolidayCalendar.lean`](../../../CnLaw/Kernel/StatutoryHolidayCalendar.lean)，并提供严格依据中国政府网国务院办公厅公开通知（《中华人民共和国著作权法》第五条公有领域官方文件，未复制任何未声明许可的第三方数据仓库）转录的 2024–2025 多年度示例 [`CnLaw/Examples/PrcStateCouncilHolidays2024To2025.lean`](../../../CnLaw/Examples/PrcStateCouncilHolidays2024To2025.lean)。全部定理均以纯 Lean 4.36.0 内核证成，零 `sorry`、零 `native_decide`、零自定义公理、零全局 `maxRecDepth`。

### 一、法域无关内核原语（`CnLaw.TimePeriod`）

| 内核能力 | 核心抽象与不变量 | Lean 公开定理（`CnLaw.TimePeriod.*`） |
|---|---|---|
| **失效关闭日历状态格（`combineDayClass`）** | 刻画多份节假日安排组合时的四态格运算：`.unknown` 为单位元、`.conflict` 为吸收元、同类一致合并、`.workday` 与 `.statutoryHoliday` 冲突一律失效关闭为 `.conflict`。 | `combineDayClass_unknown_left`、`combineDayClass_unknown_right`、`combineDayClass_conflict_left`、`combineDayClass_conflict_right`、`combineDayClass_comm`、`combineDayClass_assoc`、`combineDayClass_idem`、`combineDayClass_disagree_conflict` |
| **带公有领域出处的年度通知条目（`NoticeProvenance` / `AnnualHolidayEntry`）** | 类型化记录官方文号、发布日期与官方 URL，提供可判定的良构性检查 `wellFormed`（合法日期、起止有序、节假日与调休补班日均在覆盖区间内且互斥、补班日确为周末）与出处检查 `hasOfficialProvenance`；全称证成覆盖外日期必为 `.unknown`、良构条目永不产生内部 `.conflict` 且对区间内每一合法日期必确定化为 `.workday` 或 `.statutoryHoliday`。 | `AnnualHolidayEntry.classify_uncovered`、`AnnualHolidayEntry.wellFormed_no_conflict`、`AnnualHolidayEntry.wellFormed_covered_determined` |
| **多年度组合日历钩子（`StatutoryHolidayCalendar`）** | 支持通过 `merge` / `appendEntry` 逐年接入官方年度通知（例如后续 2007–2027 历年国务院办公厅节假日通知），并直接桥接 `adjustForHoliday` 与 `computePeriodEnd`；全称证成空日历全 `.unknown`、组合同态、未覆盖年份失效关闭为 `.missingHolidayData`、跨通知矛盾自动传播为 `.conflict`（`.scheduleConflict`）、唯一覆盖条目的零干扰模块化、顺延结果合法与首工作日极小性、工作日计算末日必为 `.workday`，以及任意日历下 6 个公历月严格超过 180 日的全称定理。 | `StatutoryHolidayCalendar.classify_empty`、`StatutoryHolidayCalendar.classify_merge`、`StatutoryHolidayCalendar.classify_uncovered_is_unknown`、`StatutoryHolidayCalendar.adjustForHoliday_uncovered_fails_closed`、`StatutoryHolidayCalendar.classify_conflict_of_mem`、`StatutoryHolidayCalendar.classify_conflict_of_disagree`、`StatutoryHolidayCalendar.classify_unique_covering_entry`、`StatutoryHolidayCalendar.rollover_sound_and_minimal`、`StatutoryHolidayCalendar.workingDays_result_is_workday`、`StatutoryHolidayCalendar.six_months_strictly_exceeds_180_days` |

### 二、国务院办公厅 2024–2025 官方公有领域节假日历回归见证（`CnLaw.Examples.PrcStateCouncilHolidays2024To2025`）

| 官方公有领域通知依据 | 验证场景与回归结果 | Lean 公开定理（`CnLaw.Examples.PrcStateCouncilHolidays2024To2025.*`） |
|---|---|---|
| 《国务院办公厅关于2024年部分节假日安排的通知》（国办发明电〔2023〕7号，2023-10-25 发布）与《国务院办公厅关于2025年部分节假日安排的通知》（国办发明电〔2024〕12号，2024-11-12 发布） | 机检确认 2024 与 2025 两份年度条目均满足 `entriesWellFormed = true` 与 `allOfficialProvenance = true`（零日期冲突、全部调休补班日均为真实周末）；验证 2024 劳动节顺延（`2024-05-06`）与调休周六不顺延（`2024-05-11`）、跨年元旦顺延（`2024-12-22 + 10d → 2025-01-02`）、2025 春节 8 天顺延（`2025-02-05`）与补班周日（`2025-01-26`）、2025 国庆中秋 8 天顺延（`2025-10-09`）、跨节假日与跨年工作日计数（`2024-04-30 + 3wd → 2024-05-08`、`2024-12-30 + 3wd → 2025-01-03`、`2025-01-24 + 3wd → 2025-02-05`）、未覆盖年份失效关闭（`2026-01-01 → .missingHolidayData`）与冲突通知检测（`.scheduleConflict`）。 | `prcStateCouncil2024To2025_wellFormed_and_provenance`、`prcStateCouncil2024To2025_rollover_workingDays_and_failClosed` |
| 公历 6 个月 vs 180 日期限真实偏离见证 | 在 2024–2025 官方节假日历上证成三组真实偏离：`2024-03-01`（6 个月顺延至 `2024-09-02` vs 180 日 `2024-08-28`，相差 **5 日**）、`2024-07-01` 跨年（6 个月顺延至 `2025-01-02` vs 180 日顺延至 `2024-12-30`，相差 **3 日**）、`2025-04-01`（6 个月遇国庆中秋 8 天顺延至 `2025-10-09` 共 191 日 vs 180 日恰落调休补班周日 `2025-09-28` 不顺延共 180 日，相差 **11 日**）。 | `prcStateCouncil2024To2025_six_months_vs_180_days_divergence` |
