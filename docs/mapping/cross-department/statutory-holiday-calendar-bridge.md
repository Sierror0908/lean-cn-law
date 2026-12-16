# 法条与 Lean 4 声明映射：多年度节假日历桥接与早期固定天数近似全仓回溯升级（#2260）

> 本分片由 `python scripts/sync_registry.py --sync-mapping` 自动汇总至 [`docs/legal-mapping.md`](../../legal-mapping.md)。

## 一、多年度法定节假日历内核（`StatutoryHolidayCalendar`，#2003）下游模块桥接

[`CnLaw/Semantics/Shared/StatutoryHolidayCalendarBridge.lean`](../../../CnLaw/Semantics/Shared/StatutoryHolidayCalendarBridge.lean) 在**不破坏任何既有模块公开签名**的前提下，将多年度组合节假日历内核 `CnLaw.Kernel.StatutoryHolidayCalendar`（#2003）接入五组既有民法典期间与休假日顺延模块，证据登记见 [`data/semantic_coverage/statutory-holiday-calendar-bridge.json`](../../../data/semantic_coverage/statutory-holiday-calendar-bridge.json)。全部定理均为纯 Lean 4.36.0 内核证成，零 `sorry`、零 `native_decide`、零自定义公理。

| 规范依据与对接模块 | 桥接能力与纯内核全称定理 | 公开声明与定理（`CnLaw.Semantics.StatutoryHolidayCalendarBridge.*`） |
|---|---|---|
| 《民法典》第 202、203 条 · `PeriodEndDayAdjust` | 建立 `Date ↔ Ymd` 无损双射，全称证明 `periodEndMonths` / `periodEndYears` / `periodEnd` / `nextDate` 与 `TimePeriod` 内核逐日一致；新增 `periodLastDayWithCalendar` 以多年度 `StatutoryHolidayCalendar` 替代手工传入 `(isHoliday, holidayEnd)`，全称证成顺延合法性与首工作日极小性、工作日零顺延等价、单日休假日顺延等价、缺日历覆盖失效关闭（`.missingHolidayData`）与通知矛盾失效关闭（`.scheduleConflict`）。 | `periodEndMonths_agrees_with_addMonthsClamped`、`periodEndYears_agrees_with_addYearsClamped`、`nextDate_agrees_with_nextDay`、`periodLastDayWithCalendar`、`periodLastDayWithCalendar_sound_and_minimal`、`periodLastDayWithCalendar_workday_agrees`、`periodLastDayWithCalendar_single_holiday_agrees`、`periodLastDayWithCalendar_uncovered_fails_closed`、`periodLastDayWithCalendar_conflict_fails_closed` |
| 《民法典》第 200–204 条 · `CivilTimeLimits.Calendar` | 直接以 `StatutoryHolidayCalendar` 实例化 `CivilTimeLimits.Calendar` 。已确定的末日与内核序数一致，内核返回未定时 `lastDay` 返回 `none`。 | `civilTimeLimitsCalendarOfHoliday`、`civilTimeLimitsCalendarOfHoliday_lastDay_eq`、`civilTimeLimitsCalendarOfHoliday_unknown_none` |
| 《民法典》第 1124 条第 2 款、第 203 条 · `LegacyAcceptance.ClosingCalendar` | 名义届满日缺少日历覆盖时，`deadline` 返回 `none`。起算日已知时，按日判断的 `assess` 从起算日至第 60 日均为 `.within`，此后为 `.unestablished`。 | `legacyClosingCalendarOfHoliday`、`legacyClosingCalendarOfHoliday_deadline_eq`、`legacyClosingCalendarOfHoliday_uncovered_none`、`legacy_uncovered_assessment_boundary` |
| 《民法典》第 1077 条、第 203 条 · `DivorceRegistration.Periods` | 依次依多年度节假日历核算离婚冷静期 30 日与离婚证共同申请期 30 日顺延天数，全称证成两段届满日均为有效工作日且序数严格对齐。 | `divorcePeriodsOfHoliday`、`divorcePeriodsOfHoliday_sound` |
| 《民法典》第 188、194、195、199 条 · `StatutoryTimePeriod` | 提供直接接收 `StatutoryHolidayCalendar` 的普通诉讼时效、二十年最长保护期与除斥期间入口，证成二十年上限约束。 | `evaluateCivilOrdinaryLimitationWithCalendar`、`evaluateCivilLongStopWithCalendar`、`evaluateCivilExclusionWithCalendar`、`civil_ordinary_limitation_with_calendar_bounded` |

2024–2025 国务院办公厅全量官方放假通知（国办发明电〔2023〕7号、国办发明电〔2024〕12号）回放见证（`OfficialReplay.holiday_calendar_bridge_concrete_witnesses`）：`2024-01-10 + 1个月 = 2024-02-10` 顺延春节假期至调休周日 `2024-02-18`；`2023-11-01 + 6个月 = 2024-05-01` 顺延五一假期至 `2024-05-06`；调休上班周六 `2024-05-11` 不顺延；`2024-05-10 + 1个月 = 2024-06-10` 顺延端午至 `2024-06-11`；`2024-07-01 + 3个月 = 2024-10-01` 顺延国庆假期至 `2024-10-08`；`2024-07-01 + 6个月 = 2025-01-01` 跨年顺延至 `2025-01-02`；`2024-12-28 + 1个月 = 2025-01-28` 顺延 2025 春节至 `2025-02-05`；未覆盖年份 `2026-01-01` 失效关闭为 `.missingHolidayData`。

`OfficialReplay.downstream_new_year_boundaries` 比较跨年结果。按顺延策略，一年期的末日从 2025 年元旦顺延到 1 月 2 日，遇到日历未覆盖的 2026 年元旦则返回 `none`。离婚登记的第二个 30 日窗口也单独检查届满日的覆盖情况。

## 二、固定天数近似回溯与 12 个模块的精确公历适配

对 `CnLaw/Semantics/` 全仓 1,060 个模块开展固定天数静态回溯扫描，严格区分「法条原文确以日计或以月计数」（如公司法第 110/189 条「连续 180 日」、年休假办法折算公式 `/ 365`、刑法与养老金 `180` 个月）与「模型将月/年近似为固定天数」两类情形。本次盘点的 17 个模块中，`StatutoryTimePeriodBridge.lean`（#1773）已接入 5 个，[`ExactPeriodRetrospectiveBridge.lean`](../../../CnLaw/Semantics/Shared/ExactPeriodRetrospectiveBridge.lean) 为其余 12 个提供精确公历适配器。调用方需显式选用，原模块的固定天数接口保持不变。

| 规范依据与原模块 | 旧模型固定天数近似 | 精确公历升级与关键定理（`CnLaw.Semantics.ExactPeriodRetrospectiveBridge.*`） |
|---|---|---|
| 《仲裁法（2025 修订）》第 72、73 条及旧法第 59 条 · `AwardSetAside` | 3 个月→`90`、旧法 6 个月→`180`、2 个月审限→`60` | `setAsideWindowExactModel` 固定为三个月，旧法六个月仅作对照。现行第 72、73 条分别验证 3 个月申请期和 2 个月审限的名义末日及次日（`art72_exact_three_month_boundary`、`art73_exact_two_month_boundary`）。两例使用 `.noRollover`，实际顺延另行计算。全称证成 2 个月 ∈ `[59, 62]` 日（`60` 日双向失准）及旧法 6 个月恒严格大于 `180` 日；以多年度节假日历适配 `SetAsideWindowInput` 与 `AdjudicationPeriodInput`（`addMonthsClamped_two_months_ordinal_bounds`、`setAsideWindowExactInput`、`adjudicationPeriodExactInput`、`arbitration_legacy_six_months_strictly_exceeds_180`）。 |
| 《民法典》第 692 条第 2 款 · `SuretyshipContract` | 6 个月默认保证期间→`180` | 精确 6 个公历月默认保证期间，全称证明恒严格晚于 `due + 180`（`effectiveGuaranteePeriodEndExact`、`surety_default_six_months_strictly_exceeds_180`）。 |
| 《民法典》第 305 条、《物权编解释（一）》第 11 条第 4 项 · `CoOwnershipPreemption` | 6 个月兜底优先购买权期间→`180` | 精确 6 个公历月核算，全称证明恒严格晚于 `transferDay + 180`（`preemptionFallbackSixMonthEndExact`、`coownership_preemption_six_months_strictly_exceeds_180`）。 |
| 《民法典》第 312、318 条 · `LostPropertyAcquisition` | 2 年回复权→`730`、1 年公告归国家→`365` | 精确公历 2 年/1 年核算与跨闰年见证（`lostPropertyRecoveryTimelyExact`、`evaluatePublicNoticeEscheatExact`）。 |
| 《民法典》第 423 条第 2 项 · `SecurityLiquidationAndLimits` | 最高额抵押满 2 年→`730` | 精确公历 2 年门槛核算（`isMaxMortgageCrystallizedByTwoYearRequestExact`）。 |
| 《民法典》第 462 条第 2 款 · `UsufructHabitationPossession` | 占有返还 1 年除斥期间→`365` | 精确公历 1 年核算并全称证明免疫中止中断（`isPossessionRecoveryAliveExact`、`art462_exact_immune_to_suspension_interruption`）。 |
| 《民法典》第 564 条第 2 款 · `ContractTermination` | 解除权 1 年除斥期间→`365` | 精确公历 1 年核算并与催告合理期限取早。解除事由知悉日未知时，仅凭催告届满日不能认定行使及时（`evaluateTerminationRightPeriodExact`、`termination_missing_starts_never_alive`、`termination_demand_only_agrees`）。 |
| 《民法典》第 621 条第 2 款 · `SaleInspectionPeriod` | 买卖检验 2 年外限→`730` | 精确公历 2 年外限并保留质保期与出卖人恶意优先（`evaluateSaleInspectionOuterLimitExact`）。 |
| 《民法典》第 152 条第 1 款第 2 项、第 2 款 · `DuressRevocableWindow` | 胁迫撤销 1 年期→`365` | 精确公历 1 年期并耦合 5 年公历绝对上限。请求早于行为发生日时返回 `.unknown .chronologyViolation`（`evaluateDuressRevocationExact`、`duress_claim_before_act_rejected`）。 |
| 《民法典》第 188 条第 1 款、第 190、191 条 · `PrescriptionSpecialStart` | 3 年特殊起算时效→`1095` | 第 188 条第 1 款提供三年期间，第 190、191 条分别确定起算点。全称证成公历 3 年 ∈ `[1095, 1096]` 日，精确公历 3 年与节假日顺延核算（`addYearsClamped_three_years_ordinal_bounds`、`specialPeriodDeadlineExact`、`art190_191_exact_three_year_boundary`）。 |
| 《民法典》第 1053 条第 2 款 · `ConcealedIllnessMarriage` | 撤销婚姻 1 年期→`365` | 精确公历 1 年核算与始日不计入边界（`evaluateConcealedIllnessAnnulmentExact`）。 |
| 《民法典》第 1079、1082 条 · `DivorceLitigation` | 分居 2 年→`730`、1 年→`365`；分娩 1 年→`365`、终止妊娠 6 个月→`180` | 精确公历核算并全称证明第 1082 条 6 个月禁诉期恒严格大于 `180` 日（`hasFullTwoYearSeparationExact`、`hasFullOneYearPostDenialSeparationExact`、`isHusbandDivorceFilingBarredExact`、`art1082_six_months_bar_strictly_exceeds_180`）。 |

**适用边界**　具体个案的实体要件、合理期限和历年放假通知需由外部核定。`.rolloverToNextWorkday` 在需要查询的日期缺少日历覆盖或通知冲突时返回未定。按自然日、月或年计时，`.noRollover` 无须节假日数据。按工作日计数仍需日历。
