import CnLaw.Kernel.Edition
import CnLaw.Kernel.LawSource
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 公司法（总则、登记与公司治理）共用辅助原语

本模块仅提供《中华人民共和国公司法》（2023 年 12 月 29 日修订，2024 年 7 月 1 日施行，
`cn_03_007`）第一编至第五章第四节各专题模块共用的纯技术辅助定义与三值逻辑/公历计算引理，
不承载独立实体法律规则，不声明全局 `Edition.Family`（以 `LawSource.SourceText.inEdition`
精确绑定版别，保持与同法其他并行专题模块完全零冲突）。
-/

namespace CnLaw.Semantics.CivilCommercial.CompanyLawGeneralAndGovernance
open CnLaw CnLaw.Organization CnLaw.TimePeriod

/-! ## 三值逻辑（强 Kleene）组合子与双向充要引理 -/

/-- 强 Kleene 蕴涵：`a → b` 等价于 `(¬ a) ∨ b`，严格保持 `.undetermined` 不塌缩。 -/
@[legal_auxiliary "纯强 Kleene 三值蕴涵逻辑算子"]
def fsImplies (a b : FactStatus) : FactStatus :=
  a.not.or b

/-- 三值列表析取：任一项为 `.established` 则为 `.established`，全部为 `.negated` 则为 `.negated`。 -/
@[legal_auxiliary "纯强 Kleene 列表析取算子"]
def fsAny : List FactStatus → FactStatus
  | [] => .negated
  | x :: xs => x.or (fsAny xs)

@[legal_auxiliary "纯强 Kleene 合取成立充要引理"]
theorem fs_and_est (a b : FactStatus) :
    a.and b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "纯强 Kleene 合取否定充要引理"]
theorem fs_and_neg (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "纯强 Kleene 析取成立充要引理"]
theorem fs_or_est (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "纯强 Kleene 析取否定充要引理"]
theorem fs_or_neg (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "纯强 Kleene 否定成立充要引理"]
theorem fs_not_est (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "纯强 Kleene 否定否定充要引理"]
theorem fs_not_neg (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "纯强 Kleene 蕴涵成立充要引理"]
theorem fs_implies_est (a b : FactStatus) :
    fsImplies a b = .established ↔ a = .negated ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "纯强 Kleene 蕴涵否定充要引理"]
theorem fs_implies_neg (a b : FactStatus) :
    fsImplies a b = .negated ↔ a = .established ∧ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "布尔转三值成立充要引理"]
theorem fs_ofBool_est (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

@[legal_auxiliary "布尔转三值否定充要引理"]
theorem fs_ofBool_neg (b : Bool) :
    FactStatus.ofBool b = .negated ↔ b = false := by
  cases b <;> decide

@[legal_auxiliary "纯强 Kleene 列表合取成立充要引理"]
theorem fs_all_est : ∀ (xs : List FactStatus),
    FactStatus.all xs = .established ↔ ∀ x ∈ xs, x = .established :=
  FactStatus.all_eq_established_iff

@[legal_auxiliary "纯强 Kleene 列表合取否定充要引理"]
theorem fs_all_neg : ∀ (xs : List FactStatus),
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated
  | [] => by simp [FactStatus.all]
  | x :: xs => by
    simp only [FactStatus.all, fs_and_neg, List.mem_cons, exists_eq_or_imp]
    rw [fs_all_neg xs]

@[legal_auxiliary "纯强 Kleene 列表析取成立充要引理"]
theorem fs_any_est : ∀ (xs : List FactStatus),
    fsAny xs = .established ↔ ∃ x ∈ xs, x = .established
  | [] => by simp [fsAny]
  | x :: xs => by
    simp only [fsAny, fs_or_est, List.mem_cons, exists_eq_or_imp]
    rw [fs_any_est xs]

@[legal_auxiliary "纯强 Kleene 列表析取否定充要引理"]
theorem fs_any_neg : ∀ (xs : List FactStatus),
    fsAny xs = .negated ↔ ∀ x ∈ xs, x = .negated
  | [] => by simp [fsAny]
  | x :: xs => by
    simp only [fsAny, fs_or_neg, List.mem_cons, forall_eq_or_imp]
    rw [fs_any_neg xs]

/-! ## 精确公历日期与期限辅助函数（基于 `CnLaw.TimePeriod.Ymd`） -/

/-- 计算两个合法有序公历日期的精确日距；任一日期非法或倒序返回 `none`（失败关闭）。 -/
@[legal_auxiliary "纯公历序数差计算，失败关闭"]
def calendarDaysBetween? (startDate endDate : Ymd) : Option Nat :=
  if startDate.valid && endDate.valid && decide (startDate.toOrdinal ≤ endDate.toOrdinal) then
    some (endDate.toOrdinal - startDate.toOrdinal)
  else
    none

/-- 判断行为日期是否落在起算日起 `limitDays` 日内（按 `strict = false` 含端点 `≤` 或 `strict = true` 严格 `<`）。
注：本函数仅计算未经法定休假日顺延的纯公历日差辅助值，不单独代表法定期间届满与否。 -/
@[legal_auxiliary "纯公历日数期限判断，失败关闭"]
def withinCalendarDays (startDate actionDate : Ymd) (limitDays : Nat) (strict : Bool := false) : Option Bool :=
  (calendarDaysBetween? startDate actionDate).map fun d =>
    if strict then decide (d < limitDays) else decide (d ≤ limitDays)

/-- 按《民法典》第 201、203 条与《民事诉讼法》第 85 条核验法定期间届满（起算日排除 + 法定休假日顺延 + 日历缺证失败关闭）：
1. 核验前置事件日 `priorEventDate`、起算日 `startDate` 与行为日 `actionDate` 均有效，且满足有序时序
   `priorEventDate ≤ startDate ≤ actionDate`（杜绝先收后发或起诉早于收件等时序倒错），不满足时返回 `.undetermined`；
2. 调用 `computePeriodEnd startDate spec .excludeStartDay .rolloverToNextWorkday sched` 计算顺延后法定届满日；
   若法定休假日历缺失（`.missingHolidayData`）或冲突（`.scheduleConflict`）则失败关闭返回 `.undetermined`；
3. 届满日确定时，`actionDate ≤ due` 返回 `.established`，`due < actionDate` 返回 `.negated`。 -/
@[legal_auxiliary "精确公历法定期间届满三值核验（前置时序校验+起算日排除+休假日顺延+日历缺证失败关闭）"]
def withinStatutoryPeriodWithHolidayRollover
    (priorEventDate startDate actionDate : Ymd)
    (spec : PeriodSpec) (sched : DaySchedule) : FactStatus :=
  if !priorEventDate.valid || !startDate.valid || !actionDate.valid then
    .undetermined
  else if !priorEventDate.le startDate || !startDate.le actionDate then
    .undetermined
  else
    match computePeriodEnd startDate spec .excludeStartDay .rolloverToNextWorkday sched with
    | .determined due =>
      if actionDate.le due then .established else .negated
    | .unknown _ => .undetermined

/-- 判断提前通知日期与会议日期之间是否满足提前 `minDays` 日要求（`strict = false` 为 `≥`，`strict = true` 为 `>`）。 -/
@[legal_auxiliary "纯公历提前通知日距判断，失败关闭"]
def meetsAdvanceNoticeDays (noticeDate meetingDate : Ymd) (minDays : Nat) (strict : Bool := false) : Option Bool :=
  (calendarDaysBetween? noticeDate meetingDate).map fun d =>
    if strict then decide (minDays < d) else decide (minDays ≤ d)

/-- 按《民法典》起算次日起算对应日（月末截断）判断行为日期是否未超 `months` 个自然月。 -/
@[legal_auxiliary "纯公历自然月期限判断（Ymd.addMonthsClamped?），失败关闭"]
def withinCalendarMonths (startDate actionDate : Ymd) (months : Nat) : Option Bool :=
  if startDate.valid && actionDate.valid && startDate.le actionDate then
    (startDate.addMonthsClamped? months).map fun deadline => actionDate.le deadline
  else
    none

/-- 按起算次日起算对应日（闰日截断）判断行为日期是否未超 `years` 个自然年。 -/
@[legal_auxiliary "纯公历自然年期限判断（Ymd.addYearsClamped?），失败关闭"]
def withinCalendarYears (startDate actionDate : Ymd) (years : Nat) : Option Bool :=
  if startDate.valid && actionDate.valid && startDate.le actionDate then
    (startDate.addYearsClamped? years).map fun deadline => actionDate.le deadline
  else
    none

/-- 按含起算当日口径（`Ymd.addYearsInclusive?`）判断行为日期是否未超 `years` 个自然年（`years ≥ 1`）。 -/
@[legal_auxiliary "纯公历含起算当日自然年期限判断，失败关闭"]
def withinCalendarYearsInclusive (startDate actionDate : Ymd) (years : Nat) : Option Bool :=
  if startDate.valid && actionDate.valid && startDate.le actionDate then
    (startDate.addYearsInclusive? years).map fun deadline => actionDate.le deadline
  else
    none

@[legal_auxiliary "提前通知含端点与严格早于两口径精确分歧当且仅当日距恰好等于阈值"]
theorem meetsAdvanceNoticeDays_exact_disagreement_iff
    (noticeDate meetingDate : Ymd) (minDays : Nat)
    (hv1 : noticeDate.valid = true) (hv2 : meetingDate.valid = true)
    (hord : noticeDate.toOrdinal ≤ meetingDate.toOrdinal) :
    meetsAdvanceNoticeDays noticeDate meetingDate minDays false ≠
      meetsAdvanceNoticeDays noticeDate meetingDate minDays true ↔
      meetingDate.toOrdinal - noticeDate.toOrdinal = minDays := by
  simp only [meetsAdvanceNoticeDays, calendarDaysBetween?, hv1, hv2, hord, decide_true,
    Bool.and_self, ↓reduceIte, Option.map_some, ne_eq, Option.some.injEq, Bool.false_eq_true]
  constructor
  · intro h
    by_cases hle : minDays ≤ meetingDate.toOrdinal - noticeDate.toOrdinal
    · by_cases hlt : minDays < meetingDate.toOrdinal - noticeDate.toOrdinal
      · exfalso; exact h (by simp [hle, hlt])
      · omega
    · have hlt : ¬ (minDays < meetingDate.toOrdinal - noticeDate.toOrdinal) := by omega
      exfalso; exact h (by simp [hle, hlt])
  · intro heq
    rw [heq]
    simp [Nat.lt_irrefl]

end CnLaw.Semantics.CivilCommercial.CompanyLawGeneralAndGovernance
