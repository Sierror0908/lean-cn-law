import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国民用航空法》第二部分公用内核辅助原语

- 官方法源：《中华人民共和国民用航空法》（2025年12月27日修订，2026年7月1日起施行，`cn_05_024`）。
- 模块职责：为本专题目录 `CnLaw.Semantics.Economic.CivilAviation` 下各章实质语义模块提供
  纯逻辑、纯整数算术与精确公历辅助原语及全称双充要引理。本文件不声明独立 `@[legal_model]` 规则、
  不声明 `@[legal_edition_family]`（与全法其余分片及既有模块保持严格零碰撞）。
-/

namespace CnLaw.Semantics.Economic.CivilAviation.Part2Common

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.TimePeriod

/-- 无节假日顺延的纯公历工作日基线，用于法条未区分工作日与自然日时的精确公历届满日核验。 -/
@[legal_auxiliary "用于纯公历到期日核验的无节假日日历基线"]
def calendarOnlySchedule : DaySchedule := fun _ => .workday

/-- 两个有效 `Ymd` 之间的小于等于比较（基于严格保序的公历序数 `toOrdinal`）。 -/
@[legal_auxiliary "公历日期有效性校验与序数先后比较"]
def ymdLe? (a b : Ymd) : Option Bool :=
  if a.valid && b.valid then some (decide (a.toOrdinal ≤ b.toOrdinal)) else none

/-- 两个有效 `Ymd` 之间的严格小于比较（基于严格保序的公历序数 `toOrdinal`）。 -/
@[legal_auxiliary "公历日期有效性校验与序数严格先后比较"]
def ymdLt? (a b : Ymd) : Option Bool :=
  if a.valid && b.valid then some (decide (a.toOrdinal < b.toOrdinal)) else none

/-- 精确公历期间届满日计算包装（直接调用 `CnLaw.TimePeriod.computePeriodEnd`）。 -/
@[legal_auxiliary "调用 TimePeriod.computePeriodEnd 计算精确公历期间届满日"]
def exactPeriodEnd (startDate : Ymd) (spec : PeriodSpec)
    (rule : StartRule := .excludeStartDay)
    (policy : HolidayPolicy := .noRollover)
    (sched : DaySchedule := calendarOnlySchedule) : TimeOutcome Ymd :=
  computePeriodEnd startDate spec rule policy sched

/-- 精确公历期间内行为合规判定：若日期无效或行为日早于起算日则返回 `.undetermined`（不将日期倒置静默折算为超期或合规），
否则当且仅当行为日不超过精确公历届满日时成立。 -/
@[legal_auxiliary "按精确公历届满日判定行为日期是否在法定期间内（三态失败关闭）"]
def withinCalendarPeriod (startDate actionDate : Ymd) (spec : PeriodSpec)
    (rule : StartRule := .excludeStartDay)
    (policy : HolidayPolicy := .noRollover)
    (sched : DaySchedule := calendarOnlySchedule) : FactStatus :=
  match exactPeriodEnd startDate spec rule policy sched with
  | .determined endDay =>
    match ymdLe? startDate actionDate, ymdLe? actionDate endDay with
    | some true, some ok => FactStatus.ofBool ok
    | _, _ => .undetermined
  | .unknown _ => .undetermined

/-- 精确公历期间已届满（行为日严格晚于精确公历届满日）判定。 -/
@[legal_auxiliary "按精确公历届满日判定行为日期是否已超过法定期间（三态失败关闭）"]
def afterCalendarPeriod (startDate actionDate : Ymd) (spec : PeriodSpec)
    (rule : StartRule := .excludeStartDay)
    (policy : HolidayPolicy := .noRollover)
    (sched : DaySchedule := calendarOnlySchedule) : FactStatus :=
  match exactPeriodEnd startDate spec rule policy sched with
  | .determined endDay =>
    match ymdLe? startDate actionDate, ymdLt? endDay actionDate with
    | some true, some passed => FactStatus.ofBool passed
    | _, _ => .undetermined
  | .unknown _ => .undetermined

/-- 查询日期是否不早于指定有效公历阈值日（任一日期无效则返回 `.undetermined`）。 -/
@[legal_auxiliary "基于精确公历序数判断查询日期是否已达指定施行日（三态失败关闭）"]
def onOrAfterDate (thresholdDate queryDate : Ymd) : FactStatus :=
  match ymdLe? thresholdDate queryDate with
  | some ok => FactStatus.ofBool ok
  | none => .undetermined

/-- 强 Kleene 析取列表折叠（空列表为 `.negated`）。 -/
@[legal_auxiliary "三态列表强 Kleene 析取折叠"]
def anyStatus (xs : List FactStatus) : FactStatus :=
  xs.foldr FactStatus.or .negated

/-- 自然数闭上界比较（`none` 保留 `.undetermined`）。 -/
@[legal_auxiliary "自然数可缺省闭上界比较（≤ cap）"]
def withinLimit (cap : Nat) : Option Nat → FactStatus
  | none => .undetermined
  | some n => FactStatus.ofBool (decide (n ≤ cap))

/-- 自然数闭下界比较（`none` 保留 `.undetermined`）。 -/
@[legal_auxiliary "自然数可缺省闭下界比较（≥ floor）"]
def atLeast (floor : Nat) : Option Nat → FactStatus
  | none => .undetermined
  | some n => FactStatus.ofBool (decide (floor ≤ n))

/-- 自然数严格大于比较（`none` 保留 `.undetermined`）。 -/
@[legal_auxiliary "自然数可缺省严格下界比较（> floor）"]
def strictlyOver (floor : Nat) : Option Nat → FactStatus
  | none => .undetermined
  | some n => FactStatus.ofBool (decide (floor < n))

/-- 自然数严格小于比较（`none` 保留 `.undetermined`）。 -/
@[legal_auxiliary "自然数可缺省严格上界比较（< cap）"]
def strictlyBelow (cap : Nat) : Option Nat → FactStatus
  | none => .undetermined
  | some n => FactStatus.ofBool (decide (n < cap))

/-- 自然数闭区间比较（`lo ≤ n ≤ hi`，`none` 保留 `.undetermined`）。 -/
@[legal_auxiliary "自然数可缺省闭区间比较（lo ≤ n ≤ hi）"]
def inClosedRange (lo hi : Nat) : Option Nat → FactStatus
  | none => .undetermined
  | some n => FactStatus.ofBool (decide (lo ≤ n ∧ n ≤ hi))

/-- 两个可缺省自然数的小于等于比较（任一为 `none` 保留 `.undetermined`）。 -/
@[legal_auxiliary "两个可缺省自然数的小于等于比较（三态失败关闭）"]
def optLe (x y : Option Nat) : FactStatus :=
  match x, y with
  | some a, some b => FactStatus.ofBool (decide (a ≤ b))
  | _, _ => .undetermined

/-- 按次数线性倍增的闭区间比较（要求次数 ≥ 1 且 `units * lo ≤ actual ≤ units * hi`，任一为 `none` 保留 `.undetermined`）。 -/
@[legal_auxiliary "按飞行次线性倍增的整数分罚款闭区间比较（三态失败关闭）"]
def inScaledClosedRange (loPerUnit hiPerUnit : Nat) (units actual : Option Nat) : FactStatus :=
  match units, actual with
  | some k, some n => FactStatus.ofBool (decide (1 ≤ k ∧ k * loPerUnit ≤ n ∧ n ≤ k * hiPerUnit))
  | _, _ => .undetermined

@[simp, legal_auxiliary "LegalModel.literal 的 expected 投影化简引理"]
theorem literal_expected {α : Type} (source : SourceText) (conclusion scopeNote : String) (expected : α)
    (methods : List CnLaw.Interpretation.Method)
    (supporting : List (CnLaw.Interpretation.InterpretiveSupport SourceText))
    (assumptions externalFacts : List String) :
    (CnLaw.LegalModel.literal source conclusion scopeNote expected methods supporting assumptions externalFacts).expected = expected := rfl

@[legal_auxiliary "强 Kleene 合取否定充要引理"]
theorem and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "强 Kleene 析取成立充要引理"]
theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "强 Kleene 否定成立充要引理"]
theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "强 Kleene 否定之否定充要引理"]
theorem not_eq_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "Bool 转三态成立充要引理"]
theorem ofBool_eq_established_iff (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

@[legal_auxiliary "Bool 转三态否定充要引理"]
theorem ofBool_eq_negated_iff (b : Bool) :
    FactStatus.ofBool b = .negated ↔ b = false := by
  cases b <;> decide

@[legal_auxiliary "三态合取列表否定充要引理"]
theorem all_eq_negated_iff : ∀ (xs : List FactStatus),
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated
  | [] => by simp [FactStatus.all]
  | x :: xs => by
    simp only [FactStatus.all, and_eq_negated_iff, List.mem_cons, exists_eq_or_imp]
    rw [all_eq_negated_iff xs]

@[legal_auxiliary "三态析取列表成立充要引理"]
theorem anyStatus_eq_established_iff : ∀ (xs : List FactStatus),
    anyStatus xs = .established ↔ ∃ x ∈ xs, x = .established
  | [] => by simp [anyStatus]
  | x :: xs => by
    simp only [anyStatus, List.foldr_cons, or_eq_established_iff, List.mem_cons, exists_eq_or_imp]
    exact or_congr Iff.rfl (anyStatus_eq_established_iff xs)

@[legal_auxiliary "三态析取列表否定充要引理"]
theorem anyStatus_eq_negated_iff : ∀ (xs : List FactStatus),
    anyStatus xs = .negated ↔ ∀ x ∈ xs, x = .negated
  | [] => by simp [anyStatus]
  | x :: xs => by
    simp only [anyStatus, List.foldr_cons, FactStatus.or_eq_negated_iff, List.mem_cons, forall_eq_or_imp]
    exact and_congr Iff.rfl (anyStatus_eq_negated_iff xs)

@[legal_auxiliary "闭上界成立充要引理"]
theorem withinLimit_eq_established_iff (cap : Nat) (x : Option Nat) :
    withinLimit cap x = .established ↔ ∃ n, x = some n ∧ n ≤ cap := by
  cases x with
  | none => simp [withinLimit]
  | some n =>
    by_cases h : n ≤ cap <;> simp [withinLimit, FactStatus.ofBool, h]

@[legal_auxiliary "闭上界否定充要引理"]
theorem withinLimit_eq_negated_iff (cap : Nat) (x : Option Nat) :
    withinLimit cap x = .negated ↔ ∃ n, x = some n ∧ cap < n := by
  cases x with
  | none => simp [withinLimit]
  | some n =>
    by_cases h : n ≤ cap
    · have h' : ¬ cap < n := Nat.not_lt.mpr h
      simp [withinLimit, FactStatus.ofBool, h, h']
    · have h' : cap < n := Nat.lt_of_not_le h
      simp [withinLimit, FactStatus.ofBool, h, h']

@[legal_auxiliary "闭下界成立充要引理"]
theorem atLeast_eq_established_iff (floor : Nat) (x : Option Nat) :
    atLeast floor x = .established ↔ ∃ n, x = some n ∧ floor ≤ n := by
  cases x with
  | none => simp [atLeast]
  | some n =>
    by_cases h : floor ≤ n <;> simp [atLeast, FactStatus.ofBool, h]

@[legal_auxiliary "闭下界否定充要引理"]
theorem atLeast_eq_negated_iff (floor : Nat) (x : Option Nat) :
    atLeast floor x = .negated ↔ ∃ n, x = some n ∧ n < floor := by
  cases x with
  | none => simp [atLeast]
  | some n =>
    by_cases h : floor ≤ n
    · have h' : ¬ n < floor := Nat.not_lt.mpr h
      simp [atLeast, FactStatus.ofBool, h, h']
    · have h' : n < floor := Nat.lt_of_not_le h
      simp [atLeast, FactStatus.ofBool, h, h']

@[legal_auxiliary "严格大于成立充要引理"]
theorem strictlyOver_eq_established_iff (floor : Nat) (x : Option Nat) :
    strictlyOver floor x = .established ↔ ∃ n, x = some n ∧ floor < n := by
  cases x with
  | none => simp [strictlyOver]
  | some n =>
    by_cases h : floor < n <;> simp [strictlyOver, FactStatus.ofBool, h]

@[legal_auxiliary "严格大于否定充要引理"]
theorem strictlyOver_eq_negated_iff (floor : Nat) (x : Option Nat) :
    strictlyOver floor x = .negated ↔ ∃ n, x = some n ∧ n ≤ floor := by
  cases x with
  | none => simp [strictlyOver]
  | some n =>
    by_cases h : floor < n
    · have h' : ¬ n ≤ floor := Nat.not_le.mpr h
      simp [strictlyOver, FactStatus.ofBool, h, h']
    · have h' : n ≤ floor := Nat.le_of_not_lt h
      simp [strictlyOver, FactStatus.ofBool, h, h']

@[legal_auxiliary "严格小于成立充要引理"]
theorem strictlyBelow_eq_established_iff (cap : Nat) (x : Option Nat) :
    strictlyBelow cap x = .established ↔ ∃ n, x = some n ∧ n < cap := by
  cases x with
  | none => simp [strictlyBelow]
  | some n =>
    by_cases h : n < cap <;> simp [strictlyBelow, FactStatus.ofBool, h]

@[legal_auxiliary "严格小于否定充要引理"]
theorem strictlyBelow_eq_negated_iff (cap : Nat) (x : Option Nat) :
    strictlyBelow cap x = .negated ↔ ∃ n, x = some n ∧ cap ≤ n := by
  cases x with
  | none => simp [strictlyBelow]
  | some n =>
    by_cases h : n < cap
    · have h' : ¬ cap ≤ n := Nat.not_le.mpr h
      simp [strictlyBelow, FactStatus.ofBool, h, h']
    · have h' : cap ≤ n := Nat.le_of_not_lt h
      simp [strictlyBelow, FactStatus.ofBool, h, h']

@[legal_auxiliary "闭区间成立充要引理"]
theorem inClosedRange_eq_established_iff (lo hi : Nat) (x : Option Nat) :
    inClosedRange lo hi x = .established ↔ ∃ n, x = some n ∧ lo ≤ n ∧ n ≤ hi := by
  cases x with
  | none => simp [inClosedRange]
  | some n =>
    by_cases h : lo ≤ n ∧ n ≤ hi <;> simp [inClosedRange, FactStatus.ofBool, h]

@[legal_auxiliary "闭区间否定充要引理"]
theorem inClosedRange_eq_negated_iff (lo hi : Nat) (x : Option Nat) :
    inClosedRange lo hi x = .negated ↔ ∃ n, x = some n ∧ (n < lo ∨ hi < n) := by
  cases x with
  | none => simp [inClosedRange]
  | some n =>
    by_cases h1 : lo ≤ n
    · by_cases h2 : n ≤ hi
      · have hn1 : ¬ n < lo := Nat.not_lt.mpr h1
        have hn2 : ¬ hi < n := Nat.not_lt.mpr h2
        simp [inClosedRange, FactStatus.ofBool, h1, h2, hn1, hn2]
      · have hg2 : hi < n := Nat.lt_of_not_le h2
        simp [inClosedRange, FactStatus.ofBool, h1, h2, hg2]
    · have hl1 : n < lo := Nat.lt_of_not_le h1
      simp [inClosedRange, FactStatus.ofBool, h1, hl1]

@[legal_auxiliary "可缺省自然数两数比较成立充要引理"]
theorem optLe_eq_established_iff (x y : Option Nat) :
    optLe x y = .established ↔ ∃ a b, x = some a ∧ y = some b ∧ a ≤ b := by
  cases x with
  | none => simp [optLe]
  | some a =>
    cases y with
    | none => simp [optLe]
    | some b =>
      by_cases h : a ≤ b <;> simp [optLe, FactStatus.ofBool, h]

@[legal_auxiliary "可缺省自然数两数比较否定充要引理"]
theorem optLe_eq_negated_iff (x y : Option Nat) :
    optLe x y = .negated ↔ ∃ a b, x = some a ∧ y = some b ∧ b < a := by
  cases x with
  | none => simp [optLe]
  | some a =>
    cases y with
    | none => simp [optLe]
    | some b =>
      by_cases h : a ≤ b
      · have h' : ¬ b < a := Nat.not_lt.mpr h
        simp [optLe, FactStatus.ofBool, h, h']
      · have h' : b < a := Nat.lt_of_not_le h
        simp [optLe, FactStatus.ofBool, h, h']

@[legal_auxiliary "按次数倍增闭区间成立充要引理"]
theorem inScaledClosedRange_eq_established_iff (lo hi : Nat) (units actual : Option Nat) :
    inScaledClosedRange lo hi units actual = .established ↔
      ∃ k n, units = some k ∧ actual = some n ∧ 1 ≤ k ∧ k * lo ≤ n ∧ n ≤ k * hi := by
  cases units with
  | none => simp [inScaledClosedRange]
  | some k =>
    cases actual with
    | none => simp [inScaledClosedRange]
    | some n =>
      by_cases h : 1 ≤ k ∧ k * lo ≤ n ∧ n ≤ k * hi <;>
        simp [inScaledClosedRange, FactStatus.ofBool, h]

@[legal_auxiliary "按次数倍增闭区间否定充要引理"]
theorem inScaledClosedRange_eq_negated_iff (lo hi : Nat) (units actual : Option Nat) :
    inScaledClosedRange lo hi units actual = .negated ↔
      ∃ k n, units = some k ∧ actual = some n ∧ (k = 0 ∨ n < k * lo ∨ k * hi < n) := by
  cases units with
  | none => simp [inScaledClosedRange]
  | some k =>
    cases actual with
    | none => simp [inScaledClosedRange]
    | some n =>
      by_cases h1 : 1 ≤ k
      · have hk0 : k ≠ 0 := by omega
        by_cases h2 : k * lo ≤ n
        · by_cases h3 : n ≤ k * hi
          · have hn2 : ¬ n < k * lo := Nat.not_lt.mpr h2
            have hn3 : ¬ k * hi < n := Nat.not_lt.mpr h3
            simp [inScaledClosedRange, FactStatus.ofBool, h1, h2, h3, hk0, hn2, hn3]
          · have hg3 : k * hi < n := Nat.lt_of_not_le h3
            simp [inScaledClosedRange, FactStatus.ofBool, h1, h2, h3, hk0, hg3]
        · have hl2 : n < k * lo := Nat.lt_of_not_le h2
          simp [inScaledClosedRange, FactStatus.ofBool, h1, h2, hk0, hl2]
      · have hk0 : k = 0 := by omega
        simp [inScaledClosedRange, FactStatus.ofBool, hk0]

@[legal_auxiliary "施行日不早于阈值日成立充要引理"]
theorem onOrAfterDate_eq_established_iff (thresholdDate queryDate : Ymd) :
    onOrAfterDate thresholdDate queryDate = .established ↔
      thresholdDate.valid = true ∧ queryDate.valid = true ∧
      thresholdDate.toOrdinal ≤ queryDate.toOrdinal := by
  unfold onOrAfterDate ymdLe?
  by_cases ht : thresholdDate.valid = true <;>
  by_cases hq : queryDate.valid = true
  · by_cases hle : thresholdDate.toOrdinal ≤ queryDate.toOrdinal <;>
      simp [ht, hq, hle, FactStatus.ofBool]
  · simp [ht, hq]
  · simp [ht, hq]
  · simp [ht, hq]

@[legal_auxiliary "施行日不早于阈值日否定充要引理"]
theorem onOrAfterDate_eq_negated_iff (thresholdDate queryDate : Ymd) :
    onOrAfterDate thresholdDate queryDate = .negated ↔
      thresholdDate.valid = true ∧ queryDate.valid = true ∧
      queryDate.toOrdinal < thresholdDate.toOrdinal := by
  unfold onOrAfterDate ymdLe?
  by_cases ht : thresholdDate.valid = true <;>
  by_cases hq : queryDate.valid = true
  · by_cases hle : thresholdDate.toOrdinal ≤ queryDate.toOrdinal
    · have h' : ¬ queryDate.toOrdinal < thresholdDate.toOrdinal := Nat.not_lt.mpr hle
      simp [ht, hq, hle, h', FactStatus.ofBool]
    · have h' : queryDate.toOrdinal < thresholdDate.toOrdinal := Nat.lt_of_not_le hle
      simp [ht, hq, hle, h', FactStatus.ofBool]
  · simp [ht, hq]
  · simp [ht, hq]
  · simp [ht, hq]

@[legal_auxiliary "精确公历期间内成立充要引理"]
theorem withinCalendarPeriod_eq_established_iff
    (startDate actionDate : Ymd) (spec : PeriodSpec)
    (rule : StartRule) (policy : HolidayPolicy) (sched : DaySchedule) :
    withinCalendarPeriod startDate actionDate spec rule policy sched = .established ↔
      ∃ endDay,
        exactPeriodEnd startDate spec rule policy sched = .determined endDay ∧
        startDate.valid = true ∧ actionDate.valid = true ∧ endDay.valid = true ∧
        startDate.toOrdinal ≤ actionDate.toOrdinal ∧
        actionDate.toOrdinal ≤ endDay.toOrdinal := by
  unfold withinCalendarPeriod ymdLe?
  cases hEnd : exactPeriodEnd startDate spec rule policy sched with
  | unknown _ => simp
  | determined endDay =>
    by_cases hs : startDate.valid = true <;>
    by_cases ha : actionDate.valid = true <;>
    by_cases he : endDay.valid = true
    · by_cases h1 : startDate.toOrdinal ≤ actionDate.toOrdinal <;>
      by_cases h2 : actionDate.toOrdinal ≤ endDay.toOrdinal <;>
      simp [hs, ha, he, h1, h2, FactStatus.ofBool]
    · simp [hs, ha, he]
    · simp [hs, ha, he]
    · simp [hs, ha, he]
    · simp [hs, ha, he]
    · simp [hs, ha, he]
    · simp [hs, ha, he]
    · simp [hs, ha, he]

@[legal_auxiliary "精确公历期间内否定充要引理"]
theorem withinCalendarPeriod_eq_negated_iff
    (startDate actionDate : Ymd) (spec : PeriodSpec)
    (rule : StartRule) (policy : HolidayPolicy) (sched : DaySchedule) :
    withinCalendarPeriod startDate actionDate spec rule policy sched = .negated ↔
      ∃ endDay,
        exactPeriodEnd startDate spec rule policy sched = .determined endDay ∧
        startDate.valid = true ∧ actionDate.valid = true ∧ endDay.valid = true ∧
        startDate.toOrdinal ≤ actionDate.toOrdinal ∧
        endDay.toOrdinal < actionDate.toOrdinal := by
  unfold withinCalendarPeriod ymdLe?
  cases hEnd : exactPeriodEnd startDate spec rule policy sched with
  | unknown _ => simp
  | determined endDay =>
    by_cases hs : startDate.valid = true <;>
    by_cases ha : actionDate.valid = true <;>
    by_cases he : endDay.valid = true
    · by_cases h1 : startDate.toOrdinal ≤ actionDate.toOrdinal
      · by_cases h2 : actionDate.toOrdinal ≤ endDay.toOrdinal
        · have h2' : ¬ endDay.toOrdinal < actionDate.toOrdinal := Nat.not_lt.mpr h2
          simp [hs, ha, he, h1, h2, h2', FactStatus.ofBool]
        · have h2' : endDay.toOrdinal < actionDate.toOrdinal := Nat.lt_of_not_le h2
          simp [hs, ha, he, h1, h2, h2', FactStatus.ofBool]
      · simp [hs, ha, he, h1]
    · simp [hs, ha, he]
    · simp [hs, ha, he]
    · simp [hs, ha, he]
    · simp [hs, ha, he]
    · simp [hs, ha, he]
    · simp [hs, ha, he]
    · simp [hs, ha, he]

@[legal_auxiliary "精确公历期间已届满成立充要引理"]
theorem afterCalendarPeriod_eq_established_iff
    (startDate actionDate : Ymd) (spec : PeriodSpec)
    (rule : StartRule) (policy : HolidayPolicy) (sched : DaySchedule) :
    afterCalendarPeriod startDate actionDate spec rule policy sched = .established ↔
      ∃ endDay,
        exactPeriodEnd startDate spec rule policy sched = .determined endDay ∧
        startDate.valid = true ∧ actionDate.valid = true ∧ endDay.valid = true ∧
        startDate.toOrdinal ≤ actionDate.toOrdinal ∧
        endDay.toOrdinal < actionDate.toOrdinal := by
  unfold afterCalendarPeriod ymdLe? ymdLt?
  cases hEnd : exactPeriodEnd startDate spec rule policy sched with
  | unknown _ => simp
  | determined endDay =>
    by_cases hs : startDate.valid = true <;>
    by_cases ha : actionDate.valid = true <;>
    by_cases he : endDay.valid = true
    · by_cases h1 : startDate.toOrdinal ≤ actionDate.toOrdinal <;>
      by_cases h2 : endDay.toOrdinal < actionDate.toOrdinal <;>
      simp [hs, ha, he, h1, h2, FactStatus.ofBool]
    · simp [hs, ha, he]
    · simp [hs, ha, he]
    · simp [hs, ha, he]
    · simp [hs, ha, he]
    · simp [hs, ha, he]
    · simp [hs, ha, he]
    · simp [hs, ha, he]

@[legal_auxiliary "精确公历期间已届满否定充要引理"]
theorem afterCalendarPeriod_eq_negated_iff
    (startDate actionDate : Ymd) (spec : PeriodSpec)
    (rule : StartRule) (policy : HolidayPolicy) (sched : DaySchedule) :
    afterCalendarPeriod startDate actionDate spec rule policy sched = .negated ↔
      ∃ endDay,
        exactPeriodEnd startDate spec rule policy sched = .determined endDay ∧
        startDate.valid = true ∧ actionDate.valid = true ∧ endDay.valid = true ∧
        startDate.toOrdinal ≤ actionDate.toOrdinal ∧
        actionDate.toOrdinal ≤ endDay.toOrdinal := by
  unfold afterCalendarPeriod ymdLe? ymdLt?
  cases hEnd : exactPeriodEnd startDate spec rule policy sched with
  | unknown _ => simp
  | determined endDay =>
    by_cases hs : startDate.valid = true <;>
    by_cases ha : actionDate.valid = true <;>
    by_cases he : endDay.valid = true
    · by_cases h1 : startDate.toOrdinal ≤ actionDate.toOrdinal
      · by_cases h2 : endDay.toOrdinal < actionDate.toOrdinal
        · have h2' : ¬ actionDate.toOrdinal ≤ endDay.toOrdinal := Nat.not_le.mpr h2
          simp [hs, ha, he, h1, h2, h2', FactStatus.ofBool]
        · have h2' : actionDate.toOrdinal ≤ endDay.toOrdinal := Nat.le_of_not_lt h2
          simp [hs, ha, he, h1, h2, h2', FactStatus.ofBool]
      · simp [hs, ha, he, h1]
    · simp [hs, ha, he]
    · simp [hs, ha, he]
    · simp [hs, ha, he]
    · simp [hs, ha, he]
    · simp [hs, ha, he]
    · simp [hs, ha, he]
    · simp [hs, ha, he]

end CnLaw.Semantics.Economic.CivilAviation.Part2Common
