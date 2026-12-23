import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国民事诉讼法》（2023 年修正）第二部分专题共用纯技术辅助模块

本文件存放《中华人民共和国民事诉讼法》（`cn_09_003`，2023-09-01 第十四届全国人大常委会第五次会议修正，
2024-01-01 施行）第 156 条至第 306 条各章节实质建模模块共用的纯数学阈值、三值强克林逻辑引理与精确公历
`CnLaw.Kernel.TimePeriod` 期限辅助工具。所有声明均显式标记 `@[legal_auxiliary]`，不包含任何无绑定的独立法律判断。
-/

namespace CnLaw.Semantics.Procedural.CivilProcedurePart2

open CnLaw CnLaw.Organization CnLaw.TimePeriod

/-- 将可选自然数与下界阈值 `bound ≤ n` 转为三态 `FactStatus`，`none` 保持 `.undetermined`。 -/
@[legal_auxiliary "可选自然数下界阈值三态比较辅助函数，避免将未查明数值静默塌缩为否定"]
def geNatStatus (v : Option Nat) (bound : Nat) : FactStatus :=
  match v with
  | none => .undetermined
  | some n => FactStatus.ofBool (decide (bound ≤ n))

/-- 将可选自然数与严格下界阈值 `bound < n` 转为三态 `FactStatus`，`none` 保持 `.undetermined`。 -/
@[legal_auxiliary "可选自然数严格下界阈值三态比较辅助函数，避免将未查明数值静默塌缩为否定"]
def gtNatStatus (v : Option Nat) (bound : Nat) : FactStatus :=
  match v with
  | none => .undetermined
  | some n => FactStatus.ofBool (decide (bound < n))

/-- 将可选自然数与上界阈值 `n ≤ bound` 转为三态 `FactStatus`，`none` 保持 `.undetermined`。 -/
@[legal_auxiliary "可选自然数上界阈值三态比较辅助函数，避免将未查明数值静默塌缩为否定"]
def leNatStatus (v : Option Nat) (bound : Nat) : FactStatus :=
  match v with
  | none => .undetermined
  | some n => FactStatus.ofBool (decide (n ≤ bound))

/-- 将可选自然数与严格上界阈值 `n < bound` 转为三态 `FactStatus`，`none` 保持 `.undetermined`。 -/
@[legal_auxiliary "可选自然数严格上界阈值三态比较辅助函数，避免将未查明数值静默塌缩为否定"]
def ltNatStatus (v : Option Nat) (bound : Nat) : FactStatus :=
  match v with
  | none => .undetermined
  | some n => FactStatus.ofBool (decide (n < bound))

/-- 精确公历加日后检验行为日是否在截止日（含）以内，日期无效或倒序保持 `.undetermined`。 -/
@[legal_auxiliary "公历加日截止日以内判定辅助函数，底层调用 CnLaw.Kernel.TimePeriod.Ymd.addDays?"]
def withinCalendarDays (startDate actionDate : Ymd) (days : Nat) : FactStatus :=
  if !startDate.valid || !actionDate.valid || actionDate.lt startDate then
    .undetermined
  else
    match startDate.addDays? days with
    | none => .undetermined
    | some cutoff => FactStatus.ofBool (actionDate.le cutoff)

/-- 精确公历加日并衔接《民事诉讼法》第 85 条第 2、3 款（起算日不计、末日遇法定休假日顺延至休假日后首个工作日）
检验行为日是否在依法调整后的截止日（含）以内；日期无效、倒序、节假日表未覆盖或存在日程冲突时保持 `.undetermined`。 -/
@[legal_auxiliary "公历加日并衔接法定休假日末日顺延的截止日以内判定辅助函数，底层调用 CnLaw.TimePeriod.computePeriodEnd"]
def withinCalendarDaysWithHolidayRollover (startDate actionDate : Ymd) (days : Nat)
    (schedule : DaySchedule) : FactStatus :=
  if !startDate.valid || !actionDate.valid || actionDate.lt startDate then
    .undetermined
  else
    match computePeriodEnd startDate (.days days) .excludeStartDay .rolloverToNextWorkday schedule with
    | .unknown _ => .undetermined
    | .determined cutoff => FactStatus.ofBool (actionDate.le cutoff)

/-- 精确公历加日后检验核查日是否已满指定日数（达满日当日或之后），日期无效或倒序保持 `.undetermined`。 -/
@[legal_auxiliary "公历加日满期判定辅助函数，底层调用 CnLaw.Kernel.TimePeriod.Ymd.addDays?"]
def reachedCalendarDays (startDate checkDate : Ymd) (days : Nat) : FactStatus :=
  if !startDate.valid || !checkDate.valid || checkDate.lt startDate then
    .undetermined
  else
    match startDate.addDays? days with
    | none => .undetermined
    | some cutoff => FactStatus.ofBool (cutoff.le checkDate)

/-- 精确公历加月后检验行为日是否在截止日（含）以内，日期无效或倒序保持 `.undetermined`。 -/
@[legal_auxiliary "公历加月截止日以内判定辅助函数，底层调用 CnLaw.Kernel.TimePeriod.Ymd.addMonthsClamped?"]
def withinCalendarMonths (startDate actionDate : Ymd) (months : Nat) : FactStatus :=
  if !startDate.valid || !actionDate.valid || actionDate.lt startDate then
    .undetermined
  else
    match startDate.addMonthsClamped? months with
    | none => .undetermined
    | some cutoff => FactStatus.ofBool (actionDate.le cutoff)

/-- 精确公历加月后检验核查日是否已满指定公历月（达满月当日或之后），日期无效或倒序保持 `.undetermined`。 -/
@[legal_auxiliary "公历加月满期判定辅助函数，底层调用 CnLaw.Kernel.TimePeriod.Ymd.addMonthsClamped?"]
def reachedCalendarMonths (startDate checkDate : Ymd) (months : Nat) : FactStatus :=
  if !startDate.valid || !checkDate.valid || checkDate.lt startDate then
    .undetermined
  else
    match startDate.addMonthsClamped? months with
    | none => .undetermined
    | some cutoff => FactStatus.ofBool (cutoff.le checkDate)

/-- 精确公历加月后检验核查日是否已严格超过指定公历月（严格晚于满月截止日），日期无效或倒序保持 `.undetermined`。 -/
@[legal_auxiliary "公历加月严格逾期判定辅助函数，底层调用 CnLaw.Kernel.TimePeriod.Ymd.addMonthsClamped?"]
def exceededCalendarMonths (startDate checkDate : Ymd) (months : Nat) : FactStatus :=
  if !startDate.valid || !checkDate.valid || checkDate.lt startDate then
    .undetermined
  else
    match startDate.addMonthsClamped? months with
    | none => .undetermined
    | some cutoff => FactStatus.ofBool (cutoff.lt checkDate)

/-- 精确公历加年后检验行为日是否在截止日（含）以内，日期无效或倒序保持 `.undetermined`。 -/
@[legal_auxiliary "公历加年截止日以内判定辅助函数，底层调用 CnLaw.Kernel.TimePeriod.Ymd.addYearsClamped?"]
def withinCalendarYears (startDate actionDate : Ymd) (years : Nat) : FactStatus :=
  if !startDate.valid || !actionDate.valid || actionDate.lt startDate then
    .undetermined
  else
    match startDate.addYearsClamped? years with
    | none => .undetermined
    | some cutoff => FactStatus.ofBool (actionDate.le cutoff)

/-- 精确公历加年后检验核查日是否已满指定公历年（达满年当日或之后），日期无效或倒序保持 `.undetermined`。 -/
@[legal_auxiliary "公历加年满期判定辅助函数，底层调用 CnLaw.Kernel.TimePeriod.Ymd.addYearsClamped?"]
def reachedCalendarYears (startDate checkDate : Ymd) (years : Nat) : FactStatus :=
  if !startDate.valid || !checkDate.valid || checkDate.lt startDate then
    .undetermined
  else
    match startDate.addYearsClamped? years with
    | none => .undetermined
    | some cutoff => FactStatus.ofBool (cutoff.le checkDate)

/-- 检验行为日是否严格早于目标基准日（如选举日前），任一日期无效保持 `.undetermined`。 -/
@[legal_auxiliary "公历严格早于基准日判定辅助函数，任一日期无效保持 undetermined"]
def strictlyBeforeDate (actionDate targetDate : Ymd) : FactStatus :=
  if !actionDate.valid || !targetDate.valid then
    .undetermined
  else
    FactStatus.ofBool (actionDate.lt targetDate)

/-- 检验某笔历史资产变动日期是否落入通知日前指定公历月数（如前 12 个月即前一年）至通知日（含）的回溯窗口内。 -/
@[legal_auxiliary "公历回溯窗口判定辅助函数，底层调用 CnLaw.Kernel.TimePeriod.Ymd.subMonthsClamped?"]
def inPriorCalendarMonthsWindow (noticeDate eventDate : Ymd) (months : Nat) : FactStatus :=
  if !noticeDate.valid || !eventDate.valid then
    .undetermined
  else
    match noticeDate.subMonthsClamped? months with
    | none => .undetermined
    | some windowStart => FactStatus.ofBool (windowStart.le eventDate && eventDate.le noticeDate)

/-! ## 三值强克林逻辑（Strong Kleene）基础消去与双充要引理 -/

@[legal_auxiliary "三值强克林逻辑恒等引理：negated 与任意值析取等于该值"]
theorem fs_negated_or (a : FactStatus) : FactStatus.or .negated a = a := by
  cases a <;> rfl

@[legal_auxiliary "三值强克林逻辑恒等引理：任意值与 negated 析取等于该值"]
theorem fs_or_negated (a : FactStatus) : FactStatus.or a .negated = a := by
  cases a <;> rfl

@[legal_auxiliary "三值强克林逻辑恒等引理：established 与任意值析取等于 established"]
theorem fs_established_or (a : FactStatus) : FactStatus.or .established a = .established := by
  cases a <;> rfl

@[legal_auxiliary "三值强克林逻辑恒等引理：任意值与 established 析取等于 established"]
theorem fs_or_established (a : FactStatus) : FactStatus.or a .established = .established := by
  cases a <;> rfl

@[legal_auxiliary "三值强克林逻辑恒等引理：negated 与任意值合取等于 negated"]
theorem fs_negated_and (a : FactStatus) : FactStatus.and .negated a = .negated := by
  cases a <;> rfl

@[legal_auxiliary "三值强克林逻辑恒等引理：任意值与 negated 合取等于 negated"]
theorem fs_and_negated (a : FactStatus) : FactStatus.and a .negated = .negated := by
  cases a <;> rfl

@[legal_auxiliary "三值强克林逻辑恒等引理：established 与任意值合取等于该值"]
theorem fs_established_and (a : FactStatus) : FactStatus.and .established a = a := by
  cases a <;> rfl

@[legal_auxiliary "三值强克林逻辑恒等引理：任意值与 established 合取等于该值"]
theorem fs_and_established (a : FactStatus) : FactStatus.and a .established = a := by
  cases a <;> rfl

@[legal_auxiliary "三值强克林逻辑消去引理：否定成立当且仅当原值为 negated"]
theorem fs_not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值强克林逻辑消去引理：否定为 negated 当且仅当原值为 established"]
theorem fs_not_eq_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "三值强克林逻辑消去引理：合取否定当且仅当任一项否定"]
theorem fs_and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值强克林逻辑消去引理：析取成立当且仅当任一项成立"]
theorem fs_or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值强克林逻辑消去引理：all 空列表永不为 negated"]
theorem fs_all_nil_eq_negated_iff :
    FactStatus.all [] = .negated ↔ False := by
  decide

@[legal_auxiliary "三值强克林逻辑消去引理：all 非空列表为 negated 当且仅当首项或尾表为 negated"]
theorem fs_all_cons_eq_negated_iff (x : FactStatus) (xs : List FactStatus) :
    FactStatus.all (x :: xs) = .negated ↔ x = .negated ∨ FactStatus.all xs = .negated := by
  simp [FactStatus.all, fs_and_eq_negated_iff]

@[legal_auxiliary "三值强克林逻辑列表析取辅助函数，空列表返回 negated"]
def fsAny : List FactStatus → FactStatus
  | [] => .negated
  | x :: xs => x.or (fsAny xs)

@[legal_auxiliary "三值强克林逻辑消去引理：all 列表为 negated 当且仅当存在成员为 negated"]
theorem fs_all_eq_negated_iff (xs : List FactStatus) :
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated := by
  induction xs with
  | nil => simp [FactStatus.all]
  | cons hd tl ih =>
    simp only [FactStatus.all, fs_and_eq_negated_iff, ih, List.mem_cons]
    constructor
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · exact ⟨.negated, Or.inl rfl, rfl⟩
      · exact ⟨.negated, Or.inr hx, rfl⟩
    · rintro ⟨x, rfl | hx, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨.negated, hx, rfl⟩

@[legal_auxiliary "三值强克林逻辑消去引理：fsAny 空列表永不为 established"]
theorem fs_any_nil_eq_established_iff :
    fsAny [] = .established ↔ False := by
  decide

@[legal_auxiliary "三值强克林逻辑消去引理：fsAny 非空列表为 established 当且仅当首项或尾表为 established"]
theorem fs_any_cons_eq_established_iff (x : FactStatus) (xs : List FactStatus) :
    fsAny (x :: xs) = .established ↔ x = .established ∨ fsAny xs = .established := by
  simp [fsAny, fs_or_eq_established_iff]

@[legal_auxiliary "三值强克林逻辑消去引理：fsAny 列表为 established 当且仅当存在成员为 established"]
theorem fs_any_eq_established_iff (xs : List FactStatus) :
    fsAny xs = .established ↔ ∃ x ∈ xs, x = .established := by
  induction xs with
  | nil => simp [fsAny]
  | cons hd tl ih =>
    simp only [fsAny, fs_or_eq_established_iff, ih, List.mem_cons]
    constructor
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · exact ⟨.established, Or.inl rfl, rfl⟩
      · exact ⟨.established, Or.inr hx, rfl⟩
    · rintro ⟨x, rfl | hx, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨.established, hx, rfl⟩

@[legal_auxiliary "三值强克林逻辑消去引理：fsAny 空列表恒为 negated"]
theorem fs_any_nil_eq_negated_iff :
    fsAny [] = .negated ↔ True := by
  decide

@[legal_auxiliary "三值强克林逻辑消去引理：fsAny 非空列表为 negated 当且仅当首项与尾表均为 negated"]
theorem fs_any_cons_eq_negated_iff (x : FactStatus) (xs : List FactStatus) :
    fsAny (x :: xs) = .negated ↔ x = .negated ∧ fsAny xs = .negated := by
  simp [fsAny, FactStatus.or_eq_negated_iff]

@[legal_auxiliary "三值强克林逻辑消去引理：fsAny 列表为 negated 当且仅当全体成员均为 negated"]
theorem fs_any_eq_negated_iff (xs : List FactStatus) :
    fsAny xs = .negated ↔ ∀ x ∈ xs, x = .negated := by
  induction xs with
  | nil => simp [fsAny]
  | cons hd tl ih =>
    simp [fsAny, FactStatus.or_eq_negated_iff, ih]

@[legal_auxiliary "三值强克林逻辑消去引理：ofBool 成立当且仅当布尔值为 true"]
theorem fs_ofBool_eq_established_iff (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

@[legal_auxiliary "三值强克林逻辑消去引理：ofBool 否定当且仅当布尔值为 false"]
theorem fs_ofBool_eq_negated_iff (b : Bool) :
    FactStatus.ofBool b = .negated ↔ b = false := by
  cases b <;> decide

/-! ## 数值阈值与公历期限辅助函数的完整三态刻画引理 -/

@[legal_auxiliary "三值阈值辅助引理：geNatStatus 完整三态刻画"]
theorem geNatStatus_spec (v : Option Nat) (bound : Nat) :
    (geNatStatus v bound = .established ↔ ∃ n, v = some n ∧ bound ≤ n) ∧
    (geNatStatus v bound = .negated ↔ ∃ n, v = some n ∧ n < bound) ∧
    (geNatStatus v bound = .undetermined ↔ v = none) := by
  cases v with
  | none => simp [geNatStatus]
  | some n =>
    simp only [geNatStatus, fs_ofBool_eq_established_iff, fs_ofBool_eq_negated_iff,
      decide_eq_true_eq, decide_eq_false_iff_not, Option.some.injEq, exists_eq_left']
    refine ⟨trivial, by omega, by cases h : decide (bound ≤ n) <;> simp [FactStatus.ofBool]⟩

@[legal_auxiliary "三值阈值辅助引理：gtNatStatus 完整三态刻画"]
theorem gtNatStatus_spec (v : Option Nat) (bound : Nat) :
    (gtNatStatus v bound = .established ↔ ∃ n, v = some n ∧ bound < n) ∧
    (gtNatStatus v bound = .negated ↔ ∃ n, v = some n ∧ n ≤ bound) ∧
    (gtNatStatus v bound = .undetermined ↔ v = none) := by
  cases v with
  | none => simp [gtNatStatus]
  | some n =>
    simp only [gtNatStatus, fs_ofBool_eq_established_iff, fs_ofBool_eq_negated_iff,
      decide_eq_true_eq, decide_eq_false_iff_not, Option.some.injEq, exists_eq_left']
    refine ⟨trivial, by omega, by cases h : decide (bound < n) <;> simp [FactStatus.ofBool]⟩

@[legal_auxiliary "三值阈值辅助引理：leNatStatus 完整三态刻画"]
theorem leNatStatus_spec (v : Option Nat) (bound : Nat) :
    (leNatStatus v bound = .established ↔ ∃ n, v = some n ∧ n ≤ bound) ∧
    (leNatStatus v bound = .negated ↔ ∃ n, v = some n ∧ bound < n) ∧
    (leNatStatus v bound = .undetermined ↔ v = none) := by
  cases v with
  | none => simp [leNatStatus]
  | some n =>
    simp only [leNatStatus, fs_ofBool_eq_established_iff, fs_ofBool_eq_negated_iff,
      decide_eq_true_eq, decide_eq_false_iff_not, Option.some.injEq, exists_eq_left']
    refine ⟨trivial, by omega, by cases h : decide (n ≤ bound) <;> simp [FactStatus.ofBool]⟩

@[legal_auxiliary "三值阈值辅助引理：ltNatStatus 完整三态刻画"]
theorem ltNatStatus_spec (v : Option Nat) (bound : Nat) :
    (ltNatStatus v bound = .established ↔ ∃ n, v = some n ∧ n < bound) ∧
    (ltNatStatus v bound = .negated ↔ ∃ n, v = some n ∧ bound ≤ n) ∧
    (ltNatStatus v bound = .undetermined ↔ v = none) := by
  cases v with
  | none => simp [ltNatStatus]
  | some n =>
    simp only [ltNatStatus, fs_ofBool_eq_established_iff, fs_ofBool_eq_negated_iff,
      decide_eq_true_eq, decide_eq_false_iff_not, Option.some.injEq, exists_eq_left']
    refine ⟨trivial, by omega, by cases h : decide (n < bound) <;> simp [FactStatus.ofBool]⟩

@[legal_auxiliary "三值公历日内辅助引理：withinCalendarDays 完整三态刻画"]
theorem withinCalendarDays_spec (s a : Ymd) (d : Nat) :
    (withinCalendarDays s a d = .established ↔
      s.valid = true ∧ a.valid = true ∧ a.lt s = false ∧
      ∃ c, s.addDays? d = some c ∧ a.le c = true) ∧
    (withinCalendarDays s a d = .negated ↔
      s.valid = true ∧ a.valid = true ∧ a.lt s = false ∧
      ∃ c, s.addDays? d = some c ∧ a.le c = false) := by
  unfold withinCalendarDays
  by_cases hs : s.valid = true
  · by_cases ha : a.valid = true
    · by_cases hlt : a.lt s = false
      · simp only [hs, ha, hlt, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
          true_and]
        cases hadd : s.addDays? d with
        | none => simp
        | some c =>
          simp only [fs_ofBool_eq_established_iff, fs_ofBool_eq_negated_iff,
            Option.some.injEq, exists_eq_left']
          exact ⟨trivial, trivial⟩
      · have hlt' : a.lt s = true := by cases h : a.lt s <;> simp_all
        simp [hs, ha, hlt']
    · have ha' : a.valid = false := by cases h : a.valid <;> simp_all
      simp [hs, ha']
  · have hs' : s.valid = false := by cases h : s.valid <;> simp_all
    simp [hs']

@[legal_auxiliary "三值公历日内含法定休假日顺延辅助引理：withinCalendarDaysWithHolidayRollover 完整三态刻画"]
theorem withinCalendarDaysWithHolidayRollover_spec (s a : Ymd) (d : Nat) (sched : DaySchedule) :
    (withinCalendarDaysWithHolidayRollover s a d sched = .established ↔
      s.valid = true ∧ a.valid = true ∧ a.lt s = false ∧
      ∃ c, computePeriodEnd s (.days d) .excludeStartDay .rolloverToNextWorkday sched = .determined c ∧
        a.le c = true) ∧
    (withinCalendarDaysWithHolidayRollover s a d sched = .negated ↔
      s.valid = true ∧ a.valid = true ∧ a.lt s = false ∧
      ∃ c, computePeriodEnd s (.days d) .excludeStartDay .rolloverToNextWorkday sched = .determined c ∧
        a.le c = false) := by
  unfold withinCalendarDaysWithHolidayRollover
  by_cases hs : s.valid = true
  · by_cases ha : a.valid = true
    · by_cases hlt : a.lt s = false
      · simp only [hs, ha, hlt, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
          true_and]
        cases hper : computePeriodEnd s (.days d) .excludeStartDay .rolloverToNextWorkday sched with
        | unknown _ => simp
        | determined c =>
          simp only [fs_ofBool_eq_established_iff, fs_ofBool_eq_negated_iff,
            TimeOutcome.determined.injEq, exists_eq_left']
          exact ⟨trivial, trivial⟩
      · have hlt' : a.lt s = true := by cases h : a.lt s <;> simp_all
        simp [hs, ha, hlt']
    · have ha' : a.valid = false := by cases h : a.valid <;> simp_all
      simp [hs, ha']
  · have hs' : s.valid = false := by cases h : s.valid <;> simp_all
    simp [hs']

@[legal_auxiliary "三值公历满日辅助引理：reachedCalendarDays 完整三态刻画"]
theorem reachedCalendarDays_spec (s a : Ymd) (d : Nat) :
    (reachedCalendarDays s a d = .established ↔
      s.valid = true ∧ a.valid = true ∧ a.lt s = false ∧
      ∃ c, s.addDays? d = some c ∧ c.le a = true) ∧
    (reachedCalendarDays s a d = .negated ↔
      s.valid = true ∧ a.valid = true ∧ a.lt s = false ∧
      ∃ c, s.addDays? d = some c ∧ c.le a = false) := by
  unfold reachedCalendarDays
  by_cases hs : s.valid = true
  · by_cases ha : a.valid = true
    · by_cases hlt : a.lt s = false
      · simp only [hs, ha, hlt, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
          true_and]
        cases hadd : s.addDays? d with
        | none => simp
        | some c =>
          simp only [fs_ofBool_eq_established_iff, fs_ofBool_eq_negated_iff,
            Option.some.injEq, exists_eq_left']
          exact ⟨trivial, trivial⟩
      · have hlt' : a.lt s = true := by cases h : a.lt s <;> simp_all
        simp [hs, ha, hlt']
    · have ha' : a.valid = false := by cases h : a.valid <;> simp_all
      simp [hs, ha']
  · have hs' : s.valid = false := by cases h : s.valid <;> simp_all
    simp [hs']

@[legal_auxiliary "三值公历月内辅助引理：withinCalendarMonths 完整三态刻画"]
theorem withinCalendarMonths_spec (s a : Ymd) (m : Nat) :
    (withinCalendarMonths s a m = .established ↔
      s.valid = true ∧ a.valid = true ∧ a.lt s = false ∧
      ∃ c, s.addMonthsClamped? m = some c ∧ a.le c = true) ∧
    (withinCalendarMonths s a m = .negated ↔
      s.valid = true ∧ a.valid = true ∧ a.lt s = false ∧
      ∃ c, s.addMonthsClamped? m = some c ∧ a.le c = false) := by
  unfold withinCalendarMonths
  by_cases hs : s.valid = true
  · by_cases ha : a.valid = true
    · by_cases hlt : a.lt s = false
      · simp only [hs, ha, hlt, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
          true_and]
        cases hadd : s.addMonthsClamped? m with
        | none => simp
        | some c =>
          simp only [fs_ofBool_eq_established_iff, fs_ofBool_eq_negated_iff,
            Option.some.injEq, exists_eq_left']
          exact ⟨trivial, trivial⟩
      · have hlt' : a.lt s = true := by cases h : a.lt s <;> simp_all
        simp [hs, ha, hlt']
    · have ha' : a.valid = false := by cases h : a.valid <;> simp_all
      simp [hs, ha']
  · have hs' : s.valid = false := by cases h : s.valid <;> simp_all
    simp [hs']

@[legal_auxiliary "三值公历满月辅助引理：reachedCalendarMonths 完整三态刻画"]
theorem reachedCalendarMonths_spec (s a : Ymd) (m : Nat) :
    (reachedCalendarMonths s a m = .established ↔
      s.valid = true ∧ a.valid = true ∧ a.lt s = false ∧
      ∃ c, s.addMonthsClamped? m = some c ∧ c.le a = true) ∧
    (reachedCalendarMonths s a m = .negated ↔
      s.valid = true ∧ a.valid = true ∧ a.lt s = false ∧
      ∃ c, s.addMonthsClamped? m = some c ∧ c.le a = false) := by
  unfold reachedCalendarMonths
  by_cases hs : s.valid = true
  · by_cases ha : a.valid = true
    · by_cases hlt : a.lt s = false
      · simp only [hs, ha, hlt, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
          true_and]
        cases hadd : s.addMonthsClamped? m with
        | none => simp
        | some c =>
          simp only [fs_ofBool_eq_established_iff, fs_ofBool_eq_negated_iff,
            Option.some.injEq, exists_eq_left']
          exact ⟨trivial, trivial⟩
      · have hlt' : a.lt s = true := by cases h : a.lt s <;> simp_all
        simp [hs, ha, hlt']
    · have ha' : a.valid = false := by cases h : a.valid <;> simp_all
      simp [hs, ha']
  · have hs' : s.valid = false := by cases h : s.valid <;> simp_all
    simp [hs']

@[legal_auxiliary "三值公历严格超月辅助引理：exceededCalendarMonths 完整三态刻画"]
theorem exceededCalendarMonths_spec (s a : Ymd) (m : Nat) :
    (exceededCalendarMonths s a m = .established ↔
      s.valid = true ∧ a.valid = true ∧ a.lt s = false ∧
      ∃ c, s.addMonthsClamped? m = some c ∧ c.lt a = true) ∧
    (exceededCalendarMonths s a m = .negated ↔
      s.valid = true ∧ a.valid = true ∧ a.lt s = false ∧
      ∃ c, s.addMonthsClamped? m = some c ∧ c.lt a = false) := by
  unfold exceededCalendarMonths
  by_cases hs : s.valid = true
  · by_cases ha : a.valid = true
    · by_cases hlt : a.lt s = false
      · simp only [hs, ha, hlt, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
          true_and]
        cases hadd : s.addMonthsClamped? m with
        | none => simp
        | some c =>
          simp only [fs_ofBool_eq_established_iff, fs_ofBool_eq_negated_iff,
            Option.some.injEq, exists_eq_left']
          exact ⟨trivial, trivial⟩
      · have hlt' : a.lt s = true := by cases h : a.lt s <;> simp_all
        simp [hs, ha, hlt']
    · have ha' : a.valid = false := by cases h : a.valid <;> simp_all
      simp [hs, ha']
  · have hs' : s.valid = false := by cases h : s.valid <;> simp_all
    simp [hs']

@[legal_auxiliary "三值公历年内辅助引理：withinCalendarYears 完整三态刻画"]
theorem withinCalendarYears_spec (s a : Ymd) (y : Nat) :
    (withinCalendarYears s a y = .established ↔
      s.valid = true ∧ a.valid = true ∧ a.lt s = false ∧
      ∃ c, s.addYearsClamped? y = some c ∧ a.le c = true) ∧
    (withinCalendarYears s a y = .negated ↔
      s.valid = true ∧ a.valid = true ∧ a.lt s = false ∧
      ∃ c, s.addYearsClamped? y = some c ∧ a.le c = false) := by
  unfold withinCalendarYears
  by_cases hs : s.valid = true
  · by_cases ha : a.valid = true
    · by_cases hlt : a.lt s = false
      · simp only [hs, ha, hlt, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
          true_and]
        cases hadd : s.addYearsClamped? y with
        | none => simp
        | some c =>
          simp only [fs_ofBool_eq_established_iff, fs_ofBool_eq_negated_iff,
            Option.some.injEq, exists_eq_left']
          exact ⟨trivial, trivial⟩
      · have hlt' : a.lt s = true := by cases h : a.lt s <;> simp_all
        simp [hs, ha, hlt']
    · have ha' : a.valid = false := by cases h : a.valid <;> simp_all
      simp [hs, ha']
  · have hs' : s.valid = false := by cases h : s.valid <;> simp_all
    simp [hs']

@[legal_auxiliary "三值公历满年辅助引理：reachedCalendarYears 完整三态刻画"]
theorem reachedCalendarYears_spec (s a : Ymd) (y : Nat) :
    (reachedCalendarYears s a y = .established ↔
      s.valid = true ∧ a.valid = true ∧ a.lt s = false ∧
      ∃ c, s.addYearsClamped? y = some c ∧ c.le a = true) ∧
    (reachedCalendarYears s a y = .negated ↔
      s.valid = true ∧ a.valid = true ∧ a.lt s = false ∧
      ∃ c, s.addYearsClamped? y = some c ∧ c.le a = false) := by
  unfold reachedCalendarYears
  by_cases hs : s.valid = true
  · by_cases ha : a.valid = true
    · by_cases hlt : a.lt s = false
      · simp only [hs, ha, hlt, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
          true_and]
        cases hadd : s.addYearsClamped? y with
        | none => simp
        | some c =>
          simp only [fs_ofBool_eq_established_iff, fs_ofBool_eq_negated_iff,
            Option.some.injEq, exists_eq_left']
          exact ⟨trivial, trivial⟩
      · have hlt' : a.lt s = true := by cases h : a.lt s <;> simp_all
        simp [hs, ha, hlt']
    · have ha' : a.valid = false := by cases h : a.valid <;> simp_all
      simp [hs, ha']
  · have hs' : s.valid = false := by cases h : s.valid <;> simp_all
    simp [hs']

@[legal_auxiliary "三值严格早于基准日辅助引理：strictlyBeforeDate 完整三态刻画"]
theorem strictlyBeforeDate_spec (a t : Ymd) :
    (strictlyBeforeDate a t = .established ↔
      a.valid = true ∧ t.valid = true ∧ a.lt t = true) ∧
    (strictlyBeforeDate a t = .negated ↔
      a.valid = true ∧ t.valid = true ∧ a.lt t = false) := by
  unfold strictlyBeforeDate
  by_cases ha : a.valid = true
  · by_cases ht : t.valid = true
    · simp [ha, ht, fs_ofBool_eq_established_iff, fs_ofBool_eq_negated_iff]
    · have ht' : t.valid = false := by cases h : t.valid <;> simp_all
      simp [ha, ht']
  · have ha' : a.valid = false := by cases h : a.valid <;> simp_all
    simp [ha']

@[legal_auxiliary "三值公历回溯窗口辅助引理：inPriorCalendarMonthsWindow 完整三态刻画"]
theorem inPriorCalendarMonthsWindow_spec (n e : Ymd) (m : Nat) :
    (inPriorCalendarMonthsWindow n e m = .established ↔
      n.valid = true ∧ e.valid = true ∧
      ∃ w, n.subMonthsClamped? m = some w ∧ w.le e = true ∧ e.le n = true) ∧
    (inPriorCalendarMonthsWindow n e m = .negated ↔
      n.valid = true ∧ e.valid = true ∧
      ∃ w, n.subMonthsClamped? m = some w ∧ (w.le e = false ∨ e.le n = false)) := by
  unfold inPriorCalendarMonthsWindow
  by_cases hn : n.valid = true
  · by_cases he : e.valid = true
    · simp only [hn, he, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, true_and]
      cases hsub : n.subMonthsClamped? m with
      | none => simp
      | some w =>
        simp only [fs_ofBool_eq_established_iff, fs_ofBool_eq_negated_iff,
          Bool.and_eq_true, Bool.and_eq_false_iff, Option.some.injEq, exists_eq_left']
        exact ⟨trivial, trivial⟩
    · have he' : e.valid = false := by cases h : e.valid <;> simp_all
      simp [hn, he']
  · have hn' : n.valid = false := by cases h : n.valid <;> simp_all
    simp [hn']

end CnLaw.Semantics.Procedural.CivilProcedurePart2
