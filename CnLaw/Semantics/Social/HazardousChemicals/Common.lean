import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.Interpretation

/-!
# 《中华人民共和国危险化学品安全法》（未覆盖条款分批专题）共用辅助内核

本文件仅提供《中华人民共和国危险化学品安全法》（2025 年 12 月 27 日通过，自 2026 年 5 月 1 日起施行，
全国目录 `cn_06_030`）未覆盖且无在途冲突条款（共 122 条）的共用纯数学、三值逻辑、精确整数分金额区间、
精确公历期间辅助工具（各专题模块直接内联构造 `SourceText.mk`，不定义自定义语法宏），不单独主张任何法条覆盖，
亦不重复注册独立版别家族，以确保与既有专题（第 48、71、100 条）及在途专题（第 120、124 条）完全互斥、零冲突并存。
-/

namespace CnLaw.Semantics.Social.HazardousChemicals.Common

open CnLaw CnLaw.LawSource CnLaw.Organization CnLaw.TimePeriod

/-- 可缺失自然数与闭上界比较：`none` 保留 `.undetermined`，`some n` 判定 `n ≤ cap`。 -/
@[legal_auxiliary "通用可缺失自然数闭上界比较，不指定具体法律单位或期限"]
def withinLimit (cap : Nat) : Option Nat → FactStatus
  | none => .undetermined
  | some n => FactStatus.ofBool (decide (n ≤ cap))

/-- 可缺失自然数与闭下界比较：`none` 保留 `.undetermined`，`some n` 判定 `minVal ≤ n`。 -/
@[legal_auxiliary "通用可缺失自然数闭下界比较，不指定具体法律单位或门槛"]
def atLeastLimit (minVal : Nat) : Option Nat → FactStatus
  | none => .undetermined
  | some n => FactStatus.ofBool (decide (minVal ≤ n))

/-- 可缺失自然数闭区间 `[lo, hi]` 比较：`none` 保留 `.undetermined`。 -/
@[legal_auxiliary "通用可缺失自然数闭区间比较，不指定具体法律范围或金额币种"]
def inRangeLimit (lo hi : Nat) : Option Nat → FactStatus
  | none => .undetermined
  | some n => FactStatus.ofBool (decide (lo ≤ n ∧ n ≤ hi))

/-- 可缺失自然数严格小于比较：`none` 保留 `.undetermined`，`some n` 判定 `n < bound`。 -/
@[legal_auxiliary "通用可缺失自然数严格上界比较"]
def strictlyBelow (bound : Nat) : Option Nat → FactStatus
  | none => .undetermined
  | some n => FactStatus.ofBool (decide (n < bound))

/-- 可缺失数值对比较 `a ≤ b`：`none` 保留 `.undetermined`。 -/
@[legal_auxiliary "通用可缺失同口径自然数对不超过比较"]
def pairLe : Option (Nat × Nat) → FactStatus
  | none => .undetermined
  | some (a, b) => FactStatus.ofBool (decide (a ≤ b))

/-- 可缺失数值对比较 `b ≤ a`（达到或超过阈值）：`none` 保留 `.undetermined`。 -/
@[legal_auxiliary "通用可缺失同口径自然数对达标比较"]
def pairGe : Option (Nat × Nat) → FactStatus
  | none => .undetermined
  | some (a, b) => FactStatus.ofBool (decide (b ≤ a))

/-- 列表强克莱尼析取（空表为 `.negated`）。 -/
@[legal_auxiliary "通用三值列表强克莱尼析取运算"]
def anyOf (xs : List FactStatus) : FactStatus :=
  xs.foldr FactStatus.or .negated

/-- 列表强克莱尼合取（空表为 `.established`）。 -/
@[legal_auxiliary "通用三值列表强克莱尼合取运算"]
def allOf (xs : List FactStatus) : FactStatus :=
  xs.foldr FactStatus.and .established

/-- 三值合取成立的充要条件。 -/
@[legal_auxiliary "三值强克莱尼合取成立充要引理"]
theorem and_est_iff (a b : FactStatus) :
    a.and b = .established ↔ a = .established ∧ b = .established :=
  FactStatus.and_eq_established_iff a b

/-- 三值合取否定的充要条件。 -/
@[legal_auxiliary "三值强克莱尼合取否定充要引理"]
theorem and_neg_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

/-- 三值析取成立的充要条件。 -/
@[legal_auxiliary "三值强克莱尼析取成立充要引理"]
theorem or_est_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 三值析取否定的充要条件。 -/
@[legal_auxiliary "三值强克莱尼析取否定充要引理"]
theorem or_neg_iff (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated :=
  FactStatus.or_eq_negated_iff a b

/-- 三值否定成立的充要条件。 -/
@[legal_auxiliary "三值强克莱尼否定成立充要引理"]
theorem not_est_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-- 三值否定为否定的充要条件。 -/
@[legal_auxiliary "三值强克莱尼否定为否定充要引理"]
theorem not_neg_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

/-- 布尔转三值成立充要引理。 -/
@[legal_auxiliary "布尔转三值成立充要引理"]
theorem ofBool_est_iff (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

/-- 布尔转三值否定充要引理。 -/
@[legal_auxiliary "布尔转三值否定充要引理"]
theorem ofBool_neg_iff (b : Bool) :
    FactStatus.ofBool b = .negated ↔ b = false := by
  cases b <;> decide

/-- 闭上界比较在全输入域上成立的充要条件。 -/
@[legal_auxiliary "可缺失自然数闭上界比较成立充要引理"]
theorem withinLimit_est_iff (cap : Nat) (x : Option Nat) :
    withinLimit cap x = .established ↔ ∃ n, x = some n ∧ n ≤ cap := by
  cases x with
  | none => simp [withinLimit]
  | some n =>
    by_cases h : n ≤ cap <;> simp [withinLimit, FactStatus.ofBool, h]

/-- 闭上界比较在全输入域上否定的充要条件。 -/
@[legal_auxiliary "可缺失自然数闭上界比较否定充要引理"]
theorem withinLimit_neg_iff (cap : Nat) (x : Option Nat) :
    withinLimit cap x = .negated ↔ ∃ n, x = some n ∧ cap < n := by
  cases x with
  | none => simp [withinLimit]
  | some n =>
    by_cases h : n ≤ cap
    · have hn : ¬ cap < n := Nat.not_lt.mpr h
      simp [withinLimit, FactStatus.ofBool, h, hn]
    · have hn : cap < n := Nat.lt_of_not_ge h
      simp [withinLimit, FactStatus.ofBool, h, hn]

/-- 闭下界比较在全输入域上成立的充要条件。 -/
@[legal_auxiliary "可缺失自然数闭下界比较成立充要引理"]
theorem atLeastLimit_est_iff (minVal : Nat) (x : Option Nat) :
    atLeastLimit minVal x = .established ↔ ∃ n, x = some n ∧ minVal ≤ n := by
  cases x with
  | none => simp [atLeastLimit]
  | some n =>
    by_cases h : minVal ≤ n <;> simp [atLeastLimit, FactStatus.ofBool, h]

/-- 闭下界比较在全输入域上否定的充要条件。 -/
@[legal_auxiliary "可缺失自然数闭下界比较否定充要引理"]
theorem atLeastLimit_neg_iff (minVal : Nat) (x : Option Nat) :
    atLeastLimit minVal x = .negated ↔ ∃ n, x = some n ∧ n < minVal := by
  cases x with
  | none => simp [atLeastLimit]
  | some n =>
    by_cases h : minVal ≤ n
    · have hn : ¬ n < minVal := Nat.not_lt.mpr h
      simp [atLeastLimit, FactStatus.ofBool, h, hn]
    · have hn : n < minVal := Nat.lt_of_not_ge h
      simp [atLeastLimit, FactStatus.ofBool, h, hn]

/-- 闭区间比较在全输入域上成立的充要条件。 -/
@[legal_auxiliary "可缺失自然数闭区间比较成立充要引理"]
theorem inRangeLimit_est_iff (lo hi : Nat) (x : Option Nat) :
    inRangeLimit lo hi x = .established ↔ ∃ n, x = some n ∧ lo ≤ n ∧ n ≤ hi := by
  cases x with
  | none => simp [inRangeLimit]
  | some n =>
    by_cases h1 : lo ≤ n <;> by_cases h2 : n ≤ hi <;>
      simp [inRangeLimit, FactStatus.ofBool, h1, h2]

/-- 闭区间比较在全输入域上否定的充要条件。 -/
@[legal_auxiliary "可缺失自然数闭区间比较否定充要引理"]
theorem inRangeLimit_neg_iff (lo hi : Nat) (x : Option Nat) :
    inRangeLimit lo hi x = .negated ↔ ∃ n, x = some n ∧ (n < lo ∨ hi < n) := by
  cases x with
  | none => simp [inRangeLimit]
  | some n =>
    by_cases h1 : lo ≤ n
    · by_cases h2 : n ≤ hi
      · have h1' : ¬ n < lo := Nat.not_lt.mpr h1
        have h2' : ¬ hi < n := Nat.not_lt.mpr h2
        simp [inRangeLimit, FactStatus.ofBool, h1, h2, h1', h2']
      · have h2' : hi < n := Nat.lt_of_not_ge h2
        simp [inRangeLimit, FactStatus.ofBool, h1, h2, h2']
    · have h1' : n < lo := Nat.lt_of_not_ge h1
      simp [inRangeLimit, FactStatus.ofBool, h1, h1']

/-- 严格上界比较成立充要引理。 -/
@[legal_auxiliary "可缺失自然数严格上界比较成立充要引理"]
theorem strictlyBelow_est_iff (bound : Nat) (x : Option Nat) :
    strictlyBelow bound x = .established ↔ ∃ n, x = some n ∧ n < bound := by
  cases x with
  | none => simp [strictlyBelow]
  | some n =>
    by_cases h : n < bound <;> simp [strictlyBelow, FactStatus.ofBool, h]

/-- 严格上界比较否定充要引理。 -/
@[legal_auxiliary "可缺失自然数严格上界比较否定充要引理"]
theorem strictlyBelow_neg_iff (bound : Nat) (x : Option Nat) :
    strictlyBelow bound x = .negated ↔ ∃ n, x = some n ∧ bound ≤ n := by
  cases x with
  | none => simp [strictlyBelow]
  | some n =>
    by_cases h : n < bound
    · have hn : ¬ bound ≤ n := Nat.not_le.mpr h
      simp [strictlyBelow, FactStatus.ofBool, h, hn]
    · have hn : bound ≤ n := Nat.le_of_not_lt h
      simp [strictlyBelow, FactStatus.ofBool, h, hn]

/-- 数值对不超过比较成立充要引理。 -/
@[legal_auxiliary "可缺失同口径自然数对不超过比较成立充要引理"]
theorem pairLe_est_iff (x : Option (Nat × Nat)) :
    pairLe x = .established ↔ ∃ a b, x = some (a, b) ∧ a ≤ b := by
  cases x with
  | none => simp [pairLe]
  | some p =>
    rcases p with ⟨a, b⟩
    by_cases h : a ≤ b
    · simp only [pairLe, h, decide_true, FactStatus.ofBool, true_iff]
      exact ⟨a, b, rfl, h⟩
    · simp only [pairLe, h, decide_false, FactStatus.ofBool, reduceCtorEq, false_iff, not_exists,
        not_and]
      intro a' b' heq
      cases heq
      exact h

/-- 数值对不超过比较否定充要引理。 -/
@[legal_auxiliary "可缺失同口径自然数对不超过比较否定充要引理"]
theorem pairLe_neg_iff (x : Option (Nat × Nat)) :
    pairLe x = .negated ↔ ∃ a b, x = some (a, b) ∧ b < a := by
  cases x with
  | none => simp [pairLe]
  | some p =>
    rcases p with ⟨a, b⟩
    by_cases h : a ≤ b
    · simp only [pairLe, h, decide_true, FactStatus.ofBool, reduceCtorEq, false_iff, not_exists,
        not_and]
      intro a' b' heq
      cases heq
      exact Nat.not_lt.mpr h
    · simp only [pairLe, h, decide_false, FactStatus.ofBool, true_iff]
      exact ⟨a, b, rfl, Nat.lt_of_not_ge h⟩

/-- 数值对达标比较成立充要引理。 -/
@[legal_auxiliary "可缺失同口径自然数对达标比较成立充要引理"]
theorem pairGe_est_iff (x : Option (Nat × Nat)) :
    pairGe x = .established ↔ ∃ a b, x = some (a, b) ∧ b ≤ a := by
  cases x with
  | none => simp [pairGe]
  | some p =>
    rcases p with ⟨a, b⟩
    by_cases h : b ≤ a
    · simp only [pairGe, h, decide_true, FactStatus.ofBool, true_iff]
      exact ⟨a, b, rfl, h⟩
    · simp only [pairGe, h, decide_false, FactStatus.ofBool, reduceCtorEq, false_iff, not_exists,
        not_and]
      intro a' b' heq
      cases heq
      exact h

/-- 数值对达标比较否定充要引理。 -/
@[legal_auxiliary "可缺失同口径自然数对达标比较否定充要引理"]
theorem pairGe_neg_iff (x : Option (Nat × Nat)) :
    pairGe x = .negated ↔ ∃ a b, x = some (a, b) ∧ a < b := by
  cases x with
  | none => simp [pairGe]
  | some p =>
    rcases p with ⟨a, b⟩
    by_cases h : b ≤ a
    · simp only [pairGe, h, decide_true, FactStatus.ofBool, reduceCtorEq, false_iff, not_exists,
        not_and]
      intro a' b' heq
      cases heq
      exact Nat.not_lt.mpr h
    · simp only [pairGe, h, decide_false, FactStatus.ofBool, true_iff]
      exact ⟨a, b, rfl, Nat.lt_of_not_ge h⟩

/-- 精确公历整年届满判定：`actualDay` 是否不晚于 `startDay` 顺延 `years` 年后的截断公历日。
任一日期非法或顺序倒置（`actualDay < startDay`）时失败关闭返回 `.undetermined`。 -/
@[legal_auxiliary "通用精确公历整年周期届满判定，直接调用 TimePeriod.Ymd.addYearsClamped?"]
def withinExactYears (years : Nat) (startDay actualDay : Ymd) : FactStatus :=
  if !startDay.valid || !actualDay.valid || actualDay.lt startDay then
    .undetermined
  else
    match startDay.addYearsClamped? years with
    | none => .undetermined
    | some due => FactStatus.ofBool (actualDay.le due)

/-- 精确公历整年最低保存期限判定：`discardDay` 是否不早于 `recordDay` 顺延 `years` 年后的截断公历日。
任一日期非法或顺序倒置（`discardDay < recordDay`）时失败关闭返回 `.undetermined`。 -/
@[legal_auxiliary "通用精确公历整年最低保存期判定，直接调用 TimePeriod.Ymd.addYearsClamped?"]
def retainedAtLeastYears (years : Nat) (recordDay discardDay : Ymd) : FactStatus :=
  if !recordDay.valid || !discardDay.valid || discardDay.lt recordDay then
    .undetermined
  else
    match recordDay.addYearsClamped? years with
    | none => .undetermined
    | some minEnd => FactStatus.ofBool (minEnd.le discardDay)

/-- 精确公历工作日审批时限判定：利用 `TimePeriod.computePeriodEnd`（`PeriodSpec.workingDays n`、
起算日排除、不顺延）计算到期日，并判定 `decisionDay` 是否不晚于到期日；
日期无效、顺序倒置、节假日表未知或冲突一律失败关闭返回 `.undetermined`。 -/
@[legal_auxiliary "通用精确工作日审批时限判定，直接调用 TimePeriod.computePeriodEnd"]
def withinExactWorkingDays (n : Nat) (sched : DaySchedule)
    (receiptDay decisionDay : Ymd) : FactStatus :=
  if !receiptDay.valid || !decisionDay.valid || decisionDay.lt receiptDay then
    .undetermined
  else
    match computePeriodEnd receiptDay (.workingDays n) .excludeStartDay .noRollover sched with
    | .unknown _ => .undetermined
    | .determined due => FactStatus.ofBool (decisionDay.le due)

/-- 精确公历整年周期届满判定成立充要引理。 -/
@[legal_auxiliary "精确公历整年周期届满判定成立充要引理"]
theorem withinExactYears_est_iff (years : Nat) (s a : Ymd) :
    withinExactYears years s a = .established ↔
      s.valid = true ∧ a.valid = true ∧ a.lt s = false ∧
      ∃ due, s.addYearsClamped? years = some due ∧ a.le due = true := by
  unfold withinExactYears
  by_cases hs : s.valid = true
  · by_cases ha : a.valid = true
    · by_cases hlt : a.lt s = true
      · simp [hs, ha, hlt]
      · simp only [hs, ha, hlt, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
          true_and]
        cases hadd : s.addYearsClamped? years with
        | none => simp
        | some due => simp [ofBool_est_iff]
    · simp [hs, ha]
  · simp [hs]

/-- 精确公历整年周期届满判定否定充要引理。 -/
@[legal_auxiliary "精确公历整年周期届满判定否定充要引理"]
theorem withinExactYears_neg_iff (years : Nat) (s a : Ymd) :
    withinExactYears years s a = .negated ↔
      s.valid = true ∧ a.valid = true ∧ a.lt s = false ∧
      ∃ due, s.addYearsClamped? years = some due ∧ a.le due = false := by
  unfold withinExactYears
  by_cases hs : s.valid = true
  · by_cases ha : a.valid = true
    · by_cases hlt : a.lt s = true
      · simp [hs, ha, hlt]
      · simp only [hs, ha, hlt, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
          true_and]
        cases hadd : s.addYearsClamped? years with
        | none => simp
        | some due => simp [ofBool_neg_iff]
    · simp [hs, ha]
  · simp [hs]

/-- 精确公历整年最低保存期限判定成立充要引理。 -/
@[legal_auxiliary "精确公历整年最低保存期限判定成立充要引理"]
theorem retainedAtLeastYears_est_iff (years : Nat) (r d : Ymd) :
    retainedAtLeastYears years r d = .established ↔
      r.valid = true ∧ d.valid = true ∧ d.lt r = false ∧
      ∃ minEnd, r.addYearsClamped? years = some minEnd ∧ minEnd.le d = true := by
  unfold retainedAtLeastYears
  by_cases hr : r.valid = true
  · by_cases hd : d.valid = true
    · by_cases hlt : d.lt r = true
      · simp [hr, hd, hlt]
      · simp only [hr, hd, hlt, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
          true_and]
        cases hadd : r.addYearsClamped? years with
        | none => simp
        | some minEnd => simp [ofBool_est_iff]
    · simp [hr, hd]
  · simp [hr]

/-- 精确公历整年最低保存期限判定否定充要引理。 -/
@[legal_auxiliary "精确公历整年最低保存期限判定否定充要引理"]
theorem retainedAtLeastYears_neg_iff (years : Nat) (r d : Ymd) :
    retainedAtLeastYears years r d = .negated ↔
      r.valid = true ∧ d.valid = true ∧ d.lt r = false ∧
      ∃ minEnd, r.addYearsClamped? years = some minEnd ∧ minEnd.le d = false := by
  unfold retainedAtLeastYears
  by_cases hr : r.valid = true
  · by_cases hd : d.valid = true
    · by_cases hlt : d.lt r = true
      · simp [hr, hd, hlt]
      · simp only [hr, hd, hlt, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
          true_and]
        cases hadd : r.addYearsClamped? years with
        | none => simp
        | some minEnd => simp [ofBool_neg_iff]
    · simp [hr, hd]
  · simp [hr]

/-- 精确工作日审批时限判定成立充要引理。 -/
@[legal_auxiliary "精确工作日审批时限判定成立充要引理"]
theorem withinExactWorkingDays_est_iff (n : Nat) (sched : DaySchedule) (r d : Ymd) :
    withinExactWorkingDays n sched r d = .established ↔
      r.valid = true ∧ d.valid = true ∧ d.lt r = false ∧
      ∃ due, computePeriodEnd r (.workingDays n) .excludeStartDay .noRollover sched = .determined due ∧
        d.le due = true := by
  unfold withinExactWorkingDays
  by_cases hr : r.valid = true
  · by_cases hd : d.valid = true
    · by_cases hlt : d.lt r = true
      · simp [hr, hd, hlt]
      · simp only [hr, hd, hlt, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
          true_and]
        cases hcomp : computePeriodEnd r (.workingDays n) .excludeStartDay .noRollover sched with
        | unknown _ => simp
        | determined due => simp [ofBool_est_iff]
    · simp [hr, hd]
  · simp [hr]

/-- 精确工作日审批时限判定否定充要引理。 -/
@[legal_auxiliary "精确工作日审批时限判定否定充要引理"]
theorem withinExactWorkingDays_neg_iff (n : Nat) (sched : DaySchedule) (r d : Ymd) :
    withinExactWorkingDays n sched r d = .negated ↔
      r.valid = true ∧ d.valid = true ∧ d.lt r = false ∧
      ∃ due, computePeriodEnd r (.workingDays n) .excludeStartDay .noRollover sched = .determined due ∧
        d.le due = false := by
  unfold withinExactWorkingDays
  by_cases hr : r.valid = true
  · by_cases hd : d.valid = true
    · by_cases hlt : d.lt r = true
      · simp [hr, hd, hlt]
      · simp only [hr, hd, hlt, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
          true_and]
        cases hcomp : computePeriodEnd r (.workingDays n) .excludeStartDay .noRollover sched with
        | unknown _ => simp
        | determined due => simp [ofBool_neg_iff]
    · simp [hr, hd]
  · simp [hr]

end CnLaw.Semantics.Social.HazardousChemicals.Common
