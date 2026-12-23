import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.Interpretation

/-!
# 《中华人民共和国刑事诉讼法》（第一至一百五十五条未建模条款）共用辅助内核

本文件仅提供《中华人民共和国刑事诉讼法》（2018 年 10 月 26 日修正施行，`cn_09_001`）
第一编及第二编第一、二章未覆盖条款（共 143 条）的共用纯数学辅助工具，
不单独主张任何法条覆盖，也不重复注册独立版别家族，以确保与本法后续分批专题零冲突并存。
-/

namespace CnLaw.Semantics.Procedural.CriminalProcedurePart1.Common

open CnLaw CnLaw.LawSource CnLaw.Organization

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
@[legal_auxiliary "通用可缺失自然数闭区间比较，不指定具体法律范围"]
def inRangeLimit (lo hi : Nat) : Option Nat → FactStatus
  | none => .undetermined
  | some n => FactStatus.ofBool (decide (lo ≤ n ∧ n ≤ hi))

/-- 可缺失自然数精确相等比较：`none` 保留 `.undetermined`。 -/
@[legal_auxiliary "通用可缺失自然数精确相等比较"]
def exactCount (target : Nat) : Option Nat → FactStatus
  | none => .undetermined
  | some n => FactStatus.ofBool (decide (n = target))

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

/-- 精确相等比较成立的充要条件。 -/
@[legal_auxiliary "可缺失自然数精确相等比较成立充要引理"]
theorem exactCount_est_iff (target : Nat) (x : Option Nat) :
    exactCount target x = .established ↔ x = some target := by
  cases x with
  | none => simp [exactCount]
  | some n =>
    by_cases h : n = target <;> simp [exactCount, FactStatus.ofBool, h]

/-- 精确相等比较否定的充要条件。 -/
@[legal_auxiliary "可缺失自然数精确相等比较否定充要引理"]
theorem exactCount_neg_iff (target : Nat) (x : Option Nat) :
    exactCount target x = .negated ↔ ∃ n, x = some n ∧ n ≠ target := by
  cases x with
  | none => simp [exactCount]
  | some n =>
    by_cases h : n = target <;> simp [exactCount, FactStatus.ofBool, h]

end CnLaw.Semantics.Procedural.CriminalProcedurePart1.Common
