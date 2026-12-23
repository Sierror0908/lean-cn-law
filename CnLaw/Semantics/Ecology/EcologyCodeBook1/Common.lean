import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国生态环境法典》第一编（总则）共用辅助工具（纯逻辑与精确公历辅助）

本文件仅存放《中华人民共和国生态环境法典》（`cn_07_001`，2026年3月12日第十四届全国人民代表大会第四次会议通过，
中华人民共和国主席令第七十号公布，自2026年8月15日起施行）第一编总则九个实质章节模块共用的纯技术辅助定义、
三值逻辑展开引理与精确公历比较工具，全部显式标记 `@[legal_auxiliary]`，不包含任何无绑定的独立法律判断。
-/

namespace CnLaw.Semantics.Ecology.EcologyCodeBook1

open CnLaw CnLaw.Organization CnLaw.TimePeriod

/-- 三值强克林逻辑：否定展开（成立）。 -/
@[legal_auxiliary "三值强克林逻辑否定成立充要引理"]
theorem fs_not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-- 三值强克林逻辑：否定展开（否定）。 -/
@[legal_auxiliary "三值强克林逻辑否定之否定充要引理"]
theorem fs_not_eq_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

/-- 三值强克林逻辑：合取成立充要引理。 -/
@[legal_auxiliary "三值强克林逻辑合取成立充要引理"]
theorem fs_and_eq_established_iff (a b : FactStatus) :
    a.and b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

/-- 三值强克林逻辑：合取否定充要引理。 -/
@[legal_auxiliary "三值强克林逻辑合取否定充要引理"]
theorem fs_and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

/-- 三值强克林逻辑：析取成立充要引理。 -/
@[legal_auxiliary "三值强克林逻辑析取成立充要引理"]
theorem fs_or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 三值强克林逻辑：析取否定充要引理。 -/
@[legal_auxiliary "三值强克林逻辑析取否定充要引理"]
theorem fs_or_eq_negated_iff (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

/-- 三值强克林逻辑：三项合取便利组合子。 -/
@[legal_auxiliary "三值事实三项合取纯逻辑组合子"]
def fsAnd3 (a b c : FactStatus) : FactStatus :=
  a.and (b.and c)

/-- 三值强克林逻辑：四项合取便利组合子。 -/
@[legal_auxiliary "三值事实四项合取纯逻辑组合子"]
def fsAnd4 (a b c d : FactStatus) : FactStatus :=
  a.and (b.and (c.and d))

/-- 三值强克林逻辑：五项合取便利组合子。 -/
@[legal_auxiliary "三值事实五项合取纯逻辑组合子"]
def fsAnd5 (a b c d e : FactStatus) : FactStatus :=
  a.and (b.and (c.and (d.and e)))

/-- 三值强克林逻辑：六项合取便利组合子。 -/
@[legal_auxiliary "三值事实六项合取纯逻辑组合子"]
def fsAnd6 (a b c d e f : FactStatus) : FactStatus :=
  a.and (b.and (c.and (d.and (e.and f))))

/-- 三值强克林逻辑：三项析取便利组合子。 -/
@[legal_auxiliary "三值事实三项析取纯逻辑组合子"]
def fsOr3 (a b c : FactStatus) : FactStatus :=
  a.or (b.or c)

/-- 三值强克林逻辑：四项析取便利组合子。 -/
@[legal_auxiliary "三值事实四项析取纯逻辑组合子"]
def fsOr4 (a b c d : FactStatus) : FactStatus :=
  a.or (b.or (c.or d))

/-- 三值强克林逻辑：五项析取便利组合子。 -/
@[legal_auxiliary "三值事实五项析取纯逻辑组合子"]
def fsOr5 (a b c d e : FactStatus) : FactStatus :=
  a.or (b.or (c.or (d.or e)))

@[legal_auxiliary "三值强克林逻辑三项合取成立展开引理"]
theorem fsAnd3_est (a b c : FactStatus) :
    fsAnd3 a b c = .established ↔ a = .established ∧ b = .established ∧ c = .established := by
  simp [fsAnd3, fs_and_eq_established_iff]

@[legal_auxiliary "三值强克林逻辑三项合取否定展开引理"]
theorem fsAnd3_neg (a b c : FactStatus) :
    fsAnd3 a b c = .negated ↔ a = .negated ∨ b = .negated ∨ c = .negated := by
  simp [fsAnd3, fs_and_eq_negated_iff]

@[legal_auxiliary "三值强克林逻辑四项合取成立展开引理"]
theorem fsAnd4_est (a b c d : FactStatus) :
    fsAnd4 a b c d = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧ d = .established := by
  simp [fsAnd4, fs_and_eq_established_iff]

@[legal_auxiliary "三值强克林逻辑四项合取否定展开引理"]
theorem fsAnd4_neg (a b c d : FactStatus) :
    fsAnd4 a b c d = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated ∨ d = .negated := by
  simp [fsAnd4, fs_and_eq_negated_iff]

@[legal_auxiliary "三值强克林逻辑五项合取成立展开引理"]
theorem fsAnd5_est (a b c d e : FactStatus) :
    fsAnd5 a b c d e = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧
      d = .established ∧ e = .established := by
  simp [fsAnd5, fs_and_eq_established_iff]

@[legal_auxiliary "三值强克林逻辑五项合取否定展开引理"]
theorem fsAnd5_neg (a b c d e : FactStatus) :
    fsAnd5 a b c d e = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated ∨ d = .negated ∨ e = .negated := by
  simp [fsAnd5, fs_and_eq_negated_iff]

@[legal_auxiliary "三值强克林逻辑六项合取成立展开引理"]
theorem fsAnd6_est (a b c d e f : FactStatus) :
    fsAnd6 a b c d e f = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧
      d = .established ∧ e = .established ∧ f = .established := by
  simp [fsAnd6, fs_and_eq_established_iff]

@[legal_auxiliary "三值强克林逻辑六项合取否定展开引理"]
theorem fsAnd6_neg (a b c d e f : FactStatus) :
    fsAnd6 a b c d e f = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated ∨ d = .negated ∨ e = .negated ∨ f = .negated := by
  simp [fsAnd6, fs_and_eq_negated_iff]

@[legal_auxiliary "三值强克林逻辑三项析取成立展开引理"]
theorem fsOr3_est (a b c : FactStatus) :
    fsOr3 a b c = .established ↔ a = .established ∨ b = .established ∨ c = .established := by
  simp [fsOr3, fs_or_eq_established_iff]

@[legal_auxiliary "三值强克林逻辑三项析取否定展开引理"]
theorem fsOr3_neg (a b c : FactStatus) :
    fsOr3 a b c = .negated ↔ a = .negated ∧ b = .negated ∧ c = .negated := by
  simp [fsOr3, fs_or_eq_negated_iff]

@[legal_auxiliary "三值强克林逻辑四项析取成立展开引理"]
theorem fsOr4_est (a b c d : FactStatus) :
    fsOr4 a b c d = .established ↔
      a = .established ∨ b = .established ∨ c = .established ∨ d = .established := by
  simp [fsOr4, fs_or_eq_established_iff]

@[legal_auxiliary "三值强克林逻辑四项析取否定展开引理"]
theorem fsOr4_neg (a b c d : FactStatus) :
    fsOr4 a b c d = .negated ↔
      a = .negated ∧ b = .negated ∧ c = .negated ∧ d = .negated := by
  simp [fsOr4, fs_or_eq_negated_iff]

@[legal_auxiliary "三值强克林逻辑五项析取成立展开引理"]
theorem fsOr5_est (a b c d e : FactStatus) :
    fsOr5 a b c d e = .established ↔
      a = .established ∨ b = .established ∨ c = .established ∨
      d = .established ∨ e = .established := by
  simp [fsOr5, fs_or_eq_established_iff]

@[legal_auxiliary "三值强克林逻辑五项析取否定展开引理"]
theorem fsOr5_neg (a b c d e : FactStatus) :
    fsOr5 a b c d e = .negated ↔
      a = .negated ∧ b = .negated ∧ c = .negated ∧ d = .negated ∧ e = .negated := by
  simp [fsOr5, fs_or_eq_negated_iff]

/-- 精确公历日期比较（`d1 ≤ d2`），任一日期无效时失败关闭返回 `.undetermined`。 -/
@[legal_auxiliary "精确公历先后比较三值辅助函数，底层调用CnLaw.Kernel.TimePeriod.Ymd.valid与toOrdinal"]
def ymdLeStatus (d1 d2 : Ymd) : FactStatus :=
  if d1.valid && d2.valid then
    FactStatus.ofBool (decide (d1.toOrdinal ≤ d2.toOrdinal))
  else
    .undetermined

/-- 精确公历日期严格晚于比较（`deadline < check`），任一日期无效时失败关闭返回 `.undetermined`。 -/
@[legal_auxiliary "精确公历严格逾期比较三值辅助函数，底层调用CnLaw.Kernel.TimePeriod.Ymd.valid与toOrdinal"]
def ymdAfterStatus (deadline checkDate : Ymd) : FactStatus :=
  if deadline.valid && checkDate.valid then
    FactStatus.ofBool (decide (deadline.toOrdinal < checkDate.toOrdinal))
  else
    .undetermined

@[legal_auxiliary "精确公历先后比较成立充要引理"]
theorem ymdLeStatus_est (d1 d2 : Ymd) :
    ymdLeStatus d1 d2 = .established ↔
      d1.valid = true ∧ d2.valid = true ∧ d1.toOrdinal ≤ d2.toOrdinal := by
  unfold ymdLeStatus
  by_cases h1 : d1.valid = true <;> by_cases h2 : d2.valid = true
  · by_cases hle : d1.toOrdinal ≤ d2.toOrdinal <;>
      simp [h1, h2, hle, FactStatus.ofBool]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

@[legal_auxiliary "精确公历先后比较否定充要引理"]
theorem ymdLeStatus_neg (d1 d2 : Ymd) :
    ymdLeStatus d1 d2 = .negated ↔
      d1.valid = true ∧ d2.valid = true ∧ d2.toOrdinal < d1.toOrdinal := by
  unfold ymdLeStatus
  by_cases h1 : d1.valid = true <;> by_cases h2 : d2.valid = true
  · by_cases hle : d1.toOrdinal ≤ d2.toOrdinal
    · have hnot : ¬ d2.toOrdinal < d1.toOrdinal := by omega
      simp [h1, h2, hle, hnot, FactStatus.ofBool]
    · have hlt : d2.toOrdinal < d1.toOrdinal := by omega
      simp [h1, h2, hle, hlt, FactStatus.ofBool]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

@[legal_auxiliary "精确公历严格逾期比较成立充要引理"]
theorem ymdAfterStatus_est (deadline checkDate : Ymd) :
    ymdAfterStatus deadline checkDate = .established ↔
      deadline.valid = true ∧ checkDate.valid = true ∧ deadline.toOrdinal < checkDate.toOrdinal := by
  unfold ymdAfterStatus
  by_cases h1 : deadline.valid = true <;> by_cases h2 : checkDate.valid = true
  · by_cases hlt : deadline.toOrdinal < checkDate.toOrdinal <;>
      simp [h1, h2, hlt, FactStatus.ofBool]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

@[legal_auxiliary "精确公历严格逾期比较否定充要引理"]
theorem ymdAfterStatus_neg (deadline checkDate : Ymd) :
    ymdAfterStatus deadline checkDate = .negated ↔
      deadline.valid = true ∧ checkDate.valid = true ∧ checkDate.toOrdinal ≤ deadline.toOrdinal := by
  unfold ymdAfterStatus
  by_cases h1 : deadline.valid = true <;> by_cases h2 : checkDate.valid = true
  · by_cases hlt : deadline.toOrdinal < checkDate.toOrdinal
    · have hnot : ¬ checkDate.toOrdinal ≤ deadline.toOrdinal := by omega
      simp [h1, h2, hlt, hnot, FactStatus.ofBool]
    · have hle : checkDate.toOrdinal ≤ deadline.toOrdinal := by omega
      simp [h1, h2, hlt, hle, FactStatus.ofBool]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- 可选精确整数值严格更严比较（`localLimit < nationalLimit`，如污染物浓度限值严格低于国家限值）；
任一限值未核定时保持 `.undetermined`。 -/
@[legal_auxiliary "标准限值严格性比较三值辅助函数，未提供限值时失败关闭返回undetermined"]
def strictlyTighterStatus (localLimit nationalLimit : Option Nat) : FactStatus :=
  match localLimit, nationalLimit with
  | some l, some n => FactStatus.ofBool (decide (l < n))
  | _, _ => .undetermined

@[legal_auxiliary "标准限值严格性比较成立充要引理"]
theorem strictlyTighterStatus_est (l n : Option Nat) :
    strictlyTighterStatus l n = .established ↔ ∃ lv nv, l = some lv ∧ n = some nv ∧ lv < nv := by
  cases l <;> cases n <;> simp [strictlyTighterStatus, FactStatus.ofBool]
  case some.some lv nv =>
    by_cases h : lv < nv <;> simp [h]

@[legal_auxiliary "标准限值严格性比较否定充要引理"]
theorem strictlyTighterStatus_neg (l n : Option Nat) :
    strictlyTighterStatus l n = .negated ↔ ∃ lv nv, l = some lv ∧ n = some nv ∧ nv ≤ lv := by
  cases l <;> cases n <;> simp [strictlyTighterStatus, FactStatus.ofBool]
  case some.some lv nv =>
    by_cases h : lv < nv
    · have hnot : ¬ nv ≤ lv := by omega
      simp [h, hnot]
    · have hle : nv ≤ lv := by omega
      simp [h, hle]

end CnLaw.Semantics.Ecology.EcologyCodeBook1
