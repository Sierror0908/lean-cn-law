import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国保险法》互斥条款专题共用辅助工具（纯逻辑、精确公历与整数金额辅助）

本文件仅存放《中华人民共和国保险法》（`cn_03_010`，2015 年 4 月 24 日第十二届全国人民代表大会
常务委员会第十四次会议《关于修改〈中华人民共和国港口法〉等七部法律的决定》第三次修正并施行）
九个实质章节模块共用的纯技术辅助定义、三值逻辑展开引理、精确公历期间比较函数与精确整数（分/数量）
比较工具，全部显式标记 `@[legal_auxiliary]`，不包含任何无绑定的独立法律判断。
-/

namespace CnLaw.Semantics.CivilCommercial.InsuranceLawDisjoint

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

/-- 三值强克林逻辑：三项合取组合子。 -/
@[legal_auxiliary "三值事实三项合取纯逻辑组合子"]
def fsAnd3 (a b c : FactStatus) : FactStatus :=
  a.and (b.and c)

/-- 三值强克林逻辑：四项合取组合子。 -/
@[legal_auxiliary "三值事实四项合取纯逻辑组合子"]
def fsAnd4 (a b c d : FactStatus) : FactStatus :=
  a.and (b.and (c.and d))

/-- 三值强克林逻辑：五项合取组合子。 -/
@[legal_auxiliary "三值事实五项合取纯逻辑组合子"]
def fsAnd5 (a b c d e : FactStatus) : FactStatus :=
  a.and (b.and (c.and (d.and e)))

/-- 三值强克林逻辑：六项合取组合子。 -/
@[legal_auxiliary "三值事实六项合取纯逻辑组合子"]
def fsAnd6 (a b c d e f : FactStatus) : FactStatus :=
  a.and (b.and (c.and (d.and (e.and f))))

/-- 三值强克林逻辑：七项合取组合子。 -/
@[legal_auxiliary "三值事实七项合取纯逻辑组合子"]
def fsAnd7 (a b c d e f g : FactStatus) : FactStatus :=
  a.and (b.and (c.and (d.and (e.and (f.and g)))))

/-- 三值强克林逻辑：三项析取组合子。 -/
@[legal_auxiliary "三值事实三项析取纯逻辑组合子"]
def fsOr3 (a b c : FactStatus) : FactStatus :=
  a.or (b.or c)

/-- 三值强克林逻辑：四项析取组合子。 -/
@[legal_auxiliary "三值事实四项析取纯逻辑组合子"]
def fsOr4 (a b c d : FactStatus) : FactStatus :=
  a.or (b.or (c.or d))

/-- 三值强克林逻辑：五项析取组合子。 -/
@[legal_auxiliary "三值事实五项析取纯逻辑组合子"]
def fsOr5 (a b c d e : FactStatus) : FactStatus :=
  a.or (b.or (c.or (d.or e)))

/-- 三值强克林逻辑：六项析取组合子。 -/
@[legal_auxiliary "三值事实六项析取纯逻辑组合子"]
def fsOr6 (a b c d e f : FactStatus) : FactStatus :=
  a.or (b.or (c.or (d.or (e.or f))))

/-- 三值强克林逻辑：七项析取组合子。 -/
@[legal_auxiliary "三值事实七项析取纯逻辑组合子"]
def fsOr7 (a b c d e f g : FactStatus) : FactStatus :=
  a.or (b.or (c.or (d.or (e.or (f.or g)))))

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
      a = .negated ∨ b = .negated ∨ c = .negated ∨
      d = .negated ∨ e = .negated ∨ f = .negated := by
  simp [fsAnd6, fs_and_eq_negated_iff]

@[legal_auxiliary "三值强克林逻辑七项合取成立展开引理"]
theorem fsAnd7_est (a b c d e f g : FactStatus) :
    fsAnd7 a b c d e f g = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧
      d = .established ∧ e = .established ∧ f = .established ∧ g = .established := by
  simp [fsAnd7, fs_and_eq_established_iff]

@[legal_auxiliary "三值强克林逻辑七项合取否定展开引理"]
theorem fsAnd7_neg (a b c d e f g : FactStatus) :
    fsAnd7 a b c d e f g = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated ∨
      d = .negated ∨ e = .negated ∨ f = .negated ∨ g = .negated := by
  simp [fsAnd7, fs_and_eq_negated_iff]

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

@[legal_auxiliary "三值强克林逻辑六项析取成立展开引理"]
theorem fsOr6_est (a b c d e f : FactStatus) :
    fsOr6 a b c d e f = .established ↔
      a = .established ∨ b = .established ∨ c = .established ∨
      d = .established ∨ e = .established ∨ f = .established := by
  simp [fsOr6, fs_or_eq_established_iff]

@[legal_auxiliary "三值强克林逻辑六项析取否定展开引理"]
theorem fsOr6_neg (a b c d e f : FactStatus) :
    fsOr6 a b c d e f = .negated ↔
      a = .negated ∧ b = .negated ∧ c = .negated ∧
      d = .negated ∧ e = .negated ∧ f = .negated := by
  simp [fsOr6, fs_or_eq_negated_iff]

@[legal_auxiliary "三值强克林逻辑七项析取成立展开引理"]
theorem fsOr7_est (a b c d e f g : FactStatus) :
    fsOr7 a b c d e f g = .established ↔
      a = .established ∨ b = .established ∨ c = .established ∨
      d = .established ∨ e = .established ∨ f = .established ∨ g = .established := by
  simp [fsOr7, fs_or_eq_established_iff]

@[legal_auxiliary "三值强克林逻辑七项析取否定展开引理"]
theorem fsOr7_neg (a b c d e f g : FactStatus) :
    fsOr7 a b c d e f g = .negated ↔
      a = .negated ∧ b = .negated ∧ c = .negated ∧
      d = .negated ∧ e = .negated ∧ f = .negated ∧ g = .negated := by
  simp [fsOr7, fs_or_eq_negated_iff]

/-- 精确公历日期比较（`d1 ≤ d2`），任一日期无效时失败关闭返回 `.undetermined`。 -/
@[legal_auxiliary "精确公历先后比较三值辅助函数，底层调用TimePeriod.Ymd.valid与toOrdinal"]
def ymdLeStatus (d1 d2 : Ymd) : FactStatus :=
  if d1.valid && d2.valid then
    FactStatus.ofBool (decide (d1.toOrdinal ≤ d2.toOrdinal))
  else
    .undetermined

/-- 精确公历日期严格晚于比较（`deadline < checkDate`），任一日期无效时失败关闭返回 `.undetermined`。 -/
@[legal_auxiliary "精确公历严格逾期比较三值辅助函数，底层调用TimePeriod.Ymd.valid与toOrdinal"]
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

/-- 按精确日历天数判断是否已超过 `days` 日（`start.toOrdinal + days < checkDate.toOrdinal`），
任一日期无效时返回 `.undetermined`。 -/
@[legal_auxiliary "精确公历日数逾期比较三值辅助函数"]
def afterDaysStatus (start checkDate : Ymd) (days : Nat) : FactStatus :=
  if start.valid && checkDate.valid then
    FactStatus.ofBool (decide (start.toOrdinal + days < checkDate.toOrdinal))
  else
    .undetermined

@[legal_auxiliary "精确公历日数逾期成立充要引理"]
theorem afterDaysStatus_est (start checkDate : Ymd) (days : Nat) :
    afterDaysStatus start checkDate days = .established ↔
      start.valid = true ∧ checkDate.valid = true ∧ start.toOrdinal + days < checkDate.toOrdinal := by
  unfold afterDaysStatus
  by_cases h1 : start.valid = true <;> by_cases h2 : checkDate.valid = true
  · by_cases hlt : start.toOrdinal + days < checkDate.toOrdinal <;>
      simp [h1, h2, hlt, FactStatus.ofBool]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

@[legal_auxiliary "精确公历日数逾期否定充要引理"]
theorem afterDaysStatus_neg (start checkDate : Ymd) (days : Nat) :
    afterDaysStatus start checkDate days = .negated ↔
      start.valid = true ∧ checkDate.valid = true ∧ checkDate.toOrdinal ≤ start.toOrdinal + days := by
  unfold afterDaysStatus
  by_cases h1 : start.valid = true <;> by_cases h2 : checkDate.valid = true
  · by_cases hlt : start.toOrdinal + days < checkDate.toOrdinal
    · have hnot : ¬ checkDate.toOrdinal ≤ start.toOrdinal + days := by omega
      simp [h1, h2, hlt, hnot, FactStatus.ofBool]
    · have hle : checkDate.toOrdinal ≤ start.toOrdinal + days := by omega
      simp [h1, h2, hlt, hle, FactStatus.ofBool]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- 按精确日历天数判断是否在 `start` 起 `days` 日内（`start ≤ checkDate ≤ start + days`），
任一日期无效时返回 `.undetermined`。 -/
@[legal_auxiliary "精确公历日数窗口内比较三值辅助函数"]
def withinDaysStatus (start checkDate : Ymd) (days : Nat) : FactStatus :=
  if start.valid && checkDate.valid then
    FactStatus.ofBool (decide (start.toOrdinal ≤ checkDate.toOrdinal ∧
      checkDate.toOrdinal ≤ start.toOrdinal + days))
  else
    .undetermined

@[legal_auxiliary "精确公历日数窗口内成立充要引理"]
theorem withinDaysStatus_est (start checkDate : Ymd) (days : Nat) :
    withinDaysStatus start checkDate days = .established ↔
      start.valid = true ∧ checkDate.valid = true ∧
      start.toOrdinal ≤ checkDate.toOrdinal ∧ checkDate.toOrdinal ≤ start.toOrdinal + days := by
  unfold withinDaysStatus
  by_cases h1 : start.valid = true <;> by_cases h2 : checkDate.valid = true
  · by_cases h : start.toOrdinal ≤ checkDate.toOrdinal ∧ checkDate.toOrdinal ≤ start.toOrdinal + days <;>
      simp [h1, h2, h, FactStatus.ofBool]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

@[legal_auxiliary "精确公历日数窗口内否定充要引理"]
theorem withinDaysStatus_neg (start checkDate : Ymd) (days : Nat) :
    withinDaysStatus start checkDate days = .negated ↔
      start.valid = true ∧ checkDate.valid = true ∧
      ¬ (start.toOrdinal ≤ checkDate.toOrdinal ∧ checkDate.toOrdinal ≤ start.toOrdinal + days) := by
  unfold withinDaysStatus
  by_cases h1 : start.valid = true <;> by_cases h2 : checkDate.valid = true
  · by_cases h : start.toOrdinal ≤ checkDate.toOrdinal ∧ checkDate.toOrdinal ≤ start.toOrdinal + days <;>
      simp [h1, h2, h, FactStatus.ofBool]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- 按精确日历天数判断通知日是否至少提前 `days` 日（`noticeDate + days ≤ actionDate`），
任一日期无效时返回 `.undetermined`。 -/
@[legal_auxiliary "精确公历提前通知日数比较三值辅助函数"]
def advanceDaysMetStatus (noticeDate actionDate : Ymd) (days : Nat) : FactStatus :=
  if noticeDate.valid && actionDate.valid then
    FactStatus.ofBool (decide (noticeDate.toOrdinal + days ≤ actionDate.toOrdinal))
  else
    .undetermined

@[legal_auxiliary "精确公历提前通知日数成立充要引理"]
theorem advanceDaysMetStatus_est (noticeDate actionDate : Ymd) (days : Nat) :
    advanceDaysMetStatus noticeDate actionDate days = .established ↔
      noticeDate.valid = true ∧ actionDate.valid = true ∧
      noticeDate.toOrdinal + days ≤ actionDate.toOrdinal := by
  unfold advanceDaysMetStatus
  by_cases h1 : noticeDate.valid = true <;> by_cases h2 : actionDate.valid = true
  · by_cases h : noticeDate.toOrdinal + days ≤ actionDate.toOrdinal <;>
      simp [h1, h2, h, FactStatus.ofBool]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

@[legal_auxiliary "精确公历提前通知日数否定充要引理"]
theorem advanceDaysMetStatus_neg (noticeDate actionDate : Ymd) (days : Nat) :
    advanceDaysMetStatus noticeDate actionDate days = .negated ↔
      noticeDate.valid = true ∧ actionDate.valid = true ∧
      actionDate.toOrdinal < noticeDate.toOrdinal + days := by
  unfold advanceDaysMetStatus
  by_cases h1 : noticeDate.valid = true <;> by_cases h2 : actionDate.valid = true
  · by_cases h : noticeDate.toOrdinal + days ≤ actionDate.toOrdinal
    · have hnot : ¬ actionDate.toOrdinal < noticeDate.toOrdinal + days := by omega
      simp [h1, h2, h, hnot, FactStatus.ofBool]
    · have hlt : actionDate.toOrdinal < noticeDate.toOrdinal + days := by omega
      simp [h1, h2, h, hlt, FactStatus.ofBool]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- 按精确公历自然月判断 `checkDate` 是否在 `start` 起 `months` 个月内（含届满日），
底层调用 `Ymd.addMonthsClamped?`；任一日期无效时失败关闭返回 `.undetermined`。 -/
@[legal_auxiliary "精确公历自然月窗口内比较三值辅助函数，底层调用Ymd.addMonthsClamped?"]
def withinMonthsStatus (start checkDate : Ymd) (months : Nat) : FactStatus :=
  match start.addMonthsClamped? months with
  | some endDate =>
    if checkDate.valid then
      FactStatus.ofBool (decide (start.toOrdinal ≤ checkDate.toOrdinal ∧
        checkDate.toOrdinal ≤ endDate.toOrdinal))
    else
      .undetermined
  | none => .undetermined

@[legal_auxiliary "精确公历自然月窗口内成立充要引理"]
theorem withinMonthsStatus_est (start checkDate : Ymd) (months : Nat) :
    withinMonthsStatus start checkDate months = .established ↔
      ∃ endDate, start.addMonthsClamped? months = some endDate ∧
        checkDate.valid = true ∧
        start.toOrdinal ≤ checkDate.toOrdinal ∧ checkDate.toOrdinal ≤ endDate.toOrdinal := by
  unfold withinMonthsStatus
  cases hm : start.addMonthsClamped? months with
  | none => simp
  | some endDate =>
    by_cases hv : checkDate.valid = true
    · by_cases h : start.toOrdinal ≤ checkDate.toOrdinal ∧ checkDate.toOrdinal ≤ endDate.toOrdinal
      · simp [hv, h, FactStatus.ofBool]
      · simp [hv, h, FactStatus.ofBool]
        try omega
    · simp [hv]

@[legal_auxiliary "精确公历自然月窗口内否定充要引理"]
theorem withinMonthsStatus_neg (start checkDate : Ymd) (months : Nat) :
    withinMonthsStatus start checkDate months = .negated ↔
      ∃ endDate, start.addMonthsClamped? months = some endDate ∧
        checkDate.valid = true ∧
        ¬ (start.toOrdinal ≤ checkDate.toOrdinal ∧ checkDate.toOrdinal ≤ endDate.toOrdinal) := by
  unfold withinMonthsStatus
  cases hm : start.addMonthsClamped? months with
  | none => simp
  | some endDate =>
    by_cases hv : checkDate.valid = true
    · by_cases h : start.toOrdinal ≤ checkDate.toOrdinal ∧ checkDate.toOrdinal ≤ endDate.toOrdinal
      · simp [hv, h, FactStatus.ofBool]
      · simp [hv, h, FactStatus.ofBool]
        try omega
    · simp [hv]

/-- 按精确公历自然月判断 `checkDate` 是否已超过 `start` 起 `months` 个月，
底层调用 `Ymd.addMonthsClamped?`；任一日期无效时失败关闭返回 `.undetermined`。 -/
@[legal_auxiliary "精确公历自然月逾期比较三值辅助函数，底层调用Ymd.addMonthsClamped?"]
def afterMonthsStatus (start checkDate : Ymd) (months : Nat) : FactStatus :=
  match start.addMonthsClamped? months with
  | some endDate =>
    if checkDate.valid then
      FactStatus.ofBool (decide (endDate.toOrdinal < checkDate.toOrdinal))
    else
      .undetermined
  | none => .undetermined

@[legal_auxiliary "精确公历自然月逾期成立充要引理"]
theorem afterMonthsStatus_est (start checkDate : Ymd) (months : Nat) :
    afterMonthsStatus start checkDate months = .established ↔
      ∃ endDate, start.addMonthsClamped? months = some endDate ∧
        checkDate.valid = true ∧ endDate.toOrdinal < checkDate.toOrdinal := by
  unfold afterMonthsStatus
  cases hm : start.addMonthsClamped? months with
  | none => simp
  | some endDate =>
    by_cases hv : checkDate.valid = true
    · by_cases h : endDate.toOrdinal < checkDate.toOrdinal <;> simp [hv, h, FactStatus.ofBool]
    · simp [hv]

@[legal_auxiliary "精确公历自然月逾期否定充要引理"]
theorem afterMonthsStatus_neg (start checkDate : Ymd) (months : Nat) :
    afterMonthsStatus start checkDate months = .negated ↔
      ∃ endDate, start.addMonthsClamped? months = some endDate ∧
        checkDate.valid = true ∧ checkDate.toOrdinal ≤ endDate.toOrdinal := by
  unfold afterMonthsStatus
  cases hm : start.addMonthsClamped? months with
  | none => simp
  | some endDate =>
    by_cases hv : checkDate.valid = true
    · by_cases h : endDate.toOrdinal < checkDate.toOrdinal
      · have hnot : ¬ checkDate.toOrdinal ≤ endDate.toOrdinal := by omega
        simp [hv, h, hnot, FactStatus.ofBool]
      · have hle : checkDate.toOrdinal ≤ endDate.toOrdinal := by omega
        simp [hv, h, hle, FactStatus.ofBool]
    · simp [hv]

/-- 按精确公历自然年判断 `checkDate` 是否在 `start` 起 `years` 年内（含届满日），
底层调用 `Ymd.addYearsClamped?`；任一日期无效时失败关闭返回 `.undetermined`。 -/
@[legal_auxiliary "精确公历自然年窗口内比较三值辅助函数，底层调用Ymd.addYearsClamped?"]
def withinYearsStatus (start checkDate : Ymd) (years : Nat) : FactStatus :=
  match start.addYearsClamped? years with
  | some endDate =>
    if checkDate.valid then
      FactStatus.ofBool (decide (start.toOrdinal ≤ checkDate.toOrdinal ∧
        checkDate.toOrdinal ≤ endDate.toOrdinal))
    else
      .undetermined
  | none => .undetermined

@[legal_auxiliary "精确公历自然年窗口内成立充要引理"]
theorem withinYearsStatus_est (start checkDate : Ymd) (years : Nat) :
    withinYearsStatus start checkDate years = .established ↔
      ∃ endDate, start.addYearsClamped? years = some endDate ∧
        checkDate.valid = true ∧
        start.toOrdinal ≤ checkDate.toOrdinal ∧ checkDate.toOrdinal ≤ endDate.toOrdinal := by
  unfold withinYearsStatus
  cases hy : start.addYearsClamped? years with
  | none => simp
  | some endDate =>
    by_cases hv : checkDate.valid = true
    · by_cases h : start.toOrdinal ≤ checkDate.toOrdinal ∧ checkDate.toOrdinal ≤ endDate.toOrdinal
      · simp [hv, h, FactStatus.ofBool]
      · simp [hv, h, FactStatus.ofBool]
        try omega
    · simp [hv]

@[legal_auxiliary "精确公历自然年窗口内否定充要引理"]
theorem withinYearsStatus_neg (start checkDate : Ymd) (years : Nat) :
    withinYearsStatus start checkDate years = .negated ↔
      ∃ endDate, start.addYearsClamped? years = some endDate ∧
        checkDate.valid = true ∧
        ¬ (start.toOrdinal ≤ checkDate.toOrdinal ∧ checkDate.toOrdinal ≤ endDate.toOrdinal) := by
  unfold withinYearsStatus
  cases hy : start.addYearsClamped? years with
  | none => simp
  | some endDate =>
    by_cases hv : checkDate.valid = true
    · by_cases h : start.toOrdinal ≤ checkDate.toOrdinal ∧ checkDate.toOrdinal ≤ endDate.toOrdinal
      · simp [hv, h, FactStatus.ofBool]
      · simp [hv, h, FactStatus.ofBool]
        try omega
    · simp [hv]

/-- 按精确公历自然年判断 `checkDate` 是否已超过 `start` 起 `years` 年，
底层调用 `Ymd.addYearsClamped?`；任一日期无效时失败关闭返回 `.undetermined`。 -/
@[legal_auxiliary "精确公历自然年逾期比较三值辅助函数，底层调用Ymd.addYearsClamped?"]
def afterYearsStatus (start checkDate : Ymd) (years : Nat) : FactStatus :=
  match start.addYearsClamped? years with
  | some endDate =>
    if checkDate.valid then
      FactStatus.ofBool (decide (endDate.toOrdinal < checkDate.toOrdinal))
    else
      .undetermined
  | none => .undetermined

@[legal_auxiliary "精确公历自然年逾期成立充要引理"]
theorem afterYearsStatus_est (start checkDate : Ymd) (years : Nat) :
    afterYearsStatus start checkDate years = .established ↔
      ∃ endDate, start.addYearsClamped? years = some endDate ∧
        checkDate.valid = true ∧ endDate.toOrdinal < checkDate.toOrdinal := by
  unfold afterYearsStatus
  cases hy : start.addYearsClamped? years with
  | none => simp
  | some endDate =>
    by_cases hv : checkDate.valid = true
    · by_cases h : endDate.toOrdinal < checkDate.toOrdinal <;> simp [hv, h, FactStatus.ofBool]
    · simp [hv]

@[legal_auxiliary "精确公历自然年逾期否定充要引理"]
theorem afterYearsStatus_neg (start checkDate : Ymd) (years : Nat) :
    afterYearsStatus start checkDate years = .negated ↔
      ∃ endDate, start.addYearsClamped? years = some endDate ∧
        checkDate.valid = true ∧ checkDate.toOrdinal ≤ endDate.toOrdinal := by
  unfold afterYearsStatus
  cases hy : start.addYearsClamped? years with
  | none => simp
  | some endDate =>
    by_cases hv : checkDate.valid = true
    · by_cases h : endDate.toOrdinal < checkDate.toOrdinal
      · have hnot : ¬ checkDate.toOrdinal ≤ endDate.toOrdinal := by omega
        simp [hv, h, hnot, FactStatus.ofBool]
      · have hle : checkDate.toOrdinal ≤ endDate.toOrdinal := by omega
        simp [hv, h, hle, FactStatus.ofBool]
    · simp [hv]

/-- 可选精确整数不低于比较（`threshold ≤ actual`），任一值未核定时保持 `.undetermined`。 -/
@[legal_auxiliary "精确整数不低于比较三值辅助函数，未提供数值时失败关闭返回undetermined"]
def optNatGeStatus (actual threshold : Option Nat) : FactStatus :=
  match actual, threshold with
  | some a, some t => FactStatus.ofBool (decide (t ≤ a))
  | _, _ => .undetermined

@[legal_auxiliary "精确整数不低于比较成立充要引理"]
theorem optNatGeStatus_est (actual threshold : Option Nat) :
    optNatGeStatus actual threshold = .established ↔
      ∃ a t, actual = some a ∧ threshold = some t ∧ t ≤ a := by
  cases actual <;> cases threshold <;> simp [optNatGeStatus, FactStatus.ofBool]
  case some.some a t => by_cases h : t ≤ a <;> simp [h]

@[legal_auxiliary "精确整数不低于比较否定充要引理"]
theorem optNatGeStatus_neg (actual threshold : Option Nat) :
    optNatGeStatus actual threshold = .negated ↔
      ∃ a t, actual = some a ∧ threshold = some t ∧ a < t := by
  cases actual <;> cases threshold <;> simp [optNatGeStatus, FactStatus.ofBool]
  case some.some a t =>
    by_cases h : t ≤ a
    · have hnot : ¬ a < t := by omega
      simp [h, hnot]
    · have hlt : a < t := by omega
      simp [h, hlt]

/-- 可选精确整数不超过比较（`actual ≤ cap`），任一值未核定时保持 `.undetermined`。 -/
@[legal_auxiliary "精确整数不超过比较三值辅助函数，未提供数值时失败关闭返回undetermined"]
def optNatLeStatus (actual cap : Option Nat) : FactStatus :=
  match actual, cap with
  | some a, some c => FactStatus.ofBool (decide (a ≤ c))
  | _, _ => .undetermined

@[legal_auxiliary "精确整数不超过比较成立充要引理"]
theorem optNatLeStatus_est (actual cap : Option Nat) :
    optNatLeStatus actual cap = .established ↔
      ∃ a c, actual = some a ∧ cap = some c ∧ a ≤ c := by
  cases actual <;> cases cap <;> simp [optNatLeStatus, FactStatus.ofBool]
  case some.some a c => by_cases h : a ≤ c <;> simp [h]

@[legal_auxiliary "精确整数不超过比较否定充要引理"]
theorem optNatLeStatus_neg (actual cap : Option Nat) :
    optNatLeStatus actual cap = .negated ↔
      ∃ a c, actual = some a ∧ cap = some c ∧ c < a := by
  cases actual <;> cases cap <;> simp [optNatLeStatus, FactStatus.ofBool]
  case some.some a c =>
    by_cases h : a ≤ c
    · have hnot : ¬ c < a := by omega
      simp [h, hnot]
    · have hlt : c < a := by omega
      simp [h, hlt]

/-- 可选精确整数严格大于比较（`threshold < actual`），任一值未核定时保持 `.undetermined`。 -/
@[legal_auxiliary "精确整数严格大于比较三值辅助函数，未提供数值时失败关闭返回undetermined"]
def optNatGtStatus (actual threshold : Option Nat) : FactStatus :=
  match actual, threshold with
  | some a, some t => FactStatus.ofBool (decide (t < a))
  | _, _ => .undetermined

@[legal_auxiliary "精确整数严格大于比较成立充要引理"]
theorem optNatGtStatus_est (actual threshold : Option Nat) :
    optNatGtStatus actual threshold = .established ↔
      ∃ a t, actual = some a ∧ threshold = some t ∧ t < a := by
  cases actual <;> cases threshold <;> simp [optNatGtStatus, FactStatus.ofBool]
  case some.some a t => by_cases h : t < a <;> simp [h]

@[legal_auxiliary "精确整数严格大于比较否定充要引理"]
theorem optNatGtStatus_neg (actual threshold : Option Nat) :
    optNatGtStatus actual threshold = .negated ↔
      ∃ a t, actual = some a ∧ threshold = some t ∧ a ≤ t := by
  cases actual <;> cases threshold <;> simp [optNatGtStatus, FactStatus.ofBool]
  case some.some a t =>
    by_cases h : t < a
    · have hnot : ¬ a ≤ t := by omega
      simp [h, hnot]
    · have hle : a ≤ t := by omega
      simp [h, hle]

/-- 可选精确整数闭区间比较（`lo ≤ actual ≤ hi`），值未核定时保持 `.undetermined`。 -/
@[legal_auxiliary "精确整数闭区间比较三值辅助函数，未提供数值时失败关闭返回undetermined"]
def optNatInRangeStatus (actual : Option Nat) (lo hi : Nat) : FactStatus :=
  match actual with
  | some a => FactStatus.ofBool (decide (lo ≤ a ∧ a ≤ hi))
  | none => .undetermined

@[legal_auxiliary "精确整数闭区间比较成立充要引理"]
theorem optNatInRangeStatus_est (actual : Option Nat) (lo hi : Nat) :
    optNatInRangeStatus actual lo hi = .established ↔
      ∃ a, actual = some a ∧ lo ≤ a ∧ a ≤ hi := by
  cases actual with
  | none => simp [optNatInRangeStatus]
  | some a =>
    by_cases h : lo ≤ a ∧ a ≤ hi
    · simp [optNatInRangeStatus, h, FactStatus.ofBool]
    · simp [optNatInRangeStatus, h, FactStatus.ofBool]
      try omega

@[legal_auxiliary "精确整数闭区间比较否定充要引理"]
theorem optNatInRangeStatus_neg (actual : Option Nat) (lo hi : Nat) :
    optNatInRangeStatus actual lo hi = .negated ↔
      ∃ a, actual = some a ∧ ¬ (lo ≤ a ∧ a ≤ hi) := by
  cases actual with
  | none => simp [optNatInRangeStatus]
  | some a =>
    by_cases h : lo ≤ a ∧ a ≤ hi
    · simp [optNatInRangeStatus, h, FactStatus.ofBool]
    · simp [optNatInRangeStatus, h, FactStatus.ofBool]
      try omega

/-- 可选精确整数三元闭区间比较（`lo ≤ actual ≤ hi`），任一值未核定时保持 `.undetermined`。 -/
@[legal_auxiliary "精确整数动态闭区间比较三值辅助函数，任一值未提供时失败关闭返回undetermined"]
def optNatInDynamicRangeStatus (actual lo hi : Option Nat) : FactStatus :=
  match actual, lo, hi with
  | some a, some l, some h => FactStatus.ofBool (decide (l ≤ a ∧ a ≤ h))
  | _, _, _ => .undetermined

@[legal_auxiliary "精确整数动态闭区间比较成立充要引理"]
theorem optNatInDynamicRangeStatus_est (actual lo hi : Option Nat) :
    optNatInDynamicRangeStatus actual lo hi = .established ↔
      ∃ a l h, actual = some a ∧ lo = some l ∧ hi = some h ∧ l ≤ a ∧ a ≤ h := by
  cases actual <;> cases lo <;> cases hi <;> simp [optNatInDynamicRangeStatus, FactStatus.ofBool]
  case some.some.some a l h =>
    by_cases h1 : l ≤ a <;> by_cases h2 : a ≤ h <;> simp [h1, h2]

@[legal_auxiliary "精确整数动态闭区间比较否定充要引理"]
theorem optNatInDynamicRangeStatus_neg (actual lo hi : Option Nat) :
    optNatInDynamicRangeStatus actual lo hi = .negated ↔
      ∃ a l h, actual = some a ∧ lo = some l ∧ hi = some h ∧ ¬ (l ≤ a ∧ a ≤ h) := by
  cases actual <;> cases lo <;> cases hi <;> simp [optNatInDynamicRangeStatus, FactStatus.ofBool]
  case some.some.some a l h =>
    by_cases h1 : l ≤ a <;> by_cases h2 : a ≤ h <;> simp [h1, h2]
    omega

end CnLaw.Semantics.CivilCommercial.InsuranceLawDisjoint
