import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国海上交通安全法》未覆盖条款共用辅助工具（纯逻辑、精确公历与数值区间）

本文件仅存放《中华人民共和国海上交通安全法》（`cn_04_005`，2021年4月29日第十三届全国人民代表大会常务委员会
第二十八次会议修订，中华人民共和国主席令第七十九号公布，自2021年9月1日起施行）九个实质章节模块共用的纯技术辅助定义、
三值逻辑展开引理、精确公历比较及整数金额/期限区间工具，全部显式标记 `@[legal_auxiliary]`，不包含任何无绑定的独立法律判断。
-/

namespace CnLaw.Semantics.Administrative.MaritimeTrafficSafetyDisjoint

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

/-- 三值强克林逻辑：六项析取便利组合子。 -/
@[legal_auxiliary "三值事实六项析取纯逻辑组合子"]
def fsOr6 (a b c d e f : FactStatus) : FactStatus :=
  a.or (b.or (c.or (d.or (e.or f))))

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

/-- 精确公历日期比较（`d1 ≤ d2`），任一日期无效时失败关闭返回 `.undetermined`。 -/
@[legal_auxiliary "精确公历先后比较三值辅助函数，底层调用CnLaw.Kernel.TimePeriod.Ymd.valid与toOrdinal"]
def ymdLeStatus (d1 d2 : Ymd) : FactStatus :=
  if d1.valid && d2.valid then
    FactStatus.ofBool (decide (d1.toOrdinal ≤ d2.toOrdinal))
  else
    .undetermined

/-- 精确公历超过指定自然日判定（`startDate.toOrdinal + days < checkDate.toOrdinal`），任一日期无效时返回 `.undetermined`。 -/
@[legal_auxiliary "精确公历超期日历比较三值辅助函数，底层调用CnLaw.Kernel.TimePeriod.Ymd.valid与toOrdinal"]
def ymdPastDaysStatus (startDate checkDate : Ymd) (days : Nat) : FactStatus :=
  if startDate.valid && checkDate.valid then
    FactStatus.ofBool (decide (startDate.toOrdinal + days < checkDate.toOrdinal))
  else
    .undetermined

/-- 精确公历期限内提交判定（含不计入期限的技术鉴定天数扣除），任一日期无效时返回 `.undetermined`。 -/
@[legal_auxiliary "精确公历含法定扣除天数之期限内比较三值辅助函数，底层调用CnLaw.Kernel.TimePeriod.Ymd.valid与toOrdinal"]
def ymdWithinDaysDeductedStatus (startDate submitDate : Ymd) (maxDays deductedDays : Nat) : FactStatus :=
  if startDate.valid && submitDate.valid then
    FactStatus.ofBool (decide (
      startDate.toOrdinal ≤ submitDate.toOrdinal ∧
      submitDate.toOrdinal ≤ startDate.toOrdinal + maxDays + deductedDays))
  else
    .undetermined

@[legal_auxiliary "精确公历先后比较成立充要引理"]
theorem ymdLeStatus_est (d1 d2 : Ymd) :
    ymdLeStatus d1 d2 = .established ↔
      d1.valid = true ∧ d2.valid = true ∧ d1.toOrdinal ≤ d2.toOrdinal := by
  unfold ymdLeStatus
  by_cases h1 : d1.valid = true <;> by_cases h2 : d2.valid = true
  · by_cases hle : d1.toOrdinal ≤ d2.toOrdinal <;> simp [h1, h2, hle, FactStatus.ofBool]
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

@[legal_auxiliary "精确公历超期日历比较成立充要引理"]
theorem ymdPastDaysStatus_est (startDate checkDate : Ymd) (days : Nat) :
    ymdPastDaysStatus startDate checkDate days = .established ↔
      startDate.valid = true ∧ checkDate.valid = true ∧
      startDate.toOrdinal + days < checkDate.toOrdinal := by
  unfold ymdPastDaysStatus
  by_cases h1 : startDate.valid = true <;> by_cases h2 : checkDate.valid = true
  · by_cases hlt : startDate.toOrdinal + days < checkDate.toOrdinal <;>
      simp [h1, h2, hlt, FactStatus.ofBool]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

@[legal_auxiliary "精确公历超期日历比较否定充要引理"]
theorem ymdPastDaysStatus_neg (startDate checkDate : Ymd) (days : Nat) :
    ymdPastDaysStatus startDate checkDate days = .negated ↔
      startDate.valid = true ∧ checkDate.valid = true ∧
      checkDate.toOrdinal ≤ startDate.toOrdinal + days := by
  unfold ymdPastDaysStatus
  by_cases h1 : startDate.valid = true <;> by_cases h2 : checkDate.valid = true
  · by_cases hlt : startDate.toOrdinal + days < checkDate.toOrdinal
    · have hnot : ¬ checkDate.toOrdinal ≤ startDate.toOrdinal + days := by omega
      simp [h1, h2, hlt, hnot, FactStatus.ofBool]
    · have hle : checkDate.toOrdinal ≤ startDate.toOrdinal + days := by omega
      simp [h1, h2, hlt, hle, FactStatus.ofBool]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

@[legal_auxiliary "精确公历含法定扣除天数之期限内比较成立充要引理"]
theorem ymdWithinDaysDeductedStatus_est (startDate submitDate : Ymd) (maxDays deductedDays : Nat) :
    ymdWithinDaysDeductedStatus startDate submitDate maxDays deductedDays = .established ↔
      startDate.valid = true ∧ submitDate.valid = true ∧
      startDate.toOrdinal ≤ submitDate.toOrdinal ∧
      submitDate.toOrdinal ≤ startDate.toOrdinal + maxDays + deductedDays := by
  unfold ymdWithinDaysDeductedStatus
  by_cases h1 : startDate.valid = true <;> by_cases h2 : submitDate.valid = true
  · by_cases hok : startDate.toOrdinal ≤ submitDate.toOrdinal ∧
        submitDate.toOrdinal ≤ startDate.toOrdinal + maxDays + deductedDays <;>
      simp [h1, h2, hok, FactStatus.ofBool]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

@[legal_auxiliary "精确公历含法定扣除天数之期限内比较否定充要引理"]
theorem ymdWithinDaysDeductedStatus_neg (startDate submitDate : Ymd) (maxDays deductedDays : Nat) :
    ymdWithinDaysDeductedStatus startDate submitDate maxDays deductedDays = .negated ↔
      startDate.valid = true ∧ submitDate.valid = true ∧
      (submitDate.toOrdinal < startDate.toOrdinal ∨
       startDate.toOrdinal + maxDays + deductedDays < submitDate.toOrdinal) := by
  unfold ymdWithinDaysDeductedStatus
  by_cases h1 : startDate.valid = true <;> by_cases h2 : submitDate.valid = true
  · by_cases hok : startDate.toOrdinal ≤ submitDate.toOrdinal ∧
        submitDate.toOrdinal ≤ startDate.toOrdinal + maxDays + deductedDays
    · have hnot : ¬ (submitDate.toOrdinal < startDate.toOrdinal ∨
          startDate.toOrdinal + maxDays + deductedDays < submitDate.toOrdinal) := by omega
      simp [h1, h2, hok, hnot, FactStatus.ofBool]
    · have hout : submitDate.toOrdinal < startDate.toOrdinal ∨
          startDate.toOrdinal + maxDays + deductedDays < submitDate.toOrdinal := by omega
      simp [h1, h2, hok, hout, FactStatus.ofBool]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- 可选精确自然数上限判定（`v ≤ hi`），缺失计数时保持 `.undetermined`。 -/
@[legal_auxiliary "可选自然数上限判定三值辅助函数"]
def optLeStatus (val : Option Nat) (hi : Nat) : FactStatus :=
  match val with
  | none => .undetermined
  | some v => FactStatus.ofBool (decide (v ≤ hi))

@[legal_auxiliary "可选自然数上限判定成立充要引理"]
theorem optLeStatus_est (val : Option Nat) (hi : Nat) :
    optLeStatus val hi = .established ↔ ∃ v, val = some v ∧ v ≤ hi := by
  cases val with
  | none => simp [optLeStatus]
  | some v => by_cases h : v ≤ hi <;> simp [optLeStatus, h, FactStatus.ofBool]

@[legal_auxiliary "可选自然数上限判定否定充要引理"]
theorem optLeStatus_neg (val : Option Nat) (hi : Nat) :
    optLeStatus val hi = .negated ↔ ∃ v, val = some v ∧ hi < v := by
  cases val with
  | none => simp [optLeStatus]
  | some v =>
    by_cases h : v ≤ hi
    · have hnot : ¬ hi < v := by omega
      simp [optLeStatus, h, hnot, FactStatus.ofBool]
    · have hgt : hi < v := by omega
      simp [optLeStatus, h, hgt, FactStatus.ofBool]

/-- 可选精确自然数下限判定（`lo ≤ v`），缺失计数时保持 `.undetermined`。 -/
@[legal_auxiliary "可选自然数下限判定三值辅助函数"]
def optGeStatus (val : Option Nat) (lo : Nat) : FactStatus :=
  match val with
  | none => .undetermined
  | some v => FactStatus.ofBool (decide (lo ≤ v))

@[legal_auxiliary "可选自然数下限判定成立充要引理"]
theorem optGeStatus_est (val : Option Nat) (lo : Nat) :
    optGeStatus val lo = .established ↔ ∃ v, val = some v ∧ lo ≤ v := by
  cases val with
  | none => simp [optGeStatus]
  | some v => by_cases h : lo ≤ v <;> simp [optGeStatus, h, FactStatus.ofBool]

@[legal_auxiliary "可选自然数下限判定否定充要引理"]
theorem optGeStatus_neg (val : Option Nat) (lo : Nat) :
    optGeStatus val lo = .negated ↔ ∃ v, val = some v ∧ v < lo := by
  cases val with
  | none => simp [optGeStatus]
  | some v =>
    by_cases h : lo ≤ v
    · have hnot : ¬ v < lo := by omega
      simp [optGeStatus, h, hnot, FactStatus.ofBool]
    · have hlt : v < lo := by omega
      simp [optGeStatus, h, hlt, FactStatus.ofBool]

/-- 可选精确闭区间判定（`lo ≤ v ∧ v ≤ hi`），适用于整数分罚款幅度与整数自然月暂扣期限；缺值时保持 `.undetermined`。 -/
@[legal_auxiliary "可选自然数闭区间判定三值辅助函数，用于整数分罚款与自然月暂扣范围"]
def optBandStatus (val : Option Nat) (lo hi : Nat) : FactStatus :=
  match val with
  | none => .undetermined
  | some v => FactStatus.ofBool (decide (lo ≤ v ∧ v ≤ hi))

@[legal_auxiliary "可选自然数闭区间判定成立充要引理"]
theorem optBandStatus_est (val : Option Nat) (lo hi : Nat) :
    optBandStatus val lo hi = .established ↔ ∃ v, val = some v ∧ lo ≤ v ∧ v ≤ hi := by
  cases val with
  | none => simp [optBandStatus]
  | some v => by_cases h : lo ≤ v ∧ v ≤ hi <;> simp [optBandStatus, h, FactStatus.ofBool]

@[legal_auxiliary "可选自然数闭区间判定否定充要引理"]
theorem optBandStatus_neg (val : Option Nat) (lo hi : Nat) :
    optBandStatus val lo hi = .negated ↔ ∃ v, val = some v ∧ (v < lo ∨ hi < v) := by
  cases val with
  | none => simp [optBandStatus]
  | some v =>
    by_cases h : lo ≤ v ∧ v ≤ hi
    · have hnot : ¬ (v < lo ∨ hi < v) := by omega
      simp [optBandStatus, h, hnot, FactStatus.ofBool]
    · have hout : v < lo ∨ hi < v := by omega
      simp [optBandStatus, h, hout, FactStatus.ofBool]

/-- 可选正整数上界判定（含上限：`0 < v ∧ v ≤ hi`），适用于“以下”含本数口径罚款核验。 -/
@[legal_auxiliary "可选正整数含上限判定三值辅助函数"]
def optPosLeStatus (val : Option Nat) (hi : Nat) : FactStatus :=
  match val with
  | none => .undetermined
  | some v => FactStatus.ofBool (decide (0 < v ∧ v ≤ hi))

@[legal_auxiliary "可选正整数含上限判定成立充要引理"]
theorem optPosLeStatus_est (val : Option Nat) (hi : Nat) :
    optPosLeStatus val hi = .established ↔ ∃ v, val = some v ∧ 0 < v ∧ v ≤ hi := by
  cases val with
  | none => simp [optPosLeStatus]
  | some v => by_cases h : 0 < v ∧ v ≤ hi <;> simp [optPosLeStatus, h, FactStatus.ofBool]

@[legal_auxiliary "可选正整数含上限判定否定充要引理"]
theorem optPosLeStatus_neg (val : Option Nat) (hi : Nat) :
    optPosLeStatus val hi = .negated ↔ ∃ v, val = some v ∧ (v = 0 ∨ hi < v) := by
  cases val with
  | none => simp [optPosLeStatus]
  | some v =>
    by_cases h : 0 < v ∧ v ≤ hi
    · have hnot : ¬ (v = 0 ∨ hi < v) := by omega
      simp [optPosLeStatus, h, hnot, FactStatus.ofBool]
    · have hout : v = 0 ∨ hi < v := by omega
      simp [optPosLeStatus, h, hout, FactStatus.ofBool]

/-- 可选正整数严格上界判定（不含上限：`0 < v ∧ v < hi`），用于“以下”不含本数分档对照。 -/
@[legal_auxiliary "可选正整数严格上限判定三值辅助函数"]
def optPosLtStatus (val : Option Nat) (hi : Nat) : FactStatus :=
  match val with
  | none => .undetermined
  | some v => FactStatus.ofBool (decide (0 < v ∧ v < hi))

@[legal_auxiliary "可选正整数严格上限判定成立充要引理"]
theorem optPosLtStatus_est (val : Option Nat) (hi : Nat) :
    optPosLtStatus val hi = .established ↔ ∃ v, val = some v ∧ 0 < v ∧ v < hi := by
  cases val with
  | none => simp [optPosLtStatus]
  | some v => by_cases h : 0 < v ∧ v < hi <;> simp [optPosLtStatus, h, FactStatus.ofBool]

@[legal_auxiliary "可选正整数严格上限判定否定充要引理"]
theorem optPosLtStatus_neg (val : Option Nat) (hi : Nat) :
    optPosLtStatus val hi = .negated ↔ ∃ v, val = some v ∧ (v = 0 ∨ hi ≤ v) := by
  cases val with
  | none => simp [optPosLtStatus]
  | some v =>
    by_cases h : 0 < v ∧ v < hi
    · have hnot : ¬ (v = 0 ∨ hi ≤ v) := by omega
      simp [optPosLtStatus, h, hnot, FactStatus.ofBool]
    · have hout : v = 0 ∨ hi ≤ v := by omega
      simp [optPosLtStatus, h, hout, FactStatus.ofBool]

end CnLaw.Semantics.Administrative.MaritimeTrafficSafetyDisjoint
