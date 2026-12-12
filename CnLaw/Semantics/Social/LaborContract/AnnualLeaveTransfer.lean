import CnLaw.Semantics.Social.LaborContract.AnnualLeave

/-!
# 企业职工平年内更换单位的年休假对账

《职工带薪年休假条例》第2–4条、《企业职工带薪年休假实施办法》第3–5、7、8、12、13条。
《条例》自2008年1月1日施行，《办法》自2008年9月18日施行。比较限两项均适用的完整平年。
连续工作资格可跨单位，累计时间含依法视同工作的期间。调用方核定普通企业职工身份、
适用年度、期间与证据。这里只计算全年档位、离职计薪天数和新单位折算天数。
实际休假、工资金额、较优约定及跨年度调整须另行核定。余数承接仅供制度比较。
-/

namespace CnLaw.Semantics.AnnualLeaveTransfer

structure Service where
  /-- 已核实与资格有关的连续工作期间，不限于本单位。 -/
  continuousMonths : Nat
  creditedMonths : Nat
  /-- 当年适用的法定排除经核定为有或无；含《实施办法》第8条的跨年事实。 -/
  excludedThisYear : Option Bool
  deriving Repr

/-- 累计工龄在已满足连续工作资格时对应的整年档位。 -/
def bandDays (creditedMonths : Nat) : Nat :=
  if creditedMonths < 120 then 5 else if creditedMonths < 240 then 10 else 15

/-- 对已满足连续工龄资格者，识别《条例》第4条当年出现的五项情形。事假仅计按规定不扣薪的天数，病假以法定月数输入。
寒暑假输入为依法享受的实际天数。先休年假后出现法定情形时还须按《办法》第8条核定年度。 -/
def art4Circumstances (creditedMonths vacationDays paidPersonalDays sickMonths : Nat) : Bool :=
  let sickLimit := if creditedMonths < 120 then 2 else if creditedMonths < 240 then 3 else 4
  decide (bandDays creditedMonths < vacationDays ∨ 20 ≤ paidPersonalDays ∨ sickLimit ≤ sickMonths)

/-- 法定整年基准；不一致的工龄或符合资格但排除事实未核定返回 none。 -/
def statutoryDays (s : Service) : Option Nat :=
  if s.creditedMonths < s.continuousMonths then none
  else if s.continuousMonths < 12 then some 0
  else s.excludedThisYear.map fun excluded => if excluded then 0 else bandDays s.creditedMonths

theorem statutory_days_eligible (c total : Nat) (hc : 12 ≤ c) (ht : c ≤ total) :
    statutoryDays ⟨c, total, some false⟩ = some (bandDays total) := by
  simp [statutoryDays, Nat.not_lt_of_ge hc, Nat.not_lt_of_ge ht]

theorem uncertain_or_inconsistent (c total : Nat) (excluded : Option Bool) :
    (total < c → statutoryDays ⟨c, total, excluded⟩ = none) ∧
    (12 ≤ c → statutoryDays ⟨c, total, none⟩ = none) := by
  constructor
  · intro h; simp [statutoryDays, h]
  · intro h; simp [statutoryDays, Nat.not_lt_of_ge h]

theorem ineligible_or_excluded (c total : Nat) (ht : c ≤ total) (e : Option Bool) :
    (c < 12 → statutoryDays ⟨c, total, e⟩ = some 0) ∧
    statutoryDays ⟨c, total, some true⟩ = some 0 := by
  by_cases h : c < 12 <;> simp [statutoryDays, h, Nat.not_lt_of_ge ht]

theorem service_and_exclusion_edges :
    ([11, 12, 119, 120, 239, 240].map fun m => statutoryDays ⟨m, m, some false⟩) =
       [some 0, some 5, some 5, some 10, some 10, some 15] ∧
    art4Circumstances 120 10 19 2 = false ∧ art4Circumstances 120 11 0 0 = true ∧
    art4Circumstances 120 0 20 0 = true ∧ art4Circumstances 119 0 0 2 = true ∧
    art4Circumstances 120 0 0 3 = true ∧ art4Circumstances 240 0 0 3 = false ∧
    art4Circumstances 240 0 0 4 = true := by decide

structure Comparison where
  formerWhole : Nat
  /-- 离职时应另付未休假报酬的整天数；已安排的超额天数不收回。 -/
  formerPayDays : Nat
  newWhole : Nat
  /-- 分母365，分子严格小于365。 -/
  formerRemainder : Nat
  /-- 仅在假设方案中，把前段余数一次性计入后段后的整天数。 -/
  newWithCarry : Nat
  deriving DecidableEq, Repr

/-- 同一平年只有一个换单位日，后段用补集构造。分子以1/365天为单位。
该入口对照普通法定档位；档位年内不变、两段无缝覆盖全年、无其他折抵由调用方确认。 -/
def compareSplit (quota elapsed arranged : Nat) : Option Comparison :=
  if (quota = 5 ∨ quota = 10 ∨ quota = 15) ∧ 0 < elapsed ∧ elapsed < 365 then
    let old := elapsed * quota
    let next := (365 - elapsed) * quota
    some ⟨old / 365, old / 365 - arranged, next / 365, old % 365, (next + old % 365) / 365⟩
  else none

/-- s 的工龄取年初，排除事实取适用年度；年末工龄来自已经核实的记录。
工龄不得倒退，年内连续覆盖时按非递减的累计工龄核对全年度档位。 -/
def compareForService (s : Service) (yearEndMonths elapsed arranged : Nat) : Option Comparison :=
  if s.creditedMonths ≤ yearEndMonths ∧ bandDays s.creditedMonths = bandDays yearEndMonths then
    (statutoryDays s).bind fun quota => compareSplit quota elapsed arranged
  else none

theorem invalid_or_changed_band (s : Service) (last d arranged : Nat)
    (h : last < s.creditedMonths ∨ bandDays s.creditedMonths ≠ bandDays last) :
    compareForService s last d arranged = none := by
  unfold compareForService
  split <;> simp_all <;> omega

theorem split_none_iff (q d used : Nat) :
    compareSplit q d used = none ↔
      ¬ ((q = 5 ∨ q = 10 ∨ q = 15) ∧ 0 < d ∧ d < 365) := by
  unfold compareSplit
  split <;> simp_all

private theorem segment_credits (q d : Nat) (h : d ≤ 365) :
    d * q + (365 - d) * q = 365 * q := by
  rw [← Nat.add_mul, Nat.add_sub_of_le h]

/-- 现行独立折算只有两种结果；是否整除精确刻画少一天的全部切分点。 -/
theorem separate_floors (q d used : Nat) (x : Comparison) (h : compareSplit q d used = some x) :
    x.formerWhole + x.newWhole = if x.formerRemainder = 0 then q else q - 1 := by
  unfold compareSplit at h
  split at h
  next valid =>
    cases h
    have total := segment_credits q d (Nat.le_of_lt valid.2.2)
    dsimp
    split <;> omega
  next => contradiction

/-- 三个法定档位与365的最大公因数均为5，保全的切分恰逢73的整倍数。 -/
theorem exact_cut_all_bands (q d used : Nat) (x : Comparison)
    (h : compareSplit q d used = some x) :
    x.formerWhole + x.newWhole = q ↔ d % 73 = 0 := by
  have formula := separate_floors q d used x h
  unfold compareSplit at h
  split at h
  next valid =>
    cases h
    rcases valid.1 with rfl | rfl | rfl <;> dsimp at formula ⊢ <;> split at formula <;> omega
  next => contradiction

/-- 把前段分子分解为整天和严格不足一天的余额。后段仅接收这份余额一次，
原单位折算整天 formerWhole 加后段假设整天 newWithCarry 恰为全年档位。
原单位已多安排的天数仍保留；此等式不约束实际休假总数或工资支付总数。 -/
theorem carry_conserves (q d used : Nat) (x : Comparison) (h : compareSplit q d used = some x) :
    365 * x.formerWhole + x.formerRemainder = d * q ∧
    x.formerRemainder < 365 ∧ x.formerWhole + x.newWithCarry = q := by
  unfold compareSplit at h
  split at h
  next valid =>
    cases h
    have total := segment_credits q d (Nat.le_of_lt valid.2.2)
    dsimp
    omega
  next => contradiction

theorem no_clawback (q d arranged : Nat) (x : Comparison) (h : compareSplit q d arranged = some x) :
    arranged + x.formerPayDays = max arranged x.formerWhole := by
  unfold compareSplit at h
  split at h
  · cases h; dsimp; omega
  · contradiction

/-- 151/214 为原议题的假设事实；同组日期在三个档位给出三个不同的工资与休假基数。 -/
theorem two_employer_examples :
    compareForService ⟨12, 60, some false⟩ 71 151 2 = some ⟨2, 0, 2, 25, 3⟩ ∧
    compareForService ⟨12, 120, some false⟩ 131 151 2 = some ⟨4, 2, 5, 50, 6⟩ ∧
    compareForService ⟨12, 240, some false⟩ 251 151 8 = some ⟨6, 0, 8, 75, 9⟩ ∧
    compareSplit 5 146 2 = some ⟨2, 0, 3, 0, 3⟩ ∧
    compareForService ⟨12, 119, some false⟩ 130 151 2 = none := by decide

/-- Agree with the existing statutory calculation on both sides of the transfer. -/
theorem agrees_with_annual_leave (band : AnnualLeave.AnnualLeaveBand) (d used : Nat)
    (positive : 0 < d) (within : d < 365) :
    (compareSplit band.days d used).map (fun x => (x.formerWhole, x.formerPayDays, x.newWhole)) =
      some (AnnualLeave.proratedDays d band, AnnualLeave.terminationPayDays d band used,
        AnnualLeave.proratedDays (365 - d) band) := by
  cases band <;> simp [compareSplit, AnnualLeave.proratedDays, AnnualLeave.terminationPayDays,
    AnnualLeave.AnnualLeaveBand.days, positive, within]

end CnLaw.Semantics.AnnualLeaveTransfer
