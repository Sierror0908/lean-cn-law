import CnLaw.Kernel.Basic

/-!
# 企业职工同年度换单位的年休假折算

《职工带薪年休假条例》第3条（国务院令第514号，2008年1月1日起施行）规定全年档位。
《企业职工带薪年休假实施办法》第5、12条（人力资源和社会保障部令第1号，
2008年9月18日起施行）分别规定入职年休假与离职未休年休假计薪天数。
资格、法定例外、实际安排及高于法定标准的约定须按事实核定。
-/

namespace CnLaw.Semantics.AnnualLeave

/-- 《条例》第3条的全年档位，由已核定的累计工作时间选定。 -/
inductive AnnualLeaveBand where
  | five
  | ten
  | fifteen

def AnnualLeaveBand.days : AnnualLeaveBand → Nat
  | .five => 5
  | .ten => 10
  | .fifteen => 15

/-- 《实施办法》第5条的整天数。输入为核定的本单位剩余日历天数，分母固定为365。 -/
def proratedDays (calendarDays : Nat) (band : AnnualLeaveBand) : Nat :=
  calendarDays * band.days / 365

/-- 《实施办法》第12条的未休年休假计薪天数。已安排天数过多时差额记零。 -/
def terminationPayDays (elapsedDays : Nat) (band : AnnualLeaveBand) (arrangedDays : Nat) : Nat :=
  proratedDays elapsedDays band - arrangedDays

/-- 先取整再扣除整天，与在精确分子上先扣除再取整等价。 -/
theorem termination_pay_exact (elapsedDays arrangedDays : Nat) (band : AnnualLeaveBand) :
    terminationPayDays elapsedDays band arrangedDays =
      (elapsedDays * band.days - arrangedDays * 365) / 365 := by
  unfold terminationPayDays proratedDays
  omega

/-- 已安排天数达到折算整天数时，离职结算的计薪天数恰为零。 -/
theorem termination_pay_zero_iff (elapsedDays arrangedDays : Nat) (band : AnnualLeaveBand) :
    terminationPayDays elapsedDays band arrangedDays = 0 ↔
      proratedDays elapsedDays band ≤ arrangedDays := by
  unfold terminationPayDays
  omega

/-- 计薪天数加已安排天数保留已安排的超额天数，且补齐应折算的整天数。 -/
theorem termination_accounted_days (elapsedDays arrangedDays : Nat) (band : AnnualLeaveBand) :
    arrangedDays + terminationPayDays elapsedDays band arrangedDays =
      max arrangedDays (proratedDays elapsedDays band) := by
  unfold terminationPayDays
  omega

/-- 平年全年落在同一单位时，折算不改变全年档位。 -/
theorem full_common_year (band : AnnualLeaveBand) : proratedDays 365 band = band.days := by
  cases band <;> decide

/-- 平年连续就业且只换一次单位。在5天档，只有73日的整倍数切分能保留5个折算整天。 -/
theorem five_day_band_split (elapsedDays : Nat) (positive : 0 < elapsedDays)
    (beforeYearEnd : elapsedDays < 365) :
    proratedDays elapsedDays .five + proratedDays (365 - elapsedDays) .five =
      if elapsedDays % 73 = 0 then 5 else 4 := by
  simp only [proratedDays, AnnualLeaveBand.days]
  split <;> omega

/-- 平年的364个有效切分点中，恰有以下四个保留5个折算整天。 -/
theorem five_day_band_exact_cuts (elapsedDays : Nat) (positive : 0 < elapsedDays)
    (beforeYearEnd : elapsedDays < 365) :
    proratedDays elapsedDays .five + proratedDays (365 - elapsedDays) .five = 5 ↔
      elapsedDays = 73 ∨ elapsedDays = 146 ∨ elapsedDays = 219 ∨ elapsedDays = 292 := by
  rw [five_day_band_split elapsedDays positive beforeYearEnd]
  split <;> omega

/-- 当原单位恰好安排其折算整天数时无需另付未休假报酬。新单位也安排其折算整天数时，
两单位的安排量满足同一切分规律。实际休了多少天由事实确定。 -/
theorem five_day_band_split_when_full_prorated_leave (elapsedDays oldArranged : Nat)
    (positive : 0 < elapsedDays) (beforeYearEnd : elapsedDays < 365)
    (oldFull : oldArranged = proratedDays elapsedDays .five) :
    terminationPayDays elapsedDays .five oldArranged = 0 ∧
      oldArranged + proratedDays (365 - elapsedDays) .five =
        if elapsedDays % 73 = 0 then 5 else 4 := by
  subst oldArranged
  exact ⟨(termination_pay_zero_iff elapsedDays _ .five).2 (Nat.le_refl _),
    five_day_band_split elapsedDays positive beforeYearEnd⟩

/-- Issue 170 的平年算例。原单位已安排两天，新单位折算两天。 -/
theorem split_151_214 :
    proratedDays 151 .five = 2 ∧ terminationPayDays 151 .five 2 = 0 ∧
      proratedDays 214 .five = 2 := by decide

end CnLaw.Semantics.AnnualLeave
