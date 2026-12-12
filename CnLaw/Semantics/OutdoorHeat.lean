import Std

/-!
《防暑降温措施管理办法》第八条第（一）项、第二十四条。
仅判断适用该办法的室外露天作业排班限制。例外指因人身财产安全和公众利益
需要紧急处理，须由外部核实。气温按十分之一摄氏度输入，允许负值。
-/

namespace CnLaw.Semantics.OutdoorHeat

/-- 仅在地市级以上气象主管部门所属气象台当日发布的预报已核实时填入日最高气温。
缺报、来源或日期不符、仅有实测值均用 unverified。 -/
inductive Forecast where
  | unverified
  | verified (tenths : Int)

inductive Rule where
  | pending
  | emergencyException
  | belowThreshold
  | shortenAndNoOvertime
  | limited
  | stop
  deriving DecidableEq, Repr

/-- 已确认例外时无需再查气温。未知例外事实不能按普通排班处理。 -/
def rule (forecast : Forecast) (emergency : Option Bool) : Rule :=
  match emergency, forecast with
  | some true, _ => .emergencyException
  | some false, .verified t =>
    if 400 ≤ t then .stop
    else if 370 ≤ t then .limited
    else if 350 ≤ t then .shortenAndNoOvertime
    else .belowThreshold
  | _, _ => .pending

theorem pending_iff (f : Forecast) (e : Option Bool) :
    rule f e = .pending ↔ e = none ∨ (e = some false ∧ f = .unverified) := by
  cases f <;> cases e with
  | none => simp [rule]
  | some b => cases b <;> simp [rule] <;> (repeat' split) <;> simp

theorem exception_iff (f : Forecast) (e : Option Bool) :
    rule f e = .emergencyException ↔ e = some true := by
  cases f <;> cases e with
  | none => simp [rule]
  | some b => cases b <;> simp [rule] <;> (repeat' split) <;> simp

theorem below_iff (t : Int) :
    rule (.verified t) (some false) = .belowThreshold ↔ t < 350 := by
  simp only [rule]
  (repeat' split) <;> simp <;> omega

theorem shorten_iff (t : Int) :
    rule (.verified t) (some false) = .shortenAndNoOvertime ↔ 350 ≤ t ∧ t < 370 := by
  simp only [rule]
  (repeat' split) <;> simp <;> omega

theorem limited_iff (t : Int) :
    rule (.verified t) (some false) = .limited ↔ 370 ≤ t ∧ t < 400 := by
  simp only [rule]
  (repeat' split) <;> simp <;> omega

theorem stop_iff (t : Int) :
    rule (.verified t) (some false) = .stop ↔ 400 ≤ t := by
  simp only [rule]
  (repeat' split) <;> simp <;> omega

/-- 针对同一劳动者、同一日，按精确秒数表达累计时间。
连续作业上限及最高气温时段由外部核定，不预设具体时刻。 -/
structure Schedule where
  outdoorSeconds : Nat
  shortenedByRotationOrSimilar : Prop
  overtimeAssigned : Prop
  withinNationalContinuousLimit : Prop
  avoidsHottestThreeHours : Prop

/-- 只对普通情形的已核实预报展开本项义务，低于起点不据此推断整体合法。 -/
def meetsItem (t : Int) (s : Schedule) : Prop :=
  match rule (.verified t) (some false) with
  | .stop => s.outdoorSeconds = 0
  | .limited => s.outdoorSeconds ≤ 6 * 3600 ∧ s.withinNationalContinuousLimit ∧
      s.avoidsHottestThreeHours
  | .shortenAndNoOvertime => s.shortenedByRotationOrSimilar ∧ ¬ s.overtimeAssigned
  | .belowThreshold => True
  | .pending | .emergencyException => False

theorem rotation_requirements (t : Int) (h : 350 ≤ t ∧ t < 370) (s : Schedule) :
    meetsItem t s ↔ s.shortenedByRotationOrSimilar ∧ ¬ s.overtimeAssigned := by
  simp [meetsItem, (shorten_iff t).mpr h]

theorem limited_requirements (t : Int) (h : 370 ≤ t ∧ t < 400) (s : Schedule) :
    meetsItem t s ↔ s.outdoorSeconds ≤ 21600 ∧ s.withinNationalContinuousLimit ∧
      s.avoidsHottestThreeHours := by
  simp [meetsItem, (limited_iff t).mpr h]

theorem stop_requires_zero (t : Int) (h : 400 ≤ t) (s : Schedule) :
    meetsItem t s ↔ s.outdoorSeconds = 0 := by
  simp [meetsItem, (stop_iff t).mpr h]

theorem boundary_399_400 (s : Schedule) :
    (meetsItem 399 s ↔ s.outdoorSeconds ≤ 21600 ∧ s.withinNationalContinuousLimit ∧
      s.avoidsHottestThreeHours) ∧ (meetsItem 400 s ↔ s.outdoorSeconds = 0) :=
  ⟨limited_requirements 399 (by decide) s, stop_requires_zero 400 (by decide) s⟩

end CnLaw.Semantics.OutdoorHeat
