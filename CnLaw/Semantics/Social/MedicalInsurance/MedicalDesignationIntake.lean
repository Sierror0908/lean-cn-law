import CnLaw.Kernel.Basic

/-!
国家医疗保障局令第2号《医疗机构医疗保障定点管理暂行办法》第8、9条
（2021-02-01施行）。https://www.nhsa.gov.cn/art/2021/1/8/art_37_4243.html
只核对期限。第12条排除事由、地方细则及期间起止由外部查明。
-/
namespace CnLaw.Semantics.MedicalDesignationIntake

inductive Intake where
  | refuse
  | acceptImmediately
  | acceptImmediatelyAndNotify
  deriving DecidableEq, Repr

def intake (excluded incomplete : Bool) : Intake :=
  if excluded then .refuse
  else if incomplete then .acceptImmediatelyAndNotify else .acceptImmediately

theorem excluded_refused (i : Bool) : intake true i = .refuse := rfl

theorem immediate (i : Bool) :
    intake false i = (if i then .acceptImmediatelyAndNotify else .acceptImmediately) ∧
    intake false i ≠ .refuse := by cases i <;> decide

/-- 仅核对须补件时已发出的告知。工作日从收到材料起计，一次告知全部所缺内容。 -/
def noticeOK (workingDays : Nat) (allAtOnce : Bool) : Bool :=
  allAtOnce && decide (workingDays ≤ 5)

theorem notice_iff (d : Nat) (once : Bool) :
    noticeOK d once = true ↔ once = true ∧ d ≤ 5 := by simp [noticeOK]

/-- 已受理。仅输入同一尺度下可精确相减的完整月，补件时间仅含机构补充材料的净占时。 -/
def netMonths (elapsed supplement : Nat) : Option Nat :=
  if supplement ≤ elapsed then some (elapsed - supplement) else none

def withinLimit (elapsed supplement : Nat) : Option Bool :=
  (netMonths elapsed supplement).map fun n => decide (n ≤ 3)

theorem invalid_iff (e s : Nat) :
    withinLimit e s = none ↔ e < s := by
  unfold withinLimit netMonths
  split <;> simp <;> omega

theorem net_iff (e s n : Nat) :
    netMonths e s = some n ↔ e = s + n := by
  unfold netMonths
  split <;> simp <;> omega

theorem timely_iff (e s : Nat) :
    withinLimit e s = some true ↔ s ≤ e ∧ e ≤ s + 3 := by
  unfold withinLimit netMonths
  split <;> simp <;> omega

theorem overdue_iff (e s : Nat) :
    withinLimit e s = some false ↔ s + 3 < e := by
  unfold withinLimit netMonths
  split <;> simp <;> omega

theorem exact_limit (s : Nat) :
    netMonths (s + 3) s = some 3 ∧ withinLimit (s + 3) s = some true ∧
    withinLimit (s + 4) s = some false := by
  rw [net_iff, timely_iff, overdue_iff]
  omega

/-- 初评不合格后。未送达与已送达但整改时间为零分开。 -/
inductive Correction where
  | unserved
  | served (monthsOfCorrectionSinceService : Nat)
  deriving Repr

def mayReassess : Correction → Bool
  | .unserved => false
  | .served m => decide (3 ≤ m)

theorem reassess_iff (c : Correction) :
    mayReassess c = true ↔ ∃ m, c = .served m ∧ 3 ≤ m := by
  cases c <;> simp [mayReassess]

inductive Stage where
  | initialPass
  | initialFailure (correction : Correction)
  | reassessedPass (correction : Correction)
  | reassessedFailure (correction : Correction) (monthsFromVerifiedBarStart : Nat)

/-- 只问第9条一年禁申期是否仍在持续。过早复评的记录不作推断。
禁申起点须另行核定，整年届满对应第12个完整月届满。 -/
def barred : Stage → Option Bool
  | .initialPass | .initialFailure _ => some false
  | .reassessedPass c => if mayReassess c then some false else none
  | .reassessedFailure c n => if mayReassess c then some (decide (n < 12)) else none

theorem initial_no_bar (c : Correction) :
    barred .initialPass = some false ∧ barred (.initialFailure c) = some false := by
  exact ⟨rfl, rfl⟩

theorem premature_iff (c : Correction) (n : Nat) :
    (barred (.reassessedPass c) = none ↔ mayReassess c = false) ∧
    (barred (.reassessedFailure c n) = none ↔ mayReassess c = false) := by
  cases h : mayReassess c <;> simp [barred, h]

theorem pass_iff (c : Correction) :
    barred (.reassessedPass c) = some false ↔ mayReassess c = true := by
  cases h : mayReassess c <;> simp [barred, h]

theorem barred_iff (stage : Stage) :
    barred stage = some true ↔
      ∃ m n, stage = .reassessedFailure (.served m) n ∧ 3 ≤ m ∧ n < 12 := by
  cases stage with
  | reassessedFailure c n => cases c <;> simp [barred, mayReassess, and_assoc]
  | reassessedPass c => cases h : mayReassess c <;> simp [barred, h]
  | _ => simp [barred]

theorem expired_iff (c : Correction) (n : Nat) :
    barred (.reassessedFailure c n) = some false ↔ mayReassess c = true ∧ 12 ≤ n := by
  cases h : mayReassess c <;> simp [barred, h]

theorem bar_boundary (m : Nat) (h : 3 ≤ m) :
    barred (.reassessedFailure (.served m) 11) = some true ∧
    barred (.reassessedFailure (.served m) 12) = some false := by
  simp [barred, mayReassess, h]

example : netMonths 4 1 = some 3 ∧ withinLimit 4 1 = some true ∧
    mayReassess (.served 3) = true ∧
    barred (.reassessedFailure (.served 3) 11) = some true := by decide

def demoOutput : IO Unit := do
  IO.println s!"医保定点：4个月扣补件1个月，净月数 {netMonths 4 1}，期限内 {withinLimit 4 1}"
  IO.println s!"送达后整改满3个月可再评 {mayReassess (.served 3)}，复评仍不合格且禁申满11个月仍受限 {barred (.reassessedFailure (.served 3) 11)}"

end CnLaw.Semantics.MedicalDesignationIntake
