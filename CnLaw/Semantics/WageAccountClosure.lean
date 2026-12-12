import Lean

/-!
《保障农民工工资支付条例》（国务院令第724号，2020年5月1日起施行）
第27条第2款的完工路径。配套核对限人社部发〔2021〕53号第9、10条适用时。
仅输入同一工程、单独专户和已核定的事实，未知事实不得按否或零填入。
-/
namespace CnLaw.Semantics.WageAccountClosure

/-- 天数仅计总包对本项目无欠薪情况的有效公示整日。 -/
structure Project where
  completed : Bool
  arrearsFen : Nat
  noticeDays : Nat

/-- 条例层面的申请资格，不表示银行已办理。 -/
def mayApply (p : Project) : Bool :=
  p.completed && p.arrearsFen == 0 && p.noticeDays >= 30

/-- 第10条前两项。第（三）项的其他欠薪已计入项目欠薪总额。 -/
structure Disputes where
  arrearsCaseBeingHandled : Bool
  workerSeekingWageArbitration : Bool
  workerBringingWageSuit : Bool

def barred (p : Project) (d : Disputes) : Bool :=
  d.arrearsCaseBeingHandled || d.workerSeekingWageArbitration ||
    d.workerBringingWageSuit || p.arrearsFen != 0

/-- 同时核对第9条向项目所在地人社部门、相关行业工程建设主管部门出具承诺书
及第10条禁令。不推定承诺书与申请的先后顺序或监管部门已通知银行。 -/
def checksPass (p : Project) (d : Disputes) (pledgedToBoth : Bool) : Bool :=
  mayApply p && pledgedToBoth && !barred p d

inductive Allocation where
  | undetermined
  | generalContractor (fen : Nat)
  deriving DecidableEq, Repr

/-- 撤销办结是外部事实。未办结时此入口不判断余额归属或支取权限。 -/
def balanceOnClosure (closed : Bool) (balanceFen : Nat) : Allocation :=
  if closed then .generalContractor balanceFen else .undetermined

theorem mayApply_iff (p : Project) :
    mayApply p = true ↔ p.completed = true ∧ p.arrearsFen = 0 ∧ 30 ≤ p.noticeDays := by
  simp [mayApply, and_assoc]

theorem blocked_iff (p : Project) :
    mayApply p = false ↔ p.completed = false ∨ 0 < p.arrearsFen ∨ p.noticeDays < 30 := by
  rw [← Bool.not_eq_true, mayApply_iff]
  cases h : p.completed <;> simp <;> omega

theorem notice_boundary (days : Nat) :
    mayApply ⟨true, 0, days⟩ = true ↔ 30 ≤ days := by
  simp [mayApply_iff]

theorem last_day_step (completed : Bool) (arrears : Nat) :
    mayApply ⟨completed, arrears, 29⟩ = false ∧
    (mayApply ⟨completed, arrears, 30⟩ = true ↔ completed = true ∧ arrears = 0) := by
  simp [mayApply]

theorem one_fen_blocks (completed : Bool) (days : Nat) :
    mayApply ⟨completed, 1, days⟩ = false := by simp [mayApply]

theorem barred_iff (p : Project) (d : Disputes) :
    barred p d = true ↔ d.arrearsCaseBeingHandled = true ∨
      d.workerSeekingWageArbitration = true ∨ d.workerBringingWageSuit = true ∨
      0 < p.arrearsFen := by
  simp [barred, or_assoc, Nat.pos_iff_ne_zero]

theorem checksPass_iff (p : Project) (d : Disputes) (pledged : Bool) :
    checksPass p d pledged = true ↔ mayApply p = true ∧ pledged = true ∧
      barred p d = false := by
  simp [checksPass, and_assoc]

theorem pending_case_blocks (p : Project) (d : Disputes) (pledged : Bool)
    (h : d.arrearsCaseBeingHandled = true) : checksPass p d pledged = false := by
  simp [checksPass, barred, h]

theorem clear_project (days : Nat) :
    checksPass ⟨true, 0, days⟩ ⟨false, false, false⟩ true = true ↔ 30 ≤ days := by
  simp [checksPass_iff, notice_boundary, barred]

theorem allocation_iff (closed : Bool) (balance amount : Nat) :
    balanceOnClosure closed balance = .generalContractor amount ↔
      closed = true ∧ balance = amount := by
  cases closed <;> simp [balanceOnClosure]

theorem undetermined_iff (closed : Bool) (balance : Nat) :
    balanceOnClosure closed balance = .undetermined ↔ closed = false := by
  cases closed <;> simp [balanceOnClosure]

theorem small_balances (closed : Bool) :
    (balanceOnClosure closed 0 = .generalContractor 0 ↔ closed = true) ∧
    (balanceOnClosure closed 1 = .generalContractor 1 ↔ closed = true) := by
  simp [allocation_iff]

end CnLaw.Semantics.WageAccountClosure
