import Std

/-!
《深圳市员工工资支付条例》（2025 年第四次修正）第十三条。
逐项输入已核定的应付工资余额。适用范围、劳动关系依法解除或终止、
支付周期与一个月的比较、约定日合规性均由外部核实。见 corpus/shenzhen_wage_payment.md。
-/
namespace CnLaw.Semantics.ShenzhenWagePayment

/-- 只接受已知的正支付周期，不把一个月固定为若干日。 -/
inductive Cycle where
  | shorter
  | month
  | longer
  deriving DecidableEq

inductive Settlement where
  /-- 自劳动关系依法解除或者终止之日起三个工作日内一次付清。 -/
  | mustPayOnceWithinThreeWorkingDays (fen : Nat)
  /-- 可以在约定的支付日期支付。 -/
  | mayPayOnAgreedDate (fen : Nat)
  deriving Repr

/-- none 表示不能据此给出结论，不免除工资债务。第十条禁止长周期加班工资。 -/
def settle (coveredLawfulExit : Bool) (cycle : Cycle) (overtime validAgreedDate : Bool)
    (fen : Nat) : Option Settlement :=
  if !coveredLawfulExit || fen == 0 then none
  else if cycle ≠ .longer then some (.mustPayOnceWithinThreeWorkingDays fen)
  else if !overtime && validAgreedDate then some (.mayPayOnAgreedDate fen)
  else none

theorem lumpSum_iff (exit : Bool) (c : Cycle) (ot date : Bool) (due paid : Nat) :
    settle exit c ot date due = some (.mustPayOnceWithinThreeWorkingDays paid) ↔
      exit = true ∧ 0 < due ∧ (c = .shorter ∨ c = .month) ∧ paid = due := by
  cases c <;> simp [settle] <;> grind

theorem agreedDate_iff (exit : Bool) (c : Cycle) (ot date : Bool) (due paid : Nat) :
    settle exit c ot date due = some (.mayPayOnAgreedDate paid) ↔
      exit = true ∧ 0 < due ∧ c = .longer ∧ ot = false ∧ date = true ∧ paid = due := by
  cases c <;> simp [settle] <;> grind

theorem unresolved_iff (exit : Bool) (c : Cycle) (ot date : Bool) (due : Nat) :
    settle exit c ot date due = none ↔
      exit = false ∨ due = 0 ∨ (c = .longer ∧ (ot = true ∨ date = false)) := by
  cases c <;> simp [settle] <;> grind

/-- 工作日计数由外部提供，0 允许离职当日结清。 -/
def meetsLumpSum (exit : Bool) (c : Cycle) (ot date : Bool)
    (due paid transfers elapsedWorkingDays : Nat) : Bool :=
  match settle exit c ot date due with
  | some (.mustPayOnceWithinThreeWorkingDays due) =>
      paid == due && transfers == 1 && elapsedWorkingDays ≤ 3
  | _ => false

theorem meetsLumpSum_iff (exit : Bool) (c : Cycle) (ot date : Bool)
    (due paid transfers days : Nat) :
    meetsLumpSum exit c ot date due paid transfers days = true ↔
      exit = true ∧ 0 < due ∧ (c = .shorter ∨ c = .month) ∧
        paid = due ∧ transfers = 1 ∧ days ≤ 3 := by
  have h := lumpSum_iff exit c ot date due paid
  unfold meetsLumpSum
  split <;> simp_all <;> grind

theorem monthlyAndQuarterly :
    settle true .month false true 800000 = some (.mustPayOnceWithinThreeWorkingDays 800000) ∧
    settle true .longer false true 300000 = some (.mayPayOnAgreedDate 300000) := by
  constructor <;> rfl

def demoOutput : IO Unit := do
  IO.println "《深圳市员工工资支付条例》第十三条（分）"
  IO.println s!"    月薪 {repr (settle true .month false true 800000)}，季度工资项目 {repr (settle true .longer false true 300000)}"

end CnLaw.Semantics.ShenzhenWagePayment
