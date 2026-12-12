import CnLaw.Generated.CivilCommercial.EnterpriseBankruptcyLaw

/-!
《企业破产法》（2007 年 6 月 1 日起施行）第 72–74 条。
只比较财产管理和营业经营职权。接管事实在自行管理生效前取值，输出移交义务而非履行结果。
-/
namespace CnLaw.Semantics.ReorganizationManagement

open CnLaw.Generated.EnterpriseBankruptcyLaw

theorem provisions_live :
    sec_72.live "1" ∧ sec_73.live "1" ∧ sec_73.live "2" ∧ sec_74.live "1" := by
  decide

/-- Status of the debtor's own application. Only an operative court approval
activates supervised self-management. Unknown facts must be resolved externally. -/
inductive Application where
  | absent | pending | refused | approved | terminated
  deriving DecidableEq, Repr

/-- The administrator retains supervision in the second branch. -/
inductive Authority where
  | administrator
  | supervisedDebtor (handoverRequired : Bool)
  deriving DecidableEq, Repr

structure Allocation where
  authority : Authority
  /-- Debtor's management personnel handling operations under Art. 74.
  An empty list need not mean that business has ceased. -/
  operationsTeam : List Nat
  deriving DecidableEq, Repr

/-- Input IDs record appointments of the debtor's management personnel by
the administrator. Only show them in the capacity recognized by Art. 74.
No conclusion about continued employment under another basis. -/
def allocate (inPeriod : Bool) (app : Application) (takenOver : Bool)
    (appointments : List Nat) : Option Allocation :=
  if !inPeriod then none
  else if app = .approved then some ⟨.supervisedDebtor takenOver, []⟩
  else some ⟨.administrator, appointments⟩

theorem outside_iff (p a t xs) :
    allocate p a t xs = none ↔ p = false := by
  cases p <;> simp [allocate] <;> split <;> simp

theorem administrator_iff (p a t xs ys) :
    allocate p a t xs = some ⟨.administrator, ys⟩ ↔
      p = true ∧ a ≠ .approved ∧ xs = ys := by
  cases p <;> by_cases h : a = .approved <;> simp [allocate, h]

theorem supervised_iff (p a t xs due ys) :
    allocate p a t xs = some ⟨.supervisedDebtor due, ys⟩ ↔
      p = true ∧ a = .approved ∧ t = due ∧ [] = ys := by
  cases p <;> by_cases h : a = .approved <;> simp [allocate, h]

/-- Replacing the whole roster, including adding or removing everyone,
preserves both authority and the transfer obligation. -/
theorem appointments_preserve_authority (p a t xs ys) :
    (allocate p a t xs).map Allocation.authority =
    (allocate p a t ys).map Allocation.authority := by
  cases p <;> by_cases h : a = .approved <;> simp [allocate, h]

/-- Comparing cases with and without effective approval a prior takeover matters for handover only. -/
theorem approval_contrast (a t xs) (h : a ≠ Application.approved) :
    allocate true a t xs = some ⟨.administrator, xs⟩ ∧
    allocate true .approved t xs = some ⟨.supervisedDebtor t, []⟩ :=
  ⟨(administrator_iff ..).2 ⟨rfl, h, rfl⟩, rfl⟩

example : allocate true .refused true [1] = some ⟨.administrator, [1]⟩ := rfl
example : allocate true .approved true [1] = some ⟨.supervisedDebtor true, []⟩ := rfl

end CnLaw.Semantics.ReorganizationManagement
