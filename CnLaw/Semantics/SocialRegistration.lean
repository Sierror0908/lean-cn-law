import CnLaw.Kernel.Basic

/-!
《社会保险经办条例》第十条（国务院令第765号，2023-12-01 施行）
https://xzfg.moj.gov.cn/mobile/law/detail?LawID=1693

第二句只检查用人单位注销前的余额。第一句的办结期限独立适用于四类申请。
-/

namespace CnLaw.Semantics.SocialRegistration

/-- 拟注销前已经核定的未清余额，单位为分。 -/
structure Balances where
  contributions : Nat
  lateFees : Nat
  fines : Nat

inductive Request where
  | employerCancellation (beforeCancellation : Balances)
  | employerChange
  | individualCancellation
  | individualChange

inductive Settlement where
  | outsideScope
  | cleared
  | outstanding
  deriving Repr, DecidableEq

/-- 仅核验先结清义务，不推断申请是否受理或注销是否获准。 -/
def settlement : Request → Settlement
  | .employerCancellation b =>
    if b.contributions + b.lateFees + b.fines = 0 then .cleared else .outstanding
  | _ => .outsideScope

theorem outsideScope_iff (r : Request) :
    settlement r = .outsideScope ↔
      r = .employerChange ∨ r = .individualCancellation ∨ r = .individualChange := by
  cases r <;> simp [settlement] <;> split <;> simp

theorem cleared_iff (b : Balances) :
    settlement (.employerCancellation b) = .cleared ↔
      b.contributions = 0 ∧ b.lateFees = 0 ∧ b.fines = 0 := by
  simp [settlement, Nat.add_eq_zero_iff, and_assoc]

theorem outstanding_iff (b : Balances) :
    settlement (.employerCancellation b) = .outstanding ↔
      0 < b.contributions ∨ 0 < b.lateFees ∨ 0 < b.fines := by
  simp [settlement]
  omega

theorem oneFen_blocks (x y : Nat) :
    settlement (.employerCancellation ⟨1, x, y⟩) = .outstanding ∧
    settlement (.employerCancellation ⟨x, 1, y⟩) = .outstanding ∧
    settlement (.employerCancellation ⟨x, y, 1⟩) = .outstanding := by
  simp [outstanding_iff]

example : settlement (.employerCancellation ⟨0, 0, 10000⟩) = .outstanding := by decide
example : settlement (.employerCancellation ⟨0, 0, 0⟩) = .cleared := by decide

/-- 工作日数由外部自收到申请之日起核定，分别截至观察时或办结时。 -/
inductive Progress where
  | notReceived
  | pending (workdays : Nat)
  | completed (workdays : Nat)

inductive Timing where
  | notStarted
  | stillWithin
  | overdue
  | onTime
  | late
  deriving Repr, DecidableEq

def timing : Progress → Timing
  | .notReceived => .notStarted
  | .pending n => if n ≤ 10 then .stillWithin else .overdue
  | .completed n => if n ≤ 10 then .onTime else .late

def check (r : Request) (p : Progress) : Settlement × Timing :=
  (settlement r, timing p)

theorem notStarted_iff (r : Request) (p : Progress) :
    (check r p).2 = .notStarted ↔ p = .notReceived := by
  cases p <;> simp [check, timing] <;> split <;> simp

theorem within_limit (r : Request) (n : Nat) (h : n ≤ 10) :
    (check r (.pending n)).2 = .stillWithin ∧
    (check r (.completed n)).2 = .onTime := by
  simp [check, timing, h]

theorem past_limit (r : Request) (n : Nat) (h : 10 < n) :
    (check r (.pending n)).2 = .overdue ∧
    (check r (.completed n)).2 = .late := by
  simp [check, timing, Nat.not_le.mpr h]

theorem deadline_boundary (r : Request) :
    check r (.completed 10) = (settlement r, .onTime) ∧
    check r (.completed 11) = (settlement r, .late) := by
  exact ⟨rfl, rfl⟩

end CnLaw.Semantics.SocialRegistration
