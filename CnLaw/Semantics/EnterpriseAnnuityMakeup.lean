import Init.Omega

/-!
# 企业年金恢复缴费后的补缴上限

《企业年金办法》（人力资源社会保障部、财政部令第36号，2018年2月1日起施行）
第16条。限已依法中止、原因消失且企业和职工已恢复缴费的场景。补缴可选。
只核验两项累计上限，方案其他条件和中止事实由外部核定。
-/

namespace CnLaw.Semantics.EnterpriseAnnuityMakeup

/-- One actual suspension. The amount is assessed under the plan in force at suspension.
    Use the same exact time unit on both sides, without rounding to whole years. -/
structure Suspension where
  duration : Nat
  planAmountFen : Nat

/-- Totals for this suspension including prior make-up contributions.
    Duration counts covered time once, even if payments are split. -/
structure Totals where
  duration : Nat
  amountFen : Nat

structure Excess where
  duration : Nat
  amountFen : Nat
  deriving DecidableEq, Repr

/-- Missing historical data precludes a determination. Zero is a known value. -/
def check (basis : Option Suspension) (t : Totals) : Option Excess :=
  basis.map fun s => ⟨t.duration - s.duration, t.amountFen - s.planAmountFen⟩

theorem pending_iff (basis : Option Suspension) (t : Totals) :
    check basis t = none ↔ basis = none := by
  cases basis <;> simp [check]

theorem within_caps_iff (s : Suspension) (t : Totals) :
    check (some s) t = some ⟨0, 0⟩ ↔
      t.duration ≤ s.duration ∧ t.amountFen ≤ s.planAmountFen := by
  simp [check, Nat.sub_eq_zero_iff_le]

theorem exact_caps (s : Suspension) :
    check (some s) ⟨s.duration, s.planAmountFen⟩ = some ⟨0, 0⟩ :=
  (within_caps_iff _ _).mpr ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem zero_caps (t : Totals) :
    check (some ⟨0, 0⟩) t = some ⟨t.duration, t.amountFen⟩ := rfl

theorem duration_only (s : Suspension) (extra fen : Nat) (h : fen ≤ s.planAmountFen) :
    check (some s) ⟨s.duration + extra + 1, fen⟩ = some ⟨extra + 1, 0⟩ := by
  simp [check, Nat.sub_eq_zero_of_le h, Nat.add_assoc]

theorem amount_only (s : Suspension) (duration extra : Nat) (h : duration ≤ s.duration) :
    check (some s) ⟨duration, s.planAmountFen + extra + 1⟩ = some ⟨0, extra + 1⟩ := by
  simp [check, Nat.sub_eq_zero_of_le h, Nat.add_assoc]

theorem both_exceeded (s : Suspension) (d f : Nat) :
    check (some s) ⟨s.duration + d + 1, s.planAmountFen + f + 1⟩ =
      some ⟨d + 1, f + 1⟩ := by
  simp [check, Nat.add_assoc]

/-- Two years measured in months, with amounts in fen. -/
example : check (some ⟨24, 2400000⟩) ⟨24, 2500000⟩ = some ⟨0, 100000⟩ := by decide

end CnLaw.Semantics.EnterpriseAnnuityMakeup
