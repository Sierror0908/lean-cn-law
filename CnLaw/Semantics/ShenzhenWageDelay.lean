import Init

/-! 深圳市员工工资支付条例第十二条（2025-12-05 第四次修正文本）
https://www.sz.gov.cn/zfgb/2026/gb1402/content/post_12621646.html
Assume ordinary wages within Arts. 2–3 and a settled payday under Arts. 9–11.
Days are the total delay. Special settlements and
the definition of unjustified wage arrears in Art. 58(4) are outside this test. -/
namespace CnLaw.Semantics.ShenzhenWageDelay

/-- Established facts for this delay. Hardship includes inability to pay on
the agreed day and the need for the requested delay due to production or
business difficulties. Unknown facts must be resolved before applying the test. -/
inductive Ground where
  | noInability
  | otherInability
  | hardship
  deriving DecidableEq

/-- Written consent covering this delay from the employer's own union
or the employee personally. Oral assent does not set either flag. -/
structure Consent where
  unionWritten : Bool
  employeeWritten : Bool

inductive Outcome where
  | noDelay
  | permitted
  | outsidePermission
  deriving DecidableEq, Repr

def assess (days : Nat) (g : Ground) (c : Consent) : Outcome :=
  if days = 0 then .noDelay
  else if days ≤ 5 then
    if g = .noInability then .outsidePermission else .permitted
  else if days ≤ 15 ∧ g = .hardship ∧ (c.unionWritten = true ∨ c.employeeWritten = true) then
    .permitted
  else .outsidePermission

theorem noDelay_iff (d : Nat) (g : Ground) (c : Consent) :
    assess d g c = .noDelay ↔ d = 0 := by
  unfold assess
  repeat' first | split | simp_all

theorem through_five (d : Nat) (g : Ground) (c : Consent) (lo : 0 < d) (hi : d ≤ 5) :
    assess d g c = .permitted ↔ g ≠ .noInability := by
  simp [assess, Nat.ne_of_gt lo, hi]

theorem six_to_fifteen (d : Nat) (g : Ground) (c : Consent) (lo : 5 < d) (hi : d ≤ 15) :
    assess d g c = .permitted ↔
      g = .hardship ∧ (c.unionWritten = true ∨ c.employeeWritten = true) := by
  cases hu : c.unionWritten <;> simp [assess, show d ≠ 0 by omega, Nat.not_le.mpr lo, hi, hu]

theorem past_cap (d : Nat) (g : Ground) (c : Consent) (h : 15 < d) :
    assess d g c = .outsidePermission := by
  simp [assess, show d ≠ 0 by omega, show ¬ d ≤ 5 by omega, Nat.not_le.mpr h]

theorem no_writing (d : Nat) (g : Ground) (h : 5 < d) :
    assess d g ⟨false, false⟩ = .outsidePermission := by
  simp [assess, show d ≠ 0 by omega, Nat.not_le.mpr h]

example : assess 5 .otherInability ⟨false, false⟩ = .permitted := by decide
example : assess 6 .hardship ⟨false, false⟩ = .outsidePermission := by decide
example : assess 6 .hardship ⟨true, false⟩ = .permitted := by decide
example : assess 15 .hardship ⟨false, true⟩ = .permitted := by decide
example : assess 16 .hardship ⟨true, true⟩ = .outsidePermission := by decide

end CnLaw.Semantics.ShenzhenWageDelay
