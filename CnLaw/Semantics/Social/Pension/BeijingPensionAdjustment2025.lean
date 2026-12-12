import CnLaw.Generated.Social.BeijingPensionAdjustment2025

/-!
京人社养发〔2025〕6号第二部分第（三）项，限北京 2025 年调整。
适用资格由外部核定。输入为调整前月基本养老金（分），输出为原额加本项，
不计第（一）、（二）项或其他增额。零值仅作算术边界。
-/

namespace CnLaw.Semantics.BeijingPensionAdjustment2025

/-- 分档增加后、补足前的金额。 -/
def beforeTopUp (p : Nat) : Nat :=
  p + if p ≤ 711800 then 1800 else 300

/-- 仅高档有补足下限。 -/
def adjusted (p : Nat) : Nat :=
  if 711800 < p then max (beforeTopUp p) 713600 else beforeTopUp p

theorem lower_band (p : Nat) (h : p ≤ 711800) : adjusted p = p + 1800 := by
  simp [adjusted, beforeTopUp, h, Nat.not_lt.mpr h]

/-- 恰在未补足金额低于低档端点的高档区间内，发生正额补足。 -/
theorem top_up_iff (p : Nat) :
    beforeTopUp p < adjusted p ↔ 711800 < p ∧ p < 713300 := by
  unfold adjusted beforeTopUp
  repeat' first | omega | split

/-- 两端均含。右端只加 3 元就已达标。 -/
theorem plateau_iff (p : Nat) :
    adjusted p = 713600 ↔ 711800 ≤ p ∧ p ≤ 713300 := by
  unfold adjusted beforeTopUp
  repeat' first | omega | split

theorem upper_tail (p : Nat) (h : 713300 ≤ p) : adjusted p = p + 300 := by
  unfold adjusted beforeTopUp
  repeat' first | omega | split

theorem adjusted_mono (p q : Nat) (h : p ≤ q) : adjusted p ≤ adjusted q := by
  unfold adjusted beforeTopUp
  repeat' first | omega | split

theorem examples :
    beforeTopUp 711800 = 713600 ∧ adjusted 711800 = 713600 ∧
    beforeTopUp 711900 = 712200 ∧ adjusted 711900 = 713600 ∧
    adjusted 711801 = 713600 ∧ adjusted 713301 = 713601 := by
  decide

end CnLaw.Semantics.BeijingPensionAdjustment2025
