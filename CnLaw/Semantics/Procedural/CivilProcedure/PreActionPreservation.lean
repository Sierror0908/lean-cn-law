import Init.Omega

/-!
《中华人民共和国民事诉讼法》（2023 年修正）第 104 条第 1、3 款。
限有管辖权法院接受的普通诉前财产保全，利害关系人情况紧急，
不立即申请将致合法权益难以弥补的损害。排除海事特别程序。
https://fgk.chinatax.gov.cn/zcfgk/c100009/c5220330/content.html
-/
namespace CnLaw.Semantics.PreActionPreservation

inductive SecurityDecision where
  | reject
  | continueReview
  deriving DecidableEq, Repr

/-- 担保事实已经核实。通过此项不等于裁定保全。 -/
def securityDecision (provided : Bool) : SecurityDecision :=
  if provided then .continueReview else .reject

theorem security_iff (provided : Bool) :
    (securityDecision provided = .reject ↔ provided = false) ∧
    (securityDecision provided = .continueReview ↔ provided = true) := by
  cases provided <;> decide

inductive Result where
  | invalidHistory
  | pending
  | timely
  | mustLift
  deriving DecidableEq, Repr

/-- 按日终观察。序日连续，非 YYYYMMDD。extra 为已核实的末日休假顺延天数。
两项记录分别为截至观察日首次依法起诉、申请仲裁日，限措施采取后（可同日）。
none 表示确认尚无该项行为。仅检验第 3 款，不评判第 2 款裁定与执行。 -/
def assess (accepted lag extra asOf : Nat) (suit arbitration : Option Nat) : Result :=
  let taken := accepted + lag
  let last := taken + 30 + extra
  let valid := fun d => taken ≤ d ∧ d ≤ asOf
  if asOf < taken ∨ ¬valid (suit.getD taken) ∨ ¬valid (arbitration.getD taken) then
    .invalidHistory
  else if suit.getD (last + 1) ≤ last ∨ arbitration.getD (last + 1) ≤ last then
    .timely
  else if asOf < last then .pending else .mustLift

theorem lag_invariant (a b x y extra asOf : Nat) (suit arbitration : Option Nat)
    (same : a + x = b + y) :
    assess a x extra asOf suit arbitration = assess b y extra asOf suit arbitration := by
  unfold assess
  rw [same]

theorem invalid_iff (a l e t : Nat) (s r : Option Nat) :
    assess a l e t s r = .invalidHistory ↔
      t < a + l ∨ (∃ d, s = some d ∧ (d < a + l ∨ t < d)) ∨
        (∃ d, r = some d ∧ (d < a + l ∨ t < d)) := by
  cases s <;> cases r <;> simp [assess] <;> (repeat' split) <;> simp <;> omega

theorem absent_iff (a l e t : Nat) (h : a + l ≤ t) :
    (assess a l e t none none = .pending ↔ t < a + l + 30 + e) ∧
    (assess a l e t none none = .mustLift ↔ a + l + 30 + e ≤ t) := by
  simp [assess, h, Nat.not_lt.mpr h] <;> (repeat' split) <;> simp <;> omega

theorem timely_either (a l e t d : Nat) (other : Option Nat)
    (afterMeasure : a + l ≤ d) (observed : d ≤ t) (within : d ≤ a + l + 30 + e)
    (validOther : ∀ x, other = some x → a + l ≤ x ∧ x ≤ t) :
    assess a l e t (some d) other = .timely ∧
    assess a l e t other (some d) = .timely := by
  cases other <;> simp_all [assess, Nat.not_lt.mpr (Nat.le_trans afterMeasure observed)] <;> omega

/-- 已届满且记录有效时，两条路径均缺失或逾期才须依本款解除。 -/
theorem lift_iff (a l e t : Nat) (s r : Option Nat)
    (expired : a + l + 30 + e ≤ t)
    (hs : ∀ d, s = some d → a + l ≤ d ∧ d ≤ t)
    (hr : ∀ d, r = some d → a + l ≤ d ∧ d ≤ t) :
    assess a l e t s r = .mustLift ↔
      (∀ d, s = some d → a + l + 30 + e < d) ∧
      (∀ d, r = some d → a + l + 30 + e < d) := by
  have ht : a + l ≤ t := by omega
  cases s <;> cases r <;>
    simp_all [assess, Nat.not_lt.mpr ht, Nat.not_lt.mpr expired] <;> omega

theorem next_day_boundary (a : Nat) :
    assess a 1 0 (a + 31) none (some (a + 31)) = .timely ∧
    assess a 1 0 (a + 31) none none = .mustLift ∧
    assess a 1 0 (a + 32) none (some (a + 32)) = .mustLift := by
  simp [assess] <;> omega

end CnLaw.Semantics.PreActionPreservation
