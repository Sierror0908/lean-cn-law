import Lean

/-!
《工资支付暂行规定》（劳部发〔1994〕489号，1995-01-01 起施行）第十六条。
金额单位为分。只计算本月此项赔偿的合计扣除上限，适用范围、工资口径、
当地月最低工资和已确认的应赔余额由外部核定。其他代扣与跨月清偿另核。
-/

namespace CnLaw.Semantics.WageLossDeduction

/-- 以整分计，五分之一向下取整，工资不足最低标准时可扣空间为零。 -/
def cap (wage minimum balance : Nat) : Nat :=
  min balance (min (wage / 5) (wage - minimum))

/-- 本人原因造成单位经济损失、合同约定和金额均需核定。零标准视作无效。
资料齐全但前提不成立时，本条不支持扣除。 -/
def assess (causedLoss contractBasis : Option Bool)
    (wage minimum balance : Option Nat) : Option Nat := do
  let caused ← causedLoss
  let agreed ← contractBasis
  let w ← wage
  let m ← minimum
  let b ← balance
  if m = 0 then none
  else some (if caused && agreed then cap w m b else 0)

theorem pending_iff (c a : Option Bool) (w m b : Option Nat) :
    assess c a w m b = none ↔
      c = none ∨ a = none ∨ w = none ∨ m = none ∨ b = none ∨ m = some 0 := by
  cases c <;> cases a <;> cases w <;> cases m <;> cases b <;> simp [assess]

theorem assessed (c a : Bool) (w m b : Nat) (hm : 0 < m) :
    assess (some c) (some a) (some w) (some m) (some b) =
      some (if c && a then cap w m b else 0) := by
  simp [assess, Nat.ne_of_gt hm]

/-- 工资已达标时，任意候选扣款不超过上限，当且仅当三项约束同时成立。 -/
theorem within_cap_iff (w m b d : Nat) (h : m ≤ w) :
    d ≤ cap w m b ↔ d ≤ b ∧ 5 * d ≤ w ∧ m + d ≤ w := by
  unfold cap
  omega

theorem one_fen_over (w m b : Nat) :
    let d := cap w m b + 1
    b < d ∨ w < 5 * d ∨ w < m + d := by
  unfold cap
  omega

theorem zero_iff (w m b : Nat) :
    cap w m b = 0 ↔ b = 0 ∨ w < 5 ∨ w ≤ m := by
  unfold cap
  omega

theorem one_fen_room (m b : Nat) (hm : 4 ≤ m) (hb : 0 < b) :
    cap (m + 1) m b = 1 := by
  unfold cap
  omega

/-- 按最高额扣除后的支付额。工资本已不足时，保底差额不计入赔偿。 -/
def payment (w m b : Nat) : Nat := max m (w - cap w m b)

theorem payment_spec (w m b : Nat) :
    m ≤ payment w m b ∧ payment w m b + cap w m b = max w m := by
  unfold payment cap
  omega

theorem wage_3000 :
    300000 / 5 = 60000 ∧
    assess (some true) (some true) (some 300000) (some 260000) (some 200000) = some 40000 ∧
    payment 300000 260000 200000 = 260000 := by decide

end CnLaw.Semantics.WageLossDeduction
