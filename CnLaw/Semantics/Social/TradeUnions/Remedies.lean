import Std

/-!
《中华人民共和国工会法》（2021 年修正，2022-01-01 起施行）第 53 条第（一）、（二）项。
https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=94673
仅核验劳动行政部门责令的内容。事实与金额均已核定，不推断因果、选择主体或司法给付。
-/

namespace CnLaw.Semantics.TradeUnionRemedies

/-- 后两项各自包含身份和解除原因，不能由参加活动与解除在时间上相继推定。 -/
structure Findings where
  violatesLaw : Bool
  terminated : Bool
  workerDismissedForParticipation : Bool
  staffDismissedForStatutoryDuty : Bool

/-- 候选责令内容。金额单位为分，none 表示不含该给付项。允许输入错误组合以供排查。 -/
structure Order where
  reinstate : Bool
  backPay : Option Nat
  damages : Option Nat
  deriving DecidableEq, Repr

def applies (f : Findings) : Bool :=
  f.violatesLaw && f.terminated &&
    (f.workerDismissedForParticipation || f.staffDismissedForStatutoryDuty)

/-- 两项事由同时成立也只列一次。顺序不表示优先级。 -/
def alternatives (f : Findings) (annual due : Nat) : List Order :=
  if applies f then
    [⟨true, some due, none⟩, ⟨false, none, some (2 * annual)⟩]
  else []

theorem empty_iff (f : Findings) (annual due : Nat) :
    alternatives f annual due = [] ↔
      f.violatesLaw = false ∨ f.terminated = false ∨
      (f.workerDismissedForParticipation = false ∧ f.staffDismissedForStatutoryDuty = false) := by
  cases hv : f.violatesLaw <;> cases ht : f.terminated <;> simp [alternatives, applies, hv, ht]

theorem two_iff (f : Findings) (annual due : Nat) :
    (alternatives f annual due).length = 2 ↔
      f.violatesLaw = true ∧ f.terminated = true ∧
      (f.workerDismissedForParticipation = true ∨ f.staffDismissedForStatutoryDuty = true) := by
  unfold alternatives
  split <;> simp_all [applies, and_assoc]

theorem order_iff (f : Findings) (annual due : Nat) (o : Order) :
    o ∈ alternatives f annual due ↔ applies f = true ∧
      (o = ⟨true, some due, none⟩ ∨ o = ⟨false, none, some (2 * annual)⟩) := by
  unfold alternatives
  split <;> simp_all

/-- 等额或零额也不能同时列入两项给付。 -/
theorem no_joint_order (f : Findings) (annual due : Nat) (restore : Bool) (x y : Nat) :
    (⟨restore, some x, some y⟩ : Order) ∉ alternatives f annual due := by
  simp [order_iff]

/-- 两笔都为正时，合计数也不能冒充任一单项。 -/
theorem no_sum (f : Findings) (annual due : Nat) (ha : 0 < annual) (hd : 0 < due)
    (o : Order) (h : o ∈ alternatives f annual due) :
    o.backPay ≠ some (due + 2 * annual) ∧ o.damages ≠ some (due + 2 * annual) := by
  rcases ((order_iff ..).mp h).2 with rfl | rfl <;> simp <;> omega

def participationExample : List Order :=
  alternatives ⟨true, true, true, false⟩ 12000000 3000000

theorem participation_example :
    participationExample =
      [⟨true, some 3000000, none⟩, ⟨false, none, some 24000000⟩] := by
  rfl

end CnLaw.Semantics.TradeUnionRemedies
