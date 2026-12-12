import CnLaw.Kernel.Organization

/-!
# 实现担保物权特别程序（民诉法第207、208条，民诉法解释第369、370条）

限已受理、申请人适格、管辖正确、无仲裁分流的可分金钱请求。金额单位为分。
争议额是法院审查认定的实质性争议范围。实现条件针对整个无争议部分统一评价。
-/

namespace CnLaw.Semantics.SecurityRealization

open CnLaw.Organization

/-- 拍卖、变卖裁定的请求范围。区分应准与可准，金额不表示拍卖成交价。 -/
inductive Route where
  | mustAllow (amount : Nat)
  | mayAllow (ceiling : Nat)
  | rejectAndNotifySuit
  | rejectForConditions
  | pendingReview
  deriving DecidableEq, Repr

/-- 先排除异常输入。全部争议时没有可供单独审查的无争议余额。 -/
def review (total disputed : Nat) (conditions : FactStatus) : Option Route :=
  if total = 0 ∨ total < disputed then none
  else if disputed = total then some .rejectAndNotifySuit
  else match conditions with
    | .undetermined => some .pendingReview
    | .negated => some .rejectForConditions
    | .established =>
      if disputed = 0 then some (.mustAllow total)
      else some (.mayAllow (total - disputed))

variable {t d a : Nat} {c : FactStatus}

theorem invalid_iff :
    review t d c = none ↔ t = 0 ∨ t < d := by
  cases c <;> simp only [review] <;> (repeat' split) <;> simp <;> omega

theorem full_dispute_iff :
    review t d c = some .rejectAndNotifySuit ↔ 0 < t ∧ d = t := by
  cases c <;> simp only [review] <;> (repeat' split) <;> simp <;> omega

theorem conditions_failed (h : d < t) :
    review t d .negated = some .rejectForConditions := by
  simp [review] <;> omega

theorem conditions_unknown (h : d < t) :
    review t d .undetermined = some .pendingReview := by
  simp [review] <;> omega

theorem mandatory_iff :
    review t d c = some (.mustAllow a) ↔
      0 < t ∧ d = 0 ∧ c = .established ∧ a = t := by
  cases c <;> simp only [review] <;> (repeat' split) <;> simp <;> omega

/-- 正的无争议余额与争议额恰好分割请求。反向也保证不会因部分争议自动全驳。 -/
theorem discretionary_iff :
    review t d c = some (.mayAllow a) ↔
      c = .established ∧ 0 < d ∧ 0 < a ∧ a + d = t := by
  cases c <;> simp only [review] <;> (repeat' split) <;> simp <;> omega

theorem partial_ceiling (hd : 0 < d) (ht : d < t) :
    review t d .established = some (.mayAllow (t - d)) ∧
      ∀ x, t - d < x → t < x + d := by
  rw [discretionary_iff]
  exact ⟨⟨rfl, hd, by omega, by omega⟩, by intros; omega⟩

/-- 固定请求总额时，两次部分争议审查中，争议额每增加一分，上限相应少一分。 -/
theorem ceiling_change {d' a' : Nat} {c' : FactStatus}
    (h : review t d c = some (.mayAllow a))
    (h' : review t d' c' = some (.mayAllow a')) (hle : d ≤ d') :
    a' + (d' - d) = a := by
  rw [discretionary_iff] at h h'
  omega

example : review 100000000 20000000 .established = some (.mayAllow 80000000) := by
  decide

end CnLaw.Semantics.SecurityRealization
