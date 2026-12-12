import CnLaw.Kernel.DatedReference

/-!
《中华人民共和国公司法》（2023 年修订）第八十八条，见 corpus/company_law.md。
限 2024-07-01 起有限责任公司单次转让的一笔出资，无加速到期或失权。
转让时的期限状态、非货币出资显著不足及知情事实均须先经外部核定。
-/
namespace CnLaw.Semantics.CompanyLaw.EquityTransfer

open CnLaw.DatedReference

/-- 仅第一款允许输入受让人转让后至届期的新增缴款。未到期观察用 none。 -/
inductive State where
  | unmatured (paidByDeadline : Option Nat)
  | overdue
  | materialInKindShortfall
  deriving Repr, DecidableEq

structure Transfer where
  day : Day
  subscribed : Nat
  credited : Nat -- 转让时已缴金额或核定的非货币财产实际价额（分）
  state : State
  knew : Bool
  shouldKnow : Bool

inductive Order where
  | transfereeDueLater
  | transfereeThenTransferor
  | joint
  | transferorOnly
  | satisfied
  deriving Repr, DecidableEq

/-- 两人针对同一笔本金，金额不按人数累加。 -/
structure Result where
  order : Order
  amount : Nat
  deriving Repr, DecidableEq

def Transfer.balance (t : Transfer) := t.subscribed - t.credited

def State.additional : State → Nat
  | .unmatured (some n) => n
  | _ => 0

def Transfer.gap (t : Transfer) := t.balance - t.state.additional

/-- 足额的普通记录可表示为零余额，但不得与已存在的瑕疵并存。 -/
def Transfer.valid (t : Transfer) : Bool :=
  decide (20240701 ≤ t.day ∧ 0 < t.subscribed ∧ t.credited ≤ t.subscribed ∧
    t.state.additional ≤ t.balance ∧
    (t.state = .overdue ∨ t.state = .materialInKindShortfall → 0 < t.balance))

def assess (t : Transfer) : Option Result :=
  if !t.valid then none
  else if t.gap = 0 then some ⟨.satisfied, 0⟩
  else some ⟨match t.state with
    | .unmatured none => .transfereeDueLater
    | .unmatured (some _) => .transfereeThenTransferor
    | .overdue | .materialInKindShortfall =>
      if t.knew || t.shouldKnow then .joint else .transferorOnly, t.gap⟩

theorem rejected_iff (t : Transfer) :
    assess t = none ↔ t.day < 20240701 ∨ t.subscribed = 0 ∨ t.subscribed < t.credited ∨
      t.balance < t.state.additional ∨
      ((t.state = .overdue ∨ t.state = .materialInKindShortfall) ∧ t.balance = 0) := by
  simp [assess, Transfer.valid]
  grind

/-- 任何成功输出都恰好覆盖剩余本金，并与两期已缴合计为认缴额。 -/
theorem conservation (t : Transfer) (r : Result) (h : assess t = some r) :
    r.amount = t.gap ∧ r.amount ≤ t.balance ∧
    t.credited + t.state.additional + r.amount = t.subscribed := by
  unfold assess at h
  split at h
  · contradiction
  · rename_i hv
    simp [Transfer.valid] at hv
    have amount : r.amount = t.gap := by
      split at h <;> cases h <;> simp_all
    rw [amount]
    refine ⟨rfl, Nat.sub_le _ _, ?_⟩
    rw [Nat.add_assoc, Transfer.gap, Nat.add_sub_of_le hv.2.2.2.1,
      Transfer.balance, Nat.add_sub_of_le hv.2.2.1]

theorem satisfied_iff (t : Transfer) :
    assess t = some ⟨.satisfied, 0⟩ ↔
      t.valid = true ∧ t.credited + t.state.additional = t.subscribed := by
  constructor
  · intro h
    exact ⟨by cases hv : t.valid <;> simp_all [assess], (conservation t _ h).2.2⟩
  · rintro ⟨hv, he⟩
    have hz : t.gap = 0 := by unfold Transfer.gap Transfer.balance; omega
    simp [assess, hv, hz]

theorem before_deadline (t : Transfer) (hv : t.valid = true)
    (hs : t.state = .unmatured none) (hp : 0 < t.balance) :
    assess t = some ⟨.transfereeDueLater, t.balance⟩ := by
  simp [assess, hv, Transfer.gap, hs, State.additional, Nat.ne_of_gt hp]

/-- 正缺口下，只有第一款的届期观察产生补充责任；知情与否不影响该顺位。 -/
theorem supplementary_iff (t : Transfer) (hv : t.valid = true) (hp : 0 < t.gap) :
    assess t = some ⟨.transfereeThenTransferor, t.gap⟩ ↔
      ∃ paid, t.state = .unmatured (some paid) := by
  simp only [assess, hv, Nat.ne_of_gt hp, Bool.not_true, Bool.false_eq_true, ite_false]
  cases t.state with
  | unmatured p => cases p <;> simp
  | _ => cases (t.knew || t.shouldKnow) <;> simp

/-- 两类既存瑕疵共用且穷尽同一知识例外。 -/
theorem defect_orders (t : Transfer) (hv : t.valid = true)
    (hd : t.state = .overdue ∨ t.state = .materialInKindShortfall) :
    (assess t = some ⟨.joint, t.balance⟩ ↔ t.knew = true ∨ t.shouldKnow = true) ∧
    (assess t = some ⟨.transferorOnly, t.balance⟩ ↔ t.knew = false ∧ t.shouldKnow = false) := by
  have valid := hv
  simp only [Transfer.valid, decide_eq_true_eq] at valid
  have hp := valid.2.2.2.2 hd
  rcases hd with h | h <;> cases hk : t.knew <;> cases ho : t.shouldKnow <;>
    simp [assess, hv, Transfer.gap, h, State.additional, Nat.ne_of_gt hp, hk, ho]

/-- 同一笔正缺口的届期结论恰属一组，且由转让时状态决定。 -/
theorem exclusive_orders (t : Transfer) (hv : t.valid = true) (hp : 0 < t.gap)
    (observed : t.state ≠ .unmatured none) :
    (assess t = some ⟨.transfereeThenTransferor, t.gap⟩) ↔ ¬
      (assess t = some ⟨.joint, t.gap⟩ ∨ assess t = some ⟨.transferorOnly, t.gap⟩) := by
  simp only [assess, hv, Nat.ne_of_gt hp, Bool.not_true, Bool.false_eq_true, ite_false]
  cases hs : t.state with
  | unmatured p => cases p <;> simp_all
  | _ => cases (t.knew || t.shouldKnow) <;> simp

theorem examples_2025 :
    assess ⟨20250101, 100000000, 0, .unmatured (some 60000000), false, false⟩ =
      some ⟨.transfereeThenTransferor, 40000000⟩ ∧
    assess ⟨20250101, 100000000, 60000000, .overdue, true, false⟩ =
      some ⟨.joint, 40000000⟩ ∧
    assess ⟨20240701, 100000000, 60000000, .overdue, false, true⟩ =
      some ⟨.joint, 40000000⟩ ∧
    assess ⟨20250101, 100000000, 60000000, .materialInKindShortfall, false, false⟩ =
      some ⟨.transferorOnly, 40000000⟩ := by decide

end CnLaw.Semantics.CompanyLaw.EquityTransfer
