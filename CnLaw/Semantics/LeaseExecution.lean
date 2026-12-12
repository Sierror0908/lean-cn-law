import Std

/-!
《最高人民法院关于审理执行异议之诉案件适用法律问题的解释》
法释〔2025〕10号，2025-07-24 起施行，第二十条第一款。
https://www.court.gov.cn/zixun/xiangqing/471731.html

限定案外人已就不带租拍卖、变卖等提起执行异议之诉。只核验本款支持条件，
程序、证据真实性和第二十一条虚假诉讼等由外部审查。时点序号保留实际先后，
相等表示确实同时。同日先后未明时须先查证。
-/
namespace CnLaw.Semantics.LeaseExecution

structure Facts where
  /-- 请求排除的范围限于租赁期内。 -/
  withinTerm : Bool
  /-- 案外人与被执行人签订合法有效的书面租赁合同。 -/
  validWrittenLease : Bool
  /-- 案外人合法占有使用同一执行标的。 -/
  lawfulPossessionAndUse : Bool
  /-- 已按合同约定支付租金，不另加查封前付清的要求。 -/
  rentAsAgreed : Bool
  signedAt : Nat
  possessionAndUseAt : Nat
  seizedAt : Nat
  deriving Repr

inductive Claim where
  | ordinary
  | mortgage (establishedAt : Nat)
  deriving Repr

def common (f : Facts) : Bool :=
  f.withinTerm && f.validWrittenLease && f.lawfulPossessionAndUse && f.rentAsAgreed

/-- False 仅表示本款支持条件未齐备。 -/
def qualifies (f : Facts) (claim : Claim) : Bool :=
  let cutoff := match claim with
    | .ordinary => f.seizedAt
    | .mortgage m => min f.seizedAt m
  common f && decide (max f.signedAt f.possessionAndUseAt < cutoff)

theorem ordinary_iff (f : Facts) :
    qualifies f .ordinary = true ↔ common f = true ∧
      f.signedAt < f.seizedAt ∧ f.possessionAndUseAt < f.seizedAt := by
  simp [qualifies, Nat.max_lt]

theorem mortgage_iff (f : Facts) (m : Nat) :
    qualifies f (.mortgage m) = true ↔ qualifies f .ordinary = true ∧
      f.signedAt < m ∧ f.possessionAndUseAt < m := by
  simp [qualifies, Nat.lt_min, Nat.max_lt, and_assoc]

theorem mortgage_implies_ordinary (f : Facts) (m : Nat)
    (h : qualifies f (.mortgage m) = true) : qualifies f .ordinary = true :=
  ((mortgage_iff f m).mp h).1

theorem missing_condition (f : Facts) (c : Claim)
    (h : f.withinTerm = false ∨ f.validWrittenLease = false ∨
      f.lawfulPossessionAndUse = false ∨ f.rentAsAgreed = false) :
    qualifies f c = false := by
  rcases h with h | h | h | h <;> simp [qualifies, common, h]

theorem at_or_after_seizure (f : Facts) (c : Claim)
    (h : f.seizedAt ≤ f.signedAt ∨ f.seizedAt ≤ f.possessionAndUseAt) :
    qualifies f c = false := by
  cases c <;> simp [qualifies] <;> omega

/-- 一般债权独有的区间包含抵押权设立时点，排除查封时点。 -/
theorem ordinary_only_iff (f : Facts) (m : Nat) :
    (qualifies f .ordinary = true ∧ qualifies f (.mortgage m) = false) ↔
      common f = true ∧ m ≤ max f.signedAt f.possessionAndUseAt ∧
        max f.signedAt f.possessionAndUseAt < f.seizedAt := by
  by_cases h : common f = true
  · simp [qualifies, h]
    omega
  · simp [qualifies, h]

theorem same_when_seized_first (f : Facts) (m : Nat) (h : f.seizedAt ≤ m) :
    qualifies f (.mortgage m) = qualifies f .ordinary := by
  simp [qualifies, Nat.min_eq_left h]

theorem converse_fails :
    ¬ ∀ (f : Facts) (m : Nat), qualifies f .ordinary = true →
      qualifies f (.mortgage m) = true := by
  intro h
  have bad := h ⟨true, true, true, true, 3, 6, 10⟩ 5 rfl
  contradiction

theorem possession_boundary :
    let check := fun t =>
      let f : Facts := ⟨true, true, true, true, 3, t, 10⟩
      (qualifies f .ordinary, qualifies f (.mortgage 5))
    check 4 = (true, true) ∧ check 5 = (true, false) ∧
      check 6 = (true, false) ∧ check 10 = (false, false) := by
  decide

end CnLaw.Semantics.LeaseExecution
