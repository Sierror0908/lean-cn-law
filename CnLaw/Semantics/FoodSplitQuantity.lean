/-!
# 法释〔2024〕9号第12–14条：明知后短期分购相同食品

食品安全法第148条第2款，限向生产者主张价款十倍。每项为一笔购买的整件数。
第13条合计；第14条仅在法院已认定同一期间共用额度时模拟逐次扣减。
扣减顺序是核算假设，不决定各案如何分配。金额单位为分。
-/
namespace CnLaw.Semantics.FoodSplitQuantity

/-- 共同事实均须外部确认。标签、说明书但书针对仅以该瑕疵为由的请求。 -/
structure Facts where
  knownAtEveryPurchase : Bool
  failsSafetyStandard : Bool
  sameBuyerProducerFoodPrice : Bool
  shortPeriod : Bool
  onlyHarmlessNonMisleadingDefect : Bool
  /-- 单诉按次请求，或多诉且已确认共享同一合理量。 -/
  separateSuits : Bool
  sharedAllowanceConfirmed : Bool
  deriving Repr

def inScope (f : Facts) : Bool :=
  f.knownAtEveryPurchase && f.failsSafetyStandard && f.sameBuyerProducerFoodPrice &&
  f.shortPeriod && !f.onlyHarmlessNonMisleadingDefect &&
  (!f.separateSuits || f.sharedAllowanceConfirmed)

/-- 按给定顺序记账，未用完的数量留给下一笔。 -/
def allocate : Nat → List Nat → List Nat
  | _, [] => []
  | cap, q :: qs => min q cap :: allocate (cap - q) qs

theorem allocated_total (cap : Nat) (qs : List Nat) :
    (allocate cap qs).sum = min qs.sum cap := by
  induction qs generalizing cap with
  | nil => simp [allocate]
  | cons q qs ih =>
    simp only [allocate, List.sum_cons, ih]
    omega

theorem append_remaining (cap : Nat) (xs ys : List Nat) :
    allocate cap (xs ++ ys) = allocate cap xs ++ allocate (cap - xs.sum) ys := by
  induction xs generalizing cap with
  | nil => simp [allocate]
  | cons q qs ih => simp [allocate, ih, Nat.sub_sub]

theorem exhausted (cap : Nat) (xs ys : List Nat) (h : cap ≤ xs.sum) :
    (allocate cap (xs ++ ys)).sum = (allocate cap xs).sum := by
  rw [allocated_total, allocated_total, List.sum_append]
  omega

/-- 无论怎样拆单，只看合计数量。 -/
theorem regroup (cap : Nat) (xs ys : List Nat) (h : xs.sum = ys.sum) :
    (allocate cap xs).sum = (allocate cap ys).sum := by
  rw [allocated_total, allocated_total, h]

/-- 每笔实付及每笔正计价部分均须达到十倍千元线。额度耗尽不另生保底。 -/
def valid (f : Facts) (p cap : Nat) (qs : List Nat) : Bool :=
  inScope f && decide (2 ≤ qs.length) && decide (0 < p) &&
  qs.all (fun q => decide (100000 ≤ 10 * (p * q))) &&
  (allocate cap qs).all (fun n => decide (n = 0 ∨ 100000 ≤ 10 * (p * n)))

structure Amount where
  units : Nat
  baseFen : Nat
  tenfoldFen : Nat
  deriving DecidableEq, Repr

/-- 已核实的事实、同一实付单价及法院认定量。none 表示超出模型或事实未明。 -/
def evaluate (facts : Option Facts) (p : Nat) (limit : Option Nat) (qs : List Nat) :
    Option Amount := do
  let f ← facts
  let cap ← limit
  guard (valid f p cap qs)
  let n := (allocate cap qs).sum
  return ⟨n, p * n, 10 * (p * n)⟩

theorem rejected_iff (facts : Option Facts) (p : Nat) (limit : Option Nat) (qs : List Nat) :
    evaluate facts p limit qs = none ↔
      ∀ f cap, facts = some f → limit = some cap → valid f p cap qs = false := by
  cases facts <;> cases limit <;> simp [evaluate, guard] <;> split <;> simp_all

theorem invalid_order (f : Facts) (p cap : Nat) (qs : List Nat)
    (h : qs.length < 2 ∨ p = 0 ∨ 0 ∈ qs) :
    evaluate (some f) p (some cap) qs = none := by
  rw [rejected_iff]
  simp only [Option.some.injEq, valid]
  rcases h with h | h | h
  · simp [Nat.not_le.mpr h]
  · simp [h]
  · have hz : qs.all (fun q => decide (100000 ≤ 10 * (p * q))) = false := by
      rw [List.all_eq_false]
      exact ⟨0, h, by simp⟩
    simp [hz]

theorem floor_boundary (base : Nat) : 100000 ≤ 10 * base ↔ 10000 ≤ base := by omega

theorem valid_iff (f : Facts) (p cap : Nat) (qs : List Nat) :
    valid f p cap qs = true ↔
      f.knownAtEveryPurchase ∧ f.failsSafetyStandard ∧ f.sameBuyerProducerFoodPrice ∧
      f.shortPeriod ∧ f.onlyHarmlessNonMisleadingDefect = false ∧
      (f.separateSuits = false ∨ f.sharedAllowanceConfirmed) ∧
      2 ≤ qs.length ∧ 0 < p ∧ (∀ q ∈ qs, 10000 ≤ p * q) ∧
      (∀ n ∈ allocate cap qs, n = 0 ∨ 10000 ≤ p * n) := by
  simp [valid, inScope, List.all_eq_true, floor_boundary, and_assoc]

theorem supported (f : Facts) (p cap : Nat) (qs : List Nat) (h : valid f p cap qs) :
    evaluate (some f) p (some cap) qs =
      some ⟨min qs.sum cap, p * min qs.sum cap, 10 * (p * min qs.sum cap)⟩ := by
  simp [evaluate, guard, h, allocated_total]

theorem zero_limit (f : Facts) (p : Nat) (qs : List Nat) (h : valid f p 0 qs) :
    evaluate (some f) p (some 0) qs = some ⟨0, 0, 0⟩ := by
  simp [supported f p 0 qs h]

theorem split_invariant (f g : Facts) (p cap : Nat) (xs ys : List Nat)
    (hx : valid f p cap xs) (hy : valid g p cap ys) (h : xs.sum = ys.sum) :
    evaluate (some f) p (some cap) xs = evaluate (some g) p (some cap) ys := by
  rw [supported _ _ _ _ hx, supported _ _ _ _ hy, h]

private def singleSuit : Facts := ⟨true, true, true, true, false, false, false⟩

example : evaluate (some singleSuit) 10000 (some 3) [2, 2] =
    some ⟨3, 30000, 300000⟩ := by decide
example : evaluate (some { singleSuit with separateSuits := true, sharedAllowanceConfirmed := true }) 10000 (some 3) [2, 2] =
    some ⟨3, 30000, 300000⟩ := by decide
example : evaluate (some singleSuit) 9999 (some 3) [2, 2] = none := by decide
example : evaluate (some singleSuit) 10000 (some 0) [1, 1] = some ⟨0, 0, 0⟩ := by decide

end CnLaw.Semantics.FoodSplitQuantity
