import Init

/-!
# 预付式消费解约的本金与原价超额请求
最高人民法院《关于审理预付式消费民事纠纷案件适用法律若干问题的解释》
法释〔2025〕4号，2025-05-01 施行，第15条第1款、第18—20条。
https://www.court.gov.cn/zixun/xiangqing/459321.html

限第1、26条范围内已解除、按量结算的单用途生活消费，输入为同一批已履行部分的
合计价（分）。赠额与直接折扣分别建模。第20条以经营者提出该项请求为前提。
-/

namespace CnLaw.Semantics.PrepaidSettlement

abbrev Positive := { n : Nat // 0 < n }

inductive Promotion (original : Nat) where
  | discount (price : Nat) (bounded : price ≤ original)
  | credit (gift : Positive)

/-- 市场价指订立合同时履行地同类商品或服务的市场价。即使两条件成立仍可选原价。 -/
inductive Basis where
  | nonConsumer
  | consumerOriginal
  | consumerMarket (price : Nat) (allegesManifestUnreasonableness lacksOriginalRecords : Bool)
      (claim : allegesManifestUnreasonableness = true) (missing : lacksOriginalRecords = true)

structure Order where
  paid : Positive
  original : Nat
  promo : Promotion original

def scale (o : Order) : Nat :=
  match o.promo with
  | .discount .. => 1
  | .credit g => o.paid.val + g.val

theorem scale_pos (o : Order) : 0 < scale o := by
  unfold scale
  split
  · decide
  · exact Nat.add_pos_left o.paid.property _

/-- 以 1 / scale 分为单位。 -/
def preferred (o : Order) : Nat :=
  match o.promo with
  | .discount d _ => d
  | .credit _ => o.original * o.paid.val

def valuation (o : Order) : Basis → Nat
  | .nonConsumer => preferred o
  | .consumerOriginal => o.original * scale o
  | .consumerMarket m .. => m * scale o

inductive Excess where
  | denied (fen : Nat)
  | undecidedByArt20
  deriving DecidableEq, Repr

structure Result where
  numerator : Nat
  denominator : Positive
  excess : Excess
  deriving DecidableEq, Repr

/-- 第18条第2款、第19条第3款：约定折价仅在更低时减少扣款。 -/
def settle (o : Order) (b : Basis) (agreement : Option Nat) : Result :=
  let principal := o.paid.val * scale o
  let charge := match agreement with
    | none => valuation o b
    | some a => min (valuation o b) (a * scale o)
  ⟨principal - charge, ⟨scale o, scale_pos o⟩,
    if preferred o ≤ principal ∧ o.paid.val < o.original then
      .denied (o.original - o.paid.val)
    else .undecidedByArt20⟩

theorem agreement_refund (o : Order) (b : Basis) (a : Nat) :
    (settle o b (some a)).numerator =
      max (settle o b none).numerator ((o.paid.val - a) * scale o) := by
  simp only [settle, Nat.sub_mul]
  omega

theorem consumer_refund (o : Order) :
    (settle o .consumerOriginal none).numerator =
      (o.paid.val - o.original) * scale o := by
  simp [settle, valuation, Nat.sub_mul]

theorem market_refund (o : Order) (m : Nat) (c r : Bool) (hc : c = true) (hr : r = true) :
    (settle o (.consumerMarket m c r hc hr) none).numerator =
      (o.paid.val - m) * scale o := by
  simp [settle, valuation, Nat.sub_mul]

theorem discount_refund (p : Positive) (x d : Nat) (h : d ≤ x) :
    (settle ⟨p, x, .discount d h⟩ .nonConsumer none).numerator = p.val - d := by
  simp [settle, valuation, preferred, scale]

theorem credit_refund (p g : Positive) (x : Nat) :
    (settle ⟨p, x, .credit g⟩ .nonConsumer none).numerator =
      (p.val + g.val - x) * p.val := by
  simp only [settle, valuation, preferred, scale, Nat.sub_mul]
  rw [Nat.mul_comm p.val]

theorem denial_iff (o : Order) (b : Basis) (a : Option Nat) (n : Nat) :
    (settle o b a).excess = .denied n ↔
      preferred o ≤ o.paid.val * scale o ∧ o.paid.val < o.original ∧
      n = o.original - o.paid.val := by
  simp only [settle]
  split <;> simp_all <;> omega

theorem undecided_iff (o : Order) (b : Basis) (a : Option Nat) :
    (settle o b a).excess = .undecidedByArt20 ↔
      o.paid.val * scale o < preferred o ∨ o.original ≤ o.paid.val := by
  simp only [settle]
  split <;> simp_all <;> omega

theorem discount_denial (p : Positive) (x d : Nat) (h : d ≤ x) (b : Basis) (a : Option Nat) :
    (settle ⟨p, x, .discount d h⟩ b a).excess = .denied (x - p.val) ↔
      d ≤ p.val ∧ p.val < x := by
  simp [denial_iff, preferred, scale]

/-- 消去严格为正的实付额，得到整个保护区间，包括用尽赠额的端点。 -/
theorem credit_denial (p g : Positive) (x : Nat) (b : Basis) (a : Option Nat) :
    (settle ⟨p, x, .credit g⟩ b a).excess = .denied (x - p.val) ↔
      p.val < x ∧ x ≤ p.val + g.val := by
  simp only [denial_iff, preferred, scale, and_true]
  rw [Nat.mul_comm p.val, and_comm]
  exact and_congr_right fun _ =>
    ⟨fun h => Nat.le_of_mul_le_mul_right h p.property, Nat.mul_le_mul_right _⟩

theorem credit_endpoint (p g : Positive) (b : Basis) (a : Option Nat) :
    let o : Order := ⟨p, p.val + g.val, .credit g⟩
    (settle o .nonConsumer none).numerator = 0 ∧
    (settle o b a).excess = .denied g.val := by
  dsimp only
  constructor
  · simp [credit_refund]
  · have h := (credit_denial p g (p.val + g.val) b a).mpr
      ⟨Nat.lt_add_of_pos_right g.property, Nat.le_refl _⟩
    simpa using h

private def salon : Order := ⟨⟨80000, by decide⟩, 90000, .credit ⟨20000, by decide⟩⟩

example : (settle salon .nonConsumer none).numerator =
    8000 * (settle salon .nonConsumer none).denominator.val ∧
    (settle salon .consumerOriginal none).numerator = 0 ∧
    (settle salon .consumerOriginal none).excess = .denied 10000 := by decide

end CnLaw.Semantics.PrepaidSettlement
