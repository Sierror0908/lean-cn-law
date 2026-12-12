import CnLaw.Semantics.Economic.Taxation.IncomeTax

/-!
财税〔2018〕164号第四部分第一段（2019-01-01 起）及附件。
只接受经核明适用本版本、全额计税的定期领取。财税〔2013〕103号第三条
第2项涉及的既往已纳税缴费调整另核。第二段一次性领取不属于下列周期。
-/
namespace CnLaw.Semantics.RetirementAnnuity

inductive Plan where
  | enterprise | occupational
  deriving DecidableEq, Repr

inductive Period where
  | monthly | quarterly | annual
  deriving DecidableEq, Repr

def Period.months : Period → Nat
  | .monthly => 1
  | .quarterly => 3
  | .annual => 12

/-- 附件月表。月均额为 x / n 分，按交叉相乘选档；返回税率百分数和月速算扣除数（分）。 -/
def bracket (p : Period) (x : Nat) : Nat × Nat :=
  let n := p.months
  if x ≤ 300000 * n then (3, 0)
  else if x ≤ 1200000 * n then (10, 21000)
  else if x ≤ 2500000 * n then (20, 141000)
  else if x ≤ 3500000 * n then (25, 266000)
  else if x ≤ 5500000 * n then (30, 441000)
  else if x ≤ 8000000 * n then (35, 716000)
  else (45, 1516000)

/-- 全期精确税额（百分之一分）。各月相同，先合计再表示，未作申报取整。 -/
def tax100 (p : Period) (x : Nat) : Nat :=
  let b := bracket p x
  x * b.1 - p.months * b.2 * 100

inductive Decision where
  | pending
  | outsideScope
  | separate (baseFen : Nat) (period : Period) (totalTax100 : Nat)
  deriving DecidableEq, Repr

/-- 依次核对年金种类、达到规定退休年龄、符合103号且适用全额规则、周期及金额。
资料缺失优先待核；已知不适用不推断免税。 -/
def assess (plan : Option Plan) (age full : Option Bool)
    (period : Option Period) (amount : Option Nat) : Decision :=
  match plan, age, full, period, amount with
  | some _, some a, some f, some p, some x =>
    if a && f then .separate x p (tax100 p x) else .outsideScope
  | _, _, _, _, _ => .pending

theorem pending_iff (k a f p x) :
    assess k a f p x = .pending ↔
      k = none ∨ a = none ∨ f = none ∨ p = none ∨ x = none := by
  cases k <;> cases a <;> cases f <;> cases p <;> cases x <;> simp [assess]
  split <;> simp

theorem outside (k a f p x) (h : a = false ∨ f = false) :
    assess (some k) (some a) (some f) (some p) (some x) = .outsideScope := by
  rcases h with rfl | rfl <;> simp [assess]

theorem separate_full (k p x) :
    assess (some k) (some true) (some true) (some p) (some x) =
      .separate x p (tax100 p x) := rfl

/-- 年领的整分部分与既有综合所得税率表一模型逐档一致。 -/
theorem annual_table (x : Nat) :
    tax100 .annual x / 100 = IncomeTax.comprehensiveTaxQuickFen x := by
  simp only [tax100, bracket, Period.months, IncomeTax.comprehensiveTaxQuickFen]
  repeat' (split <;> simp_all only [ite_true, ite_false])
  all_goals omega

/-- 对所有分值（包括不能整除3的季度总额），季度税额等于三份月税。
把月均税基及月速算扣除数同乘3，消去分母。 -/
theorem quarterly_exact (x : Nat) :
    tax100 .quarterly x = x * (bracket .quarterly x).1 -
      (bracket .quarterly x).2 * 300 := by
  simp only [tax100, Period.months]
  congr 1
  omega

theorem quarterly_months (m : Nat) :
    tax100 .quarterly (3 * m) = 3 * tax100 .monthly m := by
  have h : bracket .quarterly (3 * m) = bracket .monthly m := by
    have scale (a : Nat) : 3 * m ≤ a * 3 ↔ m ≤ a := by omega
    simp only [bracket, Period.months, scale, Nat.mul_one]
  simp only [tax100, h, Period.months, Nat.mul_sub, Nat.mul_assoc, Nat.one_mul]

/-- 整季误作单月计税，超过3000元即严格多算；其余相等。 -/
theorem quarterly_comparison (x : Nat) :
    tax100 .quarterly x ≤ tax100 .monthly x ∧
    (tax100 .quarterly x < tax100 .monthly x ↔ 300000 < x) := by
  simp only [tax100, bracket, Period.months, Nat.reduceMul]
  have ranges (n : Nat) :
      x ≤ 300000*n ∨
      ¬ x ≤ 300000*n ∧ (x ≤ 1200000*n ∨
      ¬ x ≤ 1200000*n ∧ (x ≤ 2500000*n ∨
      ¬ x ≤ 2500000*n ∧ (x ≤ 3500000*n ∨
      ¬ x ≤ 3500000*n ∧ (x ≤ 5500000*n ∨
      ¬ x ≤ 5500000*n ∧ (x ≤ 8000000*n ∨ ¬ x ≤ 8000000*n))))) := by omega
  have q := ranges 3
  have m := ranges 1
  simp only [Nat.reduceMul] at q m
  rcases q with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩ <;>
    rcases m with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩ <;>
    simp_all only [ite_true, ite_false] <;> omega

theorem first_band (p : Period) (x : Nat) (h : x ≤ 300000 * p.months) :
    bracket p x = (3, 0) ∧ tax100 p x = x * 3 := by
  simp [tax100, bracket, h]

theorem zero_and_one (p : Period) :
    tax100 p 0 = 0 ∧ tax100 p 1 = 3 := by
  cases p <;> decide

theorem quarter_boundary :
    bracket .quarterly 900001 = (10, 21000) ∧
    tax100 .quarterly 900001 = 2700010 := by decide

theorem enterprise_9000 :
    assess (some .enterprise) (some true) (some true) (some .quarterly) (some 900000)
      = .separate 900000 .quarterly 2700000 ∧
    900000 = 3 * 300000 ∧ bracket .quarterly 900000 = (3, 0) ∧
    tax100 .monthly 300000 = 900000 ∧ bracket .monthly 900000 = (10, 21000) ∧
    tax100 .monthly 900000 = 6900000 := by decide

end CnLaw.Semantics.RetirementAnnuity
