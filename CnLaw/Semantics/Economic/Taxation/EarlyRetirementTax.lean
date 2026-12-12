import CnLaw.Semantics.Economic.Taxation.IncomeTax

/-!
财税〔2018〕164号第五条第（二）项、第九条第（十三）项。
https://12366.chinatax.gov.cn/bzds/081/081-5-15.html
居民个人，按取得年度已确定适用版本。实际年度数由外部核定，仅处理整年。
输入为分，结果为百分之一分，保留分摊余数，不规定申报舍入。
-/
namespace CnLaw.Semantics.EarlyRetirementTax

inductive Payment where
  /-- 已核实正式办理提前退休手续并取得应税一次性补贴。 -/
  | earlyRetirement
  | termination
  | internalRetirement
  deriving DecidableEq

/-- 年均应税额为 x / n 分。交叉相乘选档，返回税率百分数和每年速算扣除数（分）。 -/
def bracket (x n : Nat) : Nat × Nat :=
  if x ≤ 3_600_000 * n then (3, 0)
  else if x ≤ 14_400_000 * n then (10, 252_000)
  else if x ≤ 30_000_000 * n then (20, 1_692_000)
  else if x ≤ 42_000_000 * n then (25, 3_192_000)
  else if x ≤ 66_000_000 * n then (30, 5_292_000)
  else if x ≤ 96_000_000 * n then (35, 8_592_000)
  else (45, 18_192_000)

/-- 合计税额（百分之一分）。在乘回年度数后约去分母，速算扣除数也乘年度数。 -/
def tax (x n : Nat) : Nat :=
  let b := bracket x n
  x * b.1 - b.2 * n * 100

/-- none 表示本公式不处理该输入。年费用标准依据个税法第六条第一款第一项。 -/
def assess (p : Payment) (year amount n : Nat) : Option Nat :=
  if p = .earlyRetirement ∧ 2019 ≤ year ∧ 0 < n then
    some (tax (amount - 6_000_000 * n) n)
  else none

theorem excluded_iff (p : Payment) (year amount n : Nat) :
    assess p year amount n = none ↔
      p ≠ .earlyRetirement ∨ year < 2019 ∨ n = 0 := by
  unfold assess
  by_cases hp : p = .earlyRetirement <;> simp [hp] <;> omega

/-- 按各级边际税率增量独立重算。每超过一道门槛，仅对超出部分加征税率差。 -/
def progressive (x n : Nat) : Nat :=
  x * 3 + (x - 3_600_000 * n) * 7 + (x - 14_400_000 * n) * 10 +
    (x - 30_000_000 * n) * 5 + (x - 42_000_000 * n) * 5 +
    (x - 66_000_000 * n) * 5 + (x - 96_000_000 * n) * 10

theorem tax_eq_progressive (x n : Nat) (hn : 0 < n) :
    tax x n = progressive x n := by
  unfold tax bracket progressive
  repeat' split
  all_goals dsimp at * <;> omega

theorem assessed (year amount n : Nat) (hy : 2019 ≤ year) (hn : 0 < n) :
    assess .earlyRetirement year amount n =
      some (progressive (amount - 6_000_000 * n) n) := by
  simp [assess, hy, hn, tax_eq_progressive _ _ hn]

theorem zero_iff (year amount n : Nat) (hy : 2019 ≤ year) (hn : 0 < n) :
    assess .earlyRetirement year amount n = some 0 ↔ amount ≤ 6_000_000 * n := by
  rw [assessed year amount n hy hn, Option.some.injEq]
  unfold progressive
  omega

/-- 任意正年度数下，六处年均上限与补贴总额多一分的档位。 -/
theorem thresholds (n : Nat) (hn : 0 < n) :
    bracket (3_600_000 * n) n = (3, 0) ∧
    bracket (3_600_000 * n + 1) n = (10, 252_000) ∧
    bracket (14_400_000 * n) n = (10, 252_000) ∧
    bracket (14_400_000 * n + 1) n = (20, 1_692_000) ∧
    bracket (30_000_000 * n) n = (20, 1_692_000) ∧
    bracket (30_000_000 * n + 1) n = (25, 3_192_000) ∧
    bracket (42_000_000 * n) n = (25, 3_192_000) ∧
    bracket (42_000_000 * n + 1) n = (30, 5_292_000) ∧
    bracket (66_000_000 * n) n = (30, 5_292_000) ∧
    bracket (66_000_000 * n + 1) n = (35, 8_592_000) ∧
    bracket (96_000_000 * n) n = (35, 8_592_000) ∧
    bracket (96_000_000 * n + 1) n = (45, 18_192_000) := by
  simp (disch := omega) only [bracket, ite_eq_left, ite_eq_right, and_self]

/-- 单年时仅在最终取整到分后与仓内综合所得速算法对照。 -/
theorem annual_agreement (x : Nat) :
    tax x 1 / 100 = IncomeTax.comprehensiveTaxQuickFen x := by
  simp only [tax, bracket, Nat.mul_one, IncomeTax.comprehensiveTaxQuickFen]
  repeat' split
  all_goals dsimp at * <;> omega

theorem acceptance :
    assess .earlyRetirement 2025 24_000_000 3 = some 18_000_000 ∧
    assess .earlyRetirement 2025 28_800_001 3 = some 32_400_010 := by
  decide

end CnLaw.Semantics.EarlyRetirementTax
