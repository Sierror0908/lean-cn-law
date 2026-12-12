import Std.Time.Date.PlainDate

/-!
《上海市城乡居民基本养老保险办法》（沪府规〔2023〕18号）第十三条第一、二款。
https://www.shanghai.gov.cn/qtsj/20250610/ef1f63e47f4d4d0697632a54aacc67cc.html
仅计算领取期间两项月增额。第十一条的领取资格、年限认定、停复发和起算月由外部核定。
-/

namespace CnLaw.Semantics.ShanghaiResidentPensionIncrease

/-- 计发日、当期是否已核定按本办法领取、累计缴费整年、计发所用周岁。 -/
structure Facts where
  day : Std.Time.PlainDate
  receiving : Bool
  years : Nat
  age : Nat

/-- 第二十八条的版本窗口，两端均计入。 -/
def inForce (day : Std.Time.PlainDate) : Bool :=
  let key := day.year.toInt * 10000 + day.month.toInt * 100 + day.day.toInt
  decide (20240501 ≤ key ∧ key ≤ 20290430)

/-- 纯算术，单位为分。自然数截减使过渡免缴人员的长缴部分为零。 -/
def totalFen (years age : Nat) : Nat :=
  (years - 15) * 2000 + (if age < 70 then 0 else if age < 80 then 1000 else 2000)

/-- 未满六十岁的老农保待遇等不在本规则内。 -/
def monthlyFen (f : Facts) : Option Nat :=
  if inForce f.day ∧ f.receiving ∧ 60 ≤ f.age then some (totalFen f.years f.age)
  else none

theorem none_iff (f : Facts) :
    monthlyFen f = none ↔ inForce f.day = false ∨ f.receiving = false ∨ f.age < 60 := by
  cases hd : inForce f.day <;> cases hr : f.receiving <;> simp [monthlyFen, hd, hr]

theorem some_iff (f : Facts) (n : Nat) :
    monthlyFen f = some n ↔ inForce f.day ∧ f.receiving ∧ 60 ≤ f.age ∧
      totalFen f.years f.age = n := by
  unfold monthlyFen
  split <;> simp_all <;> grind

theorem zero_iff (f : Facts) :
    monthlyFen f = some 0 ↔ inForce f.day ∧ f.receiving ∧ 60 ≤ f.age ∧
      f.years ≤ 15 ∧ f.age < 70 := by
  rw [some_iff]
  unfold totalFen
  grind

theorem never_one_fen (f : Facts) : monthlyFen f ≠ some 1 := by
  rw [Ne, some_iff]
  unfold totalFen
  grind

theorem year_step (years age : Nat) :
    totalFen (years + 1) age = totalFen years age + (if years < 15 then 0 else 2000) := by
  unfold totalFen
  grind

theorem age_bands (years age : Nat) :
    (age < 70 → totalFen years age = (years - 15) * 2000) ∧
    (70 ≤ age → age < 80 → totalFen years age = (years - 15) * 2000 + 1000) ∧
    (80 ≤ age → totalFen years age = (years - 15) * 2000 + 2000) := by
  unfold totalFen
  grind

theorem age_step (years age : Nat) :
    totalFen years (age + 1) = totalFen years age +
      (if age = 69 ∨ age = 79 then 1000 else 0) := by
  unfold totalFen
  grind

theorem version_endpoints :
    inForce ⟨2024, 4, 30, by decide⟩ = false ∧ inForce ⟨2024, 5, 1, by decide⟩ ∧
    inForce ⟨2029, 4, 30, by decide⟩ ∧ inForce ⟨2029, 5, 1, by decide⟩ = false := by
  decide

def sample (age : Nat) : Facts := ⟨⟨2026, 6, 1, by decide⟩, true, 17, age⟩

theorem examples_checked :
    monthlyFen (sample 79) = some 5000 ∧ monthlyFen (sample 80) = some 6000 ∧
    monthlyFen { sample 80 with years := 0 } = some 2000 ∧
    monthlyFen { sample 69 with years := 15 } = some 0 ∧
    monthlyFen { sample 79 with receiving := false } = none := by decide

end CnLaw.Semantics.ShanghaiResidentPensionIncrease
