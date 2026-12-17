import CnLaw.Semantics.Economic.Taxation.IncomeTax

/-!
《个人所得税法》第六条（2018 年修正，2019 年起施行）稿酬折算回归。
以分为单位，对照现有模型与保留中间精度、末步向下取整的算术基准。
条文给出比例，取整时点仍需核对征管依据。两种运算的差异不作法律定性。
-/
namespace CnLaw.Examples.IncomeTaxRoyaltyRounding
open CnLaw.Semantics.IncomeTax

/-- 只改变稿酬的中间精度，其他三类收入保持各自的计量方式。 -/
def singleFloor (g : ComprehensiveGross) : Nat :=
  g.salaryFen + g.laborServiceFen * 4 / 5 + g.royaltyFen * 14 / 25 + g.franchiseFen * 4 / 5

/-- 一个周期内差一分的所有余数。 -/
def losesFen (n : Nat) : Bool := [2, 6, 9, 11, 18, 22].contains (n % 25)

private theorem cycle : ∀ r : Fin 25, r.val * 14 / 25 =
    (r.val * 80 / 100) * 70 / 100 + (losesFen r.val).toNat := by decide

/-- 对任意四类收入，分步取整至多少一分，并精确给出全部差异点。 -/
theorem income_gap (g : ComprehensiveGross) :
    singleFloor g = comprehensiveIncomeAmountFen g + (losesFen g.royaltyFen).toNat := by
  have h := cycle ⟨g.royaltyFen % 25, Nat.mod_lt _ (by decide)⟩
  simp only [losesFen, Nat.mod_mod] at h
  have rate (n : Nat) : n * 80 / 100 = n * 4 / 5 := by omega
  have first (n : Nat) : n * 80 / 100 = n % 25 * 80 / 100 + 20 * (n / 25) := by omega
  have second (a b : Nat) : (a + 20 * b) * 70 / 100 = a * 70 / 100 + 14 * b := by omega
  have direct (n : Nat) : n * 14 / 25 = n % 25 * 14 / 25 + 14 * (n / 25) := by omega
  simp only [singleFloor, comprehensiveIncomeAmountFen, losesFen]
  rw [rate g.laborServiceFen, rate g.franchiseFen, first g.royaltyFen, second, direct, h]
  omega

/-- 对照税基。专项扣除的资格及金额核定仍由调用者负责。 -/
def referenceBase (g : ComprehensiveGross) (s : Nat) (d : SpecialAdditionalDeductions)
    (o : Nat) : Nat := singleFloor g - (6_000_000 + s + specialAdditionalTotalFen d + o)

/-- 总扣除高于分步收入时，一分差异被零下限吸收。恰好相等时仍会传递。 -/
theorem taxable_gap (g : ComprehensiveGross) (s : Nat) (d : SpecialAdditionalDeductions)
    (o : Nat) : referenceBase g s d o = comprehensiveTaxableIncomeFen g s d o +
      (if losesFen g.royaltyFen = true ∧
        6_000_000 + s + specialAdditionalTotalFen d + o ≤ comprehensiveIncomeAmountFen g
       then 1 else 0) := by
  unfold referenceBase comprehensiveTaxableIncomeFen
  rw [income_gap]
  cases losesFen g.royaltyFen <;> simp <;> split <;> omega

/-- 七档速算公式在任意相邻两分之间至多增加一分，包括跨档。 -/
theorem tax_step (x : Nat) :
    comprehensiveTaxQuickFen (x + 1) = comprehensiveTaxQuickFen x ∨
    comprehensiveTaxQuickFen (x + 1) = comprehensiveTaxQuickFen x + 1 := by
  unfold comprehensiveTaxQuickFen
  repeat' first | split | omega

/-- 同一年度合计输入下，税额差也只有零或一分。 -/
theorem tax_gap (g : ComprehensiveGross) (s : Nat) (d : SpecialAdditionalDeductions) (o : Nat) :
    let t := comprehensiveTaxQuickFen (comprehensiveTaxableIncomeFen g s d o)
    let u := comprehensiveTaxQuickFen (referenceBase g s d o)
    u = t ∨ u = t + 1 := by
  dsimp only
  rw [taxable_gap]
  split
  · exact tax_step _
  · exact Or.inl rfl

/-- 工资 59944.33 元，稿酬 100.02 元，无其他收入和额外扣除。 -/
theorem first_tax_cent :
    let g : ComprehensiveGross := ⟨5_994_433, 0, 10_002, 0⟩
    let d : SpecialAdditionalDeductions := ⟨[], [], 0, false, 0, 0, .none, 0, false, 0, 0⟩
    d.valid = true ∧ comprehensiveTaxableIncomeFen g 0 d 0 = 33 ∧ referenceBase g 0 d 0 = 34 ∧
    comprehensiveTaxQuickFen (comprehensiveTaxableIncomeFen g 0 d 0) = 0 ∧
    comprehensiveTaxQuickFen (referenceBase g 0 d 0) = 1 := by decide

end CnLaw.Examples.IncomeTaxRoyaltyRounding
