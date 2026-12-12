import Init.Omega

/-!
# 税收征管法第52条第2款：失误追征的金额与期限边界

第52条第2款给出失误追征的一般期限及可延长的期限。
实施细则第81条和第82条分别限定失误及累计金额口径，第83条规定起算依据。
金额以整数分计；输入为已核实的累计少缴金额及依法确定的起算日和期限末日。
本模型不认定失误，不计算日历末日，不判断延长决定是否作出，也不涵盖第1、3款。
-/
namespace CnLaw.Semantics.TaxRecovery

/-- 实施细则第82条累计十万元的门槛，含本数。 -/
def extensionThresholdFen : Nat := 10_000_000

/-- 同一日期序上的日序，不使用固定天数换算三年或五年。 -/
structure Dates where
  startDay : Nat
  endThreeYears : Nat
  endFiveYears : Nat
  reviewDay : Nat
  deriving DecidableEq, Repr

inductive Window where
  | ordinary
  | extensionEligible
  | outside
  deriving DecidableEq, Repr

/-- `extensionEligible` 只满足模型中的金额与时间条件，不表示已延长。 -/
def classify (arrearsFen : Nat) (d : Dates) : Option Window :=
  if arrearsFen = 0 ∨ d.reviewDay < d.startDay ∨
      d.endThreeYears ≤ d.startDay ∨ d.endFiveYears ≤ d.endThreeYears then
    none
  else if d.reviewDay ≤ d.endThreeYears then
    some .ordinary
  else if d.reviewDay ≤ d.endFiveYears ∧ extensionThresholdFen ≤ arrearsFen then
    some .extensionEligible
  else
    some .outside

theorem invalid_iff (a : Nat) (d : Dates) :
    classify a d = none ↔
      a = 0 ∨ d.reviewDay < d.startDay ∨
        d.endThreeYears ≤ d.startDay ∨ d.endFiveYears ≤ d.endThreeYears := by
  unfold classify
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

theorem ordinary_iff (a : Nat) (d : Dates) :
    classify a d = some .ordinary ↔
      0 < a ∧ d.startDay ≤ d.reviewDay ∧ d.startDay < d.endThreeYears ∧
        d.endThreeYears < d.endFiveYears ∧ d.reviewDay ≤ d.endThreeYears := by
  unfold classify
  split
  · simp; omega
  · split
    · simp; omega
    · split <;> (simp; omega)

theorem extension_iff (a : Nat) (d : Dates) :
    classify a d = some .extensionEligible ↔
      d.startDay < d.endThreeYears ∧ d.endThreeYears < d.endFiveYears ∧
        d.endThreeYears < d.reviewDay ∧ d.reviewDay ≤ d.endFiveYears ∧
          extensionThresholdFen ≤ a := by
  unfold classify
  split
  · simp; unfold extensionThresholdFen at *; omega
  · split
    · simp; omega
    · split <;> (simp; unfold extensionThresholdFen at *; omega)

theorem outside_iff (a : Nat) (d : Dates) :
    classify a d = some .outside ↔
      0 < a ∧ d.startDay < d.endThreeYears ∧ d.endThreeYears < d.endFiveYears ∧
        d.endThreeYears < d.reviewDay ∧
          (d.endFiveYears < d.reviewDay ∨ a < extensionThresholdFen) := by
  unfold classify
  split
  · simp; omega
  · split
    · simp; omega
    · split <;> (simp; omega)

theorem one_fen_boundary (d : Dates)
    (h₁ : d.startDay < d.endThreeYears) (h₂ : d.endThreeYears < d.endFiveYears)
    (h₃ : d.endThreeYears < d.reviewDay) (h₄ : d.reviewDay ≤ d.endFiveYears) :
    classify 9_999_999 d = some .outside ∧
      classify 10_000_000 d = some .extensionEligible := by
  constructor
  · exact (outside_iff _ _).2 ⟨by decide, h₁, h₂, h₃, Or.inr (by decide)⟩
  · exact (extension_iff _ _).2 ⟨h₁, h₂, h₃, h₄, by decide⟩

theorem end_day_examples :
    classify 9_999_999 ⟨1, 100, 200, 100⟩ = some .ordinary ∧
      classify 10_000_000 ⟨1, 100, 200, 200⟩ = some .extensionEligible ∧
        classify 10_000_000 ⟨1, 100, 200, 201⟩ = some .outside := by
  decide

end CnLaw.Semantics.TaxRecovery
