import Std.Time.Date.PlainDate
import CnLaw.Semantics.Shared.LookupProvisionGenerated

/-! 沪府规〔2023〕18号第十六、二十八条。仅以死亡日选择版本。
    领取人资格、户籍区及原标准是否适用由外部核定。 -/
namespace CnLaw.Semantics.ShanghaiResidentPensionDeath

open Std.Time (PlainDate)

/-- 以公历年月编码，十二月加一即次年一月。 -/
def monthIndex (d : PlainDate) : Int := 12 * d.year.toInt + d.month.toInt

def inEdition (d : PlainDate) : Bool :=
  decide (2024 * 12 + 5 ≤ monthIndex d ∧ monthIndex d < 2029 * 12 + 5)

/-- 只判断第十六条的死亡停发事由。false 不表示其他条件均满足。 -/
def stopped (death : PlainDate) (recipient : Bool) (query : PlainDate) : Option Bool :=
  if recipient && inEdition death then
    some (decide (monthIndex death + 1 ≤ monthIndex query))
  else none

theorem stopped_none_iff (d q : PlainDate) (r : Bool) :
    stopped d r q = none ↔ r = false ∨ inEdition d = false := by
  cases r <;> simp [stopped]

theorem stopped_iff (d q : PlainDate) (r : Bool) (b : Bool) :
    stopped d r q = some b ↔ r = true ∧ inEdition d = true ∧
      b = decide (monthIndex d < monthIndex q) := by
  have h : (monthIndex d + 1 ≤ monthIndex q) = (monthIndex d < monthIndex q) :=
    propext (by omega)
  simp [stopped, h, and_assoc]
  grind

theorem december_rollover (d q : PlainDate) (hd : inEdition d = true)
    (dec : d.month.toInt = 12) (jan : q.month.toInt = 1)
    (year : q.year.toInt = d.year.toInt + 1) :
    monthIndex q = monthIndex d + 1 ∧ stopped d true q = some true := by
  rw [stopped_iff]
  simp [hd, monthIndex, dec, jan, year]
  <;> omega

/-- 家属可领取的标准和最终财政负担（分），不表示支付已经办结。 -/
structure Funding (District : Type) where
  familyFen : Nat
  municipalFen : Nat
  districtFen : Nat
  liableDistrict : District

variable {District : Type}

/-- 户籍区为已核定的领域值。标准调整或未确认时不套用原金额。 -/
def funding (death : PlainDate) (recipient originalRate : Bool)
    (hukou : District) : Option (Funding District) :=
  if recipient && inEdition death && originalRate then
    let total := 600_000
    some ⟨total, total / 2, total / 2, hukou⟩
  else none

theorem funding_none_iff (d : PlainDate) (r rate : Bool) (a : District) :
    funding d r rate a = none ↔ r = false ∨ inEdition d = false ∨ rate = false := by
  cases r <;> cases rate <;> simp [funding]

theorem funding_iff (d : PlainDate) (r rate : Bool) (a : District) (f : Funding District) :
    funding d r rate a = some f ↔ r = true ∧ inEdition d = true ∧ rate = true ∧
      f.familyFen = 600_000 ∧ 2 * f.municipalFen = f.familyFen ∧
      2 * f.districtFen = f.familyFen ∧ f.municipalFen + f.districtFen = f.familyFen ∧
      f.liableDistrict = a := by
  cases f
  simp [funding, and_assoc]
  grind

/-- 沪人社规〔2024〕4号八（三）。只检查该项所涉多领、冒领款尚待追回的余额。 -/
def recoveryClear (outstandingFen : Nat) : Bool := outstandingFen == 0

theorem recovery_boundary (n : Nat) :
    recoveryClear n = true ↔ n = 0 := by simp [recoveryClear]

def juneDeath : PlainDate := ⟨2026, 6, 15, by decide⟩

theorem june_example (a : District) :
    stopped juneDeath true ⟨2026, 6, 30, by decide⟩ = some false ∧
    stopped juneDeath true ⟨2026, 7, 1, by decide⟩ = some true ∧
    funding juneDeath true true a = some ⟨600_000, 300_000, 300_000, a⟩ :=
  ⟨by decide, by decide, rfl⟩

theorem edition_boundaries :
    [⟨2024, 4, 30, by decide⟩, ⟨2024, 5, 1, by decide⟩,
     ⟨2029, 4, 30, by decide⟩, ⟨2029, 5, 1, by decide⟩].map inEdition =
      [false, true, true, false] ∧
    [20240430, 20240501, 20290430, 20290501].map (fun day =>
      [1, 2, 3].all fun p => (CorpusPosition.pinAt "shanghai_resident_pension_measures"
        day ⟨16, 0⟩ [p]).isSome) = [false, true, true, false] := by decide

end CnLaw.Semantics.ShanghaiResidentPensionDeath
