import CnLaw.Generated.Administrative.PublicInstitutionPersonnelArticle14

/-!
《事业单位人事管理条例》第十四条（国务院令第652号，自2014年7月1日起施行）。
限已确认适用本条的工作人员。两个期限在同一时点精确为整月，不取整。
-/
namespace CnLaw.Semantics.PublicInstitutionRetirement

/-- 本单位连续工作月数、距本人法定退休年龄的月数、本人是否提出订立聘用至退休合同。
到龄或超过该年龄时返回 none。some false 只表示本条未触发。 -/
def mustContract (continuous : Nat) (remaining : Int) (requested : Bool) : Option Bool :=
  if remaining ≤ 0 then none
  else some (decide (120 ≤ continuous ∧ remaining < 120) && requested)

theorem outside_iff (c : Nat) (r : Int) (q : Bool) :
    mustContract c r q = none ↔ r ≤ 0 := by
  simp [mustContract]

theorem required_iff (c : Nat) (r : Int) (q : Bool) :
    mustContract c r q = some true ↔
      120 ≤ c ∧ 0 < r ∧ r < 120 ∧ q = true := by
  cases q <;> simp [mustContract] <;> omega

theorem not_triggered_iff (c : Nat) (r : Int) (q : Bool) :
    mustContract c r q = some false ↔
      0 < r ∧ (c < 120 ∨ 120 ≤ r ∨ q = false) := by
  cases q <;> simp [mustContract] <;> omega

theorem ten_years_remaining (c : Nat) (q : Bool) :
    mustContract c 120 q = some false := by
  simp [not_triggered_iff]

theorem short_service (c : Nat) (r : Int) (q : Bool) (hc : c < 120) (hr : 0 < r) :
    mustContract c r q = some false :=
  (not_triggered_iff ..).2 ⟨hr, Or.inl hc⟩

theorem no_request (c : Nat) (r : Int) (hr : 0 < r) :
    mustContract c r false = some false := by
  simp [not_triggered_iff, hr]

theorem ten_years_service (r : Int) (q : Bool) (hr : 0 < r) (lt : r < 120) :
    mustContract 120 r q = some q := by
  simp [mustContract, Int.not_le.mpr hr, lt]

example : mustContract 120 120 true = some false := by decide
example : mustContract 120 119 true = some true := by decide
example : mustContract 119 119 true = some false := by decide
example : mustContract 120 119 false = some false := by decide
example : mustContract 120 0 true = none := by decide

end CnLaw.Semantics.PublicInstitutionRetirement
