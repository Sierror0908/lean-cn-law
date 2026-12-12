import Std

/-!
《劳动保障监察条例》第十七条（国务院令第423号，2004年12月1日起施行）。
只比较已立案并完成调查的案件。输入是自立案之日起至完成时核定的计入工作日数，
零表示尚未经过一个计入的工作日。日历换算、事实待核及调查后的决定期限另行处理。
-/

namespace CnLaw.Semantics.LaborInspectionInvestigation

/-- 三项事实均须已核实。批准指劳动保障行政部门负责人批准，延长指实际采用30个工作日延期。 -/
structure Extension where
  complex : Bool
  approved : Bool
  extended : Bool

/-- 仅有批准或仅有延期记录都不足以改变期限。 -/
def limit (e : Extension) : Nat :=
  if e.complex && e.approved && e.extended then 60 + 30 else 60

def timely (workdays : Nat) (e : Extension) : Bool :=
  decide (workdays ≤ limit e)

theorem limit_bounds (e : Extension) : limit e = 60 ∨ limit e = 90 := by
  unfold limit
  split <;> simp

theorem within_sixty (d : Nat) (e : Extension) (h : d ≤ 60) : timely d e = true := by
  simp only [timely, decide_eq_true_eq]
  have := limit_bounds e
  omega

theorem extension_window (d : Nat) (e : Extension) (lo : 60 < d) (hi : d ≤ 90) :
    timely d e = true ↔ e.complex = true ∧ e.approved = true ∧ e.extended = true := by
  simp only [timely, limit, decide_eq_true_eq, Bool.and_eq_true, and_assoc]
  split
  · rename_i h
    exact iff_of_true hi h
  · rename_i h
    exact iff_of_false (Nat.not_le.mpr lo) h

theorem beyond_ninety (d : Nat) (e : Extension) (h : 90 < d) : timely d e = false := by
  simp only [timely, decide_eq_false_iff_not]
  have := limit_bounds e
  omega

theorem endpoints (e : Extension) :
    timely 0 e = true ∧ timely 60 e = true ∧
    timely (limit e) e = true ∧ timely (limit e + 1) e = false := by
  exact ⟨within_sixty _ e (by decide), within_sixty _ e (by decide),
    by simp [timely], by simp [timely]⟩

example : timely 75 ⟨true, false, true⟩ = false := by decide
example : timely 75 ⟨true, true, true⟩ = true := by decide

end CnLaw.Semantics.LaborInspectionInvestigation
