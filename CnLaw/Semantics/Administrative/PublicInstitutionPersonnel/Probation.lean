import CnLaw.Generated.Administrative.PublicInstitutionPersonnel

/-!
《事业单位人事管理条例》第12、13条（国务院令第652号，2014年7月1日起施行）。
限已确认适用本版条例的事业单位聘用合同。期限为约定的整月数，不舍入零头。
是否初次就业须另行查明，不能用是否第一次进入本单位代替。
-/
namespace CnLaw.Semantics.InstitutionProbation

/-- 低于第12条一般期限时保留复核空间。后两种结果均达到一般期限。 -/
inductive Result where
  | belowGeneralTerm
  | termOnly
  | probation (months : Nat)
  deriving DecidableEq, Repr

/-- 零月输入不受理。只有 probation 给出第13条确定的月数。 -/
def assess (firstEmployment : Bool) (termMonths : Nat) : Option Result :=
  if termMonths = 0 then none
  else if termMonths < 3 * 12 then some .belowGeneralTerm
  else if firstEmployment then some (.probation 12)
  else some .termOnly

theorem invalid_iff (first : Bool) (m : Nat) :
    assess first m = none ↔ m = 0 := by
  unfold assess
  repeat' split
  all_goals simp_all <;> omega

theorem below_general_iff (first : Bool) (m : Nat) :
    assess first m = some .belowGeneralTerm ↔ 0 < m ∧ m < 36 := by
  unfold assess
  repeat' split
  all_goals simp_all <;> omega

theorem term_only_iff (first : Bool) (m : Nat) :
    assess first m = some .termOnly ↔ first = false ∧ 36 ≤ m := by
  unfold assess
  repeat' split
  all_goals simp_all <;> omega

/-- 同时刻画两个触发条件和唯一的试用期长度。 -/
theorem probation_iff (first : Bool) (m p : Nat) :
    assess first m = some (.probation p) ↔ first = true ∧ 36 ≤ m ∧ p = 12 := by
  unfold assess
  repeat' split
  all_goals simp_all <;> omega

theorem prior_employment (m p : Nat) :
    assess false m ≠ some (.probation p) := by
  simp [probation_iff]

/-- 对所有整月合同，初次就业时多一个月首次触发本条的唯一边界。 -/
theorem crossing_iff (m : Nat) :
    (assess true m = some .belowGeneralTerm ∧
     assess true (m + 1) = some (.probation 12)) ↔ m = 35 := by
  simp [below_general_iff, probation_iff]
  omega

example : assess true 36 = some (.probation 12) := by decide
example : assess false 36 = some .termOnly := by decide
example : assess true 35 = some .belowGeneralTerm := by decide

end CnLaw.Semantics.InstitutionProbation
