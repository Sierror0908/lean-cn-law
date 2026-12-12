import CnLaw.Kernel.Basic

/-!
《事业单位人事管理条例》第十六条（国务院令第652号，自2014年7月1日起施行）。
见 corpus/public_institution_article_16.md。仅检查该条解除要件，不认定合同已解除。
-/
namespace CnLaw.Semantics.InstitutionAssessment

/-- 适用性及其他禁止解除事由须另行核清。不适用、有禁止事由或尚待核实均不作判断。 -/
inductive Scope where
  | cleared
  | excluded
  | unresolved

/-- 单位向该工作人员作出的解除通知。书面通知的提前日数由外部核定。 -/
inductive Notice where
  | absent
  | oral
  | written (days : Nat)

/-- 截至本考核年度连续获不合格的年数（本年未获该档为零），以及是否已认定不同意调岗。 -/
structure Record where
  consecutive : Nat
  disagrees : Bool

/-- 两条路径共用书面通知门槛。只接受已查明的考核、调岗和通知事实。 -/
def check (scope : Scope) (r : Record) (notice : Notice) : Option Bool :=
  match scope with
  | .excluded | .unresolved => none
  | .cleared =>
    match notice with
    | .absent | .oral => some false
    | .written days =>
      some (decide (1 ≤ r.consecutive) && (r.disagrees || decide (2 ≤ r.consecutive)) &&
        decide (30 ≤ days))

theorem withheld_iff (s : Scope) (r : Record) (n : Notice) :
    check s r n = none ↔ s ≠ .cleared := by
  cases s <;> cases n <;> simp [check]

theorem satisfied_iff (s : Scope) (r : Record) (n : Notice) :
    check s r n = some true ↔ s = .cleared ∧
      ((1 ≤ r.consecutive ∧ r.disagrees = true) ∨ 2 ≤ r.consecutive) ∧
      ∃ d, n = .written d ∧ 30 ≤ d := by
  cases s <;> cases n <;> simp [check]
  cases r.disagrees <;> simp <;> omega

theorem no_current_failure (b : Bool) (n : Notice) :
    check .cleared ⟨0, b⟩ n = some false := by
  cases n <;> rfl

theorem single_failure (b : Bool) (d : Nat) :
    check .cleared ⟨1, b⟩ (.written d) = some (b && decide (30 ≤ d)) := by
  simp [check]

theorem repeated_failure (k d : Nat) (b : Bool) :
    check .cleared ⟨k + 2, b⟩ (.written d) = some (decide (30 ≤ d)) := by
  simp [check, show 1 ≤ k + 2 by omega, show 2 ≤ k + 2 by omega]

theorem no_writing (r : Record) :
    check .cleared r .absent = some false ∧ check .cleared r .oral = some false :=
  ⟨rfl, rfl⟩

theorem short_notice (r : Record) (d : Nat) (h : d < 30) :
    check .cleared r (.written d) = some false := by
  simp [check, Nat.not_le.mpr h]

theorem notice_boundary (r : Record) :
    check .cleared r (.written 29) = some false ∧
    (check .cleared r (.written 30) = some true ↔
      (1 ≤ r.consecutive ∧ r.disagrees = true) ∨ 2 ≤ r.consecutive) := by
  exact ⟨short_notice r 29 (by decide), by simp [satisfied_iff]⟩

example : check .cleared ⟨2, false⟩ (.written 30) = some true := rfl
example : check .cleared ⟨2, false⟩ (.written 29) = some false := rfl

end CnLaw.Semantics.InstitutionAssessment
