import CnLaw.Generated.Social.WorkInjuryAdminInterp
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition

/-! 法释〔2014〕9号（2014-09-01 起施行）第3条第1款第（一）项。
只核验社会保险行政部门认定何单位承担工伤保险责任时法院应予支持。
劳动关系、工伤事故和履职对象均由外部查明。 -/

namespace CnLaw.Semantics.WorkInjuryMultipleEmployers

def source : Option TextPosition :=
  TextPosition.ofPath? Generated.corpusDigest? Generated.WorkInjuryAdminInterp.sec_3 [1, 1]

theorem source_exists : source.isSome = true := by decide

/-- 事故时实际履职对象。不能唯一确定时用 unknown。 -/
inductive Assignment where
  | workingFor (employer : Nat)
  | noEmployerTask
  | unknown
  deriving DecidableEq, Repr

/-- 单位编号只表示身份。仅列事故时已确认同时存在劳动关系的单位，重复记录不增加单位数。 -/
structure Facts where
  employers : List Nat
  workInjury : Option Bool
  assignment : Assignment

/-- none 表示本项无法给出单位，留待核查，不排除其他责任依据。 -/
def responsible (f : Facts) : Option Nat :=
  match f.assignment with
  | .workingFor e =>
    if f.workInjury = some true ∧ e ∈ f.employers ∧ f.employers.any (· != e) then
      some e
    else none
  | .noEmployerTask | .unknown => none

theorem responsible_iff (f : Facts) (e : Nat) :
    responsible f = some e ↔
      f.assignment = .workingFor e ∧ f.workInjury = some true ∧
      e ∈ f.employers ∧ ∃ other ∈ f.employers, other ≠ e := by
  cases f with
  | mk es injury task =>
    cases task <;> simp [responsible, List.any_eq_true]
    grind

theorem pending_iff (f : Facts) :
    responsible f = none ↔
      ∀ e, f.assignment = .workingFor e → f.workInjury = some true →
        e ∈ f.employers → ∀ other ∈ f.employers, other = e := by
  rw [← Option.not_isSome_iff_eq_none, Option.isSome_iff_exists]
  simp [responsible_iff]

/-- 甲乙不同且均已确认时，其他劳动关系或重复记录不改变乙的归责。 -/
theorem only_assigned_employer (es : List Nat) (a b : Nat)
    (ha : a ∈ es) (hb : b ∈ es) (hne : a ≠ b) :
    responsible ⟨es, some true, .workingFor b⟩ = some b ∧
    responsible ⟨es, some true, .workingFor b⟩ ≠ some a := by
  have h := (responsible_iff ⟨es, some true, .workingFor b⟩ b).2
    ⟨rfl, rfl, hb, a, ha, hne⟩
  exact ⟨h, by rw [h]; simp [Ne.symm hne]⟩

example : responsible ⟨[1, 2], some true, .workingFor 2⟩ = some 2 := by decide
example : responsible ⟨[1, 2, 3], some true, .workingFor 1⟩ = some 1 := by decide
example : responsible ⟨[1, 1], some true, .workingFor 1⟩ = none := by decide
example : responsible ⟨[1, 2], some true, .workingFor 3⟩ = none := by decide
example : responsible ⟨[1, 2], some true, .noEmployerTask⟩ = none := by decide
example : responsible ⟨[1, 2], some true, .unknown⟩ = none := by decide
example : responsible ⟨[1, 2], none, .workingFor 2⟩ = none := by decide

end CnLaw.Semantics.WorkInjuryMultipleEmployers
