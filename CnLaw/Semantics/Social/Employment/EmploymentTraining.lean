import CnLaw.Kernel.Basic

/-!
《就业补助资金管理办法》（财社〔2026〕1号）第六条第（一）项第1、4目及第九、十条。
https://sbs.mof.gov.cn/zxzyzf/jybzzj/202601/t20260119_3982161.htm
仅核验已查明事实下两条个人申请路径的列明条件。版本、地方规则及最终给付另核。
-/
namespace CnLaw.Semantics.EmploymentTraining

/-- 仅输入本次活动取得、经核实合规的列举证书。 -/
inductive Certificate where
  | qualification
  | skillLevel
  | specialAbility
  | completion
  deriving DecidableEq

def assessmentKind : Certificate → Bool
  | .completion => false
  | _ => true

/-- 每次申请单独核定。重复指同一项目与失业保险补贴重复享受。 -/
structure Applicant where
  inFiveGroups : Bool
  onPublicPayrollEstablishment : Bool
  duplicateBenefit : Bool

def common (a : Applicant) : Bool :=
  a.inFiveGroups && !a.onPublicPayrollEstablishment && !a.duplicateBenefit

/-- 第1目。次数是该人此前累计享受的职业培训补贴次数。 -/
def training (a : Applicant) (attended : Bool) (afterTraining : List Certificate)
    (prior : Nat) : Bool :=
  common a && attended && !afterTraining.isEmpty && decide (prior < 3)

/-- 第4目。工种使用统一编号，履历只记录本次以前通过的职业技能评价。 -/
def assessment (a : Applicant) (passed : Bool) (trade : Nat)
    (previousPasses : List Nat) (earned : List Certificate) : Bool :=
  common a && passed && decide (trade ∉ previousPasses) && earned.any assessmentKind

theorem training_iff (a : Applicant) (t : Bool) (cs : List Certificate) (n : Nat) :
    training a t cs n = true ↔
      a.inFiveGroups = true ∧ a.onPublicPayrollEstablishment = false ∧
      a.duplicateBenefit = false ∧ t = true ∧ cs ≠ [] ∧ n + 1 ≤ 3 := by
  simp [training, common, and_assoc, Nat.lt_iff_add_one_le]

theorem assessment_iff (a : Applicant) (p : Bool) (k : Nat) (hs : List Nat)
    (cs : List Certificate) :
    assessment a p k hs cs = true ↔
      a.inFiveGroups = true ∧ a.onPublicPayrollEstablishment = false ∧
      a.duplicateBenefit = false ∧ p = true ∧ k ∉ hs ∧
      (∃ c ∈ cs, c ≠ .completion) := by
  have kind (c : Certificate) : assessmentKind c = true ↔ c ≠ .completion := by
    cases c <;> decide
  simp [assessment, common, List.any_eq_true, kind, and_assoc]

theorem empty_evidence (a : Applicant) (t p : Bool) (n k : Nat) (hs : List Nat) :
    training a t [] n = false ∧ assessment a p k hs [] = false := by
  simp [training, assessment]

theorem completion_only (a : Applicant) (n k : Nat) (hs : List Nat)
    (cs : List Certificate) (present : cs ≠ []) (only : ∀ c ∈ cs, c = .completion) :
    (training a true cs n = true ↔ common a = true ∧ n < 3) ∧
    assessment a true k hs cs = false := by
  constructor
  · simp [training, present]
  · rw [← Bool.not_eq_true, assessment_iff]
    rintro ⟨_, _, _, _, _, c, hc, hne⟩
    exact hne (only c hc)

theorem training_cap (a : Applicant) (t : Bool) (cs : List Certificate)
    (n : Nat) (full : 3 ≤ n) : training a t cs n = false := by
  simp [training, Nat.not_lt.mpr full]

theorem third_but_no_fourth (a : Applicant) (ok : common a = true)
    (cs : List Certificate) (present : cs ≠ []) :
    training a true cs 2 = true ∧ training a true cs 3 = false := by
  simp [training, ok, present]

theorem prior_same_trade (a : Applicant) (p : Bool) (k : Nat) (hs : List Nat)
    (cs : List Certificate) (seen : k ∈ hs) : assessment a p k hs cs = false := by
  simp [assessment, seen]

theorem other_trade_irrelevant (a : Applicant) (p : Bool) (k j : Nat) (hs : List Nat)
    (cs : List Certificate) (different : k ≠ j) :
    assessment a p k (j :: hs) cs = assessment a p k hs cs := by
  simp [assessment, different]

theorem first_pass_with_certificate (a : Applicant) (ok : common a = true)
    (k : Nat) (hs : List Nat) (first : k ∉ hs) (cs : List Certificate)
    (c : Certificate) (mem : c ∈ cs) (valid : c ≠ .completion) :
    assessment a true k hs cs = true := by
  simp [assessment, ok, first, List.any_eq_true]
  exact ⟨c, mem, by cases c <;> simp_all [assessmentKind]⟩

theorem completion_irrelevant (a : Applicant) (p : Bool) (k : Nat) (hs : List Nat)
    (cs : List Certificate) :
    assessment a p k hs (.completion :: cs) = assessment a p k hs cs := by
  simp [assessment, assessmentKind]

theorem common_exclusions (a : Applicant) (t p : Bool) (n k : Nat)
    (hs : List Nat) (tc ec : List Certificate)
    (bar : a.inFiveGroups = false ∨ a.onPublicPayrollEstablishment = true ∨
      a.duplicateBenefit = true) :
    training a t tc n = false ∧ assessment a p k hs ec = false := by
  rcases bar with h | h | h <;> simp [training, assessment, common, h]

def demoOutput : IO Unit := do
  let a : Applicant := ⟨true, false, false⟩
  let cs : List Certificate := [.completion]
  IO.println "《就业补助资金管理办法》第六条 城镇登记失业人员，仅有培训合格证书"
  IO.println s!"    已享受2次、3次时的培训条件及同工种初次评价条件：{training a true cs 2} / {training a true cs 3} / {assessment a true 1 [] cs}"

end CnLaw.Semantics.EmploymentTraining
