import Std

/-!
《香港澳门台湾居民在内地（大陆）参加社会保险暂行办法》
（两部门令第41号，2020年1月1日起施行）第1条、第2条第1款、第11、12条。
https://www.nhsa.gov.cn/art/2019/11/30/art_104_6466.html
只判断受雇路径。none 表示待核，some false 表示已核实为否。
-/
namespace CnLaw.Semantics.HmtEmployeeInsurance

inductive Resident where
  | hongKong (chineseCitizen : Option Bool)
  | macao (chineseCitizen : Option Bool)
  | taiwan
  | other
  | unknown

def covered : Resident → Option Bool
  | .hongKong c | .macao c => c
  | .taiwan => some true
  | .other => some false
  | .unknown => none

structure Employment where
  resident : Resident
  mainlandEmployerLawfullyRegistered : Option Bool
  lawfullyHired : Option Bool

structure Election where
  insuredLocally : Option Bool
  relationshipRetained : Option Bool
  holdsAuthorizedCertificate : Option Bool
  optsOut : Option Bool

inductive Scheme where
  | pension | employeeMedical | workInjury | unemployment | maternity
  deriving DecidableEq

inductive Result where
  | outsideScope | review | followArrangement | required | mayOmit
  deriving DecidableEq

def scope (e : Employment) :=
  [covered e.resident, e.mainlandEmployerLawfullyRegistered, e.lawfullyHired]

def conditions (x : Election) :=
  [x.insuredLocally, x.relationshipRetained, x.holdsAuthorizedCertificate, x.optsOut]

/-- 第12条输入指对当前问题适用的具体安排。第11条的选择按两险一起处理。 -/
def assess (e : Employment) (arrangement : Option Bool) (x : Election) (s : Scheme) : Result :=
  if some false ∈ scope e then .outsideScope
  else if none ∈ scope e then .review
  else match arrangement with
    | none => .review
    | some true => .followArrangement
    | some false =>
      if s = .pension ∨ s = .unemployment then
        if some false ∈ conditions x then .required
        else if none ∈ conditions x then .review
        else .mayOmit
      else .required

def InScope (e : Employment) : Prop :=
  covered e.resident = some true ∧ e.mainlandEmployerLawfullyRegistered = some true ∧
  e.lawfullyHired = some true

private theorem complete (a : Option Bool) :
    (some false ≠ a ∧ none ≠ a) ↔ a = some true := by
  cases a with
  | none => simp
  | some b => cases b <;> simp

private theorem scope_iff (e : Employment) :
    (some false ∉ scope e ∧ none ∉ scope e) ↔ InScope e := by
  simp only [InScope, ← complete, scope, List.mem_cons, List.not_mem_nil, or_false,
    not_or]
  grind

theorem excluded (e a x s) (h : some false ∈ scope e) :
    assess e a x s = .outsideScope := by simp [assess, h]

theorem scope_pending (e a x s) (h : some false ∉ scope e) (u : none ∈ scope e) :
    assess e a x s = .review := by simp [assess, h, u]

theorem arrangement_priority (e x s) (h : InScope e) :
    assess e (some true) x s = .followArrangement ∧ assess e none x s = .review := by
  obtain ⟨f, u⟩ := (scope_iff e).mpr h
  simp [assess, f, u]

theorem mayOmit_iff (e a x s) :
    assess e a x s = .mayOmit ↔
      InScope e ∧ a = some false ∧ (s = .pension ∨ s = .unemployment) ∧
      x.insuredLocally = some true ∧ x.relationshipRetained = some true ∧
      x.holdsAuthorizedCertificate = some true ∧ x.optsOut = some true := by
  have hx : (some false ∉ conditions x ∧ none ∉ conditions x) ↔
      x.insuredLocally = some true ∧ x.relationshipRetained = some true ∧
      x.holdsAuthorizedCertificate = some true ∧ x.optsOut = some true := by
    simp only [← complete, conditions, List.mem_cons, List.not_mem_nil, or_false, not_or]
    grind
  rw [← scope_iff, ← hx]
  unfold assess
  grind

theorem three_required (e x) (h : InScope e) :
    assess e (some false) x .employeeMedical = .required ∧
    assess e (some false) x .workInjury = .required ∧
    assess e (some false) x .maternity = .required := by
  obtain ⟨f, u⟩ := (scope_iff e).mpr h
  simp [assess, f, u]

theorem all_required (e x s) (h : InScope e) (failed : some false ∈ conditions x) :
    assess e (some false) x s = .required := by
  obtain ⟨f, u⟩ := (scope_iff e).mpr h
  simp [assess, f, u, failed]

theorem terminated (e x s) (h : InScope e) (ended : x.relationshipRetained = some false) :
    assess e (some false) x s = .required :=
  all_required e x s h (by simp [conditions, ended])

theorem election_pending (e x s) (h : InScope e) (pair : s = .pension ∨ s = .unemployment)
    (ok : some false ∉ conditions x) (missing : none ∈ conditions x) :
    assess e (some false) x s = .review := by
  obtain ⟨f, u⟩ := (scope_iff e).mpr h
  simp [assess, f, u, pair, ok, missing]

example :
    let e : Employment := ⟨.hongKong (some true), some true, some true⟩
    let x : Election := ⟨some true, some true, some true, some true⟩
    let check := assess e (some false) x
    [check .pension, check .employeeMedical, check .workInjury, check .unemployment,
      check .maternity] = [.mayOmit, .required, .required, .mayOmit, .required] := by decide

end CnLaw.Semantics.HmtEmployeeInsurance
