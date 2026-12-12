import CnLaw.Semantics.Shared.LookupProvisionGenerated

/-!
《中华人民共和国公司法》（2023 年修订，2024 年 7 月 1 日施行）
第 68 条第 1 款、第 69 条、第 120 条及第 121 条第 1、2 款。
只核验职工董事席位和产生方式。职工人数、监事会合法性及选举事实由调用方核实。
-/
namespace CnLaw.Semantics.CompanyLaw.EmployeeDirector

/-- 前两项限一般规则下设董事会的公司。第 75、128 条的一名董事情形及
第 173 条国有独资公司等特别规则均不由本模型判断。 -/
inductive Scope where
  | limitedBoard | sharesBoard | noBoard | specialRule
  deriving DecidableEq, Repr

/-- 监事会的合法性包含第 76、130 条等适用要求。保留不合规输入，
不得仅凭有职工代表即承认例外。单设监事等其他无监事会情形同样不触发例外。 -/
inductive Oversight where
  | supervisoryBoard (lawful hasEmployeeRep : Bool)
  | auditOnly
  | otherWithoutBoard
  deriving DecidableEq, Repr

def exempt : Oversight → Bool
  | .supervisoryBoard lawful represented => lawful && represented
  | _ => false

/-- 第 120 条第 2 款将同一门槛引入股份有限公司。 -/
def required (n : Nat) (o : Oversight) : Bool :=
  decide (300 ≤ n) && !exempt o

/-- 已有职工董事时，核查每位是否均经本公司职工民主选举（含其他民主形式）。 -/
inductive Seats where
  | absent | allElected | electionDefect
  deriving DecidableEq, Repr

inductive Result where
  | optionalVacancy | missingRequired | elected | improperElection
  deriving DecidableEq, Repr

def assess (s : Scope) (n : Nat) (o : Oversight) (seats : Seats) : Option Result :=
  match s with
  | .noBoard | .specialRule => none
  | .limitedBoard | .sharesBoard =>
    some (match seats with
      | .absent => if required n o then .missingRequired else .optionalVacancy
      | .allElected => .elected
      | .electionDefect => .improperElection)

theorem required_iff (n : Nat) (o : Oversight) :
    required n o = true ↔ 300 ≤ n ∧ o ≠ .supervisoryBoard true true := by
  cases o with
  | supervisoryBoard l r => cases l <;> cases r <;> simp [required, exempt]
  | _ => simp [required, exempt]

/-- 人数不减时，已发生的义务消失，当且仅当新组织安排符合监事会例外。 -/
theorem release_iff {n m : Nat} {before : Oversight} (after : Oversight)
    (h : required n before = true) (grow : n ≤ m) :
    required m after = false ↔ after = .supervisoryBoard true true := by
  have hm := Nat.le_trans ((required_iff n before).mp h).1 grow
  simp [← Bool.not_eq_true, required_iff, hm]

theorem mandatory_mono {n m : Nat} {before after : Oversight}
    (h : required n before = true) (grow : n ≤ m) (hne : exempt after = false) :
    required m after = true := by
  have hm := Nat.le_trans ((required_iff n before).mp h).1 grow
  simp [required, hm, hne]

theorem crossing_iff (n : Nat) (o : Oversight) :
    (required n o = false ∧ required (n + 1) o = true) ↔
      n = 299 ∧ o ≠ .supervisoryBoard true true := by
  simp only [← Bool.not_eq_true, required_iff]
  by_cases h : o = .supervisoryBoard true true <;> simp [h] <;> omega

def covered (s : Scope) : Prop := s = .limitedBoard ∨ s = .sharesBoard

theorem outside_iff (s : Scope) (n : Nat) (o : Oversight) (a : Seats) :
    assess s n o a = none ↔ s = .noBoard ∨ s = .specialRule := by
  cases s <;> simp [assess]

theorem missing_iff (s : Scope) (n : Nat) (o : Oversight) (a : Seats) :
    assess s n o a = some .missingRequired ↔
      covered s ∧ a = .absent ∧ 300 ≤ n ∧ o ≠ .supervisoryBoard true true := by
  cases s <;> cases a <;> simp [assess, covered, required_iff]

theorem optional_iff (s : Scope) (n : Nat) (o : Oversight) (a : Seats) :
    assess s n o a = some .optionalVacancy ↔
      covered s ∧ a = .absent ∧ (n < 300 ∨ o = .supervisoryBoard true true) := by
  cases s <;> cases a <;> simp [assess, covered, required_iff] <;>
    by_cases h : 300 ≤ n <;> simp [h, Nat.lt_of_not_ge, Nat.not_lt_of_ge]

theorem election_iff (s : Scope) (n : Nat) (o : Oversight) (a : Seats) :
    (assess s n o a = some .elected ↔ covered s ∧ a = .allElected) ∧
    (assess s n o a = some .improperElection ↔ covered s ∧ a = .electionDefect) := by
  cases s <;> cases a <;> simp [assess, covered] <;> split <;> decide

theorem audit_boundary (s : Scope) (h : covered s) :
    assess s 299 .auditOnly .absent = some .optionalVacancy ∧
    assess s 300 .auditOnly .absent = some .missingRequired ∧
    assess s 300 (.supervisoryBoard true true) .absent = some .optionalVacancy := by
  rcases h with rfl | rfl <;> decide

theorem sources_pinned :
    (CorpusPosition.pinPath "company_law" ⟨68, 0⟩ [1]).isSome ∧
    (CorpusPosition.pinPath "company_law" ⟨69, 0⟩ []).isSome ∧
    (CorpusPosition.pinPath "company_law" ⟨120, 0⟩ [2]).isSome ∧
    (CorpusPosition.pinPath "company_law" ⟨121, 0⟩ [1]).isSome ∧
    (CorpusPosition.pinPath "company_law" ⟨121, 0⟩ [2]).isSome := by decide

end CnLaw.Semantics.CompanyLaw.EmployeeDirector
