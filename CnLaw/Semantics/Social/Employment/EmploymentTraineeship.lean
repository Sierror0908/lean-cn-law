import Std

/-!
《就业补助资金管理办法》（财社〔2026〕1号）第五条第（一）项、第九、十条。
https://sbs.mof.gov.cn/zxzyzf/jybzzj/202601/t20260119_3982161.htm
以适用本版、单位已吸纳参加就业见习为前提。仅核验对象和发放限制，另核验单位期满比例。
-/

namespace CnLaw.Semantics.EmploymentTraineeship

structure Trainee where
  age : Nat
  registeredUnemployed : Bool
  /-- 含第五条第（一）项列举的技工院校和特殊教育院校毕业生。 -/
  coveredGraduate : Bool
  withinTwoYearsOfLeaving : Bool
  jobless : Bool

def graduateRoute (t : Trainee) : Bool :=
  t.coveredGraduate && t.withinTwoYearsOfLeaving && t.jobless

def target (t : Trainee) : Bool :=
  graduateRoute t || (t.registeredUnemployed && decide (16 ≤ t.age ∧ t.age ≤ 24))

/-- 按本次拟发放事实判断，人员身份与收款对象分开核实。 -/
structure Payment where
  individualDuplicatesUI : Bool
  unitDuplicatesUI : Bool
  paysPublicEstablishmentStaff : Bool

/-- UI 指同一项目与失业保险补贴重复享受。第十条末款的领款后用途不作发放条件。 -/
def passes (t : Trainee) (p : Payment) : Bool :=
  target t && !(p.individualDuplicatesUI || p.unitDuplicatesUI || p.paysPublicEstablishmentStaff)

theorem passes_iff (t : Trainee) (p : Payment) :
    passes t p = true ↔
      ((t.coveredGraduate ∧ t.withinTwoYearsOfLeaving ∧ t.jobless) ∨
        (t.registeredUnemployed ∧ 16 ≤ t.age ∧ t.age ≤ 24)) ∧
      ¬p.individualDuplicatesUI ∧ ¬p.unitDuplicatesUI ∧ ¬p.paysPublicEstablishmentStaff := by
  simp [passes, target, graduateRoute, and_assoc]

theorem youth_only (t : Trainee) (h : graduateRoute t = false) :
    target t = true ↔ t.registeredUnemployed ∧ 16 ≤ t.age ∧ t.age < 25 := by
  simp [target, h, Nat.lt_succ_iff]

theorem graduate_independent (t : Trainee) (h : graduateRoute t = true)
    (age : Nat) (registered : Bool) :
    target { t with age, registeredUnemployed := registered } = true := by
  simp [target, graduateRoute] at h ⊢
  exact Or.inl h

theorem barred (t : Trainee) (p : Payment)
    (h : p.individualDuplicatesUI ∨ p.unitDuplicatesUI ∨ p.paysPublicEstablishmentStaff) :
    passes t p = false := by
  rcases h with h | h | h <;> simp [passes, h]

/-- 同一单位、同一核定期满口径。none 表示人数无效，some true 仅表示可提高。 -/
def retention (total kept : Nat) : Option Bool :=
  if total = 0 ∨ total < kept then none else some (decide (total ≤ 2 * kept))

theorem invalid_iff (n k : Nat) :
    retention n k = none ↔ n = 0 ∨ n < k := by
  unfold retention
  split <;> simp_all

theorem may_raise_iff (n k : Nat) :
    retention n k = some true ↔ 0 < n ∧ k ≤ n ∧ (n + 1) / 2 ≤ k := by
  unfold retention
  split <;> simp <;> omega

theorem below_iff (n k : Nat) :
    retention n k = some false ↔ 0 < n ∧ k ≤ n ∧ 2 * k < n := by
  unfold retention
  split <;> simp <;> omega

theorem boundary :
    passes ⟨24, true, false, false, true⟩ ⟨false, false, false⟩ = true ∧
    passes ⟨25, true, false, false, true⟩ ⟨false, false, false⟩ = false ∧
    retention 20 10 = some true ∧ retention 20 9 = some false := by
  decide

end CnLaw.Semantics.EmploymentTraineeship
