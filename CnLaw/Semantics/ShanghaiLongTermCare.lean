import Std
import CnLaw.Kernel.Interpretation

/-!
上海市长期护理保险试点办法（沪府办规〔2025〕19号）第3、6、7、26条。
https://www.shanghai.gov.cn/202602bgtwj/20260122/83a46aaeed2448e4a54666ceb3d663df.html
One Shanghai quarter. The employer base and deduplicated resident insurance
roster are confirmed for that quarter. No individual contribution is computed.
-/
namespace CnLaw.Semantics.ShanghaiLongTermCare

/-- Completed ages of Shanghai resident basic medical insurance participants. -/
def headcount (ages : List Nat) : Nat :=
  (ages.filter (fun age => 60 ≤ age)).length

theorem age_boundary (a : Nat) (xs : List Nat) :
    headcount (a :: xs) = headcount xs + (if 60 ≤ a then 1 else 0) := by
  by_cases h : 60 ≤ a <;> simp [headcount, h]

/-- External evidence for this quarter. Only approved certifies both the
slightly lower per-capita level and municipal government approval of the
standard drawn up by the competent departments. No numeric discount is inferred. -/
inductive Standard where
  | unconfirmed
  | approved (fenPerPerson : Nat)
  deriving DecidableEq, Repr

structure Accounts where
  /-- Employee medical pool transfer in units of 1/200 fen. -/
  employeeUnits : Nat
  /-- Resident medical pool transfer in fen. Missing approval leaves it unresolved. -/
  residentFen : Option Nat
  deriving DecidableEq, Repr

def quarterly (year quarter employerBaseFen : Nat) (ages : List Nat)
    (standard : Standard) : Option Accounts :=
  if 2026 ≤ year ∧ year ≤ 2027 ∧ 1 ≤ quarter ∧ quarter ≤ 4 then
    some ⟨employerBaseFen, match standard with
      | .unconfirmed => none
      | .approved rate => some (headcount ages * rate)⟩
  else none

theorem outside_window_iff (y q b : Nat) (xs : List Nat) (s : Standard) :
    quarterly y q b xs s = none ↔ y < 2026 ∨ 2027 < y ∨ q = 0 ∨ 4 < q := by
  unfold quarterly
  split <;> simp <;> omega

theorem approved_accounts (y q b r : Nat) (xs : List Nat)
    (hy : 2026 ≤ y ∧ y ≤ 2027) (hq : 1 ≤ q ∧ q ≤ 4) :
    quarterly y q b xs (.approved r) = some ⟨b, some (headcount xs * r)⟩ := by
  simp [quarterly, hy, hq]

theorem unconfirmed_accounts (y q b : Nat) (xs : List Nat)
    (hy : 2026 ≤ y ∧ y ≤ 2027) (hq : 1 ≤ q ∧ q ≤ 4) :
    quarterly y q b xs .unconfirmed = some ⟨b, none⟩ := by
  simp [quarterly, hy, hq]

theorem employee_independent (y q b : Nat) (xs zs : List Nat) (s t : Standard) :
    (quarterly y q b xs s).map Accounts.employeeUnits =
    (quarterly y q b zs t).map Accounts.employeeUnits := by
  unfold quarterly
  split <;> rfl

theorem resident_independent (y q b c : Nat) (xs : List Nat) (s : Standard) :
    (quarterly y q b xs s).map Accounts.residentFen =
    (quarterly y q c xs s).map Accounts.residentFen := by
  unfold quarterly
  split <;> rfl

theorem zero_boundaries (y q b r : Nat) (xs : List Nat)
    (hy : 2026 ≤ y ∧ y ≤ 2027) (hq : 1 ≤ q ∧ q ≤ 4) :
    ((quarterly y q b xs (.approved r)).map Accounts.employeeUnits = some 0 ↔ b = 0) ∧
    ((quarterly y q b xs (.approved r)).bind Accounts.residentFen = some 0 ↔
      headcount xs = 0 ∨ r = 0) := by
  simp [approved_accounts y q b r xs hy hq, Nat.mul_eq_zero]

/-- Rerating the sum of the base and a positive resident transfer at 0.5%
understates the two transfers, compared in units of 1/200 fen. -/
theorem pooled_recalculation (y q b r amount : Nat) (xs : List Nat) (a : Accounts)
    (ok : quarterly y q b xs (.approved r) = some a)
    (posted : a.residentFen = some amount) (positive : 0 < amount) :
    b + amount < a.employeeUnits + 200 * amount := by
  unfold quarterly at ok
  split at ok
  · cases Option.some.inj ok
    change b + amount < b + 200 * amount
    omega
  · contradiction

/-- Article 7, evaluated for one subaccount separately from routine funding. -/
def subsidyReady (shortfall needed cityApproval : Bool) : Bool :=
  shortfall && needed && cityApproval

theorem subsidy_iff (a b c : Bool) :
    subsidyReady a b c = true ↔ a = true ∧ b = true ∧ c = true := by
  simp [subsidyReady, and_assoc]

def illustration := quarterly 2026 1 600000000 (List.replicate 100 60) (.approved 8000)

theorem example_accounts :
    illustration = some ⟨3000000 * 200, some 800000⟩ := by decide

end CnLaw.Semantics.ShanghaiLongTermCare

/-!
《上海市长期护理保险试点办法》（沪府办规〔2025〕19号）第3、8、13、26条。
同一核验日的已查明事实。只判一般条件，不推断登记、评估取得过程或费用支付。
-/

namespace CnLaw.Semantics.ShanghaiLongTermCare

/-- 上海基本医保身份。outside 表示已查明不属于这两类医保。 -/
inductive Scheme where
  | employee | resident | outside
  deriving DecidableEq, Repr

/-- 由经办事实确定。extended 含依法继续适用原结论的情形，expired 已排除顺延。 -/
inductive Assessment where
  | missing | expired | superseded
  | current (grade : Nat)
  | extended (grade : Nat)
  deriving DecidableEq, Repr

structure Facts where
  scheme : Scheme
  age : Nat
  enrolled : Bool
  pensionClaimFiled : Bool
  assessment : Assessment

/-- 第3条的应参保范围。实际长护险参保状态另由 enrolled 给出。 -/
def mustParticipate (f : Facts) : Bool :=
  match f.scheme with
  | .employee => true
  | .resident => decide (60 ≤ f.age)
  | .outside => false

/-- 第8条第3款所列应提出评估申请的人员条件。 -/
def shouldApply (f : Facts) : Bool :=
  mustParticipate f && decide (60 ≤ f.age) && (f.scheme != .employee || f.pensionClaimFiled)

/-- 第13条第1款的评估要求。被替代的旧结论不能作为依据。 -/
def qualifies : Assessment → Bool
  | .current n | .extended n => decide (2 ≤ n ∧ n ≤ 6)
  | _ => false

/-- 第13条与第8条共用人员条件，不另要求一次新的申请。 -/
def eligible (f : Facts) : Bool :=
  shouldApply f && f.enrolled && qualifies f.assessment

structure Decision where
  required : Bool
  application : Bool
  benefits : Bool
  deriving DecidableEq, Repr

/-- 第26条覆盖两个完整公历年。版本外不作判断。 -/
def evaluate (year : Nat) (f : Facts) : Option Decision :=
  if 2026 ≤ year ∧ year ≤ 2027 then
    some ⟨mustParticipate f, shouldApply f, eligible f⟩
  else none

theorem outside_version_iff (y : Nat) (f : Facts) :
    evaluate y f = none ↔ y < 2026 ∨ 2027 < y := by
  unfold evaluate
  split <;> simp <;> omega

theorem in_version (y : Nat) (f : Facts) (h : y = 2026 ∨ y = 2027) :
    evaluate y f = some ⟨mustParticipate f, shouldApply f, eligible f⟩ := by
  unfold evaluate
  rw [ite_eq_left (by omega)]

theorem participation_iff (f : Facts) :
    mustParticipate f = true ↔ f.scheme = .employee ∨
      (f.scheme = .resident ∧ 60 ≤ f.age) := by
  cases h : f.scheme <;> simp [mustParticipate, h]

theorem application_iff (f : Facts) :
    shouldApply f = true ↔ 60 ≤ f.age ∧
      ((f.scheme = .employee ∧ f.pensionClaimFiled = true) ∨ f.scheme = .resident) := by
  cases h : f.scheme <;> simp [shouldApply, mustParticipate, h]

theorem assessment_iff (a : Assessment) :
    qualifies a = true ↔ ∃ n, 2 ≤ n ∧ n ≤ 6 ∧ (a = .current n ∨ a = .extended n) := by
  cases a <;> simp [qualifies]

theorem eligibility_iff (f : Facts) :
    eligible f = true ↔ f.enrolled = true ∧ 60 ≤ f.age ∧
      ((f.scheme = .employee ∧ f.pensionClaimFiled = true) ∨ f.scheme = .resident) ∧
      qualifies f.assessment = true := by
  simp only [eligible, Bool.and_eq_true, application_iff]
  simp only [and_assoc, and_left_comm, and_comm]

theorem under_sixty (f : Facts) (h : f.age < 60) :
    (mustParticipate f = true ↔ f.scheme = .employee) ∧
    shouldApply f = false ∧ eligible f = false := by
  simp [participation_iff, eligible, shouldApply, Nat.not_le.mpr h]

theorem not_enrolled (f : Facts) (h : f.enrolled = false) : eligible f = false := by
  simp [eligible, h]

theorem expired (f : Facts) : eligible { f with assessment := .expired } = false := by
  simp [eligible, qualifies]

theorem grade_bounds (f : Facts) (n : Nat) (h : n < 2 ∨ 6 < n) :
    eligible { f with assessment := .current n } = false ∧
    eligible { f with assessment := .extended n } = false := by
  simp [eligible, qualifies, show ¬ (2 ≤ n ∧ n ≤ 6) by omega]

theorem scheme_comparison (age : Nat) (a : Assessment) (p : Bool)
    (ha : 60 ≤ age) (hq : qualifies a = true) :
    mustParticipate ⟨.employee, age, true, p, a⟩ = true ∧
    mustParticipate ⟨.resident, age, true, p, a⟩ = true ∧
    eligible ⟨.employee, age, true, p, a⟩ = p ∧
    eligible ⟨.resident, age, true, p, a⟩ = true := by
  simp [eligible, shouldApply, mustParticipate, ha, hq]

theorem boundary_pair :
    evaluate 2026 ⟨.employee, 60, true, false, .current 2⟩ = some ⟨true, false, false⟩ ∧
    evaluate 2026 ⟨.resident, 60, true, false, .current 2⟩ = some ⟨true, true, true⟩ ∧
    evaluate 2027 ⟨.employee, 60, true, true, .extended 6⟩ = some ⟨true, true, true⟩ := by
  decide

end CnLaw.Semantics.ShanghaiLongTermCare
