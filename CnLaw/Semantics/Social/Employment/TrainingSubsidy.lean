import CnLaw.Generated.Social.SocialInsuranceAdministrationArticle24

/-!
《社会保险经办条例》第24条第3款（国务院令第765号，2023-12-01施行）。
限于适用本款的个人申请。每类记录本次核验的一份证书，依法调取的也计入。
审核结果由外部查明。这里只检查是否有一份通过审核的证书，不判断补贴资格。
-/
namespace CnLaw.Semantics.TrainingSubsidy

inductive Certificate where
  | absent | pending | rejected | verified
  deriving DecidableEq, Repr

/-- 依次为职业资格证书、职业技能等级证书。 -/
structure Evidence where
  qualification : Certificate
  skillLevel : Certificate

def supplied (e : Evidence) : Bool :=
  e.qualification != .absent || e.skillLevel != .absent

def verified (e : Evidence) : Bool :=
  e.qualification == .verified || e.skillLevel == .verified

theorem missing_iff (e : Evidence) :
    supplied e = false ↔ e.qualification = .absent ∧ e.skillLevel = .absent := by
  simp [supplied]

theorem verified_iff (e : Evidence) :
    verified e = true ↔ e.qualification = .verified ∨ e.skillLevel = .verified := by
  simp [verified]

theorem verified_implies_supplied (e : Evidence) (h : verified e = true) :
    supplied e = true := by
  rcases (verified_iff e).mp h with h | h <;> simp [supplied, h]

theorem skill_suffices (q : Certificate) : verified ⟨q, .verified⟩ = true := by
  simp [verified]

theorem qualification_suffices (s : Certificate) : verified ⟨.verified, s⟩ = true := by
  simp [verified]

theorem interchangeable (q s : Certificate) :
    supplied ⟨q, s⟩ = supplied ⟨s, q⟩ ∧ verified ⟨q, s⟩ = verified ⟨s, q⟩ := by
  simp [supplied, verified, Bool.or_comm]

/-- 收件前无计时。收件后由外部按适用工作日历给出办结时的计数，
或未办结时已完整届满的工作日数。两者均从收到申请起算。 -/
inductive Processing where
  | beforeReceipt
  | pending (elapsed : Nat)
  | completed (atDay : Nat)

inductive Timing where
  | notStarted | openPeriod | overdue | onTime | late
  deriving DecidableEq, Repr

def timing : Processing → Timing
  | .beforeReceipt => .notStarted
  | .pending n => if n < 10 then .openPeriod else .overdue
  | .completed n => if n ≤ 10 then .onTime else .late

theorem not_started_iff (p : Processing) :
    timing p = .notStarted ↔ p = .beforeReceipt := by
  cases p <;> simp [timing] <;> split <;> simp

theorem completed_iff (n : Nat) :
    (timing (.completed n) = .onTime ↔ n ≤ 10) ∧
    (timing (.completed n) = .late ↔ 10 < n) := by
  simp [timing]

theorem pending_iff (n : Nat) :
    (timing (.pending n) = .openPeriod ↔ n < 10) ∧
    (timing (.pending n) = .overdue ↔ 10 ≤ n) := by
  simp [timing]

/-- 正向核验同时要求有证书审核通过且已按期办结，不评价拒付决定。 -/
def verifiedAndTimely (e : Evidence) (p : Processing) : Bool :=
  verified e && timing p == .onTime

theorem verifiedAndTimely_iff (e : Evidence) (p : Processing) :
    verifiedAndTimely e p = true ↔
      (e.qualification = .verified ∨ e.skillLevel = .verified) ∧
      ∃ n ≤ 10, p = .completed n := by
  cases p <;> simp [verifiedAndTimely, verified_iff, timing] <;> split <;> simp_all

theorem boundary (e : Evidence) :
    verifiedAndTimely e (.completed 0) = verified e ∧
    verifiedAndTimely e (.completed 10) = verified e ∧
    verifiedAndTimely e (.pending 10) = false ∧
    verifiedAndTimely e (.completed 11) = false := by
  simp [verifiedAndTimely, timing]

end CnLaw.Semantics.TrainingSubsidy
