import Init

/-!
行政复议法（2023 年修订，2024-01-01 施行）第 50、51、88 条。
仅对普通程序建模。S036 为全国法骨架，法源和司规〔2024〕1号的适用边界见双语 legal-mapping。
-/
namespace CnLaw.Semantics.ReconsiderationHearing

structure OrdinaryCase where
  major : Bool
  difficult : Bool
  complex : Bool
  requested : Bool
  deemedNecessary : Bool

inductive Duty where
  | mandatory | discretionary | noGroundHere
  deriving DecidableEq, Repr

/-- 第 50 条第 1、2 款。无本条事由不等于法定禁止。 -/
def duty (c : OrdinaryCase) : Duty :=
  if c.major || c.difficult || c.complex then .mandatory
  else if c.deemedNecessary || c.requested then .discretionary
  else .noGroundHere

theorem mandatory_iff (c : OrdinaryCase) :
    duty c = .mandatory ↔ c.major ∨ c.difficult ∨ c.complex := by
  simp [duty, or_assoc]
  grind

theorem discretionary_iff (c : OrdinaryCase) :
    duty c = .discretionary ↔
      (¬c.major ∧ ¬c.difficult ∧ ¬c.complex) ∧ (c.deemedNecessary ∨ c.requested) := by
  simp [duty]
  grind

theorem noGround_iff (c : OrdinaryCase) :
    duty c = .noGroundHere ↔
      ¬c.major ∧ ¬c.difficult ∧ ¬c.complex ∧ ¬c.deemedNecessary ∧ ¬c.requested := by
  simp [duty]
  grind

/-- 已组织听证且申请人已获通知。单纯缺席或理由未明不填作无正当理由拒绝。 -/
inductive Applicant where
  | present | refusedWithoutCause | justifiedAbsence | otherAbsence
  deriving DecidableEq

structure Outcome where
  initiation : Duty
  deemedWaiver : Bool
  inAbsentiaForApplicantRefusal : Bool

/-- 第 51 条第 2 款与普通程序听证办法第 6 条第 2 款分列。 -/
def assess (c : OrdinaryCase) (a : Applicant) : Outcome :=
  let refusal := a == .refusedWithoutCause
  ⟨duty c, refusal, refusal⟩

theorem absence_effects (c : OrdinaryCase) (a : Applicant) :
    ((assess c a).deemedWaiver ↔ a = .refusedWithoutCause) ∧
    ((assess c a).inAbsentiaForApplicantRefusal ↔ a = .refusedWithoutCause) ∧
    ∀ b, (assess c a).initiation = (assess c b).initiation := by
  cases a <;> simp [assess]

theorem refusal_preserves_mandate (c : OrdinaryCase)
    (h : c.major ∨ c.difficult ∨ c.complex) :
    let r := assess c .refusedWithoutCause
    r.initiation = .mandatory ∧ r.deemedWaiver ∧ r.inAbsentiaForApplicantRefusal :=
  ⟨(mandatory_iff c).mpr h, rfl, rfl⟩

/-- 各岗位按实际人数计，主持人和听证员均须为行政复议人员。 -/
structure Panel where
  chairs : Nat
  officers : Nat
  recorders : Nat
  chairAndOfficersQualified : Bool

def panelOK (p : Panel) : Bool :=
  p.chairs == 1 && p.officers >= 2 && p.recorders == 1 && p.chairAndOfficersQualified

/-- 工作日提前量由外部依法核定，排除法定休假日。 -/
structure Notice where
  workingDays : Nat
  writtenToAllParties : Bool
  time : Bool
  place : Bool
  proposedMatters : Bool

def noticeOK (n : Notice) : Bool :=
  n.workingDays >= 5 && n.writtenToAllParties && n.time && n.place && n.proposedMatters

theorem preparation_iff (p : Panel) (n : Notice) :
    (panelOK p && noticeOK n) = true ↔
      p.chairs = 1 ∧ 2 ≤ p.officers ∧ p.recorders = 1 ∧ p.chairAndOfficersQualified ∧
      5 ≤ n.workingDays ∧ n.writtenToAllParties ∧ n.time ∧ n.place ∧ n.proposedMatters := by
  simp [panelOK, noticeOK, and_assoc]

theorem shortfall (p : Panel) (n : Notice)
    (h : p.officers ≤ 1 ∨ n.workingDays ≤ 4) :
    (panelOK p && noticeOK n) = false := by
  simp [panelOK, noticeOK]
  grind

/-- 第 51 条第 3 款。能参加而未参加不能走替代路径。 -/
inductive HeadAttendance where
  | present
  | absentDespiteAbility
  | unable (explained entrustedCorrespondingStaff : Bool)

def headDutyOK : HeadAttendance → Bool
  | .present => true
  | .absentDespiteAbility => false
  | .unable explained entrusted => explained && entrusted

/-- 办法第 5 条另要求在听证开始前提交授权委托书。 -/
def headAndLetterOK (a : HeadAttendance) (filedBeforeStart : Bool) : Bool :=
  headDutyOK a && match a with
    | .unable .. => filedBeforeStart
    | _ => true

theorem substitution_iff (e t f : Bool) :
    (headDutyOK (.unable e t) ↔ e ∧ t) ∧
    (headAndLetterOK (.unable e t) f ↔ e ∧ t ∧ f) := by
  simp [headDutyOK, headAndLetterOK, and_assoc]

theorem personal_attendance (f : Bool) :
    headAndLetterOK .present f ∧ ¬headAndLetterOK .absentDespiteAbility f := by
  simp [headAndLetterOK, headDutyOK]

def majorExample : OrdinaryCase := ⟨true, false, false, false, false⟩

def ready (officers days : Nat) : Bool :=
  panelOK ⟨1, officers, 1, true⟩ && noticeOK ⟨days, true, true, true, true⟩

theorem major_boundary (k d : Nat) :
    duty majorExample = .mandatory ∧ ready (2 + k) (5 + d) ∧
      ¬ready 1 d ∧ ¬ready k 4 := by
  simp [majorExample, duty, ready, panelOK, noticeOK]

def demoOutput : IO Unit := do
  IO.println s!"行政复议法第50、51、88条：重大案件 {repr (duty majorExample)}，听证员人数/提前工作日 2/5、1/5、2/4 → {ready 2 5}、{ready 1 5}、{ready 2 4}"

end CnLaw.Semantics.ReconsiderationHearing
