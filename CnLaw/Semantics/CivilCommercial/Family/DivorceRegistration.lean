import Std

/-! Civil Code 1076–1078, read with 201(1) and 203. Registration on joint application. -/
namespace CnLaw.Semantics.DivorceRegistration

structure Agreement where
  bothVoluntary : Bool
  childcareAgreed : Bool
  propertyAgreed : Bool
  debtsAgreed : Bool

def settled (a : Agreement) : Bool :=
  a.bothVoluntary && a.childcareAgreed && a.propertyAgreed && a.debtsAgreed

/-- Article 1076: the signed written agreement records all four matters. -/
def initialApplication (writtenSigned bothInPerson : Bool) (a : Agreement) : Bool :=
  writtenSigned && bothInPerson && settled a

/-- Each extension is the calendar adjustment of the applicable last day for statutory holidays.
    Day 1 is the day following receipt. Day numbers identify dates of recorded events. -/
structure Periods where
  coolingHolidayExtension : Nat
  certificateHolidayExtension : Nat

def coolingEnd (p : Periods) := 30 + p.coolingHolidayExtension
def certificateEnd (p : Periods) := coolingEnd p + 30 + p.certificateHolidayExtension

def canWithdraw (p : Periods) (day : Nat) (eitherUnwilling : Bool) : Bool :=
  eitherUnwilling && decide (1 ≤ day ∧ day ≤ coolingEnd p)

def canJointlyApply (p : Periods) (day : Nat) (bothInPerson : Bool) : Bool :=
  bothInPerson && decide (coolingEnd p < day ∧ day ≤ certificateEnd p)

/-- `withdrawn` records an actual valid withdrawal under Article 1077(1).
    A recorded joint application is evaluated on the day of filing, even when examined later. -/
def timelyApplication (p : Periods) (withdrawn : Bool) (jointFiling : Option Nat) : Bool :=
  !withdrawn && match jointFiling with
  | some day => canJointlyApply p day true
  | none => false

def deemedWithdrawn (p : Periods) (today : Nat) (alreadyWithdrawn : Bool)
    (jointFilingToDate : Option Nat) : Bool :=
  !alreadyWithdrawn && decide (certificateEnd p < today) && !timelyApplication p false jointFilingToDate

/-- Article 1078: for a received application, the registrar verifies voluntariness and the agreement. -/
def issueCertificate (p : Periods) (withdrawn : Bool) (jointFiling : Option Nat)
    (verified : Agreement) : Bool :=
  timelyApplication p withdrawn jointFiling && settled verified

theorem distinct_windows (p : Periods) (day : Nat)
    (h : canWithdraw p day true = true) : canJointlyApply p day true = false := by
  simp [canWithdraw] at h
  simp [canJointlyApply, Nat.not_lt.mpr h.2]

theorem uncertified_if_withdrawn (p : Periods) (filing : Option Nat) (a : Agreement) :
    issueCertificate p true filing a = false := by simp [issueCertificate, timelyApplication]

theorem timely_filing_prevents_lapse (p : Periods) (day today : Nat) (withdrawn : Bool)
    (h : canJointlyApply p day true = true) :
    deemedWithdrawn p today withdrawn (some day) = false := by
  simp [deemedWithdrawn, timelyApplication, h]

theorem late_without_joint_filing (p : Periods) (today : Nat) :
    deemedWithdrawn p today false none = true ↔ certificateEnd p < today := by
  simp [deemedWithdrawn, timelyApplication]

theorem actual_withdrawal_precludes_deemed (p : Periods) (today : Nat) (filing : Option Nat) :
    deemedWithdrawn p today true filing = false := by simp [deemedWithdrawn]

theorem certificate_iff (p : Periods) (w : Bool) (day : Option Nat) (a : Agreement) :
    issueCertificate p w day a = true ↔
      timelyApplication p w day = true ∧
      a.bothVoluntary = true ∧ a.childcareAgreed = true ∧
      a.propertyAgreed = true ∧ a.debtsAgreed = true := by
  simp [issueCertificate, settled, and_assoc]

theorem calendar_boundaries :
    canWithdraw ⟨0, 0⟩ 30 true = true ∧ canJointlyApply ⟨0, 0⟩ 30 true = false ∧
    canJointlyApply ⟨0, 0⟩ 31 true = true ∧ canJointlyApply ⟨0, 0⟩ 60 true = true ∧
    deemedWithdrawn ⟨0, 0⟩ 61 false none = true ∧
    canJointlyApply ⟨2, 1⟩ 32 true = false ∧ canJointlyApply ⟨2, 1⟩ 63 true = true := by decide

end CnLaw.Semantics.DivorceRegistration
