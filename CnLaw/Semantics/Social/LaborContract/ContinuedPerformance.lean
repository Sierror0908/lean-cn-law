import CnLaw.Generated.Social.LaborDisputeInterp2

/-!
# 违法解除或者终止后，法院可否认定劳动合同已经不能继续履行

法释〔2025〕12号第16、21条，见 corpus/labor_dispute_interp2.md。
仅检查本条能否提供认定依据。有效日期（YYYYMMDD）、时际适用、违法性及
后续事实由外部核定。第21条对旧解释的部分废止见 LaborDispute。
-/

namespace CnLaw.Semantics.LaborContinuedPerformance

/-- 所有字段均为已核定事实。末项须另有客观不能履行的情形。 -/
structure Facts where
  expiredDuringArbitrationOrLitigation : Bool
  renewalRequired : Bool
  extensionRequired : Bool
  basicPensionLawfullyStarted : Bool
  declaredBankrupt : Bool
  dissolved : Bool
  neededForMergerOrDivision : Bool
  otherEmployment : Bool
  seriousImpactOnTasks : Bool
  employerRequestedTermination : Bool
  otherContractNotTerminated : Bool
  otherObjectiveImpossibility : Bool

def expiryGround (f : Facts) : Bool :=
  f.expiredDuringArbitrationOrLitigation && !f.renewalRequired && !f.extensionRequired

def dissolutionGround (f : Facts) : Bool :=
  f.dissolved && !f.neededForMergerOrDivision

def otherEmploymentGround (f : Facts) : Bool :=
  f.otherEmployment && (f.seriousImpactOnTasks ||
    (f.employerRequestedTermination && f.otherContractNotTerminated))

/-- 第（二）（三）（五）（六）项不受第（一）（四）项各自例外的影响。 -/
def independentGround (f : Facts) : Bool :=
  f.basicPensionLawfullyStarted || f.declaredBankrupt ||
    otherEmploymentGround f || f.otherObjectiveImpossibility

inductive Assessment where
  | outsideScope
  | noGround
  | discretionary
  deriving DecidableEq, Repr

def assess (day : Nat) (applies unlawfulDismissalOrTermination : Bool) (f : Facts) :
    Assessment :=
  if day ≥ 20250901 ∧ applies ∧ unlawfulDismissalOrTermination then
    if expiryGround f || dissolutionGround f || independentGround f then .discretionary
    else .noGround
  else .outsideScope

theorem outside_iff (day : Nat) (a u : Bool) (f : Facts) :
    assess day a u f = .outsideScope ↔ day < 20250901 ∨ a = false ∨ u = false := by
  cases a <;> cases u <;> simp [assess, apply_ite (fun x => x = Assessment.outsideScope)]

theorem discretionary_iff (day : Nat) (a u : Bool) (f : Facts) :
    assess day a u f = .discretionary ↔
      day ≥ 20250901 ∧ a ∧ u ∧
      (expiryGround f ∨ dissolutionGround f ∨ independentGround f) := by
  simp [assess, or_assoc]
  split <;> simp_all <;> grind

theorem no_ground_iff (day : Nat) (hd : day ≥ 20250901) (f : Facts) :
    assess day true true f = .noGround ↔
      expiryGround f = false ∧ dissolutionGround f = false ∧
      f.basicPensionLawfullyStarted = false ∧ f.declaredBankrupt = false ∧
      otherEmploymentGround f = false ∧ f.otherObjectiveImpossibility = false := by
  simp [assess, hd, independentGround, and_assoc]

theorem expiry_iff (f : Facts) :
    expiryGround f ↔ f.expiredDuringArbitrationOrLitigation ∧
      f.renewalRequired = false ∧ f.extensionRequired = false := by
  simp [expiryGround, and_assoc]

theorem dissolution_iff (f : Facts) :
    dissolutionGround f ↔ f.dissolved ∧ f.neededForMergerOrDivision = false := by
  simp [dissolutionGround]

theorem other_employment_iff (f : Facts) :
    otherEmploymentGround f ↔ f.otherEmployment ∧
      (f.seriousImpactOnTasks ∨
        (f.employerRequestedTermination ∧ f.otherContractNotTerminated)) := by
  simp [otherEmploymentGround]

/-- 两项例外同时成立时，逐项保留其余依据。 -/
theorem exceptions_preserve_other_grounds (day : Nat) (hd : day ≥ 20250901)
    (f : Facts) (hr : f.renewalRequired ∨ f.extensionRequired)
    (hm : f.neededForMergerOrDivision) :
    assess day true true f =
      if independentGround f then .discretionary else .noGround := by
  rcases hr with h | h <;> simp [assess, hd, expiryGround, dissolutionGround, hm, h]

theorem merger_alone_insufficient (day : Nat) (hd : day ≥ 20250901) (f : Facts)
    (hm : f.neededForMergerOrDivision) (he : expiryGround f = false)
    (hi : independentGround f = false) :
    assess day true true f = .noGround := by
  simp [assess, hd, dissolutionGround, hm, he, hi]

/-- choice 为是否据本条作出肯定认定。未作此认定不表示合同可以履行。 -/
def permits (result : Assessment) (choice : Bool) : Prop :=
  match result with
  | .outsideScope => False
  | .noGround => choice = false
  | .discretionary => True

theorem both_choices_iff (r : Assessment) :
    (permits r true ∧ permits r false) ↔ r = .discretionary := by
  cases r <;> simp [permits]

theorem pension_preserves_discretion (day : Nat) (hd : day ≥ 20250901) (f : Facts)
    (hp : f.basicPensionLawfullyStarted) :
    permits (assess day true true f) true ∧ permits (assess day true true f) false := by
  rw [both_choices_iff, discretionary_iff]
  simp [hd, independentGround, hp]

private def exampleFacts : Facts where
  expiredDuringArbitrationOrLitigation := true
  renewalRequired := false
  extensionRequired := true
  basicPensionLawfullyStarted := false
  declaredBankrupt := false
  dissolved := true
  neededForMergerOrDivision := true
  otherEmployment := false
  seriousImpactOnTasks := false
  employerRequestedTermination := false
  otherContractNotTerminated := false
  otherObjectiveImpossibility := false

example :
    assess 20250831 true true exampleFacts = .outsideScope ∧
    assess 20250901 true true exampleFacts = .noGround ∧
    assess 20250901 true true { exampleFacts with basicPensionLawfullyStarted := true } =
      .discretionary := by decide

end CnLaw.Semantics.LaborContinuedPerformance
