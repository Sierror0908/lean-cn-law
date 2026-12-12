import CnLaw.Kernel.Basic

/-!
《拖欠农民工工资失信联合惩戒对象名单管理暂行办法》2026 年修订
（人社部令第 59 号，2026-11-27 施行）第 11–14、16、17 条。
https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=107184

普通列入记录，排除第 15 条恢复列入和第 19 条破产重整、和解特殊程序。
输入均为已核定事实。周年从列入决定作出日起算，工作日另计。
-/
namespace CnLaw.Semantics.WageListCreditRepair

structure Listing where
  completedYears : Nat
  repairGranted : Bool
  decisionLawfullyRevoked : Bool

/-- 第 17 条第一款的移出义务，包含停止公开、告知相关网站。 -/
def removalDue (l : Listing) : Bool :=
  decide (3 ≤ l.completedYears) || l.repairGranted || l.decisionLawfullyRevoked

theorem removal_iff (l : Listing) :
    removalDue l = true ↔ 3 ≤ l.completedYears ∨ l.repairGranted ∨
      l.decisionLawfullyRevoked := by
  simp [removalDue, or_assoc]

theorem expiry_boundary (years : Nat) :
    removalDue ⟨years, false, false⟩ = true ↔ 3 ≤ years := by
  simp [removal_iff]

/-- 第 16 条只判断依据文书被依法撤销所引起的撤销义务。 -/
def revocationDue (underlyingOrderLawfullyRevoked : Bool) : Bool :=
  underlyingOrderLawfullyRevoked

theorem revocation_iff (withdrawn : Bool) :
    revocationDue withdrawn = true ↔ withdrawn = true := Iff.rfl

theorem revocation_steps (years : Nat) (early : years < 3) :
    revocationDue true = true ∧ removalDue ⟨years, false, false⟩ = false ∧
      removalDue ⟨years, false, true⟩ = true := by
  simp [revocationDue, removalDue, Nat.not_le.mpr early]

/-- 第 12 条第一款，限尚无移出事由的普通记录。 -/
def mayApply (l : Listing) (corrected writtenPledge : Bool) : Bool :=
  !removalDue l && decide (1 ≤ l.completedYears) && corrected && writtenPledge

theorem application_iff (l : Listing) (c p : Bool) :
    mayApply l c p = true ↔ 1 ≤ l.completedYears ∧ l.completedYears < 3 ∧
      l.repairGranted = false ∧ l.decisionLawfullyRevoked = false ∧ c ∧ p := by
  simp [mayApply, removalDue, and_assoc, and_left_comm, and_comm]

theorem first_anniversary (c p : Bool) :
    mayApply ⟨0, false, false⟩ c p = false ∧
    mayApply ⟨1, false, false⟩ c p = (c && p) := by
  simp [mayApply, removalDue]

/-- 第 12 条第二款。各材料字段表示对应材料已提交且审查合格。 -/
structure Filing where
  viaCreditChinaToListingAuthority : Bool
  writtenApplication : Bool
  evidenceOfCorrection : Bool
  writtenCreditPledge : Bool

inductive Intake where
  | outsideChannel
  | accept
  | notifyWithReasons
  deriving DecidableEq

def intake (f : Filing) : Intake :=
  if !f.viaCreditChinaToListingAuthority then .outsideChannel
  else if f.writtenApplication && f.evidenceOfCorrection && f.writtenCreditPledge
    then .accept else .notifyWithReasons

theorem intake_cases (f : Filing) :
    (intake f = .outsideChannel ↔ f.viaCreditChinaToListingAuthority = false) ∧
    (intake f = .accept ↔ f.viaCreditChinaToListingAuthority ∧ f.writtenApplication ∧
      f.evidenceOfCorrection ∧ f.writtenCreditPledge) ∧
    (intake f = .notifyWithReasons ↔ f.viaCreditChinaToListingAuthority ∧
      (f.writtenApplication = false ∨ f.evidenceOfCorrection = false ∨
       f.writtenCreditPledge = false)) := by
  cases f with
  | mk a b c d => cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- 第 13 条第二项两支均限拒不支付劳动报酬犯罪，第三项须外部核定。 -/
structure Bars where
  repeatDuringListing : Bool
  criminalProceedingsPending : Bool
  heldCriminallyLiable : Bool
  otherStatutoryOrPolicyBar : Bool

def prohibited (b : Bars) : Bool :=
  b.repeatDuringListing || b.criminalProceedingsPending || b.heldCriminallyLiable ||
    b.otherStatutoryOrPolicyBar

/-- 通过所列门槛，仍须行政机关作出决定。 -/
def passesChecks (l : Listing) (c p : Bool) (f : Filing) (b : Bars) : Bool :=
  mayApply l c p && decide (intake f = .accept) && !prohibited b

theorem passes_iff (l : Listing) (c p : Bool) (f : Filing) (b : Bars) :
    passesChecks l c p f b = true ↔ mayApply l c p ∧ intake f = .accept ∧
      b.repeatDuringListing = false ∧ b.criminalProceedingsPending = false ∧
      b.heldCriminallyLiable = false ∧ b.otherStatutoryOrPolicyBar = false := by
  simp [passesChecks, prohibited, and_assoc]

theorem repeat_blocks (l : Listing) (f : Filing) (pending liable other : Bool)
    (eligible : mayApply l true true) (complete : intake f = .accept) :
    passesChecks l true true f ⟨true, pending, liable, other⟩ = false ∧
    passesChecks l true true f ⟨false, false, false, false⟩ = true ∧
    removalDue l = false := by
  have active := eligible
  simp [mayApply] at active
  simp [passesChecks, prohibited, eligible, complete, active.1]

/-- 第 14 条。受理或告知以材料审查程序为限，决定从受理日起另计。 -/
def intakeTimely (workingDays : Nat) : Bool := decide (workingDays ≤ 3)

structure Extension where
  complexCase : Bool
  verificationNeeded : Bool
  unableWithinSevenForThatReason : Bool
  exercised : Bool

def decisionLimit (e : Extension) : Nat :=
  if (e.complexCase || e.verificationNeeded) && e.unableWithinSevenForThatReason &&
      e.exercised then 7 + 10 else 7

theorem intake_boundary (days : Nat) :
    intakeTimely days = true ↔ days ≤ 3 := by simp [intakeTimely]

theorem decision_boundary (e : Extension) (days : Nat) :
    days ≤ decisionLimit e ↔ days ≤ 7 ∨
      ((e.complexCase ∨ e.verificationNeeded) ∧ e.unableWithinSevenForThatReason ∧
        e.exercised ∧ days ≤ 17) := by
  simp only [decisionLimit, Bool.and_eq_true, Bool.or_eq_true]
  split
  · next h =>
      exact ⟨fun hd => .inr ⟨h.1.1, h.1.2, h.2, hd⟩, fun hd => hd.elim
        (fun d => Nat.le_trans d (by decide)) (fun d => d.2.2.2)⟩
  · next h =>
      exact ⟨Or.inl, fun hd => hd.resolve_right fun d => h ⟨⟨d.1, d.2.1⟩, d.2.2.1⟩⟩

/-- 第 14 条第三款与第 17 条第一款第二项。 -/
def companionRepairDue (l : Listing) : Bool := l.repairGranted

theorem grant_effects (years : Nat) (revoked : Bool) :
    companionRepairDue ⟨years, true, revoked⟩ = true ∧
    removalDue ⟨years, true, revoked⟩ = true := by
  simp [companionRepairDue, removalDue]

example : passesChecks ⟨1, false, false⟩ true true ⟨true, true, true, true⟩
    ⟨false, false, false, false⟩ = true := by decide

end CnLaw.Semantics.WageListCreditRepair
