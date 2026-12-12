import CnLaw.Semantics.Social.Pension.EnterpriseAnnuity

/-!
《企业年金办法》（两部令第36号，2018-02-01施行）第12、13条。
输入针对同一已生效方案的一次事件，事实均已查明。不同事件分别核验。
-/
namespace CnLaw.Semantics.EnterpriseAnnuity.Termination

/-- Assessed effect of force majeure on performance of the plan. -/
inductive Impact where
  | absent
  | occurredWithoutCausingImpossibility
  | causedImpossibility
  deriving DecidableEq, Repr

structure Grounds where
  itemOne : Bool  -- includes the causal impossibility required by item (1)
  forceMajeure : Impact
  otherItemTwo : Bool  -- another qualifying cause that made performance impossible
  agreedConditionMet : Bool

def terminates (g : Grounds) : Bool :=
  g.itemOne || g.forceMajeure == .causedImpossibility || g.otherItemTwo || g.agreedConditionMet

theorem terminates_iff (g : Grounds) :
    terminates g = true ↔ g.itemOne = true ∨ g.forceMajeure = .causedImpossibility ∨
      g.otherItemTwo = true ∨ g.agreedConditionMet = true := by
  simp [terminates, or_assoc]

theorem occurrence_alone (a b c : Bool) :
    terminates ⟨a, .occurredWithoutCausingImpossibility, b, c⟩ =
      terminates ⟨a, .absent, b, c⟩ := rfl

/-- Feed the same determination into Article 20(2), preserving independent grounds. -/
def vestingGrounds (g : Grounds) (others : List FullVestingGround) :=
  let independent := others.filter (· != .planTerminationUnderArt12)
  if terminates g then .planTerminationUnderArt12 :: independent else independent

theorem vesting_ground_iff (g : Grounds) (others : List FullVestingGround)
    (ground : FullVestingGround) :
    ground ∈ vestingGrounds g others ↔
      (ground = .planTerminationUnderArt12 ∧ terminates g = true) ∨
      (ground ≠ .planTerminationUnderArt12 ∧ ground ∈ others) := by
  by_cases he : ground = .planTerminationUnderArt12 <;>
    cases ht : terminates g <;> simp [vestingGrounds, ht, he]

example : vestingGrounds ⟨false, .occurredWithoutCausingImpossibility, false, false⟩
    [.planTerminationUnderArt12, .planTerminationUnderArt12] = [] := by decide

theorem termination_full_vesting (g : Grounds) (h : terminates g = true)
    (plan : VestingPlan) (months : Nat) (others : List FullVestingGround) :
    employerRateNum plan months (vestingGrounds g others) = plan.den := by
  simp only [vestingGrounds, h, ite_true]
  exact ground_overrides_schedule _ _ _ _

/-- Day offsets supplied after legal period computation. Zero denotes the event day
    after the event. An outstanding report is assessed while the indicated day is open. -/
inductive Report where
  | filed (firstDay : Nat)
  | outstanding (asOfDay : Nat)

inductive Status where
  | notRequired | pending | timely | late | overdue
  deriving DecidableEq, Repr

def reportStatus : Report → Status
  | .filed d => if d ≤ 10 then .timely else .late
  | .outstanding d => if d ≤ 10 then .pending else .overdue

/-- Each completion flag refers to the enterprise's performance for this event.
    Liquidation includes compliance with applicable national rules. -/
structure Record where
  reportToAuthority : Report
  trusteeNotified : Bool
  fundLiquidated : Bool
  chapterIVHandled : Bool

structure Review where
  reporting : Status
  noticeDue : Bool
  liquidationDue : Bool
  chapterIVDue : Bool
  deriving DecidableEq, Repr

/-- Due flags track outstanding acts without assigning them a lateness finding. -/
def review (g : Grounds) (amended : Bool) (r : Record) : Review :=
  let ended := terminates g
  let communicate := amended || ended
  ⟨if communicate then reportStatus r.reportToAuthority else .notRequired,
   communicate && !r.trusteeNotified, ended && !r.fundLiquidated, ended && !r.chapterIVHandled⟩

theorem no_event (g : Grounds) (h : terminates g = false) (r : Record) :
    review g false r = ⟨.notRequired, false, false, false⟩ := by
  simp [review, h]

theorem amendment_only (g : Grounds) (h : terminates g = false) (r : Record) :
    review g true r = ⟨reportStatus r.reportToAuthority, !r.trusteeNotified, false, false⟩ := by
  simp [review, h]

theorem termination_duties (g : Grounds) (h : terminates g = true) (amended : Bool) (r : Record) :
    review g amended r = ⟨reportStatus r.reportToAuthority, !r.trusteeNotified,
      !r.fundLiquidated, !r.chapterIVHandled⟩ := by
  simp [review, h]

theorem filed_boundary (d : Nat) :
    (reportStatus (.filed d) = .timely ↔ d ≤ 10) ∧
    (reportStatus (.filed d) = .late ↔ 11 ≤ d) := by
  simp only [reportStatus]
  split <;> simp <;> omega

theorem outstanding_boundary (d : Nat) :
    (reportStatus (.outstanding d) = .pending ↔ d ≤ 10) ∧
    (reportStatus (.outstanding d) = .overdue ↔ 11 ≤ d) := by
  simp only [reportStatus]
  split <;> simp <;> omega

theorem late_despite_notice (g : Grounds) (h : terminates g = true)
    (amended liquidated handled : Bool) (d : Nat) (hd : 11 ≤ d) :
    (review g amended ⟨.filed d, true, liquidated, handled⟩).reporting = .late := by
  rw [termination_duties g h]
  exact (filed_boundary d).2.mpr hd

/-- A flood assessed as force majeure, with no other ground or amendment. -/
def flood (impact : Impact) (day : Nat) : Review :=
  review ⟨false, impact, false, false⟩ false ⟨.filed day, true, false, false⟩

example : terminates ⟨false, .occurredWithoutCausingImpossibility, false, false⟩ = false ∧
    flood .causedImpossibility 0 = ⟨.timely, false, true, true⟩ ∧
    flood .causedImpossibility 10 = ⟨.timely, false, true, true⟩ ∧
    flood .causedImpossibility 11 = ⟨.late, false, true, true⟩ := by decide

end CnLaw.Semantics.EnterpriseAnnuity.Termination
