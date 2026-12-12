import CnLawNational.S.Administrative.S057

/-!
《中华人民共和国行政强制法》（2011 年通过，2012-01-01 施行）第 50–52、69 条。
仅核验已查明事实下的特定要件。一般程序的输出止于实施前，立即程序另核事后义务。
-/
namespace CnLaw.Semantics.SubstitutePerformance
open CnLawNational.S.Administrative.S057

theorem sources_live :
    ([⟨s_50, "1", some 0⟩, ⟨s_51, "1", some 0⟩, ⟨s_52, "1", some 0⟩,
      ⟨s_69, "1", some 0⟩] : List Loc).all Loc.inForce = true := by decide

inductive Performer where
  | agency | independentThirdParty | interestedThirdParty
  deriving DecidableEq, Repr

structure Grounds where
  /-- 依法作出的排除妨碍、恢复原状等义务决定。 -/
  lawfulOrder : Bool
  overdue : Bool
  stillInDefaultAfterDemand : Bool
  /-- 以下三项均指不履行已经或将导致的后果。 -/
  trafficDanger : Bool
  pollution : Bool
  resourceDamage : Bool

def eligible (g : Grounds) (p : Performer) : Bool :=
  g.lawfulOrder && g.overdue && g.stillInDefaultAfterDemand &&
    (g.trafficDanger || g.pollution || g.resourceDamage) && decide (p ≠ .interestedThirdParty)

structure Decision where
  servedBeforeExecution : Bool
  nameOrTitle : Bool
  address : Bool
  reason : Bool
  legalBasis : Bool
  method : Bool
  time : Bool
  subjectMatter : Bool
  costEstimate : Bool
  /-- 载明本次拟实际实施的代履行人。 -/
  performer : Bool

def Decision.complete (d : Decision) : Bool :=
  d.servedBeforeExecution && d.nameOrTitle && d.address && d.reason && d.legalBasis &&
    d.method && d.time && d.subjectMatter && d.costEstimate && d.performer

inductive Day where
  | work | statutoryHoliday | otherRest
  deriving DecidableEq

/-- 已按外部日历确认纳入提前量的日期。未催告与提前量为零分开。 -/
inductive Reminder where
  | missing
  | issued (days : List Day)

def timely : Reminder → Bool
  | .missing => false
  | .issued days => decide (3 ≤ days.count .work)

inductive Result where
  | stop | blocked | mayProceed
  deriving DecidableEq, Repr

def ordinary (g : Grounds) (p : Performer) (d : Decision) (r : Reminder)
    (fulfilled : Bool) : Result :=
  if fulfilled then .stop
  else if eligible g p && d.complete && timely r then .mayProceed else .blocked

theorem stop_iff (g p d r f) : ordinary g p d r f = .stop ↔ f = true := by
  cases f <;> simp [ordinary]
  split <;> decide

theorem proceed_iff (g p d r f) :
    ordinary g p d r f = .mayProceed ↔
      f = false ∧ g.lawfulOrder ∧ g.overdue ∧ g.stillInDefaultAfterDemand ∧
      (g.trafficDanger ∨ g.pollution ∨ g.resourceDamage) ∧ p ≠ .interestedThirdParty ∧
      d.complete ∧ ∃ days, r = .issued days ∧ 3 ≤ days.count .work := by
  cases r <;> cases f <;> simp [ordinary, eligible, timely, and_assoc, or_assoc]

theorem holiday_invariant (g p d f) (xs ys : List Day) :
    ordinary g p d (.issued (xs ++ .statutoryHoliday :: ys)) f =
    ordinary g p d (.issued (xs ++ ys)) f := by
  simp [ordinary, timely, List.count_append]

theorem third_workday (g p d) (hg : eligible g p) (hd : d.complete)
    (days : List Day) (h : days.count .work = 2) :
    ordinary g p d (.issued days) false = .blocked ∧
    ordinary g p d (.issued (.work :: days)) false = .mayProceed := by
  simp [ordinary, timely, hg, hd, h]

theorem no_reminder (g p d) : ordinary g p d .missing false = .blocked := by
  simp [ordinary, timely]

theorem incomplete_decision (g p d r) (hd : d.complete = false) :
    ordinary g p d r false = .blocked := by
  simp [ordinary, hd]

theorem ordinary_witness :
    ordinary ⟨true, true, true, true, false, false⟩ .independentThirdParty
      ⟨true, true, true, true, true, true, true, true, true, true⟩
      (.issued [.work, .statutoryHoliday, .work, .work]) false = .mayProceed := by decide

inductive Place where
  | road | riverChannel | navigationChannel | publicPlace | other
  deriving DecidableEq, Repr

inductive Material where
  | spill | obstruction | pollutant | other
  deriving DecidableEq, Repr

inductive Capacity where
  | unable | ableButUnwilling | ableAndWilling
  deriving DecidableEq, Repr

/-- 第 52 条的决定权限。是否在场不影响本项判断。 -/
def immediate (p : Place) (m : Material) (urgent : Bool) (c : Capacity) : Bool :=
  decide (p ≠ .other) && decide (m ≠ .other) && urgent && decide (c = .unable)

theorem immediate_iff (p m u c) :
    immediate p m u c ↔
      (p = .road ∨ p = .riverChannel ∨ p = .navigationChannel ∨ p = .publicPlace) ∧
      (m = .spill ∨ m = .obstruction ∨ m = .pollutant) ∧ u = true ∧ c = .unable := by
  cases p <;> cases m <;> simp [immediate]

theorem refusal_insufficient (p m u) : immediate p m u .ableButUnwilling = false := by
  simp [immediate]

/-- 对已发生的立即代履行独立检查缺项，不以事前授权判断为过滤条件。 -/
inductive Duty where
  | notifyImmediatelyAfter | handleAccordingToLaw
  deriving DecidableEq, Repr

def outstanding (absent notifiedImmediately handledLawfully : Bool) : List Duty :=
  if absent then
    (if notifiedImmediately then [] else [.notifyImmediatelyAfter]) ++
    (if handledLawfully then [] else [.handleAccordingToLaw])
  else []

theorem duties_discharged_iff (a n h) :
    outstanding a n h = [] ↔ (a = true → n = true ∧ h = true) := by
  cases a <;> cases n <;> cases h <;> decide

theorem road_spill :
    immediate .road .spill true .unable = true ∧
    outstanding true false false = [.notifyImmediatelyAfter, .handleAccordingToLaw] := by decide

def demoOutput : IO Unit := do
  IO.println "行政强制法第 52 条：道路遗洒物需立即清除，可决定立即代履行？"
  IO.println s!"    - 不能清除：{immediate .road .spill true .unable}，有能力但拒绝：{immediate .road .spill true .ableButUnwilling}"

end CnLaw.Semantics.SubstitutePerformance
