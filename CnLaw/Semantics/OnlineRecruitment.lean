import Std

/-! 网络招聘服务管理规定 (人社部令第44号, effective 2021-03-01), arts. 25–26, 37–38.
https://rsj.pds.gov.cn/contents/44485/690203.html
One confirmed platform service under this edition. The caller establishes the
completion event and association of both classes with that service. -/
namespace CnLaw.Semantics.OnlineRecruitment
open Std.Time

/-- Art. 25. Findings on the applicant institution, separate from platform content. -/
structure Admission where
  requiredTrueDetails : Bool
  verified : Bool
  registered : Bool
  archiveEstablished : Bool
  periodicallyVerifiedAndUpdated : Bool

def admissionOK (a : Admission) : Bool :=
  a.requiredTrueDetails && a.verified && a.registered &&
    a.archiveEstablished && a.periodicallyVerifiedAndUpdated

/-- Each date is the last fully covered day of uninterrupted preservation from
publication. A live or incomplete observation cannot establish an early loss. -/
inductive Evidence where
  | neverRecorded
  | ended (through : PlainDate)
  | observed (through : PlainDate)
  | unknown

def day (d : PlainDate) : Int := d.toEpochDay.val
def effective : Int := day date("2021-03-01")

/-- Art. 26 duration only. Corresponding calendar day through its close,
clipping Feb 29 to Feb 28 as an explicit modelling convention. -/
def deadline (completed : PlainDate) : Int := day (completed.addYearsClip 3)

def duration (c : PlainDate) : Evidence → Option Bool
  | .neverRecorded => some false
  | .ended d => some (decide (deadline c ≤ day d))
  | .observed d => if deadline c ≤ day d then some true else none
  | .unknown => none

structure Service where
  published : PlainDate
  completed : Option PlainDate
  recruitment : Evidence
  service : Evidence

/-- The publication date supplied is for recruitment information only.
Service information has its own externally validated publication history. -/
def consistent (p : PlainDate) : Evidence → Bool
  | .ended d | .observed d => decide (day p ≤ day d)
  | .neverRecorded | .unknown => true

/-- Outer absence excludes missing completion, reversed chronology and
transitional cases. An inner absence concerns only one class of evidence. -/
def check (s : Service) : Option (Option Bool × Option Bool) := do
  let c ← s.completed
  guard (effective ≤ day s.published ∧ day s.published ≤ day c ∧
    consistent s.published s.recruitment)
  return (duration c s.recruitment, duration c s.service)

theorem refused_iff (s : Service) :
    check s = none ↔ s.completed = none ∨ day s.published < effective ∨
      consistent s.published s.recruitment = false ∨
      ∃ c, s.completed = some c ∧ day c < day s.published := by
  cases s with
  | mk p c r t =>
    cases c <;> cases h : consistent p r <;>
      simp [check, guard, h, bind, Option.bind, failure, Alternative.failure]
    split <;> simp_all <;> omega

theorem before_publication (p d : PlainDate) (c : Option PlainDate) (t : Evidence)
    (h : day d < day p) :
    check ⟨p, c, .ended d, t⟩ = none ∧ check ⟨p, c, .observed d, t⟩ = none := by
  simp [refused_iff, consistent, h]

theorem completion_controls (p c : PlainDate) (r t : Evidence)
    (hp : effective ≤ day p) (hc : day p ≤ day c) (hr : consistent p r) :
    check ⟨p, some c, r, t⟩ = some (duration c r, duration c t) := by
  simp [check, guard, hp, hc, hr]

theorem ended_short_iff (c d : PlainDate) :
    duration c (.ended d) = some false ↔ day d < deadline c := by
  simp [duration]

theorem observation_pending_iff (c d : PlainDate) :
    duration c (.observed d) = none ↔ day d < deadline c := by
  simp [duration]

theorem unknown_and_absent (c : PlainDate) :
    duration c .unknown = none ∧ duration c .neverRecorded = some false := by
  exact ⟨rfl, rfl⟩

theorem both_iff (p c r t : PlainDate)
    (hp : effective ≤ day p) (hc : day p ≤ day c) (hr : day p ≤ day r) :
    check ⟨p, some c, .ended r, .ended t⟩ = some (some true, some true) ↔
      deadline c ≤ day r ∧ deadline c ≤ day t := by
  rw [completion_controls p c _ _ hp hc (by simp [consistent, hr])]
  simp [duration]

theorem either_short (c d : PlainDate) (other : Evidence) (h : day d < deadline c) :
    (duration c (.ended d), duration c other) ≠ (some true, some true) ∧
    (duration c other, duration c (.ended d)) ≠ (some true, some true) := by
  simp [(ended_short_iff c d).mpr h]

theorem exact_boundary (c d : PlainDate) (h : day d = deadline c) :
    duration c (.ended d) = some true ∧ duration c (.observed d) = some true := by
  simp [duration, h]

/-- Art. 37 cross-reference for non-public cases only. Both inputs are
independently established breaches, not inferred from an incomplete audit. -/
inductive Referral where
  | otherLawOrRegulation
  | eCommerceArt80
  deriving DecidableEq

def referral (verificationRegistrationBreach preservationBreach specialPenalty : Bool) :
    Option Referral :=
  if verificationRegistrationBreach || preservationBreach then
    some (if specialPenalty then .otherLawOrRegulation else .eCommerceArt80)
  else none

theorem default_iff (v b s : Bool) :
    referral v b s = some .eCommerceArt80 ↔ (v ∨ b) ∧ s = false := by
  cases v <;> cases b <;> cases s <;> decide

theorem override_iff (v b s : Bool) :
    referral v b s = some .otherLawOrRegulation ↔ (v ∨ b) ∧ s = true := by
  cases v <;> cases b <;> cases s <;> decide

theorem no_referral_iff (v b s : Bool) :
    referral v b s = none ↔ v = false ∧ b = false := by
  cases v <;> cases b <;> cases s <;> decide

theorem admission_requires_updates (a : Admission) (h : a.periodicallyVerifiedAndUpdated = false) :
    admissionOK a = false := by simp [admissionOK, h]

private def sample (r t : Evidence) : Service :=
  ⟨date("2022-01-01"), some date("2022-07-01"), r, t⟩

theorem january_loss :
    check (sample (.ended date("2025-01-15")) (.observed date("2025-07-01"))) =
      some (some false, some true) ∧
    check (sample (.observed date("2025-07-01")) (.ended date("2025-01-15"))) =
      some (some true, some false) := by decide

theorem july_boundary :
    check (sample (.ended date("2025-06-30")) (.observed date("2025-07-01"))) =
      some (some false, some true) ∧
    check (sample (.observed date("2025-07-01")) (.observed date("2025-07-01"))) =
      some (some true, some true) := by decide

end CnLaw.Semantics.OnlineRecruitment
