import Init

/-! Labor Dispute Mediation and Arbitration Law, Art. 27, read with Arts. 26–28
of the Rules for Handling Labor and Personnel Dispute Arbitration Cases.
This tests the statutory period, not admissibility or a defense in court. -/
namespace CnLaw.Semantics.LaborArbitrationLimitation

/-- Dates are Gregorian day ordinals. Supply the verified nominal one-year
endpoint, then the effective last day under the applicable calendar. Keep
these separate so that a holiday adjustment is not banked during suspension. -/
structure Calendar where
  oneYearEnd : Nat → Option Nat
  effectiveEnd : Nat → Option Nat

inductive Claim where
  | ordinary (knowledgeDay : Nat)
  | wagesWhileEmployed (arrearsDay : Nat)
  | wagesAfterTermination (arrearsDay terminationDay : Nat)
  deriving Repr, DecidableEq

inductive InterruptionGround where
  | assertedToOtherParty | soughtRelief | otherPartyAgreedToPerform
  deriving Repr, DecidableEq

/-- Events concern the same claim and have already been established on the
facts. A suspension is a complete interval of inability to apply, from the
start of the first paused day to the start of the first resumed day. On an
effective last day an interruption requires a verified cutoff comparison. -/
inductive Event where
  | interruption (ground : InterruptionGround) (day : Nat) (afterClosing : Option Bool)
  | suspension (firstPaused firstResumed : Nat)
  deriving Repr, DecidableEq

structure Window where
  seenThrough : Nat
  nominalEnd : Nat
  expiredSeen : Bool
  deriving Repr, DecidableEq

inductive Result where
  | notLimitedWhileEmployed | withinPeriod | expired
  deriving Repr, DecidableEq

private def newWindow (cal : Calendar) (start : Nat) : Option Window := do
  let last ← cal.oneYearEnd start
  if start < last then some ⟨start, last, false⟩ else none

/-- At the verified cutoff itself, supply `some false` for `afterClosing`.
Without that evidence on the last day the comparison stays open. -/
def isLate (cal : Calendar) (w : Window) (day : Nat) (afterClosing : Option Bool) : Option Bool := do
  let last ← cal.effectiveEnd w.nominalEnd
  if day < w.seenThrough ∨ last < w.nominalEnd then none
  else if w.expiredSeen then
    if last < day ∨ day = last ∧ afterClosing ≠ some false then some true else none
  else if day = last then afterClosing
  else some (decide (last < day))

/-- A timely Art. 27(2) event starts a new year. A late one advances the
  chronology but cannot revive this period. Under Art. 27(3), a whole-day
  suspension carries only the nominal time remaining at its start. The first
  paused day must follow the date already processed: a day-start pause cannot
  follow an event later that same day. Pauses beginning only in a holiday
  extension are outside this model. -/
def advance (cal : Calendar) (w : Window) : Event → Option Window
  | .interruption _ day clock => do
      let late ← isLate cal w day clock
      if late then some ⟨day, w.nominalEnd, true⟩ else newWindow cal day
  | .suspension paused resumed =>
      if w.expiredSeen = false ∧ w.seenThrough < paused ∧ paused < resumed ∧ paused ≤ w.nominalEnd then
        some ⟨resumed, resumed + (w.nominalEnd - paused), false⟩
      else none

private def timeLimited (cal : Calendar) (start day : Nat) (clock : Option Bool)
    (events : List Event) : Option Result := do
  let initial ← newWindow cal start
  let final ← events.foldlM (advance cal) initial
  (isLate cal final day clock).map fun late => if late then .expired else .withinPeriod

/-- For qualifying wage arrears, use the employment status at application.
The ordinary clock and its events are irrelevant while employment continues.
In the terminated branch the arrears date is when the unpaid wages arose,
not when someone first raised the dispute. Supply only events from the
termination anchor onward, in established chronological order. -/
def assess (cal : Calendar) (claim : Claim) (day : Nat) (clock : Option Bool)
    (events : List Event) : Option Result :=
  match claim with
  | .ordinary known => timeLimited cal known day clock events
  | .wagesWhileEmployed arrears =>
      if arrears ≤ day then some .notLimitedWhileEmployed else none
  | .wagesAfterTermination arrears terminated =>
      if arrears ≤ terminated then timeLimited cal terminated day clock events else none

theorem ordinary_without_events (cal : Calendar) (known day last : Nat)
    (clock : Option Bool) (year : cal.oneYearEnd known = some last) (positive : known < last) :
    assess cal (.ordinary known) day clock [] =
      (isLate cal ⟨known, last, false⟩ day clock).map
        (fun late => if late then .expired else .withinPeriod) := by
  simp [assess, timeLimited, newWindow, year, positive]

theorem no_initial_year (cal : Calendar) (known day : Nat)
    (clock : Option Bool) (events : List Event) (missing : cal.oneYearEnd known = none) :
    assess cal (.ordinary known) day clock events = none := by
  simp [assess, timeLimited, newWindow, missing]

theorem wage_exception_iff (cal : Calendar) (dispute day : Nat) (clock : Option Bool)
    (events : List Event) :
    assess cal (.wagesWhileEmployed dispute) day clock events = some .notLimitedWhileEmployed ↔
      dispute ≤ day := by
  by_cases h : dispute ≤ day <;> simp [assess, h]

theorem wage_termination_starts_clock (cal : Calendar) (dispute terminated day : Nat)
    (clock : Option Bool) (events : List Event) (h : dispute ≤ terminated) :
    assess cal (.wagesAfterTermination dispute terminated) day clock events =
      assess cal (.ordinary terminated) day clock events := by
  simp [assess, h]

theorem wage_arrears_after_termination (cal : Calendar) (arrears terminated day : Nat)
    (clock : Option Bool) (events : List Event) (h : terminated < arrears) :
    assess cal (.wagesAfterTermination arrears terminated) day clock events = none := by
  simp [assess, Nat.not_le.mpr h]

theorem last_day_and_next (cal : Calendar) (w : Window) (last : Nat)
    (h : cal.effectiveEnd w.nominalEnd = some last)
    (adjusted : w.nominalEnd ≤ last) (ordered : w.seenThrough ≤ last)
    (notExpired : w.expiredSeen = false) :
    isLate cal w last (some false) = some false ∧
    isLate cal w last (some true) = some true ∧
    isLate cal w last none = none ∧
    isLate cal w (last + 1) none = some true := by
  simp [isLate, h, notExpired, Nat.not_lt.mpr ordered, Nat.not_lt.mpr adjusted,
    show ¬last + 1 < w.seenThrough by omega]

theorem bad_cutoff_inputs (cal : Calendar) (w : Window) (day last : Nat) (clock : Option Bool)
    (h : cal.effectiveEnd w.nominalEnd = some last)
    (bad : day < w.seenThrough ∨ last < w.nominalEnd) :
    isLate cal w day clock = none := by
  simp [isLate, h, bad]

theorem timely_interruption_restarts (cal : Calendar) (w : Window) (g : InterruptionGround)
    (day last : Nat) (clock : Option Bool) (timely : isLate cal w day clock = some false)
    (year : cal.oneYearEnd day = some last) (positive : day < last) :
    advance cal w (.interruption g day clock) = some ⟨day, last, false⟩ := by
  simp [advance, timely, newWindow, year, positive]

theorem late_interruption_cannot_restart (cal : Calendar) (w : Window) (g : InterruptionGround)
    (day : Nat) (clock : Option Bool) (late : isLate cal w day clock = some true) :
    advance cal w (.interruption g day clock) = some ⟨day, w.nominalEnd, true⟩ := by
  simp [advance, late]

theorem known_expiry_never_becomes_timely (cal : Calendar) (w : Window)
    (day : Nat) (clock : Option Bool) (expired : w.expiredSeen = true) :
    isLate cal w day clock ≠ some false := by
  cases h : cal.effectiveEnd w.nominalEnd with
  | none => simp [isLate, h]
  | some last =>
    by_cases invalid : day < w.seenThrough ∨ last < w.nominalEnd
    · simp [isLate, h, invalid]
    · by_cases after : last < day ∨ day = last ∧ clock ≠ some false <;>
        simp [isLate, h, invalid, expired, after]

theorem missing_or_invalid_new_year (cal : Calendar) (w : Window) (g : InterruptionGround)
    (day : Nat) (clock : Option Bool) (timely : isLate cal w day clock = some false)
    (bad : ∀ last, cal.oneYearEnd day = some last → last ≤ day) :
    advance cal w (.interruption g day clock) = none := by
  cases h : cal.oneYearEnd day with
  | none => simp [advance, timely, newWindow, h]
  | some last => simp [advance, timely, newWindow, h, Nat.not_lt.mpr (bad last h)]

theorem suspension_preserves_remaining (cal : Calendar) (w : Window) (p r : Nat)
    (notExpired : w.expiredSeen = false)
    (valid : w.seenThrough < p ∧ p < r ∧ p ≤ w.nominalEnd) :
    advance cal w (.suspension p r) = some ⟨r, r + (w.nominalEnd - p), false⟩ ∧
    r + (w.nominalEnd - p) - r = w.nominalEnd - p := by
  simp [advance, notExpired, valid]

theorem suspension_on_nominal_end_resumes_with_zero_days (cal : Calendar) (w : Window)
    (r : Nat) (notExpired : w.expiredSeen = false)
    (ordered : w.seenThrough < w.nominalEnd) (positive : w.nominalEnd < r) :
    advance cal w (.suspension w.nominalEnd r) = some ⟨r, r, false⟩ := by
  simp [advance, notExpired, ordered, positive]

theorem invalid_suspension (cal : Calendar) (w : Window) (p r : Nat)
    (bad : w.expiredSeen = true ∨ p ≤ w.seenThrough ∨ r ≤ p ∨ w.nominalEnd < p) :
    advance cal w (.suspension p r) = none := by
  have invalid : ¬ (w.expiredSeen = false ∧ w.seenThrough < p ∧ p < r ∧ p ≤ w.nominalEnd) := by
    cases h : w.expiredSeen <;> simp_all <;> omega
  simp [advance, invalid]

theorem suspension_cannot_follow_event_on_same_day (cal : Calendar) (w : Window) (r : Nat) :
    advance cal w (.suspension w.seenThrough r) = none :=
  invalid_suspension cal w w.seenThrough r (.inr (.inl (Nat.le_refl _)))

/-- Certified dates for the hypothetical examples, with no holiday adjustment.
For example, 2023-06-20 to 2024-06-20 spans 366 elapsed days. -/
private def exampleCalendar : Calendar where
  oneYearEnd
    | 738691 => some 739057 -- 2023-06-20 → 2024-06-20
    | 739055 => some 739420 -- 2024-06-18 → 2025-06-18
    | 739328 => some 739693 -- 2025-03-18 → 2026-03-18
    | _ => none
  effectiveEnd := some

def wageExample : List (Option Result) :=
  [ assess exampleCalendar (.wagesWhileEmployed 738326) 739054 none []
  , assess exampleCalendar (.wagesAfterTermination 738326 739055) 739420 (some false) []
  , assess exampleCalendar (.wagesAfterTermination 738326 739055) 739421 none [] ]

theorem wage_example : wageExample =
    [some .notLimitedWhileEmployed, some .withinPeriod, some .expired] := by decide

/-- A timely claim to the other party restarts the period on 2025-03-18.
A separate 92-day suspension from that date instead moves the nominal last
day from 2025-06-18 to 2025-09-18. Compare filing on 2025-12-01. -/
def adjustmentExample : List (Option Result) :=
  let filing events := assess exampleCalendar (.ordinary 739055) 739586 none events
  [ filing [.interruption .assertedToOtherParty 739328 none]
  , filing [.suspension 739328 739420]
  , filing [.interruption .assertedToOtherParty 739421 none] ]

theorem adjustment_example : adjustmentExample =
    [some .withinPeriod, some .expired, some .expired] := by decide

theorem leap_year_example :
    assess exampleCalendar (.ordinary 738691) 739057 (some false) [] = some .withinPeriod ∧
    assess exampleCalendar (.ordinary 738691) 739058 none [] = some .expired := by decide

end CnLaw.Semantics.LaborArbitrationLimitation
