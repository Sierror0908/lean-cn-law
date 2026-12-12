import Std.Time

/-! Article 20 of the Regulations on Labor Security Inspection (State Council Order 423).
The model assumes application of that article to the violation. It checks the investigation
time bar alone, using a civil calendar anniversary with month-end clipping. -/
namespace CnLaw.Semantics.LaborInspectionPeriod

open Std.Time

inductive Conduct where
  | oneOff (occurred : PlainDate)
  | continuing (occurred : PlainDate) (ended : Option PlainDate)
  | unknown
  deriving Repr, DecidableEq

/-- Evidence about each channel through the assessment date. A confirmed first event
establishes the absence of earlier events. An observed event alone establishes its own date. -/
inductive Evidence where
  | firstOn (day : PlainDate)
  | observedOn (day : PlainDate)
  | confirmedAbsent
  | unknown
  deriving Repr, DecidableEq

structure History where
  discovery : Evidence
  report : Evidence
  complaint : Evidence
  deriving Repr, DecidableEq

def History.events (history : History) : List Evidence :=
  [history.discovery, history.report, history.complaint]

inductive Result where
  | barred | notBarred | needsReview
  deriving Repr, DecidableEq

def onOrBefore (a b : PlainDate) : Bool :=
  compare a b != .gt

/-- Occurrence and the statutory starting date. A confirmed continuing state requires
a verified ending date before the time bar can be assessed. -/
def startDates : Conduct → Option (PlainDate × PlainDate)
  | .oneOff day => some (day, day)
  | .continuing occurred (some ended) =>
    if onOrBefore occurred ended then some (occurred, ended) else none
  | .continuing _ none | .unknown => none

def lastDay (start : PlainDate) : PlainDate :=
  start.addYearsClip 2

def Evidence.consistent (occurred asOf : PlainDate) : Evidence → Bool
  | .firstOn day | .observedOn day => onOrBefore occurred day && onOrBefore day asOf
  | .confirmedAbsent | .unknown => true

def Evidence.timely (deadline : PlainDate) : Evidence → Bool
  | .firstOn day | .observedOn day => onOrBefore day deadline
  | .confirmedAbsent | .unknown => false

/-- A late observation leaves earlier events unverified in that channel. -/
def Evidence.unresolved (deadline : PlainDate) : Evidence → Bool
  | .unknown => true
  | .observedOn day => !(onOrBefore day deadline)
  | .firstOn _ | .confirmedAbsent => false

/-- Findings during a continuous violation are already relevant when it ends.
The nominal anniversary is inclusive. A separate rule that adjusts the last day
would require its own applicable legal basis and calendar facts. -/
def assess (conduct : Conduct) (asOf : PlainDate) (history : History) : Result :=
  match startDates conduct with
  | none => .needsReview
  | some (occurred, start) =>
    let events := history.events
    let deadline := lastDay start
    if !(onOrBefore start asOf && events.all (Evidence.consistent occurred asOf)) then
      .needsReview
    else if onOrBefore asOf deadline || events.any (Evidence.timely deadline) then
      .notBarred
    else if events.any (Evidence.unresolved deadline) then .needsReview
    else .barred

theorem oneOff_start (occurred : PlainDate) :
    startDates (.oneOff occurred) = some (occurred, occurred) := rfl

theorem continuing_start (occurred ended : PlainDate) :
    startDates (.continuing occurred (some ended)) =
      (if compare occurred ended != .gt then some (occurred, ended) else none) := rfl

theorem unresolved_start (conduct : Conduct) (asOf : PlainDate) (history : History)
    (h : startDates conduct = none) : assess conduct asOf history = .needsReview := by
  simp [assess, h]

theorem barred_iff (conduct : Conduct) (asOf : PlainDate) (history : History) :
    assess conduct asOf history = .barred ↔
      match startDates conduct with
      | none => False
      | some (occurred, start) =>
        let events := history.events
        (onOrBefore start asOf && events.all (Evidence.consistent occurred asOf)) = true ∧
        (onOrBefore asOf (lastDay start) || events.any (Evidence.timely (lastDay start))) = false ∧
        events.any (Evidence.unresolved (lastDay start)) = false := by
  cases h : startDates conduct with
  | none => simp [assess, h]
  | some dates =>
    obtain ⟨occurred, start⟩ := dates
    let events := history.events
    simp only [assess, h]
    change (if !(_ && events.all _) then _ else if _ || events.any _ then _
      else if events.any (Evidence.unresolved (lastDay start)) then _ else _) = _ ↔ _
    cases valid : (onOrBefore start asOf && events.all (Evidence.consistent occurred asOf)) <;>
      cases timely : (onOrBefore asOf (lastDay start) || events.any (Evidence.timely (lastDay start))) <;>
      cases missing : events.any (Evidence.unresolved (lastDay start)) <;>
      decide

/-- At the last day, any consistent history leaves the Article 20 bar unapplied. -/
theorem notBarred_on_lastDay (conduct : Conduct) (history : History) (occurred start : PlainDate)
    (h : startDates conduct = some (occurred, start))
    (validStart : onOrBefore start (lastDay start) = true)
    (validHistory : history.events.all
      (Evidence.consistent occurred (lastDay start)) = true) :
    assess conduct (lastDay start) history = .notBarred := by
  have sameDay : onOrBefore (lastDay start) (lastDay start) = true := by
    simp [onOrBefore]
  simp only [assess, h, validStart, validHistory, sameDay, Bool.true_and, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, Bool.true_or]

theorem future_start_needsReview (conduct : Conduct) (asOf : PlainDate)
    (history : History) (occurred start : PlainDate)
    (h : startDates conduct = some (occurred, start))
    (futureStart : onOrBefore start asOf = false) :
    assess conduct asOf history = .needsReview := by
  simp [assess, h, futureStart]

theorem inconsistent_history_needsReview (conduct : Conduct) (asOf : PlainDate)
    (history : History) (occurred start : PlainDate)
    (h : startDates conduct = some (occurred, start))
    (invalid : history.events.all (Evidence.consistent occurred asOf) = false) :
    assess conduct asOf history = .needsReview := by
  simp [assess, h, invalid]

theorem unresolved_after_lastDay_needsReview (conduct : Conduct) (asOf : PlainDate)
    (history : History) (occurred start : PlainDate)
    (h : startDates conduct = some (occurred, start))
    (expired : onOrBefore asOf (lastDay start) = false)
    (noTimelyEvent : history.events.any (Evidence.timely (lastDay start)) = false)
    (missing : history.events.any (Evidence.unresolved (lastDay start)) = true) :
    assess conduct asOf history = .needsReview := by
  simp only [assess, h, expired, noTimelyEvent, missing, Bool.false_or, Bool.false_eq_true,
    ↓reduceIte]
  split <;> rfl

theorem notBarred_of_timelyEvent (conduct : Conduct) (asOf : PlainDate)
    (history : History) (occurred start : PlainDate)
    (h : startDates conduct = some (occurred, start))
    (validStart : onOrBefore start asOf = true)
    (validHistory : history.events.all (Evidence.consistent occurred asOf) = true)
    (timelyEvent : history.events.any (Evidence.timely (lastDay start)) = true) :
    assess conduct asOf history = .notBarred := by
  simp [assess, h, validStart, validHistory, timelyEvent]

private def januaryComplaint : History :=
  ⟨.confirmedAbsent, .confirmedAbsent, .firstOn (date("2025-01-15"))⟩

example : assess (.oneOff (date("2022-01-15"))) (date("2025-01-15"))
    januaryComplaint = .barred := by decide

example : assess (.continuing (date("2022-01-15")) (some (date("2024-12-15"))))
    (date("2025-01-15")) januaryComplaint = .notBarred := by decide

example : lastDay (date("2024-02-29")) = date("2026-02-28") := by decide

-- A report during the violation can matter even after the post-cessation window closes.
example : assess (.continuing (date("2022-01-15")) (some (date("2024-12-15"))))
    (date("2027-01-15")) ⟨.unknown, .observedOn (date("2023-02-01")), .unknown⟩ =
    .notBarred := by decide

example : assess (.oneOff (date("2022-01-15"))) (date("2024-01-16"))
    ⟨.confirmedAbsent, .confirmedAbsent, .firstOn (date("2024-01-15"))⟩ =
    .notBarred := by decide

example : assess (.oneOff (date("2022-01-15"))) (date("2024-01-16"))
    ⟨.confirmedAbsent, .confirmedAbsent, .firstOn (date("2024-01-16"))⟩ =
    .barred := by decide

example : assess (.oneOff (date("2022-01-15"))) (date("2024-01-16"))
    ⟨.confirmedAbsent, .confirmedAbsent, .observedOn (date("2024-01-16"))⟩ =
    .needsReview := by decide

end CnLaw.Semantics.LaborInspectionPeriod
