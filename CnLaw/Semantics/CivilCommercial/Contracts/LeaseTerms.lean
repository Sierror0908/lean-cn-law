import Std

/-! Civil Code Arts. 705, 707, 716–718. These decisions concern a particular term
or subletting ground. The underlying lease, its parties, the calendar and the
scope of any other agreement must be established independently. -/
namespace CnLaw.Semantics.LeaseTerms

inductive Boundary where
  | twentyYearTerm
  | sixMonthTerm
  deriving DecidableEq, Repr

/-- Given a starting day and a legally applicable period, supply its last included
day as a Gregorian ordinal. Calendar-month lengths and agreed calculation rules are external
(Arts. 200–204). An unavailable date stays unknown. -/
abbrev Calendar := Nat → Boundary → Option Nat

private def termBoundary (cal : Calendar) (kind : Boundary) (start last : Nat) : Option Nat :=
  match cal start kind with
  | some boundary => if start ≤ last ∧ start < boundary then some boundary else none
  | none => none

/-- Art. 705. The last day within this term's twenty-year cap. For a renewal at
expiry, count from the date of renewal. Other grounds of validity are separate. -/
def termEnd (cal : Calendar) (start agreedLast : Nat) : Option Nat :=
  (termBoundary cal .twentyYearTerm start agreedLast).map (min agreedLast)

/-- Art. 707 sentence 1, for a term whose endpoints have been established. -/
def writingRequired (cal : Calendar) (start last : Nat) : Option Bool :=
  (termBoundary cal .sixMonthTerm start last).map fun boundary => decide (boundary ≤ last)

/-- Art. 707 sentence 2, limited to the absence of writing and an undeterminable term. -/
def deemedIndefinite (written termDeterminable : Bool) : Bool := !written && !termDeterminable

theorem term_end_spec (cal : Calendar) (start last cap : Nat)
    (h : cal start .twentyYearTerm = some cap) (valid : start ≤ last ∧ start < cap) :
    termEnd cal start last = some (min last cap) := by
  simp [termEnd, termBoundary, h, valid]

/-- Each signing, including a renewal, uses its own start. -/
theorem renewal_excess_only (cal : Calendar) (renewal last cap : Nat)
    (h : cal renewal .twentyYearTerm = some cap) (future : renewal < cap) (excess : cap ≤ last) :
    termEnd cal renewal last = some cap := by
  rw [term_end_spec cal renewal last cap h ⟨by omega, future⟩, Nat.min_eq_right excess]

theorem writing_threshold (cal : Calendar) (start last six : Nat)
    (h : cal start .sixMonthTerm = some six) (valid : start ≤ last ∧ start < six) :
    writingRequired cal start last = some (decide (six ≤ last)) := by
  simp [writingRequired, termBoundary, h, valid]

theorem invalid_term_dates (cal : Calendar) (start last : Nat) :
    (termEnd cal start last = none ↔
      ¬ ∃ d, cal start .twentyYearTerm = some d ∧ start ≤ last ∧ start < d) ∧
    (writingRequired cal start last = none ↔
      ¬ ∃ d, cal start .sixMonthTerm = some d ∧ start ≤ last ∧ start < d) := by
  constructor
  · cases h : cal start .twentyYearTerm with
    | none => simp [termEnd, termBoundary, h]
    | some d => by_cases v : start ≤ last ∧ start < d <;> simp [termEnd, termBoundary, h, v] <;> omega
  · cases h : cal start .sixMonthTerm with
    | none => simp [writingRequired, termBoundary, h]
    | some d => by_cases v : start ≤ last ∧ start < d <;> simp [writingRequired, termBoundary, h, v] <;> omega

theorem unwritten_indefinite_iff (written determinable : Bool) :
    deemedIndefinite written determinable = true ↔ written = false ∧ determinable = false := by
  simp [deemedIndefinite]

/-- From actual or constructive knowledge to the last admissible instant under
Arts. 200–204. All arguments use one chronological scale. Supply a finer unit
than days if the Art. 203 business closing time or other intraday facts matter. -/
abbrev ObjectionCalendar := Nat → Option Nat

inductive ObjectionRecord where
  | unknown
  | noneThroughObservation
  | firstAt (time : Nat)
  deriving DecidableEq, Repr

/-- Art. 718. Check the first legally effective objection to this sublet through
the observation time. The last admissible instant still allows objection.
`some false` means only that Art. 718 has not supplied consent. -/
def deemedConsent (cutoff : ObjectionCalendar) (known : Option Nat) (asOf : Nat)
    (record : ObjectionRecord) : Option Bool := do
  let start ← known
  let last ← cutoff start
  if start ≤ asOf ∧ start < last then
    match record with
    | .unknown => none
    | .noneThroughObservation => some (decide (last < asOf))
    | .firstAt t => if start ≤ t ∧ t ≤ asOf then some (decide (last < t)) else none
  else none

/-- `other` covers consent established independently of Art. 718. An unresolved
ground leaves the result open unless the other ground already establishes consent. -/
def resolveConsent (other presumed : Option Bool) : Option Bool :=
  match other, presumed with
  | some true, _ | _, some true => some true
  | some false, some false => some false
  | _, _ => none

inductive SubletEffect where
  | permitted (tenantLiableForThirdPartyDamage : Bool)
  | mayTerminate
  | undetermined
  deriving DecidableEq, Repr

/-- Art. 716, for an actual sublet. Under `permitted` the head lease continues.
`mayTerminate` records the lessor's option; exercise of that option is a separate fact. -/
def subletEffect (consent : Option Bool) (thirdPartyCausedLoss : Bool) : SubletEffect :=
  match consent with
  | some true => .permitted thirdPartyCausedLoss
  | some false => .mayTerminate
  | none => .undetermined

structure SubletTerm where
  withinRemaining : Nat
  excessAgainstLessor : Nat
  deriving DecidableEq, Repr

/-- Art. 717 default, for a fixed sublet and a positive remaining principal term.
Both lengths run from the same start in one exact unit (e.g. civil days).
An overriding agreement, or unresolved consent or agreement, needs separate review. -/
def subletTerm (consent differentAgreement : Option Bool) (remaining requested : Nat) : Option SubletTerm :=
  if consent = some true ∧ differentAgreement = some false ∧ 0 < remaining ∧ 0 < requested then
    some ⟨min remaining requested, requested - remaining⟩
  else none

theorem sublet_effects (loss : Bool) :
    subletEffect (some true) loss = .permitted loss ∧
    subletEffect (some false) loss = .mayTerminate ∧ subletEffect none loss = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

theorem sublet_term_domain (consent other : Option Bool) (remaining requested : Nat) :
    (subletTerm consent other remaining requested).isSome = true ↔
      consent = some true ∧ other = some false ∧ 0 < remaining ∧ 0 < requested := by
  unfold subletTerm
  split <;> simp_all

theorem sublet_term_partition (remaining requested : Nat) (r : SubletTerm)
    (h : subletTerm (some true) (some false) remaining requested = some r) :
    r.withinRemaining = min remaining requested ∧ r.withinRemaining + r.excessAgainstLessor = requested ∧
    (0 < r.excessAgainstLessor ↔ remaining < requested) := by
  unfold subletTerm at h
  split at h <;> simp_all
  subst r
  simp <;> omega

theorem deemed_consent_silent (cutoff : ObjectionCalendar) (start now last : Nat)
    (h : cutoff start = some last) (v : start ≤ now ∧ start < last) :
    deemedConsent cutoff (some start) now .noneThroughObservation = some (decide (last < now)) := by
  simp [deemedConsent, h, v]

theorem deemed_consent_objection (cutoff : ObjectionCalendar) (start now last objection : Nat)
    (h : cutoff start = some last) (period : start < last)
    (v : start ≤ objection ∧ objection ≤ now) :
    deemedConsent cutoff (some start) now (.firstAt objection) = some (decide (last < objection)) := by
  simp [deemedConsent, h, show start ≤ now by omega, period, v]

theorem deemed_consent_domain (cutoff : ObjectionCalendar) (known : Option Nat) (now : Nat)
    (record : ObjectionRecord) :
    (deemedConsent cutoff known now record).isSome = true ↔
      ∃ s last, known = some s ∧ cutoff s = some last ∧ s ≤ now ∧ s < last ∧
        (match record with | .unknown => False | .noneThroughObservation => True
                           | .firstAt t => s ≤ t ∧ t ≤ now) := by
  cases known with
  | none => simp [deemedConsent]
  | some s =>
    cases h : cutoff s with
    | none => simp [deemedConsent, h]
    | some last =>
      by_cases v : s ≤ now ∧ s < last
      · cases record with
        | unknown => simp [deemedConsent]
        | noneThroughObservation => simp [deemedConsent, h, v]
        | firstAt t => by_cases w : s ≤ t ∧ t ≤ now <;> simp [deemedConsent, h, v, w]
      · cases record <;> simp [deemedConsent, h, v] <;> omega

theorem unknown_objection_record (cutoff : ObjectionCalendar) (known : Option Nat) (now : Nat) :
    deemedConsent cutoff known now .unknown = none := by
  cases known with
  | none => rfl
  | some s => simp [deemedConsent]

theorem consent_resolution (other presumed : Option Bool) :
    (resolveConsent other presumed = some true ↔ other = some true ∨ presumed = some true) ∧
    (resolveConsent other presumed = some false ↔ other = some false ∧ presumed = some false) := by
  cases other with
  | none => cases presumed with | none => decide | some p => cases p <;> decide
  | some o => cases o <;> cases presumed with | none => decide | some p => cases p <;> decide

/-- After the statutory window, a confirmed absence of objection supplies consent
even if no other grant was made. This same result is usable under both Arts. 716–717. -/
theorem silent_sublet (cutoff : ObjectionCalendar) (s now last rem req : Nat) (loss : Bool)
    (h : cutoff s = some last) (v : s < last ∧ last < now)
    (terms : 0 < rem ∧ 0 < req) :
    let consent := resolveConsent (some false) (deemedConsent cutoff (some s) now .noneThroughObservation)
    subletEffect consent loss = .permitted loss ∧
    subletTerm consent (some false) rem req = some ⟨min rem req, req - rem⟩ := by
  simp [deemed_consent_silent cutoff s now last h ⟨by omega, v.1⟩, v.2, resolveConsent,
    subletEffect, subletTerm, terms.1, terms.2]

theorem eight_months_remaining :
    subletTerm (some true) (some false) 8 12 = some ⟨8, 4⟩ ∧
    subletTerm (some true) (some true) 8 12 = none := by decide

-- The agreed fixed terms run from 1 January through 31 December. The calendar
-- supplies consecutive day numbers relative to 1 January 2021 (day zero).
private def exampleCalendar : Calendar := fun start kind => match start, kind with
  | 0, .twentyYearTerm => some 7304       -- 31 December 2040
  | 7305, .twentyYearTerm => some 14609   -- renewal on 1 January 2041
  | 0, .sixMonthTerm => some 180          -- 30 June 2021
  | _, _ => none

-- The last admissible observation day is established as 1 July 2021.
private def exampleCutoff : ObjectionCalendar := fun start => if start = 0 then some 181 else none

example : termEnd exampleCalendar 0 7669 = some 7304 ∧
    termEnd exampleCalendar 7305 14609 = some 14609 ∧
    writingRequired exampleCalendar 0 179 = some false ∧
    writingRequired exampleCalendar 0 180 = some true ∧
    deemedConsent exampleCutoff (some 0) 181 .noneThroughObservation = some false ∧
    deemedConsent exampleCutoff (some 0) 182 (.firstAt 181) = some false ∧
    deemedConsent exampleCutoff (some 0) 182 .noneThroughObservation = some true := by decide

-- Example in minutes: the verified business cutoff is 17:00 on the final day.
example :
    let last := 181 * 1440 + 17 * 60
    let cutoff : ObjectionCalendar := fun _ => some last
    deemedConsent cutoff (some 0) (last + 1) .unknown = none ∧
    deemedConsent cutoff (some 0) (last + 1) (.firstAt last) = some false ∧
    deemedConsent cutoff (some 0) (last + 1) (.firstAt (last + 1)) = some true := by decide

end CnLaw.Semantics.LeaseTerms
