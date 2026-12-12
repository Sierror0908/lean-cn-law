import CnLaw.Generated.Social.LaborDisputeInterp2

/-! SPC labor disputes Interpretation II (法释〔2025〕12号), Arts. 17 and 21.
All facts concern the same employment and claim. Supply a complete, established
record only. The rule does not decide evidence, justification or temporal conflicts. -/

namespace CnLaw.Semantics.ExitHealthCheck

/-- Days relative to the effective date in Art. 21, separate from litigation order. -/
structure Scope where
  daysFromEffectiveDate : Int
  appliesToCase : Bool
  exposedToOccupationalHazards : Bool
  employerFailedRequiredExitCheck : Bool
  workerRequestsPerformanceAfterRescission : Bool

def Scope.covered (s : Scope) : Bool :=
  decide (0 ≤ s.daysFromEffectiveDate) && s.appliesToCase &&
    s.exposedToOccupationalHazards && s.employerFailedRequiredExitCheck &&
    s.workerRequestsPerformanceAfterRescission

inductive Outcome where
  | noOccupationalDisease
  | occupationalDisease
  | unjustifiedRefusal
  | justifiedRefusal
  | arrangementOnly
  deriving DecidableEq, Repr

/-- One employer-organized check. On a common event order, the outcome occurs
at or after organization by construction. For an arrangement alone the offset
is immaterial. A check's time is when it establishes the result, not service
of a report. -/
structure Attempt where
  arranged : Nat
  offset : Nat
  outcome : Outcome
  deriving Repr

def Attempt.triggers (close : Nat) (a : Attempt) : Bool :=
  decide (a.arranged + a.offset < close) &&
    (a.outcome == .noOccupationalDisease || a.outcome == .unjustifiedRefusal)

inductive Review where
  | outsideScope
  | support
  | exception
  deriving DecidableEq, Repr

/-- Only Art. 17's direction to support the request is tested. -/
def review (s : Scope) (close : Nat) (attempts : List Attempt) : Review :=
  if !s.covered then .outsideScope
  else if attempts.any (Attempt.triggers close) then .exception
  else .support

theorem effective_date :
    CnLaw.Generated.LaborDisputeInterp2.statute.effectiveDate = "2025-09-01" := rfl

theorem outside_iff (s : Scope) (c : Nat) (xs : List Attempt) :
    review s c xs = .outsideScope ↔
      s.daysFromEffectiveDate < 0 ∨ s.appliesToCase = false ∨
      s.exposedToOccupationalHazards = false ∨ s.employerFailedRequiredExitCheck = false ∨
      s.workerRequestsPerformanceAfterRescission = false := by
  simp [review, Scope.covered]
  split <;> simp <;> grind

theorem exception_iff (s : Scope) (c : Nat) (xs : List Attempt) :
    review s c xs = .exception ↔ s.covered = true ∧
      ∃ a ∈ xs, a.arranged + a.offset < c ∧
        (a.outcome = .noOccupationalDisease ∨ a.outcome = .unjustifiedRefusal) := by
  cases h : s.covered <;> simp [review, h, List.any_eq_true, Attempt.triggers]
  grind

theorem support_iff (s : Scope) (c : Nat) (xs : List Attempt) :
    review s c xs = .support ↔ s.covered = true ∧
      ∀ a ∈ xs, a.arranged + a.offset < c →
        a.outcome ≠ .noOccupationalDisease ∧ a.outcome ≠ .unjustifiedRefusal := by
  cases h : s.covered <;> simp [review, h, Attempt.triggers]

variable {s : Scope} {c : Nat} {xs : List Attempt}

theorem no_attempts (hs : s.covered = true) (close : Nat) :
    review s close [] = .support := by simp [support_iff, hs]

/-- At the close itself and later, even a favorable result cannot change
the effect of an earlier refusal. This holds for every outcome. -/
theorem late_irrelevant (a : Attempt) (late : c ≤ a.arranged + a.offset) :
    review s c (a :: xs) = review s c xs := by
  simp [review, Attempt.triggers, Nat.not_lt.mpr late]

theorem timely_clear (hs : s.covered = true) (t d : Nat) (early : t + d < c) :
    review s c (⟨t, d, .noOccupationalDisease⟩ :: xs) = .exception := by
  simp [review, hs, Attempt.triggers, early]

theorem timely_refusal (hs : s.covered = true) (t d : Nat) (early : t + d < c) :
    review s c (⟨t, d, .unjustifiedRefusal⟩ :: xs) = .exception := by
  simp [review, hs, Attempt.triggers, early]

theorem other_outcomes (a : Attempt)
    (h : a.outcome = .justifiedRefusal ∨ a.outcome = .occupationalDisease ∨
         a.outcome = .arrangementOnly) :
    review s c (a :: xs) = review s c xs := by
  rcases h with h | h | h <;> simp [review, Attempt.triggers, h]

/-- Non-vacuous pair for every organization point and every delay. Only
the completion point changes. The text is in force on day zero. -/
theorem crossing_close (t d : Nat) :
    let facts : Scope := ⟨0, true, true, true, true⟩
    let close := t + d + 1
    review facts close [⟨t, d, .noOccupationalDisease⟩] = .exception ∧
    review facts close [⟨t, d + 1, .noOccupationalDisease⟩] = .support ∧
    review facts close [⟨t, d + 2, .noOccupationalDisease⟩] = .support := by
  simp [review, Scope.covered, Attempt.triggers, Nat.add_assoc]

theorem refusal_then_late_check (t d : Nat) :
    let facts : Scope := ⟨0, true, true, true, true⟩
    let close := t + d + 1
    let later : Attempt := ⟨close, 1, .noOccupationalDisease⟩
    review facts close [⟨t, d, .unjustifiedRefusal⟩, later] = .exception ∧
    review facts close [⟨t, d, .justifiedRefusal⟩, later] = .support := by
  simp [review, Scope.covered, Attempt.triggers]

end CnLaw.Semantics.ExitHealthCheck
