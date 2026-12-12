import CnLaw.Semantics.Social.LaborContract.Overtime

/-!
# Beijing Wage Payment Provisions (2007 amendment), Arts. 14(2) and 20

One classified interval under Art. 2, full-time standard hours, time wages.
Eligibility is confirmed for this worker and this interval. The first three
cases are within a normal shift. Rest-day work is lawfully employer-arranged.
Exclude extensions, general statutory holidays and Arts. 15–18 special cases.
-/

namespace CnLaw.Semantics.BeijingPartialHoliday

open LaborOvertime

inductive Interval where
  | arrangedLeave
  | arrangedActivity
  | usualWork
  | restDayWork (minutes : Nat) (rest : CompRest)

/-- The first two outcomes preserve normal wages. The second permits omission
of an extra payment solely for this holiday. The last two address overtime only. -/
inductive Treatment where
  | deemedNormal
  | usualPayNoExtraRequired
  | equalTimeRest (minutes : Nat)
  | overtimeFloor (fen : Exact)

/-- A positive Art. 44 hourly basis in fen is needed only for a cash floor.
The shared rate is twice the multiplier and the interval is in minutes. -/
private def restTreatment (hourly minutes : Nat) (rest : CompRest) : Option Treatment :=
  if minutes = 0 then none
  else match rateTwice .restDay rest with
    | none => none
    | some 0 => some (.equalTimeRest minutes)
    | some rate =>
      if hourly = 0 then none
      else some (.overtimeFloor ⟨hourly * minutes * rate, 60 * 2, by decide⟩)

/-- No result means outside this rule or insufficient facts, never a wage waiver. -/
def assess (eligible : Bool) (hourly : Nat) (interval : Interval) : Option Treatment :=
  if eligible then
    match interval with
    | .arrangedLeave | .arrangedActivity => some .deemedNormal
    | .usualWork => some .usualPayNoExtraRequired
    | .restDayWork m r => restTreatment hourly m r
  else none

theorem excluded (h : Nat) (i : Interval) : assess false h i = none := rfl

theorem normal_shift_iff (e : Bool) (h : Nat) (i : Interval) :
    (assess e h i = some .deemedNormal ↔
      e = true ∧ (i = .arrangedLeave ∨ i = .arrangedActivity)) ∧
    (assess e h i = some .usualPayNoExtraRequired ↔ e = true ∧ i = .usualWork) := by
  cases e <;> cases i <;> simp [assess]
  rename_i m r
  cases r <;> simp [restTreatment, rateTwice] <;> split <;> simp_all <;> split <;> simp

theorem rest_unresolved_iff (h m : Nat) (r : CompRest) :
    assess true h (.restDayWork m r) = none ↔
      m = 0 ∨ r = .undetermined ∨ (r = .cannotArrange ∧ h = 0) := by
  cases r <;> by_cases hm : m = 0 <;> by_cases hh : h = 0 <;>
    simp [assess, restTreatment, rateTwice, hm, hh]

theorem equal_time_iff (e : Bool) (h m t : Nat) (r : CompRest) :
    assess e h (.restDayWork m r) = some (.equalTimeRest t) ↔
      e = true ∧ 0 < m ∧ r = .qualifying ∧ m = t := by
  cases e <;> cases r <;> by_cases hm : m = 0 <;> by_cases hh : h = 0 <;>
    simp [assess, restTreatment, rateTwice, hm, hh, Nat.pos_iff_ne_zero]

/-- Characterize all cash awards including fractional fen. -/
theorem floor_iff (e : Bool) (h m : Nat) (r : CompRest) (p : Exact) :
    assess e h (.restDayWork m r) = some (.overtimeFloor p) ↔
      e = true ∧ 0 < m ∧ r = .cannotArrange ∧ 0 < h ∧
        p = ⟨h * m * 4, 120, by decide⟩ := by
  cases e <;> cases r <;> by_cases hm : m = 0 <;> by_cases hh : h = 0 <;>
    simp [assess, restTreatment, rateTwice, hm, hh, Nat.pos_iff_ne_zero, eq_comm]

/-- Compare an integer payment with the exact 200% minimum without rounding. -/
theorem payment_iff (e : Bool) (h m paid : Nat) (r : CompRest) (p : Exact)
    (hp : assess e h (.restDayWork m r) = some (.overtimeFloor p)) :
    p.num ≤ paid * p.den ↔ h * m * 2 ≤ paid * 60 := by
  obtain ⟨_, _, _, _, rfl⟩ := (floor_iff e h m r p).mp hp
  change h * m * 4 ≤ paid * 120 ↔ _
  omega

example : assess true 3000 (.restDayWork 240 .cannotArrange) =
    some (.overtimeFloor ⟨24000 * 120, 120, by decide⟩) := rfl

end CnLaw.Semantics.BeijingPartialHoliday
