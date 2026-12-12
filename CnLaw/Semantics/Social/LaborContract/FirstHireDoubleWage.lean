import CnLaw.Semantics.Social.LaborContract.LaborContract

/-! Labor Contract Law Arts. 10(2), 14(3), 82(1), Implementing Regulation
Arts. 6(2), 7, and Labor Dispute Interpretation (II) Arts. 6, 7, 9. -/

namespace CnLaw.Semantics.FirstHireDoubleWage

/-- Gregorian day ordinals. The calendar provider certifies the first day
after the initial month, the first day at the one-year threshold, and the
boundaries of all complete calculation months inside that window. Month
boundaries are not inferred by adding 30 or 365 days. The source of the
applicable month partition is external to this model. -/
structure Calendar where
  hired : Nat
  firstChargeable : Nat
  anniversary : Nat
  firstFullMonth : Nat
  fullMonthEnds : List Nat -- exclusive ends of consecutive complete months

/-- Check the shape of the calendar, not the external legal certification. -/
def Calendar.Valid (c : Calendar) : Prop :=
  0 < c.hired ∧ c.hired < c.firstChargeable ∧ c.firstChargeable < c.anniversary ∧
  c.firstChargeable ≤ c.firstFullMonth ∧ c.firstFullMonth ≤ c.anniversary ∧
  c.fullMonthEnds.length ≤ 11 ∧
  (c.firstFullMonth :: c.fullMonthEnds).Pairwise (· < ·) ∧
  (∀ d ∈ c.fullMonthEnds, d ≤ c.anniversary)

instance (c : Calendar) : Decidable c.Valid := by unfold Calendar.Valid; infer_instance

inductive Art7Ground where
  | forceMajeure
  | workerIntentOrGrossNegligence
  | otherUnderLawOrAdministrativeRegulation
  deriving Repr, DecidableEq

/-- Evidence classification for the entire candidate period. The employer
must prove that the ground caused the failure to conclude a written
contract. Use pending if the defense remains unresolved or affects only
part of the interval. -/
inductive Art7Evidence where
  | noExceptionEstablished
  | employerProved (ground : Art7Ground)
  | pending
  deriving Repr, DecidableEq

structure Facts where
  calendar : Calendar
  /-- Confirmed first and continuous employment with the same employer up
  to the relevant boundary, and that Interpretation (II) applies. -/
  scopeConfirmed : Bool
  /-- Some day certifies when the first valid written contract was actually
  concluded, not a retroactive effective date. A signing date after one year
  alone does not establish whether the document satisfies Article 9. None certifies no written
  contract through verifiedThrough. Unknown signing status is outside the
  confirmed scope. -/
  signedOn : Option Nat
  verifiedThrough : Nat
  art7 : Art7Evidence
  /-- Some list certifies the complete set of actual workdays in the
  partial-month portions. It may also contain workdays outside them.
  None means not yet verified, unlike some empty list. -/
  actualWorkdays : Option (List Nat)

def Facts.Valid (f : Facts) : Prop :=
  f.scopeConfirmed = true ∧ f.calendar.Valid ∧
  match f.signedOn with
  | some d => f.calendar.hired ≤ d ∧ d ≤ f.verifiedThrough
  | none => f.calendar.anniversary ≤ f.verifiedThrough

instance (f : Facts) : Decidable f.Valid := by
  unfold Facts.Valid
  split <;> infer_instance

/-- Exclusive stop. For a nonempty interval, subtract one ordinal day to
obtain its last included date. -/
def Facts.stop (f : Facts) : Nat :=
  min (f.signedOn.getD f.calendar.anniversary) f.calendar.anniversary

def Facts.InPeriod (f : Facts) (day : Nat) : Prop :=
  f.calendar.firstChargeable ≤ day ∧ day < f.stop

/-- Only complete calculation months ending by the exclusive stop. -/
def Calendar.completedEnds (c : Calendar) (stop : Nat) : List Nat :=
  c.fullMonthEnds.filter (fun d => decide (d ≤ stop))

def Calendar.fullStop (c : Calendar) (stop : Nat) : Nat :=
  (c.completedEnds stop).getLastD c.firstFullMonth

/-- Because full months are consecutive, only the leading and trailing
remainders can contribute individual workdays. -/
def Facts.InPartialMonth (f : Facts) (day : Nat) : Prop :=
  f.InPeriod day ∧ (day < f.calendar.firstFullMonth ∨ f.calendar.fullStop f.stop ≤ day)

instance (f : Facts) (day : Nat) : Decidable (f.InPartialMonth day) := by
  unfold Facts.InPartialMonth Facts.InPeriod
  infer_instance

def Facts.partialWorkdays (f : Facts) (days : List Nat) : List Nat :=
  (days.filter (fun d => decide (f.InPartialMonth d))).eraseDups

def Facts.HasPartialMonth (f : Facts) : Prop :=
  f.calendar.firstChargeable < min f.calendar.firstFullMonth f.stop ∨
    f.calendar.fullStop f.stop < f.stop

instance (f : Facts) : Decidable f.HasPartialMonth := by
  unfold Facts.HasPartialMonth
  infer_instance

structure Units where
  fullMonths : Nat
  partialWorkdays : List Nat
  deriving Repr, DecidableEq

inductive WageResult where
  | noPeriod
  | exempt (ground : Art7Ground)
  | pendingArt7
  | pendingWorkdays (fullMonths : Nat)
  | payable (units : Units)
  deriving Repr, DecidableEq

inductive WrittenSupplement where
  | requestSupported
  | laterWritingEffectUnverified
  deriving Repr, DecidableEq

inductive YearResult where
  | signedBeforeAnniversary
  /-- Same-day signing does not extend the wage period. Day-level evidence
  alone does not determine whether deeming preceded the signature. -/
  | signedOnAnniversary
  | deemedOpenEnded (since : Nat) (writtenSupplement : WrittenSupplement)
      (doubleWageForNonSupplementSupported : Bool)
  deriving Repr, DecidableEq

private def assessWages (f : Facts) : WageResult :=
  if f.stop ≤ f.calendar.firstChargeable then .noPeriod
  else
    match f.art7 with
    | .employerProved ground => .exempt ground
    | .pending => .pendingArt7
    | .noExceptionEstablished =>
      let full := (f.calendar.completedEnds f.stop).length
      if f.HasPartialMonth then
        match f.actualWorkdays with
        | none => .pendingWorkdays full
        | some days => .payable ⟨full, f.partialWorkdays days⟩
      else .payable ⟨full, []⟩

private def assessYear (f : Facts) : YearResult :=
  let year := f.calendar.anniversary
  match f.signedOn with
  | none => .deemedOpenEnded year .requestSupported false
  | some d =>
    if d < year then .signedBeforeAnniversary
    else if d = year then .signedOnAnniversary
    else .deemedOpenEnded year .laterWritingEffectUnverified false

structure Assessment where
  firstChargeable : Nat
  stopExclusive : Nat
  wages : WageResult
  year : YearResult
  deriving Repr, DecidableEq

/-- The statutory date window, wage liability, and Art. 9 consequences are
separate. Invalid or out-of-scope input has no assessment. -/
def assess (f : Facts) : Option Assessment :=
  if f.Valid then some ⟨f.calendar.firstChargeable, f.stop, assessWages f, assessYear f⟩
  else none

theorem assess_none_iff (f : Facts) : assess f = none ↔ ¬ f.Valid := by
  by_cases h : f.Valid <;> simp [assess, h]

private theorem assessed_eq (f : Facts) (a : Assessment) (h : assess f = some a) :
    a = ⟨f.calendar.firstChargeable, f.stop, assessWages f, assessYear f⟩ := by
  by_cases v : f.Valid
  · simpa [assess, v] using h.symm
  · simp [assess, v] at h

theorem assessed_window (f : Facts) (a : Assessment) (h : assess f = some a) :
    a.firstChargeable = f.calendar.firstChargeable ∧
    a.stopExclusive = min (f.signedOn.getD f.calendar.anniversary) f.calendar.anniversary := by
  rw [assessed_eq f a h]
  exact ⟨rfl, rfl⟩

theorem signed_inclusive_bounds (f : Facts) (signed day : Nat) (h : f.signedOn = some signed)
    (v : f.Valid) :
    f.InPeriod day ↔ f.calendar.firstChargeable ≤ day ∧
      day ≤ min (signed - 1) (f.calendar.anniversary - 1) := by
  obtain ⟨pos, grace, year, _⟩ := v.2.1
  have dates := v.2.2
  rw [h] at dates
  have hired : f.calendar.hired ≤ signed := dates.1
  simp only [Facts.InPeriod, Facts.stop, h, Option.getD_some, Nat.lt_min, Nat.le_min]
  omega

theorem unsigned_inclusive_bounds (f : Facts) (day : Nat) (h : f.signedOn = none)
    (v : f.Valid) :
    f.InPeriod day ↔ f.calendar.firstChargeable ≤ day ∧ day ≤ f.calendar.anniversary - 1 := by
  obtain ⟨pos, grace, year, _⟩ := v.2.1
  simp only [Facts.InPeriod, Facts.stop, h, Option.getD_none, Nat.min_self]
  omega

theorem no_wages_on_or_after_anniversary (f : Facts) (day : Nat)
    (h : f.calendar.anniversary ≤ day) : ¬ f.InPeriod day := by
  simp only [Facts.InPeriod, Facts.stop, Nat.lt_min]
  omega

theorem no_period_at_or_before_first_chargeable (f : Facts) (a : Assessment)
    (h : assess f = some a) (early : f.stop ≤ f.calendar.firstChargeable) :
    a.wages = .noPeriod := by
  rw [assessed_eq f a h]
  simp [assessWages, early]

theorem art7_proved (f : Facts) (a : Assessment) (g : Art7Ground)
    (h : assess f = some a) (nonempty : f.calendar.firstChargeable < f.stop)
    (e : f.art7 = .employerProved g) : a.wages = .exempt g := by
  rw [assessed_eq f a h]
  simp [assessWages, Nat.not_le.mpr nonempty, e]

theorem art7_pending (f : Facts) (a : Assessment) (h : assess f = some a)
    (nonempty : f.calendar.firstChargeable < f.stop) (e : f.art7 = .pending) :
    a.wages = .pendingArt7 := by
  rw [assessed_eq f a h]
  simp [assessWages, Nat.not_le.mpr nonempty, e]

theorem completed_month_iff (f : Facts) (monthEnd : Nat) :
    monthEnd ∈ f.calendar.completedEnds f.stop ↔
      monthEnd ∈ f.calendar.fullMonthEnds ∧ monthEnd ≤ f.stop := by
  simp [Calendar.completedEnds]

theorem full_month_cap (f : Facts) (v : f.Valid) :
    (f.calendar.completedEnds f.stop).length ≤ 11 := by
  obtain ⟨_, _, _, _, _, cap, _, _⟩ := v.2.1
  exact Nat.le_trans (List.length_filter_le _ _) cap

theorem partial_workday_iff (f : Facts) (days : List Nat) (day : Nat) :
    day ∈ f.partialWorkdays days ↔ day ∈ days ∧ f.calendar.firstChargeable ≤ day ∧
      day < f.stop ∧ (day < f.calendar.firstFullMonth ∨ f.calendar.fullStop f.stop ≤ day) := by
  simp [Facts.partialWorkdays, List.mem_eraseDups, Facts.InPartialMonth, Facts.InPeriod, and_assoc]

theorem has_partial_month_iff (f : Facts) (nonempty : f.calendar.firstChargeable < f.stop) :
    f.HasPartialMonth ↔ ∃ day, f.InPartialMonth day := by
  unfold Facts.HasPartialMonth Facts.InPartialMonth Facts.InPeriod
  constructor
  · intro h
    rcases h with leading | trailing
    · exact ⟨f.calendar.firstChargeable, ⟨Nat.le_refl _, by omega⟩, .inl (by omega)⟩
    · exact ⟨max f.calendar.firstChargeable (f.calendar.fullStop f.stop),
        ⟨by omega, by omega⟩, .inr (by omega)⟩
  · rintro ⟨day, ⟨lower, upper⟩, leading | trailing⟩ <;> omega

theorem whole_months_only (f : Facts) (a : Assessment) (h : assess f = some a)
    (nonempty : f.calendar.firstChargeable < f.stop) (e : f.art7 = .noExceptionEstablished)
    (whole : ¬ f.HasPartialMonth) :
    a.wages = .payable ⟨(f.calendar.completedEnds f.stop).length, []⟩ := by
  rw [assessed_eq f a h]
  simp [assessWages, Nat.not_le.mpr nonempty, e, whole]

theorem partial_workdays_pending (f : Facts) (a : Assessment) (h : assess f = some a)
    (nonempty : f.calendar.firstChargeable < f.stop) (e : f.art7 = .noExceptionEstablished)
    (hasPartial : f.HasPartialMonth) (missing : f.actualWorkdays = none) :
    a.wages = .pendingWorkdays (f.calendar.completedEnds f.stop).length := by
  rw [assessed_eq f a h]
  simp [assessWages, Nat.not_le.mpr nonempty, e, hasPartial, missing]

theorem certified_partial_workdays (f : Facts) (a : Assessment) (days : List Nat)
    (h : assess f = some a) (nonempty : f.calendar.firstChargeable < f.stop)
    (e : f.art7 = .noExceptionEstablished) (hasPartial : f.HasPartialMonth)
    (certified : f.actualWorkdays = some days) :
    a.wages = .payable ⟨(f.calendar.completedEnds f.stop).length, f.partialWorkdays days⟩ := by
  rw [assessed_eq f a h]
  simp [assessWages, Nat.not_le.mpr nonempty, e, hasPartial, certified]

theorem unsigned_at_year (f : Facts) (a : Assessment) (h : assess f = some a)
    (unsigned : f.signedOn = none) :
    a.stopExclusive = f.calendar.anniversary ∧
    a.year = .deemedOpenEnded f.calendar.anniversary .requestSupported false := by
  rw [assessed_eq f a h]
  simp [Facts.stop, assessYear, unsigned]

theorem signed_on_year (f : Facts) (a : Assessment) (h : assess f = some a)
    (signed : f.signedOn = some f.calendar.anniversary) :
    a.stopExclusive = f.calendar.anniversary ∧ a.year = .signedOnAnniversary := by
  rw [assessed_eq f a h]
  simp [Facts.stop, assessYear, signed]

theorem signed_after_year (f : Facts) (a : Assessment) (d : Nat) (h : assess f = some a)
    (signed : f.signedOn = some d) (late : f.calendar.anniversary < d) :
    a.stopExclusive = f.calendar.anniversary ∧
    a.year = .deemedOpenEnded f.calendar.anniversary .laterWritingEffectUnverified false := by
  rw [assessed_eq f a h]
  simp [Facts.stop, assessYear, signed, Nat.min_eq_right (Nat.le_of_lt late),
    Nat.not_lt.mpr (Nat.le_of_lt late), Nat.ne_of_gt late]

/-- On an aligned month grid, `now` is the cutoff after `before.length + 2`
whole months without writing: the initial grace month, then `before` and
the month ending at `now`. The rank comes from the certified calendar,
not from the assessor's count. The same theorem covers saturation at the
anniversary: any surplus whole months are immaterial after the cap. -/
theorem legacy_aligned_cutoff (f : Facts) (v : f.Valid) (before after : List Nat)
    (now extra : Nat) (shape : f.calendar.fullMonthEnds = before ++ now :: after)
    (cut : f.stop = now) (aligned : f.calendar.firstFullMonth = f.calendar.firstChargeable)
    (e : f.art7 = .noExceptionEstablished)
    (surplus : extra = 0 ∨ before.length + 1 = 11) :
    (assess f).map Assessment.wages = some (.payable
      ⟨LaborContract.doubleWagePenaltyMonths (before.length + 2 + extra), []⟩) := by
  obtain ⟨_, _, _, _, _, cap, order, _⟩ := v.2.1
  have splitOrder := List.pairwise_append.mp (shape ▸ order.tail)
  have earlier : ∀ d ∈ before, decide (d ≤ now) = true := by
    intro d hd
    exact decide_eq_true (Nat.le_of_lt (splitOrder.2.2 _ hd _ (by simp)))
  have later : ∀ d ∈ after, ¬ decide (d ≤ now) = true := by
    intro d hd
    simpa using List.rel_of_pairwise_cons splitOrder.2.1 hd
  have complete : f.calendar.completedEnds f.stop = before ++ [now] := by
    simp [Calendar.completedEnds, shape, cut, List.filter_append, List.filter_eq_self.mpr earlier,
      List.filter_eq_nil_iff.mpr later]
  have noPartial : ¬ f.HasPartialMonth := by
    unfold Facts.HasPartialMonth Calendar.fullStop
    rw [complete, List.getLastD_concat, cut, aligned]
    omega
  have late : f.calendar.firstChargeable < f.stop := by
    rw [cut, ← aligned]
    exact List.rel_of_pairwise_cons order (by simp [shape])
  have count : LaborContract.doubleWagePenaltyMonths (before.length + 2 + extra) =
      before.length + 1 := by
    rw [shape] at cap
    simp only [List.length_append, List.length_cons] at cap
    unfold LaborContract.doubleWagePenaltyMonths
    rcases surplus with h | h <;> split <;> omega
  simp [assess, v, assessWages, Nat.not_le.mpr late, e, complete, noPartial, count]

theorem legacy_aligned_grace (f : Facts) (v : f.Valid) (m : Nat) (h : m ≤ 1)
    (early : f.stop ≤ f.calendar.firstChargeable) :
    (assess f).map Assessment.wages = some .noPeriod ∧
      LaborContract.doubleWagePenaltyMonths m = 0 := by
  simp [assess, v, assessWages, early, LaborContract.doubleWagePenaltyMonths, h]

private def exampleCalendar : Calendar :=
  ⟨739768, 739798, 740133, 739798, -- 2026-06-01, 2026-07-01, 2027-06-01
    [739829, 739860, 739890, 739921, 739951, 739982, 740013, 740041, 740072, 740102, 740133]⟩

/-- August 1–2 were not worked. August 3–4 were worked. -/
theorem august_fifth_example :
    assess ⟨exampleCalendar, true, some 739833, 739833, .noExceptionEstablished,
      some [739831, 739832]⟩ =
      some ⟨739798, 739833, .payable ⟨1, [739831, 739832]⟩, .signedBeforeAnniversary⟩ := by
  decide

theorem anniversary_example :
    assess ⟨exampleCalendar, true, none, 740133, .noExceptionEstablished, none⟩ =
      some ⟨739798, 740133, .payable ⟨11, []⟩,
        .deemedOpenEnded 740133 .requestSupported false⟩ := by
  decide

/-- Under externally certified calendar-month buckets, both the leading
and trailing partial months are possible. Attendance on the signing day,
inside a complete month, or before the window does not contribute, and
duplicate entries count once. -/
theorem leading_and_trailing_example :
    let calendar := { exampleCalendar with
      hired := 739782
      firstChargeable := 739812
      anniversary := 740147
      firstFullMonth := 739829
      fullMonthEnds := exampleCalendar.fullMonthEnds.drop 1 }
    assess ⟨calendar, true, some 739864, 739864, .noExceptionEstablished,
      some [739811, 739812, 739828, 739829, 739860, 739860, 739863, 739864]⟩ =
      some ⟨739812, 739864, .payable ⟨1, [739812, 739828, 739860, 739863]⟩,
        .signedBeforeAnniversary⟩ := by decide

end CnLaw.Semantics.FirstHireDoubleWage
