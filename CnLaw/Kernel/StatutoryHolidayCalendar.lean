import CnLaw.Kernel.TimePeriod

/-!
# CnLaw.Kernel.StatutoryHolidayCalendar — Multi-Year Statutory Holiday Calendar Hook

Pure, law-agnostic kernel extension built directly on `CnLaw.Kernel.TimePeriod` (importing no
statute-specific semantic modules and no third-party datasets) providing:
1. **Fail-closed `DayClass` join lattice (`combineDayClass`)** with proved commutativity,
   associativity, idempotence, `.unknown` identity, `.conflict` absorption, and automatic
   conflict surfacing whenever two overlapping notices disagree (`.workday` vs `.statutoryHoliday`);
2. **Provenance-carrying annual notice entries (`NoticeProvenance`, `AnnualHolidayEntry`)** with
   a decidable `wellFormed` checker proving zero internal conflicts and complete determined
   classification across every valid date inside `[rangeStart, rangeEnd]`;
3. **Compositional multi-year `StatutoryHolidayCalendar` hook** supporting year-by-year merging
   (`merge`, `appendEntry`), cross-year holiday rollover (e.g., Dec 31 → Jan 1), fail-closed
   coverage boundaries (`.missingHolidayData` for uncovered years), conflict propagation
   (`.scheduleConflict` for contradictory notices), verified rollover minimality, working-day
   workday soundness, and a universal calendar-month vs. 180-day divergence theorem for every
   plugged-in calendar.
-/

namespace CnLaw.TimePeriod

/-! ## 1. Fail-Closed `DayClass` Join Lattice -/

/-- Associative, commutative, idempotent fail-closed join on `DayClass` for composing
multiple holiday schedules (e.g., annual State Council notices spanning adjacent years):
- `.unknown` acts as identity (an out-of-range notice makes no assertion);
- identical classifications agree;
- any disagreement (`.workday` vs `.statutoryHoliday`) or pre-existing `.conflict`
  fails closed to `.conflict` (which `adjustForHoliday` and `computePeriodEnd` surface
  as `.unknown .scheduleConflict`). -/
def combineDayClass : DayClass → DayClass → DayClass
  | .unknown, b => b
  | a, .unknown => a
  | .conflict, _ => .conflict
  | _, .conflict => .conflict
  | .workday, .workday => .workday
  | .statutoryHoliday, .statutoryHoliday => .statutoryHoliday
  | .workday, .statutoryHoliday => .conflict
  | .statutoryHoliday, .workday => .conflict

theorem combineDayClass_unknown_left (a : DayClass) :
    combineDayClass .unknown a = a := by
  cases a <;> rfl

theorem combineDayClass_unknown_right (a : DayClass) :
    combineDayClass a .unknown = a := by
  cases a <;> rfl

theorem combineDayClass_conflict_left (a : DayClass) :
    combineDayClass .conflict a = .conflict := by
  cases a <;> rfl

theorem combineDayClass_conflict_right (a : DayClass) :
    combineDayClass a .conflict = .conflict := by
  cases a <;> rfl

theorem combineDayClass_comm (a b : DayClass) :
    combineDayClass a b = combineDayClass b a := by
  cases a <;> cases b <;> rfl

theorem combineDayClass_assoc (a b c : DayClass) :
    combineDayClass (combineDayClass a b) c = combineDayClass a (combineDayClass b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem combineDayClass_idem (a : DayClass) :
    combineDayClass a a = a := by
  cases a <;> rfl

theorem combineDayClass_disagree_conflict :
    combineDayClass .workday .statutoryHoliday = .conflict ∧
    combineDayClass .statutoryHoliday .workday = .conflict := by
  decide

/-! ## 2. Provenance-Carrying Annual Notice Entry (`AnnualHolidayEntry`) -/

/-- Public-domain provenance metadata for an official statutory holiday notice
(for example, an annual PRC State Council General Office notice such as `国办发明电〔2023〕7号`).
Keeping provenance typed allows downstream multi-year calendars (such as a verified 2007–2027
official notice series) to pin official document numbers, issue dates, and government URLs. -/
structure NoticeProvenance where
  documentNumber : String
  issuedDate : Option Ymd := none
  officialUrl : String
  publicDomainOfficialNotice : Bool := true
  deriving DecidableEq, Repr

/-- One annual (or partial-window) statutory holiday notice covering the closed interval
`[rangeStart, rangeEnd]` (which may cross calendar year boundaries when a notice designates
Dec 30–31 holidays or makeup workdays alongside the following year). -/
structure AnnualHolidayEntry where
  targetYear : Nat
  rangeStart : Ymd
  rangeEnd : Ymd
  statutoryHolidays : List Ymd := []
  workingWeekends : List Ymd := []
  weekendsAreHolidays : Bool := true
  provenance : NoticeProvenance
  deriving DecidableEq, Repr

/-- Convert an `AnnualHolidayEntry` to the underlying `TimePeriod.RangeSchedule`. -/
def AnnualHolidayEntry.toRangeSchedule (e : AnnualHolidayEntry) : RangeSchedule := {
  rangeStart := e.rangeStart
  rangeEnd := e.rangeEnd
  statutoryHolidays := e.statutoryHolidays
  workingWeekends := e.workingWeekends
  weekendsAreHolidays := e.weekendsAreHolidays
}

/-- Classify a calendar date under a single `AnnualHolidayEntry` (fail-closed outside its range). -/
def AnnualHolidayEntry.classify (e : AnnualHolidayEntry) (d : Ymd) : DayClass :=
  e.toRangeSchedule.classify d

/-- Decidable check that `d` is a valid date inside `[e.rangeStart, e.rangeEnd]` with valid endpoints. -/
def AnnualHolidayEntry.covers (e : AnnualHolidayEntry) (d : Ymd) : Bool :=
  e.rangeStart.valid && e.rangeEnd.valid && d.valid && e.rangeStart.le d && d.le e.rangeEnd

/-- Decidable well-formedness check for an `AnnualHolidayEntry`:
1. `rangeStart` and `rangeEnd` are valid Gregorian dates with `rangeStart ≤ rangeEnd`;
2. Every date in `statutoryHolidays` and `workingWeekends` is valid and lies inside
   `[rangeStart, rangeEnd]`;
3. `statutoryHolidays` and `workingWeekends` are disjoint (zero internal conflicts);
4. When `weekendsAreHolidays = true`, every `workingWeekends` entry is a Gregorian Saturday or Sunday. -/
def AnnualHolidayEntry.wellFormed (e : AnnualHolidayEntry) : Bool :=
  e.rangeStart.valid &&
  e.rangeEnd.valid &&
  e.rangeStart.le e.rangeEnd &&
  e.statutoryHolidays.all (fun d => d.valid && e.rangeStart.le d && d.le e.rangeEnd) &&
  e.workingWeekends.all (fun d =>
    d.valid && e.rangeStart.le d && d.le e.rangeEnd &&
    (!e.weekendsAreHolidays ||
      match d.dayOfWeek? with
      | some dow => dow.isWeekend
      | none => false)) &&
  e.statutoryHolidays.all (fun d => !e.workingWeekends.contains d)

/-- Decidable check that an `AnnualHolidayEntry` carries non-empty public-domain official provenance
(and valid `issuedDate` if supplied). -/
def AnnualHolidayEntry.hasOfficialProvenance (e : AnnualHolidayEntry) : Bool :=
  e.provenance.publicDomainOfficialNotice &&
  !e.provenance.documentNumber.isEmpty &&
  !e.provenance.officialUrl.isEmpty &&
  match e.provenance.issuedDate with
  | none => true
  | some d => d.valid

/-- Any date not covered by `e` (either invalid or outside `[rangeStart, rangeEnd]`)
classifies strictly as `.unknown`. -/
theorem AnnualHolidayEntry.classify_uncovered (e : AnnualHolidayEntry) (d : Ymd)
    (h : e.covers d = false) :
    e.classify d = .unknown := by
  unfold AnnualHolidayEntry.classify AnnualHolidayEntry.toRangeSchedule RangeSchedule.classify
  unfold AnnualHolidayEntry.covers at h
  dsimp only
  cases h1 : e.rangeStart.valid <;> cases h2 : e.rangeEnd.valid <;> cases h3 : d.valid <;>
  cases h4 : e.rangeStart.le d <;> cases h5 : d.le e.rangeEnd <;> simp_all

/-- A well-formed `AnnualHolidayEntry` never produces `.conflict` on any date. -/
theorem AnnualHolidayEntry.wellFormed_no_conflict {e : AnnualHolidayEntry}
    (hwf : e.wellFormed = true) (d : Ymd) :
    e.classify d ≠ .conflict := by
  unfold AnnualHolidayEntry.wellFormed at hwf
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hwf
  have hdisj : ∀ x ∈ e.statutoryHolidays, e.workingWeekends.contains x = false := hwf.2
  unfold AnnualHolidayEntry.classify AnnualHolidayEntry.toRangeSchedule RangeSchedule.classify
  dsimp only
  by_cases hinv : (!e.rangeStart.valid || !e.rangeEnd.valid || !d.valid) = true
  · simp [hinv]
  · simp only [hinv, Bool.false_eq_true, ↓reduceIte]
    by_cases hrange : (!(e.rangeStart.le d && d.le e.rangeEnd)) = true
    · simp [hrange]
    · simp only [hrange, Bool.false_eq_true, ↓reduceIte]
      by_cases hboth : (e.statutoryHolidays.contains d && e.workingWeekends.contains d) = true
      · exfalso
        simp only [Bool.and_eq_true] at hboth
        have hmem : d ∈ e.statutoryHolidays := List.elem_iff.mp hboth.1
        have hf := hdisj d hmem
        rw [hf] at hboth
        cases hboth.2
      · simp only [hboth, Bool.false_eq_true, ↓reduceIte]
        split
        · intro hc; cases hc
        · split
          · intro hc; cases hc
          · split
            · cases d.dayOfWeek? with
              | none => intro hc; cases hc
              | some dow =>
                cases hwe : dow.isWeekend <;> simp [hwe]
            · intro hc; cases hc

/-- Every valid date covered by a well-formed `AnnualHolidayEntry` classifies deterministically
as either `.workday` or `.statutoryHoliday` (never `.unknown` or `.conflict`). -/
theorem AnnualHolidayEntry.wellFormed_covered_determined {e : AnnualHolidayEntry}
    (hwf : e.wellFormed = true) {d : Ymd} (hcov : e.covers d = true) :
    e.classify d = .workday ∨ e.classify d = .statutoryHoliday := by
  have hnc := AnnualHolidayEntry.wellFormed_no_conflict hwf d
  unfold AnnualHolidayEntry.covers at hcov
  simp only [Bool.and_eq_true] at hcov
  rcases hcov with ⟨⟨⟨⟨hs, he⟩, hd⟩, hle1⟩, hle2⟩
  unfold AnnualHolidayEntry.classify AnnualHolidayEntry.toRangeSchedule RangeSchedule.classify at hnc ⊢
  dsimp only at hnc ⊢
  simp only [hs, he, hd, hle1, hle2, Bool.not_true, Bool.or_self, Bool.and_self,
    Bool.false_eq_true, ↓reduceIte] at hnc ⊢
  by_cases hboth : (e.statutoryHolidays.contains d && e.workingWeekends.contains d) = true
  · simp only [hboth, ↓reduceIte] at hnc
    exact absurd rfl hnc
  · simp only [hboth, Bool.false_eq_true, ↓reduceIte]
    by_cases hw : e.workingWeekends.contains d = true
    · simp only [hw, ↓reduceIte]
      exact Or.inl trivial
    · simp only [hw, Bool.false_eq_true, ↓reduceIte]
      by_cases hh : e.statutoryHolidays.contains d = true
      · simp only [hh, ↓reduceIte]
        exact Or.inr trivial
      · simp only [hh, Bool.false_eq_true, ↓reduceIte]
        by_cases hwe : e.weekendsAreHolidays = true
        · simp only [hwe, ↓reduceIte]
          have hdow : ∃ dow, d.dayOfWeek? = some dow := by
            unfold Ymd.dayOfWeek?
            simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases (d.toOrdinal - 1) % 7 with
            | zero => exact ⟨.monday, rfl⟩
            | succ n =>
              cases n with
              | zero => exact ⟨.tuesday, rfl⟩
              | succ n =>
                cases n with
                | zero => exact ⟨.wednesday, rfl⟩
                | succ n =>
                  cases n with
                  | zero => exact ⟨.thursday, rfl⟩
                  | succ n =>
                    cases n with
                    | zero => exact ⟨.friday, rfl⟩
                    | succ n =>
                      cases n with
                      | zero => exact ⟨.saturday, rfl⟩
                      | succ _ => exact ⟨.sunday, rfl⟩
          rcases hdow with ⟨dow, hdow⟩
          rw [hdow]
          cases hwk : dow.isWeekend <;> simp [hwk]
        · simp only [hwe, Bool.false_eq_true, ↓reduceIte]
          exact Or.inl trivial

/-! ## 3. Compositional Multi-Year `StatutoryHolidayCalendar` Interface -/

/-- Multi-year compositional statutory holiday calendar hook for `CnLaw.Kernel.TimePeriod`.
Combines arbitrarily many `AnnualHolidayEntry` records via `combineDayClass` so that:
- uncovered dates and years fail closed to `.unknown` (`.missingHolidayData`);
- adjacent annual notices compose cleanly across Dec 31 / Jan 1 year boundaries;
- any contradictory overlap (`.workday` vs `.statutoryHoliday`) fails closed to `.conflict`
  (`.scheduleConflict`) rather than letting later or earlier entries silently win. -/
structure StatutoryHolidayCalendar where
  calendarId : String
  entries : List AnnualHolidayEntry := []
  deriving DecidableEq, Repr

/-- Empty statutory holiday calendar (fails closed to `.unknown` on every date). -/
def StatutoryHolidayCalendar.empty (calendarId : String := "empty") : StatutoryHolidayCalendar := {
  calendarId
  entries := []
}

/-- Fold `combineDayClass` across a list of `AnnualHolidayEntry` records. -/
def StatutoryHolidayCalendar.classifyEntries : List AnnualHolidayEntry → Ymd → DayClass
  | [], _ => .unknown
  | e :: rest, d => combineDayClass (e.classify d) (classifyEntries rest d)

/-- Convert a `StatutoryHolidayCalendar` directly into a `TimePeriod.DaySchedule`. -/
def StatutoryHolidayCalendar.classify (cal : StatutoryHolidayCalendar) : DaySchedule :=
  fun d => StatutoryHolidayCalendar.classifyEntries cal.entries d

/-- Compose two `StatutoryHolidayCalendar` collections into a single multi-year calendar. -/
def StatutoryHolidayCalendar.merge (a b : StatutoryHolidayCalendar)
    (mergedId : String := a.calendarId) : StatutoryHolidayCalendar := {
  calendarId := mergedId
  entries := a.entries ++ b.entries
}

/-- Append a single `AnnualHolidayEntry` to an existing `StatutoryHolidayCalendar`. -/
def StatutoryHolidayCalendar.appendEntry (cal : StatutoryHolidayCalendar)
    (e : AnnualHolidayEntry) : StatutoryHolidayCalendar := {
  cal with entries := cal.entries ++ [e]
}

/-- True iff at least one entry in `cal` covers `d`. -/
def StatutoryHolidayCalendar.isCovered (cal : StatutoryHolidayCalendar) (d : Ymd) : Bool :=
  cal.entries.any (fun e => e.covers d)

/-- Target years registered in `cal`. -/
def StatutoryHolidayCalendar.coveredYears (cal : StatutoryHolidayCalendar) : List Nat :=
  cal.entries.map AnnualHolidayEntry.targetYear

/-- Decidable check that every entry in `cal` is individually well-formed. -/
def StatutoryHolidayCalendar.entriesWellFormed (cal : StatutoryHolidayCalendar) : Bool :=
  cal.entries.all AnnualHolidayEntry.wellFormed

/-- Decidable check that every entry in `cal` carries non-empty public-domain official provenance. -/
def StatutoryHolidayCalendar.allOfficialProvenance (cal : StatutoryHolidayCalendar) : Bool :=
  cal.entries.all AnnualHolidayEntry.hasOfficialProvenance

/-- Direct holiday-rollover hook using `cal.classify`. -/
def StatutoryHolidayCalendar.adjustForHoliday (cal : StatutoryHolidayCalendar)
    (d : Ymd) (fuel : Nat := 60) : TimeOutcome Ymd :=
  TimePeriod.adjustForHoliday cal.classify d fuel

/-- Direct statutory-period computation hook using `cal.classify`. -/
def StatutoryHolidayCalendar.computePeriodEnd (cal : StatutoryHolidayCalendar)
    (start : Ymd) (spec : PeriodSpec)
    (startRule : StartRule := .excludeStartDay)
    (holidayPolicy : HolidayPolicy := .rolloverToNextWorkday)
    (holidayFuel : Nat := 60) (workdayFuel : Nat := 4000) : TimeOutcome Ymd :=
  TimePeriod.computePeriodEnd start spec startRule holidayPolicy cal.classify holidayFuel workdayFuel

/-! ### Universal Calendar Composition, Fail-Closed & Rollover Theorems -/

private theorem classifyEntries_append (xs ys : List AnnualHolidayEntry) (d : Ymd) :
    StatutoryHolidayCalendar.classifyEntries (xs ++ ys) d =
      combineDayClass
        (StatutoryHolidayCalendar.classifyEntries xs d)
        (StatutoryHolidayCalendar.classifyEntries ys d) := by
  induction xs with
  | nil =>
    simp [StatutoryHolidayCalendar.classifyEntries, combineDayClass_unknown_left]
  | cons e rest ih =>
    simp only [List.cons_append, StatutoryHolidayCalendar.classifyEntries, ih,
      combineDayClass_assoc]

private theorem classifyEntries_absorb_mem {xs : List AnnualHolidayEntry}
    {e : AnnualHolidayEntry} {d : Ymd} (hmem : e ∈ xs) :
    StatutoryHolidayCalendar.classifyEntries xs d =
      combineDayClass (e.classify d) (StatutoryHolidayCalendar.classifyEntries xs d) := by
  induction xs with
  | nil => cases hmem
  | cons a rest ih =>
    simp only [List.mem_cons] at hmem
    simp only [StatutoryHolidayCalendar.classifyEntries]
    rcases hmem with rfl | hrest
    · rw [← combineDayClass_assoc, combineDayClass_idem]
    · rw [ih hrest]
      rw [← combineDayClass_assoc (e.classify d), combineDayClass_comm (e.classify d) (a.classify d),
        combineDayClass_assoc, ← combineDayClass_assoc (e.classify d), combineDayClass_idem]

/-- An empty `StatutoryHolidayCalendar` classifies every date as `.unknown`. -/
theorem StatutoryHolidayCalendar.classify_empty (id : String) (d : Ymd) :
    (StatutoryHolidayCalendar.empty id).classify d = .unknown :=
  rfl

/-- Compositional homomorphism theorem: merging two calendars classifies every date
as the fail-closed join of their individual classifications. -/
theorem StatutoryHolidayCalendar.classify_merge (a b : StatutoryHolidayCalendar)
    (id : String) (d : Ymd) :
    (a.merge b id).classify d = combineDayClass (a.classify d) (b.classify d) :=
  classifyEntries_append a.entries b.entries d

/-- Universal fail-closed coverage boundary theorem: any date outside all registered
annual notice intervals (or any invalid date) classifies strictly as `.unknown`. -/
theorem StatutoryHolidayCalendar.classify_uncovered_is_unknown
    (cal : StatutoryHolidayCalendar) (d : Ymd) (h : cal.isCovered d = false) :
    cal.classify d = .unknown := by
  rcases cal with ⟨cid, entries⟩
  unfold StatutoryHolidayCalendar.isCovered at h
  unfold StatutoryHolidayCalendar.classify
  dsimp only at h ⊢
  induction entries with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    simp only [StatutoryHolidayCalendar.classifyEntries,
      AnnualHolidayEntry.classify_uncovered e d h.1, ih h.2, combineDayClass_unknown_left]

/-- Universal fail-closed rollover theorem: rolling over an uncovered valid date always
returns `.unknown .missingHolidayData` rather than silently assuming a non-holiday weekday. -/
theorem StatutoryHolidayCalendar.adjustForHoliday_uncovered_fails_closed
    (cal : StatutoryHolidayCalendar) (d : Ymd) (fuel : Nat)
    (hv : d.valid = true) (h : cal.isCovered d = false) :
    cal.adjustForHoliday d fuel = .unknown .missingHolidayData :=
  adjustForHoliday_unknown_fails_closed hv (classify_uncovered_is_unknown cal d h)

/-- Conflict propagation (single entry): if any member entry classifies `d` as `.conflict`,
the composed calendar classifies `d` as `.conflict`. -/
theorem StatutoryHolidayCalendar.classify_conflict_of_mem
    {cal : StatutoryHolidayCalendar} {e : AnnualHolidayEntry} {d : Ymd}
    (hmem : e ∈ cal.entries) (hc : e.classify d = .conflict) :
    cal.classify d = .conflict := by
  unfold StatutoryHolidayCalendar.classify
  rw [classifyEntries_absorb_mem hmem, hc, combineDayClass_conflict_left]

/-- Conflict propagation (cross-notice disagreement): if two entries in `cal` disagree on `d`
(one marking `.workday`, the other marking `.statutoryHoliday`), the composed calendar
fails closed to `.conflict` regardless of entry ordering. -/
theorem StatutoryHolidayCalendar.classify_conflict_of_disagree
    {cal : StatutoryHolidayCalendar} {e₁ e₂ : AnnualHolidayEntry} {d : Ymd}
    (h1 : e₁ ∈ cal.entries) (h2 : e₂ ∈ cal.entries)
    (hw : e₁.classify d = .workday) (hh : e₂.classify d = .statutoryHoliday) :
    cal.classify d = .conflict := by
  unfold StatutoryHolidayCalendar.classify
  rw [classifyEntries_absorb_mem h1, classifyEntries_absorb_mem h2, hw, hh,
    ← combineDayClass_assoc]
  exact combineDayClass_conflict_left _

private theorem classifyEntries_unique_covering :
    ∀ (xs : List AnnualHolidayEntry) (e : AnnualHolidayEntry) (d : Ymd),
      e ∈ xs →
      (∀ e' ∈ xs, e' ≠ e → e'.covers d = false) →
      StatutoryHolidayCalendar.classifyEntries xs d = e.classify d
  | [], _, _, hmem, _ => by cases hmem
  | a :: rest, e, d, hmem, hother => by
    simp only [StatutoryHolidayCalendar.classifyEntries]
    by_cases hae : a = e
    · subst hae
      have hrest_eq :
          StatutoryHolidayCalendar.classifyEntries rest d = .unknown ∨
          StatutoryHolidayCalendar.classifyEntries rest d = a.classify d := by
        by_cases hmem' : a ∈ rest
        · exact Or.inr (classifyEntries_unique_covering rest a d hmem'
            (fun e' he' hne => hother e' (List.mem_cons_of_mem _ he') hne))
        · have hall : ∀ e' ∈ rest, e'.covers d = false := fun e' he' =>
            hother e' (List.mem_cons_of_mem _ he') (fun heq => hmem' (heq ▸ he'))
          have haux : ∀ ys : List AnnualHolidayEntry,
              (∀ y ∈ ys, y.covers d = false) →
              StatutoryHolidayCalendar.classifyEntries ys d = .unknown := by
            intro ys hys
            induction ys with
            | nil => rfl
            | cons z zs ihz =>
              simp only [StatutoryHolidayCalendar.classifyEntries,
                AnnualHolidayEntry.classify_uncovered z d (hys z (List.mem_cons_self ..)),
                ihz (fun y hy => hys y (List.mem_cons_of_mem _ hy)),
                combineDayClass_unknown_left]
          exact Or.inl (haux rest hall)
      rcases hrest_eq with h1 | h2
      · rw [h1, combineDayClass_unknown_right]
      · rw [h2, combineDayClass_idem]
    · have hmem' : e ∈ rest := by
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hr
        · exact absurd rfl hae
        · exact hr
      have ha_uncov : a.covers d = false := hother a (List.mem_cons_self ..) hae
      rw [AnnualHolidayEntry.classify_uncovered a d ha_uncov, combineDayClass_unknown_left]
      exact classifyEntries_unique_covering rest e d hmem'
        (fun e' he' hne => hother e' (List.mem_cons_of_mem _ he') hne)

/-- Zero-interference multi-year modularity theorem: when `d` is covered exclusively by a single
notice entry `e ∈ cal.entries`, the multi-year calendar agrees identically with `e.classify d`. -/
theorem StatutoryHolidayCalendar.classify_unique_covering_entry
    {cal : StatutoryHolidayCalendar} {e : AnnualHolidayEntry} {d : Ymd}
    (hmem : e ∈ cal.entries)
    (hother : ∀ e' ∈ cal.entries, e' ≠ e → e'.covers d = false) :
    cal.classify d = e.classify d :=
  classifyEntries_unique_covering cal.entries e d hmem hother

/-- Universal holiday-rollover soundness & first-workday minimality on any
`StatutoryHolidayCalendar` (including cross-year rollovers across adjacent annual notices). -/
theorem StatutoryHolidayCalendar.rollover_sound_and_minimal
    {cal : StatutoryHolidayCalendar} {start res : Ymd} {spec : PeriodSpec}
    {rule : StartRule} {hf wf : Nat}
    (h : cal.computePeriodEnd start spec rule .rolloverToNextWorkday hf wf = .determined res) :
    res.valid = true ∧
    cal.classify res = .workday ∧
    ∃ raw : Ymd,
      computeRawPeriodEnd start spec rule cal.classify wf = .determined raw ∧
      raw.toOrdinal ≤ res.toOrdinal ∧
      (∀ x : Ymd, x.valid = true → raw.toOrdinal ≤ x.toOrdinal → x.toOrdinal < res.toOrdinal →
        cal.classify x = .statutoryHoliday) := by
  unfold StatutoryHolidayCalendar.computePeriodEnd TimePeriod.computePeriodEnd at h
  cases hraw : computeRawPeriodEnd start spec rule cal.classify wf with
  | unknown _ => simp [hraw] at h
  | determined raw =>
    simp only [hraw] at h
    have ⟨_, hresV, hresW, hle, hmin⟩ := adjustForHoliday_sound h
    exact ⟨hresV, hresW, raw, rfl, hle, hmin⟩

/-- Universal working-day soundness: any `.workingDays n` period resolved on a
`StatutoryHolidayCalendar` terminates on a valid `.workday` under `cal`. -/
theorem StatutoryHolidayCalendar.workingDays_result_is_workday
    {cal : StatutoryHolidayCalendar} {start res : Ymd} {n : Nat}
    {rule : StartRule} {policy : HolidayPolicy} {hf wf : Nat}
    (h : cal.computePeriodEnd start (.workingDays n) rule policy hf wf = .determined res) :
    res.valid = true ∧ cal.classify res = .workday :=
  workingDays_period_result_is_workday h

/-! ### Universal Calendar-Month vs. 180-Day Divergence on Any `StatutoryHolidayCalendar` -/

private theorem nat_min_eq_min_cal (a b : Nat) : Nat.min a b = min a b := rfl

private theorem addMonthsClamped_six_months_gt_180 {d d' : Ymd}
    (h : d.addMonthsClamped? 6 = some d') :
    d.toOrdinal + 180 < d'.toOrdinal := by
  unfold Ymd.addMonthsClamped? at h
  by_cases hv : d.valid = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h
    have hv' := hv
    unfold Ymd.valid at hv'
    simp only [decide_eq_true_eq] at hv'
    rcases hv' with ⟨hy, hm1, hm12, hd1, hdm⟩
    have hsucc := daysBeforeYear_succ d.year hy
    have hcases :
        d.month = 1 ∨ d.month = 2 ∨ d.month = 3 ∨ d.month = 4 ∨
        d.month = 5 ∨ d.month = 6 ∨ d.month = 7 ∨ d.month = 8 ∨
        d.month = 9 ∨ d.month = 10 ∨ d.month = 11 ∨ d.month = 12 := by omega
    rcases hcases with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm
    · have hq : ((d.year - 1) * 12 + (d.month - 1) + 6) / 12 + 1 = d.year := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 6) % 12 + 1 = 7 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min_cal]
      simp only [hm, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · have hq : ((d.year - 1) * 12 + (d.month - 1) + 6) / 12 + 1 = d.year := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 6) % 12 + 1 = 8 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min_cal]
      simp only [hm, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases hL : isLeapYear d.year <;> simp only [hL, Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · have hq : ((d.year - 1) * 12 + (d.month - 1) + 6) / 12 + 1 = d.year := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 6) % 12 + 1 = 9 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min_cal]
      simp only [hm, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · have hq : ((d.year - 1) * 12 + (d.month - 1) + 6) / 12 + 1 = d.year := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 6) % 12 + 1 = 10 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min_cal]
      simp only [hm, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · have hq : ((d.year - 1) * 12 + (d.month - 1) + 6) / 12 + 1 = d.year := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 6) % 12 + 1 = 11 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min_cal]
      simp only [hm, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · have hq : ((d.year - 1) * 12 + (d.month - 1) + 6) / 12 + 1 = d.year := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 6) % 12 + 1 = 12 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min_cal]
      simp only [hm, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · have hq : ((d.year - 1) * 12 + (d.month - 1) + 6) / 12 + 1 = d.year + 1 := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 6) % 12 + 1 = 1 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min_cal]
      simp only [hm, hsucc, daysInYear, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · have hq : ((d.year - 1) * 12 + (d.month - 1) + 6) / 12 + 1 = d.year + 1 := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 6) % 12 + 1 = 2 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min_cal]
      simp only [hm, hsucc, daysInYear, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> cases isLeapYear (d.year + 1) <;>
        simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · have hq : ((d.year - 1) * 12 + (d.month - 1) + 6) / 12 + 1 = d.year + 1 := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 6) % 12 + 1 = 3 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min_cal]
      simp only [hm, hsucc, daysInYear, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> cases isLeapYear (d.year + 1) <;>
        simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · have hq : ((d.year - 1) * 12 + (d.month - 1) + 6) / 12 + 1 = d.year + 1 := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 6) % 12 + 1 = 4 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min_cal]
      simp only [hm, hsucc, daysInYear, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> cases isLeapYear (d.year + 1) <;>
        simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · have hq : ((d.year - 1) * 12 + (d.month - 1) + 6) / 12 + 1 = d.year + 1 := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 6) % 12 + 1 = 5 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min_cal]
      simp only [hm, hsucc, daysInYear, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> cases isLeapYear (d.year + 1) <;>
        simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · have hq : ((d.year - 1) * 12 + (d.month - 1) + 6) / 12 + 1 = d.year + 1 := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 6) % 12 + 1 = 6 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min_cal]
      simp only [hm, hsucc, daysInYear, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> cases isLeapYear (d.year + 1) <;>
        simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
  · simp [hv] at h

/-- Universal calendar-month vs. 180-day theorem on any `StatutoryHolidayCalendar`:
under start-day exclusion (`excludeStartDay`) and either `HolidayPolicy`, a 6-calendar-month
period always ends strictly after `start + 180` days (never equal to 180 days). -/
theorem StatutoryHolidayCalendar.six_months_strictly_exceeds_180_days
    {cal : StatutoryHolidayCalendar} {start endDay : Ymd}
    {policy : HolidayPolicy} {hf wf : Nat}
    (h : cal.computePeriodEnd start (.months 6) .excludeStartDay policy hf wf = .determined endDay) :
    start.toOrdinal + 180 < endDay.toOrdinal ∧ endDay.toOrdinal ≠ start.toOrdinal + 180 := by
  unfold StatutoryHolidayCalendar.computePeriodEnd TimePeriod.computePeriodEnd at h
  cases hraw : computeRawPeriodEnd start (.months 6) .excludeStartDay cal.classify wf with
  | unknown _ => simp [hraw] at h
  | determined raw =>
    simp only [hraw] at h
    unfold computeRawPeriodEnd at hraw
    by_cases hv : start.valid = true
    · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hraw
      cases hadd : start.addMonthsClamped? 6 with
      | none => simp [hadd] at hraw
      | some mEnd =>
        simp only [hadd, TimeOutcome.determined.injEq] at hraw
        subst hraw
        have hgt := addMonthsClamped_six_months_gt_180 hadd
        cases policy with
        | noRollover =>
          simp only [TimeOutcome.determined.injEq] at h
          subst h
          exact ⟨hgt, by omega⟩
        | rolloverToNextWorkday =>
          have hge := (adjustForHoliday_sound h).2.2.2.1
          exact ⟨by omega, by omega⟩
    · simp [hv] at hraw

end CnLaw.TimePeriod
