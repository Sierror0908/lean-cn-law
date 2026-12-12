import CnLaw.Kernel.RulePair

/-!
Retirement-related termination for an existing ordinary employment contract.
Time is measured in consecutive calendar months (January = offset zero).
A query in an event month describes the state after the event, not every day
of that month. See the bilingual legal mapping for the evidence boundary.
-/
namespace CnLaw.Semantics.DelayedRetirementTermination

open CnLaw.RulePair

abbrev Month := Nat

/-- January of year `y` is `12 * y`; `offset` is zero-based (October = 9). -/
def month (y : Nat) (offset : Fin 12) : Month := 12 * y + offset.val

/-- Facts for Arts. 4 and 14 of the Interim Measures. Day-level conditions
are checked externally without rounding to months. -/
structure Agreement where
  statutoryAgeMonth : Month
  agreedEndMonth : Month
  bothConsented : Bool
  timelyWrittenTerms : Bool
  /-- The actual agreed date is after reaching statutory age and no more
  than three years later, independently of the projected month indices. -/
  withinStatutoryDelayWindow : Bool
  coveredEmployment : Bool
  excludedByArt14 : Bool

/-- Covers only ordinary employment without a prior pension award or other
termination ground. The two endpoints must be in different calendar months. -/
def Agreement.Valid (a : Agreement) : Prop :=
  a.coveredEmployment = true ∧ a.excludedByArt14 = false ∧
  a.bothConsented = true ∧ a.timelyWrittenTerms = true ∧ a.withinStatutoryDelayWindow = true ∧
  month 2025 0 ≤ a.statutoryAgeMonth ∧
  a.statutoryAgeMonth < a.agreedEndMonth ∧ a.agreedEndMonth ≤ a.statutoryAgeMonth + 36

instance (a : Agreement) : Decidable a.Valid := by
  unfold Agreement.Valid
  infer_instance

/-- A mutual end is an established agreement reached during the delay;
month ordering below is an additional check. A proposal is not consent. -/
inductive Change where
  | none
  | employerProposal (proposedMonth : Month)
  | workerProposal (proposedMonth : Month)
  | mutualEnd (effectiveMonth : Month)
  deriving DecidableEq, Repr

/-- Art. 6 permits a mutually agreed earlier end. No change extends the
period past the original end (Art. 4). -/
def Agreement.endMonth (a : Agreement) (change : Change) : Month :=
  match change with
  | .mutualEnd t =>
    if a.statutoryAgeMonth ≤ t ∧ t < a.agreedEndMonth then t else a.agreedEndMonth
  | _ => a.agreedEndMonth

structure PensionEvidence where
  /-- Art. 7 uses the minimum for the statutory-age year, even upon early end. -/
  meetsMinimumForStatutoryYear : Bool
  /-- Art. 9 uses the retirement month approved by the social insurance agency,
  not the month in which the agency conducts its review. -/
  approvedRetirementMonth : Option Month

structure Timeline where
  statutoryAgeMonth : Month
  endMonth : Month
  pensionApprovedForEnd : Bool
  deriving DecidableEq, Repr

/-- Failure to establish the in-scope delay yields no conclusion, including no
default finding of age-based termination. Lack of pension evidence alone does
not prevent establishing the contract's end. -/
def resolve (a : Agreement) (change : Change) (p : PensionEvidence) : Option Timeline :=
  if a.Valid then
    let e := a.endMonth change
    some ⟨a.statutoryAgeMonth, e,
      p.meetsMinimumForStatutoryYear && decide (p.approvedRetirementMonth = some e)⟩
  else none

/-- Art. 9 schedules the start of entitlement for an approved retirement. -/
def Timeline.pensionStart (t : Timeline) : Option Month :=
  if t.pensionApprovedForEnd then some (t.endMonth + 1) else none

/-- Labor Contract Law Art. 44(2), here limited to the pension under Art. 9. -/
def Timeline.pensionGroundAt (t : Timeline) (query : Month) : Bool :=
  t.pensionStart.any (fun m => decide (m ≤ query))

/-- The termination has occurred by this point. Art. 44(6) read with
Interim Measures Arts. 5–6 and the general age rule in Implementing
Regulations Art. 21. Art. 44(2) is a distinct, later ground in this timeline. -/
def Timeline.terminatedBy (t : Timeline) (query : Month) : Bool :=
  decide (t.endMonth ≤ query) || t.pensionGroundAt query

inductive Effect where | terminates | continues
  deriving DecidableEq, Repr

private def exclusive (l r : Effect) : Bool := decide (l ≠ r)

private def continuationRule : Rule (Timeline × Month) Effect where
  applies := fun (t, q) => decide (t.statutoryAgeMonth ≤ q ∧ q < t.endMonth)
  blocked := fun _ => false
  effect := .continues

/-- Negative control: read the Art. 21 age trigger with no accommodation for
the delay, while retaining the Art. 5 continuation on the other side. -/
def incompleteScan (t : Timeline) (q : Month) : Result :=
  let unqualifiedAge : Rule (Timeline × Month) Effect :=
    ⟨fun (t, q) => decide (t.statutoryAgeMonth ≤ q), fun _ => false, .terminates⟩
  assess unqualifiedAge continuationRule (t, q) exclusive .neither

/-- Full scan: apply the scoped termination trigger. No tie-breaking
priority is needed because the two effects are never both applicable. -/
def completeScan (t : Timeline) (q : Month) : Result :=
  let termination : Rule (Timeline × Month) Effect :=
    ⟨fun (t, q) => t.terminatedBy q, fun _ => false, .terminates⟩
  assess termination continuationRule (t, q) exclusive .neither

theorem resolve_none_iff (a : Agreement) (c : Change) (p : PensionEvidence) :
    resolve a c p = none ↔ ¬a.Valid := by
  by_cases h : a.Valid <;> simp [resolve, h]

theorem delay_length_boundary (a : Agreement)
    (covered : a.coveredEmployment = true) (included : a.excludedByArt14 = false)
    (consent : a.bothConsented = true) (written : a.timelyWrittenTerms = true)
    (window : a.withinStatutoryDelayWindow = true)
    (effective : month 2025 0 ≤ a.statutoryAgeMonth) :
    a.Valid ↔ a.statutoryAgeMonth < a.agreedEndMonth ∧
      a.agreedEndMonth ≤ a.statutoryAgeMonth + 36 := by
  simp [Agreement.Valid, covered, included, consent, written, window, effective]

theorem outside_date_window_rejected (a : Agreement) (c : Change) (p : PensionEvidence)
    (outside : a.withinStatutoryDelayWindow = false) : resolve a c p = none := by
  rw [resolve_none_iff]
  simp [Agreement.Valid, outside]

theorem unilateral_proposals_do_not_change (a : Agreement) (m : Month) (p : PensionEvidence) :
    resolve a (.employerProposal m) p = resolve a .none p ∧
    resolve a (.workerProposal m) p = resolve a .none p := by
  exact ⟨rfl, rfl⟩

theorem mutual_end_iff (a : Agreement) (m : Month)
    (different : m ≠ a.agreedEndMonth) :
    a.endMonth (.mutualEnd m) = m ↔
      a.statutoryAgeMonth ≤ m ∧ m < a.agreedEndMonth := by
  by_cases h : a.statutoryAgeMonth ≤ m ∧ m < a.agreedEndMonth
  · simp [Agreement.endMonth, h]
  · simp [Agreement.endMonth, h, Ne.symm different]

theorem resolved_months_bounded (a : Agreement) (c : Change) (p : PensionEvidence)
    (t : Timeline) (h : resolve a c p = some t) :
    t.statutoryAgeMonth = a.statutoryAgeMonth ∧
      t.statutoryAgeMonth ≤ t.endMonth ∧ t.endMonth ≤ a.agreedEndMonth ∧
      t.endMonth ≤ t.statutoryAgeMonth + 36 := by
  unfold resolve at h
  split at h
  next v =>
    cases h
    obtain ⟨_, _, _, _, _, _, lo, hi⟩ := v
    have base := And.intro (Nat.le_of_lt lo) (And.intro (Nat.le_refl a.agreedEndMonth) hi)
    refine ⟨rfl, ?_⟩
    cases c <;> simp only [Agreement.endMonth]
    all_goals try exact base
    split
    next h => exact ⟨h.1, Nat.le_of_lt h.2, Nat.le_trans (Nat.le_of_lt h.2) hi⟩
    next => exact base
  next => contradiction

theorem pension_start_iff (a : Agreement) (c : Change) (p : PensionEvidence)
    (t : Timeline) (m : Month) (h : resolve a c p = some t) :
    t.pensionStart = some m ↔
      p.meetsMinimumForStatutoryYear = true ∧ p.approvedRetirementMonth = some t.endMonth ∧
      m = t.endMonth + 1 := by
  unfold resolve at h
  split at h
  next =>
    cases h
    by_cases h₁ : p.meetsMinimumForStatutoryYear = true <;>
      by_cases h₂ : p.approvedRetirementMonth = some (a.endMonth c) <;>
      simp [Timeline.pensionStart, h₁, h₂, eq_comm]
  next => contradiction

theorem pension_unscheduled_iff (a : Agreement) (c : Change) (p : PensionEvidence)
    (t : Timeline) (h : resolve a c p = some t) :
    t.pensionStart = none ↔
      p.meetsMinimumForStatutoryYear = false ∨ p.approvedRetirementMonth ≠ some t.endMonth := by
  unfold resolve at h
  split at h
  next =>
    cases h
    by_cases h₁ : p.meetsMinimumForStatutoryYear = true <;>
      by_cases h₂ : p.approvedRetirementMonth = some (a.endMonth c) <;>
      simp [Timeline.pensionStart, h₁, h₂]
  next => contradiction

theorem pension_ground_iff (t : Timeline) (q : Month) :
    t.pensionGroundAt q = true ↔ t.pensionApprovedForEnd = true ∧ t.endMonth < q := by
  cases h : t.pensionApprovedForEnd
  · simp [Timeline.pensionGroundAt, Timeline.pensionStart, h]
  · simpa [Timeline.pensionGroundAt, Timeline.pensionStart, h] using
      (Nat.succ_le_iff (m := t.endMonth) (n := q))

theorem terminated_iff_end_reached (t : Timeline) (q : Month) :
    t.terminatedBy q = true ↔ t.endMonth ≤ q := by
  simp only [Timeline.terminatedBy, Bool.or_eq_true, decide_eq_true_eq, pension_ground_iff]
  exact ⟨fun h => h.elim id (fun hp => Nat.le_of_lt hp.2), Or.inl⟩

theorem agreed_period_and_endpoint (a : Agreement) (p : PensionEvidence) (t : Timeline)
    (h : resolve a .none p = some t) :
    t.terminatedBy a.statutoryAgeMonth = false ∧
      (∀ q < a.agreedEndMonth, t.terminatedBy q = false) ∧
      t.terminatedBy a.agreedEndMonth = true ∧
      t.pensionGroundAt a.agreedEndMonth = false := by
  unfold resolve at h
  split at h
  next v =>
    cases h
    obtain ⟨_, _, _, _, _, _, lo, _⟩ := v
    simp [Bool.eq_false_iff, terminated_iff_end_reached, pension_ground_iff, Agreement.endMonth, lo]
  next => contradiction

theorem mutual_endpoint_and_next_month (a : Agreement) (p : PensionEvidence) (t : Timeline)
    (m : Month) (h : resolve a (.mutualEnd m) p = some t)
    (during : a.statutoryAgeMonth ≤ m ∧ m < a.agreedEndMonth)
    (minMet : p.meetsMinimumForStatutoryYear = true)
    (approved : p.approvedRetirementMonth = some m) :
    (∀ q < m, t.terminatedBy q = false) ∧ t.terminatedBy m = true ∧
      t.pensionGroundAt m = false ∧ t.pensionStart = some (m + 1) := by
  unfold resolve at h
  split at h
  next =>
    cases h
    simp [Agreement.endMonth, during, minMet, approved, Bool.eq_false_iff,
      terminated_iff_end_reached, pension_ground_iff, Timeline.pensionStart]
  next => contradiction

theorem incomplete_conflict_iff (t : Timeline) (q : Month) :
    incompleteScan t q = .conflict ↔ t.statutoryAgeMonth ≤ q ∧ q < t.endMonth := by
  unfold incompleteScan
  rw [conflict_iff]
  simp [Rule.active, continuationRule, exclusive]

theorem complete_continues_iff (t : Timeline) (q : Month) :
    completeScan t q = .onlyRight ↔ t.statutoryAgeMonth ≤ q ∧ q < t.endMonth := by
  unfold completeScan assess
  simp only [Rule.active, continuationRule, Bool.not_false, Bool.and_true]
  by_cases h : t.endMonth ≤ q
  · have g := (terminated_iff_end_reached t q).2 h
    simp [g, Nat.not_lt_of_ge h]
  · have g : t.terminatedBy q = false := by
      simpa [Bool.eq_false_iff, terminated_iff_end_reached] using h
    by_cases w : t.statutoryAgeMonth ≤ q ∧ q < t.endMonth <;> simp [g, w]

theorem complete_terminates_iff (t : Timeline) (q : Month) :
    completeScan t q = .onlyLeft ↔ t.endMonth ≤ q := by
  unfold completeScan assess
  simp only [Rule.active, continuationRule, Bool.not_false, Bool.and_true]
  by_cases h : t.endMonth ≤ q
  · have g := (terminated_iff_end_reached t q).2 h
    simp [g, h, Nat.not_lt_of_ge h]
  · have g : t.terminatedBy q = false := by
      simpa [Bool.eq_false_iff, terminated_iff_end_reached] using h
    by_cases w : t.statutoryAgeMonth ≤ q ∧ q < t.endMonth <;> simp [g, w, h]

theorem complete_no_conflict (t : Timeline) (q : Month) :
    completeScan t q ≠ .conflict := by
  unfold completeScan
  rw [Ne, conflict_iff]
  simp only [Rule.active, continuationRule, Bool.not_false, Bool.and_true, decide_eq_true_eq,
    terminated_iff_end_reached]
  exact fun h => (Nat.not_lt_of_ge h.1) h.2.1.2

private def exampleAgreement : Agreement :=
  { statutoryAgeMonth := month 2026 9
    agreedEndMonth := month 2027 9
    bothConsented := true
    timelyWrittenTerms := true
    withinStatutoryDelayWindow := true
    coveredEmployment := true
    excludedByArt14 := false }

private def exampleSnapshot (c : Change) (approved : Month) :
    Option (Bool × Bool × Bool × Option Month × Result × Result) := do
  let t ← resolve exampleAgreement c ⟨true, some approved⟩
  return (t.terminatedBy (month 2026 9), t.terminatedBy (month 2027 3),
    t.terminatedBy (month 2027 9), t.pensionStart,
    incompleteScan t (month 2026 9), completeScan t (month 2026 9))

theorem october_2026_examples :
    exampleSnapshot .none (month 2027 9) =
      some (false, false, true, some (month 2027 10), .conflict, .onlyRight) ∧
    exampleSnapshot (.employerProposal (month 2027 3)) (month 2027 9) =
      some (false, false, true, some (month 2027 10), .conflict, .onlyRight) ∧
    exampleSnapshot (.mutualEnd (month 2027 3)) (month 2027 3) =
      some (false, true, true, some (month 2027 4), .conflict, .onlyRight) := by
  exact ⟨rfl, rfl, rfl⟩

end CnLaw.Semantics.DelayedRetirementTermination
