import Lean

namespace CnLaw.Semantics.FlexibleRetirement

/-- Months are consecutive natural-number indices, with January of year `y` at `12 * y`.
Raw indices below 12 (year zero) are rejected as birth months by `assess`. -/
def year (m : Nat) : Nat := m / 12

/-- Encode one-based civil year/month inputs without truncating invalid months. -/
def calendarMonth (y m : Nat) : Option Nat :=
  if 0 < y ∧ 1 ≤ m ∧ m ≤ 12 then some (12 * y + (m - 1)) else none

theorem calendarMonth_none_iff (y m : Nat) :
    calendarMonth y m = none ↔ y = 0 ∨ m = 0 ∨ 12 < m := by
  unfold calendarMonth
  split <;> simp_all <;> omega

theorem calendarMonth_round_trip (y m : Nat) (index : Nat)
    (h : calendarMonth y m = some index) : year index = y ∧ index % 12 + 1 = m := by
  unfold calendarMonth at h
  split at h
  next valid =>
    have he := Option.some.inj h
    subst index
    unfold year
    omega
  next => contradiction

/-- Ordinary statutory schedules, classified by the employee's original age rule. -/
inductive Category where
  | male60 | female55 | female50
  deriving DecidableEq, Repr

def originalAge : Category → Nat
  | .male60 => 720
  | .female55 => 660
  | .female50 => 600

def originalMonth (c : Category) (birth : Nat) : Nat := birth + originalAge c

/-- Months in a birth cohort before the statutory age increases by one month. -/
def stepWidth : Category → Nat
  | .female50 => 2
  | _ => 4

/-- Maximum increase over the original age in the ordinary schedule, in months. -/
def maxIncrease : Category → Nat
  | .female50 => 60
  | _ => 36

/-- January 2025 is in the first cohort, which takes a one-month increase. -/
def reformStart : Nat := 12 * 2025

def statutoryIncrease (c : Category) (birth : Nat) : Nat :=
  let original := originalMonth c birth
  if original < reformStart then 0
  else min (maxIncrease c) ((original - reformStart) / stepWidth c + 1)

def statutoryMonth (c : Category) (birth : Nat) : Nat :=
  originalMonth c birth + statutoryIncrease c birth

theorem statutory_before_reform (c : Category) (birth : Nat)
    (h : originalMonth c birth < reformStart) :
    statutoryMonth c birth = originalMonth c birth := by
  simp [statutoryMonth, statutoryIncrease, h]

theorem statutory_first_step (c : Category) (birth : Nat)
    (h : originalMonth c birth = reformStart) :
    statutoryMonth c birth = reformStart + 1 := by
  cases c <;> simp [statutoryMonth, statutoryIncrease, h, stepWidth, maxIncrease]

theorem statutory_capped (c : Category) (birth : Nat)
    (h : reformStart + stepWidth c * (maxIncrease c - 1) ≤ originalMonth c birth) :
    statutoryMonth c birth = originalMonth c birth + maxIncrease c := by
  have active : ¬ originalMonth c birth < reformStart := by omega
  have capped : maxIncrease c ≤ (originalMonth c birth - reformStart) / stepWidth c + 1 := by
    cases c <;> simp [stepWidth, maxIncrease] at h ⊢ <;> omega
  simp [statutoryMonth, statutoryIncrease, active, Nat.min_eq_left capped]

/-- State Council Measures Art. 2 and Annex 4. Only years from 2025 are used by `assess`. -/
def minimumMonths (y : Nat) : Nat := 180 + 6 * min 10 (y - 2029)

theorem minimum_baseline (y : Nat) (h : 2025 ≤ y ∧ y ≤ 2029) : minimumMonths y = 180 := by
  simp [minimumMonths, Nat.sub_eq_zero_of_le h.2]

theorem minimum_ramp (y : Nat) (h : 2030 ≤ y ∧ y ≤ 2039) :
    minimumMonths y = 180 + 6 * (y - 2029) := by
  have bounded : y - 2029 ≤ 10 := by omega
  simp [minimumMonths, Nat.min_eq_right bounded]

theorem minimum_cap (y : Nat) (h : 2039 ≤ y) : minimumMonths y = 240 := by
  have capped : 10 ≤ y - 2029 := by omega
  simp [minimumMonths, Nat.min_eq_left capped]

theorem minimum_strict_from_2029 (a b : Nat) (ha : 2029 ≤ a ∧ a < 2039) (hab : a < b) :
    minimumMonths a < minimumMonths b := by
  unfold minimumMonths
  omega

/-- Art. 14: old-age month must be January 2025 or later. Art. 3 of the
State Council Measures and Arts. 1/4 of the Interim Measures set the date window.
Agreement, written notice, special regimes and agency approval are external facts. -/
def DateAllowed (c : Category) (birth selected : Nat) : Prop :=
  12 ≤ birth ∧ reformStart ≤ originalMonth c birth ∧
  originalMonth c birth ≤ selected ∧ statutoryMonth c birth ≤ selected + 36 ∧
  selected ≤ statutoryMonth c birth + 36

instance (c : Category) (birth selected : Nat) : Decidable (DateAllowed c birth selected) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Art. 7: use the earlier choice if early, otherwise the statutory month. -/
def thresholdYear (statutory selected : Nat) : Nat := year (min statutory selected)

def requiredMonths (statutory selected : Nat) : Nat :=
  minimumMonths (thresholdYear statutory selected)

structure Assessment where
  required : Nat
  meetsMinimum : Bool
  deriving DecidableEq, Repr

/-- A date and contribution test, not a decision approving retirement or pension benefits.
`none` is outside the modeled date domain; `some` with `false` is insufficient contributions. -/
def assess (c : Category) (birth selected : Nat) (credited : Nat) : Option Assessment :=
  if DateAllowed c birth selected then
    let required := requiredMonths (statutoryMonth c birth) selected
    some ⟨required, decide (required ≤ credited)⟩
  else none

/-- Interim Measures Art. 9, conditional on the retirement month approved by the agency. -/
def firstPensionMonth (approvedRetirement : Nat) : Nat := approvedRetirement + 1

theorem assess_none_iff (c : Category) (birth selected : Nat) (credited : Nat) :
    assess c birth selected credited = none ↔
    birth < 12 ∨ originalMonth c birth < reformStart ∨ selected < originalMonth c birth ∨
    selected + 36 < statutoryMonth c birth ∨ statutoryMonth c birth + 36 < selected := by
  simp only [assess]
  split <;> simp_all [DateAllowed] <;> omega

theorem date_allowed_early_iff (c : Category) (birth selected : Nat)
    (h : selected < statutoryMonth c birth) :
    DateAllowed c birth selected ↔
    12 ≤ birth ∧ reformStart ≤ originalMonth c birth ∧ originalMonth c birth ≤ selected ∧
      statutoryMonth c birth ≤ selected + 36 := by
  unfold DateAllowed
  omega

theorem date_allowed_at_or_after_iff (c : Category) (birth selected : Nat)
    (h : statutoryMonth c birth ≤ selected) :
    DateAllowed c birth selected ↔
    12 ≤ birth ∧ reformStart ≤ originalMonth c birth ∧ selected ≤ statutoryMonth c birth + 36 := by
  have originalLe : originalMonth c birth ≤ statutoryMonth c birth := by
    unfold statutoryMonth
    omega
  unfold DateAllowed
  omega

/-- The 36-month endpoints are inclusive, but the early endpoint still respects the age floor. -/
theorem early_limit_iff (c : Category) (birth selected : Nat)
    (h : selected + 36 = statutoryMonth c birth) :
    DateAllowed c birth selected ↔
      12 ≤ birth ∧ reformStart ≤ originalMonth c birth ∧ originalMonth c birth ≤ selected := by
  unfold DateAllowed
  omega

theorem delayed_limit_iff (c : Category) (birth : Nat) :
    DateAllowed c birth (statutoryMonth c birth + 36) ↔
      12 ≤ birth ∧ reformStart ≤ originalMonth c birth := by
  rw [date_allowed_at_or_after_iff c birth _ (by omega)]
  simp

theorem assess_early (c : Category) (birth selected : Nat) (credited : Nat)
    (valid : DateAllowed c birth selected) (early : selected < statutoryMonth c birth) :
    assess c birth selected credited =
      some ⟨minimumMonths (year selected), decide (minimumMonths (year selected) ≤ credited)⟩ := by
  simp [assess, valid, requiredMonths, thresholdYear, Nat.min_eq_right (Nat.le_of_lt early)]

theorem assess_at_or_after (c : Category) (birth selected : Nat) (credited : Nat)
    (valid : DateAllowed c birth selected) (notEarly : statutoryMonth c birth ≤ selected) :
    assess c birth selected credited =
      some ⟨minimumMonths (year (statutoryMonth c birth)),
        decide (minimumMonths (year (statutoryMonth c birth)) ≤ credited)⟩ := by
  simp [assess, valid, requiredMonths, thresholdYear, Nat.min_eq_left notEarly]

/-- Both sides of the threshold, including zero and exactly one month short. -/
theorem assess_credited_boundary (c : Category) (birth selected : Nat) (extra : Nat)
    (valid : DateAllowed c birth selected) :
    let r := requiredMonths (statutoryMonth c birth) selected
    assess c birth selected 0 = some ⟨r, false⟩ ∧
    assess c birth selected (r - 1) = some ⟨r, false⟩ ∧
    assess c birth selected (r + extra) = some ⟨r, true⟩ := by
  have positive : 0 < requiredMonths (statutoryMonth c birth) selected := by
    unfold requiredMonths minimumMonths
    omega
  have below : ¬ requiredMonths (statutoryMonth c birth) selected ≤
      requiredMonths (statutoryMonth c birth) selected - 1 := by omega
  simp [assess, valid, below, Nat.ne_of_gt positive]

/-- Within the ramp, using the later choice year would strictly raise the threshold.
The actual calculation agrees with on-age retirement at the same credited total. -/
theorem delayed_across_rising_year (c : Category) (birth selected : Nat) (credited : Nat)
    (valid : DateAllowed c birth selected)
    (later : year (statutoryMonth c birth) < year selected)
    (ramp : 2029 ≤ year (statutoryMonth c birth) ∧ year (statutoryMonth c birth) < 2039) :
    assess c birth selected credited = assess c birth (statutoryMonth c birth) credited ∧
      requiredMonths (statutoryMonth c birth) selected < minimumMonths (year selected) := by
  have notEarly : statutoryMonth c birth ≤ selected := by unfold year at later; omega
  have statutoryValid : DateAllowed c birth (statutoryMonth c birth) := by
    exact (date_allowed_at_or_after_iff c birth _ (Nat.le_refl _)).2
      ⟨valid.1, valid.2.1, Nat.le_add_right ..⟩
  constructor
  · rw [assess_at_or_after c birth selected credited valid notEarly,
      assess_at_or_after c birth _ credited statutoryValid (Nat.le_refl _)]
  · simpa [requiredMonths, thresholdYear, Nat.min_eq_left notEarly] using
      minimum_strict_from_2029 _ _ ramp later

theorem december_payment_rollover (y : Nat) :
    firstPensionMonth (12 * y + 11) = 12 * (y + 1) := by
  unfold firstPensionMonth
  omega

/-- For early retirement in December, the next January's tier is not used. -/
theorem early_december_threshold (c : Category) (birth credited y : Nat)
    (valid : DateAllowed c birth (12 * y + 11)) (early : 12 * y + 11 < statutoryMonth c birth) :
    assess c birth (12 * y + 11) credited =
        some ⟨minimumMonths y, decide (minimumMonths y ≤ credited)⟩ ∧
      year (firstPensionMonth (12 * y + 11)) = y + 1 := by
  have december : year (12 * y + 11) = y := by unfold year; omega
  constructor
  · simp only [assess_early c birth _ credited valid early, december]
  · rw [december_payment_rollover]
    unfold year
    omega

/-- September 1969 male cohort, in ordinary coverage with credited months as given. -/
theorem acceptance :
    statutoryMonth .male60 (12 * 1969 + 8) = 12 * 2030 + 11 ∧
    assess .male60 (12 * 1969 + 8) (12 * 2029 + 11) 179 = some ⟨180, false⟩ ∧
    assess .male60 (12 * 1969 + 8) (12 * 2029 + 11) 180 = some ⟨180, true⟩ ∧
    firstPensionMonth (12 * 2029 + 11) = 12 * 2030 ∧
    minimumMonths (year (firstPensionMonth (12 * 2029 + 11))) = 186 ∧
    assess .male60 (12 * 1969 + 8) (12 * 2031) 185 = some ⟨186, false⟩ ∧
    assess .male60 (12 * 1969 + 8) (12 * 2031) 186 = some ⟨186, true⟩ ∧
    minimumMonths 2031 = 192 := by decide

end CnLaw.Semantics.FlexibleRetirement
