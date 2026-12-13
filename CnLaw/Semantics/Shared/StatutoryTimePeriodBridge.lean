import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.Organization
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.CivilCommercial.GeneralProvisions.StatutoryTimePeriod
import CnLaw.Semantics.CivilCommercial.GeneralProvisions.PrescriptionSuspensionWindow
import CnLaw.Semantics.CivilCommercial.Contracts.CreditorRevocation
import CnLaw.Semantics.CivilCommercial.Bills.BillLimitationPeriods
import CnLaw.Semantics.Administrative.AdministrativePenalty.Limitation
import CnLaw.Semantics.Procedural.CivilProcedure.RetrialApplicationWindow

/-!
# CnLaw.Semantics.StatutoryTimePeriodBridge

Cross-department semantic adoption bridge connecting the law-agnostic proleptic Gregorian
engine `CnLaw.Kernel.TimePeriod` (#1311) to five existing verified statutory modules across
three PRC legal departments (without altering any existing module's public signatures):

1. **Universal Gregorian Calendar Span Theorems (Why Fixed-Day Approximations Diverge)**:
   - Proves universally for **every** valid Gregorian date `d` that `addMonthsClamped? d 6`
     spans `[181, 184]` days — hence a fixed `180`-day approximation of "六个月" is **strictly
     shorter than six calendar months for 100% of Gregorian start dates**;
   - Proves universal span bounds for `3` calendar months (`[89, 92]` days — diverging in
     **both** directions from `90` days), `1` calendar year (`[365, 366]` days), `2` calendar
     years (`[730, 731]` days), and `5` calendar years (`[1825, 1827]` days).
2. **Civil Code Art. 194 (`PrescriptionSuspensionWindow` + `ComparisonConditions.Residual` +
   `StatutoryTimePeriod`, tracking #1641)**:
   - Replaces the legacy `180`-day approximation (`sixMonthsDays`) with exact Gregorian 6-month
     suspension-window and post-clearing grace-period computation (with Art. 201–203 holiday
     rollover and fail-closed `DaySchedule`), while composing `assessArt194Obstacle` to keep
     items (1)–(4) strictly distinct from the item (5) explicit residual (`其他导致权利人不能行使请求权的障碍`)
     and preserve `.undetermined` when unassessed;
   - Proves universally that exact Gregorian Art. 194(2) grace expiry strictly exceeds the
     legacy `c + 180` approximation for every valid clearing date `c`.
3. **Civil Code Art. 541 (`CreditorRevocation`)**:
   - Exact Gregorian 1-year / 5-year dual exclusion period (`min (known + 1y) (act + 5y)`,
     immune to suspension/interruption per Art. 199), proving universally across arbitrary
     `known : Option Ymd` that exceeding the exact 5-year cap extinguishes the revocation
     right (short-circuiting before the 1-year lookup), plus concrete leap-year divergence
     (`2021-03-11 + 5y = 2026-03-11`, 1,826 days vs. 1,825 days).
4. **Negotiable Instruments Law (2004) Art. 17 (`BillLimitationPeriods`)**:
   - Exact Gregorian mapping `BillRightCategory → PeriodSpec` (`2y`, `2y`, `6m`, `6m`, `3m`),
     proving universal strict divergence from `limitationDaysApprox = 180` for all 6-month
     bill rights (`checkDrawerIssue`, `recourseAgainstPrior`), plus 731-day 2-year, 184-day
     6-month, and 89-day 3-month concrete witnesses.
5. **Administrative Penalty Law (2021) Art. 36 (`AdministrativePenaltyLimitation`)**:
   - Exact Gregorian 2-year / 5-year limitation evaluator with continuous-violation start shift
     (`occurrenceDay → endDay`), `otherLawProvides` fail-closed gate, and `.noRollover` default
     (respecting legal-rule relativity: Art. 36 has no statutory holiday rollover; Art. 85 only
     applies to 2/3/5/7 working-day procedural periods), proving exact alignment with
     `limitationVerdictContinuous` when spans equal `730`/`1825` and leap-year divergence
     (`2023-03-11 + 2y = 2025-03-11`, 731 days vs. 730 days).
6. **Civil Procedure Law (2023) Arts. 85, 212, 213, 215, 216 (`CivilRetrialWindow`)**:
   - Exact Gregorian calendar adapter feeding `TimePeriod.computePeriodEnd` (6-month retrial
     application window, 3-month court review window, and Art. 85(3) holiday rollover) directly
     into `CivilRetrialWindow.RetrialApplicationInput` and `RetrialReviewInput`, proving
     exact soundness and May 2024 holiday-rollover witnesses.
-/

namespace CnLaw.Semantics.StatutoryTimePeriodBridge

open CnLaw CnLaw.LawSource CnLaw.LegalModel
open CnLaw.TimePeriod
open CnLaw.Organization
open CnLaw.Semantics.CivilCommercial.GeneralProvisions.StatutoryTimePeriod
open CnLaw.Semantics.PrescriptionSuspensionWindow
open CnLaw.Semantics.CreditorRevocation
open CnLaw.Semantics.BillLimitationPeriods
open CnLaw.Semantics.AdministrativePenaltyLimitation
open CnLaw.Semantics.CivilRetrialWindow

/-! ## 1. Universal Gregorian Span Bounds vs. Fixed-Day Approximations -/

private theorem daysBeforeYear_add_two (y : Nat) (hy : 1 ≤ y) :
    daysBeforeYear (y + 2) = daysBeforeYear y + daysInYear y + daysInYear (y + 1) := by
  have h1 := daysBeforeYear_succ y hy
  have h2 := daysBeforeYear_succ (y + 1) (by omega)
  have heq : y + 1 + 1 = y + 2 := by omega
  rw [heq] at h2
  omega

private theorem daysBeforeYear_add_five (y : Nat) (hy : 1 ≤ y) :
    daysBeforeYear (y + 5) =
      daysBeforeYear y + daysInYear y + daysInYear (y + 1) +
      daysInYear (y + 2) + daysInYear (y + 3) + daysInYear (y + 4) := by
  have h1 := daysBeforeYear_succ y hy
  have h2 := daysBeforeYear_succ (y + 1) (by omega)
  have h3 := daysBeforeYear_succ (y + 2) (by omega)
  have h4 := daysBeforeYear_succ (y + 3) (by omega)
  have h5 := daysBeforeYear_succ (y + 4) (by omega)
  rw [show y + 1 + 1 = y + 2 by omega] at h2
  rw [show y + 2 + 1 = y + 3 by omega] at h3
  rw [show y + 3 + 1 = y + 4 by omega] at h4
  rw [show y + 4 + 1 = y + 5 by omega] at h5
  omega

private theorem leap_mod4_zero {y : Nat} (h : isLeapYear y = true) : y % 4 = 0 := by
  unfold isLeapYear at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  rcases h with ⟨h4, _⟩ | h400 <;> omega

private theorem not_both_leap_of_offset {y k : Nat} (hk : k % 4 ≠ 0) :
    isLeapYear y = false ∨ isLeapYear (y + k) = false := by
  cases h0 : isLeapYear y with
  | false => exact Or.inl rfl
  | true =>
    cases h1 : isLeapYear (y + k) with
    | false => exact Or.inr rfl
    | true =>
      have ha := leap_mod4_zero h0
      have hb := leap_mod4_zero h1
      omega

private theorem nat_min_eq_min (a b : Nat) : Nat.min a b = min a b := rfl

private theorem daysInYear_eq (y : Nat) :
    daysInYear y = 365 + if isLeapYear y then 1 else 0 := by
  unfold daysInYear
  cases isLeapYear y <;> rfl

private theorem five_consecutive_years_leap_sum_le_two (y : Nat) :
    (if isLeapYear y then 1 else 0) +
    (if isLeapYear (y + 1) then 1 else 0) +
    (if isLeapYear (y + 2) then 1 else 0) +
    (if isLeapYear (y + 3) then 1 else 0) +
    (if isLeapYear (y + 4) then 1 else 0) ≤ 2 := by
  have h01 := not_both_leap_of_offset (y := y) (k := 1) (by decide)
  have h02 := not_both_leap_of_offset (y := y) (k := 2) (by decide)
  have h03 := not_both_leap_of_offset (y := y) (k := 3) (by decide)
  have h12 := not_both_leap_of_offset (y := y + 1) (k := 1) (by decide)
  have h13 := not_both_leap_of_offset (y := y + 1) (k := 2) (by decide)
  have h14 := not_both_leap_of_offset (y := y + 1) (k := 3) (by decide)
  have h23 := not_both_leap_of_offset (y := y + 2) (k := 1) (by decide)
  have h24 := not_both_leap_of_offset (y := y + 2) (k := 2) (by decide)
  have h34 := not_both_leap_of_offset (y := y + 3) (k := 1) (by decide)
  rw [show y + 1 + 1 = y + 2 by omega] at h12
  rw [show y + 1 + 2 = y + 3 by omega] at h13
  rw [show y + 1 + 3 = y + 4 by omega] at h14
  rw [show y + 2 + 1 = y + 3 by omega] at h23
  rw [show y + 2 + 2 = y + 4 by omega] at h24
  rw [show y + 3 + 1 = y + 4 by omega] at h34
  cases h0 : isLeapYear y <;> cases h1 : isLeapYear (y + 1) <;>
  cases h2 : isLeapYear (y + 2) <;> cases h3 : isLeapYear (y + 3) <;>
  cases h4 : isLeapYear (y + 4) <;> simp_all

/-- Universal Gregorian calendar theorem: adding 6 calendar months (`addMonthsClamped? d 6`)
to **any** valid date `d` advances the ordinal day by between `181` and `184` days inclusive. -/
theorem addMonthsClamped_six_months_ordinal_bounds {d d' : Ymd}
    (h : d.addMonthsClamped? 6 = some d') :
    181 ≤ d'.toOrdinal - d.toOrdinal ∧ d'.toOrdinal - d.toOrdinal ≤ 184 := by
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
    · -- month 1 → month 7 (same year)
      have hq : ((d.year - 1) * 12 + (d.month - 1) + 6) / 12 + 1 = d.year := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 6) % 12 + 1 = 7 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min]
      simp only [hm, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · -- month 2 → month 8 (same year)
      have hq : ((d.year - 1) * 12 + (d.month - 1) + 6) / 12 + 1 = d.year := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 6) % 12 + 1 = 8 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min]
      simp only [hm, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases hL : isLeapYear d.year <;> simp only [hL, Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · -- month 3 → month 9 (same year, clamp 31→30)
      have hq : ((d.year - 1) * 12 + (d.month - 1) + 6) / 12 + 1 = d.year := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 6) % 12 + 1 = 9 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min]
      simp only [hm, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · -- month 4 → month 10 (same year)
      have hq : ((d.year - 1) * 12 + (d.month - 1) + 6) / 12 + 1 = d.year := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 6) % 12 + 1 = 10 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min]
      simp only [hm, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · -- month 5 → month 11 (same year, clamp 31→30)
      have hq : ((d.year - 1) * 12 + (d.month - 1) + 6) / 12 + 1 = d.year := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 6) % 12 + 1 = 11 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min]
      simp only [hm, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · -- month 6 → month 12 (same year)
      have hq : ((d.year - 1) * 12 + (d.month - 1) + 6) / 12 + 1 = d.year := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 6) % 12 + 1 = 12 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min]
      simp only [hm, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · -- month 7 → month 1 (next year)
      have hq : ((d.year - 1) * 12 + (d.month - 1) + 6) / 12 + 1 = d.year + 1 := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 6) % 12 + 1 = 1 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min]
      simp only [hm, hsucc, daysInYear, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · -- month 8 → month 2 (next year, clamp 29/30/31→28/29)
      have hq : ((d.year - 1) * 12 + (d.month - 1) + 6) / 12 + 1 = d.year + 1 := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 6) % 12 + 1 = 2 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min]
      simp only [hm, hsucc, daysInYear, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> cases isLeapYear (d.year + 1) <;>
        simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · -- month 9 → month 3 (next year)
      have hq : ((d.year - 1) * 12 + (d.month - 1) + 6) / 12 + 1 = d.year + 1 := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 6) % 12 + 1 = 3 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min]
      simp only [hm, hsucc, daysInYear, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> cases isLeapYear (d.year + 1) <;>
        simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · -- month 10 → month 4 (next year, clamp 31→30)
      have hq : ((d.year - 1) * 12 + (d.month - 1) + 6) / 12 + 1 = d.year + 1 := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 6) % 12 + 1 = 4 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min]
      simp only [hm, hsucc, daysInYear, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> cases isLeapYear (d.year + 1) <;>
        simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · -- month 11 → month 5 (next year)
      have hq : ((d.year - 1) * 12 + (d.month - 1) + 6) / 12 + 1 = d.year + 1 := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 6) % 12 + 1 = 5 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min]
      simp only [hm, hsucc, daysInYear, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> cases isLeapYear (d.year + 1) <;>
        simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · -- month 12 → month 6 (next year, clamp 31→30)
      have hq : ((d.year - 1) * 12 + (d.month - 1) + 6) / 12 + 1 = d.year + 1 := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 6) % 12 + 1 = 6 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min]
      simp only [hm, hsucc, daysInYear, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> cases isLeapYear (d.year + 1) <;>
        simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
  · simp [hv] at h

/-- **Universal impossibility of the 180-day approximation for six calendar months**:
for every valid Gregorian start date `d`, adding 6 calendar months (`addMonthsClamped? d 6`)
lands **strictly after** `d.toOrdinal + 180` (never equal to `180` days). -/
theorem six_calendar_months_never_180_days {d d' : Ymd}
    (h : d.addMonthsClamped? 6 = some d') :
    d.toOrdinal + 180 < d'.toOrdinal ∧ d'.toOrdinal ≠ d.toOrdinal + 180 := by
  have hb := addMonthsClamped_six_months_ordinal_bounds h
  omega

/-- Universal Gregorian calendar theorem: adding 3 calendar months (`addMonthsClamped? d 3`)
to any valid date `d` advances the ordinal day by between `89` and `92` days inclusive
(meaning a fixed `90`-day approximation can both over-shoot and under-shoot). -/
theorem addMonthsClamped_three_months_ordinal_bounds {d d' : Ymd}
    (h : d.addMonthsClamped? 3 = some d') :
    89 ≤ d'.toOrdinal - d.toOrdinal ∧ d'.toOrdinal - d.toOrdinal ≤ 92 := by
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
    · have hq : ((d.year - 1) * 12 + (d.month - 1) + 3) / 12 + 1 = d.year := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 3) % 12 + 1 = 4 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min]
      simp only [hm, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · have hq : ((d.year - 1) * 12 + (d.month - 1) + 3) / 12 + 1 = d.year := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 3) % 12 + 1 = 5 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min]
      simp only [hm, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases hL : isLeapYear d.year <;> simp only [hL, Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · have hq : ((d.year - 1) * 12 + (d.month - 1) + 3) / 12 + 1 = d.year := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 3) % 12 + 1 = 6 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min]
      simp only [hm, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · have hq : ((d.year - 1) * 12 + (d.month - 1) + 3) / 12 + 1 = d.year := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 3) % 12 + 1 = 7 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min]
      simp only [hm, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · have hq : ((d.year - 1) * 12 + (d.month - 1) + 3) / 12 + 1 = d.year := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 3) % 12 + 1 = 8 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min]
      simp only [hm, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · have hq : ((d.year - 1) * 12 + (d.month - 1) + 3) / 12 + 1 = d.year := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 3) % 12 + 1 = 9 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min]
      simp only [hm, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · have hq : ((d.year - 1) * 12 + (d.month - 1) + 3) / 12 + 1 = d.year := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 3) % 12 + 1 = 10 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min]
      simp only [hm, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · have hq : ((d.year - 1) * 12 + (d.month - 1) + 3) / 12 + 1 = d.year := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 3) % 12 + 1 = 11 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min]
      simp only [hm, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · have hq : ((d.year - 1) * 12 + (d.month - 1) + 3) / 12 + 1 = d.year := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 3) % 12 + 1 = 12 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min]
      simp only [hm, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · have hq : ((d.year - 1) * 12 + (d.month - 1) + 3) / 12 + 1 = d.year + 1 := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 3) % 12 + 1 = 1 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min]
      simp only [hm, hsucc, daysInYear, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · have hq : ((d.year - 1) * 12 + (d.month - 1) + 3) / 12 + 1 = d.year + 1 := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 3) % 12 + 1 = 2 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min]
      simp only [hm, hsucc, daysInYear, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> cases isLeapYear (d.year + 1) <;>
        simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · have hq : ((d.year - 1) * 12 + (d.month - 1) + 3) / 12 + 1 = d.year + 1 := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 3) % 12 + 1 = 3 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min]
      simp only [hm, hsucc, daysInYear, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> cases isLeapYear (d.year + 1) <;>
        simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
  · simp [hv] at h

/-- Universal Gregorian calendar theorem: adding 1 calendar year (`addYearsClamped? d 1`)
to any valid date `d` advances the ordinal day by `365` or `366` days. -/
theorem addYearsClamped_one_year_ordinal_bounds {d d' : Ymd}
    (h : d.addYearsClamped? 1 = some d') :
    365 ≤ d'.toOrdinal - d.toOrdinal ∧ d'.toOrdinal - d.toOrdinal ≤ 366 := by
  unfold Ymd.addYearsClamped? at h
  by_cases hv : d.valid = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h
    have hv' := hv
    unfold Ymd.valid at hv'
    simp only [decide_eq_true_eq] at hv'
    rcases hv' with ⟨hy, hm1, hm12, hd1, hdm⟩
    have hsucc := daysBeforeYear_succ d.year hy
    have h01 := not_both_leap_of_offset (y := d.year) (k := 1) (by decide)
    have hcases :
        d.month = 1 ∨ d.month = 2 ∨ d.month = 3 ∨ d.month = 4 ∨
        d.month = 5 ∨ d.month = 6 ∨ d.month = 7 ∨ d.month = 8 ∨
        d.month = 9 ∨ d.month = 10 ∨ d.month = 11 ∨ d.month = 12 := by omega
    rcases hcases with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm <;>
    · simp only [Ymd.toOrdinal, hm, hsucc, daysInYear_eq, daysInMonth, daysBeforeMonth, nat_min_eq_min] at hdm ⊢
      cases hL0 : isLeapYear d.year <;> cases hL1 : isLeapYear (d.year + 1) <;> simp_all <;> omega
  · simp [hv] at h

/-- Universal Gregorian calendar theorem: adding 2 calendar years (`addYearsClamped? d 2`)
to any valid date `d` advances the ordinal day by `730` or `731` days. -/
theorem addYearsClamped_two_years_ordinal_bounds {d d' : Ymd}
    (h : d.addYearsClamped? 2 = some d') :
    730 ≤ d'.toOrdinal - d.toOrdinal ∧ d'.toOrdinal - d.toOrdinal ≤ 731 := by
  unfold Ymd.addYearsClamped? at h
  by_cases hv : d.valid = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h
    have hv' := hv
    unfold Ymd.valid at hv'
    simp only [decide_eq_true_eq] at hv'
    rcases hv' with ⟨hy, hm1, hm12, hd1, hdm⟩
    have h2 := daysBeforeYear_add_two d.year hy
    have h01 := not_both_leap_of_offset (y := d.year) (k := 1) (by decide)
    have h02 := not_both_leap_of_offset (y := d.year) (k := 2) (by decide)
    have h12 := not_both_leap_of_offset (y := d.year + 1) (k := 1) (by decide)
    rw [show d.year + 1 + 1 = d.year + 2 by omega] at h12
    have hcases :
        d.month = 1 ∨ d.month = 2 ∨ d.month = 3 ∨ d.month = 4 ∨
        d.month = 5 ∨ d.month = 6 ∨ d.month = 7 ∨ d.month = 8 ∨
        d.month = 9 ∨ d.month = 10 ∨ d.month = 11 ∨ d.month = 12 := by omega
    rcases hcases with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm <;>
    · simp only [Ymd.toOrdinal, hm, h2, daysInYear_eq, daysInMonth, daysBeforeMonth, nat_min_eq_min] at hdm ⊢
      cases hL0 : isLeapYear d.year <;> cases hL1 : isLeapYear (d.year + 1) <;>
      cases hL2 : isLeapYear (d.year + 2) <;> simp_all <;> omega
  · simp [hv] at h

/-- Universal Gregorian calendar theorem: adding 5 calendar years (`addYearsClamped? d 5`)
to any valid date `d` advances the ordinal day by between `1825` and `1827` days inclusive. -/
theorem addYearsClamped_five_years_ordinal_bounds {d d' : Ymd}
    (h : d.addYearsClamped? 5 = some d') :
    1825 ≤ d'.toOrdinal - d.toOrdinal ∧ d'.toOrdinal - d.toOrdinal ≤ 1827 := by
  unfold Ymd.addYearsClamped? at h
  by_cases hv : d.valid = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h
    have hv' := hv
    unfold Ymd.valid at hv'
    simp only [decide_eq_true_eq] at hv'
    rcases hv' with ⟨hy, hm1, hm12, hd1, hdm⟩
    have h5 := daysBeforeYear_add_five d.year hy
    have hsum := five_consecutive_years_leap_sum_le_two d.year
    have hle5 : (if isLeapYear (d.year + 1) then 1 else 0) +
        (if isLeapYear (d.year + 2) then 1 else 0) +
        (if isLeapYear (d.year + 3) then 1 else 0) +
        (if isLeapYear (d.year + 4) then 1 else 0) +
        (if isLeapYear (d.year + 5) then 1 else 0) ≤ 2 := by
      have h5' := five_consecutive_years_leap_sum_le_two (d.year + 1)
      rw [show d.year + 1 + 1 = d.year + 2 by omega,
          show d.year + 1 + 2 = d.year + 3 by omega,
          show d.year + 1 + 3 = d.year + 4 by omega,
          show d.year + 1 + 4 = d.year + 5 by omega] at h5'
      exact h5'
    have hcases :
        d.month = 1 ∨ d.month = 2 ∨ d.month = 3 ∨ d.month = 4 ∨
        d.month = 5 ∨ d.month = 6 ∨ d.month = 7 ∨ d.month = 8 ∨
        d.month = 9 ∨ d.month = 10 ∨ d.month = 11 ∨ d.month = 12 := by omega
    rcases hcases with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm <;>
    · simp only [Ymd.toOrdinal, hm, h5, daysInYear_eq, daysInMonth, daysBeforeMonth, nat_min_eq_min] at hdm ⊢
      cases hL0 : isLeapYear d.year <;> cases hL5 : isLeapYear (d.year + 5) <;> simp_all <;> omega
  · simp [hv] at h

/-- Universal corollary: for every valid date `d`, `computePeriodEnd d (.months 6) .excludeStartDay`
(under either `.noRollover` or `.rolloverToNextWorkday`) lands strictly after `d.toOrdinal + 180`. -/
theorem computePeriodEnd_six_months_strictly_exceeds_180
    {start endDay : Ymd} {policy : HolidayPolicy} {sched : DaySchedule}
    (h : computePeriodEnd start (.months 6) .excludeStartDay policy sched = .determined endDay) :
    start.toOrdinal + 180 < endDay.toOrdinal := by
  unfold computePeriodEnd at h
  cases hraw : computeRawPeriodEnd start (.months 6) .excludeStartDay sched with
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
        have hgt := (six_calendar_months_never_180_days hadd).1
        cases policy with
        | noRollover =>
          simp only [TimeOutcome.determined.injEq] at h
          subst h
          exact hgt
        | rolloverToNextWorkday =>
          have hge := (adjustForHoliday_sound h).2.2.2.1
          omega
    · simp [hv] at hraw

/-! ## 2. Civil Code Art. 194 Exact Calendar Suspension + Open-List Residual Bridge (#1641) -/

/-- Exact Gregorian input for PRC Civil Code Art. 194 (2020-05-28, eff. 2021-01-01):
combines exact `Ymd` calendar dates and fail-closed `DaySchedule` (from `CnLaw.Kernel.TimePeriod`)
with explicit separation between Art. 194(1) items (1)–(4) (`listedObstacle`) and the item (5)
residual clause `其他导致权利人不能行使请求权的障碍` (`otherResidual`, via `assessArt194Obstacle`).
When `causeCleared = none`, the obstacle is still ongoing (pending). -/
@[legal_model] structure Art194ExactInput where
  periodStart : Ymd
  rawUnadjustedExpiry : Ymd
  originalEffectiveExpiry : Ymd
  obstacleStart : Ymd
  causeCleared : Option Ymd
  listedObstacle : FactStatus
  otherResidual : Option FactStatus
  holidayPolicy : HolidayPolicy := .rolloverToNextWorkday
  deriving DecidableEq, Repr

/-- Exact Art. 194 suspension outcome preserving both pending obstacles and unassessed
item-(5) open-enumeration residuals without silent default negation. -/
@[legal_model] inductive Art194ExactOutcome where
  /-- Either obstacle ground is refuted, or obstacle occurred strictly before the final 6 months. -/
  | normal (expiry : Ymd)
  /-- Obstacle occurred within the final 6 calendar months and ground is confirmed, but cause not yet cleared. -/
  | pending
  /-- Obstacle occurred within the final 6 calendar months, ground confirmed, cause cleared on `c`;
      expiry extended to `max originalEffectiveExpiry (c + 6 calendar months, holiday-adjusted)`. -/
  | extended (expiry : Ymd)
  /-- Obstacle falls inside the final 6 calendar months, but Art. 194(1) items (1)–(4) and
      item (5) residual together evaluate to `.undetermined` (awaiting external adjudication). -/
  | undeterminedObstacle
  deriving DecidableEq, Repr

/-- Exact Gregorian evaluator for Civil Code Art. 194(1)–(2):
- Uses `TimePeriod.suspensionTailStart? rawUnadjustedExpiry 6` for the exact 6-calendar-month
  final window (unadjusted expiry prevents holiday rollover from shrinking the window);
- Separates enumerated items (1)–(4) from the item (5) explicit residual via
  `PrescriptionSuspensionWindow.assessArt194Obstacle`;
- Computes post-clearing 6-calendar-month grace expiry via `TimePeriod.computePeriodEnd`
  (`.months 6`, `.excludeStartDay`, `holidayPolicy`, `sched`), failing closed on invalid dates
  or missing holiday schedule data. -/
@[legal_model] def evaluateArt194Exact (sched : DaySchedule) (inp : Art194ExactInput) :
    TimeOutcome Art194ExactOutcome :=
  if !inp.periodStart.valid || !inp.rawUnadjustedExpiry.valid ||
     !inp.originalEffectiveExpiry.valid || !inp.obstacleStart.valid then
    .unknown .invalidDate
  else if inp.rawUnadjustedExpiry.lt inp.periodStart ||
          inp.originalEffectiveExpiry.lt inp.rawUnadjustedExpiry ||
          inp.obstacleStart.lt inp.periodStart ||
          inp.originalEffectiveExpiry.lt inp.obstacleStart then
    .unknown .chronologyViolation
  else
    match suspensionTailStart? inp.rawUnadjustedExpiry 6 with
    | none => .unknown .invalidDate
    | some tailStart =>
      match inp.causeCleared with
      | some c =>
        if !c.valid then .unknown .invalidDate
        else if c.lt inp.obstacleStart then .unknown .chronologyViolation
        else if c.lt tailStart then
          .determined (.normal inp.originalEffectiveExpiry)
        else
          match assessArt194Obstacle inp.listedObstacle inp.otherResidual with
          | .negated => .determined (.normal inp.originalEffectiveExpiry)
          | .undetermined => .determined .undeterminedObstacle
          | .established =>
            match computePeriodEnd c (.months 6) .excludeStartDay inp.holidayPolicy sched with
            | .unknown r => .unknown r
            | .determined graceEnd =>
              .determined (.extended (maxYmd inp.originalEffectiveExpiry graceEnd))
      | none =>
        -- Ongoing obstacle: check whether obstacle start is already inside the final 6 months
        -- (or if it persists through `originalEffectiveExpiry`, which is always ≥ `tailStart`).
        if inp.originalEffectiveExpiry.lt tailStart then
          .determined (.normal inp.originalEffectiveExpiry)
        else
          match assessArt194Obstacle inp.listedObstacle inp.otherResidual with
          | .negated => .determined (.normal inp.originalEffectiveExpiry)
          | .undetermined => .determined .undeterminedObstacle
          | .established => .determined .pending

/-- Universal theorem (#1641): whenever Art. 194(2) exact Gregorian suspension extends expiry
after clearing date `c`, the resulting expiry strictly exceeds the legacy 180-day approximation
`c.toOrdinal + PrescriptionSuspensionWindow.sixMonthsDays` (by 1–4 calendar days before any
holiday rollover). -/
theorem art194_exact_grace_strictly_exceeds_180_days
    {sched : DaySchedule} {inp : Art194ExactInput} {c eff : Ymd}
    (hc : inp.causeCleared = some c)
    (heval : evaluateArt194Exact sched inp = .determined (.extended eff)) :
    c.toOrdinal + PrescriptionSuspensionWindow.sixMonthsDays < eff.toOrdinal := by
  unfold evaluateArt194Exact at heval
  split at heval
  · cases heval
  · split at heval
    · cases heval
    · cases htail : suspensionTailStart? inp.rawUnadjustedExpiry 6 with
      | none => simp [htail] at heval
      | some tailStart =>
        simp only [htail, hc] at heval
        split at heval
        · cases heval
        · split at heval
          · cases heval
          · split at heval
            · cases heval
            · cases hobs : assessArt194Obstacle inp.listedObstacle inp.otherResidual with
              | negated => simp [hobs] at heval
              | undetermined => simp [hobs] at heval
              | established =>
                simp only [hobs] at heval
                cases hcomp : computePeriodEnd c (.months 6) .excludeStartDay inp.holidayPolicy sched with
                | unknown _ => simp [hcomp] at heval
                | determined graceEnd =>
                  simp only [hcomp, TimeOutcome.determined.injEq, Art194ExactOutcome.extended.injEq] at heval
                  subst heval
                  have hgt := computePeriodEnd_six_months_strictly_exceeds_180 hcomp
                  have hgraceValid : graceEnd.valid = true := computePeriodEnd_valid hcomp
                  have hOrigValid : inp.originalEffectiveExpiry.valid = true := by
                    cases h1 : inp.periodStart.valid <;> cases h2 : inp.rawUnadjustedExpiry.valid <;>
                    cases h3 : inp.originalEffectiveExpiry.valid <;> cases h4 : inp.obstacleStart.valid <;>
                    simp_all
                  have hle : graceEnd.toOrdinal ≤ (maxYmd inp.originalEffectiveExpiry graceEnd).toOrdinal := by
                    unfold maxYmd
                    by_cases hle' : inp.originalEffectiveExpiry.le graceEnd = true
                    · simp [hle']
                    · simp only [hle', Bool.false_eq_true, ↓reduceIte]
                      have hlt : graceEnd.lt inp.originalEffectiveExpiry = true := by
                        unfold Ymd.le at hle'
                        have hneq : inp.originalEffectiveExpiry ≠ graceEnd := by
                          intro heq; subst heq; simp [Ymd.lt] at hle'
                        have hnotlt : inp.originalEffectiveExpiry.lt graceEnd = false := by
                          cases h1 : inp.originalEffectiveExpiry.lt graceEnd
                          · rfl
                          · simp [h1] at hle'
                        unfold Ymd.lt at hnotlt ⊢
                        simp only [decide_eq_false_iff_not, decide_eq_true_eq] at hnotlt ⊢
                        have hne_fields : inp.originalEffectiveExpiry.year ≠ graceEnd.year ∨
                            inp.originalEffectiveExpiry.month ≠ graceEnd.month ∨
                            inp.originalEffectiveExpiry.day ≠ graceEnd.day := by
                          rcases heq1 : inp.originalEffectiveExpiry with ⟨y1, m1, d1⟩
                          rcases heq2 : graceEnd with ⟨y2, m2, d2⟩
                          by_cases hy : y1 = y2
                          · by_cases hm : m1 = m2
                            · by_cases hd : d1 = d2
                              · exfalso
                                apply hneq
                                rw [heq1, heq2, hy, hm, hd]
                              · exact Or.inr (Or.inr hd)
                            · exact Or.inr (Or.inl hm)
                          · exact Or.inl hy
                        omega
                      exact Nat.le_of_lt ((toOrdinal_lt_iff hgraceValid hOrigValid).mpr hlt)
                  unfold PrescriptionSuspensionWindow.sixMonthsDays
                  omega

/-- Universal theorem (#1641 open-enumeration safeguard): when listed obstacles (items 1–4) are
negated and item (5) residual is `none` (unassessed), exact Art. 194 evaluation inside the final
6 months returns `.undeterminedObstacle` rather than silently defaulting to `.normal`. -/
theorem art194_exact_unassessed_residual_stays_undetermined
    (sched : DaySchedule) (inp : Art194ExactInput) (tailStart : Ymd)
    (hvalid : inp.periodStart.valid = true ∧ inp.rawUnadjustedExpiry.valid = true ∧
              inp.originalEffectiveExpiry.valid = true ∧ inp.obstacleStart.valid = true)
    (hchron : inp.rawUnadjustedExpiry.lt inp.periodStart = false ∧
              inp.originalEffectiveExpiry.lt inp.rawUnadjustedExpiry = false ∧
              inp.obstacleStart.lt inp.periodStart = false ∧
              inp.originalEffectiveExpiry.lt inp.obstacleStart = false)
    (htail : suspensionTailStart? inp.rawUnadjustedExpiry 6 = some tailStart)
    (hlisted : inp.listedObstacle = .negated)
    (hother : inp.otherResidual = none)
    (hinWindow : match inp.causeCleared with
      | some c => c.valid = true ∧ c.lt inp.obstacleStart = false ∧ c.lt tailStart = false
      | none => inp.originalEffectiveExpiry.lt tailStart = false) :
    evaluateArt194Exact sched inp = .determined .undeterminedObstacle := by
  unfold evaluateArt194Exact
  rcases hvalid with ⟨hv1, hv2, hv3, hv4⟩
  rcases hchron with ⟨hc0, hc0', hc1, hc2⟩
  simp only [hv1, hv2, hv3, hv4, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    hc0, hc0', hc1, hc2, htail]
  cases hc : inp.causeCleared with
  | none =>
    simp only [hc] at hinWindow
    simp [hinWindow, hlisted, hother, assessArt194Obstacle,
      ComparisonConditions.Residual.assess, FactStatus.or]
  | some c =>
    simp only [hc] at hinWindow
    rcases hinWindow with ⟨hcv, hco, hct⟩
    simp [hcv, hco, hct, hlisted, hother, assessArt194Obstacle,
      ComparisonConditions.Residual.assess, FactStatus.or]

/-! ## 3. Civil Code Art. 541 Creditor Revocation Dual Exclusion Period Bridge -/

/-- Exact Gregorian input for PRC Civil Code Art. 541 (2020-05-28, eff. 2021-01-01):
1-year relative period from `knownDay` capped by 5-year absolute period from `actDay`
(both exclusion periods under Art. 199, immune to suspension and interruption).
Input convention: `knownDay = none` denotes a missing/unestablished knowledge date (insufficient
evidence on when the creditor knew or should have known of the revocation ground); if the creditor
first learns of the act on `exerciseDay`, pass `knownDay := some exerciseDay`. -/
@[legal_model] structure CreditorRevocationExactInput where
  actDay : Option Ymd
  knownDay : Option Ymd
  exerciseDay : Option Ymd
  holidayPolicy : HolidayPolicy := .rolloverToNextWorkday
  deriving DecidableEq, Repr

/-- Exact Gregorian evaluator for Civil Code Art. 541 using `TimePeriod.computePeriodEnd`.
Short-circuits to `.extinguished` once `exerciseDay` exceeds the 5-year absolute cap
(after verifying date validity and chronology) so a missing 1-year holiday schedule cannot
obscure an already-extinguished 5-year ceiling. When `knownDay = none` (unestablished knowledge
date) and `exerciseDay` falls within the 5-year cap, the 1-year relative exclusion period cannot
be verified, so evaluation fails closed to `.determined .undetermined` rather than `.timely`. -/
@[legal_model] def evaluateCreditorRevocationExact (sched : DaySchedule) (inp : CreditorRevocationExactInput) :
    TimeOutcome RevocationPeriodStatus :=
  match inp.exerciseDay with
  | none => .determined .unexercised
  | some e =>
    if !e.valid then .unknown .invalidDate
    else
      match inp.actDay with
      | none => .determined .undetermined
      | some a =>
        if !a.valid then .unknown .invalidDate
        else if e.lt a then .determined .undetermined
        else
          match computePeriodEnd a (.years 5) .excludeStartDay inp.holidayPolicy sched with
          | .unknown r => .unknown r
          | .determined fiveYrEnd =>
            match inp.knownDay with
            | none =>
              .determined (if e.le fiveYrEnd then .undetermined else .extinguished)
            | some k =>
              if !k.valid then .unknown .invalidDate
              else if k.lt a || e.lt k then .determined .undetermined
              else if !e.le fiveYrEnd then .determined .extinguished
              else
                match computePeriodEnd k (.years 1) .excludeStartDay inp.holidayPolicy sched with
                | .unknown r => .unknown r
                | .determined oneYrEnd =>
                  let effEnd := minYmd oneYrEnd fiveYrEnd
                  .determined (if e.le effEnd then .timely else .extinguished)

/-- Universal theorem: under Civil Code Art. 541, once `exerciseDay` exceeds the exact
5-year Gregorian cap from `actDay`, creditor revocation is extinguished for **every**
`knownDay : Option Ymd` (both `none` and any valid chronologically consistent `some k`). -/
theorem art541_exact_five_year_cap_extinguishes
    {sched : DaySchedule} {a e fiveYrEnd : Ymd} {known : Option Ymd} {policy : HolidayPolicy}
    (ha : a.valid = true) (he : e.valid = true)
    (hchron : e.lt a = false)
    (hknown : ∀ k, known = some k → k.valid = true ∧ k.lt a = false ∧ e.lt k = false)
    (hfive : computePeriodEnd a (.years 5) .excludeStartDay policy sched = .determined fiveYrEnd)
    (hlater : fiveYrEnd.lt e = true) :
    evaluateCreditorRevocationExact sched ⟨some a, known, some e, policy⟩ =
      .determined .extinguished := by
  have hfiveValid : fiveYrEnd.valid = true := computePeriodEnd_valid hfive
  have hnotle : e.le fiveYrEnd = false := by
    have hord : fiveYrEnd.toOrdinal < e.toOrdinal := (toOrdinal_lt_iff hfiveValid he).mpr hlater
    unfold Ymd.le
    have hne : (e == fiveYrEnd) = false := by
      apply beq_false_of_ne
      intro heq; subst heq; omega
    have hltf : e.lt fiveYrEnd = false := by
      cases h : e.lt fiveYrEnd
      · rfl
      · have := (toOrdinal_lt_iff he hfiveValid).mpr h; omega
    simp [hne, hltf]
  unfold evaluateCreditorRevocationExact
  cases known with
  | none =>
    simp [ha, he, hchron, hfive, hnotle]
  | some k =>
    rcases hknown k rfl with ⟨hk, hka, hek⟩
    simp [ha, he, hchron, hfive, hk, hka, hek, hnotle]

/-- Universal theorem: under Civil Code Art. 541, when `exerciseDay` falls within the exact
5-year Gregorian cap from `actDay` (`e.le fiveYrEnd = true`) but `knownDay = none` (missing or
unestablished knowledge date), the 1-year relative exclusion period cannot be verified, so
`evaluateCreditorRevocationExact` fails closed to `.determined .undetermined` (never `.timely`). -/
theorem art541_exact_missing_known_day_within_five_years_undetermined
    {sched : DaySchedule} {a e fiveYrEnd : Ymd} {policy : HolidayPolicy}
    (ha : a.valid = true) (he : e.valid = true)
    (hchron : e.lt a = false)
    (hfive : computePeriodEnd a (.years 5) .excludeStartDay policy sched = .determined fiveYrEnd)
    (hwithin : e.le fiveYrEnd = true) :
    evaluateCreditorRevocationExact sched ⟨some a, none, some e, policy⟩ =
      .determined .undetermined := by
  unfold evaluateCreditorRevocationExact
  simp [ha, he, hchron, hfive, hwithin]

/-! ## 4. Negotiable Instruments Law (2004) Art. 17 Exact Calendar Bridge -/

/-- Exact `PeriodSpec` corresponding to each of the five PRC Negotiable Instruments Law
(2004) Art. 17 bill-right limitation categories. -/
@[legal_model] def billRightPeriodSpec : BillRightCategory → PeriodSpec
  | .drawerOrAcceptorMaturity => .years 2
  | .sightDraftOrNoteIssue    => .years 2
  | .checkDrawerIssue         => .months 6
  | .recourseAgainstPrior     => .months 6
  | .reRecourseAgainstPrior   => .months 3

/-- Exact Gregorian input for Negotiable Instruments Law Art. 17. -/
@[legal_model] structure BillLimitationExactInput where
  category : BillRightCategory
  startDay : Option Ymd
  exerciseDay : Option Ymd
  holidayPolicy : HolidayPolicy := .rolloverToNextWorkday
  deriving DecidableEq, Repr

/-- Exact Gregorian evaluator for Negotiable Instruments Law Art. 17:
preserves start-day exclusion (`d ≤ startDay ↦ .notYetStarted`), exact Gregorian period end
with holiday rollover, and fail-closed `Option` for missing dates. -/
@[legal_model] def evalBillLimitationExact (sched : DaySchedule) (inp : BillLimitationExactInput) :
    TimeOutcome (Option BillLimitationStatus) :=
  match inp.startDay, inp.exerciseDay with
  | some s, some d =>
    if !s.valid || !d.valid then .unknown .invalidDate
    else
      match computePeriodEnd s (billRightPeriodSpec inp.category) .excludeStartDay
          inp.holidayPolicy sched with
      | .unknown r => .unknown r
      | .determined expiry =>
        if d.le s then .determined (some .notYetStarted)
        else if d.le expiry then .determined (some .activeWithinPeriod)
        else .determined (some .extinguishedByLimitation)
  | _, _ => .determined none

/-- Universal theorem: for both 6-month bill-right categories under Negotiable Instruments Law
Art. 17 items (2)–(3) (`checkDrawerIssue` and `recourseAgainstPrior`), the exact Gregorian expiry
strictly exceeds the legacy `limitationDaysApprox` (`180` days) for every valid start date. -/
theorem bill_six_month_exact_strictly_exceeds_approx
    {cat : BillRightCategory} {s expiry : Ymd} {policy : HolidayPolicy} {sched : DaySchedule}
    (hcat : cat = .checkDrawerIssue ∨ cat = .recourseAgainstPrior)
    (h : computePeriodEnd s (billRightPeriodSpec cat) .excludeStartDay policy sched = .determined expiry) :
    s.toOrdinal + limitationDaysApprox cat < expiry.toOrdinal := by
  rcases hcat with rfl | rfl <;>
  · simp only [billRightPeriodSpec, limitationDaysApprox] at h ⊢
    exact computePeriodEnd_six_months_strictly_exceeds_180 h

/-! ## 5. Administrative Penalty Law (2021) Art. 36 Exact Calendar Bridge -/

/-- Exact Gregorian period specification for PRC Administrative Penalty Law (2021) Art. 36(1):
2 years ordinarily, extended to 5 years when involving citizen life/health/financial security
and causing harmful consequences. -/
@[legal_model] def adminPenaltyPeriodSpec (involvesLifeHealthFinanceSafety hasHarmfulConsequence : Bool) :
    PeriodSpec :=
  if involvesLifeHealthFinanceSafety && hasHarmfulConsequence then .years 5 else .years 2

/-- Exact Gregorian evaluator for PRC Administrative Penalty Law (2021) Art. 36(1)–(2):
- `otherLawProvides = true` returns `.determined none` (deferring to special statute);
- Continuous/continuing violations (`endDay` ≥ `occurrenceDay`) shift the start anchor to `endDay`;
- Start-day exclusion (`discoveryDay ≤ occurrenceDay ↦ none`), exact 2-year / 5-year Gregorian end;
- Defaults to `holidayPolicy := .noRollover` because PRC Administrative Penalty Law Art. 36
  contains no statutory holiday-rollover extension for the 2-year/5-year limitation period
  (Art. 85's working-day rule applies only to 2/3/5/7-day procedural deadlines); silently applying
  civil holiday rollover here would expand state punitive power to the detriment of respondents. -/
@[legal_model] def evalAdminPenaltyLimitationExact
    (sched : DaySchedule)
    (otherLawProvides involvesLifeHealthFinanceSafety hasHarmfulConsequence : Bool)
    (occurrenceDay endDay discoveryDay : Ymd)
    (holidayPolicy : HolidayPolicy := .noRollover) :
    TimeOutcome (Option Bool) :=
  if otherLawProvides then .determined none
  else if !occurrenceDay.valid || !endDay.valid || !discoveryDay.valid then .unknown .invalidDate
  else if endDay.lt occurrenceDay then .determined none
  else if discoveryDay.le occurrenceDay then .determined none
  else
    let spec := adminPenaltyPeriodSpec involvesLifeHealthFinanceSafety hasHarmfulConsequence
    match computePeriodEnd endDay spec .excludeStartDay holidayPolicy sched with
    | .unknown r => .unknown r
    | .determined expiry => .determined (some (discoveryDay.le expiry))

/-- Universal calibration theorem: whenever the exact Gregorian expiry span equals the legacy
fixed-day span (`730` for 2 years or `1825` for 5 years), `evalAdminPenaltyLimitationExact`
agrees identically with `AdministrativePenaltyLimitation.limitationVerdictContinuous`. -/
theorem admin_penalty_exact_agrees_when_span_matches
    {sched : DaySchedule} {other safe harm : Bool}
    {occ fin disc expiry : Ymd} {policy : HolidayPolicy}
    (hocc : occ.valid = true) (hfin : fin.valid = true) (hdisc : disc.valid = true)
    (hcomp : computePeriodEnd fin (adminPenaltyPeriodSpec safe harm) .excludeStartDay policy sched =
      .determined expiry)
    (hspan : expiry.toOrdinal = fin.toOrdinal + (if safe && harm then 1825 else 730)) :
    evalAdminPenaltyLimitationExact sched other safe harm occ fin disc policy =
      .determined (limitationVerdictContinuous other safe harm occ.toOrdinal fin.toOrdinal disc.toOrdinal) := by
  have hexpValid : expiry.valid = true := computePeriodEnd_valid hcomp
  unfold evalAdminPenaltyLimitationExact limitationVerdictContinuous
  by_cases hoth : other = true
  · simp [hoth]
  · simp only [hoth, Bool.false_eq_true, ↓reduceIte, hocc, hfin, hdisc, Bool.not_true, Bool.or_self]
    by_cases hfo : fin.lt occ = true
    · have hord : fin.toOrdinal < occ.toOrdinal := (toOrdinal_lt_iff hfin hocc).mpr hfo
      simp [hfo, hord]
    · have hfo_f : fin.lt occ = false := by cases h : fin.lt occ <;> simp_all
      have hord_ge : ¬(fin.toOrdinal < occ.toOrdinal) := fun hc =>
        hfo ((toOrdinal_lt_iff hfin hocc).mp hc)
      simp only [hfo_f, Bool.false_eq_true, ↓reduceIte, hord_ge]
      have hle_occ : disc.le occ = true ↔ disc.toOrdinal ≤ occ.toOrdinal := by
        unfold Ymd.le
        constructor
        · intro hle
          simp only [Bool.or_eq_true, beq_iff_eq] at hle
          rcases hle with rfl | hlt
          · exact Nat.le_refl _
          · exact Nat.le_of_lt ((toOrdinal_lt_iff hdisc hocc).mpr hlt)
        · intro hord
          by_cases heq : disc.toOrdinal = occ.toOrdinal
          · have h1 := toOrdinal_inj hdisc hocc heq
            simp [h1]
          · have hlt : disc.lt occ = true := (toOrdinal_lt_iff hdisc hocc).mp (by omega)
            simp [hlt]
      have hle_exp : disc.le expiry = true ↔ disc.toOrdinal ≤ expiry.toOrdinal := by
        unfold Ymd.le
        constructor
        · intro hle
          simp only [Bool.or_eq_true, beq_iff_eq] at hle
          rcases hle with rfl | hlt
          · exact Nat.le_refl _
          · exact Nat.le_of_lt ((toOrdinal_lt_iff hdisc hexpValid).mpr hlt)
        · intro hord
          by_cases heq : disc.toOrdinal = expiry.toOrdinal
          · have h1 := toOrdinal_inj hdisc hexpValid heq
            simp [h1]
          · have hlt : disc.lt expiry = true := (toOrdinal_lt_iff hdisc hexpValid).mp (by omega)
            simp [hlt]
      by_cases hdo : disc.le occ = true
      · have hdo' : disc.toOrdinal ≤ occ.toOrdinal := hle_occ.mp hdo
        simp [hdo, hdo']
      · have hdo_f : disc.le occ = false := by cases h : disc.le occ <;> simp_all
        have hdo' : ¬(disc.toOrdinal ≤ occ.toOrdinal) := fun hc => hdo (hle_occ.mpr hc)
        simp only [hdo_f, Bool.false_eq_true, ↓reduceIte, hdo', hcomp]
        by_cases hde : disc.le expiry = true
        · have hde' : disc.toOrdinal ≤ fin.toOrdinal + (if safe && harm then 1825 else 730) := by
            rw [← hspan]; exact hle_exp.mp hde
          simp only [hde]
          cases safe <;> cases harm <;> simp_all
        · have hde_f : disc.le expiry = false := by cases h : disc.le expiry <;> simp_all
          have hde' : ¬(disc.toOrdinal ≤ fin.toOrdinal + (if safe && harm then 1825 else 730)) := by
            rw [← hspan]; exact fun hc => hde (hle_exp.mpr hc)
          simp only [hde_f]
          cases safe <;> cases harm <;> simp_all

/-! ## 6. Civil Procedure Law (2023) Arts. 85, 212, 213, 215, 216 Retrial Adapter -/

@[legal_auxiliary "Optional Ymd validity check shared by Civil Procedure Law retrial adapters."]
private def optYmdValid : Option Ymd → Bool
  | none => true
  | some d => d.valid

/-- Populate `CivilRetrialWindow.RetrialApplicationInput` directly from the exact Gregorian
6-month deadline and Art. 85(3) statutory holiday rollover computed by `CnLaw.Kernel.TimePeriod`.
Validates all provided `Ymd` arguments fail-closed (`.unknown .invalidDate` if any supplied date
is invalid). Because `RetrialApplicationInput` already parameterizes `sixMonthDays` and
`holidayExtensionDays`, the existing verified `evalRetrialApplication` engine runs with exact
calendar dates and zero signature changes. -/
@[legal_model] def retrialApplicationExactInput
    (sched : DaySchedule)
    (instrumentKind : EffectiveInstrumentKind)
    (mediationViolatedVoluntariness mediationContentViolatedLaw : Bool)
    (specialGround : Option SpecialKnowledgeGround)
    (effectiveDay knowledgeDay applicationDay : Option Ymd)
    (holidayPolicy : HolidayPolicy := .rolloverToNextWorkday) :
    TimeOutcome RetrialApplicationInput :=
  if !optYmdValid effectiveDay || !optYmdValid knowledgeDay || !optYmdValid applicationDay then
    .unknown .invalidDate
  else
    let startYmd? := match specialGround with
      | none => effectiveDay
      | some _ => knowledgeDay
    match startYmd? with
    | none =>
      .determined {
        instrumentKind, mediationViolatedVoluntariness, mediationContentViolatedLaw,
        specialGround,
        effectiveDay := effectiveDay.map Ymd.toOrdinal,
        knowledgeDay := knowledgeDay.map Ymd.toOrdinal,
        applicationDay := applicationDay.map Ymd.toOrdinal
      }
    | some s =>
      match computePeriodEnd s (.months 6) .excludeStartDay .noRollover sched with
      | .unknown r => .unknown r
      | .determined rawEnd =>
        match computePeriodEnd s (.months 6) .excludeStartDay holidayPolicy sched with
        | .unknown r => .unknown r
        | .determined finalEnd =>
          .determined {
            instrumentKind, mediationViolatedVoluntariness, mediationContentViolatedLaw,
            specialGround,
            effectiveDay := effectiveDay.map Ymd.toOrdinal,
            knowledgeDay := knowledgeDay.map Ymd.toOrdinal,
            applicationDay := applicationDay.map Ymd.toOrdinal,
            sixMonthDays := rawEnd.toOrdinal - s.toOrdinal,
            holidayExtensionDays := finalEnd.toOrdinal - rawEnd.toOrdinal
          }

/-- Universal soundness of the Civil Procedure Law Art. 216 calendar adapter:
when `retrialApplicationExactInput` resolves `inp` from start date `s`, the sum
`s.toOrdinal + inp.sixMonthDays + inp.holidayExtensionDays` equals `finalEnd.toOrdinal`
identically, and `inp.sixMonthDays` is guaranteed to lie in `[181, 184]` (never `180`). -/
theorem retrialApplicationExactInput_deadline_exact
    {sched : DaySchedule} {kind : EffectiveInstrumentKind} {v1 v2 : Bool}
    {sg : Option SpecialKnowledgeGround} {eff know app : Option Ymd}
    {policy : HolidayPolicy} {s rawEnd finalEnd : Ymd} {inp : RetrialApplicationInput}
    (hs : (match sg with | none => eff | some _ => know) = some s)
    (hvalid : s.valid = true)
    (hraw : computePeriodEnd s (.months 6) .excludeStartDay .noRollover sched = .determined rawEnd)
    (hfin : computePeriodEnd s (.months 6) .excludeStartDay policy sched = .determined finalEnd)
    (hadapt : retrialApplicationExactInput sched kind v1 v2 sg eff know app policy = .determined inp) :
    s.toOrdinal + inp.sixMonthDays + inp.holidayExtensionDays = finalEnd.toOrdinal ∧
    181 ≤ inp.sixMonthDays ∧ inp.sixMonthDays ≤ 184 := by
  unfold retrialApplicationExactInput at hadapt
  split at hadapt
  · cases hadapt
  · dsimp only at hadapt
    rw [hs] at hadapt
    simp only [hraw, hfin, TimeOutcome.determined.injEq] at hadapt
    subst hadapt
    have hadd : s.addMonthsClamped? 6 = some rawEnd := by
      unfold computePeriodEnd computeRawPeriodEnd at hraw
      simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hraw
      cases ha : s.addMonthsClamped? 6 with
      | none => simp [ha] at hraw
      | some m => simp only [ha, TimeOutcome.determined.injEq] at hraw; subst hraw; rfl
    have hb := addMonthsClamped_six_months_ordinal_bounds hadd
    have hraw_gt : s.toOrdinal < rawEnd.toOrdinal := computePeriodEnd_excludeStart_gt hraw
    have hfin_ge : rawEnd.toOrdinal ≤ finalEnd.toOrdinal := by
      unfold computePeriodEnd at hfin hraw
      cases hraw' : computeRawPeriodEnd s (.months 6) .excludeStartDay sched with
      | unknown _ => simp [hraw'] at hraw
      | determined r0 =>
        simp only [hraw', TimeOutcome.determined.injEq] at hraw hfin
        subst hraw
        cases policy with
        | noRollover =>
          simp only [TimeOutcome.determined.injEq] at hfin; subst hfin; exact Nat.le_refl _
        | rolloverToNextWorkday =>
          exact (adjustForHoliday_sound hfin).2.2.2.1
    dsimp only
    refine ⟨by omega, hb.1, hb.2⟩

/-- Populate `CivilRetrialWindow.RetrialReviewInput` (Civil Procedure Law Art. 215 three-month
court review window) using exact Gregorian calendar days from `CnLaw.Kernel.TimePeriod`.
Validates both `receiptDay` and `decisionDay` fail-closed. -/
@[legal_model] def retrialReviewExactInput
    (sched : DaySchedule)
    (receiptDay decisionDay : Option Ymd)
    (presidentApprovedExtensionDays : Nat := 0)
    (holidayPolicy : HolidayPolicy := .rolloverToNextWorkday) :
    TimeOutcome RetrialReviewInput :=
  if !optYmdValid receiptDay || !optYmdValid decisionDay then
    .unknown .invalidDate
  else
    match receiptDay with
    | none =>
      .determined {
        receiptDay := none,
        decisionDay := decisionDay.map Ymd.toOrdinal,
        presidentApprovedExtensionDays
      }
    | some r =>
      match computePeriodEnd r (.months 3) .excludeStartDay holidayPolicy sched with
      | .unknown err => .unknown err
      | .determined reviewEnd =>
        .determined {
          receiptDay := some r.toOrdinal,
          decisionDay := decisionDay.map Ymd.toOrdinal,
          threeMonthDays := reviewEnd.toOrdinal - r.toOrdinal,
          presidentApprovedExtensionDays
        }

/-! ## 7. Cross-Department Concrete Regression & Divergence Witnesses -/

/-- Concrete witnesses across all five bridged statutory regimes and four calendar span lengths:
1. **Six calendar months never equals 180 days**:
   - `2024-03-11 + 6m = 2024-09-11` = **184 days** (4 days longer than 180; matches #1641);
   - `2023-01-31 + 6m = 2023-07-31` = **181 days** (minimum possible Gregorian 6-month span);
2. **Three calendar months diverges in both directions from 90 days**:
   - `2023-01-31 + 3m = 2023-04-30` = **89 days** (1 day *shorter* than 90!);
   - `2023-07-01 + 3m = 2023-10-01` = **92 days** (2 days *longer* than 90!);
3. **Civil Code Art. 194 exact suspension + open-enumeration residual (#1641)**:
   - Clearing on `2024-03-11` extends expiry to `2024-09-11` (184 days, not 180);
   - Listed `.negated` + item-5 `none` inside the final 6 months stays `.undeterminedObstacle`;
   - Listed `.negated` + item-5 `some .established` extends to `2024-09-11`;
4. **Civil Code Art. 541 creditor revocation 5-year leap-year divergence**:
   - Act `2021-03-11`, known `2025-10-01`: exact 5-year cap is `2026-03-11` (1,826 days,
     timely on `2026-03-11`, extinguished on `2026-03-12`; legacy `1825`-day approx wrongly
     expires on `2026-03-10`!);
5. **Negotiable Instruments Law Art. 17**:
   - Commercial draft maturing `2023-03-11` (2 years across leap year 2024): timely on `2025-03-11`
     (+731 days), extinguished `2025-03-12` (legacy `730`-day approx wrongly extinguishes `2025-03-11`!);
   - Check issued `2024-03-11` (6 months): timely on `2024-09-11` (+184 days), extinguished `2024-09-12`;
   - Re-recourse `2023-01-31` (3 months): timely on `2023-04-30` (+89 days), extinguished `2023-05-01`
     (unrolled under `.noRollover`; legacy `90`-day approx wrongly allows `2023-05-01`!);
6. **Administrative Penalty Law Art. 36 leap-year 2-year divergence**:
   - Violation `2023-03-11`: exact 2-year expiry is `2025-03-11` (731 days across leap year 2024),
     so discovery on `2025-03-11` is `some true`, whereas legacy `730`-day approx returns `some false`;
7. **Civil Procedure Law Art. 216 May 2024 Labor Day rollover (国办发明电〔2023〕7号)**:
   - Effective judgment `2023-11-01` + 6 months = `2024-05-01` (182 days) → rolls over Labor Day
     holiday (`2024-05-01..2024-05-05`) to Monday `2024-05-06` (`holidayExtensionDays = 5`,
     total 187 days): application on `2024-05-06` is `some .timely`, `2024-05-07` is `some .expired`. -/
theorem statutory_time_period_bridge_concrete_regression :
    let sched := ReplayFixtures.weekdayFixture2000To2045.classify
    let maySched := ReplayFixtures.may2024StateCouncilSchedule.classify
    -- 1. Six-month and three-month exact calendar span witnesses
    ((⟨2024, 9, 11⟩ : Ymd).toOrdinal - (⟨2024, 3, 11⟩ : Ymd).toOrdinal = 184) ∧
    ((⟨2023, 7, 31⟩ : Ymd).toOrdinal - (⟨2023, 1, 31⟩ : Ymd).toOrdinal = 181) ∧
    ((⟨2023, 4, 30⟩ : Ymd).toOrdinal - (⟨2023, 1, 31⟩ : Ymd).toOrdinal = 89) ∧
    ((⟨2023, 10, 1⟩ : Ymd).toOrdinal - (⟨2023, 7, 1⟩ : Ymd).toOrdinal = 92) ∧
    -- 2. Civil Code Art. 194 exact suspension + item-5 residual separation (#1641)
    evaluateArt194Exact sched
      ⟨⟨2021, 5, 1⟩, ⟨2024, 5, 1⟩, ⟨2024, 5, 1⟩, ⟨2024, 2, 1⟩, some ⟨2024, 3, 11⟩,
        .established, none, .noRollover⟩ = .determined (.extended ⟨2024, 9, 11⟩) ∧
    evaluateArt194Exact sched
      ⟨⟨2021, 5, 1⟩, ⟨2024, 5, 1⟩, ⟨2024, 5, 1⟩, ⟨2024, 2, 1⟩, some ⟨2024, 3, 11⟩,
        .negated, none, .noRollover⟩ = .determined .undeterminedObstacle ∧
    evaluateArt194Exact sched
      ⟨⟨2021, 5, 1⟩, ⟨2024, 5, 1⟩, ⟨2024, 5, 1⟩, ⟨2024, 2, 1⟩, some ⟨2024, 3, 11⟩,
        .negated, some .established, .noRollover⟩ = .determined (.extended ⟨2024, 9, 11⟩) ∧
    -- 3. Civil Code Art. 541 5-year leap-year cap (1,826 days vs. 1,825 approx) &
    --    missing-knownDay fail-closed comparative witnesses (Issue #1854)
    evaluateCreditorRevocationExact sched
      ⟨some ⟨2021, 3, 11⟩, some ⟨2025, 10, 1⟩, some ⟨2026, 3, 11⟩, .noRollover⟩ =
        .determined .timely ∧
    evaluateCreditorRevocationExact sched
      ⟨some ⟨2021, 3, 11⟩, some ⟨2025, 10, 1⟩, some ⟨2026, 3, 12⟩, .noRollover⟩ =
        .determined .extinguished ∧
    evaluateCreditorRevocationExact sched
      ⟨some ⟨2021, 3, 11⟩, none, some ⟨2026, 3, 12⟩, .noRollover⟩ =
        .determined .extinguished ∧
    evaluateCreditorRevocationExact sched
      ⟨some ⟨2021, 3, 11⟩, some ⟨2022, 3, 10⟩, some ⟨2024, 3, 12⟩, .noRollover⟩ =
        .determined .extinguished ∧
    evaluateCreditorRevocationExact sched
      ⟨some ⟨2021, 3, 11⟩, some ⟨2023, 6, 7⟩, some ⟨2024, 3, 12⟩, .noRollover⟩ =
        .determined .timely ∧
    evaluateCreditorRevocationExact sched
      ⟨some ⟨2021, 3, 11⟩, none, some ⟨2024, 3, 12⟩, .noRollover⟩ =
        .determined .undetermined ∧
    evaluateRevocationPeriod
      ⟨some (⟨2021, 3, 11⟩ : Ymd).toOrdinal, some (⟨2025, 10, 1⟩ : Ymd).toOrdinal,
        some (⟨2026, 3, 11⟩ : Ymd).toOrdinal⟩ = .extinguished ∧
    -- 4. Negotiable Instruments Law Art. 17 (2y = 731d across leap year; 6m = 184d; 3m = 89d)
    evalBillLimitationExact sched
      ⟨.drawerOrAcceptorMaturity, some ⟨2023, 3, 11⟩, some ⟨2025, 3, 11⟩, .noRollover⟩ =
        .determined (some .activeWithinPeriod) ∧
    evalBillLimitationExact sched
      ⟨.drawerOrAcceptorMaturity, some ⟨2023, 3, 11⟩, some ⟨2025, 3, 12⟩, .noRollover⟩ =
        .determined (some .extinguishedByLimitation) ∧
    evalBillLimitation
      ⟨.drawerOrAcceptorMaturity, some (⟨2023, 3, 11⟩ : Ymd).toOrdinal,
        some (⟨2025, 3, 11⟩ : Ymd).toOrdinal⟩ = some .extinguishedByLimitation ∧
    evalBillLimitationExact sched
      ⟨.checkDrawerIssue, some ⟨2024, 3, 11⟩, some ⟨2024, 9, 11⟩, .noRollover⟩ =
        .determined (some .activeWithinPeriod) ∧
    evalBillLimitationExact sched
      ⟨.checkDrawerIssue, some ⟨2024, 3, 11⟩, some ⟨2024, 9, 12⟩, .noRollover⟩ =
        .determined (some .extinguishedByLimitation) ∧
    evalBillLimitationExact sched
      ⟨.reRecourseAgainstPrior, some ⟨2023, 1, 31⟩, some ⟨2023, 4, 30⟩, .noRollover⟩ =
        .determined (some .activeWithinPeriod) ∧
    evalBillLimitationExact sched
      ⟨.reRecourseAgainstPrior, some ⟨2023, 1, 31⟩, some ⟨2023, 5, 1⟩, .noRollover⟩ =
        .determined (some .extinguishedByLimitation) ∧
    -- 5. Administrative Penalty Law Art. 36 (leap-year 2-year = 731d vs. 730d approx; default .noRollover)
    evalAdminPenaltyLimitationExact sched false false false
      ⟨2023, 3, 11⟩ ⟨2023, 3, 11⟩ ⟨2025, 3, 11⟩ = .determined (some true) ∧
    evalAdminPenaltyLimitationExact sched false false false
      ⟨2023, 3, 11⟩ ⟨2023, 3, 11⟩ ⟨2025, 3, 12⟩ = .determined (some false) ∧
    limitationVerdict false false false
      (⟨2023, 3, 11⟩ : Ymd).toOrdinal (⟨2025, 3, 11⟩ : Ymd).toOrdinal = some false ∧
    -- 6. Civil Procedure Law Art. 216 + Art. 85(3) May 2024 Labor Day rollover
    (match retrialApplicationExactInput maySched .judgmentOrRuling false false none
        (some ⟨2023, 11, 1⟩) none (some ⟨2024, 5, 6⟩) .rolloverToNextWorkday with
      | .determined inp =>
        inp.sixMonthDays == 182 && inp.holidayExtensionDays == 5 &&
        evalRetrialApplication inp == some .timely
      | .unknown _ => false) = true ∧
    (match retrialApplicationExactInput maySched .judgmentOrRuling false false none
        (some ⟨2023, 11, 1⟩) none (some ⟨2024, 5, 7⟩) .rolloverToNextWorkday with
      | .determined inp => evalRetrialApplication inp == some .expired
      | .unknown _ => false) = true := by
  decide

/-! ## 8. Statutory Source Anchors & `LegalModel` Architecture Conformance Records -/

@[legal_source] def civilCodeArt194Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", ⟨194, 0⟩, "1-2"⟩
  quotation := "在诉讼时效期间的最后六个月内，因下列障碍，不能行使请求权的，诉讼时效中止：（一）不可抗力；（二）无民事行为能力人或者限制民事行为能力人没有法定代理人，或者法定代理人死亡、丧失民事行为能力、丧失代理权；（三）继承开始后未确定继承人或者遗产管理人；（四）权利人被义务人或者其他人控制；（五）其他导致权利人不能行使请求权的障碍。自中止时效的原因消除之日起满六个月，诉讼时效期间届满。"

@[legal_source] def civilCodeArt541Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", ⟨541, 0⟩, "1"⟩
  quotation := "撤销权自债权人知道或者应当知道撤销事由之日起一年内行使。自债务人的行为发生之日起五年内没有行使撤销权的，该撤销权消灭。"

@[legal_source] def billLawArt17Source : SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", ⟨17, 0⟩, "1"⟩
  quotation := "票据权利在下列期限内不行使而消灭：（一）持票人对票据的出票人和承兑人的权利，自票据到期日起二年。见票即付的汇票、本票，自出票日起二年；（二）持票人对支票出票人的权利，自出票日起六个月；（三）持票人对前手的追索权，自被拒绝承兑或者被拒绝付款之日起六个月；（四）持票人对前手的再追索权，自清偿日或者被提起诉讼之日起三个月。"

@[legal_source] def adminPenaltyArt36Source : SourceText where
  provision := ⟨.registered "cn_04_026", "2021-07-15", ⟨36, 0⟩, "1-2"⟩
  quotation := "违法行为在二年内未被发现的，不再给予行政处罚；涉及公民生命健康安全、金融安全且有危害后果的，上述期限延长至五年。法律另有规定的除外。前款规定的期限，从违法行为发生之日起计算；违法行为有连续或者继续状态的，从行为终了之日起计算。"

@[legal_source] def civilProcArt216Source : SourceText where
  provision := ⟨.registered "cn_09_003", "2024-01-01", ⟨216, 0⟩, "1"⟩
  quotation := "当事人申请再审，应当在判决、裁定发生法律效力后六个月内提出；有本法第二百一十一条第一项、第三项、第十二项、第十三项规定情形的，自知道或者应当知道之日起六个月内提出。"

@[legal_source] def civilProcArt215Source : SourceText where
  provision := ⟨.registered "cn_09_003", "2024-01-01", ⟨215, 0⟩, "1"⟩
  quotation := "人民法院应当自收到再审申请书之日起三个月内审查，符合本法规定的，裁定再审；不符合本法规定的，裁定驳回申请。有特殊情况需要延长的，由本院院长批准。"

@[legal_model] def art194ExactModel : LegalModel (DaySchedule → Art194ExactInput → TimeOutcome Art194ExactOutcome) :=
  ⟨{ source := civilCodeArt194Source, methods := [.literal, .systematic]
     conclusion := "诉讼时效最后六个自然月内的中止障碍与原因消除后满六个自然月的宽限期按公历核算，并保留第（五）项兜底未决态。"
     scopeNote := "仅桥接第 194 条及第 200–204 条公历期间核算，具体障碍事实由外部认定。"
     externalFacts := ["法定节假日日历表、时效起止日、障碍发生与消除日、前四项及第（五）项兜底障碍认定。"] },
    evaluateArt194Exact⟩

@[legal_model] def art541ExactModel : LegalModel (DaySchedule → CreditorRevocationExactInput → TimeOutcome RevocationPeriodStatus) :=
  ⟨{ source := civilCodeArt541Source, methods := [.literal]
     conclusion := "公历一年相对期与五年绝对期取较早届满日；超五年恒消灭，五年内缺失知悉日 fail-closed 返回未定。"
     scopeNote := "仅桥接第 199、541 条双除斥期间公历核算，不含实质撤销要件。"
     assumptions := ["knownDay = none 表示知悉日缺失或证据不足；行使当日始知悉应传入 some exerciseDay。"]
     externalFacts := ["法定节假日日历表、债务人行为日、债权人知道或应当知道日、撤销权行使日。"] },
    evaluateCreditorRevocationExact⟩

@[legal_model] def billRightPeriodSpecModel : LegalModel (BillRightCategory → PeriodSpec) :=
  ⟨{ source := billLawArt17Source, methods := [.literal]
     conclusion := "将票据法第十七条四项五档票据权利映射为精确公历二年、六个月与三个月期间规格。"
     scopeNote := "仅定义第 17 条法定期间长度映射，不含起算日与届满判定。"
     externalFacts := ["票据权利类别。"] },
    billRightPeriodSpec⟩

@[legal_model] def billLimitationExactModel : LegalModel (DaySchedule → BillLimitationExactInput → TimeOutcome (Option BillLimitationStatus)) :=
  ⟨{ source := billLawArt17Source, methods := [.literal]
     conclusion := "票据法第十七条五档票据权利时效按公历二年/六个月/三个月核算并保留缺失日期 fail-closed。"
     scopeNote := "仅桥接第 17 条时效期限计算，不含第 18 条利益返还请求权实体认定。"
     externalFacts := ["法定节假日日历表、票据权利类别、起算日、行使日。"] },
    evalBillLimitationExact⟩

@[legal_model] def adminPenaltyPeriodSpecModel : LegalModel (Bool → Bool → PeriodSpec) :=
  ⟨{ source := adminPenaltyArt36Source, methods := [.literal]
     conclusion := "普通违法行为追责时效为二年，涉及公民生命健康安全、金融安全且有危害后果的延长至五年。"
     scopeNote := "仅定义第 36 条第 1 款二年/五年分档规格。"
     externalFacts := ["是否涉及公民生命健康安全、金融安全以及是否造成危害后果。"] },
    adminPenaltyPeriodSpec⟩

@[legal_model] def adminPenaltyLimitationExactModel :
    LegalModel (DaySchedule → Bool → Bool → Bool → Ymd → Ymd → Ymd → HolidayPolicy → TimeOutcome (Option Bool)) :=
  ⟨{ source := adminPenaltyArt36Source, methods := [.literal]
     conclusion := "行政处罚追责时效按公历二年/五年及连续违法行为终了日起算，默认不作节假日顺延且保留法律另有规定兜底。"
     scopeNote := "仅桥接第 36 条追责时效核算，特别法另有规定时返回 none。"
     externalFacts := ["是否存在法律另有规定、是否涉及生命健康或金融安全及危害后果、违法行为发生与终了日、发现日。"] },
    @evalAdminPenaltyLimitationExact⟩

@[legal_model] def retrialApplicationExactModel :
    LegalModel (DaySchedule → EffectiveInstrumentKind → Bool → Bool → Option SpecialKnowledgeGround → Option Ymd → Option Ymd → Option Ymd → HolidayPolicy → TimeOutcome RetrialApplicationInput) :=
  ⟨{ source := civilProcArt216Source, methods := [.literal, .systematic]
     conclusion := "按公历六个月与第八十五条节假日顺延核算再审申请期限并适配既有再审评估模型。"
     scopeNote := "仅负责公历跨度与节假日顺延适配，再审要件判定仍由 CivilRetrialWindow 执行。"
     externalFacts := ["法定节假日日历表、裁判文书类型、特殊事由、生效日、知道日、申请日。"] },
    @retrialApplicationExactInput⟩

@[legal_model] def retrialReviewExactModel :
    LegalModel (DaySchedule → Option Ymd → Option Ymd → Nat → HolidayPolicy → TimeOutcome RetrialReviewInput) :=
  ⟨{ source := civilProcArt215Source, methods := [.literal]
     conclusion := "按公历三个月与法定节假日顺延核算人民法院再审审查期限并适配既有审查评估模型。"
     scopeNote := "仅负责公历三个月跨度适配，院长批准延长天数作为外部输入保留。"
     externalFacts := ["法定节假日日历表、收到再审申请书日、裁定日、本院院长批准延长天数。"] },
    @retrialReviewExactInput⟩

end CnLaw.Semantics.StatutoryTimePeriodBridge
