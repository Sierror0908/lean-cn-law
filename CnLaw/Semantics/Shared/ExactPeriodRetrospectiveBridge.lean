import CnLaw.Kernel.StatutoryHolidayCalendar
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Shared.StatutoryHolidayCalendarBridge
import CnLaw.Semantics.Procedural.Arbitration.AwardSetAside
import CnLaw.Semantics.CivilCommercial.Contracts.SuretyshipContract
import CnLaw.Semantics.CivilCommercial.Property.CoOwnershipPreemption
import CnLaw.Semantics.CivilCommercial.Property.LostPropertyAcquisition
import CnLaw.Semantics.CivilCommercial.Property.SecurityLiquidationAndLimits
import CnLaw.Semantics.CivilCommercial.Property.UsufructHabitationPossession
import CnLaw.Semantics.CivilCommercial.Contracts.Termination
import CnLaw.Semantics.CivilCommercial.Contracts.SaleInspectionPeriod
import CnLaw.Semantics.CivilCommercial.GeneralProvisions.DuressRevocableWindow
import CnLaw.Semantics.CivilCommercial.GeneralProvisions.PrescriptionSpecialStart
import CnLaw.Semantics.CivilCommercial.Family.ConcealedIllnessMarriage
import CnLaw.Semantics.CivilCommercial.Family.DivorceLitigation

/-!
# CnLaw.Semantics.ExactPeriodRetrospectiveBridge

Batched exact-calendar and multi-year `StatutoryHolidayCalendar` (#2003) retrospective upgrade
resolving all 12 remaining unbridged early fixed-day approximation modules identified in the
Issue #2260 inventory. Together with the five modules already bridged in
`CnLaw.Semantics.StatutoryTimePeriodBridge`, this provides adapters for the 12 + 5 modules
in that inventory only. Legacy signatures and existing callers are unchanged. Callers
must opt into the exact adapters to use calendar-based deadlines:

1. **Universal Calendar Span Bounds (2-Month & 3-Year Additions)**:
   - `addMonthsClamped_two_months_ordinal_bounds`: `59 ≤ d' - d ≤ 62` (fixed `60` diverges both ways);
   - `addYearsClamped_three_years_ordinal_bounds`: `1095 ≤ d' - d ≤ 1096` (fixed `1095` fails across leap Feb 29).
2. **Arbitration Law (2025) Arts. 72–73 & Legacy Art. 59 (`AwardSetAside.lean`)**:
   - Exact Gregorian 3-month / legacy 6-month set-aside adapters (`setAsideWindowExactInput`)
     and 2-month adjudication adapter (`adjudicationPeriodExactInput`) with `StatutoryHolidayCalendar`
     rollover, proving universal `> 180` divergence for legacy 6 months.
3. **Civil Code Art. 692(2) (`SuretyshipContract.lean`)**:
   - Exact Gregorian 6-month default guarantee period (Art. 692(1): no suspension/interruption/extension),
     proving universal `> 180` divergence from `due + 180`.
4. **Civil Code Art. 305 & Property Interpretation (I) Art. 11(4) (`CoOwnershipPreemption.lean`)**:
   - Exact Gregorian 6-month fallback preemption deadline, proving universal `> 180` divergence.
5. **Civil Code Arts. 312 & 318 (`LostPropertyAcquisition.lean`)**:
   - Exact Gregorian 2-year lost-property recovery and 1-year public-notice escheat evaluators.
6. **Civil Code Art. 423(2) (`SecurityLiquidationAndLimits.lean`)**:
   - Exact Gregorian 2-year maximum-amount mortgage crystallization evaluator.
7. **Civil Code Art. 462(2) (`UsufructHabitationPossession.lean`)**:
   - Exact Gregorian 1-year possession-recovery exclusion period (immune to suspension/interruption).
8. **Civil Code Art. 564(2) (`Termination.lean`)**:
   - Exact Gregorian 1-year contract termination right exclusion period (with demand-grace coupling).
9. **Civil Code Art. 621(2) (`SaleInspectionPeriod.lean`)**:
   - Exact Gregorian 2-year statutory inspection outer limit (with quality-guarantee precedence).
10. **Civil Code Art. 152(1)(2) & (2) (`DuressRevocableWindow.lean`)**:
    - Exact Gregorian 1-year duress revocation period coupled with the 5-year absolute outer ceiling.
11. **Civil Code Arts. 188, 190, 191 (`PrescriptionSpecialStart.lean`)**:
    - Exact Gregorian 3-year special-start limitation evaluator with `StatutoryHolidayCalendar` rollover.
12. **Civil Code Art. 1053(2) (`ConcealedIllnessMarriage.lean`)**:
    - Exact Gregorian 1-year marriage annulment exclusion period.
13. **Civil Code Arts. 1079(3)(4)(5) & 1082 (`DivorceLitigation.lean`)**:
    - Exact Gregorian 2-year / 1-year separation and 1-year childbirth / 6-month pregnancy-termination
      filing bars, proving universal `> 180` divergence for Art. 1082's 6-month bar.
-/

namespace CnLaw.Semantics.ExactPeriodRetrospectiveBridge

open CnLaw CnLaw.LawSource CnLaw.LegalModel
open CnLaw.TimePeriod
open CnLaw.Semantics.StatutoryHolidayCalendarBridge
open CnLaw.Semantics.ArbitrationAwardSetAside
open CnLaw.Semantics.SuretyshipContract
open CnLaw.Semantics.CoOwnershipPreemption
open CnLaw.Semantics.LostPropertyAcquisition
open CnLaw.Semantics.SecurityLiquidationAndLimits
open CnLaw.Semantics.UsufructHabitationPossession
open CnLaw.Semantics.ContractTermination
open CnLaw.Semantics.SaleInspectionPeriod
open CnLaw.Semantics.DuressRevocableWindow
open CnLaw.Semantics.PrescriptionSpecialStart
open CnLaw.Semantics.ConcealedIllnessMarriage
open CnLaw.Semantics.DivorceLitigation

/-! ## 1. Universal 2-Month and 3-Year Gregorian Calendar Span Bounds -/

@[legal_auxiliary "纯自然数最小值恒等引理"]
private theorem nat_min_eq_min_ret (a b : Nat) : Nat.min a b = min a b := rfl

@[legal_auxiliary "公历平闰年天数展开引理"]
private theorem daysInYear_eq_ret (y : Nat) :
    daysInYear y = 365 + if isLeapYear y then 1 else 0 := by
  unfold daysInYear
  cases isLeapYear y <;> rfl

@[legal_auxiliary "公历闰年必为四的倍数引理"]
private theorem leap_mod4_zero_ret {y : Nat} (h : isLeapYear y = true) : y % 4 = 0 := by
  unfold isLeapYear at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  rcases h with ⟨h4, _⟩ | h400 <;> omega

@[legal_auxiliary "间距非四的倍数之两年不同为闰年引理"]
private theorem not_both_leap_ret {y k : Nat} (hk : k % 4 ≠ 0) :
    isLeapYear y = false ∨ isLeapYear (y + k) = false := by
  cases h0 : isLeapYear y with
  | false => exact Or.inl rfl
  | true =>
    cases h1 : isLeapYear (y + k) with
    | false => exact Or.inr rfl
    | true =>
      have ha := leap_mod4_zero_ret h0
      have hb := leap_mod4_zero_ret h1
      omega

@[legal_auxiliary "公历三年累计天数展开引理"]
private theorem daysBeforeYear_add_three (y : Nat) (hy : 1 ≤ y) :
    daysBeforeYear (y + 3) =
      daysBeforeYear y + daysInYear y + daysInYear (y + 1) + daysInYear (y + 2) := by
  have h1 := daysBeforeYear_succ y hy
  have h2 := daysBeforeYear_succ (y + 1) (by omega)
  have h3 := daysBeforeYear_succ (y + 2) (by omega)
  rw [show y + 1 + 1 = y + 2 by omega] at h2
  rw [show y + 2 + 1 = y + 3 by omega] at h3
  omega

/-- Universal Gregorian calendar theorem: adding 2 calendar months (`addMonthsClamped? d 2`)
to any valid date `d` advances the ordinal day by between `59` and `62` days inclusive
(showing a fixed `60`-day approximation of "二个月/两个月" diverges in **both** directions). -/
@[legal_auxiliary "纯公历算术跨度定理：任意有效日期加两个公历月恒落于 59 至 62 日"]
theorem addMonthsClamped_two_months_ordinal_bounds {d d' : Ymd}
    (h : d.addMonthsClamped? 2 = some d') :
    59 ≤ d'.toOrdinal - d.toOrdinal ∧ d'.toOrdinal - d.toOrdinal ≤ 62 := by
  unfold Ymd.addMonthsClamped? at h
  by_cases hv : d.valid = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h
    have hv' := of_decide_eq_true (by simpa [Ymd.valid] using hv)
    rcases hv' with ⟨hy, hm1, hm12, hd1, hdm⟩
    have hsucc := daysBeforeYear_succ d.year hy
    have hcases :
        d.month = 1 ∨ d.month = 2 ∨ d.month = 3 ∨ d.month = 4 ∨
        d.month = 5 ∨ d.month = 6 ∨ d.month = 7 ∨ d.month = 8 ∨
        d.month = 9 ∨ d.month = 10 ∨ d.month = 11 ∨ d.month = 12 := by omega
    rcases hcases with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm
    · have hq : ((d.year - 1) * 12 + (d.month - 1) + 2) / 12 + 1 = d.year := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 2) % 12 + 1 = 3 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min_ret]
      simp only [hm, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · have hq : ((d.year - 1) * 12 + (d.month - 1) + 2) / 12 + 1 = d.year := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 2) % 12 + 1 = 4 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min_ret]
      simp only [hm, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases hL : isLeapYear d.year <;> simp only [hL, Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · have hq : ((d.year - 1) * 12 + (d.month - 1) + 2) / 12 + 1 = d.year := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 2) % 12 + 1 = 5 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min_ret]
      simp only [hm, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · have hq : ((d.year - 1) * 12 + (d.month - 1) + 2) / 12 + 1 = d.year := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 2) % 12 + 1 = 6 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min_ret]
      simp only [hm, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · have hq : ((d.year - 1) * 12 + (d.month - 1) + 2) / 12 + 1 = d.year := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 2) % 12 + 1 = 7 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min_ret]
      simp only [hm, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · have hq : ((d.year - 1) * 12 + (d.month - 1) + 2) / 12 + 1 = d.year := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 2) % 12 + 1 = 8 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min_ret]
      simp only [hm, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · have hq : ((d.year - 1) * 12 + (d.month - 1) + 2) / 12 + 1 = d.year := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 2) % 12 + 1 = 9 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min_ret]
      simp only [hm, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · have hq : ((d.year - 1) * 12 + (d.month - 1) + 2) / 12 + 1 = d.year := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 2) % 12 + 1 = 10 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min_ret]
      simp only [hm, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · have hq : ((d.year - 1) * 12 + (d.month - 1) + 2) / 12 + 1 = d.year := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 2) % 12 + 1 = 11 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min_ret]
      simp only [hm, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · have hq : ((d.year - 1) * 12 + (d.month - 1) + 2) / 12 + 1 = d.year := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 2) % 12 + 1 = 12 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min_ret]
      simp only [hm, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · have hq : ((d.year - 1) * 12 + (d.month - 1) + 2) / 12 + 1 = d.year + 1 := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 2) % 12 + 1 = 1 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min_ret]
      simp only [hm, hsucc, daysInYear, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
    · have hq : ((d.year - 1) * 12 + (d.month - 1) + 2) / 12 + 1 = d.year + 1 := by omega
      have hr : ((d.year - 1) * 12 + (d.month - 1) + 2) % 12 + 1 = 2 := by omega
      simp only [Ymd.toOrdinal, hq, hr, nat_min_eq_min_ret]
      simp only [hm, hsucc, daysInYear, daysInMonth, daysBeforeMonth] at hdm ⊢
      cases isLeapYear d.year <;> cases isLeapYear (d.year + 1) <;>
        simp only [Bool.false_eq_true, ↓reduceIte] at hdm ⊢ <;> omega
  · simp [hv] at h

/-- Universal Gregorian calendar theorem: adding 3 calendar years (`addYearsClamped? d 3`)
to any valid date `d` advances the ordinal day by `1095` or `1096` days (so fixed `1095`
understates every 3-year period spanning a leap February 29). -/
@[legal_auxiliary "纯公历算术跨度定理：任意有效日期加三个公历年恒落于 1095 至 1096 日"]
theorem addYearsClamped_three_years_ordinal_bounds {d d' : Ymd}
    (h : d.addYearsClamped? 3 = some d') :
    1095 ≤ d'.toOrdinal - d.toOrdinal ∧ d'.toOrdinal - d.toOrdinal ≤ 1096 := by
  unfold Ymd.addYearsClamped? at h
  by_cases hv : d.valid = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h
    have hv' := of_decide_eq_true (by simpa [Ymd.valid] using hv)
    rcases hv' with ⟨hy, hm1, hm12, hd1, hdm⟩
    have h3 := daysBeforeYear_add_three d.year hy
    have h01 := not_both_leap_ret (y := d.year) (k := 1) (by decide)
    have h02 := not_both_leap_ret (y := d.year) (k := 2) (by decide)
    have h03 := not_both_leap_ret (y := d.year) (k := 3) (by decide)
    have h12 := not_both_leap_ret (y := d.year + 1) (k := 1) (by decide)
    have h13 := not_both_leap_ret (y := d.year + 1) (k := 2) (by decide)
    have h23 := not_both_leap_ret (y := d.year + 2) (k := 1) (by decide)
    rw [show d.year + 1 + 1 = d.year + 2 by omega] at h12
    rw [show d.year + 1 + 2 = d.year + 3 by omega] at h13
    rw [show d.year + 2 + 1 = d.year + 3 by omega] at h23
    have hcases :
        d.month = 1 ∨ d.month = 2 ∨ d.month = 3 ∨ d.month = 4 ∨
        d.month = 5 ∨ d.month = 6 ∨ d.month = 7 ∨ d.month = 8 ∨
        d.month = 9 ∨ d.month = 10 ∨ d.month = 11 ∨ d.month = 12 := by omega
    rcases hcases with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm <;>
    · simp only [Ymd.toOrdinal, hm, h3, daysInYear_eq_ret, daysInMonth, daysBeforeMonth,
        nat_min_eq_min_ret] at hdm ⊢
      cases hL0 : isLeapYear d.year <;> cases hL1 : isLeapYear (d.year + 1) <;>
      cases hL2 : isLeapYear (d.year + 2) <;> cases hL3 : isLeapYear (d.year + 3) <;>
        simp_all <;> omega
  · simp [hv] at h

/-- Validate an optional calendar date: `none` is vacuously valid, while `some d` requires `d.valid`. -/
@[legal_auxiliary "可选公历日期合法性校验辅助函数，确保任意非空非法日期一律失效关闭"]
private def optionYmdValid : Option Ymd → Bool
  | none => true
  | some d => d.valid

/-! ## 2. Arbitration Law (2025) Arts. 72–73 & Legacy Art. 59 (`AwardSetAside`) -/

/-- Exact Gregorian + `StatutoryHolidayCalendar` adapter for Arbitration Law (2025) Art. 72
(3 calendar months) or legacy Art. 59 (`months = 6`) feeding `SetAsideWindowInput`.
Fails closed to `.unknown .invalidDate` if any supplied `Ymd` is invalid (even when the
paired date is `none`). -/
@[legal_model] def setAsideWindowExactInput
    (cal : StatutoryHolidayCalendar)
    (receiptDay applicationDay : Option Ymd)
    (months : Nat := 3)
    (policy : HolidayPolicy := .rolloverToNextWorkday) :
    TimeOutcome SetAsideWindowInput :=
  if !optionYmdValid receiptDay || !optionYmdValid applicationDay then .unknown .invalidDate
  else if months == 0 then .unknown .nonPositivePeriod
  else
    match receiptDay, applicationDay with
    | some r, some a =>
      match computeRawPeriodEnd r (.months months) .excludeStartDay cal.classify with
      | .unknown reason => .unknown reason
      | .determined rawEnd =>
        match cal.computePeriodEnd r (.months months) .excludeStartDay policy with
        | .unknown reason => .unknown reason
        | .determined adjEnd =>
          .determined {
            receiptDay := some r.toOrdinal
            applicationDay := some a.toOrdinal
            windowDays := rawEnd.toOrdinal - r.toOrdinal
            holidayExtensionDays := adjEnd.toOrdinal - rawEnd.toOrdinal
          }
    | _, _ =>
      .determined {
        receiptDay := receiptDay.map Ymd.toOrdinal
        applicationDay := applicationDay.map Ymd.toOrdinal
        windowDays := 0
        holidayExtensionDays := 0
      }

/-- Exact Gregorian + `StatutoryHolidayCalendar` adapter for Arbitration Law (2025) Art. 73
(2 calendar months court adjudication window) feeding `AdjudicationPeriodInput`.
Fails closed to `.unknown .invalidDate` if any supplied `Ymd` is invalid. -/
@[legal_model] def adjudicationPeriodExactInput
    (cal : StatutoryHolidayCalendar)
    (acceptanceDay rulingDay : Option Ymd)
    (policy : HolidayPolicy := .rolloverToNextWorkday) :
    TimeOutcome AdjudicationPeriodInput :=
  if !optionYmdValid acceptanceDay || !optionYmdValid rulingDay then .unknown .invalidDate
  else
    match acceptanceDay, rulingDay with
    | some acc, some rul =>
      match computeRawPeriodEnd acc (.months 2) .excludeStartDay cal.classify with
      | .unknown reason => .unknown reason
      | .determined rawEnd =>
        match cal.computePeriodEnd acc (.months 2) .excludeStartDay policy with
        | .unknown reason => .unknown reason
        | .determined adjEnd =>
          .determined {
            acceptanceDay := some acc.toOrdinal
            rulingDay := some rul.toOrdinal
            adjudicationDays := rawEnd.toOrdinal - acc.toOrdinal
            holidayExtensionDays := adjEnd.toOrdinal - rawEnd.toOrdinal
          }
    | _, _ =>
      .determined {
        acceptanceDay := acceptanceDay.map Ymd.toOrdinal
        rulingDay := rulingDay.map Ymd.toOrdinal
        adjudicationDays := 0
        holidayExtensionDays := 0
      }

/-- Art. 73 (2025 revision): the raw two-month anniversary and the next day
give different adjudication statuses before any holiday adjustment. -/
theorem art73_exact_two_month_boundary :
    let cal := StatutoryHolidayCalendar.empty "no-rollover-only"
    let ruleOn := fun day =>
      (adjudicationPeriodExactInput cal (some ⟨2026, 3, 1⟩) (some day)
        .noRollover).map evalAdjudicationPeriod
    ruleOn ⟨2026, 5, 1⟩ = .determined (some .withinAdjudicationPeriod) ∧
    ruleOn ⟨2026, 5, 2⟩ = .determined (some .overdueAdjudicationPeriod) := by
  decide

/-- Universal divergence theorem for legacy Arbitration Law 6-month set-aside window:
for EVERY valid receipt date `r`, application date `a`, and `StatutoryHolidayCalendar`,
the exact 6-month `setAsideWindowExactInput` span strictly exceeds `legacySixMonthSetAsideDays` (`180` days). -/
theorem arbitration_legacy_six_months_strictly_exceeds_180
    {cal : StatutoryHolidayCalendar} {r a : Ymd} {policy : HolidayPolicy} {inp : SetAsideWindowInput}
    (h : setAsideWindowExactInput cal (some r) (some a) 6 policy = .determined inp) :
    legacySixMonthSetAsideDays < inp.windowDays + inp.holidayExtensionDays := by
  unfold setAsideWindowExactInput at h
  by_cases hinv : (!optionYmdValid (some r) || !optionYmdValid (some a)) = true
  · simp [hinv] at h
  · simp only [hinv, Bool.false_eq_true, ↓reduceIte] at h
    have h6 : ((6 == 0) : Bool) = false := by decide
    simp only [h6, Bool.false_eq_true, ↓reduceIte] at h
    cases hraw : computeRawPeriodEnd r (.months 6) .excludeStartDay cal.classify with
    | unknown _ => simp [hraw] at h
    | determined rawEnd =>
      simp only [hraw] at h
      cases hadj : cal.computePeriodEnd r (.months 6) .excludeStartDay policy with
      | unknown _ => simp [hadj] at h
      | determined adjEnd =>
        simp only [hadj, TimeOutcome.determined.injEq] at h
        subst h
        have hgt := (StatutoryHolidayCalendar.six_months_strictly_exceeds_180_days hadj).1
        have hraw_noRoll : cal.computePeriodEnd r (.months 6) .excludeStartDay .noRollover =
            .determined rawEnd := by
          unfold StatutoryHolidayCalendar.computePeriodEnd TimePeriod.computePeriodEnd
          rw [hraw]
        have hraw_gt : r.toOrdinal + 180 < rawEnd.toOrdinal :=
          (StatutoryHolidayCalendar.six_months_strictly_exceeds_180_days hraw_noRoll).1
        have hle : rawEnd.toOrdinal ≤ adjEnd.toOrdinal := by
          unfold StatutoryHolidayCalendar.computePeriodEnd TimePeriod.computePeriodEnd at hadj
          rw [hraw] at hadj
          cases policy with
          | noRollover =>
            simp only [TimeOutcome.determined.injEq] at hadj
            subst hadj
            exact Nat.le_refl _
          | rolloverToNextWorkday =>
            exact (adjustForHoliday_sound hadj).2.2.2.1
        unfold legacySixMonthSetAsideDays
        dsimp only
        omega

/-! ## 3. Civil Code Art. 692(2) Guarantee Period (`SuretyshipContract`) -/

/-- Exact calendar guarantee-period clause for Civil Code Art. 692(2), eliminating
inconsistent combinations of `GuaranteePeriodClause` and a separate `Option Ymd`. -/
@[legal_auxiliary "第 692 条第 2 款精确公历保证期间条款输入结构，消除约定形态与日期参数的不一致组合"]
inductive ExactGuaranteePeriodClause where
  | noneOrUnclear
  | untilPaidOff
  | agreedEndDay (endDay : Ymd)
  deriving DecidableEq, Repr

/-- Exact Gregorian 6-month default guarantee period under Civil Code Art. 692(1)–(2):
- Art. 692(1): guarantee period admits no suspension, interruption, or extension;
- Art. 692(2): absent/unclear agreement, "until paid off" (Guaranty Interp Art. 32), or
  agreed expiry on or before main-debt due date defaults to **6 calendar months** from `due`.
  Fails closed to `.unknown .invalidDate` if any supplied `Ymd` (`due` or `agreedEndDay`) is invalid. -/
@[legal_model] def effectiveGuaranteePeriodEndExact
    (cal : StatutoryHolidayCalendar) (due : Option Ymd)
    (clause : ExactGuaranteePeriodClause)
    (policy : HolidayPolicy := .noRollover) : TimeOutcome (Option Ymd) :=
  let clauseValid := match clause with
    | .agreedEndDay g => g.valid
    | _ => true
  if !optionYmdValid due || !clauseValid then .unknown .invalidDate
  else
    match due with
    | none => .determined none
    | some d =>
      let defaultSixMonths :=
        match cal.computePeriodEnd d (.months 6) .excludeStartDay policy with
        | .unknown reason => .unknown reason
        | .determined endDay => .determined (some endDay)
      match clause with
      | .noneOrUnclear | .untilPaidOff => defaultSixMonths
      | .agreedEndDay g =>
        if g.le d then defaultSixMonths
        else .determined (some g)

/-- Universal divergence theorem for Civil Code Art. 692(2): for EVERY valid main-debt due
date `d` and EVERY `StatutoryHolidayCalendar`, the exact 6-month default guarantee period
ends strictly after the legacy `d + 180` approximation. -/
theorem surety_default_six_months_strictly_exceeds_180
    {cal : StatutoryHolidayCalendar} {d endDay : Ymd} {policy : HolidayPolicy}
    (h : effectiveGuaranteePeriodEndExact cal (some d) .noneOrUnclear policy =
      .determined (some endDay)) :
    d.toOrdinal + 180 < endDay.toOrdinal := by
  unfold effectiveGuaranteePeriodEndExact at h
  by_cases hv : d.valid = true
  · simp only [optionYmdValid, hv, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
    cases hc : cal.computePeriodEnd d (.months 6) .excludeStartDay policy with
    | unknown _ => simp [hc] at h
    | determined e =>
      simp only [hc, TimeOutcome.determined.injEq, Option.some.injEq] at h
      subst h
      exact (StatutoryHolidayCalendar.six_months_strictly_exceeds_180_days hc).1
  · simp [optionYmdValid, hv] at h

/-! ## 4. Civil Code Art. 305 & Property Interp (I) Art. 11(4) (`CoOwnershipPreemption`) -/

/-- Exact Gregorian 6-month fallback preemption deadline under Property Interpretation (I)
Art. 11(4) (when no agreement, no notice, and knowledge date cannot be determined). -/
@[legal_model] def preemptionFallbackSixMonthEndExact
    (cal : StatutoryHolidayCalendar) (transferDay : Ymd)
    (policy : HolidayPolicy := .rolloverToNextWorkday) : TimeOutcome Ymd :=
  cal.computePeriodEnd transferDay (.months 6) .excludeStartDay policy

/-- Universal divergence theorem for Property Interpretation (I) Art. 11(4): for EVERY valid
share-transfer date `t` and EVERY `StatutoryHolidayCalendar`, the exact 6-month fallback
preemption deadline strictly exceeds the legacy `t + 180` approximation. -/
theorem coownership_preemption_six_months_strictly_exceeds_180
    {cal : StatutoryHolidayCalendar} {t endDay : Ymd} {policy : HolidayPolicy}
    (h : preemptionFallbackSixMonthEndExact cal t policy = .determined endDay) :
    t.toOrdinal + 180 < endDay.toOrdinal :=
  (StatutoryHolidayCalendar.six_months_strictly_exceeds_180_days h).1

/-! ## 5. Civil Code Arts. 312 & 318 (`LostPropertyAcquisition`) -/

/-- Exact Gregorian 2-year lost-property recovery check (Civil Code Art. 312):
returns `some true` iff `claimDay` is within the exact 2-calendar-year period from `knownDay`
(inclusive of the rolled-over last day under `policy`), `some false` if expired, and `none`
when either date is missing. -/
@[legal_model] def lostPropertyRecoveryTimelyExact
    (cal : StatutoryHolidayCalendar) (knownDay claimDay : Option Ymd)
    (policy : HolidayPolicy := .rolloverToNextWorkday) : TimeOutcome (Option Bool) :=
  if !optionYmdValid knownDay || !optionYmdValid claimDay then .unknown .invalidDate
  else
    match knownDay, claimDay with
    | some k, some c =>
      match cal.computePeriodEnd k (.years 2) .excludeStartDay policy with
      | .unknown reason => .unknown reason
      | .determined endDay => .determined (some (k.le c && c.le endDay))
    | _, _ => .determined none

/-- Exact Gregorian 1-year public-notice escheat evaluation (Civil Code Art. 318):
returns `.ownerCanStillClaim` if claimed or `queryDay ≤ pubDay + 1 calendar year`,
otherwise `.escheatedToState`. -/
@[legal_model] def evaluatePublicNoticeEscheatExact
    (cal : StatutoryHolidayCalendar) (pubDay queryDay : Ymd) (claimedByOwner : Bool)
    (policy : HolidayPolicy := .rolloverToNextWorkday) : TimeOutcome NoticeOutcome :=
  if !pubDay.valid || !queryDay.valid then .unknown .invalidDate
  else if claimedByOwner then .determined .ownerCanStillClaim
  else
    match cal.computePeriodEnd pubDay (.years 1) .excludeStartDay policy with
    | .unknown reason => .unknown reason
    | .determined endDay =>
      .determined (if queryDay.le endDay then .ownerCanStillClaim else .escheatedToState)

/-! ## 6. Civil Code Art. 423(2) Maximum-Amount Mortgage (`SecurityLiquidationAndLimits`) -/

/-- Exact Gregorian 2-year request threshold for maximum-amount mortgage crystallization
without an agreed period (Civil Code Art. 423(2)): party may request crystallization once
2 calendar years have elapsed since `setupDay`. -/
@[legal_model] def isMaxMortgageCrystallizedByTwoYearRequestExact
    (cal : StatutoryHolidayCalendar) (setupDay reqDay queryDay : Ymd)
    (policy : HolidayPolicy := .noRollover) : TimeOutcome Bool :=
  if !setupDay.valid || !reqDay.valid || !queryDay.valid then .unknown .invalidDate
  else
    match cal.computePeriodEnd setupDay (.years 2) .excludeStartDay policy with
    | .unknown reason => .unknown reason
    | .determined twoYearEnd =>
      .determined (twoYearEnd.le reqDay && reqDay.le queryDay)

/-! ## 7. Civil Code Art. 462(2) Possession Recovery (`UsufructHabitationPossession`) -/

/-- Exact Gregorian 1-year exclusion period for possession recovery (Civil Code Art. 462(2),
Art. 199: immune to suspension and interruption). -/
@[legal_model] def isPossessionRecoveryAliveExact
    (cal : StatutoryHolidayCalendar) (dispossessionDay : Ymd) (claimDay : Option Ymd)
    (suspensionOrInterruptionDays : Nat := 0)
    (policy : HolidayPolicy := .rolloverToNextWorkday) : TimeOutcome Bool :=
  let _ := suspensionOrInterruptionDays
  if !dispossessionDay.valid then .unknown .invalidDate
  else
    match claimDay with
    | none => .determined false
    | some c =>
      if !c.valid then .unknown .invalidDate
      else
        match cal.computePeriodEnd dispossessionDay (.years 1) .excludeStartDay policy with
        | .unknown reason => .unknown reason
        | .determined endDay => .determined (dispossessionDay.le c && c.le endDay)

/-- Universal exclusion-period immunity for Civil Code Art. 462(2): `isPossessionRecoveryAliveExact`
is invariant under arbitrary `suspensionOrInterruptionDays`. -/
theorem art462_exact_immune_to_suspension_interruption
    (cal : StatutoryHolidayCalendar) (disp : Ymd) (claim : Option Ymd) (s : Nat)
    (policy : HolidayPolicy) :
    isPossessionRecoveryAliveExact cal disp claim s policy =
      isPossessionRecoveryAliveExact cal disp claim 0 policy := rfl

/-! ## 8. Civil Code Art. 564(2) Contract Termination Right (`ContractTermination`) -/

/-- Exact Gregorian 1-year statutory termination-right exclusion period (Civil Code Art. 564(2)):
compares `exerciseDay` against the exact 1-calendar-year deadline from `knownGroundDay`
(and any earlier demand-plus-grace expiry `demandEndDay`). Without a known ground,
an expiry alone can show lateness but cannot establish that the window has opened. -/
@[legal_model] def evaluateTerminationRightPeriodExact
    (cal : StatutoryHolidayCalendar)
    (knownGroundDay exerciseDay : Option Ymd)
    (demandEndDay : Option Ymd := none)
    (policy : HolidayPolicy := .rolloverToNextWorkday)
    (demandDay : Option Ymd := none) :
    TimeOutcome TerminationRightStatus :=
  let reversedDemand := match demandDay, demandEndDay with
    | some start, some finish => finish.lt start
    | _, _ => false
  if !optionYmdValid knownGroundDay || !optionYmdValid exerciseDay ||
      !optionYmdValid demandDay || !optionYmdValid demandEndDay then
    .unknown .invalidDate
  else if reversedDemand then .unknown .chronologyViolation
  else
    match exerciseDay with
    | none => .determined .unexercised
    | some e =>
      match knownGroundDay with
      | none =>
        match demandDay, demandEndDay with
        | _, none => .determined .undeterminedNoStart
        | none, some d => .determined (if d.lt e then .extinguished else .undeterminedNoStart)
        | some dm, some d =>
          if e.lt dm then .determined .undeterminedNoStart
          else if d.lt e then .determined .extinguished
          else .determined .alive
      | some k =>
        match cal.computePeriodEnd k (.years 1) .excludeStartDay policy with
        | .unknown reason => .unknown reason
        | .determined oneYearEnd =>
          let effEnd :=
            match demandEndDay with
            | none => oneYearEnd
            | some d => if d.le oneYearEnd then d else oneYearEnd
          if e.lt k then .determined .undeterminedNoStart
          else if e.le effEnd then .determined .alive
          else .determined .extinguished

/-- The end of the demand window alone cannot establish a timely exercise. -/
theorem termination_missing_starts_never_alive
    (cal : StatutoryHolidayCalendar) (policy : HolidayPolicy) (e d : Option Ymd) :
    evaluateTerminationRightPeriodExact cal none e d policy ≠ .determined .alive := by
  cases e <;> cases d <;> simp [evaluateTerminationRightPeriodExact, optionYmdValid] <;>
    split <;> simp_all <;> split <;> simp

/-- With only a documented demand window, the exact adapter agrees with
the original evaluator for every exercise date, including dates before the demand. -/
theorem termination_demand_only_agrees
    (cal : StatutoryHolidayCalendar) (policy : HolidayPolicy) {dm d e : Ymd}
    (hm : dm.valid = true) (hd : d.valid = true) (he : e.valid = true)
    (ordered : dm.toOrdinal ≤ d.toOrdinal) :
    evaluateTerminationRightPeriodExact cal none (some e) (some d) policy (some dm) =
      .determined (evaluateTerminationRightPeriod
        ⟨none, none, some dm.toOrdinal, some (d.toOrdinal - dm.toOrdinal), some e.toOrdinal⟩) := by
  have total : dm.toOrdinal + (d.toOrdinal - dm.toOrdinal) = d.toOrdinal := by omega
  simp [evaluateTerminationRightPeriodExact, optionYmdValid, he, hm, hd,
    ← toOrdinal_lt_iff hd hm, ← toOrdinal_lt_iff he hm, ← toOrdinal_lt_iff hd he,
    Nat.not_lt.mpr ordered, evaluateTerminationRightPeriod, total]
  split
  · rfl
  · split
    · rename_i h
      rw [ite_eq_right (Nat.not_le.mpr h)]
    · rename_i h
      rw [ite_eq_left (Nat.le_of_not_gt h)]

/-! ## 9. Civil Code Art. 621(2) Sale Inspection Limit (`SaleInspectionPeriod`) -/

/-- Exact Gregorian 2-year statutory inspection outer limit (Civil Code Art. 621(2),
subject to quality-guarantee period precedence and Art. 621(3) seller bad-faith exception). -/
@[legal_model] def evaluateSaleInspectionOuterLimitExact
    (cal : StatutoryHolidayCalendar)
    (deliveryDay noticeDay : Ymd)
    (qualityGuaranteeEnd : Option Ymd := none)
    (sellerKnewOrShouldKnow : Bool := false)
    (policy : HolidayPolicy := .rolloverToNextWorkday) :
    TimeOutcome InspectionNoticeResult :=
  if !deliveryDay.valid || !noticeDay.valid || !optionYmdValid qualityGuaranteeEnd then
    .unknown .invalidDate
  else if sellerKnewOrShouldKnow then .determined .unrestrictedSellerBadFaith
  else if noticeDay.lt deliveryDay then .determined .undetermined
  else
    match qualityGuaranteeEnd with
    | some qg =>
      .determined (if noticeDay.le qg then .timelyNotice else .deemedConforming)
    | none =>
      match cal.computePeriodEnd deliveryDay (.years 2) .excludeStartDay policy with
      | .unknown reason => .unknown reason
      | .determined twoYearEnd =>
        .determined (if noticeDay.le twoYearEnd then .timelyNotice else .deemedConforming)

/-! ## 10. Civil Code Art. 152(1)(2) & (2) Duress Revocation (`DuressRevocableWindow`) -/

/-- Exact Gregorian 1-year duress revocation period from `coercionEndDay` coupled with the
Art. 152(2) 5-year absolute outer ceiling from `actDay`. -/
@[legal_model] def evaluateDuressRevocationExact
    (cal : StatutoryHolidayCalendar)
    (actDay : Ymd) (coercionEndDay : Option Ymd) (claimDay : Ymd)
    (policy : HolidayPolicy := .rolloverToNextWorkday) :
    TimeOutcome RevocationStatus :=
  if !actDay.valid || !claimDay.valid || !optionYmdValid coercionEndDay then .unknown .invalidDate
  else if claimDay.lt actDay then .unknown .chronologyViolation
  else
    match cal.computePeriodEnd actDay (.years 5) .excludeStartDay policy with
    | .unknown reason => .unknown reason
    | .determined fiveYearEnd =>
      if fiveYearEnd.lt claimDay then .determined .extinguished
      else
        match coercionEndDay with
        | none => .determined .unterminated
        | some cEnd =>
          match cal.computePeriodEnd cEnd (.years 1) .excludeStartDay policy with
          | .unknown reason => .unknown reason
          | .determined oneYearEnd =>
            let effEnd := minYmd oneYearEnd fiveYearEnd
            .determined (if claimDay.le effEnd then .timely else .extinguished)

/-- A request before the act is chronologically inconsistent regardless of
holiday coverage or whether coercion has ended. -/
theorem duress_claim_before_act_rejected
    (cal : StatutoryHolidayCalendar) (policy : HolidayPolicy) {act claim : Ymd}
    {coercionEnd : Option Ymd} (ha : act.valid = true) (hc : claim.valid = true)
    (hv : ∀ d ∈ coercionEnd, d.valid = true) (h : claim.lt act = true) :
    evaluateDuressRevocationExact cal act coercionEnd claim policy = .unknown .chronologyViolation := by
  cases coercionEnd <;> simp_all [evaluateDuressRevocationExact, optionYmdValid]

/-! ## 11. Civil Code Arts. 190 & 191 Special Limitation Start (`PrescriptionSpecialStart`) -/

/-- Exact Gregorian 3-year limitation deadline for Civil Code Arts. 190 (end of statutory
representation) and 191 (minor victim's 18th birthday) with `StatutoryHolidayCalendar`. -/
@[legal_model] def specialPeriodDeadlineExact
    (cal : StatutoryHolidayCalendar) (startDay : Option Ymd)
    (policy : HolidayPolicy := .rolloverToNextWorkday) :
    TimeOutcome (Option Ymd) :=
  match startDay with
  | none => .determined none
  | some s =>
    match cal.computePeriodEnd s (.years 3) .excludeStartDay policy with
    | .unknown reason => .unknown reason
    | .determined endDay => .determined (some endDay)

/-- The distinct Art. 190 and 191 anchors can each initiate the Art. 188(1)
three-year period. The leap day makes this raw deadline one day later than
the 1,095-day approximation. A missing anchor stays undetermined. -/
theorem art190_191_exact_three_year_boundary :
    let cal := StatutoryHolidayCalendar.empty "no-rollover-only"
    let start := (⟨2023, 3, 11⟩ : Ymd).toOrdinal
    let expiry := fun (anchor : Option Nat) =>
      specialPeriodDeadlineExact cal (anchor.bind Ymd.ofOrdinal?) .noRollover
    expiry (representationStart start (some start)) = .determined (some ⟨2026, 3, 11⟩) ∧
    expiry (minorAssaultStart (start - 1) start) = .determined (some ⟨2026, 3, 11⟩) ∧
    expiry (representationStart start none) = .determined none ∧
    expiry (minorAssaultStart start start) = .determined none ∧
    (⟨2026, 3, 11⟩ : Ymd).toOrdinal = specialPeriodDeadline start + 1 := by
  have hv : (⟨2023, 3, 11⟩ : Ymd).valid = true := by decide
  have hs : (⟨2023, 3, 11⟩ : Ymd).toOrdinal - 1 < (⟨2023, 3, 11⟩ : Ymd).toOrdinal := by decide
  simp only [representationStart, minorAssaultStart, Nat.le_refl, Nat.lt_irrefl, hs,
    ↓reduceIte, Option.bind_some, Option.bind_none, ofOrdinal?_toOrdinal_eq_some hv]
  decide

/-! ## 12. Civil Code Art. 1053(2) Concealed-Illness Marriage Annulment (`ConcealedIllnessMarriage`) -/

/-- Exact Gregorian 1-year marriage annulment exclusion period (Civil Code Art. 1053(2)). -/
@[legal_model] def evaluateConcealedIllnessAnnulmentExact
    (cal : StatutoryHolidayCalendar)
    (hasMajorDisease concealedBeforeRegistration : Bool)
    (knowDay requestDay : Option Ymd)
    (policy : HolidayPolicy := .rolloverToNextWorkday) :
    TimeOutcome AnnulmentStatus :=
  if !optionYmdValid knowDay || !optionYmdValid requestDay then .unknown .invalidDate
  else if !hasMajorDisease || !concealedBeforeRegistration then .determined .noGround
  else
    match knowDay, requestDay with
    | none, _ => .determined .periodNotStarted
    | some _, none => .determined .notRequested
    | some k, some r =>
      if r.le k then .determined .prematureOnKnowDay
      else
        match cal.computePeriodEnd k (.years 1) .excludeStartDay policy with
        | .unknown reason => .unknown reason
        | .determined endDay =>
          .determined (if r.le endDay then .validAnnulmentRequest else .periodExpired)

/-! ## 13. Civil Code Arts. 1079 & 1082 Divorce Litigation Periods (`DivorceLitigation`) -/

/-- Exact Gregorian 2-year separation check under Civil Code Art. 1079(3)(4). -/
@[legal_model] def hasFullTwoYearSeparationExact
    (cal : StatutoryHolidayCalendar) (sepStart evalDay : Option Ymd)
    (policy : HolidayPolicy := .noRollover) : TimeOutcome Bool :=
  if !optionYmdValid sepStart || !optionYmdValid evalDay then .unknown .invalidDate
  else
    match sepStart, evalDay with
    | some s, some e =>
      match cal.computePeriodEnd s (.years 2) .excludeStartDay policy with
      | .unknown reason => .unknown reason
      | .determined twoYearEnd => .determined (twoYearEnd.le e)
    | _, _ => .determined false

/-- Exact Gregorian 1-year post-denial separation check under Civil Code Art. 1079(5). -/
@[legal_model] def hasFullOneYearPostDenialSeparationExact
    (cal : StatutoryHolidayCalendar) (sepStart evalDay : Option Ymd)
    (policy : HolidayPolicy := .noRollover) : TimeOutcome Bool :=
  if !optionYmdValid sepStart || !optionYmdValid evalDay then .unknown .invalidDate
  else
    match sepStart, evalDay with
    | some s, some e =>
      match cal.computePeriodEnd s (.years 1) .excludeStartDay policy with
      | .unknown reason => .unknown reason
      | .determined oneYearEnd => .determined (oneYearEnd.le e)
    | _, _ => .determined false

/-- Exact Gregorian husband divorce-filing bar under Civil Code Art. 1082:
1 calendar year after childbirth or 6 calendar months after pregnancy termination
(subject to wife-initiated and court-necessity exceptions). -/
@[legal_model] def isHusbandDivorceFilingBarredExact
    (cal : StatutoryHolidayCalendar)
    (filedByWife courtDeemsNecessary wifeIsPregnant : Bool)
    (childbirthDay pregnancyTerminationDay filingDay : Option Ymd)
    (policy : HolidayPolicy := .noRollover) : TimeOutcome Bool :=
  if !optionYmdValid childbirthDay || !optionYmdValid pregnancyTerminationDay || !optionYmdValid filingDay then
    .unknown .invalidDate
  else if filedByWife || courtDeemsNecessary then .determined false
  else if wifeIsPregnant then .determined true
  else
    match filingDay with
    | none => .determined false
    | some f =>
      let checkBirth : TimeOutcome Bool :=
        match childbirthDay with
        | none => .determined false
        | some b =>
          match cal.computePeriodEnd b (.years 1) .excludeStartDay policy with
          | .unknown reason => .unknown reason
          | .determined endDay => .determined (b.le f && f.le endDay)
      let checkTerm : TimeOutcome Bool :=
        match pregnancyTerminationDay with
        | none => .determined false
        | some t =>
          match cal.computePeriodEnd t (.months 6) .excludeStartDay policy with
          | .unknown reason => .unknown reason
          | .determined endDay => .determined (t.le f && f.le endDay)
      match checkBirth, checkTerm with
      | .unknown r, _ => .unknown r
      | _, .unknown r => .unknown r
      | .determined b1, .determined b2 => .determined (b1 || b2)

/-- Universal divergence theorem for Civil Code Art. 1082: for EVERY valid pregnancy-termination
date `t` and EVERY `StatutoryHolidayCalendar`, when the exact 6-month period resolves to `endDay`,
`endDay` strictly exceeds the legacy `t + 180` approximation and `isHusbandDivorceFilingBarredExact`
still bars a husband filing on `endDay`. -/
theorem art1082_six_months_bar_strictly_exceeds_180
    {cal : StatutoryHolidayCalendar} {t endDay : Ymd} {policy : HolidayPolicy}
    (ht : t.valid = true)
    (h : cal.computePeriodEnd t (.months 6) .excludeStartDay policy = .determined endDay) :
    t.toOrdinal + 180 < endDay.toOrdinal ∧
    isHusbandDivorceFilingBarredExact cal false false false none (some t) (some endDay) policy =
      .determined true := by
  have hgt := (StatutoryHolidayCalendar.six_months_strictly_exceeds_180_days h).1
  have hendV : endDay.valid = true := computePeriodEnd_valid h
  have hlt : t.lt endDay = true := (toOrdinal_lt_iff ht hendV).mp (by omega)
  refine ⟨hgt, ?_⟩
  unfold isHusbandDivorceFilingBarredExact
  simp only [optionYmdValid, ht, hendV, Bool.not_true, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte, h, Ymd.le, hlt, Bool.or_true, beq_self_eq_true, Bool.true_or, Bool.and_self]

/-! ## 14. Concrete Divergence & Regression Witnesses Across All 12 Upgraded Modules -/

/-- Concrete witnesses proving exact Gregorian + `StatutoryHolidayCalendar` divergence from
legacy hardcoded `60`/`90`/`180`/`365`/`730`/`1095`-day approximations across all 12 modules:
1. Arbitration Law (2025) Arts. 72–73: 2m = 59d (`2023-01-01 → 2023-03-01`) and 62d
   (`2024-07-01 → 2024-09-01`); 3m = 92d + National Day rollover (`2024-07-01 → 2024-10-08`);
   legacy 6m = 184d (`2024-03-11 → 2024-09-11` vs `180`d);
2. Civil Code Art. 692(2) suretyship & Property Interp Art. 11(4) preemption: 6m = 184d
   (`2024-03-11 → 2024-09-11`) vs legacy `180`d;
3. Leap-year 1-year (`2023-03-11 → 2024-03-11`, 366d vs `365`d) across Art. 318 escheat,
   Art. 462(2) possession, Art. 564(2) termination, Art. 152 duress revocation, Art. 1053(2)
   annulment, and Art. 1079(5)/1082 divorce bars;
4. Leap-year 2-year (`2023-03-11 → 2025-03-11`, 731d vs `730`d) across Art. 312 lost property,
   Art. 423(2) max mortgage, Art. 621(2) sale inspection, and Art. 1079(3)(4) separation;
5. Leap-year 3-year (`2023-03-11 → 2026-03-11`, 1,096d vs `1095`d) for Arts. 190–191 special start;
6. Art. 1082 6-month pregnancy-termination bar (`2024-03-11 → 2024-09-11`, 184d vs `180`d). -/
theorem retrospective_twelve_modules_divergence_witnesses :
    let cal := OfficialReplay.replayCalendar2024To2025
    let emptyCal := StatutoryHolidayCalendar.empty "no-rollover-only"
    -- Arithmetic replay only. The 2024 holiday fixture predates the revised Art. 72.
    ((⟨2023, 3, 1⟩ : Ymd).toOrdinal - (⟨2023, 1, 1⟩ : Ymd).toOrdinal = 59) ∧
    ((⟨2024, 9, 1⟩ : Ymd).toOrdinal - (⟨2024, 7, 1⟩ : Ymd).toOrdinal = 62) ∧
    (match setAsideWindowExactInput cal (some ⟨2024, 7, 1⟩) (some ⟨2024, 10, 8⟩) 3 .rolloverToNextWorkday with
      | .determined inp => inp.windowDays == 92 && inp.holidayExtensionDays == 7 &&
          evalSetAsideWindow inp == some .timely
      | .unknown _ => false) = true ∧
    (match adjudicationPeriodExactInput emptyCal (some ⟨2023, 1, 1⟩) (some ⟨2023, 3, 2⟩) .noRollover with
      | .determined inp => inp.adjudicationDays == 59 &&
          evalAdjudicationPeriod inp == some .overdueAdjudicationPeriod
      | .unknown _ => false) = true ∧
    -- 2. Civil Code Art. 692(2) Suretyship & Property Interp Art. 11(4) Preemption (184d vs 180d)
    effectiveGuaranteePeriodEndExact emptyCal (some ⟨2024, 3, 11⟩) .noneOrUnclear .noRollover =
      .determined (some ⟨2024, 9, 11⟩) ∧
    preemptionFallbackSixMonthEndExact emptyCal ⟨2024, 3, 11⟩ .noRollover =
      .determined ⟨2024, 9, 11⟩ ∧
    -- 3. LostPropertyAcquisition Art. 312 (731d vs 730d) & Art. 318 (366d vs 365d)
    lostPropertyRecoveryTimelyExact emptyCal (some ⟨2023, 3, 11⟩) (some ⟨2025, 3, 11⟩) .noRollover =
      .determined (some true) ∧
    evaluatePublicNoticeEscheatExact emptyCal ⟨2023, 3, 11⟩ ⟨2024, 3, 11⟩ false .noRollover =
      .determined .ownerCanStillClaim ∧
    evaluatePublicNoticeEscheat (some (⟨2023, 3, 11⟩ : Ymd).toOrdinal) (⟨2024, 3, 11⟩ : Ymd).toOrdinal false =
      .escheatedToState ∧
    -- 4. SecurityLiquidationAndLimits Art. 423(2) (731d vs 730d)
    isMaxMortgageCrystallizedByTwoYearRequestExact emptyCal ⟨2023, 3, 11⟩ ⟨2025, 3, 10⟩ ⟨2025, 3, 10⟩ .noRollover =
      .determined false ∧
    isMaxMortgageCrystallizedByTwoYearRequestExact emptyCal ⟨2023, 3, 11⟩ ⟨2025, 3, 11⟩ ⟨2025, 3, 11⟩ .noRollover =
      .determined true ∧
    -- 5. UsufructHabitationPossession Art. 462(2) (366d vs 365d)
    isPossessionRecoveryAliveExact emptyCal ⟨2023, 3, 11⟩ (some ⟨2024, 3, 11⟩) 500 .noRollover =
      .determined true ∧
    isPossessionRecoveryAlive (⟨2023, 3, 11⟩ : Ymd).toOrdinal (some (⟨2024, 3, 11⟩ : Ymd).toOrdinal) 0 = false ∧
    -- 6. ContractTermination Art. 564(2) (366d vs 365d) & SaleInspectionPeriod Art. 621(2) (731d vs 730d)
    evaluateTerminationRightPeriodExact emptyCal (some ⟨2023, 3, 11⟩) (some ⟨2024, 3, 11⟩) none .noRollover =
      .determined .alive ∧
    evaluateSaleInspectionOuterLimitExact emptyCal ⟨2023, 3, 11⟩ ⟨2025, 3, 11⟩ none false .noRollover =
      .determined .timelyNotice ∧
    -- 7. DuressRevocableWindow Art. 152 (366d vs 365d) & PrescriptionSpecialStart Arts. 190-191 (1096d vs 1095d)
    evaluateDuressRevocationExact emptyCal ⟨2022, 1, 1⟩ (some ⟨2023, 3, 11⟩) ⟨2024, 3, 11⟩ .noRollover =
      .determined .timely ∧
    specialPeriodDeadlineExact emptyCal (some ⟨2023, 3, 11⟩) .noRollover =
      .determined (some ⟨2026, 3, 11⟩) ∧
    ((⟨2026, 3, 11⟩ : Ymd).toOrdinal - (⟨2023, 3, 11⟩ : Ymd).toOrdinal = 1096) ∧
    -- 8. ConcealedIllnessMarriage Art. 1053(2) (366d vs 365d) & DivorceLitigation Arts. 1079/1082
    evaluateConcealedIllnessAnnulmentExact emptyCal true true (some ⟨2023, 3, 11⟩) (some ⟨2024, 3, 11⟩) .noRollover =
      .determined .validAnnulmentRequest ∧
    hasFullTwoYearSeparationExact emptyCal (some ⟨2023, 3, 11⟩) (some ⟨2025, 3, 10⟩) .noRollover =
      .determined false ∧
    hasFullTwoYearSeparationExact emptyCal (some ⟨2023, 3, 11⟩) (some ⟨2025, 3, 11⟩) .noRollover =
      .determined true ∧
    isHusbandDivorceFilingBarredExact emptyCal false false false none (some ⟨2024, 3, 11⟩) (some ⟨2024, 9, 11⟩) .noRollover =
      .determined true ∧
    isHusbandDivorceFilingBarred
      ⟨false, false, false, none, some (⟨2024, 3, 11⟩ : Ymd).toOrdinal, some (⟨2024, 9, 11⟩ : Ymd).toOrdinal⟩ = false ∧
    -- 9. Fail-closed invalid-date, zero-period & Art. 564(2) demand-only checks
    setAsideWindowExactInput emptyCal (some ⟨2024, 2, 30⟩) none 3 .noRollover = .unknown .invalidDate ∧
    setAsideWindowExactInput emptyCal none none 0 .noRollover = .unknown .nonPositivePeriod ∧
    effectiveGuaranteePeriodEndExact emptyCal none (.agreedEndDay ⟨2024, 2, 30⟩) .noRollover = .unknown .invalidDate ∧
    lostPropertyRecoveryTimelyExact emptyCal (some ⟨2024, 2, 30⟩) none .noRollover = .unknown .invalidDate ∧
    evaluateTerminationRightPeriodExact emptyCal (some ⟨2023, 3, 11⟩) (some ⟨2023, 6, 1⟩) (some ⟨2024, 2, 30⟩) .noRollover =
      .unknown .invalidDate ∧
    evaluateTerminationRightPeriodExact emptyCal none none none .noRollover = .determined .unexercised ∧
    evaluateTerminationRightPeriodExact emptyCal none (some ⟨2024, 5, 1⟩) (some ⟨2024, 4, 30⟩) .noRollover =
      .determined .extinguished ∧
    evaluateTerminationRightPeriodExact emptyCal none (some ⟨2024, 4, 1⟩) (some ⟨2024, 4, 30⟩) .noRollover =
      .determined .undeterminedNoStart ∧
    evaluateTerminationRightPeriodExact emptyCal none (some ⟨2024, 4, 1⟩) (some ⟨2024, 4, 30⟩)
        .noRollover (some ⟨2024, 4, 10⟩) = .determined .undeterminedNoStart ∧
    evaluateTerminationRightPeriodExact emptyCal none (some ⟨2024, 4, 1⟩) (some ⟨2024, 4, 30⟩)
        .noRollover (some ⟨2024, 4, 1⟩) = .determined .alive ∧
    evaluateTerminationRightPeriodExact emptyCal none (some ⟨2024, 4, 1⟩) (some ⟨2024, 4, 30⟩)
        .noRollover (some ⟨2024, 5, 1⟩) = .unknown .chronologyViolation ∧
    evaluateTerminationRightPeriodExact emptyCal none none none .noRollover (some ⟨2024, 2, 30⟩) =
      .unknown .invalidDate ∧
    evaluateDuressRevocationExact emptyCal ⟨2024, 3, 1⟩ (some ⟨2024, 3, 3⟩) ⟨2024, 2, 29⟩ .noRollover =
      .unknown .chronologyViolation ∧
    evaluateSaleInspectionOuterLimitExact emptyCal ⟨2023, 3, 11⟩ ⟨2023, 3, 11⟩ (some ⟨2024, 2, 30⟩) true .noRollover =
      .unknown .invalidDate ∧
    evaluateDuressRevocationExact emptyCal ⟨2020, 1, 1⟩ (some ⟨2024, 2, 30⟩) ⟨2026, 1, 1⟩ .noRollover =
      .unknown .invalidDate ∧
    isHusbandDivorceFilingBarredExact emptyCal true false false (some ⟨2024, 2, 30⟩) none none .noRollover =
      .unknown .invalidDate := by
  decide

/-! ## 15. Statutory Source Anchors & `LegalModel` Conformance Records -/

@[legal_source] def arbLaw2025Art72Source : SourceText where
  provision := ⟨.registered "cn_09_004", "2026-03-01", 72, "1"⟩
  quotation := "当事人申请撤销裁决的，应当自收到裁决书之日起三个月内提出。"

@[legal_source] def arbLaw2025Art73Source : SourceText where
  provision := ⟨.registered "cn_09_004", "2026-03-01", 73, "1"⟩
  quotation := "人民法院应当在受理撤销裁决申请之日起两个月内作出撤销裁决或者驳回申请的裁定。"

@[legal_source] def civilCodeArt692p2Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 692, "2"⟩
  quotation := "债权人与保证人可以约定保证期间，但是约定的保证期间早于主债务履行期限或者与主债务履行期限同时届满的，视为没有约定；没有约定或者约定不明确的，保证期间为主债务履行期限届满之日起六个月。"

@[legal_source] def civilCodeArt305Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 305, "1"⟩
  quotation := "按份共有人可以转让其享有的共有的不动产或者动产份额。其他共有人在同等条件下享有优先购买的权利。"

@[legal_source] def civilCodeArt312Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 312, "1"⟩
  quotation := "所有权人或者其他权利人有权追回遗失物。该遗失物通过转让被他人占有的，权利人有权向无处分权人请求损害赔偿，或者自知道或者应当知道受让人之日起二年内向受让人请求返还原物；但是，受让人通过拍卖或者向具有经营资格的经营者购得该遗失物的，权利人请求返还原物时应当支付受让人所付的费用。权利人向受让人支付所付费用后，有权向无处分权人追偿。"

@[legal_source] def civilCodeArt318Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 318, "1"⟩
  quotation := "遗失物自发布招领公告之日起一年内无人认领的，归国家所有。"

@[legal_source] def civilCodeArt423Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 423, "1"⟩
  quotation := "有下列情形之一的，抵押权人的债权确定：（一）约定的债权确定期间届满；（二）没有约定债权确定期间或者约定不明确，抵押权人或者抵押人自最高额抵押权设立之日起满二年后请求确定债权；（三）新的债权不可能发生；（四）抵押权人知道或者应当知道抵押财产被查封、扣押；（五）债务人、抵押人被宣告破产或者解散；（六）法律规定债权确定的其他情形。"

@[legal_source] def civilCodeArt462p2Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 462, "2"⟩
  quotation := "占有人返还原物的请求权，自侵占发生之日起一年内未行使的，该请求权消灭。"

@[legal_source] def civilCodeArt564p2Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 564, "2"⟩
  quotation := "法律没有规定或者当事人没有约定解除权行使期限，自解除权人知道或者应当知道解除事由之日起一年内不行使，或者经对方催告后在合理期限内不行使的，该权利消灭。"

@[legal_source] def civilCodeArt621p2Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 621, "2"⟩
  quotation := "当事人没有约定检验期限的，买受人应当在发现或者应当发现标的物的数量或者质量不符合约定的合理期限内通知出卖人。买受人在合理期限内未通知或者自收到标的物之日起二年内未通知出卖人的，视为标的物的数量或者质量符合约定；但是，对标的物有质量保证期的，适用质量保证期，不适用该二年的规定。"

@[legal_source] def civilCodeArt152p1Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 152, "1"⟩
  quotation := "有下列情形之一的，撤销权消灭：（一）当事人自知道或者应当知道撤销事由之日起一年内、重大误解的当事人自知道或者应当知道撤销事由之日起九十日内没有行使撤销权；（二）当事人受胁迫，自胁迫行为终止之日起一年内没有行使撤销权；（三）当事人知道撤销事由后明确表示或者以自己的行为表明放弃撤销权。"

@[legal_source] def civilCodeArt152p2Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 152, "2"⟩
  quotation := "当事人自民事法律行为发生之日起五年内没有行使撤销权的，撤销权消灭。"

@[legal_source] def civilCodeArt188p1Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 188, "1"⟩
  quotation := "向人民法院请求保护民事权利的诉讼时效期间为三年。法律另有规定的，依照其规定。"

@[legal_source] def civilCodeArt190Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 190, "1"⟩
  quotation := "无民事行为能力人或者限制民事行为能力人对其法定代理人的请求权的诉讼时效期间，自该法定代理终止之日起计算。"

@[legal_source] def civilCodeArt191Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 191, "1"⟩
  quotation := "未成年人遭受性侵害的损害赔偿请求权的诉讼时效期间，自受害人年满十八周岁之日起计算。"

@[legal_source] def civilCodeArt1053p2Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 1053, "2"⟩
  quotation := "请求撤销婚姻的，应当自知道或者应当知道撤销事由之日起一年内提出。"

@[legal_source] def civilCodeArt1079p3Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 1079, "3"⟩
  quotation := "有下列情形之一，调解无效的，应当准予离婚：（一）重婚或者与他人同居；（二）实施家庭暴力或者虐待、遗弃家庭成员；（三）有赌博、吸毒等恶习屡教不改；（四）因感情不和分居满二年；（五）其他导致夫妻感情破裂的情形。"

@[legal_source] def civilCodeArt1079p5Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 1079, "5"⟩
  quotation := "经人民法院判决不准离婚后，双方又分居满一年，一方再次提起离婚诉讼的，应当准予离婚。"

@[legal_source] def civilCodeArt1082Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 1082, "1"⟩
  quotation := "女方在怀孕期间、分娩后一年内或者终止妊娠后六个月内，男方不得提出离婚；但是，女方提出离婚或者人民法院认为确有必要受理男方离婚请求的除外。"

@[legal_model] def setAsideWindowExactModel :
    LegalModel (StatutoryHolidayCalendar → Option Ymd → Option Ymd → HolidayPolicy → TimeOutcome SetAsideWindowInput) :=
  ⟨{ source := arbLaw2025Art72Source, methods := [.literal, .systematic]
     conclusion := "按现行第七十二条固定使用公历三个月，结合多年度节假日历核算撤销仲裁裁决申请期限。"
     scopeNote := "仅用于已核定适用现行法的申请。旧法六个月仅在通用适配器中作对照，实体撤销事由仍由 ArbitrationAwardSetAside 判定。"
     externalFacts := ["多年度法定节假日日历表、收到裁决书之日、提出撤销申请之日。"] },
    fun cal receipt application policy => setAsideWindowExactInput cal receipt application 3 policy⟩

/-- Art. 72 (2025 revision): check the three-month model from the effective
date of the revision. This witness isolates month arithmetic from holiday rollover. -/
theorem art72_exact_three_month_boundary :
    let cal := StatutoryHolidayCalendar.empty "no-rollover-only"
    let applyOn := fun day =>
      (setAsideWindowExactModel.expected cal (some ⟨2026, 3, 1⟩) (some day) .noRollover).map evalSetAsideWindow
    applyOn ⟨2026, 3, 1⟩ = .determined (some .excludedStartOrPrior) ∧
    applyOn ⟨2026, 6, 1⟩ = .determined (some .timely) ∧
    applyOn ⟨2026, 6, 2⟩ = .determined (some .expired) := by
  decide

@[legal_model] def adjudicationPeriodExactModel :
    LegalModel (StatutoryHolidayCalendar → Option Ymd → Option Ymd → HolidayPolicy → TimeOutcome AdjudicationPeriodInput) :=
  ⟨{ source := arbLaw2025Art73Source, methods := [.literal]
     conclusion := "按公历两个月与多年度节假日历核算人民法院审理撤销裁决申请期限并适配 AdjudicationPeriodInput。"
     scopeNote := "仅核算公历两个月跨度（59–62 日）与节假日顺延，不含重新仲裁中止扣减。"
     externalFacts := ["多年度法定节假日日历表、法院受理之日、作出裁定之日。"] },
    @adjudicationPeriodExactInput⟩

@[legal_model] def suretyGuaranteeEndExactModel :
    LegalModel (StatutoryHolidayCalendar → Option Ymd → ExactGuaranteePeriodClause → HolidayPolicy → TimeOutcome (Option Ymd)) :=
  ⟨{ source := civilCodeArt692p2Source, methods := [.literal]
     conclusion := "无约定、约定不明或早于/同时于主债务届满时，保证期间按主债务履行期限届满之日起六个公历月核算。"
     scopeNote := "仅核算第 692 条第 2 款法定六个月默认保证期间，不含第 693 条行权事实判定。"
     externalFacts := ["法定节假日日历表、主债务履行期限届满日及约定保证期间条款。"] },
    @effectiveGuaranteePeriodEndExact⟩

@[legal_model] def preemptionFallbackExactModel :
    LegalModel (StatutoryHolidayCalendar → Ymd → HolidayPolicy → TimeOutcome Ymd) :=
  ⟨{ source := civilCodeArt305Source, methods := [.systematic]
     conclusion := "未通知且无法确定知情日时，按共有份额权属转移之日起六个公历月核算优先购买权最长行使期间。"
     scopeNote := "对应《民法典物权编解释（一）》第 11 条第（四）项，替代旧模型 180 日近似。"
     externalFacts := ["法定节假日日历表、共有份额权属转移之日。"] },
    @preemptionFallbackSixMonthEndExact⟩

@[legal_model] def lostPropertyRecoveryExactModel :
    LegalModel (StatutoryHolidayCalendar → Option Ymd → Option Ymd → HolidayPolicy → TimeOutcome (Option Bool)) :=
  ⟨{ source := civilCodeArt312Source, methods := [.literal]
     conclusion := "遗失物原物返还请求权按自知道或者应当知道受让人之日起二个公历年核算。"
     scopeNote := "仅核算第 312 条二年期间，不含拍卖或经营者购得费用偿还计算。"
     externalFacts := ["法定节假日日历表、权利人知情日与主张返还日。"] },
    @lostPropertyRecoveryTimelyExact⟩

@[legal_model] def publicNoticeEscheatExactModel :
    LegalModel (StatutoryHolidayCalendar → Ymd → Ymd → Bool → HolidayPolicy → TimeOutcome NoticeOutcome) :=
  ⟨{ source := civilCodeArt318Source, methods := [.literal]
     conclusion := "遗失物招领公告一年期间按公历一年（365 或 366 日）核算并支持节假日顺延。"
     scopeNote := "仅核算第 318 条一年归国家期限。"
     externalFacts := ["法定节假日日历表、发布招领公告日、核查日及认领事实。"] },
    @evaluatePublicNoticeEscheatExact⟩

@[legal_model] def maxMortgageCrystallizationExactModel :
    LegalModel (StatutoryHolidayCalendar → Ymd → Ymd → Ymd → HolidayPolicy → TimeOutcome Bool) :=
  ⟨{ source := civilCodeArt423Source, methods := [.literal]
     conclusion := "无约定债权确定期间时，最高额抵押权设立满二年按公历二年核算。"
     scopeNote := "仅核算第 423 条第（二）项满二年请求确定债权之时间门槛。"
     externalFacts := ["法定节假日日历表、最高额抵押权设立日、请求确定日与核查日。"] },
    @isMaxMortgageCrystallizedByTwoYearRequestExact⟩

@[legal_model] def possessionRecoveryExactModel :
    LegalModel (StatutoryHolidayCalendar → Ymd → Option Ymd → Nat → HolidayPolicy → TimeOutcome Bool) :=
  ⟨{ source := civilCodeArt462p2Source, methods := [.literal]
     conclusion := "占有返还原物请求权一年除斥期间按公历一年核算，且不受中止或中断影响。"
     scopeNote := "仅核算第 462 条第 2 款除斥期间，不影响所有权人第 235 条返还请求权。"
     externalFacts := ["法定节假日日历表、侵占发生日与主张返还日。"] },
    @isPossessionRecoveryAliveExact⟩

@[legal_model] def terminationPeriodExactModel :
    LegalModel (StatutoryHolidayCalendar → Option Ymd → Option Ymd → Option Ymd → HolidayPolicy → Option Ymd → TimeOutcome TerminationRightStatus) :=
  ⟨{ source := civilCodeArt564p2Source, methods := [.literal]
     conclusion := "法定解除权无约定或法定期间时，按知道或者应当知道解除事由之日起一年公历除斥期间核算，并与催告合理期限取早。"
     scopeNote := "仅核算第 564 条第 2 款期间边界。知道日与催告日均缺失时，仅凭届满日不能认定行使在期限内。"
     externalFacts := ["法定节假日日历表、知道解除事由日、催告日、催告合理期限届满日与行使日。"] },
    @evaluateTerminationRightPeriodExact⟩

@[legal_model] def saleInspectionLimitExactModel :
    LegalModel (StatutoryHolidayCalendar → Ymd → Ymd → Option Ymd → Bool → HolidayPolicy → TimeOutcome InspectionNoticeResult) :=
  ⟨{ source := civilCodeArt621p2Source, methods := [.literal]
     conclusion := "买卖合同无约定检验期限时，最长通知期限按收到标的物之日起二个公历年核算，质量保证期及出卖人恶意情形优先。"
     scopeNote := "仅核算第 621 条第 2 款二年外限与质量保证期优先规则，不含合理期限个案裁量。"
     externalFacts := ["法定节假日日历表、收到标的物日、通知日、质量保证期届满日及出卖人是否明知或应知。"] },
    @evaluateSaleInspectionOuterLimitExact⟩

@[legal_model] def duressRevocationExactModel :
    LegalModel (StatutoryHolidayCalendar → Ymd → Option Ymd → Ymd → HolidayPolicy → TimeOutcome RevocationStatus) :=
  ⟨{ source := civilCodeArt152p1Source, methods := [.literal, .systematic]
     supporting := [⟨civilCodeArt152p2Source, .relatedProvision, "第 152 条第 2 款规定自民事法律行为发生之日起五年的绝对除斥上限。"⟩]
     conclusion := "胁迫撤销权按胁迫行为终止之日起一年公历除斥期间核算，并受民事法律行为发生之日起五年公历绝对上限约束。"
     scopeNote := "仅核算第 152 条胁迫撤销一年期与五年上限，不含胁迫事实认定。"
     externalFacts := ["法定节假日日历表、民事法律行为发生日、胁迫行为终止日与撤销权行使日。"] },
    @evaluateDuressRevocationExact⟩

@[legal_model] def specialPrescriptionDeadlineExactModel :
    LegalModel (StatutoryHolidayCalendar → Option Ymd → HolidayPolicy → TimeOutcome (Option Ymd)) :=
  ⟨{ source := civilCodeArt190Source, methods := [.literal, .systematic]
     supporting := [⟨civilCodeArt188p1Source, .relatedProvision, "第 188 条第 1 款规定三年普通诉讼时效，法律另有规定的除外。"⟩,
                    ⟨civilCodeArt191Source, .relatedProvision, "第 191 条规定未成年人受性侵害损害赔偿请求权自受害人年满十八周岁之日起算。"⟩]
     conclusion := "第 190、191 条特殊起算点后的三年普通诉讼时效按公历三年（1095 或 1096 日）与节假日顺延核算。"
     scopeNote := "仅核算公历三年届满日，不含二十年最长保护期及中止中断事件序列。"
     externalFacts := ["法定节假日日历表、法定代理终止日或受害人年满十八周岁之日。"] },
    @specialPeriodDeadlineExact⟩

@[legal_model] def concealedIllnessAnnulmentExactModel :
    LegalModel (StatutoryHolidayCalendar → Bool → Bool → Option Ymd → Option Ymd → HolidayPolicy → TimeOutcome AnnulmentStatus) :=
  ⟨{ source := civilCodeArt1053p2Source, methods := [.literal]
     conclusion := "隐瞒重大疾病请求撤销婚姻的一年除斥期间按公历一年核算，始日不计入。"
     scopeNote := "仅核算第 1053 条第 2 款一年期，不含重大疾病实体医学认定。"
     externalFacts := ["法定节假日日历表、是否患有重大疾病并隐瞒、知道撤销事由日与请求撤销日。"] },
    @evaluateConcealedIllnessAnnulmentExact⟩

@[legal_model] def art1079TwoYearSeparationExactModel :
    LegalModel (StatutoryHolidayCalendar → Option Ymd → Option Ymd → HolidayPolicy → TimeOutcome Bool) :=
  ⟨{ source := civilCodeArt1079p3Source, methods := [.literal]
     conclusion := "第 1079 条第 3 款第（四）项因感情不和分居满二年按公历二年（730 或 731 日）核算。"
     scopeNote := "仅核算因感情不和分居满二年的公历门槛，不含调解无效与感情破裂综合认定。"
     externalFacts := ["法定节假日日历表、分居起算日与核查日。"] },
    @hasFullTwoYearSeparationExact⟩

@[legal_model] def art1079OneYearSeparationExactModel :
    LegalModel (StatutoryHolidayCalendar → Option Ymd → Option Ymd → HolidayPolicy → TimeOutcome Bool) :=
  ⟨{ source := civilCodeArt1079p5Source, methods := [.literal]
     conclusion := "第 1079 条第 5 款经法院判决不准离婚后双方又分居满一年按公历一年（365 或 366 日）核算。"
     scopeNote := "仅核算判决不准离婚后分居满一年的公历门槛，不含前诉判决生效及再次起诉事实认定。"
     externalFacts := ["法定节假日日历表、判决不准离婚后的分居起算日与再次起诉核查日。"] },
    @hasFullOneYearPostDenialSeparationExact⟩

@[legal_model] def art1082HusbandBarExactModel :
    LegalModel (StatutoryHolidayCalendar → Bool → Bool → Bool → Option Ymd → Option Ymd → Option Ymd → HolidayPolicy → TimeOutcome Bool) :=
  ⟨{ source := civilCodeArt1082Source, methods := [.literal]
     conclusion := "第 1082 条分娩后一年内按公历一年核算，终止妊娠后六个月内按公历六个月核算，并保留女方起诉与法院认为确有必要两项例外。"
     scopeNote := "仅核算第 1082 条期限边界，不替代法院对确有必要受理的裁量。"
     externalFacts := ["法定节假日日历表、是否女方起诉、法院是否认为确有必要、怀孕/分娩/终止妊娠日及男方起诉日。"] },
    @isHusbandDivorceFilingBarredExact⟩

end CnLaw.Semantics.ExactPeriodRetrospectiveBridge
