import CnLaw.Kernel.StatutoryHolidayCalendar
import CnLaw.Kernel.LegalModel.Attributes

/-!
# CnLaw.Semantics.Shared.GregorianPeriodBounds

Kernel-only proleptic Gregorian calendar span bounds and optional-date validation helpers
shared by topic-level exact-period adapters (`#2260`).

This module depends **only** on `CnLaw.Kernel.*` and imports zero department-specific modules.
-/

namespace CnLaw.Semantics.ExactPeriodRetrospectiveBridge

open CnLaw.TimePeriod

/-! ## Universal 2-Month and 3-Year Gregorian Calendar Span Bounds -/

@[legal_auxiliary "自然数最小值等价展开引理"]
private theorem nat_min_eq_min_ret (a b : Nat) : Nat.min a b = min a b := rfl

@[legal_auxiliary "年天数与闰年布尔值展开引理"]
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
def optionYmdValid : Option Ymd → Bool
  | none => true
  | some d => d.valid

/-- Equivalence between `Ymd.le` and ordinal comparison `≤` on valid dates. -/
@[legal_auxiliary "公历日期小于等于与序数小于等于等价引理"]
theorem ymd_le_iff_toOrdinal_le {a b : Ymd} (ha : a.valid = true) (hb : b.valid = true) :
    a.le b = true ↔ a.toOrdinal ≤ b.toOrdinal := by
  unfold Ymd.le
  simp only [Bool.or_eq_true, beq_iff_eq, ← toOrdinal_lt_iff ha hb]
  constructor
  · rintro (rfl | h)
    · exact Nat.le_refl _
    · exact Nat.le_of_lt h
  · intro h
    rcases Nat.lt_or_eq_of_le h with hlt | heq
    · exact Or.inr hlt
    · exact Or.inl (toOrdinal_inj ha hb heq)

end CnLaw.Semantics.ExactPeriodRetrospectiveBridge
