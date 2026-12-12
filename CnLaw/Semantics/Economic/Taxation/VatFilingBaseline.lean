import Std

/-! PRC VAT Law arts. 30 and 38 (effective 2026-01-01).
https://zhejiang.chinatax.gov.cn/art/2024/12/26/art_25716_84101.html
Caller has independently established the date of liability and the applicable full
calendar period; no inference of either. Domestic tax-authority filing only;
no customs, short cycles, per-transaction cases or actual holiday-adjusted deadlines. -/
namespace CnLaw.Semantics.VatFilingBaseline

structure Date where
  year : Nat
  month : Nat
  day : Nat
  deriving Repr, DecidableEq

inductive Basis where
  | confirmedDomesticMonth | confirmedDomesticQuarter | unknown | unsupported
  deriving Repr, DecidableEq

structure Baseline where
  firstDay : Date
  lastDay : Date
  unadjustedFilingLimit : Date
  deriving Repr, DecidableEq

def daysInMonth (y m : Nat) : Nat :=
  match m with
  | 2 => if y % 400 = 0 ∨ (y % 4 = 0 ∧ y % 100 ≠ 0) then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | _ => 0

def eligible (d : Date) : Bool :=
  decide (2026 ≤ d.year ∧ 1 ≤ d.month ∧ d.month ≤ 12 ∧ 1 ≤ d.day ∧
    d.day ≤ daysInMonth d.year d.month)

private def window (y first last : Nat) : Baseline :=
  ⟨⟨y, first, 1⟩, ⟨y, last, daysInMonth y last⟩,
   ⟨if last = 12 then y + 1 else y, if last = 12 then 1 else last + 1, 15⟩⟩

def baseline (b : Basis) (d : Date) : Option Baseline :=
  if eligible d then
    match b with
    | .confirmedDomesticMonth => some (window d.year d.month d.month)
    | .confirmedDomesticQuarter =>
      let start := 3 * ((d.month - 1) / 3) + 1
      some (window d.year start (start + 2))
    | .unknown | .unsupported => none
  else none

theorem invalid_refused (b : Basis) (d : Date) (h : eligible d = false) :
    baseline b d = none := by simp [baseline, h]

theorem unknown_refused (d : Date) : baseline .unknown d = none := by simp [baseline]

theorem unsupported_refused (d : Date) : baseline .unsupported d = none := by simp [baseline]

theorem accepted_iff (b : Basis) (d : Date) :
    (baseline b d).isSome = true ↔ eligible d = true ∧
      (b = .confirmedDomesticMonth ∨ b = .confirmedDomesticQuarter) := by
  cases b <;> cases h : eligible d <;> simp [baseline, h]

theorem nominal_day_fifteen (b : Basis) (d : Date) (r : Baseline)
    (h : baseline b d = some r) : r.unadjustedFilingLimit.day = 15 := by
  cases b <;> cases e : eligible d <;> simp [baseline, e] at h <;> subst r <;> rfl

/-- An accepted period contains the input month, within the same year. -/
theorem period_contains_input_month (b : Basis) (d : Date) (r : Baseline)
    (h : baseline b d = some r) :
    r.firstDay.year = d.year ∧ r.lastDay.year = d.year ∧
      r.firstDay.month ≤ d.month ∧ d.month ≤ r.lastDay.month := by
  cases e : eligible d <;> cases b <;> simp [baseline, e] at h
  · subst r
    simp [window]
  · subst r
    have hm : 1 ≤ d.month := (of_decide_eq_true e).2.1
    simp only [window, true_and]
    omega

/-- The nominal filing month immediately follows the period end, including December. -/
theorem nominal_next_month (b : Basis) (d : Date) (r : Baseline)
    (h : baseline b d = some r) :
    (r.unadjustedFilingLimit.year, r.unadjustedFilingLimit.month) =
      (if r.lastDay.month = 12 then (r.lastDay.year + 1, 1)
       else (r.lastDay.year, r.lastDay.month + 1)) := by
  cases e : eligible d <;> cases b <;> simp [baseline, e] at h <;> subst r <;>
    simp [window] <;> split <;> simp_all

-- Public entry-point regressions; dates in each period, not dates of filing.
example : baseline .confirmedDomesticMonth ⟨2028,2,29⟩ =
    some ⟨⟨2028,2,1⟩,⟨2028,2,29⟩,⟨2028,3,15⟩⟩ := by decide
example : baseline .confirmedDomesticMonth ⟨2100,2,28⟩ =
    some ⟨⟨2100,2,1⟩,⟨2100,2,28⟩,⟨2100,3,15⟩⟩ := by decide
example : baseline .confirmedDomesticMonth ⟨2100,2,29⟩ = none := by decide
example : baseline .confirmedDomesticMonth ⟨2400,2,29⟩ =
    some ⟨⟨2400,2,1⟩,⟨2400,2,29⟩,⟨2400,3,15⟩⟩ := by decide
example : baseline .confirmedDomesticMonth ⟨2026,12,1⟩ =
    some ⟨⟨2026,12,1⟩,⟨2026,12,31⟩,⟨2027,1,15⟩⟩ := by decide
example : baseline .confirmedDomesticQuarter ⟨2026,10,1⟩ =
    some ⟨⟨2026,10,1⟩,⟨2026,12,31⟩,⟨2027,1,15⟩⟩ := by decide
example : baseline .confirmedDomesticQuarter ⟨2028,2,29⟩ =
    some ⟨⟨2028,1,1⟩,⟨2028,3,31⟩,⟨2028,4,15⟩⟩ := by decide
example : baseline .confirmedDomesticQuarter ⟨2026,4,1⟩ =
    some ⟨⟨2026,4,1⟩,⟨2026,6,30⟩,⟨2026,7,15⟩⟩ := by decide
example : baseline .confirmedDomesticQuarter ⟨2025,12,31⟩ = none := by decide
example : baseline .confirmedDomesticMonth ⟨2026,4,31⟩ = none := by decide
example : baseline .unknown ⟨2026,1,1⟩ = none := by decide

-- Q1 2026: April 15 is deliberately *not* a finding of lateness; the
-- published national tax calendar moved the actual deadline to April 20.
example : baseline .confirmedDomesticQuarter ⟨2026,3,31⟩ =
    some ⟨⟨2026,1,1⟩,⟨2026,3,31⟩,⟨2026,4,15⟩⟩ := by decide
example : baseline .confirmedDomesticQuarter ⟨2026,12,31⟩ =
    some ⟨⟨2026,10,1⟩,⟨2026,12,31⟩,⟨2027,1,15⟩⟩ := by decide
example : baseline .confirmedDomesticQuarter ⟨2027,1,1⟩ =
    some ⟨⟨2027,1,1⟩,⟨2027,3,31⟩,⟨2027,4,15⟩⟩ := by decide


end CnLaw.Semantics.VatFilingBaseline
