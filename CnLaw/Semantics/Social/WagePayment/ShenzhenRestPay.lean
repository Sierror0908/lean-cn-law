import Init

/-!
《深圳市员工工资支付条例》第四次修正（修改决定自 2025-12-05 公布施行）
https://www.sz.gov.cn/zfgb/2026/gb1402/content/post_12621646.html

第二十六条　实行综合计算工时制度的员工，在综合计算工时周期内，实际工作时间达到正常工作时间后的休息期间，用人单位应当视为提供正常劳动并支付工资。

Only the duty under Art. 26 is tested. Continued work (Art. 19) is outside the domain.
-/
namespace CnLaw.Semantics.ShenzhenRestPay

/-- All times are exact counts of the same unit, e.g. minutes. Offsets start at
the beginning of one cycle. The caller establishes the facts, including Art. 2
coverage, lawful application of the regime and classification as rest. -/
structure Rest where
  covered : Bool
  comprehensive : Bool
  cycleLength : Nat
  /-- Cycle total established under Art. 58(1), supplied independently. -/
  normal : Nat
  /-- Actual work in this cycle strictly before the rest starts. -/
  worked : Nat
  start : Nat
  /-- Exclusive end of the rest interval. -/
  stop : Nat

inductive Result where
  | invalid
  | noConclusion
  | deemNormalAndPay
  deriving DecidableEq, Repr

/-- Reject inconsistent time records and unsplit cross-cycle intervals.
A positive normal total is a modeling prerequisite. -/
def assess (r : Rest) : Result :=
  if r.normal = 0 ∨ r.cycleLength < r.normal ∨ r.start < r.worked ∨
      r.stop ≤ r.start ∨ r.cycleLength < r.stop then .invalid
  else if r.covered && r.comprehensive && decide (r.normal ≤ r.worked) then
    .deemNormalAndPay
  else .noConclusion

theorem invalid_iff (r : Rest) :
    assess r = .invalid ↔ r.normal = 0 ∨ r.cycleLength < r.normal ∨
      r.start < r.worked ∨ r.stop ≤ r.start ∨ r.cycleLength < r.stop := by
  unfold assess
  grind

theorem duty_iff (r : Rest) :
    assess r = .deemNormalAndPay ↔ r.covered = true ∧ r.comprehensive = true ∧
      0 < r.normal ∧ r.normal ≤ r.worked ∧ r.worked ≤ r.start ∧
      r.start < r.stop ∧ r.stop ≤ r.cycleLength := by
  unfold assess
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  grind

theorem noConclusion_iff (r : Rest) :
    assess r = .noConclusion ↔
      (0 < r.normal ∧ r.normal ≤ r.cycleLength ∧ r.worked ≤ r.start ∧
        r.start < r.stop ∧ r.stop ≤ r.cycleLength) ∧
      (r.covered = false ∨ r.comprehensive = false ∨ r.worked < r.normal) := by
  unfold assess
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  grind

/-- One unit short, exactly at the threshold, or above it, including rest
that ends exactly at the cycle boundary. -/
theorem threshold (n s e c : Nat) (hn : 0 < n) (hs : n ≤ s)
    (he : s < e) (hc : e ≤ c) :
    assess ⟨true, true, c, n, n - 1, s, e⟩ = .noConclusion ∧
    ∀ w, n ≤ w → w ≤ s →
      assess ⟨true, true, c, n, w, s, e⟩ = .deemNormalAndPay := by
  simp only [noConclusion_iff, duty_iff]
  grind

-- Hours, with a 24-hour rest at the end of a 28-day cycle.
example : assess ⟨true, true, 672, 160, 160, 648, 672⟩ = .deemNormalAndPay := by decide
example : assess ⟨true, true, 672, 160, 159, 648, 672⟩ = .noConclusion := by decide

end CnLaw.Semantics.ShenzhenRestPay
