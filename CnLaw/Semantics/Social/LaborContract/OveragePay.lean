import Std

/-! 超龄劳动者基本权益保障暂行规定（五部门令第56号，2026-07-01施行）
第2、10–12、23、24条。https://www.cncaprc.gov.cn/xwllxw/771633.jhtml
Amounts are comparable fen for one complete month without deductions.
Coverage facts, rate calculations and payment records are externally verified.
-/

namespace CnLaw.Semantics.OveragePay

structure Scope where
  year : Nat
  month : Nat
  article2 : Bool
  flexibleDeferral : Bool
  noDeductions : Bool

def eligible (s : Scope) (priorMonths : Nat) : Bool :=
  decide (1 ≤ s.month ∧ s.month ≤ 12 ∧
    2026 * 12 + 7 + priorMonths ≤ s.year * 12 + s.month) &&
    s.article2 && !s.flexibleDeferral && s.noDeductions

structure Terms where
  amountSpecified : Bool
  rateSpecified : Bool
  cycleSpecified : Bool
  timeSpecified : Bool
  methodSpecified : Bool

/-- Clarity of the listed terms alone, independent of actual payment. -/
def specified (t : Terms) : Bool :=
  (t.amountSpecified || t.rateSpecified) && t.cycleSpecified &&
    t.timeSpecified && t.methodSpecified

structure Ledger where
  terms : Terms
  normalWork : Bool
  localMinimum : Nat
  agreedDue : Option Nat
  moneyToWorker : Nat
  /-- None means no substitution. Some zero includes unpriced goods. -/
  substitute : Option Nat
  /-- Counts of monetary payments in consecutive covered months ending in the review month. -/
  firstCount : Nat
  remainingCounts : List Nat

structure Report where
  termsSpecified : Bool
  substitution : Bool
  minimumGap : Option Nat
  agreedGap : Option Nat
  monthly : Bool
  deriving DecidableEq

def assess (l : Ledger) : Report :=
  ⟨specified l.terms, l.substitute.isSome,
   if l.normalWork then some (l.localMinimum - l.moneyToWorker) else none,
   l.agreedDue.map (· - l.moneyToWorker),
   (l.firstCount :: l.remainingCounts).all (· > 0)⟩

def check (s : Scope) (l : Ledger) : Option Report :=
  if eligible s l.remainingCounts.length && (l.localMinimum > 0) then some (assess l) else none

theorem accepted_iff (s : Scope) (l : Ledger) :
    check s l = some (assess l) ↔
      1 ≤ s.month ∧ s.month ≤ 12 ∧ 2026 * 12 + 7 + l.remainingCounts.length ≤ s.year * 12 + s.month ∧
      s.article2 = true ∧ s.flexibleDeferral = false ∧ s.noDeductions = true ∧
      0 < l.localMinimum := by
  cases ha : s.article2 <;> cases hf : s.flexibleDeferral <;> cases hd : s.noDeductions <;>
    simp [check, eligible, ha, hf, hd, and_assoc]
  omega

theorem rejected_iff (s : Scope) (l : Ledger) :
    check s l = none ↔ eligible s l.remainingCounts.length = false ∨ l.localMinimum = 0 := by
  cases h : eligible s l.remainingCounts.length <;> simp [check, h]

theorem specified_iff (l : Ledger) :
    (assess l).termsSpecified = true ↔
      (l.terms.amountSpecified = true ∨ l.terms.rateSpecified = true) ∧
      l.terms.cycleSpecified = true ∧ l.terms.timeSpecified = true ∧
      l.terms.methodSpecified = true := by
  simp [assess, specified, and_assoc]

theorem monthly_iff (l : Ledger) :
    (assess l).monthly = true ↔ 0 ∉ l.firstCount :: l.remainingCounts := by
  simp [assess, List.all_eq_true, Nat.pos_iff_ne_zero]
  grind

theorem substitution_iff (l : Ledger) :
    (assess l).substitution = true ↔ l.substitute ≠ none := by
  cases h : l.substitute <;> simp [assess, h]

theorem substitute_never_credited (l : Ledger) (v : Option Nat) :
    assess { l with substitute := v } =
      { assess l with substitution := v.isSome } := rfl

theorem minimum_unassessed_iff (l : Ledger) :
    (assess l).minimumGap = none ↔ l.normalWork = false := by
  simp [assess]

theorem agreed_unassessed_iff (l : Ledger) :
    (assess l).agreedGap = none ↔ l.agreedDue = none := by
  simp [assess]

theorem minimum_met_iff (l : Ledger) :
    (assess l).minimumGap = some 0 ↔
      l.normalWork = true ∧ l.localMinimum ≤ l.moneyToWorker := by
  simp [assess, Nat.sub_eq_zero_iff_le]

theorem agreement_met_iff (l : Ledger) (due : Nat) (h : l.agreedDue = some due) :
    (assess l).agreedGap = some 0 ↔ due ≤ l.moneyToWorker := by
  simp [assess, h, Nat.sub_eq_zero_iff_le]

/-- The least further monetary amount meeting both thresholds. -/
theorem top_up_iff (l : Ledger) (due extra : Nat) (hn : l.normalWork = true)
    (hd : l.agreedDue = some due) :
    let paid := assess { l with moneyToWorker := l.moneyToWorker + extra }
    paid.minimumGap = some 0 ∧ paid.agreedGap = some 0 ↔
      max (l.localMinimum - l.moneyToWorker) (due - l.moneyToWorker) ≤ extra := by
  simp [assess, hn, hd]
  omega

theorem both_short (l : Ledger) (due : Nat) (hn : l.normalWork = true)
    (hd : l.agreedDue = some due) (hm : l.moneyToWorker < l.localMinimum)
    (ha : l.moneyToWorker < due) :
    ∃ m a, (assess l).minimumGap = some m ∧ (assess l).agreedGap = some a ∧
      0 < m ∧ 0 < a ∧ l.moneyToWorker + m = l.localMinimum ∧ l.moneyToWorker + a = due := by
  refine ⟨l.localMinimum - l.moneyToWorker, due - l.moneyToWorker, ?_⟩
  simp [assess, hn, hd]
  omega

private def august : Ledger :=
  ⟨⟨true, false, true, true, true⟩, true, 250000, some 300000, 240000, some 60000, 1, []⟩

theorem effective_month :
    check ⟨2026, 6, true, false, true⟩ august = none ∧
    check ⟨2026, 7, true, false, true⟩ august ≠ none := by decide

theorem crossing_effective_month :
    check ⟨2026, 7, true, false, true⟩
      { august with firstCount := 0, remainingCounts := [1] } = none := by decide

theorem august_vouchers :
    check ⟨2026, 8, true, false, true⟩ august =
      some ⟨true, true, some 10000, some 60000, true⟩ := by decide

theorem quarterly_settlement :
    check ⟨2026, 9, true, false, true⟩
      { august with
        moneyToWorker := 300000, substitute := none
        firstCount := 0, remainingCounts := [0, 1] } =
      some ⟨true, false, some 0, some 0, false⟩ := by decide

end CnLaw.Semantics.OveragePay
