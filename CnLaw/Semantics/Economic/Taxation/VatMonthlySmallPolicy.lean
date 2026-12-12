import Std

/-! Closed, conditional 2026–27 monthly case. A confirmation is an externally established
fact, never inferred from a turnover or an invoice. Not a return or settlement calculator. -/
namespace CnLaw.Semantics.VatMonthlySmallPolicy
inductive Period | month | quarter | transaction deriving DecidableEq, Repr
structure Case where
  year : Nat
  month : Nat
  period : Period
  /-- Each field must be affirmatively established, including absence of even partial waiver. -/
  oneTaxpayer : Option Bool
  completePeriod : Option Bool
  confirmedSmallSimplified : Option Bool
  onlyOrdinaryDomesticEligibleGoods : Option Bool
  /-- No other relief, special base, excluded transactions, prepayment or adjustments. -/
  noOtherRules : Option Bool
  noExemptionWaiver : Option Bool
  noReductionWaiver : Option Bool
  /-- Complete monthly VAT-exclusive nonnegative sales in fen. -/
  netSalesFen : Option Nat
  deriving DecidableEq, Repr

def InScope (c : Case) : Prop :=
  (c.year = 2026 ∨ c.year = 2027) ∧ 1 ≤ c.month ∧ c.month ≤ 12 ∧ c.period = .month ∧
  c.oneTaxpayer = some true ∧ c.completePeriod = some true ∧
  c.confirmedSmallSimplified = some true ∧ c.onlyOrdinaryDomesticEligibleGoods = some true ∧
  c.noOtherRules = some true ∧ c.noExemptionWaiver = some true ∧ c.noReductionWaiver = some true
instance (c : Case) : Decidable (InScope c) := by unfold InScope; infer_instance

inductive Outcome
  | exempt
  /-- Exact 1% amount, denominated in hundredths of a fen. -/
  | reduced (hundredthsOfFen : Nat)
  deriving DecidableEq, Repr

def classify (s : Nat) : Outcome := if s < 10000000 then .exempt else .reduced s

def select (c : Case) : Option Outcome :=
  if InScope c then c.netSalesFen.map classify else none

def Outcome.exactFen? : Outcome → Option Nat
  | .exempt => some 0
  | .reduced t => if t % 100 = 0 then some (t / 100) else none

theorem select_none_iff (c : Case) : select c = none ↔ ¬ InScope c ∨ c.netSalesFen = none := by
  by_cases h : InScope c <;> simp [select, h]

theorem below_exempt_iff (s : Nat) : classify s = .exempt ↔ s < 10000000 := by
  unfold classify; split <;> simp_all

theorem full_base_iff (s t : Nat) : classify s = .reduced t ↔ 10000000 ≤ s ∧ t = s := by
  unfold classify; split <;> simp_all <;> omega

theorem reduced_exact_iff (s f : Nat) :
    (Outcome.reduced s).exactFen? = some f ↔ 100 * f = s := by
  unfold Outcome.exactFen?; split <;> simp_all <;> omega

theorem reduced_fractional_iff (s : Nat) :
    (Outcome.reduced s).exactFen? = none ↔ s % 100 ≠ 0 := by
  unfold Outcome.exactFen?; split <;> simp_all

private def sample (s : Nat) : Case :=
  ⟨2026, 12, .month, some true, some true, some true, some true, some true,
    some true, some true, some s⟩
example : select (sample 9999999) = some .exempt := by decide
example : select (sample 10000000) = some (.reduced 10000000) ∧
    ((select (sample 10000000)).bind Outcome.exactFen?) = some 100000 := by decide
example : select (sample 10000001) = some (.reduced 10000001) ∧
    (Outcome.reduced 10000001).exactFen? = none := by decide
example : select {sample 1 with noExemptionWaiver := none} = none ∧
    select {sample 1 with noReductionWaiver := some false} = none ∧
    select {sample 1 with confirmedSmallSimplified := none} = none := by decide
example : select {sample 0 with period := .quarter} = none ∧
    select {sample 0 with netSalesFen := none} = none ∧
    select {sample 0 with year := 2028} = none ∧
    select {sample 0 with month := 13} = none := by decide

end CnLaw.Semantics.VatMonthlySmallPolicy
