import Init

/-! Post-employment competition restrictions. The scope, performance and validity of
the covenant are findings of fact/law supplied by the caller. The Shanghai result is
a case-specific use of the national fallback after the amount clause was set aside. -/
namespace CnLaw.Semantics.NoncompeteCompensation

inductive Regime where
  | national | shenzhenTechnicalSecrets
  deriving DecidableEq, Repr

/-- Absent means the parties did not agree to post-employment compensation.
An agreement to compensate whose rate or effectiveness is disputed needs adjudication. -/
inductive AmountClause where
  | absent | valid (monthlyFen : Nat) | setAsideWithFallback | awaitingDecision
  deriving DecidableEq, Repr

/-- Amount in units of 1/120 fen. Given total wages in fen for the twelve
preceding months, 30% of the exact average is 3 × total in these units. Half
of the same average is 5 × total. No intermediate rounding is needed. -/
def monthly (regime : Regime) (clause : AmountClause) (twelveMonthFen localMinimumFen : Nat) :
    Option Nat :=
  match regime, clause with
  | _, .awaitingDecision => none
  | .national, .valid fen => some (fen * 120)
  | .national, .absent | .national, .setAsideWithFallback =>
      some (max (3 * twelveMonthFen) (localMinimumFen * 120))
  | .shenzhenTechnicalSecrets, .valid fen => some (max (5 * twelveMonthFen) (fen * 120))
  | .shenzhenTechnicalSecrets, .absent | .shenzhenTechnicalSecrets, .setAsideWithFallback =>
      some (5 * twelveMonthFen)

inductive Claim where
  | outsideScope | unestablished | due (units : Nat)
  deriving DecidableEq, Repr

/-- One completed month, valid applicable restriction, discharged obligation and
payment requested, with any special arrangements already resolved under Art. 37. -/
def compensationClaim (applicable performed requested : Bool) (regime : Regime)
    (clause : AmountClause) (annual minimum : Nat) : Claim :=
  if applicable && performed && requested then
    match monthly regime clause annual minimum with
    | some a => .due a
    | none => .unestablished
  else .outsideScope

/-- Positive arrears per completed and qualifying month. A zero entry represents
a wholly unpaid month. Any separate claim for excess payments is outside this sum. -/
def periodShortfall (due : Nat) (paidFen : List Nat) : Nat :=
  (paidFen.map (fun paid => due - paid * 120)).sum

/-- Art. 38. An agreed post-employment restriction and compensation and a
three-month nonpayment attributable to the employer support the worker's request. -/
def article38Request (agreedAfterExit employerCaused : Bool) (unpaidMonths : Nat) : Bool :=
  agreedAfterExit && employerCaused && decide (3 ≤ unpaidMonths)

theorem national_fallback (annual minimum : Nat) :
    monthly .national .absent annual minimum = some (max (3 * annual) (minimum * 120)) :=
  rfl

theorem national_valid_amount (agreed annual minimum : Nat) :
    monthly .national (.valid agreed) annual minimum = some (agreed * 120) := rfl

theorem unresolved_amount (regime : Regime) (annual minimum : Nat) :
    monthly regime .awaitingDecision annual minimum = none := by cases regime <;> rfl

theorem fallback_after_finding (regime : Regime) (annual minimum : Nat) :
    monthly regime .setAsideWithFallback annual minimum = monthly regime .absent annual minimum := by
  cases regime <;> rfl

theorem shenzhen_floor (annual minimum agreed : Nat) :
    monthly .shenzhenTechnicalSecrets (.valid agreed) annual minimum =
      some (max (5 * annual) (agreed * 120)) ∧
    monthly .shenzhenTechnicalSecrets .absent annual minimum = some (5 * annual) := ⟨rfl, rfl⟩

theorem claim_due_iff (a p q : Bool) (r : Regime) (c : AmountClause) (w m n : Nat) :
    compensationClaim a p q r c w m = .due n ↔
    a = true ∧ p = true ∧ q = true ∧ monthly r c w m = some n := by
  cases a <;> cases p <;> cases q <;> simp [compensationClaim]
  cases monthly r c w m <;> simp

theorem equal_months (due paid months : Nat) :
    periodShortfall due (List.replicate months paid) = months * (due - paid * 120) := by
  induction months with
  | zero => simp [periodShortfall]
  | succ n ih => simp_all [periodShortfall, List.replicate_succ, Nat.succ_mul, Nat.add_comm]

theorem unresolved_or_outside_iff (a p q : Bool) (r : Regime) (c : AmountClause) (w m : Nat) :
    (compensationClaim a p q r c w m = .outsideScope ↔ (a && p && q) = false) ∧
    (compensationClaim a p q r c w m = .unestablished ↔
      (a && p && q) = true ∧ c = .awaitingDecision) := by
  cases a <;> cases p <;> cases q <;> cases r <;> cases c <;> simp [compensationClaim, monthly]

theorem release_request_iff (agreed cause : Bool) (months : Nat) :
    article38Request agreed cause months = true ↔ agreed = true ∧ cause = true ∧ 3 ≤ months := by
  simp [article38Request, and_assoc]

/-- (2023) Hu 02 Min Zhong 6942. August 2021 through June 2022 only. -/
theorem shanghai_eleven_months :
    monthly .national .setAsideWithFallback 54000000 259000 = some (1350000 * 120) ∧
    periodShortfall (1350000 * 120) (List.replicate 11 259000) = 12001000 * 120 ∧
    periodShortfall (1350000 * 120) [0] = 1350000 * 120 := by decide

theorem exact_boundaries :
    monthly .national .absent 39 1 = some 120 ∧
    monthly .national .absent 40 1 = some 120 ∧
    monthly .national .absent 41 1 = some 123 ∧
    monthly .shenzhenTechnicalSecrets (.valid 99) 2400 0 = some 12000 ∧
    monthly .shenzhenTechnicalSecrets (.valid 100) 2400 0 = some 12000 ∧
    monthly .shenzhenTechnicalSecrets (.valid 101) 2400 0 = some 12120 ∧
    article38Request true true 2 = false ∧ article38Request true true 3 = true := by decide

end CnLaw.Semantics.NoncompeteCompensation
