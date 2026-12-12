import CnLaw.Kernel.Basic

/-!
《医疗保障基金使用监督管理条例》（国务院令第735号）第30条第2款。
按国家医保局令第7号第18、19条自2026年4月1日起的口径，仅处理参保人员。
-/
namespace CnLaw.Semantics.MedicalFundInvestigation

/-- 同一次调查。前两项是拟要求暂停时的认定，后两项记录截至费用发生时的事实。 -/
structure Investigation where
  suspected : Bool
  refusalEstablished : Bool
  requestedByAuthority : Bool
  cooperationResumed : Bool

/-- 行政部门有权提出要求。拒不配合由外部依细则第18条认定。 -/
def mayRequest (c : Investigation) : Bool :=
  c.suspected && c.refusalEstablished

/-- 经办机构依要求暂停基金应付部分的联网结算，至配合时止。 -/
def suspendAtExpense (c : Investigation) : Bool :=
  mayRequest c && c.requestedByAuthority && !c.cooperationResumed

theorem permission_iff (c : Investigation) :
    mayRequest c = true ↔ c.suspected = true ∧ c.refusalEstablished = true := by
  simp [mayRequest]

theorem suspension_iff (c : Investigation) :
    suspendAtExpense c = true ↔ c.suspected = true ∧ c.refusalEstablished = true ∧
      c.requestedByAuthority = true ∧ c.cooperationResumed = false := by
  simp [suspendAtExpense, mayRequest, and_assoc]

theorem cooperation_ends_suspension (c : Investigation) :
    suspendAtExpense { c with cooperationResumed := true } = false := by
  simp [suspendAtExpense]

/-- 独立于事后核定，暂停期内全额垫付。 -/
def advance (c : Investigation) (bill : Nat) : Option Nat :=
  if suspendAtExpense c then some bill else none

theorem advance_iff (c : Investigation) (bill paid : Nat) :
    advance c bill = some paid ↔ suspendAtExpense c = true ∧ bill = paid := by
  simp [advance]

theorem no_advance_iff (c : Investigation) (bill : Nat) :
    advance c bill = none ↔ suspendAtExpense c = false := by
  simp [advance]

/-- 调查结果与事后核定的可报销金额（分）。 -/
inductive Finding where
  | pending
  | fraud
  | cleared (eligibleFen : Nat)

inductive Route where
  | awaitingFinding
  | article41
  | manualClaim (eligibleFen : Nat)
  deriving Repr, DecidableEq

/-- 固定费用发生时的暂停状态。后续配合不改变既往全额垫付义务。
    外层无结果表示不属本款暂停期费用，或核定额超过费用。 -/
def assess (c : Investigation) (bill : Nat) (finding : Finding) : Option (Nat × Route) :=
  match advance c bill with
  | none => none
  | some amount =>
    match finding with
    | .pending => some (amount, .awaitingFinding)
    | .fraud => some (amount, .article41)
    | .cleared eligible =>
      if eligible ≤ bill then some (amount, .manualClaim eligible) else none

theorem none_iff (c : Investigation) (bill : Nat) (f : Finding) :
    assess c bill f = none ↔ suspendAtExpense c = false ∨
      ∃ n, f = .cleared n ∧ bill < n := by
  cases f <;> cases h : suspendAtExpense c <;> simp [assess, advance, h]

theorem full_advance (c : Investigation) (bill paid : Nat) (f : Finding) (r : Route)
    (h : assess c bill f = some (paid, r)) :
    suspendAtExpense c = true ∧ paid = bill := by
  unfold assess advance at h
  cases hs : suspendAtExpense c <;> simp [hs] at h
  constructor
  · rfl
  split at h <;> grind

theorem pending_iff (c : Investigation) (bill : Nat) (f : Finding) :
    assess c bill f = some (bill, .awaitingFinding) ↔
      suspendAtExpense c = true ∧ f = .pending := by
  cases f <;> cases h : suspendAtExpense c <;> simp [assess, advance, h] <;> split <;> simp

theorem fraud_iff (c : Investigation) (bill : Nat) (f : Finding) :
    assess c bill f = some (bill, .article41) ↔
      suspendAtExpense c = true ∧ f = .fraud := by
  cases f <;> cases h : suspendAtExpense c <;> simp [assess, advance, h] <;> split <;> simp

theorem manual_claim_iff (c : Investigation) (bill n : Nat) (f : Finding) :
    assess c bill f = some (bill, .manualClaim n) ↔
      suspendAtExpense c = true ∧ f = .cleared n ∧ n ≤ bill := by
  cases f <;> cases h : suspendAtExpense c <;> simp [assess, advance, h]
  grind

theorem zero_eligible (c : Investigation) (bill : Nat) (h : suspendAtExpense c = true) :
    assess c bill (.cleared 0) = some (bill, .manualClaim 0) := by
  simp [assess, advance, h]

theorem exact_bill (c : Investigation) (bill : Nat) (h : suspendAtExpense c = true) :
    assess c bill (.cleared bill) = some (bill, .manualClaim bill) := by
  simp [assess, advance, h]

theorem one_fen_over (c : Investigation) (bill : Nat) :
    assess c bill (.cleared (bill + 1)) = none := by
  simp [none_iff]

def exampleResult := assess ⟨true, true, true, false⟩ 300000 (.cleared 200000)

theorem example_amounts : exampleResult = some (300000, .manualClaim 200000) := by
  rfl

end CnLaw.Semantics.MedicalFundInvestigation
