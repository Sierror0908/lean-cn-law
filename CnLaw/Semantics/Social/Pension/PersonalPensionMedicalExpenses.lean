import CnLaw.Generated.Social.PersonalPensionWithdrawalNotice
import Std.Time.Date.PlainDate

/-!
人社部发〔2025〕39号第一条第（四）项。只评估医保费用事由，不裁定领取申请。
经办核定的十二个月起日、适用省级统计基准及完整去重账单属于输入。
-/

namespace CnLaw.Semantics.PersonalPensionMedicalExpenses

open Std.Time (PlainDate)

inductive Person where
  | participant | spouse | minorChild | other
  deriving DecidableEq, Repr

inductive ChargeKind where
  | basicCatalogue | outsideCatalogue | unrelatedToBasicInsurance
  deriving DecidableEq, Repr

structure Expense where
  person : Option Person
  incurredOn : Option PlainDate
  chargeKind : Option ChargeKind
  /-- 结算单核定的、扣除医保报销后的个人支付金额（分）。-/
  paidAfterReimbursementFen : Option Nat
  deriving Repr

structure Window where
  /-- 经核定的前十二个月起日，包含本日。-/
  firstDay : PlainDate
  applicationDay : PlainDate
  deriving Repr

structure IncomeBenchmark where
  /-- 已核实为适用省、自治区或直辖市的居民人均可支配收入，而非个人收入。-/
  fen : Nat
  year : Int
  deriving Repr

structure Claim where
  window : Option Window
  income : Option IncomeBenchmark
  /-- some 表示可按经办口径纳入同一次累计的账单集合，已查全且去重。
  跨人员支出能否合并未核实时用 none。some [] 表示已核实没有账单。-/
  expenses : Option (List Expense)
  deriving Repr

inductive Outcome where
  | needsReview | notInForce | notTriggered | triggered
  deriving DecidableEq, Repr

def effectiveDay : PlainDate := ⟨2025, 9, 1, by decide⟩

private def dayKey (d : PlainDate) : Int := d.toEpochDay.toInt

def Window.includes (w : Window) (d : PlainDate) : Bool :=
  decide (dayKey w.firstDay ≤ dayKey d ∧ dayKey d < dayKey w.applicationDay)

/-- 核对起日确为申请日往前十二个公历月的同日。没有对应日时不自行选择替代截点。-/
def Window.aligned (w : Window) : Bool :=
  decide (w.firstDay = w.applicationDay.subMonthsClip 12 ∧ w.firstDay.day = w.applicationDay.day)

private def personIncluded (p : Person) : Bool := p != .other

private def chargeIncluded (c : ChargeKind) : Bool := c == .basicCatalogue

/-- 已知排除即计零；可能合规却无法核实的记录不能当作零。-/
def contribution (w : Window) (e : Expense) : Option Nat :=
  let person := e.person.map personIncluded
  let period := e.incurredOn.map w.includes
  let kind := e.chargeKind.map chargeIncluded
  if person = some false ∨ period = some false ∨ kind = some false then some 0
  else if person = some true ∧ period = some true ∧ kind = some true then
    e.paidAfterReimbursementFen
  else none

def totalFen (w : Window) : List Expense → Option Nat
  | [] => some 0
  | e :: rest => do
    let amount ← contribution w e
    let subtotal ← totalFen w rest
    return amount + subtotal

def compareFen (benchmark total : Nat) : Outcome :=
  if benchmark < total then .triggered else .notTriggered

def assess (claim : Claim) : Outcome :=
  match claim.window with
  | none => .needsReview
  | some w =>
    if dayKey w.applicationDay < dayKey effectiveDay then .notInForce
    else if w.aligned = false ∨ dayKey w.applicationDay ≤ dayKey w.firstDay then .needsReview
    else
      match claim.income, claim.expenses with
      | some income, some expenses =>
        if income.year + 1 ≠ w.applicationDay.year.toInt then .needsReview
        else (totalFen w expenses).elim .needsReview (compareFen income.fen)
      | _, _ => .needsReview

theorem includes_iff (w : Window) (d : PlainDate) :
    w.includes d = true ↔ w.firstDay.toEpochDay.toInt ≤ d.toEpochDay.toInt ∧
      d.toEpochDay.toInt < w.applicationDay.toEpochDay.toInt := by
  exact decide_eq_true_iff

theorem window_endpoints (w : Window) :
    (w.includes w.firstDay = true ↔
      w.firstDay.toEpochDay.toInt < w.applicationDay.toEpochDay.toInt) ∧
    w.includes w.applicationDay = false := by
  simp [Window.includes, dayKey]

theorem aligned_iff (w : Window) :
    w.aligned = true ↔ w.firstDay = w.applicationDay.subMonthsClip 12 ∧
      w.firstDay.day = w.applicationDay.day :=
  decide_eq_true_iff

theorem contribution_excluded (w : Window) (e : Expense)
    (h : e.person = some .other ∨ e.incurredOn.map w.includes = some false ∨
      e.chargeKind = some .outsideCatalogue ∨ e.chargeKind = some .unrelatedToBasicInsurance) :
    contribution w e = some 0 := by
  rcases h with p | d | k | k
  · simp [contribution, p, personIncluded]
  · simp [contribution, d]
  · simp [contribution, k, chargeIncluded]
  · simp [contribution, k, chargeIncluded]

theorem contribution_covered (w : Window) (p : Person) (d : PlainDate) (amount : Option Nat)
    (eligible : p ≠ .other) (within : w.includes d = true) :
    contribution w ⟨some p, some d, some .basicCatalogue, amount⟩ = amount := by
  cases p <;> simp_all [contribution, personIncluded, chargeIncluded]

theorem contribution_missing (w : Window) (e : Expense)
    (notExcluded : ¬ (e.person.map personIncluded = some false ∨
      e.incurredOn.map w.includes = some false ∨ e.chargeKind.map chargeIncluded = some false)) :
    contribution w e = none ↔
      e.person = none ∨ e.incurredOn = none ∨ e.chargeKind = none ∨
        e.paidAfterReimbursementFen = none := by
  rcases e with ⟨p, d, k, amount⟩
  cases p <;> cases d <;> cases k <;>
    simp_all [contribution, Option.map, Bool.eq_true_of_ne_false]

theorem total_missing_iff (w : Window) (expenses : List Expense) :
    totalFen w expenses = none ↔ ∃ e ∈ expenses, contribution w e = none := by
  induction expenses with
  | nil => simp [totalFen]
  | cons e rest ih =>
    cases hc : contribution w e <;> cases ht : totalFen w rest <;>
      simp_all [totalFen]

theorem outside_catalogue_cannot_close_gap (w : Window) (e : Expense) (expenses : List Expense)
    (outside : e.chargeKind = some .outsideCatalogue) :
    totalFen w (e :: expenses) = totalFen w expenses := by
  have zero := contribution_excluded w e (Or.inr (Or.inr (Or.inl outside)))
  cases h : totalFen w expenses <;> simp [totalFen, zero, h]

theorem compare_triggered_iff (benchmark total : Nat) :
    compareFen benchmark total = .triggered ↔ benchmark < total := by
  simp [compareFen]

theorem compare_not_triggered_iff (benchmark total : Nat) :
    compareFen benchmark total = .notTriggered ↔ total ≤ benchmark := by
  by_cases h : benchmark < total <;> simp_all [compareFen] <;> omega

theorem equality_and_one_fen (benchmark : Nat) :
    compareFen benchmark benchmark = .notTriggered ∧
    compareFen benchmark (benchmark + 1) = .triggered :=
  ⟨(compare_not_triggered_iff _ _).mpr (Nat.le_refl _),
    (compare_triggered_iff _ _).mpr (Nat.lt_succ_self _)⟩

theorem missing_window (income : Option IncomeBenchmark) (expenses : Option (List Expense)) :
    assess ⟨none, income, expenses⟩ = .needsReview := rfl

theorem before_effective_day (w : Window) (income : Option IncomeBenchmark)
    (expenses : Option (List Expense))
    (h : w.applicationDay.toEpochDay.toInt < effectiveDay.toEpochDay.toInt) :
    assess ⟨some w, income, expenses⟩ = .notInForce := by
  simp [assess, dayKey, h]

private theorem assess_in_force (w : Window) (income : Option IncomeBenchmark) (expenses : Option (List Expense))
    (live : effectiveDay.toEpochDay.toInt ≤ w.applicationDay.toEpochDay.toInt) :
    assess ⟨some w, income, expenses⟩ =
      if w.aligned = false ∨ w.applicationDay.toEpochDay.toInt ≤ w.firstDay.toEpochDay.toInt
        then .needsReview
      else match income, expenses with
      | some i, some es =>
        if i.year + 1 ≠ w.applicationDay.year.toInt then .needsReview
        else (totalFen w es).elim .needsReview (compareFen i.fen)
      | _, _ => .needsReview := by
  simp only [assess, dayKey, Int.not_lt.mpr live, ite_false]
  rfl

theorem assess_needs_review_iff (w : Window) (income : Option IncomeBenchmark)
    (expenses : Option (List Expense))
    (live : effectiveDay.toEpochDay.toInt ≤ w.applicationDay.toEpochDay.toInt) :
    assess ⟨some w, income, expenses⟩ = .needsReview ↔
      (w.aligned = false ∨ w.applicationDay.toEpochDay.toInt ≤ w.firstDay.toEpochDay.toInt) ∨
      income = none ∨ expenses = none ∨
      (∃ i, income = some i ∧ i.year + 1 ≠ w.applicationDay.year.toInt) ∨
      (∃ es, expenses = some es ∧ totalFen w es = none) := by
  rw [assess_in_force _ _ _ live]
  split
  · simp_all
  · cases income with
    | none => simp_all
    | some i =>
      cases expenses with
      | none => simp_all
      | some es =>
        by_cases hy : i.year + 1 = w.applicationDay.year.toInt
        · cases ht : totalFen w es <;> simp_all [compareFen] <;> split <;> simp <;> omega
        · simp_all

theorem assess_verified (w : Window) (i : IncomeBenchmark) (es : List Expense) (total : Nat)
    (live : effectiveDay.toEpochDay.toInt ≤ w.applicationDay.toEpochDay.toInt)
    (aligned : w.aligned = true)
    (ordered : w.firstDay.toEpochDay.toInt < w.applicationDay.toEpochDay.toInt)
    (prior : i.year + 1 = w.applicationDay.year.toInt)
    (amount : totalFen w es = some total) :
    assess ⟨some w, some i, some es⟩ = compareFen i.fen total := by
  rw [assess_in_force _ _ _ live]
  simp [aligned, Int.not_le.mpr ordered, prior, amount]

theorem verified_empty_ledger (w : Window) (i : IncomeBenchmark)
    (live : effectiveDay.toEpochDay.toInt ≤ w.applicationDay.toEpochDay.toInt)
    (aligned : w.aligned = true)
    (ordered : w.firstDay.toEpochDay.toInt < w.applicationDay.toEpochDay.toInt)
    (prior : i.year + 1 = w.applicationDay.year.toInt) :
    assess ⟨some w, some i, some []⟩ = .notTriggered := by
  rw [assess_verified w i [] 0 live aligned ordered prior rfl]
  exact (compare_not_triggered_iff _ _).mpr (Nat.zero_le _)

theorem provision_pinned :
    CnLaw.Generated.PersonalPensionWithdrawalNotice.sec_1.hasPath [1, 4] = true ∧
    CnLaw.Generated.PersonalPensionWithdrawalNotice.statute.effectiveDate = "2025-09-01" := by
  decide

private def exampleWindow : Window :=
  ⟨⟨2025, 9, 1, by decide⟩, ⟨2026, 9, 1, by decide⟩⟩

private def coveredExample (fen : Nat) : Expense :=
  ⟨some .participant, some ⟨2026, 8, 31, by decide⟩, some .basicCatalogue, some fen⟩

private def excludedExample (fen : Nat) : Expense :=
  { coveredExample fen with chargeKind := some .outsideCatalogue }

def exampleClaim (coveredFen : Nat) (outsideFen : Nat := 0) : Claim :=
  ⟨some exampleWindow, some ⟨4_000_000, 2025⟩,
    some [coveredExample coveredFen, excludedExample outsideFen]⟩

theorem acceptance_examples :
    assess (exampleClaim 4_000_000) = .notTriggered ∧
    assess (exampleClaim 4_000_001) = .triggered ∧
    assess (exampleClaim 3_999_999 2) = .notTriggered ∧
    assess { exampleClaim 4_000_001 with income := none } = .needsReview := by
  decide

-- Given a verified aggregation scope, the first day counts. The application day
-- and the day before the window both fall outside it.
example :
    totalFen exampleWindow
      [ { coveredExample 1 with person := some .spouse, incurredOn := some exampleWindow.firstDay }
      , { coveredExample 2 with person := some .minorChild }
      , { coveredExample 5 with incurredOn := some exampleWindow.applicationDay }
      , { coveredExample 10 with incurredOn := some ⟨2025, 8, 31, by decide⟩ }
      , { coveredExample 20 with person := some .other }
      , { (excludedExample 40) with incurredOn := none, paidAfterReimbursementFen := none }
      ] = some 3 := by decide

example :
    assess { exampleClaim 4_000_001 with
      expenses := some [coveredExample 4_000_001, { coveredExample 0 with chargeKind := none }] } =
      .needsReview := by decide

example :
    let wrong := { exampleWindow with firstDay := ⟨2024, 9, 1, by decide⟩ }
    assess { exampleClaim 4_000_001 with window := some wrong } = .needsReview := by decide

end CnLaw.Semantics.PersonalPensionMedicalExpenses
