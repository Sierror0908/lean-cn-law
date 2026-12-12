import Std

/-! 《社会保险经办条例》第20条。只核验经办机构已收件、观察时仍未办结的个人申请。
工作日历、收件日是否计入以及适用本版条例均由外部核定。 -/
namespace CnLaw.Semantics.MaternityDeadline

/-- 限于生育事项。布尔值为真表示相应事实已核实，材料已提供或已依法调取。 -/
inductive Request where
  | directSettlement
  | manual (special receipts itemizedCosts diagnosis medicalRecords : Bool)
  | allowance (insured medicalRecords : Bool)

/-- 仅对已确认符合本专题范围且材料齐全的申请给出办结期限。 -/
def limit : Request → Option Nat
  | .directSettlement => none
  | .manual special receipts costs diagnosis records =>
    if special && receipts && costs && diagnosis && records then some 30 else none
  | .allowance insured records => if insured && records then some 10 else none

/-- 自收到申请起，观察时点之前已结束的计期工作日数。缺少可靠计数或超出范围时待核。 -/
def overdue (r : Request) (closedDays : Option Nat) : Option Bool := do
  let days ← closedDays
  let cap ← limit r
  return decide (cap ≤ days)

theorem manual_limit (s r c d m : Bool) :
    limit (.manual s r c d m) = some 30 ↔ s ∧ r ∧ c ∧ d ∧ m := by
  simp [limit, and_assoc]

theorem allowance_limit (i m : Bool) :
    limit (.allowance i m) = some 10 ↔ i ∧ m := by
  simp [limit]

theorem direct_excluded (n : Option Nat) :
    overdue .directSettlement n = none := by cases n <;> rfl

theorem manual_unknown (s r c d m : Bool) (n : Option Nat) :
    overdue (.manual s r c d m) n = none ↔ n = none ∨ ¬ (s ∧ r ∧ c ∧ d ∧ m) := by
  cases n <;> simp [overdue, limit, and_assoc] <;> grind

theorem allowance_unknown (i m : Bool) (n : Option Nat) :
    overdue (.allowance i m) n = none ↔ n = none ∨ ¬ (i ∧ m) := by
  cases n <;> simp [overdue, limit] <;> split <;> simp_all

theorem boundary (r : Request) (cap n : Nat) (h : limit r = some cap) :
    (overdue r (some n) = some false ↔ n < cap) ∧
    (overdue r (some n) = some true ↔ cap ≤ n) := by
  simp [overdue, h]

theorem zero (r : Request) (h : limit r ≠ none) :
    overdue r (some 0) = some false := by
  cases r <;> simp [overdue, limit] at * <;> split at * <;> simp_all

/-- 同日收件、同一计时口径、两件均符合相应前提且未办结。 -/
def comparePending (n : Nat) :=
  (overdue (.manual true true true true true) (some n),
   overdue (.allowance true true) (some n))

theorem intervals (n : Nat) :
    (comparePending n = (some false, some false) ↔ n < 10) ∧
    (comparePending n = (some false, some true) ↔ 10 ≤ n ∧ n < 30) ∧
    (comparePending n = (some true, some true) ↔ 30 ≤ n) ∧
    comparePending n ≠ (some true, some false) := by
  simp [comparePending, overdue, limit]
  omega

theorem eleventh_workday : comparePending 10 = (some false, some true) := by decide

end CnLaw.Semantics.MaternityDeadline
