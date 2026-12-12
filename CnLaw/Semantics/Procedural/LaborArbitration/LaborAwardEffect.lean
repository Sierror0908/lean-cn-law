import CnLaw.Kernel.Basic

/-!
《最高人民法院关于审理劳动争议案件适用法律问题的解释（一）》第 17 条。
按人区分同一裁决的效力，不处理第 16 条的部分事项起诉。
-/
namespace CnLaw.Semantics.LaborAwardEffect

/-- 同一裁决的完整名单及按劳动者编号核实的事实。起诉指不服裁决依法起诉，
迟延等效力不明情形记为未知。期限和用人单位起诉均仅针对该人的部分。 -/
structure Award where
  workers : List Nat
  sameAward : Option Bool
  workerSued : Nat → Option Bool
  periodsExpired : Nat → Option Bool
  employerSued : Nat → Option Bool

/-- 两类见证保证至少两人。其他人的未知状态不影响已确认的部分起诉。 -/
def inScope (a : Award) (w : Nat) : Bool :=
  a.sameAward == some true && decide a.workers.Nodup && decide (w ∈ a.workers) &&
  a.workers.any (fun i => a.workerSued i == some true) &&
  a.workers.any (fun i => a.workerSued i == some false)

theorem scope_iff (a : Award) (w : Nat) :
    inScope a w = true ↔ a.sameAward = some true ∧ a.workers.Nodup ∧ w ∈ a.workers ∧
      (∃ i ∈ a.workers, a.workerSued i = some true) ∧
      (∃ j ∈ a.workers, a.workerSued j = some false) := by
  simp [inScope, List.any_eq_true, and_assoc]

/-- some false 专指对本人不发生法律效力。未起诉者另核期限和用人单位起诉，
这两项是保守核验前提。范围外、事实不足或另有程序问题均返回 none。 -/
def effective (a : Award) (w : Nat) : Option Bool :=
  if inScope a w then
    match a.workerSued w with
    | some true => some false
    | some false =>
      if a.periodsExpired w = some true ∧ a.employerSued w = some false then some true
      else none
    | none => none
  else none

theorem ineffective_iff (a : Award) (w : Nat) :
    effective a w = some false ↔ inScope a w = true ∧ a.workerSued w = some true := by
  unfold effective
  split <;> simp_all
  split <;> simp_all

theorem effective_iff (a : Award) (w : Nat) :
    effective a w = some true ↔ inScope a w = true ∧ a.workerSued w = some false ∧
      a.periodsExpired w = some true ∧ a.employerSued w = some false := by
  unfold effective
  split <;> simp_all
  split <;> simp_all

theorem pending_iff (a : Award) (w : Nat) :
    effective a w = none ↔ inScope a w = false ∨ a.workerSued w = none ∨
      (a.workerSued w = some false ∧
        (a.periodsExpired w ≠ some true ∨ a.employerSued w ≠ some false)) := by
  unfold effective
  split <;> simp_all
  split <;> simp_all
  by_cases h : a.periodsExpired w = some true <;> simp [h]

/-- 只给出第 17 条的受理义务。未申请、申请不明或未确认生效均不推导拒绝受理。 -/
def mustAccept (a : Award) (w : Nat) (applied : Option Bool) : Option Bool :=
  if effective a w = some true ∧ applied = some true then some true else none

theorem mustAccept_iff (a : Award) (w : Nat) (applied : Option Bool) :
    mustAccept a w applied = some true ↔ inScope a w = true ∧ a.workerSued w = some false ∧
      a.periodsExpired w = some true ∧ a.employerSued w = some false ∧ applied = some true := by
  simp [mustAccept, effective_iff, and_assoc]

theorem acceptance_pending_iff (a : Award) (w : Nat) (applied : Option Bool) :
    mustAccept a w applied = none ↔ effective a w ≠ some true ∨ applied ≠ some true := by
  by_cases h : effective a w = some true <;> simp [mustAccept, h]

/-- 甲、乙、丙编号 1、2、3，仅甲依法起诉。 -/
def threeWorkers : Award :=
  ⟨[1, 2, 3], some true, fun i => some (i == 1), fun _ => some true, fun _ => some false⟩

theorem three_workers_example :
    effective threeWorkers 1 = some false ∧
    effective threeWorkers 2 = some true ∧ effective threeWorkers 3 = some true ∧
    mustAccept threeWorkers 2 (some true) = some true ∧
    mustAccept threeWorkers 3 (some true) = some true := by
  decide

end CnLaw.Semantics.LaborAwardEffect
