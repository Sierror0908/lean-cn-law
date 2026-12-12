import Lean

/-!
《集体合同规定》（劳动和社会保障部令第 22 号，2004 年 5 月 1 日起施行）
第 36 条第 2 款。假定第 1 款的协商与提交已经查明，只核验草案表决人数。
-/

namespace CnLaw.Semantics.CollectiveContractVote

inductive Meeting where
  | representatives
  | allEmployees

inductive Draft where
  | collective
  | special

/-- 同一次表决的去重人数。全体按会议类型取全体代表或全体职工，同意者须在出席者中。
任何一项（含会议或草案类型）未核实，调用方传入 none。 -/
structure Vote where
  meeting : Meeting
  draft : Draft
  total : Nat
  present : Nat
  yes : Nat

/-- none 待核，some true 仅表示本款双重人数条件满足。 -/
def assess : Option Vote → Option Bool
  | none => none
  | some v =>
    if 0 < v.total ∧ v.present ≤ v.total ∧ v.yes ≤ v.present then
      some (decide (2 * v.total ≤ 3 * v.present ∧ v.total ≤ 2 * v.yes))
    else none

theorem review_iff (input : Option Vote) :
    assess input = none ↔ input = none ∨
      ∃ v, input = some v ∧ (v.total = 0 ∨ v.total < v.present ∨ v.present < v.yes) := by
  cases input with
  | none => simp [assess]
  | some v => simp [assess]; omega

theorem passes_iff (v : Vote) :
    assess (some v) = some true ↔
      0 < v.total ∧ v.present ≤ v.total ∧ v.yes ≤ v.present ∧
      2 * v.total ≤ 3 * v.present ∧ v.total ≤ 2 * v.yes := by
  simp [assess, and_assoc]

theorem fails_iff (v : Vote) :
    assess (some v) = some false ↔
      0 < v.total ∧ v.present ≤ v.total ∧ v.yes ≤ v.present ∧
      (3 * v.present < 2 * v.total ∨ 2 * v.yes < v.total) := by
  simp [assess]
  omega

/-- 即使出席达标且出席者严格多数同意，全体半数一票也不能少。 -/
theorem present_majority_insufficient (v : Vote)
    (quorum : 2 * v.total ≤ 3 * v.present) (bounded : v.present ≤ v.total)
    (majority : v.present < 2 * v.yes) (short : 2 * v.yes < v.total) :
    assess (some v) = some false := by
  rw [fails_iff]
  omega

theorem exact_thresholds (v : Vote) (positive : 0 < v.total)
    (quorum : 3 * v.present = 2 * v.total) (half : 2 * v.yes = v.total) :
    assess (some v) = some true := by
  rw [passes_iff]
  omega

/-- 同意票即使全票，也不能补足缺席人数。 -/
theorem below_quorum (v : Vote) (valid : v.yes ≤ v.present)
    (short : 3 * v.present < 2 * v.total) :
    assess (some v) = some false := by
  rw [fails_iff]
  omega

theorem ninety_voters (m : Meeting) (d : Draft) :
    assess (some ⟨m, d, 90, 60, 44⟩) = some false ∧
    assess (some ⟨m, d, 90, 60, 45⟩) = some true ∧
    assess (some ⟨m, d, 90, 60, 46⟩) = some true ∧
    assess (some ⟨m, d, 90, 59, 59⟩) = some false := by
  simp [assess]

end CnLaw.Semantics.CollectiveContractVote
