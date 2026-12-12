import CnLaw.Generated.CivilCommercial.CompanyLaw.Part002

/-!
《公司法》（2023 年修订，2024 年 7 月 1 日起施行）第 121 条第 1–5 款。
限普通非上市股份有限公司，已依章程在董事会内设审计委员会行使监事会职权，
不设监事会或者监事。其他程序条件由外部核实，不移用董事会出席门槛。
-/
namespace CnLaw.Semantics.CompanyLaw.AuditCommittee

theorem provisions_live :
    ["1", "2", "3", "4", "5"].all Generated.CompanyLaw.sec_121.live = true := by decide

/-- 每位成员仅有一个状态。出席但未投赞成票包括反对与弃权。 -/
inductive Ballot where
  | absent | other | yes
  deriving DecidableEq, Repr

/-- 完整名册，按自然人标识去重核验。任职及关系均为查明的事实。 -/
structure Member where
  id : Nat
  director : Bool
  employeeRepresentative : Bool
  otherCompanyPost : Bool
  potentiallyImpairingRelation : Bool
  ballot : Ballot
  deriving Repr

def independent (m : Member) : Bool :=
  !m.otherCompanyPost && !m.potentiallyImpairingRelation

def constituted (ms : List Member) : Bool :=
  decide (ms.map Member.id).Nodup && ms.all Member.director &&
    decide (3 ≤ ms.length) && decide (ms.length < 2 * ms.countP independent)

def present (ms : List Member) := ms.countP (fun m => m.ballot != .absent)
def yes (ms : List Member) := ms.countP (fun m => m.ballot == .yes)

/-- 组成或其他程序未通过核验时不计决议结果。 -/
def vote (ms : List Member) (procedureOK : Bool) : Option Bool :=
  if constituted ms && procedureOK then some (decide (ms.length < 2 * yes ms))
  else none

theorem constituted_iff (ms : List Member) :
    constituted ms = true ↔
      (ms.map Member.id).Nodup ∧ (∀ m ∈ ms, m.director = true) ∧
      3 ≤ ms.length ∧ ms.length / 2 + 1 ≤ ms.countP independent := by
  simp only [constituted, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]
  have h : ms.length < 2 * ms.countP independent ↔
      ms.length / 2 + 1 ≤ ms.countP independent := by omega
  rw [h]

theorem unavailable_iff (ms : List Member) (p : Bool) :
    vote ms p = none ↔ constituted ms = false ∨ p = false := by
  cases h : constituted ms <;> cases p <;> simp [vote, h]

theorem approved_iff (ms : List Member) (p : Bool) :
    vote ms p = some true ↔
      constituted ms = true ∧ p = true ∧ ms.length / 2 + 1 ≤ yes ms := by
  have h : ms.length < 2 * yes ms ↔ ms.length / 2 + 1 ≤ yes ms := by omega
  simp [vote, h, and_assoc]

theorem rejected_iff (ms : List Member) (p : Bool) :
    vote ms p = some false ↔
      constituted ms = true ∧ p = true ∧ 2 * yes ms ≤ ms.length := by
  simp [vote, and_assoc]

theorem tally_bounds (ms : List Member) :
    yes ms ≤ present ms ∧ present ms ≤ ms.length := by
  refine ⟨?_, List.countP_le_length⟩
  unfold yes present
  induction ms with
  | nil => exact Nat.le_refl _
  | cons m ms ih =>
    cases h : m.ballot <;> simp [h] <;> omega

/-- 即使出席人数改变，合规会议的全体人数和赞成数相同即得相同结果。 -/
theorem attendance_invariant (a b : List Member)
    (ha : constituted a = true) (hb : constituted b = true)
    (hn : a.length = b.length) (hy : yes a = yes b) :
    vote a true = vote b true := by
  simp [vote, ha, hb, hn, hy]

theorem approval_requires_majority_present (ms : List Member) (p : Bool)
    (h : vote ms p = some true) : ms.length < 2 * present ms := by
  have ht := ((approved_iff ms p).mp h).2.2
  have hb := (tally_bounds ms).1
  omega

/-- 只改变职工代表身份不改变资格或票数。 -/
theorem employee_status_invariant (m : Member) (ms : List Member) (p e : Bool) :
    vote ({m with employeeRepresentative := e} :: ms) p = vote (m :: ms) p := by
  simp [vote, constituted, yes, List.countP_cons, independent]

/-- 两项分别有三人满足，但交集只有两人，不能据此计票。 -/
private def splitRoster : List Member :=
  [⟨1, true, false, false, false, .yes⟩, ⟨2, true, false, false, false, .yes⟩,
   ⟨3, true, false, false, true, .yes⟩, ⟨4, true, false, true, false, .yes⟩]

theorem separate_majorities_insufficient :
    splitRoster.countP (fun m => !m.otherCompanyPost) = 3 ∧
    splitRoster.countP (fun m => !m.potentiallyImpairingRelation) = 3 ∧
    splitRoster.countP independent = 2 ∧ vote splitRoster true = none := by decide

private def four (third : Ballot) : List Member :=
  [⟨1, true, true, false, false, .yes⟩, ⟨2, true, false, false, false, .yes⟩,
   ⟨3, true, false, false, false, third⟩, ⟨4, true, false, true, false, .absent⟩]

theorem four_member_boundary :
    (four .other).countP independent = 3 ∧ present (four .other) = 3 ∧
    yes (four .other) = 2 ∧ vote (four .other) true = some false ∧
    present (four .yes) = 3 ∧ yes (four .yes) = 3 ∧
    vote (four .yes) true = some true := by decide

end CnLaw.Semantics.CompanyLaw.AuditCommittee
