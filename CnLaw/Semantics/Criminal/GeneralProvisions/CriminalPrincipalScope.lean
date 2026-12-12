import Init

/-!
《中华人民共和国刑法》第25、26条（2024-03-01 施行版本）。
同一共同犯罪案件，人数按人去重，罪行按事实编号。集团所犯罪行须另行认定。
-/

namespace CnLaw.Semantics.CriminalPrincipalScope

structure CaseFacts where
  persons : Nat
  jointIntent : Bool
  formedForJointCrime : Bool
  relativelyStable : Bool
  groupOffences : List Nat

structure Actor where
  /-- 已认定组织、领导该集团进行犯罪活动，属第26条第3款首要分子。 -/
  leadsGroup : Bool
  majorRole : Bool
  participated : List Nat
  organized : List Nat
  directed : List Nat

inductive Role where
  | outsideJointCrime | nonPrincipal | groupLeader | otherPrincipal
  deriving DecidableEq, Repr

def isGroup (c : CaseFacts) : Bool :=
  decide (3 ≤ c.persons) && c.formedForJointCrime && c.relativelyStable

def classify (c : CaseFacts) (a : Actor) : Role :=
  if c.persons < 2 || !c.jointIntent then .outsideJointCrime
  else if isGroup c && a.leadsGroup then .groupLeader
  else if a.majorRole then .otherPrincipal
  else .nonPrincipal

/-- 仅返回第26条所覆盖的事实。空表不表示免除其他责任。 -/
def scope (c : CaseFacts) (a : Actor) : List Nat :=
  match classify c a with
  | .groupLeader => c.groupOffences.eraseDups
  | .otherPrincipal => (a.participated ++ a.organized ++ a.directed).eraseDups
  | _ => []

variable (c : CaseFacts) (a : Actor)

theorem group_iff :
    isGroup c = true ↔ 3 ≤ c.persons ∧ c.formedForJointCrime ∧ c.relativelyStable := by
  simp [isGroup, and_assoc]

theorem outside_iff :
    classify c a = .outsideJointCrime ↔ c.persons < 2 ∨ c.jointIntent = false := by
  simp [classify]
  grind

theorem excluded_scope (h : c.persons < 2 ∨ c.jointIntent = false) :
    scope c a = [] := by
  simp [scope, (outside_iff c a).mpr h]

theorem leader_iff :
    classify c a = .groupLeader ↔ c.jointIntent ∧ isGroup c ∧ a.leadsGroup := by
  simp [classify, group_iff]
  grind

theorem other_iff :
    classify c a = .otherPrincipal ↔
      2 ≤ c.persons ∧ c.jointIntent ∧ ¬(isGroup c ∧ a.leadsGroup) ∧ a.majorRole := by
  simp [classify]
  grind

theorem nonPrincipal_iff :
    classify c a = .nonPrincipal ↔
      2 ≤ c.persons ∧ c.jointIntent ∧ ¬(isGroup c ∧ a.leadsGroup) ∧ a.majorRole = false := by
  simp [classify]
  grind

theorem scope_iff (x : Nat) :
    x ∈ scope c a ↔
      (classify c a = .groupLeader ∧ x ∈ c.groupOffences) ∨
      (classify c a = .otherPrincipal ∧
        (x ∈ a.participated ∨ x ∈ a.organized ∨ x ∈ a.directed)) := by
  cases h : classify c a <;> simp [scope, h]

private theorem dedup_empty (xs : List Nat) : xs.eraseDups = [] ↔ xs = [] := by
  simp only [List.eq_nil_iff_forall_not_mem, List.mem_eraseDups]

theorem empty_iff :
    scope c a = [] ↔
      (classify c a = .groupLeader → c.groupOffences = []) ∧
      (classify c a = .otherPrincipal →
        a.participated = [] ∧ a.organized = [] ∧ a.directed = []) := by
  cases h : classify c a <;> simp [scope, h, dedup_empty]

/-- 固定身份和个人行为事实，任意补认集团罪行，其他主犯的集合保持不变。 -/
theorem other_invariant (h : classify c a = .otherPrincipal) (xs : List Nat) :
    scope { c with groupOffences := xs } a = scope c a := by
  have same : classify { c with groupOffences := xs } a = classify c a := rfl
  simp [scope, same, h]

/-- 补认一项集团罪行时，精确刻画首要分子集合的变化，包括重复录入。 -/
theorem leader_insert (h : classify c a = .groupLeader) (x y : Nat) :
    y ∈ scope { c with groupOffences := x :: c.groupOffences } a ↔
      y = x ∨ y ∈ scope c a := by
  have same : classify { c with groupOffences := x :: c.groupOffences } a =
      classify c a := rfl
  simp [scope, same, h]

theorem strict_expansion (b : Actor) (x : Nat)
    (ha : classify c a = .groupLeader) (hb : classify c b = .otherPrincipal)
    (fresh : x ∉ c.groupOffences)
    (hp : x ∉ b.participated) (ho : x ∉ b.organized) (hd : x ∉ b.directed) :
    let more := { c with groupOffences := x :: c.groupOffences }
    (∀ y ∈ scope c a, y ∈ scope more a) ∧ x ∉ scope c a ∧ x ∈ scope more a ∧
      scope more b = scope c b ∧ x ∉ scope more b := by
  dsimp only
  refine ⟨fun y hy => (leader_insert c a ha x y).mpr (.inr hy), ?_,
    (leader_insert c a ha x x).mpr (.inl rfl), other_invariant c b hb _, ?_⟩
  · simp [scope, ha, fresh]
  · rw [other_invariant c b hb]
    simp [scope_iff, hb, hp, ho, hd]

example :
    let c : CaseFacts := ⟨3, true, true, true, [1, 2]⟩
    scope c ⟨true, true, [], [], []⟩ = [1, 2] ∧
    scope c ⟨false, true, [], [], [1]⟩ = [1] := by decide

end CnLaw.Semantics.CriminalPrincipalScope
