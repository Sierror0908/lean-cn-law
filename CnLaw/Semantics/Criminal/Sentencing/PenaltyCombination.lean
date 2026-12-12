import CnLaw.Semantics.Criminal.Sentencing.FixedTermCombination

/-! Art. 69 for several offences adjudicated before sentence is pronounced.
Input components are individual sentences already pronounced, in full months.
Principal and additional sentences have separate execution rules. -/
namespace CnLaw.Semantics.CriminalPenaltyCombination
open CriminalLaw

inductive CapitalMode where | immediate | suspended deriving DecidableEq, Repr
inductive Principal where
  | fixed (months : Nat) | detention (months : Nat) | control (months : Nat)
  | life | death (mode : CapitalMode)
  deriving DecidableEq, Repr

inductive AdditionalKind where | fine | rightsDeprivation | confiscation | deportation
  deriving DecidableEq, Repr

/-- The concrete order (e.g. which right/property and amount) remains linked
to its judicial source. Deportation here is an ancillary order under Art. 35. -/
structure Additional where
  kind : AdditionalKind
  orderId : Nat
  deriving DecidableEq, Repr

structure CountSentence where
  principal : Option Principal
  additional : List Additional
  deriving Repr

def validPrincipal : Principal → Bool
  | .fixed n => decide (6 ≤ n ∧ n ≤ 180)
  | .detention n => decide (1 ≤ n ∧ n ≤ 6)
  | .control n => decide (3 ≤ n ∧ n ≤ 24)
  | .life | .death _ => true

def validCount (s : CountSentence) : Bool :=
  match s.principal with | some p => validPrincipal p | none => !s.additional.isEmpty

/-- Optional interval for one kind. A singleton keeps its individual term;
the lower endpoint is the longest individual sentence, the upper is the
lesser of their total and the applicable ceiling. -/
def boundedRange (terms : List Nat) (cap : Nat → Nat) : Option SentenceRange :=
  if terms.isEmpty then none
  else some ⟨terms.foldr Nat.max 0, min terms.sum (cap terms.sum)⟩

theorem empty_range_iff (xs : List Nat) (cap : Nat → Nat) :
    boundedRange xs cap = none ↔ xs = [] := by cases xs <;> simp [boundedRange]

theorem finite_range_spec {xs : List Nat} {cap : Nat → Nat} {r : SentenceRange}
    (accepted : boundedRange xs cap = some r) (n : Nat) :
    (r.lowerMonths ≤ n ∧ n ≤ r.upperMonths) ↔
    (∀ x ∈ xs, x ≤ n) ∧ n ≤ xs.sum ∧ n ≤ cap xs.sum := by
  unfold boundedRange at accepted
  split at accepted
  · contradiction
  · cases accepted
    simp [longest_le_iff, Nat.le_min]

theorem finite_range_nonempty {xs : List Nat} {cap : Nat → Nat} {r : SentenceRange}
    (accepted : boundedRange xs cap = some r) (withinCap : ∀ n ∈ xs, n ≤ cap xs.sum) :
    r.lowerMonths ≤ r.upperMonths := by
  unfold boundedRange at accepted
  split at accepted
  · contradiction
  · cases accepted
    exact Nat.le_min.mpr ⟨longest_le_sum xs, (longest_le_iff xs _).mpr withinCap⟩

theorem fixed_range_agrees {xs : List Nat} {r : SentenceRange}
    (h : art69FixedTermRange xs = some r) :
    boundedRange xs art69CapMonths = some r := by
  unfold art69FixedTermRange at h
  split at h
  · rename_i ok
    cases xs with
    | nil => simp at ok
    | cons a rest => simpa [boundedRange] using h
  · contradiction

theorem caps_for_detention_control (n m : Nat) :
    (boundedRange [n,m] (fun _ => 12)).map SentenceRange.upperMonths = some (min (n+m) 12) ∧
    (boundedRange [n,m] (fun _ => 36)).map SentenceRange.upperMonths = some (min (n+m) 36) := by
  simp [boundedRange]

inductive Custody where
  | fixed (r : SentenceRange) | detention (r : SentenceRange)
  deriving Repr, DecidableEq

inductive PrincipalPlan where
  /-- Capital sentences absorb lesser principal penalties. Orders retain their
  original capital modes; execution and subsequent conversions are separate. -/
  | capital (orders : List CapitalMode)
  | life
  /-- Where present, control follows completion of the custody component. -/
  | finite (custody : Option Custody) (subsequentControl : Option SentenceRange)
  deriving Repr, DecidableEq

def principalPlan (ps : List Principal) : PrincipalPlan :=
  let deaths := ps.filterMap fun | .death mode => some mode | _ => none
  if !deaths.isEmpty then .capital deaths
  else if ps.contains .life then .life
  else
    let fixed := ps.filterMap fun | .fixed n => some n | _ => none
    let detention := ps.filterMap fun | .detention n => some n | _ => none
    let control := ps.filterMap fun | .control n => some n | _ => none
    let custody := match boundedRange fixed art69CapMonths with
      | some r => some (.fixed r)
      | none => (boundedRange detention (fun _ => 12)).map Custody.detention
    .finite custody (boundedRange control (fun _ => 36))

/-- Art. 69(3) classification step. The group retains all orders of this
kind for combined execution; different categories have separate groups.
Property-enforcement rules are applied to the resulting orders separately. -/
def additionalGroup (orders : List Additional) (k : AdditionalKind) : List Additional :=
  orders.filter fun a => a.kind == k

structure Plan where
  primary : PrincipalPlan
  additional : List (AdditionalKind × List Additional)
  deriving Repr

/-- Only nonempty categories are emitted. Each order stays in exactly its
own category regardless of the principal plan. -/
def plan (counts : List CountSentence) : Option Plan :=
  if counts.length < 2 || !(counts.all validCount) then none
  else
    let orders := counts.flatMap CountSentence.additional
    let kinds := [.fine, .rightsDeprivation, .confiscation, .deportation].filter
      (fun k => !(additionalGroup orders k).isEmpty)
    some ⟨principalPlan (counts.filterMap CountSentence.principal),
          kinds.map (fun k => (k, additionalGroup orders k))⟩

theorem plan_invalid_iff (counts : List CountSentence) :
    plan counts = none ↔ counts.length < 2 ∨ ∃ c ∈ counts, validCount c = false := by
  unfold plan
  split <;> simp_all

theorem groups_partition (order : Additional) (orders : List Additional) (k : AdditionalKind) :
    order ∈ additionalGroup orders k ↔ order ∈ orders ∧ order.kind = k := by
  simp [additionalGroup]

theorem groups_disjoint (a : Additional) (xs : List Additional) {i j : AdditionalKind}
    (diff : i ≠ j) (h : a ∈ additionalGroup xs i) : a ∉ additionalGroup xs j := by
  intro h₂
  exact diff (((groups_partition a xs i).1 h).2.symm.trans ((groups_partition a xs j).1 h₂).2)

theorem life_absorbs_term (m : Nat) : principalPlan [.detention m,.life] = .life := rfl

theorem capital_absorbs_life (mode : CapitalMode) :
    principalPlan [.life,.death mode] = .capital [mode] := rfl

theorem fixed_absorbs_detention_preserves_control (m n c : Nat) :
    principalPlan [.fixed m,.detention n,.control c] =
      .finite (some (.fixed ⟨m, min m (art69CapMonths m)⟩)) (some ⟨c, min c 36⟩) := by
  simp [principalPlan,boundedRange,List.filterMap, List.foldr]

theorem detention_then_control (c d : Nat) :
    principalPlan [.detention d,.control c] =
      .finite (some (.detention ⟨d,min d 12⟩)) (some ⟨c,min c 36⟩) := by
  simp [principalPlan,boundedRange,List.filterMap,List.foldr]

theorem mixed_example :
    (plan [⟨some (.fixed 12),[⟨.fine,1⟩]⟩, ⟨some (.detention 6),[⟨.fine,2⟩]⟩,
      ⟨some (.control 3),[⟨.rightsDeprivation,3⟩]⟩]).map Plan.primary =
      some (.finite (some (.fixed ⟨12,12⟩)) (some ⟨3,3⟩)) := by decide

/-- With a second detention sentence in its statutory range, changing the
first count from five months' detention to six months' imprisonment changes
the operative principal kind. The maximum number of pronounced custody
months falls exactly when the other detention term exceeds one month. -/
theorem detention_to_imprisonment_month_boundary (m : Nat)
    (positive : 0 < m) (statutory : m ≤ 6) :
    principalPlan [.detention 5, .detention m] =
      .finite (some (.detention ⟨max 5 m, 5 + m⟩)) none ∧
    principalPlan [.fixed 6, .detention m] =
      .finite (some (.fixed ⟨6, 6⟩)) none ∧
    (6 < 5 + m ↔ 1 < m) := by
  have belowCap : 5 + m ≤ 12 := by omega
  refine ⟨?_, ?_, by omega⟩
  · simp [principalPlan, boundedRange, Nat.min_eq_left belowCap]
  · simp [principalPlan, boundedRange, art69CapMonths]

theorem principal_months_six_against_ten :
    principalPlan [.detention 5, .detention 6] =
      .finite (some (.detention ⟨6, 11⟩)) none ∧
    principalPlan [.fixed 6, .detention 6] =
      .finite (some (.fixed ⟨6, 6⟩)) none ∧
    6 ≤ (10 : Nat) ∧ 10 ≤ (11 : Nat) := by decide

end CnLaw.Semantics.CriminalPenaltyCombination
