import CnLaw.Generated.CivilCommercial.CompanyLaw
import CnLaw.Generated.CivilCommercial.CivilCodeContracts
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.Organization

/-! 2023 Company Law (effective 2024-07-01), Art. 50. One LLC, one founder's
contribution component, one external principal balance. All amounts in fen. -/
namespace CnLaw.Semantics.CompanyFormation

open CnLaw.Organization

theorem sources :
    (TextPosition.ofPath? Generated.corpusDigest? Generated.CompanyLaw.sec_50 [1]).isSome = true ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.CivilCodeContracts.sec_520 [1]).isSome = true := by
  decide

/-- Classify the component once. For delivered property use the second branch
alone. Valuation and significance at formation are external findings. -/
inductive Contribution where
  | charterDue (due paid : Nat)
  | deliveredProperty (subscribed value : Nat) (significant : FactStatus)
  | notYetDue
  | laterIncrease
  | transfer

def gap : Contribution → Option Nat
  | .charterDue due paid => some (due - paid)
  | .deliveredProperty s v status =>
    if s ≤ v then some 0 else
      match status with
      | .established => some (s - v)
      | .negated => some 0
      | .undetermined => none
  | _ => some 0

theorem charter_positive (due paid g : Nat) :
    (gap (.charterDue due paid) = some g ∧ 0 < g) ↔ paid < due ∧ paid + g = due := by
  simp only [gap, Option.some.injEq]
  omega

theorem property_positive (s v g : Nat) (f : FactStatus) :
    (gap (.deliveredProperty s v f) = some g ∧ 0 < g) ↔
      v < s ∧ f = .established ∧ v + g = s := by
  cases f <;> by_cases h : s ≤ v <;> simp [gap, h] <;> omega

theorem pending_iff (s v : Nat) (f : FactStatus) :
    gap (.deliveredProperty s v f) = none ↔ v < s ∧ f = .undetermined := by
  cases f <;> by_cases h : s ≤ v <;> simp [gap, h] <;> omega

theorem excluded :
    gap .notYetDue = some 0 ∧ gap .laterIncrease = some 0 ∧ gap .transfer = some 0 := by
  decide

inductive Entry where
  | founder (id : Nat)
  | later (id : Nat)

def founders (entries : List Entry) : List Nat :=
  entries.filterMap fun
    | .founder id => some id
    | .later _ => none

/-- Membership is set-like. Repeated IDs cannot supply a distinct co-founder.
Zero means no joint claim under Art. 50, leaving individual duties open. -/
def jointCap (entries : List Entry) (debtor target : Nat) (c : Contribution) : Option Nat :=
  let ids := founders entries
  if debtor ∈ ids ∧ target ∈ ids ∧ ids.any (· != debtor) then gap c else some 0

theorem joint_iff (es : List Entry) (d t g : Nat) (c : Contribution) (hg : 0 < g) :
    jointCap es d t c = some g ↔
      d ∈ founders es ∧ t ∈ founders es ∧ (∃ i ∈ founders es, i ≠ d) ∧ gap c = some g := by
  simp [jointCap, List.any_eq_true]
  split <;> simp_all <;> grind

theorem no_partner (es : List Entry) (d t : Nat) (c : Contribution)
    (h : ∀ i ∈ founders es, i = d) : jointCap es d t c = some 0 := by
  simp [jointCap, List.any_eq_true]
  grind

theorem later_invariant (es : List Entry) (xs : List Nat) (d t : Nat) (c : Contribution) :
    founders (es ++ xs.map Entry.later) = founders es ∧
    jointCap (es ++ xs.map Entry.later) d t c = jointCap es d t c := by
  have he : founders (es ++ xs.map Entry.later) = founders es := by
    have hz : founders (xs.map Entry.later) = [] := by
      induction xs with
      | nil => rfl
      | cons x xs ih => exact ih
    unfold founders at *
    rw [List.filterMap_append, hz, List.append_nil]
  exact ⟨he, by simp only [jointCap, he]⟩

/-- Each amount is a distinct, verified payment toward this same balance,
whoever performed. Credit only the outstanding portion of each payment. -/
def credited : Nat → List Nat → Nat
  | _, [] => 0
  | cap, p :: ps => min cap p + credited (cap - p) ps

def outstanding (es : List Entry) (d t : Nat) (c : Contribution) (ps : List Nat) : Option Nat :=
  (jointCap es d t c).map fun cap => cap - credited cap ps

theorem credit_exact (cap : Nat) (ps : List Nat) :
    credited cap ps = min cap ps.sum := by
  induction ps generalizing cap with
  | nil => simp [credited]
  | cons p ps ih => rw [credited, ih, List.sum_cons]; omega

/-- Civil Code Art. 520(1), performance only. Every target sees the same
reduction. Even an arbitrary further series cannot reopen a paid balance. -/
theorem shared_balance (es : List Entry) (d t cap : Nat) (c : Contribution)
    (h : jointCap es d t c = some cap) (ps qs : List Nat) :
    outstanding es d t c (ps ++ qs) = some (cap - ps.sum - qs.sum) ∧
    credited cap (ps ++ qs) + (cap - ps.sum - qs.sum) = cap := by
  simp only [outstanding, h, Option.map_some, credit_exact, List.sum_append, Option.some.injEq]
  omega

theorem formation_example :
    let es := [Entry.founder 1, .founder 2, .founder 3, .later 4]
    let c := Contribution.charterDue 100000000 60000000
    [1,2,3,4].map (fun i => jointCap es 1 i c) =
      [some 40000000, some 40000000, some 40000000, some 0] ∧
    outstanding es 1 3 c [15000000] = some 25000000 ∧
    outstanding es 1 2 c [15000000,30000000] = some 0 := by
  decide

end CnLaw.Semantics.CompanyFormation
