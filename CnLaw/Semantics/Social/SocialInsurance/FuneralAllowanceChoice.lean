import CnLaw.Semantics.Shared.LookupProvisionGenerated

/-!
《社会保险法》（2018 修正）第 49 条第 2 款。
只核验同一死亡事件下遗属的合并领取选择。资格由外部核定，金额不参与排序。
-/
namespace CnLaw.Semantics.FuneralAllowanceChoice

inductive Scheme where
  | pension | workInjury | unemployment
  deriving DecidableEq, Repr

/-- One flag per scheme, in the order listed in Article 49(2). -/
structure Flags where
  pension : Bool
  workInjury : Bool
  unemployment : Bool
  deriving DecidableEq

def single : Scheme → Flags
  | .pension => ⟨true, false, false⟩
  | .workInjury => ⟨false, true, false⟩
  | .unemployment => ⟨false, false, true⟩

/-- Only supply a complete record once death, survivor status and all three
eligibility determinations are known. Any missing fact is represented by none. -/
structure Facts where
  death : Bool
  survivor : Bool
  eligible : Flags
  deriving DecidableEq

def inScope : Facts := ⟨true, true, ⟨true, true, true⟩⟩

inductive Result where
  | pending | outsideScope | rejectCombination | accept (scheme : Scheme)
  deriving DecidableEq, Repr

/-- The selected flags cover all benefits sought together for the same death.
An empty selection leaves the choice open. -/
def assess (facts : Option Facts) (selected : Flags) : Result :=
  match facts with
  | none => .pending
  | some f =>
    if f ≠ inScope then .outsideScope
    else match selected with
      | ⟨false, false, false⟩ => .pending
      | ⟨true, false, false⟩ => .accept .pension
      | ⟨false, true, false⟩ => .accept .workInjury
      | ⟨false, false, true⟩ => .accept .unemployment
      | _ => .rejectCombination

theorem pending_iff (f : Option Facts) (s : Flags) :
    assess f s = .pending ↔
      f = none ∨ (f = some inScope ∧ s = ⟨false, false, false⟩) := by
  cases f with
  | none => simp [assess]
  | some a =>
    by_cases h : a = inScope
    · subst a
      obtain ⟨p, w, u⟩ := s
      cases p <;> cases w <;> cases u <;> decide
    · simp [assess, h]

theorem outside_scope (f : Facts) (h : f ≠ inScope) (s : Flags) :
    assess (some f) s = .outsideScope := by simp [assess, h]

theorem accept_iff (f : Option Facts) (s : Flags) (k : Scheme) :
    assess f s = .accept k ↔ f = some inScope ∧ s = single k := by
  cases f with
  | none => simp [assess]
  | some a =>
    by_cases h : a = inScope
    · subst a
      obtain ⟨p, w, u⟩ := s
      cases p <;> cases w <;> cases u <;> cases k <;> decide
    · simp [assess, h]

theorem reject_iff (p w u : Bool) :
    assess (some inScope) ⟨p, w, u⟩ = .rejectCombination ↔
      2 ≤ p.toNat + w.toNat + u.toNat := by
  cases p <;> cases w <;> cases u <;> decide

/-- Attach the externally supplied figure for display only. -/
def selectedFen (amount : Scheme → Nat) : Result → Option Nat
  | .accept k => some (amount k)
  | _ => none

theorem free_choice (amount : Scheme → Nat) (k : Scheme) :
    selectedFen amount (assess (some inScope) (single k)) = some (amount k) := by
  rw [(accept_iff _ _ k).mpr ⟨rfl, rfl⟩]
  rfl

theorem selected_none_iff (amount : Scheme → Nat) (r : Result) :
    selectedFen amount r = none ↔ ∀ k, r ≠ .accept k := by
  cases r <;> simp [selectedFen]

theorem display_boundary (amount : Scheme → Nat) (k : Scheme) (h : amount k ≤ 1) :
    selectedFen amount (assess (some inScope) (single k)) = some 0 ∨
    selectedFen amount (assess (some inScope) (single k)) = some 1 := by
  rw [free_choice]
  simp
  omega

theorem article_pinned :
    (CorpusPosition.pinPath "social_insurance_law" ⟨49, 0⟩ [2]).isSome := by decide

def exampleFen : Scheme → Nat
  | .pension => 800_000
  | .workInjury => 1_200_000
  | .unemployment => 600_000

theorem acceptance_examples :
    let check := assess (some inScope)
    selectedFen exampleFen (check ⟨true, false, false⟩) = some 800_000 ∧
    selectedFen exampleFen (check ⟨false, true, false⟩) = some 1_200_000 ∧
    selectedFen exampleFen (check ⟨false, false, true⟩) = some 600_000 ∧
    check ⟨true, true, false⟩ = .rejectCombination ∧
    check ⟨true, false, true⟩ = .rejectCombination ∧
    check ⟨false, true, true⟩ = .rejectCombination ∧
    check ⟨true, true, true⟩ = .rejectCombination := by decide

end CnLaw.Semantics.FuneralAllowanceChoice
