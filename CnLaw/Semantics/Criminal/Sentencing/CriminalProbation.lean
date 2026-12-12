import CnLaw.Semantics.Criminal.Sentencing.CriminalPenaltyCombination

/-! Criminal Law Arts. 76–77. See docs/legal-mapping.md for input assumptions. -/
namespace CnLaw.Semantics.CriminalProbation
open CriminalPenaltyCombination

/-- Ordered instants, with the last included instant supplied by the caller. -/
structure Term where
  pronounced : Nat
  finalAt : Nat
  last : Nat
  ordered : pronounced ≤ finalAt
  duration : finalAt < last

def inside (t : Term) (i : Nat) : Bool :=
  decide (t.finalAt ≤ i ∧ i ≤ t.last)

inductive Rule where
  | law | administrativeRegulation | departmentSupervision | judgmentProhibition
  deriving DecidableEq, Repr

/-- A verified offence. Unadjudicated status at discovery concerns the earlier offence. -/
structure Crime where
  act : Nat
  found : Nat
  unadjudicated : Bool
  chronology : act ≤ found

inductive Event where
  | crime (c : Crime)
  | breach (rule : Rule) (act : Nat) (serious : Bool)
  | clearRecord

inductive Ground where
  | newOffence | omittedOffence
  deriving DecidableEq, Repr

inductive Outcome where
  | revokeJudgeCombine69 (ground : Ground)
  | revokeExecuteOriginal
  | communityCorrection
  | announceNonExecution
  | outsideScope
  deriving DecidableEq, Repr

/-- Retrospective classification. Expiry is assessed only on a complete record
without another Art. 77 ground. It never cuts off the new-offence inquiry. -/
def assess (t : Term) (expired : Bool) : Event → Outcome
  | .crime c =>
    if inside t c.act then .revokeJudgeCombine69 .newOffence
    else if c.act < t.pronounced ∧ c.unadjudicated ∧ inside t c.found then
      .revokeJudgeCombine69 .omittedOffence
    else .outsideScope
  | .breach _ act serious =>
    if !inside t act then .outsideScope
    else if serious then .revokeExecuteOriginal
    else if expired then .announceNonExecution else .communityCorrection
  | .clearRecord => if expired then .announceNonExecution else .communityCorrection

variable (t : Term) (expired : Bool) (c : Crime)

theorem new_iff :
    assess t expired (.crime c) = .revokeJudgeCombine69 .newOffence ↔
      t.finalAt ≤ c.act ∧ c.act ≤ t.last := by
  simp [assess, inside] <;> grind

theorem omitted_iff :
    assess t expired (.crime c) = .revokeJudgeCombine69 .omittedOffence ↔
      c.act < t.pronounced ∧ c.unadjudicated = true ∧
      t.finalAt ≤ c.found ∧ c.found ≤ t.last := by
  have := t.ordered
  simp [assess, inside]
  <;> grind

/-- Independent specification of the two timing tests. -/
def qualifies (t : Term) (c : Crime) : Prop :=
  (t.finalAt ≤ c.act ∧ c.act ≤ t.last) ∨
  (c.act < t.pronounced ∧ c.unadjudicated = true ∧
    t.finalAt ≤ c.found ∧ c.found ≤ t.last)

theorem crime_consequence (h : qualifies t c) :
    (∃ g, assess t expired (.crime c) = .revokeJudgeCombine69 g) ∧
    assess t expired (.crime c) ≠ .revokeExecuteOriginal := by
  obtain ⟨g, hg⟩ : ∃ g, assess t expired (.crime c) = .revokeJudgeCombine69 g := by
    rcases h with hn | ho
    · exact ⟨_, (new_iff t expired c).mpr hn⟩
    · exact ⟨_, (omitted_iff t expired c).mpr ho⟩
  exact ⟨⟨g, hg⟩, by rw [hg]; simp⟩

theorem last_discovery (prior : c.act < t.pronounced)
    (openCase : c.unadjudicated = true) (last : c.found = t.last) :
    assess t expired (.crime c) = .revokeJudgeCombine69 .omittedOffence :=
  (omitted_iff t expired c).mpr ⟨prior, openCase, by rw [last]; exact Nat.le_of_lt t.duration, Nat.le_of_eq last⟩

theorem late_discovery (late : t.last < c.found) :
    assess t expired (.crime c) =
      if inside t c.act then .revokeJudgeCombine69 .newOffence else .outsideScope := by
  simp [assess, inside, Nat.not_le.mpr late]

theorem original_iff (e : Event) :
    assess t expired e = .revokeExecuteOriginal ↔
      ∃ r i, e = .breach r i true ∧ t.finalAt ≤ i ∧ i ≤ t.last := by
  cases e <;> simp [assess, inside] <;> grind

theorem breach_outside_iff (r : Rule) (i : Nat) (s : Bool) :
    assess t expired (.breach r i s) = .outsideScope ↔ i < t.finalAt ∨ t.last < i := by
  simp [assess, inside] <;> grind

theorem last_prohibition :
    assess t expired (.breach .judgmentProhibition t.last true) = .revokeExecuteOriginal :=
  (original_iff t expired _).mpr ⟨_, _, rfl, Nat.le_of_lt t.duration, Nat.le_refl _⟩

theorem minor_like_clear (r : Rule) (i : Nat) (lo : t.finalAt ≤ i) (hi : i ≤ t.last) :
    assess t expired (.breach r i false) = assess t expired .clearRecord ∧
    assess t expired .clearRecord =
      (if expired then .announceNonExecution else .communityCorrection) := by
  simp [assess, inside, lo, hi]

/-- Optional downstream calculation for two individual sentences after adjudication. -/
def combinedPlan (o : Outcome) (original other : CountSentence) : Option Plan :=
  match o with
  | .revokeJudgeCombine69 _ => plan [original, other]
  | _ => none

theorem plan_available_iff (a b : CountSentence) :
    (combinedPlan (assess t expired (.crime c)) a b).isSome = true ↔
      qualifies t c ∧ validCount a = true ∧ validCount b = true := by
  by_cases h : qualifies t c
  · obtain ⟨g, hg⟩ := (crime_consequence t expired c h).1
    simp [hg, combinedPlan, plan, h]
  · have hn := mt (new_iff t expired c).mp (fun p => h (.inl p))
    have ho := mt (omitted_iff t expired c).mp (fun p => h (.inr p))
    simp [h]
    cases he : assess t expired (.crime c) with
    | revokeJudgeCombine69 g => cases g <;> contradiction
    | _ => rfl

def demoOutput : IO Unit := do
  let term : Term := ⟨10, 20, 750, by decide, by decide⟩
  let classify := assess term true
  IO.println s!"刑法第77条：末日发现漏罪 {repr (classify (.crime ⟨9, 750, true, by decide⟩))}"
  IO.println s!"刑法第77条：末日严重违反禁止令 {repr (classify (.breach .judgmentProhibition 750 true))}"

end CnLaw.Semantics.CriminalProbation
