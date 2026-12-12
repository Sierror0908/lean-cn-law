import Init

/-!
刑事诉讼法（2018 年修正）第 55、56、60 条。全国法骨架 S/Procedural/S001。
审判阶段，针对同一被告人。输入为拟据以定案的证据，其他证据资格问题已另行审查。
-/
namespace CnLaw.Semantics.CriminalEvidence

inductive Statement where
  | confession | witness | victim
  deriving DecidableEq, Repr

/-- After trial inquiry, including any applicable exceptions for repeated confessions. -/
inductive IllegalMethod where
  | ruledOut | confirmed | cannotRuleOut
  deriving DecidableEq, Repr

inductive Exhibit where
  | physical | document
  deriving DecidableEq, Repr

/-- Final outcome for the procedural defect. No pending inquiry is encoded. -/
inductive Remedy where
  | neitherPossible | corrected | reasonablyExplained
  deriving DecidableEq, Repr

inductive Evidence where
  | statement (kind : Statement) (finding : IllegalMethod)
  | exhibit (kind : Exhibit) (irregular seriousRisk : Bool) (remedy : Remedy)
  /-- After inquiry the court cannot rule out the Art. 56 exclusion ground. -/
  | unresolvedExhibit (kind : Exhibit)
  | other
  deriving DecidableEq, Repr

def keep : Evidence → Bool
  | .statement _ finding => decide (finding = .ruledOut)
  | .exhibit _ irregular risk remedy =>
      !(irregular && risk && decide (remedy = .neitherPossible))
  | .unresolvedExhibit _ => false
  | .other => true

def retained (xs : List Evidence) := xs.filter keep

def confession : Evidence → Bool
  | .statement .confession _ => true
  | _ => false

/-- Article 55(2)(i)–(iii), each assessed on the remaining record. -/
structure Findings where
  factsProved : Bool
  allLawfullyVerified : Bool
  reasonableDoubtExcluded : Bool
  deriving Repr

def sufficient (f : Findings) : Bool :=
  f.factsProved && f.allLawfullyVerified && f.reasonableDoubtExcluded

/-- Passing this evidentiary test alone does not direct a conviction. -/
def passes (assess : List Evidence → Findings) (xs : List Evidence) : Bool :=
  let ys := retained xs
  ys.any (fun e => !confession e) && sufficient (assess ys)

theorem statement_excluded_iff (k : Statement) (m : IllegalMethod) :
    keep (.statement k m) = false ↔ m = .confirmed ∨ m = .cannotRuleOut := by
  cases m <;> simp [keep]

theorem exhibit_excluded_iff (k : Exhibit) (p r : Bool) (m : Remedy) :
    keep (.exhibit k p r m) = false ↔
      p = true ∧ r = true ∧ m = .neitherPossible := by
  simp [keep, and_assoc]

theorem unresolved_exhibit_excluded (k : Exhibit) :
    keep (.unresolvedExhibit k) = false := rfl

variable (assess : List Evidence → Findings)

/-- At least one item other than a confession must survive exclusion. -/
theorem passes_iff (xs : List Evidence) :
    passes assess xs = true ↔
      (∃ e ∈ xs, keep e = true ∧ confession e = false) ∧
      (assess (retained xs)).factsProved = true ∧
      (assess (retained xs)).allLawfullyVerified = true ∧
      (assess (retained xs)).reasonableDoubtExcluded = true := by
  simp [passes, sufficient, List.any_eq_true, retained, and_assoc]

theorem excluded_batch_irrelevant (before batch after : List Evidence)
    (h : ∀ e ∈ batch, keep e = false) :
    passes assess (before ++ batch ++ after) = passes assess (before ++ after) := by
  have empty : retained batch = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨hm, hk⟩ := List.mem_filter.mp he
    simp [h e hm] at hk
  unfold retained at empty
  simp [passes, retained, empty]

/-- Includes an empty file, total exclusion, and arbitrarily many surviving confessions. -/
theorem only_confessions_block (xs : List Evidence)
    (h : ∀ e ∈ retained xs, confession e = true) :
    passes assess xs = false := by
  apply Bool.eq_false_iff.mpr
  intro ht
  obtain ⟨⟨e, hm, hk, hc⟩, _⟩ := (passes_iff assess xs).mp ht
  simp [h e (List.mem_filter.mpr ⟨hm, hk⟩)] at hc

theorem without_confession (xs : List Evidence)
    (h : ∀ e ∈ retained xs, confession e = false) :
    passes assess xs = true ↔ retained xs ≠ [] ∧ sufficient (assess (retained xs)) = true := by
  rw [passes, Bool.and_eq_true, List.any_eq_true]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨e, hm, _⟩ he
    simp [he] at hm
  · intro hn
    obtain ⟨e, hm⟩ := List.exists_mem_of_ne_nil _ hn
    exact ⟨e, hm, by simp [h e hm]⟩

/-- A lawfully obtained confession with a single seriously defective document. -/
def pair (m : Remedy) : List Evidence :=
  [.statement .confession .ruledOut, .exhibit .document true true m]

theorem document_boundary (m : Remedy) :
    passes assess (pair m) =
      (decide (m ≠ .neitherPossible) && sufficient (assess (pair m))) := by
  cases m <;> rfl

example : passes (fun _ => ⟨true, true, true⟩) [.other] = true := by decide
example : passes (fun _ => ⟨true, true, false⟩) (pair .corrected) = false := by decide

def demoOutput : IO Unit := do
  let strong := fun _ : List Evidence => Findings.mk true true true
  IO.println s!"刑诉法第55、56、60条：仅余供述能否通过证据审查？{passes strong (pair .neitherPossible)}"
  IO.println s!"书证已补正但仍有合理怀疑，能否通过证据审查？{passes (fun _ => ⟨true, true, false⟩) (pair .corrected)}"

end CnLaw.Semantics.CriminalEvidence
