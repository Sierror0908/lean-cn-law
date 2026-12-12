import CnLaw.Generated.CivilCommercial.CivilCodeGeneral
import CnLaw.Generated.CivilCommercial.CivilCodeProperty
import CnLaw.Generated.CivilCommercial.CivilCodeContracts
import CnLaw.Generated.CivilCommercial.CivilCodePersonality
import CnLaw.Generated.CivilCommercial.CivilCodeFamily
import CnLaw.Generated.CivilCommercial.CivilCodeSuccession
import CnLaw.Generated.CivilCommercial.CivilCodeTort
import CnLaw.Generated.CivilCommercial.CivilCodeSupplementary

/-! The seven books in statutory order, followed by the supplementary provisions. -/
namespace CnLaw.CivilCode
open Generated

def articles : List Sec :=
  CivilCodeGeneral.sections ++
  CivilCodeProperty.sections ++
  CivilCodeContracts.sections ++
  CivilCodePersonality.sections ++
  CivilCodeFamily.sections ++
  CivilCodeSuccession.sections ++
  CivilCodeTort.sections ++
  CivilCodeSupplementary.sections

/-- Each record must have the next ordinary article identifier, with no suffix. -/
def consecutive (first : Nat) : List Sec → Bool
  | [] => true
  | s :: tail => (s.articleId == ⟨first, 0⟩) && consecutive (first + 1) tail

private theorem consecutive_append (first : Nat) (xs ys : List Sec) :
    consecutive first (xs ++ ys) =
      (consecutive first xs && consecutive (first + xs.length) ys) := by
  induction xs generalizing first with
  | nil => simp [consecutive]
  | cons x xs ih =>
    simp [consecutive, ih, Bool.and_assoc, Nat.add_comm, Nat.add_left_comm]

/-- The ingested body has precisely the ordinary article numbers 1 through 1260. -/
theorem complete_numbering : consecutive 1 articles = true ∧ articles.length = 1260 := by
  simp only [articles, CivilCodeGeneral.sections, CivilCodeProperty.sections, CivilCodeContracts.sections,
    consecutive_append, List.length_append]
  decide

end CnLaw.CivilCode
