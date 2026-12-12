import Std

/-! Civil Code 1022–1023. The power of termination and its consequences. -/
namespace CnLaw.Semantics.PortraitLicence

inductive Term | unspecified | unclear | fixed deriving DecidableEq
inductive Party | portraitHolder | licensee deriving DecidableEq

/-- Article 1022: power of termination under this article, apart from other contractual grounds. -/
def mayTerminate (term : Term) (party : Party) (properReason : Bool) : Bool :=
  match term with
  | .unspecified | .unclear => true
  | .fixed => party == .portraitHolder && properReason

theorem fixed_term_iff (p : Party) (r : Bool) :
    mayTerminate .fixed p r = true ↔ p = .portraitHolder ∧ r = true := by
  cases p <;> cases r <;> decide

theorem indefinite_either_party (p : Party) (r : Bool) :
    mayTerminate .unspecified p r = true ∧ mayTerminate .unclear p r = true := by
  exact ⟨rfl, rfl⟩

/-- A proposed exercise complies with the article's notice requirement only with reasonable advance notice. -/
def exerciseWithNotice (term : Term) (party : Party) (properReason reasonableAdvanceNotice : Bool) : Bool :=
  mayTerminate term party properReason && reasonableAdvanceNotice

theorem exercise_requires_both (t : Term) (p : Party) (r n : Bool) :
    exerciseWithNotice t p r n = true ↔ mayTerminate t p r = true ∧ n = true := by
  simp [exerciseWithNotice]

/-- Article 1022(2), final sentence. Inputs concern an actual fixed-term termination on proper grounds.
    The loss must be caused by the termination. The exception turns on reasons not attributable to the holder. -/
def paragraphTwoCompensation (terminationCausedLoss reasonNotAttributable : Bool) : Bool :=
  terminationCausedLoss && !reasonNotAttributable

theorem compensation_iff (loss exempt : Bool) :
    paragraphTwoCompensation loss exempt = true ↔ loss = true ∧ exempt = false := by
  cases loss <;> cases exempt <;> decide

/-- Article 1023 gives two different instructions for applying provisions by reference. -/
inductive Subject | nameLicence | naturalPersonVoice
inductive Analogy | portraitLicensing | portraitProtection deriving DecidableEq
def provisionsByReference : Subject → Analogy
  | .nameLicence => .portraitLicensing
  | .naturalPersonVoice => .portraitProtection

theorem distinct_analogies :
    provisionsByReference .nameLicence ≠ provisionsByReference .naturalPersonVoice := by decide

theorem notice_and_loss_examples :
    exerciseWithNotice .unclear .licensee false false = false ∧
    exerciseWithNotice .unclear .licensee false true = true ∧
    exerciseWithNotice .fixed .licensee true true = false ∧
    exerciseWithNotice .fixed .portraitHolder true true = true ∧
    paragraphTwoCompensation true true = false ∧
    paragraphTwoCompensation true false = true := by decide

end CnLaw.Semantics.PortraitLicence
