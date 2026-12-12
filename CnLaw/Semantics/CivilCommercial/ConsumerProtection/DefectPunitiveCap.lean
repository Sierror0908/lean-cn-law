import CnLaw.Generated.CivilCommercial.ConsumerProtectionLaw
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition

/-! Consumer Rights Protection Law, Article 55(2), 2013 amendment effective
2014-03-15. This module checks the statutory elements and the upper limit for
one injured person (a consumer or another victim) under this cause of action. -/

namespace CnLaw.Semantics.ConsumerDefectPunitiveCap

theorem sources_exist :
    (TextPosition.ofPath? Generated.corpusDigest?
      Generated.ConsumerProtectionLaw.sec_55 [2]).isSome = true ∧
    (TextPosition.ofPath? Generated.corpusDigest?
      Generated.ConsumerProtectionLaw.sec_49 [1]).isSome = true ∧
    (TextPosition.ofPath? Generated.corpusDigest?
      Generated.ConsumerProtectionLaw.sec_51 [1]).isSome = true := by decide

inductive Harm where
  | death
  | seriousHealthDamage
  | belowThreshold
  deriving DecidableEq, Repr

/-- Findings about the same operator, defect, supply and victim.
`operatorKnew` refers to knowledge before or at the time of supply.
`causedHarm` concerns the causal link between the defective supply and the
victim's recorded harm. An unestablished finding is `none`. -/
structure Facts where
  defect : Option Bool
  operatorKnew : Option Bool
  suppliedToConsumer : Option Bool
  causedHarm : Option Bool
  harm : Option Harm
  deriving Repr

def established (f : Facts) : Prop :=
  f.defect = some true ∧ f.operatorKnew = some true ∧ f.suppliedToConsumer = some true ∧
    f.causedHarm = some true ∧ (f.harm = some .death ∨ f.harm = some .seriousHealthDamage)

def failedElement (f : Facts) : Prop :=
  f.defect = some false ∨ f.operatorKnew = some false ∨ f.suppliedToConsumer = some false ∨
    f.causedHarm = some false ∨ f.harm = some .belowThreshold

instance (f : Facts) : Decidable (established f) := by unfold established; infer_instance
instance (f : Facts) : Decidable (failedElement f) := by unfold failedElement; infer_instance

inductive Result where
  | unresolved
  | inapplicable
  | cap (ceilingFen : Nat)
  deriving DecidableEq, Repr

/-- The confirmed loss amount is determined under applicable law outside this
calculation. The ceiling is an arithmetic limit in fen, with any award left
to the adjudicator. Confirmed failure of an element suffices for inapplicability. -/
def assess (f : Facts) (lossFen : Option Nat) : Result :=
  if failedElement f then .inapplicable
  else if established f then
    match lossFen with
    | some loss => .cap (2 * loss)
    | none => .unresolved
  else .unresolved

private theorem established_not_failed {f : Facts} (h : established f) :
    ¬ failedElement f := by
  rcases h with ⟨defect, knew, supplied, caused, death | serious⟩
  · simp [failedElement, defect, knew, supplied, caused, death]
  · simp [failedElement, defect, knew, supplied, caused, serious]

theorem inapplicable_iff (f : Facts) (loss : Option Nat) :
    assess f loss = .inapplicable ↔ failedElement f := by
  by_cases missing : failedElement f
  · simp [assess, missing]
  · by_cases found : established f <;> cases loss <;> simp [assess, missing, found]

theorem unresolved_iff (f : Facts) (loss : Option Nat) :
    assess f loss = .unresolved ↔ ¬ failedElement f ∧ (¬ established f ∨ loss = none) := by
  by_cases missing : failedElement f
  · simp [assess, missing]
  · by_cases found : established f <;> cases loss <;> simp [assess, missing, found]

theorem cap_iff (f : Facts) (loss : Option Nat) (cap : Nat) :
    assess f loss = .cap cap ↔ established f ∧ ∃ n, loss = some n ∧ cap = 2 * n := by
  by_cases found : established f
  · have clear := established_not_failed found
    cases loss <;> simp [assess, clear, found, eq_comm]
  · by_cases missing : failedElement f <;> simp [assess, missing, found]

theorem zero_loss_cap (f : Facts) (found : established f) :
    assess f (some 0) = .cap 0 := (cap_iff ..).2 ⟨found, 0, rfl, rfl⟩

theorem inclusive_boundary (f : Facts) (loss cap : Nat)
    (result : assess f (some loss) = .cap cap) :
    2 * loss ≤ cap ∧ ¬ (2 * loss + 1 ≤ cap) := by
  obtain ⟨_, n, hn, hc⟩ := (cap_iff ..).1 result
  cases hn
  omega

private def seriousInjury : Facts :=
  ⟨some true, some true, some true, some true, some .seriousHealthDamage⟩

theorem acceptance_example :
    assess seriousInjury (some 2_000_000) = .cap 4_000_000 ∧
    4_000_000 ≤ 2 * 2_000_000 ∧ ¬ (4_000_001 ≤ 2 * 2_000_000) ∧
    assess { seriousInjury with harm := some .belowThreshold } (some 2_000_000) =
      .inapplicable ∧
    assess { seriousInjury with operatorKnew := none } (some 2_000_000) = .unresolved ∧
    assess seriousInjury none = .unresolved := by decide

end CnLaw.Semantics.ConsumerDefectPunitiveCap
