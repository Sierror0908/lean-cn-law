import CnLaw.Generated.Social.LegalAidLaw
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition
import CnLaw.Kernel.Norm

/-! Initial notification for one suspect or defendant in one procedural stage.
CPL (2018) arts. 35, 278, 293 and Legal Aid Law (effective 2022) arts. 24–25.
Local and pilot extensions are out of scope. See docs/legal-mapping.md. -/
namespace CnLaw.Semantics.CriminalDefenseNotice

theorem aid_sources :
    (TextPosition.ofPath? Generated.corpusDigest? Generated.LegalAidLaw.sec_24 [1]).isSome = true ∧
    [[1], [1,1], [1,2], [1,3], [1,4], [1,5], [1,6], [1,7], [2]].all
      (fun p => (TextPosition.ofPath? Generated.corpusDigest?
        Generated.LegalAidLaw.sec_25 p).isSome) = true := by decide

/-- Prospective sentencing exposure is assessed before review.
The Supreme Court flag records an effective request attributable to the defendant. -/
inductive Stage where
  | suspect (lifeOrDeath : Bool)
  | trial (ordinary lifeOrDeath : Bool)
  | absent
  | highReview
  | supremeReview (requested : Bool)
  deriving Repr, DecidableEq

structure Facts where
  stage : Stage
  age : Nat
  retained : Bool := false
  relativeRetained : Bool := false
  sensoryOrSpeech : Bool := false
  adultRecognitionImpaired : Bool := false
  blindDeafMute : Bool := false
  mentalIllnessWithPartialRecognitionOrControl : Bool := false
  otherStatutory : Bool := false
  hardship : Bool := false
  otherReason : Bool := false
  deriving Repr

/-- Both flags refer to effective mandates, including Art. 293 substitution. -/
def unrepresented (f : Facts) : Bool := !(f.retained || f.relativeRetained)

inductive Ground where
  | minor | disability | recognition | exposure | reviewRequest | absent | other
  | cplDisability | cplMental | highReview
  deriving Repr, DecidableEq

def grounds : List Ground :=
  [.minor, .disability, .recognition, .exposure, .reviewRequest, .absent, .other,
   .cplDisability, .cplMental, .highReview]

def applies (f : Facts) : Ground → Bool
  | .minor => decide (f.age < 18)
  | .disability => f.sensoryOrSpeech
  | .recognition => decide (18 ≤ f.age) && f.adultRecognitionImpaired
  | .exposure => match f.stage with
    | .suspect risk | .trial _ risk => risk
    | _ => false
  | .reviewRequest => f.stage == .supremeReview true
  | .absent => f.stage == .absent
  | .other => f.otherStatutory
  | .cplDisability => f.blindDeafMute
  | .cplMental => f.mentalIllnessWithPartialRecognitionOrControl
  | .highReview => f.stage == .highReview

/-- One notice modality per assessment. None means no conclusion under these rules. -/
def notice (f : Facts) : Option NKind :=
  if unrepresented f then
    if grounds.any (applies f) then some .duty
    else if let .trial true _ := f.stage then some .permission else none
  else none

/-- General application by the person or a close relative. -/
def mayApply (f : Facts) : Bool :=
  unrepresented f && (f.hardship || f.otherReason)

/-- Art. 35(1) only. Filing and a positive eligibility finding are separate inputs. -/
def applicationDuty (f : Facts) (filed eligible : Bool) : Bool :=
  mayApply f && filed && eligible

theorem duty_iff (f : Facts) :
    notice f = some .duty ↔ unrepresented f = true ∧ ∃ g, applies f g = true := by
  have complete (g : Ground) : g ∈ grounds := by cases g <;> simp [grounds]
  unfold notice
  split <;> simp_all [List.any_eq_true]
  split <;> simp_all

theorem each_ground (f : Facts) (g : Ground) (u : unrepresented f = true)
    (h : applies f g = true) : notice f = some .duty :=
  (duty_iff f).mpr ⟨u, g, h⟩

theorem permission_iff (f : Facts) :
    notice f = some .permission ↔ unrepresented f = true ∧
      (∀ g, applies f g = false) ∧ ∃ risk, f.stage = .trial true risk := by
  have complete (g : Ground) : g ∈ grounds := by cases g <;> simp [grounds]
  cases hs : f.stage with
  | trial ordinary risk => cases ordinary <;> simp [notice, hs, List.any_eq_true, complete]
  | _ => simp [notice, hs]

theorem none_iff (f : Facts) :
    notice f = none ↔ unrepresented f = false ∨
      ((∀ g, applies f g = false) ∧ ∀ risk, f.stage ≠ .trial true risk) := by
  have complete (g : Ground) : g ∈ grounds := by cases g <;> simp [grounds]
  cases hu : unrepresented f <;> cases hs : f.stage with
  | trial ordinary risk =>
    cases ordinary <;> simp [notice, hu, hs, List.any_eq_true, complete] <;> split <;> simp
  | _ => simp [notice, hu, hs, List.any_eq_true, complete]

theorem notice_independent (f : Facts) (poor other : Bool) :
    notice { f with hardship := poor, otherReason := other } = notice f := by
  have h : applies { f with hardship := poor, otherReason := other } = applies f := by
    funext g
    cases g <;> rfl
  simp [notice, h, unrepresented]

theorem retained_blocks (f : Facts) (h : f.retained || f.relativeRetained) :
    notice f = none ∧ mayApply f = false := by
  simp [notice, mayApply, unrepresented, h]

theorem absent_iff (f : Facts) (h : f.stage = .absent) :
    notice f = some .duty ↔ f.retained = false ∧ f.relativeRetained = false := by
  have a : ∃ g, applies f g = true := ⟨.absent, by simp [applies, h]⟩
  simp [duty_iff, a, unrepresented]

/-- Even when several grounds apply, the output has exactly one duty entry. -/
theorem overlapping (f : Facts) (u : unrepresented f = true)
    (many : 2 ≤ (grounds.filter (applies f)).length) :
    (notice f).toList = [.duty] := by
  obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil _
    (show grounds.filter (applies f) ≠ [] from by intro e; simp [e] at many)
  rw [each_ground f g u (List.mem_filter.mp hg).2]
  rfl

theorem application_iff (f : Facts) (filed eligible : Bool) :
    applicationDuty f filed eligible = true ↔
      unrepresented f = true ∧ (f.hardship = true ∨ f.otherReason = true) ∧
      filed = true ∧ eligible = true := by
  simp [applicationDuty, mayApply, and_assoc]

/-- Vary age and means while holding all other grounds absent. -/
theorem ordinary_age (age : Nat) (poor : Bool) :
    notice { stage := .trial true false, age, hardship := poor } =
      some (if age < 18 then .duty else .permission) := by
  by_cases h : age < 18 <;> simp [notice, grounds, applies, unrepresented, h]

theorem review_boundary (age : Nat) (adult : 18 ≤ age) (requested : Bool) :
    notice { stage := .highReview, age } = some .duty ∧
    notice { stage := .supremeReview requested, age } =
      (if requested then some .duty else none) := by
  cases requested <;> simp [notice, grounds, applies, unrepresented, Nat.not_lt.mpr adult]

theorem acceptance :
    notice { stage := .trial true false, age := 17 } = some .duty ∧
    notice { stage := .trial true false, age := 18 } = some .permission ∧
    notice { stage := .absent, age := 30, relativeRetained := true } = none ∧
    notice { stage := .trial true true, age := 17, sensoryOrSpeech := true } = some .duty ∧
    applicationDuty { stage := .suspect false, age := 30, otherReason := true }
      true true = true := by decide

end CnLaw.Semantics.CriminalDefenseNotice
