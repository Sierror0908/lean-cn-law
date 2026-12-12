import CnLaw.Kernel.Organization

/-! Insurance Law (2015), Arts. 33–34 and SPC Interpretation III (2020), Arts. 1–3.
    See docs/death-insurance-consent.md for scope and evidentiary assumptions. -/
namespace CnLaw.Semantics.DeathInsuranceConsent

open CnLaw.Organization

inductive Form where
  | written | oral | other
  deriving DecidableEq, Repr

inductive Timing where
  | atFormation | laterRatification
  deriving Repr

/-- Established facts about this insured and this policy. The last three constructors
    encode the complete predicates of Art. 1(2), including evidentiary sufficiency. -/
inductive Evidence where
  | personal (form : Form) (time : Timing) (agreesToCover : Bool) (acceptedFen : Option Nat)
  | knownProxySignatureWithoutObjection
  | approvedPolicyholdersBeneficiary
  | otherSufficientProofOfAgreement
  deriving Repr

def supports (sumFen : Nat) : Evidence → Bool
  | .personal _ _ agrees amount => agrees && amount == some sumFen
  | .knownProxySignatureWithoutObjection | .approvedPolicyholdersBeneficiary
  | .otherSufficientProofOfAgreement => true

/-- A negative finding requires completed fact-finding across all routes. -/
def consent (sumFen : Nat) (facts : List Evidence) (complete : Bool) : FactStatus :=
  if facts.any (supports sumFen) then .established
  else if complete then .negated else .undetermined

/-- Established notifications by the insured withdrawing the same prior consent.
    Record written notice if present, even alongside other forms. -/
structure Notices where
  insurer : Option Form
  policyholder : Option Form
  deriving Repr

def bothWritten (n : Notices) : Bool :=
  n.insurer == some .written && n.policyholder == some .written

inductive Finding where
  | unresolved
  | invalidUnderArt34
  | consentMet
  | mayRecognizeTermination
  deriving DecidableEq, Repr

/-- Art. 3 review for death cover taken out on another person. The interest finding
    concerns formation. Outside the adult/interest scope or malformed sum, abstain. -/
def review (fullyCapableAdult : Bool) (interest : FactStatus) (sumFen : Nat)
    (facts : List Evidence) (complete : Bool) (n : Notices) : Option Finding :=
  if fullyCapableAdult && interest == .established && sumFen > 0 then
    match consent sumFen facts complete with
    | .undetermined => some .unresolved
    | .negated => some .invalidUnderArt34
    | .established => some (if bothWritten n then .mayRecognizeTermination else .consentMet)
  else none

variable (a : Bool) (i : FactStatus) (s : Nat) (xs : List Evidence) (c : Bool) (n : Notices)

theorem abstain_iff :
    review a i s xs c n = none ↔ a = false ∨ i ≠ .established ∨ s = 0 := by
  cases a <;> cases i <;> cases s <;> simp [review] <;> split <;> simp

theorem personal_iff (f : Form) (t : Timing) (b : Bool) (m : Option Nat) :
    supports s (.personal f t b m) = true ↔ b = true ∧ m = some s := by
  simp [supports]

theorem consent_iff :
    consent s xs c = .established ↔ ∃ e ∈ xs, supports s e = true := by
  simp [consent, List.any_eq_true]
  split <;> simp_all <;> split <;> simp

theorem no_support (h : ∀ e ∈ xs, supports s e = false) (hs : 0 < s) :
    review true .established s xs c n =
      some (if c then .invalidUnderArt34 else .unresolved) := by
  have hn : xs.any (supports s) = false := by simpa [List.any_eq_false] using h
  cases c <;> simp [review, hs, consent, hn]

theorem sufficient (e : Evidence) (he : e ∈ xs) (hp : supports s e = true) (hs : 0 < s) :
    review true .established s xs c n =
      some (if bothWritten n then .mayRecognizeTermination else .consentMet) := by
  simp [review, hs, (consent_iff s xs c).mpr ⟨e, he, hp⟩]

theorem deemed_routes (hs : 0 < s)
    (h : .knownProxySignatureWithoutObjection ∈ xs ∨
         .approvedPolicyholdersBeneficiary ∈ xs ∨ .otherSufficientProofOfAgreement ∈ xs) :
    consent s xs c = .established ∧
    review true .established s xs c n =
      some (if bothWritten n then .mayRecognizeTermination else .consentMet) := by
  have hc : consent s xs c = .established := by
    apply (consent_iff s xs c).mpr
    rcases h with h | h | h <;> exact ⟨_, h, rfl⟩
  exact ⟨hc, by simp [review, hs, hc]⟩

theorem oral_ratification_and_formation (hs : 0 < s) (f : Form) :
    let result := some (if bothWritten n then Finding.mayRecognizeTermination else .consentMet)
    review true .established s (.personal .oral .laterRatification true (some s) :: xs) c n =
      result ∧
    review true .established s (.personal f .atFormation true (some s) :: xs) c n =
      result := by
  simp [review, hs, consent, supports]

theorem termination_iff :
    review a i s xs c n = some .mayRecognizeTermination ↔
      a = true ∧ i = .established ∧ 0 < s ∧ (∃ e ∈ xs, supports s e = true) ∧
      n.insurer = some .written ∧ n.policyholder = some .written := by
  rw [← consent_iff s xs c]
  cases hc : consent s xs c <;> simp [review, hc, bothWritten, and_assoc]

theorem either_missing (h : n.insurer = none ∨ n.policyholder = none) :
    review a i s xs c n ≠ some .mayRecognizeTermination := by
  rw [Ne, termination_iff]
  rcases h with h | h <;> simp [h]

example : review true .established 20000000
    [.personal .oral .laterRatification true (some 20000000)] true
    ⟨some .written, none⟩ = some .consentMet := by decide

end CnLaw.Semantics.DeathInsuranceConsent
