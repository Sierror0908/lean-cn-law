import Std

/-! SPC Interpretation [2014] No. 9, Article 8. The proceedings concern the employee
or a close relative. All facts refer to the same employee, third party and injury
at the time relevant to the challenged decision or claim.
A positive factual premise must be established. The functions review specific
grounds and requests. None of their result types contains a benefits award. -/

namespace CnLaw.Semantics.ThirdPartyWorkInjury

/-- `none` means unascertained. Receipt concerns civil compensation obtained by
the employee or close relative. A judgment or an insurer's transfer to a hospital
alone does not establish their receipt. -/
structure CivilHistory where
  suedThirdParty : Option Bool
  receivedCivilCompensation : Option Bool
  deriving DecidableEq, Repr

inductive RecognitionRefusal where
  | nonAcceptance
  | negativeDetermination
  deriving DecidableEq, Repr

inductive RecognitionGround where
  | priorSuit
  | compensationReceived
  | other
  deriving DecidableEq, Repr

inductive RecognitionGroundReview where
  | legallyInsufficient
  | contradictedByEvidence
  | needsCivilEvidence
  | outsideParagraph
  deriving DecidableEq, Repr

private def assessRecognitionFact : Option Bool → RecognitionGroundReview
  | some true => .legallyInsufficient
  | some false => .contradictedByEvidence
  | none => .needsCivilEvidence

/-- Paragraph 1. The same test applies to nonacceptance and a negative determination.
Even an established suit or receipt cannot by itself justify either refusal. -/
def reviewRecognitionGround (thirdPartyCausedInjury : Bool) (ground : RecognitionGround)
    (history : CivilHistory) : RecognitionGroundReview :=
  if thirdPartyCausedInjury then
    match ground with
    | .priorSuit => assessRecognitionFact history.suedThirdParty
    | .compensationReceived => assessRecognitionFact history.receivedCivilCompensation
    | .other => .outsideParagraph
  else .outsideParagraph

/-- Returns the challenged act when paragraph 1 rejects an established
civil ground. Use `reviewRecognitionGround` for evidence findings. -/
def reviewRecognition (thirdPartyCausedInjury : Bool) (refusal : RecognitionRefusal)
    (ground : RecognitionGround) (history : CivilHistory) : Option RecognitionRefusal :=
  if reviewRecognitionGround thirdPartyCausedInjury ground history = .legallyInsufficient
  then some refusal else none

theorem recognition_returns_only_challenged (caused : Bool) (act returned : RecognitionRefusal)
    (ground : RecognitionGround) (h : CivilHistory) :
    reviewRecognition caused act ground h = some returned ↔
      reviewRecognitionGround caused ground h = .legallyInsufficient ∧ act = returned := by
  unfold reviewRecognition
  split <;> simp_all

private theorem recognized_fact_iff (fact : Option Bool) :
    assessRecognitionFact fact = .legallyInsufficient ↔ fact = some true := by
  cases fact with
  | none => decide
  | some b => cases b <;> decide

theorem recognition_suit_ground (caused : Bool) (act : RecognitionRefusal) (h : CivilHistory) :
    reviewRecognition caused act .priorSuit h = some act ↔
      caused = true ∧ h.suedThirdParty = some true := by
  cases caused <;> simp [recognition_returns_only_challenged, reviewRecognitionGround, recognized_fact_iff]

theorem recognition_compensation_ground (caused : Bool) (act : RecognitionRefusal) (h : CivilHistory) :
    reviewRecognition caused act .compensationReceived h = some act ↔
      caused = true ∧ h.receivedCivilCompensation = some true := by
  cases caused <;> simp [recognition_returns_only_challenged, reviewRecognitionGround, recognized_fact_iff]

theorem recognition_other_ground (caused : Bool) (act : RecognitionRefusal) (h : CivilHistory) :
    reviewRecognition caused act .other h = none := by
  cases caused <;> rfl

theorem recognition_evidence_examples (other : Option Bool) :
    reviewRecognitionGround true .priorSuit ⟨some false, other⟩ = .contradictedByEvidence ∧
    reviewRecognitionGround true .priorSuit ⟨none, other⟩ = .needsCivilEvidence ∧
    reviewRecognitionGround true .compensationReceived ⟨other, some false⟩ = .contradictedByEvidence ∧
    reviewRecognitionGround true .compensationReceived ⟨other, none⟩ = .needsCivilEvidence := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Paragraph 2. `suedAgencyForBenefits` is the employee's or close relative's
administrative action seeking benefits. The other suit is against the third party.
False means this paragraph supplies no conclusion on the benefit claim. -/
def supportsBenefitClaim (thirdPartyCausedInjury recognitionIssued suedAgencyForBenefits : Bool)
    (history : CivilHistory) : Bool :=
  thirdPartyCausedInjury && recognitionIssued && suedAgencyForBenefits &&
    (history.suedThirdParty == some false || history.receivedCivilCompensation == some false)

theorem benefit_claim_iff (caused recognized claim : Bool) (h : CivilHistory) :
    supportsBenefitClaim caused recognized claim h = true ↔
      caused = true ∧ recognized = true ∧ claim = true ∧
        (h.suedThirdParty = some false ∨ h.receivedCivilCompensation = some false) := by
  simp [supportsBenefitClaim, and_assoc]

inductive BenefitItem where
  | nonmedical
  /-- Amounts in fen. Count only payment actually made by or on behalf of this
  third party for this expense by the relevant time. -/
  | medical (billFen : Nat) (actualThirdPartyPaymentFen : Option Nat)
  deriving DecidableEq, Repr

inductive PaymentRefusalReview where
  | outsideParagraph
  | rejectsSuitGround
  | contradictedSuitGround
  | needsSuitEvidence
  | needsPaymentEvidence
  | medical (exceptedFen assessSeparatelyFen : Nat)
  deriving DecidableEq, Repr

/-- Paragraph 3. The input is a third-party-caused occupational injury and an
agency refusal on the ground that a civil suit was filed. No prior positive
administrative determination is added as a separate condition in this paragraph.
Neither the bill nor civil compensation in general proves a medical payment. -/
def reviewPaymentRefusal (thirdPartyCausedWorkInjury refusedBecauseOfSuit : Bool)
    (history : CivilHistory) (item : BenefitItem) : PaymentRefusalReview :=
  if thirdPartyCausedWorkInjury && refusedBecauseOfSuit then
    match history.suedThirdParty, item with
    | some false, _ => .contradictedSuitGround
    | none, _ => .needsSuitEvidence
    | some true, .nonmedical => .rejectsSuitGround
    | some true, .medical _ none => .needsPaymentEvidence
    | some true, .medical bill (some paid) =>
      if paid ≤ bill then .medical paid (bill - paid) else .needsPaymentEvidence
  else .outsideParagraph

theorem payment_refusal_outside_iff (workInjury suitGround : Bool) (h : CivilHistory) (item : BenefitItem) :
    reviewPaymentRefusal workInjury suitGround h item = .outsideParagraph ↔
      ¬ (workInjury = true ∧ suitGround = true) := by
  unfold reviewPaymentRefusal
  split <;> simp_all
  split <;> try simp
  split <;> simp

theorem payment_suit_evidence (compensation : Option Bool) (item : BenefitItem) :
    reviewPaymentRefusal true true ⟨some false, compensation⟩ item = .contradictedSuitGround ∧
    reviewPaymentRefusal true true ⟨none, compensation⟩ item = .needsSuitEvidence := ⟨rfl, rfl⟩

theorem nonmedical_refusal (compensation : Option Bool) :
    reviewPaymentRefusal true true ⟨some true, compensation⟩ .nonmedical = .rejectsSuitGround := rfl

theorem medical_exception_exact (compensation : Option Bool) (bill paid : Nat) (valid : paid ≤ bill) :
    reviewPaymentRefusal true true ⟨some true, compensation⟩ (.medical bill (some paid)) =
      .medical paid (bill - paid) ∧ paid + (bill - paid) = bill := by
  constructor
  · simp [reviewPaymentRefusal, valid]
  · omega

theorem medical_evidence_unresolved (compensation : Option Bool) (bill paid : Nat) (over : bill < paid) :
    reviewPaymentRefusal true true ⟨some true, compensation⟩ (.medical bill none) = .needsPaymentEvidence ∧
    reviewPaymentRefusal true true ⟨some true, compensation⟩ (.medical bill (some paid)) =
      .needsPaymentEvidence := by
  simp [reviewPaymentRefusal, Nat.not_le.mpr over]

theorem medical_zero_and_one_fen (compensation : Option Bool) (n : Nat) :
    reviewPaymentRefusal true true ⟨some true, compensation⟩ (.medical n (some 0)) = .medical 0 n ∧
    reviewPaymentRefusal true true ⟨some true, compensation⟩ (.medical n (some n)) = .medical n 0 ∧
    reviewPaymentRefusal true true ⟨some true, compensation⟩ (.medical (n + 1) (some n)) =
      .medical n 1 := by
  simp [reviewPaymentRefusal]

/-- A civil settlement received without a suit and a pending uncompensated suit
each satisfy paragraph 2. A compensated claimant who sued can still invoke paragraph 3. -/
theorem proceedings_examples :
    reviewRecognition true .nonAcceptance .compensationReceived ⟨some false, some true⟩ =
      some .nonAcceptance ∧
    reviewRecognition true .negativeDetermination .priorSuit ⟨some true, some false⟩ =
      some .negativeDetermination ∧
    supportsBenefitClaim true true true ⟨some false, some true⟩ = true ∧
    supportsBenefitClaim true true true ⟨some true, some false⟩ = true ∧
    supportsBenefitClaim true true true ⟨some true, some true⟩ = false ∧
    reviewPaymentRefusal true true ⟨some true, some true⟩ .nonmedical = .rejectsSuitGround ∧
    supportsBenefitClaim true true true ⟨none, none⟩ = false := by decide

/-- ¥10,000 bill, ¥4,000 actually paid vs. a judgment known to remain unpaid. -/
theorem medical_bill_examples :
    reviewPaymentRefusal true true ⟨some true, some true⟩ (.medical 1_000_000 (some 400_000)) =
      .medical 400_000 600_000 ∧
    reviewPaymentRefusal true true ⟨some true, some false⟩ (.medical 1_000_000 (some 0)) =
      .medical 0 1_000_000 := by decide

/-- A verified payment on the third party's behalf to the hospital for this bill
can establish an expense amount while receipt of civil compensation stays unknown. -/
theorem direct_hospital_payment_example :
    reviewRecognitionGround true .compensationReceived ⟨some true, none⟩ = .needsCivilEvidence ∧
    reviewPaymentRefusal true true ⟨some true, none⟩ (.medical 1_000_000 (some 400_000)) =
      .medical 400_000 600_000 := by decide

end CnLaw.Semantics.ThirdPartyWorkInjury
