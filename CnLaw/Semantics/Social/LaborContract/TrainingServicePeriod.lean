import CnLaw.Generated.Social.LaborContractLaw
import CnLaw.Generated.Social.LaborContractLawImpl
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition

/-!
# 专项培训服务期违约金

《劳动合同法》2012 年修正本第 22 条与国务院令第 535 号《劳动合同法实施条例》
第 16、26 条。只核验企业专项专业技术培训，不认定证据、解除合法性或约定效力，
也不核算特殊待遇损失赔偿或事业单位脱产全日制学历教育违约责任。
-/

namespace CnLaw.Semantics.TrainingServicePeriod

/-- Only the five listed grounds in Article 26(2) of the Regulations. -/
inductive Art26Ground where
  | seriousRulesViolation
  | seriousDerelictionOrMalpracticeWithMajorHarm
  | concurrentEmploymentWithSeriousImpactOrRefusalToCorrect
  | fraudCoercionOrExploitationAffectingContract
  | criminalLiability
  deriving DecidableEq, Repr

def Art26Ground.item : Art26Ground → Nat
  | .seriousRulesViolation => 1
  | .seriousDerelictionOrMalpracticeWithMajorHarm => 2
  | .concurrentEmploymentWithSeriousImpactOrRefusalToCorrect => 3
  | .fraudCoercionOrExploitationAffectingContract => 4
  | .criminalLiability => 5

private def position (sec : Sec) (path : StructuralPath) : Option TextPosition :=
  TextPosition.ofPath? Generated.corpusDigest? sec path

def agreementProvision : Option TextPosition :=
  position Generated.LaborContractLaw.sec_22 [1]

def capProvision : Option TextPosition :=
  position Generated.LaborContractLaw.sec_22 [2]

def feeProvision : Option TextPosition :=
  position Generated.LaborContractLawImpl.sec_16 []

def article38ExclusionProvision : Option TextPosition :=
  position Generated.LaborContractLawImpl.sec_26 [1]

def Art26Ground.provision (ground : Art26Ground) : Option TextPosition :=
  position Generated.LaborContractLawImpl.sec_26 [2, ground.item]

theorem provisions_pinned :
    agreementProvision.isSome = true ∧ capProvision.isSome = true ∧
      feeProvision.isSome = true ∧ article38ExclusionProvision.isSome = true ∧
      ∀ ground : Art26Ground, ground.provision.isSome = true := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro ground
  cases ground <;> decide

/-- Article 16 totals in fen for the same worker and training. Entries must be
verified, employer-paid, attributable and counted only once. An unresolved
category is not entered as zero. -/
structure Fees where
  documentedTrainingFen : Nat
  trainingTravelFen : Nat
  otherDirectFen : Nat
  deriving DecidableEq, Repr

def Fees.qualifiedFen (fees : Fees) : Nat :=
  fees.documentedTrainingFen + fees.trainingTravelFen + fees.otherDirectFen

/-- Enterprise-funded specialized professional/technical training and
applicability of this rule have been determined externally before using `confirmed`. -/
inductive Scope where
  | confirmed
  | outsideModel
  | unverified
  deriving DecidableEq, Repr

/-- An established trigger or exclusion for the assessed departure. A finding
of worker breach excludes an Article 38 exit. `employerArt26` requires a
lawful employer termination on that particular ground, not merely an allegation. -/
inductive Departure where
  | workerBreach
  | workerArticle38
  | employerArt26 (ground : Art26Ground)
  | employerWithoutWorkerFault
  /-- Includes other employer grounds (e.g. failure to meet probationary
  hiring conditions), negotiated exits and unverified or contested bases. -/
  | unresolvedOrOther
  deriving DecidableEq, Repr

inductive Agreement where
  /-- There is no agreed service-period penalty for the assessed departure. -/
  | noAgreedPenalty
  /-- Confirmed stipulated amount for this departure, not a finding of enforceability. -/
  | stipulated (fen : Nat)
  deriving DecidableEq, Repr

/-- Same verified units for agreed duration and credited performance.
Enter only if uniform allocation over that period is established. -/
structure UniformService where
  total : Nat
  served : Nat
  deriving DecidableEq, Repr

structure Facts where
  scope : Scope := .unverified
  departure : Departure := .unresolvedOrOther
  fees : Option Fees := none
  agreement : Option Agreement := none
  uniformService : Option UniformService := none
  deriving DecidableEq, Repr

inductive AgreementCheck where
  | outsideModel
  | pending
  | noAgreedPenalty
  | checked (withinFeeCap : Bool)
  deriving DecidableEq, Repr

private def withinFeeCap (agreed fee : Nat) : Bool := decide (agreed ≤ fee)

/-- Article 22(2)'s ceiling on the agreed amount applies independently of
departure, credited service and allocation. This is only a comparison, not
a finding that the agreement is enforceable. -/
def checkAgreement (f : Facts) : AgreementCheck :=
  match f.scope with
  | .outsideModel => .outsideModel
  | .unverified => .pending
  | .confirmed =>
    match f.agreement, f.fees with
    | some .noAgreedPenalty, _ => .noAgreedPenalty
    | some (.stipulated agreed), some fees => .checked (withinFeeCap agreed fees.qualifiedFen)
    | _, _ => .pending

theorem agreement_scope_gates (f : Facts) :
    checkAgreement { f with scope := .outsideModel } = .outsideModel ∧
    checkAgreement { f with scope := .unverified } = .pending := ⟨rfl, rfl⟩

theorem agreement_evidence_gates (f : Facts) (agreed : Nat) :
    checkAgreement { f with scope := .confirmed, agreement := none } = .pending ∧
    checkAgreement { f with scope := .confirmed, agreement := some .noAgreedPenalty } =
      .noAgreedPenalty ∧
    checkAgreement { f with
      scope := .confirmed, agreement := some (.stipulated agreed), fees := none } = .pending :=
  ⟨rfl, rfl, rfl⟩

theorem agreement_checks_iff (f : Facts) (fees : Fees) (agreed : Nat) :
    let c := checkAgreement { f with
      scope := .confirmed, agreement := some (.stipulated agreed), fees := some fees }
    (c = .checked true ↔ agreed ≤ fees.qualifiedFen) ∧
    (c = .checked false ↔ fees.qualifiedFen < agreed) := by
  simp [checkAgreement, withinFeeCap]

structure Bounds where
  trainingFeeCapFen : Nat
  agreementWithinFeeCap : Bool
  /-- Greatest whole-fen amount within the stipulated amount and both
  statutory ceilings. This is not a determination that the amount is owed. -/
  claimCapFen : Nat
  deriving DecidableEq, Repr

inductive Result where
  | outsideModel
  | pending
  /-- No claim on this assessed basis. Other remedies are not determined. -/
  | noClaim
  | bounded (bounds : Bounds)
  deriving DecidableEq, Repr

private def assessTrigger (f : Facts) : Result :=
  match f.agreement, f.fees, f.uniformService with
  | some .noAgreedPenalty, _, _ => .noClaim
  | some (.stipulated agreed), some fees, some s =>
    if s.total = 0 ∨ s.total < s.served then .pending
    else
      let fee := fees.qualifiedFen
      .bounded ⟨fee, withinFeeCap agreed fee, min agreed (fee * (s.total - s.served) / s.total)⟩
  | _, _, _ => .pending

/-- Absence of needed evidence yields pending, unless a confirmed exclusion
already resolves this claim. Nonuniform allocation is not inferred. -/
def assess (f : Facts) : Result :=
  match f.scope with
  | .outsideModel => .outsideModel
  | .unverified => .pending
  | .confirmed =>
    match f.departure with
    | .workerArticle38 | .employerWithoutWorkerFault => .noClaim
    | .unresolvedOrOther => .pending
    | .workerBreach | .employerArt26 _ => assessTrigger f

theorem scope_gates (f : Facts) :
    assess { f with scope := .outsideModel } = .outsideModel ∧
    assess { f with scope := .unverified } = .pending := ⟨rfl, rfl⟩

theorem departure_gates (f : Facts) :
    assess { f with scope := .confirmed, departure := .workerArticle38 } = .noClaim ∧
    assess { f with scope := .confirmed, departure := .employerWithoutWorkerFault } = .noClaim ∧
    assess { f with scope := .confirmed, departure := .unresolvedOrOther } = .pending :=
  ⟨rfl, rfl, rfl⟩

theorem employer_art26_same_caps (f : Facts) (ground : Art26Ground) :
    assess { f with departure := .employerArt26 ground } =
      assess { f with departure := .workerBreach } := by
  cases f.scope <;> rfl

theorem trigger_needs_agreement (f : Facts) :
    assess { f with scope := .confirmed, departure := .workerBreach, agreement := none } =
      .pending := rfl

theorem trigger_without_agreed_penalty (f : Facts) :
    assess { f with
      scope := .confirmed, departure := .workerBreach,
      agreement := some .noAgreedPenalty } = .noClaim := rfl

theorem stipulated_needs_fees_and_allocation (f : Facts) (agreed : Nat) :
    assess { f with
      scope := .confirmed, departure := .workerBreach,
      agreement := some (.stipulated agreed), fees := none } = .pending ∧
    assess { f with
      scope := .confirmed, departure := .workerBreach,
      agreement := some (.stipulated agreed), uniformService := none } = .pending := by
  constructor
  · rfl
  · cases f.fees <;> rfl

/-- A fully supplied worker-breach case, after scope, departure, fee evidence,
agreement and uniform allocation have been verified. Duration is still checked. -/
def confirmedCase (fees : Fees) (agreed total served : Nat) : Facts :=
  ⟨.confirmed, .workerBreach, some fees, some (.stipulated agreed), some ⟨total, served⟩⟩

theorem invalid_duration_iff (fees : Fees) (agreed total served : Nat) :
    assess (confirmedCase fees agreed total served) = .pending ↔
      total = 0 ∨ total < served := by
  by_cases h : total = 0 ∨ total < served <;> simp [confirmedCase, assess, assessTrigger, h]

theorem assessed_bounds (fees : Fees) (agreed total served : Nat)
    (ht : 0 < total) (hs : served ≤ total) :
    assess (confirmedCase fees agreed total served) =
      .bounded ⟨fees.qualifiedFen, decide (agreed ≤ fees.qualifiedFen),
        min agreed (fees.qualifiedFen * (total - served) / total)⟩ := by
  simp [confirmedCase, assess, assessTrigger, withinFeeCap, Nat.ne_of_gt ht, Nat.not_lt_of_ge hs]

/-- Characterize every whole-fen candidate, comparing the remaining share
by exact cross multiplication. In particular, rounding up cannot pass. -/
theorem claim_cap_iff (fees : Fees) (agreed total served amount : Nat) (ht : 0 < total) :
    amount ≤ min agreed (fees.qualifiedFen * (total - served) / total) ↔
      amount ≤ agreed ∧ amount ≤ fees.qualifiedFen ∧
        amount * total ≤ fees.qualifiedFen * (total - served) := by
  rw [Nat.le_min, Nat.le_div_iff_mul_le ht]
  constructor
  · rintro ⟨ha, hp⟩
    have h : amount * total ≤ fees.qualifiedFen * total :=
      Nat.le_trans hp (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    exact ⟨ha, (Nat.mul_le_mul_right_iff ht).mp h, hp⟩
  · exact fun ⟨ha, _, hp⟩ => ⟨ha, hp⟩

theorem assessed_claim_iff (fees : Fees) (agreed total served amount : Nat)
    (ht : 0 < total) (hs : served ≤ total) (b : Bounds)
    (hb : assess (confirmedCase fees agreed total served) = .bounded b) :
    (b.agreementWithinFeeCap = true ↔ agreed ≤ fees.qualifiedFen) ∧
      (amount ≤ b.claimCapFen ↔ amount ≤ agreed ∧ amount ≤ fees.qualifiedFen ∧
        amount * total ≤ fees.qualifiedFen * (total - served)) := by
  rw [assessed_bounds _ _ _ _ ht hs] at hb
  cases hb
  exact ⟨decide_eq_true_iff, claim_cap_iff fees agreed total served amount ht⟩

theorem no_service_yet (fees : Fees) (agreed total : Nat) (ht : 0 < total) :
    assess (confirmedCase fees agreed total 0) =
      .bounded ⟨fees.qualifiedFen, decide (agreed ≤ fees.qualifiedFen),
        min agreed fees.qualifiedFen⟩ := by
  rw [assessed_bounds _ _ _ _ ht (Nat.zero_le _)]
  simp [Nat.mul_div_cancel _ ht]

theorem service_completed (fees : Fees) (agreed total : Nat) (ht : 0 < total) :
    assess (confirmedCase fees agreed total total) =
      .bounded ⟨fees.qualifiedFen, decide (agreed ≤ fees.qualifiedFen), 0⟩ := by
  rw [assessed_bounds _ _ _ _ ht (Nat.le_refl _)]
  simp

theorem zero_money (fees : Fees) (agreed total served : Nat)
    (ht : 0 < total) (hs : served ≤ total) (hz : fees.qualifiedFen = 0 ∨ agreed = 0) :
    assess (confirmedCase fees agreed total served) =
      .bounded ⟨fees.qualifiedFen, decide (agreed ≤ fees.qualifiedFen), 0⟩ := by
  rw [assessed_bounds _ _ _ _ ht hs]
  rcases hz with hz | hz <;> simp [hz]

theorem one_fen_threshold (fees : Fees) (agreed total served : Nat) (ht : 0 < total) :
    1 ≤ min agreed (fees.qualifiedFen * (total - served) / total) ↔
      0 < agreed ∧ total ≤ fees.qualifiedFen * (total - served) := by
  rw [Nat.le_min, Nat.le_div_iff_mul_le ht, Nat.one_mul]
  omega

theorem claim_cap_nonincreasing (fees : Fees) (agreed total earlier later : Nat)
    (h : earlier ≤ later) :
    min agreed (fees.qualifiedFen * (total - later) / total) ≤
      min agreed (fees.qualifiedFen * (total - earlier) / total) := by
  exact Nat.le_min.mpr ⟨Nat.min_le_left _ _, Nat.le_trans (Nat.min_le_right _ _)
    (Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left h _)))⟩

theorem half_served_examples :
    assess (confirmedCase ⟨2200000, 100000, 100000⟩ 2000000 36 18) =
      .bounded ⟨2400000, true, 1200000⟩ ∧
    assess (confirmedCase ⟨2200000, 100000, 100000⟩ 1000000 36 18) =
      .bounded ⟨2400000, true, 1000000⟩ := by decide

theorem over_fee_agreement_example :
    assess (confirmedCase ⟨2400000, 0, 0⟩ 2500000 36 18) =
      .bounded ⟨2400000, false, 1200000⟩ := by decide

end CnLaw.Semantics.TrainingServicePeriod
