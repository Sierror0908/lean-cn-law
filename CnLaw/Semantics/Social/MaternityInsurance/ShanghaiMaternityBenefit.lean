import CnLaw.Kernel.Interpretation

/-!
# 上海从业妇女生育待遇：历史材料、经办调整和现行核验（#252）

历史案件的计生证明要求、2021 年调整的审核入口、现行材料核验分别建模。
办事指南显示的条件、经办机构认定和实际给付分别记录。
-/

namespace CnLaw.Semantics.ShanghaiMaternityBenefit

open CnLaw.Interpretation

inductive Gate where
  | verified
  | missingRequiredRecord
  | needsReview
  deriving DecidableEq, BEq, Repr

/-- The certificate requirement applied by the court under the earlier procedure. -/
def historicalCertificateGate : Option Bool → Gate
  | some true => .verified
  | some false => .missingRequiredRecord
  | none => .needsReview

inductive Channel where
  | communityCounterOrGeneralPortal
  | childbirthPortal
  deriving DecidableEq

/-- Exit dates concern new requests to the separate family-planning audit service. -/
def separateAuditAcceptsNewRequest (day : Nat) : Channel → Bool
  | .communityCounterOrGeneralPortal => decide (day < 20201229)
  | .childbirthPortal => decide (day < 20210101)

inductive Evidence where
  | verifiedSubmission
  | verifiedRetrieval
  | verifiedCommitment
  | unresolved
  | confirmedMissing
  deriving DecidableEq

/-- An undertaking is available for relevant birth evidence; it has its own authorized scope. -/
def evidenceGate (commitmentAllowed : Bool) : Evidence → Gate
  | .verifiedSubmission | .verifiedRetrieval => .verified
  | .verifiedCommitment => if commitmentAllowed then .verified else .needsReview
  | .unresolved => .needsReview
  | .confirmedMissing => .missingRequiredRecord

structure Claim where
  /-- The claimant is a covered Shanghai employee and the notice governs the application. -/
  noticeApplies : Bool
  /-- The case meets the remaining conditions under Section I, independently verified. -/
  substantiveConditions : Option Bool
  identity : Evidence
  birthEvidence : Evidence
  medicalEvidence : Evidence
  married : Bool
  oldPlanningCertificate : Option Bool
  guideStillShowsOldCondition : Bool

private def basis : AuthorityBasis :=
  ⟨.adminNormative, "上海关于进一步完善生育保险有关政策的通知",
    "沪医保规〔2026〕5号", some 20260701, some 20270701, "从业妇女的申领条件与材料核验"⟩

inductive Check where
  | qualificationsAndEvidenceVerified
  | substantiveConditionUnsatisfied
  | evidenceIncomplete
  deriving DecidableEq, BEq, Repr

/-- Check the defined 2026 notice pathway. Actual payment and the employer/fund split are separate. -/
def currentCheck (day : Nat) (c : Claim) : Option Check := do
  if !(basis.activeOn day && c.noticeApplies) then none
  else
    let qualified ← c.substantiveConditions
    if !qualified then some .substantiveConditionUnsatisfied
    else if evidenceGate false c.identity = .verified ∧
            evidenceGate true c.birthEvidence = .verified ∧
            evidenceGate false c.medicalEvidence = .verified then
      some .qualificationsAndEvidenceVerified
    else some .evidenceIncomplete

/-- Marriage, the old certificate and guide display do not change this notice's scoped check. -/
theorem current_check_independent_of_legacy_fields (day : Nat) (c : Claim) (married : Bool)
    (certificate : Option Bool) (guide : Bool) :
    currentCheck day { c with
      married := married
      oldPlanningCertificate := certificate
      guideStillShowsOldCondition := guide } = currentCheck day c := rfl

theorem retrieved_record_matches_submitted_record (commitmentAllowed : Bool) :
    evidenceGate commitmentAllowed .verifiedRetrieval =
      evidenceGate commitmentAllowed .verifiedSubmission := rfl

theorem commitment_is_scoped_to_authorized_evidence :
    evidenceGate true .verifiedCommitment = .verified ∧
    evidenceGate false .verifiedCommitment = .needsReview := ⟨rfl, rfl⟩

theorem outside_notice_window_stays_open (day : Nat) (c : Claim)
    (h : day < 20260701 ∨ 20270701 ≤ day) : currentCheck day c = none := by
  rcases h with h | h
  · simp [currentCheck, basis, AuthorityBasis.activeOn, Nat.not_le.mpr h]
  · simp [currentCheck, basis, AuthorityBasis.activeOn, Nat.not_lt.mpr h]

theorem substantive_conditions_unconfirmed_stay_open (day : Nat) (c : Claim)
    (h : c.substantiveConditions = none) : currentCheck day c = none := by
  simp [currentCheck, h]

theorem audit_entry_closed_in_two_steps :
    separateAuditAcceptsNewRequest 20201228 .communityCounterOrGeneralPortal = true ∧
    separateAuditAcceptsNewRequest 20201229 .communityCounterOrGeneralPortal = false ∧
    separateAuditAcceptsNewRequest 20201231 .childbirthPortal = true ∧
    separateAuditAcceptsNewRequest 20210101 .childbirthPortal = false := by
  decide

end CnLaw.Semantics.ShanghaiMaternityBenefit
