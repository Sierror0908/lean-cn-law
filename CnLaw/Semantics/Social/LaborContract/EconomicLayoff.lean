import CnLaw.Generated.Social.LaborContractLaw
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition

/-! Labor Contract Law (2012 amendment, effective 2013-07-01), Art. 41(1).
This module checks only the headcount, ground evidence, and procedure of this
paragraph. None of its results determines the lawfulness of an individual dismissal. -/

namespace CnLaw.Semantics.EconomicLayoff

private def sourceAt (path : StructuralPath) : Option TextPosition :=
  TextPosition.ofPath? Generated.corpusDigest? Generated.LaborContractLaw.sec_41 path

/-- Article 41(1) in the existing amended corpus. -/
def paragraphSource : Option TextPosition := sourceAt [1]

/-- A confirmed ground certifies the entire statutory item, not just its subject.
In particular, item (3) includes the continued need after contract modification. -/
inductive Ground where
  | bankruptcyReorganization
  | seriousBusinessDifficulties
  | restructuringAfterContractModification
  | majorObjectiveEconomicChangePreventingPerformance
  deriving Repr, DecidableEq

def Ground.item : Ground → Nat
  | .bankruptcyReorganization => 1
  | .seriousBusinessDifficulties => 2
  | .restructuringAfterContractModification => 3
  | .majorObjectiveEconomicChangePreventingPerformance => 4

/-- The specific item within Article 41(1). -/
def Ground.source (g : Ground) : Option TextPosition := sourceAt [1, g.item]

theorem source_locations_exist (g : Ground) :
    paragraphSource.isSome = true ∧ g.source.isSome = true := by
  cases g <;> decide

inductive GroundEvidence where
  | pending
  | verifiedAbsent
  | confirmed (ground : Ground)
  deriving Repr, DecidableEq

/-- Verified headcounts for the same enterprise and proposed reduction.
The relevant workforce and measurement time are fact inputs. -/
structure Headcount where
  total : Nat
  planned : Nat
  deriving Repr, DecidableEq

def Headcount.Valid (h : Headcount) : Prop :=
  0 < h.total ∧ h.planned ≤ h.total

instance (h : Headcount) : Decidable h.Valid := by
  unfold Headcount.Valid
  infer_instance

/-- The statutory disjunction. Cross multiplication is exact for a positive total. -/
def Headcount.Meets (h : Headcount) : Prop :=
  20 ≤ h.planned ∨ (h.planned < 20 ∧ h.total ≤ 10 * h.planned)

instance (h : Headcount) : Decidable h.Meets := by
  unfold Headcount.Meets
  infer_instance

/-- None requests reconciliation: a count is missing, total is zero, or planned exceeds total. -/
def checkThreshold (counts : Option Headcount) : Option Bool := do
  let h ← counts
  if h.Valid then some (decide h.Meets) else none

theorem threshold_pending_iff (counts : Option Headcount) :
    checkThreshold counts = none ↔ counts = none ∨ ∃ h, counts = some h ∧ ¬ h.Valid := by
  cases counts with
  | none => simp [checkThreshold]
  | some h => by_cases hv : h.Valid <;> simp [checkThreshold, hv]

theorem threshold_met_iff (h : Headcount) :
    checkThreshold (some h) = some true ↔ h.Valid ∧
      (20 ≤ h.planned ∨ (h.planned < 20 ∧ h.total ≤ 10 * h.planned)) := by
  by_cases hv : h.Valid <;> simp [checkThreshold, hv, Headcount.Meets]

theorem threshold_below_iff (h : Headcount) :
    checkThreshold (some h) = some false ↔ h.Valid ∧
      h.planned < 20 ∧ 10 * h.planned < h.total := by
  by_cases hv : h.Valid
  · simp [checkThreshold, hv, Headcount.Meets]
    omega
  · simp [checkThreshold, hv]

theorem count_boundaries (total planned : Nat) :
    checkThreshold (some ⟨0, planned⟩) = none ∧
    (0 < total → checkThreshold (some ⟨total, 0⟩) = some false) ∧
    (20 ≤ total → checkThreshold (some ⟨total, 20⟩) = some true) := by
  refine ⟨(threshold_pending_iff _).2 (Or.inr ⟨_, rfl, by simp [Headcount.Valid]⟩), ?_, ?_⟩
  · intro ht
    exact (threshold_below_iff _).2 ⟨⟨ht, Nat.zero_le _⟩, (by decide : 0 < 20), ht⟩
  · intro ht
    exact (threshold_met_iff _).2 ⟨⟨Nat.lt_of_lt_of_le (by decide : 0 < 20) ht, ht⟩,
      Or.inl (Nat.le_refl _)⟩

theorem exact_tenth_boundary (planned : Nat) (positive : 0 < planned) (lt20 : planned < 20) :
    checkThreshold (some ⟨10 * planned, planned⟩) = some true ∧
    checkThreshold (some ⟨10 * planned + 1, planned⟩) = some false := by
  have hpos : 0 < 10 * planned := by omega
  have hle : planned ≤ 10 * planned := by omega
  exact ⟨(threshold_met_iff _).2 ⟨⟨hpos, hle⟩, Or.inr ⟨lt20, Nat.le_refl _⟩⟩,
    (threshold_below_iff _).2 ⟨⟨Nat.lt_succ_of_lt hpos, Nat.le_succ_of_le hle⟩, lt20,
      Nat.lt_succ_self _⟩⟩

inductive Audience where
  | union
  | allEmployees
  deriving Repr, DecidableEq

inductive Disclosure where
  | notGivenToStatutoryAudience
  /-- The lead time before the proposed layoff has already been verified. -/
  | given (audience : Audience) (daysInAdvance : Nat)
  deriving Repr, DecidableEq

def Disclosure.Complies : Disclosure → Prop
  | .notGivenToStatutoryAudience => False
  | .given _ days => 30 ≤ days

instance (d : Disclosure) : Decidable d.Complies := by
  cases d <;> unfold Disclosure.Complies <;> infer_instance

structure ProcedureEvidence where
  /-- None includes an unverified audience or lead time. -/
  disclosure : Option Disclosure
  /-- Whether the union's or employees' opinions were heard after disclosure. -/
  heardOpinions : Option Bool
  /-- Whether the plan was reported to the labor administration after hearing
  opinions and before the reduction. This is a report, not prior approval. -/
  reportedAfterHearing : Option Bool
  deriving Repr, DecidableEq

inductive ProcedureStatus where
  | pending
  | unmet
  | met
  deriving Repr, DecidableEq

def ProcedureEvidence.check (p : ProcedureEvidence) : ProcedureStatus :=
  match p.disclosure, p.heardOpinions, p.reportedAfterHearing with
  | some d, some heard, some reported =>
    if d.Complies ∧ heard = true ∧ reported = true then .met else .unmet
  | _, _, _ => .pending

theorem procedure_pending_iff (p : ProcedureEvidence) :
    p.check = .pending ↔
      p.disclosure = none ∨ p.heardOpinions = none ∨ p.reportedAfterHearing = none := by
  rcases p with ⟨d, h, r⟩
  cases d <;> cases h <;> cases r <;> simp [ProcedureEvidence.check]
  split <;> simp

theorem procedure_met_iff (p : ProcedureEvidence) :
    p.check = .met ↔ ∃ audience days,
      p.disclosure = some (.given audience days) ∧ 30 ≤ days ∧
      p.heardOpinions = some true ∧ p.reportedAfterHearing = some true := by
  rcases p with ⟨d, h, r⟩
  cases d with
  | none => cases h <;> cases r <;> simp [ProcedureEvidence.check]
  | some d =>
    cases d <;> cases h <;> cases r <;>
      simp [ProcedureEvidence.check, Disclosure.Complies, and_assoc]
    rename_i audience days heard reported
    by_cases h : 30 ≤ days ∧ heard = true ∧ reported = true <;> simp [h]

theorem procedure_unmet_iff (p : ProcedureEvidence) :
    p.check = .unmet ↔
      ∃ d heard reported, p.disclosure = some d ∧ p.heardOpinions = some heard ∧
        p.reportedAfterHearing = some reported ∧
        (¬ d.Complies ∨ heard = false ∨ reported = false) := by
  rcases p with ⟨d, h, r⟩
  cases d <;> cases h <;> cases r <;> simp [ProcedureEvidence.check]
  rename_i d h r
  cases h <;> cases r <;> simp

theorem disclosure_day_boundary (audience : Audience) :
    (ProcedureEvidence.mk (some (.given audience 29)) (some true) (some true)).check = .unmet ∧
    (ProcedureEvidence.mk (some (.given audience 30)) (some true) (some true)).check = .met := by
  cases audience <;> decide

inductive Assessment where
  | pendingThresholdOrGround
  /-- No inference about ordinary unilateral termination or other grounds. -/
  | belowThreshold
  | noConfirmedGround
  /-- A positive status checks this paragraph's steps only. -/
  | procedureRequired (status : ProcedureStatus)
  deriving Repr, DecidableEq

def assess (counts : Option Headcount) (ground : GroundEvidence)
    (procedure : ProcedureEvidence) : Assessment :=
  match checkThreshold counts, ground with
  | none, _ | _, .pending => .pendingThresholdOrGround
  | some false, _ => .belowThreshold
  | some true, .verifiedAbsent => .noConfirmedGround
  | some true, .confirmed _ => .procedureRequired procedure.check

theorem assessment_pending_iff (c : Option Headcount) (g : GroundEvidence) (p : ProcedureEvidence) :
    assess c g p = .pendingThresholdOrGround ↔ checkThreshold c = none ∨ g = .pending := by
  cases h : checkThreshold c with
  | none => cases g <;> simp [assess, h]
  | some b => cases b <;> cases g <;> simp [assess, h]

theorem assessment_below_iff (c : Option Headcount) (g : GroundEvidence) (p : ProcedureEvidence) :
    assess c g p = .belowThreshold ↔ checkThreshold c = some false ∧ g ≠ .pending := by
  cases h : checkThreshold c with
  | none => cases g <;> simp [assess, h]
  | some b => cases b <;> cases g <;> simp [assess, h]

theorem assessment_no_ground_iff (c : Option Headcount) (g : GroundEvidence)
    (p : ProcedureEvidence) :
    assess c g p = .noConfirmedGround ↔ checkThreshold c = some true ∧ g = .verifiedAbsent := by
  cases h : checkThreshold c with
  | none => cases g <;> simp [assess, h]
  | some b => cases b <;> cases g <;> simp [assess, h]

theorem procedure_required_iff (c : Option Headcount) (g : GroundEvidence)
    (p : ProcedureEvidence) (status : ProcedureStatus) :
    assess c g p = .procedureRequired status ↔
      checkThreshold c = some true ∧ (∃ confirmed, g = .confirmed confirmed) ∧ p.check = status := by
  cases h : checkThreshold c with
  | none => cases g <;> simp [assess, h]
  | some b => cases b <;> cases g <;> simp [assess, h]

theorem acceptance_examples (ground : Ground) (p : ProcedureEvidence) :
    assess (some ⟨180, 17⟩) (.confirmed ground) p = .belowThreshold ∧
    assess (some ⟨180, 18⟩) (.confirmed ground) p = .procedureRequired p.check ∧
    assess (some ⟨201, 19⟩) (.confirmed ground) p = .belowThreshold ∧
    assess (some ⟨201, 20⟩) (.confirmed ground) p = .procedureRequired p.check := by
  exact ⟨(assessment_below_iff _ _ _).2 ⟨by decide, by simp⟩,
    (procedure_required_iff _ _ _ _).2 ⟨by decide, ⟨ground, rfl⟩, rfl⟩,
    (assessment_below_iff _ _ _).2 ⟨by decide, by simp⟩,
    (procedure_required_iff _ _ _ _).2 ⟨by decide, ⟨ground, rfl⟩, rfl⟩⟩

end CnLaw.Semantics.EconomicLayoff
