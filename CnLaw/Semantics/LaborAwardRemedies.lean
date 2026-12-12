import CnLaw.Kernel.Basic

/-!
# 劳动仲裁裁决后的救济（调解仲裁法第 48–50 条、劳动争议解释（一）第 21 条）

普通单份、类型明确的裁决。仅第 48、50 条起诉以不服原裁决为前提。
第 49 条第 3 款也包括原本接受裁决的一方。每次只问一方，输入该方收到相应
文书后已过的日数（0 为收到当日），不计算送达、节假日顺延或期间耽误。
-/

namespace CnLaw.Semantics.LaborAwardRemedies

inductive Party where
  | worker
  | employer
  deriving DecidableEq, Repr

/-- 第 49 条第 1 款依项次排列。输入一个有证据证明的事由即可，法院核实另论。 -/
inductive Ground where
  /-- 法律、法规的适用确有错误。 -/
  | clearErrorApplyingLawOrRegulation
  /-- 仲裁委对该案无管辖权。 -/
  | commissionLacksJurisdiction
  /-- 法定程序遭违反。 -/
  | statutoryProcedureViolated
  /-- 裁决所依据的证据系伪造。 -/
  | reliedOnForgedEvidence
  /-- 对方隐瞒的证据足以影响公正裁决。 -/
  | opponentConcealedEvidenceAffectingFairness
  /-- 仲裁员在该案仲裁中索贿受贿、徇私舞弊或枉法裁决。 -/
  | arbitratorBriberyFavoritismOrPerverseAward
  deriving DecidableEq, Repr

/-- 单位收到裁决书，或进入解释（一）第 21 条的竞合及后续程序。 -/
inductive EmployerStage where
  | awardReceived (days : Nat)
  | workerSuitPending (applicationAccepted : Bool)
  | dismissalOrWithdrawalRulingReceived (days : Nat)
  deriving DecidableEq, Repr

inductive Request where
  | finalWorker (awardDays : Nat)
  | finalEmployer (stage : EmployerStage) (evidence : Option Ground)
  | afterAnnulment (party : Party) (annulmentRulingDays : Nat)
  | nonFinal (party : Party) (awardDays : Nat)
  deriving DecidableEq, Repr

inductive Result where
  | sue
  | applyAtCommissionSeatIntermediateCourt
  | expired
  | lacksEvidence
  | refuseApplication
  | dismissApplication
  deriving DecidableEq, Repr

open Result

/-- 竞合时直接给出中院的程序处理。其他申请先查期限，再查证据。 -/
def remedy : Request → Result
  | .finalWorker d | .afterAnnulment _ d | .nonFinal _ d =>
    if d ≤ 15 then sue else expired
  | .finalEmployer (.workerSuitPending accepted) _ =>
    if accepted then dismissApplication else refuseApplication
  | .finalEmployer (.awardReceived d) evidence
  | .finalEmployer (.dismissalOrWithdrawalRulingReceived d) evidence =>
    if d ≤ 30 then
      if evidence.isSome then applyAtCommissionSeatIntermediateCourt else lacksEvidence
    else expired

theorem suit_windows (p : Party) (d : Nat) :
    let result := if d ≤ 15 then sue else expired
    remedy (.finalWorker d) = result ∧ remedy (.nonFinal p d) = result ∧
      remedy (.afterAnnulment p d) = result := by
  exact ⟨rfl, rfl, rfl⟩

theorem employer_windows (d : Nat) (g : Ground) :
    let result := if d ≤ 30 then applyAtCommissionSeatIntermediateCourt else expired
    remedy (.finalEmployer (.awardReceived d) (some g)) = result ∧
      remedy (.finalEmployer (.dismissalOrWithdrawalRulingReceived d) (some g)) = result := by
  simp [remedy]

theorem without_evidence (d : Nat) :
    let result := if d ≤ 30 then lacksEvidence else expired
    remedy (.finalEmployer (.awardReceived d) none) = result ∧
      remedy (.finalEmployer (.dismissalOrWithdrawalRulingReceived d) none) = result := by
  simp [remedy]

theorem concurrent_suit (e : Option Ground) :
    remedy (.finalEmployer (.workerSuitPending false) e) = refuseApplication ∧
    remedy (.finalEmployer (.workerSuitPending true) e) = dismissApplication := by
  exact ⟨rfl, rfl⟩

/-- 双方同日收件，劳动者未起诉。 -/
theorem asymmetric_interval_iff (d : Nat) (e : Option Ground) :
    (remedy (.finalWorker d) = expired ∧
      remedy (.finalEmployer (.awardReceived d) e) = applyAtCommissionSeatIntermediateCourt) ↔
      15 < d ∧ d ≤ 30 ∧ e.isSome = true := by
  by_cases h : d ≤ 30 <;> cases e <;> simp [remedy, h]

theorem day_twenty :
    remedy (.finalWorker 20) = expired ∧
    remedy (.finalEmployer (.awardReceived 20) (some .commissionLacksJurisdiction)) =
      applyAtCommissionSeatIntermediateCourt := by
  exact ⟨rfl, rfl⟩

/-- 原裁决书的起诉期已过，撤销裁定书的期间独立计算。 -/
theorem new_suit_window (p : Party) (oldDays newDays : Nat)
    (old : 15 < oldDays) (fresh : newDays ≤ 15) :
    remedy (.finalWorker oldDays) = expired ∧
    remedy (.afterAnnulment p newDays) = sue := by
  simp [remedy, fresh, Nat.not_le.mpr old]

end CnLaw.Semantics.LaborAwardRemedies
