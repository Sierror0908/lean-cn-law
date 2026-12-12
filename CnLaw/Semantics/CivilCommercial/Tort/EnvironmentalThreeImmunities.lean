import Init

/-!
# CnLaw.Semantics.EnvironmentalThreeImmunities — 《民法典》第 1230 条举证责任倒置与第 1233 条第三人过错追偿权语义建模与守恒证明

版本与口径：本模块依据《民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）侵权责任编
第七章第一千二百三十条、第一千二百三十三条（语料 `corpus/civil_code_tort.md` 第 211 行、第 217 行），
对环境污染和生态破坏纠纷中行为人的举证责任倒置（不承担责任情形、减轻责任情形、不存在因果关系），
以及因第三人过错污染环境、破坏生态时被侵权人的对外选择请求权与侵权人赔偿后的对内追偿权进行 Lean 4 正面核验。
语料汉字条号在本模块注释中以阿拉伯数字第 1230 条、第 1233 条简称指代。

计量口径：统一以分（fen）为货币计量单位（1 元 = 100 分）；核定损害数额与侵权人实际赔付数额均以 `Option Nat`
承载（`none` 表示尚未核定或尚未实际赔付，不静默归零）；第 1230 条减轻责任后的承担比例以万分比
（0 至 10000，例如 6000 表示减轻后承担 60%）表示。

1. **行为人举证责任倒置三类抗辩项与计数守恒**（第 1230 条）：
   “因污染环境、破坏生态发生纠纷，行为人应当就法律规定的不承担责任或者减轻责任的情形及其行为与损害之间不存在因果关系承担举证责任。”
   经证明行为人承担举证责任的三类法定抗辩项总数为 3 且编号覆盖 1 至 3（`art1230_three_defenses_conserved`），
   任意组合中已证明项数与未证明项数之和恒等于 3（`art1230_defense_partition_conserved`）；
   行为人未能证明其中任何一项（举证不能）时，承担侵权责任（`art1230_no_proof_full_liability`）；
   证明行为与损害之间不存在因果关系或证明法律规定的不承担责任情形时，不承担责任
   （`art1230_proved_no_causation_exempt`、`art1230_proved_statutory_exemption_exempt`）；
   仅证明法律规定的减轻责任情形时，减轻责任（`art1230_proved_mitigation_only_mitigated`）；
   全部案件落入不承担责任、减轻责任或承担侵权责任三态之一（`art1230_outcome_exhaustive`）。

2. **第 1230 条损害分担守恒与未核定分支**：
   在核定总损害数额时，行为人应赔数额与未由行为人承担的余额之和恒等于核定总损害数额
   （`art1230_loss_allocation_conserved`）；核定损害数额为 `none` 时，应赔数额与余额均保持 `none`，
   不静默归零（`art1230_unspecified_loss_preserved_none`）。

3. **第三人过错对外选择请求权、追偿权与守恒**（第 1233 条）：
   “因第三人的过错污染环境、破坏生态的，被侵权人可以向侵权人请求赔偿，也可以向第三人请求赔偿。侵权人赔偿后，有权向第三人追偿。”
   经证明，因第三人过错污染环境、破坏生态时，第三人过错不构成侵权人对抗被侵权人的免责事由，
   被侵权人既可向侵权人请求赔偿，也可向第三人请求赔偿（`art1233_third_party_fault_both_targets_claimable`）；
   侵权人实际赔偿后有权向第三人追偿（`art1233_tortfeasor_paid_recourse_exists`），未赔偿时不产生追偿权
   （`art1233_no_payment_no_recourse`）；在核定总损害与侵权人赔付额时，侵权人追偿额与被侵权人剩余可主张额之和
   恒等于核定总损害数额（`art1233_recourse_and_remaining_conserved`）；总损害或侵权人赔付额任一为 `none` 时，
   追偿数额保持 `none` 不静默归零（`art1233_unspecified_damage_or_payment_none`）。

4. **具体算例**（第 1230 条、第 1233 条）：
   以 500,000 元（50,000,000 分）环境污染损害为例，行为人举证不能时全额赔付 500,000 元，
   仅证明减轻责任（承担 60%）时赔付 300,000 元（30,000,000 分），证明不存在因果关系或法定免责情形时赔付 0 元，
   未核定数额（`none`）保持 `none`（`art1230_burden_inversion_concrete`）；
   在第三人过错致损 500,000 元情形下，被侵权人可向侵权人或第三人择一请求，侵权人赔付 500,000 元后追偿
   500,000 元，部分赔付 200,000 元（20,000,000 分）后追偿 200,000 元且余 300,000 元未赔，
   未赔付（`none`）时追偿保持 `none`（`art1233_third_party_election_and_recourse_concrete`）。

建模边界：本模块不建模“法律规定的不承担责任或者减轻责任的情形”在各单行环保法中的具体清单、
因果关系鉴定与举证达到何种证明标准的个案事实认定、减轻责任比例的裁量幅度，以及多侵权人按份分担
（第 1231 条）、惩罚性赔偿（第 1232 条）与生态环境修复责任（第 1234–1235 条）——上述裁量事实由审理者认定。
与既有 `LiabilityBoundaries.lean`、`MultipleTortfeasors.lean` 及同批 `SchoolLiabilityDualTrack`
（第 1199–1201 条）、`MedicalThreeImmunities`（第 1222、1224 条）条文不重叠、分工互补。
-/

namespace CnLaw.Semantics.EnvironmentalThreeImmunities

/-! ## 一、环境污染和生态破坏纠纷举证责任倒置三类抗辩项（第 1230 条） -/

/-- 第 1230 条：行为人承担举证责任的三类法定抗辩项：
（1）“法律规定的不承担责任”的情形；
（2）“减轻责任的情形”；
（3）“其行为与损害之间不存在因果关系”。 -/
inductive EnvironmentalDefenseProof where
  | statutoryExemption
  | statutoryMitigation
  | noCausation
  deriving Repr, DecidableEq

/-- 第 1230 条：三类举证抗辩项对应的编号（1 至 3）。 -/
def defenseItemNumber (d : EnvironmentalDefenseProof) : Nat :=
  match d with
  | .statutoryExemption => 1
  | .statutoryMitigation => 2
  | .noCausation => 3

/-- 第 1230 条：三类举证抗辩项的完整列表。 -/
def allDefenseProofs : List EnvironmentalDefenseProof :=
  [ .statutoryExemption
  , .statutoryMitigation
  , .noCausation
  ]

/-- 第 1230 条：行为人在三类举证抗辩项上的举证完成状态。 -/
structure DefenseProofProfile where
  provedStatutoryExemption : Bool
  provedStatutoryMitigation : Bool
  provedNoCausation : Bool
  deriving Repr, DecidableEq

/-- 第 1230 条：三类抗辩均未证明（举证不能）的状态。 -/
def noDefenseProvedProfile : DefenseProofProfile :=
  { provedStatutoryExemption := false
  , provedStatutoryMitigation := false
  , provedNoCausation := false
  }

/-- 辅助计数：将单个抗辩是否证明转为 1 或 0。 -/
def flagToNat (b : Bool) : Nat :=
  if b then 1 else 0

/-- 第 1230 条：已证明的抗辩项数（0 至 3）。 -/
def provedDefenseCount (p : DefenseProofProfile) : Nat :=
  flagToNat p.provedStatutoryExemption + flagToNat p.provedStatutoryMitigation +
    flagToNat p.provedNoCausation

/-- 第 1230 条：未证明的抗辩项数（0 至 3）。 -/
def unprovedDefenseCount (p : DefenseProofProfile) : Nat :=
  flagToNat (!p.provedStatutoryExemption) + flagToNat (!p.provedStatutoryMitigation) +
    flagToNat (!p.provedNoCausation)

/-- 第 1230 条：三类举证抗辩项总数为 3 且编号覆盖 1 至 3。 -/
theorem art1230_three_defenses_conserved :
    allDefenseProofs.length = 3 ∧
    allDefenseProofs.map defenseItemNumber = [1, 2, 3] := by
  decide

/-- 第 1230 条守恒定理：任意举证状态下，已证明抗辩项数与未证明抗辩项数之和恒等于 3。 -/
theorem art1230_defense_partition_conserved (p : DefenseProofProfile) :
    provedDefenseCount p + unprovedDefenseCount p = 3 := by
  obtain ⟨b1, b2, b3⟩ := p
  cases b1 <;> cases b2 <;> cases b3 <;> rfl

/-! ## 二、举证责任倒置的责任判定与损害分担守恒（第 1230 条） -/

/-- 第 1230 条：环境污染与生态破坏纠纷中行为人的责任形态。 -/
inductive EnvironmentalLiabilityOutcome where
  | exempt
  | mitigatedLiability
  | fullLiability
  deriving Repr, DecidableEq

/-- 第 1230 条案件输入。
`totalLossFen` 为核定总损害数额（单位：分，`none` 表示尚未核定）；
`mitigatedShareBp` 为证明减轻责任情形后行为人承担的比例（万分比，0 至 10000）。 -/
structure EnvironmentalDisputeCase where
  proofs : DefenseProofProfile
  totalLossFen : Option Nat
  mitigatedShareBp : Nat
  deriving Repr, DecidableEq

/-- 《民法典》第 1230 条：“因污染环境、破坏生态发生纠纷，行为人应当就法律规定的不承担责任或者减轻责任的情形
及其行为与损害之间不存在因果关系承担举证责任。”
行为人证明无因果关系或法定免责情形时免责；仅证明减轻责任情形时减轻责任；三者均未证明（举证不能）时承担侵权责任。 -/
def evaluateEnvironmentalLiability (c : EnvironmentalDisputeCase) : EnvironmentalLiabilityOutcome :=
  if c.proofs.provedNoCausation || c.proofs.provedStatutoryExemption then
    .exempt
  else if c.proofs.provedStatutoryMitigation then
    .mitigatedLiability
  else
    .fullLiability

/-- 第 1230 条：行为人应赔付数额（单位：分）；损害数额未核定（`none`）时保持 `none`，不静默归零。 -/
def actorPayableFen (c : EnvironmentalDisputeCase) : Option Nat :=
  match c.totalLossFen with
  | none => none
  | some loss =>
      match evaluateEnvironmentalLiability c with
      | .exempt => some 0
      | .fullLiability => some loss
      | .mitigatedLiability =>
          some (loss * Nat.min c.mitigatedShareBp 10000 / 10000)

/-- 第 1230 条：未由行为人承担的损害余额（单位：分）；损害数额未核定（`none`）时保持 `none`。 -/
def unborneLossFen (c : EnvironmentalDisputeCase) : Option Nat :=
  match c.totalLossFen, actorPayableFen c with
  | some loss, some paid => some (loss - paid)
  | _, _ => none

/-- 第 1230 条举证责任倒置核心定理：行为人未能证明免责、减责及不存在因果关系（举证不能）时，承担侵权责任。 -/
theorem art1230_no_proof_full_liability (loss : Option Nat) (shareBp : Nat) :
    evaluateEnvironmentalLiability
      { proofs := noDefenseProvedProfile
      , totalLossFen := loss
      , mitigatedShareBp := shareBp
      } = .fullLiability := by
  rfl

/-- 第 1230 条：行为人证明其行为与损害之间不存在因果关系的，不承担责任。 -/
theorem art1230_proved_no_causation_exempt (c : EnvironmentalDisputeCase)
    (h : c.proofs.provedNoCausation = true) :
    evaluateEnvironmentalLiability c = .exempt := by
  simp [evaluateEnvironmentalLiability, h]

/-- 第 1230 条：行为人证明法律规定的不承担责任的情形的，不承担责任。 -/
theorem art1230_proved_statutory_exemption_exempt (c : EnvironmentalDisputeCase)
    (h : c.proofs.provedStatutoryExemption = true) :
    evaluateEnvironmentalLiability c = .exempt := by
  simp [evaluateEnvironmentalLiability, h]

/-- 第 1230 条：行为人未证明免责事由与无因果关系、但证明法律规定的减轻责任情形的，减轻责任。 -/
theorem art1230_proved_mitigation_only_mitigated (c : EnvironmentalDisputeCase)
    (hNoCause : c.proofs.provedNoCausation = false)
    (hNoExempt : c.proofs.provedStatutoryExemption = false)
    (hMit : c.proofs.provedStatutoryMitigation = true) :
    evaluateEnvironmentalLiability c = .mitigatedLiability := by
  simp [evaluateEnvironmentalLiability, hNoCause, hNoExempt, hMit]

/-- 第 1230 条三态穷尽性：任意纠纷中行为人的责任结果必然落入不承担责任、减轻责任或承担侵权责任三态之一。 -/
theorem art1230_outcome_exhaustive (c : EnvironmentalDisputeCase) :
    evaluateEnvironmentalLiability c = .exempt ∨
    evaluateEnvironmentalLiability c = .mitigatedLiability ∨
    evaluateEnvironmentalLiability c = .fullLiability := by
  cases evaluateEnvironmentalLiability c <;> simp

/-- 第 1230 条损害分担守恒定理：在核定总损害数额时，行为人应赔数额与未由行为人承担的余额之和恒等于核定总损害数额。 -/
theorem art1230_loss_allocation_conserved (c : EnvironmentalDisputeCase) (loss : Nat)
    (hLoss : c.totalLossFen = some loss) :
    ∃ paid unborne,
      actorPayableFen c = some paid ∧
      unborneLossFen c = some unborne ∧
      paid + unborne = loss := by
  cases hEval : evaluateEnvironmentalLiability c with
  | exempt =>
      refine ⟨0, loss, ?_, ?_, by omega⟩
      · simp [actorPayableFen, hLoss, hEval]
      · simp [unborneLossFen, actorPayableFen, hLoss, hEval]
  | fullLiability =>
      refine ⟨loss, 0, ?_, ?_, by omega⟩
      · simp [actorPayableFen, hLoss, hEval]
      · simp [unborneLossFen, actorPayableFen, hLoss, hEval]
  | mitigatedLiability =>
      let paid := loss * Nat.min c.mitigatedShareBp 10000 / 10000
      have hLe : paid ≤ loss := by
        dsimp [paid]
        have hMin : Nat.min c.mitigatedShareBp 10000 ≤ 10000 := Nat.min_le_right _ _
        have hMul : loss * Nat.min c.mitigatedShareBp 10000 ≤ loss * 10000 :=
          Nat.mul_le_mul_left loss hMin
        have hDiv : loss * Nat.min c.mitigatedShareBp 10000 / 10000 ≤ loss * 10000 / 10000 :=
          Nat.div_le_div_right hMul
        simpa using hDiv
      refine ⟨paid, loss - paid, ?_, ?_, by omega⟩
      · simp [actorPayableFen, hLoss, hEval, paid]
      · simp [unborneLossFen, actorPayableFen, hLoss, hEval, paid]

/-- 第 1230 条未核定损害分支：核定总损害数额为 `none` 时，行为人应赔数额与余额均保持 `none`，不静默归零。 -/
theorem art1230_unspecified_loss_preserved_none (c : EnvironmentalDisputeCase)
    (h : c.totalLossFen = none) :
    actorPayableFen c = none ∧ unborneLossFen c = none := by
  simp [actorPayableFen, unborneLossFen, h]

/-! ## 三、第三人过错对外选择请求权与侵权人追偿权（第 1233 条） -/

/-- 第 1233 条：被侵权人可选择的请求赔偿对象（侵权人或有过错的第三人）。 -/
inductive ClaimTarget where
  | tortfeasor
  | thirdParty
  deriving Repr, DecidableEq

/-- 第 1233 条第三人过错污染案件输入（单位：分）。
`thirdPartyFaultCaused` 表示“因第三人的过错污染环境、破坏生态”；
`totalDamageFen` 为核定总损害数额，`tortfeasorPaidFen` 为侵权人已向被侵权人实际赔付的数额，
未核定或未赔付时均为 `none`，不静默归零。 -/
structure ThirdPartyPollutionCase where
  thirdPartyFaultCaused : Bool
  totalDamageFen : Option Nat
  tortfeasorPaidFen : Option Nat
  deriving Repr, DecidableEq

/-- 第 1233 条：“因第三人的过错污染环境、破坏生态的，被侵权人可以向侵权人请求赔偿，也可以向第三人请求赔偿。” -/
def canVictimClaim (c : ThirdPartyPollutionCase) (_target : ClaimTarget) : Bool :=
  c.thirdPartyFaultCaused

/-- 第 1233 条：“侵权人赔偿后，有权向第三人追偿。”
侵权人实际赔付数额在核定总损害范围内的有效部分为其追偿上限（单位：分）；
未核定总损害或未实际赔付时保持 `none`。 -/
def tortfeasorRecourseCeilingFen (c : ThirdPartyPollutionCase) : Option Nat :=
  if !c.thirdPartyFaultCaused then
    none
  else
    match c.totalDamageFen, c.tortfeasorPaidFen with
    | some total, some paid => some (Nat.min total paid)
    | _, _ => none

/-- 第 1233 条：侵权人赔付后，被侵权人尚未获赔的剩余损害数额（单位：分）。 -/
def victimRemainingClaimFen (c : ThirdPartyPollutionCase) : Option Nat :=
  match c.totalDamageFen, tortfeasorRecourseCeilingFen c with
  | some total, some paidEff => some (total - paidEff)
  | _, _ => none

/-- 第 1233 条：侵权人是否已取得对第三人的追偿权（有效赔付额大于 0）。 -/
def hasTortfeasorRecourseRight (c : ThirdPartyPollutionCase) : Bool :=
  match tortfeasorRecourseCeilingFen c with
  | some amt => amt > 0
  | none => false

/-- 第 1233 条对外选择权定理：因第三人过错污染环境、破坏生态的，
被侵权人既可以向侵权人请求赔偿，也可以向第三人请求赔偿，第三人过错不免除侵权人的对外赔偿义务。 -/
theorem art1233_third_party_fault_both_targets_claimable (c : ThirdPartyPollutionCase)
    (h : c.thirdPartyFaultCaused = true) :
    canVictimClaim c .tortfeasor = true ∧ canVictimClaim c .thirdParty = true := by
  simp [canVictimClaim, h]

/-- 第 1233 条追偿权成立定理：因第三人过错污染环境、破坏生态且核定总损害与侵权人赔付额均大于 0 时，
侵权人赔偿后有权向第三人追偿。 -/
theorem art1233_tortfeasor_paid_recourse_exists (c : ThirdPartyPollutionCase) (total paid : Nat)
    (hFault : c.thirdPartyFaultCaused = true)
    (hTotal : c.totalDamageFen = some total)
    (hPaid : c.tortfeasorPaidFen = some paid)
    (hTotalPos : total > 0)
    (hPaidPos : paid > 0) :
    hasTortfeasorRecourseRight c = true := by
  unfold hasTortfeasorRecourseRight tortfeasorRecourseCeilingFen
  rw [hFault, hTotal, hPaid]
  simp [Nat.min_def]
  split <;> omega

/-- 第 1233 条无赔付无追偿定理：侵权人未实际赔付（`none` 或 0）时，不产生对第三人的追偿权。 -/
theorem art1233_no_payment_no_recourse (c : ThirdPartyPollutionCase)
    (h : c.tortfeasorPaidFen = none ∨ c.tortfeasorPaidFen = some 0) :
    hasTortfeasorRecourseRight c = false := by
  unfold hasTortfeasorRecourseRight tortfeasorRecourseCeilingFen
  rcases h with hNone | hZero
  · cases c.thirdPartyFaultCaused <;> cases c.totalDamageFen <;> simp [hNone]
  · cases c.thirdPartyFaultCaused <;> cases c.totalDamageFen <;> simp [hZero]

/-- 第 1233 条责任终局守恒定理：在第三人过错污染案件中核定总损害与侵权人赔付额时，
侵权人获得的追偿额与被侵权人剩余可主张额之和恒等于核定总损害数额。 -/
theorem art1233_recourse_and_remaining_conserved (c : ThirdPartyPollutionCase) (total paid : Nat)
    (hFault : c.thirdPartyFaultCaused = true)
    (hTotal : c.totalDamageFen = some total)
    (hPaid : c.tortfeasorPaidFen = some paid) :
    ∃ rec rem,
      tortfeasorRecourseCeilingFen c = some rec ∧
      victimRemainingClaimFen c = some rem ∧
      rec + rem = total := by
  refine ⟨Nat.min total paid, total - Nat.min total paid, ?_, ?_, ?_⟩
  · simp [tortfeasorRecourseCeilingFen, hFault, hTotal, hPaid]
  · simp [victimRemainingClaimFen, tortfeasorRecourseCeilingFen, hFault, hTotal, hPaid]
  · have hLe : Nat.min total paid ≤ total := Nat.min_le_left _ _
    omega

/-- 第 1233 条未核定数额分支：总损害数额或侵权人实际赔付额任一为 `none` 时，
追偿上限保持 `none`，不静默归零。 -/
theorem art1233_unspecified_damage_or_payment_none (c : ThirdPartyPollutionCase)
    (h : c.totalDamageFen = none ∨ c.tortfeasorPaidFen = none) :
    tortfeasorRecourseCeilingFen c = none := by
  unfold tortfeasorRecourseCeilingFen
  rcases h with hTotal | hPaid
  · cases c.thirdPartyFaultCaused <;> simp [hTotal]
  · cases c.thirdPartyFaultCaused <;> cases c.totalDamageFen <;> simp [hPaid]

/-! ## 四、具体算例核验（第 1230 条、第 1233 条） -/

/-- 第 1230 条具体算例（一）：以 500,000 元（50,000,000 分）环境损害为例，
核验行为人举证不能全额担责（500,000 元）、仅证明减轻责任（承担 60%，赔付 300,000 元）、
证明不存在因果关系（0 元）、证明法定免责情形（0 元），以及未核定数额（`none`）保持 `none`。 -/
theorem art1230_burden_inversion_concrete :
    let base : EnvironmentalDisputeCase :=
      { proofs := noDefenseProvedProfile
      , totalLossFen := some 50000000
      , mitigatedShareBp := 6000
      }
    let mitOnly : EnvironmentalDisputeCase :=
      { base with proofs := { noDefenseProvedProfile with provedStatutoryMitigation := true } }
    let noCause : EnvironmentalDisputeCase :=
      { base with proofs := { noDefenseProvedProfile with provedNoCausation := true } }
    let statExempt : EnvironmentalDisputeCase :=
      { base with proofs := { noDefenseProvedProfile with provedStatutoryExemption := true } }
    let unknownLoss : EnvironmentalDisputeCase :=
      { base with totalLossFen := none }
    evaluateEnvironmentalLiability base = .fullLiability ∧
    actorPayableFen base = some 50000000 ∧
    evaluateEnvironmentalLiability mitOnly = .mitigatedLiability ∧
    actorPayableFen mitOnly = some 30000000 ∧
    unborneLossFen mitOnly = some 20000000 ∧
    evaluateEnvironmentalLiability noCause = .exempt ∧
    actorPayableFen noCause = some 0 ∧
    evaluateEnvironmentalLiability statExempt = .exempt ∧
    actorPayableFen statExempt = some 0 ∧
    actorPayableFen unknownLoss = none := by
  decide

/-- 第 1233 条具体算例（二）：第三人过错致损 500,000 元（50,000,000 分），
核验被侵权人既可向侵权人也可向第三人请求赔偿；侵权人全额赔付 500,000 元后追偿 500,000 元且余 0 元；
部分赔付 200,000 元（20,000,000 分）后追偿 200,000 元且余 300,000 元；未赔付（`none`）时追偿保持 `none`。 -/
theorem art1233_third_party_election_and_recourse_concrete :
    let fullPaid : ThirdPartyPollutionCase :=
      { thirdPartyFaultCaused := true
      , totalDamageFen := some 50000000
      , tortfeasorPaidFen := some 50000000
      }
    let partPaid : ThirdPartyPollutionCase :=
      { fullPaid with tortfeasorPaidFen := some 20000000 }
    let unpaid : ThirdPartyPollutionCase :=
      { fullPaid with tortfeasorPaidFen := none }
    canVictimClaim fullPaid .tortfeasor = true ∧
    canVictimClaim fullPaid .thirdParty = true ∧
    hasTortfeasorRecourseRight fullPaid = true ∧
    tortfeasorRecourseCeilingFen fullPaid = some 50000000 ∧
    victimRemainingClaimFen fullPaid = some 0 ∧
    hasTortfeasorRecourseRight partPaid = true ∧
    tortfeasorRecourseCeilingFen partPaid = some 20000000 ∧
    victimRemainingClaimFen partPaid = some 30000000 ∧
    hasTortfeasorRecourseRight unpaid = false ∧
    tortfeasorRecourseCeilingFen unpaid = none := by
  decide

/-- Main.lean 演示输出入口：展示第 1230 条举证责任倒置与第 1233 条第三人过错追偿权算例。 -/
def demoOutput : IO Unit := do
  let unproved : EnvironmentalDisputeCase :=
    { proofs := noDefenseProvedProfile
    , totalLossFen := some 50000000
    , mitigatedShareBp := 6000
    }
  let mitOnly : EnvironmentalDisputeCase :=
    { unproved with proofs := { noDefenseProvedProfile with provedStatutoryMitigation := true } }
  let thirdPartyCase : ThirdPartyPollutionCase :=
    { thirdPartyFaultCaused := true
    , totalDamageFen := some 50000000
    , tortfeasorPaidFen := some 20000000
    }
  IO.println ""
  IO.println "《民法典》第1230条举证责任倒置与第1233条第三人过错追偿权"
  IO.println s!"    - 损害500000元(举证不能 / 仅证明减轻责任60%): {repr (actorPayableFen unproved)} / {repr (actorPayableFen mitOnly)}"
  IO.println s!"    - 第三人过错致损500000元(侵权人赔付200000元): 追偿(分)={repr (tortfeasorRecourseCeilingFen thirdPartyCase)} 剩余(分)={repr (victimRemainingClaimFen thirdPartyCase)}"

end CnLaw.Semantics.EnvironmentalThreeImmunities
