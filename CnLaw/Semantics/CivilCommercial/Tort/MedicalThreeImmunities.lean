import Init

/-!
# CnLaw.Semantics.MedicalThreeImmunities — 《民法典》第 1222 条过错推定与第 1224 条三类免责事由语义建模与守恒证明

版本与口径：本模块依据《民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）侵权责任编
第六章第一千二百二十二条、第一千二百二十四条（语料 `corpus/civil_code_tort.md` 第 175–181 行、
第 185–193 行），对医疗机构过错推定的三项法定情形、医疗机构不承担赔偿责任的三项法定免责事由以及
第 1224 条第 2 款第一项免责事由伴随医疗机构过错时的相应赔偿责任进行 Lean 4 正面核验。
语料汉字条号在本模块注释中以阿拉伯数字第 1222 条、第 1224 条简称指代。

计量口径：统一以分（fen）为货币计量单位（1 元 = 100 分）；患者主张的核定损害数额以 `Option Nat` 承载
（`none` 表示尚未核定具体损害数额，不静默归零）；第 1224 条第 2 款相应赔偿责任比例以万分比
（0 至 10000，例如 4000 表示 40%）表示。

1. **医疗机构过错推定三项情形与计数守恒**（第 1222 条）：
   “患者在诊疗活动中受到损害，有下列情形之一的，推定医疗机构有过错：”
   （一）“违反法律、行政法规、规章以及其他有关诊疗规范的规定”；
   （二）“隐匿或者拒绝提供与纠纷有关的病历资料”；
   （三）“遗失、伪造、篡改或者违法销毁病历资料”。
   经证明三项法定情形总数为 3 且编号覆盖 1 至 3（`art1222_three_grounds_conserved`），
   任意组合中已成立项数与未成立项数之和恒等于 3（`art1222_ground_partition_conserved`），
   三项中任一单项成立即推定医疗机构有过错（`art1222_each_single_ground_presumes_fault`）。

2. **医疗机构三类免责事由与计数守恒**（第 1224 条第 1 款）：
   “患者在诊疗活动中受到损害，有下列情形之一的，医疗机构不承担赔偿责任：”
   （一）“患者或者其近亲属不配合医疗机构进行符合诊疗规范的诊疗”；
   （二）“医务人员在抢救生命垂危的患者等紧急情况下已经尽到合理诊疗义务”；
   （三）“限于当时的医疗水平难以诊疗”。
   经证明三项免责情形总数为 3 且编号覆盖 1 至 3（`art1224_three_grounds_conserved`），
   任意组合中已成立项数与未成立项数之和恒等于 3（`art1224_ground_partition_conserved`）；
   具备第（二）项或第（三）项免责情形的，医疗机构不承担赔偿责任
   （`art1224_item2_emergency_exempt`、`art1224_item3_medical_level_exempt`）；
   具备第（一）项且医疗机构无过错的，亦不承担赔偿责任（`art1224_item1_no_fault_exempt`）。

3. **第一项免责事由伴随医疗机构过错的相应赔偿责任与损害分担守恒**（第 1224 条第 2 款、第 1222 条）：
   “前款第一项情形中，医疗机构或者其医务人员也有过错的，应当承担相应的赔偿责任。”
   经证明，仅第（一）项免责情形成立但医疗机构存在直接过错或第 1222 条推定过错时，医疗机构不免责，
   应当承担相应赔偿责任（`art1224_item1_with_fault_corresponding_liability`）；无第 1224 条免责情形且
   存在过错的，承担赔偿责任（`art1224_no_immunity_with_fault_full_liability`）；无免责情形亦无过错的，
   不承担赔偿责任（`art1224_no_immunity_no_fault_exempt`）；全部案件落入免责、相应赔偿责任与赔偿责任三态之一
   （`art1224_outcome_exhaustive`）。在核定损害数额时，医疗机构应赔数额与患者自担数额之和恒等于核定总损害数额
   （`art1224_loss_allocation_conserved`）；未核定损害数额（`none`）时，保持 `none` 而不静默归零
   （`art1224_unspecified_loss_preserved_none`）。

4. **具体算例**（第 1222 条、第 1224 条）：
   以 200,000 元（20,000,000 分）诊疗损害为例，患者不配合合规诊疗且医疗机构无过错时赔付 0 元；
   同一不配合诊疗情形下，若医疗机构遗失病历资料（触发第 1222 条第（三）项过错推定）且相应责任比例为 40%
   （4000/10000），医疗机构赔付 80,000 元（8,000,000 分）、患者自担 120,000 元（12,000,000 分）；
   具备第（二）项紧急抢救尽合理诊疗义务或第（三）项限于当时医疗水平时均免责赔付 0 元
   （`art1222_art1224_immunity_boundaries_concrete`）；无免责情形时第 1222 条三项过错推定逐一触发
   200,000 元赔偿责任，未核定数额（`none`）保持 `none`（`art1222_presumed_fault_and_none_concrete`）。

建模边界：本模块不建模诊疗规范的具体专业标准、病历资料与纠纷关联性的事实认定、紧急抢救合理诊疗义务与
当时医疗水平的鉴定标准、以及第 1224 条第 2 款相应赔偿责任的具体比例裁量——上述裁量事实由审理者认定。
与既有 `LiabilityBoundaries.lean`（第 1176、1198、1217 条）、`PersonalInjuryDamages.lean` 及同批
`SchoolLiabilityDualTrack`（第 1199–1201 条）、`EnvironmentalThreeImmunities`（第 1230、1233 条）
条文不重叠、分工互补。
-/

namespace CnLaw.Semantics.MedicalThreeImmunities

/-! ## 一、医疗机构过错推定三项法定情形（第 1222 条） -/

/-- 第 1222 条：“患者在诊疗活动中受到损害，有下列情形之一的，推定医疗机构有过错：”
（一）“违反法律、行政法规、规章以及其他有关诊疗规范的规定”；
（二）“隐匿或者拒绝提供与纠纷有关的病历资料”；
（三）“遗失、伪造、篡改或者违法销毁病历资料”。 -/
inductive PresumedFaultGround where
  | violateRegulations
  | concealOrRefuseRecords
  | loseForgeAlterDestroyRecords
  deriving Repr, DecidableEq

/-- 第 1222 条：三项过错推定情形对应的法定项号（1 至 3）。 -/
def presumedFaultItemNumber (g : PresumedFaultGround) : Nat :=
  match g with
  | .violateRegulations => 1
  | .concealOrRefuseRecords => 2
  | .loseForgeAlterDestroyRecords => 3

/-- 第 1222 条：三项过错推定情形的完整列表。 -/
def allPresumedFaultGrounds : List PresumedFaultGround :=
  [ .violateRegulations
  , .concealOrRefuseRecords
  , .loseForgeAlterDestroyRecords
  ]

/-- 第 1222 条：医疗机构在三项过错推定情形上的成立状态。 -/
structure PresumedFaultProfile where
  violateRegulations : Bool
  concealOrRefuseRecords : Bool
  loseForgeAlterDestroyRecords : Bool
  deriving Repr, DecidableEq

/-- 第 1222 条：三项过错推定情形均不成立的空组合。 -/
def noPresumedFaultProfile : PresumedFaultProfile :=
  { violateRegulations := false
  , concealOrRefuseRecords := false
  , loseForgeAlterDestroyRecords := false
  }

/-- 第 1222 条：仅指定单一过错推定情形的组合。 -/
def singlePresumedFaultProfile (g : PresumedFaultGround) : PresumedFaultProfile :=
  match g with
  | .violateRegulations => { noPresumedFaultProfile with violateRegulations := true }
  | .concealOrRefuseRecords => { noPresumedFaultProfile with concealOrRefuseRecords := true }
  | .loseForgeAlterDestroyRecords => { noPresumedFaultProfile with loseForgeAlterDestroyRecords := true }

/-- 第 1222 条：判定是否触发推定医疗机构有过错。 -/
def hasPresumedFault (p : PresumedFaultProfile) : Bool :=
  p.violateRegulations || p.concealOrRefuseRecords || p.loseForgeAlterDestroyRecords

/-- 辅助计数：将单个情形是否成立转为 1 或 0。 -/
def flagToNat (b : Bool) : Nat :=
  if b then 1 else 0

/-- 第 1222 条：已成立的过错推定项数（0 至 3）。 -/
def presumedFaultCount (p : PresumedFaultProfile) : Nat :=
  flagToNat p.violateRegulations + flagToNat p.concealOrRefuseRecords +
    flagToNat p.loseForgeAlterDestroyRecords

/-- 第 1222 条：未成立的过错推定项数（0 至 3）。 -/
def unpresumedFaultCount (p : PresumedFaultProfile) : Nat :=
  flagToNat (!p.violateRegulations) + flagToNat (!p.concealOrRefuseRecords) +
    flagToNat (!p.loseForgeAlterDestroyRecords)

/-- 第 1222 条：三项过错推定情形总数为 3 且法定项号覆盖 1 至 3。 -/
theorem art1222_three_grounds_conserved :
    allPresumedFaultGrounds.length = 3 ∧
    allPresumedFaultGrounds.map presumedFaultItemNumber = [1, 2, 3] := by
  decide

/-- 第 1222 条守恒定理：任意过错推定情形组合下，已成立项数与未成立项数之和恒等于 3。 -/
theorem art1222_ground_partition_conserved (p : PresumedFaultProfile) :
    presumedFaultCount p + unpresumedFaultCount p = 3 := by
  obtain ⟨b1, b2, b3⟩ := p
  cases b1 <;> cases b2 <;> cases b3 <;> rfl

/-- 第 1222 条：三项过错推定情形中任一单项成立，即推定医疗机构有过错。 -/
theorem art1222_each_single_ground_presumes_fault (g : PresumedFaultGround) :
    hasPresumedFault (singlePresumedFaultProfile g) = true := by
  cases g <;> rfl

/-! ## 二、医疗机构三类法定免责事由（第 1224 条第 1 款） -/

/-- 第 1224 条第 1 款：“患者在诊疗活动中受到损害，有下列情形之一的，医疗机构不承担赔偿责任：”
（一）“患者或者其近亲属不配合医疗机构进行符合诊疗规范的诊疗”；
（二）“医务人员在抢救生命垂危的患者等紧急情况下已经尽到合理诊疗义务”；
（三）“限于当时的医疗水平难以诊疗”。 -/
inductive ImmunityGround where
  | nonCooperation
  | emergencyReasonableCare
  | medicalLevelLimit
  deriving Repr, DecidableEq

/-- 第 1224 条第 1 款：三项免责事由对应的法定项号（1 至 3）。 -/
def immunityItemNumber (g : ImmunityGround) : Nat :=
  match g with
  | .nonCooperation => 1
  | .emergencyReasonableCare => 2
  | .medicalLevelLimit => 3

/-- 第 1224 条第 1 款：三项免责事由的完整列表。 -/
def allImmunityGrounds : List ImmunityGround :=
  [ .nonCooperation
  , .emergencyReasonableCare
  , .medicalLevelLimit
  ]

/-- 第 1224 条第 1 款：案件在三项免责事由上的成立状态。 -/
structure ImmunityProfile where
  nonCooperation : Bool
  emergencyReasonableCare : Bool
  medicalLevelLimit : Bool
  deriving Repr, DecidableEq

/-- 第 1224 条第 1 款：三项免责事由均不成立的空组合。 -/
def noImmunityProfile : ImmunityProfile :=
  { nonCooperation := false
  , emergencyReasonableCare := false
  , medicalLevelLimit := false
  }

/-- 第 1224 条第 1 款：已成立的免责事由项数（0 至 3）。 -/
def immunityGroundCount (p : ImmunityProfile) : Nat :=
  flagToNat p.nonCooperation + flagToNat p.emergencyReasonableCare +
    flagToNat p.medicalLevelLimit

/-- 第 1224 条第 1 款：未成立的免责事由项数（0 至 3）。 -/
def nonImmunityGroundCount (p : ImmunityProfile) : Nat :=
  flagToNat (!p.nonCooperation) + flagToNat (!p.emergencyReasonableCare) +
    flagToNat (!p.medicalLevelLimit)

/-- 第 1224 条第 1 款：三项免责事由总数为 3 且法定项号覆盖 1 至 3。 -/
theorem art1224_three_grounds_conserved :
    allImmunityGrounds.length = 3 ∧
    allImmunityGrounds.map immunityItemNumber = [1, 2, 3] := by
  decide

/-- 第 1224 条第 1 款守恒定理：任意免责事由组合下，已成立项数与未成立项数之和恒等于 3。 -/
theorem art1224_ground_partition_conserved (p : ImmunityProfile) :
    immunityGroundCount p + nonImmunityGroundCount p = 3 := by
  obtain ⟨b1, b2, b3⟩ := p
  cases b1 <;> cases b2 <;> cases b3 <;> rfl

/-! ## 三、免责判定、第一项过错例外与损害分担守恒（第 1222 条、第 1224 条） -/

/-- 医疗损害赔偿责任判定结果。 -/
inductive MedicalLiabilityOutcome where
  | exempt
  | correspondingLiability
  | fullLiability
  deriving Repr, DecidableEq

/-- 医疗损害案件输入。
`directFaultProved` 表示已直接证明医疗机构或其医务人员有过错；
`presumedFault` 表示第 1222 条三项过错推定情形；
`immunity` 表示第 1224 条第 1 款三项免责情形；
`claimedLossFen` 为核定损害数额（单位：分，`none` 表示尚未核定）；
`correspondingShareBp` 为第 1224 条第 2 款相应赔偿责任比例（万分比，0 至 10000）。 -/
structure MedicalDamageCase where
  directFaultProved : Bool
  presumedFault : PresumedFaultProfile
  immunity : ImmunityProfile
  claimedLossFen : Option Nat
  correspondingShareBp : Nat
  deriving Repr, DecidableEq

/-- 综合判定医疗机构是否存在过错（直接证明过错，或依第 1222 条推定有过错）。 -/
def hasEffectiveMedicalFault (c : MedicalDamageCase) : Bool :=
  c.directFaultProved || hasPresumedFault c.presumedFault

/-- 《民法典》第 1222 条与第 1224 条：判定医疗机构的赔偿责任形态。
具备第 1224 条第（二）项或第（三）项情形的，不承担赔偿责任；
仅具备第（一）项情形的，医疗机构无过错时不承担赔偿责任，医疗机构也有过错时依第 2 款承担相应的赔偿责任；
无免责情形的，有过错（含第 1222 条推定过错）时承担赔偿责任，无过错时不承担赔偿责任。 -/
def evaluateMedicalLiability (c : MedicalDamageCase) : MedicalLiabilityOutcome :=
  if c.immunity.emergencyReasonableCare || c.immunity.medicalLevelLimit then
    .exempt
  else if c.immunity.nonCooperation then
    if hasEffectiveMedicalFault c then .correspondingLiability else .exempt
  else
    if hasEffectiveMedicalFault c then .fullLiability else .exempt

/-- 医疗机构应赔付数额（单位：分）；损害数额未核定（`none`）时保持 `none`，不静默归零。 -/
def payableCompensationFen (c : MedicalDamageCase) : Option Nat :=
  match c.claimedLossFen with
  | none => none
  | some loss =>
      match evaluateMedicalLiability c with
      | .exempt => some 0
      | .fullLiability => some loss
      | .correspondingLiability =>
          some (loss * Nat.min c.correspondingShareBp 10000 / 10000)

/-- 患者自担损害数额（单位：分）；损害数额未核定（`none`）时保持 `none`。 -/
def patientBorneLossFen (c : MedicalDamageCase) : Option Nat :=
  match c.claimedLossFen, payableCompensationFen c with
  | some loss, some paid => some (loss - paid)
  | _, _ => none

/-- 第 1224 条第 1 款第（二）项：医务人员在抢救生命垂危的患者等紧急情况下已经尽到合理诊疗义务的，
医疗机构不承担赔偿责任。 -/
theorem art1224_item2_emergency_exempt (c : MedicalDamageCase)
    (h : c.immunity.emergencyReasonableCare = true) :
    evaluateMedicalLiability c = .exempt := by
  simp [evaluateMedicalLiability, h]

/-- 第 1224 条第 1 款第（三）项：限于当时的医疗水平难以诊疗的，医疗机构不承担赔偿责任。 -/
theorem art1224_item3_medical_level_exempt (c : MedicalDamageCase)
    (h : c.immunity.medicalLevelLimit = true) :
    evaluateMedicalLiability c = .exempt := by
  simp [evaluateMedicalLiability, h]

/-- 第 1224 条第 1 款第（一）项：患者或者其近亲属不配合合规诊疗且医疗机构无过错的，不承担赔偿责任。 -/
theorem art1224_item1_no_fault_exempt (c : MedicalDamageCase)
    (h1 : c.immunity.nonCooperation = true)
    (hNoFault : hasEffectiveMedicalFault c = false) :
    evaluateMedicalLiability c = .exempt := by
  unfold evaluateMedicalLiability
  simp [h1, hNoFault]

/-- 第 1224 条第 2 款：“前款第一项情形中，医疗机构或者其医务人员也有过错的，应当承担相应的赔偿责任。”
在不具备第（二）、（三）项免责事由时，第（一）项伴随直接过错或第 1222 条推定过错，医疗机构承担相应赔偿责任。 -/
theorem art1224_item1_with_fault_corresponding_liability (c : MedicalDamageCase)
    (h1 : c.immunity.nonCooperation = true)
    (h2 : c.immunity.emergencyReasonableCare = false)
    (h3 : c.immunity.medicalLevelLimit = false)
    (hFault : hasEffectiveMedicalFault c = true) :
    evaluateMedicalLiability c = .correspondingLiability := by
  simp [evaluateMedicalLiability, h1, h2, h3, hFault]

/-- 第 1222 条与第 1224 条：无三类免责情形且医疗机构有过错（含第 1222 条推定过错）时，承担赔偿责任。 -/
theorem art1224_no_immunity_with_fault_full_liability (c : MedicalDamageCase)
    (hImm : c.immunity = noImmunityProfile)
    (hFault : hasEffectiveMedicalFault c = true) :
    evaluateMedicalLiability c = .fullLiability := by
  simp [evaluateMedicalLiability, hImm, noImmunityProfile, hFault]

/-- 第 1224 条：无三类免责情形且医疗机构亦无过错时，不承担赔偿责任。 -/
theorem art1224_no_immunity_no_fault_exempt (c : MedicalDamageCase)
    (hImm : c.immunity = noImmunityProfile)
    (hNoFault : hasEffectiveMedicalFault c = false) :
    evaluateMedicalLiability c = .exempt := by
  simp [evaluateMedicalLiability, hImm, noImmunityProfile, hNoFault]

/-- 第 1224 条三态穷尽性：任意医疗损害案件的责任判定必然落入免责、相应赔偿责任或赔偿责任三者之一。 -/
theorem art1224_outcome_exhaustive (c : MedicalDamageCase) :
    evaluateMedicalLiability c = .exempt ∨
    evaluateMedicalLiability c = .correspondingLiability ∨
    evaluateMedicalLiability c = .fullLiability := by
  cases evaluateMedicalLiability c <;> simp

/-- 第 1224 条损害分担守恒定理：在核定总损害数额时，医疗机构应赔付数额与患者自担数额之和恒等于核定总损害数额。 -/
theorem art1224_loss_allocation_conserved (c : MedicalDamageCase) (loss : Nat)
    (hLoss : c.claimedLossFen = some loss) :
    ∃ paid borne,
      payableCompensationFen c = some paid ∧
      patientBorneLossFen c = some borne ∧
      paid + borne = loss := by
  cases hEval : evaluateMedicalLiability c with
  | exempt =>
      refine ⟨0, loss, ?_, ?_, by omega⟩
      · simp [payableCompensationFen, hLoss, hEval]
      · simp [patientBorneLossFen, payableCompensationFen, hLoss, hEval]
  | fullLiability =>
      refine ⟨loss, 0, ?_, ?_, by omega⟩
      · simp [payableCompensationFen, hLoss, hEval]
      · simp [patientBorneLossFen, payableCompensationFen, hLoss, hEval]
  | correspondingLiability =>
      let paid := loss * Nat.min c.correspondingShareBp 10000 / 10000
      have hLe : paid ≤ loss := by
        dsimp [paid]
        have hMin : Nat.min c.correspondingShareBp 10000 ≤ 10000 := Nat.min_le_right _ _
        have hMul : loss * Nat.min c.correspondingShareBp 10000 ≤ loss * 10000 :=
          Nat.mul_le_mul_left loss hMin
        have hDiv : loss * Nat.min c.correspondingShareBp 10000 / 10000 ≤ loss * 10000 / 10000 :=
          Nat.div_le_div_right hMul
        simpa using hDiv
      refine ⟨paid, loss - paid, ?_, ?_, by omega⟩
      · simp [payableCompensationFen, hLoss, hEval, paid]
      · simp [patientBorneLossFen, payableCompensationFen, hLoss, hEval, paid]

/-- 第 1224 条未核定损害分支：核定损害数额为 `none` 时，医疗机构应赔付数额与患者自担数额均保持 `none`，
不静默归零。 -/
theorem art1224_unspecified_loss_preserved_none (c : MedicalDamageCase)
    (h : c.claimedLossFen = none) :
    payableCompensationFen c = none ∧ patientBorneLossFen c = none := by
  simp [payableCompensationFen, patientBorneLossFen, h]

/-! ## 四、具体算例核验（第 1222 条、第 1224 条） -/

/-- 第 1222 条与第 1224 条具体算例（一）：以 200,000 元（20,000,000 分）损害为例，
核验第（一）项无过错免责（0 元）、第（一）项伴随第 1222 条遗失病历推定过错承担 40% 相应责任
（80,000 元 / 患者自担 120,000 元），以及第（二）项紧急抢救与第（三）项医疗水平限制均免责（0 元）。 -/
theorem art1222_art1224_immunity_boundaries_concrete :
    let item1NoFault : MedicalDamageCase :=
      { directFaultProved := false
      , presumedFault := noPresumedFaultProfile
      , immunity := { noImmunityProfile with nonCooperation := true }
      , claimedLossFen := some 20000000
      , correspondingShareBp := 4000
      }
    let item1WithPresumedFault : MedicalDamageCase :=
      { item1NoFault with presumedFault := singlePresumedFaultProfile .loseForgeAlterDestroyRecords }
    let item2Emergency : MedicalDamageCase :=
      { item1WithPresumedFault with
          immunity := { noImmunityProfile with emergencyReasonableCare := true } }
    let item3LevelLimit : MedicalDamageCase :=
      { item1WithPresumedFault with
          immunity := { noImmunityProfile with medicalLevelLimit := true } }
    evaluateMedicalLiability item1NoFault = .exempt ∧
    payableCompensationFen item1NoFault = some 0 ∧
    evaluateMedicalLiability item1WithPresumedFault = .correspondingLiability ∧
    payableCompensationFen item1WithPresumedFault = some 8000000 ∧
    patientBorneLossFen item1WithPresumedFault = some 12000000 ∧
    evaluateMedicalLiability item2Emergency = .exempt ∧
    payableCompensationFen item2Emergency = some 0 ∧
    evaluateMedicalLiability item3LevelLimit = .exempt ∧
    payableCompensationFen item3LevelLimit = some 0 := by
  decide

/-- 第 1222 条与第 1224 条具体算例（二）：无免责情形下，第 1222 条三项过错推定逐一触发 200,000 元
（20,000,000 分）赔偿责任；三项均无且无直接过错时免责（0 元）；未核定数额（`none`）保持 `none`。 -/
theorem art1222_presumed_fault_and_none_concrete :
    let base : MedicalDamageCase :=
      { directFaultProved := false
      , presumedFault := noPresumedFaultProfile
      , immunity := noImmunityProfile
      , claimedLossFen := some 20000000
      , correspondingShareBp := 4000
      }
    payableCompensationFen { base with presumedFault := singlePresumedFaultProfile .violateRegulations } = some 20000000 ∧
    payableCompensationFen { base with presumedFault := singlePresumedFaultProfile .concealOrRefuseRecords } = some 20000000 ∧
    payableCompensationFen { base with presumedFault := singlePresumedFaultProfile .loseForgeAlterDestroyRecords } = some 20000000 ∧
    payableCompensationFen base = some 0 ∧
    payableCompensationFen { base with presumedFault := singlePresumedFaultProfile .violateRegulations, claimedLossFen := none } = none := by
  decide

/-- Main.lean 演示输出入口：展示第 1222 条过错推定与第 1224 条三类免责事由算例。 -/
def demoOutput : IO Unit := do
  let item1NoFault : MedicalDamageCase :=
    { directFaultProved := false
    , presumedFault := noPresumedFaultProfile
    , immunity := { noImmunityProfile with nonCooperation := true }
    , claimedLossFen := some 20000000
    , correspondingShareBp := 4000
    }
  let item1Fault : MedicalDamageCase :=
    { item1NoFault with presumedFault := singlePresumedFaultProfile .loseForgeAlterDestroyRecords }
  let item2 : MedicalDamageCase :=
    { item1Fault with immunity := { noImmunityProfile with emergencyReasonableCare := true } }
  IO.println ""
  IO.println "《民法典》第1222条过错推定与第1224条三类免责事由"
  IO.println s!"    - 不配合诊疗无过错 / 伴随遗失病历推定过错(40%): {repr (payableCompensationFen item1NoFault)} / {repr (payableCompensationFen item1Fault)}"
  IO.println s!"    - 紧急抢救已尽合理诊疗义务: {repr (evaluateMedicalLiability item2)} 赔付(分)={repr (payableCompensationFen item2)}"

end CnLaw.Semantics.MedicalThreeImmunities
