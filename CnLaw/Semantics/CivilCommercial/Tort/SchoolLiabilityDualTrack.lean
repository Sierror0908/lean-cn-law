import Init

/-!
# CnLaw.Semantics.SchoolLiabilityDualTrack — 《民法典》第 1199–1201 条教育机构双轨归责、第三人侵权补充责任与追偿权语义建模与守恒证明

版本与口径：本模块依据《民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）侵权责任编
第三章第一千一百九十九条、第一千二百条、第一千二百零一条（语料 `corpus/civil_code_tort.md`
第 115–119 行），对无民事行为能力人与限制民事行为能力人在教育机构学习、生活期间受到人身损害的
双轨归责规则，以及机构以外第三人侵权时的直接责任、相应补充责任与追偿权进行 Lean 4 正面核验。
语料汉字条号在本模块注释中以阿拉伯数字第 1199 条、第 1200 条、第 1201 条简称指代。

计量口径：统一以分（fen）为货币计量单位（1 元 = 100 分）；总人身损害数额与教育机构相应补充责任限额
均以 `Option Nat` 承载（`none` 表示尚未核定具体数额，不静默归零）。

1. **无民事行为能力人与限制民事行为能力人双轨归责**（第 1199 条、第 1200 条）：
   第 1199 条规定：“无民事行为能力人在幼儿园、学校或者其他教育机构学习、生活期间受到人身损害的，
   幼儿园、学校或者其他教育机构应当承担侵权责任；但是，能够证明尽到教育、管理职责的，不承担侵权责任。”
   第 1200 条规定：“限制民事行为能力人在学校或者其他教育机构学习、生活期间受到人身损害，
   学校或者其他教育机构未尽到教育、管理职责的，应当承担侵权责任。”
   经证明，无民事行为能力人适用过错推定，仅在能够证明尽到职责时不担责，未尽职责或举证真伪不明均承担直接侵权责任
   （`art1199_no_capacity_proved_fulfilled_exempt`、`art1199_no_capacity_unproved_liable`、
   `art1199_no_capacity_breached_liable`）；限制民事行为能力人适用过错责任，仅在未尽职责时担责，
   举证真伪不明时不担责（`art1200_limited_capacity_breached_liable`、`art1200_limited_capacity_unproved_exempt`）；
   在职责履行状态真伪不明的同一事实前提下，两类行为能力人得出截然相反的归责结论
   （`art1199_art1200_unproved_dual_track_divergence`）。非学习、生活期间不适用本组条文
   （`art1199_art1200_outside_period_not_governed`）。

2. **机构以外第三人侵权、相应补充责任与追偿权**（第 1201 条）：
   “无民事行为能力人或者限制民事行为能力人在幼儿园、学校或者其他教育机构学习、生活期间，
   受到幼儿园、学校或者其他教育机构以外的第三人人身损害的，由第三人承担侵权责任；
   幼儿园、学校或者其他教育机构未尽到管理职责的，承担相应的补充责任。
   幼儿园、学校或者其他教育机构承担补充责任后，可以向第三人追偿。”
   经证明，无论受害人属无民事行为能力人抑或限制民事行为能力人，第三人恒承担直接侵权责任
   （`art1201_third_party_always_direct_liable`）；教育机构承担相应补充责任当且仅当未尽到管理职责
   （`art1201_school_supplementary_iff_breach`）；教育机构承担补充责任后方享有向第三人追偿的权利
   （`art1201_recourse_iff_paid_supplementary`）。

3. **赔付顺位守恒与 `Option Nat` 未核定分支**（第 1201 条）：
   在核定总人身损害数额与教育机构相应补充责任限额的前提下，第三人有效赔付额、教育机构实际补充赔付额
   与受害人未获赔余额三项之和恒等于核定总损害数额（`art1201_payment_waterfall_conserved`）；
   教育机构补充赔付额既不超过第三人赔付后的未获赔差额，也不超过其相应补充责任限额
   （`art1201_supplementary_bounded_by_gap_and_cap`）；追偿上限恒等于其实际承担的补充赔付额
   （`art1201_recourse_equals_supplementary_paid`）；总损害或补充责任限额任一未核定（`none`）时，
   计算结果保持 `none` 而不静默归零（`art1201_unspecified_total_or_cap_none`）。

4. **具体算例**（第 1199–1201 条）：
   以 100,000 元（10,000,000 分）人身损害为例，在举证真伪不明情形下，无民事行为能力人由教育机构承担直接侵权责任，
   限制民事行为能力人则不成立机构直接责任（`art1199_art1200_dual_track_concrete`）；
   在机构以外第三人致损 100,000 元且第三人仅赔付 40,000 元（4,000,000 分）、教育机构相应补充责任限额为
   30,000 元（3,000,000 分）时，未尽管理职责的教育机构补充赔付 30,000 元并享有 30,000 元追偿权，
   已尽管理职责的教育机构不承担补充责任且无追偿权，未核定数额（`none`）时保持 `none`
   （`art1201_third_party_supplementary_recourse_concrete`）。

建模边界：本模块不建模“学习、生活期间”的具体时空边界、是否“尽到教育、管理职责”的个案事实认定、
“相应补充责任”的具体比例裁量以及人身损害各项赔偿费用的核算标准——上述裁量事实由审理者认定。
与既有 `LiabilityBoundaries.lean`（第 1176 条自甘风险、第 1198 条安全保障义务、第 1217 条好意同乘）、
`MultipleTortfeasors.lean`（第 1168、1170–1172 条多数人侵权）及 `PersonalInjuryDamages.lean`
条文不重叠、分工互补。
-/

namespace CnLaw.Semantics.SchoolLiabilityDualTrack

/-! ## 一、学生行为能力类别与职责履行举证状态（第 1199–1200 条） -/

/-- 学生民事行为能力类别：第 1199 条“无民事行为能力人”与第 1200 条“限制民事行为能力人”。 -/
inductive StudentCapacity where
  | noCapacity
  | limitedCapacity
  deriving Repr, DecidableEq

/-- 教育机构履行教育、管理职责的证明状态：已证明尽责、已证明未尽责、举证真伪不明。 -/
inductive DutyProofState where
  | provedFulfilled
  | provedBreached
  | unproved
  deriving Repr, DecidableEq

/-- 人身损害来源：机构内部一般人身损害（适用第 1199、1200 条）或机构以外第三人侵权（适用第 1201 条）。 -/
inductive HarmSource where
  | internal
  | thirdParty
  deriving Repr, DecidableEq

/-- 教育机构责任形态。 -/
inductive SchoolLiabilityOutcome where
  | outsideScope
  | directLiability
  | supplementaryLiability
  | exempt
  deriving Repr, DecidableEq

/-- 教育机构侵权案件输入。 -/
structure SchoolInjuryCase where
  capacity : StudentCapacity
  duringStudyOrLiving : Bool
  harmSource : HarmSource
  dutyProof : DutyProofState
  deriving Repr, DecidableEq

/-- 《民法典》第 1199–1201 条：判定教育机构的责任形态。
非学习、生活期间返回 `outsideScope`；机构内部损害按第 1199 条过错推定与第 1200 条过错责任分轨判定；
机构以外第三人侵权按第 1201 条以“未尽到管理职责”（`provedBreached`）作为承担相应补充责任的前提。 -/
def evaluateSchoolLiability (c : SchoolInjuryCase) : SchoolLiabilityOutcome :=
  if !c.duringStudyOrLiving then
    .outsideScope
  else
    match c.harmSource with
    | .internal =>
        match c.capacity, c.dutyProof with
        | .noCapacity, .provedFulfilled => .exempt
        | .noCapacity, .provedBreached => .directLiability
        | .noCapacity, .unproved => .directLiability
        | .limitedCapacity, .provedBreached => .directLiability
        | .limitedCapacity, .provedFulfilled => .exempt
        | .limitedCapacity, .unproved => .exempt
    | .thirdParty =>
        match c.dutyProof with
        | .provedBreached => .supplementaryLiability
        | .provedFulfilled => .exempt
        | .unproved => .exempt

/-- 第 1201 条：在学习、生活期间受到机构以外第三人人身损害时，“由第三人承担侵权责任”。 -/
def thirdPartyDirectLiable (c : SchoolInjuryCase) : Bool :=
  c.duringStudyOrLiving && (c.harmSource == .thirdParty)

/-- 第 1199 条：“但是，能够证明尽到教育、管理职责的，不承担侵权责任。” -/
theorem art1199_no_capacity_proved_fulfilled_exempt :
    evaluateSchoolLiability
      { capacity := .noCapacity
      , duringStudyOrLiving := true
      , harmSource := .internal
      , dutyProof := .provedFulfilled
      } = .exempt := by
  rfl

/-- 第 1199 条过错推定：无民事行为能力人受损害且教育机构未能证明尽到职责（真伪不明）时，承担直接侵权责任。 -/
theorem art1199_no_capacity_unproved_liable :
    evaluateSchoolLiability
      { capacity := .noCapacity
      , duringStudyOrLiving := true
      , harmSource := .internal
      , dutyProof := .unproved
      } = .directLiability := by
  rfl

/-- 第 1199 条：无民事行为能力人受损害且证明教育机构未尽到教育、管理职责时，承担直接侵权责任。 -/
theorem art1199_no_capacity_breached_liable :
    evaluateSchoolLiability
      { capacity := .noCapacity
      , duringStudyOrLiving := true
      , harmSource := .internal
      , dutyProof := .provedBreached
      } = .directLiability := by
  rfl

/-- 第 1200 条：“限制民事行为能力人在学校或者其他教育机构学习、生活期间受到人身损害，
学校或者其他教育机构未尽到教育、管理职责的，应当承担侵权责任。” -/
theorem art1200_limited_capacity_breached_liable :
    evaluateSchoolLiability
      { capacity := .limitedCapacity
      , duringStudyOrLiving := true
      , harmSource := .internal
      , dutyProof := .provedBreached
      } = .directLiability := by
  rfl

/-- 第 1200 条过错责任：限制民事行为能力人受损害但未能证明教育机构未尽到职责（真伪不明）时，不承担侵权责任。 -/
theorem art1200_limited_capacity_unproved_exempt :
    evaluateSchoolLiability
      { capacity := .limitedCapacity
      , duringStudyOrLiving := true
      , harmSource := .internal
      , dutyProof := .unproved
      } = .exempt := by
  rfl

/-- 第 1199 条与第 1200 条双轨分歧定理：在职责履行状态真伪不明的同一事实下，
无民事行为能力人适用过错推定致机构承担直接侵权责任，限制民事行为能力人适用过错责任致机构不承担侵权责任。 -/
theorem art1199_art1200_unproved_dual_track_divergence :
    evaluateSchoolLiability
      { capacity := .noCapacity
      , duringStudyOrLiving := true
      , harmSource := .internal
      , dutyProof := .unproved
      } ≠
    evaluateSchoolLiability
      { capacity := .limitedCapacity
      , duringStudyOrLiving := true
      , harmSource := .internal
      , dutyProof := .unproved
      } := by
  decide

/-- 第 1199–1201 条时空要件：非在教育机构学习、生活期间受到人身损害的，不适用本组条文。 -/
theorem art1199_art1200_outside_period_not_governed
    (cap : StudentCapacity) (src : HarmSource) (dp : DutyProofState) :
    evaluateSchoolLiability
      { capacity := cap
      , duringStudyOrLiving := false
      , harmSource := src
      , dutyProof := dp
      } = .outsideScope := by
  rfl

/-! ## 二、第三人侵权、相应补充责任与追偿权（第 1201 条） -/

/-- 第 1201 条：学习、生活期间受到机构以外第三人人身损害的，无论受害人行为能力类别与机构履职状态，
第三人恒承担直接侵权责任。 -/
theorem art1201_third_party_always_direct_liable
    (cap : StudentCapacity) (dp : DutyProofState) :
    thirdPartyDirectLiable
      { capacity := cap
      , duringStudyOrLiving := true
      , harmSource := .thirdParty
      , dutyProof := dp
      } = true := by
  rfl

/-- 第 1201 条：“幼儿园、学校或者其他教育机构未尽到管理职责的，承担相应的补充责任。”
在学习、生活期间第三人侵权情形下，教育机构承担相应补充责任当且仅当未尽到管理职责。 -/
theorem art1201_school_supplementary_iff_breach
    (cap : StudentCapacity) (dp : DutyProofState) :
    evaluateSchoolLiability
      { capacity := cap
      , duringStudyOrLiving := true
      , harmSource := .thirdParty
      , dutyProof := dp
      } = .supplementaryLiability ↔ dp = .provedBreached := by
  cases dp <;> simp [evaluateSchoolLiability]

/-! ## 三、第三人侵权赔付顺位守恒与追偿数额（`Option Nat`，单位：分） -/

/-- 第 1201 条第三人侵权赔付核算输入（单位：分）。
`totalDamageFen` 为核定总人身损害数额，`schoolSupplementaryCapFen` 为教育机构相应补充责任限额，
两者任一未核定时为 `none`，不静默归零。 -/
structure ThirdPartySettlement where
  injuryCase : SchoolInjuryCase
  totalDamageFen : Option Nat
  thirdPartyPaidFen : Nat
  schoolSupplementaryCapFen : Option Nat
  deriving Repr, DecidableEq

/-- 第三人在核定总损害范围内的有效赔付额（不超过核定总损害数额）。 -/
def effectiveThirdPartyPaidFen (total thirdPartyPaid : Nat) : Nat :=
  Nat.min total thirdPartyPaid

/-- 教育机构在核定总损害与补充责任限额下的应承担补充赔付额（单位：分）。 -/
def computeSchoolSupplementaryFen (s : ThirdPartySettlement) : Option Nat :=
  match s.totalDamageFen, s.schoolSupplementaryCapFen with
  | none, _ => none
  | _, none => none
  | some total, some cap =>
      if evaluateSchoolLiability s.injuryCase == .supplementaryLiability then
        let gap := total - effectiveThirdPartyPaidFen total s.thirdPartyPaidFen
        some (Nat.min gap cap)
      else
        some 0

/-- 受害人在第三人有效赔付及教育机构补充赔付后的未获赔余额（单位：分）。 -/
def computeRemainingLossFen (s : ThirdPartySettlement) : Option Nat :=
  match s.totalDamageFen, computeSchoolSupplementaryFen s with
  | some total, some supp =>
      some (total - effectiveThirdPartyPaidFen total s.thirdPartyPaidFen - supp)
  | _, _ => none

/-- 第 1201 条：“幼儿园、学校或者其他教育机构承担补充责任后，可以向第三人追偿。”
教育机构实际承担补充赔付额大于 0 时享有追偿权，否则不享有追偿权。 -/
def canSchoolRecourseThirdParty (s : ThirdPartySettlement) : Bool :=
  match computeSchoolSupplementaryFen s with
  | some supp => supp > 0
  | none => false

/-- 第 1201 条：教育机构承担补充责任后可向第三人追偿的上限数额（单位：分）。 -/
def schoolRecourseCeilingFen (s : ThirdPartySettlement) : Option Nat :=
  computeSchoolSupplementaryFen s

/-- 第 1201 条追偿权充要条件：教育机构享有对第三人的追偿权，当且仅当其核定承担的补充赔付额大于 0。 -/
theorem art1201_recourse_iff_paid_supplementary (s : ThirdPartySettlement) :
    canSchoolRecourseThirdParty s = true ↔
      ∃ supp, computeSchoolSupplementaryFen s = some supp ∧ supp > 0 := by
  unfold canSchoolRecourseThirdParty
  cases h : computeSchoolSupplementaryFen s with
  | none =>
      simp
  | some supp =>
      simp

/-- 第 1201 条守恒定理：在核定总损害数额与教育机构相应补充责任限额时，
第三人有效赔付额、教育机构补充赔付额与受害人未获赔余额之和恒等于核定总损害数额。 -/
theorem art1201_payment_waterfall_conserved (s : ThirdPartySettlement) (total cap : Nat)
    (hTotal : s.totalDamageFen = some total)
    (hCap : s.schoolSupplementaryCapFen = some cap) :
    ∃ supp rem,
      computeSchoolSupplementaryFen s = some supp ∧
      computeRemainingLossFen s = some rem ∧
      effectiveThirdPartyPaidFen total s.thirdPartyPaidFen + supp + rem = total := by
  by_cases hSupp : (evaluateSchoolLiability s.injuryCase == .supplementaryLiability) = true
  · refine ⟨Nat.min (total - Nat.min total s.thirdPartyPaidFen) cap,
      total - Nat.min total s.thirdPartyPaidFen - Nat.min (total - Nat.min total s.thirdPartyPaidFen) cap,
      ?_, ?_, ?_⟩
    · simp [computeSchoolSupplementaryFen, effectiveThirdPartyPaidFen, hTotal, hCap, hSupp]
    · simp [computeRemainingLossFen, computeSchoolSupplementaryFen, effectiveThirdPartyPaidFen, hTotal, hCap, hSupp]
    · have h1 : Nat.min total s.thirdPartyPaidFen ≤ total := Nat.min_le_left _ _
      have h2 : Nat.min (total - Nat.min total s.thirdPartyPaidFen) cap ≤ total - Nat.min total s.thirdPartyPaidFen :=
        Nat.min_le_left _ _
      simp [effectiveThirdPartyPaidFen]
      omega
  · refine ⟨0, total - Nat.min total s.thirdPartyPaidFen, ?_, ?_, ?_⟩
    · simp [computeSchoolSupplementaryFen, hTotal, hCap, hSupp]
    · simp [computeRemainingLossFen, computeSchoolSupplementaryFen, effectiveThirdPartyPaidFen, hTotal, hCap, hSupp]
    · have h1 : Nat.min total s.thirdPartyPaidFen ≤ total := Nat.min_le_left _ _
      simp [effectiveThirdPartyPaidFen]
      omega

/-- 第 1201 条界限不变量：教育机构补充赔付额既不超过第三人赔付后的未获赔差额，也不超过相应补充责任限额。 -/
theorem art1201_supplementary_bounded_by_gap_and_cap (s : ThirdPartySettlement) (total cap supp : Nat)
    (hTotal : s.totalDamageFen = some total)
    (hCap : s.schoolSupplementaryCapFen = some cap)
    (hSupp : computeSchoolSupplementaryFen s = some supp) :
    supp ≤ total - effectiveThirdPartyPaidFen total s.thirdPartyPaidFen ∧ supp ≤ cap := by
  unfold computeSchoolSupplementaryFen at hSupp
  rw [hTotal, hCap] at hSupp
  by_cases hLiab : (evaluateSchoolLiability s.injuryCase == .supplementaryLiability) = true
  · simp [hLiab] at hSupp
    subst hSupp
    exact ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩
  · simp [hLiab] at hSupp
    subst hSupp
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- 第 1201 条追偿等额定理：教育机构向第三人追偿的上限数额恒等于其实际承担的补充赔付额。 -/
theorem art1201_recourse_equals_supplementary_paid (s : ThirdPartySettlement) :
    schoolRecourseCeilingFen s = computeSchoolSupplementaryFen s := by
  rfl

/-- 第 1201 条未核定数额分支：核定总损害数额或教育机构补充责任限额任一为 `none` 时，
补充赔付额与追偿上限均保持 `none`，不静默归零。 -/
theorem art1201_unspecified_total_or_cap_none (s : ThirdPartySettlement)
    (h : s.totalDamageFen = none ∨ s.schoolSupplementaryCapFen = none) :
    computeSchoolSupplementaryFen s = none ∧ schoolRecourseCeilingFen s = none := by
  rcases h with hTotal | hCap
  · simp [computeSchoolSupplementaryFen, schoolRecourseCeilingFen, hTotal]
  · cases hT : s.totalDamageFen <;>
      simp [computeSchoolSupplementaryFen, schoolRecourseCeilingFen, hT, hCap]

/-! ## 四、具体算例核验（第 1199–1201 条） -/

/-- 第 1199–1200 条具体算例（一）：在学习、生活期间内部受损害情形下，
核验真伪不明时无民事行为能力人由机构承担直接责任、限制民事行为能力人机构不担责，
以及证明尽责（免责）与证明未尽责（担责）两侧边界。 -/
theorem art1199_art1200_dual_track_concrete :
    evaluateSchoolLiability
      { capacity := .noCapacity
      , duringStudyOrLiving := true
      , harmSource := .internal
      , dutyProof := .unproved
      } = .directLiability ∧
    evaluateSchoolLiability
      { capacity := .limitedCapacity
      , duringStudyOrLiving := true
      , harmSource := .internal
      , dutyProof := .unproved
      } = .exempt ∧
    evaluateSchoolLiability
      { capacity := .noCapacity
      , duringStudyOrLiving := true
      , harmSource := .internal
      , dutyProof := .provedFulfilled
      } = .exempt ∧
    evaluateSchoolLiability
      { capacity := .limitedCapacity
      , duringStudyOrLiving := true
      , harmSource := .internal
      , dutyProof := .provedBreached
      } = .directLiability := by
  decide

/-- 第 1201 条具体算例（二）：机构以外第三人致损 100,000 元（10,000,000 分），
第三人赔付 40,000 元（4,000,000 分），教育机构相应补充责任限额 30,000 元（3,000,000 分）：
未尽管理职责时，教育机构补充赔付 30,000 元（3,000,000 分）、剩余未获赔 30,000 元并享有 30,000 元追偿权；
已尽管理职责时，教育机构补充赔付 0 元且无追偿权；未核定总损害（`none`）时保持 `none`。 -/
theorem art1201_third_party_supplementary_recourse_concrete :
    let breachedCase : SchoolInjuryCase :=
      { capacity := .limitedCapacity
      , duringStudyOrLiving := true
      , harmSource := .thirdParty
      , dutyProof := .provedBreached
      }
    let fulfilledCase : SchoolInjuryCase :=
      { breachedCase with dutyProof := .provedFulfilled }
    let sBreached : ThirdPartySettlement :=
      { injuryCase := breachedCase
      , totalDamageFen := some 10000000
      , thirdPartyPaidFen := 4000000
      , schoolSupplementaryCapFen := some 3000000
      }
    let sFulfilled : ThirdPartySettlement :=
      { sBreached with injuryCase := fulfilledCase }
    let sUnknownTotal : ThirdPartySettlement :=
      { sBreached with totalDamageFen := none }
    thirdPartyDirectLiable breachedCase = true ∧
    computeSchoolSupplementaryFen sBreached = some 3000000 ∧
    computeRemainingLossFen sBreached = some 3000000 ∧
    canSchoolRecourseThirdParty sBreached = true ∧
    schoolRecourseCeilingFen sBreached = some 3000000 ∧
    computeSchoolSupplementaryFen sFulfilled = some 0 ∧
    canSchoolRecourseThirdParty sFulfilled = false ∧
    computeSchoolSupplementaryFen sUnknownTotal = none := by
  decide

/-- Main.lean 演示输出入口：展示第 1199–1201 条双轨归责与第三人侵权补充责任及追偿权算例。 -/
def demoOutput : IO Unit := do
  let noCapUnproved : SchoolInjuryCase :=
    { capacity := .noCapacity
    , duringStudyOrLiving := true
    , harmSource := .internal
    , dutyProof := .unproved
    }
  let limCapUnproved : SchoolInjuryCase :=
    { noCapUnproved with capacity := .limitedCapacity }
  let thirdPartyBreached : ThirdPartySettlement :=
    { injuryCase :=
        { capacity := .limitedCapacity
        , duringStudyOrLiving := true
        , harmSource := .thirdParty
        , dutyProof := .provedBreached
        }
    , totalDamageFen := some 10000000
    , thirdPartyPaidFen := 4000000
    , schoolSupplementaryCapFen := some 3000000
    }
  IO.println ""
  IO.println "《民法典》第1199-1201条教育机构双轨归责与第三人侵权补充责任"
  IO.println s!"    - 真伪不明(无民事行为能力/限制民事行为能力): {repr (evaluateSchoolLiability noCapUnproved)} / {repr (evaluateSchoolLiability limCapUnproved)}"
  IO.println s!"    - 第三人致损100000元(第三人赔40000元/机构补充限额30000元): 机构补充(分)={repr (computeSchoolSupplementaryFen thirdPartyBreached)} 追偿权={repr (canSchoolRecourseThirdParty thirdPartyBreached)}"

end CnLaw.Semantics.SchoolLiabilityDualTrack
