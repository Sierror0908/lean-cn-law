import Init

/-!
# CnLaw.Semantics.MoralDamages — 《民法典》第 1183 条精神损害赔偿双轨构成要件与数额守恒证明

版本与口径：本模块依据《民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）侵权责任编
第一千一百八十三条（语料 `corpus/civil_code_tort.md` 第 63–65 行），对精神损害赔偿的两条法定路径
（侵害自然人人身权益、因故意或者重大过失侵害自然人具有人身意义的特定物）进行 Lean 4 正面核验。
语料汉字条号在本模块注释中以阿拉伯数字第 1183 条简称指代。

计量口径：统一以分（fen）为货币计量单位（1 元 = 100 分）；当事人主张的精神损害赔偿数额以
`Option Nat` 承载（`none` 表示未提出具体数额请求，不静默归零）。

1. **第一款人身权益路径**（第 1183 条第 1 款）：“侵害自然人人身权益造成严重精神损害的，被侵权人有权请求精神损害赔偿。”
   自然人因人身权益遭受侵害且造成严重精神损害的，不以侵权人具有故意或者重大过失为要件，一般过失乃至无过错归责情形下
   精神损害赔偿请求权均成立（`art1183_p1_ordinary_negligence_sufficient`、`art1183_p1_any_fault_sufficient`）。

2. **第二款特定物路径与过错程度限定**（第 1183 条第 2 款）：“因故意或者重大过失侵害自然人具有人身意义的特定物造成严重精神损害的，被侵权人有权请求精神损害赔偿。”
   侵害自然人具有人身意义的特定物造成严重精神损害的，须以侵权人具有故意或者重大过失为前提
   （`art1183_p2_intent_or_gross_negligence_eligible`）；仅具一般过失或无过错时，请求权不成立
   （`art1183_p2_ordinary_negligence_barred`）。两条法定路径彼此互斥（`art1183_tracks_mutually_exclusive`）。

3. **自然人主体限定、普通财产排除与严重精神损害要件**（第 1183 条）：法人及非法人组织不享有本条精神损害赔偿请求权
   （`art1183_legal_person_barred`）；侵害不具有人身意义的普通财产不适用本条（`art1183_ordinary_property_barred`）；
   未造成严重精神损害的，两条路径均不成立（`art1183_serious_distress_required`）。全称充要条件与路径归类一致性一并获证
   （`art1183_claim_right_iff`、`art1183_classify_sound`）。

4. **赔偿数额守恒与未主张数额分支**（第 1183 条）：请求数额未提出（`none`）时，可主张上限、支持数额与未支持差额均保持
   `none` 而不静默归零（`art1183_unspecified_amount_preserved_none`）；主张具体数额（单位：分）时，无论请求权是否成立、
   法院酌定数额几何，最终支持数额与未支持差额之和恒等于当事人主张总额（`art1183_fen_conservation`）。

5. **具体算例**（第 1183 条）：
   - 人身权益路径（主张 50,000 元即 5,000,000 分，酌定 30,000 元即 3,000,000 分）：自然人因一般过失遭受人身权益侵害并致严重精神损害时，
     请求权成立、支持 3,000,000 分、未支持差额 2,000,000 分，二者之和等于 5,000,000 分；同一事实下受害主体为法人或未造成严重精神损害的，
     请求权不成立且返回 `none`（`art1183_track1_and_legal_person_concrete`）。
   - 特定物路径（主张 20,000 元即 2,000,000 分，酌定 15,000 元即 1,500,000 分）：侵害自然人具有人身意义的特定物致严重精神损害，
     侵权人系故意或重大过失时请求权成立并支持 1,500,000 分；侵权人仅系一般过失，或者标的物系普通财产的，请求权均不成立且返回 `none`
     （`art1183_track2_fault_boundary_concrete`）。

建模边界：本模块不建模“严重精神损害”的个案事实认定标准、“具有人身意义的特定物”的司法识别、故意与重大过失及一般过失的证据评价，
亦不建模精神损害赔偿具体数额的自由裁量及违约责任项下精神损害赔偿竞合（第 996 条）——上述裁量事实由审理者认定。
与既有 `LiabilityBoundaries.lean`（第 1176 条自甘风险、第 1198 条安全保障义务、第 1217 条好意同乘责任边界）及
`PersonalInjuryDamages.lean`（《人身损害赔偿解释》残疾赔偿金、死亡赔偿金、丧葬费与被扶养人生活费等财产性赔偿计算）条文不重叠、分工互补。
-/

namespace CnLaw.Semantics.MoralDamages

/-! ## 一、主体、客体与过错程度枚举（第 1183 条） -/

/-- 第 1183 条：被侵权人主体类型——两款均明确限定为“自然人”，法人与非法人组织不适用本条。 -/
inductive VictimType where
  | naturalPerson
  | legalPerson
  | unincorporatedOrg
  deriving Repr, DecidableEq

/-- 第 1183 条：受侵害客体类型——第一款为“人身权益”，第二款为“具有人身意义的特定物”，
普通财产不在本条精神损害赔偿范围内。 -/
inductive InfringedInterest where
  | personalRights
  | specificObjectWithPersonalSignificance
  | ordinaryProperty
  deriving Repr, DecidableEq

/-- 第 1183 条：侵权人过错程度——第二款要求“因故意或者重大过失”，第一款不作此加重过错限定。 -/
inductive FaultDegree where
  | noFault
  | ordinaryNegligence
  | grossNegligence
  | intent
  deriving Repr, DecidableEq

/-- 第 1183 条：精神损害赔偿路径分类——第一款人身权益路径、第二款特定物路径、或不成立。 -/
inductive MoralDamagesTrack where
  | personalRightsTrack
  | specificObjectTrack
  | ineligible
  deriving Repr, DecidableEq

/-- 第 1183 条：判断被侵权人是否为“自然人”。 -/
def isNaturalPerson (v : VictimType) : Bool :=
  match v with
  | .naturalPerson => true
  | .legalPerson | .unincorporatedOrg => false

/-- 第 1183 条第 2 款：判断侵权人是否具有“故意或者重大过失”。 -/
def isIntentOrGrossNegligence (f : FaultDegree) : Bool :=
  match f with
  | .intent | .grossNegligence => true
  | .noFault | .ordinaryNegligence => false

/-! ## 二、双轨构成要件判定（第 1183 条） -/

/-- 第 1183 条：精神损害赔偿案件输入——主体类型、受侵害客体、过错程度、是否造成“严重精神损害”，
以及当事人主张的赔偿数额（单位：分，`none` 表示未提出具体数额）。 -/
structure MoralDamagesCase where
  victimType : VictimType
  interest : InfringedInterest
  fault : FaultDegree
  seriousMentalDistress : Bool
  claimedAmountFen : Option Nat
  deriving Repr, DecidableEq

/-- 《民法典》第 1183 条第 1 款：“侵害自然人人身权益造成严重精神损害的，被侵权人有权请求精神损害赔偿。” -/
def eligibleTrack1 (c : MoralDamagesCase) : Bool :=
  isNaturalPerson c.victimType && (c.interest == .personalRights) && c.seriousMentalDistress

/-- 《民法典》第 1183 条第 2 款：“因故意或者重大过失侵害自然人具有人身意义的特定物造成严重精神损害的，被侵权人有权请求精神损害赔偿。” -/
def eligibleTrack2 (c : MoralDamagesCase) : Bool :=
  isNaturalPerson c.victimType &&
    (c.interest == .specificObjectWithPersonalSignificance) &&
    isIntentOrGrossNegligence c.fault &&
    c.seriousMentalDistress

/-- 第 1183 条：将案件归类为第一款人身权益路径、第二款特定物路径或不成立。 -/
def classifyMoralDamages (c : MoralDamagesCase) : MoralDamagesTrack :=
  if eligibleTrack1 c then
    .personalRightsTrack
  else if eligibleTrack2 c then
    .specificObjectTrack
  else
    .ineligible

/-- 第 1183 条：判断被侵权人是否“有权请求精神损害赔偿”（符合第一款或第二款之一即成立）。 -/
def canClaimMoralDamages (c : MoralDamagesCase) : Bool :=
  eligibleTrack1 c || eligibleTrack2 c

/-- 第 1183 条：两条法定路径按客体类型彼此互斥，不可能同时成立。 -/
theorem art1183_tracks_mutually_exclusive (c : MoralDamagesCase) :
    !(eligibleTrack1 c && eligibleTrack2 c) = true := by
  obtain ⟨v, i, f, d, a⟩ := c
  cases v <;> cases i <;> cases f <;> cases d <;> rfl

/-- 第 1183 条第 1 款：侵害自然人人身权益造成严重精神损害的，侵权人仅具一般过失亦成立精神损害赔偿请求权。 -/
theorem art1183_p1_ordinary_negligence_sufficient (amt : Option Nat) :
    let c : MoralDamagesCase :=
      { victimType := .naturalPerson
      , interest := .personalRights
      , fault := .ordinaryNegligence
      , seriousMentalDistress := true
      , claimedAmountFen := amt
      }
    canClaimMoralDamages c = true ∧ classifyMoralDamages c = .personalRightsTrack := by
  simp [canClaimMoralDamages, classifyMoralDamages, eligibleTrack1, isNaturalPerson]

/-- 第 1183 条第 1 款：侵害自然人人身权益造成严重精神损害的，不论过错程度档位，第一款请求权均成立。 -/
theorem art1183_p1_any_fault_sufficient (f : FaultDegree) (amt : Option Nat) :
    let c : MoralDamagesCase :=
      { victimType := .naturalPerson
      , interest := .personalRights
      , fault := f
      , seriousMentalDistress := true
      , claimedAmountFen := amt
      }
    canClaimMoralDamages c = true ∧ classifyMoralDamages c = .personalRightsTrack := by
  cases f <;> simp [canClaimMoralDamages, classifyMoralDamages, eligibleTrack1, isNaturalPerson]

/-- 第 1183 条第 2 款：因故意或者重大过失侵害自然人具有人身意义的特定物造成严重精神损害的，第二款请求权成立。 -/
theorem art1183_p2_intent_or_gross_negligence_eligible (f : FaultDegree) (amt : Option Nat)
    (hf : f = .intent ∨ f = .grossNegligence) :
    let c : MoralDamagesCase :=
      { victimType := .naturalPerson
      , interest := .specificObjectWithPersonalSignificance
      , fault := f
      , seriousMentalDistress := true
      , claimedAmountFen := amt
      }
    canClaimMoralDamages c = true ∧ classifyMoralDamages c = .specificObjectTrack := by
  rcases hf with rfl | rfl <;>
    simp [canClaimMoralDamages, classifyMoralDamages, eligibleTrack1, eligibleTrack2,
      isNaturalPerson, isIntentOrGrossNegligence]

/-- 第 1183 条第 2 款：侵害自然人具有人身意义的特定物，侵权人仅具一般过失或无过错的，精神损害赔偿请求权不成立。 -/
theorem art1183_p2_ordinary_negligence_barred (f : FaultDegree) (distress : Bool) (amt : Option Nat)
    (hf : f = .ordinaryNegligence ∨ f = .noFault) :
    let c : MoralDamagesCase :=
      { victimType := .naturalPerson
      , interest := .specificObjectWithPersonalSignificance
      , fault := f
      , seriousMentalDistress := distress
      , claimedAmountFen := amt
      }
    canClaimMoralDamages c = false ∧ classifyMoralDamages c = .ineligible := by
  rcases hf with rfl | rfl <;>
    simp [canClaimMoralDamages, classifyMoralDamages, eligibleTrack1, eligibleTrack2,
      isNaturalPerson, isIntentOrGrossNegligence]

/-- 第 1183 条主体限定：法人与非法人组织在两款情形下均不享有精神损害赔偿请求权。 -/
theorem art1183_legal_person_barred (v : VictimType) (i : InfringedInterest) (f : FaultDegree)
    (distress : Bool) (amt : Option Nat) (hv : v ≠ .naturalPerson) :
    canClaimMoralDamages
      { victimType := v
      , interest := i
      , fault := f
      , seriousMentalDistress := distress
      , claimedAmountFen := amt
      } = false := by
  cases v
  · contradiction
  · simp [canClaimMoralDamages, eligibleTrack1, eligibleTrack2, isNaturalPerson]
  · simp [canClaimMoralDamages, eligibleTrack1, eligibleTrack2, isNaturalPerson]

/-- 第 1183 条客体限定：侵害不具有人身意义的普通财产，无论主体与过错程度，均不适用本条请求精神损害赔偿。 -/
theorem art1183_ordinary_property_barred (v : VictimType) (f : FaultDegree) (distress : Bool)
    (amt : Option Nat) :
    canClaimMoralDamages
      { victimType := v
      , interest := .ordinaryProperty
      , fault := f
      , seriousMentalDistress := distress
      , claimedAmountFen := amt
      } = false := by
  cases v <;> cases f <;> cases distress <;> rfl

/-- 第 1183 条损害后果要件：未造成“严重精神损害”的，第一款与第二款请求权均不成立。 -/
theorem art1183_serious_distress_required (v : VictimType) (i : InfringedInterest)
    (f : FaultDegree) (amt : Option Nat) :
    canClaimMoralDamages
      { victimType := v
      , interest := i
      , fault := f
      , seriousMentalDistress := false
      , claimedAmountFen := amt
      } = false := by
  cases v <;> cases i <;> cases f <;> rfl

/-- 第 1183 条全称充要条件：精神损害赔偿请求权成立，当且仅当被侵权人为自然人、造成严重精神损害，
且属于侵害人身权益或因故意、重大过失侵害具有人身意义的特定物之一。 -/
theorem art1183_claim_right_iff (c : MoralDamagesCase) :
    canClaimMoralDamages c = true ↔
      c.victimType = .naturalPerson ∧
      c.seriousMentalDistress = true ∧
      (c.interest = .personalRights ∨
        (c.interest = .specificObjectWithPersonalSignificance ∧
          (c.fault = .intent ∨ c.fault = .grossNegligence))) := by
  obtain ⟨v, i, f, d, a⟩ := c
  cases v <;> cases i <;> cases f <;> cases d <;>
    simp [canClaimMoralDamages, eligibleTrack1, eligibleTrack2,
      isNaturalPerson, isIntentOrGrossNegligence]

/-- 第 1183 条路径归类一致性：精神损害赔偿请求权成立，当且仅当归类结果不为不成立。 -/
theorem art1183_classify_sound (c : MoralDamagesCase) :
    canClaimMoralDamages c = true ↔ classifyMoralDamages c ≠ .ineligible := by
  obtain ⟨v, i, f, d, a⟩ := c
  cases v <;> cases i <;> cases f <;> cases d <;>
    simp [canClaimMoralDamages, classifyMoralDamages, eligibleTrack1, eligibleTrack2,
      isNaturalPerson, isIntentOrGrossNegligence]

/-! ## 三、请求数额上限、未主张数额分支与分（fen）守恒（第 1183 条） -/

/-- 第 1183 条：请求权成立时保留当事人主张的赔偿数额上限（单位：分，未主张具体数额时保持 `none`）；
请求权不成立时返回 `none`。 -/
def recoverableClaimCeilingFen (c : MoralDamagesCase) : Option Nat :=
  if canClaimMoralDamages c then c.claimedAmountFen else none

/-- 第 1183 条：结合审理者酌定数额 `assessedFen`（单位：分），在主张上限内计算最终支持数额；
未主张具体数额或请求权不成立时返回 `none`。 -/
def awardedMoralDamagesFen (c : MoralDamagesCase) (assessedFen : Nat) : Option Nat :=
  match recoverableClaimCeilingFen c with
  | none => none
  | some cap => some (min assessedFen cap)

/-- 第 1183 条：计算当事人主张数额中未获支持的差额（单位：分）；未主张具体数额时保持 `none`。 -/
def unrecoveredClaimFen (c : MoralDamagesCase) (assessedFen : Nat) : Option Nat :=
  match c.claimedAmountFen, awardedMoralDamagesFen c assessedFen with
  | none, _ => none
  | some claimed, none => some claimed
  | some claimed, some awarded => some (claimed - awarded)

/-- 辅助取值：以分计的实得支持数额（`none` 对应 0 分，仅用于数额守恒核算）。 -/
def awardedOrZeroFen (c : MoralDamagesCase) (assessedFen : Nat) : Nat :=
  (awardedMoralDamagesFen c assessedFen).getD 0

/-- 辅助取值：以分计的未获支持差额（`none` 对应 0 分，仅用于数额守恒核算）。 -/
def unrecoveredOrZeroFen (c : MoralDamagesCase) (assessedFen : Nat) : Nat :=
  (unrecoveredClaimFen c assessedFen).getD 0

/-- 第 1183 条未主张数额分支：当事人未提出具体赔偿数额（`none`）时，可主张上限、支持数额与未支持差额
均保持 `none`，不静默归零。 -/
theorem art1183_unspecified_amount_preserved_none (c : MoralDamagesCase) (assessedFen : Nat)
    (h : c.claimedAmountFen = none) :
    recoverableClaimCeilingFen c = none ∧
    awardedMoralDamagesFen c assessedFen = none ∧
    unrecoveredClaimFen c assessedFen = none := by
  simp [recoverableClaimCeilingFen, awardedMoralDamagesFen, unrecoveredClaimFen, h]

/-- 第 1183 条：请求权不成立时，无论主张数额与酌定数额几何，可主张上限与支持数额恒为 `none`。 -/
theorem art1183_barred_claim_yields_none (c : MoralDamagesCase) (assessedFen : Nat)
    (h : canClaimMoralDamages c = false) :
    recoverableClaimCeilingFen c = none ∧
    awardedMoralDamagesFen c assessedFen = none := by
  simp [recoverableClaimCeilingFen, awardedMoralDamagesFen, h]

/-- 第 1183 条：请求权成立且主张具体数额时，可主张上限原样保留该数额。 -/
theorem art1183_valid_claim_preserves_ceiling (c : MoralDamagesCase) (amt : Nat)
    (hClaim : canClaimMoralDamages c = true) (hAmt : c.claimedAmountFen = some amt) :
    recoverableClaimCeilingFen c = some amt := by
  simp [recoverableClaimCeilingFen, hClaim, hAmt]

/-- 第 1183 条数额守恒定理（单位：分）：凡当事人主张具体数额 `claimed`（分），无论请求权是否成立、
审理者酌定数额 `assessedFen` 几何，最终支持数额与未获支持差额之和恒等于 `claimed`，
且最终支持数额不超过 `claimed`。 -/
theorem art1183_fen_conservation (c : MoralDamagesCase) (claimed assessedFen : Nat)
    (hAmt : c.claimedAmountFen = some claimed) :
    awardedOrZeroFen c assessedFen + unrecoveredOrZeroFen c assessedFen = claimed ∧
    awardedOrZeroFen c assessedFen ≤ claimed := by
  cases hClaim : canClaimMoralDamages c with
  | false =>
    simp [awardedOrZeroFen, unrecoveredOrZeroFen, awardedMoralDamagesFen,
      unrecoveredClaimFen, recoverableClaimCeilingFen, hClaim, hAmt]
  | true =>
    simp [awardedOrZeroFen, unrecoveredOrZeroFen, awardedMoralDamagesFen,
      unrecoveredClaimFen, recoverableClaimCeilingFen, hClaim, hAmt]
    omega

/-! ## 四、具体算例核验（第 1183 条） -/

/-- 第 1183 条具体算例（一）：第一款人身权益路径（主张 50,000 元即 5,000,000 分，酌定 30,000 元即 3,000,000 分），
核验自然人一般过失成立并满足分守恒、法人不成立、无严重精神损害不成立及 `none` 未主张数额保留。 -/
theorem art1183_track1_and_legal_person_concrete :
    let natCase : MoralDamagesCase :=
      { victimType := .naturalPerson
      , interest := .personalRights
      , fault := .ordinaryNegligence
      , seriousMentalDistress := true
      , claimedAmountFen := some 5000000
      }
    let corpCase : MoralDamagesCase := { natCase with victimType := .legalPerson }
    let mildCase : MoralDamagesCase := { natCase with seriousMentalDistress := false }
    let noneAmtCase : MoralDamagesCase := { natCase with claimedAmountFen := none }
    classifyMoralDamages natCase = .personalRightsTrack ∧
    awardedMoralDamagesFen natCase 3000000 = some 3000000 ∧
    unrecoveredClaimFen natCase 3000000 = some 2000000 ∧
    canClaimMoralDamages corpCase = false ∧
    awardedMoralDamagesFen corpCase 3000000 = none ∧
    canClaimMoralDamages mildCase = false ∧
    recoverableClaimCeilingFen noneAmtCase = none := by
  decide

/-- 第 1183 条具体算例（二）：第二款特定物路径（主张 20,000 元即 2,000,000 分，酌定 15,000 元即 1,500,000 分），
核验故意与重大过失成立并支持 1,500,000 分、一般过失不成立、普通财产即便故意亦不成立。 -/
theorem art1183_track2_fault_boundary_concrete :
    let grossCase : MoralDamagesCase :=
      { victimType := .naturalPerson
      , interest := .specificObjectWithPersonalSignificance
      , fault := .grossNegligence
      , seriousMentalDistress := true
      , claimedAmountFen := some 2000000
      }
    let intentCase : MoralDamagesCase := { grossCase with fault := .intent }
    let ordNegCase : MoralDamagesCase := { grossCase with fault := .ordinaryNegligence }
    let ordPropCase : MoralDamagesCase :=
      { intentCase with interest := .ordinaryProperty }
    classifyMoralDamages grossCase = .specificObjectTrack ∧
    awardedMoralDamagesFen grossCase 1500000 = some 1500000 ∧
    unrecoveredClaimFen grossCase 1500000 = some 500000 ∧
    classifyMoralDamages intentCase = .specificObjectTrack ∧
    canClaimMoralDamages ordNegCase = false ∧
    awardedMoralDamagesFen ordNegCase 1500000 = none ∧
    canClaimMoralDamages ordPropCase = false := by
  decide

/-- Main.lean 演示输出入口：展示第 1183 条精神损害赔偿双轨构成要件与分守恒算例。 -/
def demoOutput : IO Unit := do
  let natCase : MoralDamagesCase :=
    { victimType := .naturalPerson
    , interest := .personalRights
    , fault := .ordinaryNegligence
    , seriousMentalDistress := true
    , claimedAmountFen := some 5000000
    }
  let grossObj : MoralDamagesCase :=
    { victimType := .naturalPerson
    , interest := .specificObjectWithPersonalSignificance
    , fault := .grossNegligence
    , seriousMentalDistress := true
    , claimedAmountFen := some 2000000
    }
  let ordNegObj : MoralDamagesCase := { grossObj with fault := .ordinaryNegligence }
  let corpCase : MoralDamagesCase := { natCase with victimType := .legalPerson }
  IO.println ""
  IO.println "《民法典》第1183条精神损害赔偿双轨构成要件与数额守恒"
  IO.println s!"    - 自然人人身权益(一般过失, 主张50000元, 酌定30000元): 路径={repr (classifyMoralDamages natCase)} 支持(分)={repr (awardedMoralDamagesFen natCase 3000000)} 差额(分)={repr (unrecoveredClaimFen natCase 3000000)}"
  IO.println s!"    - 特定物(重大过失 vs 一般过失): {repr (classifyMoralDamages grossObj)} / {repr (classifyMoralDamages ordNegObj)}"
  IO.println s!"    - 法人主张精神损害赔偿: 成立={repr (canClaimMoralDamages corpCase)}"

end CnLaw.Semantics.MoralDamages
