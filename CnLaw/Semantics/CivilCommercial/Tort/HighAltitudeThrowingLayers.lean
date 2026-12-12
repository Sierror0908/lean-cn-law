import Init

/-!
# CnLaw.Semantics.HighAltitudeThrowingLayers — 《民法典》第 1254 条高空抛物与坠物三层责任体系语义建模与守恒证明

版本与口径：本模块依据《民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）侵权责任编
第十章第一千二百五十四条（语料 `corpus/civil_code_tort.md` 第 277–281 行），对从建筑物中抛掷物品
或者从建筑物上坠落的物品造成他人损害时的三层责任分担、可能加害建筑物使用人免责与补偿后追偿权、
建筑物管理人未履行安全保障义务的侵权责任以及金额精确守恒进行 Lean 4 正面核验。语料汉字条号在本模块
注释中以阿拉伯数字第 1254 条简称指代。

计量口径：统一以分（fen）为货币计量单位（1 元 = 100 分）；被侵权人总损失与建筑物管理人安全保障义务
责任份额均以 `Option Nat` 承载（`none` 表示尚未核定具体数额，不静默归零）。

1. **三层责任体系与法定层级守恒**（第 1254 条）：
   - 第一层（直接侵权责任，第 1 款）：“禁止从建筑物中抛掷物品。从建筑物中抛掷物品或者从建筑物上坠落的物品造成他人损害的，由侵权人依法承担侵权责任；”
     公安等机关依法及时调查并确定具体侵权人的，由侵权人承担全部侵权责任，可能加害的建筑物使用人不承担补偿责任
     （`art1254_identified_tortfeasor_bears_full_loss`）。
   - 第二层（可能加害的建筑物使用人补偿与事后追偿，第 1 款）：“经调查难以确定具体侵权人的，除能够证明自己不是侵权人的外，由可能加害的建筑物使用人给予补偿。可能加害的建筑物使用人补偿后，有权向侵权人追偿。”
     经证明凡能够证明自己不是侵权人的使用人免予补偿（`art1254_user_proved_non_involvement_exempt`），
     须补偿户数与已证明免责户数之和恒等于可能加害总户数（`art1254_user_count_partition_conserved`）；
     补偿后事后查明具体侵权人的，可能加害的建筑物使用人有权按实付补偿额等额追偿
     （`art1254_recourse_after_compensation_equals_paid`）。
   - 第三层（建筑物管理人安全保障义务侵权责任，第 2 款）：“物业服务企业等建筑物管理人应当采取必要的安全保障措施防止前款规定情形的发生；未采取必要的安全保障措施的，应当依法承担未履行安全保障义务的侵权责任。”
     经证明已采取必要安全保障措施的管理人不承担该项责任（`art1254_manager_fulfilled_duty_no_liability`），
     未采取必要安全保障措施时其责任份额以总损失为限（`art1254_manager_failed_duty_bounded_by_loss`）。
   - 经证明三层责任枚举总数为 3 且编号覆盖 1 至 3（`art1254_three_layers_conserved`）。

2. **金额精确守恒与分户均摊守恒**（第 1254 条）：在具体侵权人难以确定且总损失与管理人责任份额均已核定时，
   管理人安全保障义务责任份额、可能加害建筑物使用人补偿总额与未获填补损失三者之和恒等于被侵权人总损失
   （`art1254_unidentified_fen_conserved`）；只要存在至少一名不能证明自己不是侵权人的可能加害使用人，
   未获填补损失恒为 0（`art1254_unidentified_with_liable_users_zero_uncovered`）；
   补偿总额按户数均摊时，各户整分份额与余数分之和恒等于补偿总额，零分漏失（`art1254_per_user_division_conserved`）。
   总损失或管理人未履职时的责任份额未核定（`none`）的，下游核算保持 `none` 不静默归零
   （`art1254_unspecified_loss_preserved_none`、`art1254_unspecified_manager_share_preserved_none`）。

3. **具体算例**（第 1254 条）：以被侵权人总损失 100,000 元（10,000,000 分）、20 户可能加害建筑物使用人中
   2 户能够证明自己不是侵权人（余 18 户须补偿）为例：
   - 查明具体侵权人时：侵权人承担 100,000 元，18 户可能加害使用人补偿 0 元；未能查明具体侵权人且物业已尽
     安全保障义务时：物业承担 0 元，18 户补偿 100,000 元（每户 555,555 分加余数 10 分，精确守恒），
     事后查明侵权人时 18 户有权向侵权人追偿 100,000 元（`art1254_identified_vs_unidentified_concrete`）。
   - 物业未采取必要安全保障措施且核定承担 30%（30,000 元即 3,000,000 分）责任时：18 户仅就剩余 70,000 元
     （7,000,000 分）给予补偿，两项合计仍精确等于 100,000 元；若全部 20 户均能证明自己不是侵权人，则使用人
     补偿 0 元、未获填补部分为 70,000 元；未核定总损失或管理人份额（`none`）时均保持 `none`
     （`art1254_manager_safety_and_none_concrete`）。

建模边界：本模块不建模“可能加害的建筑物使用人”的物理范围划定与“能够证明自己不是侵权人”的个案证明标准，
不建模物业服务企业等建筑物管理人“必要的安全保障措施”的具体行业标准及责任比例裁量，亦不建模公安等机关
“依法及时调查”的行政程序期限与建筑物搁置物、悬挂物脱落坠落（第 1253 条）的竞合适用——上述裁量事实由审理者认定。
与既有 `LiabilityBoundaries.lean`（第 1176、1198、1217 条）、`MultipleTortfeasors.lean`（第 1168、1170–1172 条）
及 `TrafficCompensationOrder.lean`（第 1213、1217 条）条文不重叠、分工互补；与同批 `AnimalLiabilityLadder`
（第 1245–1247 条饲养动物致害三层归责）分工互补。
-/

namespace CnLaw.Semantics.HighAltitudeThrowingLayers

/-! ## 一、第 1254 条三层责任结构与使用人免责判定 -/

/-- 第 1254 条：高空抛物与坠物致害的三层法定责任类型。 -/
inductive LiabilityLayer where
  | directTortfeasor
  | possibleUsersCompensation
  | propertyManagerSafetyDuty
  deriving Repr, DecidableEq

/-- 三层责任类型对应的法定层级序号（1 至 3）。 -/
def layerNumber (l : LiabilityLayer) : Nat :=
  match l with
  | .directTortfeasor => 1
  | .possibleUsersCompensation => 2
  | .propertyManagerSafetyDuty => 3

/-- 第 1254 条三层责任的完整列表。 -/
def allLiabilityLayers : List LiabilityLayer :=
  [.directTortfeasor, .possibleUsersCompensation, .propertyManagerSafetyDuty]

/-- 第 1254 条：三层责任类型总数为 3，层级编号覆盖 1 至 3 且彼此互斥。 -/
theorem art1254_three_layers_conserved :
    allLiabilityLayers.length = 3 ∧
    allLiabilityLayers.map layerNumber = [1, 2, 3] := by
  decide

/-- 第 1254 条第 1 款：单个建筑物使用人的免责举证记录。 -/
structure BuildingUserRecord where
  unitId : Nat
  isPossibleTortfeasor : Bool
  provedNonInvolvement : Bool
  deriving Repr, DecidableEq

/-- 第 1254 条第 1 款：“经调查难以确定具体侵权人的，除能够证明自己不是侵权人的外，由可能加害的建筑物使用人给予补偿。”
判断单个使用人是否须纳入补偿主体范围。 -/
def mustCompensateUser (u : BuildingUserRecord) : Bool :=
  u.isPossibleTortfeasor && !u.provedNonInvolvement

/-- 第 1254 条第 1 款：能够证明自己不是侵权人的建筑物使用人，免予承担补偿责任。 -/
theorem art1254_user_proved_non_involvement_exempt (u : BuildingUserRecord)
    (h : u.provedNonInvolvement = true) :
    mustCompensateUser u = false := by
  simp [mustCompensateUser, h]

/-! ## 二、高空抛物与坠物案件输入、三层分担与金额守恒（第 1254 条） -/

/-- 第 1254 条：高空抛物与坠物案件核算输入（金额单位：分，`none` 表示尚未核定具体数额）。 -/
structure HighAltitudeCase where
  totalLossFen : Option Nat
  tortfeasorIdentified : Bool
  propertyManagerFailedSafetyDuty : Bool
  managerSafetyShareFen : Option Nat
  possibleUsersCount : Nat
  provedNonInvolvedCount : Nat
  laterIdentifiedAfterComp : Bool
  deriving Repr, DecidableEq

/-- 第 1254 条第 1 款：不能证明自己不是侵权人、须参与补偿的可能加害建筑物使用人户数。 -/
def liableUserCount (c : HighAltitudeCase) : Nat :=
  c.possibleUsersCount - c.provedNonInvolvedCount

/-- 第 1254 条第 1 款使用人户数守恒：已证明免责户数不超过可能加害总户数时，
须补偿户数与已证明免责户数之和恒等于可能加害总户数。 -/
theorem art1254_user_count_partition_conserved (c : HighAltitudeCase)
    (h : c.provedNonInvolvedCount ≤ c.possibleUsersCount) :
    liableUserCount c + c.provedNonInvolvedCount = c.possibleUsersCount := by
  simp [liableUserCount]
  omega

/-- 第一层（第 1254 条第 1 款）：具体侵权人的直接侵权赔偿数额（单位：分）。
已查明具体侵权人时承担全部损失；经调查难以确定具体侵权人时直接赔偿额为 0。 -/
def directTortfeasorShareFen (c : HighAltitudeCase) : Option Nat :=
  match c.totalLossFen with
  | none => none
  | some loss =>
    if c.tortfeasorIdentified then some loss else some 0

/-- 第三层（第 1254 条第 2 款）：物业服务企业等建筑物管理人未履行安全保障义务的侵权责任份额（单位：分）。
已采取必要安全保障措施的为 0；未采取必要安全保障措施但尚未核定份额的保持 `none`，核定时以总损失为限。 -/
def managerEffectiveShareFen (c : HighAltitudeCase) : Option Nat :=
  match c.totalLossFen with
  | none => none
  | some loss =>
    if c.propertyManagerFailedSafetyDuty then
      match c.managerSafetyShareFen with
      | none => none
      | some m => some (min m loss)
    else
      some 0

/-- 第二层（第 1254 条第 1 款）：可能加害的建筑物使用人补偿总额（单位：分）。
已确定具体侵权人时补偿额为 0；难以确定具体侵权人且存在须补偿使用人时，就扣除管理人责任份额后的剩余损失给予补偿。 -/
def possibleUsersTotalCompFen (c : HighAltitudeCase) : Option Nat :=
  match c.totalLossFen with
  | none => none
  | some loss =>
    if c.tortfeasorIdentified then
      some 0
    else
      match managerEffectiveShareFen c with
      | none => none
      | some mgr =>
        if liableUserCount c = 0 then some 0 else some (loss - mgr)

/-- 未获填补损失数额（单位：分）：仅在难以确定具体侵权人且全部可能加害使用人均证明免责时，
扣除管理人责任份额后可能留存未获填补部分。 -/
def uncoveredLossFen (c : HighAltitudeCase) : Option Nat :=
  match c.totalLossFen with
  | none => none
  | some loss =>
    if c.tortfeasorIdentified then
      some 0
    else
      match managerEffectiveShareFen c with
      | none => none
      | some mgr =>
        if liableUserCount c = 0 then some (loss - mgr) else some 0

/-- 第 1254 条第 1 款：经调查已确定具体侵权人的，由侵权人依法承担全部侵权责任，
可能加害的建筑物使用人不承担补偿责任。 -/
theorem art1254_identified_tortfeasor_bears_full_loss (c : HighAltitudeCase) (loss : Nat)
    (hId : c.tortfeasorIdentified = true) (hLoss : c.totalLossFen = some loss) :
    directTortfeasorShareFen c = some loss ∧ possibleUsersTotalCompFen c = some 0 := by
  simp [directTortfeasorShareFen, possibleUsersTotalCompFen, hId, hLoss]

/-- 第 1254 条第 1 款：经调查难以确定具体侵权人的，直接侵权人层可执行赔偿额为 0。 -/
theorem art1254_unidentified_no_direct_collection (c : HighAltitudeCase) (loss : Nat)
    (hUnid : c.tortfeasorIdentified = false) (hLoss : c.totalLossFen = some loss) :
    directTortfeasorShareFen c = some 0 := by
  simp [directTortfeasorShareFen, hUnid, hLoss]

/-- 第 1254 条第 2 款：物业服务企业等建筑物管理人已采取必要安全保障措施的，
不承担未履行安全保障义务的侵权责任。 -/
theorem art1254_manager_fulfilled_duty_no_liability (c : HighAltitudeCase) (loss : Nat)
    (hOk : c.propertyManagerFailedSafetyDuty = false) (hLoss : c.totalLossFen = some loss) :
    managerEffectiveShareFen c = some 0 := by
  simp [managerEffectiveShareFen, hOk, hLoss]

/-- 第 1254 条第 2 款：建筑物管理人未采取必要安全保障措施且责任份额已核定的，
其承担的责任数额以被侵权人总损失为限。 -/
theorem art1254_manager_failed_duty_bounded_by_loss (c : HighAltitudeCase) (loss m : Nat)
    (hFail : c.propertyManagerFailedSafetyDuty = true)
    (hLoss : c.totalLossFen = some loss)
    (hShare : c.managerSafetyShareFen = some m) :
    managerEffectiveShareFen c = some (min m loss) ∧ min m loss ≤ loss := by
  refine ⟨?_, Nat.min_le_right m loss⟩
  simp [managerEffectiveShareFen, hFail, hLoss, hShare]

/-- 第 1254 条全称金额守恒定理（精确到分）：经调查难以确定具体侵权人，且总损失与管理人责任份额均已核定时，
管理人安全保障义务责任份额、可能加害建筑物使用人补偿总额与未获填补损失之和恒等于被侵权人总损失。 -/
theorem art1254_unidentified_fen_conserved (c : HighAltitudeCase) (loss mgr usersComp uncov : Nat)
    (hUnid : c.tortfeasorIdentified = false)
    (hLoss : c.totalLossFen = some loss)
    (hMgr : managerEffectiveShareFen c = some mgr)
    (hUsers : possibleUsersTotalCompFen c = some usersComp)
    (hUncov : uncoveredLossFen c = some uncov) :
    mgr + usersComp + uncov = loss := by
  have hMgrLe : mgr ≤ loss := by
    simp only [managerEffectiveShareFen, hLoss] at hMgr
    cases hFail : c.propertyManagerFailedSafetyDuty <;> simp [hFail] at hMgr
    · omega
    · cases hShare : c.managerSafetyShareFen with
      | none => simp [hShare] at hMgr
      | some m =>
        simp [hShare] at hMgr
        omega
  simp only [possibleUsersTotalCompFen, hLoss, hUnid, hMgr] at hUsers
  simp only [uncoveredLossFen, hLoss, hUnid, hMgr] at hUncov
  by_cases hZero : liableUserCount c = 0
  · simp [hZero] at hUsers hUncov
    omega
  · simp [hZero] at hUsers hUncov
    omega

/-- 第 1254 条第 1 款与第 2 款兜底填补定理：难以确定具体侵权人且存在至少一名须补偿使用人时，
未获填补损失恒为 0，管理人责任份额与可能加害使用人补偿总额恰好填补全部损失。 -/
theorem art1254_unidentified_with_liable_users_zero_uncovered (c : HighAltitudeCase) (loss mgr : Nat)
    (hUnid : c.tortfeasorIdentified = false)
    (hPos : 0 < liableUserCount c)
    (hLoss : c.totalLossFen = some loss)
    (hMgr : managerEffectiveShareFen c = some mgr) :
    possibleUsersTotalCompFen c = some (loss - mgr) ∧
    uncoveredLossFen c = some 0 ∧
    mgr + (loss - mgr) = loss := by
  have hNe : liableUserCount c ≠ 0 := by omega
  have hMgrLe : mgr ≤ loss := by
    simp only [managerEffectiveShareFen, hLoss] at hMgr
    cases hFail : c.propertyManagerFailedSafetyDuty <;> simp [hFail] at hMgr
    · omega
    · cases hShare : c.managerSafetyShareFen with
      | none => simp [hShare] at hMgr
      | some m =>
        simp [hShare] at hMgr
        omega
  refine ⟨?_, ?_, by omega⟩
  · simp [possibleUsersTotalCompFen, hLoss, hUnid, hMgr, hNe]
  · simp [uncoveredLossFen, hLoss, hUnid, hMgr, hNe]

/-- 第 1254 条分户均摊守恒定理：补偿总额按 `n` 户（`n > 0`）均摊时，
各户整分摊派总额与余数分之和恒等于补偿总额且余数严格小于户数 `n`，精确到分零漏失。 -/
theorem art1254_per_user_division_conserved (totalComp n : Nat) (hPos : 0 < n) :
    n * (totalComp / n) + totalComp % n = totalComp ∧ totalComp % n < n := by
  exact ⟨Nat.div_add_mod totalComp n, Nat.mod_lt totalComp hPos⟩

/-! ## 三、补偿后追偿权与未核定数额分支（`Option Nat`） -/

/-- 第 1254 条第 1 款：“可能加害的建筑物使用人补偿后，有权向侵权人追偿。”
判定可能加害的建筑物使用人是否享有补偿后向事后查明的侵权人追偿的权利。 -/
def canUsersRecourse (c : HighAltitudeCase) : Bool :=
  (!c.tortfeasorIdentified) && decide (0 < liableUserCount c) && c.laterIdentifiedAfterComp

/-- 第 1254 条第 1 款：可能加害的建筑物使用人补偿后有权向侵权人追偿的数额（单位：分）。 -/
def recourseAmountFen (c : HighAltitudeCase) : Option Nat :=
  if canUsersRecourse c then
    possibleUsersTotalCompFen c
  else
    match c.totalLossFen with
    | none => none
    | some _ => some 0

/-- 第 1254 条第 1 款追偿权等额定理：难以确定具体侵权人、存在须补偿使用人且补偿后查明侵权人的，
可能加害的建筑物使用人享有追偿权，追偿数额与其实付补偿总额相等。 -/
theorem art1254_recourse_after_compensation_equals_paid (c : HighAltitudeCase) (comp : Nat)
    (hUnid : c.tortfeasorIdentified = false)
    (hPos : 0 < liableUserCount c)
    (hLater : c.laterIdentifiedAfterComp = true)
    (hComp : possibleUsersTotalCompFen c = some comp) :
    canUsersRecourse c = true ∧ recourseAmountFen c = some comp := by
  have hRec : canUsersRecourse c = true := by
    simp [canUsersRecourse, hUnid, hPos, hLater]
  refine ⟨hRec, ?_⟩
  simp [recourseAmountFen, hRec, hComp]

/-- 第 1254 条第 1 款：经调查起初即已确定具体侵权人的，可能加害使用人未承担补偿，不产生补偿后追偿权。 -/
theorem art1254_no_recourse_when_initially_identified (c : HighAltitudeCase)
    (hId : c.tortfeasorIdentified = true) :
    canUsersRecourse c = false := by
  simp [canUsersRecourse, hId]

/-- 未核定总损失分支定理：总损失未核定（`none`）时，三层责任数额及未获填补损失均保持 `none`，不静默归零。 -/
theorem art1254_unspecified_loss_preserved_none (c : HighAltitudeCase)
    (h : c.totalLossFen = none) :
    directTortfeasorShareFen c = none ∧
    managerEffectiveShareFen c = none ∧
    possibleUsersTotalCompFen c = none ∧
    uncoveredLossFen c = none := by
  simp [directTortfeasorShareFen, managerEffectiveShareFen, possibleUsersTotalCompFen,
    uncoveredLossFen, h]

/-- 未核定管理人责任份额分支定理：建筑物管理人未采取必要安全保障措施但责任份额尚未核定（`none`）时，
管理人责任份额保持 `none`；且在具体侵权人难以确定时，使用人补偿总额亦保持 `none`，不静默归零。 -/
theorem art1254_unspecified_manager_share_preserved_none (c : HighAltitudeCase)
    (hFail : c.propertyManagerFailedSafetyDuty = true)
    (hShare : c.managerSafetyShareFen = none)
    (hUnid : c.tortfeasorIdentified = false) :
    managerEffectiveShareFen c = none ∧ possibleUsersTotalCompFen c = none := by
  cases hLoss : c.totalLossFen with
  | none =>
    simp [managerEffectiveShareFen, possibleUsersTotalCompFen, hLoss]
  | some loss =>
    simp [managerEffectiveShareFen, possibleUsersTotalCompFen, hLoss, hFail, hShare, hUnid]

/-! ## 四、具体算例核验（第 1254 条） -/

/-- 第 1254 条具体算例（一）：总损失 100,000 元（10,000,000 分），20 户可能加害使用人中有 2 户
能够证明自己不是侵权人（余 18 户须补偿），物业已尽安全保障义务：
- 查明具体侵权人时：侵权人承担 10,000,000 分，18 户补偿 0 分；
- 难以确定具体侵权人时：物业承担 0 分，18 户补偿 10,000,000 分（每户 555,555 分加余数 10 分），
  且事后查明侵权人时追偿数额为 10,000,000 分。 -/
theorem art1254_identified_vs_unidentified_concrete :
    directTortfeasorShareFen
      { totalLossFen := some 10000000
      , tortfeasorIdentified := true
      , propertyManagerFailedSafetyDuty := false
      , managerSafetyShareFen := none
      , possibleUsersCount := 20
      , provedNonInvolvedCount := 2
      , laterIdentifiedAfterComp := false
      } = some 10000000 ∧
    possibleUsersTotalCompFen
      { totalLossFen := some 10000000
      , tortfeasorIdentified := true
      , propertyManagerFailedSafetyDuty := false
      , managerSafetyShareFen := none
      , possibleUsersCount := 20
      , provedNonInvolvedCount := 2
      , laterIdentifiedAfterComp := false
      } = some 0 ∧
    possibleUsersTotalCompFen
      { totalLossFen := some 10000000
      , tortfeasorIdentified := false
      , propertyManagerFailedSafetyDuty := false
      , managerSafetyShareFen := none
      , possibleUsersCount := 20
      , provedNonInvolvedCount := 2
      , laterIdentifiedAfterComp := true
      } = some 10000000 ∧
    18 * (10000000 / 18) + 10000000 % 18 = 10000000 ∧
    recourseAmountFen
      { totalLossFen := some 10000000
      , tortfeasorIdentified := false
      , propertyManagerFailedSafetyDuty := false
      , managerSafetyShareFen := none
      , possibleUsersCount := 20
      , provedNonInvolvedCount := 2
      , laterIdentifiedAfterComp := true
      } = some 10000000 := by
  decide

/-- 第 1254 条具体算例（二）：总损失 100,000 元（10,000,000 分），难以确定具体侵权人，
物业未采取必要安全保障措施且核定承担 30,000 元（3,000,000 分）责任：
- 18 户不能证明免责时：物业承担 3,000,000 分、18 户补偿 7,000,000 分、未获填补 0 分；
- 全部 20 户均能证明不是侵权人时：物业承担 3,000,000 分、使用人补偿 0 分、未获填补 7,000,000 分；
- 总损失未核定（`none`）或物业未履职但责任份额未核定（`none`）时，保持 `none` 不静默归零。 -/
theorem art1254_manager_safety_and_none_concrete :
    managerEffectiveShareFen
      { totalLossFen := some 10000000
      , tortfeasorIdentified := false
      , propertyManagerFailedSafetyDuty := true
      , managerSafetyShareFen := some 3000000
      , possibleUsersCount := 20
      , provedNonInvolvedCount := 2
      , laterIdentifiedAfterComp := false
      } = some 3000000 ∧
    possibleUsersTotalCompFen
      { totalLossFen := some 10000000
      , tortfeasorIdentified := false
      , propertyManagerFailedSafetyDuty := true
      , managerSafetyShareFen := some 3000000
      , possibleUsersCount := 20
      , provedNonInvolvedCount := 2
      , laterIdentifiedAfterComp := false
      } = some 7000000 ∧
    uncoveredLossFen
      { totalLossFen := some 10000000
      , tortfeasorIdentified := false
      , propertyManagerFailedSafetyDuty := true
      , managerSafetyShareFen := some 3000000
      , possibleUsersCount := 20
      , provedNonInvolvedCount := 20
      , laterIdentifiedAfterComp := false
      } = some 7000000 ∧
    possibleUsersTotalCompFen
      { totalLossFen := none
      , tortfeasorIdentified := false
      , propertyManagerFailedSafetyDuty := true
      , managerSafetyShareFen := some 3000000
      , possibleUsersCount := 20
      , provedNonInvolvedCount := 2
      , laterIdentifiedAfterComp := false
      } = none ∧
    possibleUsersTotalCompFen
      { totalLossFen := some 10000000
      , tortfeasorIdentified := false
      , propertyManagerFailedSafetyDuty := true
      , managerSafetyShareFen := none
      , possibleUsersCount := 20
      , provedNonInvolvedCount := 2
      , laterIdentifiedAfterComp := false
      } = none := by
  decide

/-- Main.lean 演示输出入口：展示第 1254 条三层责任分担、补偿后追偿与 100,000 元损失核算算例。 -/
def demoOutput : IO Unit := do
  let identified : HighAltitudeCase :=
    { totalLossFen := some 10000000
    , tortfeasorIdentified := true
    , propertyManagerFailedSafetyDuty := false
    , managerSafetyShareFen := none
    , possibleUsersCount := 20
    , provedNonInvolvedCount := 2
    , laterIdentifiedAfterComp := false
    }
  let unidentifiedMgrFail : HighAltitudeCase :=
    { identified with
      tortfeasorIdentified := false
      propertyManagerFailedSafetyDuty := true
      managerSafetyShareFen := some 3000000
      laterIdentifiedAfterComp := true
    }
  IO.println ""
  IO.println "《民法典》第1254条高空抛物与坠物三层责任分担"
  IO.println s!"    - 已查明侵权人(损失100000元): 直接侵权人(分)={repr (directTortfeasorShareFen identified)} / 可能加害使用人补偿(分)={repr (possibleUsersTotalCompFen identified)}"
  IO.println s!"    - 未查明侵权人+物业未履职(30%): 物业(分)={repr (managerEffectiveShareFen unidentifiedMgrFail)} / 18户补偿(分)={repr (possibleUsersTotalCompFen unidentifiedMgrFail)} / 事后追偿(分)={repr (recourseAmountFen unidentifiedMgrFail)}"

end CnLaw.Semantics.HighAltitudeThrowingLayers
