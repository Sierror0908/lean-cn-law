import Init

/-!
# CnLaw.Semantics.EmployerLiabilityMatrix — 《民法典》第 1191、1192、1193 条用人单位、劳务与承揽侵权责任语义建模与守恒证明

版本与口径：本模块依据《民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）侵权责任编
第一千一百九十一条、第一千一百九十二条、第一千一百九十三条（语料 `corpus/civil_code_tort.md` 第 87–95 行），
对用人单位责任及追偿、劳务派遣责任分担、个人劳务致害追偿与自身受损按过错分担、第三人致提供劳务一方损害的
补偿与追偿，以及承揽关系中定作人原则不担责与三类过错例外进行 Lean 4 正面核验。语料汉字条号在本模块注释中以
阿拉伯数字第 1191、1192、1193 条简称指代。

计量口径：统一以分（fen）为货币计量单位（1 元 = 100 分）；用人单位实际已赔付数额 `paidAmountFen` 与接受劳务
一方实际补偿数额 `compensationPaidFen` 均以 `Option Nat` 承载（`none` 表示尚未实际赔付或补偿，不静默归零）。

1. **用人单位责任与故意、重大过失追偿**（第 1191 条第 1 款）：“用人单位的工作人员因执行工作任务造成他人损害的，
   由用人单位承担侵权责任。用人单位承担侵权责任后，可以向有故意或者重大过失的工作人员追偿。”经证明非劳务派遣
   情形下，用人单位追偿权以执行工作任务致害、用人单位已承担侵权责任且工作人员具有故意或者重大过失为要件
   （`art1191_employer_liable_iff`、`art1191_employer_recovery_iff`），工作人员仅有一般过失或无过错时用人单位
   不得追偿（`art1191_slight_fault_bars_recovery`），尚未实际赔付（`none`）时追偿上限保持 `none`
   （`art1191_recovery_ceiling_none_preserved`）。

2. **劳务派遣责任分担**（第 1191 条第 2 款）：“劳务派遣期间，被派遣的工作人员因执行工作任务造成他人损害的，
   由接受劳务派遣的用工单位承担侵权责任；劳务派遣单位有过错的，承担相应的责任。”经证明由接受劳务派遣的用工单位
   对外担责，劳务派遣单位仅在自身有过错时承担相应责任，无过错时不承担责任
   （`art1191_dispatch_liability_allocation`、`art1191_dispatch_agency_no_fault_exempt`）。

3. **个人劳务致害追偿、自身受损守恒与第三人致害补偿追偿**（第 1192 条）：“个人之间形成劳务关系，提供劳务一方
   因劳务造成他人损害的，由接受劳务一方承担侵权责任。接受劳务一方承担侵权责任后，可以向有故意或者重大过失的
   提供劳务一方追偿。提供劳务一方因劳务受到损害的，根据双方各自的过错承担相应的责任。”“提供劳务期间，因第三人
   的行为造成提供劳务一方损害的，提供劳务一方有权请求第三人承担侵权责任，也有权请求接受劳务一方给予补偿。接受
   劳务一方补偿后，可以向第三人追偿。”经证明提供劳务一方自身受损按过错分担时，双方承担数额之和恒等于自身损害总额
   （`art1192_self_harm_split_conserved`），第三人致害情形下双轨请求权与补偿后追偿权一并获证
   （`art1192_third_party_dual_claim_and_recovery`、`art1192_third_party_recovery_none_preserved`）。

4. **承揽关系定作人原则免责与三类过错例外**（第 1193 条）：“承揽人在完成工作过程中造成第三人损害或者自己损害的，
   定作人不承担侵权责任。但是，定作人对定作、指示或者选任有过错的，应当承担相应的责任。”经证明定作人三类过错
   中已成立项数与未成立项数之和恒等于 3（`art1193_fault_partition_conserved`），三类过错均不存在时定作人不担责
   （`art1193_ordering_party_default_exempt`），任意一项成立即须承担相应责任
   （`art1193_ordering_party_liable_iff`、`art1193_each_fault_sufficient`）。

5. **具体算例**（第 1191–1193 条）：以 100,000 元（10,000,000 分）赔偿为例，工作人员一般过失时用人单位无追偿权
   且追偿上限为 `none`，重大过失或故意且已赔付时追偿权成立并保留 10,000,000 分上限；个人劳务自身受损 100,000 元
   按四六分担为 40,000 元与 60,000 元且之和守恒；承揽致害下定作人无过错不担责，仅存在选任过错即须承担相应责任
   （`art1191_1192_employer_and_service_concrete`、`art1193_contracting_fault_concrete`）。

建模边界：本模块不建模是否构成“执行工作任务”、一般过失与重大过失的事实区分、劳务派遣单位及定作人承担“相应的责任”
的具体比例裁量，亦不建模个人劳务中接受劳务一方给予补偿的具体数额裁量——上述裁量事实由审理者认定。与既有
`LiabilityBoundaries.lean`（第 1176、1198、1217 条）、`MultipleTortfeasors.lean`（第 1168、1170–1172 条）、
`PersonalInjuryDamages.lean` 与 `TrafficCompensationOrder.lean` 条文不重叠、分工互补。
-/

namespace CnLaw.Semantics.EmployerLiabilityMatrix

/-! ## 一、过错程度与四类关系基础定义（第 1191–1193 条） -/

/-- 行为人过错程度：无过错、一般过失、重大过失、故意。 -/
inductive FaultLevel where
  | none
  | slight
  | grossNegligence
  | intent
  deriving Repr, DecidableEq

/-- 第 1191 条第 1 款、第 1192 条第 1 款：判断是否具有“故意或者重大过失”。 -/
def isIntentOrGrossNegligence (f : FaultLevel) : Bool :=
  match f with
  | .grossNegligence | .intent => true
  | .none | .slight => false

/-! ## 二、用人单位责任与劳务派遣责任（第 1191 条） -/

/-- 第 1191 条：用人单位与劳务派遣致害案件输入。
`paidAmountFen` 为用人单位或用工单位已实际承担的赔偿数额（单位：分，`none` 表示尚未实际赔付）。 -/
structure EmployerTortCase where
  isLaborDispatch : Bool
  causedHarmInWorkTask : Bool
  employerHasPaid : Bool
  staffFault : FaultLevel
  dispatchAgencyAtFault : Bool
  totalDamageFen : Nat
  paidAmountFen : Option Nat
  deriving Repr, DecidableEq

/-- 第 1191 条第 1 款：“用人单位的工作人员因执行工作任务造成他人损害的，由用人单位承担侵权责任。”
非劳务派遣情形下，由用人单位承担侵权责任。 -/
def employerLiable (c : EmployerTortCase) : Bool :=
  !c.isLaborDispatch && c.causedHarmInWorkTask

/-- 第 1191 条第 1 款后句：“用人单位承担侵权责任后，可以向有故意或者重大过失的工作人员追偿。” -/
def employerCanRecoverFromStaff (c : EmployerTortCase) : Bool :=
  employerLiable c && c.employerHasPaid && isIntentOrGrossNegligence c.staffFault

/-- 第 1191 条第 1 款：用人单位追偿权成立且已核定实际赔付数额时，返回不超过应赔偿总额的追偿上限（单位：分）；
追偿权不成立或尚未实际赔付（`none`）时返回 `none`，不静默归零。 -/
def employerRecoveryCeilingFen (c : EmployerTortCase) : Option Nat :=
  if employerCanRecoverFromStaff c then
    match c.paidAmountFen with
    | some paid => some (min paid c.totalDamageFen)
    | none => none
  else
    none

/-- 第 1191 条第 2 款：“劳务派遣期间，被派遣的工作人员因执行工作任务造成他人损害的，由接受劳务派遣的用工单位承担侵权责任；” -/
def usingEntityLiable (c : EmployerTortCase) : Bool :=
  c.isLaborDispatch && c.causedHarmInWorkTask

/-- 第 1191 条第 2 款后句：“劳务派遣单位有过错的，承担相应的责任。” -/
def dispatchAgencyLiable (c : EmployerTortCase) : Bool :=
  usingEntityLiable c && c.dispatchAgencyAtFault

/-! ## 三、个人劳务关系致害、自身受损与第三人致害（第 1192 条） -/

/-- 第 1192 条：个人之间劳务关系侵权与补偿案件输入。
`selfHarmDamageFen` 为提供劳务一方自身损害总额（单位：分）；`providerShareFen` 为按过错分担时提供劳务一方自担额（单位：分）；
`compensationPaidFen` 为接受劳务一方实际支付的补偿数额（单位：分，`none` 表示尚未实际补偿）。 -/
structure PersonalServiceCase where
  causedThirdPartyHarm : Bool
  recipientHasPaid : Bool
  providerFault : FaultLevel
  providerSelfHarmed : Bool
  harmedByThirdParty : Bool
  recipientCompensated : Bool
  selfHarmDamageFen : Nat
  providerShareFen : Nat
  compensationPaidFen : Option Nat
  deriving Repr, DecidableEq

/-- 第 1192 条第 1 款前句：“个人之间形成劳务关系，提供劳务一方因劳务造成他人损害的，由接受劳务一方承担侵权责任。” -/
def serviceRecipientLiableForThirdParty (c : PersonalServiceCase) : Bool :=
  c.causedThirdPartyHarm

/-- 第 1192 条第 1 款中句：“接受劳务一方承担侵权责任后，可以向有故意或者重大过失的提供劳务一方追偿。” -/
def recipientCanRecoverFromProvider (c : PersonalServiceCase) : Bool :=
  c.causedThirdPartyHarm && c.recipientHasPaid && isIntentOrGrossNegligence c.providerFault

/-- 第 1192 条第 1 款末句：“提供劳务一方因劳务受到损害的，根据双方各自的过错承担相应的责任。”
提供劳务一方自担额（上限为自身损害总额，单位：分）。 -/
def providerSelfBurdenFen (c : PersonalServiceCase) : Nat :=
  if c.providerSelfHarmed then min c.providerShareFen c.selfHarmDamageFen else 0

/-- 第 1192 条第 1 款末句：接受劳务一方按过错承担的数额（单位：分）。 -/
def recipientSelfBurdenFen (c : PersonalServiceCase) : Nat :=
  if c.providerSelfHarmed then c.selfHarmDamageFen - providerSelfBurdenFen c else 0

/-- 第 1192 条第 2 款：“提供劳务期间，因第三人的行为造成提供劳务一方损害的，提供劳务一方有权请求第三人承担侵权责任，” -/
def providerCanClaimThirdParty (c : PersonalServiceCase) : Bool :=
  c.harmedByThirdParty

/-- 第 1192 条第 2 款：“也有权请求接受劳务一方给予补偿。” -/
def providerCanClaimCompensation (c : PersonalServiceCase) : Bool :=
  c.harmedByThirdParty

/-- 第 1192 条第 2 款后句：“接受劳务一方补偿后，可以向第三人追偿。” -/
def recipientCanRecoverFromThirdParty (c : PersonalServiceCase) : Bool :=
  c.harmedByThirdParty && c.recipientCompensated

/-- 第 1192 条第 2 款：接受劳务一方补偿后向第三人追偿的数额上限（单位：分）；未实际补偿（`none`）或追偿权不成立时返回 `none`。 -/
def thirdPartyRecoveryCeilingFen (c : PersonalServiceCase) : Option Nat :=
  if recipientCanRecoverFromThirdParty c then c.compensationPaidFen else none

/-! ## 四、承揽关系定作人原则不担责与三类过错例外（第 1193 条） -/

/-- 第 1193 条：定作人在“定作、指示或者选任”三项上的过错状态。 -/
structure ContractingFaultProfile where
  orderingFault : Bool
  instructionFault : Bool
  selectionFault : Bool
  deriving Repr, DecidableEq

/-- 第 1193 条：承揽关系侵权案件输入。 -/
structure ContractingTortCase where
  harmDuringWork : Bool
  orderingPartyFault : ContractingFaultProfile
  deriving Repr, DecidableEq

/-- 辅助计数：将单个过错状态转为 1 或 0。 -/
def boolToNat (b : Bool) : Nat :=
  if b then 1 else 0

/-- 第 1193 条：定作人三类过错中已成立项数（0 至 3）。 -/
def establishedOrderingFaultCount (p : ContractingFaultProfile) : Nat :=
  boolToNat p.orderingFault + boolToNat p.instructionFault + boolToNat p.selectionFault

/-- 第 1193 条：定作人三类过错中未成立项数（0 至 3）。 -/
def unestablishedOrderingFaultCount (p : ContractingFaultProfile) : Nat :=
  boolToNat (!p.orderingFault) + boolToNat (!p.instructionFault) + boolToNat (!p.selectionFault)

/-- 第 1193 条：“但是，定作人对定作、指示或者选任有过错的，应当承担相应的责任。” -/
def hasOrderingPartyFault (p : ContractingFaultProfile) : Bool :=
  p.orderingFault || p.instructionFault || p.selectionFault

/-- 第 1193 条：“承揽人在完成工作过程中造成第三人损害或者自己损害的，定作人不承担侵权责任。”
判定定作人是否承担相应责任。 -/
def orderingPartyLiable (c : ContractingTortCase) : Bool :=
  c.harmDuringWork && hasOrderingPartyFault c.orderingPartyFault

/-! ## 五、第 1191 条定理证明 -/

/-- 第 1191 条第 1 款：非劳务派遣情形下，用人单位承担侵权责任当且仅当工作人员因执行工作任务造成他人损害。 -/
theorem art1191_employer_liable_iff (c : EmployerTortCase) (hNoDispatch : c.isLaborDispatch = false) :
    employerLiable c = true ↔ c.causedHarmInWorkTask = true := by
  simp [employerLiable, hNoDispatch]

/-- 第 1191 条第 1 款：用人单位向工作人员追偿，当且仅当非劳务派遣、执行工作任务致害、已承担侵权责任且工作人员有故意或重大过失。 -/
theorem art1191_employer_recovery_iff (c : EmployerTortCase) :
    employerCanRecoverFromStaff c = true ↔
      c.isLaborDispatch = false ∧
      c.causedHarmInWorkTask = true ∧
      c.employerHasPaid = true ∧
      isIntentOrGrossNegligence c.staffFault = true := by
  simp [employerCanRecoverFromStaff, employerLiable, Bool.and_assoc]

/-- 第 1191 条第 1 款：工作人员无过错或仅有一般过失时，用人单位不得向其追偿。 -/
theorem art1191_slight_fault_bars_recovery (c : EmployerTortCase)
    (hFault : c.staffFault = .none ∨ c.staffFault = .slight) :
    employerCanRecoverFromStaff c = false := by
  rcases hFault with h | h <;>
    simp [employerCanRecoverFromStaff, isIntentOrGrossNegligence, h]

/-- 第 1191 条第 1 款 `none` 分支：用人单位尚未核定实际赔付数额（`paidAmountFen = none`）或追偿权不成立时，
追偿上限保持 `none`，不静默归零。 -/
theorem art1191_recovery_ceiling_none_preserved (c : EmployerTortCase)
    (h : c.paidAmountFen = none ∨ employerCanRecoverFromStaff c = false) :
    employerRecoveryCeilingFen c = none := by
  rcases h with hNone | hBar
  · simp [employerRecoveryCeilingFen, hNone]
  · simp [employerRecoveryCeilingFen, hBar]

/-- 第 1191 条第 2 款：劳务派遣期间致害，由用工单位担责；劳务派遣单位承担相应责任当且仅当存在用工单位担责情形且派遣单位有过错。 -/
theorem art1191_dispatch_liability_allocation (c : EmployerTortCase) (hDisp : c.isLaborDispatch = true) :
    (usingEntityLiable c = true ↔ c.causedHarmInWorkTask = true) ∧
    (dispatchAgencyLiable c = true ↔ c.causedHarmInWorkTask = true ∧ c.dispatchAgencyAtFault = true) := by
  simp [usingEntityLiable, dispatchAgencyLiable, hDisp]

/-- 第 1191 条第 2 款：劳务派遣单位无过错的，不承担责任。 -/
theorem art1191_dispatch_agency_no_fault_exempt (c : EmployerTortCase)
    (hNoFault : c.dispatchAgencyAtFault = false) :
    dispatchAgencyLiable c = false := by
  simp [dispatchAgencyLiable, hNoFault]

/-! ## 六、第 1192 条定理与金额守恒证明 -/

/-- 第 1192 条第 1 款：提供劳务一方因劳务致害他人由接受劳务一方担责；承担责任后仅可向有故意或重大过失的提供劳务一方追偿。 -/
theorem art1192_recipient_liable_and_recovery_iff (c : PersonalServiceCase) :
    (serviceRecipientLiableForThirdParty c = true ↔ c.causedThirdPartyHarm = true) ∧
    (recipientCanRecoverFromProvider c = true ↔
      c.causedThirdPartyHarm = true ∧
      c.recipientHasPaid = true ∧
      isIntentOrGrossNegligence c.providerFault = true) := by
  simp [serviceRecipientLiableForThirdParty, recipientCanRecoverFromProvider, Bool.and_assoc]

/-- 第 1192 条第 1 款金额守恒定理：提供劳务一方因劳务受到损害的，双方按过错各自承担的数额之和恒等于自身损害总额。 -/
theorem art1192_self_harm_split_conserved (c : PersonalServiceCase) (hSelf : c.providerSelfHarmed = true) :
    providerSelfBurdenFen c + recipientSelfBurdenFen c = c.selfHarmDamageFen := by
  simp [providerSelfBurdenFen, recipientSelfBurdenFen, hSelf]
  omega

/-- 第 1192 条第 2 款：因第三人行为造成提供劳务一方损害的，提供劳务一方有权请求第三人担责亦有权请求接受劳务一方补偿；
接受劳务一方补偿后可向第三人追偿。 -/
theorem art1192_third_party_dual_claim_and_recovery (c : PersonalServiceCase)
    (hThird : c.harmedByThirdParty = true) :
    providerCanClaimThirdParty c = true ∧
    providerCanClaimCompensation c = true ∧
    (recipientCanRecoverFromThirdParty c = true ↔ c.recipientCompensated = true) := by
  simp [providerCanClaimThirdParty, providerCanClaimCompensation, recipientCanRecoverFromThirdParty, hThird]

/-- 第 1192 条第 2 款 `none` 分支：接受劳务一方尚未实际补偿（`compensationPaidFen = none`）或未满足追偿要件时，
对第三人追偿上限保持 `none`，不静默归零。 -/
theorem art1192_third_party_recovery_none_preserved (c : PersonalServiceCase)
    (h : c.compensationPaidFen = none ∨ recipientCanRecoverFromThirdParty c = false) :
    thirdPartyRecoveryCeilingFen c = none := by
  rcases h with hNone | hBar
  · simp [thirdPartyRecoveryCeilingFen, hNone]
  · simp [thirdPartyRecoveryCeilingFen, hBar]

/-! ## 七、第 1193 条定理与三类过错计数守恒证明 -/

/-- 第 1193 条：定作人对定作、指示、选任均无过错的，定作人不承担侵权责任。 -/
theorem art1193_ordering_party_default_exempt (harm : Bool) :
    orderingPartyLiable
      { harmDuringWork := harm
      , orderingPartyFault :=
          { orderingFault := false, instructionFault := false, selectionFault := false }
      } = false := by
  simp [orderingPartyLiable, hasOrderingPartyFault]

/-- 第 1193 条：定作人承担相应责任，当且仅当完成工作过程中致害且定作人对定作、指示或者选任至少一项有过错。 -/
theorem art1193_ordering_party_liable_iff (c : ContractingTortCase) :
    orderingPartyLiable c = true ↔
      c.harmDuringWork = true ∧
      (c.orderingPartyFault.orderingFault = true ∨
       c.orderingPartyFault.instructionFault = true ∨
       c.orderingPartyFault.selectionFault = true) := by
  obtain ⟨h, ⟨o, i, s⟩⟩ := c
  cases h <;> cases o <;> cases i <;> cases s <;> decide

/-- 第 1193 条计数守恒定理：定作人三类过错（定作、指示、选任）中已成立项数与未成立项数之和恒等于 3。 -/
theorem art1193_fault_partition_conserved (p : ContractingFaultProfile) :
    establishedOrderingFaultCount p + unestablishedOrderingFaultCount p = 3 := by
  obtain ⟨o, i, s⟩ := p
  cases o <;> cases i <;> cases s <;> rfl

/-- 第 1193 条：定作、指示、选任三类过错中任意一项成立，在完成工作过程中致害时定作人均须承担相应责任。 -/
theorem art1193_each_fault_sufficient :
    orderingPartyLiable
      { harmDuringWork := true
      , orderingPartyFault := { orderingFault := true, instructionFault := false, selectionFault := false }
      } = true ∧
    orderingPartyLiable
      { harmDuringWork := true
      , orderingPartyFault := { orderingFault := false, instructionFault := true, selectionFault := false }
      } = true ∧
    orderingPartyLiable
      { harmDuringWork := true
      , orderingPartyFault := { orderingFault := false, instructionFault := false, selectionFault := true }
      } = true := by
  decide

/-! ## 八、具体算例核验（第 1191–1193 条） -/

/-- 第 1191、1192 条具体算例：以 100,000 元（10,000,000 分）赔偿为例，核验用人单位对一般过失/重大过失工作人员追偿两侧、
未赔付 `none` 分支、劳务派遣单位有过错/无过错两侧，以及个人劳务自身受损 40,000 元与 60,000 元按过错分担守恒。 -/
theorem art1191_1192_employer_and_service_concrete :
    let empSlight : EmployerTortCase :=
      { isLaborDispatch := false
      , causedHarmInWorkTask := true
      , employerHasPaid := true
      , staffFault := .slight
      , dispatchAgencyAtFault := false
      , totalDamageFen := 10000000
      , paidAmountFen := some 10000000
      }
    let empGross := { empSlight with staffFault := .grossNegligence }
    let empGrossUnpaid := { empGross with paidAmountFen := none }
    let dispatchFault := { empSlight with isLaborDispatch := true, dispatchAgencyAtFault := true }
    let dispatchNoFault := { dispatchFault with dispatchAgencyAtFault := false }
    let svc : PersonalServiceCase :=
      { causedThirdPartyHarm := true
      , recipientHasPaid := true
      , providerFault := .intent
      , providerSelfHarmed := true
      , harmedByThirdParty := true
      , recipientCompensated := true
      , selfHarmDamageFen := 10000000
      , providerShareFen := 4000000
      , compensationPaidFen := some 6000000
      }
    let svcNoComp := { svc with compensationPaidFen := none }
    employerLiable empSlight = true ∧ employerCanRecoverFromStaff empSlight = false ∧
    employerRecoveryCeilingFen empSlight = none ∧
    employerCanRecoverFromStaff empGross = true ∧ employerRecoveryCeilingFen empGross = some 10000000 ∧
    employerRecoveryCeilingFen empGrossUnpaid = none ∧
    usingEntityLiable dispatchFault = true ∧ dispatchAgencyLiable dispatchFault = true ∧
    usingEntityLiable dispatchNoFault = true ∧ dispatchAgencyLiable dispatchNoFault = false ∧
    recipientCanRecoverFromProvider svc = true ∧
    providerSelfBurdenFen svc = 4000000 ∧ recipientSelfBurdenFen svc = 6000000 ∧
    thirdPartyRecoveryCeilingFen svc = some 6000000 ∧ thirdPartyRecoveryCeilingFen svcNoComp = none := by
  decide

/-- 第 1193 条具体算例：承揽致害下定作人无过错免责与仅存在选任过错担责两态对比，及三类过错计数守恒。 -/
theorem art1193_contracting_fault_concrete :
    let noFault : ContractingTortCase :=
      { harmDuringWork := true
      , orderingPartyFault := { orderingFault := false, instructionFault := false, selectionFault := false }
      }
    let selectionFault : ContractingTortCase :=
      { harmDuringWork := true
      , orderingPartyFault := { orderingFault := false, instructionFault := false, selectionFault := true }
      }
    let noHarm : ContractingTortCase :=
      { harmDuringWork := false
      , orderingPartyFault := { orderingFault := true, instructionFault := true, selectionFault := true }
      }
    orderingPartyLiable noFault = false ∧
    establishedOrderingFaultCount noFault.orderingPartyFault = 0 ∧
    orderingPartyLiable selectionFault = true ∧
    establishedOrderingFaultCount selectionFault.orderingPartyFault = 1 ∧
    orderingPartyLiable noHarm = false := by
  decide

/-! ## 九、命令行演示输出 -/

/-- 输出第 1191–1193 条用人单位、劳务与承揽侵权责任核验摘要。 -/
def demoOutput : IO Unit := do
  IO.println "=== 《民法典》第 1191–1193 条用人单位、劳务与承揽侵权责任核验 ==="
  IO.println "1. 第 1191 条第 1 款：工作人员一般过失不得追偿；故意或重大过失且已赔付 100,000 元可追偿。"
  IO.println "2. 第 1191 条第 2 款：劳务派遣由用工单位担责；派遣单位有过错承担相应责任，无过错免责。"
  IO.println "3. 第 1192 条：个人劳务致害接受方担责（故意/重大过失可追偿）；自身受损 100,000 元分担守恒（40,000 + 60,000）。"
  IO.println "4. 第 1193 条：承揽致害定作人原则不担责；定作、指示、选任任一有过错则承担相应责任。"

end CnLaw.Semantics.EmployerLiabilityMatrix
