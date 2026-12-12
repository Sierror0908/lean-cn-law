import Init.Omega

/-!
# 《民法典》离婚冷静期全 `Option Nat` 日期状态机核验（第 1077 条）

本模块基于仓库已收录的 `corpus/civil_code_family.md`（第 1077 条）及 `corpus/civil_code_general.md`（第 201 条第 1 款），
以全 `Option Nat` 绝对日期参数建模登记离婚的两段 30 日法定期间（第一段 30 日单方撤回权、第二段 30 日双方亲自申请发证及
未申请视为撤回），显式覆盖全 `none` 未申请兜底、第一段受理当日不计入及第 30 日/第 31 日单方撤回边界、第二段第 30 日/第 31 日
申请发证边界及有效撤回对后续领证申请的阻断效力。

与既有 `CnLaw/Semantics/DivorceRegistration.lean` 的分工：两者均建模《民法典》第 1077 条；既有模块采用自受理次日起算的
相对天数并纳入第 203 条法定节假日顺延（连同第 1076、1078 条登记协议与发证审查），本模块则以绝对日期的全 `Option Nat`
状态机独立覆盖受理日、撤回日、领证申请日均可缺失（`none`）以及逾期撤回与提前领证的完整分支。

## 整日算术口径与未建模范围声明
- 期限按自然整日偏移建模：设婚姻登记机关收到离婚登记申请之日为 `appDay`，第一段 30 日撤回期覆盖
  `[appDay + 1, appDay + 30]`（依《民法典》第 201 条第 1 款“按照年、月、日计算期间的，开始的当日不计入，
  自下一日开始计算”，受理当日不计入），第二段 30 日领证申请期覆盖 `[appDay + 31, appDay + 60]`，第 `appDay + 61` 日起届满。
- 期间最后一日遇法定节假日顺延（《民法典》第 203 条，已在 `DivorceRegistration.lean` 建模）、
  第 1076 条书面离婚协议实质审查及第 1078 条登记机关查明自愿离婚程序均属外部范围，不在本模块重复建模。
-/

namespace CnLaw.Semantics.DivorceCoolingOff

/-- 第 1077 条离婚冷静期全 `Option Nat` 日期输入。 -/
structure DivorceCoolingCase where
  applicationReceivedDay : Option Nat
  withdrawalDay : Option Nat
  jointCertApplyDay : Option Nat
  bothInPerson : Bool
  evalDay : Nat
  deriving Repr, DecidableEq

/-- 离婚冷静期状态判定结果。 -/
inductive CoolingOffOutcome where
  | noApplication
  | withdrawnDuringCooling
  | coolingPeriodPending
  | certApplicationEligible
  | certWindowOpenWaiting
  | deemedWithdrawnExpired
  deriving Repr, DecidableEq

/-- 《民法典》第 1077 条第 1 款单方撤回离婚登记申请效力判定（结合第 201 条第 1 款期间起算规则）。

> “第二百零一条 按照年、月、日计算期间的，开始的当日不计入，自下一日开始计算。”
> “第一千零七十七条 自婚姻登记机关收到离婚登记申请之日起三十日内，任何一方不愿意离婚的，
> 可以向婚姻登记机关撤回离婚登记申请。”

建模边界：依《民法典》第 201 条第 1 款，受理当日不计入；仅当 `withdrawalDay = some w` 且
`appDay < w ≤ appDay + 30` 时构成第 1 款有效单方撤回；超过 30 日后不再适用第 1 款单方撤回程序
（第二段期间内任一方不到场申请发证即自然触发第 2 款视为撤回）。
-/
def isValidUnilateralWithdrawal (appDay : Nat) (withdrawalDay : Option Nat) : Bool :=
  match withdrawalDay with
  | none => false
  | some w => decide (appDay < w ∧ w ≤ appDay + 30)

/-- 《民法典》第 1077 条第 2 款双方亲自申请发给离婚证效力判定。

> “前款规定期限届满后三十日内，双方应当亲自到婚姻登记机关申请发给离婚证；未申请的，视为撤回离婚登记申请。”

建模边界：须双方亲自到场（`bothInPerson = true`）且申请日落在 `[appDay + 31, appDay + 60]` 内。
-/
def isValidJointCertApplication (appDay : Nat) (jointCertApplyDay : Option Nat)
    (bothInPerson : Bool) : Bool :=
  if !bothInPerson then
    false
  else
    match jointCertApplyDay with
    | none => false
    | some c => decide (appDay + 30 < c ∧ c ≤ appDay + 60)

/-- 《民法典》第 1077 条离婚冷静期完整状态机判定。

> “第一千零七十七条 自婚姻登记机关收到离婚登记申请之日起三十日内，任何一方不愿意离婚的，
> 可以向婚姻登记机关撤回离婚登记申请。
> 前款规定期限届满后三十日内，双方应当亲自到婚姻登记机关申请发给离婚证；未申请的，视为撤回离婚登记申请。”

未建模范围：法定节假日顺延（见 `DivorceRegistration.lean`）及第 1078 条登记机关实质审查。
-/
def evaluateDivorceCoolingOff (c : DivorceCoolingCase) : CoolingOffOutcome :=
  match c.applicationReceivedDay with
  | none => .noApplication
  | some appDay =>
      if isValidUnilateralWithdrawal appDay c.withdrawalDay then
        .withdrawnDuringCooling
      else if c.evalDay ≤ appDay + 30 then
        .coolingPeriodPending
      else if isValidJointCertApplication appDay c.jointCertApplyDay c.bothInPerson then
        .certApplicationEligible
      else if c.evalDay ≤ appDay + 60 then
        .certWindowOpenWaiting
      else
        .deemedWithdrawnExpired

/-! ### 公开核验定理（10 条） -/

/-- 全 `none` 兜底：未收到离婚登记申请（`applicationReceivedDay = none`）恒返回 `.noApplication`。 -/
theorem art1077_all_none_no_application (w c : Option Nat) (both : Bool) (evalDay : Nat) :
    evaluateDivorceCoolingOff ⟨none, w, c, both, evalDay⟩ = .noApplication := rfl

/-- 第一段 30 日双向边界数字锚（第 100 日收到申请）：受理当日（第 100 日）撤回不成立，第 101 日至第 130 日撤回有效，第 131 日撤回不再构成第 1 款撤回。 -/
theorem art1077_phase1_30day_withdrawal_cliff_concrete :
    isValidUnilateralWithdrawal 100 (some 100) = false ∧
    isValidUnilateralWithdrawal 100 (some 101) = true ∧
    isValidUnilateralWithdrawal 100 (some 130) = true ∧
    isValidUnilateralWithdrawal 100 (some 131) = false ∧
    evaluateDivorceCoolingOff ⟨some 100, some 130, some 140, true, 140⟩ = .withdrawnDuringCooling ∧
    evaluateDivorceCoolingOff ⟨some 100, some 131, some 140, true, 140⟩ = .certApplicationEligible := by
  decide

/-- 第二段 30 日双向边界数字锚（第 100 日收到申请）：第 130 日过早、第 131–160 日可发证、第 161 日或未申请视为撤回。 -/
theorem art1077_phase2_30day_cert_cliff_concrete :
    evaluateDivorceCoolingOff ⟨some 100, none, some 130, true, 130⟩ = .coolingPeriodPending ∧
    evaluateDivorceCoolingOff ⟨some 100, none, some 131, true, 131⟩ = .certApplicationEligible ∧
    evaluateDivorceCoolingOff ⟨some 100, none, some 160, true, 160⟩ = .certApplicationEligible ∧
    evaluateDivorceCoolingOff ⟨some 100, none, some 161, true, 161⟩ = .deemedWithdrawnExpired ∧
    evaluateDivorceCoolingOff ⟨some 100, none, none, true, 160⟩ = .certWindowOpenWaiting ∧
    evaluateDivorceCoolingOff ⟨some 100, none, none, true, 161⟩ = .deemedWithdrawnExpired := by
  decide

/-- 全称定理：第一段 30 日内（`appDay < w ≤ appDay + 30`）发生有效单方撤回的，无论后续是否提出领证申请，恒终止于 `.withdrawnDuringCooling`。 -/
theorem art1077_valid_withdrawal_blocks_certificate (appDay w evalDay : Nat)
    (cDay : Option Nat) (both : Bool)
    (hw1 : appDay < w) (hw2 : w ≤ appDay + 30) :
    evaluateDivorceCoolingOff ⟨some appDay, some w, cDay, both, evalDay⟩ = .withdrawnDuringCooling := by
  simp [evaluateDivorceCoolingOff, isValidUnilateralWithdrawal, hw1, hw2]

/-- 全称定理：超过第 30 日（`w > appDay + 30`）的撤回记录不满足第 1077 条第 1 款撤回窗口。 -/
theorem art1077_late_withdrawal_ignored_under_para1 (appDay w : Nat) (h : appDay + 30 < w) :
    isValidUnilateralWithdrawal appDay (some w) = false := by
  simp [isValidUnilateralWithdrawal]
  omega

/-- 全称定理：未在冷静期内有效撤回且未提出领证申请（`jointCertApplyDay = none`）的，第 61 日起恒视为撤回。 -/
theorem art1077_no_joint_apply_after_60_deemed_withdrawn (appDay evalDay : Nat) (both : Bool)
    (he : appDay + 60 < evalDay) :
    evaluateDivorceCoolingOff ⟨some appDay, none, none, both, evalDay⟩ = .deemedWithdrawnExpired := by
  have h1 : ¬ evalDay ≤ appDay + 30 := by omega
  have h2 : ¬ evalDay ≤ appDay + 60 := by omega
  simp [evaluateDivorceCoolingOff, isValidUnilateralWithdrawal, isValidJointCertApplication, h1, h2]

/-- 全称定理：第二段期间非双方亲自到场（`bothInPerson = false`）恒不能有效申请发给离婚证。 -/
theorem art1077_single_party_cannot_apply_for_cert (appDay : Nat) (cDay : Option Nat) :
    isValidJointCertApplication appDay cDay false = false := rfl

/-- 全称定理：第一段冷静期内（`c ≤ appDay + 30`）提前申请发给离婚证恒不生效。 -/
theorem art1077_early_cert_apply_during_cooling_rejected (appDay c : Nat) (h : c ≤ appDay + 30) :
    isValidJointCertApplication appDay (some c) true = false := by
  simp [isValidJointCertApplication]
  omega

/-- 全称定理：超过第二段 30 日（`c > appDay + 60`）逾期申请发给离婚证恒不生效。 -/
theorem art1077_late_cert_apply_after_60_rejected (appDay c : Nat) (h : appDay + 60 < c) :
    isValidJointCertApplication appDay (some c) true = false := by
  simp [isValidJointCertApplication]
  omega

/-- 全称定理：第 1 款撤回窗口与第 2 款领证申请窗口严格互斥，不存在同一日同时满足两窗口的情形。 -/
theorem art1077_windows_strictly_disjoint (appDay d : Nat)
    (h : isValidUnilateralWithdrawal appDay (some d) = true) :
    isValidJointCertApplication appDay (some d) true = false := by
  simp [isValidUnilateralWithdrawal] at h
  simp [isValidJointCertApplication]
  omega

end CnLaw.Semantics.DivorceCoolingOff
