import Init

/-!
# 《民法典》不安抗辩权的中止履行、通知、恢复履行与解除转换核验（第 527–528 条）

本模块基于仓库已收录的 `corpus/civil_code_contracts.md`（第 527、528 条），对先履行一方行使不安抗辩权的完整状态机进行
Lean 4 正面核验：包括四类法定事由与确切证据要件、无确切证据中止履行的违约责任（第 527 条）、
中止履行后的及时通知义务、对方提供适当担保或恢复履行能力时的恢复履行义务，以及合理期限届满后仍未恢复履行能力且未提供适当担保时
视为以自己行为表明不履行主要债务并可解除合同、请求违约责任（第 528 条）。

解除合同后的通知生效时点与解除后果衔接《民法典》第 565、566 条（由 `Contracts/Termination.lean` 独立核验）。

## 建模口径与未建模范围声明
- 中止履行日（`suspendDay`）、合理期限天数（`reasonableGraceDays`）与评估日（`evalDay`）均采用 `Option Nat`，
  任一缺失时保守维持在宽限期内状态（`.suspendedWithinGracePeriod`），绝不静默归零提前触发解除权。
- 宽限期按自然整日偏移建模：`evalDay ≤ suspendDay + reasonableGraceDays` 仍在合理期限内，`suspendDay + reasonableGraceDays < evalDay` 为届满。
- “确切证据”证明标准、“经营状况严重恶化”等四类事由的事实审查、“及时通知”与“适当担保”的实质认定及“合理期限”具体长短均属外部事实裁量，不在本模块建模。

## 定理分层声明（反空洞锚定理 vs 接口与边界规格定理）
- **反空洞锚定理（模型定义若出错则必然编译失败）**：
  1. `art527_528_state_machine_concrete`（`decide` 具体数字锚 #1：完整覆盖无确切证据中止判违约、有效中止未通知待通知、提供适当担保须恢复履行、宽限期第 130 日仍在期内 vs 第 131 日届满视为表明不履行可解除，以及宽限期 `none` 不触发解除）；
  2. `art527_four_grounds_all_valid_with_evidence`（四类法定事由全枚举锚：有确切证据且已及时通知时，四类事由均进入有效中止状态而不构成违约）。
- **接口与边界规格定理**：
  `art527_no_evidence_suspension_is_breach`、`art527_no_ground_suspension_is_breach`、
  `art527_not_first_performer_not_applicable`、`art528_must_notify_after_valid_suspension`、
  `art528_appropriate_security_requires_resumption`、`art528_restored_capacity_prevents_termination`、
  `art528_missing_grace_or_dates_never_auto_terminates`、`art528_grace_expired_without_cure_allows_termination`。
-/

namespace CnLaw.Semantics.InsecurityDefense

/-- 《民法典》第 527 条第 1 款四类法定不安抗辩事由。 -/
inductive InsecurityGround where
  | severeBusinessDeterioration
  | assetTransferOrCapitalFlight
  | lossOfCommercialCredit
  | otherLossOfPerformanceCapacity
  deriving Repr, DecidableEq

/-- 《民法典》第 527–528 条不安抗辩权状态机输入参数（可选事由与日期期限采用 `Option`）。 -/
structure InsecurityInput where
  mustPerformFirst : Bool
  hasConclusiveEvidence : Bool
  ground : Option InsecurityGround
  suspended : Bool
  suspendDay : Option Nat
  timelyNotified : Bool
  appropriateSecurityProvided : Bool
  capacityRestoredWithinGrace : Bool
  reasonableGraceDays : Option Nat
  evalDay : Option Nat
  deriving Repr, DecidableEq

/-- 《民法典》第 527–528 条不安抗辩权状态机输出。 -/
inductive InsecurityOutcome where
  | notApplicableNotFirstPerformer
  | noSuspensionTaken
  | wrongfulSuspensionBreachLiability
  | suspendedAwaitingNotice
  | mustResumePerformance
  | suspendedWithinGracePeriod
  | deemedRepudiationCanTerminateAndClaimBreach
  deriving Repr, DecidableEq

/-- 《民法典》第 527、528 条：
- 第 527 条：“应当先履行债务的当事人，有确切证据证明对方有下列情形之一的，可以中止履行：（一）经营状况严重恶化；（二）转移财产、抽逃资金，以逃避债务；（三）丧失商业信誉；（四）有丧失或者可能丧失履行债务能力的其他情形。当事人没有确切证据中止履行的，应当承担违约责任。”
- 第 528 条：“当事人依据前条规定中止履行的，应当及时通知对方。对方提供适当担保的，应当恢复履行。中止履行后，对方在合理期限内未恢复履行能力且未提供适当担保的，视为以自己的行为表明不履行主要债务，中止履行的一方可以解除合同并可以请求对方承担违约责任。” -/
def evaluateInsecurityDefense (inp : InsecurityInput) : InsecurityOutcome :=
  if !inp.mustPerformFirst then .notApplicableNotFirstPerformer
  else if !inp.suspended then .noSuspensionTaken
  else if !inp.hasConclusiveEvidence || inp.ground.isNone then
    .wrongfulSuspensionBreachLiability
  else if !inp.timelyNotified then
    .suspendedAwaitingNotice
  else if inp.appropriateSecurityProvided || inp.capacityRestoredWithinGrace then
    .mustResumePerformance
  else
    match inp.suspendDay, inp.reasonableGraceDays, inp.evalDay with
    | some sd, some g, some ev =>
      if sd + g < ev then .deemedRepudiationCanTerminateAndClaimBreach
      else .suspendedWithinGracePeriod
    | _, _, _ => .suspendedWithinGracePeriod

/-- 反空洞锚定理（`decide` 数字锚 #1）：覆盖第 527、528 条状态机全核心分支及宽限期第 130/131 日边界。 -/
theorem art527_528_state_machine_concrete :
    evaluateInsecurityDefense
      ⟨true, false, some .severeBusinessDeterioration, true, some 100, true, false, false, some 30, some 110⟩ =
      .wrongfulSuspensionBreachLiability ∧
    evaluateInsecurityDefense
      ⟨true, true, some .assetTransferOrCapitalFlight, true, some 100, false, false, false, some 30, some 110⟩ =
      .suspendedAwaitingNotice ∧
    evaluateInsecurityDefense
      ⟨true, true, some .lossOfCommercialCredit, true, some 100, true, true, false, some 30, some 110⟩ =
      .mustResumePerformance ∧
    evaluateInsecurityDefense
      ⟨true, true, some .otherLossOfPerformanceCapacity, true, some 100, true, false, false, some 30, some 130⟩ =
      .suspendedWithinGracePeriod ∧
    evaluateInsecurityDefense
      ⟨true, true, some .otherLossOfPerformanceCapacity, true, some 100, true, false, false, some 30, some 131⟩ =
      .deemedRepudiationCanTerminateAndClaimBreach ∧
    evaluateInsecurityDefense
      ⟨true, true, some .severeBusinessDeterioration, true, some 100, true, false, false, none, some 200⟩ =
      .suspendedWithinGracePeriod := by
  decide

/-- 反空洞锚定理（四类法定事由全枚举锚）：有确切证据并及时通知时，四类事由均有效中止且不判违约。 -/
theorem art527_four_grounds_all_valid_with_evidence (g : InsecurityGround) :
    evaluateInsecurityDefense
      ⟨true, true, some g, true, some 100, true, false, false, some 30, some 120⟩ =
      .suspendedWithinGracePeriod := by
  cases g <;> decide

/-- 规格定理：第 527 条第 2 款无确切证据中止履行的，应当承担违约责任。 -/
theorem art527_no_evidence_suspension_is_breach
    (g : Option InsecurityGround) (sd gr ev : Option Nat) (n sec res : Bool) :
    evaluateInsecurityDefense ⟨true, false, g, true, sd, n, sec, res, gr, ev⟩ =
      .wrongfulSuspensionBreachLiability := by
  simp [evaluateInsecurityDefense]

/-- 规格定理：第 527 条无法定事由（`ground = none`）中止履行的，应当承担违约责任。 -/
theorem art527_no_ground_suspension_is_breach
    (evid n sec res : Bool) (sd gr ev : Option Nat) :
    evaluateInsecurityDefense ⟨true, evid, none, true, sd, n, sec, res, gr, ev⟩ =
      .wrongfulSuspensionBreachLiability := by
  simp [evaluateInsecurityDefense]

/-- 规格定理：第 527 条仅适用于应当先履行债务的一方。 -/
theorem art527_not_first_performer_not_applicable (inp : InsecurityInput)
    (h : inp.mustPerformFirst = false) :
    evaluateInsecurityDefense inp = .notApplicableNotFirstPerformer := by
  simp [evaluateInsecurityDefense, h]

/-- 规格定理：第 528 条有效中止履行后未及时通知的，处于待通知状态。 -/
theorem art528_must_notify_after_valid_suspension
    (g : InsecurityGround) (sd gr ev : Option Nat) (sec res : Bool) :
    evaluateInsecurityDefense ⟨true, true, some g, true, sd, false, sec, res, gr, ev⟩ =
      .suspendedAwaitingNotice := by
  simp [evaluateInsecurityDefense]

/-- 规格定理：第 528 条有效中止并通知后，对方提供适当担保的，应当恢复履行。 -/
theorem art528_appropriate_security_requires_resumption
    (g : InsecurityGround) (sd gr ev : Option Nat) (res : Bool) :
    evaluateInsecurityDefense ⟨true, true, some g, true, sd, true, true, res, gr, ev⟩ =
      .mustResumePerformance := by
  simp [evaluateInsecurityDefense]

/-- 规格定理：第 528 条对方在合理期限内恢复履行能力的，应当恢复履行而不得解除。 -/
theorem art528_restored_capacity_prevents_termination
    (g : InsecurityGround) (sd gr ev : Option Nat) (sec : Bool) :
    evaluateInsecurityDefense ⟨true, true, some g, true, sd, true, sec, true, gr, ev⟩ =
      .mustResumePerformance := by
  simp [evaluateInsecurityDefense]

/-- 规格定理：第 528 条宽限期或日期参数缺失（`none`）时绝不自动触发视为拒绝履行与解除权。 -/
theorem art528_missing_grace_or_dates_never_auto_terminates
    (g : InsecurityGround) (sd ev : Option Nat) :
    evaluateInsecurityDefense ⟨true, true, some g, true, sd, true, false, false, none, ev⟩ =
      .suspendedWithinGracePeriod := by
  cases sd <;> simp [evaluateInsecurityDefense]

/-- 规格定理：第 528 条合理期限届满且对方未恢复履行能力、未提供适当担保时，视为表明不履行主要债务并可解除合同。 -/
theorem art528_grace_expired_without_cure_allows_termination
    (g : InsecurityGround) (sd gr ev : Nat) (h : sd + gr < ev) :
    evaluateInsecurityDefense ⟨true, true, some g, true, some sd, true, false, false, some gr, some ev⟩ =
      .deemedRepudiationCanTerminateAndClaimBreach := by
  simp [evaluateInsecurityDefense, h]

end CnLaw.Semantics.InsecurityDefense
