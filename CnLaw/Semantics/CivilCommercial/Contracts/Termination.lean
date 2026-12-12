import Init

/-!
# 《民法典》合同解除权行使期限、通知解除与解除后果形式化核验（第 563–566 条）

本模块基于仓库已收录的 `corpus/civil_code_contracts.md`（第 563–566 条），对法定解除事由与不定期持续性合同随时解除、
解除权行使期限（法定/约定期限、一年除斥期间与催告后合理期限）、通知解除与附宽限期自动解除及诉讼/仲裁解除生效时点、
以及合同解除后的终止履行、违约责任与担保人责任延续进行 Lean 4 正面核验。

与既有 `CnLaw/Semantics/CivilTimeLimits.lean` 的关系：既有模块建模《民法典》总则编第 148、152、188、192、195(1)、199 条，
采用外部提供的公历序号跨度（含第 200–204 条节假日顺延调整），以 `start ≤ request ≤ deadline` 判定是否逾期；
本模块建模合同编第 564 条解除权行使期限，条文不重叠，在一年期间上采用 365 日平年整日算术近似（`knownDay ≤ e ≤ knownDay + 365`），
使具体数字锚可由 Lean 内核直接自包含判定，并在非闰年且无节假日顺延情形下与既有模块的闭区间边界口径保持一致。

## 整日算术口径与未建模范围声明
- 第 564 条第 2 款中的“一年”按 `365` 日（平年整日算术近似）建模，不替代具体个案的闰年或自然年日历届满日及第 203 条节假日顺延核算。
- 第 563 条“不可抗力致使不能实现合同目的”“迟延履行”“合理期限”、第 564 条“催告后合理期限”、第 565 条异议确认程序以及第 566 条恢复原状与损害赔偿的具体数额计算均属外部事实认定范围，不在本模块建模。

## 定理分层声明（反空洞锚定理 vs 接口与边界规格定理）
- **反空洞锚定理（模型定义若出错则必然编译失败）**：
  1. `art564_one_year_and_demand_cliff_concrete`（`decide` 具体数字锚 #1：第 100 日知道解除事由时第 465 日有效 vs 第 466 日消灭；第 200 日催告给 30 日合理期限时第 230 日有效 vs 第 231 日提前消灭；法定/约定期限优先及 `none` 未行使）；
  2. `art565_notice_cure_and_litigation_concrete`（`decide` 具体数字锚 #2：普通通知到达日解除、附宽限期通知未履行按届满日解除 vs 宽限期内履行阻断解除、直接起诉/仲裁经确认按副本送达日解除 vs 未确认返回 `none`）；
  3. `art564_demand_grace_shortens_one_year`（全称锚：经对方催告后合理期限早于一年期届满的，逾期行使即导致解除权消灭）。
- **接口与边界规格定理**：
  `art563_indefinite_contract_requires_advance_notice`、`art564_unexercised_none_always_unexercised`、
  `art564_statutory_or_agreed_deadline_exact_cliff`、`art564_after_one_year_always_extinguished`、
  `art565_cure_performance_prevents_auto_termination`、`art566_not_terminated_yields_none`、
  `art566_breach_and_guarantor_default_rules`。
-/

namespace CnLaw.Semantics.ContractTermination

/-- 《民法典》第 563 条：法定解除事由及不定期持续性合同随时解除类型。 -/
inductive StatutoryTerminationGround where
  | forceMajeureFrustration
  | anticipatoryRepudiation
  | delayedMainPerformanceAfterDemand
  | fundamentalBreach
  | otherStatutory
  | indefiniteContinuingContract
  deriving Repr, DecidableEq

/-- 《民法典》第 563 条：
“有下列情形之一的，当事人可以解除合同：（一）因不可抗力致使不能实现合同目的；（二）在履行期限届满前，当事人一方明确表示或者以自己的行为表明不履行主要债务；（三）当事人一方迟延履行主要债务，经催告后在合理期限内仍未履行；（四）当事人一方迟延履行债务或者有其他违约行为致使不能实现合同目的；（五）法律规定的其他情形。以持续履行的债务为内容的不定期合同，当事人可以随时解除合同，但是应当在合理期限之前通知对方。”
未建模范围：各法定情形的实体事实认定及何为“合理期限之前”。 -/
def hasTerminationRight (ground : StatutoryTerminationGround)
    (reasonableAdvanceNoticeGiven : Bool) : Bool :=
  match ground with
  | .indefiniteContinuingContract => reasonableAdvanceNoticeGiven
  | _ => true

/-- 《民法典》第 564 条：解除权行使期限输入参数（可选日期与期限均采用 `Option Nat`）。 -/
structure TerminationPeriodInput where
  knownDay : Option Nat
  statutoryOrAgreedDeadline : Option Nat
  demandDay : Option Nat
  reasonableGraceAfterDemand : Option Nat
  exerciseDay : Option Nat
  deriving Repr, DecidableEq

/-- 解除权行使期限评估结果。 -/
inductive TerminationRightStatus where
  | undeterminedNoStart
  | unexercised
  | extinguished
  | alive
  deriving Repr, DecidableEq

/-- 《民法典》第 564 条：
“法律规定或者当事人约定解除权行使期限，期限届满当事人不行使的，该权利消灭。法律没有规定或者当事人没有约定解除权行使期限，自解除权人知道或者应当知道解除事由之日起一年内不行使，或者经对方催告后在合理期限内不行使的，该权利消灭。”
整日算术口径：“一年”按平年整日算术近似 `365` 日计；若同时存在知道日与对方催告后合理期限，以先届满者为截止日。 -/
def evaluateTerminationRightPeriod (inp : TerminationPeriodInput) : TerminationRightStatus :=
  match inp.exerciseDay with
  | none => .unexercised
  | some e =>
    match inp.statutoryOrAgreedDeadline with
    | some dl =>
      if e ≤ dl then .alive else .extinguished
    | none =>
      match inp.knownDay with
      | none =>
        match inp.demandDay, inp.reasonableGraceAfterDemand with
        | some dm, some g =>
          if e < dm then .undeterminedNoStart
          else if e ≤ dm + g then .alive
          else .extinguished
        | _, _ => .undeterminedNoStart
      | some k =>
        if e < k then .undeterminedNoStart
        else
          let oneYearEnd := k + 365
          match inp.demandDay, inp.reasonableGraceAfterDemand with
          | some dm, some g =>
            let effEnd := min oneYearEnd (dm + g)
            if e ≤ effEnd then .alive else .extinguished
          | _, _ =>
            if e ≤ oneYearEnd then .alive else .extinguished

/-- 《民法典》第 565 条：通知解除与诉讼/仲裁解除输入参数（全部可选日期采用 `Option Nat`）。 -/
structure TerminationNoticeInput where
  noticeArrivalDay : Option Nat
  cureDeadlineInNotice : Option Nat
  performedWithinCure : Bool
  lawsuitOrArbCopyServedDay : Option Nat
  courtOrArbConfirmed : Bool
  deriving Repr, DecidableEq

/-- 《民法典》第 565 条：
“当事人一方依法主张解除合同的，应当通知对方。合同自通知到达对方时解除；通知载明债务人在一定期限内不履行债务则合同自动解除，债务人在该期限内未履行债务的，合同自通知载明的期限届满时解除。对方对解除合同有异议的，任何一方当事人均可以请求人民法院或者仲裁机构确认解除行为的效力。当事人一方未通知对方，直接以提起诉讼或者申请仲裁的方式依法主张解除合同，人民法院或者仲裁机构确认该主张的，合同自起诉状副本或者仲裁申请书副本送达对方时解除。”
返回合同解除生效日（`none` 表示尚未解除或未获确认）。 -/
def terminationEffectiveDay (inp : TerminationNoticeInput) : Option Nat :=
  match inp.noticeArrivalDay with
  | some arr =>
    match inp.cureDeadlineInNotice with
    | some dl => if inp.performedWithinCure then none else some dl
    | none => some arr
  | none =>
    if inp.courtOrArbConfirmed then inp.lawsuitOrArbCopyServedDay else none

/-- 《民法典》第 566 条：合同解除后的核心法律后果记录。 -/
structure TerminationConsequence where
  unperformedTerminated : Bool
  restitutionOrRemediesAvailable : Bool
  damagesAvailable : Bool
  breachLiabilityClaimable : Bool
  guarantorStillLiable : Bool
  deriving Repr, DecidableEq

/-- 《民法典》第 566 条：
“合同解除后，尚未履行的，终止履行；已经履行的，根据履行情况和合同性质，当事人可以请求恢复原状或者采取其他补救措施，并有权请求赔偿损失。合同因违约解除的，解除权人可以请求违约方承担违约责任，但是当事人另有约定的除外。主合同解除后，担保人对债务人应当承担的民事责任仍应当承担担保责任，但是担保合同另有约定的除外。” -/
def evaluateTerminationConsequences (terminated : Bool) (dueToBreach : Bool)
    (breachLiabilityExcludedByAgreement : Bool)
    (guarantorExcludedByGuaranteeContract : Bool) : Option TerminationConsequence :=
  if !terminated then none
  else
    some {
      unperformedTerminated := true
      restitutionOrRemediesAvailable := true
      damagesAvailable := true
      breachLiabilityClaimable := dueToBreach && !breachLiabilityExcludedByAgreement
      guarantorStillLiable := !guarantorExcludedByGuaranteeContract
    }

/-- 反空洞锚定理（`decide` 数字锚 #1）：第 564 条一年期间（第 465 日有效 vs 第 466 日消灭）、
催告后合理期限截断（第 230 日有效 vs 第 231 日消灭）、法定/约定期限优先及 `none` 未行使。 -/
theorem art564_one_year_and_demand_cliff_concrete :
    evaluateTerminationRightPeriod ⟨some 100, none, none, none, some 465⟩ = .alive ∧
    evaluateTerminationRightPeriod ⟨some 100, none, none, none, some 466⟩ = .extinguished ∧
    evaluateTerminationRightPeriod ⟨some 100, none, some 200, some 30, some 230⟩ = .alive ∧
    evaluateTerminationRightPeriod ⟨some 100, none, some 200, some 30, some 231⟩ = .extinguished ∧
    evaluateTerminationRightPeriod ⟨some 100, some 250, none, none, some 250⟩ = .alive ∧
    evaluateTerminationRightPeriod ⟨some 100, some 250, none, none, some 251⟩ = .extinguished ∧
    evaluateTerminationRightPeriod ⟨none, none, none, none, none⟩ = .unexercised := by
  decide

/-- 反空洞锚定理（`decide` 数字锚 #2）：第 565 条普通通知到达日解除、附期限自动解除（宽限期内履行 vs 未履行）
与直接起诉/仲裁经确认按副本送达日解除。 -/
theorem art565_notice_cure_and_litigation_concrete :
    terminationEffectiveDay ⟨some 120, none, false, none, false⟩ = some 120 ∧
    terminationEffectiveDay ⟨some 120, some 150, false, none, false⟩ = some 150 ∧
    terminationEffectiveDay ⟨some 120, some 150, true, none, false⟩ = none ∧
    terminationEffectiveDay ⟨none, none, false, some 180, true⟩ = some 180 ∧
    terminationEffectiveDay ⟨none, none, false, some 180, false⟩ = none ∧
    terminationEffectiveDay ⟨none, none, false, none, true⟩ = none := by
  decide

/-- 规格定理：第 563 条第 2 款不定期持续性合同解除以合理期限之前通知对方为条件。 -/
theorem art563_indefinite_contract_requires_advance_notice (notified : Bool) :
    hasTerminationRight .indefiniteContinuingContract notified = notified := by
  rfl

/-- 规格定理：第 564 条 `exerciseDay = none` 时恒返回 `.unexercised`。 -/
theorem art564_unexercised_none_always_unexercised
    (k dl dm g : Option Nat) :
    evaluateTerminationRightPeriod ⟨k, dl, dm, g, none⟩ = .unexercised := by
  rfl

/-- 规格定理：第 564 条第 1 款存在法定或约定期限时，届满当日有效、次日消灭。 -/
theorem art564_statutory_or_agreed_deadline_exact_cliff
    (k dm g : Option Nat) (dl e : Nat) :
    (e ≤ dl → evaluateTerminationRightPeriod ⟨k, some dl, dm, g, some e⟩ = .alive) ∧
    (dl < e → evaluateTerminationRightPeriod ⟨k, some dl, dm, g, some e⟩ = .extinguished) := by
  constructor
  · intro h
    simp [evaluateTerminationRightPeriod, h]
  · intro h
    simp [evaluateTerminationRightPeriod, Nat.not_le.mpr h]

/-- 规格定理：第 564 条第 2 款无法定/约定期限时，超过知道日 + 365 日（平年近似）恒消灭。 -/
theorem art564_after_one_year_always_extinguished
    (dm g : Option Nat) (k e : Nat) (h : k + 365 < e) :
    evaluateTerminationRightPeriod ⟨some k, none, dm, g, some e⟩ = .extinguished := by
  have hge : ¬ e < k := by omega
  cases dm with
  | none =>
    simp [evaluateTerminationRightPeriod, hge, Nat.not_le.mpr h]
  | some d =>
    cases g with
    | none =>
      simp [evaluateTerminationRightPeriod, hge, Nat.not_le.mpr h]
    | some gr =>
      have hmin : ¬ e ≤ min (k + 365) (d + gr) := by omega
      simp [evaluateTerminationRightPeriod, hge, hmin]

/-- 反空洞全称锚定理：第 564 条第 2 款经对方催告后合理期限早于一年届满的，逾期行使即消灭。 -/
theorem art564_demand_grace_shortens_one_year
    (k dm g e : Nat) (hk : k ≤ e) (hlate : dm + g < e) :
    evaluateTerminationRightPeriod ⟨some k, none, some dm, some g, some e⟩ = .extinguished := by
  have hge : ¬ e < k := Nat.not_lt.mpr hk
  have hmin : ¬ e ≤ min (k + 365) (dm + g) := by omega
  simp [evaluateTerminationRightPeriod, hge, hmin]

/-- 规格定理：第 565 条附期限自动解除通知下，债务人在载明期限内履行债务则不发生自动解除。 -/
theorem art565_cure_performance_prevents_auto_termination
    (arr dl : Nat) (served : Option Nat) (conf : Bool) :
    terminationEffectiveDay ⟨some arr, some dl, true, served, conf⟩ = none := by
  rfl

/-- 规格定理：第 566 条合同未解除时无解除后果。 -/
theorem art566_not_terminated_yields_none (b e1 e2 : Bool) :
    evaluateTerminationConsequences false b e1 e2 = none := by
  rfl

/-- 规格定理：第 566 条因违约解除无除外约定时可请求违约责任，且主合同解除后无除外约定时担保人仍担责。 -/
theorem art566_breach_and_guarantor_default_rules :
    evaluateTerminationConsequences true true false false =
      some ⟨true, true, true, true, true⟩ ∧
    evaluateTerminationConsequences true true true false =
      some ⟨true, true, true, false, true⟩ ∧
    evaluateTerminationConsequences true false false true =
      some ⟨true, true, true, false, false⟩ := by
  decide

end CnLaw.Semantics.ContractTermination
