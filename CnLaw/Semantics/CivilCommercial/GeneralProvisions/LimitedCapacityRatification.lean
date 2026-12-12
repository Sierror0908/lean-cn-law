import CnLaw.Generated.CivilCommercial.CivilCodeGeneral
import CnLaw.Generated.CivilCommercial.CivilCodeGeneralInterp
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition
import CnLaw.Semantics.CivilCommercial.Contracts.FormationTiming

/-!
# 限制民事行为能力人实施的行为与追认前撤销权

《民法典》第 137、145 条（2021 年 1 月 1 日施行），总则编解释第 5、29 条
（法释〔2022〕6 号，2022 年 3 月 1 日施行）。
语料见 `corpus/civil_code_general.md`、`corpus/civil_code_general_interp.md`。

限已核定适用上述规则、本人已实施行为、尚未催告、没有明确拒绝或先前撤销，
且无其他效力障碍的情形。善意、适应性及通知事实由外部认定。只判断相对人
在查询时点是否有权以通知撤销，不判已经行使的效果、追认溯及力或第 171 条无权代理。
-/

namespace CnLaw.Semantics.LimitedCapacityRatification

open ContractFormationTiming Generated

theorem sources :
    [(CivilCodeGeneral.sec_137, [1]), (CivilCodeGeneral.sec_137, [2]),
     (CivilCodeGeneral.sec_145, [1]), (CivilCodeGeneral.sec_145, [2]),
     (CivilCodeGeneralInterp.sec_5, [1]), (CivilCodeGeneralInterp.sec_29, [1])].all
      (fun (s, path) => (TextPosition.ofPath? corpusDigest? s path).isSome) = true := by decide

structure Act where
  pureBenefit : Bool
  suitable : Bool
  priorConsent : Bool
  deriving Repr, DecidableEq

/-- 解释第 5 条的适应性须综合个案事实核定，不设置金额或年龄阈值。 -/
def independent (a : Act) : Bool := a.pureBenefit || a.suitable

/-- silent 排除第 140 条允许将沉默视为意思表示的情形。数据电文的另约事实须查清，
agreedEffectiveDay = none 表示确无另约，有另约而约定时点不明的情形不在输入范围。 -/
inductive Response where
  | silent
  | affirmative (form : ExpressionForm) (facts : DeclarationFacts)
  deriving Repr, DecidableEq

inductive Timing where
  | noDeclaration
  | effectiveAt (time : Nat)
  | unresolved
  deriving Repr, DecidableEq

/-- 解释第 29 条回接第 137 条。沿用 effectiveDay 的事件选择，Nat 是行为后同一
时间轴上的有序时点。查不清生效时点，或未指定系统的知悉早于已知进入时点，留待查证。
数据电文另有生效时间约定时直接采用约定。 -/
def timing : Response → Timing
  | .silent => .noDeclaration
  | .affirmative f d =>
    match effectiveDay f d with
    | none => .unresolved
    | some t =>
      if f == .dataMessageUndesignated && d.agreedEffectiveDay.isNone &&
          d.undesignatedEnterDay.any (fun e => t < e) then .unresolved
      else .effectiveAt t

inductive Stage where
  | independentAct
  | consented
  | pending
  | ratified
  | unresolved
  deriving Repr, DecidableEq

/-- 可独立实施优先标记。仅在另需追认时查询追认状态。 -/
def stage (a : Act) (r : Response) (now : Nat) : Stage :=
  if independent a then .independentAct
  else if a.priorConsent then .consented
  else match timing r with
    | .noDeclaration => .pending
    | .unresolved => .unresolved
    | .effectiveAt t => if now < t then .pending else .ratified

/-- 第 145 条第二款。非善意相对人不享有本款撤销权，即便追认时间不明。 -/
def mayRevokeByNotice (a : Act) (r : Response) (goodFaith : Bool) (now : Nat) : Option Bool :=
  if !goodFaith then some false
  else match stage a r now with
    | .unresolved => none
    | .pending => some true
    | _ => some false

theorem no_ratification_needed (a : Act) (r : Response) (good : Bool) (now : Nat)
    (h : a.pureBenefit = true ∨ a.suitable = true ∨ a.priorConsent = true) :
    stage a r now = (if independent a then .independentAct else .consented) ∧
    mayRevokeByNotice a r good now = some false := by
  rcases a with ⟨b, s, c⟩
  cases b <;> cases s <;> cases c <;> cases good <;>
    simp_all [independent, stage, mayRevokeByNotice]

theorem may_revoke_iff (a : Act) (r : Response) (good : Bool) (now : Nat) :
    mayRevokeByNotice a r good now = some true ↔
      good = true ∧ a.pureBenefit = false ∧ a.suitable = false ∧ a.priorConsent = false ∧
      (timing r = .noDeclaration ∨ ∃ t, timing r = .effectiveAt t ∧ now < t) := by
  cases good <;> cases hb : independent a <;> cases hc : a.priorConsent <;>
    cases ht : timing r <;> simp [mayRevokeByNotice, stage, hb, hc, ht] <;>
      grind [independent]

theorem needs_review_iff (a : Act) (r : Response) (good : Bool) (now : Nat) :
    mayRevokeByNotice a r good now = none ↔
      good = true ∧ independent a = false ∧ a.priorConsent = false ∧ timing r = .unresolved := by
  cases good <;> cases hb : independent a <;> cases hc : a.priorConsent <;>
    cases ht : timing r <;> simp [mayRevokeByNotice, stage, hb, hc, ht] <;>
      grind

/-- 未催告时，单纯经过时间不能把沉默变成拒绝。 -/
theorem no_demand_silence (a : Act) (now : Nat) (h : independent a = false)
    (hc : a.priorConsent = false) :
    stage a .silent now = .pending ∧ mayRevokeByNotice a .silent true now = some true := by
  simp [stage, mayRevokeByNotice, timing, h, hc]

/-- 严格的“追认前”边界。恰到生效时点即不再处于窗口内。 -/
theorem effective_boundary (a : Act) (r : Response) (t now : Nat)
    (ha : independent a = false) (hc : a.priorConsent = false) (ht : timing r = .effectiveAt t) :
    mayRevokeByNotice a r true now = some (decide (now < t)) ∧ stage a r t = .ratified := by
  by_cases h : now < t <;> simp [stage, mayRevokeByNotice, ha, hc, ht, h]

theorem paper_arrival (d : DeclarationFacts) (t : Nat) (h : d.arrivalDay = some t) :
    timing (.affirmative .nonConversationalPaper d) = .effectiveAt t := by
  simp [timing, effectiveDay, h]

theorem conversation_knowledge (d : DeclarationFacts) (t : Nat) (h : d.knowsContentDay = some t) :
    timing (.affirmative .conversational d) = .effectiveAt t := by
  simp [timing, effectiveDay, h]

theorem data_agreement (d : DeclarationFacts) (t : Nat) (h : d.agreedEffectiveDay = some t) :
    timing (.affirmative .dataMessageDesignated d) = .effectiveAt t ∧
    timing (.affirmative .dataMessageUndesignated d) = .effectiveAt t := by
  simp [timing, effectiveDay, h]

theorem designated_entry (d : DeclarationFacts) (entry : Nat)
    (h : d.agreedEffectiveDay = none) (hd : d.designatedEntryDay = some entry) :
    timing (.affirmative .dataMessageDesignated d) = .effectiveAt entry := by
  simp [timing, effectiveDay, h, hd]

theorem undesignated_knowledge (d : DeclarationFacts) (entry knowledge : Nat)
    (h : d.agreedEffectiveDay = none)
    (he : d.undesignatedEnterDay = some entry) (hk : d.knowsOrShouldKnowEntryDay = some knowledge) :
    timing (.affirmative .dataMessageUndesignated d) =
      (if knowledge < entry then .unresolved else .effectiveAt knowledge) := by
  simp [timing, effectiveDay, h, he, hk]

theorem missing_time (f : ExpressionForm) (d : DeclarationFacts) (h : effectiveDay f d = none) :
    timing (.affirmative f d) = .unresolved := by
  simp [timing, h]

private def needsConsent : Act := ⟨false, false, false⟩
private def letter : Response :=
  .affirmative .nonConversationalPaper ⟨none, some 12, none, none, none, none⟩

theorem examples :
    let blank : DeclarationFacts := ⟨none, none, none, none, none, none⟩
    let inbox := { blank with designatedEntryDay := some 10 }
    let message := { blank with undesignatedEnterDay := some 10, knowsOrShouldKnowEntryDay := some 14 }
    let test := fun r => mayRevokeByNotice needsConsent r true 11
    test letter = some true ∧ mayRevokeByNotice needsConsent letter true 12 = some false ∧
    test (.affirmative .conversational { blank with knowsContentDay := some 13 }) = some true ∧
    test (.affirmative .nonConversationalPaper blank) = none ∧
    test (.affirmative .dataMessageDesignated inbox) = some false ∧
    test (.affirmative .dataMessageUndesignated message) = some true ∧
    test (.affirmative .dataMessageDesignated { inbox with agreedEffectiveDay := some 15 }) = some true ∧
    test (.affirmative .dataMessageUndesignated { message with knowsOrShouldKnowEntryDay := some 9 }) =
      none ∧ mayRevokeByNotice needsConsent .silent true 31 = some true := by
  decide

def demoOutput : IO Unit := do
  let atTime := mayRevokeByNotice needsConsent letter true
  IO.println s!"    - 第145条追认函于时点12到达，善意相对人可通知撤销，时点11 {repr (atTime 11)}，时点12 {repr (atTime 12)}"

end CnLaw.Semantics.LimitedCapacityRatification
