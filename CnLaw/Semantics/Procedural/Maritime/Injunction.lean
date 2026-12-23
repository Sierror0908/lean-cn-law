import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 海事诉讼特别程序法第51–58、60条 · 海事强制令
1999-12-25通过，2000-07-01施行。https://www.sh.msa.gov.cn/flfg/88248.jhtml
参照法释〔2003〕3号第41–46条 https://www.njhsfy.gov.cn/zh/culture/detail/id/330.html
固定同一海事请求。依次核对诉前申请、实体条件、裁定、复议、异议与损失。
-/

namespace CnLaw.Semantics.Maritime.Injunction
open CnLaw CnLaw.Organization

@[legal_auxiliary "只展开三值析取的真值表，无部门法含义"]
private theorem or_pos (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

@[legal_auxiliary "三值否定的真值表"]
private theorem not_pos (x : FactStatus) :
    x.not = .established ↔ x = .negated := by
  cases x <;> decide

/-- 限海事请求人为保护合法权益向海事法院申请，方向由请求内容核实。 -/
@[legal_model] def direction : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_005", "1999-12-25", .ordinary 51, "1"⟩,
       "海事强制令是指海事法院根据海事请求人的申请，为使其合法权益免受侵害，责令被请求人作为或者不作为的强制措施。"⟩
     methods := [.literal]
     conclusion := "可以要求被请求人作为，也可以要求其不作为。"
     scopeNote := "仅核对措施方向。实际可执行性及侵害风险另核。"
     externalFacts := ["有无要求作为的内容、有无要求不作为的内容。"] },
   fun act refrain => act.or refrain⟩

theorem direction_iff (a r : FactStatus) :
    direction.expected a r = .established ↔ a = .established ∨ r = .established :=
  or_pos a r

@[legal_source] def venue : LawSource.SourceText := ⟨⟨.registered "cn_09_005", "1999-12-25", .ordinary 52, "1"⟩,
       "当事人在起诉前申请海事强制令，应当向海事纠纷发生地海事法院提出。"⟩

/-- 起诉及仲裁前，记录海事纠纷发生地连接点和两种协议的存在情况。 -/
@[legal_model] structure VenueFacts where
  placeOfDispute : FactStatus
  choiceOfCourt : FactStatus
  arbitrationClause : FactStatus

@[legal_model] def preActionVenue : LegalModel (VenueFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_005", "1999-12-25", .ordinary 53, "1"⟩,
       "海事强制令不受当事人之间关于该海事请求的诉讼管辖协议或者仲裁协议的约束。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨venue, .relatedProvision, "诉前向海事纠纷发生地海事法院提出。"⟩]
     conclusion := "在诉前强制令程序中，两种协议均不改变海事纠纷发生地连接点要求。"
     scopeNote := "只比较海事法院。排除已在境外起诉、已提交仲裁及执行后本案诉讼。"
     externalFacts := ["海事法院地域连接点及当事人就该请求的管辖协议、仲裁协议。"] },
   fun v => v.placeOfDispute⟩

theorem agreements_neutral (v : VenueFacts) (c a : FactStatus) :
    preActionVenue.expected {v with choiceOfCourt := c, arbitrationClause := a} =
      preActionVenue.expected v := rfl

theorem wrong_place :
    preActionVenue.expected ⟨.negated, .established, .negated⟩ = .negated ∧
    preActionVenue.expected ⟨.established, .negated, .established⟩ = .established ∧
    preActionVenue.expected ⟨.undetermined, .established, .negated⟩ = .undetermined := by decide

@[legal_model] def application :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_005", "1999-12-25", .ordinary 54, "1"⟩,
       "海事请求人申请海事强制令，应当向海事法院提交书面申请。申请书应当载明申请理由，并附有关证据。"⟩
     methods := [.literal]
     conclusion := "书面申请、载明理由和附有关证据须齐备。"
     scopeNote := "形式完备不代表理由成立或证据充分。"
     externalFacts := ["书面提出、理由记载、有关证据随附。"] },
   fun written reasons evidence => written.and (reasons.and evidence)⟩

theorem application_iff (w r e : FactStatus) :
    application.expected w r e = .established ↔
      w = .established ∧ r = .established ∧ e = .established := by
  simp only [application, FactStatus.and_eq_established_iff]

@[legal_source] def concrete : LawSource.SourceText := ⟨⟨.registered "cn_09_005", "1999-12-25", .ordinary 56, "1.1"⟩,
       "（一）请求人有具体的海事请求；"⟩

@[legal_source] def correction : LawSource.SourceText := ⟨⟨.registered "cn_09_005", "1999-12-25", .ordinary 56, "1.2"⟩,
       "（二）需要纠正被请求人违反法律规定或者合同约定的行为；"⟩

@[legal_source] def emergency : LawSource.SourceText := ⟨⟨.registered "cn_09_005", "1999-12-25", .ordinary 56, "1.3"⟩,
       "（三）情况紧急，不立即作出海事强制令将造成损害或者使损害扩大。"⟩

/-- 违法、违约两项各自包含需要纠正。损害和扩大均指不立即作出强制令将导致的后果。 -/
@[legal_model] structure Grounds where
  claim : FactStatus
  correctIllegality : FactStatus
  correctBreach : FactStatus
  urgent : FactStatus
  harm : FactStatus
  aggravated : FactStatus

@[legal_model] def qualifies : LegalModel (Grounds → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_005", "1999-12-25", .ordinary 56, "1"⟩,
       "作出海事强制令，应当具备下列条件："⟩
     methods := [.literal]
     supporting := [⟨concrete, .relatedProvision, "具体请求。"⟩,
       ⟨correction, .relatedProvision, "需要纠正违法或者违约。"⟩,
       ⟨emergency, .relatedProvision, "紧急并有延误损害。"⟩]
     conclusion := "三项并列，纠正事由和损害后果各自允许两种路径。"
     scopeNote := "只判断第56条，不自动作出强制令。"
     externalFacts := ["海事请求是否具体、行为及纠正必要性、紧急性、延误的因果后果。"] },
   fun g => g.claim.and ((g.correctIllegality.or g.correctBreach).and
     (g.urgent.and (g.harm.or g.aggravated)))⟩

theorem conditions_iff (g : Grounds) :
    qualifies.expected g = .established ↔
      g.claim = .established ∧
      (g.correctIllegality = .established ∨ g.correctBreach = .established) ∧
      g.urgent = .established ∧ (g.harm = .established ∨ g.aggravated = .established) := by
  simp only [qualifies, FactStatus.and_eq_established_iff, or_pos]

theorem breach_and_worsening :
    qualifies.expected ⟨.established, .negated, .established, .established, .negated, .established⟩ =
      .established ∧
    qualifies.expected ⟨.established, .negated, .established, .negated, .negated, .established⟩ =
      .negated := by decide

@[legal_model] def securityFailure : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_005", "1999-12-25", .ordinary 55, "1"⟩,
       "海事法院受理海事强制令申请，可以责令海事请求人提供担保。海事请求人不提供的，驳回其申请。"⟩
     methods := [.literal]
     conclusion := "受理后法院可责令提供担保，已责令且未按要求提供才触发本条驳回。"
     scopeNote := "不判断是否应责令。提供尚待核实或尚在履行期不记为未提供。"
     externalFacts := ["有无责令、是否依要求提供。"] },
   fun ordered provided => ordered.and provided.not⟩

theorem security_iff (o p : FactStatus) :
    securityFailure.expected o p = .established ↔ o = .established ∧ p = .negated := by
  simp only [securityFailure, FactStatus.and_eq_established_iff, not_pos]

theorem discretionary_security :
    securityFailure.expected .negated .negated = .negated ∧
    securityFailure.expected .established .undetermined = .undetermined ∧
    securityFailure.expected .established .negated = .established := by decide

@[legal_source] def order : LawSource.SourceText := ⟨⟨.registered "cn_09_005", "1999-12-25", .ordinary 57, "1"⟩,
       "海事法院接受申请后，应当在四十八小时内作出裁定。裁定作出海事强制令的，应当立即执行；对不符合海事强制令条件的，裁定驳回其申请。"⟩

@[legal_model] def reject :
    LegalModel (Grounds → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := order
     methods := [.literal, .systematic]
     supporting := [⟨securityFailure.reading.source, .relatedProvision, "担保另有驳回事由。"⟩,
       ⟨qualifies.reading.source, .relatedProvision, "实体条件返回三值。"⟩]
     conclusion := "确定欠缺第56条条件或已触发担保驳回事由，均应驳回。"
     scopeNote := "限已受理的申请及上述两类驳回事由，未确认驳回事由不等于应签发。"
     externalFacts := ["实体条件各项事实及责令担保、实际提供情况。"] },
   fun g o p => (qualifies.expected g).not.or (securityFailure.expected o p)⟩

theorem rejection_iff (g : Grounds) (o p : FactStatus) :
    reject.expected g o p = .established ↔
      qualifies.expected g = .negated ∨ (o = .established ∧ p = .negated) := by
  simp only [reject, not_pos, or_pos, security_iff]

theorem security_overrides (g : Grounds) :
    reject.expected g .established .negated = .established :=
  (rejection_iff _ _ _).mpr (.inr ⟨rfl, rfl⟩)

/-- 已在接受申请后裁定。非负法定用时精确至分钟，不截断分数。 -/
@[legal_model] def rulingTime : LegalModel (Nat → Bool) :=
  ⟨{ source := order
     methods := [.literal]
     conclusion := "接受申请后48小时内作出裁定，边界为2880分钟。"
     scopeNote := "只在整分钟数据上计算。核定法定时点、期间折算和先后顺序后输入。"
     externalFacts := ["从接受申请至裁定的法定用时，单位分钟。"] },
   fun minutes => decide (minutes ≤ 48 * 60)⟩

theorem minute_boundary :
    rulingTime.expected 2879 = true ∧ rulingTime.expected 2880 = true ∧
    rulingTime.expected 2881 = false := by decide

@[legal_source] def reconsideration : LawSource.SourceText := ⟨⟨.registered "cn_09_005", "1999-12-25", .ordinary 58, "1"⟩,
       "当事人对裁定不服的，可以在收到裁定书之日起五日内申请复议一次。海事法院应当在收到复议申请之日起五日内作出复议决定。复议期间不停止裁定的执行。"⟩

/-- 当事人不服裁定。两段用时分别从收到裁定书、法院收到复议申请起算。 -/
@[legal_model] def review :
    LegalModel (Nat → Nat → Nat → Bool × Bool) :=
  ⟨{ source := reconsideration
     methods := [.literal]
     conclusion := "当事人五日内可申请一次，法院收到申请后五日内决定。"
     scopeNote := "分开核对当事人的次数与时限、法院对可处理申请的决定时限。后一项不确认受理。"
     externalFacts := ["同一当事人对该裁定既往申请次数、各自起点后经法定调整的已用日数。"] },
   fun prior filed decided => (decide (prior = 0 ∧ filed ≤ 5), decide (decided ≤ 5))⟩

theorem first_only (n f d : Nat) :
    (review.expected n f d).1 = true ↔ n = 0 ∧ f ≤ 5 := by simp [review]

theorem separate_clocks :
    review.expected 0 5 5 = (true, true) ∧ review.expected 0 5 6 = (true, false) ∧
    review.expected 0 6 1 = (false, true) ∧ review.expected 1 1 1 = (false, true) := by decide

/-- 尚有效的强制令，复议期间若仅因复议停执即违反执行要求。 -/
@[legal_model] def stayViolation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := reconsideration
     methods := [.literal, .systematic]
     supporting := [⟨order, .relatedProvision, "作出强制令的裁定应立即执行。"⟩]
     conclusion := "有效强制令的立即执行不因复议而暂停。"
     scopeNote := "仅查复议期间因复议本身停止执行，排除已经撤销的强制令。"
     externalFacts := ["有效强制令、复议期间、仅因复议停执。"] },
   fun issued pending stoppedForReview => issued.and (pending.and stoppedForReview)⟩

theorem no_stay (i p s : FactStatus) :
    stayViolation.expected i p s = .established ↔
      i = .established ∧ p = .established ∧ s = .established := by
  simp only [stayViolation, FactStatus.and_eq_established_iff]

@[legal_model] def revoke : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_005", "1999-12-25", .ordinary 58, "2"⟩,
       "利害关系人对海事强制令提出异议，海事法院经审查，认为理由成立的，应当裁定撤销海事强制令。"⟩
     methods := [.literal]
     conclusion := "利害关系人提出异议，且法院经审查认为理由成立，应裁定撤销。"
     scopeNote := "此项与当事人复议分开判断。尚未完成审查时理由是否成立待定。"
     externalFacts := ["利害关系人已异议、法院审查认为理由成立。"] },
   fun objected upheld => objected.and upheld⟩

theorem objection_not_enough :
    revoke.expected .established .undetermined = .undetermined ∧
    revoke.expected .established .negated = .negated ∧
    revoke.expected .established .established = .established := by decide

@[legal_model] def compensate :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_005", "1999-12-25", .ordinary 60, "1"⟩,
       "海事请求人申请海事强制令错误的，应当赔偿被请求人或者利害关系人因此所遭受的损失。"⟩
     methods := [.literal]
     conclusion := "对每一受损者，核实申请错误、法定身份及因此遭受的损失。"
     scopeNote := "不以撤销或驳回直接推定申请错误，不计算数额。"
     externalFacts := ["海事请求人申请错误、该人是否被请求人或利害关系人、损失及因果关系。"] },
   fun wrong respondent interested causedLoss => wrong.and ((respondent.or interested).and causedLoss)⟩

theorem compensation_iff (w r i l : FactStatus) :
    compensate.expected w r i l = .established ↔
      w = .established ∧ (r = .established ∨ i = .established) ∧ l = .established := by
  simp only [compensate, FactStatus.and_eq_established_iff, or_pos]

theorem revocation_distinct :
    revoke.expected .established .established = .established ∧
    compensate.expected .undetermined .negated .established .established = .undetermined ∧
    compensate.expected .established .negated .established .negated = .negated := by decide

/-! ## NormVerify 逐条逐款结构化对照投影（第 51–58、60 条） -/

/-- 第 56 条统领句及三项法定条件枚举。 -/
@[legal_model, legal_non_action] inductive InjunctionConditionClause where
  | intro | concreteClaim | correctionNeeded | emergencyHarm
  deriving DecidableEq

@[legal_model] def art56FullConditions : LegalModel (List InjunctionConditionClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_005", "1999-12-25", .ordinary 56, "1"⟩,
     "作出海事强制令，应当具备下列条件：\n（一）请求人有具体的海事请求；\n（二）需要纠正被请求人违反法律规定或者合同约定的行为；\n（三）情况紧急，不立即作出海事强制令将造成损害或者使损害扩大。"⟩
    "第 56 条完整列举作出海事强制令应当具备的三项法定条件。"
    "完整覆盖第 56 条统领句及全部三项，实体判断见 qualifies。"
    [.intro, .concreteClaim, .correctionNeeded, .emergencyHarm]

@[legal_model] def art56FullMapping : LegalModel.EnumerationMapping art56FullConditions :=
  art56FullConditions.mapAtoms [
    ("作出海事强制令，应当具备下列条件", .intro),
    ("请求人有具体的海事请求", .concreteClaim),
    ("需要纠正被请求人违反法律规定或者合同约定的行为", .correctionNeeded),
    ("情况紧急，不立即作出海事强制令将造成损害或者使损害扩大", .emergencyHarm)
  ]

theorem art56FullMapping_decode_pinned :
    art56FullMapping.decode "作出海事强制令，应当具备下列条件" = some [.intro] ∧
    art56FullMapping.decode "请求人有具体的海事请求" = some [.concreteClaim] ∧
    art56FullMapping.decode "需要纠正被请求人违反法律规定或者合同约定的行为" = some [.correctionNeeded] ∧
    art56FullMapping.decode "情况紧急，不立即作出海事强制令将造成损害或者使损害扩大" = some [.emergencyHarm] := by
  decide


@[norm_projection] def art56FullProjection : LegalModel.EnumerationProjection art56FullConditions :=
  art56FullMapping.statement .procedure "海事法院"
    (decode := fun text =>
      if text == "作出海事强制令，应当具备下列条件：（一）请求人有具体的海事请求；（二）需要纠正被请求人违反法律规定或者合同约定的行为；（三）情况紧急，不立即作出海事强制令将造成损害或者使损害扩大" then
        some [.intro, .concreteClaim, .correctionNeeded, .emergencyHarm]
      else
        none)
    (prerequisites := [
      "请求人有具体的海事请求",
      "需要纠正被请求人违反法律规定或者合同约定的行为",
      "情况紧急，不立即作出海事强制令将造成损害或者使损害扩大"
    ])
    (joinPrintedLines := true)

/-- 《海事诉讼特别程序法》海事强制令专题逐款对照条款标记。 -/
@[legal_model, legal_non_action] inductive InjunctionNormClause where
  | art51Def
  | art52Venue
  | art53NoAgreementBar
  | art54Application
  | art55Security
  | art57Order
  | art58p1Reconsideration
  | art58p2Objection
  | art60Compensation
  deriving DecidableEq

@[legal_model] def art51Clause : LegalModel (List InjunctionNormClause) :=
  direction.withExpected [.art51Def]
    (conclusion := "第 51 条：界定海事强制令为海事法院依申请责令作为或不作为的强制措施。")
    (scopeNote := "对照第 51 条全文，实体判断见 direction。")

@[legal_model] def art51Mapping : LegalModel.EnumerationMapping art51Clause :=
  art51Clause.mapSingleExplicit
    "海事强制令是指海事法院根据海事请求人的申请，为使其合法权益免受侵害，责令被请求人作为或者不作为的强制措施"
    [.art51Def]

@[norm_projection] def art51Projection : LegalModel.EnumerationProjection art51Clause :=
  art51Mapping.statement .composition "海事法院"

@[legal_model] def art52Clause : LegalModel (List InjunctionNormClause) :=
  LegalModel.literal venue
    "第 52 条：起诉前申请海事强制令应当向海事纠纷发生地海事法院提出。"
    "对照第 52 条全文，实体判断见 preActionVenue。"
    [.art52Venue]

@[legal_model] def art52Mapping : LegalModel.EnumerationMapping art52Clause :=
  art52Clause.mapSingleExplicit "当事人在起诉前申请海事强制令，应当向海事纠纷发生地海事法院提出" [.art52Venue]

@[norm_projection] def art52Projection : LegalModel.EnumerationProjection art52Clause :=
  art52Mapping.statement .procedure "当事人"
    (decode := art52Mapping.decodeWrapped "当事人在")
    (prerequisites := ["起诉前申请海事强制令"])
    (proceduralTiming := some "起诉前")

@[legal_model] def art53Clause : LegalModel (List InjunctionNormClause) :=
  preActionVenue.withExpected [.art53NoAgreementBar]
    (conclusion := "第 53 条：海事强制令不受诉讼管辖协议或仲裁协议约束。")
    (scopeNote := "对照第 53 条全文，实体判断见 preActionVenue。")

@[legal_model] def art53Mapping : LegalModel.EnumerationMapping art53Clause :=
  art53Clause.mapSingleExplicit "海事强制令不受当事人之间关于该海事请求的诉讼管辖协议或者仲裁协议的约束" [.art53NoAgreementBar]

@[norm_projection] def art53Projection : LegalModel.EnumerationProjection art53Clause :=
  art53Mapping.statement .effect "海事强制令"
    (decode := art53Mapping.decodeWrapped "海事强制令")

@[legal_model] def art54Clause : LegalModel (List InjunctionNormClause) :=
  application.withExpected [.art54Application]
    (conclusion := "第 54 条：海事请求人申请海事强制令应提交载明理由并附证据的书面申请。")
    (scopeNote := "对照第 54 条全文，实体判断见 application。")

@[legal_model] def art54Mapping : LegalModel.EnumerationMapping art54Clause :=
  art54Clause.mapSingleExplicit
    "海事请求人申请海事强制令，应当向海事法院提交书面申请。申请书应当载明申请理由，并附有关证据"
    [.art54Application]

@[norm_projection] def art54Projection : LegalModel.EnumerationProjection art54Clause :=
  art54Mapping.statement .duty "海事请求人"
    (decode := art54Mapping.decodeWrapped "海事请求人")
    (prerequisites := ["申请海事强制令"])

@[legal_model] def art55Clause : LegalModel (List InjunctionNormClause) :=
  securityFailure.withExpected [.art55Security]
    (conclusion := "第 55 条：海事法院可责令提供担保，不提供的驳回申请。")
    (scopeNote := "对照第 55 条全文，实体判断见 securityFailure。")

@[legal_model] def art55Mapping : LegalModel.EnumerationMapping art55Clause :=
  art55Clause.mapSingleExplicit
    "海事法院受理海事强制令申请，可以责令海事请求人提供担保。海事请求人不提供的，驳回其申请"
    [.art55Security]

@[norm_projection] def art55Projection : LegalModel.EnumerationProjection art55Clause :=
  art55Mapping.statement .authority "海事法院"
    (decode := art55Mapping.decodeWrapped "海事法院")
    (prerequisites := ["受理海事强制令申请"])

@[legal_model] def art57Clause : LegalModel (List InjunctionNormClause) :=
  reject.withExpected [.art57Order]
    (conclusion := "第 57 条：接受申请后 48 小时内作出裁定，作出强制令立即执行，不符条件驳回申请。")
    (scopeNote := "对照第 57 条全文，实体判断见 reject 与 rulingTime。")

@[legal_model] def art57Mapping : LegalModel.EnumerationMapping art57Clause :=
  art57Clause.mapSingleExplicit
    "海事法院接受申请后，应当在四十八小时内作出裁定。裁定作出海事强制令的，应当立即执行；对不符合海事强制令条件的，裁定驳回其申请"
    [.art57Order]

@[norm_projection] def art57Projection : LegalModel.EnumerationProjection art57Clause :=
  art57Mapping.statement .procedure "海事法院"
    (decode := art57Mapping.decodeWrapped "海事法院")
    (prerequisites := ["接受申请"])
    (proceduralTiming := some "四十八小时内")

@[legal_model] def art58p1Clause : LegalModel (List InjunctionNormClause) :=
  review.withExpected [.art58p1Reconsideration]
    (conclusion := "第 58 条第 1 款：五日内复议一次、五日内决定、复议期间不停止执行。")
    (scopeNote := "对照第 58 条第 1 款全文，实体判断见 review 与 stayViolation。")

@[legal_model] def art58p1Mapping : LegalModel.EnumerationMapping art58p1Clause :=
  art58p1Clause.mapSingleExplicit
    "当事人对裁定不服的，可以在收到裁定书之日起五日内申请复议一次。海事法院应当在收到复议申请之日起五日内作出复议决定。复议期间不停止裁定的执行"
    [.art58p1Reconsideration]

@[norm_projection] def art58p1Projection : LegalModel.EnumerationProjection art58p1Clause :=
  art58p1Mapping.statement .right "当事人"
    (decode := art58p1Mapping.decodeWrapped "当事人")
    (prerequisites := ["对裁定不服"])
    (proceduralTiming := some "收到裁定书之日起五日内")

@[legal_model] def art58p2Clause : LegalModel (List InjunctionNormClause) :=
  revoke.withExpected [.art58p2Objection]
    (conclusion := "第 58 条第 2 款：利害关系人异议经审查理由成立的应当裁定撤销海事强制令。")
    (scopeNote := "对照第 58 条第 2 款全文，实体判断见 revoke。")

@[legal_model] def art58p2Mapping : LegalModel.EnumerationMapping art58p2Clause :=
  art58p2Clause.mapSingleExplicit
    "利害关系人对海事强制令提出异议，海事法院经审查，认为理由成立的，应当裁定撤销海事强制令"
    [.art58p2Objection]

@[norm_projection] def art58p2Projection : LegalModel.EnumerationProjection art58p2Clause :=
  art58p2Mapping.statement .procedure "海事法院"
    (prerequisites := ["利害关系人对海事强制令提出异议", "海事法院经审查认为理由成立"])

@[legal_model] def art60Clause : LegalModel (List InjunctionNormClause) :=
  compensate.withExpected [.art60Compensation]
    (conclusion := "第 60 条：申请海事强制令错误的应当赔偿被请求人或利害关系人损失。")
    (scopeNote := "对照第 60 条全文，实体判断见 compensate。")

@[legal_model] def art60Mapping : LegalModel.EnumerationMapping art60Clause :=
  art60Clause.mapSingleExplicit
    "海事请求人申请海事强制令错误的，应当赔偿被请求人或者利害关系人因此所遭受的损失"
    [.art60Compensation]

@[norm_projection] def art60Projection : LegalModel.EnumerationProjection art60Clause :=
  art60Mapping.statement .duty "海事请求人"
    (decode := art60Mapping.decodeWrapped "海事请求人")
    (prerequisites := ["申请海事强制令错误"])

end CnLaw.Semantics.Maritime.Injunction
