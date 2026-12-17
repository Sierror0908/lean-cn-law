import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国国际刑事司法协助法》第63、64条：移管被判刑人先行关押与刑罚转换

2018年10月26日通过并公布施行（现行有效，`cn_09_010`）。
官方公开来源：国家法律法规数据库 https://flk.npc.gov.cn/ （核对日期 2026-12-15）。
本模块核验第63条、第64条全部内容，并引用第3条第2款关于适用刑事诉讼法及其他相关法律的
转致规定，核查统一缺陷账本线索 `f837eb852b3b`：先行关押与刑罚转换程序之间未设申请、
裁定或先行关押最长期限，是否存在期限衔接空白。此处只作防误报核验；候选解释全部 `unverified`，
不进入现行规则集，不作为缺陷入库，待法学复核。

## 共用口径与建模边界
- 刑期、羁押期间以整数「日」或「月」表示，日折抵一日、月数比较不使用浮点；
- 第64条抽取文本的分项原文均逐字引用，项路径按款.项定位为 `2.1` 至 `2.4`；
- 「先行关押」是否受刑事诉讼法一般羁押期限约束属于候选解释争点；
- 不建模移管请求审查、同意程序、申诉及减刑假释等第55至62、65、66条，
  也不判断外国判决事实认定或具体刑期换算。
-/

namespace CnLaw.Semantics.InternationalCriminalAssistance.TransferDetention

open CnLaw CnLaw.Organization

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem all2_eq_established_iff (a b : FactStatus) :
    FactStatus.all [a, b] = .established ↔
      a = .established ∧ b = .established := by
  simp [FactStatus.all, FactStatus.and_eq_established_iff]

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem all4_eq_established_iff (a b c d : FactStatus) :
    FactStatus.all [a, b, c, d] = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧ d = .established := by
  simp [FactStatus.all, FactStatus.and_eq_established_iff]

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem all5_eq_established_iff (a b c d e : FactStatus) :
    FactStatus.all [a, b, c, d, e] = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧
      d = .established ∧ e = .established := by
  simp [FactStatus.all, FactStatus.and_eq_established_iff]

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem bool_and_true_iff (a b : Bool) :
    (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem ofBool_decide_iff (p : Prop) [Decidable p] :
    FactStatus.ofBool (decide p) = .established ↔ p := by
  by_cases h : p <;> simp [FactStatus.ofBool, h]

/-! ## 第63条：移管回国后先行关押 -/

@[legal_source] def art63Source : LawSource.SourceText where
  provision := ⟨.registered "cn_09_010", "2018-10-26", 63, "1"⟩
  quotation := "被判刑人移管回国后，由主管机关指定刑罚执行机关先行关押。"

@[legal_model] structure PreDetentionFacts where
  transferredBack : FactStatus
  designatedEnforcementOrgan : FactStatus

/-- 第63条先行关押的适用状态：移管回国且已由主管机关指定刑罚执行机关。
`days` 为拟检验的先行关押天数，条文未设上限，故结果与天数无关。 -/
@[legal_model] def preDetentionStatus (_days : Nat) (f : PreDetentionFacts) : FactStatus :=
  FactStatus.all [f.transferredBack, f.designatedEnforcementOrgan]

@[legal_model] def preDetentionModel :
    LegalModel (Nat → PreDetentionFacts → FactStatus) :=
  ⟨{ source := art63Source
     methods := [.literal]
     conclusion := "被判刑人移管回国后，由主管机关指定刑罚执行机关先行关押；条文未规定先行关押的期限或最长天数。"
     scopeNote := "仅核对第63条列明的主体与状态要件，不判断刑事诉讼法或其他法律是否另设羁押期限。"
     assumptions := ["先行关押天数仅作为检验输入，条文本身未将其列为要件。"]
     externalFacts := ["被判刑人是否已移管回国、主管机关是否已指定刑罚执行机关。"] },
   preDetentionStatus⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem preDetentionStatus_iff (days : Nat) (f : PreDetentionFacts) :
    preDetentionStatus days f = .established ↔
      f.transferredBack = .established ∧
      f.designatedEnforcementOrgan = .established := by
  unfold preDetentionStatus
  exact all2_eq_established_iff _ _

/-- 第63条本身不对先行关押设置天数上限：任意两个天数的适用状态相同。
防误报；不作为缺陷入库；待法学复核。 -/
theorem preDetention_time_invariant (f : PreDetentionFacts) (d₁ d₂ : Nat) :
    preDetentionStatus d₁ f = preDetentionStatus d₂ f := by
  rfl

/-- 合成对照：移管回国并已指定执行机关时，第0日与第100日先行关押状态相同；
缺指定机关时否定；移管状态未定时保持未定。
防误报；不作为缺陷入库；待法学复核。 -/
theorem preDetentionExamples :
    let f : PreDetentionFacts := ⟨.established, .established⟩
    preDetentionStatus 0 f = .established ∧
    preDetentionStatus 100 f = .established ∧
    preDetentionStatus 100 ⟨.established, .negated⟩ = .negated ∧
    preDetentionStatus 100 ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 第64条第1款：检察院申请与提请法院裁定 -/

@[legal_source] def art64ApplicationSource : LawSource.SourceText where
  provision := ⟨.registered "cn_09_010", "2018-10-26", 64, "1"⟩
  quotation := "人民检察院应当制作刑罚转换申请书并附相关材料，提请刑罚执行机关所在地的中级人民法院作出刑罚转换裁定。"

@[legal_model] structure ApplicationFacts where
  transferredBack : FactStatus
  procuratoratePrepared : FactStatus
  materialsAttached : FactStatus
  competentIntermediateCourt : FactStatus
  submitted : FactStatus

/-- 第64条申请程序完成状态；`days` 为拟检验的申请/关押天数，条文未设期限。
职责触发以第63条移管回国为上下文前提。 -/
@[legal_model] def applicationStatus (_days : Nat) (f : ApplicationFacts) : FactStatus :=
  FactStatus.all
    [f.transferredBack, f.procuratoratePrepared, f.materialsAttached,
     f.competentIntermediateCourt, f.submitted]

@[legal_model] def applicationModel :
    LegalModel (Nat → ApplicationFacts → FactStatus) :=
  ⟨{ source := art64ApplicationSource
     methods := [.literal, .systematic]
     supporting := [⟨art63Source, .relatedProvision, "第64条紧接移管回国后的先行关押程序。"⟩]
     conclusion := "人民检察院应制作申请书并附相关材料，提请刑罚执行机关所在地中级人民法院裁定；条文未设申请或裁定办理期限。"
     scopeNote := "仅核对第64条第1款列明的申请要件与机关，期限缺失另由候选解释检验。"
     assumptions := ["移管回国作为程序启动背景事实。"]
     externalFacts := ["是否移管回国、检察院是否制作并附材料、法院是否为执行机关所在地中级法院及是否提请。"] },
   applicationStatus⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem applicationStatus_iff (days : Nat) (f : ApplicationFacts) :
    applicationStatus days f = .established ↔
      f.transferredBack = .established ∧ f.procuratoratePrepared = .established ∧
      f.materialsAttached = .established ∧
      f.competentIntermediateCourt = .established ∧ f.submitted = .established := by
  unfold applicationStatus
  exact all5_eq_established_iff _ _ _ _ _

/-- 第64条第1款本身未规定申请期限：任意天数的申请完成状态相同。
防误报；不作为缺陷入库；待法学复核。 -/
theorem application_time_invariant (f : ApplicationFacts) (d₁ d₂ : Nat) :
    applicationStatus d₁ f = applicationStatus d₂ f := by
  rfl

/-! ## 第64条第2至4款：刑罚转换条件、羁押折抵与终审裁定 -/

@[legal_source] def art64CourtSource : LawSource.SourceText where
  provision := ⟨.registered "cn_09_010", "2018-10-26", 64, "2"⟩
  quotation := "人民法院应当依据外国法院判决认定的事实，根据刑法规定，作出刑罚转换裁定。"

@[legal_source] def art64ConversionSource : LawSource.SourceText where
  provision := ⟨.registered "cn_09_010", "2018-10-26", 64, "2"⟩
  quotation := "对于外国法院判处的刑罚性质和期限不符合中华人民共和国法律规定的，按照下列原则确定刑种、刑期："

@[legal_source] def art64Item1Source : LawSource.SourceText where
  provision := ⟨.registered "cn_09_010", "2018-10-26", 64, "2.1"⟩
  quotation := "（一）转换后的刑罚应当尽可能与外国法院判处的刑罚相一致；"

@[legal_source] def art64Item2Source : LawSource.SourceText where
  provision := ⟨.registered "cn_09_010", "2018-10-26", 64, "2.2"⟩
  quotation := "（二）转换后的刑罚在性质上或者刑期上不得重于外国法院判处的刑罚，也不得超过中华人民共和国刑法对同类犯罪所规定的最高刑期；"

@[legal_source] def art64Item3Source : LawSource.SourceText where
  provision := ⟨.registered "cn_09_010", "2018-10-26", 64, "2.3"⟩
  quotation := "（三）不得将剥夺自由的刑罚转换为财产刑；"

@[legal_source] def art64Item4Source : LawSource.SourceText where
  provision := ⟨.registered "cn_09_010", "2018-10-26", 64, "2.4"⟩
  quotation := "（四）转换后的刑罚不受中华人民共和国刑法对同类犯罪所规定的最低刑期的约束。"

@[legal_model] structure ConversionProposal where
  /-- 外国法院判处的刑期（整月）。 -/
  foreignSentenceMonths : Nat
  /-- 拟转换后的刑期（整月）。 -/
  proposedSentenceMonths : Nat
  /-- 外国刑罚是否为剥夺自由刑。 -/
  foreignIsDeprivationOfLiberty : Bool
  /-- 拟转换刑罚是否为财产刑。 -/
  proposedIsPropertyPenalty : Bool
  /-- 中华人民共和国刑法对同类犯罪的最高刑期（整月）；未查明时保持缺证。 -/
  statutoryMaxMonths : Option Nat
  /-- 中华人民共和国刑法对同类犯罪的最低刑期（整月）；本条明示不受其约束。 -/
  statutoryMinMonths : Option Nat
  /-- 是否已按「尽可能一致」原则完成外部裁量评估。 -/
  bestEffortConsistency : FactStatus
  /-- 转换后的刑罚在性质上不重于外国法院判处的刑罚；`negated` 表示性质加重，未知时保持缺证。 -/
  natureNoHeavier : FactStatus

/-- 第64条刑罚转换合规状态：禁止剥夺自由转财产刑、刑期不得重于外国刑罚、
性质上不得重于外国刑罚、不得超过同类犯罪最高刑期（最高刑期未查明时缺证），
并须具备尽可能一致的评估。最低刑期不参与判断。 -/
@[legal_model] def conversionPermitted (p : ConversionProposal) : FactStatus :=
  FactStatus.all
    [FactStatus.ofBool (decide (¬ (p.foreignIsDeprivationOfLiberty = true ∧
        p.proposedIsPropertyPenalty = true))),
     FactStatus.ofBool (decide (p.proposedSentenceMonths ≤ p.foreignSentenceMonths)),
     (match p.statutoryMaxMonths with
      | none => .undetermined
      | some m => FactStatus.ofBool (decide (p.proposedSentenceMonths ≤ m))),
     p.bestEffortConsistency,
     p.natureNoHeavier]

@[legal_model] def conversionModel : LegalModel (ConversionProposal → FactStatus) :=
  ⟨{ source := art64ConversionSource
     methods := [.literal, .systematic]
     supporting := [⟨art64CourtSource, .relatedProvision, "法院应依据外国判决认定的事实并根据刑法规定作出裁定。"⟩,
       ⟨art64Item1Source, .relatedProvision, "转换刑罚应尽可能与外国刑罚一致。"⟩,
       ⟨art64Item2Source, .relatedProvision, "不得重于外国刑罚且不得超过同类犯罪最高刑期。"⟩,
       ⟨art64Item3Source, .relatedProvision, "禁止将剥夺自由刑转换为财产刑。"⟩,
       ⟨art64Item4Source, .relatedProvision, "转换刑罚不受同类犯罪最低刑期约束。"⟩]
     conclusion := "不符合我国法律规定的转换须遵循四项原则：尽可能一致、在性质与刑期上均不重于外国刑罚且不超最高刑期、不得改处财产刑、不受最低刑期约束。"
     scopeNote := "仅核对列明刑期、刑种与性质不加重约束；外国判决事实认定、罪名对应及具体裁量另核。"
     assumptions := ["刑期以整月计；最高刑期未知视为缺证而非无上限；性质是否加重由外部事实核定。"]
     externalFacts := ["外国与拟转换刑期、刑种、性质是否加重、法定最高/最低刑期及尽可能一致评估。"] },
   conversionPermitted⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem conversionPermitted_iff (p : ConversionProposal) :
    conversionPermitted p = .established ↔
      ¬ (p.foreignIsDeprivationOfLiberty = true ∧
        p.proposedIsPropertyPenalty = true) ∧
      p.proposedSentenceMonths ≤ p.foreignSentenceMonths ∧
      (∃ m, p.statutoryMaxMonths = some m ∧ p.proposedSentenceMonths ≤ m) ∧
      p.bestEffortConsistency = .established ∧
      p.natureNoHeavier = .established := by
  unfold conversionPermitted
  rw [all5_eq_established_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨(ofBool_decide_iff _).mp h1, (ofBool_decide_iff _).mp h2, ?_, h4, h5⟩
    cases hm : p.statutoryMaxMonths with
    | none => simp [hm] at h3
    | some m =>
      simp only [hm] at h3
      exact ⟨m, rfl, (ofBool_decide_iff _).mp h3⟩
  · rintro ⟨h1, h2, ⟨m, hm, hle⟩, h4, h5⟩
    refine ⟨(ofBool_decide_iff _).mpr h1, (ofBool_decide_iff _).mpr h2, ?_, h4, h5⟩
    simp [hm, (ofBool_decide_iff _).mpr hle]

/-- 第64条第（四）项明确排除最低刑期约束：修改最低刑期不影响转换合规结果。
防误报；不作为缺陷入库；待法学复核。 -/
theorem statutoryMin_irrelevant (p : ConversionProposal) (min : Option Nat) :
    conversionPermitted { p with statutoryMinMonths := min } = conversionPermitted p := by
  rfl

/-- 合成对照：转换刑期等于外国刑期且等于最高刑期、性质不加重可通过；重于外国刑罚、
超过最高刑期、剥夺自由转财产刑均否定；同刑期同上限下性质加重否定、性质是否加重未定
保留未定；最高刑期缺证或尽可能一致评估未定则保留未定；最低刑期如何变化不改变结果。
防误报；不作为缺陷入库；待法学复核。 -/
theorem conversionExamples :
    let good : ConversionProposal :=
      { foreignSentenceMonths := 120, proposedSentenceMonths := 120,
        foreignIsDeprivationOfLiberty := true, proposedIsPropertyPenalty := false,
        statutoryMaxMonths := some 120, statutoryMinMonths := some 60,
        bestEffortConsistency := .established, natureNoHeavier := .established }
    conversionPermitted good = .established ∧
    conversionPermitted { good with proposedSentenceMonths := 121 } = .negated ∧
    conversionPermitted { good with proposedIsPropertyPenalty := true } = .negated ∧
    conversionPermitted { good with statutoryMaxMonths := some 119 } = .negated ∧
    conversionPermitted { good with statutoryMaxMonths := none } = .undetermined ∧
    conversionPermitted { good with bestEffortConsistency := .undetermined } =
      .undetermined ∧
    conversionPermitted { good with natureNoHeavier := .negated } = .negated ∧
    conversionPermitted { good with natureNoHeavier := .undetermined } = .undetermined ∧
    conversionPermitted { good with statutoryMinMonths := some 130 } = .established ∧
    conversionPermitted { good with statutoryMinMonths := none } = .established := by
  decide

@[legal_source] def art64OffsetSource : LawSource.SourceText where
  provision := ⟨.registered "cn_09_010", "2018-10-26", 64, "3"⟩
  quotation := "被判刑人回国服刑前被羁押的，羁押一日折抵转换后的刑期一日。"

@[legal_model] structure OffsetFacts where
  sentenceDays : Nat
  preDetentionDays : Nat

/-- 羁押一日折抵一日后的剩余刑期（日）；超出刑期部分按自然数减法归零。 -/
@[legal_model] def remainingSentenceDays (f : OffsetFacts) : Nat :=
  f.sentenceDays - f.preDetentionDays

@[legal_model] def offsetModel : LegalModel (OffsetFacts → Nat) :=
  ⟨{ source := art64OffsetSource
     methods := [.literal]
     conclusion := "回国服刑前被羁押的，羁押一日折抵转换后的刑期一日；剩余刑期为刑期减去羁押日数。"
     scopeNote := "仅核算一日对一日折抵；超出刑期的羁押是否另有救济不在本条范围。"
     assumptions := ["使用自然数减法，羁押日数超过刑期时剩余刑期记为零。"]
     externalFacts := ["转换后刑期日数与回国服刑前实际羁押日数。"] },
   remainingSentenceDays⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem offset_one_day_one_day (s d : Nat) (hd : d ≤ s) :
    remainingSentenceDays ⟨s, d⟩ + d = s := by
  unfold remainingSentenceDays
  dsimp
  omega

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem offsetExamples :
    remainingSentenceDays ⟨100, 0⟩ = 100 ∧
    remainingSentenceDays ⟨100, 1⟩ = 99 ∧
    remainingSentenceDays ⟨100, 100⟩ = 0 ∧
    remainingSentenceDays ⟨100, 101⟩ = 0 := by
  decide

@[legal_source] def art64FinalSource : LawSource.SourceText where
  provision := ⟨.registered "cn_09_010", "2018-10-26", 64, "4"⟩
  quotation := "人民法院作出的刑罚转换裁定，是终审裁定。"

@[legal_model] def rulingIsFinal (rulingMade : FactStatus) : FactStatus :=
  rulingMade

@[legal_model] def finalModel : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art64FinalSource
     methods := [.literal]
     conclusion := "人民法院作出的刑罚转换裁定为终审裁定；是否已作出由外部事实核定。"
     scopeNote := "不判断审判监督等其他程序的适用。"
     externalFacts := ["人民法院是否已作出刑罚转换裁定。"] },
   rulingIsFinal⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem rulingIsFinal_iff (r : FactStatus) :
    rulingIsFinal r = .established ↔ r = .established := by
  rfl

/-! ## 期限衔接候选解释：第3条转致刑事诉讼法一般羁押期限 -/

@[legal_source] def art3p2Source : LawSource.SourceText where
  provision := ⟨.registered "cn_09_010", "2018-10-26", 3, "2"⟩
  quotation := "执行外国提出的刑事司法协助请求，适用本法、刑事诉讼法及其他相关法律的规定。"

@[legal_model] structure DetentionTimeline where
  /-- 已在主管机关指定下开始先行关押。 -/
  preDetentionStarted : Bool
  /-- 已作出并生效刑罚转换裁定。 -/
  conversionRulingIssued : Bool
  /-- 先行关押已持续的天数。 -/
  elapsedDays : Nat
  /-- 刑事诉讼法等外部规范是否提供一般羁押期限。 -/
  externalDetentionCap : Option Nat

/-- 严格文义：第63、64条未设先行关押终点，只以是否已作出转换裁定判断羁押是否仍在延续。 -/
@[legal_model] def literalPendingGap (c : DetentionTimeline) : Bool :=
  c.preDetentionStarted && !c.conversionRulingIssued

/-- 体系转致候选：依第3条第2款就执行外国提出的刑事司法协助请求适用刑事诉讼法一般
羁押期限，存在外部上限即无文本期限空白。第62条允许双方发起请求，故该转致的适用前提仍待法学复核。 -/
@[legal_model] def systematicPendingGap (c : DetentionTimeline) : Bool :=
  c.preDetentionStarted && !c.conversionRulingIssued && c.externalDetentionCap.isNone

@[legal_model] def timelineModel :
    LegalModel ((DetentionTimeline → Bool) × (DetentionTimeline → Bool)) :=
  ⟨{ source := art63Source
     methods := [.literal, .systematic]
     supporting := [⟨art64ApplicationSource, .relatedProvision,
       "第64条第1款要求检察院申请并提请法院裁定，但未写申请或裁定期限。"⟩,
       ⟨art3p2Source, .relatedProvision,
       "第3条第2款规定执行外国请求适用本法、刑事诉讼法及其他相关法律，可能引入一般羁押期限。"⟩]
     conclusion := "第63、64条未写先行关押最长期限；是否由刑事诉讼法一般羁押期限填补，属候选解释争点。"
     scopeNote := "候选解释全部 unverified，不进入现行规则集；第62条允许双方发起请求，第3条第2款仅就执行外国提出的请求作转致，体系候选的适用前提待法学复核；不将第63、64条文本称为立法漏洞或有意留白。"
     assumptions := ["先行关押已经开始且转换裁定尚未作出时，才检验期限终点问题。", "体系转致候选以执行外国提出的刑事司法协助请求为适用前提，尚待法学复核。"]
     externalFacts := ["先行关押是否开始、转换裁定是否作出、已持续天数及外部规范是否规定羁押上限。"] },
   (literalPendingGap, systematicPendingGap)⟩

@[legal_auxiliary "第63、64条先行关押期限衔接的候选解释记录，非现行法律判断"]
def literalDetentionCandidate : Interpretation.Candidate DetentionTimeline where
  id := "criminal-assistance-detention-literal-no-cap"
  provisionId := "cn_09_010#art63-64"
  methods := [.literal]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "第63、64条文本未设先行关押期限的文义假设"
             effectiveDate := some 20181026
             scopeNote := "仅检验第63、64条是否自设期限终点，待法学复核" }
  status := .unverified
  applies := fun _ => True
  holds := fun c => literalPendingGap c = true

@[legal_auxiliary "第63、64条先行关押期限衔接的候选解释记录，非现行法律判断"]
def systematicDetentionCandidate : Interpretation.Candidate DetentionTimeline where
  id := "criminal-assistance-detention-cpl-cap"
  provisionId := "cn_09_010#art63-64"
  methods := [.systematic]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "第3条第2款转致刑事诉讼法一般羁押期限的候选假设"
             effectiveDate := some 20181026
             scopeNote := "仅检验刑事诉讼法一般羁押期限可否填补衔接空白，待法学复核" }
  status := .unverified
  applies := fun _ => True
  holds := fun c => systematicPendingGap c = true

/-- 两项候选均不进入现行规则集；仅当先行关押已开始、转换裁定未作出且存在
刑事诉讼法等外部羁押上限时，严格文义认为有期限空白而体系转致候选认为无空白。
防误报；不作为缺陷入库；待法学复核。 -/
theorem detention_candidates_disagree_iff :
    literalDetentionCandidate.isCurrent = false ∧
    systematicDetentionCandidate.isCurrent = false ∧
    (Interpretation.DisagreeOn (fun _ => True)
      literalDetentionCandidate.holds systematicDetentionCandidate.holds ↔
      ∃ c : DetentionTimeline,
        c.preDetentionStarted = true ∧ c.conversionRulingIssued = false ∧
        (∃ m, c.externalDetentionCap = some m) ∧
        literalPendingGap c = true ∧ systematicPendingGap c = false) := by
  refine ⟨rfl, rfl, ?_⟩
  constructor
  · rintro ⟨c, _hd, hdiff⟩
    rcases hdiff with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1l : literalPendingGap c = true := by
        simpa [literalDetentionCandidate] using h1
      have h2s : ¬ systematicPendingGap c = true := by
        simpa [systematicDetentionCandidate] using h2
      have h1l' := h1l
      unfold literalPendingGap at h1l'
      have hp := (bool_and_true_iff _ _).mp h1l'
      have hstart : c.preDetentionStarted = true := hp.1
      have hruled : c.conversionRulingIssued = false := by
        simpa using hp.2
      have hcapSome : ∃ m, c.externalDetentionCap = some m := by
        cases hc : c.externalDetentionCap with
        | none =>
          exfalso
          apply h2s
          unfold systematicPendingGap
          simp [hstart, hruled, hc]
        | some m => exact ⟨m, rfl⟩
      have hsysFalse : systematicPendingGap c = false := by
        rcases hcapSome with ⟨m, hm⟩
        unfold systematicPendingGap
        simp [hstart, hruled, hm]
      exact ⟨c, hstart, hruled, hcapSome, h1l, hsysFalse⟩
    · have h1s : systematicPendingGap c = true := by
        simpa [systematicDetentionCandidate] using h1
      have h2l : ¬ literalPendingGap c = true := by
        simpa [literalDetentionCandidate] using h2
      have hcore : literalPendingGap c = true := by
        have htmp := h1s
        unfold systematicPendingGap at htmp
        have hA : (c.preDetentionStarted && !c.conversionRulingIssued) = true :=
          ((bool_and_true_iff _ _).mp htmp).1
        have hstart : c.preDetentionStarted = true := ((bool_and_true_iff _ _).mp hA).1
        have hnot : (!c.conversionRulingIssued) = true := ((bool_and_true_iff _ _).mp hA).2
        unfold literalPendingGap
        simp [hstart, hnot]
      exact absurd hcore h2l
  · rintro ⟨c, hs, hr, hcap, hlit, hsystem⟩
    refine ⟨c, trivial, Or.inl ⟨?_, ?_⟩⟩
    · simpa [literalDetentionCandidate] using hlit
    · simp [systematicDetentionCandidate, hsystem]

/-- 合成对照：先行关押第1000日仍未作出转换裁定时，若外部无羁押上限，
严格文义与体系转致候选均认为仍有期限空白；若刑事诉讼法另设上限，
严格文义仍见文本无终点，体系转致候选认为已被外部期限填补；
裁定作出后两候选一致结束。
防误报；不作为缺陷入库；待法学复核。 -/
theorem transferGapExamples :
    let c : DetentionTimeline :=
      { preDetentionStarted := true, conversionRulingIssued := false,
        elapsedDays := 1000, externalDetentionCap := none }
    literalPendingGap c = true ∧
    systematicPendingGap c = true ∧
    literalPendingGap { c with externalDetentionCap := some 30 } = true ∧
    systematicPendingGap { c with externalDetentionCap := some 30 } = false ∧
    literalPendingGap { c with conversionRulingIssued := true } = false ∧
    systematicPendingGap { c with conversionRulingIssued := true } = false := by
  decide

end CnLaw.Semantics.InternationalCriminalAssistance.TransferDetention
