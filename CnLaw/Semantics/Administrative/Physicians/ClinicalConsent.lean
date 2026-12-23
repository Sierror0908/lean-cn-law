import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 医师法中的分情形告知、紧急救治与用药同意
《中华人民共和国医师法》2021-08-20 通过，2022-03-01 施行。
https://qsy.jinan.gov.cn/colqsy10166/art/2025/art_qsy10166_qsy69124.html
-/

namespace CnLaw.Semantics.Administrative.Physicians.ClinicalConsent
open CnLaw CnLaw.Organization

@[legal_auxiliary "析取确证只需一支确证"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "反面事实未定不能当作已排除"]
private theorem absent (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-- 每次只检查同一项手术、特殊检查或特殊治疗。 -/
@[legal_model] structure Disclosure where
  impossible : FactStatus
  inappropriate : FactStatus
  toldPatient : FactStatus
  patientAgreed : FactStatus
  toldRelative : FactStatus
  relativeAgreed : FactStatus

@[legal_model] def specificConsent : LegalModel (Disclosure → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_076", "2021-08-20", 25, "1"⟩,
        "医师在诊疗活动中应当向患者说明病情、医疗措施和其他需要告知的事项。需要实施手术、特殊检查、特殊治疗的，医师应当及时向患者具体说明医疗风险、替代医疗方案等情况，并取得其明确同意；不能或者不宜向患者说明的，应当向患者的近亲属说明，并取得其明确同意。"⟩
     methods := [.literal]
     conclusion := "以不能或不宜向患者说明为分支条件，说明和明确同意须在适用的同一路径上具备。"
     scopeNote := "仅核第二句的特别程序，不含一般告知、紧急处置或其他规范。"
     assumptions := ["分支事实未核时不代选受告知人，保留该分支待核状态。"]
     externalFacts := ["能否及是否适宜向患者说明、患者和近亲属身份。",
       "是否按各路径要求说明（患者路径含及时具体说明风险和替代方案等），相应主体是否明确同意。"] },
   fun d =>
     let substitute := d.impossible.or d.inappropriate
     (substitute.not.and (d.toldPatient.and d.patientAgreed)).or
       (substitute.and (d.toldRelative.and d.relativeAgreed))⟩

theorem specific_consent_iff (d : Disclosure) :
    specificConsent.expected d = .established ↔
      (d.impossible = .negated ∧ d.inappropriate = .negated) ∧
        d.toldPatient = .established ∧ d.patientAgreed = .established ∨
      (d.impossible = .established ∨ d.inappropriate = .established) ∧
        d.toldRelative = .established ∧ d.relativeAgreed = .established := by
  simp only [specificConsent, either, FactStatus.and_eq_established_iff, absent,
    FactStatus.or_eq_negated_iff]

theorem inappropriate_uses_relative (d : Disclosure) :
    specificConsent.expected { d with inappropriate := .established } =
      d.toldRelative.and d.relativeAgreed := by
  rcases d with ⟨i, _, _, _, r, c⟩
  cases i <;> cases r <;> cases c <;> rfl

theorem relative_cannot_replace_patient (r c : FactStatus) :
    specificConsent.expected ⟨.negated, .negated, .established, .negated, r, c⟩ =
      .negated := by rfl

@[legal_model] def clinicalResearch :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_076", "2021-08-20", 26, "1"⟩,
        "医师开展药物、医疗器械临床试验和其他医学临床研究应当符合国家有关规定，遵守医学伦理规范，依法通过伦理审查，取得书面知情同意。"⟩
     methods := [.literal]
     conclusion := "符合国家有关规定、遵守医学伦理规范、依法通过伦理审查、书面知情同意四项并列。"
     scopeNote := "限医师开展本条医学临床研究。普通诊疗中的明确同意未必是书面知情同意。"
     externalFacts := ["同一研究的规定符合性、伦理遵守、审查结果和书面知情同意分别核实。"] },
   fun compliant ethical reviewed written => (compliant.and ethical).and (reviewed.and written)⟩

theorem research_iff (c e r w : FactStatus) :
    clinicalResearch.expected c e r w = .established ↔
      (c = .established ∧ e = .established) ∧ r = .established ∧ w = .established := by
  simp only [clinicalResearch, FactStatus.and_eq_established_iff]

theorem review_cannot_replace_writing (c e r : FactStatus) :
    clinicalResearch.expected c e r .negated = .negated := by
  cases c <;> cases e <;> cases r <;> rfl

/-- 拒绝急救与立即实施相应措施的特别许可是两个独立问题。 -/
@[legal_model] structure RescueCheck where
  refusalBreach : FactStatus
  immediateRoute : FactStatus

@[legal_model] def rescue :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → RescueCheck) :=
  ⟨{ source := ⟨⟨.registered "cn_04_076", "2021-08-20", 27, "2"⟩,
        "因抢救生命垂危的患者等紧急情况，不能取得患者或者其近亲属意见的，经医疗机构负责人或者授权的负责人批准，可以立即实施相应的医疗措施。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_04_076", "2021-08-20", 27, "1"⟩,
        "对需要紧急救治的患者，医师应当采取紧急措施进行诊治，不得拒绝急救处置。"⟩, .relatedProvision,
        "第一款另列不得拒绝急救处置的义务，不能用第二款批准条件限缩。"⟩]
     conclusion := "紧急情况、意见不能取得、两种负责人中有一方批准才具备第二款路径。拒绝急救另核。"
     scopeNote := "仅核相应医疗措施。不评价全部诊治义务、民事责任或其他紧急处置依据。"
     externalFacts := ["急救需要与拒绝处置事实，是否属第二款紧急情况（不限生命垂危）。",
       "依法综合核定不能取得患者或者其近亲属意见，不能以患者未签字代替。",
       "医疗机构负责人批准及授权的负责人批准分别核实。"] },
   fun needs refused urgent unavailable head delegate =>
     ⟨needs.and refused, urgent.and (unavailable.and (head.or delegate))⟩⟩

theorem immediate_route_iff (n r u x h a : FactStatus) :
    (rescue.expected n r u x h a).immediateRoute = .established ↔
      u = .established ∧ x = .established ∧ (h = .established ∨ a = .established) := by
  simp only [rescue, FactStatus.and_eq_established_iff, either]

theorem refusal_independent_of_approval (n r u x h a : FactStatus) :
    (rescue.expected n r u x h a).refusalBreach = .established ↔
      n = .established ∧ r = .established := by
  simp only [rescue, FactStatus.and_eq_established_iff]

theorem delegate_preserves_unknown_opinion (n r h : FactStatus) :
    (rescue.expected n r .established .undetermined h .established).immediateRoute =
      .undetermined := by cases h <;> rfl

theorem refusal_without_immediate_route (u x : FactStatus) :
    let result := rescue.expected .established .established u x .negated .negated
    result.refusalBreach = .established ∧ result.immediateRoute = .negated := by
  cases u <;> cases x <;> exact ⟨rfl, rfl⟩

@[legal_model] def unlistedUse :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_076", "2021-08-20", 29, "2"⟩,
        "在尚无有效或者更好治疗手段等特殊情况下，医师取得患者明确知情同意后，可以采用药品说明书中未明确但具有循证医学证据的药品用法实施治疗。医疗机构应当建立管理制度，对医师处方、用药医嘱的适宜性进行审核，严格规范医师用药行为。"⟩
     methods := [.literal]
     conclusion := "特殊情况、患者事先明确知情同意、说明书未明确的用法及循证医学证据须同时具备。"
     scopeNote := "仅核第二款首句许可路径。常规用药、机构审核义务及其他限制分开评价。"
     externalFacts := ["特殊情况依法核定，不把列举情形封闭化。",
       "患者本人明确知情同意及时序、说明书记载和对该用法的循证医学证据。"] },
   fun special priorConsent unlisted evidence =>
     (special.and priorConsent).and (unlisted.and evidence)⟩

theorem unlisted_use_iff (s p u e : FactStatus) :
    unlistedUse.expected s p u e = .established ↔
      (s = .established ∧ p = .established) ∧ u = .established ∧ e = .established := by
  simp only [unlistedUse, FactStatus.and_eq_established_iff]

theorem evidence_still_required (s p u : FactStatus) :
    unlistedUse.expected s p u .negated = .negated := by
  cases s <;> cases p <;> cases u <;> rfl

theorem relative_path_does_not_supply_patient_consent (p : FactStatus) :
    specificConsent.expected ⟨.established, .negated, .negated, .negated,
      .established, .established⟩ = .established ∧
    unlistedUse.expected .established p .established .established = p := by
  cases p <;> exact ⟨rfl, rfl⟩

example : specificConsent.expected
    ⟨.negated, .undetermined, .negated, .negated, .established, .established⟩ =
      .undetermined := by rfl

example : clinicalResearch.expected .established .established .undetermined .established =
    .undetermined := by rfl

example : (rescue.expected .established .negated .established .established
    .negated .established).immediateRoute = .established := by rfl

example : unlistedUse.expected .established .negated .established .established =
    .negated := by rfl

/-! ## NormVerify 逐条原文—规则机器对照投影（第25、26、27、29条） -/

/-- 第25条第1句：医师在诊疗活动中向患者说明病情、医疗措施等一般告知义务。 -/
@[legal_model, legal_non_action] inductive Art25GeneralDuty where
  | explainConditionAndMeasures
  deriving DecidableEq, Repr

@[legal_model] def art25GeneralScope : LegalModel (List Art25GeneralDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_076", "2021-08-20"⟩ (.ordinary 25) "1"
    "医师在诊疗活动中应当向患者说明病情、医疗措施和其他需要告知的事项。").literalModel
    "医师在诊疗活动中应当向患者说明病情、医疗措施和其他需要告知的事项。"
    "对应第25条第1句。"
    [.explainConditionAndMeasures]

@[legal_model] def art25GeneralMapping : LegalModel.EnumerationMapping art25GeneralScope :=
  art25GeneralScope.mapSingle "医师在诊疗活动中应当向患者说明病情、医疗措施和其他需要告知的事项"

@[norm_projection] def art25GeneralProjection :
    LegalModel.EnumerationProjection art25GeneralScope :=
  art25GeneralMapping.statement .duty "医师"
    (decode := art25GeneralMapping.decodeWrapped "医师在诊疗活动中应当")
    (prerequisites := ["在诊疗活动中"])

/-- 第25条第2句前段：手术、特殊检查、特殊治疗向患者具体说明并取得明确同意义务。 -/
@[legal_model, legal_non_action] inductive Art25SpecialDuty where
  | explainRisksAndGetConsent
  deriving DecidableEq, Repr

@[legal_model] def art25SpecialScope : LegalModel (List Art25SpecialDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_076", "2021-08-20"⟩ (.ordinary 25) "1"
    "需要实施手术、特殊检查、特殊治疗的，医师应当及时向患者具体说明医疗风险、替代医疗方案等情况，并取得其明确同意；").literalModel
    "需要实施手术、特殊检查、特殊治疗的，医师应当及时向患者具体说明风险和替代方案并取得明确同意。"
    "对应第25条第2句前段。"
    [.explainRisksAndGetConsent]

@[legal_model] def art25SpecialMapping : LegalModel.EnumerationMapping art25SpecialScope :=
  art25SpecialScope.mapSingle
    "需要实施手术、特殊检查、特殊治疗的，医师应当及时向患者具体说明医疗风险、替代医疗方案等情况，并取得其明确同意"

@[norm_projection] def art25SpecialProjection :
    LegalModel.EnumerationProjection art25SpecialScope :=
  art25SpecialMapping.statement .duty "医师"
    (decode := art25SpecialMapping.decodeWrapped "需要实施手术、特殊检查、特殊治疗的，医师应当")
    (prerequisites := ["需要实施手术、特殊检查、特殊治疗"])
    (proceduralTiming := some "及时")

/-- 第25条第2句后段：不能或不宜向患者说明时向近亲属说明并取得明确同意义务。 -/
@[legal_model, legal_non_action] inductive Art25RelativeDuty where
  | explainRelativeAndGetConsent
  deriving DecidableEq, Repr

@[legal_model] def art25RelativeScope : LegalModel (List Art25RelativeDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_076", "2021-08-20"⟩ (.ordinary 25) "1"
    "不能或者不宜向患者说明的，应当向患者的近亲属说明，并取得其明确同意。").literalModel
    "不能或者不宜向患者说明的，应当向患者的近亲属说明并取得其明确同意。"
    "对应第25条第2句后段。"
    [.explainRelativeAndGetConsent]

@[legal_model] def art25RelativeMapping : LegalModel.EnumerationMapping art25RelativeScope :=
  art25RelativeScope.mapSingle "不能或者不宜向患者说明的，应当向患者的近亲属说明，并取得其明确同意"

@[norm_projection] def art25RelativeProjection :
    LegalModel.EnumerationProjection art25RelativeScope :=
  art25RelativeMapping.statement .duty "医师"
    (decode := art25RelativeMapping.decodeWrapped "不能或者不宜向患者说明的，应当")
    (prerequisites := ["不能或者不宜向患者说明"])

/-- 第26条医师开展临床试验和医学临床研究合规、伦理审查与书面知情同意义务。 -/
@[legal_model, legal_non_action] inductive Art26ResearchDuty where
  | complyEthicsReviewAndWrittenConsent
  deriving DecidableEq, Repr

@[legal_model] def art26Scope : LegalModel (List Art26ResearchDuty) :=
  ⟨clinicalResearch.reading, [.complyEthicsReviewAndWrittenConsent]⟩

@[legal_model] def art26Mapping : LegalModel.EnumerationMapping art26Scope :=
  art26Scope.mapSingle
    "医师开展药物、医疗器械临床试验和其他医学临床研究应当符合国家有关规定，遵守医学伦理规范，依法通过伦理审查，取得书面知情同意"

@[norm_projection] def art26Projection : LegalModel.EnumerationProjection art26Scope :=
  art26Mapping.statement .duty "医师"
    (decode := art26Mapping.decodeWrapped "医师")
    (prerequisites := ["开展药物、医疗器械临床试验和其他医学临床研究"])

/-- 第27条第1款前段：对需要紧急救治的患者采取紧急措施诊治义务。 -/
@[legal_model, legal_non_action] inductive Art27p1TreatDuty where
  | takeEmergencyMeasures
  deriving DecidableEq, Repr

@[legal_model] def art27p1TreatScope : LegalModel (List Art27p1TreatDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_076", "2021-08-20"⟩ (.ordinary 27) "1"
    "对需要紧急救治的患者，医师应当采取紧急措施进行诊治，不得拒绝急救处置。").literalModel
    "对需要紧急救治的患者，医师应当采取紧急措施进行诊治，不得拒绝急救处置。"
    "对应第27条第1款第1抽取记录。"
    [.takeEmergencyMeasures]

@[legal_model] def art27p1TreatMapping : LegalModel.EnumerationMapping art27p1TreatScope :=
  art27p1TreatScope.mapSingle "对需要紧急救治的患者，医师应当采取紧急措施进行诊治，不得拒绝急救处置"

@[norm_projection] def art27p1TreatProjection :
    LegalModel.EnumerationProjection art27p1TreatScope :=
  art27p1TreatMapping.statement .duty "医师"
    (decode := art27p1TreatMapping.decodeWrapped "对需要紧急救治的患者，医师应当" "，不得拒绝急救处置")
    (prerequisites := ["对需要紧急救治的患者"])

/-- 第27条第1款后段：不得拒绝急救处置禁令。 -/
@[legal_model, legal_non_action] inductive Art27p1NoRefusal where
  | noRefusalOfEmergencyTreatment
  deriving DecidableEq, Repr

@[legal_model] def art27p1NoRefusalScope : LegalModel (List Art27p1NoRefusal) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_076", "2021-08-20"⟩ (.ordinary 27) "1"
    "不得拒绝急救处置。").literalModel
    "对需要紧急救治的患者不得拒绝急救处置。"
    "对应第27条第1款第2抽取记录。"
    [.noRefusalOfEmergencyTreatment]

@[legal_model] def art27p1NoRefusalMapping : LegalModel.EnumerationMapping art27p1NoRefusalScope :=
  art27p1NoRefusalScope.mapSingle "不得拒绝急救处置"

@[norm_projection] def art27p1NoRefusalProjection :
    LegalModel.EnumerationProjection art27p1NoRefusalScope :=
  art27p1NoRefusalMapping.statement .prohibition "医师"
    (decode := art27p1NoRefusalMapping.decodeWrapped "不得")
    (prerequisites := ["对需要紧急救治的患者"])

/-- 第27条第2款各规范要件：将上游已结构化抽取的紧急前提与立即实施措施短动作，
与上游抽取记录缺失的实质批准条件（经医疗机构负责人或者授权的负责人批准）显式分离。 -/
@[legal_model, legal_non_action] inductive Art27p2ImmediatePerm where
  | urgentUnavailablePrerequisite
  | immediateEmergencyMeasures
  | headOrDelegateApproval
  deriving DecidableEq, Repr

@[legal_model] def art27p2Scope : LegalModel (List Art27p2ImmediatePerm) :=
  rescue.reading.source.literalModel
    "紧急且不能取得患者或者其近亲属意见时，医师可以立即实施相应的医疗措施（本投影仅核对上游抽取记录已承载的紧急前提与立即实施措施短动作，不含实质批准条件）。"
    "仅对应第27条第2款上游抽取记录（`S076.i_50`）已覆盖的紧急前提与短动作；经医疗机构负责人或者授权的负责人批准之实质许可条件单列于 `art27p2ApprovalScope` 待核。"
    [.urgentUnavailablePrerequisite, .immediateEmergencyMeasures]

@[legal_model] def art27p2Mapping : LegalModel.EnumerationMapping art27p2Scope :=
  art27p2Scope.mapAtoms
    [("因抢救生命垂危的患者等紧急情况，不能取得患者或者其近亲属意见的", .urgentUnavailablePrerequisite),
     ("可以立即实施相应的医疗措施", .immediateEmergencyMeasures)]

theorem art27p2Mapping_decode_pinned :
    art27p2Mapping.decode "因抢救生命垂危的患者等紧急情况，不能取得患者或者其近亲属意见的" = some [.urgentUnavailablePrerequisite] ∧
    art27p2Mapping.decode "可以立即实施相应的医疗措施" = some [.immediateEmergencyMeasures] := by
  decide


@[norm_projection] def art27p2Projection : LegalModel.EnumerationProjection art27p2Scope :=
  art27p2Mapping.statement .permission "医师"
    (decode := fun text => do
      guard (text == "立即实施相应的医疗措施")
      let cond ← art27p2Mapping.decode "因抢救生命垂危的患者等紧急情况，不能取得患者或者其近亲属意见的"
      let act ← art27p2Mapping.decode "可以立即实施相应的医疗措施"
      return cond ++ act)
    (prerequisites := ["因抢救生命垂危的患者等紧急情况，不能取得患者或者其近亲属意见"])
    (proceduralTiming := some "立即")
    (variants := [(fun _ => "实施相应的医疗措施", none)])

/-- 第27条第2款实质批准条件（经医疗机构负责人或者授权的负责人批准）：
上游全国抽取记录（`S076.i_50`）仅在 `cond` 中保留紧急与不能取得意见前提，未结构化抽取批准条件；
此处保留原文词项映射并单列为未投影段落，不声明 `@[norm_projection]`，在整条核验中明确标示该实质许可条件待核。 -/
@[legal_model] def art27p2ApprovalScope : LegalModel (List Art27p2ImmediatePerm) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_076", "2021-08-20"⟩ (.ordinary 27) "2"
    "经医疗机构负责人或者授权的负责人批准").literalModel
    "医疗机构负责人批准与授权的负责人批准为二选一的实质许可条件。"
    "仅保留第27条第2款批准条件的原文词项映射；因上游抽取记录缺少批准条件结构化字段，本项不声明对照投影，在整条结论中单列为待核缺口。"
    [.headOrDelegateApproval]

@[legal_model] def art27p2ApprovalMapping : LegalModel.EnumerationMapping art27p2ApprovalScope :=
  art27p2ApprovalScope.mapSingleExplicit "经医疗机构负责人或者授权的负责人批准" [.headOrDelegateApproval]

/-- 第27条第2款批准条件三情形对照（保留原业务函数 `rescue` 及第一款独立判断）：
区分（1）批准二选一、（2）删去批准（如当前上游抽取记录缺失批准字段）、（3）将二选一误写为两者同时批准，
并确认短动作投影 `art27p2Projection` 不得把缺批准条件的短动作当作已核实批准条件。 -/
theorem art27p2_approval_prerequisite_distinguished (n r : FactStatus) :
    (art27p2ApprovalMapping.decode "经医疗机构负责人或者授权的负责人批准" =
        some [.headOrDelegateApproval] ∧
     (rescue.expected n r .established .established .established .negated).immediateRoute = .established ∧
     (rescue.expected n r .established .established .negated .established).immediateRoute = .established) ∧
    (art27p2ApprovalMapping.decode "因抢救生命垂危的患者等紧急情况，不能取得患者或者其近亲属意见" = none ∧
     art27p2ApprovalMapping.decode "" = none ∧
     art27p2Projection.decode "立即实施相应的医疗措施" =
        some [.urgentUnavailablePrerequisite, .immediateEmergencyMeasures] ∧
     (rescue.expected n r .established .established .negated .negated).immediateRoute = .negated ∧
     (rescue.expected n r .established .established .negated .undetermined).immediateRoute = .undetermined) ∧
    (art27p2ApprovalMapping.decode "经医疗机构负责人和授权的负责人批准" = none ∧
     art27p2ApprovalMapping.decode "经医疗机构负责人和授权的负责人共同批准" = none ∧
     (rescue.expected n r .established .established .negated .established).immediateRoute ≠
       (FactStatus.established.and (FactStatus.established.and (FactStatus.negated.and .established)))) := by
  cases n <;> cases r <;> decide

/-- 第27条第3款前句鼓励公共场所急救词项映射（补足上游抽取省略句首部分）。 -/
@[legal_model, legal_non_action] inductive Art27p3Encourage where
  | encouragePublicFirstAid
  deriving DecidableEq, Repr

@[legal_model] def art27p3EncourageScope : LegalModel (List Art27p3Encourage) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_076", "2021-08-20"⟩ (.ordinary 27) "3"
    "国家鼓励医师积极参与公共交通工具等公共场所急救服务；医师因自愿实施急救造成受助人损害的，不承担民事责任。").literalModel
    "国家鼓励医师积极参与公共交通工具等公共场所急救服务。"
    "对应第27条第3款前句。"
    [.encouragePublicFirstAid]

@[legal_model] def art27p3EncourageMapping : LegalModel.EnumerationMapping art27p3EncourageScope :=
  art27p3EncourageScope.mapSingle "国家鼓励医师积极参与公共交通工具等公共场所急救服务"

/-- 第27条第3款自愿急救免除民事责任豁免（含上游抽取省略首句鼓励条款之边界）。 -/
@[legal_model, legal_non_action] inductive Art27p3GoodSamaritan where
  | civilLiabilityExemption
  deriving DecidableEq, Repr

@[legal_model] def art27p3Scope : LegalModel (List Art27p3GoodSamaritan) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_076", "2021-08-20"⟩ (.ordinary 27) "3"
    "医师因自愿实施急救造成受助人损害的，不承担民事责任。").literalModel
    "医师因自愿实施急救造成受助人损害的不承担民事责任。"
    "对应第27条第3款免责抽取记录。"
    [.civilLiabilityExemption]

@[legal_model] def art27p3Mapping : LegalModel.EnumerationMapping art27p3Scope :=
  art27p3Scope.mapSingle "医师因自愿实施急救造成受助人损害的，不承担民事责任"

@[norm_projection] def art27p3Projection : LegalModel.EnumerationProjection art27p3Scope :=
  art27p3Mapping.statement .exemption "医师"
    (decode := art27p3Mapping.decodeWrapped "医师因自愿实施急救造成受助人损害的，")
    (prerequisites := ["因自愿实施急救造成受助人损害"])

/-- 第29条第1款合理用药原则义务。 -/
@[legal_model, legal_non_action] inductive Art29p1RationalDrugDuty where
  | followRationalDrugPrinciples
  deriving DecidableEq, Repr

@[legal_model] def art29p1Scope : LegalModel (List Art29p1RationalDrugDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_076", "2021-08-20"⟩ (.ordinary 29) "1"
    "医师应当坚持安全有效、经济合理的用药原则，遵循药品临床应用指导原则、临床诊疗指南和药品说明书等合理用药。").literalModel
    "医师应当坚持安全有效、经济合理的用药原则并遵循指南和说明书合理用药。"
    "对应第29条第1款。"
    [.followRationalDrugPrinciples]

@[legal_model] def art29p1Mapping : LegalModel.EnumerationMapping art29p1Scope :=
  art29p1Scope.mapSingle
    "医师应当坚持安全有效、经济合理的用药原则，遵循药品临床应用指导原则、临床诊疗指南和药品说明书等合理用药"

@[norm_projection] def art29p1Projection : LegalModel.EnumerationProjection art29p1Scope :=
  art29p1Mapping.statement .duty "医师"
    (decode := art29p1Mapping.decodeWrapped "医师应当")

/-- 第29条第2款前句：特殊情况下经患者明确知情同意采用循证超说明书用法许可。 -/
@[legal_model, legal_non_action] inductive Art29p2OffLabelPerm where
  | evidenceBasedOffLabelUse
  deriving DecidableEq, Repr

@[legal_model] def art29p2OffLabelScope : LegalModel (List Art29p2OffLabelPerm) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_076", "2021-08-20"⟩ (.ordinary 29) "2"
    "在尚无有效或者更好治疗手段等特殊情况下，医师取得患者明确知情同意后，可以采用药品说明书中未明确但具有循证医学证据的药品用法实施治疗。").literalModel
    "特殊情况下取得患者明确知情同意后，医师可采用具有循证医学证据的超说明书药品用法治疗。"
    "对应第29条第2款第1句。"
    [.evidenceBasedOffLabelUse]

@[legal_model] def art29p2OffLabelMapping : LegalModel.EnumerationMapping art29p2OffLabelScope :=
  art29p2OffLabelScope.mapSingle
    "在尚无有效或者更好治疗手段等特殊情况下，医师取得患者明确知情同意后，可以采用药品说明书中未明确但具有循证医学证据的药品用法实施治疗"

@[norm_projection] def art29p2OffLabelProjection :
    LegalModel.EnumerationProjection art29p2OffLabelScope :=
  art29p2OffLabelMapping.statement .permission "医师"
    (decode := art29p2OffLabelMapping.decodeWrapped
      "在尚无有效或者更好治疗手段等特殊情况下，医师取得患者明确知情同意后，可以")
    (prerequisites := ["在尚无有效或者更好治疗手段等特殊情况下，取得患者明确知情同意"])

/-- 第29条第2款后句：医疗机构建立处方和用药医嘱适宜性审核制度义务。 -/
@[legal_model, legal_non_action] inductive Art29p2AuditDuty where
  | establishPrescriptionAuditSystem
  deriving DecidableEq, Repr

@[legal_model] def art29p2AuditScope : LegalModel (List Art29p2AuditDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_076", "2021-08-20"⟩ (.ordinary 29) "2"
    "医疗机构应当建立管理制度，对医师处方、用药医嘱的适宜性进行审核，严格规范医师用药行为。").literalModel
    "医疗机构应当建立管理制度审核医师处方与用药医嘱适宜性。"
    "对应第29条第2款第2句。"
    [.establishPrescriptionAuditSystem]

@[legal_model] def art29p2AuditMapping : LegalModel.EnumerationMapping art29p2AuditScope :=
  art29p2AuditScope.mapSingle
    "医疗机构应当建立管理制度，对医师处方、用药医嘱的适宜性进行审核，严格规范医师用药行为"

@[norm_projection] def art29p2AuditProjection :
    LegalModel.EnumerationProjection art29p2AuditScope :=
  art29p2AuditMapping.statement .duty "医疗机构"
    (decode := art29p2AuditMapping.decodeWrapped "医疗机构应当")

end CnLaw.Semantics.Administrative.Physicians.ClinicalConsent
