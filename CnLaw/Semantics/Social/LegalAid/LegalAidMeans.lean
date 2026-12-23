import CnLaw.Generated.Social.LegalAidLaw
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
《中华人民共和国法律援助法》（2021-08-20 通过，2022-01-01 施行）第 32、42 条。
每次计算只处理同一申请。材料按所证明的类别记录，不跨类别借用。
结果仅表示两条各自的触发情况。详见 docs/legal-mapping.md。
-/
namespace CnLaw.Semantics.LegalAidMeans

open CnLaw CnLaw.Generated.LegalAidLaw CnLaw.LawSource CnLaw.Interpretation
open CnLaw.Semantics.Shared.ActionVocabulary (Action)

@[legal_auxiliary "核验法律援助法骨架第 32、42 条有效款项及子项路径，不引入额外法律判断"]
theorem source_items :
    sec_32.live "1" = true ∧ sec_42.live "1" = true ∧
    [1,2,3,4,5].all (fun i => sec_32.hasPath [1,i]) = true ∧
    [1,2,3,4].all (fun i => sec_42.hasPath [1,i]) = true := by decide

/-- 第 32 条。配对事实须针对同一人、行为或案件。 -/
@[legal_model] structure Grounds where
  heroOrMartyrCloseRelative : Bool := false
  protectsTheirPersonalityRights : Bool := false
  civilRightsFromBraveAct : Bool := false
  acquittedOnRetrial : Bool := false
  seeksStateCompensationForCase : Bool := false
  abused : Bool := false
  abandoned : Bool := false
  sufferedDomesticViolence : Bool := false
  assertsRelatedRights : Bool := false
  otherStatutoryCircumstance : Bool := false
  deriving Repr

@[legal_model] def unrestricted (g : Grounds) : Bool :=
  (g.heroOrMartyrCloseRelative && g.protectsTheirPersonalityRights) ||
  g.civilRightsFromBraveAct ||
  (g.acquittedOnRetrial && g.seeksStateCompensationForCase) ||
  ((g.abused || g.abandoned || g.sufferedDomesticViolence) && g.assertsRelatedRights) ||
  g.otherStatutoryCircumstance

/-- 第 42 条第（一）项的“等”与第（四）项分开。 -/
@[legal_model, legal_non_action] inductive Group where
  | minor | elderly | disabled | otherSpecified
  deriving Repr, DecidableEq

@[legal_auxiliary "第 42 条四类免予核查人员载荷类型，具体法定列举项由下述枚举模型显式映射"]
inductive Category where
  | specified (group : Group) (noFixedLivelihood : Bool)
  | socialAssistance | judicialAssistance | preferentialTreatment
  | migrantWorkerInCity
  | otherStatutoryPerson
  deriving Repr

@[legal_model] structure Claims where
  paymentOfRemuneration : Bool := false
  workAccidentPersonalInjuryDamages : Bool := false
  deriving Repr

/-- supported 表示有材料足以证明本项人员事实，含第（一）项的生活来源条件。 -/
@[legal_model] structure Evidence where
  category : Category
  supported : Bool
  deriving Repr

@[legal_model] def matchesClaim (c : Claims) : Category → Bool
  | .specified _ noFixedLivelihood => noFixedLivelihood
  | .migrantWorkerInCity => c.paymentOfRemuneration || c.workAccidentPersonalInjuryDamages
  | .socialAssistance | .judicialAssistance | .preferentialTreatment | .otherStatutoryPerson => true

@[legal_model] def waived (c : Claims) (es : List Evidence) : Bool :=
  es.any fun e => e.supported && matchesClaim c e.category

@[legal_model] structure Flags where
  noMeansLimit : Bool
  noMeansCheck : Bool
  deriving Repr, DecidableEq

@[legal_model] def evaluate (g : Grounds) (c : Claims) (es : List Evidence) : Flags :=
  ⟨unrestricted g, waived c es⟩

/-! ## 法源—解释绑定与逐条 NormVerify 机器对照（第 32、42 条） -/

/-- 第 32 条五项不受经济困难条件限制的事由。 -/
@[legal_model, legal_non_action] inductive Art32ExemptionGround where
  | heroOrMartyrPersonalityRights
  | braveActCivilRights
  | retrialAcquittalStateCompensation
  | abuseAbandonmentDomesticViolence
  | otherStatutory
  deriving DecidableEq, Repr

/-- 第 42 条四项免予核查经济困难状况的人员类别。 -/
@[legal_model, legal_non_action] inductive Art42WaiverCategory where
  | specifiedNoFixedLivelihood
  | assistanceOrPreferential
  | migrantWorkerWageOrWorkInjury
  | otherStatutoryPerson
  deriving DecidableEq, Repr

/-- 第 32 条与第 42 条的两项法定豁免效果。 -/
@[legal_model, legal_non_action] inductive MeansExemptionEffect where
  | exemptFromMeansCondition
  | waiveMeansVerification
  deriving DecidableEq, Repr

@[legal_model] def art32GroundsScope : LegalModel (List Art32ExemptionGround) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_06_027", "2021-08-20"⟩ (.ordinary 32) "1"
      "有下列情形之一，当事人申请法律援助的，不受经济困难条件的限制：\n（一）英雄烈士近亲属为维护英雄烈士的人格权益；\n（二）因见义勇为行为主张相关民事权益；\n（三）再审改判无罪请求国家赔偿；\n（四）遭受虐待、遗弃或者家庭暴力的受害人主张相关权益；\n（五）法律、法规、规章规定的其他情形。")
    "列明当事人申请法律援助不受经济困难条件限制的五项法定情形。"
    "仅列明第 32 条豁免事由，与 `unrestricted` 规则函数对应。"
    [.heroOrMartyrPersonalityRights, .braveActCivilRights, .retrialAcquittalStateCompensation,
     .abuseAbandonmentDomesticViolence, .otherStatutory]

@[legal_model] def art32GroundsMapping : LegalModel.EnumerationMapping art32GroundsScope :=
  art32GroundsScope.mapAtoms [
    ("英雄烈士近亲属为维护英雄烈士的人格权益", .heroOrMartyrPersonalityRights),
    ("因见义勇为行为主张相关民事权益", .braveActCivilRights),
    ("再审改判无罪请求国家赔偿", .retrialAcquittalStateCompensation),
    ("遭受虐待、遗弃或者家庭暴力的受害人主张相关权益", .abuseAbandonmentDomesticViolence),
    ("法律、法规、规章规定的其他情形", .otherStatutory)
  ]

/-- 第 32 条统领句：有下列情形之一，当事人申请法律援助的，不受经济困难条件的限制。 -/
@[legal_model] def art32IntroScope : LegalModel (List MeansExemptionEffect) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_06_027", "2021-08-20"⟩ (.ordinary 32) "1"
      "有下列情形之一，当事人申请法律援助的，不受经济困难条件的限制：")
    "符合第 32 条五项情形之一的当事人申请法律援助，不受经济困难条件限制。"
    "仅覆盖第 32 条豁免统领句，五项具体情形由 `art32GroundsScope` 显式映射。"
    [.exemptFromMeansCondition]

@[legal_model] def art32IntroMapping : LegalModel.EnumerationMapping art32IntroScope :=
  art32IntroScope.mapSingleExplicit "有下列情形之一，当事人申请法律援助的，不受经济困难条件的限制" [.exemptFromMeansCondition]

@[norm_projection] def art32IntroProjection :
    LegalModel.EnumerationProjection art32IntroScope :=
  art32IntroMapping.statement .exemption "当事人"
    (decode := art32IntroMapping.decodeWrapped "有下列情形之一，当事人申请法律援助的，" "")
    (prerequisites := ["申请法律援助", "有下列情形之一"])
    (variants := [(fun t => t.replace "不受" "必须符合", none)])
    (wrongActors := ["法律援助机构"])

@[legal_model] def art42CategoriesScope : LegalModel (List Art42WaiverCategory) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_06_027", "2021-08-20"⟩ (.ordinary 42) "1"
      "法律援助申请人有材料证明属于下列人员之一的，免予核查经济困难状况：\n（一）无固定生活来源的未成年人、老年人、残疾人等特定群体；\n（二）社会救助、司法救助或者优抚对象；\n（三）申请支付劳动报酬或者请求工伤事故人身损害赔偿的进城务工人员；\n（四）法律、法规、规章规定的其他人员。")
    "列明有材料证明即可免予核查经济困难状况的四类法定人员。"
    "与 `matchesClaim`、`waived` 对应，第（一）项特定群体进一步由 `art42GroupScope` 细分。"
    [.specifiedNoFixedLivelihood, .assistanceOrPreferential,
     .migrantWorkerWageOrWorkInjury, .otherStatutoryPerson]

@[legal_model] def art42CategoriesMapping : LegalModel.EnumerationMapping art42CategoriesScope :=
  art42CategoriesScope.mapAtoms [
    ("无固定生活来源的未成年人、老年人、残疾人等特定群体", .specifiedNoFixedLivelihood),
    ("社会救助、司法救助或者优抚对象", .assistanceOrPreferential),
    ("申请支付劳动报酬或者请求工伤事故人身损害赔偿的进城务工人员", .migrantWorkerWageOrWorkInjury),
    ("法律、法规、规章规定的其他人员", .otherStatutoryPerson)
  ]

@[legal_model] def art42GroupScope : LegalModel (List Group) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_06_027", "2021-08-20"⟩ (.ordinary 42) "1.1"
      "（一）无固定生活来源的未成年人、老年人、残疾人等特定群体；")
    "第 42 条第（一）项列明未成年人、老年人、残疾人及等字涵盖的其他特定群体。"
    "仅覆盖第（一）项特定群体分类，须同时核查无固定生活来源要件。"
    [.minor, .elderly, .disabled, .otherSpecified]

@[legal_model] def art42GroupMapping : LegalModel.EnumerationMapping art42GroupScope :=
  art42GroupScope.mapAtoms [
    ("未成年人", .minor),
    ("老年人", .elderly),
    ("残疾人", .disabled),
    ("等特定群体", .otherSpecified)
  ]

/-- 第 42 条统领句：法律援助申请人有材料证明属于下列人员之一的，免予核查经济困难状况。 -/
@[legal_model] def art42IntroScope : LegalModel (List MeansExemptionEffect) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_06_027", "2021-08-20"⟩ (.ordinary 42) "1"
      "法律援助申请人有材料证明属于下列人员之一的，免予核查经济困难状况：")
    "申请人有材料证明属于第 42 条四类人员之一的，免予核查经济困难状况。"
    "仅覆盖第 42 条免予核查统领句，四类人员详见 `art42CategoriesScope`。"
    [.waiveMeansVerification]

@[legal_model] def art42IntroMapping : LegalModel.EnumerationMapping art42IntroScope :=
  art42IntroScope.mapSingleExplicit "法律援助申请人有材料证明属于下列人员之一的，免予核查经济困难状况" [.waiveMeansVerification]

@[norm_projection] def art42IntroProjection :
    LegalModel.EnumerationProjection art42IntroScope :=
  art42IntroMapping.statement .exemption "法律援助申请人"
    (decode := art42IntroMapping.decodeWrapped "法律援助申请人有材料证明属于下列人员之一的，" "")
    (prerequisites := ["有材料证明属于下列人员之一：无固定生活来源的未成年人、老年人、残疾人等特定群体；社会救助、司法救助或者优抚对象；申请支付劳动报酬或者请求工伤事故人身损害赔偿的进城务工人员；法律、法规、规章规定的其他人员"])
    (variants := [(fun t => t.replace "免予核查" "逐项核查", none)])
    (wrongActors := ["法律援助机构"])

/-- 将 `unrestricted`、`matchesClaim`、`waived`、`evaluate` 直接绑定至第 32 条与第 42 条。 -/
@[legal_model] def legalAidMeansRulesModel :
    LegalModel ((Grounds → Bool) × (Claims → Category → Bool) ×
      (Claims → List Evidence → Bool) × (Grounds → Claims → List Evidence → Flags)) :=
  art32GroundsScope.withRelatedSources
    [(art42CategoriesScope.reading.source, "第 42 条免予核查经济困难状况的四类法定人员及证明材料规则。")]
    (unrestricted, matchesClaim, waived, evaluate)
    (conclusion := "综合第 32 条不受经济困难条件限制事由与第 42 条免予核查经济困难状况人员类别，分别输出两项独立标志。")
    (scopeNote := "每次计算只处理同一申请，材料按所证明类别记录、不跨类别借用。")

/-- 锁定 `legalAidMeansRulesModel` 所绑定的综合评估分量与 `evaluate`（及其两项独立输出 `unrestricted`、`waived`）在任意输入下精确一致，防止两项标志错接或调换。 -/
theorem legalAidMeansRulesModel_expected_evaluate (g : Grounds) (c : Claims) (es : List Evidence) :
    legalAidMeansRulesModel.expected.2.2.2 g c es = evaluate g c es ∧
    (legalAidMeansRulesModel.expected.2.2.2 g c es).noMeansLimit = unrestricted g ∧
    (legalAidMeansRulesModel.expected.2.2.2 g c es).noMeansCheck = waived c es :=
  ⟨rfl, rfl, rfl⟩

/-! ## 性质定理与边界核验 -/

theorem unrestricted_iff (g : Grounds) (c : Claims) (es : List Evidence) :
    (evaluate g c es).noMeansLimit = true ↔
      (g.heroOrMartyrCloseRelative = true ∧ g.protectsTheirPersonalityRights = true) ∨
      g.civilRightsFromBraveAct = true ∨
      (g.acquittedOnRetrial = true ∧ g.seeksStateCompensationForCase = true) ∨
      ((g.abused = true ∨ g.abandoned = true ∨ g.sufferedDomesticViolence = true) ∧
        g.assertsRelatedRights = true) ∨ g.otherStatutoryCircumstance = true := by
  simp [evaluate, unrestricted, or_assoc]

theorem waived_iff (g : Grounds) (c : Claims) (es : List Evidence) :
    (evaluate g c es).noMeansCheck = true ↔
      ∃ cat, Evidence.mk cat true ∈ es ∧ matchesClaim c cat = true := by
  simp only [evaluate, waived, List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨cat, b⟩, h, hb, hm⟩
    change b = true at hb
    subst b
    exact ⟨cat, h, hm⟩
  · rintro ⟨cat, h, hm⟩
    exact ⟨⟨cat, true⟩, h, rfl, hm⟩

/-- 增补材料改变结果的充要条件。原有命中不会被新增的不匹配材料抵消。 -/
theorem append_changes_iff (g : Grounds) (c : Claims) (es extra : List Evidence) :
    evaluate g c (es ++ extra) ≠ evaluate g c es ↔
      waived c es = false ∧ waived c extra = true := by
  unfold evaluate
  have h : waived c (es ++ extra) = (waived c es || waived c extra) := by
    simp [waived]
  rw [h]
  cases waived c es <;> cases waived c extra <;> simp

theorem unsupported_irrelevant (g : Grounds) (c : Claims) (cat : Category) (es : List Evidence) :
    evaluate g c (⟨cat, false⟩ :: es) = evaluate g c es := by
  simp [evaluate, waived]

theorem specified_only (g : Grounds) (c : Claims) (k : Group) (noFixed proof : Bool) :
    evaluate g c [⟨.specified k noFixed, proof⟩] =
      ⟨unrestricted g, proof && noFixed⟩ := by
  simp [evaluate, waived, matchesClaim]

theorem worker_only (g : Grounds) (c : Claims) (proof : Bool) :
    evaluate g c [⟨.migrantWorkerInCity, proof⟩] =
      ⟨unrestricted g, proof && (c.paymentOfRemuneration || c.workAccidentPersonalInjuryDamages)⟩ := by
  simp [evaluate, waived, matchesClaim]

theorem residual_only (c : Claims) (circumstance proof : Bool) :
    evaluate { otherStatutoryCircumstance := circumstance } c [⟨.otherStatutoryPerson, proof⟩] =
      ⟨circumstance, proof⟩ := by
  simp [evaluate, unrestricted, waived, matchesClaim]

theorem violence_only (victim related : Bool) :
    evaluate { sufferedDomesticViolence := victim, assertsRelatedRights := related } {} [] =
      ⟨victim && related, false⟩ := by simp [evaluate, unrestricted, waived]

theorem wage_only :
    evaluate {} { paymentOfRemuneration := true } [⟨.migrantWorkerInCity, true⟩] =
      ⟨false, true⟩ := by decide

/-- 不借助兜底项，家暴相关维权与社会救助证明即可实现任意两位结果。 -/
theorem all_combinations (a b : Bool) :
    evaluate { sufferedDomesticViolence := true, assertsRelatedRights := a } {}
      [⟨.socialAssistance, b⟩] = ⟨a, b⟩ := by
  simp [evaluate, unrestricted, waived, matchesClaim]

end CnLaw.Semantics.LegalAidMeans
