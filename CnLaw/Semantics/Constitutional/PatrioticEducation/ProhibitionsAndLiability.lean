import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 中华人民共和国爱国主义教育法（2023年10月24日通过，2024年1月1日起施行）

全国目录编号 `cn_02_053`，依施行日 `2024-01-01` 标识版别；官方发布文本见中国人大网
`http://www.npc.gov.cn/npc/c2/c30834/202310/t20231024_432535.html`。

## 已建模条款与阅读导航
1. **第40条（施行时间边界）**：`effectiveDay`、`inForceOn` 刻画本法自 2024 年 1 月 1 日起施行的时间边界，不推定个案溯及力。
2. **第30条（重大活动与公开宣誓仪式）**：区分第一款四类重大活动（升挂国旗、奏唱国歌）与第二款“依法公开举行”的宣誓仪式（悬挂国旗、奏唱国歌、誓词体现爱国主义精神），突出公开举行前提。
3. **第37条（禁止行为与兜底法源层级）**：列举五类禁止行为，并刻画第（五）项“法律、行政法规禁止的其他行为”的规范层级边界（部门规章、地方性法规等下位规范不直接落入该项）。
4. **第38条（执法部门、分级处置与转致处罚分歧）**：列举八类明列执法部门及五项分级处置措施，并如实并列第38条第一款中“并依照有关法律、行政法规的规定予以处罚”是否以“造成不良社会影响”为前提的两种未定解释口径（`PenaltyReferralReading`），同时刻画缺少外部法律/行政法规处罚依据时的转致依赖边界。
5. **第39条（不履职处分责任）**：限定于“负有爱国主义教育职责的部门、单位”不依法履职的情形，处分对象限于“负有责任的领导人员”和“直接责任人员”，并与第38条禁止行为责任轨道相区分。

## 共用计算口径与模型边界
- 事实条件统一采用 `CnLaw.Organization.FactStatus`（已核定 `.established`、已否定 `.negated`、未核定 `.undetermined`），保留证据未定状态。
- “等部门”“等仪式”保留开放性，明列名单不排除具备法定依据的其他部门或仪式。
- 本模型不替代治安管理处罚法、刑法、国旗法、国歌法、国徽法、英雄烈士保护法或具体处分条例中的实体构成要件与幅度裁量。
-/

namespace CnLaw.Semantics.Constitutional.PatrioticEducation.ProhibitionsAndLiability

open CnLaw CnLaw.Organization CnLaw.DatedReference

/-! ## 第40条：施行日期与时间边界 -/

@[legal_source] def art40Source : LawSource.SourceText where
  provision := ⟨.registered "cn_02_053", "2024-01-01", 40, "1"⟩
  quotation := "本法自2024年1月1日起施行。"

/-- 本法第40条规定的施行日（YYYYMMDD 格式：20240101）。 -/
@[legal_model] def effectiveDay : Day := 20240101

/-- 仅判断日期是否达到本法施行日（2024年1月1日），不推定个案溯及力或过渡安排。 -/
@[legal_model] def inForceOn (day : Day) : Bool :=
  decide (effectiveDay ≤ day)

@[legal_model] def effectiveDateModel : LegalModel (Day → Bool) :=
  ⟨{ source := art40Source
     methods := [.literal]
     conclusion := "本法自2024年1月1日（含当日）起施行，早于该日尚未施行。"
     scopeNote := "仅刻画本法施行起算日；不判断具体案件中的溯及力或跨法衔接。"
     assumptions := ["输入日期为合法公历 YYYYMMDD 整数键。"]
     externalFacts := ["待判断行为或事件发生的实际日期。"] },
   inForceOn⟩

/-- 本法在给定日期已施行，当且仅当该日期不早于 2024 年 1 月 1 日。 -/
theorem inForceOn_iff (day : Day) :
    inForceOn day = true ↔ effectiveDay ≤ day := by
  simp [inForceOn]

example : inForceOn 20231231 = false := by decide
example : inForceOn 20240101 = true := by decide

/-! ## 第30条：重大活动与公开宣誓仪式的国旗国歌要求 -/

@[legal_source] def art30p1Source : LawSource.SourceText where
  provision := ⟨.registered "cn_02_053", "2024-01-01", 30, "1"⟩
  quotation := "组织举办重大庆祝、纪念活动和大型文化体育活动、展览会，应当依法举行庄严、隆重的升挂国旗、奏唱国歌仪式。"

@[legal_source] def art30p2Source : LawSource.SourceText where
  provision := ⟨.registered "cn_02_053", "2024-01-01", 30, "2"⟩
  quotation := "依法公开举行宪法宣誓、军人和预备役人员服役宣誓等仪式时，应当在宣誓场所悬挂国旗、奏唱国歌，誓词应当体现爱国主义精神。"

/-- 第30条第一款明列的四类活动。是否达到“重大”“大型”须外部认定。 -/
@[legal_model, legal_non_action] inductive MajorEventKind where
  | majorCelebration
  | memorialActivity
  | largeCulturalSportsEvent
  | exhibition
  deriving DecidableEq

/-- 第30条第一款明列活动清单。 -/
@[legal_model] def listedMajorEvents : List MajorEventKind :=
  [.majorCelebration, .memorialActivity, .largeCulturalSportsEvent, .exhibition]

@[legal_model] def listedMajorEventsModel : LegalModel (List MajorEventKind) :=
  ⟨{ source := art30p1Source
     methods := [.literal]
     conclusion := "第一款明列重大庆祝、纪念活动、大型文化体育活动和展览会四类活动。"
     scopeNote := "仅表达第一款明列活动类别，不替代“重大”“大型”的实务认定标准。"
     externalFacts := ["具体活动是否属于重大庆祝、纪念活动或大型文化体育活动、展览会。"] },
   listedMajorEvents⟩

@[legal_model] def listedMajorEventsMapping :
    LegalModel.EnumerationMapping listedMajorEventsModel :=
  { entries := [
      ("重大庆祝", [.majorCelebration]),
      ("纪念活动", [.memorialActivity]),
      ("大型文化体育活动", [.largeCulturalSportsEvent]),
      ("展览会", [.exhibition])
    ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第30条第二款明列的宣誓仪式类型；条文含“等仪式”，不排除其他依法公开举行的宣誓仪式。 -/
@[legal_model, legal_non_action] inductive OathCeremonyKind where
  | constitutionalOath
  | militaryServiceOath
  | reservistServiceOath
  deriving DecidableEq

/-- 第30条第二款明列宣誓仪式清单。 -/
@[legal_model] def listedOathCeremonies : List OathCeremonyKind :=
  [.constitutionalOath, .militaryServiceOath, .reservistServiceOath]

@[legal_model] def listedOathCeremoniesModel : LegalModel (List OathCeremonyKind) :=
  ⟨{ source := art30p2Source
     methods := [.literal]
     conclusion := "第二款明列宪法宣誓、军人服役宣誓与预备役人员服役宣誓，并以“等仪式”保留开放性。"
     scopeNote := "仅表达第二款明列宣誓类型，不否定其他依法公开举行的宣誓仪式。"
     externalFacts := ["具体仪式是否属于依法公开举行的宪法宣誓、军人或预备役人员服役宣誓等仪式。"] },
   listedOathCeremonies⟩

@[legal_model] def listedOathCeremoniesMapping :
    LegalModel.EnumerationMapping listedOathCeremoniesModel :=
  { entries := [
      ("宪法宣誓", [.constitutionalOath]),
      ("军人和预备役人员服役宣誓", [.militaryServiceOath, .reservistServiceOath])
    ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第30条第一款与第二款规定的仪式要求类别。 -/
@[legal_model, legal_action] inductive CeremonyRequirement where
  | hoistOrDisplayFlag
  | playAndSingAnthem
  | patrioticOathText
  deriving DecidableEq

/-- 第30条第一款对重大活动明列的仪式要求（不含誓词要求）。 -/
@[legal_model] def majorEventRequirements : List CeremonyRequirement :=
  [.hoistOrDisplayFlag, .playAndSingAnthem]

@[legal_model] def majorEventRequirementsModel : LegalModel (List CeremonyRequirement) :=
  ⟨{ source := art30p1Source
     methods := [.literal]
     conclusion := "组织举办第一款所列活动时，应当依法举行升挂国旗、奏唱国歌仪式。"
     scopeNote := "仅第一款明列的两项仪式要求，具体仪程仍须遵守国旗法、国歌法。"
     externalFacts := ["活动是否属于第一款适用范围以及依法举行仪式的具体规范。"] },
   majorEventRequirements⟩

@[legal_model] def majorEventRequirementsMapping :
    LegalModel.EnumerationMapping majorEventRequirementsModel :=
  { entries := [
      ("升挂国旗", [.hoistOrDisplayFlag]),
      ("奏唱国歌", [.playAndSingAnthem])
    ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第30条第二款对依法公开举行的宣誓仪式明列的三项要求。 -/
@[legal_model] def oathCeremonyRequirements : List CeremonyRequirement :=
  [.hoistOrDisplayFlag, .playAndSingAnthem, .patrioticOathText]

@[legal_model] def oathCeremonyRequirementsModel : LegalModel (List CeremonyRequirement) :=
  ⟨{ source := art30p2Source
     methods := [.literal]
     conclusion := "依法公开举行第二款所列宣誓仪式时，应当在宣誓场所悬挂国旗、奏唱国歌，且誓词应当体现爱国主义精神。"
     scopeNote := "仅第二款明列的三项要求；公开举行是触发前提。"
     externalFacts := ["宣誓仪式是否依法公开举行及其具体类别。"] },
   oathCeremonyRequirements⟩

@[legal_model] def oathCeremonyRequirementsMapping :
    LegalModel.EnumerationMapping oathCeremonyRequirementsModel :=
  { entries := [
      ("悬挂国旗", [.hoistOrDisplayFlag]),
      ("奏唱国歌", [.playAndSingAnthem]),
      ("誓词应当体现爱国主义精神", [.patrioticOathText])
    ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第30条仪式要求的共享动作词汇适配。 -/
@[legal_model] def ceremonyRequirementActionAdapter :
    LegalModel (CeremonyRequirement → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  ⟨{ source := art30p2Source
     methods := [.literal]
     supporting := [⟨art30p1Source, .relatedProvision, "第一款亦包含升挂国旗、奏唱国歌两项仪式要求。"⟩]
     conclusion := "升挂/悬挂国旗与奏唱国歌对应实施仪式行为，誓词体现爱国主义精神对应遵守法定内容要求。"
     scopeNote := "仅记录抽象动作词义成分，不替代具体仪式规范或法律后果。" },
   fun
     | .hoistOrDisplayFlag => [.implement]
     | .playAndSingAnthem => [.implement]
     | .patrioticOathText => [.comply]⟩

/-- 判断第30条第一款各项仪式要求是否触发。 -/
@[legal_model] def majorEventRequirementDue (eventQualifies : FactStatus)
    (req : CeremonyRequirement) : FactStatus :=
  match req with
  | .hoistOrDisplayFlag | .playAndSingAnthem => eventQualifies
  | .patrioticOathText => .negated

@[legal_model] def majorEventRuleModel :
    LegalModel (FactStatus → CeremonyRequirement → FactStatus) :=
  ⟨{ source := art30p1Source
     methods := [.literal]
     conclusion := "符合第一款活动范围时，触发升挂国旗与奏唱国歌要求；第一款不涉及誓词要求。"
     scopeNote := "仅判断第30条第一款触发状态，不排除其他法律的仪式规定。"
     externalFacts := ["活动是否属于重大庆祝、纪念活动或大型文化体育活动、展览会。"] },
   majorEventRequirementDue⟩

/-- 判断第30条第二款各项宣誓仪式要求是否触发；须同时具备宣誓仪式属性与“依法公开举行”前提。 -/
@[legal_model] def oathCeremonyRequirementDue (oathCovered heldPublicly : FactStatus)
    (_req : CeremonyRequirement) : FactStatus :=
  oathCovered.and heldPublicly

@[legal_model] def oathCeremonyRuleModel :
    LegalModel (FactStatus → FactStatus → CeremonyRequirement → FactStatus) :=
  ⟨{ source := art30p2Source
     methods := [.literal]
     conclusion := "第二款三项要求均以宣誓仪式落入适用范围且“依法公开举行”为共同前提。"
     scopeNote := "非公开宣誓仪式不触发本款，但不据此否定其他军事或宪法宣誓规范的要求。"
     externalFacts := ["仪式是否属于宪法宣誓、军人或预备役人员服役宣誓等仪式", "是否依法公开举行"] },
   oathCeremonyRequirementDue⟩

/-- 第30条第二款任一要求成立，当且仅当仪式落入适用范围且依法公开举行。 -/
theorem oathCeremonyRequirementDue_iff (oathCovered heldPublicly : FactStatus)
    (req : CeremonyRequirement) :
    oathCeremonyRequirementDue oathCovered heldPublicly req = .established ↔
      oathCovered = .established ∧ heldPublicly = .established :=
  FactStatus.and_eq_established_iff oathCovered heldPublicly

/-- 第30条第一款不创设誓词要求；第二款在非公开举行时不触发。 -/
theorem art30_publicness_and_oath_boundary (eventQualifies oathCovered : FactStatus)
    (req : CeremonyRequirement) :
    majorEventRequirementDue eventQualifies .patrioticOathText = .negated ∧
    oathCeremonyRequirementDue oathCovered .negated req = .negated := by
  exact ⟨rfl, by cases oathCovered <;> rfl⟩

example : majorEventRequirementDue .established .hoistOrDisplayFlag = .established := by decide
example : majorEventRequirementDue .established .patrioticOathText = .negated := by decide
example : oathCeremonyRequirementDue .established .established .patrioticOathText = .established := by decide
example : oathCeremonyRequirementDue .established .negated .hoistOrDisplayFlag = .negated := by decide
example : oathCeremonyRequirementDue .established .undetermined .playAndSingAnthem = .undetermined := by decide

/-! ## 第37条：禁止行为清单与兜底条款的法源层级边界 -/

@[legal_source] def art37LeadSource : LawSource.SourceText where
  provision := ⟨.registered "cn_02_053", "2024-01-01", 37, "1"⟩
  quotation := "任何公民和组织都应当弘扬爱国主义精神，自觉维护国家安全、荣誉和利益，不得有下列行为："

@[legal_source] def art37Item1Source : LawSource.SourceText where
  provision := ⟨.registered "cn_02_053", "2024-01-01", 37, "1.1"⟩
  quotation := "（一）侮辱国旗、国歌、国徽或者其他有损国旗、国歌、国徽尊严的行为；"

@[legal_source] def art37Item2Source : LawSource.SourceText where
  provision := ⟨.registered "cn_02_053", "2024-01-01", 37, "1.2"⟩
  quotation := "（二）歪曲、丑化、亵渎、否定英雄烈士事迹和精神；"

@[legal_source] def art37Item3Source : LawSource.SourceText where
  provision := ⟨.registered "cn_02_053", "2024-01-01", 37, "1.3"⟩
  quotation := "（三）宣扬、美化、否认侵略战争、侵略行为和屠杀惨案；"

@[legal_source] def art37Item4Source : LawSource.SourceText where
  provision := ⟨.registered "cn_02_053", "2024-01-01", 37, "1.4"⟩
  quotation := "（四）侵占、破坏、污损爱国主义教育设施；"

@[legal_source] def art37Item5Source : LawSource.SourceText where
  provision := ⟨.registered "cn_02_053", "2024-01-01", 37, "1.5"⟩
  quotation := "（五）法律、行政法规禁止的其他行为。"

/-- 第37条明列的五类禁止行为。适用主体为“任何公民和组织”。 -/
@[legal_model, legal_non_action] inductive ProhibitedCategory where
  | nationalSymbolsDignity
  | heroesMartyrsDeedsSpirit
  | aggressionWarMassacre
  | patrioticEducationFacilities
  | otherLawOrAdminRegProhibition
  deriving DecidableEq

/-- 第37条禁止行为完整清单。 -/
@[legal_model] def listedProhibitedCategories : List ProhibitedCategory :=
  [.nationalSymbolsDignity, .heroesMartyrsDeedsSpirit, .aggressionWarMassacre,
   .patrioticEducationFacilities, .otherLawOrAdminRegProhibition]

@[legal_model] def listedProhibitedCategoriesModel : LegalModel (List ProhibitedCategory) :=
  ⟨{ source := art37LeadSource
     methods := [.literal]
     supporting := [
       ⟨art37Item1Source, .relatedProvision, "第37条第（一）项：国家象征和标志尊严。"⟩,
       ⟨art37Item2Source, .relatedProvision, "第37条第（二）项：英雄烈士事迹和精神。"⟩,
       ⟨art37Item3Source, .relatedProvision, "第37条第（三）项：侵略战争、侵略行为和屠杀惨案。"⟩,
       ⟨art37Item4Source, .relatedProvision, "第37条第（四）项：爱国主义教育设施。"⟩,
       ⟨art37Item5Source, .relatedProvision, "第37条第（五）项：法律、行政法规禁止的其他行为。"⟩
     ]
     conclusion := "任何公民和组织均不得实施第37条第（一）至（五）项所列任一行为。"
     scopeNote := "仅表达五类禁止行为的分类结构，各具体行为的实体认定须结合个案事实及相关单行法。"
     externalFacts := ["行为是否属于第（一）至（五）项任一禁止行为。"] },
   listedProhibitedCategories⟩

@[legal_model] def listedProhibitedCategoriesMapping :
    LegalModel.EnumerationMapping listedProhibitedCategoriesModel :=
  { entries := [
      ("侮辱国旗、国歌、国徽或者其他有损国旗、国歌、国徽尊严的行为", [.nationalSymbolsDignity]),
      ("歪曲、丑化、亵渎、否定英雄烈士事迹和精神", [.heroesMartyrsDeedsSpirit]),
      ("宣扬、美化、否认侵略战争、侵略行为和屠杀惨案", [.aggressionWarMassacre]),
      ("侵占、破坏、污损爱国主义教育设施", [.patrioticEducationFacilities]),
      ("法律、行政法规禁止的其他行为", [.otherLawOrAdminRegProhibition])
    ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第37条第（五）项兜底条款所涉禁止依据的规范层级。 -/
@[legal_model, legal_non_action] inductive ProhibitionNormTier where
  | statute
  | adminRegulation
  | lowerNorm
  | undetermined
  deriving DecidableEq

attribute [legal_auxiliary "用于区分非法律、行政法规的部门规章、地方性法规及其他规范性文件，不是第37条第（五）项明列层级"]
  ProhibitionNormTier.lowerNorm
attribute [legal_auxiliary "位阶尚未核定的输入状态，不是明列规范层级"] ProhibitionNormTier.undetermined

/-- 第37条第（五）项明列可作为兜底禁止依据的两个规范层级：法律、行政法规。 -/
@[legal_model] def item5AllowedTiers : List ProhibitionNormTier :=
  [.statute, .adminRegulation]

@[legal_model] def item5AllowedTiersModel : LegalModel (List ProhibitionNormTier) :=
  ⟨{ source := art37Item5Source
     methods := [.literal]
     conclusion := "第37条第（五）项将兜底禁止依据限定为“法律、行政法规”，不包含更低位阶规范。"
     scopeNote := "不落入第37条第（五）项不等于该行为不受部门规章或地方性法规本身调整。"
     externalFacts := ["援引禁止性规定的正式规范位阶。"] },
   item5AllowedTiers⟩

@[legal_model] def item5AllowedTiersMapping :
    LegalModel.EnumerationMapping item5AllowedTiersModel :=
  { entries := [
      ("法律", [.statute]),
      ("行政法规", [.adminRegulation])
    ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 判定某一规范位阶是否符合第37条第（五）项“法律、行政法规”的层级要求。 -/
@[legal_model] def item5TierQualifies (tier : ProhibitionNormTier) : FactStatus :=
  match tier with
  | .undetermined => .undetermined
  | _ => FactStatus.ofBool (item5AllowedTiers.contains tier)

/-- 第37条五类行为的事实输入（按同一具体行为或同一事件考察）。 -/
@[legal_model] structure ConductFacts where
  nationalSymbolsViolation : FactStatus := .undetermined
  heroesMartyrsViolation : FactStatus := .undetermined
  aggressionWarViolation : FactStatus := .undetermined
  facilityViolation : FactStatus := .undetermined
  otherProhibitedAct : FactStatus := .undetermined
  otherNormTier : ProhibitionNormTier := .undetermined
  deriving DecidableEq

/-- 判断第37条第（五）项是否触发：行为与位阶合取，任一已否定即排除该项，否则有待核要件则未决。 -/
@[legal_model] def violatesArt37Item5 (otherAct : FactStatus) (tier : ProhibitionNormTier) :
    FactStatus :=
  otherAct.and (item5TierQualifies tier)

/-- 判断公民或组织的行为是否违反第37条：任一项成立即构成违反，仅五项均否定时排除违反。 -/
@[legal_model] def violatesArt37 (c : ConductFacts) : FactStatus :=
  c.nationalSymbolsViolation.or
    (c.heroesMartyrsViolation.or
      (c.aggressionWarViolation.or
        (c.facilityViolation.or (violatesArt37Item5 c.otherProhibitedAct c.otherNormTier))))

@[legal_model] def art37ViolationModel : LegalModel (ConductFacts → FactStatus) :=
  ⟨{ source := art37LeadSource
     methods := [.literal, .systematic]
     supporting := [
       ⟨art37Item1Source, .relatedProvision, "第（一）项构成要素。"⟩,
       ⟨art37Item2Source, .relatedProvision, "第（二）项构成要素。"⟩,
       ⟨art37Item3Source, .relatedProvision, "第（三）项构成要素。"⟩,
       ⟨art37Item4Source, .relatedProvision, "第（四）项构成要素。"⟩,
       ⟨art37Item5Source, .relatedProvision, "第（五）项兜底构成要素及法律、行政法规层级限定。"⟩
     ]
     conclusion := "五项禁止行为为并列析取关系，任一项成立即违反第37条；第（五）项须以法律或行政法规为禁止依据。"
     scopeNote := "仅判断是否违反第37条，不直接决定第38条具体处置或他法责任。"
     assumptions := ["各项事实状态均针对同一行为主体与同一待评行为。"]
     externalFacts := ["各项具体禁止行为是否发生", "第（五）项所援引禁止规定的规范位阶"] },
   violatesArt37⟩

/-- 违反第37条当且仅当第（一）至（四）项之一成立，或第（五）项在法律/行政法规层级下成立。 -/
theorem violatesArt37_iff (c : ConductFacts) :
    violatesArt37 c = .established ↔
      c.nationalSymbolsViolation = .established ∨
      c.heroesMartyrsViolation = .established ∨
      c.aggressionWarViolation = .established ∨
      c.facilityViolation = .established ∨
      (c.otherProhibitedAct = .established ∧
        (c.otherNormTier = .statute ∨ c.otherNormTier = .adminRegulation)) := by
  unfold violatesArt37 violatesArt37Item5 item5TierQualifies item5AllowedTiers
  cases c.nationalSymbolsViolation <;>
  cases c.heroesMartyrsViolation <;>
  cases c.aggressionWarViolation <;>
  cases c.facilityViolation <;>
  cases c.otherProhibitedAct <;>
  cases c.otherNormTier <;>
  decide

/-- 下位规范排除第（五）项，其他四项须分别判断。 -/
theorem lowerNorm_excluded_from_art37_item5 (otherAct : FactStatus) :
    violatesArt37Item5 otherAct .lowerNorm = .negated := by
  cases otherAct <;> decide

theorem violatesArt37_negated_iff (c : ConductFacts) :
    violatesArt37 c = .negated ↔
      c.nationalSymbolsViolation = .negated ∧ c.heroesMartyrsViolation = .negated ∧
      c.aggressionWarViolation = .negated ∧ c.facilityViolation = .negated ∧
      (c.otherProhibitedAct = .negated ∨ c.otherNormTier = .lowerNorm) := by
  simp only [violatesArt37, FactStatus.or_eq_negated_iff]
  unfold violatesArt37Item5
  cases c.otherProhibitedAct <;> cases c.otherNormTier <;> simp [item5TierQualifies,
    item5AllowedTiers, FactStatus.ofBool, FactStatus.and]

theorem item5_unknownTier (act : FactStatus) :
    violatesArt37Item5 act .undetermined =
      if act = .negated then .negated else .undetermined := by
  cases act <;> decide

example : violatesArt37 { facilityViolation := .established } = .established := by decide
example : violatesArt37 { otherProhibitedAct := .established } = .undetermined := by decide
example : violatesArt37 { otherProhibitedAct := .established, otherNormTier := .statute } = .established := by decide
example : violatesArt37 { otherProhibitedAct := .established, otherNormTier := .adminRegulation } = .established := by decide
example : violatesArt37 { otherProhibitedAct := .established, otherNormTier := .lowerNorm } = .undetermined := by decide
example : violatesArt37Item5 .established .lowerNorm = .negated := by decide
example : violatesArt37
    { nationalSymbolsViolation := .negated, heroesMartyrsViolation := .negated,
      aggressionWarViolation := .negated, facilityViolation := .negated,
      otherProhibitedAct := .established, otherNormTier := .lowerNorm } = .negated := by decide
example : violatesArt37 { nationalSymbolsViolation := .undetermined } = .undetermined := by decide

/-! ## 第38条：执法部门、分级处置与转致处罚解释分歧 -/

@[legal_source] def art38Source : LawSource.SourceText where
  provision := ⟨.registered "cn_02_053", "2024-01-01", 38, "1"⟩
  quotation := "教育、文化和旅游、退役军人事务、新闻出版、广播电视、电影、网信、文物等部门应当按照法定职责，对违反本法第三十七条规定的行为及时予以制止，造成不良社会影响的，应当责令及时消除影响，并依照有关法律、行政法规的规定予以处罚。构成违反治安管理行为的，依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。"

/-- 第38条明列的八类执法部门；条文含“等部门”，且均须“按照法定职责”履职。 -/
@[legal_model, legal_non_action] inductive EnforcementDepartment where
  | education
  | cultureTourism
  | veteransAffairs
  | pressPublication
  | radioTelevision
  | film
  | cyberspace
  | culturalRelics
  deriving DecidableEq

/-- 第38条明列执法部门清单。 -/
@[legal_model] def listedEnforcementDepartments : List EnforcementDepartment :=
  [.education, .cultureTourism, .veteransAffairs, .pressPublication,
   .radioTelevision, .film, .cyberspace, .culturalRelics]

@[legal_model] def listedEnforcementDepartmentsModel : LegalModel (List EnforcementDepartment) :=
  ⟨{ source := art38Source
     methods := [.literal]
     conclusion := "第38条明列教育、文化和旅游、退役军人事务、新闻出版、广播电视、电影、网信、文物八类部门，并以“等部门”保留其他法定职权部门。"
     scopeNote := "列入名单不等于跨领域越权执法，须同时满足“按照法定职责”。"
     externalFacts := ["具体执法机关是否对涉案行为具有法定管辖职责。"] },
   listedEnforcementDepartments⟩

@[legal_model] def listedEnforcementDepartmentsMapping :
    LegalModel.EnumerationMapping listedEnforcementDepartmentsModel :=
  { entries := [
      ("教育", [.education]),
      ("文化和旅游", [.cultureTourism]),
      ("退役军人事务", [.veteransAffairs]),
      ("新闻出版", [.pressPublication]),
      ("广播电视", [.radioTelevision]),
      ("电影", [.film]),
      ("网信", [.cyberspace]),
      ("文物", [.culturalRelics])
    ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第38条规定的五项分级处置与责任衔接措施。 -/
@[legal_model, legal_action] inductive EnforcementMeasure where
  | stopTimely
  | orderEliminateImpact
  | referAdminPenalty
  | publicSecurityPenalty
  | criminalLiability
  deriving DecidableEq

/-- 第38条明列处置与责任措施清单。 -/
@[legal_model] def listedEnforcementMeasures : List EnforcementMeasure :=
  [.stopTimely, .orderEliminateImpact, .referAdminPenalty,
   .publicSecurityPenalty, .criminalLiability]

@[legal_model] def listedEnforcementMeasuresModel : LegalModel (List EnforcementMeasure) :=
  ⟨{ source := art38Source
     methods := [.literal]
     conclusion := "第38条依次规定及时制止、责令及时消除影响、依有关法律和行政法规处罚、治安管理处罚与刑事责任五项措施或衔接轨道。"
     scopeNote := "本条自身未设定具体罚款或拘留幅度，行政处罚、治安管理处罚与刑事责任均须转致外部法律、行政法规。"
     externalFacts := ["各项措施所对应的法定前提条件是否成立。"] },
   listedEnforcementMeasures⟩

@[legal_model] def listedEnforcementMeasuresMapping :
    LegalModel.EnumerationMapping listedEnforcementMeasuresModel :=
  { entries := [
      ("及时予以制止", [.stopTimely]),
      ("责令及时消除影响", [.orderEliminateImpact]),
      ("依照有关法律、行政法规的规定予以处罚", [.referAdminPenalty]),
      ("依法给予治安管理处罚", [.publicSecurityPenalty]),
      ("依法追究刑事责任", [.criminalLiability])
    ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第38条处置措施的共享动作词汇适配。 -/
@[legal_model] def enforcementMeasureActionAdapter :
    LegalModel (EnforcementMeasure → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  ⟨{ source := art38Source
     methods := [.literal]
     conclusion := "五项措施在抽象动作层面均属于依法采取制止、处置或追责措施，具体职权与程序由本条及转致法律确定。"
     scopeNote := "仅记录抽象动作词义，不赋予任何机关超出法定职责的权限。" },
   fun
     | .stopTimely => [.takeMeasure]
     | .orderEliminateImpact => [.takeMeasure]
     | .referAdminPenalty => [.takeMeasure]
     | .publicSecurityPenalty => [.takeMeasure]
     | .criminalLiability => [.takeMeasure]⟩

/-- 第38条第一款“并依照有关法律、行政法规的规定予以处罚”的两种待核解释口径：
- `requireAdverseImpact`：将“并……予以处罚”隶属于前句“造成不良社会影响的”条件之下；
- `independentOfAdverseImpact`：将“造成不良社会影响的”仅限定于“责令及时消除影响”，外部法律、行政法规独立规定的处罚不以本条另行认定不良社会影响为前提。 -/
@[legal_auxiliary "用于并列对照第38条第一款转致行政处罚是否以造成不良社会影响为前提的两种法学解释路径，非条文明列枚举"]
inductive PenaltyReferralReading where
  | requireAdverseImpact
  | independentOfAdverseImpact
  deriving DecidableEq, Repr

/-- 第38条未提供的事实均待核。各措施所需条件中，已知否定优先于未决。 -/
@[legal_model] structure EnforcementCase where
  conduct : ConductFacts := {}
  withinStatutoryDuty : FactStatus := .undetermined
  adverseSocialImpact : FactStatus := .undetermined
  externalPenaltyBasis : FactStatus := .undetermined
  constitutesPublicSecurityViolation : FactStatus := .undetermined
  constitutesCrime : FactStatus := .undetermined
  deriving DecidableEq

/-- 在给定解释口径下，判断第38条各项措施是否触发。
- `stopTimely`：法定职责内 + 违反第37条；
- `orderEliminateImpact`：法定职责内 + 违反第37条 + 造成不良社会影响；
- `referAdminPenalty`：取决于 `PenaltyReferralReading` 是否要求 `adverseSocialImpact`，且须存在可适用的有关法律或行政法规处罚依据（`externalPenaltyBasis`）；
- `publicSecurityPenalty` / `criminalLiability`：违反第37条且构成违反治安管理行为或构成犯罪（独立于第一款的不良社会影响表述）。 -/
@[legal_model] def enforcementMeasureDue (r : PenaltyReferralReading) (ec : EnforcementCase)
    (m : EnforcementMeasure) : FactStatus :=
  let v37 := violatesArt37 ec.conduct
  let deptAndViol := ec.withinStatutoryDuty.and v37
  match m with
  | .stopTimely => deptAndViol
  | .orderEliminateImpact => deptAndViol.and ec.adverseSocialImpact
  | .referAdminPenalty =>
    match r with
    | .requireAdverseImpact => (deptAndViol.and ec.adverseSocialImpact).and ec.externalPenaltyBasis
    | .independentOfAdverseImpact => deptAndViol.and ec.externalPenaltyBasis
  | .publicSecurityPenalty => v37.and ec.constitutesPublicSecurityViolation
  | .criminalLiability => v37.and ec.constitutesCrime

@[legal_model] def art38EnforcementModel :
    LegalModel (PenaltyReferralReading → EnforcementCase → EnforcementMeasure → FactStatus) :=
  ⟨{ source := art38Source
     methods := [.literal, .systematic]
     supporting := [⟨art37LeadSource, .relatedProvision, "第38条以违反第37条规定为前置条件。"⟩]
     conclusion := "及时制止不以造成不良社会影响为前提；责令消除影响须造成不良社会影响；转致行政处罚须存在有关法律或行政法规依据，且其是否以造成不良社会影响为前提存在两种待法学复核的解释口径；治安管理处罚与刑事责任按各自法定构成衔接。"
     scopeNote := "不替代外部单行法、治安管理处罚法或刑法的实体构成与处罚裁量。"
     assumptions := ["各项事实状态均针对同一违法行为及同一执法机关职权范围。"]
     externalFacts := ["执法部门是否具有法定职责", "是否造成不良社会影响", "是否存在可适用的有关法律、行政法规处罚依据", "是否构成违反治安管理行为或犯罪"] },
   enforcementMeasureDue⟩

/-- 两种解释口径均作为未核验候选登记于 `Interpretation.Candidate`，不预设任一口径已获有权确认。 -/
@[legal_model] def art38PenaltyCandidate (r : PenaltyReferralReading) :
    Interpretation.Candidate EnforcementCase where
  id := match r with
    | .requireAdverseImpact => "patriotic_education.art38.requireAdverseImpact"
    | .independentOfAdverseImpact => "patriotic_education.art38.independentOfAdverseImpact"
  provisionId := "cn_02_053#38.1"
  methods := match r with
    | .requireAdverseImpact => [.literal]
    | .independentOfAdverseImpact => [.systematic, .purposive]
  basis := {
    kind := .doctrinalOpinion
    sourceTitle := "《爱国主义教育法》第38条第一款转致行政处罚句法作用域对照（待法学复核）"
    scopeNote := "对照“并依照有关法律、行政法规的规定予以处罚”是否受“造成不良社会影响的”限定"
  }
  status := .unverified
  applies := fun ec => ec.withinStatutoryDuty = .established ∧ violatesArt37 ec.conduct = .established
  holds := fun ec => enforcementMeasureDue r ec .referAdminPenalty = .established

@[legal_model] def art38PenaltyCandidateModel :
    LegalModel (PenaltyReferralReading → Interpretation.Candidate EnforcementCase) :=
  ⟨{ source := art38Source
     methods := [.literal, .systematic]
     conclusion := "并列记录第38条第一款转致处罚句法作用域的两种候选解释，均标为 unverified 待法学复核。"
     scopeNote := "候选登记不代表有权解释结论。" },
   art38PenaltyCandidate⟩

/-- 及时制止的成立条件在两种解释口径下一致，且不以造成不良社会影响为前提。 -/
theorem stopTimely_iff (r : PenaltyReferralReading) (ec : EnforcementCase) :
    enforcementMeasureDue r ec .stopTimely = .established ↔
      ec.withinStatutoryDuty = .established ∧ violatesArt37 ec.conduct = .established :=
  FactStatus.and_eq_established_iff ec.withinStatutoryDuty (violatesArt37 ec.conduct)

/-- 责令及时消除影响的成立条件在两种解释口径下一致，须叠加“造成不良社会影响”。 -/
theorem orderEliminateImpact_iff (r : PenaltyReferralReading) (ec : EnforcementCase) :
    enforcementMeasureDue r ec .orderEliminateImpact = .established ↔
      ec.withinStatutoryDuty = .established ∧
      violatesArt37 ec.conduct = .established ∧
      ec.adverseSocialImpact = .established := by
  simp [enforcementMeasureDue, FactStatus.and_eq_established_iff, and_assoc]

/-- 治安管理处罚与刑事责任衔接不取决于第38条第一款的解释口径或不良社会影响标记。 -/
theorem publicSecurity_and_criminal_iff (r : PenaltyReferralReading) (ec : EnforcementCase) :
    (enforcementMeasureDue r ec .publicSecurityPenalty = .established ↔
      violatesArt37 ec.conduct = .established ∧
      ec.constitutesPublicSecurityViolation = .established) ∧
    (enforcementMeasureDue r ec .criminalLiability = .established ↔
      violatesArt37 ec.conduct = .established ∧
      ec.constitutesCrime = .established) :=
  ⟨FactStatus.and_eq_established_iff _ _, FactStatus.and_eq_established_iff _ _⟩

/-- 精确分歧域定理：两种解释口径对转致行政处罚（`referAdminPenalty`）是否成立产生分歧，
当且仅当法定职责内、违反第37条、存在外部法律/行政法规处罚依据，但“造成不良社会影响”未成立（否定或未核定）。 -/
theorem penaltyReferral_disagree_iff (ec : EnforcementCase) :
    (enforcementMeasureDue .requireAdverseImpact ec .referAdminPenalty = .established ↔
      enforcementMeasureDue .independentOfAdverseImpact ec .referAdminPenalty = .established) ↔
    ¬ (ec.withinStatutoryDuty = .established ∧
       violatesArt37 ec.conduct = .established ∧
       ec.externalPenaltyBasis = .established ∧
       ec.adverseSocialImpact ≠ .established) := by
  simp only [enforcementMeasureDue, FactStatus.and_eq_established_iff]
  by_cases h1 : ec.withinStatutoryDuty = .established
  · by_cases h2 : violatesArt37 ec.conduct = .established
    · by_cases h3 : ec.externalPenaltyBasis = .established
      · by_cases h4 : ec.adverseSocialImpact = .established
        · simp [h1, h2, h3, h4]
        · simp [h1, h2, h3, h4]
      · simp [h1, h2, h3]
    · simp [h1, h2]
  · simp [h1]

/-- 反隐藏分歧见证：当存在外部处罚依据但未造成不良社会影响时，两种待核候选解释正式产生 `DisagreeOn` 分歧。 -/
theorem penaltyReferral_disagreeOn :
    Interpretation.DisagreeOn
      (fun ec => ec.withinStatutoryDuty = .established ∧ violatesArt37 ec.conduct = .established)
      (art38PenaltyCandidate .requireAdverseImpact).holds
      (art38PenaltyCandidate .independentOfAdverseImpact).holds := by
  refine ⟨{ conduct := { nationalSymbolsViolation := .established }
            withinStatutoryDuty := .established
            adverseSocialImpact := .negated
            externalPenaltyBasis := .established }, ?_, Or.inr ⟨?_, ?_⟩⟩
  · constructor <;> rfl
  · rfl
  · intro h
    cases h

/-- 转致依据依赖边界：即使法定职责内、违反第37条且造成不良社会影响，若缺少外部法律/行政法规处罚依据，
两种口径下均不触发转致行政处罚，但及时制止与责令消除影响仍同时成立。 -/
theorem referralGap_when_no_external_basis (r : PenaltyReferralReading) (ec : EnforcementCase)
    (hd : ec.withinStatutoryDuty = .established)
    (hv : violatesArt37 ec.conduct = .established)
    (hi : ec.adverseSocialImpact = .established)
    (hb : ec.externalPenaltyBasis = .negated) :
    enforcementMeasureDue r ec .stopTimely = .established ∧
    enforcementMeasureDue r ec .orderEliminateImpact = .established ∧
    enforcementMeasureDue r ec .referAdminPenalty = .negated := by
  cases r <;> simp [enforcementMeasureDue, hd, hv, hi, hb, FactStatus.and]

/-- 即使已知违反第37条，省略全部执法与责任事实仍不能判定任何措施。 -/
theorem enforcement_missingFacts (r : PenaltyReferralReading) (m : EnforcementMeasure)
    (c : ConductFacts) (hv : violatesArt37 c = .established) :
    enforcementMeasureDue r { conduct := c } m = .undetermined := by
  cases r <;> cases m <;> simp [enforcementMeasureDue, hv, FactStatus.and]

example : enforcementMeasureDue .requireAdverseImpact
    { conduct := { facilityViolation := .established }, withinStatutoryDuty := .established,
      externalPenaltyBasis := .established } .referAdminPenalty = .undetermined := by decide

example :
    enforcementMeasureDue .requireAdverseImpact
      { conduct := { facilityViolation := .established }
        withinStatutoryDuty := .established
        adverseSocialImpact := .negated
        externalPenaltyBasis := .established } .stopTimely = .established := by decide

example :
    enforcementMeasureDue .requireAdverseImpact
      { conduct := { facilityViolation := .established }
        withinStatutoryDuty := .established
        adverseSocialImpact := .negated
        externalPenaltyBasis := .established } .referAdminPenalty = .negated := by decide

example :
    enforcementMeasureDue .independentOfAdverseImpact
      { conduct := { facilityViolation := .established }
        withinStatutoryDuty := .established
        adverseSocialImpact := .negated
        externalPenaltyBasis := .established } .referAdminPenalty = .established := by decide

/-! ## 第39条：负有职责部门与单位不履职的处分责任边界 -/

@[legal_source] def art39Source : LawSource.SourceText where
  provision := ⟨.registered "cn_02_053", "2024-01-01", 39, "1"⟩
  quotation := "负有爱国主义教育职责的部门、单位不依法履行爱国主义教育职责的，对负有责任的领导人员和直接责任人员，依法给予处分。"

/-- 第39条处分对象的人员角色分类。 -/
@[legal_model, legal_non_action] inductive PersonnelRole where
  | responsibleLeader
  | directlyResponsible
  | otherStaff
  deriving DecidableEq

attribute [legal_auxiliary "用于区分既非负有责任的领导人员亦非直接责任人员的一般人员，不是第39条明列处分对象"]
  PersonnelRole.otherStaff

/-- 第39条明列的处分对象角色清单。 -/
@[legal_model] def art39TargetRoles : List PersonnelRole :=
  [.responsibleLeader, .directlyResponsible]

@[legal_model] def art39TargetRolesModel : LegalModel (List PersonnelRole) :=
  ⟨{ source := art39Source
     methods := [.literal]
     conclusion := "第39条明列两类处分对象：负有责任的领导人员和直接责任人员。"
     scopeNote := "仅表达法定处分对象角色范围，不替代公职人员政务处分法等具体处分种类认定。"
     externalFacts := ["涉事人员是否属于负有责任的领导人员或直接责任人员。"] },
   art39TargetRoles⟩

@[legal_model] def art39TargetRolesMapping :
    LegalModel.EnumerationMapping art39TargetRolesModel :=
  { entries := [
      ("负有责任的领导人员", [.responsibleLeader]),
      ("直接责任人员", [.directlyResponsible])
    ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 判断第39条处分责任是否触发：
须同时具备（1）所属部门或单位负有法定爱国主义教育职责（区别于第22条、第33条第一款仅受鼓励和支持的主体），
（2）不依法履行该职责，（3）涉事人员为负有责任的领导人员或直接责任人员。 -/
@[legal_model] def art39DisciplineDue (bearsStatutoryDuty failedToPerform : FactStatus)
    (role : PersonnelRole) : FactStatus :=
  (bearsStatutoryDuty.and failedToPerform).and (FactStatus.ofBool (art39TargetRoles.contains role))

@[legal_model] def art39DisciplineModel :
    LegalModel (FactStatus → FactStatus → PersonnelRole → FactStatus) :=
  ⟨{ source := art39Source
     methods := [.literal, .systematic]
     conclusion := "仅当负有爱国主义教育职责的部门、单位不依法履职时，对负有责任的领导人员和直接责任人员依法给予处分。"
     scopeNote := "不适用于无本法法定职责的普通公民或仅受“鼓励和支持”的主体，也不及于一般非责任人员。"
     externalFacts := ["部门或单位是否负有法定爱国主义教育职责", "是否不依法履行该职责", "人员角色认定"] },
   art39DisciplineDue⟩

/-- 第39条处分责任成立的充要条件。 -/
theorem art39DisciplineDue_iff (bearsStatutoryDuty failedToPerform : FactStatus)
    (role : PersonnelRole) :
    art39DisciplineDue bearsStatutoryDuty failedToPerform role = .established ↔
      bearsStatutoryDuty = .established ∧
      failedToPerform = .established ∧
      (role = .responsibleLeader ∨ role = .directlyResponsible) := by
  unfold art39DisciplineDue art39TargetRoles
  cases bearsStatutoryDuty <;> cases failedToPerform <;> cases role <;> decide

/-- 人员角色与主体职责双重排除边界：一般非责任人员，或无本法法定职责的主体，均不触发第39条处分。 -/
theorem art39_exclusion_boundaries (bearsStatutoryDuty failedToPerform : FactStatus)
    (role : PersonnelRole) :
    art39DisciplineDue bearsStatutoryDuty failedToPerform .otherStaff = .negated ∧
    art39DisciplineDue .negated failedToPerform role = .negated := by
  constructor
  · unfold art39DisciplineDue art39TargetRoles
    cases bearsStatutoryDuty <;> cases failedToPerform <;> decide
  · unfold art39DisciplineDue art39TargetRoles
    cases failedToPerform <;> cases role <;> decide

/-- 责任轨道独立性：第39条处分成立时，即使在法定职责内，第37条事实全缺则制止未决，五项均否定则无需制止。 -/
theorem art38_art39_tracks_independent (r : PenaltyReferralReading) :
    art39DisciplineDue .established .established .responsibleLeader = .established ∧
    enforcementMeasureDue r { withinStatutoryDuty := .established } .stopTimely = .undetermined ∧
    enforcementMeasureDue r
      { withinStatutoryDuty := .established
        conduct := { nationalSymbolsViolation := .negated, heroesMartyrsViolation := .negated,
                     aggressionWarViolation := .negated, facilityViolation := .negated,
                     otherProhibitedAct := .negated } } .stopTimely = .negated := by
  cases r <;> decide

example : art39DisciplineDue .established .established .directlyResponsible = .established := by decide
example : art39DisciplineDue .established .established .otherStaff = .negated := by decide
example : art39DisciplineDue .negated .established .responsibleLeader = .negated := by decide
example : art39DisciplineDue .established .undetermined .responsibleLeader = .undetermined := by decide

end CnLaw.Semantics.Constitutional.PatrioticEducation.ProhibitionsAndLiability
