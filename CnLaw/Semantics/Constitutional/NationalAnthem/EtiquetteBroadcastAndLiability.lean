import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Establishment

/-!
# 《中华人民共和国国歌法》礼仪、禁区、教育宣传、播放、监管与责任（第1–3、5、7–9、11–16条）

2017 年 9 月 1 日第十二届全国人民代表大会常务委员会第二十九次会议通过，依第十六条自
2017 年 10 月 1 日起施行（全国目录 `cn_02_042`，官方文本锚点
`lexifina/china-law@8cfb75cfc5/法律/国歌法`）。

## 已建模条款与阅读导航
1. **第1条（立法目的与宪法依据）**：`purposeModel` 核对宪法依据与五项目标。
2. **第2条（国歌名称确定）**：`anthemIdentityModel` 核对《义勇军进行曲》法定身份。
3. **第3条（象征标志与尊重维护尊严义务）**：`respectDutyModel` 核对一切公民和组织尊重国歌、维护国歌尊严双项义务。
4. **第5条（适宜场合倡导奏唱）**：`advocatedPerformanceModel` 刻画表达爱国情感的倡导性许可（区别于第4条强制奏唱义务）。
5. **第7条（在场人员奏唱礼仪）**：`etiquetteModel` 核对奏唱国歌时在场人员肃立、举止庄重及不得有不尊重行为三项并发义务。
6. **第8条（商业、丧事与背景音乐等禁区）**：`prohibitedUseModel` 覆盖直接及变相用于商标/商业广告、私人丧事等不适宜场合、公共场所背景音乐等。
7. **第9条（外交与军队特别规定权限）**：`specialRuleAuthorityModel` 区分外交部与中央军事委员会的专属制定权。
8. **第11条（中小学教育四项职责）**：`schoolEducationModel` 核对爱国主义教育内容、组织学唱、历史与精神内涵及奏唱礼仪四项教学义务。
9. **第12条（新闻媒体双项宣传职责）**：`mediaPublicityModel` 核对积极宣传与普及奏唱礼仪知识两项职责。
10. **第13条（重要法定节日广播电视按时点播放）**：`broadcastDutyModel` 精确区分中央和省级广播电台/电视台与地市/县级台在法定强制播放义务上的层级边界。
11. **第14条（县级以上政府及其有关部门监督管理）**：`supervisionModel` 核对县级以上层级门槛与“各自职责范围内”限定。
12. **第15条（公共场合故意侮辱国歌的警告/十五日以下拘留与刑责衔接）**：`insultSanctionModel` 与 `detentionLimitModel` 核对三类侮辱方式、警告与 1–15 日拘留上限及构成犯罪转致刑责。
13. **第16条（2017-10-01 施行时间边界）**：`commencementModel` 使用精确 `CnLaw.TimePeriod.Ymd` 刻画施行边界。

## 共用计算口径与模型边界
- 全部事实采用三态 `CnLaw.Organization.FactStatus`，未查明事实保持 `.undetermined`。
- 第 4、6、10 条已由 `CnLaw.Semantics.Constitutional.NationalAnthem.Performance` 建模，本模块不重复登记。
-/

namespace CnLaw.Semantics.Constitutional.NationalAnthem.EtiquetteBroadcastAndLiability

open CnLaw CnLaw.Organization CnLaw.LegalModel CnLaw.TimePeriod
open CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.LocalOrgans (localGovernmentType Level)

@[legal_auxiliary "三态列表析取聚合助手，空列表无肯定证据"]
private def anyOf {α : Type} (xs : List α) (f : α → FactStatus) : FactStatus :=
  xs.foldr (fun x acc => (f x).or acc) .negated

@[legal_auxiliary "三态析取肯定充要引理"]
private theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三态否定肯定充要引理"]
private theorem not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三态合取否定充要引理"]
private theorem and_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三态否定之否定充要引理"]
private theorem not_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "三态空列表全合取不为否定引理"]
private theorem all_nil_negated : (FactStatus.all [] = .negated) ↔ False := by decide

@[legal_auxiliary "三态非空全合取否定充要引理"]
private theorem all_cons_negated (x : FactStatus) (xs : List FactStatus) :
    FactStatus.all (x :: xs) = .negated ↔ x = .negated ∨ FactStatus.all xs = .negated := by
  simp only [FactStatus.all, and_negated_iff]

@[legal_auxiliary "三态列表析取否定全称引理"]
private theorem anyOf_negated_iff {α : Type} (xs : List α) (f : α → FactStatus) :
    anyOf xs f = .negated ↔ ∀ x ∈ xs, f x = .negated := by
  induction xs with
  | nil => simp [anyOf]
  | cons x xs ih =>
    change (f x).or (anyOf xs f) = .negated ↔ _
    simp [FactStatus.or_eq_negated_iff, ih]

@[legal_auxiliary "三态列表析取肯定存在性引理"]
private theorem anyOf_established_iff {α : Type} (xs : List α) (f : α → FactStatus) :
    anyOf xs f = .established ↔ ∃ x ∈ xs, f x = .established := by
  induction xs with
  | nil => simp [anyOf]
  | cons x xs ih =>
    change (f x).or (anyOf xs f) = .established ↔ _
    simp [or_established_iff, ih]

/-! ## 第1条：立法目的与宪法依据 -/

@[legal_model] structure AnthemPurposeFacts where
  constitutionalBasis : FactStatus
  upholdAnthemDignity : FactStatus
  regulatePerformanceBroadcastAndUse : FactStatus
  enhanceNationalAwareness : FactStatus
  promotePatriotism : FactStatus
  practiceCoreSocialistValues : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def purposeModel : LegalModel (AnthemPurposeFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_042", "2017-10-01"⟩ (.ordinary 1) "1"
    "为了维护国歌的尊严，规范国歌的奏唱、播放和使用，增强公民的国家观念，弘扬爱国主义精神，培育和践行社会主义核心价值观，根据宪法，制定本法。").literalModel
    "本法根据宪法制定，旨在维护国歌尊严、规范奏唱播放与使用、增强国家观念、弘扬爱国主义及培育践行社会主义核心价值观。"
    "仅刻画第1条立法目的与宪法依据核对框架。"
    (fun f => FactStatus.all
      [f.constitutionalBasis, f.upholdAnthemDignity, f.regulatePerformanceBroadcastAndUse,
       f.enhanceNationalAwareness, f.promotePatriotism, f.practiceCoreSocialistValues])

theorem art1_purpose_iff (f : AnthemPurposeFacts) :
    (purposeModel.expected f = .established ↔
      f.constitutionalBasis = .established ∧
      f.upholdAnthemDignity = .established ∧
      f.regulatePerformanceBroadcastAndUse = .established ∧
      f.enhanceNationalAwareness = .established ∧
      f.promotePatriotism = .established ∧
      f.practiceCoreSocialistValues = .established) ∧
    (purposeModel.expected f = .negated ↔
      f.constitutionalBasis = .negated ∨
      f.upholdAnthemDignity = .negated ∨
      f.regulatePerformanceBroadcastAndUse = .negated ∨
      f.enhanceNationalAwareness = .negated ∨
      f.promotePatriotism = .negated ∨
      f.practiceCoreSocialistValues = .negated) := by
  constructor
  · simp only [purposeModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
  · simp only [purposeModel, LawSource.SourceText.literalModel, LegalModel.literal,
      all_cons_negated, all_nil_negated, or_false]

/-! ## 第2条：中华人民共和国国歌的法定曲目身份 -/

@[legal_model, legal_non_action] inductive StatutoryAnthemWork where
  | marchOfTheVolunteers
  deriving DecidableEq, Repr

@[legal_model] def statutoryAnthemWorks : LegalModel (List StatutoryAnthemWork) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_042", "2017-10-01"⟩ (.ordinary 2) "1" "中华人民共和国国歌是《义勇军进行曲》。").literalModel
    "中华人民共和国国歌唯一确定为《义勇军进行曲》。"
    "具体歌词和曲谱依本法附件五线谱版、简谱版确定。"
    [.marchOfTheVolunteers]

@[legal_model] def statutoryAnthemWorksMap : EnumerationMapping statutoryAnthemWorks :=
  statutoryAnthemWorks.mapSingle "《义勇军进行曲》"

@[legal_model] def anthemIdentityModel :
    LegalModel (FactStatus → FactStatus) :=
  statutoryAnthemWorks.withExpected
    (fun isMarchOfTheVolunteers => isMarchOfTheVolunteers)
    (conclusion := "只有《义勇军进行曲》构成中华人民共和国国歌；其他曲目不具备国歌法定身份。")
    (scopeNote := "仅核对法定曲目身份，具体演奏版本与标准曲谱合规见第6、10条。")

theorem art2_anthem_identity_cases (x : FactStatus) :
    (anthemIdentityModel.expected x = .established ↔ x = .established) ∧
    (anthemIdentityModel.expected x = .negated ↔ x = .negated) ∧
    (anthemIdentityModel.expected x = .undetermined ↔ x = .undetermined) := by
  cases x <;> decide

/-! ## 第3条：象征地位与一切公民和组织的尊重维护尊严义务 -/

@[legal_model, legal_non_action] inductive AnthemObligorKind where
  | citizen
  | organization
  deriving DecidableEq, Repr

@[legal_model] def anthemObligors : LegalModel (List AnthemObligorKind) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_042", "2017-10-01"⟩ (.ordinary 3) "2" "一切公民和组织都应当尊重国歌，维护国歌的尊严。").literalModel
    "一切公民和组织均负有尊重国歌和维护国歌尊严的义务。"
    "结合第一款国歌作为中华人民共和国象征和标志的宪法性地位。"
    [.citizen, .organization]
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_02_042", "2017-10-01"⟩ (.ordinary 3) "1" "中华人民共和国国歌是中华人民共和国的象征和标志。")
      "第一款确立国歌的象征与标志地位。"])

@[legal_model] def anthemObligorsMap : EnumerationMapping anthemObligors :=
  anthemObligors.mapAtoms [("一切公民", .citizen), ("组织", .organization)]

@[legal_model] structure AnthemRespectFacts where
  obligor : AnthemObligorKind → FactStatus
  respectsAnthem : FactStatus
  upholdsAnthemDignity : FactStatus

@[legal_model] def respectDutyModel : LegalModel (AnthemRespectFacts → FactStatus) :=
  anthemObligors.withExpected
    (fun f =>
      FactStatus.all
        [anyOf anthemObligors.expected f.obligor, f.respectsAnthem, f.upholdsAnthemDignity])
    (conclusion := "一切公民和组织均须同时尊重国歌并维护国歌尊严。")
    (scopeNote := "仅评价一般性尊重维护义务，不直接推定第15条行政或刑事责任。")

theorem art3_respect_duty_iff (f : AnthemRespectFacts) :
    (respectDutyModel.expected f = .established ↔
      (f.obligor .citizen = .established ∨ f.obligor .organization = .established) ∧
      f.respectsAnthem = .established ∧
      f.upholdsAnthemDignity = .established) ∧
    (respectDutyModel.expected f = .negated ↔
      (f.obligor .citizen = .negated ∧ f.obligor .organization = .negated) ∨
      f.respectsAnthem = .negated ∨
      f.upholdsAnthemDignity = .negated) := by
  constructor
  · simp [respectDutyModel, LegalModel.withExpected, anthemObligors,
      LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.all_eq_established_iff, anyOf_established_iff]
  · simp [respectDutyModel, LegalModel.withExpected, anthemObligors,
      LawSource.SourceText.literalModel, LegalModel.literal,
      all_cons_negated, all_nil_negated, or_false, anyOf_negated_iff]

/-! ## 第5条：国家倡导在适宜场合奏唱国歌 -/

@[legal_model] structure AdvocatedPerformanceFacts where
  isCitizenOrOrganization : FactStatus
  isSuitableOccasion : FactStatus
  expressesPatriotism : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def advocatedPerformanceModel : LegalModel (AdvocatedPerformanceFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_042", "2017-10-01"⟩ (.ordinary 5) "1" "国家倡导公民和组织在适宜的场合奏唱国歌，表达爱国情感。").literalModel
    "公民和组织在适宜场合奏唱国歌以表达爱国情感的，属于国家倡导许可范围。"
    "本条属倡导性规范而非第4条意义上的强制奏唱义务；不适宜场合仍受第8条禁止规范约束。"
    (fun f =>
      FactStatus.all [f.isCitizenOrOrganization, f.isSuitableOccasion, f.expressesPatriotism])

theorem art5_advocated_iff (f : AdvocatedPerformanceFacts) :
    (advocatedPerformanceModel.expected f = .established ↔
      f.isCitizenOrOrganization = .established ∧
      f.isSuitableOccasion = .established ∧
      f.expressesPatriotism = .established) ∧
    (advocatedPerformanceModel.expected f = .negated ↔
      f.isCitizenOrOrganization = .negated ∨
      f.isSuitableOccasion = .negated ∨
      f.expressesPatriotism = .negated) := by
  constructor
  · simp only [advocatedPerformanceModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
  · simp only [advocatedPerformanceModel, LawSource.SourceText.literalModel, LegalModel.literal,
      all_cons_negated, all_nil_negated, or_false]

/-! ## 第7条：奏唱国歌时在场人员的三项礼仪要求 -/

@[legal_model, legal_action] inductive EtiquetteRequirement where
  | standAtAttention
  | solemnDemeanor
  | refrainFromDisrespect
  deriving DecidableEq, Repr

@[legal_model] def etiquetteRequirements : LegalModel (List EtiquetteRequirement) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_042", "2017-10-01"⟩ (.ordinary 7) "1" "奏唱国歌时，在场人员应当肃立，举止庄重，不得有不尊重国歌的行为。").literalModel
    "奏唱国歌时，在场人员须同时做到肃立、举止庄重及不得有不尊重国歌的行为。"
    "以正在奏唱国歌且主体系在场人员为前提；外交与军队特别礼仪另依第9条核对。"
    [.standAtAttention, .solemnDemeanor, .refrainFromDisrespect]

@[legal_model] def etiquetteRequirementsMap : EnumerationMapping etiquetteRequirements :=
  etiquetteRequirements.mapAtoms
    [("肃立", .standAtAttention),
     ("举止庄重", .solemnDemeanor),
     ("不得有不尊重国歌的行为", .refrainFromDisrespect)]

@[legal_model] def etiquetteActionAdapter :
    LegalModel (EtiquetteRequirement → List Shared.ActionVocabulary.Action) :=
  etiquetteRequirements.withExpected
    (fun _ => [.comply])
    (conclusion := "三项礼仪要求在抽象动作层均属遵守奏唱礼仪规范。")
    (scopeNote := "仅记录抽象动作词义，具体残障或医疗例外须外部核定。")

@[legal_model] structure Art7EtiquetteFacts where
  anthemBeingPerformed : FactStatus
  personIsPresent : FactStatus
  standsAtAttention : FactStatus
  solemnDemeanor : FactStatus
  hasDisrespectfulConduct : FactStatus
  deriving DecidableEq, Repr

/-- 第7条：依次输出（礼仪义务是否触发，在场人员是否全面合规）。 -/
@[legal_model] def etiquetteModel :
    LegalModel (Art7EtiquetteFacts → FactStatus × FactStatus) :=
  etiquetteRequirements.withExpected
    (fun f =>
      let dutyTriggered := f.anthemBeingPerformed.and f.personIsPresent
      let compliant :=
        FactStatus.all
          [dutyTriggered, f.standsAtAttention, f.solemnDemeanor, f.hasDisrespectfulConduct.not]
      (dutyTriggered, compliant))
    (conclusion := "仅在奏唱国歌且主体在场时触发第7条礼仪义务；合规须同时满足肃立、举止庄重且不存在不尊重国歌的行为。")
    (scopeNote := "违反本条礼仪不直接等同于第15条故意侮辱国歌，后者须另核公共场合、故意及侮辱要件。")

theorem art7_etiquette_iff (f : Art7EtiquetteFacts) :
    ((etiquetteModel.expected f).1 = .established ↔
      f.anthemBeingPerformed = .established ∧ f.personIsPresent = .established) ∧
    ((etiquetteModel.expected f).1 = .negated ↔
      f.anthemBeingPerformed = .negated ∨ f.personIsPresent = .negated) ∧
    ((etiquetteModel.expected f).2 = .established ↔
      f.anthemBeingPerformed = .established ∧
      f.personIsPresent = .established ∧
      f.standsAtAttention = .established ∧
      f.solemnDemeanor = .established ∧
      f.hasDisrespectfulConduct = .negated) ∧
    ((etiquetteModel.expected f).2 = .negated ↔
      f.anthemBeingPerformed = .negated ∨
      f.personIsPresent = .negated ∨
      f.standsAtAttention = .negated ∨
      f.solemnDemeanor = .negated ∨
      f.hasDisrespectfulConduct = .established) := by
  simp [etiquetteModel, LegalModel.withExpected, FactStatus.and_eq_established_iff,
    and_negated_iff, FactStatus.all_eq_established_iff, all_cons_negated, all_nil_negated, or_false,
    not_established_iff, not_negated_iff, and_assoc, or_assoc]

/-! ## 第8条：禁止国歌用于商标、商业广告、私人丧事与公共场所背景音乐等 -/

@[legal_model, legal_non_action] inductive ProhibitedAnthemUse where
  | trademarkDirectOrDisguised
  | commercialAdDirectOrDisguised
  | privateFuneralOrUnsuitableOccasion
  | publicPlaceBackgroundMusicOrSimilar
  deriving DecidableEq, Repr

@[legal_model] def prohibitedAnthemUses : LegalModel (List ProhibitedAnthemUse) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_042", "2017-10-01"⟩ (.ordinary 8) "1"
    "国歌不得用于或者变相用于商标、商业广告，不得在私人丧事活动等不适宜的场合使用，不得作为公共场所的背景音乐等。").literalModel
    "国歌既不得直接也不得变相用于商标或商业广告，不得在私人丧事活动等不适宜场合使用，亦不得作为公共场所背景音乐等。"
    "“变相用于”与两处“等”字保留实质性规避与同类不适宜情形的开放边界。"
    [.trademarkDirectOrDisguised, .commercialAdDirectOrDisguised,
     .privateFuneralOrUnsuitableOccasion, .publicPlaceBackgroundMusicOrSimilar]

@[legal_model] def prohibitedAnthemUsesMap : EnumerationMapping prohibitedAnthemUses :=
  prohibitedAnthemUses.mapAtoms
    [("商标", .trademarkDirectOrDisguised),
     ("商业广告", .commercialAdDirectOrDisguised),
     ("私人丧事活动等不适宜的场合", .privateFuneralOrUnsuitableOccasion),
     ("公共场所的背景音乐等", .publicPlaceBackgroundMusicOrSimilar)]

@[legal_model] def prohibitedUseModel :
    LegalModel ((ProhibitedAnthemUse → FactStatus) → FactStatus) :=
  prohibitedAnthemUses.withExpected
    (fun u => anyOf prohibitedAnthemUses.expected u)
    (conclusion := "四类明列及兜底禁用情形任一成立即违反第8条。")
    (scopeNote := "仅判断是否触发第8条使用禁令，不直接推定第15条拘留或刑责。")

theorem art8_prohibited_use_iff (u : ProhibitedAnthemUse → FactStatus) :
    (prohibitedUseModel.expected u = .established ↔
      u .trademarkDirectOrDisguised = .established ∨
      u .commercialAdDirectOrDisguised = .established ∨
      u .privateFuneralOrUnsuitableOccasion = .established ∨
      u .publicPlaceBackgroundMusicOrSimilar = .established) ∧
    (prohibitedUseModel.expected u = .negated ↔
      u .trademarkDirectOrDisguised = .negated ∧
      u .commercialAdDirectOrDisguised = .negated ∧
      u .privateFuneralOrUnsuitableOccasion = .negated ∧
      u .publicPlaceBackgroundMusicOrSimilar = .negated) := by
  constructor
  · simp [prohibitedUseModel, LegalModel.withExpected, prohibitedAnthemUses,
      LawSource.SourceText.literalModel, LegalModel.literal, anyOf_established_iff]
  · simp [prohibitedUseModel, LegalModel.withExpected, prohibitedAnthemUses,
      LawSource.SourceText.literalModel, LegalModel.literal, anyOf_negated_iff]

/-! ## 第9条：外交活动与军队奏唱国歌特别规则制定权 -/

@[legal_model, legal_non_action] inductive AnthemSpecialDomain where
  | diplomaticActivities
  | military
  deriving DecidableEq, Repr

@[legal_model] def anthemSpecialDomains : LegalModel (List AnthemSpecialDomain) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_042", "2017-10-01"⟩ (.ordinary 9) "1" "外交活动中奏唱国歌的场合和礼仪，由外交部规定。").literalModel
    "外交活动与军队两类特殊领域奏唱国歌的场合和礼仪分别由外交部和中央军事委员会规定。"
    "两项规则制定权按领域严格分立，互不替代。"
    [.diplomaticActivities, .military]
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_02_042", "2017-10-01"⟩ (.ordinary 9) "2" "军队奏唱国歌的场合和礼仪，由中央军事委员会规定。")
      "第二款授权中央军事委员会规定军队奏唱国歌的场合和礼仪。"])

@[legal_model] def anthemSpecialDomainsMap : EnumerationMapping anthemSpecialDomains :=
  anthemSpecialDomains.mapAtoms
    [("外交活动", .diplomaticActivities), ("军队", .military)]

@[legal_model, legal_non_action] inductive AnthemSpecialRuleMaker where
  | foreignMinistry
  | centralMilitaryCommission
  deriving DecidableEq, Repr

@[legal_model] def anthemSpecialRuleMakers : LegalModel (List AnthemSpecialRuleMaker) :=
  anthemSpecialDomains.withExpected
    [.foreignMinistry, .centralMilitaryCommission]
    (conclusion := "外交部负责外交活动领域，中央军事委员会负责军队领域。")
    (scopeNote := "仅对应第9条两项专属制定主体。")

@[legal_model] def anthemSpecialRuleMakersMap : EnumerationMapping anthemSpecialRuleMakers :=
  anthemSpecialRuleMakers.mapAtoms
    [("外交部", .foreignMinistry), ("中央军事委员会", .centralMilitaryCommission)]

@[legal_model, legal_organization_use] def anthemSpecialRuleMakersRefs :
    OrganizationReferences anthemSpecialRuleMakersMap :=
  anthemSpecialRuleMakersMap.orgRefs fun
    | .centralMilitaryCommission => some (.organization centralMilitaryCommissionOrgId)
    | .foreignMinistry => none

@[legal_model] def specialRuleAuthorityModel :
    LegalModel (AnthemSpecialDomain → AnthemSpecialRuleMaker → FactStatus) :=
  anthemSpecialDomains.withExpected
    (fun domain maker =>
      FactStatus.ofBool <| match domain, maker with
        | .diplomaticActivities, .foreignMinistry => true
        | .military, .centralMilitaryCommission => true
        | _, _ => false)
    (conclusion := "外交活动奏唱场合与礼仪专由外交部规定，军队奏唱场合与礼仪专由中央军事委员会规定。")
    (scopeNote := "跨领域越权制定不具备第9条法定依据。")

theorem art9_special_authority_iff (d : AnthemSpecialDomain) (m : AnthemSpecialRuleMaker) :
    (specialRuleAuthorityModel.expected d m = .established ↔
      (d = .diplomaticActivities ∧ m = .foreignMinistry) ∨
      (d = .military ∧ m = .centralMilitaryCommission)) ∧
    (specialRuleAuthorityModel.expected d m = .negated ↔
      ¬ ((d = .diplomaticActivities ∧ m = .foreignMinistry) ∨
         (d = .military ∧ m = .centralMilitaryCommission))) := by
  cases d <;> cases m <;> decide

/-! ## 第11条与第12条：中小学四项教学职责与新闻媒体双项宣传职责 -/

@[legal_model, legal_action] inductive AnthemSchoolDuty where
  | treatAsPatrioticEducation
  | organizeLearnSinging
  | teachHistoryAndSpirit
  | teachEtiquetteCompliance
  deriving DecidableEq, Repr

@[legal_model] def anthemSchoolDuties : LegalModel (List AnthemSchoolDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_042", "2017-10-01"⟩ (.ordinary 11) "2"
    "中小学应当将国歌作为爱国主义教育的重要内容，组织学生学唱国歌，教育学生了解国歌的历史和精神内涵、遵守国歌奏唱礼仪。").literalModel
    "中小学负有将国歌作为爱国主义教育重要内容、组织学唱、讲授历史和精神内涵以及教育遵守奏唱礼仪四项并发义务。"
    "结合第一款“国歌纳入中小学教育”的制度安排。"
    [.treatAsPatrioticEducation, .organizeLearnSinging,
     .teachHistoryAndSpirit, .teachEtiquetteCompliance]
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_02_042", "2017-10-01"⟩ (.ordinary 11) "1" "国歌纳入中小学教育。") "第一款确立国歌纳入中小学教育。"])

@[legal_model] def anthemSchoolDutiesMap : EnumerationMapping anthemSchoolDuties :=
  anthemSchoolDuties.mapAtoms
    [("作为爱国主义教育的重要内容", .treatAsPatrioticEducation),
     ("组织学生学唱国歌", .organizeLearnSinging),
     ("了解国歌的历史和精神内涵", .teachHistoryAndSpirit),
     ("遵守国歌奏唱礼仪", .teachEtiquetteCompliance)]

@[legal_model] def anthemSchoolDutyActionAdapter :
    LegalModel (AnthemSchoolDuty → List Shared.ActionVocabulary.Action) :=
  anthemSchoolDuties.withExpected
    (fun
      | .treatAsPatrioticEducation => [.implement]
      | .organizeLearnSinging => [.organize]
      | .teachHistoryAndSpirit => [.train]
      | .teachEtiquetteCompliance => [.train])
    (conclusion := "四项教学职责分别对应落实爱国主义教育、组织学唱及开展历史精神与礼仪教学。")
    (scopeNote := "仅记录抽象动作词义，具体教学课时安排由教育主管部门另定。")

@[legal_model] structure Art11SchoolFacts where
  isPrimarySecondarySchool : FactStatus
  dutyFulfilled : AnthemSchoolDuty → FactStatus

@[legal_model] def schoolEducationModel : LegalModel (Art11SchoolFacts → FactStatus) :=
  anthemSchoolDuties.withExpected
    (fun f =>
      FactStatus.all
        [f.isPrimarySecondarySchool,
         f.dutyFulfilled .treatAsPatrioticEducation,
         f.dutyFulfilled .organizeLearnSinging,
         f.dutyFulfilled .teachHistoryAndSpirit,
         f.dutyFulfilled .teachEtiquetteCompliance])
    (conclusion := "中小学须全面落实四项国歌教育义务，缺任一项均未完整履行第11条。")
    (scopeNote := "限中小学阶段，高等学校及幼儿园不在本条字面范围内。")

theorem art11_school_education_iff (f : Art11SchoolFacts) :
    (schoolEducationModel.expected f = .established ↔
      f.isPrimarySecondarySchool = .established ∧
      f.dutyFulfilled .treatAsPatrioticEducation = .established ∧
      f.dutyFulfilled .organizeLearnSinging = .established ∧
      f.dutyFulfilled .teachHistoryAndSpirit = .established ∧
      f.dutyFulfilled .teachEtiquetteCompliance = .established) ∧
    (schoolEducationModel.expected f = .negated ↔
      f.isPrimarySecondarySchool = .negated ∨
      f.dutyFulfilled .treatAsPatrioticEducation = .negated ∨
      f.dutyFulfilled .organizeLearnSinging = .negated ∨
      f.dutyFulfilled .teachHistoryAndSpirit = .negated ∨
      f.dutyFulfilled .teachEtiquetteCompliance = .negated) := by
  constructor
  · simp only [schoolEducationModel, LegalModel.withExpected, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [schoolEducationModel, LegalModel.withExpected, all_cons_negated, all_nil_negated, or_false]

@[legal_model] structure Art12MediaFacts where
  isNewsMedia : FactStatus
  publicizesAnthem : FactStatus
  popularizesEtiquette : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def mediaPublicityModel : LegalModel (Art12MediaFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_042", "2017-10-01"⟩ (.ordinary 12) "1" "新闻媒体应当积极开展对国歌的宣传，普及国歌奏唱礼仪知识。").literalModel
    "新闻媒体须同时积极开展国歌宣传和普及国歌奏唱礼仪知识两项职责。"
    "不限定具体媒体形态或宣传频次。"
    (fun f => FactStatus.all [f.isNewsMedia, f.publicizesAnthem, f.popularizesEtiquette])

theorem art12_media_publicity_iff (f : Art12MediaFacts) :
    (mediaPublicityModel.expected f = .established ↔
      f.isNewsMedia = .established ∧
      f.publicizesAnthem = .established ∧
      f.popularizesEtiquette = .established) ∧
    (mediaPublicityModel.expected f = .negated ↔
      f.isNewsMedia = .negated ∨
      f.publicizesAnthem = .negated ∨
      f.popularizesEtiquette = .negated) := by
  constructor
  · simp only [mediaPublicityModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
  · simp only [mediaPublicityModel, LawSource.SourceText.literalModel, LegalModel.literal,
      all_cons_negated, all_nil_negated, or_false]

/-! ## 第13条：重要国家法定节日中央及省级广播电视台按规定时点播放国歌 -/

/-- 第13条明列的广播电台、电视台层级（另以辅助构造子区分地市/县级台与未核定层级）。 -/
@[legal_model, legal_non_action] inductive BroadcastStationTier where
  | central
  | provincial
  | subProvincial
  | undetermined
  deriving DecidableEq, Repr

attribute [legal_auxiliary "用于区分地市级、县级等非中央非省级广播电视台，非第13条明列强制播放主体"]
  BroadcastStationTier.subProvincial
attribute [legal_auxiliary "广播电视台行政层级尚未核定状态，非条文明列值"]
  BroadcastStationTier.undetermined

@[legal_model] def mandatoryBroadcastTiers : LegalModel (List BroadcastStationTier) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_042", "2017-10-01"⟩ (.ordinary 13) "1"
    "国庆节、国际劳动节等重要的国家法定节日、纪念日，中央和省、自治区、直辖市的广播电台、电视台应当按照国务院广播电视主管部门规定的时点播放国歌。").literalModel
    "第13条将法定强制播放国歌义务限定于中央和省、自治区、直辖市的广播电台、电视台。"
    "地市级、县级广播电视台不直接落入本条法定强制范围，但不排除其自愿播放或依地方安排播放。"
    [.central, .provincial]

@[legal_model] def mandatoryBroadcastTiersMap : EnumerationMapping mandatoryBroadcastTiers :=
  mandatoryBroadcastTiers.mapAtoms
    [("中央", .central), ("省、自治区、直辖市", .provincial)]

/-- 第13条明列的两项重要国家法定节日（“等重要的国家法定节日、纪念日”保留开放性）。 -/
@[legal_model, legal_non_action] inductive BroadcastHolidayKind where
  | nationalDay
  | internationalLaborDay
  deriving DecidableEq, Repr

@[legal_model] def broadcastHolidays : LegalModel (List BroadcastHolidayKind) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_042", "2017-10-01"⟩ (.ordinary 13) "1" "国庆节、国际劳动节等重要的国家法定节日、纪念日").literalModel
    "第13条明列国庆节、国际劳动节，并以“等重要的国家法定节日、纪念日”保留其他重要法定节日和纪念日。"
    "是否属于其他重要国家法定节日、纪念日须由外部核定。"
    [.nationalDay, .internationalLaborDay]

@[legal_model] def broadcastHolidaysMap : EnumerationMapping broadcastHolidays :=
  broadcastHolidays.mapAtoms
    [("国庆节", .nationalDay), ("国际劳动节", .internationalLaborDay)]

@[legal_model] structure Art13BroadcastFacts where
  stationTier : BroadcastStationTier
  listedHoliday : BroadcastHolidayKind → FactStatus
  otherImportantNationalHolidayOrMemorial : FactStatus
  broadcastAtAuthorityPrescribedTime : FactStatus

@[legal_auxiliary "判定广播电视台层级是否落入第13条中央或省级范围，未核定保持未定"]
private def broadcastTierQualifies : BroadcastStationTier → FactStatus
  | .central | .provincial => .established
  | .subProvincial => .negated
  | .undetermined => .undetermined

/-- 第13条：依次输出（法定播放义务是否触发，是否按国务院广播电视主管部门规定时点合规播放）。 -/
@[legal_model] def broadcastDutyModel :
    LegalModel (Art13BroadcastFacts → FactStatus × FactStatus) :=
  mandatoryBroadcastTiers.withExpected
    (fun f =>
      let holidayOk :=
        (anyOf broadcastHolidays.expected f.listedHoliday).or f.otherImportantNationalHolidayOrMemorial
      let duty := (broadcastTierQualifies f.stationTier).and holidayOk
      (duty, duty.and f.broadcastAtAuthorityPrescribedTime))
    (conclusion := "中央或省级广播电台、电视台在国庆节、国际劳动节或其他重要国家法定节日、纪念日负有按规定时点播放国歌义务；地市级、县级台不触发本条强制义务。")
    (scopeNote := "仅核对第13条强制播放触发与时点合规；具体规定时点以国务院广播电视主管部门通知为准。")

theorem art13_broadcast_tier_boundary (lh : BroadcastHolidayKind → FactStatus)
    (otherH atTime : FactStatus) :
    (broadcastDutyModel.expected ⟨.subProvincial, lh, otherH, atTime⟩).1 = .negated ∧
    (broadcastDutyModel.expected
      ⟨.central, fun | .nationalDay => .established | _ => .negated, .negated, .established⟩) =
      (.established, .established) ∧
    (broadcastDutyModel.expected
      ⟨.undetermined, fun | .nationalDay => .established | _ => .negated, .negated, .established⟩).1 =
      .undetermined := by
  refine ⟨?_, by decide, by decide⟩
  simp only [broadcastDutyModel, LegalModel.withExpected, broadcastTierQualifies]
  cases ((anyOf broadcastHolidays.expected lh).or otherH) <;> decide

/-- 第13条全称三态双输出刻画：同时刻画法定播放义务与按规定时点播放合规两项输出的成立与否定，
完整覆盖中央/省级/地市县级/未核定四类层级与国庆节/劳动节/其他重要节日纪念日全部分支。 -/
theorem art13_broadcast_duty_iff (f : Art13BroadcastFacts) :
    ((broadcastDutyModel.expected f).1 = .established ↔
      (f.stationTier = .central ∨ f.stationTier = .provincial) ∧
      (f.listedHoliday .nationalDay = .established ∨
       f.listedHoliday .internationalLaborDay = .established ∨
       f.otherImportantNationalHolidayOrMemorial = .established)) ∧
    ((broadcastDutyModel.expected f).1 = .negated ↔
      f.stationTier = .subProvincial ∨
      (f.listedHoliday .nationalDay = .negated ∧
       f.listedHoliday .internationalLaborDay = .negated ∧
       f.otherImportantNationalHolidayOrMemorial = .negated)) ∧
    ((broadcastDutyModel.expected f).2 = .established ↔
      (broadcastDutyModel.expected f).1 = .established ∧
      f.broadcastAtAuthorityPrescribedTime = .established) ∧
    ((broadcastDutyModel.expected f).2 = .negated ↔
      (broadcastDutyModel.expected f).1 = .negated ∨
      f.broadcastAtAuthorityPrescribedTime = .negated) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases f with ⟨tier, lh, otherH, atTime⟩
    simp only [broadcastDutyModel, LegalModel.withExpected, FactStatus.and_eq_established_iff,
      or_established_iff, anyOf_established_iff, broadcastHolidays, LawSource.SourceText.literalModel,
      LegalModel.literal, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      or_assoc]
    cases tier <;> simp [broadcastTierQualifies]
  · rcases f with ⟨tier, lh, otherH, atTime⟩
    simp only [broadcastDutyModel, LegalModel.withExpected, and_negated_iff,
      FactStatus.or_eq_negated_iff, anyOf_negated_iff, broadcastHolidays,
      LawSource.SourceText.literalModel, LegalModel.literal, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, and_assoc]
    cases tier <;> simp [broadcastTierQualifies]
  · simp [broadcastDutyModel, LegalModel.withExpected, FactStatus.and_eq_established_iff]
  · simp [broadcastDutyModel, LegalModel.withExpected, and_negated_iff]

/-! ## 第14条：县级以上各级人民政府及其有关部门监督管理 -/

@[legal_model] def art14SupervisingGov : LegalModel (List OrgType) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_042", "2017-10-01"⟩ (.ordinary 14) "1"
    "县级以上各级人民政府及其有关部门在各自职责范围内，对国歌的奏唱、播放和使用进行监督管理。").literalModel
    "国歌监督管理主体为县级以上各级人民政府及其有关部门，乡级人民政府不具备本条监督管理主体资格。"
    "各有关部门须在各自职责范围内履职，不得超越职责范围。"
    [localGovernmentType]

@[legal_model] def art14SupervisingGovMap : EnumerationMapping art14SupervisingGov :=
  art14SupervisingGov.mapSingle "县级以上各级人民政府"

@[legal_model, legal_organization_use] def art14SupervisingGovRefs :
    OrganizationReferences art14SupervisingGovMap :=
  art14SupervisingGovMap.uniformOrgType localGovernmentType

@[legal_model] structure Art14SupervisionFacts where
  isGovOrDepartment : FactStatus
  level : Option Level
  withinOwnDutyScope : FactStatus
  deriving DecidableEq

@[legal_auxiliary "判断行政层级是否达到县级以上，缺失层级保留未定"]
private def levelAtLeastCounty : Option Level → FactStatus
  | none => .undetermined
  | some .belowCounty => .negated
  | some .county | some .aboveCounty => .established

@[legal_model] def supervisionModel : LegalModel (Art14SupervisionFacts → FactStatus) :=
  art14SupervisingGov.withExpected
    (fun f =>
      FactStatus.all [f.isGovOrDepartment, levelAtLeastCounty f.level, f.withinOwnDutyScope])
    (conclusion := "须同时满足人民政府或其有关部门身份、行政层级为县级以上以及在各自职责范围内三项要件。")
    (scopeNote := "乡级人民政府（belowCounty）不落入本条监督管理主体范围。")

theorem art14_supervision_iff (f : Art14SupervisionFacts) :
    (supervisionModel.expected f = .established ↔
      f.isGovOrDepartment = .established ∧
      (f.level = some .county ∨ f.level = some .aboveCounty) ∧
      f.withinOwnDutyScope = .established) ∧
    (supervisionModel.expected f = .negated ↔
      f.isGovOrDepartment = .negated ∨
      f.level = some .belowCounty ∨
      f.withinOwnDutyScope = .negated) := by
  constructor
  · simp only [supervisionModel, LegalModel.withExpected, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    cases f.level with
    | none => simp [levelAtLeastCounty]
    | some lv => cases lv <;> simp [levelAtLeastCounty]
  · simp only [supervisionModel, LegalModel.withExpected, all_cons_negated, all_nil_negated, or_false]
    cases f.level with
    | none => simp [levelAtLeastCounty]
    | some lv => cases lv <;> simp [levelAtLeastCounty]

/-! ## 第15条：公共场合故意侮辱国歌的警告、十五日以下拘留与刑事责任 -/

@[legal_model, legal_action] inductive AnthemInsultMode where
  | tamperLyricsOrScore
  | distortedOrDerogatoryPerformance
  | otherInsultingManner
  deriving DecidableEq, Repr

@[legal_model] def anthemInsultModes : LegalModel (List AnthemInsultMode) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_042", "2017-10-01"⟩ (.ordinary 15) "1"
    "在公共场合，故意篡改国歌歌词、曲谱，以歪曲、贬损方式奏唱国歌，或者以其他方式侮辱国歌的，由公安机关处以警告或者十五日以下拘留；构成犯罪的，依法追究刑事责任。").literalModel
    "第15条涵摄故意篡改国歌歌词曲谱、以歪曲贬损方式奏唱以及以其他方式侮辱国歌三类情形，且须发生在公共场合并具备故意。"
    "不同于国旗法第23条与国徽法第18条，本条将公安机关“警告或者十五日以下拘留”作为基础行政处罚档次，另以“构成犯罪的”衔接刑事责任。"
    [.tamperLyricsOrScore, .distortedOrDerogatoryPerformance, .otherInsultingManner]

@[legal_model] def anthemInsultModesMap : EnumerationMapping anthemInsultModes :=
  anthemInsultModes.mapAtoms
    [("故意篡改国歌歌词、曲谱", .tamperLyricsOrScore),
     ("以歪曲、贬损方式奏唱国歌", .distortedOrDerogatoryPerformance),
     ("以其他方式侮辱国歌", .otherInsultingManner)]

@[legal_model] def anthemInsultModeActionAdapter :
    LegalModel (AnthemInsultMode → List Shared.ActionVocabulary.Action) :=
  anthemInsultModes.withExpected
    (fun _ => [.conduct])
    (conclusion := "三类方式在抽象动作层均属实施侮辱行为，具体主观故意须独立核定。")
    (scopeNote := "无意唱错、跑调等非故意情形不构成第15条行为。")

@[legal_model] def art15SanctionAuthority : LegalModel (List OrgType) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_042", "2017-10-01"⟩ (.ordinary 15) "1" "公安机关").literalModel
    "行政警告或十五日以下拘留的处罚主体限定为公安机关。"
    "不判断个案地域管辖。"
    [publicSecurityType]

@[legal_model] def art15SanctionAuthorityMap : EnumerationMapping art15SanctionAuthority :=
  art15SanctionAuthority.mapSingle "公安机关"

@[legal_model, legal_organization_use] def art15SanctionAuthorityRefs :
    OrganizationReferences art15SanctionAuthorityMap :=
  art15SanctionAuthorityMap.uniformOrgType publicSecurityType

/-- 第15条明列的两类公安机关行政处罚种类。 -/
@[legal_model, legal_non_action] inductive AnthemAdminSanctionKind where
  | warning
  | detentionUpTo15Days
  deriving DecidableEq, Repr

@[legal_model] def anthemAdminSanctions : LegalModel (List AnthemAdminSanctionKind) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_042", "2017-10-01"⟩ (.ordinary 15) "1" "警告或者十五日以下拘留").literalModel
    "公安机关可处以警告或者十五日以下拘留两类行政处罚。"
    "十五日以下含本数 15 日。"
    [.warning, .detentionUpTo15Days]

@[legal_model] def anthemAdminSanctionsMap : EnumerationMapping anthemAdminSanctions :=
  anthemAdminSanctions.mapAtoms
    [("警告", .warning), ("十五日以下拘留", .detentionUpTo15Days)]

@[legal_model] structure Art15ConductFacts where
  publicPlace : FactStatus
  intentional : FactStatus
  insultMode : AnthemInsultMode → FactStatus
  constitutesCrime : FactStatus

/-- 第15条：依次输出（公安机关行政警告/拘留是否触发，依法追究刑事责任是否触发）。 -/
@[legal_model] def insultSanctionModel :
    LegalModel (Art15ConductFacts → FactStatus × FactStatus) :=
  anthemInsultModes.withExpected
    (fun f =>
      let base :=
        FactStatus.all [f.publicPlace, f.intentional, anyOf anthemInsultModes.expected f.insultMode]
      (base, base.and f.constitutesCrime))
    (conclusion := "公共场合故意实施三类侮辱方式之一时，触发公安机关警告或十五日以下拘留；同时核定构成犯罪的，依法追究刑事责任。")
    (scopeNote := "不替代刑法第299条定罪标准或治安管理处罚具体幅度裁量。")

theorem art15_insult_sanction_iff (f : Art15ConductFacts) :
    ((insultSanctionModel.expected f).1 = .established ↔
      f.publicPlace = .established ∧
      f.intentional = .established ∧
      (f.insultMode .tamperLyricsOrScore = .established ∨
       f.insultMode .distortedOrDerogatoryPerformance = .established ∨
       f.insultMode .otherInsultingManner = .established)) ∧
    ((insultSanctionModel.expected f).1 = .negated ↔
      f.publicPlace = .negated ∨
      f.intentional = .negated ∨
      (f.insultMode .tamperLyricsOrScore = .negated ∧
       f.insultMode .distortedOrDerogatoryPerformance = .negated ∧
       f.insultMode .otherInsultingManner = .negated)) ∧
    ((insultSanctionModel.expected f).2 = .established ↔
      (insultSanctionModel.expected f).1 = .established ∧
      f.constitutesCrime = .established) ∧
    ((insultSanctionModel.expected f).2 = .negated ↔
      (insultSanctionModel.expected f).1 = .negated ∨
      f.constitutesCrime = .negated) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [insultSanctionModel, LegalModel.withExpected, anthemInsultModes,
      LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.all_eq_established_iff, anyOf_established_iff]
  · simp [insultSanctionModel, LegalModel.withExpected, anthemInsultModes,
      LawSource.SourceText.literalModel, LegalModel.literal,
      all_cons_negated, all_nil_negated, or_false, anyOf_negated_iff]
  · simp [insultSanctionModel, LegalModel.withExpected, FactStatus.and_eq_established_iff]
  · simp [insultSanctionModel, LegalModel.withExpected, and_negated_iff]

/-- 第15条公安机关行政处罚方案合规性核查：未知机关（`none`）或拘留 0 日/缺失日数保持未定；
已核定非公安机关或拟处 16 日及以上拘留明确否定；公安机关警告或 1 至 15 日拘留合规。 -/
@[legal_model] def detentionLimitModel :
    LegalModel (Option OrgType → AnthemAdminSanctionKind → Option Nat → FactStatus) :=
  anthemAdminSanctions.withExpected
    (fun issuer kind days =>
      let organOk : FactStatus := match issuer with
        | none => .undetermined
        | some o => FactStatus.ofBool (art15SanctionAuthority.expected.contains o)
      let sanctionOk : FactStatus := match kind with
        | .warning => .established
        | .detentionUpTo15Days =>
          match days with
          | none => .undetermined
          | some n => if n == 0 then .undetermined else FactStatus.ofBool (decide (n ≤ 15))
      organOk.and sanctionOk)
    (conclusion := "公安机关适用警告或 1 至 15 日拘留合规；非公安机关或 16 日及以上拘留明确否定；未知机关（`none`）或拘留 0 日/缺失日数在无否定前提下保持未定。")
    (scopeNote := "独立于第15条违法构成要件核对处罚主体、种类与拘留日数上限。")

theorem art15_sanction_edges :
    detentionLimitModel.expected (some publicSecurityType) .warning none = .established ∧
    detentionLimitModel.expected (some publicSecurityType) .detentionUpTo15Days (some 14) = .established ∧
    detentionLimitModel.expected (some publicSecurityType) .detentionUpTo15Days (some 15) = .established ∧
    detentionLimitModel.expected (some publicSecurityType) .detentionUpTo15Days (some 16) = .negated ∧
    detentionLimitModel.expected (some localGovernmentType) .warning none = .negated ∧
    detentionLimitModel.expected none .warning none = .undetermined ∧
    detentionLimitModel.expected (some publicSecurityType) .detentionUpTo15Days (some 0) = .undetermined ∧
    detentionLimitModel.expected (some publicSecurityType) .detentionUpTo15Days none = .undetermined := by
  decide

/-- 第15条处罚方案全称三态刻画：独立于违法构成要件，对任意可选主体、处罚种类与日数完整刻画合规与否定条件。 -/
theorem art15_detention_limit_iff (issuer : Option OrgType) (kind : AnthemAdminSanctionKind)
    (days : Option Nat) :
    (detentionLimitModel.expected issuer kind days = .established ↔
      issuer = some publicSecurityType ∧
      (kind = .warning ∨ (kind = .detentionUpTo15Days ∧ ∃ n, days = some n ∧ 0 < n ∧ n ≤ 15))) ∧
    (detentionLimitModel.expected issuer kind days = .negated ↔
      (∃ o, issuer = some o ∧ o ≠ publicSecurityType) ∨
      (kind = .detentionUpTo15Days ∧ ∃ n, days = some n ∧ 15 < n)) := by
  cases issuer with
  | none =>
    cases kind with
    | warning => simp [detentionLimitModel, LegalModel.withExpected, FactStatus.and]
    | detentionUpTo15Days =>
      cases days with
      | none => simp [detentionLimitModel, LegalModel.withExpected, FactStatus.and]
      | some n =>
        cases n with
        | zero => simp [detentionLimitModel, LegalModel.withExpected, FactStatus.and]
        | succ k =>
          simp only [detentionLimitModel, LegalModel.withExpected, beq_iff_eq, Nat.succ_ne_zero,
            ↓reduceIte, reduceCtorEq, false_and, iff_false, Option.some.injEq, exists_eq_left',
            exists_false, false_or, true_and]
          cases hle : decide (k + 1 ≤ 15)
          · simp_all [FactStatus.ofBool, FactStatus.and]; omega
          · simp_all [FactStatus.ofBool, FactStatus.and]
  | some o =>
    by_cases ho : o = publicSecurityType
    · subst ho
      cases kind with
      | warning =>
        simp [detentionLimitModel, LegalModel.withExpected, art15SanctionAuthority,
          LawSource.SourceText.literalModel, LegalModel.literal, FactStatus.ofBool, FactStatus.and]
      | detentionUpTo15Days =>
        cases days with
        | none =>
          simp [detentionLimitModel, LegalModel.withExpected, art15SanctionAuthority,
            LawSource.SourceText.literalModel, LegalModel.literal, FactStatus.ofBool, FactStatus.and]
        | some n =>
          cases n with
          | zero =>
            simp [detentionLimitModel, LegalModel.withExpected, art15SanctionAuthority,
              LawSource.SourceText.literalModel, LegalModel.literal, FactStatus.ofBool, FactStatus.and]
          | succ k =>
            simp only [detentionLimitModel, LegalModel.withExpected, art15SanctionAuthority,
              LawSource.SourceText.literalModel, LegalModel.literal, List.contains_eq_mem,
              List.mem_singleton, decide_true, FactStatus.ofBool, beq_iff_eq, Nat.succ_ne_zero,
              ↓reduceIte, Option.some.injEq, true_and, exists_eq_left', Nat.zero_lt_succ,
              reduceCtorEq, false_or]
            cases hle : decide (k + 1 ≤ 15)
            · simp_all [FactStatus.and]; omega
            · simp_all [FactStatus.and]
    · cases kind with
      | warning =>
        simp [detentionLimitModel, LegalModel.withExpected, art15SanctionAuthority,
          LawSource.SourceText.literalModel, LegalModel.literal, ho, FactStatus.ofBool, FactStatus.and]
      | detentionUpTo15Days =>
        cases days with
        | none =>
          simp [detentionLimitModel, LegalModel.withExpected, art15SanctionAuthority,
            LawSource.SourceText.literalModel, LegalModel.literal, ho, FactStatus.ofBool, FactStatus.and]
        | some n =>
          cases n with
          | zero =>
            simp [detentionLimitModel, LegalModel.withExpected, art15SanctionAuthority,
              LawSource.SourceText.literalModel, LegalModel.literal, ho, FactStatus.ofBool, FactStatus.and]
          | succ k =>
            simp only [detentionLimitModel, LegalModel.withExpected, art15SanctionAuthority,
              LawSource.SourceText.literalModel, LegalModel.literal, List.contains_eq_mem,
              List.mem_singleton, FactStatus.ofBool, beq_iff_eq, Nat.succ_ne_zero,
              ↓reduceIte, Option.some.injEq, ho, false_and, iff_false, exists_eq_left']
            cases decide (k + 1 ≤ 15) <;> simp [FactStatus.and, ho]

/-! ## 第16条：2017 年 10 月 1 日施行边界 -/

@[legal_model] def commencementDate : Ymd := ⟨2017, 10, 1⟩

@[legal_model] def commencementModel : LegalModel (Ymd → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_042", "2017-10-01"⟩ (.ordinary 16) "1" "本法自2017年10月1日起施行。").literalModel
    "本法自 2017 年 10 月 1 日（含当日）起施行；此前尚未施行，非法公历日期失败关闭为未定。"
    "仅刻画整法施行起算日，不推定个案溯及力。"
    (fun d => if !d.valid then .undetermined else FactStatus.ofBool (commencementDate.le d))

theorem art16_commencement_boundaries :
    commencementModel.expected ⟨2017, 9, 30⟩ = .negated ∧
    commencementModel.expected ⟨2017, 10, 1⟩ = .established ∧
    commencementModel.expected ⟨2017, 10, 2⟩ = .established ∧
    commencementModel.expected ⟨2017, 2, 29⟩ = .undetermined := by
  decide

/-- 第16条全称刻画：对任意公历日期 `d`，完整刻画已施行、未施行与非法日期未定三态。 -/
theorem art16_in_force_iff (d : Ymd) :
    (commencementModel.expected d = .established ↔ d.valid = true ∧ commencementDate.le d = true) ∧
    (commencementModel.expected d = .negated ↔ d.valid = true ∧ commencementDate.le d = false) ∧
    (commencementModel.expected d = .undetermined ↔ d.valid = false) := by
  simp only [commencementModel, LawSource.SourceText.literalModel, LegalModel.literal]
  cases hv : d.valid <;> cases hle : commencementDate.le d <;> simp [FactStatus.ofBool]

/-! ## 合成边界回归示例 -/

example :
    (etiquetteModel.expected ⟨.established, .established, .established, .established, .negated⟩) =
      (.established, .established) ∧
    (etiquetteModel.expected ⟨.established, .established, .established, .established, .established⟩) =
      (.established, .negated) ∧
    (etiquetteModel.expected ⟨.established, .negated, .negated, .negated, .established⟩) =
      (.negated, .negated) := by
  decide

end CnLaw.Semantics.Constitutional.NationalAnthem.EtiquetteBroadcastAndLiability
