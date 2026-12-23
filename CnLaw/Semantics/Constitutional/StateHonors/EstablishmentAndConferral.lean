import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeWork

/-!
# 《中华人民共和国国家勋章和国家荣誉称号法》设立、提名、决定与颁授（第1至10条）

2015 年 12 月 27 日第十二届全国人民代表大会常务委员会第十八次会议通过，依第二十一条自
2016 年 1 月 1 日起施行（全国目录 `cn_02_041`，官方文本锚点
`lexifina/china-law@8cfb75cfc5/法律/国家勋章和国家荣誉称号法`）。

## 已建模条款与阅读导航
1. **第1条（立法目的与宪法依据）**：`purposeModel` 核对宪法依据及四项立法目的要素。
2. **第2条（最高荣誉定位与本法适用范围）**：`scopeModel` 区分国家勋章/国家荣誉称号的设立、授予与其他非最高荣誉表彰。
3. **第3条（“共和国勋章”与“友谊勋章”设立及授予条件）**：`medalEligibilityModel` 区分共和国勋章的巨大贡献/卓越功勋要件与友谊勋章的外国人身份限定。
4. **第4条（国家荣誉称号领域与冠名决定权）**：`honoraryTitleModel` 核对九类明列领域及开放兜底、重大贡献与崇高声誉，以及全国人大常委会决定授予时确定具体名称的权限。
5. **第5条（授予议案提出权）**：`proposalModel` 区分委员长会议“根据各方面的建议”提出议案与国务院、中央军委直接向全国人大常委会提出议案。
6. **第6条（常委会决定权）**：`npcscDecisionModel` 核对全国人大常委会决定授予的程序与实体要件。
7. **第7条（国家主席常规颁授与签发证书）**：`regularConferralModel` 核对国家主席根据全国人大常委会决定授予勋章/奖章并签发证书。
8. **第8条（国家主席国事活动直接授予“友谊勋章”）**：`directConferralModel` 核对无需常委会决定的特别通道，并证明其严格限于国事活动中的“友谊勋章”而不涵盖“共和国勋章”或国家荣誉称号。
9. **第9条（颁授仪式时间安排）**：`ceremonyTimingModel` 核对国庆日、其他重大节日纪念日及“必要时”在其他时间举行颁授仪式的边界。
10. **第10条（国家功勋簿记载）**：`meritRegisterModel` 核对国家功勋簿同时记载获得者及其功绩的完整性。

## 共用计算口径与模型边界
- 全部待证事实采用三态 `CnLaw.Organization.FactStatus`，未查明事实保持 `.undetermined`，绝不塌缩为否定。
- 本模块覆盖第 1 至 10 条；第 13、18 条已由 `CnLaw.Semantics.Constitutional.StateHonors.Revocation` 覆盖，第 11–12、14–17、19–21 条见同目录 `RightsCustodyAndAdministration`。
- 不替代全国人大常委会具体审议表决记录或国家功勋荣誉表彰工作机构的实务评选细则。
-/

namespace CnLaw.Semantics.Constitutional.StateHonors.EstablishmentAndConferral

open CnLaw CnLaw.Organization CnLaw.LegalModel
open CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.CommitteeWork (chairMeetingType)

@[legal_auxiliary "三态列表析取聚合助手，空列表无肯定证据"]
private def anyOf {α : Type} (xs : List α) (f : α → FactStatus) : FactStatus :=
  xs.foldr (fun x acc => (f x).or acc) .negated

@[legal_auxiliary "三态析取的肯定充要引理"]
private theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三态列表析取的肯定存在性刻画"]
private theorem anyOf_established_iff {α : Type} (xs : List α) (f : α → FactStatus) :
    anyOf xs f = .established ↔ ∃ x ∈ xs, f x = .established := by
  induction xs with
  | nil => simp [anyOf]
  | cons x xs ih =>
    change (f x).or (anyOf xs f) = .established ↔ _
    simp [or_established_iff, ih]

@[legal_auxiliary "三态合取否定充要引理"]
private theorem and_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三态空列表全合取不为否定引理"]
private theorem all_nil_negated : (FactStatus.all [] = .negated) ↔ False := by decide

@[legal_auxiliary "三态非空全合取否定充要引理"]
private theorem all_cons_negated (x : FactStatus) (xs : List FactStatus) :
    FactStatus.all (x :: xs) = .negated ↔ x = .negated ∨ FactStatus.all xs = .negated := by
  simp only [FactStatus.all, and_negated_iff]

@[legal_auxiliary "三态列表析取的否定全称刻画"]
private theorem anyOf_negated_iff {α : Type} (xs : List α) (f : α → FactStatus) :
    anyOf xs f = .negated ↔ ∀ x ∈ xs, f x = .negated := by
  induction xs with
  | nil => simp [anyOf]
  | cons x xs ih =>
    change (f x).or (anyOf xs f) = .negated ↔ _
    simp [FactStatus.or_eq_negated_iff, ih]

/-! ## 第1条：立法目的与宪法依据 -/

/-- 第1条规定的立法目的与宪法依据要件。 -/
@[legal_model] structure LegislativePurposeFacts where
  constitutionalBasis : FactStatus
  rewardOutstandingContributors : FactStatus
  promoteNationalAndEraSpirit : FactStatus
  motivateModernization : FactStatus
  achieveNationalRejuvenation : FactStatus
  deriving DecidableEq, Repr

/-- 第1条：核对是否具备宪法依据并契合四项立法目的。 -/
@[legal_model] def purposeModel : LegalModel (LegislativePurposeFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_041", "2016-01-01"⟩ (.ordinary 1) "1"
    "为了褒奖在中国特色社会主义建设中作出突出贡献的杰出人士，弘扬民族精神和时代精神，激发全国各族人民建设富强、民主、文明、和谐的社会主义现代化国家的积极性，实现中华民族伟大复兴，根据宪法，制定本法。").literalModel
    "本法以宪法为制定依据，并列褒奖突出贡献杰出人士、弘扬民族与时代精神、激发现代化建设积极性及实现中华民族伟大复兴四项目标。"
    "仅刻画第1条立法目的与宪法依据核对框架，不直接推出具体授予或撤销结论。"
    (fun f => FactStatus.all
      [f.constitutionalBasis, f.rewardOutstandingContributors,
       f.promoteNationalAndEraSpirit, f.motivateModernization,
       f.achieveNationalRejuvenation])
    (externalFacts := ["待核查事项是否以宪法为依据及各项立法目的要素的核定结果。"])

/-- 第1条全称三态刻画：五项要件全部成立方成立，任一要件否定即否定（其余情形保持未定）。 -/
theorem art1_purpose_iff (f : LegislativePurposeFacts) :
    (purposeModel.expected f = .established ↔
      f.constitutionalBasis = .established ∧
      f.rewardOutstandingContributors = .established ∧
      f.promoteNationalAndEraSpirit = .established ∧
      f.motivateModernization = .established ∧
      f.achieveNationalRejuvenation = .established) ∧
    (purposeModel.expected f = .negated ↔
      f.constitutionalBasis = .negated ∨
      f.rewardOutstandingContributors = .negated ∨
      f.promoteNationalAndEraSpirit = .negated ∨
      f.motivateModernization = .negated ∨
      f.achieveNationalRejuvenation = .negated) := by
  constructor
  · simp only [purposeModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
  · simp only [purposeModel, LawSource.SourceText.literalModel, LegalModel.literal,
      all_cons_negated, all_nil_negated, or_false]

/-! ## 第2条：国家最高荣誉定位与本法适用范围 -/

/-- 第2条明列的两类国家最高荣誉。 -/
@[legal_model, legal_non_action] inductive HonorCategory where
  | nationalMedal
  | nationalHonoraryTitle
  deriving DecidableEq, Repr

@[legal_model] def honorCategories : LegalModel (List HonorCategory) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_041", "2016-01-01"⟩ (.ordinary 2) "1" "国家勋章和国家荣誉称号为国家最高荣誉。").literalModel
    "国家勋章和国家荣誉称号共同构成国家最高荣誉。"
    "仅表达第2条第一款明列的两类最高荣誉，不含国务院、中央军委职权范围内的其他表彰奖励。"
    [.nationalMedal, .nationalHonoraryTitle]

@[legal_model] def honorCategoriesMap : EnumerationMapping honorCategories :=
  honorCategories.mapAtoms
    [("国家勋章", .nationalMedal), ("国家荣誉称号", .nationalHonoraryTitle)]

/-- 第2条第二款明列适用本法的两类活动：设立与授予。 -/
@[legal_model, legal_action] inductive HonorActKind where
  | establishment
  | conferral
  deriving DecidableEq, Repr

@[legal_model] def honorActKinds : LegalModel (List HonorActKind) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_041", "2016-01-01"⟩ (.ordinary 2) "2" "国家勋章和国家荣誉称号的设立和授予，适用本法。").literalModel
    "国家勋章和国家荣誉称号的设立与授予均适用本法。"
    "第2条第二款明列设立和授予两类核心活动；具体撤销与保管规则见后续条文。"
    [.establishment, .conferral]

@[legal_model] def honorActKindsMap : EnumerationMapping honorActKinds :=
  honorActKinds.mapAtoms [("设立", .establishment), ("授予", .conferral)]

@[legal_model] def honorActActionAdapter :
    LegalModel (HonorActKind → List Shared.ActionVocabulary.Action) :=
  honorActKinds.withExpected
    (fun
      | .establishment => [.establish]
      | .conferral => [.award])
    (conclusion := "设立对应建立荣誉制度，授予对应颁授国家最高荣誉。")
    (scopeNote := "仅记录抽象动作词义成分，不赋予具体机关未经法定程序的权限。")

/-- 第2条适用范围核查输入。 -/
@[legal_model] structure StatuteScopeFacts where
  isHighestHonor : HonorCategory → FactStatus
  activity : HonorActKind → FactStatus

/-- 第2条：判断某项荣誉事项是否落入本法设立或授予的适用范围。 -/
@[legal_model] def scopeModel : LegalModel (StatuteScopeFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_041", "2016-01-01"⟩ (.ordinary 2) "2" "国家勋章和国家荣誉称号的设立和授予，适用本法。").literalModel
    "对象属于国家勋章或国家荣誉称号且行为属于设立或授予时，适用本法。"
    "不排除第20条国务院、中央军委在各自职权范围内开展的其他功勋荣誉表彰奖励。"
    (fun s => (anyOf honorCategories.expected s.isHighestHonor).and
      (anyOf honorActKinds.expected s.activity))
    (methods := [.literal, .systematic])
    (supporting := [honorCategories.asRelatedSupport "第一款明确国家勋章和国家荣誉称号为国家最高荣誉。"])
    (externalFacts := ["待判断荣誉是否属于国家勋章或国家荣誉称号，以及行为是否属于设立或授予。"])

theorem art2_scope_iff (s : StatuteScopeFacts) :
    (scopeModel.expected s = .established ↔
      (s.isHighestHonor .nationalMedal = .established ∨
        s.isHighestHonor .nationalHonoraryTitle = .established) ∧
      (s.activity .establishment = .established ∨
        s.activity .conferral = .established)) ∧
    (scopeModel.expected s = .negated ↔
      (s.isHighestHonor .nationalMedal = .negated ∧
        s.isHighestHonor .nationalHonoraryTitle = .negated) ∨
      (s.activity .establishment = .negated ∧
        s.activity .conferral = .negated)) := by
  constructor
  · simp [scopeModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.and_eq_established_iff, anyOf_established_iff, honorCategories, honorActKinds]
  · simp [scopeModel, LawSource.SourceText.literalModel, LegalModel.literal,
      and_negated_iff, anyOf_negated_iff, honorCategories, honorActKinds]

/-! ## 第3条：“共和国勋章”与“友谊勋章”设立及授予条件 -/

/-- 第3条设立的两种国家勋章。 -/
@[legal_model, legal_non_action] inductive NationalMedalKind where
  | republicMedal
  | friendshipMedal
  deriving DecidableEq, Repr

@[legal_model] def nationalMedals : LegalModel (List NationalMedalKind) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_041", "2016-01-01"⟩ (.ordinary 3) "1"
    "国家设立“共和国勋章”，授予在中国特色社会主义建设和保卫国家中作出巨大贡献、建立卓越功勋的杰出人士。").literalModel
    "国家设立“共和国勋章”与“友谊勋章”两类国家勋章。"
    "两类勋章分别受第3条第一款、第二款不同构成要件约束。"
    [.republicMedal, .friendshipMedal]
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_02_041", "2016-01-01"⟩ (.ordinary 3) "2"
      "国家设立“友谊勋章”，授予在我国社会主义现代化建设和促进中外交流合作、维护世界和平中作出杰出贡献的外国人。")
      "第二款设立“友谊勋章”并限定授予对象为外国人。"])

@[legal_model] def nationalMedalsMap : EnumerationMapping nationalMedals :=
  nationalMedals.mapAtoms
    [("共和国勋章", .republicMedal), ("友谊勋章", .friendshipMedal)]

/-- 第3条国家勋章授予实体条件核查事实。 -/
@[legal_model] structure MedalEligibilityFacts where
  /-- 共和国勋章要件：在中国特色社会主义建设和保卫国家中作出巨大贡献。 -/
  hugeContributionInConstructionOrDefense : FactStatus
  /-- 共和国勋章要件：建立卓越功勋。 -/
  outstandingMerit : FactStatus
  /-- 友谊勋章身份限定：系外国人。 -/
  isForeignNational : FactStatus
  /-- 友谊勋章贡献要件：在我国社会主义现代化建设、促进中外交流合作或维护世界和平中作出杰出贡献。 -/
  outstandingContributionInModernizationExchangeOrPeace : FactStatus
  deriving DecidableEq, Repr

/-- 第3条：按勋章类别分别核查授予实体条件。 -/
@[legal_model] def medalEligibilityModel :
    LegalModel (NationalMedalKind → MedalEligibilityFacts → FactStatus) :=
  nationalMedals.withExpected
    (fun kind f =>
      match kind with
      | .republicMedal => f.hugeContributionInConstructionOrDefense.and f.outstandingMerit
      | .friendshipMedal =>
        f.isForeignNational.and f.outstandingContributionInModernizationExchangeOrPeace)
    (conclusion := "“共和国勋章”须兼具巨大贡献与卓越功勋；“友谊勋章”须同时满足外国人身份及现代化建设、中外交流合作或维护世界和平方面的杰出贡献。")
    (scopeNote := "仅判断第3条实体资格，不替代第5至8条的议案、决定或直接颁授程序；第3条第一款未对“共和国勋章”原文载明国籍排除条款，模型不擅自增设。")

theorem art3_republic_medal_iff (f : MedalEligibilityFacts) :
    (medalEligibilityModel.expected .republicMedal f = .established ↔
      f.hugeContributionInConstructionOrDefense = .established ∧
      f.outstandingMerit = .established) ∧
    (medalEligibilityModel.expected .republicMedal f = .negated ↔
      f.hugeContributionInConstructionOrDefense = .negated ∨
      f.outstandingMerit = .negated) := by
  simp only [medalEligibilityModel, LegalModel.withExpected, FactStatus.and_eq_established_iff,
    and_negated_iff, and_self]

theorem art3_friendship_medal_iff (f : MedalEligibilityFacts) :
    (medalEligibilityModel.expected .friendshipMedal f = .established ↔
      f.isForeignNational = .established ∧
      f.outstandingContributionInModernizationExchangeOrPeace = .established) ∧
    (medalEligibilityModel.expected .friendshipMedal f = .negated ↔
      f.isForeignNational = .negated ∨
      f.outstandingContributionInModernizationExchangeOrPeace = .negated) := by
  simp only [medalEligibilityModel, LegalModel.withExpected, FactStatus.and_eq_established_iff,
    and_negated_iff, and_self]

/-- 非外国人（已核定否定外国人身份）即使对世界和平有杰出贡献，亦不符合“友谊勋章”授予条件。 -/
theorem art3_friendship_excludes_non_foreigner (f : MedalEligibilityFacts)
    (h : f.isForeignNational = .negated) :
    medalEligibilityModel.expected .friendshipMedal f = .negated := by
  simp [medalEligibilityModel, LegalModel.withExpected, h, FactStatus.and]

/-! ## 第4条：国家荣誉称号的领域范围与具体名称确定权 -/

/-- 第4条第一款明列的九个领域（条文另以“等各领域各行业”保留开放性）。 -/
@[legal_model, legal_non_action] inductive HonoraryTitleField where
  | economy | society | nationalDefense | diplomacy
  | education | scienceTech | culture | health | sports
  deriving DecidableEq, Repr

@[legal_model] def honoraryTitleFields : LegalModel (List HonoraryTitleField) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_041", "2016-01-01"⟩ (.ordinary 4) "1"
    "国家设立国家荣誉称号，授予在经济、社会、国防、外交、教育、科技、文化、卫生、体育等各领域各行业作出重大贡献、享有崇高声誉的杰出人士。").literalModel
    "第一款明列经济、社会、国防、外交、教育、科技、文化、卫生、体育九类领域，并以“等各领域各行业”开放其余行业。"
    "明列九类不排除其他符合重大贡献与崇高声誉条件的领域或行业。"
    [.economy, .society, .nationalDefense, .diplomacy,
     .education, .scienceTech, .culture, .health, .sports]

@[legal_model] def honoraryTitleFieldsMap : EnumerationMapping honoraryTitleFields :=
  honoraryTitleFields.mapAtoms
    [("经济", .economy), ("社会", .society), ("国防", .nationalDefense),
     ("外交", .diplomacy), ("教育", .education), ("科技", .scienceTech),
     ("文化", .culture), ("卫生", .health), ("体育", .sports)]

/-- 第4条国家荣誉称号实体授予条件与具体名称确定核查输入。 -/
@[legal_model] structure HonoraryTitleFacts where
  inListedField : HonoraryTitleField → FactStatus
  inOtherFieldOrSector : FactStatus
  majorContribution : FactStatus
  highPrestige : FactStatus
  prefixedWithPeople : FactStatus
  usesOtherTitleName : FactStatus
  specificNameDeterminedByNpcsc : FactStatus

/-- 第4条第一款与第二款综合核查：依次输出（是否具备授予实体条件，具体名称确定是否合规）。 -/
@[legal_model] def honoraryTitleModel :
    LegalModel (HonoraryTitleFacts → FactStatus × FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_041", "2016-01-01"⟩ (.ordinary 4) "1"
    "国家设立国家荣誉称号，授予在经济、社会、国防、外交、教育、科技、文化、卫生、体育等各领域各行业作出重大贡献、享有崇高声誉的杰出人士。").literalModel
    "实体资格须在明列九领域或其他领域行业作出重大贡献且享有崇高声誉；名称可冠以“人民”或使用其他名称，但具体名称均须由全国人大常委会在决定授予时确定。"
    "将实体授予资格与名称合规性分列输出；是否享有崇高声誉须由外部核定。"
    (fun f =>
      let fieldOk := (anyOf honoraryTitleFields.expected f.inListedField).or f.inOtherFieldOrSector
      let eligible := fieldOk.and (f.majorContribution.and f.highPrestige)
      let nameOk := (f.prefixedWithPeople.or f.usesOtherTitleName).and f.specificNameDeterminedByNpcsc
      (eligible, nameOk))
    (methods := [.literal, .systematic])
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_02_041", "2016-01-01"⟩ (.ordinary 4) "2"
      "国家荣誉称号的名称冠以“人民”，也可以使用其他名称。国家荣誉称号的具体名称由全国人民代表大会常务委员会在决定授予时确定。")
      "第二款规定名称可冠以“人民”或使用其他名称，并由全国人大常委会在决定授予时确定具体名称。"])
    (externalFacts := ["所在领域行业、重大贡献、崇高声誉、是否冠以“人民”或采用其他名称，以及是否由全国人大常委会在决定授予时确定具体名称。"])

theorem art4_honorary_title_iff (f : HonoraryTitleFacts) :
    ((honoraryTitleModel.expected f).1 = .established ↔
      ((∃ d ∈ honoraryTitleFields.expected, f.inListedField d = .established) ∨
        f.inOtherFieldOrSector = .established) ∧
      f.majorContribution = .established ∧ f.highPrestige = .established) ∧
    ((honoraryTitleModel.expected f).1 = .negated ↔
      ((∀ d ∈ honoraryTitleFields.expected, f.inListedField d = .negated) ∧
        f.inOtherFieldOrSector = .negated) ∨
      f.majorContribution = .negated ∨ f.highPrestige = .negated) ∧
    ((honoraryTitleModel.expected f).2 = .established ↔
      (f.prefixedWithPeople = .established ∨ f.usesOtherTitleName = .established) ∧
      f.specificNameDeterminedByNpcsc = .established) ∧
    ((honoraryTitleModel.expected f).2 = .negated ↔
      (f.prefixedWithPeople = .negated ∧ f.usesOtherTitleName = .negated) ∨
      f.specificNameDeterminedByNpcsc = .negated) := by
  simp [honoraryTitleModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, and_negated_iff, or_established_iff,
    FactStatus.or_eq_negated_iff, anyOf_established_iff, anyOf_negated_iff]

/-- 即使名称冠以“人民”，若未经全国人大常委会在决定授予时确定具体名称，仍不满足第4条第二款。 -/
theorem art4_people_prefix_still_requires_npcsc_determination (f : HonoraryTitleFacts)
    (hPrefix : f.prefixedWithPeople = .established)
    (hNpcsc : f.specificNameDeterminedByNpcsc = .negated) :
    (honoraryTitleModel.expected f).2 = .negated := by
  simp [honoraryTitleModel, LawSource.SourceText.literalModel, LegalModel.literal,
    hPrefix, hNpcsc, FactStatus.or, FactStatus.and]

/-! ## 第5条：授予国家勋章和国家荣誉称号的议案提出权 -/

/-- 第5条明列的三类议案提出主体。 -/
@[legal_model, legal_non_action] inductive ProposalInitiator where
  | chairpersonsMeeting
  | stateCouncil
  | centralMilitaryCommission
  deriving DecidableEq, Repr

@[legal_model] def proposalInitiators : LegalModel (List ProposalInitiator) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_041", "2016-01-01"⟩ (.ordinary 5) "1"
    "全国人民代表大会常务委员会委员长会议根据各方面的建议，向全国人民代表大会常务委员会提出授予国家勋章、国家荣誉称号的议案。").literalModel
    "有权向全国人大常委会提出授予议案的主体限于全国人大常委会委员长会议、国务院和中央军事委员会。"
    "委员长会议依第一款“根据各方面的建议”提出；国务院与中央军委依第二款可以提出。"
    [.chairpersonsMeeting, .stateCouncil, .centralMilitaryCommission]
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_02_041", "2016-01-01"⟩ (.ordinary 5) "2"
      "国务院、中央军事委员会可以向全国人民代表大会常务委员会提出授予国家勋章、国家荣誉称号的议案。")
      "第二款赋予国务院、中央军事委员会向全国人大常委会提出授予议案的权限。"])

@[legal_model] def proposalInitiatorsMap : EnumerationMapping proposalInitiators :=
  proposalInitiators.mapAtoms
    [("全国人民代表大会常务委员会委员长会议", .chairpersonsMeeting),
     ("国务院", .stateCouncil),
     ("中央军事委员会", .centralMilitaryCommission)]

@[legal_model, legal_organization_use] def proposalInitiatorsRefs :
    OrganizationReferences proposalInitiatorsMap :=
  proposalInitiatorsMap.orgRefs fun
    | .chairpersonsMeeting => some (.organizationType chairMeetingType)
    | .stateCouncil => some (.organization stateCouncilOrgId)
    | .centralMilitaryCommission => some (.organization centralMilitaryCommissionOrgId)

/-- 第5条议案提出程序核查输入。 -/
@[legal_model] structure ProposalFacts where
  proposerSubmitted : ProposalInitiator → FactStatus
  /-- 仅约束委员长会议路径：是否“根据各方面的建议”。 -/
  basedOnRecommendations : FactStatus
  /-- 议案提交对象是否为全国人民代表大会常务委员会。 -/
  submittedToNpcsc : FactStatus

/-- 第5条：判断授予国家勋章或国家荣誉称号的议案是否依法提出。 -/
@[legal_model] def proposalModel : LegalModel (ProposalFacts → FactStatus) :=
  proposalInitiators.withExpected
    (fun p =>
      let viaChair := (p.proposerSubmitted .chairpersonsMeeting).and p.basedOnRecommendations
      let viaCouncilOrCmc :=
        (p.proposerSubmitted .stateCouncil).or (p.proposerSubmitted .centralMilitaryCommission)
      (viaChair.or viaCouncilOrCmc).and p.submittedToNpcsc)
    (conclusion := "委员长会议根据各方面建议提出议案，或国务院、中央军事委员会直接提出议案，且均向全国人大常委会提交时，方符合第5条议案提出程序。")
    (scopeNote := "仅核对议案提出主体、建议基础及提交对象，不判断全国人大常委会是否审议通过。")

theorem art5_proposal_iff (p : ProposalFacts) :
    (proposalModel.expected p = .established ↔
      ((p.proposerSubmitted .chairpersonsMeeting = .established ∧
        p.basedOnRecommendations = .established) ∨
       p.proposerSubmitted .stateCouncil = .established ∨
       p.proposerSubmitted .centralMilitaryCommission = .established) ∧
      p.submittedToNpcsc = .established) ∧
    (proposalModel.expected p = .negated ↔
      ((p.proposerSubmitted .chairpersonsMeeting = .negated ∨
        p.basedOnRecommendations = .negated) ∧
       p.proposerSubmitted .stateCouncil = .negated ∧
       p.proposerSubmitted .centralMilitaryCommission = .negated) ∨
      p.submittedToNpcsc = .negated) := by
  simp [proposalModel, LegalModel.withExpected, FactStatus.and_eq_established_iff,
    and_negated_iff, or_established_iff, FactStatus.or_eq_negated_iff]

/-! ## 第6条：全国人大常委会决定授予权 -/

@[legal_model] def decisionAuthority : LegalModel (List OrgId) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_041", "2016-01-01"⟩ (.ordinary 6) "1" "全国人民代表大会常务委员会决定授予国家勋章和国家荣誉称号。").literalModel
    "常规授予路径下，决定授予国家勋章和国家荣誉称号的机关为全国人民代表大会常务委员会。"
    "不涵盖第8条国家主席在国事活动中直接授予“友谊勋章”的特别通道。"
    [npcscOrgId]

@[legal_model] def decisionAuthorityMap : EnumerationMapping decisionAuthority :=
  decisionAuthority.mapSingle "全国人民代表大会常务委员会"

@[legal_model, legal_organization_use] def decisionAuthorityRefs :
    OrganizationReferences decisionAuthorityMap :=
  decisionAuthorityMap.uniformOrgId npcscOrgId

/-- 第6条常规决定授予核查输入。 -/
@[legal_model] structure RegularDecisionFacts where
  decidingOrgan : OrgId
  validProposal : FactStatus
  substantiveEligible : FactStatus
  decisionAdopted : FactStatus

/-- 第6条：判断常规授予决定是否由全国人大常委会依法作出。 -/
@[legal_model] def npcscDecisionModel : LegalModel (RegularDecisionFacts → FactStatus) :=
  decisionAuthority.withExpected
    (fun d =>
      let organOk := FactStatus.ofBool (decisionAuthority.expected.contains d.decidingOrgan)
      FactStatus.all [organOk, d.validProposal, d.substantiveEligible, d.decisionAdopted])
    (conclusion := "常规授予决定须由全国人民代表大会常务委员会在合法议案与实体条件基础上作出。")
    (scopeNote := "非全国人大常委会机关作出常规授予决定直接否定；具体表决法定人数依全国人大常委会组织法与议事规则另核。")

theorem art6_decision_iff (d : RegularDecisionFacts) :
    (npcscDecisionModel.expected d = .established ↔
      d.decidingOrgan = npcscOrgId ∧
      d.validProposal = .established ∧
      d.substantiveEligible = .established ∧
      d.decisionAdopted = .established) ∧
    (npcscDecisionModel.expected d = .negated ↔
      d.decidingOrgan ≠ npcscOrgId ∨
      d.validProposal = .negated ∨
      d.substantiveEligible = .negated ∨
      d.decisionAdopted = .negated) := by
  constructor
  · simp only [npcscDecisionModel, LegalModel.withExpected, decisionAuthority,
      LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    cases h : decide (d.decidingOrgan = npcscOrgId) <;>
      simp_all [FactStatus.ofBool]
  · simp only [npcscDecisionModel, LegalModel.withExpected, decisionAuthority,
      LawSource.SourceText.literalModel, LegalModel.literal,
      all_cons_negated, all_nil_negated, or_false]
    cases h : decide (d.decidingOrgan = npcscOrgId) <;>
      simp_all [FactStatus.ofBool]

/-! ## 第7条：国家主席根据常委会决定颁授与签发证书 -/

/-- 第7条规定的国家主席颁授行为两项要素。 -/
@[legal_model, legal_action] inductive ConferralElement where
  | conferMedalOrBadge
  | signAndIssueCertificate
  deriving DecidableEq, Repr

@[legal_model] def conferralElements : LegalModel (List ConferralElement) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_041", "2016-01-01"⟩ (.ordinary 7) "1"
    "中华人民共和国主席根据全国人民代表大会常务委员会的决定，向国家勋章和国家荣誉称号获得者授予国家勋章、国家荣誉称号奖章，签发证书。").literalModel
    "常规颁授包含授予国家勋章/国家荣誉称号奖章以及签发证书两项行为。"
    "须以全国人大常委会决定为前提，由中华人民共和国主席实施。"
    [.conferMedalOrBadge, .signAndIssueCertificate]

@[legal_model] def conferralElementsMap : EnumerationMapping conferralElements :=
  conferralElements.mapAtoms
    [("授予国家勋章、国家荣誉称号奖章", .conferMedalOrBadge),
     ("签发证书", .signAndIssueCertificate)]

@[legal_model] def conferralElementActionAdapter :
    LegalModel (ConferralElement → List Shared.ActionVocabulary.Action) :=
  conferralElements.withExpected
    (fun
      | .conferMedalOrBadge => [.award]
      | .signAndIssueCertificate => [.sign, .issue])
    (conclusion := "授予勋章/奖章对应颁授，签发证书对应签署与颁发。")
    (scopeNote := "仅记录抽象动作词义成分，不替代法定前提条件。")

@[legal_model] def conferralActor : LegalModel (List OrgId) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_041", "2016-01-01"⟩ (.ordinary 7) "1" "中华人民共和国主席").literalModel
    "颁授国家勋章、国家荣誉称号奖章并签发证书的宪法职位机关为中华人民共和国主席。"
    "限第7条与第8条的颁授主体身份。"
    [presidencyOrgId]

@[legal_model] def conferralActorMap : EnumerationMapping conferralActor :=
  conferralActor.mapSingle "中华人民共和国主席"

@[legal_model, legal_organization_use] def conferralActorRefs :
    OrganizationReferences conferralActorMap :=
  conferralActorMap.uniformOrgId presidencyOrgId

/-- 第7条常规颁授核查输入。 -/
@[legal_model] structure RegularConferralFacts where
  actor : OrgId
  basedOnNpcscDecision : FactStatus
  conferredMedalOrBadge : FactStatus
  signedAndIssuedCertificate : FactStatus

/-- 第7条：判断常规路径下国家主席颁授是否完备合规。 -/
@[legal_model] def regularConferralModel : LegalModel (RegularConferralFacts → FactStatus) :=
  conferralElements.withExpected
    (fun r =>
      let actorOk := FactStatus.ofBool (conferralActor.expected.contains r.actor)
      FactStatus.all
        [actorOk, r.basedOnNpcscDecision, r.conferredMedalOrBadge, r.signedAndIssuedCertificate])
    (conclusion := "常规颁授须由中华人民共和国主席根据全国人大常委会决定实施，并同时完成授予勋章/奖章与签发证书。")
    (scopeNote := "仅判断常规颁授完备性；不替代第8条国事活动直接授予“友谊勋章”的特别程序。")

theorem art7_regular_conferral_iff (r : RegularConferralFacts) :
    (regularConferralModel.expected r = .established ↔
      r.actor = presidencyOrgId ∧
      r.basedOnNpcscDecision = .established ∧
      r.conferredMedalOrBadge = .established ∧
      r.signedAndIssuedCertificate = .established) ∧
    (regularConferralModel.expected r = .negated ↔
      r.actor ≠ presidencyOrgId ∨
      r.basedOnNpcscDecision = .negated ∨
      r.conferredMedalOrBadge = .negated ∨
      r.signedAndIssuedCertificate = .negated) := by
  constructor
  · simp only [regularConferralModel, LegalModel.withExpected, conferralActor,
      LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    cases h : decide (r.actor = presidencyOrgId) <;>
      simp_all [FactStatus.ofBool]
  · simp only [regularConferralModel, LegalModel.withExpected, conferralActor,
      LawSource.SourceText.literalModel, LegalModel.literal,
      all_cons_negated, all_nil_negated, or_false]
    cases h : decide (r.actor = presidencyOrgId) <;>
      simp_all [FactStatus.ofBool]

/-! ## 第8条：国家主席进行国事活动直接授予“友谊勋章” -/

/-- 第8条明列可直接授予“友谊勋章”的对象类别（另以“等人士”保留开放性）。 -/
@[legal_model, legal_non_action] inductive DirectFriendshipRecipientKind where
  | foreignDignitary
  | internationalFriend
  deriving DecidableEq, Repr

@[legal_model] def directFriendshipRecipients : LegalModel (List DirectFriendshipRecipientKind) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_041", "2016-01-01"⟩ (.ordinary 8) "1"
    "中华人民共和国主席进行国事活动，可以直接授予外国政要、国际友人等人士“友谊勋章”。").literalModel
    "直接授予对象明列外国政要、国际友人，并以“等人士”保留其他符合条件的外国人士。"
    "须结合第3条第二款“友谊勋章”授予外国人的规定理解。"
    [.foreignDignitary, .internationalFriend]

@[legal_model] def directFriendshipRecipientsMap :
    EnumerationMapping directFriendshipRecipients :=
  directFriendshipRecipients.mapAtoms
    [("外国政要", .foreignDignitary), ("国际友人", .internationalFriend)]

/-- 本法全部三类可授予荣誉的统一标识（用于对照第7条常规路径与第8条直接授予路径的范围边界）。 -/
@[legal_model, legal_non_action] inductive AwardItemKind where
  | republicMedal
  | friendshipMedal
  | nationalHonoraryTitle
  deriving DecidableEq, Repr

@[legal_model] def awardItemKinds : LegalModel (List AwardItemKind) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_041", "2016-01-01"⟩ (.ordinary 8) "1"
    "中华人民共和国主席进行国事活动，可以直接授予外国政要、国际友人等人士“友谊勋章”。").literalModel
    "国家最高荣誉体系包含“共和国勋章”、“友谊勋章”和国家荣誉称号三类具体授予项目，其中仅“友谊勋章”落入第8条直接授予范围。"
    "用于跨第3、4、7、8条核查直接授予特别通道的适用边界。"
    [.republicMedal, .friendshipMedal, .nationalHonoraryTitle]
    (methods := [.literal, .systematic])
    (supporting :=
      [nationalMedals.asRelatedSupport "第3条设立“共和国勋章”和“友谊勋章”。",
       honoraryTitleFields.asRelatedSupport "第4条设立国家荣誉称号。"])

@[legal_model] def awardItemKindsMap : EnumerationMapping awardItemKinds :=
  awardItemKinds.mapAtoms
    [("共和国勋章", .republicMedal),
     ("友谊勋章", .friendshipMedal),
     ("国家荣誉称号", .nationalHonoraryTitle)]

/-- 第8条国事活动直接授予核查输入。 -/
@[legal_model] structure DirectConferralFacts where
  actor : OrgId
  duringStateAffairs : FactStatus
  awardKind : AwardItemKind
  isForeignNational : FactStatus
  recipientKind : DirectFriendshipRecipientKind → FactStatus
  otherQualifiedRecipient : FactStatus

/-- 第8条：判断国家主席在国事活动中是否可直接授予（无需全国人大常委会预先决定）。 -/
@[legal_model] def directConferralModel : LegalModel (DirectConferralFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_041", "2016-01-01"⟩ (.ordinary 8) "1"
    "中华人民共和国主席进行国事活动，可以直接授予外国政要、国际友人等人士“友谊勋章”。").literalModel
    "中华人民共和国主席进行国事活动时，可直接向外国政要、国际友人等外国人士授予“友谊勋章”，无需先经全国人大常委会决定；但该直接通道不适用于“共和国勋章”或国家荣誉称号，亦不适用于非国事活动。"
    "仅核对第8条直接授予通道的适用条件；常规授予仍可依第5至7条经全国人大常委会决定。"
    (fun c =>
      let actorOk := FactStatus.ofBool (conferralActor.expected.contains c.actor)
      let kindOk := FactStatus.ofBool (c.awardKind == .friendshipMedal)
      let targetOk :=
        (anyOf directFriendshipRecipients.expected c.recipientKind).or c.otherQualifiedRecipient
      FactStatus.all [actorOk, c.duringStateAffairs, kindOk, c.isForeignNational, targetOk])
    (methods := [.literal, .systematic])
    (supporting :=
      [nationalMedals.asRelatedSupport "第3条第二款限定“友谊勋章”授予外国人。",
       conferralElements.asRelatedSupport "第7条常规颁授须根据全国人大常委会决定。"])
    (externalFacts := ["行为主体、是否处于国事活动、拟授予荣誉种类、受奖人外国人身份及是否属外国政要/国际友人等人士。"])

theorem art8_direct_conferral_iff (c : DirectConferralFacts) :
    (directConferralModel.expected c = .established ↔
      c.actor = presidencyOrgId ∧
      c.duringStateAffairs = .established ∧
      c.awardKind = .friendshipMedal ∧
      c.isForeignNational = .established ∧
      (c.recipientKind .foreignDignitary = .established ∨
       c.recipientKind .internationalFriend = .established ∨
       c.otherQualifiedRecipient = .established)) ∧
    (directConferralModel.expected c = .negated ↔
      c.actor ≠ presidencyOrgId ∨
      c.duringStateAffairs = .negated ∨
      c.awardKind ≠ .friendshipMedal ∨
      c.isForeignNational = .negated ∨
      (c.recipientKind .foreignDignitary = .negated ∧
       c.recipientKind .internationalFriend = .negated ∧
       c.otherQualifiedRecipient = .negated)) := by
  constructor
  · simp only [directConferralModel, LawSource.SourceText.literalModel, LegalModel.literal,
      conferralActor, directFriendshipRecipients, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      or_established_iff, anyOf_established_iff]
    cases ha : decide (c.actor = presidencyOrgId) <;>
      cases hk : c.awardKind <;>
      simp_all [FactStatus.ofBool, or_assoc] <;>
      (intro _ h; cases h)
  · simp only [directConferralModel, LawSource.SourceText.literalModel, LegalModel.literal,
      conferralActor, directFriendshipRecipients, all_cons_negated, all_nil_negated, or_false,
      FactStatus.or_eq_negated_iff, anyOf_negated_iff]
    cases ha : decide (c.actor = presidencyOrgId) <;>
      cases hk : c.awardKind <;>
      simp_all [FactStatus.ofBool, and_assoc] <;>
      exact Or.inr (Or.inl rfl)

/-- 跨条对照定理（第7条 vs 第8条）：对任意颁授动作状态 `cm sc` 与任意对象/国事状态，
直接授予“共和国勋章”或国家荣誉称号仍为第8条所排除；且缺少常委会决定时常规第7条亦恒否定。 -/
theorem art7_vs_art8_direct_channel_restricted_to_friendship
    (duringState isForeign otherRecip cm sc : FactStatus)
    (rk : DirectFriendshipRecipientKind → FactStatus)
    (kind : AwardItemKind) (hNotFriendship : kind ≠ .friendshipMedal) :
    directConferralModel.expected
      ⟨presidencyOrgId, duringState, kind, isForeign, rk, otherRecip⟩ = .negated ∧
    regularConferralModel.expected
      ⟨presidencyOrgId, .negated, cm, sc⟩ = .negated := by
  constructor
  · exact (art8_direct_conferral_iff _).2.mpr (Or.inr (Or.inr (Or.inl hNotFriendship)))
  · exact (art7_regular_conferral_iff _).2.mpr (Or.inr (Or.inl rfl))

/-! ## 第9条：颁授仪式时间安排 -/

/-- 第9条明列的常规颁授仪式时间节点。 -/
@[legal_model, legal_non_action] inductive CeremonyScheduleOccasion where
  | nationalDay
  | otherMajorFestivalOrMemorialDay
  deriving DecidableEq, Repr

@[legal_model] def ceremonyScheduleOccasions : LegalModel (List CeremonyScheduleOccasion) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_041", "2016-01-01"⟩ (.ordinary 9) "1"
    "国家在国庆日或者其他重大节日、纪念日，举行颁授国家勋章、国家荣誉称号的仪式；必要时，也可以在其他时间举行颁授国家勋章、国家荣誉称号的仪式。").literalModel
    "常规颁授仪式在国庆日或者其他重大节日、纪念日举行。"
    "另设“必要时”可在其他时间举行的弹性例外。"
    [.nationalDay, .otherMajorFestivalOrMemorialDay]

@[legal_model] def ceremonyScheduleOccasionsMap :
    EnumerationMapping ceremonyScheduleOccasions :=
  ceremonyScheduleOccasions.mapAtoms
    [("国庆日", .nationalDay), ("其他重大节日、纪念日", .otherMajorFestivalOrMemorialDay)]

/-- 第9条颁授仪式时间安排核查输入。 -/
@[legal_model] structure CeremonyTimingFacts where
  standardOccasion : CeremonyScheduleOccasion → FactStatus
  isNecessaryForOtherTime : FactStatus

/-- 第9条：判断在给定时间举行颁授仪式是否符合常规节点或必要时例外。 -/
@[legal_model] def ceremonyTimingModel : LegalModel (CeremonyTimingFacts → FactStatus) :=
  ceremonyScheduleOccasions.withExpected
    (fun t =>
      (anyOf ceremonyScheduleOccasions.expected t.standardOccasion).or t.isNecessaryForOtherTime)
    (conclusion := "国庆日、其他重大节日或纪念日，或具备“必要时”情形的其他时间，均可举行颁授仪式。")
    (scopeNote := "仅判断时间节点是否落入第9条许可范围；“必要时”的实质裁量由外部核定。")

theorem art9_ceremony_timing_iff (t : CeremonyTimingFacts) :
    (ceremonyTimingModel.expected t = .established ↔
      t.standardOccasion .nationalDay = .established ∨
      t.standardOccasion .otherMajorFestivalOrMemorialDay = .established ∨
      t.isNecessaryForOtherTime = .established) ∧
    (ceremonyTimingModel.expected t = .negated ↔
      t.standardOccasion .nationalDay = .negated ∧
      t.standardOccasion .otherMajorFestivalOrMemorialDay = .negated ∧
      t.isNecessaryForOtherTime = .negated) := by
  constructor
  · simp [ceremonyTimingModel, LegalModel.withExpected, ceremonyScheduleOccasions,
      LawSource.SourceText.literalModel, LegalModel.literal,
      or_established_iff, anyOf_established_iff, or_assoc]
  · simp [ceremonyTimingModel, LegalModel.withExpected, ceremonyScheduleOccasions,
      LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.or_eq_negated_iff, anyOf_negated_iff, and_assoc]

/-! ## 第10条：国家功勋簿记载 -/

/-- 第10条规定国家功勋簿应当记载的两项核心内容。 -/
@[legal_model, legal_non_action] inductive MeritRegisterItem where
  | awardRecipient
  | recipientMerits
  deriving DecidableEq, Repr

@[legal_model] def meritRegisterItems : LegalModel (List MeritRegisterItem) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_041", "2016-01-01"⟩ (.ordinary 10) "1" "国家设立国家功勋簿，记载国家勋章和国家荣誉称号获得者及其功绩。").literalModel
    "国家功勋簿须记载国家勋章和国家荣誉称号获得者以及其功绩两项内容。"
    "仅核对记载项完整性，不规定功勋簿载体格式或公开程度。"
    [.awardRecipient, .recipientMerits]

@[legal_model] def meritRegisterItemsMap : EnumerationMapping meritRegisterItems :=
  meritRegisterItems.mapAtoms
    [("国家勋章和国家荣誉称号获得者", .awardRecipient), ("功绩", .recipientMerits)]

/-- 第10条国家功勋簿记载完整性核查输入。 -/
@[legal_model] structure MeritRegisterFacts where
  isValidRecipient : FactStatus
  recorded : MeritRegisterItem → FactStatus

/-- 第10条：对有效获得者，须同时记载获得者身份及其功绩方为记载完备。 -/
@[legal_model] def meritRegisterModel : LegalModel (MeritRegisterFacts → FactStatus) :=
  meritRegisterItems.withExpected
    (fun m =>
      FactStatus.all
        [m.isValidRecipient, m.recorded .awardRecipient, m.recorded .recipientMerits])
    (conclusion := "有效获得者在国家功勋簿中的记载须同时包含获得者及其功绩，缺一即不完备。")
    (scopeNote := "不处理被依法撤销后的功勋簿注记变更程序。")

theorem art10_merit_register_iff (m : MeritRegisterFacts) :
    (meritRegisterModel.expected m = .established ↔
      m.isValidRecipient = .established ∧
      m.recorded .awardRecipient = .established ∧
      m.recorded .recipientMerits = .established) ∧
    (meritRegisterModel.expected m = .negated ↔
      m.isValidRecipient = .negated ∨
      m.recorded .awardRecipient = .negated ∨
      m.recorded .recipientMerits = .negated) := by
  constructor
  · simp only [meritRegisterModel, LegalModel.withExpected, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [meritRegisterModel, LegalModel.withExpected, all_cons_negated, all_nil_negated, or_false]

/-! ## 合成边界回归示例 -/

example :
    medalEligibilityModel.expected .friendshipMedal
      ⟨.negated, .negated, .established, .established⟩ = .established ∧
    medalEligibilityModel.expected .friendshipMedal
      ⟨.established, .established, .negated, .established⟩ = .negated ∧
    medalEligibilityModel.expected .friendshipMedal
      ⟨.negated, .negated, .undetermined, .established⟩ = .undetermined := by decide

example :
    proposalModel.expected
      ⟨fun | .chairpersonsMeeting => .established | _ => .negated, .negated, .established⟩ = .negated ∧
    proposalModel.expected
      ⟨fun | .stateCouncil => .established | _ => .negated, .negated, .established⟩ = .established ∧
    proposalModel.expected
      ⟨fun | .chairpersonsMeeting => .established | _ => .negated, .undetermined, .established⟩ = .undetermined := by
  decide

example :
    directConferralModel.expected
      ⟨presidencyOrgId, .established, .friendshipMedal, .established,
        fun | .foreignDignitary => .established | _ => .negated, .negated⟩ = .established ∧
    directConferralModel.expected
      ⟨presidencyOrgId, .negated, .friendshipMedal, .established,
        fun | .foreignDignitary => .established | _ => .negated, .negated⟩ = .negated := by
  decide

end CnLaw.Semantics.Constitutional.StateHonors.EstablishmentAndConferral
