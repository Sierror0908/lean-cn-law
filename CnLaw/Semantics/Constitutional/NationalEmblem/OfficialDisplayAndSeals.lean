import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Establishment

/-!
# 《中华人民共和国国徽法》国徽组成、机构与场所悬挂、印章、网站及文书使用（第1至8条）

2020 年 10 月 17 日第十三届全国人民代表大会常务委员会第二十二次会议第二次修正，修正决定自
2021 年 1 月 1 日起施行（全国目录 `cn_02_021`，官方文本锚点
`lexifina/china-law@8cfb75cfc5/法律/国徽法`）。

## 已建模条款与阅读导航
1. **第1条（立法目的与宪法依据）**：`purposeModel` 核对宪法依据与五项立法目的。
2. **第2条（国徽构成要素与 1950 年法定制作依据）**：`designComplianceModel` 核对五星、天安门、谷穗、齿轮四要素及 1950 年图案与制作说明两项依据。
3. **第3条（象征标志与尊重爱护义务）**：`respectDutyModel` 核对一切组织和公民尊重并爱护国徽的义务。
4. **第4条（九类机构应当悬挂国徽及正门上方正中位置要求）**：`art4OrganDisplayModel` 覆盖全部九项机构及正门上方正中悬挂位置要件。
5. **第5条（五类场所应当悬挂国徽）**：`art5VenueDisplayModel` 区分天安门城楼/人民大会堂、县级以上人大及常委会会议厅、乡镇人大会场、审判庭、宪法宣誓场所及出入境口岸适当场所。
6. **第6条（四类机构印章应当刻有国徽图案）**：`art6SealDutyModel` 精确区分中央核心机关、中央办事/指定机构、县级以上地方国家机关及专门法检、驻外外交代表机构，并将乡级人民政府排除出县级以上强制印章范围。
7. **第7条（网站首页显著位置使用国徽图案及标准版本发布渠道）**：`art7WebsiteDisplayModel` 直接转致第6条机构范围，并证出乡级人民政府在第4条悬挂义务与第6、7条印章/网站义务之间的跨条分化。
8. **第8条（四类文书、公报及法规正式版本应当印有国徽图案）**：`art8DocumentPrintModel` 突出第（二）项“以职务名义对外使用”的限定边界。

## 共用计算口径与模型边界
- 全部事实采用三态 `CnLaw.Organization.FactStatus`，未查明事实保持 `.undetermined`。
- 第 14、16 条已由 `CnLaw.Semantics.Constitutional.NationalEmblem.Display` 建模，第 9–13、15、17–19 条见同目录 `PermittedUseProhibitionsAndLiability`。
-/

namespace CnLaw.Semantics.Constitutional.NationalEmblem.OfficialDisplayAndSeals

open CnLaw CnLaw.Organization CnLaw.LegalModel
open CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.LocalOrgans (localGovernmentType localStandingCommitteeType Level)

@[legal_auxiliary "三态列表析取聚合助手，空列表无肯定证据"]
private def anyOf {α : Type} (xs : List α) (f : α → FactStatus) : FactStatus :=
  xs.foldr (fun x acc => (f x).or acc) .negated

@[legal_auxiliary "三态析取肯定充要引理"]
private theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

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

/-- 第1条规定的立法目的与宪法依据要件。 -/
@[legal_model] structure EmblemPurposeFacts where
  constitutionalBasis : FactStatus
  upholdEmblemDignity : FactStatus
  properUseOfEmblem : FactStatus
  enhanceNationalAwareness : FactStatus
  promotePatriotism : FactStatus
  practiceCoreSocialistValues : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def purposeModel : LegalModel (EmblemPurposeFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_021", "2021-01-01"⟩ (.ordinary 1) "1"
    "为了维护国徽的尊严，正确使用国徽，增强公民的国家观念，弘扬爱国主义精神，培育和践行社会主义核心价值观，根据宪法，制定本法。").literalModel
    "本法以宪法为制定依据，兼具维护国徽尊严、规范正确使用、增强国家观念、弘扬爱国主义及培育践行社会主义核心价值观五项目标。"
    "仅刻画第1条立法目的与宪法依据框架，不替代具体行为规范。"
    (fun f => FactStatus.all
      [f.constitutionalBasis, f.upholdEmblemDignity, f.properUseOfEmblem,
       f.enhanceNationalAwareness, f.promotePatriotism, f.practiceCoreSocialistValues])

theorem art1_purpose_iff (f : EmblemPurposeFacts) :
    (purposeModel.expected f = .established ↔
      f.constitutionalBasis = .established ∧
      f.upholdEmblemDignity = .established ∧
      f.properUseOfEmblem = .established ∧
      f.enhanceNationalAwareness = .established ∧
      f.promotePatriotism = .established ∧
      f.practiceCoreSocialistValues = .established) ∧
    (purposeModel.expected f = .negated ↔
      f.constitutionalBasis = .negated ∨
      f.upholdEmblemDignity = .negated ∨
      f.properUseOfEmblem = .negated ∨
      f.enhanceNationalAwareness = .negated ∨
      f.promotePatriotism = .negated ∨
      f.practiceCoreSocialistValues = .negated) := by
  constructor
  · simp only [purposeModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
  · simp only [purposeModel, LawSource.SourceText.literalModel, LegalModel.literal,
      all_cons_negated, all_nil_negated, or_false]

/-! ## 第2条：国徽构成要素与 1950 年法定制作依据 -/

/-- 第2条第一款明列的国徽四个组成要素。 -/
@[legal_model, legal_non_action] inductive EmblemElement where
  | fiveStars
  | tiananmen
  | grainEars
  | gear
  deriving DecidableEq, Repr

@[legal_model] def emblemElements : LegalModel (List EmblemElement) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_021", "2021-01-01"⟩ (.ordinary 2) "1" "中华人民共和国国徽，中间是五星照耀下的天安门，周围是谷穗和齿轮。").literalModel
    "中华人民共和国国徽由五星、天安门、谷穗和齿轮四项法定图案要素构成。"
    "限第2条第一款法定构成要素，颜色涂色与比例见本法附件1950年制作说明。"
    [.fiveStars, .tiananmen, .grainEars, .gear]

@[legal_model] def emblemElementsMap : EnumerationMapping emblemElements :=
  emblemElements.mapAtoms
    [("五星", .fiveStars), ("天安门", .tiananmen), ("谷穗", .grainEars), ("齿轮", .gear)]

/-- 第2条第二款明列的两项 1950 年官方制作依据。 -/
@[legal_model, legal_non_action] inductive EmblemMakingBasis where
  | pattern1950
  | makingInstructions1950
  deriving DecidableEq, Repr

@[legal_model] def emblemMakingBases : LegalModel (List EmblemMakingBasis) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_021", "2021-01-01"⟩ (.ordinary 2) "2"
    "中华人民共和国国徽按照1950年中央人民政府委员会通过的《中华人民共和国国徽图案》和中央人民政府委员会办公厅公布的《中华人民共和国国徽图案制作说明》制作。").literalModel
    "制作国徽须同时遵循 1950 年《中华人民共和国国徽图案》及《中华人民共和国国徽图案制作说明》。"
    "仅核对制作所依官方规范标准，悬挂用国徽的企业指定与直径通用尺度另见第16条。"
    [.pattern1950, .makingInstructions1950]

@[legal_model] def emblemMakingBasesMap : EnumerationMapping emblemMakingBases :=
  emblemMakingBases.mapAtoms
    [("《中华人民共和国国徽图案》", .pattern1950),
     ("《中华人民共和国国徽图案制作说明》", .makingInstructions1950)]

/-- 第2条国徽构成与制作合规核查输入。 -/
@[legal_model] structure EmblemDesignFacts where
  elementPresent : EmblemElement → FactStatus
  followsBasis : EmblemMakingBasis → FactStatus

@[legal_model] def designComplianceModel : LegalModel (EmblemDesignFacts → FactStatus) :=
  emblemMakingBases.withExpected
    (fun f =>
      FactStatus.all
        [f.elementPresent .fiveStars, f.elementPresent .tiananmen,
         f.elementPresent .grainEars, f.elementPresent .gear,
         f.followsBasis .pattern1950, f.followsBasis .makingInstructions1950])
    (conclusion := "国徽制作须同时具备五星、天安门、谷穗、齿轮四项图案要素，并同时符合 1950 年图案与制作说明。")
    (scopeNote := "仅核对第2条制作组成与依据要件，实测几何公差由外部专业鉴定核定。")

theorem art2_design_compliance_iff (f : EmblemDesignFacts) :
    (designComplianceModel.expected f = .established ↔
      f.elementPresent .fiveStars = .established ∧
      f.elementPresent .tiananmen = .established ∧
      f.elementPresent .grainEars = .established ∧
      f.elementPresent .gear = .established ∧
      f.followsBasis .pattern1950 = .established ∧
      f.followsBasis .makingInstructions1950 = .established) ∧
    (designComplianceModel.expected f = .negated ↔
      f.elementPresent .fiveStars = .negated ∨
      f.elementPresent .tiananmen = .negated ∨
      f.elementPresent .grainEars = .negated ∨
      f.elementPresent .gear = .negated ∨
      f.followsBasis .pattern1950 = .negated ∨
      f.followsBasis .makingInstructions1950 = .negated) := by
  constructor
  · simp only [designComplianceModel, LegalModel.withExpected, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [designComplianceModel, LegalModel.withExpected, all_cons_negated, all_nil_negated, or_false]

/-! ## 第3条：国徽的象征地位与一切组织和公民的尊重爱护义务 -/

/-- 第3条第二款规定的两类义务主体。 -/
@[legal_model, legal_non_action] inductive EmblemObligorKind where
  | organization
  | citizen
  deriving DecidableEq, Repr

@[legal_model] def emblemObligors : LegalModel (List EmblemObligorKind) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_021", "2021-01-01"⟩ (.ordinary 3) "2" "一切组织和公民，都应当尊重和爱护国徽。").literalModel
    "一切组织和公民均负有尊重和爱护国徽的法定义务。"
    "无主体豁免；具体禁止用途与侮辱责任分别见第13、14、18条。"
    [.organization, .citizen]
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_02_021", "2021-01-01"⟩ (.ordinary 3) "1" "中华人民共和国国徽是中华人民共和国的象征和标志。")
      "第一款确立国徽为中华人民共和国的象征和标志。"])

@[legal_model] def emblemObligorsMap : EnumerationMapping emblemObligors :=
  emblemObligors.mapAtoms [("一切组织", .organization), ("公民", .citizen)]

/-- 第3条第二款明列的尊重与爱护两项义务。 -/
@[legal_model, legal_action] inductive EmblemRespectAction where
  | respect
  | cherish
  deriving DecidableEq, Repr

@[legal_model] def emblemRespectActions : LegalModel (List EmblemRespectAction) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_021", "2021-01-01"⟩ (.ordinary 3) "2" "一切组织和公民，都应当尊重和爱护国徽。").literalModel
    "尊重与爱护为并列义务。"
    "仅核对第3条一般性尊重爱护义务。"
    [.respect, .cherish]

@[legal_model] def emblemRespectActionsMap : EnumerationMapping emblemRespectActions :=
  emblemRespectActions.mapAtoms [("尊重", .respect), ("爱护", .cherish)]

@[legal_model] def emblemRespectActionAdapter :
    LegalModel (EmblemRespectAction → List Shared.ActionVocabulary.Action) :=
  emblemRespectActions.withExpected
    (fun
      | .respect => [.comply]
      | .cherish => [.protect])
    (conclusion := "尊重对应遵守尊严准则，爱护对应保护国徽完好与尊严。")
    (scopeNote := "仅记录抽象动作词义成分，不设定具体罚则。")

@[legal_model] structure EmblemRespectFacts where
  subjectIsObligor : EmblemObligorKind → FactStatus
  respectsEmblem : FactStatus
  cherishesEmblem : FactStatus

@[legal_model] def respectDutyModel : LegalModel (EmblemRespectFacts → FactStatus) :=
  emblemObligors.withExpected
    (fun f =>
      FactStatus.all
        [anyOf emblemObligors.expected f.subjectIsObligor, f.respectsEmblem, f.cherishesEmblem])
    (conclusion := "任何组织或公民须同时尊重并爱护国徽，缺一即未完整履行第3条第二款义务。")
    (scopeNote := "仅判断正面尊重爱护义务的履行，不直接推定第18条故意侮辱责任。")

theorem art3_respect_duty_iff (f : EmblemRespectFacts) :
    (respectDutyModel.expected f = .established ↔
      (f.subjectIsObligor .organization = .established ∨
        f.subjectIsObligor .citizen = .established) ∧
      f.respectsEmblem = .established ∧
      f.cherishesEmblem = .established) ∧
    (respectDutyModel.expected f = .negated ↔
      (f.subjectIsObligor .organization = .negated ∧
        f.subjectIsObligor .citizen = .negated) ∨
      f.respectsEmblem = .negated ∨
      f.cherishesEmblem = .negated) := by
  constructor
  · simp [respectDutyModel, LegalModel.withExpected, emblemObligors,
      LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.all_eq_established_iff, anyOf_established_iff]
  · simp [respectDutyModel, LegalModel.withExpected, emblemObligors,
      LawSource.SourceText.literalModel, LegalModel.literal,
      all_cons_negated, all_nil_negated, or_false, anyOf_negated_iff]

/-! ## 第4条：应当悬挂国徽的九类机构与正门上方正中位置要求 -/

/-- 第4条第一款明列应当悬挂国徽的九类机构。 -/
@[legal_model, legal_non_action] inductive Art4OrganKind where
  | standingCommitteeAllLevels
  | governmentAllLevels
  | centralMilitaryCommission
  | supervisionCommissionAllLevels
  | courtAllLevelsAndSpecial
  | procuratorateAllLevelsAndSpecial
  | foreignMinistry
  | diplomaticMissionsAbroad
  | centralGovHkmacaoOffices
  deriving DecidableEq, Repr

@[legal_model] def art4Organs : LegalModel (List Art4OrganKind) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_021", "2021-01-01"⟩ (.ordinary 4) "1"
    "下列机构应当悬挂国徽：\n（一）各级人民代表大会常务委员会；\n（二）各级人民政府；\n（三）中央军事委员会；\n（四）各级监察委员会；\n（五）各级人民法院和专门人民法院；\n（六）各级人民检察院和专门人民检察院；\n（七）外交部；\n（八）国家驻外使馆、领馆和其他外交代表机构；\n（九）中央人民政府驻香港特别行政区有关机构、中央人民政府驻澳门特别行政区有关机构。").literalModel
    "九类明列机构均负有悬挂国徽义务，其中第（二）项“各级人民政府”覆盖中央及包括乡级在内的地方各级人民政府。"
    "仅核第4条第一款机构名单，不包含场所列表（第5条）或范围外特批（第12条）。"
    [.standingCommitteeAllLevels, .governmentAllLevels, .centralMilitaryCommission,
     .supervisionCommissionAllLevels, .courtAllLevelsAndSpecial,
     .procuratorateAllLevelsAndSpecial, .foreignMinistry,
     .diplomaticMissionsAbroad, .centralGovHkmacaoOffices]

@[legal_model] def art4OrgansMap : EnumerationMapping art4Organs :=
  art4Organs.mapAtoms
    [("各级人民代表大会常务委员会", .standingCommitteeAllLevels),
     ("各级人民政府", .governmentAllLevels),
     ("中央军事委员会", .centralMilitaryCommission),
     ("各级监察委员会", .supervisionCommissionAllLevels),
     ("各级人民法院和专门人民法院", .courtAllLevelsAndSpecial),
     ("各级人民检察院和专门人民检察院", .procuratorateAllLevelsAndSpecial),
     ("外交部", .foreignMinistry),
     ("国家驻外使馆、领馆和其他外交代表机构", .diplomaticMissionsAbroad),
     ("中央人民政府驻香港特别行政区有关机构、中央人民政府驻澳门特别行政区有关机构", .centralGovHkmacaoOffices)]

@[legal_model, legal_organization_use] def art4OrgansRefs :
    OrganizationReferences art4OrgansMap :=
  art4OrgansMap.orgRefs fun
    | .centralMilitaryCommission => some (.organization centralMilitaryCommissionOrgId)
    | .supervisionCommissionAllLevels => some (.organizationType supervisionType)
    | _ => none

/-- 第4条机构悬挂义务及位置合规核查输入。 -/
@[legal_model] structure Art4DisplayFacts where
  organMatches : Art4OrganKind → FactStatus
  /-- 第4条第二款：国徽是否悬挂在机关正门上方正中处。 -/
  centeredAboveMainEntrance : FactStatus

/-- 第4条：依次输出（是否负有法定悬挂义务，悬挂位置是否符合正门上方正中要求）。 -/
@[legal_model] def art4OrganDisplayModel :
    LegalModel (Art4DisplayFacts → FactStatus × FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_021", "2021-01-01"⟩ (.ordinary 4) "1"
    "下列机构应当悬挂国徽：\n（一）各级人民代表大会常务委员会；\n（二）各级人民政府；\n（三）中央军事委员会；\n（四）各级监察委员会；\n（五）各级人民法院和专门人民法院；\n（六）各级人民检察院和专门人民检察院；\n（七）外交部；\n（八）国家驻外使馆、领馆和其他外交代表机构；\n（九）中央人民政府驻香港特别行政区有关机构、中央人民政府驻澳门特别行政区有关机构。").literalModel
    "凡属第4条九类机构之一，即应当悬挂国徽，且须悬挂在机关正门上方正中处。"
    "位置合规性在悬挂义务成立时检验；未负本条义务时不据此推出禁止悬挂。"
    (fun f =>
      let duty := anyOf art4Organs.expected f.organMatches
      (duty, duty.and f.centeredAboveMainEntrance))
    (methods := [.literal, .systematic])
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_02_021", "2021-01-01"⟩ (.ordinary 4) "2" "国徽应当悬挂在机关正门上方正中处。")
      "第二款限定悬挂位置为机关正门上方正中处。"])
    (externalFacts := ["机构所属类别及实际悬挂位置是否在机关正门上方正中处。"])

theorem art4_organ_display_iff (f : Art4DisplayFacts) :
    ((art4OrganDisplayModel.expected f).1 = .established ↔
      ∃ k ∈ art4Organs.expected, f.organMatches k = .established) ∧
    ((art4OrganDisplayModel.expected f).1 = .negated ↔
      ∀ k ∈ art4Organs.expected, f.organMatches k = .negated) ∧
    ((art4OrganDisplayModel.expected f).2 = .established ↔
      (∃ k ∈ art4Organs.expected, f.organMatches k = .established) ∧
      f.centeredAboveMainEntrance = .established) ∧
    ((art4OrganDisplayModel.expected f).2 = .negated ↔
      (∀ k ∈ art4Organs.expected, f.organMatches k = .negated) ∨
      f.centeredAboveMainEntrance = .negated) := by
  simp [art4OrganDisplayModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, and_negated_iff, anyOf_established_iff, anyOf_negated_iff]

/-! ## 第5条：应当悬挂国徽的五类场所 -/

/-- 第5条明列应当悬挂国徽的六类具体场所（覆盖第（一）至（五）项）。 -/
@[legal_model, legal_non_action] inductive Art5VenueKind where
  | tiananmenRostrumOrGreatHall
  | countyPlusCongressOrScHall
  | townshipCongressHall
  | courtroom
  | constitutionalOathVenue
  | entryExitPortAppropriatePlace
  deriving DecidableEq, Repr

@[legal_model] def art5Venues : LegalModel (List Art5VenueKind) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_021", "2021-01-01"⟩ (.ordinary 5) "1"
    "下列场所应当悬挂国徽：\n（一）北京天安门城楼、人民大会堂；\n（二）县级以上各级人民代表大会及其常务委员会会议厅，乡、民族乡、镇的人民代表大会会场；\n（三）各级人民法院和专门人民法院的审判庭；\n（四）宪法宣誓场所；\n（五）出境入境口岸的适当场所。").literalModel
    "五项所列六类场所均负有应当悬挂国徽的义务；乡镇一级亦纳入人大会场范围。"
    "出入境口岸以“适当场所”为限，具体布设点位由外部实务核定。"
    [.tiananmenRostrumOrGreatHall, .countyPlusCongressOrScHall, .townshipCongressHall,
     .courtroom, .constitutionalOathVenue, .entryExitPortAppropriatePlace]

@[legal_model] def art5VenuesMap : EnumerationMapping art5Venues :=
  art5Venues.mapAtoms
    [("北京天安门城楼、人民大会堂", .tiananmenRostrumOrGreatHall),
     ("县级以上各级人民代表大会及其常务委员会会议厅", .countyPlusCongressOrScHall),
     ("乡、民族乡、镇的人民代表大会会场", .townshipCongressHall),
     ("各级人民法院和专门人民法院的审判庭", .courtroom),
     ("宪法宣誓场所", .constitutionalOathVenue),
     ("出境入境口岸的适当场所", .entryExitPortAppropriatePlace)]

@[legal_model] def art5VenueDisplayModel :
    LegalModel ((Art5VenueKind → FactStatus) → FactStatus) :=
  art5Venues.withExpected
    (fun v => anyOf art5Venues.expected v)
    (conclusion := "任一第5条所列场所成立即触发应当悬挂国徽义务。")
    (scopeNote := "仅判定第5条场所悬挂义务是否触发，不排除第4条机构悬挂或第12条特批。")

theorem art5_venue_display_iff (v : Art5VenueKind → FactStatus) :
    (art5VenueDisplayModel.expected v = .established ↔
      ∃ k ∈ art5Venues.expected, v k = .established) ∧
    (art5VenueDisplayModel.expected v = .negated ↔
      ∀ k ∈ art5Venues.expected, v k = .negated) := by
  simp [art5VenueDisplayModel, LegalModel.withExpected, anyOf_established_iff, anyOf_negated_iff]

/-! ## 第6条与第7条：机构印章刻制国徽图案与网站首页显著位置使用 -/

/-- 第6条四项规定的机构大类（用于对照第4条与第6、7条在乡级政府上的权限与义务分化）。 -/
@[legal_model, legal_non_action] inductive Art6SealOrganKind where
  | centralTopOrgan
  | centralSubordinateOrDesignatedOffice
  | countyPlusLocalOrganOrSpecialCourtProc
  | diplomaticMissionAbroad
  deriving DecidableEq, Repr

@[legal_model] def art6SealOrgans : LegalModel (List Art6SealOrganKind) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_021", "2021-01-01"⟩ (.ordinary 6) "1"
    "下列机构的印章应当刻有国徽图案：\n（一）全国人民代表大会常务委员会，国务院，中央军事委员会，国家监察委员会，最高人民法院，最高人民检察院；\n（二）全国人民代表大会各专门委员会和全国人民代表大会常务委员会办公厅、工作委员会，国务院各部、各委员会、各直属机构、国务院办公厅以及国务院规定应当使用刻有国徽图案印章的办事机构，中央军事委员会办公厅以及中央军事委员会规定应当使用刻有国徽图案印章的其他机构；\n（三）县级以上地方各级人民代表大会常务委员会、人民政府、监察委员会、人民法院、人民检察院，专门人民法院，专门人民检察院；\n（四）国家驻外使馆、领馆和其他外交代表机构。").literalModel
    "第6条将应当在印章刻制国徽图案的机构限定于四项，其中地方人民政府仅限“县级以上地方各级人民政府”，不包含乡、民族乡、镇人民政府。"
    "第（二）项中由国务院或中央军委另行规定的办事机构/其他机构须另核指定依据。"
    [.centralTopOrgan, .centralSubordinateOrDesignatedOffice,
     .countyPlusLocalOrganOrSpecialCourtProc, .diplomaticMissionAbroad]

@[legal_model] def art6SealOrgansMap : EnumerationMapping art6SealOrgans :=
  art6SealOrgans.mapAtoms
    [("全国人民代表大会常务委员会，国务院，中央军事委员会，国家监察委员会，最高人民法院，最高人民检察院", .centralTopOrgan),
     ("全国人民代表大会各专门委员会和全国人民代表大会常务委员会办公厅、工作委员会，国务院各部、各委员会、各直属机构、国务院办公厅以及国务院规定应当使用刻有国徽图案印章的办事机构，中央军事委员会办公厅以及中央军事委员会规定应当使用刻有国徽图案印章的其他机构", .centralSubordinateOrDesignatedOffice),
     ("县级以上地方各级人民代表大会常务委员会、人民政府、监察委员会、人民法院、人民检察院，专门人民法院，专门人民检察院", .countyPlusLocalOrganOrSpecialCourtProc),
     ("国家驻外使馆、领馆和其他外交代表机构", .diplomaticMissionAbroad)]

/-- 第6条印章国徽义务核查输入（显式区分地方人民政府的行政层级 `localGovLevel`）。 -/
@[legal_model] structure Art6SealFacts where
  isCentralTopOrgan : FactStatus
  isCentralSubordinateOrDesignated : FactStatus
  isLocalGovernment : FactStatus
  /-- 地方人民政府层级：`.county` 或 `.aboveCounty` 满足第（三）项，`.belowCounty`（乡级）排除，`none` 保留未定。 -/
  localGovLevel : Option Level
  isCountyPlusOtherLocalOrSpecialCourtProc : FactStatus
  isDiplomaticMissionAbroad : FactStatus
  deriving DecidableEq

@[legal_auxiliary "判断地方行政层级是否属于县级以上，缺失层级保留未定"]
private def isCountyPlusLevel : Option Level → FactStatus
  | none => .undetermined
  | some .belowCounty => .negated
  | some .county | some .aboveCounty => .established

/-- 第6条：判断机构是否负有印章应当刻有国徽图案的义务。 -/
@[legal_model] def art6SealDutyModel : LegalModel (Art6SealFacts → FactStatus) :=
  art6SealOrgans.withExpected
    (fun f =>
      let localGovDuty := f.isLocalGovernment.and (isCountyPlusLevel f.localGovLevel)
      f.isCentralTopOrgan.or
        (f.isCentralSubordinateOrDesignated.or
          (localGovDuty.or
            (f.isCountyPlusOtherLocalOrSpecialCourtProc.or f.isDiplomaticMissionAbroad))))
    (conclusion := "中央核心机关、第（二）项中央附属或指定机构、县级以上地方人大常委会/政府/监委/法检及专门法检、驻外外交代表机构应当在印章刻制国徽图案；乡级人民政府不在第（三）项范围内。")
    (scopeNote := "仅判定第6条强制印章义务，层级缺失时地方政府支保留未定。")

theorem art6_seal_duty_iff (f : Art6SealFacts) :
    (art6SealDutyModel.expected f = .established ↔
      f.isCentralTopOrgan = .established ∨
      f.isCentralSubordinateOrDesignated = .established ∨
      (f.isLocalGovernment = .established ∧
        (f.localGovLevel = some .county ∨ f.localGovLevel = some .aboveCounty)) ∨
      f.isCountyPlusOtherLocalOrSpecialCourtProc = .established ∨
      f.isDiplomaticMissionAbroad = .established) ∧
    (art6SealDutyModel.expected f = .negated ↔
      f.isCentralTopOrgan = .negated ∧
      f.isCentralSubordinateOrDesignated = .negated ∧
      (f.isLocalGovernment = .negated ∨ f.localGovLevel = some .belowCounty) ∧
      f.isCountyPlusOtherLocalOrSpecialCourtProc = .negated ∧
      f.isDiplomaticMissionAbroad = .negated) := by
  constructor
  · simp only [art6SealDutyModel, LegalModel.withExpected, or_established_iff,
      FactStatus.and_eq_established_iff]
    cases f.localGovLevel with
    | none => simp [isCountyPlusLevel]
    | some lv => cases lv <;> simp [isCountyPlusLevel]
  · simp only [art6SealDutyModel, LegalModel.withExpected, FactStatus.or_eq_negated_iff,
      and_negated_iff]
    cases f.localGovLevel with
    | none => simp [isCountyPlusLevel]
    | some lv => cases lv <;> simp [isCountyPlusLevel]

/-- 第7条第二款明列的网站国徽标准版本发布平台。 -/
@[legal_model, legal_non_action] inductive WebsiteEmblemPortal where
  | npcWebsite
  | govWebsite
  deriving DecidableEq, Repr

@[legal_model] def websiteEmblemPortals : LegalModel (List WebsiteEmblemPortal) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_021", "2021-01-01"⟩ (.ordinary 7) "2" "网站使用的国徽图案标准版本在中国人大网和中国政府网上发布。").literalModel
    "网站使用的国徽图案标准版本由中国人大网和中国政府网两个官方平台发布。"
    "限第7条第二款明列发布平台。"
    [.npcWebsite, .govWebsite]

@[legal_model] def websiteEmblemPortalsMap : EnumerationMapping websiteEmblemPortals :=
  websiteEmblemPortals.mapAtoms
    [("中国人大网", .npcWebsite), ("中国政府网", .govWebsite)]

/-- 第7条网站首页使用国徽图案核查输入。 -/
@[legal_model] structure Art7WebsiteFacts where
  organSealProfile : Art6SealFacts
  prominentHomepagePosition : FactStatus
  usesOfficialStandardVersion : FactStatus
  deriving DecidableEq

/-- 第7条：直接转致第6条机构范围，依次输出（第1款网站首页使用义务触发，结合第2款官方标准版本之体系合规评价）。 -/
@[legal_model] def art7WebsiteDisplayModel :
    LegalModel (Art7WebsiteFacts → FactStatus × FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_021", "2021-01-01"⟩ (.ordinary 7) "1" "本法第六条规定的机构应当在其网站首页显著位置使用国徽图案。").literalModel
    "第1款明示第6条规定的全部机构应当在其网站首页显著位置使用国徽图案（首项输出）；次项输出按第1款与第2款官方标准版本发布渠道之体系解释，一并核验显著位置展示与采用中国人大网/中国政府网发布的标准版本。"
    "严格转致第6条全部四项机构范围（未落入第6条的机构如乡级人民政府不触发本条强制义务）。区分法条明示要求与体系解释：第1款原文仅明示「显著位置使用国徽图案」，第2款规定标准版本发布渠道；本模型次项按体系实施标准将采用官方发布标准版本纳入合规核验（显著使用符合图案规范的自行制作版本而未采发布版，与未显著展示在次项均返回否定），但本模型不据此直接断定自行制作版本在法律上必然合法或违法。"
    (fun f =>
      let duty := art6SealDutyModel.expected f.organSealProfile
      let compliant := FactStatus.all [duty, f.prominentHomepagePosition, f.usesOfficialStandardVersion]
      (duty, compliant))
    (methods := [.literal, .systematic])
    (supporting :=
      [art6SealDutyModel.asRelatedSupport "第6条界定本条转致的机构范围。",
       websiteEmblemPortals.asRelatedSupport "第7条第二款规定标准版本发布于中国人大网和中国政府网。"])
    (externalFacts := ["机构是否属第6条规定机构、是否在网站首页显著位置展示、是否采用官方标准版本。"])

theorem art7_website_display_iff (f : Art7WebsiteFacts) :
    ((art7WebsiteDisplayModel.expected f).1 = .established ↔
      art6SealDutyModel.expected f.organSealProfile = .established) ∧
    ((art7WebsiteDisplayModel.expected f).1 = .negated ↔
      art6SealDutyModel.expected f.organSealProfile = .negated) ∧
    ((art7WebsiteDisplayModel.expected f).2 = .established ↔
      art6SealDutyModel.expected f.organSealProfile = .established ∧
      f.prominentHomepagePosition = .established ∧
      f.usesOfficialStandardVersion = .established) ∧
    ((art7WebsiteDisplayModel.expected f).2 = .negated ↔
      art6SealDutyModel.expected f.organSealProfile = .negated ∨
      f.prominentHomepagePosition = .negated ∨
      f.usesOfficialStandardVersion = .negated) := by
  simp [art7WebsiteDisplayModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all_eq_established_iff, all_cons_negated, all_nil_negated, or_false]

/-- 跨条全称分化定理（第4条 vs 第6、7条）：对任意正门位置与网站合规状态 `centered prom std`，
乡、民族乡、镇人民政府（`belowCounty`）依第4条应当悬挂国徽（`.1 = .established`），却恒不触发
第6条印章义务与第7条网站首页两项输出（均否定）；县级及以上触发第6、7条；层级未核定（`none`）时
第4条仍成立而第6、7条首项保持未定。 -/
theorem art4_vs_art6_art7_township_government_differentiation
    (centered prom std : FactStatus) (lv : Level) (hCountyPlus : lv = .county ∨ lv = .aboveCounty) :
    let art4LocalGov : Art4DisplayFacts :=
      ⟨fun | .governmentAllLevels => .established | _ => .negated, centered⟩
    let sealTownship : Art6SealFacts :=
      ⟨.negated, .negated, .established, some .belowCounty, .negated, .negated⟩
    let sealCountyPlus : Art6SealFacts :=
      ⟨.negated, .negated, .established, some lv, .negated, .negated⟩
    let sealUnknownLevel : Art6SealFacts :=
      ⟨.negated, .negated, .established, none, .negated, .negated⟩
    (art4OrganDisplayModel.expected art4LocalGov).1 = .established ∧
    art6SealDutyModel.expected sealTownship = .negated ∧
    art7WebsiteDisplayModel.expected ⟨sealTownship, prom, std⟩ = (.negated, .negated) ∧
    art6SealDutyModel.expected sealCountyPlus = .established ∧
    (art7WebsiteDisplayModel.expected ⟨sealCountyPlus, prom, std⟩).1 = .established ∧
    art6SealDutyModel.expected sealUnknownLevel = .undetermined ∧
    (art7WebsiteDisplayModel.expected ⟨sealUnknownLevel, prom, std⟩).1 = .undetermined := by
  rcases hCountyPlus with rfl | rfl <;>
    cases centered <;> cases prom <;> cases std <;> decide

/-! ## 第8条：应当印有国徽图案的文书、信笺、公报与法规出版物 -/

/-- 第8条明列的四类应当印有国徽图案的文书与出版物。 -/
@[legal_model, legal_non_action] inductive Art8DocumentKind where
  | topOrganCertificatesAndDiplomaticDocs
  | stateLeaderOfficialStationery
  | topOrganGazetteCover
  | officialLawRegulationEditionCover
  deriving DecidableEq, Repr

@[legal_model] def art8Documents : LegalModel (List Art8DocumentKind) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_021", "2021-01-01"⟩ (.ordinary 8) "1"
    "下列文书、出版物等应当印有国徽图案：\n（一）全国人民代表大会常务委员会、中华人民共和国主席和国务院颁发的荣誉证书、任命书、外交文书；\n（二）中华人民共和国主席、副主席，全国人民代表大会常务委员会委员长、副委员长，国务院总理、副总理、国务委员，中央军事委员会主席、副主席，国家监察委员会主任，最高人民法院院长和最高人民检察院检察长以职务名义对外使用的信封、信笺、请柬等；\n（三）全国人民代表大会常务委员会公报、国务院公报、最高人民法院公报和最高人民检察院公报的封面；\n（四）国家出版的法律、法规正式版本的封面。").literalModel
    "第8条四项分别要求特定最高机关文书、特定国家领导人以职务名义对外使用的信笺请柬等、四类最高机关公报封面及国家出版法律、法规正式版本封面印有国徽图案。"
    "第（二）项严格以“以职务名义对外使用”为前提；非正式版本或私人非职务信笺不触发本条义务。"
    [.topOrganCertificatesAndDiplomaticDocs, .stateLeaderOfficialStationery,
     .topOrganGazetteCover, .officialLawRegulationEditionCover]

@[legal_model] def art8DocumentsMap : EnumerationMapping art8Documents :=
  art8Documents.mapAtoms
    [("荣誉证书、任命书、外交文书", .topOrganCertificatesAndDiplomaticDocs),
     ("以职务名义对外使用的信封、信笺、请柬等", .stateLeaderOfficialStationery),
     ("全国人民代表大会常务委员会公报、国务院公报、最高人民法院公报和最高人民检察院公报的封面", .topOrganGazetteCover),
     ("国家出版的法律、法规正式版本的封面", .officialLawRegulationEditionCover)]

/-- 第8条印制国徽图案义务核查输入。 -/
@[legal_model] structure Art8DocumentFacts where
  isTopOrganCertificateOrDiplomaticDoc : FactStatus
  isListedStateLeader : FactStatus
  inOfficialCapacity : FactStatus
  usedExternallyAsStationery : FactStatus
  isListedTopOrganGazetteCover : FactStatus
  isStatePublishedOfficialLawOrRegCover : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art8DocumentPrintModel : LegalModel (Art8DocumentFacts → FactStatus) :=
  art8Documents.withExpected
    (fun f =>
      let item2 := FactStatus.all [f.isListedStateLeader, f.inOfficialCapacity, f.usedExternallyAsStationery]
      f.isTopOrganCertificateOrDiplomaticDoc.or
        (item2.or
          (f.isListedTopOrganGazetteCover.or f.isStatePublishedOfficialLawOrRegCover)))
    (conclusion := "四项文书/出版物任一成立即应当印有国徽图案；其中第（二）项须同时具备所列国家领导人职务身份、以职务名义及对外使用信封信笺请柬等三项要件。")
    (scopeNote := "仅判定第8条强制印制国徽义务；不限制第9至12条另行许可的图案使用。")

theorem art8_document_print_iff (f : Art8DocumentFacts) :
    (art8DocumentPrintModel.expected f = .established ↔
      f.isTopOrganCertificateOrDiplomaticDoc = .established ∨
      (f.isListedStateLeader = .established ∧
        f.inOfficialCapacity = .established ∧
        f.usedExternallyAsStationery = .established) ∨
      f.isListedTopOrganGazetteCover = .established ∨
      f.isStatePublishedOfficialLawOrRegCover = .established) ∧
    (art8DocumentPrintModel.expected f = .negated ↔
      f.isTopOrganCertificateOrDiplomaticDoc = .negated ∧
      (f.isListedStateLeader = .negated ∨
        f.inOfficialCapacity = .negated ∨
        f.usedExternallyAsStationery = .negated) ∧
      f.isListedTopOrganGazetteCover = .negated ∧
      f.isStatePublishedOfficialLawOrRegCover = .negated) := by
  constructor
  · simp only [art8DocumentPrintModel, LegalModel.withExpected, or_established_iff,
      FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
  · simp only [art8DocumentPrintModel, LegalModel.withExpected, FactStatus.or_eq_negated_iff,
      all_cons_negated, all_nil_negated, or_false]

/-- 第8条第（二）项全称边界：对任意领导人身份与对外使用状态，只要核定非以职务名义使用且不属其余三项，
则不触发本条强制印制国徽义务；职务名义未核定时在其余项排除前提下保持未定。 -/
theorem art8_item2_requires_official_capacity (leader usedExt : FactStatus) :
    art8DocumentPrintModel.expected
      ⟨.negated, leader, .negated, usedExt, .negated, .negated⟩ = .negated ∧
    art8DocumentPrintModel.expected
      ⟨.negated, .established, .undetermined, .established, .negated, .negated⟩ = .undetermined ∧
    art8DocumentPrintModel.expected
      ⟨.negated, .established, .established, .established, .negated, .negated⟩ = .established := by
  cases leader <;> cases usedExt <;> decide

/-! ## 合成边界回归示例 -/

example :
    (art4OrganDisplayModel.expected
      ⟨fun | .foreignMinistry => .established | _ => .negated, .negated⟩) =
      (.established, .negated) ∧
    (art4OrganDisplayModel.expected
      ⟨fun | .foreignMinistry => .established | _ => .negated, .established⟩) =
      (.established, .established) := by
  decide

end CnLaw.Semantics.Constitutional.NationalEmblem.OfficialDisplayAndSeals
