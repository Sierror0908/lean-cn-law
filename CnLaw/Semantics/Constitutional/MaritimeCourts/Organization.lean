import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 形式化范围：《全国人民代表大会常务委员会关于在沿海港口城市设立海事法院的决定》（1984-11-14 通过并施行，全国目录 `cn_02_010`）

本模块覆盖该决定全部四项规范条文（对应全国层 `cn_02_010#body` 第 3 至 12 款）：
- 第一项（第 3–5 款）：沿海港口城市设立前提、最高人民法院决定设置/变更/撤销、最高人民法院规定审判机构与办事机构设置；
- 第二项（第 6–7 款）：海事法院对所在地的市人大常委会负责，审判工作受所在地的高级人民法院监督；
- 第三项（第 8–10 款）：第一审海事/海商案件管辖与刑事/其他民事案件排除、最高人民法院规定管辖区域划分、所在地高级人民法院管辖上诉案件；
- 第四项（第 11–12 款）：海事法院院长与其他明列职务的“提请—任免”分轨程序。

## 共用计算口径与模型边界
- 所有涉及现实事实或外部权限核定的条件（如是否属于“沿海一定的港口城市”、是否“根据需要”、是否位于最高人民法院划定的管辖区域内、是否属于同一“所在地”）统一使用三值 `FactStatus`（`established` / `negated` / `undetermined`），未知事实不折叠为否定或肯定。
- 对 1984 年决定原文未提及的“行政案件”（含后法及司法解释纳入的海事行政案件），严格遵循反隐藏冲突铁律：既不强行归入第 8 款正面受案范围，也不强行归入明示排除的“刑事案件和其他民事案件”，而是在纯 1984 年决定语境下保留 `.undetermined`，以标明规范空白与配套规范（《行政诉讼法》、法释〔2016〕2 号、法释〔2016〕4 号等）的衔接边界。
- 本模块仅建模 1984 年决定自身条文所确立的机构权限与管辖框架，不代替后续《人民法院组织法》修订、海事诉讼特别程序法或最高人民法院关于海事法院受案范围及管辖区域的配套司法解释。
-/

namespace CnLaw.Semantics.Constitutional.MaritimeCourts

open CnLaw CnLaw.Organization

/-! ## 法源声明（1984-11-14 通过并施行，逐字核对自国家法律法规数据库与仓库固定镜像） -/

@[legal_source] def sourcePara3 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_010", "1984-11-14", ArticleId.body, "3"⟩
  quotation := "一、根据需要在沿海一定的港口城市设立海事法院。"

@[legal_source] def sourcePara4 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_010", "1984-11-14", ArticleId.body, "4"⟩
  quotation := "海事法院的设置或者变更、撤销，由最高人民法院决定。"

@[legal_source] def sourcePara5 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_010", "1984-11-14", ArticleId.body, "5"⟩
  quotation := "海事法院的审判机构和办事机构的设置，由最高人民法院规定。"

@[legal_source] def sourcePara6 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_010", "1984-11-14", ArticleId.body, "6"⟩
  quotation := "二、海事法院对所在地的市人民代表大会常务委员会负责。"

@[legal_source] def sourcePara7 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_010", "1984-11-14", ArticleId.body, "7"⟩
  quotation := "海事法院的审判工作受所在地的高级人民法院监督。"

@[legal_source] def sourcePara8 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_010", "1984-11-14", ArticleId.body, "8"⟩
  quotation := "三、海事法院管辖第一审海事案件和海商案件，不受理刑事案件和其他民事案件。"

@[legal_source] def sourcePara9 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_010", "1984-11-14", ArticleId.body, "9"⟩
  quotation := "各海事法院管辖区域的划分，由最高人民法院规定。"

@[legal_source] def sourcePara10 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_010", "1984-11-14", ArticleId.body, "10"⟩
  quotation := "对海事法院的判决和裁定的上诉案件由海事法院所在地的高级人民法院管辖。"

@[legal_source] def sourcePara11 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_010", "1984-11-14", ArticleId.body, "11"⟩
  quotation := "四、海事法院院长由所在地的市人民代表大会常务委员会主任提请本级人民代表大会常务委员会任免。"

@[legal_source] def sourcePara12 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_010", "1984-11-14", ArticleId.body, "12"⟩
  quotation := "海事法院副院长、庭长、副庭长、审判员和审判委员会委员，由海事法院院长提请所在地的市人民代表大会常务委员会任免。"

/-! ## 本决定所涉主体与机构角色（限定于 `cn_02_010` 作用域） -/

/-- 本决定明列的六类机关或职务主体；类型本身不代表现实中具体机关或人员的身份核定。 -/
@[legal_model, legal_non_action] inductive Organ where
  | supremePeoplesCourt
  | maritimeCourt
  | localCityStandingCommittee
  | localCityStandingCommitteeChair
  | localHighPeoplesCourt
  | maritimeCourtPresident
  deriving DecidableEq, Repr

@[legal_model] def listedOrgans : List Organ :=
  [ .supremePeoplesCourt
  , .maritimeCourt
  , .localCityStandingCommittee
  , .localCityStandingCommitteeChair
  , .localHighPeoplesCourt
  , .maritimeCourtPresident ]

@[legal_model] def organBinding : LegalModel (List Organ) :=
  ⟨{ source := sourcePara4
     methods := [.literal, .systematic]
     conclusion := "本决定在不同条款中分别指明最高人民法院、海事法院、所在地的市人大常委会、市人大常委会主任、所在地的高级人民法院以及海事法院院长六类主体角色。"
     scopeNote := "仅限定于1984年海事法院决定明列的主体角色，不自动涵盖其他国家机关。"
     supporting :=
       [ ⟨sourcePara6, .relatedProvision, "指明所在地的市人民代表大会常务委员会。"⟩
       , ⟨sourcePara7, .relatedProvision, "指明所在地的高级人民法院。"⟩
       , ⟨sourcePara11, .relatedProvision, "指明海事法院院长与所在地的市人民代表大会常务委员会主任。"⟩ ]
     externalFacts := ["现实个案中具体机关或人员是否依法具备相应主体身份。"] },
   listedOrgans⟩

@[legal_model] def organMapping : LegalModel.EnumerationMapping organBinding :=
  { entries :=
      [ ("最高人民法院", [.supremePeoplesCourt])
      , ("海事法院", [.maritimeCourt])
      , ("所在地的市人民代表大会常务委员会", [.localCityStandingCommittee])
      , ("所在地的市人民代表大会常务委员会主任", [.localCityStandingCommitteeChair])
      , ("所在地的高级人民法院", [.localHighPeoplesCourt])
      , ("海事法院院长", [.maritimeCourtPresident]) ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model, legal_organization_use] def organRefs : OrganizationReferences organMapping :=
  ⟨fun
    | .supremePeoplesCourt => some (.organization CnLaw.Semantics.OrganizationAuthority.supremeCourtOrgId)
    | _ => none⟩

/-! ## 第一项：设立前提、设置/变更/撤销决定权与内部机构设置规定权 -/

/-- 第一项第一款：是否具备“沿海一定的港口城市”与“根据需要”两项设立前提。
任一前提被否定即返回否定。仅判断 1984 年决定文义前提，不判断具体海事法院是否已在现实中设立。 -/
@[legal_model] def establishmentEligibility (coastalPortCity needed : FactStatus) : FactStatus :=
  FactStatus.all [coastalPortCity, needed]

@[legal_model] def establishmentEligibilityBinding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := sourcePara3
     methods := [.literal]
     conclusion := "依第一项第一款文义，设立海事法院须同时满足“根据需要”与“在沿海一定的港口城市”两项前提；任一项明确否定则不满足前提，只有两项均未被否定且至少一项未核定时才保留待定。"
     scopeNote := "仅刻画1984年决定第一项第一款文本前提；实务中内河港口城市（如武汉）设立海事法院的规范依据与文义张力须另结合后续批复与法学复核判断。"
     externalFacts := ["拟设立地点是否属于沿海港口城市，以及主管机关是否已核定设立需要。"] },
   establishmentEligibility⟩

theorem establishmentEligibility_iff (coastalPortCity needed : FactStatus) :
    establishmentEligibility coastalPortCity needed = .established ↔
      coastalPortCity = .established ∧ needed = .established := by
  cases coastalPortCity <;> cases needed <;> decide

theorem establishmentEligibility_non_coastal_negated (needed : FactStatus) :
    establishmentEligibility .negated needed = .negated := by
  cases needed <;> decide

/-- 第一项第二款明列的三类机构存续变动行为。 -/
@[legal_model, legal_action] inductive CourtLifecycleAction where
  | establish
  | change
  | revoke
  deriving DecidableEq, Repr

@[legal_model] def courtLifecycleActions : List CourtLifecycleAction :=
  [.establish, .change, .revoke]

@[legal_model] def courtLifecycleActionBinding : LegalModel (List CourtLifecycleAction) :=
  ⟨{ source := sourcePara4
     methods := [.literal]
     conclusion := "海事法院的设置、变更、撤销三类决定均归属最高人民法院。"
     scopeNote := "仅覆盖本款明列的三类存续变动决定，不推定地方机关或其他国家机关具有同等决定权。" },
   courtLifecycleActions⟩

@[legal_model] def courtLifecycleActionMapping : LegalModel.EnumerationMapping courtLifecycleActionBinding :=
  { entries := [("设置", [.establish]), ("变更", [.change]), ("撤销", [.revoke])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def courtLifecycleActionConcepts :
    LegalModel (CourtLifecycleAction → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  LegalModel.mk courtLifecycleActionBinding.reading
    (fun
      | .establish => [.decide, .establish]
      | .change => [.decide, .change]
      | .revoke => [.decide, .revoke])

/-- 判断某一主体是否依第一项第二款享有决定海事法院设置、变更、撤销的职权。 -/
@[legal_model] def courtLifecycleCompetence (actor : Organ) (action : CourtLifecycleAction) : FactStatus :=
  FactStatus.all [.ofBool (actor == .supremePeoplesCourt), .ofBool (courtLifecycleActions.contains action)]

@[legal_model] def courtLifecycleCompetenceBinding :=
  LegalModel.mk courtLifecycleActionBinding.reading courtLifecycleCompetence

theorem courtLifecycleCompetence_iff (actor : Organ) (action : CourtLifecycleAction) :
    courtLifecycleCompetence actor action = .established ↔ actor = .supremePeoplesCourt := by
  cases actor <;> cases action <;> decide

/-- 第一项第三款明列的二类海事法院内部机构。 -/
@[legal_model, legal_non_action] inductive InternalOrganKind where
  | adjudicativeOrgan
  | administrativeOrgan
  deriving DecidableEq, Repr

@[legal_model] def internalOrganKinds : List InternalOrganKind :=
  [.adjudicativeOrgan, .administrativeOrgan]

@[legal_model] def internalOrganBinding : LegalModel (List InternalOrganKind) :=
  ⟨{ source := sourcePara5
     methods := [.literal]
     conclusion := "海事法院的审判机构和办事机构的设置，均由最高人民法院规定。"
     scopeNote := "仅限本款明列的审判机构和办事机构设置规定权，不代替最高人民法院具体规定内容。" },
   internalOrganKinds⟩

@[legal_model] def internalOrganMapping : LegalModel.EnumerationMapping internalOrganBinding :=
  { entries := [("审判机构", [.adjudicativeOrgan]), ("办事机构", [.administrativeOrgan])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 判断某一主体是否依第一项第三款享有规定海事法院内部机构设置的职权。 -/
@[legal_model] def internalOrganCompetence (actor : Organ) (kind : InternalOrganKind) : FactStatus :=
  FactStatus.all [.ofBool (actor == .supremePeoplesCourt), .ofBool (internalOrganKinds.contains kind)]

@[legal_model] def internalOrganCompetenceBinding :=
  LegalModel.mk internalOrganBinding.reading internalOrganCompetence

theorem internalOrganCompetence_iff (actor : Organ) (kind : InternalOrganKind) :
    internalOrganCompetence actor kind = .established ↔ actor = .supremePeoplesCourt := by
  cases actor <;> cases kind <;> decide

/-! ## 第二项：对市人大常委会负责与受高级人民法院监督的职权分离 -/

/-- 第二项明列的两种外部关系：对权力机关的“负责”与上级法院对审判工作的“监督”。 -/
@[legal_model, legal_action] inductive GovernanceRelation where
  | accountability
  | trialSupervision
  deriving DecidableEq, Repr

@[legal_model] def governanceRelations : List GovernanceRelation :=
  [.accountability, .trialSupervision]

@[legal_model] def governanceRelationBinding : LegalModel (List GovernanceRelation) :=
  ⟨{ source := sourcePara6
     methods := [.literal, .systematic]
     conclusion := "第二项将海事法院对所在地的市人大常委会“负责”与审判工作受所在地的高级人民法院“监督”分别配置给不同机关。"
     scopeNote := "仅刻画两类外部关系的法定对象分工；不推定市人大常委会直接行使审判监督，也不推定高级人民法院替代市人大常委会接受工作负责。"
     supporting := [⟨sourcePara7, .relatedProvision, "规定海事法院的审判工作受所在地的高级人民法院监督。"⟩]
     externalFacts := ["相对方机关是否属于该海事法院所在地的市人大常委会或高级人民法院。"] },
   governanceRelations⟩

@[legal_model] def governanceRelationMapping : LegalModel.EnumerationMapping governanceRelationBinding :=
  { entries := [("负责", [.accountability]), ("监督", [.trialSupervision])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def governanceRelationConcepts :
    LegalModel (GovernanceRelation → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  LegalModel.mk governanceRelationBinding.reading
    (fun
      | .accountability => [.beResponsible]
      | .trialSupervision => [.supervise])

/-- 判断某一相对方机关在给定“是否同一所在地”事实状态下，是否匹配第二项规定的负责或监督对象。 -/
@[legal_model] def governanceAuthority (relation : GovernanceRelation) (counterparty : Organ)
    (sameLocality : FactStatus) : FactStatus :=
  let organMatches : Bool :=
    match relation with
    | .accountability => counterparty == .localCityStandingCommittee
    | .trialSupervision => counterparty == .localHighPeoplesCourt
  FactStatus.all [.ofBool organMatches, sameLocality]

@[legal_model] def governanceAuthorityBinding :=
  LegalModel.mk governanceRelationBinding.reading governanceAuthority

theorem governanceAuthority_accountability_iff (counterparty : Organ) (sameLocality : FactStatus) :
    governanceAuthority .accountability counterparty sameLocality = .established ↔
      counterparty = .localCityStandingCommittee ∧ sameLocality = .established := by
  cases counterparty <;> cases sameLocality <;> decide

theorem governanceAuthority_supervision_iff (counterparty : Organ) (sameLocality : FactStatus) :
    governanceAuthority .trialSupervision counterparty sameLocality = .established ↔
      counterparty = .localHighPeoplesCourt ∧ sameLocality = .established := by
  cases counterparty <;> cases sameLocality <;> decide

/-- 负责对象与审判监督对象严格分离：二者不可互换。 -/
theorem governanceAuthority_separation (sameLocality : FactStatus) :
    governanceAuthority .accountability .localHighPeoplesCourt sameLocality = .negated ∧
      governanceAuthority .trialSupervision .localCityStandingCommittee sameLocality = .negated := by
  cases sameLocality <;> decide

/-! ## 第三项：第一审受案范围、管辖区域划分与上诉管辖 -/

/-- 第三项第一款与第三款涉及的审级区分。 -/
@[legal_model, legal_non_action] inductive TrialInstance where
  | firstInstance
  | appeal
  deriving DecidableEq, Repr

@[legal_model] def trialInstances : List TrialInstance :=
  [.firstInstance, .appeal]

@[legal_model] def trialInstanceBinding : LegalModel (List TrialInstance) :=
  ⟨{ source := sourcePara8
     methods := [.literal, .systematic]
     conclusion := "海事法院仅管辖第一审海事、海商案件；对海事法院判决和裁定的上诉案件由所在地高级人民法院管辖。"
     scopeNote := "仅区分第一审与上诉审级，不涵盖再审等其他审判监督程序。"
     supporting := [⟨sourcePara10, .relatedProvision, "规定上诉案件由海事法院所在地的高级人民法院管辖。"⟩] },
   trialInstances⟩

@[legal_model] def trialInstanceMapping : LegalModel.EnumerationMapping trialInstanceBinding :=
  { entries := [("第一审", [.firstInstance]), ("上诉", [.appeal])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第三项第一款明列的四类案件，另设 `administrative` 标注 1984 年文本未明列的行政案件空白。 -/
@[legal_model, legal_non_action] inductive CaseCategory where
  | maritime
  | maritimeCommercial
  | criminal
  | otherCivil
  | administrative
  deriving DecidableEq, Repr

attribute [legal_auxiliary "1984年决定原文未明列的行政案件分类，用于刻画文本空白与后法/司法解释衔接边界"] CaseCategory.administrative

@[legal_model] def statutoryCaseCategories : List CaseCategory :=
  [.maritime, .maritimeCommercial, .criminal, .otherCivil]

@[legal_model] def caseCategoryBinding : LegalModel (List CaseCategory) :=
  ⟨{ source := sourcePara8
     methods := [.literal]
     conclusion := "第三项第一款正面授权海事法院管辖第一审海事案件和海商案件，反面明示不受理刑事案件和其他民事案件；对行政案件（含后法与司法解释纳入的海事行政案件）文本保持沉默。"
     scopeNote := "仅忠实反映1984年决定自身文本口径；1989年《行政诉讼法》及最高人民法院法释〔2016〕2号、法释〔2016〕4号关于海事行政案件管辖的规定须另行衔接核对。"
     supporting := [⟨sourcePara9, .relatedProvision, "各海事法院管辖区域的划分，由最高人民法院规定。"⟩]
     externalFacts := ["案件性质分类、审级，以及案件是否落入最高人民法院为该海事法院划定的管辖区域。"] },
   statutoryCaseCategories⟩

@[legal_model] def caseCategoryMapping : LegalModel.EnumerationMapping caseCategoryBinding :=
  { entries :=
      [ ("海事案件", [.maritime])
      , ("海商案件", [.maritimeCommercial])
      , ("刑事案件", [.criminal])
      , ("其他民事案件", [.otherCivil]) ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 依第三项第一、二款判断某海事法院对给定审级与案件类别是否具有管辖权。
- 非第一审、刑事案件或其他民事案件：明确否定（`.negated`）；
- 第一审海事案件或海商案件：取决于是否落入最高人民法院划定的管辖区域（`withinSpcDistrict`）；
- 第一审行政案件：1984 年决定原文未正面授权亦未明示排除，按反隐藏冲突铁律返回 `.undetermined`。 -/
@[legal_model] def firstInstanceJurisdiction (inst : TrialInstance) (cat : CaseCategory)
    (withinSpcDistrict : FactStatus) : FactStatus :=
  match inst with
  | .appeal => .negated
  | .firstInstance =>
    match cat with
    | .maritime | .maritimeCommercial => withinSpcDistrict
    | .criminal | .otherCivil => .negated
    | .administrative => .undetermined

@[legal_model] def firstInstanceJurisdictionBinding :=
  LegalModel.mk caseCategoryBinding.reading firstInstanceJurisdiction

theorem firstInstanceJurisdiction_granted_iff (inst : TrialInstance) (cat : CaseCategory)
    (withinSpcDistrict : FactStatus) :
    firstInstanceJurisdiction inst cat withinSpcDistrict = .established ↔
      inst = .firstInstance ∧ (cat = .maritime ∨ cat = .maritimeCommercial) ∧
        withinSpcDistrict = .established := by
  cases inst <;> cases cat <;> cases withinSpcDistrict <;> decide

theorem firstInstanceJurisdiction_excluded_categories (inst : TrialInstance)
    (withinSpcDistrict : FactStatus) :
    firstInstanceJurisdiction inst .criminal withinSpcDistrict = .negated ∧
      firstInstanceJurisdiction inst .otherCivil withinSpcDistrict = .negated := by
  cases inst <;> cases withinSpcDistrict <;> decide

/-- 反隐藏冲突定理：1984 年决定对第一审行政案件既未授权亦未明示排除，保留 `.undetermined`（规范空白）。 -/
theorem firstInstanceJurisdiction_administrative_gap (withinSpcDistrict : FactStatus) :
    firstInstanceJurisdiction .firstInstance .administrative withinSpcDistrict = .undetermined := by
  cases withinSpcDistrict <;> decide

/-- 第三项第二款：各海事法院管辖区域的划分，由最高人民法院规定。 -/
@[legal_model] def territorialDivisionCompetence (actor : Organ) : FactStatus :=
  FactStatus.ofBool (actor == .supremePeoplesCourt)

@[legal_model] def territorialDivisionCompetenceBinding : LegalModel (Organ → FactStatus) :=
  ⟨{ source := sourcePara9
     methods := [.literal]
     conclusion := "各海事法院管辖区域的划分权专属最高人民法院。"
     scopeNote := "仅判定管辖区域划分的规定主体，不直接建模各具体海事法院的地理管辖清单。" },
   territorialDivisionCompetence⟩

theorem territorialDivisionCompetence_iff (actor : Organ) :
    territorialDivisionCompetence actor = .established ↔ actor = .supremePeoplesCourt := by
  cases actor <;> decide

/-- 第三项第三款明列的可上诉裁判文书类型。 -/
@[legal_model, legal_non_action] inductive AppealableInstrument where
  | judgment
  | ruling
  deriving DecidableEq, Repr

@[legal_model] def appealableInstruments : List AppealableInstrument :=
  [.judgment, .ruling]

@[legal_model] def appealableInstrumentBinding : LegalModel (List AppealableInstrument) :=
  ⟨{ source := sourcePara10
     methods := [.literal]
     conclusion := "对海事法院的判决和裁定的上诉案件，由海事法院所在地的高级人民法院管辖。"
     scopeNote := "仅针对对海事法院判决和裁定提起的上诉案件，不涵盖最高人民法院提审或再审等其他程序。"
     externalFacts := ["审理上诉的法院是否属于该海事法院所在地的高级人民法院。"] },
   appealableInstruments⟩

@[legal_model] def appealableInstrumentMapping : LegalModel.EnumerationMapping appealableInstrumentBinding :=
  { entries := [("判决", [.judgment]), ("裁定", [.ruling])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 依第三项第三款判断某法院对海事法院判决或裁定的上诉案件是否具有管辖权。 -/
@[legal_model] def appellateJurisdiction (court : Organ) (inst : TrialInstance)
    (instrument : AppealableInstrument) (sameLocality : FactStatus) : FactStatus :=
  FactStatus.all
    [ .ofBool (court == .localHighPeoplesCourt)
    , .ofBool (inst == .appeal)
    , .ofBool (appealableInstruments.contains instrument)
    , sameLocality ]

@[legal_model] def appellateJurisdictionBinding :=
  LegalModel.mk appealableInstrumentBinding.reading appellateJurisdiction

theorem appellateJurisdiction_iff (court : Organ) (inst : TrialInstance)
    (instrument : AppealableInstrument) (sameLocality : FactStatus) :
    appellateJurisdiction court inst instrument sameLocality = .established ↔
      court = .localHighPeoplesCourt ∧ inst = .appeal ∧ sameLocality = .established := by
  cases court <;> cases inst <;> cases instrument <;> cases sameLocality <;> decide

/-! ## 第四项：海事法院人事“提请—任免”分轨程序 -/

/-- 第四项第一、二款明列的六类海事法院任免职务。 -/
@[legal_model, legal_non_action] inductive MaritimeCourtOffice where
  | president
  | vicePresident
  | divisionChief
  | deputyDivisionChief
  | judge
  | adjudicationCommitteeMember
  deriving DecidableEq, Repr

@[legal_model] def maritimeCourtOffices : List MaritimeCourtOffice :=
  [ .president
  , .vicePresident
  , .divisionChief
  , .deputyDivisionChief
  , .judge
  , .adjudicationCommitteeMember ]

@[legal_model] def maritimeCourtOfficeBinding : LegalModel (List MaritimeCourtOffice) :=
  ⟨{ source := sourcePara11
     methods := [.literal, .systematic]
     conclusion := "第四项明列六类海事法院职务：第一款单列海事法院院长，第二款列举副院长、庭长、副庭长、审判员和审判委员会委员。"
     scopeNote := "仅覆盖本项明列六类职务，不推定助理审判员、法官助理、书记员等其他人员的任免程序。"
     supporting := [⟨sourcePara12, .relatedProvision, "明列副院长、庭长、副庭长、审判员和审判委员会委员五类职务。"⟩]
     externalFacts := ["拟任免人员的具体职务及对应市人大常委会是否属于海事法院所在地。"] },
   maritimeCourtOffices⟩

@[legal_model] def maritimeCourtOfficeMapping : LegalModel.EnumerationMapping maritimeCourtOfficeBinding :=
  { entries :=
      [ ("海事法院院长", [.president])
      , ("海事法院副院长", [.vicePresident])
      , ("庭长", [.divisionChief])
      , ("副庭长", [.deputyDivisionChief])
      , ("审判员", [.judge])
      , ("审判委员会委员", [.adjudicationCommitteeMember]) ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第四项明列的“任免”两类人事决定行为。 -/
@[legal_model, legal_action] inductive PersonnelAction where
  | appoint
  | remove
  deriving DecidableEq, Repr

@[legal_model] def personnelActions : List PersonnelAction :=
  [.appoint, .remove]

@[legal_model] def personnelActionBinding : LegalModel (List PersonnelAction) :=
  LegalModel.mk maritimeCourtOfficeBinding.reading personnelActions

@[legal_model] def personnelActionMapping : LegalModel.EnumerationMapping personnelActionBinding :=
  { entries := [("任免", [.appoint, .remove])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def personnelActionConcepts :
    LegalModel (PersonnelAction → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  LegalModel.mk personnelActionBinding.reading
    (fun
      | .appoint => [.appoint]
      | .remove => [.remove])

/-- 第四项分轨提请主体：院长由所在地的市人大常委会主任提请，其余五类职务由海事法院院长提请。 -/
@[legal_model] def requiredNominator : MaritimeCourtOffice → Organ
  | .president => .localCityStandingCommitteeChair
  | .vicePresident
  | .divisionChief
  | .deputyDivisionChief
  | .judge
  | .adjudicationCommitteeMember => .maritimeCourtPresident

/-- 依第四项判断给定职务、任免行为、提请主体、任免机关与所在地事实是否符合法定提请任免程序。提请主体或任免机关不匹配即否定，二者均匹配且所在地未核定时才待定。 -/
@[legal_model] def personnelProcedure (office : MaritimeCourtOffice) (action : PersonnelAction)
    (nominator decidingOrgan : Organ) (sameLocality : FactStatus) : FactStatus :=
  FactStatus.all
    [ .ofBool (nominator == requiredNominator office)
    , .ofBool (decidingOrgan == .localCityStandingCommittee)
    , .ofBool (personnelActions.contains action)
    , sameLocality ]

@[legal_model] def personnelProcedureBinding :=
  LegalModel.mk maritimeCourtOfficeBinding.reading (requiredNominator, personnelProcedure)

theorem personnelProcedure_iff (office : MaritimeCourtOffice) (action : PersonnelAction)
    (nominator decidingOrgan : Organ) (sameLocality : FactStatus) :
    personnelProcedure office action nominator decidingOrgan sameLocality = .established ↔
      nominator = requiredNominator office ∧
        decidingOrgan = .localCityStandingCommittee ∧
        sameLocality = .established := by
  cases office <;> cases action <;> cases nominator <;> cases decidingOrgan <;>
    cases sameLocality <;> decide

/-- 海事法院院长不得自行提请任免海事法院院长。 -/
theorem president_cannot_nominate_president (action : PersonnelAction)
    (decidingOrgan : Organ) (sameLocality : FactStatus) :
    personnelProcedure .president action .maritimeCourtPresident decidingOrgan sameLocality = .negated := by
  cases action <;> cases decidingOrgan <;> cases sameLocality <;> decide

/-- 第四项第二款明列的五类非院长职务，不由市人大常委会主任直接提请。 -/
theorem chair_cannot_nominate_subordinate_offices (office : MaritimeCourtOffice)
    (h : office ≠ .president) (action : PersonnelAction)
    (decidingOrgan : Organ) (sameLocality : FactStatus) :
    personnelProcedure office action .localCityStandingCommitteeChair decidingOrgan sameLocality = .negated := by
  cases office with
  | president => exact absurd rfl h
  | vicePresident | divisionChief | deputyDivisionChief | judge | adjudicationCommitteeMember =>
    cases action <;> cases decidingOrgan <;> cases sameLocality <;> decide

/-- 提请主体与任免机关均匹配但所在地事实未核定时，结果保持 `.undetermined`（fail-closed）。 -/
theorem personnelProcedure_unknown_locality_undetermined (office : MaritimeCourtOffice)
    (action : PersonnelAction) :
    personnelProcedure office action (requiredNominator office) .localCityStandingCommittee .undetermined =
      .undetermined := by
  cases office <;> cases action <;> decide

/-! ## 设立与任免的三值边界 -/

theorem establishmentEligibility_negated_iff (city need : FactStatus) :
    establishmentEligibility city need = .negated ↔
      city = .negated ∨ need = .negated := by
  cases city <;> cases need <;> decide

theorem establishmentEligibility_undetermined_iff (city need : FactStatus) :
    establishmentEligibility city need = .undetermined ↔
      city ≠ .negated ∧ need ≠ .negated ∧ (city = .undetermined ∨ need = .undetermined) := by
  cases city <;> cases need <;> decide

theorem personnelProcedure_unknown_locality (office : MaritimeCourtOffice) (action : PersonnelAction)
    (nominator decidingOrgan : Organ) :
    personnelProcedure office action nominator decidingOrgan .undetermined =
      if nominator = requiredNominator office ∧ decidingOrgan = .localCityStandingCommittee
      then .undetermined else .negated := by
  cases office <;> cases action <;> cases nominator <;> cases decidingOrgan <;> decide

/-! ## 临界边界与正反例回归（匿名 `example`） -/

-- 第一项：沿海港口城市且确有需要 -> 成立；任一否定优先；无否定且有未知才待定。
example : establishmentEligibility .established .established = .established ∧
    establishmentEligibility .negated .established = .negated ∧
    establishmentEligibility .negated .undetermined = .negated ∧
    establishmentEligibility .undetermined .negated = .negated ∧
    establishmentEligibility .established .undetermined = .undetermined := by decide

-- 第一项：最高法可决定设置/变更/撤销并规定两类内部机构；所在地高院与市人大常委会均无此权。
example : courtLifecycleCompetence .supremePeoplesCourt .revoke = .established ∧
    courtLifecycleCompetence .localHighPeoplesCourt .revoke = .negated ∧
    internalOrganCompetence .supremePeoplesCourt .adjudicativeOrgan = .established ∧
    internalOrganCompetence .localCityStandingCommittee .administrativeOrgan = .negated := by decide

-- 第二项：对市人大常委会负责、受高级人民法院监督；换位则否定；相对方匹配且所在地未知则待定。
example : governanceAuthority .accountability .localCityStandingCommittee .established = .established ∧
    governanceAuthority .trialSupervision .localHighPeoplesCourt .established = .established ∧
    governanceAuthority .accountability .localHighPeoplesCourt .established = .negated ∧
    governanceAuthority .trialSupervision .localHighPeoplesCourt .undetermined = .undetermined := by decide

-- 第三项：第一审海事/海商案件在管辖区内成立，区外否定，区属未知待定；刑事与其他民事均否定；行政案件保持文本空白待定；上诉归所在地高院。
example : firstInstanceJurisdiction .firstInstance .maritime .established = .established ∧
    firstInstanceJurisdiction .firstInstance .maritimeCommercial .negated = .negated ∧
    firstInstanceJurisdiction .firstInstance .maritime .undetermined = .undetermined ∧
    firstInstanceJurisdiction .firstInstance .criminal .established = .negated ∧
    firstInstanceJurisdiction .firstInstance .otherCivil .established = .negated ∧
    firstInstanceJurisdiction .firstInstance .administrative .established = .undetermined ∧
    firstInstanceJurisdiction .appeal .maritime .established = .negated ∧
    appellateJurisdiction .localHighPeoplesCourt .appeal .judgment .established = .established ∧
    appellateJurisdiction .maritimeCourt .appeal .ruling .established = .negated := by decide

-- 第四项：院长由市人大常委会主任提请，副院长/审委会委员等由海事法院院长提请；互换提请人或非所在地市人大常委会均否定。
example : personnelProcedure .president .appoint .localCityStandingCommitteeChair .localCityStandingCommittee .established = .established ∧
    personnelProcedure .adjudicationCommitteeMember .remove .maritimeCourtPresident .localCityStandingCommittee .established = .established ∧
    personnelProcedure .president .remove .maritimeCourtPresident .localCityStandingCommittee .established = .negated ∧
    personnelProcedure .judge .appoint .localCityStandingCommitteeChair .localCityStandingCommittee .established = .negated ∧
    personnelProcedure .judge .appoint .maritimeCourtPresident .localHighPeoplesCourt .established = .negated ∧
    personnelProcedure .judge .appoint .localCityStandingCommitteeChair .localCityStandingCommittee .undetermined = .negated ∧
    personnelProcedure .judge .appoint .maritimeCourtPresident .localHighPeoplesCourt .undetermined = .negated ∧
    personnelProcedure .judge .appoint .maritimeCourtPresident .localCityStandingCommittee .undetermined = .undetermined := by decide

end CnLaw.Semantics.Constitutional.MaritimeCourts
