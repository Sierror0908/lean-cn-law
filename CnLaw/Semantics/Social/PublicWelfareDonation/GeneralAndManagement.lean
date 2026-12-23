import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Social.PublicWelfareDonation.AcceptanceAndUse
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.IndependentPowers
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国公益事业捐赠法》总则、受赠财产使用与管理成本（第1、2、3、5、6、7、8、9、17、18、23条）

对应 1999-06-28 通过、1999-09-01 施行的现行文本（`cn_06_014`，固定镜像 `lexifina/china-law@8cfb75cfc5`）。
本模块与既有 `AcceptanceAndUse.lean`（第4、10、11、12、14、15、21、28条）、`ProjectDisclosure.lean`（第13、19、20、22条）、
`CareAndAccess/Donations.lean`（第16条）及配套 `IncentivesAndLiability.lean`（第24、25、26、27、29、30、31、32条）
共同构成全法 32 条完整语义覆盖。

核心要点：
- 全部待证事实采用三值 `FactStatus`，不将未查明事实塌缩为否定；
- 第3条确认“非营利”统领全部四项公益事业范围；
- 第7条如实保留字面主体限定为“公益性社会团体”受赠财产及其增值；
- 第17条第1款采用精确整数交叉相乘校验基金会年度资助比例（零浮点近似），第17条第4款针对“不易储存、运输和超过实际需要”的“和”字建构并列双候选读法（析取 vs 严格式合取）并证出分歧；
- 第23条采用精确整数分值核验公益性社会团体工作人员工资与办公费用的来源与国家规定标准上限。
-/

namespace CnLaw.Semantics.Social.PublicWelfareDonation.GeneralAndManagement

open CnLaw CnLaw.Organization CnLaw.LegalModel
open CnLaw.Semantics.PublicWelfareDonation
open CnLaw.Semantics.Constitution.LocalOrgans
open CnLaw.Semantics.OrganizationAuthority

@[legal_auxiliary "展开三值析取的成立充要条件"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-! ## 第1条：立法目的与三方合法权益保护 -/

/-- 第1条明列的三类受保护主体。 -/
@[legal_model, legal_non_action] inductive Art1ProtectedParty where
  | donor
  | donee
  | beneficiary
  deriving DecidableEq, Repr

@[legal_model] def art1ProtectedParties : LegalModel (List Art1ProtectedParty) :=
  LegalModel.literal
    ⟨⟨.registered "cn_06_014", "1999-09-01", .ordinary 1, "1"⟩,
      "为了鼓励捐赠，规范捐赠和受赠行为，保护捐赠人、受赠人和受益人的合法权益，促进公益事业的发展，制定本法。"⟩
    "本法同时保护捐赠人、受赠人和受益人三方的合法权益，并以规范捐赠受赠行为、促进公益事业发展为目标。"
    "仅刻画总则保护对象范围与目的对齐要件，不替代具体权利义务条款。"
    [.donor, .donee, .beneficiary]

@[legal_model] def art1ProtectedPartyTerms : EnumerationMapping art1ProtectedParties :=
  art1ProtectedParties.mapAtoms
    [("捐赠人", .donor), ("受赠人", .donee), ("受益人", .beneficiary)]

/-- 第1条核验输入。 -/
@[legal_model] structure Art1PurposeCase where
  party : Option Art1ProtectedParty
  lawfulRightsClaim : FactStatus
  promotesPublicWelfare : FactStatus
  deriving DecidableEq, Repr

/-- 第1条：核验三方主体合法权益保护与公益目的对齐。 -/
@[legal_model] def art1PurposeAlignment : LegalModel (Art1PurposeCase → FactStatus) :=
  LegalModel.literal
    art1ProtectedParties.reading.source
    "三类受保护主体之一的合法权益主张且契合促进公益事业发展目的时，落入第1条总则保护导向。"
    "主体类别不明时保持未决；非法利益主张（`lawfulRightsClaim = .negated`）不受本法保护。"
    (fun c =>
      match c.party with
      | some _ => c.lawfulRightsClaim.and c.promotesPublicWelfare
      | none => .undetermined)
    (externalFacts := ["主张人属于捐赠人、受赠人或受益人之一、权益合法性及公益发展关联。"])

theorem art1_tripartite_protection_iff (p : Art1ProtectedParty) (l w : FactStatus) :
    art1PurposeAlignment.expected ⟨some p, l, w⟩ = .established ↔
      l = .established ∧ w = .established := by
  simp only [art1PurposeAlignment, LegalModel.literal, FactStatus.and_eq_established_iff]

/-- 第1条未决传播：主体不明或权益合法性未决时不塌缩为否定。 -/
theorem art1_undetermined_preserved (p : Art1ProtectedParty) (l w : FactStatus) :
    art1PurposeAlignment.expected ⟨none, l, w⟩ = .undetermined ∧
    art1PurposeAlignment.expected ⟨some p, .undetermined, .established⟩ = .undetermined := by
  exact ⟨rfl, rfl⟩

/-! ## 第2条：一般适用范围 -/

/-- 第2条明列的三类捐赠人主体。 -/
@[legal_model, legal_non_action] inductive DonorCategory where
  | naturalPerson
  | legalPerson
  | otherOrganization
  deriving DecidableEq, Repr

@[legal_model] def donorCategories : LegalModel (List DonorCategory) :=
  art1ProtectedParties.atSource
    (art1ProtectedParties.reading.source.atPosition (.ordinary 2) "1"
      "自然人、法人或者其他组织自愿无偿向依法成立的公益性社会团体和公益性非营利的事业单位捐赠财产，用于公益事业的，适用本法。")
    [.naturalPerson, .legalPerson, .otherOrganization]
    "第2条涵盖自然人、法人和其他组织三类捐赠主体。"
    "仅列出捐赠人主体类别，受赠人及公益用途要件须同条合并核验。"

@[legal_model] def donorCategoryTerms : EnumerationMapping donorCategories :=
  donorCategories.mapAtoms
    [("自然人", .naturalPerson), ("法人", .legalPerson), ("其他组织", .otherOrganization)]

/-- 第2条核验输入。 -/
@[legal_model] structure Art2ScopeCase where
  donor : Option DonorCategory
  voluntary : FactStatus
  gratuitous : FactStatus
  doneeLawfullyEstablished : FactStatus
  doneeIsQualifiedRecipient : FactStatus
  donatesProperty : FactStatus
  forPublicWelfare : FactStatus
  deriving DecidableEq, Repr

/-- 第2条：本法一般适用范围（不含第11条特别情形下的县级以上人民政府及其部门受赠扩展）。 -/
@[legal_model] def art2Applicability : LegalModel (Art2ScopeCase → FactStatus) :=
  LegalModel.literal
    donorCategories.reading.source
    "须同时满足捐赠人适格、自愿无偿、向依法成立的公益性社会团体或公益性非营利事业单位捐赠财产且用于公益事业。"
    "县级以上人民政府及其部门在自然灾害或境外捐赠人要求下受赠的特别通道由第11条另行规定，不在第2条一般主体范围内。"
    (fun c =>
      let donorOk := match c.donor with
        | some _ => .established
        | none => .undetermined
      FactStatus.all
        [donorOk, c.voluntary, c.gratuitous, c.doneeLawfullyEstablished,
         c.doneeIsQualifiedRecipient, c.donatesProperty, c.forPublicWelfare])
    (methods := [.literal, .systematic])
    (supporting := [.related recipients.reading.source "第10条界定两类常规受赠主体。"])
    (externalFacts := ["捐赠人主体类别、自愿性、无偿性、受赠人依法成立与类别资格、财产属性及公益用途。"])

theorem art2_applicability_iff (d : DonorCategory) (v g e q p w : FactStatus) :
    art2Applicability.expected ⟨some d, v, g, e, q, p, w⟩ = .established ↔
      v = .established ∧ g = .established ∧ e = .established ∧
      q = .established ∧ p = .established ∧ w = .established := by
  simp only [art2Applicability, LegalModel.literal, FactStatus.all_eq_established_iff,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, true_and]

/-- 第2条未决传播：捐赠人主体不明且其余要件成立时输出保持未决。 -/
theorem art2_undetermined_preserved :
    art2Applicability.expected ⟨none, .established, .established, .established, .established, .established, .established⟩ =
      .undetermined := by
  rfl

/-! ## 第3条：公益事业的非营利前提与四类事项 -/

/-- 第3条明列的四项公益事业事项类别（第4项保留“其他社会公共和福利事业”的开放口径）。 -/
@[legal_model, legal_non_action] inductive PublicWelfareDomain where
  | disasterPovertyDisabilityRelief
  | educationScienceCultureHealthSports
  | environmentAndPublicFacilities
  | otherSocialPublicWelfare
  deriving DecidableEq, Repr

@[legal_model] def publicWelfareDomains : LegalModel (List PublicWelfareDomain) :=
  art1ProtectedParties.atSource
    (art1ProtectedParties.reading.source.atPosition (.ordinary 3) "1"
      "本法所称公益事业是指非营利的下列事项：\n\n（一）救助灾害、救济贫困、扶助残疾人等困难的社会群体和个人的活动；\n\n（二）教育、科学、文化、卫生、体育事业；\n\n（三）环境保护、社会公共设施建设；\n\n（四）促进社会发展和进步的其他社会公共和福利事业。")
    [.disasterPovertyDisabilityRelief, .educationScienceCultureHealthSports,
     .environmentAndPublicFacilities, .otherSocialPublicWelfare]
    "四项事项均受首句“非营利的”统领；第4项保留促进社会发展和进步的其他社会公共和福利事业的开放列举。"
    "营利性教育、医疗或基础设施项目即使落入第（二）、（三）项行业类别，亦不属于本法所称公益事业。"

@[legal_model] def publicWelfareDomainTerms : EnumerationMapping publicWelfareDomains :=
  publicWelfareDomains.mapAtoms
    [("救助灾害、救济贫困、扶助残疾人等困难的社会群体和个人的活动", .disasterPovertyDisabilityRelief),
     ("教育、科学、文化、卫生、体育事业", .educationScienceCultureHealthSports),
     ("环境保护、社会公共设施建设", .environmentAndPublicFacilities),
     ("促进社会发展和进步的其他社会公共和福利事业", .otherSocialPublicWelfare)]

/-- 第3条核验输入。 -/
@[legal_model] structure Art3PublicWelfareCase where
  nonProfit : FactStatus
  domain : Option PublicWelfareDomain
  domainFactVerified : FactStatus
  deriving DecidableEq, Repr

/-- 第3条：核验事项是否属于本法所称“公益事业”（强制校验非营利要件）。 -/
@[legal_model] def art3IsPublicWelfare : LegalModel (Art3PublicWelfareCase → FactStatus) :=
  LegalModel.literal
    publicWelfareDomains.reading.source
    "非营利属性是全部四项公益事业的必要前提，须与具体事项归属事实同时核定。"
    "不替第（四）项自行创设未列明标准，待核定时返回未决。"
    (fun c =>
      let domainOk := match c.domain with
        | some _ => c.domainFactVerified
        | none => .undetermined
      c.nonProfit.and domainOk)
    (externalFacts := ["活动是否非营利、所属公益领域及该领域事实是否查实。"])

theorem art3_requires_nonprofit_across_all_domains (d : PublicWelfareDomain) (v : FactStatus) :
    art3IsPublicWelfare.expected ⟨.negated, some d, v⟩ = .negated ∧
    art3IsPublicWelfare.expected ⟨.established, some d, .established⟩ = .established := by
  exact ⟨rfl, rfl⟩

/-- 第3条全称刻画：精确区分非营利否定、领域不明未决与全部成立情形。 -/
theorem art3_full_scope_spec (c : Art3PublicWelfareCase) :
    art3IsPublicWelfare.expected c =
      c.nonProfit.and (match c.domain with | some _ => c.domainFactVerified | none => .undetermined) := by
  cases c with
  | mk np d v => cases d <;> rfl

/-! ## 第5条：捐赠财产使用三原则 -/

/-- 第5条核验输入。 -/
@[legal_model] structure Art5UseCase where
  respectsDonorWishes : FactStatus
  servesPublicWelfarePurpose : FactStatus
  divertedToOtherUse : FactStatus
  deriving DecidableEq, Repr

/-- 第5条：捐赠财产的使用应当尊重捐赠人意愿、符合公益目的，且不得挪作他用。 -/
@[legal_model] def art5UsePrinciples : LegalModel (Art5UseCase → FactStatus) :=
  LegalModel.literal
    (art1ProtectedParties.reading.source.atPosition (.ordinary 5) "1"
      "捐赠财产的使用应当尊重捐赠人的意愿，符合公益目的，不得将捐赠财产挪作他用。")
    "三项规范要求须同时满足：尊重捐赠人意愿、符合公益目的且未挪作他用。"
    "即使未订立第18条书面捐赠协议，受赠人仍须受第5条一般用途原则约束。"
    (fun c => FactStatus.all [c.respectsDonorWishes, c.servesPublicWelfarePurpose, c.divertedToOtherUse.not])
    (externalFacts := ["是否尊重捐赠人意愿、是否符合公益目的、是否存在挪作他用事实。"])

theorem art5_use_principles_iff (c : Art5UseCase) :
    art5UsePrinciples.expected c = .established ↔
      c.respectsDonorWishes = .established ∧
      c.servesPublicWelfarePurpose = .established ∧
      c.divertedToOtherUse = .negated := by
  cases c with
  | mk w p d =>
    cases d <;> simp [art5UsePrinciples, LegalModel.literal, FactStatus.all_eq_established_iff, FactStatus.not]

/-- 第5条全称刻画与三值未决传播：任一要件未决且其余两项满足时结果保持未决，不塌缩为否定。 -/
theorem art5_full_scope_spec (c : Art5UseCase) :
    art5UsePrinciples.expected c =
      FactStatus.all [c.respectsDonorWishes, c.servesPublicWelfarePurpose, c.divertedToOtherUse.not] ∧
    art5UsePrinciples.expected ⟨.undetermined, .established, .negated⟩ = .undetermined ∧
    art5UsePrinciples.expected ⟨.established, .established, .undetermined⟩ = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## 第6条：捐赠合法性与公序良俗底线 -/

/-- 第6条核验输入。 -/
@[legal_model] structure Art6LegalityCase where
  compliesWithLawsAndRegs : FactStatus
  violatesSocialMorals : FactStatus
  harmsPublicInterest : FactStatus
  harmsOtherCitizensRights : FactStatus
  deriving DecidableEq, Repr

/-- 第6条：捐赠须遵守法律法规、不违背社会公德、不损害公共利益和其他公民合法权益。 -/
@[legal_model] def art6LegalityGate : LegalModel (Art6LegalityCase → FactStatus) :=
  LegalModel.literal
    (art1ProtectedParties.reading.source.atPosition (.ordinary 6) "1"
      "捐赠应当遵守法律、法规，不得违背社会公德，不得损害公共利益和其他公民的合法权益。")
    "四项底线须全部满足；任一禁止情形确证成立即导致不符合第6条。"
    "社会公德与公共利益属开放评价标准，由外部有权判断输入，本模型不自行固化道德清单。"
    (fun c =>
      FactStatus.all
        [c.compliesWithLawsAndRegs, c.violatesSocialMorals.not,
         c.harmsPublicInterest.not, c.harmsOtherCitizensRights.not])
    (externalFacts := ["是否遵守法律法规、是否违背社会公德、是否损害公共利益、是否损害其他公民合法权益。"])

theorem art6_legality_iff (c : Art6LegalityCase) :
    art6LegalityGate.expected c = .established ↔
      c.compliesWithLawsAndRegs = .established ∧
      c.violatesSocialMorals = .negated ∧
      c.harmsPublicInterest = .negated ∧
      c.harmsOtherCitizensRights = .negated := by
  cases c with
  | mk l m p r =>
    cases m <;> cases p <;> cases r <;>
      simp [art6LegalityGate, LegalModel.literal, FactStatus.all_eq_established_iff, FactStatus.not]

/-- 第6条全称刻画与三值未决传播：任一禁止底线未决且其余要件满足时输出保持未决。 -/
theorem art6_full_scope_spec (c : Art6LegalityCase) :
    art6LegalityGate.expected c =
      FactStatus.all [c.compliesWithLawsAndRegs, c.violatesSocialMorals.not,
        c.harmsPublicInterest.not, c.harmsOtherCitizensRights.not] ∧
    art6LegalityGate.expected ⟨.established, .undetermined, .negated, .negated⟩ = .undetermined ∧
    art6LegalityGate.expected ⟨.established, .negated, .negated, .undetermined⟩ = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## 第7条：公益性社会团体受赠财产及其增值的社会公共财产保护 -/

/-- 第7条明列的三类禁止侵害行为。 -/
@[legal_model, legal_action] inductive Art7PropertyInfringement where
  | encroach
  | misappropriate
  | damage
  deriving DecidableEq, Repr

@[legal_model] def art7PropertyInfringements : LegalModel (List Art7PropertyInfringement) :=
  art1ProtectedParties.atSource
    (art1ProtectedParties.reading.source.atPosition (.ordinary 7) "1"
      "公益性社会团体受赠的财产及其增值为社会公共财产，受国家法律保护，任何单位和个人不得侵占、挪用和损毁。")
    [.encroach, .misappropriate, .damage]
    "侵占、挪用和损毁三类行为均被第7条普遍禁止，适用于任何单位和个人。"
    "共享动作映射中“损毁”暂对应抽象动作 `.takeMeasure`，具体损毁构成要件仍以本条为准。"

@[legal_model] def art7PropertyInfringementTerms : EnumerationMapping art7PropertyInfringements :=
  art7PropertyInfringements.mapAtoms
    [("侵占", .encroach), ("挪用", .misappropriate), ("损毁", .damage)]

@[legal_model] def art7PropertyInfringementActions :
    LegalModel (Art7PropertyInfringement → List Shared.ActionVocabulary.Action) :=
  art7PropertyInfringements.withExpected fun
    | .encroach => [.encroach]
    | .misappropriate => [.misappropriate]
    | .damage => [.takeMeasure]

/-- 第7条核验输入：区分受赠主体类型与财产本金/增值属性。 -/
@[legal_model] structure Art7PublicPropertyCase where
  doneeKind : Option Recipient
  isDonatedPrincipal : FactStatus
  isAppreciation : FactStatus
  encroached : FactStatus
  misappropriated : FactStatus
  damaged : FactStatus
  deriving DecidableEq

/-- 第7条核验结果：是否落入第7条字面“社会公共财产”定性，以及是否构成第7条侵害禁令违反。 -/
@[legal_model] structure Art7PublicPropertyOutcome where
  isSocialPublicPropertyUnderArt7 : FactStatus
  prohibitedInfringement : FactStatus
  deriving DecidableEq, Repr

/-- 第7条：公益性社会团体受赠的财产及其增值为社会公共财产，不得侵占、挪用和损毁。 -/
@[legal_model] def art7SocialPublicProperty :
    LegalModel (Art7PublicPropertyCase → Art7PublicPropertyOutcome) :=
  LegalModel.literal
    art7PropertyInfringements.reading.source
    "第7条字面将“社会公共财产”定性适用于公益性社会团体受赠财产及其增值（两者任一即受保护）；公益性非营利事业单位受赠财产虽不落入第7条字面主体，仍受第17条第3款与第29条保护。"
    "不从公益性非营利事业单位未列于第7条字面推出其受赠财产可被侵占或挪用。"
    (fun c =>
      let asset := c.isDonatedPrincipal.or c.isAppreciation
      let status := match c.doneeKind with
        | some .publicGroup => asset
        | some .nonprofitInstitution => .negated
        | none => .undetermined
      let act := c.encroached.or (c.misappropriated.or c.damaged)
      ⟨status, status.and act⟩)
    (externalFacts := ["受赠人是否属公益性社会团体、标的属受赠本金抑或增值、是否存在侵占挪用或损毁行为。"])

theorem art7_appreciation_protected_and_institution_literal_boundary (a : FactStatus) :
    (art7SocialPublicProperty.expected ⟨some .publicGroup, .negated, .established, .negated, a, .negated⟩) =
      ⟨.established, a⟩ ∧
    (art7SocialPublicProperty.expected ⟨some .nonprofitInstitution, .established, .established, .established, .negated, .negated⟩).isSocialPublicPropertyUnderArt7 = .negated := by
  cases a <;> decide

/-- 第7条双字段全称刻画：覆盖全部受赠主体分支、本金/增值析取及三类禁止侵害析取。 -/
theorem art7_full_outcome_spec (c : Art7PublicPropertyCase) :
    let status := match c.doneeKind with
      | some .publicGroup => c.isDonatedPrincipal.or c.isAppreciation
      | some .nonprofitInstitution => .negated
      | none => .undetermined
    art7SocialPublicProperty.expected c =
      ⟨status, status.and (c.encroached.or (c.misappropriated.or c.damaged))⟩ := by
  cases c with
  | mk dk pr ap en mi dm => cases dk <;> rfl

/-! ## 第8条：国家鼓励扶持与公开表彰事先征求意见 -/

/-- 第8条第3款明列的表彰主体。 -/
@[legal_model, legal_non_action] inductive Art8CommendationAuthority where
  | peoplesGovernment
  | relevantDepartment
  deriving DecidableEq, Repr

@[legal_model] def art8CommendationAuthorities : LegalModel (List Art8CommendationAuthority) :=
  art1ProtectedParties.atSource
    (art1ProtectedParties.reading.source.atPosition (.ordinary 8) "3"
      "对公益事业捐赠有突出贡献的自然人、法人或者其他组织，由人民政府或者有关部门予以表彰。对捐赠人进行公开表彰，应当事先征求捐赠人的意见。")
    [.peoplesGovernment, .relevantDepartment]
    "突出贡献表彰由人民政府或者有关部门实施；其中公开表彰须事先征求捐赠人意见。"
    "“突出贡献”属开放裁量标准，须由外部核定；不以非公开表彰推导出须事先征求意见的义务。"

@[legal_model] def art8CommendationAuthorityTerms : EnumerationMapping art8CommendationAuthorities :=
  art8CommendationAuthorities.mapAtoms
    [("人民政府", .peoplesGovernment), ("有关部门", .relevantDepartment)]

@[legal_model, legal_organization_use] def art8CommendationAuthorityRefs :
    OrganizationReferences art8CommendationAuthorityTerms :=
  art8CommendationAuthorityTerms.orgRefs fun
    | .peoplesGovernment => some (.organizationType localGovernmentType)
    | .relevantDepartment => none

/-- 第8条核验输入。 -/
@[legal_model] structure Art8CommendationCase where
  donor : Option DonorCategory
  outstandingContribution : FactStatus
  authority : Option Art8CommendationAuthority
  isPublicCommendation : FactStatus
  priorConsultationWithDonor : FactStatus
  deriving DecidableEq, Repr

/-- 第8条核验结果：表彰资格成立与具体表彰程序合法性（公开表彰须先征求捐赠人意见）。 -/
@[legal_model] structure Art8CommendationOutcome where
  commendationEligible : FactStatus
  commendationProcedureLawful : FactStatus
  deriving DecidableEq, Repr

/-- 第8条：鼓励公益与捐赠；突出贡献可获政府或部门表彰，公开表彰须事先征求捐赠人意见。 -/
@[legal_model] def art8EncouragementAndCommendation :
    LegalModel (Art8CommendationCase → Art8CommendationOutcome) :=
  LegalModel.literal
    art8CommendationAuthorities.reading.source
    "具备突出贡献且由人民政府或有关部门实施即符合表彰资格；若属公开表彰，还须满足事先征求捐赠人意见这一程序要件。"
    "非公开表彰不受事先征求意见程序限制；公开与否未决且未征求意见时程序合法性保持未决。"
    (fun c =>
      let donorOk := match c.donor with
        | some _ => .established
        | none => .undetermined
      let authOk := match c.authority with
        | some _ => .established
        | none => .undetermined
      let eligible := FactStatus.all [donorOk, c.outstandingContribution, authOk]
      let consultGate := match c.isPublicCommendation with
        | .established => c.priorConsultationWithDonor
        | .negated => .established
        | .undetermined =>
            match c.priorConsultationWithDonor with
            | .established => .established
            | _ => .undetermined
      ⟨eligible, eligible.and consultGate⟩)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (art1ProtectedParties.reading.source.atPosition (.ordinary 8) "1"
        "国家鼓励公益事业的发展，对公益性社会团体和公益性非营利的事业单位给予扶持和优待。")
        "第1款确立国家对两类公益受赠主体的扶持与优待导向。",
      .related (art1ProtectedParties.reading.source.atPosition (.ordinary 8) "2"
        "国家鼓励自然人、法人或者其他组织对公益事业进行捐赠。")
        "第2款确立国家鼓励各类主体捐赠的导向。"])
    (externalFacts := ["捐赠人主体类别、突出贡献认定、表彰主体、是否公开表彰及是否事先征求捐赠人意见。"])

theorem art8_public_commendation_requires_prior_consultation
    (d : DonorCategory) (a : Art8CommendationAuthority) (consult : FactStatus) :
    (art8EncouragementAndCommendation.expected ⟨some d, .established, some a, .established, consult⟩).commendationProcedureLawful = consult ∧
    (art8EncouragementAndCommendation.expected ⟨some d, .established, some a, .negated, .negated⟩).commendationProcedureLawful = .established := by
  cases d <;> cases a <;> cases consult <;> decide

/-- 第8条双字段全称刻画与三值未决传播：全称锁定表彰资格与公开表彰事前征求意见门控两项输出，公开与否未决且未征求意见时程序合法性保持未决。 -/
theorem art8_full_outcome_spec (c : Art8CommendationCase) :
    let eligible := FactStatus.all
      [(match c.donor with | some _ => .established | none => .undetermined),
       c.outstandingContribution,
       (match c.authority with | some _ => .established | none => .undetermined)]
    let consultGate := match c.isPublicCommendation with
      | .established => c.priorConsultationWithDonor
      | .negated => .established
      | .undetermined =>
          match c.priorConsultationWithDonor with
          | .established => .established
          | _ => .undetermined
    art8EncouragementAndCommendation.expected c = ⟨eligible, eligible.and consultGate⟩ ∧
    (c.donor.isSome = true → c.authority.isSome = true → c.outstandingContribution = .established →
      (art8EncouragementAndCommendation.expected
        { c with isPublicCommendation := .undetermined, priorConsultationWithDonor := .negated }).commendationProcedureLawful =
        .undetermined) := by
  refine ⟨rfl, ?_⟩
  cases c with
  | mk d oc a pub con =>
    cases d <;> cases a <;> intro hd ha hoc <;>
      simp_all [art8EncouragementAndCommendation, LegalModel.literal, FactStatus.all, FactStatus.and]

/-! ## 第9条：自由选择受赠人与有权处分的合法财产 -/

/-- 第9条核验输入。 -/
@[legal_model] structure Art9DonorPropertyCase where
  donor : Option DonorCategory
  chosenQualifiedDonee : FactStatus
  matchesDonorWishes : FactStatus
  hasRightOfDisposal : FactStatus
  isLawfulProperty : FactStatus
  deriving DecidableEq, Repr

/-- 第9条核验结果：自由择定受赠人资格与捐赠财产合法处分资格。 -/
@[legal_model] structure Art9DonorPropertyOutcome where
  validDoneeChoice : FactStatus
  qualifiedDonatedProperty : FactStatus
  deriving DecidableEq, Repr

/-- 第9条：捐赠人有权选择符合意愿的合格受赠人，且捐赠财产须为其有权处分的合法财产。 -/
@[legal_model] def art9ChoiceAndProperty :
    LegalModel (Art9DonorPropertyCase → Art9DonorPropertyOutcome) :=
  LegalModel.literal
    (art1ProtectedParties.reading.source.atPosition (.ordinary 9) "1"
      "自然人、法人或者其他组织可以选择符合其捐赠意愿的公益性社会团体和公益性非营利的事业单位进行捐赠。捐赠的财产应当是其有权处分的合法财产。")
    "捐赠财产须同时具备“有权处分”与“合法财产”两项要件，缺一不可。"
    "不替财产所有权或善意取得纠纷作出实体裁判，权属未决时输出未决。"
    (fun c =>
      let donorOk := match c.donor with
        | some _ => .established
        | none => .undetermined
      ⟨FactStatus.all [donorOk, c.chosenQualifiedDonee, c.matchesDonorWishes],
       FactStatus.all [donorOk, c.hasRightOfDisposal, c.isLawfulProperty]⟩)
    (externalFacts := ["捐赠人类别、所选受赠人资格与意愿吻合度、捐赠人处分权及财产合法性。"])

theorem art9_property_requires_disposal_and_legality (d : DonorCategory) (c w : FactStatus) :
    (art9ChoiceAndProperty.expected ⟨some d, c, w, .negated, .established⟩).qualifiedDonatedProperty = .negated ∧
    (art9ChoiceAndProperty.expected ⟨some d, c, w, .established, .negated⟩).qualifiedDonatedProperty = .negated ∧
    (art9ChoiceAndProperty.expected ⟨some d, c, w, .established, .established⟩).qualifiedDonatedProperty = .established := by
  exact ⟨rfl, rfl, rfl⟩

/-- 第9条双字段全称刻画：受赠人择定与财产合法处分资格在任意输入下各自保持完整三值语义。 -/
theorem art9_full_outcome_spec (c : Art9DonorPropertyCase) :
    let dOk := match c.donor with | some _ => .established | none => .undetermined
    art9ChoiceAndProperty.expected c =
      ⟨FactStatus.all [dOk, c.chosenQualifiedDonee, c.matchesDonorWishes],
       FactStatus.all [dOk, c.hasRightOfDisposal, c.isLawfulProperty]⟩ := by
  cases c with
  | mk d q w disp leg => cases d <;> rfl

/-! ## 第17条：受赠财产使用规则、基金会资助比例、保值增值与变卖双候选读法 -/

/-- 第17条第1至3款核验输入（含精确整数分值与正分母国家规定最低比例）。 -/
@[legal_model] structure Art17UsageCase where
  doneeKind : Option Recipient
  matchesPurpose : FactStatus
  isDisasterRelief : FactStatus
  timelyUsedForDisaster : FactStatus
  isFoundation : FactStatus
  annualSpentFen : Nat
  ratioBaseFen : Nat
  minRatioNum : Nat
  minRatioDen : Nat
  followsValuePreservationRules : FactStatus
  lawfulSafeEffective : FactStatus
  usedForOwnPublicWelfare : FactStatus
  divertedToOtherUse : FactStatus
  deriving DecidableEq

/-- 第17条第1至3款核验结果：宗旨与救灾及时性、基金会法定资助比例、保值增值合规与事业单位专用限制。 -/
@[legal_model] structure Art17UsageOutcome where
  groupPurposeAndDisasterOk : FactStatus
  foundationRatioMet : FactStatus
  valuePreservationOk : FactStatus
  institutionDedicatedUseOk : FactStatus
  deriving DecidableEq, Repr

/-- 第17条第1至3款：按受赠主体区分公益性社会团体（含基金会最低资助比例与保值增值）与公益性非营利事业单位专用义务。 -/
@[legal_model] def art17UsageAndRatio : LegalModel (Art17UsageCase → Art17UsageOutcome) :=
  LegalModel.literal
    (art1ProtectedParties.reading.source.atPosition (.ordinary 17) "1"
      "公益性社会团体应当将受赠财产用于资助符合其宗旨的活动和事业。对于接受的救助灾害的捐赠财产，应当及时用于救助活动。基金会每年用于资助公益事业的资金数额，不得低于国家规定的比例。")
    "公益性社会团体须合宗旨、救灾财产须及时使用、基金会年度资助额须满足精确整数比例 `annualSpentFen * minRatioDen ≥ ratioBaseFen * minRatioNum`（分母为 0 失败关闭为未决），并依合法安全有效原则保值增值；事业单位须用于本单位公益事业且不得挪作他用。"
    "国家规定的具体基金会支出比例数值由配套行政法规给定，本模型以精确有理数分子分母参数承接，不硬编码单一比例常数。"
    (fun c =>
      let disasterGate := match c.isDisasterRelief with
        | .established => c.timelyUsedForDisaster
        | .negated => .established
        | .undetermined =>
            match c.timelyUsedForDisaster with
            | .established => .established
            | _ => .undetermined
      let ratioCheck := match c.isFoundation with
        | .established =>
            if c.minRatioDen == 0 then .undetermined
            else FactStatus.ofBool (decide (c.annualSpentFen * c.minRatioDen ≥ c.ratioBaseFen * c.minRatioNum))
        | .negated => .established
        | .undetermined => .undetermined
      match c.doneeKind with
      | some .publicGroup =>
          ⟨c.matchesPurpose.and disasterGate,
           ratioCheck,
           c.followsValuePreservationRules.and c.lawfulSafeEffective,
           .undetermined⟩
      | some .nonprofitInstitution =>
          ⟨.undetermined, .undetermined, .undetermined,
           c.usedForOwnPublicWelfare.and c.divertedToOtherUse.not⟩
      | none => ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (art1ProtectedParties.reading.source.atPosition (.ordinary 17) "2"
        "公益性社会团体应当严格遵守国家的有关规定，按照合法、安全、有效的原则，积极实现捐赠财产的保值增值。")
        "第2款规定公益性社会团体保值增值的合规与合法安全有效三原则。",
      .related (art1ProtectedParties.reading.source.atPosition (.ordinary 17) "3"
        "公益性非营利的事业单位应当将受赠财产用于发展本单位的公益事业，不得挪作他用。")
        "第3款规定公益性非营利事业单位受赠财产的本单位公益专用义务。"])
    (assumptions := ["基金会最低资助比例以精确整数分子 `minRatioNum`、分母 `minRatioDen` 及分值金额检验，分母为 0 时失败关闭返回未决。"])
    (externalFacts := ["受赠人类型、宗旨符合度、救灾及时性、基金会身份与年度资助及基数分值、保值增值合规性。"])

theorem art17_foundation_ratio_exact_boundary :
    let base : Art17UsageCase :=
      ⟨some .publicGroup, .established, .negated, .negated, .established,
       70000, 100000, 7, 10, .established, .established, .undetermined, .undetermined⟩
    (art17UsageAndRatio.expected base).foundationRatioMet = .established ∧
    (art17UsageAndRatio.expected { base with annualSpentFen := 69999 }).foundationRatioMet = .negated ∧
    (art17UsageAndRatio.expected { base with minRatioDen := 0 }).foundationRatioMet = .undetermined := by
  decide

/-- 第17条第1至3款四字段全称刻画：全称锁定公益性社会团体分支的全部四项输出（含救灾及时性、基金会任意正分母比例与未决传播、保值增值）及事业单位、未知主体分支。 -/
theorem art17_usage_full_outcome_spec (c : Art17UsageCase) :
    let disasterGate := match c.isDisasterRelief with
      | .established => c.timelyUsedForDisaster
      | .negated => .established
      | .undetermined =>
          match c.timelyUsedForDisaster with
          | .established => .established
          | _ => .undetermined
    let ratioCheck := match c.isFoundation with
      | .established =>
          if c.minRatioDen == 0 then .undetermined
          else FactStatus.ofBool (decide (c.annualSpentFen * c.minRatioDen ≥ c.ratioBaseFen * c.minRatioNum))
      | .negated => .established
      | .undetermined => .undetermined
    art17UsageAndRatio.expected c =
      (match c.doneeKind with
        | some .publicGroup =>
            ⟨c.matchesPurpose.and disasterGate,
             ratioCheck,
             c.followsValuePreservationRules.and c.lawfulSafeEffective,
             .undetermined⟩
        | some .nonprofitInstitution =>
            ⟨.undetermined, .undetermined, .undetermined,
             c.usedForOwnPublicWelfare.and c.divertedToOtherUse.not⟩
        | none => ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩) ∧
    (c.doneeKind = some .publicGroup → c.isFoundation = .established → c.minRatioDen > 0 →
      ((art17UsageAndRatio.expected c).foundationRatioMet = .established ↔
        c.annualSpentFen * c.minRatioDen ≥ c.ratioBaseFen * c.minRatioNum)) ∧
    (c.doneeKind = some .publicGroup → c.isFoundation = .undetermined →
      (art17UsageAndRatio.expected c).foundationRatioMet = .undetermined) ∧
    (c.doneeKind = some .publicGroup → c.isFoundation = .established → c.minRatioDen = 0 →
      (art17UsageAndRatio.expected c).foundationRatioMet = .undetermined) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro hdk hfn hden
    have hne : (c.minRatioDen == 0) = false := by
      simp [Nat.ne_of_gt hden]
    simp only [art17UsageAndRatio, LegalModel.literal, hdk, hfn, hne, Bool.false_eq_true, ↓reduceIte]
    by_cases h : c.annualSpentFen * c.minRatioDen ≥ c.ratioBaseFen * c.minRatioNum <;>
      simp [h, FactStatus.ofBool]
  · intro hdk hfn; simp [art17UsageAndRatio, LegalModel.literal, hdk, hfn]
  · intro hdk hfn hden; simp [art17UsageAndRatio, LegalModel.literal, hdk, hfn, hden]

/-- 第17条第4款变卖受赠财产核验输入（含精确分值收入去向核对）。 -/
@[legal_model] structure Art17SaleCase where
  hardToStore : FactStatus
  hardToTransport : FactStatus
  exceedsActualNeed : FactStatus
  saleProceedsFen : Nat
  proceedsUsedForDonationPurposeFen : Nat
  deriving DecidableEq, Repr

/-- 第17条第4款双读法并列结果（两路均为依据条文本身构建的未核验 `unverified` 候选读法，不作“实务通说”定性，分歧定性交由法学复核队列处理）：
- `disjunctiveConditions`：目的解释析取候选读法（不易储存、不易运输或超过实际需要任一成立即可变卖）；
- `strictConjunctiveAnd`：严格按条文字面“和”字要求三项同时具备的合取候选读法。
两路均强制要求所取得的全部收入（100% 精确分值）用于捐赠目的。 -/
@[legal_model] structure Art17SaleDualOutcome where
  disjunctiveConditions : FactStatus
  strictConjunctiveAnd : FactStatus
  deriving DecidableEq, Repr

/-- 第17条第4款：变卖受赠财产条件（并列析取读法与字面“和”字合取读法）及全部收入用于捐赠目的。 -/
@[legal_model] def art17SaleOfDonatedProperty :
    LegalModel (Art17SaleCase → Art17SaleDualOutcome) :=
  LegalModel.literal
    (art1ProtectedParties.reading.source.atPosition (.ordinary 17) "4"
      "对于不易储存、运输和超过实际需要的受赠财产，受赠人可以变卖，所取得的全部收入，应当用于捐赠目的。")
    "无论采析取或字面合取条件，变卖所得全部收入均须 100% 用于捐赠目的（`proceedsUsedForDonationPurposeFen = saleProceedsFen` 且未超支）。原文“不易储存、运输和超过实际需要”的“和”字存在析取与严格合取两种文本读法，本模型并列呈现。"
    "变卖收入为 0 分时视为尚未取得可核对收入，仅将收入去向核对子条件 `proceedsOk` 置为未决（在否定优先合取下，若前置变卖条件已否定，两读法最终输出仍为否定）；两读法依据仅为条文本身且均处于未核验状态，不预设任一读法为实务通说，分歧送交仓库法学复核队列（Project #1）由法学复核定性。"
    (fun c =>
      let proceedsOk :=
        if c.saleProceedsFen == 0 then .undetermined
        else FactStatus.ofBool (decide (c.proceedsUsedForDonationPurposeFen == c.saleProceedsFen))
      let disj := c.hardToStore.or (c.hardToTransport.or c.exceedsActualNeed)
      let conj := FactStatus.all [c.hardToStore, c.hardToTransport, c.exceedsActualNeed]
      ⟨disj.and proceedsOk, conj.and proceedsOk⟩)
    (methods := [.literal, .purposive])
    (assumptions := ["全部收入以精确整数分值校验 `proceedsUsedForDonationPurposeFen = saleProceedsFen`，`saleProceedsFen = 0` 仅使收入核对子条件 `proceedsOk` 失败关闭为未决。"])
    (externalFacts := ["财产是否不易储存、不易运输或超过实际需要，以及变卖实得收入与实际用于捐赠目的金额。"])

@[legal_auxiliary "第17条第4款双读法对照的共同适用域：存在正额变卖收入且全额用于捐赠目的"]
private def art17SaleCommonDomain (c : Art17SaleCase) : Prop :=
  c.saleProceedsFen > 0 ∧ c.proceedsUsedForDonationPurposeFen = c.saleProceedsFen

/-- 第17条第4款析取读法候选（`unverified`，待法学复核）。 -/
@[legal_model] def art17SaleDisjunctiveCandidate : Interpretation.Candidate Art17SaleCase :=
  { id := "cn_06_014-art17p4-disjunctive-sale-grounds"
    provisionId := "cn_06_014:17.4"
    methods := [.purposive]
    basis :=
      { kind := .statutoryText
        sourceTitle := "《公益事业捐赠法》第17条第4款“不易储存、运输和超过实际需要”的析取读法"
        effectiveDate := some 19990901
        scopeNote := "目的解释析取候选读法（满足任一情形即可变卖）；依据仅为条文本身，证据状态为未核验，不作实务通说定性，分歧交由法学复核队列（Project #1）裁断。" }
    status := .unverified
    applies := art17SaleCommonDomain
    holds := fun c => (art17SaleOfDonatedProperty.expected c).disjunctiveConditions = .established }

@[legal_model] def art17SaleDisjunctiveBinding :
    LegalModel (Interpretation.Candidate Art17SaleCase) :=
  art17SaleOfDonatedProperty.withExpected art17SaleDisjunctiveCandidate

/-- 第17条第4款严格字面合取读法候选（`unverified`，待法学复核）。 -/
@[legal_model] def art17SaleConjunctiveCandidate : Interpretation.Candidate Art17SaleCase :=
  { id := "cn_06_014-art17p4-strict-conjunctive-and"
    provisionId := "cn_06_014:17.4"
    methods := [.literal]
    basis :=
      { kind := .statutoryText
        sourceTitle := "《公益事业捐赠法》第17条第4款字面“和”字严格合取读法"
        effectiveDate := some 19990901
        scopeNote := "严格字面合取候选读法（须同时具备不易储存、不易运输与超过实际需要）；依据仅为条文本身，证据状态为未核验，分歧交由法学复核队列（Project #1）裁断。" }
    status := .unverified
    applies := art17SaleCommonDomain
    holds := fun c => (art17SaleOfDonatedProperty.expected c).strictConjunctiveAnd = .established }

@[legal_model] def art17SaleConjunctiveBinding :
    LegalModel (Interpretation.Candidate Art17SaleCase) :=
  art17SaleOfDonatedProperty.withExpected art17SaleConjunctiveCandidate

/-- 第17条第4款分歧证明：例如易腐救灾物资（不易储存但未超过实际需要），析取读法允许变卖而严格“和”字合取读法禁止。 -/
theorem art17_sale_disjunctive_vs_conjunctive_disagree :
    Interpretation.DisagreeOn art17SaleCommonDomain
      art17SaleDisjunctiveCandidate.holds art17SaleConjunctiveCandidate.holds := by
  refine ⟨⟨.established, .negated, .negated, 50000, 50000⟩, ⟨by decide, rfl⟩,
    Or.inl ⟨rfl, by intro h; cases h⟩⟩

/-- 即使在析取读法下，只要截留 1 分变卖收入未用于捐赠目的，即违反第17条第4款。 -/
theorem art17_sale_partial_proceeds_fails :
    art17SaleOfDonatedProperty.expected ⟨.established, .established, .established, 10000, 9999⟩ =
      ⟨.negated, .negated⟩ := by
  decide

/-- 变卖收入与用于捐赠目的金额均为 0 分时仅 `proceedsOk` 未决；若三项前置变卖条件均为否，在否定优先合取下两读法最终输出均为否定。 -/
theorem art17_sale_zero_proceeds_negated_grounds :
    art17SaleOfDonatedProperty.expected ⟨.negated, .negated, .negated, 0, 0⟩ =
      ⟨.negated, .negated⟩ := by
  decide

/-- 第17条第4款双读法全称刻画与精确分歧域定理：全称锁定任意变卖收入（含收入为 0 时仅收入核对子条件 `proceedsOk` 未决，前置条件全否时仍输出否定）及两读法输出，并在共同域内精确刻画分歧条件。 -/
theorem art17_sale_exact_disagreement_domain (c : Art17SaleCase) :
    let proceedsOk :=
      if c.saleProceedsFen == 0 then .undetermined
      else FactStatus.ofBool (decide (c.proceedsUsedForDonationPurposeFen == c.saleProceedsFen))
    art17SaleOfDonatedProperty.expected c =
      ⟨(c.hardToStore.or (c.hardToTransport.or c.exceedsActualNeed)).and proceedsOk,
       (FactStatus.all [c.hardToStore, c.hardToTransport, c.exceedsActualNeed]).and proceedsOk⟩ ∧
    (c.saleProceedsFen = 0 →
      c.hardToStore = .established → c.hardToTransport = .established → c.exceedsActualNeed = .established →
      art17SaleOfDonatedProperty.expected c = ⟨.undetermined, .undetermined⟩) ∧
    (c.saleProceedsFen = 0 →
      c.hardToStore = .negated → c.hardToTransport = .negated → c.exceedsActualNeed = .negated →
      art17SaleOfDonatedProperty.expected c = ⟨.negated, .negated⟩) ∧
    (art17SaleCommonDomain c →
      (art17SaleDisjunctiveCandidate.holds c ↔
        c.hardToStore = .established ∨ c.hardToTransport = .established ∨ c.exceedsActualNeed = .established) ∧
      (art17SaleConjunctiveCandidate.holds c ↔
        c.hardToStore = .established ∧ c.hardToTransport = .established ∧ c.exceedsActualNeed = .established)) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro h0 h1 h2 h3
    simp [art17SaleOfDonatedProperty, LegalModel.literal, h0, h1, h2, h3, FactStatus.all, FactStatus.and, FactStatus.or]
  · intro h0 h1 h2 h3
    simp [art17SaleOfDonatedProperty, LegalModel.literal, h0, h1, h2, h3, FactStatus.all, FactStatus.and, FactStatus.or]
  · intro hc
    rcases hc with ⟨hpos, heq⟩
    have hne : (c.saleProceedsFen == 0) = false := by simp [Nat.ne_of_gt hpos]
    have hmatch : (c.proceedsUsedForDonationPurposeFen == c.saleProceedsFen) = true := by simp [heq]
    simp only [art17SaleDisjunctiveCandidate, art17SaleConjunctiveCandidate,
      art17SaleOfDonatedProperty, LegalModel.literal, hne, hmatch, Bool.false_eq_true, ↓reduceIte,
      decide_true, FactStatus.ofBool, FactStatus.and_eq_established_iff,
      FactStatus.all_eq_established_iff, or_eq_established_iff, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, and_true, and_self]

/-! ## 第18条：协议约定用途约束与变更用途双重要件（全三值建模） -/

/-- 第18条核验输入。 -/
@[legal_model] structure Art18AgreementUseCase where
  hasDonationAgreement : FactStatus
  usedAsAgreed : FactStatus
  changedPurpose : FactStatus
  genuinelyNecessary : FactStatus
  donorConsented : FactStatus
  deriving DecidableEq, Repr

/-- 第18条：订立捐赠协议的，须按约使用；确需改变用途的，须同时具备“确需改变”与“征得捐赠人同意”。 -/
@[legal_model] def art18AgreementPurpose : LegalModel (Art18AgreementUseCase → FactStatus) :=
  LegalModel.literal
    (art1ProtectedParties.reading.source.atPosition (.ordinary 18) "1"
      "受赠人与捐赠人订立了捐赠协议的，应当按照协议约定的用途使用捐赠财产，不得擅自改变捐赠财产的用途。如果确需改变用途的，应当征得捐赠人的同意。")
    "在存在捐赠协议的前提下：未改变用途时核对按约使用；改变用途时必须同时满足“确需改变”与“征得捐赠人同意”，单独同意或单独必要均不足。"
    "无捐赠协议时第18条不适用（返回未决），受赠人仍受第5条与第17条用途限制约束；是否触及第28条行政责令改正由 `AcceptanceAndUse.lean` 另核。"
    (fun c =>
      match c.hasDonationAgreement with
      | .established =>
          match c.changedPurpose with
          | .negated => c.usedAsAgreed
          | .established => c.genuinelyNecessary.and c.donorConsented
          | .undetermined => .undetermined
      | .negated => .undetermined
      | .undetermined => .undetermined)
    (externalFacts := ["是否订立捐赠协议、是否按约定用途使用、是否改变用途、是否确需改变及是否征得捐赠人同意。"])

theorem art18_change_requires_both_necessity_and_consent (u : FactStatus) :
    art18AgreementPurpose.expected ⟨.established, u, .established, .negated, .established⟩ = .negated ∧
    art18AgreementPurpose.expected ⟨.established, u, .established, .established, .negated⟩ = .negated ∧
    art18AgreementPurpose.expected ⟨.established, u, .established, .established, .established⟩ = .established ∧
    art18AgreementPurpose.expected ⟨.established, u, .established, .established, .undetermined⟩ = .undetermined := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 第18条全称刻画：完整覆盖有协议/无协议/协议未决与是否改变用途全部组合（含 `changedPurpose = .undetermined → .undetermined`）。 -/
theorem art18_full_scope_spec (c : Art18AgreementUseCase) :
    art18AgreementPurpose.expected c =
      (match c.hasDonationAgreement with
        | .established =>
            match c.changedPurpose with
            | .negated => c.usedAsAgreed
            | .established => c.genuinelyNecessary.and c.donorConsented
            | .undetermined => .undetermined
        | .negated => .undetermined
        | .undetermined => .undetermined) ∧
    (art18AgreementPurpose.expected c = .established ↔
      c.hasDonationAgreement = .established ∧
      ((c.changedPurpose = .negated ∧ c.usedAsAgreed = .established) ∨
       (c.changedPurpose = .established ∧ c.genuinelyNecessary = .established ∧ c.donorConsented = .established))) ∧
    (c.hasDonationAgreement = .established → c.changedPurpose = .undetermined →
      art18AgreementPurpose.expected c = .undetermined) ∧
    (c.hasDonationAgreement ≠ .established → art18AgreementPurpose.expected c = .undetermined) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · cases c with
    | mk ag u ch n con =>
      cases ag <;> cases u <;> cases ch <;> cases n <;> cases con <;>
        simp [art18AgreementPurpose, LegalModel.literal, FactStatus.and]
  · intro hag hch; simp [art18AgreementPurpose, LegalModel.literal, hag, hch]
  · intro hne
    cases hag : c.hasDonationAgreement with
    | established => exact absurd hag hne
    | negated => simp [art18AgreementPurpose, LegalModel.literal, hag]
    | undetermined => simp [art18AgreementPurpose, LegalModel.literal, hag]

/-! ## 第23条：公益性社会团体管理成本、利息等收入来源与国家规定标准上限 -/

/-- 第23条核验输入（采用精确整数分值与正分母上限比例）。 -/
@[legal_model] structure Art23AdminCostCase where
  doneeKind : Option Recipient
  practicedEconomy : FactStatus
  drawnFromInterestOrOtherIncome : FactStatus
  staffWagesFen : Nat
  officeExpensesFen : Nat
  capBaseFen : Nat
  maxRatioNum : Nat
  maxRatioDen : Nat
  deriving DecidableEq

/-- 第23条：公益性社会团体须厉行节约，工作人员工资与办公费用须从利息等收入中按国家规定标准开支。 -/
@[legal_model] def art23AdminCostControl : LegalModel (Art23AdminCostCase → FactStatus) :=
  LegalModel.literal
    (art1ProtectedParties.reading.source.atPosition (.ordinary 23) "1"
      "公益性社会团体应当厉行节约，降低管理成本，工作人员的工资和办公费用从利息等收入中按照国家规定的标准开支。")
    "本条适用于公益性社会团体，要求同时满足：厉行节约、工资与办公费出自利息等收入、且两者之和不超过国家规定标准上限 `(staffWagesFen + officeExpensesFen) * maxRatioDen ≤ capBaseFen * maxRatioNum`。"
    "公益性非营利事业单位不直接落入本条字面主体（返回未决）；比例分母为 0 时仅将比例核对子条件 `withinCap` 失败关闭为未决（在否定优先合取下，若厉行节约或利息等收入来源要件已否定，整体输出仍为否定）。"
    (fun c =>
      match c.doneeKind with
      | some .publicGroup =>
          let withinCap :=
            if c.maxRatioDen == 0 then .undetermined
            else FactStatus.ofBool
              (decide ((c.staffWagesFen + c.officeExpensesFen) * c.maxRatioDen ≤
                c.capBaseFen * c.maxRatioNum))
          FactStatus.all [c.practicedEconomy, c.drawnFromInterestOrOtherIncome, withinCap]
      | some .nonprofitInstitution => .undetermined
      | none => .undetermined)
    (assumptions := ["国家规定标准上限以精确整数分子 `maxRatioNum`、分母 `maxRatioDen` 与基数分值 `capBaseFen` 表达，杜绝浮点误差；`maxRatioDen = 0` 仅令比例核对子条件 `withinCap` 失败关闭为未决。"])
    (externalFacts := ["受赠人是否属公益性社会团体、是否厉行节约、是否出自利息等收入以及工资、办公费与标准上限分值。"])

theorem art23_admin_cost_exact_cap_and_source :
    let base : Art23AdminCostCase :=
      ⟨some .publicGroup, .established, .established, 6000, 4000, 100000, 1, 10⟩
    art23AdminCostControl.expected base = .established ∧
    art23AdminCostControl.expected { base with officeExpensesFen := 4001 } = .negated ∧
    art23AdminCostControl.expected { base with drawnFromInterestOrOtherIncome := .negated } = .negated ∧
    art23AdminCostControl.expected { base with maxRatioDen := 0 } = .undetermined ∧
    art23AdminCostControl.expected
      { base with drawnFromInterestOrOtherIncome := .negated, maxRatioDen := 0 } = .negated := by
  decide

/-- 第23条全称刻画：全称锁定公益性社会团体任意分值与上限比例（含分母为 0 时仅比例核对子条件 `withinCap` 失败关闭为未决、其余要件否定时整体仍返回否定）及非社会团体返回未决。 -/
theorem art23_full_scope_spec (c : Art23AdminCostCase) :
    art23AdminCostControl.expected c =
      (match c.doneeKind with
        | some .publicGroup =>
            let withinCap :=
              if c.maxRatioDen == 0 then .undetermined
              else FactStatus.ofBool
                (decide ((c.staffWagesFen + c.officeExpensesFen) * c.maxRatioDen ≤
                  c.capBaseFen * c.maxRatioNum))
            FactStatus.all [c.practicedEconomy, c.drawnFromInterestOrOtherIncome, withinCap]
        | some .nonprofitInstitution => .undetermined
        | none => .undetermined) ∧
    (c.doneeKind = some .publicGroup → c.maxRatioDen > 0 →
      (art23AdminCostControl.expected c = .established ↔
        c.practicedEconomy = .established ∧
        c.drawnFromInterestOrOtherIncome = .established ∧
        (c.staffWagesFen + c.officeExpensesFen) * c.maxRatioDen ≤ c.capBaseFen * c.maxRatioNum)) ∧
    (c.doneeKind = some .publicGroup → c.maxRatioDen = 0 →
      c.practicedEconomy = .established → c.drawnFromInterestOrOtherIncome = .established →
      art23AdminCostControl.expected c = .undetermined) ∧
    (c.doneeKind = some .publicGroup → c.maxRatioDen = 0 →
      (c.practicedEconomy = .negated ∨ c.drawnFromInterestOrOtherIncome = .negated) →
      art23AdminCostControl.expected c = .negated) ∧
    (c.doneeKind ≠ some .publicGroup → art23AdminCostControl.expected c = .undetermined) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro hdk hden
    have hne : (c.maxRatioDen == 0) = false := by simp [Nat.ne_of_gt hden]
    simp only [art23AdminCostControl, LegalModel.literal, hdk, hne, Bool.false_eq_true, ↓reduceIte,
      FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    by_cases h : (c.staffWagesFen + c.officeExpensesFen) * c.maxRatioDen ≤ c.capBaseFen * c.maxRatioNum <;>
      simp [h, FactStatus.ofBool]
  · intro hdk hden hp hd
    simp [art23AdminCostControl, LegalModel.literal, hdk, hden, hp, hd, FactStatus.all, FactStatus.and]
  · intro hdk hden hneg
    rcases hneg with hp | hd
    · simp [art23AdminCostControl, LegalModel.literal, hdk, hden, hp, FactStatus.all, FactStatus.and]
    · cases hp : c.practicedEconomy <;>
        simp [art23AdminCostControl, LegalModel.literal, hdk, hden, hp, hd, FactStatus.all, FactStatus.and]
  · intro hne
    cases hdk : c.doneeKind with
    | none => simp [art23AdminCostControl, LegalModel.literal, hdk]
    | some r =>
      cases r with
      | publicGroup => exact absurd hdk hne
      | nonprofitInstitution => simp [art23AdminCostControl, LegalModel.literal, hdk]

example :
    [art1ProtectedParties.reading.source, donorCategories.reading.source,
     publicWelfareDomains.reading.source, art5UsePrinciples.reading.source,
     art6LegalityGate.reading.source, art7PropertyInfringements.reading.source,
     art8CommendationAuthorities.reading.source, art9ChoiceAndProperty.reading.source,
     art17UsageAndRatio.reading.source, art17SaleOfDonatedProperty.reading.source,
     art18AgreementPurpose.reading.source, art23AdminCostControl.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(.ordinary 1, "1"), (.ordinary 2, "1"), (.ordinary 3, "1"), (.ordinary 5, "1"),
     (.ordinary 6, "1"), (.ordinary 7, "1"), (.ordinary 8, "3"), (.ordinary 9, "1"),
     (.ordinary 17, "1"), (.ordinary 17, "4"), (.ordinary 18, "1"), (.ordinary 23, "1")] := rfl

end CnLaw.Semantics.Social.PublicWelfareDonation.GeneralAndManagement
