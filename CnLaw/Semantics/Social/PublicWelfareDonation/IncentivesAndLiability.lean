import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Social.PublicWelfareDonation.GeneralAndManagement
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国公益事业捐赠法》优惠措施、法律责任与附则（第24、25、26、27、29、30、31、32条）

对应 1999-06-28 通过、1999-09-01 施行的现行文本（`cn_06_014`，固定镜像 `lexifina/china-law@8cfb75cfc5`）。
本模块覆盖全法其余 8 条：
- 第24、25条：企业所得税与个人所得税优惠，并证出第2条捐赠主体（自然人、法人、其他组织）与第24—25条税优主体（公司和其他企业 / 自然人和个体工商户）的覆盖边界（非企业法人及非企业其他组织不在两条款字面之列）；
- 第26条：境外捐赠公益物资减免进口关税和进口环节增值税，并显式对照第11条（境外捐赠人向县级以上人民政府及其部门捐赠）与第26条字面受赠主体限定（仅公益性社会团体和公益性非营利事业单位）；
- 第27条：当地人民政府对捐赠工程项目的支持与优惠；
- 第29条：挪用、侵占、贪污捐赠款物的县级以上部门责令退还与罚款、单位处理、刑责及第2款追回款物须用于原捐赠目的；
- 第30条：捐赠活动中逃汇骗购外汇、偷税逃税、走私及擅自处置减免税进口物资四类违法行为，并针对第（四）项“未经海关许可并且未补缴应缴税额”的“并且”并列建构字面合取与海关监管析取双候选读法（`Interpretation.Candidate`）并证出分歧；
- 第31条：受赠单位工作人员滥用职权、玩忽职守、徇私舞弊致使捐赠财产造成重大损失的责任；
- 第32条：1999-09-01 施行日期边界（采用 `TimePeriod.Ymd` 精确公历核对）。
-/

namespace CnLaw.Semantics.Social.PublicWelfareDonation.IncentivesAndLiability

open CnLaw CnLaw.Organization CnLaw.LegalModel CnLaw.TimePeriod
open CnLaw.Semantics.PublicWelfareDonation
open CnLaw.Semantics.Social.PublicWelfareDonation.GeneralAndManagement
open CnLaw.Semantics.Constitution.LocalOrgans
open CnLaw.Semantics.OrganizationAuthority

@[legal_auxiliary "展开三值析取的成立充要条件"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-! ## 第24、25条：企业所得税优惠、个人所得税优惠与捐赠人税优主体边界 -/

/-- 第24、25条及第2条跨条对照所区分的捐赠主体税法类别。 -/
@[legal_model, legal_non_action] inductive Art24Art25TaxDonorKind where
  | company
  | otherEnterprise
  | naturalPerson
  | individualBusiness
  | nonEnterpriseOrgOrLegalPerson
  deriving DecidableEq, Repr

@[legal_model] def art24EnterpriseDonors : LegalModel (List Art24Art25TaxDonorKind) :=
  LegalModel.literal
    ⟨⟨.registered "cn_06_014", "1999-09-01", .ordinary 24, "1"⟩,
      "公司和其他企业依照本法的规定捐赠财产用于公益事业，依照法律、行政法规的规定享受企业所得税方面的优惠。"⟩
    "第24条企业所得税优惠字面主体为公司和其他企业。"
    "自然人、个体工商户及非企业法人/其他组织不在第24条字面范围内。"
    [.company, .otherEnterprise]

@[legal_model] def art24EnterpriseDonorTerms : EnumerationMapping art24EnterpriseDonors :=
  art24EnterpriseDonors.mapAtoms [("公司", .company), ("其他企业", .otherEnterprise)]

@[legal_model] def art25IndividualDonors : LegalModel (List Art24Art25TaxDonorKind) :=
  art24EnterpriseDonors.atSource
    (art24EnterpriseDonors.reading.source.atPosition (.ordinary 25) "1"
      "自然人和个体工商户依照本法的规定捐赠财产用于公益事业，依照法律、行政法规的规定享受个人所得税方面的优惠。")
    [.naturalPerson, .individualBusiness]
    "第25条个人所得税优惠字面主体为自然人和个体工商户。"
    "企业及非企业法人/其他组织不在第25条字面范围内。"

@[legal_model] def art25IndividualDonorTerms : EnumerationMapping art25IndividualDonors :=
  art25IndividualDonors.mapAtoms [("自然人", .naturalPerson), ("个体工商户", .individualBusiness)]

@[legal_model] def art24Art25ResidualDonor : LegalModel (List Art24Art25TaxDonorKind) :=
  art24EnterpriseDonors.atSource
    (art24EnterpriseDonors.reading.source.atPosition (.ordinary 2) "1"
      "自然人、法人或者其他组织自愿无偿向依法成立的公益性社会团体和公益性非营利的事业单位捐赠财产，用于公益事业的，适用本法。")
    [.nonEnterpriseOrgOrLegalPerson]
    "第2条允许法人或其他组织捐赠，其中非企业法人与非企业其他组织既非第24条企业亦非第25条自然人/个体工商户。"
    "此分类用于精确呈现第2条与第24—25条的主体边界，不代表该类主体在单行税法下必然无优惠。"

@[legal_model] def art24Art25ResidualDonorTerms : EnumerationMapping art24Art25ResidualDonor :=
  art24Art25ResidualDonor.mapSingle "其他组织"

/-- 第24、25条税优核验输入。 -/
@[legal_model] structure Art24Art25TaxCase where
  donorKind : Option Art24Art25TaxDonorKind
  donatedUnderThisLaw : FactStatus
  forPublicWelfare : FactStatus
  meetsTaxStatuteConditions : FactStatus
  deriving DecidableEq, Repr

/-- 第24条企业所得税优惠判定。 -/
@[legal_model] def art24EnterpriseTaxRelief : LegalModel (Art24Art25TaxCase → FactStatus) :=
  LegalModel.literal
    art24EnterpriseDonors.reading.source
    "公司和其他企业依法捐赠用于公益事业且符合税收法律、行政法规规定的，享受企业所得税优惠。"
    "具体扣除比例与结转年限以企业所得税法及实施条例为准。"
    (fun c =>
      let core := FactStatus.all [c.donatedUnderThisLaw, c.forPublicWelfare, c.meetsTaxStatuteConditions]
      match c.donorKind with
      | some .company | some .otherEnterprise => core
      | some .naturalPerson | some .individualBusiness | some .nonEnterpriseOrgOrLegalPerson => .negated
      | none => .undetermined)
    (externalFacts := ["捐赠主体税法类别、是否依本法捐赠、公益用途及税收法律法规条件。"])

/-- 第25条个人所得税优惠判定。 -/
@[legal_model] def art25IndividualTaxRelief : LegalModel (Art24Art25TaxCase → FactStatus) :=
  LegalModel.literal
    art25IndividualDonors.reading.source
    "自然人和个体工商户依法捐赠用于公益事业且符合税收法律、行政法规规定的，享受个人所得税优惠。"
    "具体扣除比例以个人所得税法及实施条例为准。"
    (fun c =>
      let core := FactStatus.all [c.donatedUnderThisLaw, c.forPublicWelfare, c.meetsTaxStatuteConditions]
      match c.donorKind with
      | some .naturalPerson | some .individualBusiness => core
      | some .company | some .otherEnterprise | some .nonEnterpriseOrgOrLegalPerson => .negated
      | none => .undetermined)
    (externalFacts := ["捐赠主体税法类别、是否依本法捐赠、公益用途及税收法律法规条件。"])

/-- 第24条企业所得税优惠充要条件（公司或其他企业依法公益捐赠且符合税收法规）。 -/
theorem art24_enterprise_tax_relief_iff (c : Art24Art25TaxCase) :
    art24EnterpriseTaxRelief.expected c = .established ↔
      (c.donorKind = some .company ∨ c.donorKind = some .otherEnterprise) ∧
      c.donatedUnderThisLaw = .established ∧
      c.forPublicWelfare = .established ∧
      c.meetsTaxStatuteConditions = .established := by
  cases c with
  | mk k d w t =>
    cases k with
    | none => simp [art24EnterpriseTaxRelief, LegalModel.literal]
    | some k =>
      cases k <;> simp [art24EnterpriseTaxRelief, LegalModel.literal,
        FactStatus.all_eq_established_iff]

/-- 第25条个人所得税优惠充要条件（自然人或个体工商户依法公益捐赠且符合税收法规）。 -/
theorem art25_individual_tax_relief_iff (c : Art24Art25TaxCase) :
    art25IndividualTaxRelief.expected c = .established ↔
      (c.donorKind = some .naturalPerson ∨ c.donorKind = some .individualBusiness) ∧
      c.donatedUnderThisLaw = .established ∧
      c.forPublicWelfare = .established ∧
      c.meetsTaxStatuteConditions = .established := by
  cases c with
  | mk k d w t =>
    cases k with
    | none => simp [art25IndividualTaxRelief, LegalModel.literal]
    | some k =>
      cases k <;> simp [art25IndividualTaxRelief, LegalModel.literal,
        FactStatus.all_eq_established_iff]

/-- 第24条与第25条互斥，且非企业法人/其他组织两项均不落入字面范围（税种主体划分留白）。 -/
theorem art24_art25_disjoint_and_non_enterprise_boundary (k : Art24Art25TaxDonorKind) :
    let base : Art24Art25TaxCase := ⟨some k, .established, .established, .established⟩
    ¬ (art24EnterpriseTaxRelief.expected base = .established ∧
       art25IndividualTaxRelief.expected base = .established) ∧
    (art24EnterpriseTaxRelief.expected ⟨some .nonEnterpriseOrgOrLegalPerson, .established, .established, .established⟩ = .negated ∧
     art25IndividualTaxRelief.expected ⟨some .nonEnterpriseOrgOrLegalPerson, .established, .established, .established⟩ = .negated) := by
  cases k <;> decide

/-- 第24、25条三值未决传播：捐赠主体不明时两项税优判定均保持未决。 -/
theorem art24_art25_undetermined_preserved (d w t : FactStatus) :
    art24EnterpriseTaxRelief.expected ⟨none, d, w, t⟩ = .undetermined ∧
    art25IndividualTaxRelief.expected ⟨none, d, w, t⟩ = .undetermined := by
  exact ⟨rfl, rfl⟩

/-! ## 第26条：境外公益捐赠物资进口关税和进口环节增值税减免（对照第11条政府受赠边界） -/

/-- 第26条对照第11条所区分的受赠主体路径。 -/
@[legal_model, legal_non_action] inductive Art26RecipientTrack where
  | publicGroup
  | nonprofitInstitution
  | countyOrAboveGovUnderArt11
  deriving DecidableEq, Repr

@[legal_model] def art26RecipientTracks : LegalModel (List Art26RecipientTrack) :=
  art24EnterpriseDonors.atSource
    (art24EnterpriseDonors.reading.source.atPosition (.ordinary 26) "1"
      "境外向公益性社会团体和公益性非营利的事业单位捐赠的用于公益事业的物资，依照法律、行政法规的规定减征或者免征进口关税和进口环节的增值税。")
    [.publicGroup, .nonprofitInstitution, .countyOrAboveGovUnderArt11]
    "第26条字面受赠主体为公益性社会团体和公益性非营利事业单位；另据第11条纳入县级以上人民政府及其部门以呈现跨条对照边界。"
    "第11条政府受赠路径是否享有同等进口免税须另查海关单行法规或经第11条第2款转交，不能直接从第26条字面推出。"
    (supporting := [.related acceptance.reading.source
      "第11条第1款允许境外捐赠人要求县级以上人民政府及其部门作为受赠人。"])

@[legal_model] def art26RecipientTrackTerms : EnumerationMapping art26RecipientTracks :=
  art26RecipientTracks.mapAtoms
    [("公益性社会团体", .publicGroup),
     ("公益性非营利的事业单位", .nonprofitInstitution),
     ("县级以上人民政府及其部门", .countyOrAboveGovUnderArt11)]

/-- 第26条核验输入。 -/
@[legal_model] structure Art26ImportTaxCase where
  fromOverseas : FactStatus
  recipientTrack : Option Art26RecipientTrack
  isMaterialGoods : FactStatus
  forPublicWelfare : FactStatus
  meetsCustomsAndTaxStatutes : FactStatus
  deriving DecidableEq, Repr

/-- 第26条：境外向两类公益受赠组织捐赠公益物资减免进口关税和进口环节增值税。 -/
@[legal_model] def art26ImportTaxRelief : LegalModel (Art26ImportTaxCase → FactStatus) :=
  LegalModel.literal
    art26RecipientTracks.reading.source
    "须同时具备境外捐赠、受赠人为公益性社会团体或公益性非营利事业单位、标的为物资、用于公益事业及符合法律行政法规规定五要件。"
    "现金汇款不属“物资”；境外直接捐赠给县级以上政府部门（第11条）不落入第26条字面受赠主体清单，须另核单行海关免税规定或转交安排。"
    (fun c =>
      let recipientOk := match c.recipientTrack with
        | some .publicGroup | some .nonprofitInstitution => .established
        | some .countyOrAboveGovUnderArt11 => .negated
        | none => .undetermined
      FactStatus.all
        [c.fromOverseas, recipientOk, c.isMaterialGoods, c.forPublicWelfare,
         c.meetsCustomsAndTaxStatutes])
    (methods := [.literal, .systematic])
    (supporting := art26RecipientTracks.reading.supporting)
    (externalFacts := ["境外来源、受赠主体类型、是否属物资、公益用途及法律行政法规减免条件。"])

theorem art26_goods_and_art11_gov_boundary :
    art26ImportTaxRelief.expected ⟨.established, some .publicGroup, .established, .established, .established⟩ = .established ∧
    art26ImportTaxRelief.expected ⟨.established, some .publicGroup, .negated, .established, .established⟩ = .negated ∧
    art26ImportTaxRelief.expected ⟨.established, some .countyOrAboveGovUnderArt11, .established, .established, .established⟩ = .negated := by
  decide

/-- 第26条全称充要刻画与未决传播：覆盖全部受赠路径及五项要件，受赠路径不明且其余要件成立时返回未决。 -/
theorem art26_import_tax_full_spec (c : Art26ImportTaxCase) :
    (art26ImportTaxRelief.expected c = .established ↔
      c.fromOverseas = .established ∧
      (c.recipientTrack = some .publicGroup ∨ c.recipientTrack = some .nonprofitInstitution) ∧
      c.isMaterialGoods = .established ∧
      c.forPublicWelfare = .established ∧
      c.meetsCustomsAndTaxStatutes = .established) ∧
    art26ImportTaxRelief.expected ⟨.established, none, .established, .established, .established⟩ = .undetermined := by
  refine ⟨?_, rfl⟩
  cases c with
  | mk fo rt mg pw cs =>
    cases rt with
    | none => simp [art26ImportTaxRelief, LegalModel.literal, FactStatus.all_eq_established_iff]
    | some r =>
      cases r <;> simp [art26ImportTaxRelief, LegalModel.literal, FactStatus.all_eq_established_iff]

/-! ## 第27条：当地人民政府对捐赠工程项目的支持和优惠 -/

/-- 第27条核验输入。 -/
@[legal_model] structure Art27ProjectSupportCase where
  isDonatedEngineeringProject : FactStatus
  isLocalPeoplesGovernment : FactStatus
  deriving DecidableEq, Repr

/-- 第27条：对于捐赠的工程项目，当地人民政府应当给予支持和优惠。 -/
@[legal_model] def art27ProjectSupport : LegalModel (Art27ProjectSupportCase → FactStatus) :=
  LegalModel.literal
    (art24EnterpriseDonors.reading.source.atPosition (.ordinary 27) "1"
      "对于捐赠的工程项目，当地人民政府应当给予支持和优惠。")
    "支持和优惠义务同时限定于“捐赠的工程项目”且义务主体为项目所在地的当地人民政府。"
    "非工程项目捐赠（如资金或日用物资捐赠）不触发本条；具体支持与优惠方式由地方政府依职权落实。"
    (fun c => c.isDonatedEngineeringProject.and c.isLocalPeoplesGovernment)
    (externalFacts := ["是否属捐赠兴建的公益工程项目、机关是否为项目当地人民政府。"])

theorem art27_project_support_iff (c : Art27ProjectSupportCase) :
    art27ProjectSupport.expected c = .established ↔
      c.isDonatedEngineeringProject = .established ∧ c.isLocalPeoplesGovernment = .established := by
  simp only [art27ProjectSupport, LegalModel.literal, FactStatus.and_eq_established_iff]

/-- 第27条全称刻画与三值未决传播：任一要件未决且另一要件成立时结果保持未决。 -/
theorem art27_full_scope_spec (c : Art27ProjectSupportCase) :
    art27ProjectSupport.expected c = c.isDonatedEngineeringProject.and c.isLocalPeoplesGovernment ∧
    art27ProjectSupport.expected ⟨.established, .undetermined⟩ = .undetermined ∧
    art27ProjectSupport.expected ⟨.undetermined, .established⟩ = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## 第29条：挪用、侵占、贪污捐赠款物责任及追回款物原用途限定 -/

/-- 第29条第1款明列的三类非法处置捐赠款物行为。 -/
@[legal_model, legal_action] inductive Art29Misconduct where
  | misappropriate
  | encroach
  | embezzle
  deriving DecidableEq, Repr

@[legal_model] def art29Misconducts : LegalModel (List Art29Misconduct) :=
  art24EnterpriseDonors.atSource
    (art24EnterpriseDonors.reading.source.atPosition (.ordinary 29) "1"
      "挪用、侵占或者贪污捐赠款物的，由县级以上人民政府有关部门责令退还所用、所得款物，并处以罚款；对直接责任人员，由所在单位依照有关规定予以处理；构成犯罪的，依法追究刑事责任。")
    [.misappropriate, .encroach, .embezzle]
    "挪用、侵占、贪污三类行为任一成立即触发第29条行政、单位与（构罪时）刑事责任链条。"
    "具体罚款幅度与罪名认定由配套法规与刑法另核。"

@[legal_model] def art29MisconductTerms : EnumerationMapping art29Misconducts :=
  art29Misconducts.mapAtoms
    [("挪用", .misappropriate), ("侵占", .encroach), ("贪污", .embezzle)]

@[legal_model] def art29MisconductActions :
    LegalModel (Art29Misconduct → List Shared.ActionVocabulary.Action) :=
  art29Misconducts.withExpected fun
    | .misappropriate => [.misappropriate]
    | .encroach => [.encroach]
    | .embezzle => [.appropriate]

/-- 第29条核验输入。 -/
@[legal_model] structure Art29LiabilityCase where
  misappropriated : FactStatus
  encroached : FactStatus
  embezzled : FactStatus
  enforcerLevel : Option Level
  isDirectlyResponsible : FactStatus
  constitutesCrime : FactStatus
  fundsOrGoodsRecovered : FactStatus
  deriving DecidableEq

/-- 第29条核验结果：县级以上部门责令退还并罚款、所在单位处理、刑责以及第2款追回款物用于原目的义务。 -/
@[legal_model] structure Art29LiabilityOutcome where
  orderReturnAndFine : FactStatus
  unitHandlingOfResponsible : FactStatus
  criminalLiability : FactStatus
  recoveredMustServeOriginalPurpose : FactStatus
  deriving DecidableEq, Repr

/-- 第29条：挪用、侵占或贪污捐赠款物的四维后果与第2款原用途专款专用约束。 -/
@[legal_model] def art29EmbezzlementLiability :
    LegalModel (Art29LiabilityCase → Art29LiabilityOutcome) :=
  LegalModel.literal
    art29Misconducts.reading.source
    "三类违法行为任一成立时：县级以上政府有关部门有权责令退还并处罚款（乡级不具执法权）；直接责任人由所在单位处理；构罪则追刑；依第1款追回追缴的款物须用于原捐赠目的和用途。"
    "执法层级低于县级时 `orderReturnAndFine` 为否定，但不影响所在单位处理与追刑条件本身的核验。"
    (fun c =>
      let act := c.misappropriated.or (c.encroached.or c.embezzled)
      let deptOk := match c.enforcerLevel with
        | some .county | some .aboveCounty => .established
        | some .belowCounty => .negated
        | none => .undetermined
      ⟨act.and deptOk,
       act.and c.isDirectlyResponsible,
       act.and c.constitutesCrime,
       act.and c.fundsOrGoodsRecovered⟩)
    (methods := [.literal, .systematic])
    (supporting := [.related
      (art24EnterpriseDonors.reading.source.atPosition (.ordinary 29) "2"
        "依照前款追回、追缴的捐赠款物，应当用于原捐赠目的和用途。")
      "第2款明确追回追缴款物不得挪入一般财政，须用于原捐赠目的和用途。"])
    (externalFacts := ["挪用侵占贪污事实、执法部门层级、直接责任人身份、犯罪构成及款物追回事实。"])

theorem art29_county_enforcer_and_recovery_purpose (rec : FactStatus) :
    let c : Art29LiabilityCase :=
      ⟨.established, .negated, .negated, some .county, .established, .negated, rec⟩
    art29EmbezzlementLiability.expected c = ⟨.established, .established, .negated, rec⟩ ∧
    (art29EmbezzlementLiability.expected { c with enforcerLevel := some .belowCounty }).orderReturnAndFine = .negated := by
  cases rec <;> decide

/-- 第29条四字段全称刻画：同时锁定责令退还罚款、所在单位处理、刑事责任与追回款物原用途四项输出，层级不明时仅执法权输出保持未决。 -/
theorem art29_full_outcome_spec (c : Art29LiabilityCase) :
    let act := c.misappropriated.or (c.encroached.or c.embezzled)
    let deptOk := match c.enforcerLevel with
      | some .county | some .aboveCounty => .established
      | some .belowCounty => .negated
      | none => .undetermined
    art29EmbezzlementLiability.expected c =
      ⟨act.and deptOk, act.and c.isDirectlyResponsible,
       act.and c.constitutesCrime, act.and c.fundsOrGoodsRecovered⟩ := by
  cases c with
  | mk m e em lv resp cr rec => cases lv <;> rfl

/-! ## 第30条：捐赠活动中四类违法行为（含第（四）项“并且”双候选读法） -/

/-- 第30条明列的四项违法行为类别。 -/
@[legal_model, legal_action] inductive Art30ViolationKind where
  | foreignExchangeEvasionOrFraud
  | taxEvasion
  | smuggling
  | unauthorizedDisposalOfTaxFreeImportedGoods
  deriving DecidableEq, Repr

@[legal_model] def art30ViolationKinds : LegalModel (List Art30ViolationKind) :=
  art24EnterpriseDonors.atSource
    (art24EnterpriseDonors.reading.source.atPosition (.ordinary 30) "1"
      "在捐赠活动中，有下列行为之一的，依照法律、法规的有关规定予以处罚；构成犯罪的，依法追究刑事责任：\n\n（一）逃汇、骗购外汇的；\n\n（二）偷税、逃税的；\n\n（三）进行走私活动的；\n\n（四）未经海关许可并且未补缴应缴税额，擅自将减税、免税进口的捐赠物资在境内销售、转让或者移作他用的。")
    [.foreignExchangeEvasionOrFraud, .taxEvasion, .smuggling,
     .unauthorizedDisposalOfTaxFreeImportedGoods]
    "四项行为均以“在捐赠活动中”为场域前提；构罪时依法追究刑事责任。"
    "第（四）项字面使用“未经海关许可并且未补缴应缴税额”，对仅欠缺其一的情形形成文义合取与海关监管析取两种待复核读法。"

@[legal_model] def art30ViolationKindTerms : EnumerationMapping art30ViolationKinds :=
  art30ViolationKinds.mapAtoms
    [("逃汇、骗购外汇", .foreignExchangeEvasionOrFraud),
     ("偷税、逃税", .taxEvasion),
     ("进行走私活动", .smuggling),
     ("未经海关许可并且未补缴应缴税额，擅自将减税、免税进口的捐赠物资在境内销售、转让或者移作他用",
      .unauthorizedDisposalOfTaxFreeImportedGoods)]

@[legal_model] def art30ViolationKindActions :
    LegalModel (Art30ViolationKind → List Shared.ActionVocabulary.Action) :=
  art30ViolationKinds.withExpected fun
    | .foreignExchangeEvasionOrFraud => [.fraudulentlyClaim]
    | .taxEvasion => [.withhold]
    | .smuggling => [.takeMeasure]
    | .unauthorizedDisposalOfTaxFreeImportedGoods => [.sell, .divert]

/-- 第30条核验输入（细致拆解第（四）项的海关许可、补缴税额与境内销售/转让/移作他用要件）。 -/
@[legal_model] structure Art30ViolationCase where
  inDonationActivity : FactStatus
  forexEvasionOrFraud : FactStatus
  taxEvasion : FactStatus
  smuggling : FactStatus
  isTaxReducedOrExemptImportedGoods : FactStatus
  customsPermitted : FactStatus
  backTaxesPaid : FactStatus
  disposedDomestically : FactStatus
  constitutesCrime : FactStatus
  deriving DecidableEq, Repr

/-- 第30条单一读法输出：行政处罚触发与刑事责任触发。 -/
@[legal_model] structure Art30ReadingOutcome where
  statutoryPenalty : FactStatus
  criminalLiability : FactStatus
  deriving DecidableEq, Repr

/-- 第30条双读法并列输出：
- `literalBothMissing`：严格按第（四）项字面“未经海关许可并且未补缴应缴税额”（两者同时缺失才落入第（四）项）；
- `customsControlEitherMissing`：按海关监管体系读法，未经许可或未补税任一缺失擅自境内处置即落入第（四）项。 -/
@[legal_model] structure Art30DualOutcome where
  literalBothMissing : Art30ReadingOutcome
  customsControlEitherMissing : Art30ReadingOutcome
  deriving DecidableEq, Repr

/-- 第30条：捐赠活动中四类违法行为处罚与追刑，并列呈现第（四）项“并且”字面与体系两种读法。 -/
@[legal_model] def art30DonationViolations :
    LegalModel (Art30ViolationCase → Art30DualOutcome) :=
  LegalModel.literal
    art30ViolationKinds.reading.source
    "在捐赠活动中实施第（一）至（三）项行为时两读法结论一致；对第（四）项减免税进口捐赠物资境内擅自处置，字面“并且”要求同时未经海关许可且未补缴应缴税额，而海关监管体系读法任缺其一即触发，本模型并列呈现供法学复核。"
    "非在捐赠活动中实施前述行为不适用本条转致（仍直接受外汇、税收、海关单行法规范）。"
    (fun c =>
      let items1to3 := c.forexEvasionOrFraud.or (c.taxEvasion.or c.smuggling)
      let goodsAct := c.isTaxReducedOrExemptImportedGoods.and c.disposedDomestically
      let item4Literal := goodsAct.and (c.customsPermitted.not.and c.backTaxesPaid.not)
      let item4Control := goodsAct.and (c.customsPermitted.not.or c.backTaxesPaid.not)
      let penLit := c.inDonationActivity.and (items1to3.or item4Literal)
      let penCtl := c.inDonationActivity.and (items1to3.or item4Control)
      ⟨⟨penLit, penLit.and c.constitutesCrime⟩,
       ⟨penCtl, penCtl.and c.constitutesCrime⟩⟩)
    (methods := [.literal, .systematic])
    (externalFacts := ["是否处于捐赠活动中、四类违法行为事实、海关许可及补税状态、是否构成犯罪。"])

@[legal_auxiliary "第30条第（四）项双读法对照共同域：在捐赠活动中境内处置减免税进口物资且无前三项违法"]
private def art30Item4CommonDomain (c : Art30ViolationCase) : Prop :=
  c.inDonationActivity = .established ∧
  c.forexEvasionOrFraud = .negated ∧
  c.taxEvasion = .negated ∧
  c.smuggling = .negated ∧
  c.isTaxReducedOrExemptImportedGoods = .established ∧
  c.disposedDomestically = .established

/-- 第30条第（四）项严格字面“并且”候选读法（`unverified`，待法学复核）。 -/
@[legal_model] def art30Item4LiteralCandidate : Interpretation.Candidate Art30ViolationCase :=
  { id := "cn_06_014-art30item4-literal-both-missing"
    provisionId := "cn_06_014:30.1.4"
    methods := [.literal]
    basis :=
      { kind := .statutoryText
        sourceTitle := "《公益事业捐赠法》第30条第（四）项字面“未经海关许可并且未补缴应缴税额”"
        effectiveDate := some 19990901
        scopeNote := "严格文义合取读法，待法学复核。" }
    status := .unverified
    applies := art30Item4CommonDomain
    holds := fun c => (art30DonationViolations.expected c).literalBothMissing.statutoryPenalty = .established }

@[legal_model] def art30Item4LiteralBinding :
    LegalModel (Interpretation.Candidate Art30ViolationCase) :=
  art30DonationViolations.withExpected art30Item4LiteralCandidate

/-- 第30条第（四）项海关监管析取候选读法（`unverified`，待法学复核）。 -/
@[legal_model] def art30Item4ControlCandidate : Interpretation.Candidate Art30ViolationCase :=
  { id := "cn_06_014-art30item4-customs-control-either-missing"
    provisionId := "cn_06_014:30.1.4"
    methods := [.systematic]
    basis :=
      { kind := .statutoryText
        sourceTitle := "《公益事业捐赠法》第30条第（四）项结合海关监管制度的析取读法"
        effectiveDate := some 19990901
        scopeNote := "体系读法（未经许可或未补税任缺其一即触发），待法学复核。" }
    status := .unverified
    applies := art30Item4CommonDomain
    holds := fun c => (art30DonationViolations.expected c).customsControlEitherMissing.statutoryPenalty = .established }

@[legal_model] def art30Item4ControlBinding :
    LegalModel (Interpretation.Candidate Art30ViolationCase) :=
  art30DonationViolations.withExpected art30Item4ControlCandidate

/-- 第30条第（四）项分歧证明：未获海关许可但已补缴税额并擅自境内销售时，字面“并且”与体系读法给出相反结论。 -/
theorem art30_item4_conjunctive_vs_disjunctive_disagree :
    Interpretation.DisagreeOn art30Item4CommonDomain
      art30Item4LiteralCandidate.holds art30Item4ControlCandidate.holds := by
  refine ⟨⟨.established, .negated, .negated, .negated, .established, .negated, .established,
           .established, .negated⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    Or.inr ⟨rfl, by intro h; cases h⟩⟩

/-- 第30条双读法四字段全称刻画与第（四）项精确分歧域定理：
全称锁定全部 9 项输入（含活动场域、第（一）至（三）项、第（四）项减免税物资与境内处置、许可/补税与构成犯罪）及双读法全部 4 项输出，
并在第（四）项共同域内精确证出字面读法与体系读法的成立充要条件与未决传播。 -/
theorem art30_full_dual_and_exact_disagreement (c : Art30ViolationCase) :
    let items1to3 := c.forexEvasionOrFraud.or (c.taxEvasion.or c.smuggling)
    let goodsAct := c.isTaxReducedOrExemptImportedGoods.and c.disposedDomestically
    let penLit := c.inDonationActivity.and (items1to3.or (goodsAct.and (c.customsPermitted.not.and c.backTaxesPaid.not)))
    let penCtl := c.inDonationActivity.and (items1to3.or (goodsAct.and (c.customsPermitted.not.or c.backTaxesPaid.not)))
    art30DonationViolations.expected c =
      ⟨⟨penLit, penLit.and c.constitutesCrime⟩,
       ⟨penCtl, penCtl.and c.constitutesCrime⟩⟩ ∧
    (art30Item4CommonDomain c →
      (art30Item4LiteralCandidate.holds c ↔
        c.customsPermitted = .negated ∧ c.backTaxesPaid = .negated) ∧
      (art30Item4ControlCandidate.holds c ↔
        c.customsPermitted = .negated ∨ c.backTaxesPaid = .negated)) ∧
    art30DonationViolations.expected
      ⟨.undetermined, .established, .negated, .negated, .negated, .established, .established, .negated, .negated⟩ =
      ⟨⟨.undetermined, .negated⟩, ⟨.undetermined, .negated⟩⟩ := by
  refine ⟨rfl, ?_, rfl⟩
  intro h
  rcases h with ⟨hin, hfx, htx, hsm, hgd, hds⟩
  cases c with
  | mk inAct fx tx sm gd perm tax disp cr =>
    simp only at hin hfx htx hsm hgd hds
    cases perm <;> cases tax <;>
      simp [art30Item4LiteralCandidate, art30Item4ControlCandidate, art30DonationViolations,
        LegalModel.literal, hin, hfx, htx, hsm, hgd, hds, FactStatus.and, FactStatus.or, FactStatus.not]

/-! ## 第31条：受赠单位工作人员渎职致重大损失责任 -/

/-- 第31条明列的三类受赠单位工作人员失职行为。 -/
@[legal_model, legal_action] inductive Art31Dereliction where
  | abuseOfPower
  | neglectOfDuty
  | favoritismMalpractice
  deriving DecidableEq, Repr

@[legal_model] def art31Derelictions : LegalModel (List Art31Dereliction) :=
  art24EnterpriseDonors.atSource
    (art24EnterpriseDonors.reading.source.atPosition (.ordinary 31) "1"
      "受赠单位的工作人员，滥用职权，玩忽职守，徇私舞弊，致使捐赠财产造成重大损失的，由所在单位依照有关规定予以处理；构成犯罪的，依法追究刑事责任。")
    [.abuseOfPower, .neglectOfDuty, .favoritismMalpractice]
    "滥用职权、玩忽职守、徇私舞弊三类行为任一成立并致使捐赠财产造成重大损失的，触发第31条责任。"
    "“重大损失”为开放程度门槛，须外部事实核定，不自行设定固定金额线。"

@[legal_model] def art31DerelictionTerms : EnumerationMapping art31Derelictions :=
  art31Derelictions.mapAtoms
    [("滥用职权", .abuseOfPower), ("玩忽职守", .neglectOfDuty), ("徇私舞弊", .favoritismMalpractice)]

@[legal_model] def art31DerelictionActions :
    LegalModel (Art31Dereliction → List Shared.ActionVocabulary.Action) :=
  art31Derelictions.withExpected fun
    | .abuseOfPower => [.exerciseAuthority]
    | .neglectOfDuty => [.beResponsible]
    | .favoritismMalpractice => [.takeMeasure]

/-- 第31条核验输入。 -/
@[legal_model] structure Art31StaffLiabilityCase where
  isDoneeUnitStaff : FactStatus
  abuseOfPower : FactStatus
  neglectOfDuty : FactStatus
  favoritismMalpractice : FactStatus
  causedMajorLoss : FactStatus
  constitutesCrime : FactStatus
  deriving DecidableEq, Repr

/-- 第31条核验结果：所在单位依规处理与构罪时刑事责任分层输出。 -/
@[legal_model] structure Art31StaffLiabilityOutcome where
  unitHandling : FactStatus
  criminalLiability : FactStatus
  deriving DecidableEq, Repr

/-- 第31条：受赠单位工作人员滥用职权、玩忽职守、徇私舞弊致使捐赠财产造成重大损失的责任。 -/
@[legal_model] def art31StaffDereliction :
    LegalModel (Art31StaffLiabilityCase → Art31StaffLiabilityOutcome) :=
  LegalModel.literal
    art31Derelictions.reading.source
    "须同时具备受赠单位工作人员身份、三类失职行为之一以及致使捐赠财产造成重大损失；轻微损失不触发本条。"
    "未造成重大损失不意味着所在单位不得依内部规章批评教育，仅表示未达第31条法定门槛。"
    (fun c =>
      let act := c.abuseOfPower.or (c.neglectOfDuty.or c.favoritismMalpractice)
      let base := FactStatus.all [c.isDoneeUnitStaff, act, c.causedMajorLoss]
      ⟨base, base.and c.constitutesCrime⟩)
    (externalFacts := ["受赠单位工作人员身份、失职行为、重大损失因果及犯罪构成。"])

theorem art31_requires_major_loss (c : Art31StaffLiabilityCase) :
    (art31StaffDereliction.expected { c with causedMajorLoss := .negated }).unitHandling = .negated ∧
    (art31StaffDereliction.expected ⟨.established, .established, .negated, .negated, .established, .undetermined⟩) =
      ⟨.established, .undetermined⟩ := by
  refine ⟨?_, rfl⟩
  cases c.isDoneeUnitStaff <;> cases c.abuseOfPower <;> cases c.neglectOfDuty <;>
    cases c.favoritismMalpractice <;> rfl

/-- 第31条双字段全称刻画：所在单位处理与刑事责任在任意输入下均严格按三值逻辑展开。 -/
theorem art31_full_outcome_spec (c : Art31StaffLiabilityCase) :
    let base := FactStatus.all
      [c.isDoneeUnitStaff, c.abuseOfPower.or (c.neglectOfDuty.or c.favoritismMalpractice),
       c.causedMajorLoss]
    art31StaffDereliction.expected c = ⟨base, base.and c.constitutesCrime⟩ := by
  rfl

/-! ## 第32条：1999年9月1日施行日期边界 -/

/-- 第32条：本法自1999年9月1日起施行（精确公历 `Ymd` 边界校验，非法日期失败关闭返回未决）。 -/
@[legal_model] def art32CommencementDate : LegalModel (Ymd → FactStatus) :=
  LegalModel.literal
    (art24EnterpriseDonors.reading.source.atPosition (.ordinary 32) "1"
      "本法自1999年9月1日起施行。")
    "有效公历日期在 1999-09-01 当日及之后为已施行，之前为尚未施行；非法公历日期返回未决。"
    "仅刻画本法施行起算公历日边界，不替代 `ValidityEvents` 整法登记或溯及力审查。"
    (fun d =>
      if !d.valid then .undetermined
      else FactStatus.ofBool ((⟨1999, 9, 1⟩ : Ymd).le d))
    (assumptions := ["公历有效性采用 `CnLaw.TimePeriod.Ymd.valid` 严格校核；1999-09-01 当日计入已施行。"])

theorem art32_commencement_boundary :
    art32CommencementDate.expected ⟨1999, 8, 31⟩ = .negated ∧
    art32CommencementDate.expected ⟨1999, 9, 1⟩ = .established ∧
    art32CommencementDate.expected ⟨1999, 9, 31⟩ = .undetermined := by
  decide

/-- 第32条全称公历刻画：非法日期一律返回未决，有效日期严格以 1999-09-01 为界。 -/
theorem art32_full_calendar_spec (d : Ymd) :
    (d.valid = false → art32CommencementDate.expected d = .undetermined) ∧
    (d.valid = true → art32CommencementDate.expected d = FactStatus.ofBool ((⟨1999, 9, 1⟩ : Ymd).le d)) := by
  constructor
  · intro hv; simp [art32CommencementDate, LegalModel.literal, hv]
  · intro hv; simp [art32CommencementDate, LegalModel.literal, hv]

example :
    [art24EnterpriseDonors.reading.source, art25IndividualDonors.reading.source,
     art26RecipientTracks.reading.source, art27ProjectSupport.reading.source,
     art29Misconducts.reading.source, art30ViolationKinds.reading.source,
     art31Derelictions.reading.source, art32CommencementDate.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(.ordinary 24, "1"), (.ordinary 25, "1"), (.ordinary 26, "1"), (.ordinary 27, "1"),
     (.ordinary 29, "1"), (.ordinary 30, "1"), (.ordinary 31, "1"), (.ordinary 32, "1")] := rfl

end CnLaw.Semantics.Social.PublicWelfareDonation.IncentivesAndLiability
