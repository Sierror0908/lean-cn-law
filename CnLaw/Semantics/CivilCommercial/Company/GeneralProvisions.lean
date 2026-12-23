import CnLaw.Semantics.CivilCommercial.Company.Part1Common

/-!
# 《中华人民共和国公司法》第一章总则（第 1–28 条）

正式法名：《中华人民共和国公司法》（2023 年 12 月 29 日第十四届全国人民代表大会常务委员会第七次会议第二次修订，
2024 年 7 月 1 日起施行，法律编号 `cn_03_007`，版别键 `2023-12-29`）。

## 模块范围与阅读导航
本模块完整建模第一章总则全部 **28 条**（第 1–28 条）：
- 第 1–4 条：立法宗旨、公司法定形态（有限责任公司与股份有限公司）、独立法人财产权与股东有限责任；
- 第 5–9 条：章程法定约束力、公司名称与字样标明、主要办事机构住所与经营范围审批；
- 第 10–11 条：法定代表人选任、辞任联动与 30 日补选期限、对外民事后果、职权限制不对抗善意相对人及职务侵权追偿；
- 第 12–15 条：公司形式变更债权债务承继、子公司/分公司责任界分、对外投资限制及对外投资与担保（含第 15 条第 2–3 款关联担保回避表决与全员关联僵局）；
- 第 16–20 条：职工劳动权益保护、工会与民主管理、党组织建设、守法诚信经营与社会责任；
- 第 21–23 条：股东权利滥用、关联交易损害赔偿及法人人格否认（含横向人格否认与一人公司举证倒置）；
- 第 24–28 条：电子通信表决、决议无效、决议可撤销（含 60 日/1 年双期间与轻微瑕疵例外仅限程序不涵盖内容违章）、决议不成立及撤销登记与善意相对人保护。

## 建模边界与三值保真
全部实务待查明事实采用 `Organization.FactStatus`，严格保持 `.undetermined` 不塌缩为 `.negated`；
公历日距与自然年期限使用 `CnLaw.TimePeriod.Ymd` 与 `Ymd.addYearsClamped?` 失败关闭计算。
-/

namespace CnLaw.Semantics.CivilCommercial.CompanyLawGeneralAndGovernance.GeneralProvisions
open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.LegalModel
open CnLaw.Semantics.CivilCommercial.CompanyLawGeneralAndGovernance

/-! ## 第 1–4 条：立法宗旨、公司范围、独立法人财产与股东有限责任 -/

/-- 第 1 条：规范组织行为与保护合法权益的立法宗旨核验事实。 -/
@[legal_model] structure Art1Facts where
  regulatesOrgAndConduct : FactStatus
  protectsFourStakeholders : FactStatus
  improvesModernEnterprise : FactStatus
  promotesEntrepreneurshipAndOrder : FactStatus
  conformsToConstitution : FactStatus

@[legal_model] def art1Purpose : LegalModel (Art1Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 1) "1"
      "为了规范公司的组织和行为，保护公司、股东、职工和债权人的合法权益，完善中国特色现代企业制度，弘扬企业家精神，维护社会经济秩序，促进社会主义市场经济的发展，根据宪法，制定本法。")
    "第 1 条确立公司法规范组织行为、保护公司/股东/职工/债权人四方合法权益、完善现代企业制度、弘扬企业家精神与维护市场经济秩序并依据宪法的宗旨。"
    "仅用于宗旨符合性结构化核验，不单独创设具体请求权。"
    (fun f => FactStatus.all
      [f.regulatesOrgAndConduct, f.protectsFourStakeholders,
       f.improvesModernEnterprise, f.promotesEntrepreneurshipAndOrder, f.conformsToConstitution])
    (externalFacts := ["主体行为是否符合第 1 条五项宗旨要素须结合个案认定。"])

theorem art1_purpose_iff (f : Art1Facts) :
    (art1Purpose.expected f = .established ↔
      f.regulatesOrgAndConduct = .established ∧ f.protectsFourStakeholders = .established ∧
      f.improvesModernEnterprise = .established ∧ f.promotesEntrepreneurshipAndOrder = .established ∧
      f.conformsToConstitution = .established) ∧
    (art1Purpose.expected f = .negated ↔
      f.regulatesOrgAndConduct = .negated ∨ f.protectsFourStakeholders = .negated ∨
      f.improvesModernEnterprise = .negated ∨ f.promotesEntrepreneurshipAndOrder = .negated ∨
      f.conformsToConstitution = .negated) := by
  simp [art1Purpose, LegalModel.literal, FactStatus.all, fs_and_est, fs_and_neg]

/-- 第 2 条：公司法适用主体须同时满足“在中华人民共和国境内设立”与“有限责任公司或股份有限公司”。 -/
@[legal_model] structure Art2Facts where
  establishedInPrc : FactStatus
  isLlc : FactStatus
  isJsc : FactStatus

@[legal_model] def art2CompanyScope : LegalModel (Art2Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 2) "1"
      "本法所称公司，是指依照本法在中华人民共和国境内设立的有限责任公司和股份有限公司。")
    "仅依照本法在中华人民共和国境内设立的有限责任公司或者股份有限公司属于本法所称公司。"
    "不涵盖合伙企业、个人独资企业或境外设立公司（外国公司分支机构另适用第十三章）。"
    (fun f => f.establishedInPrc.and (f.isLlc.or f.isJsc))
    (externalFacts := ["设立地是否在中国境内及组织形式登记状态须由登记档案核定。"])

theorem art2_scope_iff (f : Art2Facts) :
    (art2CompanyScope.expected f = .established ↔
      f.establishedInPrc = .established ∧ (f.isLlc = .established ∨ f.isJsc = .established)) ∧
    (art2CompanyScope.expected f = .negated ↔
      f.establishedInPrc = .negated ∨ (f.isLlc = .negated ∧ f.isJsc = .negated)) := by
  simp [art2CompanyScope, LegalModel.literal, fs_and_est, fs_and_neg, fs_or_est, fs_or_neg]

/-- 第 3 条：企业法人独立财产、全部财产清偿债务及合法权益受法律保护。 -/
@[legal_model] structure Art3Facts where
  isCompany : FactStatus
  hasLawfulRights : FactStatus

@[legal_model] structure Art3Outcome where
  hasIndependentPropertyAndFullLiability : FactStatus
  rightsProtected : FactStatus

@[legal_model] def art3CorporatePersonality : LegalModel (Art3Facts → Art3Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 3) "1"
      "公司是企业法人，有独立的法人财产，享有法人财产权。公司以其全部财产对公司的债务承担责任。")
    "公司具有独立企业法人资格与独立法人财产，以其全部财产承担债务，其合法权益受法律保护。"
    "法人人格否认等法定例外另适用第 23 条。"
    (fun f =>
      { hasIndependentPropertyAndFullLiability := f.isCompany
        rightsProtected := f.isCompany.and f.hasLawfulRights })
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 3) "2" "公司的合法权益受法律保护，不受侵犯。",
      .relatedProvision, "第 3 条第 2 款明确公司合法权益不受侵犯。"⟩])
    (externalFacts := ["企业是否依法设立为公司及所涉权益是否合法须另行核定。"])

theorem art3_personality_iff (f : Art3Facts) :
    ((art3CorporatePersonality.expected f).hasIndependentPropertyAndFullLiability = .established ↔
      f.isCompany = .established) ∧
    ((art3CorporatePersonality.expected f).hasIndependentPropertyAndFullLiability = .negated ↔
      f.isCompany = .negated) ∧
    ((art3CorporatePersonality.expected f).rightsProtected = .established ↔
      f.isCompany = .established ∧ f.hasLawfulRights = .established) ∧
    ((art3CorporatePersonality.expected f).rightsProtected = .negated ↔
      f.isCompany = .negated ∨ f.hasLawfulRights = .negated) := by
  simp [art3CorporatePersonality, LegalModel.literal, fs_and_est, fs_and_neg]

/-- 第 4 条：股东有限责任（精确分额比较）与三大法定股东权。 -/
@[legal_model] structure Art4Facts where
  isLlc : FactStatus
  isJsc : FactStatus
  subscribedCapFen : Nat
  claimedLiabilityFen : Nat
  isLawfulShareholder : FactStatus

@[legal_model] structure Art4Outcome where
  withinLimitedLiabilityCap : FactStatus
  enjoysCoreShareholderRights : FactStatus

@[legal_model] def art4ShareholderLiabilityAndRights : LegalModel (Art4Facts → Art4Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 4) "1"
      "有限责任公司的股东以其认缴的出资额为限对公司承担责任；股份有限公司的股东以其认购的股份为限对公司承担责任。")
    "股东原则上以认缴出资额或认购股份金额为限承担责任，并依法享有资产收益、参与重大决策和选择管理者等权利。"
    "不包含第 23 条人格否认或第 50/99 条设立连带责任等法定加重情形。"
    (fun f =>
      { withinLimitedLiabilityCap :=
          (f.isLlc.or f.isJsc).and (FactStatus.ofBool (decide (f.claimedLiabilityFen ≤ f.subscribedCapFen)))
        enjoysCoreShareholderRights := (f.isLlc.or f.isJsc).and f.isLawfulShareholder })
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 4) "2" "公司股东对公司依法享有资产收益、参与重大决策和选择管理者等权利。",
      .relatedProvision, "第 4 条第 2 款列明股东三大核心权利。"⟩])
    (externalFacts := ["股东资格、认缴出资/认购股份精确分额与主张责任额须由章程及诉请确定。"])

theorem art4_liability_and_rights_iff (f : Art4Facts) :
    ((art4ShareholderLiabilityAndRights.expected f).withinLimitedLiabilityCap = .established ↔
      (f.isLlc = .established ∨ f.isJsc = .established) ∧ f.claimedLiabilityFen ≤ f.subscribedCapFen) ∧
    ((art4ShareholderLiabilityAndRights.expected f).withinLimitedLiabilityCap = .negated ↔
      (f.isLlc = .negated ∧ f.isJsc = .negated) ∨ f.subscribedCapFen < f.claimedLiabilityFen) ∧
    ((art4ShareholderLiabilityAndRights.expected f).enjoysCoreShareholderRights = .established ↔
      (f.isLlc = .established ∨ f.isJsc = .established) ∧ f.isLawfulShareholder = .established) ∧
    ((art4ShareholderLiabilityAndRights.expected f).enjoysCoreShareholderRights = .negated ↔
      (f.isLlc = .negated ∧ f.isJsc = .negated) ∨ f.isLawfulShareholder = .negated) := by
  simp [art4ShareholderLiabilityAndRights, LegalModel.literal, fs_and_est, fs_and_neg,
    fs_or_est, fs_or_neg, fs_ofBool_est, fs_ofBool_neg, Nat.not_le]

/-! ## 第 5–9 条：公司章程、名称、字样、住所与经营范围 -/

/-- 第 5 条：设立公司须依法制定章程；章程对公司、股东、董事、监事、高管具有约束力。 -/
@[legal_model] structure Art5Facts where
  charterLawfullyAdopted : FactStatus
  subjectIsCompanyOrMember : FactStatus

@[legal_model] def art5CharterBinding : LegalModel (Art5Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 5) "1"
      "设立公司应当依法制定公司章程。公司章程对公司、股东、董事、监事、高级管理人员具有约束力。")
    "依法制定的公司章程对公司、股东、董事、监事、高级管理人员具有约束力；对外部第三人一般不生内部约束。"
    "不含章程条款违法无效之审查。"
    (fun f => f.charterLawfullyAdopted.and f.subjectIsCompanyOrMember)
    (externalFacts := ["章程是否依法制定及相对主体是否属于五类法定受约束主体须核实。"])

theorem art5_charter_binding_iff (f : Art5Facts) :
    (art5CharterBinding.expected f = .established ↔
      f.charterLawfullyAdopted = .established ∧ f.subjectIsCompanyOrMember = .established) ∧
    (art5CharterBinding.expected f = .negated ↔
      f.charterLawfullyAdopted = .negated ∨ f.subjectIsCompanyOrMember = .negated) := by
  simp [art5CharterBinding, LegalModel.literal, fs_and_est, fs_and_neg]

/-- 第 6 条：公司名称合规与名称权保护。 -/
@[legal_model] structure Art6Facts where
  hasOwnName : FactStatus
  conformsToNationalRules : FactStatus

@[legal_model] def art6CompanyName : LegalModel (Art6Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 6) "1"
      "公司应当有自己的名称。公司名称应当符合国家有关规定。")
    "公司应当拥有且仅使用符合国家有关规定的名称，其名称权受法律保护。"
    "具体企业名称登记管理细则由配套行政法规规定。"
    (fun f => f.hasOwnName.and f.conformsToNationalRules)
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 6) "2" "公司的名称权受法律保护。",
      .relatedProvision, "第 6 条第 2 款保护公司名称权。"⟩])
    (externalFacts := ["名称是否符合企业名称登记管理规定须由登记机关核查。"])

theorem art6_company_name_iff (f : Art6Facts) :
    (art6CompanyName.expected f = .established ↔
      f.hasOwnName = .established ∧ f.conformsToNationalRules = .established) ∧
    (art6CompanyName.expected f = .negated ↔
      f.hasOwnName = .negated ∨ f.conformsToNationalRules = .negated) := by
  simp [art6CompanyName, LegalModel.literal, fs_and_est, fs_and_neg]

/-- 第 7 条：有限责任公司与股份有限公司名称中的法定字样标明义务。 -/
@[legal_model] structure Art7Facts where
  isLlc : FactStatus
  hasLlcLabel : FactStatus
  isJsc : FactStatus
  hasJscLabel : FactStatus

@[legal_model] def art7MandatoryNameSuffix : LegalModel (Art7Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 7) "1"
      "依照本法设立的有限责任公司，应当在公司名称中标明有限责任公司或者有限公司字样。")
    "有限责任公司须标明“有限责任公司”或“有限公司”字样，股份有限公司须标明“股份有限公司”或“股份公司”字样。"
    "同时检验两类公司的对应标明义务，不因未明确类别而塌缩为否定。"
    (fun f => (fsImplies f.isLlc f.hasLlcLabel).and (fsImplies f.isJsc f.hasJscLabel))
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 7) "2"
      "依照本法设立的股份有限公司，应当在公司名称中标明股份有限公司或者股份公司字样。",
      .relatedProvision, "第 7 条第 2 款规定股份有限公司名称字样。"⟩])
    (externalFacts := ["公司类型及核准名称文本须由设立文件核定。"])

theorem art7_name_suffix_iff (f : Art7Facts) :
    (art7MandatoryNameSuffix.expected f = .established ↔
      (f.isLlc = .negated ∨ f.hasLlcLabel = .established) ∧
      (f.isJsc = .negated ∨ f.hasJscLabel = .established)) ∧
    (art7MandatoryNameSuffix.expected f = .negated ↔
      (f.isLlc = .established ∧ f.hasLlcLabel = .negated) ∨
      (f.isJsc = .established ∧ f.hasJscLabel = .negated)) := by
  simp [art7MandatoryNameSuffix, LegalModel.literal, fs_and_est, fs_and_neg,
    fs_implies_est, fs_implies_neg]

/-- 第 8 条：公司以其主要办事机构所在地为住所。 -/
@[legal_model] structure Art8Facts where
  matchesPrincipalOffice : FactStatus

@[legal_model] def art8Domicile : LegalModel (Art8Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 8) "1" "公司以其主要办事机构所在地为住所。")
    "认定公司法定住所的唯一法定标准是主要办事机构所在地。"
    "不处理多处经营场所登记或司法送达地址约定问题。"
    (fun f => f.matchesPrincipalOffice)
    (externalFacts := ["特定地址是否为公司主要办事机构所在地须依事实查明。"])

theorem art8_domicile_iff (f : Art8Facts) :
    (art8Domicile.expected f = .established ↔ f.matchesPrincipalOffice = .established) ∧
    (art8Domicile.expected f = .negated ↔ f.matchesPrincipalOffice = .negated) := by
  simp [art8Domicile, LegalModel.literal]

/-- 第 9 条：经营范围由章程规定、经修章变更，且法定许可项目须依法获批。 -/
@[legal_model] structure Art9Facts where
  statedInCharter : FactStatus
  requiresStatutoryApproval : FactStatus
  approvalObtained : FactStatus

@[legal_model] def art9BusinessScope : LegalModel (Art9Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 9) "1"
      "公司的经营范围由公司章程规定。公司可以修改公司章程，变更经营范围。")
    "经营范围须由章程记载；其中属于法律、行政法规规定须经批准的项目，须依法取得批准。"
    "不涉及超越经营范围订立合同的民法典效力审查。"
    (fun f => f.statedInCharter.and (fsImplies f.requiresStatutoryApproval f.approvalObtained))
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 9) "2"
      "公司的经营范围中属于法律、行政法规规定须经批准的项目，应当依法经过批准。",
      .relatedProvision, "第 9 条第 2 款设定许可项目强制审批条件。"⟩])
    (externalFacts := ["章程条款、经营项目是否属前置/后置审批及批准文件须核实。"])

theorem art9_business_scope_iff (f : Art9Facts) :
    (art9BusinessScope.expected f = .established ↔
      f.statedInCharter = .established ∧
      (f.requiresStatutoryApproval = .negated ∨ f.approvalObtained = .established)) ∧
    (art9BusinessScope.expected f = .negated ↔
      f.statedInCharter = .negated ∨
      (f.requiresStatutoryApproval = .established ∧ f.approvalObtained = .negated)) := by
  simp [art9BusinessScope, LegalModel.literal, fs_and_est, fs_and_neg,
    fs_implies_est, fs_implies_neg]

/-! ## 第 10–11 条：法定代表人选任、辞任 30 日期限、对外效力与侵权追偿 -/

/-- 第 10 条：法定代表人资格（执行公司事务的董事或经理）、辞任自动连带辞去及 30 日补选期限。 -/
@[legal_model] structure Art10Facts where
  followsCharter : FactStatus
  isExecutiveDirector : FactStatus
  isManager : FactStatus
  underlyingRoleResigned : FactStatus
  resignationDate : Ymd
  replacementDate : Ymd

@[legal_model] structure Art10Outcome where
  eligibleAsLegalRep : FactStatus
  deemedResignedAsLegalRep : FactStatus
  replacementWithin30Days : Option Bool

@[legal_model] def art10LegalRepresentative : LegalModel (Art10Facts → Art10Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 10) "1"
      "公司的法定代表人按照公司章程的规定，由代表公司执行公司事务的董事或者经理担任。")
    "法定代表人依章程由执行公司事务的董事或经理担任；其辞任该职务时视为同时辞去法定代表人，公司须自辞任之日起 30 日内确定新任法定代表人。"
    "30 日期限使用精确公历日距计算（非法日期或倒序返回 none）；非执行事务的普通董事不符合第 1 款资格。"
    (fun f =>
      { eligibleAsLegalRep := f.followsCharter.and (f.isExecutiveDirector.or f.isManager)
        deemedResignedAsLegalRep := f.underlyingRoleResigned
        replacementWithin30Days := withinCalendarDays f.resignationDate f.replacementDate 30 false })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 10) "2" "担任法定代表人的董事或者经理辞任的，视为同时辞去法定代表人。",
        .relatedProvision, "第 10 条第 2 款规定辞任联动。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 10) "3" "法定代表人辞任的，公司应当在法定代表人辞任之日起三十日内确定新的法定代表人。",
        .relatedProvision, "第 10 条第 3 款设定 30 日补选期限。"⟩])
    (externalFacts := ["董事是否代表公司执行事务、辞任送达日及新任确定日须核查。"])

theorem art10_legal_rep_iff (f : Art10Facts) :
    ((art10LegalRepresentative.expected f).eligibleAsLegalRep = .established ↔
      f.followsCharter = .established ∧ (f.isExecutiveDirector = .established ∨ f.isManager = .established)) ∧
    ((art10LegalRepresentative.expected f).eligibleAsLegalRep = .negated ↔
      f.followsCharter = .negated ∨ (f.isExecutiveDirector = .negated ∧ f.isManager = .negated)) ∧
    ((art10LegalRepresentative.expected f).deemedResignedAsLegalRep = .established ↔
      f.underlyingRoleResigned = .established) ∧
    ((art10LegalRepresentative.expected f).deemedResignedAsLegalRep = .negated ↔
      f.underlyingRoleResigned = .negated) ∧
    (art10LegalRepresentative.expected f).replacementWithin30Days =
      withinCalendarDays f.resignationDate f.replacementDate 30 false := by
  simp [art10LegalRepresentative, LegalModel.literal, fs_and_est, fs_and_neg, fs_or_est, fs_or_neg]

theorem art10_30day_boundaries :
    (art10LegalRepresentative.expected
      ⟨.established, .established, .negated, .established, ⟨2025, 3, 1⟩, ⟨2025, 3, 31⟩⟩).replacementWithin30Days = some true ∧
    (art10LegalRepresentative.expected
      ⟨.established, .established, .negated, .established, ⟨2025, 3, 1⟩, ⟨2025, 4, 1⟩⟩).replacementWithin30Days = some false ∧
    (art10LegalRepresentative.expected
      ⟨.established, .established, .negated, .established, ⟨2025, 2, 29⟩, ⟨2025, 3, 15⟩⟩).replacementWithin30Days = none := by
  decide

/-- 第 11 条：法定代表人行为后果归属、内部限制不对抗善意相对人、职务侵权责任与追偿。 -/
@[legal_model] structure Art11Facts where
  actedInCompanyName : FactStatus
  internalRestrictionExists : FactStatus
  counterpartyBonaFide : FactStatus
  harmedThirdPartyInDuty : FactStatus
  companyPaidLiability : FactStatus
  legalRepAtFault : FactStatus
  lawOrCharterAllowsRecourse : FactStatus

@[legal_model] structure Art11Outcome where
  companyBoundByCivilAct : FactStatus
  companyLiableForDutyHarm : FactStatus
  companyMayRecoverFromLegalRep : FactStatus

@[legal_model] def art11LegalRepAuthorityAndLiability : LegalModel (Art11Facts → Art11Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 11) "1"
      "法定代表人以公司名义从事的民事活动，其法律后果由公司承受。")
    "法定代表人以公司名义实施民事活动由公司承受后果，内部职权限制不得对抗善意相对人；执行职务致害由公司承担民事责任，公司承担责任后可依法或依章程向有过错法定代表人追偿。"
    "对非善意相对人，如存在内部职权限制则公司可主张抗辩（此处体现为限制存在且相对人非善意时不受约束）。"
    (fun f =>
      { companyBoundByCivilAct :=
          f.actedInCompanyName.and (f.internalRestrictionExists.not.or f.counterpartyBonaFide)
        companyLiableForDutyHarm := f.harmedThirdPartyInDuty
        companyMayRecoverFromLegalRep := FactStatus.all
          [f.harmedThirdPartyInDuty, f.companyPaidLiability,
           f.legalRepAtFault, f.lawOrCharterAllowsRecourse] })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 11) "2" "公司章程或者股东会对法定代表人职权的限制，不得对抗善意相对人。",
        .relatedProvision, "第 11 条第 2 款保护善意相对人。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 11) "3" "法定代表人因执行职务造成他人损害的，由公司承担民事责任。公司承担民事责任后，依照法律或者公司章程的规定，可以向有过错的法定代表人追偿。",
        .relatedProvision, "第 11 条第 3 款规定职务侵权归责与追偿条件。"⟩])
    (externalFacts := ["相对人善意与否、是否属执行职务及法定代表人过错须依证据认定。"])

theorem art11_legal_rep_effects_iff (f : Art11Facts) :
    ((art11LegalRepAuthorityAndLiability.expected f).companyBoundByCivilAct = .established ↔
      f.actedInCompanyName = .established ∧
      (f.internalRestrictionExists = .negated ∨ f.counterpartyBonaFide = .established)) ∧
    ((art11LegalRepAuthorityAndLiability.expected f).companyBoundByCivilAct = .negated ↔
      f.actedInCompanyName = .negated ∨
      (f.internalRestrictionExists = .established ∧ f.counterpartyBonaFide = .negated)) ∧
    ((art11LegalRepAuthorityAndLiability.expected f).companyLiableForDutyHarm = .established ↔
      f.harmedThirdPartyInDuty = .established) ∧
    ((art11LegalRepAuthorityAndLiability.expected f).companyLiableForDutyHarm = .negated ↔
      f.harmedThirdPartyInDuty = .negated) ∧
    ((art11LegalRepAuthorityAndLiability.expected f).companyMayRecoverFromLegalRep = .established ↔
      f.harmedThirdPartyInDuty = .established ∧ f.companyPaidLiability = .established ∧
      f.legalRepAtFault = .established ∧ f.lawOrCharterAllowsRecourse = .established) ∧
    ((art11LegalRepAuthorityAndLiability.expected f).companyMayRecoverFromLegalRep = .negated ↔
      f.harmedThirdPartyInDuty = .negated ∨ f.companyPaidLiability = .negated ∨
      f.legalRepAtFault = .negated ∨ f.lawOrCharterAllowsRecourse = .negated) := by
  simp [art11LegalRepAuthorityAndLiability, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_or_est, fs_or_neg, fs_not_est, fs_not_neg]

/-! ## 第 12–15 条：形式变更、子分公司、对外投资及对外担保回避表决 -/

/-- 第 12 条：有限责任公司与股份有限公司相互变更须符合目标类型设立条件，且变更前后债权债务由变更后公司承继。 -/
@[legal_model] structure Art12Facts where
  convertingLlcToJsc : FactStatus
  meetsJscConditions : FactStatus
  convertingJscToLlc : FactStatus
  meetsLlcConditions : FactStatus
  conversionCompleted : FactStatus

@[legal_model] structure Art12Outcome where
  conversionPermitted : FactStatus
  debtsAndClaimsSucceeded : FactStatus

@[legal_model] def art12FormConversion : LegalModel (Art12Facts → Art12Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 12) "1"
      "有限责任公司变更为股份有限公司，应当符合本法规定的股份有限公司的条件。股份有限公司变更为有限责任公司，应当符合本法规定的有限责任公司的条件。")
    "两类公司相互变更须分别满足目标公司类型的法定条件，变更前的债权债务由变更后的公司概括承继。"
    "有限公司变更为股份公司的折股净资产上限另见第 108 条。"
    (fun f =>
      { conversionPermitted :=
          (f.convertingLlcToJsc.and f.meetsJscConditions).or
            (f.convertingJscToLlc.and f.meetsLlcConditions)
        debtsAndClaimsSucceeded :=
          (f.convertingLlcToJsc.or f.convertingJscToLlc).and f.conversionCompleted })
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 12) "2"
      "有限责任公司变更为股份有限公司的，或者股份有限公司变更为有限责任公司的，公司变更前的债权、债务由变更后的公司承继。",
      .relatedProvision, "第 12 条第 2 款确立债权债务概括承继。"⟩])
    (externalFacts := ["变更方向、目标设立条件具备情况及变更完成状态须核实。"])

theorem art12_form_conversion_iff (f : Art12Facts) :
    ((art12FormConversion.expected f).conversionPermitted = .established ↔
      (f.convertingLlcToJsc = .established ∧ f.meetsJscConditions = .established) ∨
      (f.convertingJscToLlc = .established ∧ f.meetsLlcConditions = .established)) ∧
    ((art12FormConversion.expected f).conversionPermitted = .negated ↔
      (f.convertingLlcToJsc = .negated ∨ f.meetsJscConditions = .negated) ∧
      (f.convertingJscToLlc = .negated ∨ f.meetsLlcConditions = .negated)) ∧
    ((art12FormConversion.expected f).debtsAndClaimsSucceeded = .established ↔
      (f.convertingLlcToJsc = .established ∨ f.convertingJscToLlc = .established) ∧
      f.conversionCompleted = .established) ∧
    ((art12FormConversion.expected f).debtsAndClaimsSucceeded = .negated ↔
      (f.convertingLlcToJsc = .negated ∧ f.convertingJscToLlc = .negated) ∨
      f.conversionCompleted = .negated) := by
  simp [art12FormConversion, LegalModel.literal, fs_and_est, fs_and_neg, fs_or_est, fs_or_neg]

/-- 第 13 条：子公司具有独立法人资格并独立承担民事责任，分公司无独立法人资格且其民事责任由总公司承担。 -/
@[legal_model] structure Art13Facts where
  isSubsidiary : FactStatus
  isBranch : FactStatus

@[legal_model] structure Art13Outcome where
  independentLegalPersonalityAndLiability : FactStatus
  parentBearsCivilLiability : FactStatus

@[legal_model] def art13SubsidiaryAndBranch : LegalModel (Art13Facts → Art13Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 13) "1"
      "公司可以设立子公司。子公司具有法人资格，依法独立承担民事责任。")
    "子公司具有法人资格并独立承担民事责任；分公司不具有法人资格，其民事责任由设立它的公司承担。"
    "不涉及母子公司人格混同适用第 23 条的例外。"
    (fun f =>
      { independentLegalPersonalityAndLiability := f.isSubsidiary.and f.isBranch.not
        parentBearsCivilLiability := f.isBranch.and f.isSubsidiary.not })
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 13) "2"
      "公司可以设立分公司。分公司不具有法人资格，其民事责任由公司承担。",
      .relatedProvision, "第 13 条第 2 款明确分公司无独立法人资格且由总公司担责。"⟩])
    (externalFacts := ["下属机构依法登记为子公司还是分公司须查验营业执照。"])

theorem art13_subsidiary_vs_branch_iff (f : Art13Facts) :
    ((art13SubsidiaryAndBranch.expected f).independentLegalPersonalityAndLiability = .established ↔
      f.isSubsidiary = .established ∧ f.isBranch = .negated) ∧
    ((art13SubsidiaryAndBranch.expected f).independentLegalPersonalityAndLiability = .negated ↔
      f.isSubsidiary = .negated ∨ f.isBranch = .established) ∧
    ((art13SubsidiaryAndBranch.expected f).parentBearsCivilLiability = .established ↔
      f.isBranch = .established ∧ f.isSubsidiary = .negated) ∧
    ((art13SubsidiaryAndBranch.expected f).parentBearsCivilLiability = .negated ↔
      f.isBranch = .negated ∨ f.isSubsidiary = .established) := by
  simp [art13SubsidiaryAndBranch, LegalModel.literal, fs_and_est, fs_and_neg, fs_not_est, fs_not_neg]

/-- 第 14 条：公司原则上可对外投资，但法律禁止成为对所投资企业债务承担连带责任出资人的从其规定。 -/
@[legal_model] structure Art14Facts where
  becomesJointlyLiableInvestor : FactStatus
  statuteProhibitsJointLiability : FactStatus

@[legal_model] def art14ExternalInvestment : LegalModel (Art14Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 14) "1" "公司可以向其他企业投资。")
    "公司一般有权向其他企业投资；若拟成为对所投资企业债务承担连带责任的出资人且法律明文禁止的，则不得进行该投资。"
    "2023 年修订取消了原第 15 条“除法律另有规定外不得成为连带责任出资人”的一般禁令，改为仅法律明文禁止时受限。"
    (fun f => (f.becomesJointlyLiableInvestor.and f.statuteProhibitsJointLiability).not)
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 14) "2"
      "法律规定公司不得成为对所投资企业的债务承担连带责任的出资人的，从其规定。",
      .relatedProvision, "第 14 条第 2 款保留法律明文禁止时的例外。"⟩])
    (externalFacts := ["投资形式是否使公司承担无限连带责任及特别法是否禁止（如合伙企业法第 3 条）须核定。"])

theorem art14_investment_iff (f : Art14Facts) :
    (art14ExternalInvestment.expected f = .established ↔
      f.becomesJointlyLiableInvestor = .negated ∨ f.statuteProhibitsJointLiability = .negated) ∧
    (art14ExternalInvestment.expected f = .negated ↔
      f.becomesJointlyLiableInvestor = .established ∧ f.statuteProhibitsJointLiability = .established) := by
  simp [art14ExternalInvestment, LegalModel.literal, fs_not_est, fs_not_neg, fs_and_est, fs_and_neg]

/-- 第 15 条：对外投资/担保的决议机关、限额控制及为股东/实控人提供担保时的强制股东会回避表决。 -/
@[legal_model] structure Art15Facts where
  isGuaranteeForShareholderOrController : FactStatus
  charterBoardOrMeetingApproved : FactStatus
  withinCharterTotalAndSingleCaps : FactStatus
  shareholdersMeetingResolved : FactStatus
  interestedExcludedFromVote : FactStatus
  otherAttendingVotes : Nat
  yesVotesFromOthers : Nat

@[legal_model] structure Art15Outcome where
  generalInvestmentOrGuaranteeCompliant : FactStatus
  relatedPartyGuaranteeCompliant : FactStatus

@[legal_model] def art15InvestmentAndGuarantee : LegalModel (Art15Facts → Art15Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 15) "1"
      "公司向其他企业投资或者为他人提供担保，按照公司章程的规定，由董事会或者股东会决议；公司章程对投资或者担保的总额及单项投资或者担保的数额有限额规定的，不得超过规定的限额。")
    "一般对外投资或担保须依章程经董事会或股东会决议且不超总额及单项限额；为股东或实际控制人提供担保必须经股东会决议，利害关系股东回避表决，且由出席会议的其他股东所持表决权过半数（严格大于一半）通过。"
    "当全部出席股东均属利害关系股东（`otherAttendingVotes = 0`）且 `yesVotesFromOthers ≤ otherAttendingVotes` 时，关联担保表决条件在算术上无法满足（全员关联僵局）。"
    (fun f =>
      let votePasses : FactStatus :=
        FactStatus.ofBool (decide (f.yesVotesFromOthers ≤ f.otherAttendingVotes ∧
          f.otherAttendingVotes < 2 * f.yesVotesFromOthers))
      { generalInvestmentOrGuaranteeCompliant :=
          f.isGuaranteeForShareholderOrController.not.and
            (f.charterBoardOrMeetingApproved.and f.withinCharterTotalAndSingleCaps)
        relatedPartyGuaranteeCompliant := FactStatus.all
          [f.isGuaranteeForShareholderOrController, f.withinCharterTotalAndSingleCaps,
           f.shareholdersMeetingResolved, f.interestedExcludedFromVote, votePasses] })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 15) "2" "公司为公司股东或者实际控制人提供担保的，应当经股东会决议。",
        .relatedProvision, "第 15 条第 2 款强制关联担保由股东会决议。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 15) "3"
        "前款规定的股东或者受前款规定的实际控制人支配的股东，不得参加前款规定事项的表决。该项表决由出席会议的其他股东所持表决权的过半数通过。",
        .relatedProvision, "第 15 条第 3 款确立回避表决与出席其他股东过半数门槛。"⟩])
    (externalFacts := ["担保对象是否为股东或实控人、章程限额及出席非关联表决权数须核实。"])

theorem art15_investment_and_guarantee_iff (f : Art15Facts) :
    ((art15InvestmentAndGuarantee.expected f).generalInvestmentOrGuaranteeCompliant = .established ↔
      f.isGuaranteeForShareholderOrController = .negated ∧
      f.charterBoardOrMeetingApproved = .established ∧
      f.withinCharterTotalAndSingleCaps = .established) ∧
    ((art15InvestmentAndGuarantee.expected f).generalInvestmentOrGuaranteeCompliant = .negated ↔
      f.isGuaranteeForShareholderOrController = .established ∨
      f.charterBoardOrMeetingApproved = .negated ∨
      f.withinCharterTotalAndSingleCaps = .negated) ∧
    ((art15InvestmentAndGuarantee.expected f).relatedPartyGuaranteeCompliant = .established ↔
      f.isGuaranteeForShareholderOrController = .established ∧
      f.withinCharterTotalAndSingleCaps = .established ∧
      f.shareholdersMeetingResolved = .established ∧
      f.interestedExcludedFromVote = .established ∧
      f.yesVotesFromOthers ≤ f.otherAttendingVotes ∧
      f.otherAttendingVotes < 2 * f.yesVotesFromOthers) ∧
    ((art15InvestmentAndGuarantee.expected f).relatedPartyGuaranteeCompliant = .negated ↔
      f.isGuaranteeForShareholderOrController = .negated ∨
      f.withinCharterTotalAndSingleCaps = .negated ∨
      f.shareholdersMeetingResolved = .negated ∨
      f.interestedExcludedFromVote = .negated ∨
      ¬ (f.yesVotesFromOthers ≤ f.otherAttendingVotes ∧
         f.otherAttendingVotes < 2 * f.yesVotesFromOthers)) := by
  simp [art15InvestmentAndGuarantee, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_not_est, fs_not_neg, fs_ofBool_est, fs_ofBool_neg]

/-- 第 15 条第 3 款全员关联回避僵局定理：若出席会议的非关联股东表决权为 0（如一人公司或全体股东均受控），
在合法计票（赞成票不超过非关联出席票）下，无法满足“其他股东所持表决权过半数”字面门槛（需援引民法典担保制度司法解释第 10 条等配套规范）。 -/
theorem art15_all_interested_recusal_deadlock (f : Art15Facts)
    (hzero : f.otherAttendingVotes = 0)
    (hvalid : f.yesVotesFromOthers ≤ f.otherAttendingVotes) :
    (art15InvestmentAndGuarantee.expected f).relatedPartyGuaranteeCompliant = .negated := by
  rw [(art15_investment_and_guarantee_iff f).2.2.2]
  right; right; right; right
  omega

/-! ## 第 16–20 条：职工权益、工会民主管理、党组织、诚信守法与社会责任 -/

/-- 第 16 条：职工劳动合同、社会保险、劳动保护、安全生产及职业教育岗位培训义务。 -/
@[legal_model] structure Art16Facts where
  signsLaborContracts : FactStatus
  participatesInSocialInsurance : FactStatus
  ensuresLaborProtectionAndSafety : FactStatus
  providesVocationalTraining : FactStatus

@[legal_model] def art16EmployeeProtection : LegalModel (Art16Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 16) "1"
      "公司应当保护职工的合法权益，依法与职工签订劳动合同，参加社会保险，加强劳动保护，实现安全生产。")
    "公司须依法履行劳动合同、社保、劳动保护与安全生产及职业培训四项职工保护义务。"
    "具体劳动违法责任另适用劳动法、劳动合同法与安全生产法。"
    (fun f => FactStatus.all
      [f.signsLaborContracts, f.participatesInSocialInsurance,
       f.ensuresLaborProtectionAndSafety, f.providesVocationalTraining])
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 16) "2"
      "公司应当采用多种形式，加强公司职工的职业教育和岗位培训，提高职工素质。",
      .relatedProvision, "第 16 条第 2 款规定职业教育和岗位培训义务。"⟩])
    (externalFacts := ["劳动用工与培训履行情况须依人社与安监记录核实。"])

theorem art16_employee_protection_iff (f : Art16Facts) :
    (art16EmployeeProtection.expected f = .established ↔
      f.signsLaborContracts = .established ∧ f.participatesInSocialInsurance = .established ∧
      f.ensuresLaborProtectionAndSafety = .established ∧ f.providesVocationalTraining = .established) ∧
    (art16EmployeeProtection.expected f = .negated ↔
      f.signsLaborContracts = .negated ∨ f.participatesInSocialInsurance = .negated ∨
      f.ensuresLaborProtectionAndSafety = .negated ∨ f.providesVocationalTraining = .negated) := by
  simp [art16EmployeeProtection, LegalModel.literal, FactStatus.all, fs_and_est, fs_and_neg]

/-- 第 17 条：工会活动条件、民主管理制度，以及改制/解散/破产/重大经营问题/重要规章制度必听取工会及职工意见。 -/
@[legal_model] structure Art17Facts where
  providesUnionConditions : FactStatus
  maintainsDemocraticManagement : FactStatus
  involvesMajorRestructuringOrRules : FactStatus
  consultedUnion : FactStatus
  consultedEmployees : FactStatus

@[legal_model] def art17UnionAndDemocraticManagement : LegalModel (Art17Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 17) "1"
      "公司职工依照《中华人民共和国工会法》组织工会，开展工会活动，维护职工合法权益。公司应当为本公司工会提供必要的活动条件。公司工会代表职工就职工的劳动报酬、工作时间、休息休假、劳动安全卫生和保险福利等事项依法与公司签订集体合同。")
    "公司须为工会提供必要活动条件、建立民主管理制度；研究决定改制、解散、申请破产、重大经营问题或制定重要规章制度时，须同时听取工会意见和职工意见建议。"
    "未听取意见是否直接导致决议无效由配套司法解释与劳动合同法第 4 条综合认定。"
    (fun f => FactStatus.all
      [f.providesUnionConditions, f.maintainsDemocraticManagement,
       fsImplies f.involvesMajorRestructuringOrRules (f.consultedUnion.and f.consultedEmployees)])
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 17) "2"
        "公司依照宪法和有关法律的规定，建立健全以职工代表大会为基本形式的民主管理制度，通过职工代表大会或者其他形式，实行民主管理。",
        .relatedProvision, "第 17 条第 2 款要求建立职工代表大会等民主管理制度。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 17) "3"
        "公司研究决定改制、解散、申请破产以及经营方面的重大问题、制定重要的规章制度时，应当听取公司工会的意见，并通过职工代表大会或者其他形式听取职工的意见和建议。",
        .relatedProvision, "第 17 条第 3 款要求重大决策双向听取工会与职工意见。"⟩])
    (externalFacts := ["决策事项性质及听取意见记录须由公司会议资料核实。"])

theorem art17_union_and_democracy_iff (f : Art17Facts) :
    (art17UnionAndDemocraticManagement.expected f = .established ↔
      f.providesUnionConditions = .established ∧ f.maintainsDemocraticManagement = .established ∧
      (f.involvesMajorRestructuringOrRules = .negated ∨
        (f.consultedUnion = .established ∧ f.consultedEmployees = .established))) ∧
    (art17UnionAndDemocraticManagement.expected f = .negated ↔
      f.providesUnionConditions = .negated ∨ f.maintainsDemocraticManagement = .negated ∨
      (f.involvesMajorRestructuringOrRules = .established ∧
        (f.consultedUnion = .negated ∨ f.consultedEmployees = .negated))) := by
  simp [art17UnionAndDemocraticManagement, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_implies_est, fs_implies_neg]

/-- 第 18 条：依党章设立党组织开展活动，公司应当提供必要条件。 -/
@[legal_model] structure Art18Facts where
  partyOrgEstablishedPerCharter : FactStatus
  companyProvidesNecessaryConditions : FactStatus

@[legal_model] def art18PartyOrganization : LegalModel (Art18Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 18) "1"
      "在公司中，根据中国共产党章程的规定，设立中国共产党的组织，开展党的活动。公司应当为党组织的活动提供必要条件。")
    "依党章在公司设立党组织开展活动的，公司负有提供必要条件的法定义务。"
    "不替代党章关于党组织设立人数的具体规定。"
    (fun f => fsImplies f.partyOrgEstablishedPerCharter f.companyProvidesNecessaryConditions)
    (externalFacts := ["公司是否符合党章设党组织条件及保障措施须事实查明。"])

theorem art18_party_org_iff (f : Art18Facts) :
    (art18PartyOrganization.expected f = .established ↔
      f.partyOrgEstablishedPerCharter = .negated ∨ f.companyProvidesNecessaryConditions = .established) ∧
    (art18PartyOrganization.expected f = .negated ↔
      f.partyOrgEstablishedPerCharter = .established ∧ f.companyProvidesNecessaryConditions = .negated) := by
  simp [art18PartyOrganization, LegalModel.literal, fs_implies_est, fs_implies_neg]

/-- 第 19 条：公司经营活动应当守法、遵守社会公德商业道德、诚实守信并接受监督。 -/
@[legal_model] structure Art19Facts where
  compliesWithLaws : FactStatus
  observesMoralsAndGoodFaith : FactStatus
  acceptsSupervision : FactStatus

@[legal_model] def art19LawfulGoodFaithOperation : LegalModel (Art19Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 19) "1"
      "公司从事经营活动，应当遵守法律法规，遵守社会公德、商业道德，诚实守信，接受政府和社会公众的监督。")
    "公司经营活动必须同时满足守法、道德诚信与接受政府及公众监督三项基本准则。"
    "属于一般行为准则条款。"
    (fun f => FactStatus.all [f.compliesWithLaws, f.observesMoralsAndGoodFaith, f.acceptsSupervision])
    (externalFacts := ["经营行为合规性与诚信评价须由个案事实确定。"])

theorem art19_good_faith_iff (f : Art19Facts) :
    (art19LawfulGoodFaithOperation.expected f = .established ↔
      f.compliesWithLaws = .established ∧ f.observesMoralsAndGoodFaith = .established ∧
      f.acceptsSupervision = .established) ∧
    (art19LawfulGoodFaithOperation.expected f = .negated ↔
      f.compliesWithLaws = .negated ∨ f.observesMoralsAndGoodFaith = .negated ∨
      f.acceptsSupervision = .negated) := by
  simp [art19LawfulGoodFaithOperation, LegalModel.literal, FactStatus.all, fs_and_est, fs_and_neg]

/-- 第 20 条：社会责任义务与公益报告鼓励区分（前者为“应当”，后者为“国家鼓励”非强制）。 -/
@[legal_model] structure Art20Facts where
  considersStakeholderInterests : FactStatus
  considersEcologyAndPublicInterest : FactStatus
  publishesCsrReport : FactStatus

@[legal_model] structure Art20Outcome where
  meetsMandatoryCsrDuty : FactStatus
  meetsEncouragedPractice : FactStatus

@[legal_model] def art20SocialResponsibility : LegalModel (Art20Facts → Art20Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 20) "1"
      "公司从事经营活动，应当充分考虑公司职工、消费者等利益相关者的利益以及生态环境保护等社会公共利益，承担社会责任。")
    "第 20 条第 1 款要求公司充分考虑利益相关者及生态环保等公共利益承担社会责任；第 2 款发布社会责任报告属倡导性鼓励规范，未发布报告不构成违反第 1 款。"
    "显式区分强制义务与倡导鼓励，防止将未公布 CSR 报告误判为违法。"
    (fun f =>
      { meetsMandatoryCsrDuty := f.considersStakeholderInterests.and f.considersEcologyAndPublicInterest
        meetsEncouragedPractice := f.publishesCsrReport })
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 20) "2" "国家鼓励公司参与社会公益活动，公布社会责任报告。",
      .relatedProvision, "第 20 条第 2 款属鼓励性条款。"⟩])
    (externalFacts := ["公司经营中对职工/消费者与生态利益的考量程度须实务评估。"])

theorem art20_social_responsibility_iff (f : Art20Facts) :
    ((art20SocialResponsibility.expected f).meetsMandatoryCsrDuty = .established ↔
      f.considersStakeholderInterests = .established ∧ f.considersEcologyAndPublicInterest = .established) ∧
    ((art20SocialResponsibility.expected f).meetsMandatoryCsrDuty = .negated ↔
      f.considersStakeholderInterests = .negated ∨ f.considersEcologyAndPublicInterest = .negated) ∧
    ((art20SocialResponsibility.expected f).meetsEncouragedPractice = .established ↔
      f.publishesCsrReport = .established) ∧
    ((art20SocialResponsibility.expected f).meetsEncouragedPractice = .negated ↔
      f.publishesCsrReport = .negated) := by
  simp [art20SocialResponsibility, LegalModel.literal, fs_and_est, fs_and_neg]

/-! ## 第 21–23 条：股东权利滥用、关联关系损害与法人人格否认（含横向否认与一人公司倒置） -/

/-- 第 21 条：股东禁止滥用权利损害公司或其他股东利益，造成损失的承担赔偿责任。 -/
@[legal_model] structure Art21Facts where
  abusedShareholderRights : FactStatus
  causedLossToCompanyOrOthers : FactStatus

@[legal_model] def art21ShareholderAbuseLiability : LegalModel (Art21Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 21) "1"
      "公司股东应当遵守法律、行政法规和公司章程，依法行使股东权利，不得滥用股东权利损害公司或者其他股东的利益。")
    "股东滥用股东权利且给公司或者其他股东造成损失的，应当承担赔偿责任。"
    "因果关系与具体损失数额须由司法程序查明。"
    (fun f => f.abusedShareholderRights.and f.causedLossToCompanyOrOthers)
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 21) "2"
      "公司股东滥用股东权利给公司或者其他股东造成损失的，应当承担赔偿责任。",
      .relatedProvision, "第 21 条第 2 款规定滥用权利的赔偿责任。"⟩])
    (externalFacts := ["权利滥用行为与损失因果关系须由法院认定。"])

theorem art21_abuse_liability_iff (f : Art21Facts) :
    (art21ShareholderAbuseLiability.expected f = .established ↔
      f.abusedShareholderRights = .established ∧ f.causedLossToCompanyOrOthers = .established) ∧
    (art21ShareholderAbuseLiability.expected f = .negated ↔
      f.abusedShareholderRights = .negated ∨ f.causedLossToCompanyOrOthers = .negated) := by
  simp [art21ShareholderAbuseLiability, LegalModel.literal, fs_and_est, fs_and_neg]

/-- 第 22 条：控股股东、实际控制人、董监高利用关联关系损害公司利益的赔偿责任。 -/
@[legal_model] structure Art22Facts where
  isCoveredInsider : FactStatus
  exploitedRelatedPartyRelation : FactStatus
  causedLossToCompany : FactStatus

@[legal_model] def art22RelatedPartyHarmLiability : LegalModel (Art22Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 22) "1"
      "公司的控股股东、实际控制人、董事、监事、高级管理人员不得利用关联关系损害公司利益。")
    "控股股东、实际控制人、董事、监事或高级管理人员利用关联关系给公司造成损失的，承担赔偿责任。"
    "仅限法定五类主体，不自动扩张至无控制关系的普通小股东。"
    (fun f => FactStatus.all [f.isCoveredInsider, f.exploitedRelatedPartyRelation, f.causedLossToCompany])
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 22) "2" "违反前款规定，给公司造成损失的，应当承担赔偿责任。",
      .relatedProvision, "第 22 条第 2 款确立关联关系损害赔偿责任。"⟩])
    (externalFacts := ["关联关系界定参照第 265 条，损害事实须经举证确认。"])

theorem art22_related_party_harm_iff (f : Art22Facts) :
    (art22RelatedPartyHarmLiability.expected f = .established ↔
      f.isCoveredInsider = .established ∧ f.exploitedRelatedPartyRelation = .established ∧
      f.causedLossToCompany = .established) ∧
    (art22RelatedPartyHarmLiability.expected f = .negated ↔
      f.isCoveredInsider = .negated ∨ f.exploitedRelatedPartyRelation = .negated ∨
      f.causedLossToCompany = .negated) := by
  simp [art22RelatedPartyHarmLiability, LegalModel.literal, FactStatus.all, fs_and_est, fs_and_neg]

/-- 第 23 条：纵向法人人格否认（第 1 款）、横向姐妹公司人格否认（第 2 款，严格区分“共同控制关系”与“实际利用该两个以上受控公司实施前款滥用行为”）及一人公司财产独立举证倒置（第 3 款）。 -/
@[legal_model] structure Art23Facts where
  abusedIndependenceAndLimitedLiability : FactStatus
  evadedDebt : FactStatus
  severelyHarmedCreditors : FactStatus
  controlledTwoOrMoreCompanies : FactStatus
  usedControlledCompaniesForAbuse : FactStatus
  isSingleShareholderCompany : FactStatus
  shareholderProvedPropertyIndependent : FactStatus

@[legal_model] structure Art23Outcome where
  verticalShareholderJointLiability : FactStatus
  horizontalSisterCompaniesJointLiability : FactStatus
  singleShareholderReversedBurdenLiability : FactStatus

@[legal_model] def art23VeilPiercing : LegalModel (Art23Facts → Art23Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 23) "1"
      "公司股东滥用公司法人独立地位和股东有限责任，逃避债务，严重损害公司债权人利益的，应当对公司债务承担连带责任。")
    "纵向人格否认须同时具备滥用独立地位与有限责任、逃避债务、严重损害债权人利益三要件；横向人格否认除前款三要件与控制两个以上公司外，还须独立核实股东实际利用该两个以上受控公司实施前款滥用行为（仅存在共同控制关系而未将关联公司用于实施前款行为的，不触发横向连带责任）；一人公司股东不能证明公司财产独立于自身财产的，对公司债务承担连带责任。"
    "2023 年修订将一人公司举证倒置扩展至所有只有一个股东的公司（含一人股份有限公司），并正式成文化横向人格否认；本模型严格将控制关系（`controlledTwoOrMoreCompanies`）与实际利用受控公司实施前款行为（`usedControlledCompaniesForAbuse`）分离，防止仅凭共同控制将财务独立且未参与滥用的关联公司拉入连带范围。"
    (fun f =>
      let coreAbuse := FactStatus.all
        [f.abusedIndependenceAndLimitedLiability, f.evadedDebt, f.severelyHarmedCreditors]
      { verticalShareholderJointLiability := coreAbuse
        horizontalSisterCompaniesJointLiability :=
          (coreAbuse.and f.controlledTwoOrMoreCompanies).and f.usedControlledCompaniesForAbuse
        singleShareholderReversedBurdenLiability :=
          f.isSingleShareholderCompany.and f.shareholderProvedPropertyIndependent.not })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 23) "2"
        "股东利用其控制的两个以上公司实施前款规定行为的，各公司应当对任一公司的债务承担连带责任。",
        .relatedProvision, "第 23 条第 2 款确立横向姐妹公司人格否认，须以利用其控制的两个以上公司实施前款行为为前提。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 23) "3"
        "只有一个股东的公司，股东不能证明公司财产独立于股东自己的财产的，应当对公司债务承担连带责任。",
        .relatedProvision, "第 23 条第 3 款确立一人公司财产独立举证责任倒置。"⟩])
    (externalFacts := ["滥用人格、逃避债务、严重损害债权人利益、股东控制两个以上公司且实际利用该两个以上受控公司实施前款滥用行为的事实，以及一人公司财务审计独立性，均须司法认定。"])

theorem art23_veil_piercing_iff (f : Art23Facts) :
    ((art23VeilPiercing.expected f).verticalShareholderJointLiability = .established ↔
      f.abusedIndependenceAndLimitedLiability = .established ∧ f.evadedDebt = .established ∧
      f.severelyHarmedCreditors = .established) ∧
    ((art23VeilPiercing.expected f).verticalShareholderJointLiability = .negated ↔
      f.abusedIndependenceAndLimitedLiability = .negated ∨ f.evadedDebt = .negated ∨
      f.severelyHarmedCreditors = .negated) ∧
    ((art23VeilPiercing.expected f).horizontalSisterCompaniesJointLiability = .established ↔
      f.abusedIndependenceAndLimitedLiability = .established ∧ f.evadedDebt = .established ∧
      f.severelyHarmedCreditors = .established ∧ f.controlledTwoOrMoreCompanies = .established ∧
      f.usedControlledCompaniesForAbuse = .established) ∧
    ((art23VeilPiercing.expected f).horizontalSisterCompaniesJointLiability = .negated ↔
      f.abusedIndependenceAndLimitedLiability = .negated ∨ f.evadedDebt = .negated ∨
      f.severelyHarmedCreditors = .negated ∨ f.controlledTwoOrMoreCompanies = .negated ∨
      f.usedControlledCompaniesForAbuse = .negated) ∧
    ((art23VeilPiercing.expected f).singleShareholderReversedBurdenLiability = .established ↔
      f.isSingleShareholderCompany = .established ∧ f.shareholderProvedPropertyIndependent = .negated) ∧
    ((art23VeilPiercing.expected f).singleShareholderReversedBurdenLiability = .negated ↔
      f.isSingleShareholderCompany = .negated ∨ f.shareholderProvedPropertyIndependent = .established) := by
  simp [art23VeilPiercing, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_not_est, fs_not_neg, and_assoc, or_assoc]

/-- 第 23 条第 2 款控制关系与实际利用分离对照定理：
保留共同控制两个以上公司与甲公司三项核心滥用事实，纵向连带责任始终成立；而横向连带责任随是否实际利用两公司实施前款滥用行为分别呈现成立（共同利用）、否定（仅用甲、乙独立未参与）与未核定（利用关系待核）。 -/
theorem art23_horizontal_requires_actual_use_not_mere_control (s p : FactStatus) :
    (art23VeilPiercing.expected ⟨.established, .established, .established, .established, .established, s, p⟩).verticalShareholderJointLiability = .established ∧
    (art23VeilPiercing.expected ⟨.established, .established, .established, .established, .established, s, p⟩).horizontalSisterCompaniesJointLiability = .established ∧
    (art23VeilPiercing.expected ⟨.established, .established, .established, .established, .negated, s, p⟩).verticalShareholderJointLiability = .established ∧
    (art23VeilPiercing.expected ⟨.established, .established, .established, .established, .negated, s, p⟩).horizontalSisterCompaniesJointLiability = .negated ∧
    (art23VeilPiercing.expected ⟨.established, .established, .established, .established, .undetermined, s, p⟩).verticalShareholderJointLiability = .established ∧
    (art23VeilPiercing.expected ⟨.established, .established, .established, .established, .undetermined, s, p⟩).horizontalSisterCompaniesJointLiability = .undetermined := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 第 24–28 条：电子通信方式、决议效力三分（无效/可撤销/不成立）及善意相对人保护 -/

/-- 第 24 条：三会召开与表决原则上可采用电子通信方式，章程另有规定的除外。 -/
@[legal_model] structure Art24Facts where
  charterProhibitsElectronic : FactStatus

@[legal_model] def art24ElectronicMeetings : LegalModel (Art24Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 24) "1"
      "公司股东会、董事会、监事会召开会议和表决可以采用电子通信方式，公司章程另有规定的除外。")
    "除公司章程明确排除或另设限制外，股东会、董事会、监事会均可采用电子通信方式召开和表决。"
    "不涉及电子签名真实性或身份验证技术标准。"
    (fun f => f.charterProhibitsElectronic.not)
    (externalFacts := ["公司章程是否存在排除电子通信方式的约定须核验章程文本。"])

theorem art24_electronic_meetings_iff (f : Art24Facts) :
    (art24ElectronicMeetings.expected f = .established ↔ f.charterProhibitsElectronic = .negated) ∧
    (art24ElectronicMeetings.expected f = .negated ↔ f.charterProhibitsElectronic = .established) := by
  simp [art24ElectronicMeetings, LegalModel.literal, fs_not_est, fs_not_neg]

/-- 第 25 条：股东会、董事会决议内容违反法律、行政法规的无效。 -/
@[legal_model] structure Art25Facts where
  contentViolatesLawOrAdminReg : FactStatus

@[legal_model] def art25ResolutionVoid : LegalModel (Art25Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 25) "1" "公司股东会、董事会的决议内容违反法律、行政法规的无效。")
    "仅决议内容违反法律、行政法规的归入第 25 条无效范畴（违反章程或程序瑕疵归入第 26 条可撤销）。"
    "是否属效力性强制性规定结合民法典第 153 条判定。"
    (fun f => f.contentViolatesLawOrAdminReg)
    (externalFacts := ["决议内容是否触犯法律、行政法规强制性规定须司法审查。"])

theorem art25_resolution_void_iff (f : Art25Facts) :
    (art25ResolutionVoid.expected f = .established ↔ f.contentViolatesLawOrAdminReg = .established) ∧
    (art25ResolutionVoid.expected f = .negated ↔ f.contentViolatesLawOrAdminReg = .negated) := by
  simp [art25ResolutionVoid, LegalModel.literal]

/-- 第 26 条：决议可撤销、轻微程序瑕疵但书（仅豁免程序/表决方式瑕疵，不豁免内容违章）及未获通知股东 60 日/1 年双期间。 -/
@[legal_model] structure Art26Facts where
  procedureOrVotingViolated : FactStatus
  onlyMinorDefectNoSubstantiveImpact : FactStatus
  contentViolatesCharter : FactStatus
  isShareholderResolution : FactStatus
  shareholderUnnotified : FactStatus
  resolutionDate : Ymd
  knownOrShouldKnowDate : Ymd
  filingDate : Ymd

@[legal_model] structure Art26Outcome where
  substantivelyRevocable : FactStatus
  ordinary60DayTimely : Option Bool
  unnotified60DayDiscoveryTimely : Option FactStatus
  unnotified1YearLongStopTimely : Option FactStatus

@[legal_model] def art26ResolutionRevocable : LegalModel (Art26Facts → Art26Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 26) "1"
      "公司股东会、董事会的会议召集程序、表决方式违反法律、行政法规或者公司章程，或者决议内容违反公司章程的，股东自决议作出之日起六十日内，可以请求人民法院撤销。但是，股东会、董事会的会议召集程序或者表决方式仅有轻微瑕疵，对决议未产生实质影响的除外。")
    "决议内容违反章程或召集程序/表决方式违法违章（且不属仅有轻微瑕疵对决议无实质影响）的，股东可在 60 日内诉请撤销；未被通知参会的股东会股东自知道或应当知道起 60 日内可行权，但受决议作出起 1 年绝对除斥期间限制。"
    "严格区分轻微瑕疵但书仅适用于召集程序或表决方式，不豁免决议内容违反章程；第 2 款 60 日/1 年双期间文义限定于股东会决议，未查明是否属股东会决议或是否未获通知时保持 .undetermined 不塌缩。"
    (fun f =>
      let procGround := f.procedureOrVotingViolated.and f.onlyMinorDefectNoSubstantiveImpact.not
      let eligibleUnnotified := f.isShareholderResolution.and f.shareholderUnnotified
      { substantivelyRevocable := f.contentViolatesCharter.or procGround
        ordinary60DayTimely := withinCalendarDays f.resolutionDate f.filingDate 60 false
        unnotified60DayDiscoveryTimely :=
          (withinCalendarDays f.knownOrShouldKnowDate f.filingDate 60 false).map fun ok =>
            eligibleUnnotified.and (FactStatus.ofBool ok)
        unnotified1YearLongStopTimely :=
          (withinCalendarYears f.resolutionDate f.filingDate 1).map fun ok =>
            eligibleUnnotified.and (FactStatus.ofBool ok) })
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 26) "2"
      "未被通知参加股东会会议的股东自知道或者应当知道股东会决议作出之日起六十日内，可以请求人民法院撤销；自决议作出之日起一年内没有行使撤销权的，撤销权消灭。",
      .relatedProvision, "第 26 条第 2 款规定未获通知股东 60 日起算与 1 年绝对除斥期间。"⟩])
    (externalFacts := ["瑕疵是否轻微及有无实质影响、股东知道或应当知道之日须由法院查明。"])

theorem art26_revocable_iff (f : Art26Facts) :
    ((art26ResolutionRevocable.expected f).substantivelyRevocable = .established ↔
      f.contentViolatesCharter = .established ∨
      (f.procedureOrVotingViolated = .established ∧ f.onlyMinorDefectNoSubstantiveImpact = .negated)) ∧
    ((art26ResolutionRevocable.expected f).substantivelyRevocable = .negated ↔
      f.contentViolatesCharter = .negated ∧
      (f.procedureOrVotingViolated = .negated ∨ f.onlyMinorDefectNoSubstantiveImpact = .established)) ∧
    (art26ResolutionRevocable.expected f).ordinary60DayTimely =
      withinCalendarDays f.resolutionDate f.filingDate 60 false ∧
    (art26ResolutionRevocable.expected f).unnotified60DayDiscoveryTimely =
      ((withinCalendarDays f.knownOrShouldKnowDate f.filingDate 60 false).map fun ok =>
        (f.isShareholderResolution.and f.shareholderUnnotified).and (FactStatus.ofBool ok)) ∧
    (art26ResolutionRevocable.expected f).unnotified1YearLongStopTimely =
      ((withinCalendarYears f.resolutionDate f.filingDate 1).map fun ok =>
        (f.isShareholderResolution.and f.shareholderUnnotified).and (FactStatus.ofBool ok)) := by
  simp [art26ResolutionRevocable, LegalModel.literal, fs_or_est, fs_or_neg,
    fs_and_est, fs_and_neg, fs_not_est, fs_not_neg]

/-- 第 26 条第 1 款关键边界定理：即便仅有轻微程序瑕疵，只要决议内容违反章程，仍构成实质可撤销（但书不豁免内容违章）。 -/
theorem art26_minor_defect_does_not_excuse_charter_content_violation (f : Art26Facts)
    (hcontent : f.contentViolatesCharter = .established)
    (hminor : f.onlyMinorDefectNoSubstantiveImpact = .established) :
    (art26ResolutionRevocable.expected f).substantivelyRevocable = .established := by
  have _ := hminor
  rw [(art26_revocable_iff f).1]
  exact Or.inl hcontent

theorem art26_1year_leap_day_clamping :
    (art26ResolutionRevocable.expected
      ⟨.established, .negated, .negated, .established, .established,
       ⟨2024, 2, 29⟩, ⟨2025, 2, 1⟩, ⟨2025, 2, 28⟩⟩).unnotified1YearLongStopTimely = some .established ∧
    (art26ResolutionRevocable.expected
      ⟨.established, .negated, .negated, .established, .established,
       ⟨2024, 2, 29⟩, ⟨2025, 2, 1⟩, ⟨2025, 3, 1⟩⟩).unnotified1YearLongStopTimely = some .negated := by
  decide

/-- 第 27 条：公司股东会、董事会决议不成立的四种法定情形。 -/
@[legal_model] structure Art27Facts where
  noMeetingHeld : FactStatus
  matterNotVotedOn : FactStatus
  quorumNotMet : FactStatus
  approvalThresholdNotMet : FactStatus

@[legal_model] def art27ResolutionNonExistent : LegalModel (Art27Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 27) "1"
      "有下列情形之一的，公司股东会、董事会的决议不成立：\n（一）未召开股东会、董事会会议作出决议；\n（二）股东会、董事会会议未对决议事项进行表决；\n（三）出席会议的人数或者所持表决权数未达到本法或者公司章程规定的人数或者所持表决权数；\n（四）同意决议事项的人数或者所持表决权数未达到本法或者公司章程规定的人数或者所持表决权数。")
    "具备未开会、未表决、出席人数/表决权不足法定或章程要求、同意人数/表决权不足法定或章程要求四项情形之一的，决议不成立。"
    "第 59 条第 3 款股东书面一致同意不开会决定的法定例外须在判断“未召开会议”时排除适用。"
    (fun f => fsAny [f.noMeetingHeld, f.matterNotVotedOn, f.quorumNotMet, f.approvalThresholdNotMet])
    (externalFacts := ["会议召开、表决过程、出席比例与赞成票数须依会议记录核实。"])

theorem art27_non_existent_iff (f : Art27Facts) :
    (art27ResolutionNonExistent.expected f = .established ↔
      f.noMeetingHeld = .established ∨ f.matterNotVotedOn = .established ∨
      f.quorumNotMet = .established ∨ f.approvalThresholdNotMet = .established) ∧
    (art27ResolutionNonExistent.expected f = .negated ↔
      f.noMeetingHeld = .negated ∧ f.matterNotVotedOn = .negated ∧
      f.quorumNotMet = .negated ∧ f.approvalThresholdNotMet = .negated) := by
  simp [art27ResolutionNonExistent, LegalModel.literal, fsAny, fs_or_est, fs_or_neg]

/-- 第 28 条：决议被法院宣告无效、撤销或确认不成立时，公司须申请撤销对应登记，且不影响与善意相对人形成的民事法律关系。 -/
@[legal_model] structure Art28Facts where
  courtRuledVoid : FactStatus
  courtRevoked : FactStatus
  courtDeclaredNonExistent : FactStatus
  registrationWasFiledOnResolution : FactStatus
  counterpartyBonaFide : FactStatus

@[legal_model] structure Art28Outcome where
  companyMustApplyToCancelRegistration : FactStatus
  bonaFideRelationUnaffected : FactStatus

@[legal_model] def art28PostInvalidationEffects : LegalModel (Art28Facts → Art28Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 28) "1"
      "公司股东会、董事会决议被人民法院宣告无效、撤销或者确认不成立的，公司应当向公司登记机关申请撤销根据该决议已办理的登记。")
    "决议经法院生效裁判否定效力后，已据此办理登记的公司负有申请撤销登记义务；公司据此与善意相对人形成的民事法律关系不受影响。"
    "善意相对人保护以相对人善意为前提，不适用于恶意串通相对人。"
    (fun f =>
      let struck := fsAny [f.courtRuledVoid, f.courtRevoked, f.courtDeclaredNonExistent]
      { companyMustApplyToCancelRegistration := struck.and f.registrationWasFiledOnResolution
        bonaFideRelationUnaffected := struck.and f.counterpartyBonaFide })
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 28) "2"
      "股东会、董事会决议被人民法院宣告无效、撤销或者确认不成立的，公司根据该决议与善意相对人形成的民事法律关系不受影响。",
      .relatedProvision, "第 28 条第 2 款保护善意相对人外部交易安全。"⟩])
    (externalFacts := ["法院裁判结果、对应登记状态及相对人善意须核实。"])

theorem art28_post_invalidation_iff (f : Art28Facts) :
    ((art28PostInvalidationEffects.expected f).companyMustApplyToCancelRegistration = .established ↔
      (f.courtRuledVoid = .established ∨ f.courtRevoked = .established ∨
        f.courtDeclaredNonExistent = .established) ∧
      f.registrationWasFiledOnResolution = .established) ∧
    ((art28PostInvalidationEffects.expected f).companyMustApplyToCancelRegistration = .negated ↔
      (f.courtRuledVoid = .negated ∧ f.courtRevoked = .negated ∧
        f.courtDeclaredNonExistent = .negated) ∨
      f.registrationWasFiledOnResolution = .negated) ∧
    ((art28PostInvalidationEffects.expected f).bonaFideRelationUnaffected = .established ↔
      (f.courtRuledVoid = .established ∨ f.courtRevoked = .established ∨
        f.courtDeclaredNonExistent = .established) ∧
      f.counterpartyBonaFide = .established) ∧
    ((art28PostInvalidationEffects.expected f).bonaFideRelationUnaffected = .negated ↔
      (f.courtRuledVoid = .negated ∧ f.courtRevoked = .negated ∧
        f.courtDeclaredNonExistent = .negated) ∨
      f.counterpartyBonaFide = .negated) := by
  simp [art28PostInvalidationEffects, LegalModel.literal, fsAny,
    fs_and_est, fs_and_neg, fs_or_est, fs_or_neg]

end CnLaw.Semantics.CivilCommercial.CompanyLawGeneralAndGovernance.GeneralProvisions
