import CnLaw.Semantics.CivilCommercial.Company.Part1Common

/-!
# 《中华人民共和国公司法》第三章第一节有限责任公司的设立（第 42–57 条）

正式法名：《中华人民共和国公司法》（2023 年 12 月 29 日第二次修订，2024 年 7 月 1 日施行，
法律编号 `cn_03_007`，版别键 `2023-12-29`）。

## 模块范围与阅读导航
本模块完整建模第三章第一节全部 **16 条**（第 42–57 条）：
- 第 42–46 条：1–50 名股东人数上下限、设立协议、设立行为四款责任体系、共同制定章程与八项必备条款；
- 第 47 条：全体股东认缴出资 5 年内缴足（`CnLaw.TimePeriod.Ymd.addYearsClamped?` 精确闰日截断与起算当日含/不含双候选解释及精确分歧见证）与特别法例外；
- 第 48–50 条：货币与非货币财产出资及禁止高估/低估、按期足额出资与损害赔偿、设立时出资不足/显著低估的其他股东连带责任；
- 第 51–54 条：董事会核查催缴义务、失权制度（≥60 日宽限期、失权通知发出生效、6 个月公历处置期 `addMonthsClamped?` 与接到通知 30 日异议诉讼）、禁止抽逃出资与董监高连带赔偿、未届出资期限加速到期；
- 第 55–57 条：出资证明书、股东名册及有限责任公司股东查阅复制权（含 15 日书面拒绝答复、中介机构委托与全资子公司穿透查阅）。
-/

namespace CnLaw.Semantics.CivilCommercial.CompanyLawGeneralAndGovernance.LlcFormation
open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.LegalModel CnLaw.Interpretation
open CnLaw.Semantics.CivilCommercial.CompanyLawGeneralAndGovernance

/-! ## 第 42–46 条：股东人数、设立协议、设立中责任与章程制定 -/

/-- 第 42 条：有限责任公司由 1 个以上 50 个以下股东出资设立（含两端点 `[1, 50]`）。 -/
@[legal_model] structure Art42Facts where
  shareholderCount : Nat

@[legal_model] def art42LlcShareholderCap : LegalModel (Art42Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 42) "1" "有限责任公司由一个以上五十个以下股东出资设立。")
    "有限责任公司股东人数须在 1 人以上、50 人以下（含 1 人与 50 人）。"
    "股权代持等实际出资人穿透认定由司法解释处理。"
    (fun f => FactStatus.ofBool (decide (1 ≤ f.shareholderCount ∧ f.shareholderCount ≤ 50)))
    (externalFacts := ["设立登记记载的股东总人数须核验章程与股东名册。"])

theorem art42_shareholder_cap_iff (f : Art42Facts) :
    (art42LlcShareholderCap.expected f = .established ↔
      1 ≤ f.shareholderCount ∧ f.shareholderCount ≤ 50) ∧
    (art42LlcShareholderCap.expected f = .negated ↔
      f.shareholderCount = 0 ∨ 50 < f.shareholderCount) := by
  simp only [art42LlcShareholderCap, LegalModel.literal, fs_ofBool_est, fs_ofBool_neg,
    decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · trivial
  · constructor <;> intro h <;> omega

theorem art42_boundary_counts :
    art42LlcShareholderCap.expected ⟨0⟩ = .negated ∧
    art42LlcShareholderCap.expected ⟨1⟩ = .established ∧
    art42LlcShareholderCap.expected ⟨50⟩ = .established ∧
    art42LlcShareholderCap.expected ⟨51⟩ = .negated := by
  decide

/-- 第 43 条：设立时股东可以签订设立协议（任意性规范，明确各方设立期权利义务）。 -/
@[legal_model] structure Art43Facts where
  signedFormationAgreement : FactStatus
  clarifiesFormationRightsDuties : FactStatus

@[legal_model] def art43FormationAgreement : LegalModel (Art43Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 43) "1"
      "有限责任公司设立时的股东可以签订设立协议，明确各自在公司设立过程中的权利和义务。")
    "设立协议属任意性许可；一经签订，须明确各设立时股东在设立过程中的权利义务。"
    "未签订设立协议本身不违反第 43 条。"
    (fun f => fsImplies f.signedFormationAgreement f.clarifiesFormationRightsDuties)
    (externalFacts := ["股东间是否签订书面设立协议及其条款内容须查验。"])

theorem art43_formation_agreement_iff (f : Art43Facts) :
    (art43FormationAgreement.expected f = .established ↔
      f.signedFormationAgreement = .negated ∨ f.clarifiesFormationRightsDuties = .established) ∧
    (art43FormationAgreement.expected f = .negated ↔
      f.signedFormationAgreement = .established ∧ f.clarifiesFormationRightsDuties = .negated) := by
  simp [art43FormationAgreement, LegalModel.literal, fs_implies_est, fs_implies_neg]

/-- 第 44 条：设立公司民事活动后果归属、未成立连带责任、以自己名义交易第三人选择权及过错追偿。 -/
@[legal_model] structure Art44Facts where
  actForCompanyFormation : FactStatus
  companyEstablished : FactStatus
  founderCount : Nat
  actedInOwnName : FactStatus
  causedThirdPartyHarmInDuty : FactStatus
  companyOrFaultlessFounderPaid : FactStatus
  targetFounderAtFault : FactStatus

@[legal_model] structure Art44Outcome where
  companyBearsConsequences : FactStatus
  foundersBearConsequences : FactStatus
  foundersJointClaimsAndDebts : FactStatus
  thirdPartyMayChooseCompanyOrFounder : FactStatus
  recourseAgainstAtFaultFounder : FactStatus

@[legal_model] def art44PreIncorporationLiability : LegalModel (Art44Facts → Art44Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 44) "1"
      "有限责任公司设立时的股东为设立公司从事的民事活动，其法律后果由公司承受。")
    "设立中民事活动在公司成立后由公司承受；公司未成立的由设立时股东承受，2 人以上享有连带债权、承担连带债务；以自己名义从事设立活动的，第三人有权选择请求公司或设立时股东承担责任；履行设立职责致害的，公司或无过错股东赔偿后可向有过错股东追偿。"
    "四款分别输出对应法律效果，严格区分公司成立与未成立两种分支。"
    (fun f =>
      let notEst := f.companyEstablished.not
      let twoOrMore := FactStatus.ofBool (decide (2 ≤ f.founderCount))
      { companyBearsConsequences := f.actForCompanyFormation.and f.companyEstablished
        foundersBearConsequences := f.actForCompanyFormation.and notEst
        foundersJointClaimsAndDebts := FactStatus.all [f.actForCompanyFormation, notEst, twoOrMore]
        thirdPartyMayChooseCompanyOrFounder := f.actForCompanyFormation.and f.actedInOwnName
        recourseAgainstAtFaultFounder := FactStatus.all
          [f.causedThirdPartyHarmInDuty, f.companyOrFaultlessFounderPaid, f.targetFounderAtFault] })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 44) "2"
        "公司未成立的，其法律后果由公司设立时的股东承受；设立时的股东为二人以上的，享有连带债权，承担连带债务。",
        .relatedProvision, "第 44 条第 2 款规定公司未成立时设立时股东连带债权债务。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 44) "3"
        "设立时的股东为设立公司以自己的名义从事民事活动产生的民事责任，第三人有权选择请求公司或者公司设立时的股东承担。",
        .relatedProvision, "第 44 条第 3 款赋予第三人选择请求权。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 44) "4"
        "设立时的股东因履行公司设立职责造成他人损害的，公司或者无过错的股东承担赔偿责任后，可以向有过错的股东追偿。",
        .relatedProvision, "第 44 条第 4 款规定设立职务侵权的过错追偿权。"⟩])
    (externalFacts := ["设立行为目的、公司成立与否、交易名义及过错归属须依事实查明。"])

theorem art44_pre_incorporation_iff (f : Art44Facts) :
    ((art44PreIncorporationLiability.expected f).companyBearsConsequences = .established ↔
      f.actForCompanyFormation = .established ∧ f.companyEstablished = .established) ∧
    ((art44PreIncorporationLiability.expected f).companyBearsConsequences = .negated ↔
      f.actForCompanyFormation = .negated ∨ f.companyEstablished = .negated) ∧
    ((art44PreIncorporationLiability.expected f).foundersBearConsequences = .established ↔
      f.actForCompanyFormation = .established ∧ f.companyEstablished = .negated) ∧
    ((art44PreIncorporationLiability.expected f).foundersBearConsequences = .negated ↔
      f.actForCompanyFormation = .negated ∨ f.companyEstablished = .established) ∧
    ((art44PreIncorporationLiability.expected f).foundersJointClaimsAndDebts = .established ↔
      f.actForCompanyFormation = .established ∧ f.companyEstablished = .negated ∧ 2 ≤ f.founderCount) ∧
    ((art44PreIncorporationLiability.expected f).foundersJointClaimsAndDebts = .negated ↔
      f.actForCompanyFormation = .negated ∨ f.companyEstablished = .established ∨ f.founderCount < 2) ∧
    ((art44PreIncorporationLiability.expected f).thirdPartyMayChooseCompanyOrFounder = .established ↔
      f.actForCompanyFormation = .established ∧ f.actedInOwnName = .established) ∧
    ((art44PreIncorporationLiability.expected f).thirdPartyMayChooseCompanyOrFounder = .negated ↔
      f.actForCompanyFormation = .negated ∨ f.actedInOwnName = .negated) ∧
    ((art44PreIncorporationLiability.expected f).recourseAgainstAtFaultFounder = .established ↔
      f.causedThirdPartyHarmInDuty = .established ∧ f.companyOrFaultlessFounderPaid = .established ∧
      f.targetFounderAtFault = .established) ∧
    ((art44PreIncorporationLiability.expected f).recourseAgainstAtFaultFounder = .negated ↔
      f.causedThirdPartyHarmInDuty = .negated ∨ f.companyOrFaultlessFounderPaid = .negated ∨
      f.targetFounderAtFault = .negated) := by
  simp [art44PreIncorporationLiability, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_not_est, fs_not_neg, fs_ofBool_est, fs_ofBool_neg, Nat.not_le]

/-- 第 45 条：设立有限责任公司应当由股东共同制定公司章程。 -/
@[legal_model] structure Art45Facts where
  jointlyFormulatedByShareholders : FactStatus

@[legal_model] def art45JointCharterFormulation : LegalModel (Art45Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 45) "1" "设立有限责任公司，应当由股东共同制定公司章程。")
    "设立有限责任公司必须由全体股东共同制定公司章程。"
    "一人有限公司由唯一股东依法制定。"
    (fun f => f.jointlyFormulatedByShareholders)
    (externalFacts := ["章程是否为全体设立股东共同制定须查验设立决议与签章。"])

theorem art45_joint_charter_iff (f : Art45Facts) :
    (art45JointCharterFormulation.expected f = .established ↔
      f.jointlyFormulatedByShareholders = .established) ∧
    (art45JointCharterFormulation.expected f = .negated ↔
      f.jointlyFormulatedByShareholders = .negated) := by
  simp [art45JointCharterFormulation, LegalModel.literal]

/-- 第 46 条：有限责任公司章程八项必备事项及全体股东签名或盖章。 -/
@[legal_model] structure Art46Facts where
  hasNameAndDomicile : FactStatus
  hasBusinessScope : FactStatus
  hasRegisteredCapital : FactStatus
  hasShareholderNames : FactStatus
  hasContributionDetails : FactStatus
  hasOrgAndRules : FactStatus
  hasLegalRepRules : FactStatus
  hasOtherMeetingMatters : FactStatus
  signedOrSealedByShareholders : FactStatus

@[legal_model] def art46LlcCharterContents : LegalModel (Art46Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 46) "1"
      "有限责任公司章程应当载明下列事项：\n（一）公司名称和住所；\n（二）公司经营范围；\n（三）公司注册资本；\n（四）股东的姓名或者名称；\n（五）股东的出资额、出资方式和出资日期；\n（六）公司的机构及其产生办法、职权、议事规则；\n（七）公司法定代表人的产生、变更办法；\n（八）股东会认为需要规定的其他事项。")
    "有限责任公司章程须完整载明八项法定事项并由股东签名或者盖章。"
    "不涵盖章程任意记载事项的效力争议。"
    (fun f => FactStatus.all
      [f.hasNameAndDomicile, f.hasBusinessScope, f.hasRegisteredCapital, f.hasShareholderNames,
       f.hasContributionDetails, f.hasOrgAndRules, f.hasLegalRepRules,
       f.hasOtherMeetingMatters, f.signedOrSealedByShareholders])
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 46) "2" "股东应当在公司章程上签名或者盖章。",
      .relatedProvision, "第 46 条第 2 款要求股东签章。"⟩])
    (externalFacts := ["章程文本条款齐备性与签章真实性须由登记档案核验。"])

theorem art46_charter_contents_iff (f : Art46Facts) :
    (art46LlcCharterContents.expected f = .established ↔
      f.hasNameAndDomicile = .established ∧ f.hasBusinessScope = .established ∧
      f.hasRegisteredCapital = .established ∧ f.hasShareholderNames = .established ∧
      f.hasContributionDetails = .established ∧ f.hasOrgAndRules = .established ∧
      f.hasLegalRepRules = .established ∧ f.hasOtherMeetingMatters = .established ∧
      f.signedOrSealedByShareholders = .established) ∧
    (art46LlcCharterContents.expected f = .negated ↔
      f.hasNameAndDomicile = .negated ∨ f.hasBusinessScope = .negated ∨
      f.hasRegisteredCapital = .negated ∨ f.hasShareholderNames = .negated ∨
      f.hasContributionDetails = .negated ∨ f.hasOrgAndRules = .negated ∨
      f.hasLegalRepRules = .negated ∨ f.hasOtherMeetingMatters = .negated ∨
      f.signedOrSealedByShareholders = .negated) := by
  simp [art46LlcCharterContents, LegalModel.literal, FactStatus.all, fs_and_est, fs_and_neg]

/-! ## 第 47–50 条：五年认缴期限（含精确公历与双候选分歧）、非货币出资、违约与设立连带责任 -/

/-- 第 47 条：有限责任公司注册资本与“自公司成立之日起五年内缴足”双口径（排除起算日 vs 含起算日）及特别规定例外。 -/
@[legal_model] structure Art47Facts where
  establishmentDate : Ymd
  scheduledFullPaymentDate : Ymd
  specialRuleApplies : FactStatus
  compliesWithSpecialRule : FactStatus

@[legal_model] structure Art47Outcome where
  within5YearsStartExcluded : Option Bool
  within5YearsStartIncluded : Option Bool
  specialRuleCompliance : FactStatus

@[legal_model] def art47FiveYearCapitalLimit : LegalModel (Art47Facts → Art47Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 47) "1"
      "有限责任公司的注册资本为在公司登记机关登记的全体股东认缴的出资额。全体股东认缴的出资额由股东按照公司章程的规定自公司成立之日起五年内缴足。")
    "一般有限责任公司全体股东认缴出资须自公司成立之日起 5 年内缴足（分别以 `Ymd.addYearsClamped?` 与 `Ymd.addYearsInclusive?` 计算精确公历 5 年期限，处理闰日截断并保留起算当日口径对照）；法律、行政法规及国务院决定对实缴、最低限额或出资期限另有规定的，从其规定。"
    "2024 年 7 月 1 日前存量公司适用国务院《实施注册资本登记管理制度的规定》过渡期，通过 `specialRuleApplies` 显式接入。"
    (fun f =>
      { within5YearsStartExcluded := withinCalendarYears f.establishmentDate f.scheduledFullPaymentDate 5
        within5YearsStartIncluded := withinCalendarYearsInclusive f.establishmentDate f.scheduledFullPaymentDate 5
        specialRuleCompliance := fsImplies f.specialRuleApplies f.compliesWithSpecialRule })
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 47) "2"
      "法律、行政法规以及国务院决定对有限责任公司注册资本实缴、注册资本最低限额、股东出资期限另有规定的，从其规定。",
      .relatedProvision, "第 47 条第 2 款保留法律、行政法规与国务院决定特别规定优先。"⟩])
    (externalFacts := ["公司成立日期（营业执照签发日）、章程约定出资日期及是否属存量/特许行业须核实。"])

theorem art47_five_year_limit_iff (f : Art47Facts) :
    (art47FiveYearCapitalLimit.expected f).within5YearsStartExcluded =
      withinCalendarYears f.establishmentDate f.scheduledFullPaymentDate 5 ∧
    (art47FiveYearCapitalLimit.expected f).within5YearsStartIncluded =
      withinCalendarYearsInclusive f.establishmentDate f.scheduledFullPaymentDate 5 ∧
    ((art47FiveYearCapitalLimit.expected f).specialRuleCompliance = .established ↔
      f.specialRuleApplies = .negated ∨ f.compliesWithSpecialRule = .established) ∧
    ((art47FiveYearCapitalLimit.expected f).specialRuleCompliance = .negated ↔
      f.specialRuleApplies = .established ∧ f.compliesWithSpecialRule = .negated) := by
  simp [art47FiveYearCapitalLimit, LegalModel.literal, fs_implies_est, fs_implies_neg]

/-- 第 47 条第 1 款候选解释 A（按民法典第 201 条起算当日不计入、次日起算满 5 个公历年对应日，待法学复核）。 -/
@[legal_model] def art47StartExcludedCandidate :
    LegalModel (Candidate (Ymd × Ymd)) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 47) "1"
      "有限责任公司的注册资本为在公司登记机关登记的全体股东认缴的出资额。全体股东认缴的出资额由股东按照公司章程的规定自公司成立之日起五年内缴足。")
    "候选解释 A：按《民法典》第 201 条起算当日不计入规则，`Ymd.addYearsClamped? d 5` 作为 5 年届满日（例如 2024-07-01 成立则 2029-07-01 仍属 5 年内）。"
    "标为 `.unverified` 候选解释，与含起算当日口径并列供登记实务与法学复核。"
    { id := "company_art47_start_excluded"
      provisionId := "cn_03_007#art47.1"
      methods := [.literal, .systematic]
      basis := { kind := .statutoryText
                 sourceTitle := "中华人民共和国公司法第47条第1款与民法典第201条"
                 effectiveDate := some 20240701
                 scopeNote := "起算当日不计入、按年对应日届满" }
      status := .unverified
      applies := fun p => p.1.valid = true ∧ p.2.valid = true ∧ p.1.le p.2 = true
      holds := fun p => withinCalendarYears p.1 p.2 5 = some true }

/-- 第 47 条第 1 款候选解释 B（含成立当日计入 5 个完整公历年、前一日届满，待法学复核）。 -/
@[legal_model] def art47StartIncludedCandidate :
    LegalModel (Candidate (Ymd × Ymd)) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 47) "1"
      "有限责任公司的注册资本为在公司登记机关登记的全体股东认缴的出资额。全体股东认缴的出资额由股东按照公司章程的规定自公司成立之日起五年内缴足。")
    "候选解释 B：含成立当日计入规则，`Ymd.addYearsInclusive? d 5` 作为 5 年届满日（例如 2024-07-01 成立则 2029-06-30 届满，2029-07-01 超期）。"
    "标为 `.unverified` 候选解释，与排除起算日口径并列。"
    { id := "company_art47_start_included"
      provisionId := "cn_03_007#art47.1"
      methods := [.literal]
      basis := { kind := .statutoryText
                 sourceTitle := "中华人民共和国公司法第47条第1款（含成立当日口径）"
                 effectiveDate := some 20240701
                 scopeNote := "成立当日计入五年内、对应日前一日届满" }
      status := .unverified
      applies := fun p => p.1.valid = true ∧ p.2.valid = true ∧ p.1.le p.2 = true
      holds := fun p => withinCalendarYearsInclusive p.1 p.2 5 = some true }

/-- 第 47 条第 1 款精确公历闰日截断及两候选解释的非平凡分歧见证（`2024-07-01` → `2029-07-01`）。 -/
theorem art47_calendar_leap_day_and_candidate_disagreement :
    withinCalendarYears ⟨2024, 2, 29⟩ ⟨2029, 2, 28⟩ 5 = some true ∧
    withinCalendarYears ⟨2024, 2, 29⟩ ⟨2029, 3, 1⟩ 5 = some false ∧
    DisagreeOn
      (fun p : Ymd × Ymd => p.1.valid = true ∧ p.2.valid = true ∧ p.1.le p.2 = true)
      art47StartExcludedCandidate.expected.holds
      art47StartIncludedCandidate.expected.holds := by
  refine ⟨by decide, by decide, ⟨(⟨2024, 7, 1⟩, ⟨2029, 7, 1⟩), ?_, ?_⟩⟩
  · decide
  · left
    simp only [art47StartExcludedCandidate, art47StartIncludedCandidate, LegalModel.literal]
    exact ⟨by decide, by decide⟩

/-- 第 47 条双候选解释精确分歧域全称定理：对任意合法有序日期，两候选分歧当且仅当排除起算日口径未超期而含起算日口径已超期。 -/
theorem art47_candidates_exact_disagreement_iff (startDate payDate : Ymd)
    (hv1 : startDate.valid = true) (hv2 : payDate.valid = true)
    (hle : startDate.le payDate = true) :
    (art47StartExcludedCandidate.expected.holds (startDate, payDate) ∧
      ¬ art47StartIncludedCandidate.expected.holds (startDate, payDate)) ↔
    (withinCalendarYears startDate payDate 5 = some true ∧
      withinCalendarYearsInclusive startDate payDate 5 = some false) := by
  simp only [art47StartExcludedCandidate, art47StartIncludedCandidate, LegalModel.literal,
    withinCalendarYearsInclusive, hv1, hv2, hle, Bool.and_self, ↓reduceIte]
  constructor
  · rintro ⟨hex, hnot⟩
    refine ⟨hex, ?_⟩
    cases hinc : startDate.addYearsInclusive? 5 with
    | none =>
      exfalso
      simp [Ymd.addYearsInclusive?, Ymd.addMonthsInclusive?, hv1] at hinc
      split at hinc <;> simp at hinc
    | some dl =>
      simp only [hinc, Option.map_some] at hnot ⊢
      cases hcmp : payDate.le dl with
      | true => exact absurd (congrArg some hcmp) hnot
      | false => rfl
  · rintro ⟨hex, hinc⟩
    refine ⟨hex, ?_⟩
    rw [hinc]
    decide

/-- 第 48 条：货币与非货币财产出资资格、评估作价与禁止高估/低估。 -/
@[legal_model] structure Art48Facts where
  isMonetaryContribution : FactStatus
  canBeValuedInMoney : FactStatus
  lawfullyTransferable : FactStatus
  statutorilyProhibitedAsset : FactStatus
  appraisedAndVerified : FactStatus
  overvaluedOrUndervalued : FactStatus

@[legal_model] def art48ContributionFormsAndValuation : LegalModel (Art48Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 48) "1"
      "股东可以用货币出资，也可以用实物、知识产权、土地使用权、股权、债权等可以用货币估价并可以依法转让的非货币财产作价出资；但是，法律、行政法规规定不得作为出资的财产除外。")
    "货币出资直接适格；非货币财产出资须同时满足可货币估价、可依法转让、不属法定禁止出资财产、经评估核实且未高估或低估作价。"
    "2023 年修订将“股权、债权”明文增列为非货币财产出资示例。"
    (fun f =>
      let validNonMonetary := FactStatus.all
        [f.canBeValuedInMoney, f.lawfullyTransferable, f.statutorilyProhibitedAsset.not,
         f.appraisedAndVerified, f.overvaluedOrUndervalued.not]
      f.isMonetaryContribution.or validNonMonetary)
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 48) "2"
      "对作为出资的非货币财产应当评估作价，核实财产，不得高估或者低估作价。法律、行政法规对评估作价有规定的，从其规定。",
      .relatedProvision, "第 48 条第 2 款设定非货币出资评估核实及禁止高估低估规则。"⟩])
    (externalFacts := ["出资财产属性、评估报告合规性及真实市场公允值须核验。"])

theorem art48_contribution_forms_iff (f : Art48Facts) :
    (art48ContributionFormsAndValuation.expected f = .established ↔
      f.isMonetaryContribution = .established ∨
      (f.canBeValuedInMoney = .established ∧ f.lawfullyTransferable = .established ∧
       f.statutorilyProhibitedAsset = .negated ∧ f.appraisedAndVerified = .established ∧
       f.overvaluedOrUndervalued = .negated)) ∧
    (art48ContributionFormsAndValuation.expected f = .negated ↔
      f.isMonetaryContribution = .negated ∧
      (f.canBeValuedInMoney = .negated ∨ f.lawfullyTransferable = .negated ∨
       f.statutorilyProhibitedAsset = .established ∨ f.appraisedAndVerified = .negated ∨
       f.overvaluedOrUndervalued = .established)) := by
  simp [art48ContributionFormsAndValuation, LegalModel.literal, FactStatus.all,
    fs_or_est, fs_or_neg, fs_and_est, fs_and_neg, fs_not_est, fs_not_neg]

/-- 第 49 条：按期足额出资、银行存入/权属转移手续，以及违约补缴与损害赔偿责任。 -/
@[legal_model] structure Art49Facts where
  paidOnTimeAndFull : FactStatus
  isMonetary : FactStatus
  depositedInCompanyBankAccount : FactStatus
  propertyTransferCompleted : FactStatus
  causedLossToCompany : FactStatus

@[legal_model] structure Art49Outcome where
  contributionDutyFulfilled : FactStatus
  mustPayShortfallAndDamages : FactStatus

@[legal_model] def art49ContributionPerformanceAndDefault : LegalModel (Art49Facts → Art49Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 49) "1" "股东应当按期足额缴纳公司章程规定的各自所认缴的出资额。")
    "股东须按期足额缴纳出资（货币存入公司银行账户、非货币办理财产权转移）；未按期足额缴纳的，须补足出资并对给公司造成的损失承担赔偿责任。"
    "将出资履行合规与违约赔偿责任分离输出。"
    (fun f =>
      let procedureOk := (fsImplies f.isMonetary f.depositedInCompanyBankAccount).and
        (fsImplies f.isMonetary.not f.propertyTransferCompleted)
      let fulfilled := f.paidOnTimeAndFull.and procedureOk
      { contributionDutyFulfilled := fulfilled
        mustPayShortfallAndDamages := fulfilled.not.and f.causedLossToCompany })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 49) "2"
        "股东以货币出资的，应当将货币出资足额存入有限责任公司在银行开设的账户；以非货币财产出资的，应当依法办理其财产权的转移手续。",
        .relatedProvision, "第 49 条第 2 款区分货币存入账户与非货币权属转移。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 49) "3"
        "股东未按期足额缴纳出资的，除应当向公司足额缴纳外，还应当对给公司造成的损失承担赔偿责任。",
        .relatedProvision, "第 49 条第 3 款确立违约股东补缴与损害赔偿责任。"⟩])
    (externalFacts := ["出资实缴凭证、权属过户登记及公司实际损失须核查。"])

theorem art49_contribution_default_iff (f : Art49Facts) :
    ((art49ContributionPerformanceAndDefault.expected f).contributionDutyFulfilled = .established ↔
      f.paidOnTimeAndFull = .established ∧
      (f.isMonetary = .negated ∨ f.depositedInCompanyBankAccount = .established) ∧
      (f.isMonetary = .established ∨ f.propertyTransferCompleted = .established)) ∧
    ((art49ContributionPerformanceAndDefault.expected f).contributionDutyFulfilled = .negated ↔
      f.paidOnTimeAndFull = .negated ∨
      (f.isMonetary = .established ∧ f.depositedInCompanyBankAccount = .negated) ∨
      (f.isMonetary = .negated ∧ f.propertyTransferCompleted = .negated)) ∧
    ((art49ContributionPerformanceAndDefault.expected f).mustPayShortfallAndDamages = .established ↔
      (f.paidOnTimeAndFull = .negated ∨
        (f.isMonetary = .established ∧ f.depositedInCompanyBankAccount = .negated) ∨
        (f.isMonetary = .negated ∧ f.propertyTransferCompleted = .negated)) ∧
      f.causedLossToCompany = .established) ∧
    ((art49ContributionPerformanceAndDefault.expected f).mustPayShortfallAndDamages = .negated ↔
      (f.paidOnTimeAndFull = .established ∧
        (f.isMonetary = .negated ∨ f.depositedInCompanyBankAccount = .established) ∧
        (f.isMonetary = .established ∨ f.propertyTransferCompleted = .established)) ∨
      f.causedLossToCompany = .negated) := by
  simp [art49ContributionPerformanceAndDefault, LegalModel.literal,
    fs_and_est, fs_and_neg, fs_implies_est, fs_implies_neg, fs_not_est, fs_not_neg]

/-- 第 50 条：有限责任公司设立时出资未实缴或非货币财产实际价额显著低于认缴额，其他设立时股东在出资不足范围内承担连带责任。 -/
@[legal_model] structure Art50Facts where
  atFormationStage : FactStatus
  subscribedFen : Nat
  actualPaidOrFairValueFen : Nat
  nonMonetarySignificantlyUndervalued : FactStatus
  unpaidPerCharter : FactStatus

@[legal_model] structure Art50Outcome where
  otherFoundersJointlyLiable : FactStatus
  shortfallCapFen : Nat

@[legal_model] def art50FoundersJointShortfallLiability : LegalModel (Art50Facts → Art50Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 50) "1"
      "有限责任公司设立时，股东未按照公司章程规定实际缴纳出资，或者实际出资的非货币财产的实际价额显著低于所认缴的出资额的，设立时的其他股东与该股东在出资不足的范围内承担连带责任。")
    "仅在公司设立时发生出资未实缴或非货币财产显著低估情形的，其他设立时股东在出资不足差额范围内承担连带责任。"
    "公司增资阶段的出资瑕疵不直接适用第 50 条设立连带责任。"
    (fun f =>
      { otherFoundersJointlyLiable :=
          f.atFormationStage.and (f.unpaidPerCharter.or f.nonMonetarySignificantlyUndervalued)
        shortfallCapFen := f.subscribedFen - f.actualPaidOrFairValueFen })
    (externalFacts := ["认缴额与实际评估公允值（整数分）及是否属设立时股东须核定。"])

theorem art50_founders_joint_liability_iff (f : Art50Facts) :
    ((art50FoundersJointShortfallLiability.expected f).otherFoundersJointlyLiable = .established ↔
      f.atFormationStage = .established ∧
      (f.unpaidPerCharter = .established ∨ f.nonMonetarySignificantlyUndervalued = .established)) ∧
    ((art50FoundersJointShortfallLiability.expected f).otherFoundersJointlyLiable = .negated ↔
      f.atFormationStage = .negated ∨
      (f.unpaidPerCharter = .negated ∧ f.nonMonetarySignificantlyUndervalued = .negated)) ∧
    (art50FoundersJointShortfallLiability.expected f).shortfallCapFen =
      f.subscribedFen - f.actualPaidOrFairValueFen := by
  simp [art50FoundersJointShortfallLiability, LegalModel.literal, fs_and_est, fs_and_neg,
    fs_or_est, fs_or_neg]

/-! ## 第 51–54 条：董事会催缴、股东失权（60 日/6 个月/30 日）、禁止抽逃出资与加速到期 -/

/-- 第 51 条：董事会核查股东出资并发出书面催缴书义务，以及未及时履职致损时负有责任董事的赔偿责任。 -/
@[legal_model] structure Art51Facts where
  boardVerifiedContributions : FactStatus
  shareholderDefaultFound : FactStatus
  writtenCallIssuedByCompany : FactStatus
  untimelyFulfillmentCausedLoss : FactStatus
  directorIsResponsible : FactStatus

@[legal_model] structure Art51Outcome where
  boardCallDutyCompliant : FactStatus
  responsibleDirectorLiable : FactStatus

@[legal_model] def art51BoardCapitalVerificationAndCall : LegalModel (Art51Facts → Art51Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 51) "1"
      "有限责任公司成立后，董事会应当对股东的出资情况进行核查，发现股东未按期足额缴纳公司章程规定的出资的，应当由公司向该股东发出书面催缴书，催缴出资。")
    "董事会须核查股东出资并对发现的逾期股东由公司发出书面催缴书；未及时履行致公司受损的，负有责任的董事承担赔偿责任。"
    "催缴义务与董事问责分离输出，保持未查明状态不塌缩。"
    (fun f =>
      let compliant := f.boardVerifiedContributions.and
        (fsImplies f.shareholderDefaultFound f.writtenCallIssuedByCompany)
      { boardCallDutyCompliant := compliant
        responsibleDirectorLiable := FactStatus.all
          [compliant.not, f.untimelyFulfillmentCausedLoss, f.directorIsResponsible] })
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 51) "2"
      "未及时履行前款规定的义务，给公司造成损失的，负有责任的董事应当承担赔偿责任。",
      .relatedProvision, "第 51 条第 2 款确立负有责任董事的催缴失职赔偿责任。"⟩])
    (externalFacts := ["董事会核查记录、书面催缴书送达与董事责任归属须核实。"])

theorem art51_board_call_iff (f : Art51Facts) :
    ((art51BoardCapitalVerificationAndCall.expected f).boardCallDutyCompliant = .established ↔
      f.boardVerifiedContributions = .established ∧
      (f.shareholderDefaultFound = .negated ∨ f.writtenCallIssuedByCompany = .established)) ∧
    ((art51BoardCapitalVerificationAndCall.expected f).boardCallDutyCompliant = .negated ↔
      f.boardVerifiedContributions = .negated ∨
      (f.shareholderDefaultFound = .established ∧ f.writtenCallIssuedByCompany = .negated)) ∧
    ((art51BoardCapitalVerificationAndCall.expected f).responsibleDirectorLiable = .established ↔
      (f.boardVerifiedContributions = .negated ∨
        (f.shareholderDefaultFound = .established ∧ f.writtenCallIssuedByCompany = .negated)) ∧
      f.untimelyFulfillmentCausedLoss = .established ∧ f.directorIsResponsible = .established) ∧
    ((art51BoardCapitalVerificationAndCall.expected f).responsibleDirectorLiable = .negated ↔
      (f.boardVerifiedContributions = .established ∧
        (f.shareholderDefaultFound = .negated ∨ f.writtenCallIssuedByCompany = .established)) ∨
      f.untimelyFulfillmentCausedLoss = .negated ∨ f.directorIsResponsible = .negated) := by
  simp [art51BoardCapitalVerificationAndCall, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_implies_est, fs_implies_neg, fs_not_est, fs_not_neg]

/-- 第 52 条：股东失权制度——≥60 日宽限期、董事会决议书面通知发出即失权、6 个月转让/减资处置期及接到通知 30 日起诉期（区分纯公历日差辅助值与含法定休假日顺延的法律届满判定）。 -/
@[legal_model] structure Art52Facts where
  writtenCallIssued : FactStatus
  gracePeriodDays : Nat
  stillUnpaidAfterGrace : FactStatus
  boardResolvedForfeiture : FactStatus
  writtenForfeitureNoticeIssued : FactStatus
  forfeitureIssueDate : Ymd
  disposalCheckDate : Ymd
  forfeitedEquityTransferredOrCancelled : FactStatus
  forfeitureNoticeReceiptDate : Ymd
  objectionSuitFilingDate : Ymd
  /-- 法定节假日与工作日日历（供第 52 条第 3 款 30 日起诉期依《民法典》第 203 条 /《民诉法》第 85 条休假日顺延；未查明日期须返回 `.unknown` 以失败关闭）。 -/
  holidaySchedule : DaySchedule

@[legal_model] structure Art52Outcome where
  forfeitureValidlyTriggered : FactStatus
  within6MonthDisposalWindow : Option Bool
  otherShareholdersProRataPayTriggered : Option FactStatus
  /-- 未经法定休假日顺延的纯公历日差辅助值（仅反映 `objectionSuitFilingDate - forfeitureNoticeReceiptDate ≤ 30`，不单独代表起诉期限是否届满）。 -/
  objectionSuitRawCalendarWithin30 : Option Bool
  /-- 法律起诉期限届满三值判定：核验通知发出不晚于接到通知且接到通知不晚于起诉，并按 `holidaySchedule` 适用法定休假日顺延至首个工作日；日历缺证或日期倒序失败关闭返回 `.undetermined`。 -/
  objectionSuitTimelyWithHolidayRollover : FactStatus

@[legal_model] def art52ShareholderForfeiture : LegalModel (Art52Facts → Art52Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 52) "1"
      "股东未按照公司章程规定的出资日期缴纳出资，公司依照前条第一款规定发出书面催缴书催缴出资的，可以载明缴纳出资的宽限期；宽限期自公司发出催缴书之日起，不得少于六十日。宽限期届满，股东仍未履行出资义务的，公司经董事会决议可以向该股东发出失权通知，通知应当以书面形式发出。自通知发出之日起，该股东丧失其未缴纳出资的股权。")
    "书面催缴宽限期不得少于 60 日；宽限期满仍未缴的，经董事会决议发出书面失权通知，自通知发出之日丧失未缴出资股权；6 个月内未转让或减资注销的，由其他股东按出资比例足额缴纳；失权异议诉讼须自接到失权通知之日起 30 日内提起（按《民法典》第 201、203 条与《民诉法》第 85 条适用起算日排除与法定休假日顺延）。"
    "显式刻画失权生效以“发出之日”起算而异议诉讼以“接到之日”起算的法条起算点差异；6 个月期限使用 `Ymd.addMonthsClamped?` 精确公历计算；第 3 款严格区分未经休假日顺延的纯日差辅助值 `objectionSuitRawCalendarWithin30` 与含前置时序校验（发出日 ≤ 接到日 ≤ 起诉日）、法定休假日顺延及日历缺证失败关闭出口的法律届满判定 `objectionSuitTimelyWithHolidayRollover`。"
    (fun f =>
      let validForfeiture := FactStatus.all
        [f.writtenCallIssued, FactStatus.ofBool (decide (60 ≤ f.gracePeriodDays)),
         f.stillUnpaidAfterGrace, f.boardResolvedForfeiture, f.writtenForfeitureNoticeIssued]
      let in6m := withinCalendarMonths f.forfeitureIssueDate f.disposalCheckDate 6
      { forfeitureValidlyTriggered := validForfeiture
        within6MonthDisposalWindow := in6m
        otherShareholdersProRataPayTriggered := in6m.map fun within =>
          FactStatus.all [validForfeiture, FactStatus.ofBool (!within),
            f.forfeitedEquityTransferredOrCancelled.not]
        objectionSuitRawCalendarWithin30 :=
          withinCalendarDays f.forfeitureNoticeReceiptDate f.objectionSuitFilingDate 30 false
        objectionSuitTimelyWithHolidayRollover :=
          withinStatutoryPeriodWithHolidayRollover
            f.forfeitureIssueDate f.forfeitureNoticeReceiptDate f.objectionSuitFilingDate
            (.days 30) f.holidaySchedule })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 52) "2"
        "依照前款规定丧失的股权应当依法转让，或者相应减少注册资本并注销该股权；六个月内未转让或者注销的，由公司其他股东按照其出资比例足额缴纳相应出资。",
        .relatedProvision, "第 52 条第 2 款规定 6 个月处置期及其他股东按比例兜底缴纳义务。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 52) "3"
        "股东对失权有异议的，应当自接到失权通知之日起三十日内，向人民法院提起诉讼。",
        .relatedProvision, "第 52 条第 3 款设定自接到通知起 30 日异议诉讼期，末日为法定休假日的依《民法典》第 203 条与《民诉法》第 85 条顺延至次日或首个工作日。"⟩])
    (externalFacts := ["书面催缴宽限期天数、失权通知发出日与送达日（须满足发出日不晚于送达日）、6 个月处置状态及法定节假日日历须核实。"])

theorem art52_forfeiture_iff (f : Art52Facts) :
    ((art52ShareholderForfeiture.expected f).forfeitureValidlyTriggered = .established ↔
      f.writtenCallIssued = .established ∧ 60 ≤ f.gracePeriodDays ∧
      f.stillUnpaidAfterGrace = .established ∧ f.boardResolvedForfeiture = .established ∧
      f.writtenForfeitureNoticeIssued = .established) ∧
    ((art52ShareholderForfeiture.expected f).forfeitureValidlyTriggered = .negated ↔
      f.writtenCallIssued = .negated ∨ f.gracePeriodDays < 60 ∨
      f.stillUnpaidAfterGrace = .negated ∨ f.boardResolvedForfeiture = .negated ∨
      f.writtenForfeitureNoticeIssued = .negated) ∧
    (art52ShareholderForfeiture.expected f).within6MonthDisposalWindow =
      withinCalendarMonths f.forfeitureIssueDate f.disposalCheckDate 6 ∧
    (art52ShareholderForfeiture.expected f).otherShareholdersProRataPayTriggered =
      ((withinCalendarMonths f.forfeitureIssueDate f.disposalCheckDate 6).map fun within =>
        FactStatus.all
          [FactStatus.all
             [f.writtenCallIssued, FactStatus.ofBool (decide (60 ≤ f.gracePeriodDays)),
              f.stillUnpaidAfterGrace, f.boardResolvedForfeiture, f.writtenForfeitureNoticeIssued],
           FactStatus.ofBool (!within),
           f.forfeitedEquityTransferredOrCancelled.not]) ∧
    (art52ShareholderForfeiture.expected f).objectionSuitRawCalendarWithin30 =
      withinCalendarDays f.forfeitureNoticeReceiptDate f.objectionSuitFilingDate 30 false ∧
    (art52ShareholderForfeiture.expected f).objectionSuitTimelyWithHolidayRollover =
      withinStatutoryPeriodWithHolidayRollover
        f.forfeitureIssueDate f.forfeitureNoticeReceiptDate f.objectionSuitFilingDate
        (.days 30) f.holidaySchedule := by
  simp [art52ShareholderForfeiture, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_ofBool_est, fs_ofBool_neg, Nat.not_le]

/-- 第 52 条 6 个月月末截断及第 3 款 30 日法定休假日顺延、日历缺证与时序有序边界定理：
1. 有序日期下的 6 个月月末截断（`2025-08-31` 发出、`2025-09-01` 接到：`2026-02-28` 在 6 个月内，`2026-03-01` 逾期）；
2. 有序日期下的 2025 年劳动节休假日顺延（`2025-03-31` 发出、`2025-04-01` 接到、`2025-09-30` 处置核对，劳动节 5 月 1 日至 5 日休假、5 月 6 日为首个工作日）：
   - `2025-05-01`（原第 30 日，休假日）：纯日差 `some true`，法律期限 `.established`；
   - `2025-05-02`（纯日差 31 天，仍属法定休假日）：纯日差 `some false`，法律期限 `.established`（不得据纯日差判逾期）；
   - `2025-05-05`（休假末日）：法律期限 `.established`；
   - `2025-05-06`（顺延后法定届满日 / 首个工作日）：法律期限 `.established`；
   - `2025-05-07`（顺延届满次日）：法律期限 `.negated`；
3. 节假日历缺证（`fun _ => .unknown`）时 `2025-05-02` 失败关闭返回 `.undetermined`；
4. 先收后发倒序（`2025-08-31` 发出、`2025-04-01` 接到）失败关闭返回 `.undetermined`。 -/
theorem art52_grace_and_6month_clamping_boundaries :
    let laborDay2025Sched : DaySchedule :=
      ({ rangeStart := ⟨2025, 5, 1⟩
         rangeEnd := ⟨2025, 5, 10⟩
         statutoryHolidays := [⟨2025, 5, 1⟩, ⟨2025, 5, 2⟩, ⟨2025, 5, 5⟩]
         workingWeekends := []
         weekendsAreHolidays := true } : RangeSchedule).classify
    let missingCalSched : DaySchedule := fun _ => .unknown
    let mkCase (issue disposal receipt filing : Ymd) (sched : DaySchedule) : Art52Facts :=
      ⟨.established, 60, .established, .established, .established,
       issue, disposal, .negated, receipt, filing, sched⟩
    (art52ShareholderForfeiture.expected
      (mkCase ⟨2025, 8, 31⟩ ⟨2026, 2, 28⟩ ⟨2025, 9, 1⟩ ⟨2025, 9, 15⟩ missingCalSched)).within6MonthDisposalWindow = some true ∧
    (art52ShareholderForfeiture.expected
      (mkCase ⟨2025, 8, 31⟩ ⟨2026, 3, 1⟩ ⟨2025, 9, 1⟩ ⟨2025, 9, 15⟩ missingCalSched)).within6MonthDisposalWindow = some false ∧
    (art52ShareholderForfeiture.expected
      (mkCase ⟨2025, 3, 31⟩ ⟨2025, 9, 30⟩ ⟨2025, 4, 1⟩ ⟨2025, 5, 1⟩ laborDay2025Sched)).objectionSuitRawCalendarWithin30 = some true ∧
    (art52ShareholderForfeiture.expected
      (mkCase ⟨2025, 3, 31⟩ ⟨2025, 9, 30⟩ ⟨2025, 4, 1⟩ ⟨2025, 5, 1⟩ laborDay2025Sched)).objectionSuitTimelyWithHolidayRollover = .established ∧
    (art52ShareholderForfeiture.expected
      (mkCase ⟨2025, 3, 31⟩ ⟨2025, 9, 30⟩ ⟨2025, 4, 1⟩ ⟨2025, 5, 2⟩ laborDay2025Sched)).objectionSuitRawCalendarWithin30 = some false ∧
    (art52ShareholderForfeiture.expected
      (mkCase ⟨2025, 3, 31⟩ ⟨2025, 9, 30⟩ ⟨2025, 4, 1⟩ ⟨2025, 5, 2⟩ laborDay2025Sched)).objectionSuitTimelyWithHolidayRollover = .established ∧
    (art52ShareholderForfeiture.expected
      (mkCase ⟨2025, 3, 31⟩ ⟨2025, 9, 30⟩ ⟨2025, 4, 1⟩ ⟨2025, 5, 5⟩ laborDay2025Sched)).objectionSuitTimelyWithHolidayRollover = .established ∧
    (art52ShareholderForfeiture.expected
      (mkCase ⟨2025, 3, 31⟩ ⟨2025, 9, 30⟩ ⟨2025, 4, 1⟩ ⟨2025, 5, 6⟩ laborDay2025Sched)).objectionSuitTimelyWithHolidayRollover = .established ∧
    (art52ShareholderForfeiture.expected
      (mkCase ⟨2025, 3, 31⟩ ⟨2025, 9, 30⟩ ⟨2025, 4, 1⟩ ⟨2025, 5, 7⟩ laborDay2025Sched)).objectionSuitTimelyWithHolidayRollover = .negated ∧
    (art52ShareholderForfeiture.expected
      (mkCase ⟨2025, 3, 31⟩ ⟨2025, 9, 30⟩ ⟨2025, 4, 1⟩ ⟨2025, 5, 2⟩ missingCalSched)).objectionSuitTimelyWithHolidayRollover = .undetermined ∧
    (art52ShareholderForfeiture.expected
      (mkCase ⟨2025, 8, 31⟩ ⟨2026, 2, 28⟩ ⟨2025, 4, 1⟩ ⟨2025, 5, 1⟩ laborDay2025Sched)).objectionSuitTimelyWithHolidayRollover = .undetermined := by
  decide

/-- 第 53 条：禁止抽逃出资；违反的须返还出资，造成损失的负有责任的董监高与该股东承担连带赔偿责任。 -/
@[legal_model] structure Art53Facts where
  companyEstablished : FactStatus
  withdrewCapital : FactStatus
  causedLossToCompany : FactStatus
  officerIsResponsible : FactStatus

@[legal_model] structure Art53Outcome where
  shareholderMustReturnCapital : FactStatus
  responsibleOfficerJointlyLiable : FactStatus

@[legal_model] def art53CapitalWithdrawalProhibition : LegalModel (Art53Facts → Art53Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 53) "1" "公司成立后，股东不得抽逃出资。")
    "公司成立后抽逃出资的股东须返还抽逃出资；给公司造成损失的，负有责任的董事、监事、高级管理人员与该股东承担连带赔偿责任。"
    "返还出资本金不以造成额外损失为前提，而董监高连带赔偿责任须同时具备造成损失与负有责任两要件。"
    (fun f =>
      let breach := f.companyEstablished.and f.withdrewCapital
      { shareholderMustReturnCapital := breach
        responsibleOfficerJointlyLiable := FactStatus.all
          [breach, f.causedLossToCompany, f.officerIsResponsible] })
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 53) "2"
      "违反前款规定的，股东应当返还抽逃的出资；给公司造成损失的，负有责任的董事、监事、高级管理人员应当与该股东承担连带赔偿责任。",
      .relatedProvision, "第 53 条第 2 款规定返还出资与负有责任董监高连带赔偿。"⟩])
    (externalFacts := ["抽逃出资行为认定、损失金额及董监高过错责任须司法查明。"])

theorem art53_capital_withdrawal_iff (f : Art53Facts) :
    ((art53CapitalWithdrawalProhibition.expected f).shareholderMustReturnCapital = .established ↔
      f.companyEstablished = .established ∧ f.withdrewCapital = .established) ∧
    ((art53CapitalWithdrawalProhibition.expected f).shareholderMustReturnCapital = .negated ↔
      f.companyEstablished = .negated ∨ f.withdrewCapital = .negated) ∧
    ((art53CapitalWithdrawalProhibition.expected f).responsibleOfficerJointlyLiable = .established ↔
      f.companyEstablished = .established ∧ f.withdrewCapital = .established ∧
      f.causedLossToCompany = .established ∧ f.officerIsResponsible = .established) ∧
    ((art53CapitalWithdrawalProhibition.expected f).responsibleOfficerJointlyLiable = .negated ↔
      f.companyEstablished = .negated ∨ f.withdrewCapital = .negated ∨
      f.causedLossToCompany = .negated ∨ f.officerIsResponsible = .negated) := by
  simp [art53CapitalWithdrawalProhibition, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, and_assoc, or_assoc]

/-- 第 54 条：公司不能清偿到期债务时，公司或已到期债权人均有权要求未届出资期限的股东提前缴纳出资（加速到期）。 -/
@[legal_model] structure Art54Facts where
  companyUnableToPayDueDebts : FactStatus
  shareholderHasUnmaturedSubscription : FactStatus
  claimantIsCompany : FactStatus
  claimantIsMaturedCreditor : FactStatus

@[legal_model] def art54AcceleratedContribution : LegalModel (Art54Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 54) "1"
      "公司不能清偿到期债务的，公司或者已到期债权的债权人有权要求已认缴出资但未届出资期限的股东提前缴纳出资。")
    "公司不能清偿到期债务且股东存在已认缴未届期出资时，公司或者已到期债权的债权人（未到期债权人除外）有权请求该股东提前缴纳出资。"
    "提前缴纳的资金归属公司（入库规则）还是个别清偿由司法解释进一步细化。"
    (fun f => FactStatus.all
      [f.companyUnableToPayDueDebts, f.shareholderHasUnmaturedSubscription,
       f.claimantIsCompany.or f.claimantIsMaturedCreditor])
    (externalFacts := ["公司不能清偿到期债务状态及请求人债权是否已到期须核定。"])

theorem art54_accelerated_contribution_iff (f : Art54Facts) :
    (art54AcceleratedContribution.expected f = .established ↔
      f.companyUnableToPayDueDebts = .established ∧
      f.shareholderHasUnmaturedSubscription = .established ∧
      (f.claimantIsCompany = .established ∨ f.claimantIsMaturedCreditor = .established)) ∧
    (art54AcceleratedContribution.expected f = .negated ↔
      f.companyUnableToPayDueDebts = .negated ∨
      f.shareholderHasUnmaturedSubscription = .negated ∨
      (f.claimantIsCompany = .negated ∧ f.claimantIsMaturedCreditor = .negated)) := by
  simp [art54AcceleratedContribution, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_or_est, fs_or_neg]

/-! ## 第 55–57 条：出资证明书、股东名册与有限责任公司股东查阅复制权（含全资子公司穿透） -/

/-- 第 55 条：出资证明书五项法定记载事项及法定代表人签名并加盖公司公章。 -/
@[legal_model] structure Art55Facts where
  hasCompanyName : FactStatus
  hasEstablishmentDate : FactStatus
  hasRegisteredCapital : FactStatus
  hasShareholderAndContributionInfo : FactStatus
  hasCertNumberAndIssueDate : FactStatus
  signedByLegalRep : FactStatus
  sealedByCompany : FactStatus

@[legal_model] def art55ContributionCertificate : LegalModel (Art55Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 55) "1"
      "有限责任公司成立后，应当向股东签发出资证明书，记载下列事项：\n（一）公司名称；\n（二）公司成立日期；\n（三）公司注册资本；\n（四）股东的姓名或者名称、认缴和实缴的出资额、出资方式和出资日期；\n（五）出资证明书的编号和核发日期。")
    "出资证明书须具备五项法定记载事项，并由法定代表人签名且由公司盖章（缺一不可）。"
    "法定代表人签名与公司盖章为“并”列双要件。"
    (fun f => FactStatus.all
      [f.hasCompanyName, f.hasEstablishmentDate, f.hasRegisteredCapital,
       f.hasShareholderAndContributionInfo, f.hasCertNumberAndIssueDate,
       f.signedByLegalRep, f.sealedByCompany])
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 55) "2" "出资证明书由法定代表人签名，并由公司盖章。",
      .relatedProvision, "第 55 条第 2 款要求法定代表人签名与公司盖章并备。"⟩])
    (externalFacts := ["出资证明书文本记载与签章真伪须查验原件。"])

theorem art55_contribution_cert_iff (f : Art55Facts) :
    (art55ContributionCertificate.expected f = .established ↔
      f.hasCompanyName = .established ∧ f.hasEstablishmentDate = .established ∧
      f.hasRegisteredCapital = .established ∧ f.hasShareholderAndContributionInfo = .established ∧
      f.hasCertNumberAndIssueDate = .established ∧ f.signedByLegalRep = .established ∧
      f.sealedByCompany = .established) ∧
    (art55ContributionCertificate.expected f = .negated ↔
      f.hasCompanyName = .negated ∨ f.hasEstablishmentDate = .negated ∨
      f.hasRegisteredCapital = .negated ∨ f.hasShareholderAndContributionInfo = .negated ∨
      f.hasCertNumberAndIssueDate = .negated ∨ f.signedByLegalRep = .negated ∨
      f.sealedByCompany = .negated) := by
  simp [art55ContributionCertificate, LegalModel.literal, FactStatus.all, fs_and_est, fs_and_neg]

/-- 第 56 条：股东名册四项法定记载事项及记载于股东名册的股东主张行使股东权利效力。 -/
@[legal_model] structure Art56Facts where
  hasNameAndDomicile : FactStatus
  hasContributionInfo : FactStatus
  hasCertNumber : FactStatus
  hasAcquisitionAndLossDates : FactStatus
  recordedOnRegister : FactStatus

@[legal_model] structure Art56Outcome where
  registerCompliant : FactStatus
  mayClaimShareholderRightsByRegister : FactStatus

@[legal_model] def art56ShareholderRegister : LegalModel (Art56Facts → Art56Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 56) "1"
      "有限责任公司应当置备股东名册，记载下列事项：\n（一）股东的姓名或者名称及住所；\n（二）股东认缴和实缴的出资额、出资方式和出资日期；\n（三）出资证明书编号；\n（四）取得和丧失股东资格的日期。")
    "股东名册须完整记载四项内容（2023 年新增取得和丧失股东资格日期）；记载于股东名册的股东可依股东名册向公司主张行使股东权利。"
    "对外部第三人对抗效力另适用第 34 条变更登记规则。"
    (fun f =>
      { registerCompliant := FactStatus.all
          [f.hasNameAndDomicile, f.hasContributionInfo, f.hasCertNumber, f.hasAcquisitionAndLossDates]
        mayClaimShareholderRightsByRegister := f.recordedOnRegister })
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 56) "2" "记载于股东名册的股东，可以依股东名册主张行使股东权利。",
      .relatedProvision, "第 56 条第 2 款确立股东名册内部推定效力。"⟩])
    (externalFacts := ["股东名册置备与记载日期须查验公司档案。"])

theorem art56_shareholder_register_iff (f : Art56Facts) :
    ((art56ShareholderRegister.expected f).registerCompliant = .established ↔
      f.hasNameAndDomicile = .established ∧ f.hasContributionInfo = .established ∧
      f.hasCertNumber = .established ∧ f.hasAcquisitionAndLossDates = .established) ∧
    ((art56ShareholderRegister.expected f).registerCompliant = .negated ↔
      f.hasNameAndDomicile = .negated ∨ f.hasContributionInfo = .negated ∨
      f.hasCertNumber = .negated ∨ f.hasAcquisitionAndLossDates = .negated) ∧
    ((art56ShareholderRegister.expected f).mayClaimShareholderRightsByRegister = .established ↔
      f.recordedOnRegister = .established) ∧
    ((art56ShareholderRegister.expected f).mayClaimShareholderRightsByRegister = .negated ↔
      f.recordedOnRegister = .negated) := by
  simp [art56ShareholderRegister, LegalModel.literal, FactStatus.all, fs_and_est, fs_and_neg]

/-- 第 57 条：有限责任公司股东知情权（一般文件查阅复制、会计账簿凭证查阅及 15 日书面拒绝、中介委托、保密与全资子公司穿透）。 -/
@[legal_model] structure Art57Facts where
  isLlcShareholder : FactStatus
  targetIsWhollyOwnedSubsidiary : FactStatus
  writtenRequestWithPurpose : FactStatus
  reasonableGroundImproperPurposeHarm : FactStatus
  requestDate : Ymd
  refusalReplyDate : Ymd
  writtenRefusalWithReasons : FactStatus
  compliesWithSecrecyAndPrivacyLaws : FactStatus

@[legal_model] structure Art57Outcome where
  mayInspectAndCopyBasicDocs : FactStatus
  accountingBookInspectionPermitted : FactStatus
  refusalProcedureCompliant : Option FactStatus
  mayEngageIntermediaryForBooks : FactStatus
  whollyOwnedSubsidiaryPenetrationPermitted : FactStatus

@[legal_model] def art57LlcInspectionRight : LegalModel (Art57Facts → Art57Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 57) "1"
      "股东有权查阅、复制公司章程、股东名册、股东会会议记录、董事会会议决议、监事会会议决议和财务会计报告。")
    "有限责任公司任意股东（无持股比例或持股期限门槛，对比股份有限公司第 110 条第 2 款 180 日+3%）有权查阅复制基础文件；提出书面请求并说明目的后可查阅会计账簿、会计凭证（除非公司有合理根据证明不正当目的可能损害合法利益）；公司拒绝须自提出书面请求起 15 日内书面答复说明理由；可委托会计师/律所辅助查阅前款会计账簿凭证并穿透至全资子公司，同时负有法定保密义务。"
    "2023 年修订将“会计凭证”、委托中介机构及全资子公司穿透查阅复制全面成文化。"
    (fun f =>
      let basicOk := f.isLlcShareholder.and f.compliesWithSecrecyAndPrivacyLaws
      let booksOk := FactStatus.all
        [f.isLlcShareholder, f.writtenRequestWithPurpose,
         f.reasonableGroundImproperPurposeHarm.not, f.compliesWithSecrecyAndPrivacyLaws]
      let replyIn15 := withinCalendarDays f.requestDate f.refusalReplyDate 15 false
      { mayInspectAndCopyBasicDocs := basicOk
        accountingBookInspectionPermitted := booksOk
        refusalProcedureCompliant := replyIn15.map fun ok =>
          FactStatus.all [f.reasonableGroundImproperPurposeHarm,
            f.writtenRefusalWithReasons, FactStatus.ofBool ok]
        mayEngageIntermediaryForBooks := booksOk
        whollyOwnedSubsidiaryPenetrationPermitted := basicOk.and f.targetIsWhollyOwnedSubsidiary })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 57) "2"
        "股东可以要求查阅公司会计账簿、会计凭证。股东要求查阅公司会计账簿、会计凭证的，应当向公司提出书面请求，说明目的。公司有合理根据认为股东查阅会计账簿、会计凭证有不正当目的，可能损害公司合法利益的，可以拒绝提供查阅，并应当自股东提出书面请求之日起十五日内书面答复股东并说明理由。公司拒绝提供查阅的，股东可以向人民法院提起诉讼。",
        .relatedProvision, "第 57 条第 2 款规定会计账簿与凭证查阅及 15 日书面拒绝答复。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 57) "3"
        "股东查阅前款规定的材料，可以委托会计师事务所、律师事务所等中介机构进行。",
        .relatedProvision, "第 57 条第 3 款允许委托中介机构辅助查阅。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 57) "4"
        "股东及其委托的会计师事务所、律师事务所等中介机构查阅、复制有关材料，应当遵守有关保护国家秘密、商业秘密、个人隐私、个人信息等法律、行政法规的规定。",
        .relatedProvision, "第 57 条第 4 款设定保密与个人信息保护义务。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 57) "5"
        "股东要求查阅、复制公司全资子公司相关材料的，适用前四款的规定。",
        .relatedProvision, "第 57 条第 5 款确立全资子公司穿透知情权。"⟩])
    (externalFacts := ["股东身份、书面目的、不正当目的合理根据及 15 日书面答复日期须核实。"])

theorem art57_inspection_right_iff (f : Art57Facts) :
    ((art57LlcInspectionRight.expected f).mayInspectAndCopyBasicDocs = .established ↔
      f.isLlcShareholder = .established ∧ f.compliesWithSecrecyAndPrivacyLaws = .established) ∧
    ((art57LlcInspectionRight.expected f).mayInspectAndCopyBasicDocs = .negated ↔
      f.isLlcShareholder = .negated ∨ f.compliesWithSecrecyAndPrivacyLaws = .negated) ∧
    ((art57LlcInspectionRight.expected f).accountingBookInspectionPermitted = .established ↔
      f.isLlcShareholder = .established ∧ f.writtenRequestWithPurpose = .established ∧
      f.reasonableGroundImproperPurposeHarm = .negated ∧ f.compliesWithSecrecyAndPrivacyLaws = .established) ∧
    ((art57LlcInspectionRight.expected f).accountingBookInspectionPermitted = .negated ↔
      f.isLlcShareholder = .negated ∨ f.writtenRequestWithPurpose = .negated ∨
      f.reasonableGroundImproperPurposeHarm = .established ∨ f.compliesWithSecrecyAndPrivacyLaws = .negated) ∧
    (art57LlcInspectionRight.expected f).refusalProcedureCompliant =
      ((withinCalendarDays f.requestDate f.refusalReplyDate 15 false).map fun ok =>
        FactStatus.all [f.reasonableGroundImproperPurposeHarm,
          f.writtenRefusalWithReasons, FactStatus.ofBool ok]) ∧
    ((art57LlcInspectionRight.expected f).mayEngageIntermediaryForBooks = .established ↔
      f.isLlcShareholder = .established ∧ f.writtenRequestWithPurpose = .established ∧
      f.reasonableGroundImproperPurposeHarm = .negated ∧ f.compliesWithSecrecyAndPrivacyLaws = .established) ∧
    ((art57LlcInspectionRight.expected f).mayEngageIntermediaryForBooks = .negated ↔
      f.isLlcShareholder = .negated ∨ f.writtenRequestWithPurpose = .negated ∨
      f.reasonableGroundImproperPurposeHarm = .established ∨ f.compliesWithSecrecyAndPrivacyLaws = .negated) ∧
    ((art57LlcInspectionRight.expected f).whollyOwnedSubsidiaryPenetrationPermitted = .established ↔
      f.isLlcShareholder = .established ∧ f.compliesWithSecrecyAndPrivacyLaws = .established ∧
      f.targetIsWhollyOwnedSubsidiary = .established) ∧
    ((art57LlcInspectionRight.expected f).whollyOwnedSubsidiaryPenetrationPermitted = .negated ↔
      f.isLlcShareholder = .negated ∨ f.compliesWithSecrecyAndPrivacyLaws = .negated ∨
      f.targetIsWhollyOwnedSubsidiary = .negated) := by
  simp [art57LlcInspectionRight, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_not_est, fs_not_neg, and_assoc, or_assoc]

end CnLaw.Semantics.CivilCommercial.CompanyLawGeneralAndGovernance.LlcFormation
