import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Economic.Audit.Organization
import CnLaw.Semantics.Economic.AssetAppraisalAndAudit.AuditInstitutions

/-!
# 《中华人民共和国审计法》第三章审计机关职责、管辖分工与禁止授权硬边界
2021-10-23 修正，2022-01-01 施行。全国目录编号 `cn_05_021`；
复用 `auditFamily`（`CnLaw.Semantics.Economic.Audit.Organization`）；
条文逐字核对自固定官方镜像 `法律/审计法`（`lexifina/china-law@8cfb75cfc5`）。

## 模块范围与阅读导航（第 18–33 条全章覆盖）
- **第 18–20 条**：本级各部门与下级政府预算执行和决算审计、中央与地方预算执行审计结果报告双轨体制、**审计署对中央银行财务收支的排他性审计职权**；
- **第 21–25 条**：事业组织审计、国有企事业与控股主导金融企业审计及**第 22 条第 2 款审计署对非国有金融机构特别审计的四重硬门控**（重大利益 + 经济安全 + 国务院批准 + 审计署专属）、政府投资建设与重大公共工程审计、国有资源资产与四类公共资金审计、国际组织与外国政府援助贷款项目审计；
- **第 26–30 条**：重大经济社会政策措施贯彻落实审计（须经批准的审计项目计划安排）、其他法律法规兜底审计事项、全面审计与专项审计方式、财政收支专项审计调查与双报告、经济社会运行风险隐患及时报告/通报；
- **第 31–33 条**：审计管辖确定双依据（财政财务隶属或国有资源资产监管关系）、共同上级审计机关解决管辖争议、**第 31 条第 3 款绝对禁止授权红线（第 18、19、20 条事项绝对不得授权下级审计机关）**与直接审计防重复限制、内部审计制度及业务指导监督、社会审计机构相关报告核查权。
-/

namespace CnLaw.Semantics.Economic.AssetAppraisalAndAudit.AuditMandate

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Economic.Audit
open CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Economic.AssetAppraisalAndAudit.AuditInstitutions

@[legal_auxiliary "三值析取成立的等价刻画"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立的等价刻画"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-! ## 第 18–20 条：预算执行审计、中央/地方双轨结果报告与中央银行排他审计 -/

@[legal_model] def art18BudgetExecutionAudit :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := auditFamily.source .amended2021 18 "1"
        "审计机关对本级各部门（含直属单位）和下级政府预算的执行情况和决算以及其他财政收支情况，进行审计监督。"
     methods := [.literal]
     conclusion := "审计机关对本级各部门（含直属单位）或下级政府的预算执行、决算及其他财政收支，均具法定审计监督职责。"
     scopeNote := "本条属于第 31 条第 3 款明确禁止上级审计机关授权下级审计机关代为审计的事项。"
     externalFacts := ["审计机关身份、被审计对象为本级部门（含直属单位）或下级政府、事项属预算执行/决算/其他财政收支。"] },
   fun isAuditOrgan isSameLevelDept isLowerGov isBudgetOrFiscal =>
     gated isAuditOrgan ((isSameLevelDept.or isLowerGov).and isBudgetOrFiscal)⟩

theorem art18_budget_audit_iff (o d l f : FactStatus) :
    art18BudgetExecutionAudit.expected o d l f = .established ↔
      o = .established ∧ (d = .established ∨ l = .established) ∧ f = .established := by
  cases o <;>
    simp [art18BudgetExecutionAudit, gated, FactStatus.and_eq_established_iff, or_eq_established_iff]

@[legal_model] structure Art19BudgetReportResult where
  centralReportToPremierMet : FactStatus
  localDualReportMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art19BudgetResultReport :
    LegalModel (Bool → FactStatus → FactStatus → FactStatus → FactStatus →
      Art19BudgetReportResult) :=
  ⟨{ source := auditFamily.source .amended2021 19 "1"
        "审计署在国务院总理领导下，对中央预算执行情况、决算草案以及其他财政收支情况进行审计监督，向国务院总理提出审计结果报告。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨auditFamily.source .amended2021 19 "2"
         "地方各级审计机关分别在省长、自治区主席、市长、州长、县长、区长和上一级审计机关的领导下，对本级预算执行情况、决算草案以及其他财政收支情况进行审计监督，向本级人民政府和上一级审计机关提出审计结果报告。",
        .relatedProvision, "第 19 条第 2 款地方各级审计机关须双线向本级政府和上一级审计机关报告。"⟩]
     conclusion := "中央预算审计结果报告由审计署向国务院总理提出；地方本级预算审计结果报告由地方审计机关同时向本级人民政府和上一级审计机关提出。"
     scopeNote := "本条亦属第 31 条第 3 款绝对禁止授权下级审计机关的事项。"
     externalFacts := ["审计机关是否为审计署、领导程序合规、已向国务院总理报告、已向本级人民政府报告、已向上一级审计机关报告。"] },
   fun isNAO leadershipOk reportedPremier reportedSameGov reportedSuperior =>
     if isNAO then
       ⟨leadershipOk.and reportedPremier, .negated⟩
     else
       ⟨.negated, leadershipOk.and (reportedSameGov.and reportedSuperior)⟩⟩

theorem art19_central_vs_local_report_iff (l p g s : FactStatus) :
    ((art19BudgetResultReport.expected true l p g s).centralReportToPremierMet = .established ↔
      l = .established ∧ p = .established) ∧
    ((art19BudgetResultReport.expected false l p g s).localDualReportMet = .established ↔
      l = .established ∧ g = .established ∧ s = .established) := by
  simp [art19BudgetResultReport, FactStatus.and_eq_established_iff]

/-- 第 20 条：审计署对中央银行财务收支的专属排他审计职权。 -/
@[legal_model] def art20CentralBankAudit : LegalModel (OrgId → FactStatus → FactStatus) :=
  ⟨{ source := auditFamily.source .amended2021 20 "1"
        "审计署对中央银行的财务收支，进行审计监督。"
     methods := [.literal, .systematic]
     supporting := [⟨nationalAuditIdentity.reading.source, .relatedProvision,
       "审计署组织标识 naoOrgId。"⟩]
     conclusion := "仅有审计署（naoOrgId）对中央银行财务收支享有审计监督权，地方各级审计机关不具管辖权且不得依第 31 条第 3 款获授权。"
     scopeNote := "仅核对机关专属管辖与标的属中央银行财务收支。"
     externalFacts := ["实施审计机关标识、审计对象为中央银行财务收支。"] },
   fun organ isCentralBankFinancial =>
     (FactStatus.ofBool (decide (organ = nationalAuditIdentity.expected))).and
       isCentralBankFinancial⟩

theorem art20_central_bank_exclusive_to_nao (org : OrgId) (cb : FactStatus) :
    art20CentralBankAudit.expected org cb = .established ↔
      org = naoOrgId ∧ cb = .established := by
  by_cases h : org = naoOrgId
  · subst h
    simp [art20CentralBankAudit, nationalAuditIdentity, FactStatus.ofBool,
      FactStatus.and_eq_established_iff]
  · simp [art20CentralBankAudit, nationalAuditIdentity, h, FactStatus.ofBool, FactStatus.and]

/-! ## 第 21–25 条：事业组织、国有与特别金融审计、政府投资工程、公共资金与外援贷款 -/

@[legal_model] def art21PublicInstitutionAudit :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := auditFamily.source .amended2021 21 "1"
        "审计机关对国家的事业组织和使用财政资金的其他事业组织的财务收支，进行审计监督。"
     methods := [.literal]
     conclusion := "国家的事业组织，或虽非国家设立但使用财政资金的其他事业组织，其财务收支均纳入审计监督范围。"
     scopeNote := "完全不使用财政资金的非国家事业组织不落入本条。"
     externalFacts := ["审计机关身份、是否属于国家的事业组织、是否属于使用财政资金的其他事业组织。"] },
   fun isAuditOrgan isStateInst isOtherUsingFiscal =>
     gated isAuditOrgan (isStateInst.or isOtherUsingFiscal)⟩

theorem art21_public_institution_iff (o s f : FactStatus) :
    art21PublicInstitutionAudit.expected o s f = .established ↔
      o = .established ∧ (s = .established ∨ f = .established) := by
  cases o <;> simp [art21PublicInstitutionAudit, gated, or_eq_established_iff]

@[legal_model] structure Art22FinancialAuditInput where
  organ : OrgId
  isStateEnterpriseOrFinancial : FactStatus
  isStateControllingOrDominant : FactStatus
  isOtherFinancialInstitution : FactStatus
  majorNationalFiscalFinancialInterest : FactStatus
  forNationalEconomicSecurity : FactStatus
  approvedByStateCouncil : FactStatus

@[legal_model] structure Art22FinancialAuditResult where
  ordinaryStateAuditCovered : FactStatus
  extraordinaryNaoAuditPermitted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def assessArt22EnterpriseAndFinancialAudit :
    LegalModel (Art22FinancialAuditInput → Art22FinancialAuditResult) :=
  ⟨{ source := auditFamily.source .amended2021 22 "2"
        "遇有涉及国家财政金融重大利益情形，为维护国家经济安全，经国务院批准，审计署可以对前款规定以外的金融机构进行专项审计调查或者审计。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨auditFamily.source .amended2021 22 "1"
         "审计机关对国有企业、国有金融机构和国有资本占控股地位或者主导地位的企业、金融机构的资产、负债、损益以及其他财务收支情况，进行审计监督。",
        .relatedProvision, "第 22 条第 1 款国有及国有资本控股或主导企事业单位/金融机构常规审计。"⟩]
     conclusion := "第 1 款覆盖国有及国有资本控股或主导的企业、金融机构；第 2 款针对非国有金融机构特别审计或调查设置四重硬门控：须为审计署实施、涉国家财政金融重大利益、为维护国家经济安全并经国务院批准。"
     scopeNote := "地方审计机关不得援引第 2 款直接审计非国有民营金融机构；缺少国务院批准亦不得启动第 2 款。"
     externalFacts := ["审计机关身份、被审主体产权属性、重大国家财政金融利益、维护国家经济安全目的及国务院批准事实。"] },
   fun inp =>
     let isNAO := FactStatus.ofBool (decide (inp.organ = nationalAuditIdentity.expected))
     ⟨inp.isStateEnterpriseOrFinancial.or inp.isStateControllingOrDominant,
      allEstablished [isNAO, inp.isOtherFinancialInstitution,
        inp.majorNationalFiscalFinancialInterest,
        inp.forNationalEconomicSecurity, inp.approvedByStateCouncil]⟩⟩

theorem art22_extraordinary_audit_requires_nao_and_state_council
    (inp : Art22FinancialAuditInput) :
    (assessArt22EnterpriseAndFinancialAudit.expected inp).extraordinaryNaoAuditPermitted =
        .established ↔
      inp.organ = naoOrgId ∧
      inp.isOtherFinancialInstitution = .established ∧
      inp.majorNationalFiscalFinancialInterest = .established ∧
      inp.forNationalEconomicSecurity = .established ∧
      inp.approvedByStateCouncil = .established := by
  cases inp with
  | mk org st dom oth maj sec app =>
    by_cases ho : org = naoOrgId
    · subst ho
      simp [assessArt22EnterpriseAndFinancialAudit, nationalAuditIdentity, allEstablished,
        FactStatus.ofBool, FactStatus.and_eq_established_iff]
    · simp [assessArt22EnterpriseAndFinancialAudit, nationalAuditIdentity, ho, allEstablished,
        FactStatus.ofBool, FactStatus.and]

@[legal_model] def art23PublicConstructionAudit :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := auditFamily.source .amended2021 23 "1"
        "审计机关对政府投资和以政府投资为主的建设项目的预算执行情况和决算，对其他关系国家利益和公共利益的重大公共工程项目的资金管理使用和建设运营情况，进行审计监督。"
     methods := [.literal]
     conclusion := "政府投资/以政府投资为主的建设项目（预算执行与决算），以及其他关系国家利益和公共利益的重大公共工程项目（资金管理使用与建设运营），均属审计监督职责。"
     scopeNote := "纯商业非公共利益且非政府投资为主的工程不落入本条。"
     externalFacts := ["审计机关身份、政府投资/以政府投资为主项目属性、关系国家利益和公共利益的重大公共工程属性。"] },
   fun isAuditOrgan isGovInvestedProject isMajorPublicInterestProject =>
     gated isAuditOrgan (isGovInvestedProject.or isMajorPublicInterestProject)⟩

theorem art23_construction_audit_iff (o g p : FactStatus) :
    art23PublicConstructionAudit.expected o g p = .established ↔
      o = .established ∧ (g = .established ∨ p = .established) := by
  cases o <;> simp [art23PublicConstructionAudit, gated, or_eq_established_iff]

/-- 第 24 条第 2 款明列的四类公共资金范围。 -/
@[legal_model, legal_non_action] inductive PublicFundCategory where
  | socialInsuranceFund
  | nationalSocialSecurityFund
  | socialDonationFund
  | otherPublicFunds
  deriving DecidableEq, Repr

@[legal_model] def publicFundCategories : LegalModel (List PublicFundCategory) :=
  ⟨{ source := auditFamily.source .amended2021 24 "2"
        "审计机关对政府部门管理的和其他单位受政府委托管理的社会保险基金、全国社会保障基金、社会捐赠资金以及其他公共资金的财务收支，进行审计监督。"
     methods := [.literal]
     conclusion := "政府部门管理或受政府委托管理的社会保险基金、全国社会保障基金、社会捐赠资金及其他公共资金均受审计监督。"
     scopeNote := "须同时核实管理主体为政府部门或受政府委托的其他单位。" },
   [.socialInsuranceFund, .nationalSocialSecurityFund,
    .socialDonationFund, .otherPublicFunds]⟩

@[legal_model] def publicFundCategoryTerms :
    LegalModel.EnumerationMapping publicFundCategories :=
  { entries := [
      ("社会保险基金", [.socialInsuranceFund]),
      ("全国社会保障基金", [.nationalSocialSecurityFund]),
      ("社会捐赠资金", [.socialDonationFund]),
      ("其他公共资金", [.otherPublicFunds])
    ] }

@[legal_model] def art24ResourcesAndPublicFundsAudit :
    LegalModel (FactStatus → FactStatus → FactStatus → Option PublicFundCategory → FactStatus) :=
  ⟨{ source := auditFamily.source .amended2021 24 "1"
        "审计机关对国有资源、国有资产，进行审计监督。"
     methods := [.literal, .systematic]
     supporting := [⟨publicFundCategories.reading.source, .relatedProvision,
       "第 24 条第 2 款四类受政府部门管理或委托管理的公共资金。"⟩]
     conclusion := "国有资源或国有资产直接纳入审计监督；社会保险等四类公共资金在由政府部门管理或受政府委托管理时纳入审计监督。"
     scopeNote := "不受政府委托的纯私人公益基金不落入第 2 款范围。"
     externalFacts := ["审计机关身份、国有资源或国有资产属性、政府部门管理或受政府委托管理事实、公共资金类别。"] },
   fun isAuditOrgan isStateResourceOrAsset managedByOrEntrustedByGov fundKind =>
     let fundOk := match fundKind with
       | none => FactStatus.negated
       | some k => FactStatus.ofBool (decide (k ∈ publicFundCategories.expected))
     gated isAuditOrgan (isStateResourceOrAsset.or (managedByOrEntrustedByGov.and fundOk))⟩

theorem art24_resources_or_funds_iff (k : PublicFundCategory) (r m : FactStatus) :
    art24ResourcesAndPublicFundsAudit.expected .established r m (some k) = .established ↔
      r = .established ∨ m = .established := by
  cases k <;> cases r <;> cases m <;> decide

@[legal_model] def art25InternationalAidLoanAudit :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := auditFamily.source .amended2021 25 "1"
        "审计机关对国际组织和外国政府援助、贷款项目的财务收支，进行审计监督。"
     methods := [.literal]
     conclusion := "国际组织或外国政府的援助项目、贷款项目，其财务收支均纳入审计机关监督范围。"
     scopeNote := "商业外资借款不属于国际组织或外国政府援助/贷款项目。"
     externalFacts := ["审计机关身份、来源为国际组织或外国政府、项目为援助或贷款项目。"] },
   fun isAuditOrgan fromIntlOrgOrForeignGov isAidOrLoanProject =>
     gated isAuditOrgan (fromIntlOrgOrForeignGov.and isAidOrLoanProject)⟩

theorem art25_aid_loan_iff (o f a : FactStatus) :
    art25InternationalAidLoanAudit.expected o f a = .established ↔
      o = .established ∧ f = .established ∧ a = .established := by
  cases o <;> cases f <;> cases a <;> decide

/-! ## 第 26–30 条：政策跟踪、兜底事项、审计方式、专项调查与风险隐患报告 -/

@[legal_model] def art26PolicyImplementationAudit :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := auditFamily.source .amended2021 26 "1"
        "根据经批准的审计项目计划安排，审计机关可以对被审计单位贯彻落实国家重大经济社会政策措施情况进行审计监督。"
     methods := [.literal]
     conclusion := "开展国家重大经济社会政策措施贯彻落实情况审计，以经批准的审计项目计划安排为前置条件。"
     scopeNote := "未经批准的审计项目计划安排不得随意援引本条实施政策跟踪审计。"
     externalFacts := ["审计机关身份、已纳入经批准的审计项目计划、事项属贯彻落实国家重大经济社会政策措施。"] },
   fun isAuditOrgan approvedPlan majorPolicyMatter =>
     gated isAuditOrgan (approvedPlan.and majorPolicyMatter)⟩

theorem art26_policy_audit_requires_approved_plan (o p m : FactStatus) :
    art26PolicyImplementationAudit.expected o p m = .established ↔
      o = .established ∧ p = .established ∧ m = .established := by
  cases o <;> cases p <;> cases m <;> decide

@[legal_model] def art27ResidualStatutoryAudit :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := auditFamily.source .amended2021 27 "1"
        "除本法规定的审计事项外，审计机关对其他法律、行政法规规定应当由审计机关进行审计的事项，依照本法和有关法律、行政法规的规定进行审计监督。"
     methods := [.literal]
     conclusion := "本法列举事项之外，仅当其他法律或行政法规明文规定应由审计机关审计时，方取得本条兜底审计权限。"
     scopeNote := "部门规章或地方规范性文件不构成“其他法律、行政法规”的扩张授权。"
     externalFacts := ["审计机关身份、存在其他法律或行政法规明文规定、依照本法及有关法律行政法规实施。"] },
   fun isAuditOrgan prescribedByOtherLawOrAdminReg followsApplicableNorms =>
     gated isAuditOrgan (prescribedByOtherLawOrAdminReg.and followsApplicableNorms)⟩

theorem art27_residual_audit_iff (o p f : FactStatus) :
    art27ResidualStatutoryAudit.expected o p f = .established ↔
      o = .established ∧ p = .established ∧ f = .established := by
  cases o <;> cases p <;> cases f <;> decide

/-- 第 28 条明列的两种审计组织方式。 -/
@[legal_model, legal_non_action] inductive AuditScopeMode where
  | comprehensiveAudit
  | specialItemAudit
  deriving DecidableEq, Repr

@[legal_model] def auditScopeModes : LegalModel (List AuditScopeMode) :=
  ⟨{ source := auditFamily.source .amended2021 28 "1"
        "审计机关可以对被审计单位依法应当接受审计的事项进行全面审计，也可以对其中的特定事项进行专项审计。"
     methods := [.literal]
     conclusion := "审计机关可在全面审计与特定事项专项审计之间依法选择。"
     scopeNote := "须以被审计事项本身依法属于受审范围为前提。" },
   [.comprehensiveAudit, .specialItemAudit]⟩

@[legal_model] def auditScopeModeTerms : LegalModel.EnumerationMapping auditScopeModes :=
  { entries := [
      ("全面审计", [.comprehensiveAudit]),
      ("专项审计", [.specialItemAudit])
    ] }

@[legal_model] def art28AuditModePermitted :
    LegalModel (FactStatus → AuditScopeMode → FactStatus) :=
  ⟨{ source := auditScopeModes.reading.source
     methods := [.literal]
     conclusion := "对依法应当接受审计的事项，全面审计与专项审计均获法律许可。"
     scopeNote := "不得以专项审计名义超越法定受审事项边界。"
     externalFacts := ["拟审计事项依法属于被审计单位应当接受审计的范围。"] },
   fun auditableMatter mode =>
     auditableMatter.and (FactStatus.ofBool (decide (mode ∈ auditScopeModes.expected)))⟩

theorem art28_audit_mode_iff (a : FactStatus) (m : AuditScopeMode) :
    art28AuditModePermitted.expected a m = .established ↔ a = .established := by
  cases a <;> cases m <;> decide

@[legal_model] def art29SpecialInvestigation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := auditFamily.source .amended2021 29 "1"
        "审计机关有权对与国家财政收支有关的特定事项，向有关地方、部门、单位进行专项审计调查，并向本级人民政府和上一级审计机关报告审计调查结果。"
     methods := [.literal]
     conclusion := "专项审计调查须围绕与国家财政收支有关的特定事项展开，并同时向本级人民政府和上一级审计机关报告调查结果。"
     scopeNote := "专项审计调查并不替代对违法行为作出审计决定的法定程序。"
     externalFacts := ["审计机关身份、事项与国家财政收支有关、已向本级政府报告、已向上一级审计机关报告。"] },
   fun isAuditOrgan fiscalRelated reportedSameGov reportedSuperior =>
     gated isAuditOrgan (allEstablished [fiscalRelated, reportedSameGov, reportedSuperior])⟩

theorem art29_special_investigation_iff (o f g s : FactStatus) :
    art29SpecialInvestigation.expected o f g s = .established ↔
      o = .established ∧ f = .established ∧ g = .established ∧ s = .established := by
  cases o <;>
    simp [art29SpecialInvestigation, gated, allEstablished, FactStatus.and_eq_established_iff]

@[legal_model] def art30RiskHazardAlert :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := auditFamily.source .amended2021 30 "1"
        "审计机关履行审计监督职责，发现经济社会运行中存在风险隐患的，应当及时向本级人民政府报告或者向有关主管机关、单位通报。"
     methods := [.literal]
     conclusion := "履职中发现经济社会运行风险隐患的，及时向本级人民政府报告或向有关主管机关、单位通报任一到位，即履行本条警示义务。"
     scopeNote := "两种渠道为析取关系；发现风险隐患而既不报告也不通报即未履职。"
     externalFacts := ["履职中发现经济社会运行风险隐患、及时向本级政府报告、及时向有关主管机关单位通报。"] },
   fun inDuty riskFound reportedGov notifiedAuthority =>
     gated (inDuty.and riskFound) (reportedGov.or notifiedAuthority)⟩

theorem art30_risk_alert_iff (r g n : FactStatus) :
    art30RiskHazardAlert.expected .established r g n = .established ↔
      r = .established ∧ (g = .established ∨ n = .established) := by
  cases r <;> cases g <;> cases n <;> decide

/-! ## 第 31–33 条：管辖分工、第 18–20 条绝对禁止授权红线、内部审计与社会审计核查 -/

/-- 第 31 条第 3 款用于刻画可授权事项与绝对禁止授权红线（第 18、19、20 条）的事项索引编码。 -/
@[legal_auxiliary "审计法第三章条款编号归类，用于判定第 31 条第 3 款是否落入第 18–20 条禁止授权红线"]
inductive AuditMatterArticle where
  | art18BudgetExecution
  | art19BudgetDraftReport
  | art20CentralBank
  | art21To27OtherMandate
  deriving DecidableEq, Repr

@[legal_model] structure Art31JurisdictionResult where
  jurisdictionEstablished : FactStatus
  disputeResolvedByCommonSuperior : FactStatus
  delegationToLowerPermitted : FactStatus
  directAuditBySuperiorPermitted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def assessArt31Jurisdiction :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      AuditMatterArticle → FactStatus → FactStatus → FactStatus → Art31JurisdictionResult) :=
  ⟨{ source := auditFamily.source .amended2021 31 "3"
        "上级审计机关对其审计管辖范围内的审计事项，可以授权下级审计机关进行审计，但本法第十八条至第二十条规定的审计事项不得进行授权；上级审计机关对下级审计机关审计管辖范围内的重大审计事项，可以直接进行审计，但是应当防止不必要的重复审计。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨auditFamily.source .amended2021 31 "1"
         "审计机关根据被审计单位的财政、财务隶属关系或者国有资源、国有资产监督管理关系，确定审计管辖范围。",
        .relatedProvision, "第 31 条第 1 款审计管辖双确定依据。"⟩,
       ⟨auditFamily.source .amended2021 31 "2"
         "审计机关之间对审计管辖范围有争议的，由其共同的上级审计机关确定。",
        .relatedProvision, "第 31 条第 2 款管辖争议由共同上级审计机关指定。"⟩]
     conclusion := "审计管辖依财政财务隶属或国有资源资产监管关系确定；争议由共同上级确定；上级审计机关不得将第 18、19、20 条审计事项授权下级审计；直接提级审计下级重大事项须防止不必要的重复审计。"
     scopeNote := "第 18–20 条禁止授权为无例外硬红线，即便上级审计机关书面授权亦依法无效。"
     externalFacts := ["财政财务隶属关系、国有资源资产监管关系、管辖争议存在、共同上级指定、审计事项条款、属上级管辖、下级管辖重大事项、避免不必要重复审计。"] },
   fun fiscalSubord stateAssetSuperv hasDispute commonSuperiorDecided
       matter inSuperiorJurisdiction isMajorLowerMatter avoidsDuplicate =>
     let nonDelegable := match matter with
       | .art18BudgetExecution | .art19BudgetDraftReport | .art20CentralBank => true
       | .art21To27OtherMandate => false
     ⟨fiscalSubord.or stateAssetSuperv,
      gated hasDispute commonSuperiorDecided,
      if nonDelegable then .negated else inSuperiorJurisdiction,
      isMajorLowerMatter.and avoidsDuplicate⟩⟩

/-- 第 31 条四项输出全称锁定定理（管辖依据、争议指定、禁止下授红线、直接提级审计）：
1. 对任意管辖依据（`a, b`）、争议与指定状态（`c, d`）、事项类型（`matter`）、是否属上级管辖（`inSup`）、是否下级重大事项（`m`）与是否避免不必要重复审计（`dup`），分别独立锁定四项输出：
   - `jurisdictionEstablished = a.or b`（财政财务隶属或国有资源资产监管关系）；
   - `disputeResolvedByCommonSuperior = gated c d`（争议存在时以共同上级指定为准）；
   - `delegationToLowerPermitted`：第 18、19、20 条不论是否属上级管辖均恒为 `.negated`，其余第 21–27 条事项精确等于 `inSup`（三态保真）；
   - `directAuditBySuperiorPermitted = m.and dup`（须同时满足下级重大事项及避免不必要重复审计两条件）；
2. 显式复验第 21 条事项在属上级/不属/待查三态下的下授结果、第 20 条绝对不得下授，以及直接提级在下级一般事项、重大事项已避免重复、避免重复待核三组情形下的精确取值。 -/
theorem art31_non_delegation_hard_bar (a b c d m dup : FactStatus) :
    (assessArt31Jurisdiction.expected a b c d .art18BudgetExecution .established m dup).delegationToLowerPermitted =
      .negated ∧
    (assessArt31Jurisdiction.expected a b c d .art19BudgetDraftReport .established m dup).delegationToLowerPermitted =
      .negated ∧
    (assessArt31Jurisdiction.expected a b c d .art20CentralBank .established m dup).delegationToLowerPermitted =
      .negated ∧
    (assessArt31Jurisdiction.expected a b c d .art21To27OtherMandate .established m dup).delegationToLowerPermitted =
      .established ∧
    (assessArt31Jurisdiction.expected a b c d .art21To27OtherMandate .negated m dup).delegationToLowerPermitted =
      .negated ∧
    (assessArt31Jurisdiction.expected a b c d .art21To27OtherMandate .undetermined m dup).delegationToLowerPermitted =
      .undetermined ∧
    (assessArt31Jurisdiction.expected a b c d .art21To27OtherMandate .negated .negated .established).directAuditBySuperiorPermitted =
      .negated ∧
    (assessArt31Jurisdiction.expected a b c d .art21To27OtherMandate .negated .established .established).directAuditBySuperiorPermitted =
      .established ∧
    (assessArt31Jurisdiction.expected a b c d .art21To27OtherMandate .negated .established .undetermined).directAuditBySuperiorPermitted =
      .undetermined ∧
    (∀ (fs sa disp supDec : FactStatus) (matter : AuditMatterArticle)
        (inSup majorLow noDup : FactStatus),
      (assessArt31Jurisdiction.expected fs sa disp supDec matter inSup majorLow noDup).jurisdictionEstablished =
        fs.or sa ∧
      (assessArt31Jurisdiction.expected fs sa disp supDec matter inSup majorLow noDup).disputeResolvedByCommonSuperior =
        gated disp supDec ∧
      (assessArt31Jurisdiction.expected fs sa disp supDec matter inSup majorLow noDup).delegationToLowerPermitted =
        (match matter with
         | .art18BudgetExecution | .art19BudgetDraftReport | .art20CentralBank => .negated
         | .art21To27OtherMandate => inSup) ∧
      (assessArt31Jurisdiction.expected fs sa disp supDec matter inSup majorLow noDup).directAuditBySuperiorPermitted =
        majorLow.and noDup) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro fs sa disp supDec matter inSup majorLow noDup
  cases matter <;> exact ⟨rfl, rfl, rfl, rfl⟩

@[legal_model] structure Art32InternalAuditResult where
  auditeeInternalAuditDutyMet : FactStatus
  organGuidanceAndSupervisionMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art32InternalAuditGovernance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Art32InternalAuditResult) :=
  ⟨{ source := auditFamily.source .amended2021 32 "1"
        "被审计单位应当加强对内部审计工作的领导，按照国家有关规定建立健全内部审计制度。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨auditFamily.source .amended2021 32 "2"
         "审计机关应当对被审计单位的内部审计工作进行业务指导和监督。",
        .relatedProvision, "第 32 条第 2 款审计机关业务指导和监督义务。"⟩]
     conclusion := "被审计单位须加强内部审计领导并按国家有关规定建立健全内部审计制度；审计机关须同时履行对内部审计的业务指导和监督两项职责。"
     scopeNote := "两款义务分别指向被审计单位与审计机关，互不替代。"
     externalFacts := ["被审计单位加强内审领导与建章立制事实、审计机关开展业务指导与监督事实。"] },
   fun leadershipStrong systemEstablished guidanceProvided supervisionProvided =>
     ⟨leadershipStrong.and systemEstablished,
      guidanceProvided.and supervisionProvided⟩⟩

theorem art32_internal_audit_iff (l s g sup : FactStatus) :
    ((art32InternalAuditGovernance.expected l s g sup).auditeeInternalAuditDutyMet = .established ↔
      l = .established ∧ s = .established) ∧
    ((art32InternalAuditGovernance.expected l s g sup).organGuidanceAndSupervisionMet = .established ↔
      g = .established ∧ sup = .established) := by
  exact ⟨FactStatus.and_eq_established_iff l s, FactStatus.and_eq_established_iff g sup⟩

@[legal_model] def art33SocialAuditReportVerification :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := auditFamily.source .amended2021 33 "1"
        "社会审计机构审计的单位依法属于被审计单位的，审计机关按照国务院的规定，有权对该社会审计机构出具的相关审计报告进行核查。"
     methods := [.literal]
     conclusion := "仅当社会审计机构所审计的单位依法属于审计机关的被审计单位，且审计机关按照国务院规定实施时，方有权核查相关社会审计报告。"
     scopeNote := "对不属于依法被审计单位的纯私营企业社会审计报告，审计机关不依本条享有核查权。"
     externalFacts := ["审计机关身份、受审单位依法属于被审计单位、符合国务院核查规定。"] },
   fun isAuditOrgan auditedUnitIsStatutoryAuditee followsStateCouncilRules =>
     gated isAuditOrgan (auditedUnitIsStatutoryAuditee.and followsStateCouncilRules)⟩

theorem art33_social_audit_verification_iff (o u r : FactStatus) :
    art33SocialAuditReportVerification.expected o u r = .established ↔
      o = .established ∧ u = .established ∧ r = .established := by
  cases o <;> cases u <;> cases r <;> decide

example :
    [art18BudgetExecutionAudit.reading.source, art19BudgetResultReport.reading.source,
     art20CentralBankAudit.reading.source, art21PublicInstitutionAudit.reading.source,
     assessArt22EnterpriseAndFinancialAudit.reading.source,
     art23PublicConstructionAudit.reading.source, art24ResourcesAndPublicFundsAudit.reading.source,
     art25InternationalAidLoanAudit.reading.source, art26PolicyImplementationAudit.reading.source,
     art27ResidualStatutoryAudit.reading.source, auditScopeModes.reading.source,
     art29SpecialInvestigation.reading.source, art30RiskHazardAlert.reading.source,
     assessArt31Jurisdiction.reading.source, art32InternalAuditGovernance.reading.source,
     art33SocialAuditReportVerification.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(18, "1"), (19, "1"), (20, "1"), (21, "1"), (22, "2"), (23, "1"),
     (24, "1"), (25, "1"), (26, "1"), (27, "1"), (28, "1"), (29, "1"),
     (30, "1"), (31, "3"), (32, "1"), (33, "1")] := by
  decide

/-! ## 三态否定与完整刻画补充定理 -/

theorem art18_budget_audit_negated_iff (o d l f : FactStatus) :
    (art18BudgetExecutionAudit.expected o d l f = .negated ↔
      o = .established ∧ ((d = .negated ∧ l = .negated) ∨ f = .negated)) ∧
    (o ≠ .established → art18BudgetExecutionAudit.expected o d l f = .undetermined) := by
  constructor
  · cases o <;>
      simp [art18BudgetExecutionAudit, gated, FactStatus.and_eq_negated_iff,
        FactStatus.or_eq_negated_iff]
  · intro hne
    cases o
    · exact absurd rfl hne
    · rfl
    · rfl

theorem art19_budget_result_report_tristate_iff (isNAO : Bool) (l p g s : FactStatus) :
    ((art19BudgetResultReport.expected isNAO l p g s).centralReportToPremierMet = .established ↔
      isNAO = true ∧ l = .established ∧ p = .established) ∧
    ((art19BudgetResultReport.expected isNAO l p g s).centralReportToPremierMet = .negated ↔
      isNAO = false ∨ l = .negated ∨ p = .negated) ∧
    ((art19BudgetResultReport.expected isNAO l p g s).localDualReportMet = .established ↔
      isNAO = false ∧ l = .established ∧ g = .established ∧ s = .established) ∧
    ((art19BudgetResultReport.expected isNAO l p g s).localDualReportMet = .negated ↔
      isNAO = true ∨ l = .negated ∨ g = .negated ∨ s = .negated) := by
  cases isNAO <;>
    simp [art19BudgetResultReport, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_negated_iff]

theorem art20_central_bank_audit_negated_iff (org : OrgId) (cb : FactStatus) :
    art20CentralBankAudit.expected org cb = .negated ↔ org ≠ naoOrgId ∨ cb = .negated := by
  by_cases horg : org = naoOrgId <;>
    simp [art20CentralBankAudit, nationalAuditIdentity, horg,
      FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff]

theorem art21_public_institution_negated_iff (o s f : FactStatus) :
    (art21PublicInstitutionAudit.expected o s f = .negated ↔
      o = .established ∧ s = .negated ∧ f = .negated) ∧
    (o ≠ .established → art21PublicInstitutionAudit.expected o s f = .undetermined) := by
  constructor
  · cases o <;> simp [art21PublicInstitutionAudit, gated, FactStatus.or_eq_negated_iff]
  · intro hne
    cases o
    · exact absurd rfl hne
    · rfl
    · rfl

theorem art22_enterprise_and_financial_audit_tristate_iff (inp : Art22FinancialAuditInput) :
    ((assessArt22EnterpriseAndFinancialAudit.expected inp).ordinaryStateAuditCovered = .established ↔
      inp.isStateEnterpriseOrFinancial = .established ∨
      inp.isStateControllingOrDominant = .established) ∧
    ((assessArt22EnterpriseAndFinancialAudit.expected inp).ordinaryStateAuditCovered = .negated ↔
      inp.isStateEnterpriseOrFinancial = .negated ∧
      inp.isStateControllingOrDominant = .negated) ∧
    ((assessArt22EnterpriseAndFinancialAudit.expected inp).extraordinaryNaoAuditPermitted = .negated ↔
      inp.organ ≠ naoOrgId ∨
      inp.isOtherFinancialInstitution = .negated ∨
      inp.majorNationalFiscalFinancialInterest = .negated ∨
      inp.forNationalEconomicSecurity = .negated ∨
      inp.approvedByStateCouncil = .negated) := by
  by_cases horg : inp.organ = naoOrgId <;>
    simp [assessArt22EnterpriseAndFinancialAudit, nationalAuditIdentity, allEstablished, horg,
      FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
      FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff]

theorem art23_construction_audit_negated_iff (o g p : FactStatus) :
    (art23PublicConstructionAudit.expected o g p = .negated ↔
      o = .established ∧ g = .negated ∧ p = .negated) ∧
    (o ≠ .established → art23PublicConstructionAudit.expected o g p = .undetermined) := by
  constructor
  · cases o <;> simp [art23PublicConstructionAudit, gated, FactStatus.or_eq_negated_iff]
  · intro hne
    cases o
    · exact absurd rfl hne
    · rfl
    · rfl

theorem art24_resources_or_funds_tristate_iff (o r m : FactStatus)
    (fundKind : Option PublicFundCategory) :
    (o ≠ .established → art24ResourcesAndPublicFundsAudit.expected o r m fundKind = .undetermined) ∧
    (art24ResourcesAndPublicFundsAudit.expected o r m fundKind = .established ↔
      o = .established ∧ (r = .established ∨ (m = .established ∧ fundKind.isSome = true))) ∧
    (art24ResourcesAndPublicFundsAudit.expected o r m fundKind = .negated ↔
      o = .established ∧ r = .negated ∧ (m = .negated ∨ fundKind = none)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hne
    cases o
    · exact absurd rfl hne
    · rfl
    · rfl
  · cases o <;> cases fundKind with
    | none =>
      simp [art24ResourcesAndPublicFundsAudit, gated, FactStatus.or_eq_established_iff,
        FactStatus.and_eq_established_iff]
    | some k =>
      cases k <;>
        simp [art24ResourcesAndPublicFundsAudit, publicFundCategories, gated,
          FactStatus.or_eq_established_iff, FactStatus.and_eq_established_iff,
          FactStatus.ofBool_eq_established_iff]
  · cases o <;> cases fundKind with
    | none =>
      simp [art24ResourcesAndPublicFundsAudit, gated, FactStatus.or_eq_negated_iff,
        FactStatus.and_eq_negated_iff]
    | some k =>
      cases k <;>
        simp [art24ResourcesAndPublicFundsAudit, publicFundCategories, gated,
          FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff,
          FactStatus.ofBool_eq_negated_iff]

theorem art25_aid_loan_negated_iff (o f a : FactStatus) :
    (art25InternationalAidLoanAudit.expected o f a = .negated ↔
      o = .established ∧ (f = .negated ∨ a = .negated)) ∧
    (o ≠ .established → art25InternationalAidLoanAudit.expected o f a = .undetermined) := by
  constructor
  · cases o <;> simp [art25InternationalAidLoanAudit, gated, FactStatus.and_eq_negated_iff]
  · intro hne
    cases o
    · exact absurd rfl hne
    · rfl
    · rfl

theorem art26_policy_audit_negated_iff (o p m : FactStatus) :
    (art26PolicyImplementationAudit.expected o p m = .negated ↔
      o = .established ∧ (p = .negated ∨ m = .negated)) ∧
    (o ≠ .established → art26PolicyImplementationAudit.expected o p m = .undetermined) := by
  constructor
  · cases o <;> simp [art26PolicyImplementationAudit, gated, FactStatus.and_eq_negated_iff]
  · intro hne
    cases o
    · exact absurd rfl hne
    · rfl
    · rfl

theorem art27_residual_audit_negated_iff (o p f : FactStatus) :
    (art27ResidualStatutoryAudit.expected o p f = .negated ↔
      o = .established ∧ (p = .negated ∨ f = .negated)) ∧
    (o ≠ .established → art27ResidualStatutoryAudit.expected o p f = .undetermined) := by
  constructor
  · cases o <;> simp [art27ResidualStatutoryAudit, gated, FactStatus.and_eq_negated_iff]
  · intro hne
    cases o
    · exact absurd rfl hne
    · rfl
    · rfl

theorem art28_audit_mode_negated_iff (a : FactStatus) (m : AuditScopeMode) :
    art28AuditModePermitted.expected a m = .negated ↔ a = .negated := by
  cases m <;>
    simp [art28AuditModePermitted, auditScopeModes, FactStatus.and_eq_negated_iff,
      FactStatus.ofBool_eq_negated_iff]

theorem art29_special_investigation_negated_iff (o f g s : FactStatus) :
    (art29SpecialInvestigation.expected o f g s = .negated ↔
      o = .established ∧ (f = .negated ∨ g = .negated ∨ s = .negated)) ∧
    (o ≠ .established → art29SpecialInvestigation.expected o f g s = .undetermined) := by
  constructor
  · cases o <;>
      simp [art29SpecialInvestigation, gated, allEstablished, FactStatus.and_eq_negated_iff]
  · intro hne
    cases o
    · exact absurd rfl hne
    · rfl
    · rfl

theorem art30_risk_alert_tristate_iff (d r g n : FactStatus) :
    (art30RiskHazardAlert.expected d r g n = .established ↔
      d = .established ∧ r = .established ∧ (g = .established ∨ n = .established)) ∧
    (art30RiskHazardAlert.expected d r g n = .negated ↔
      d = .established ∧ r = .established ∧ g = .negated ∧ n = .negated) := by
  constructor
  · cases d <;> cases r <;>
      simp [art30RiskHazardAlert, gated, FactStatus.and, FactStatus.or_eq_established_iff]
  · cases d <;> cases r <;>
      simp [art30RiskHazardAlert, gated, FactStatus.and, FactStatus.or_eq_negated_iff]

theorem art32_internal_audit_negated_iff (l s g sup : FactStatus) :
    ((art32InternalAuditGovernance.expected l s g sup).auditeeInternalAuditDutyMet = .negated ↔
      l = .negated ∨ s = .negated) ∧
    ((art32InternalAuditGovernance.expected l s g sup).organGuidanceAndSupervisionMet = .negated ↔
      g = .negated ∨ sup = .negated) := by
  simp [art32InternalAuditGovernance, FactStatus.and_eq_negated_iff]

theorem art33_social_audit_verification_negated_iff (o u r : FactStatus) :
    (art33SocialAuditReportVerification.expected o u r = .negated ↔
      o = .established ∧ (u = .negated ∨ r = .negated)) ∧
    (o ≠ .established → art33SocialAuditReportVerification.expected o u r = .undetermined) := by
  constructor
  · cases o <;> simp [art33SocialAuditReportVerification, gated, FactStatus.and_eq_negated_iff]
  · intro hne
    cases o
    · exact absurd rfl hne
    · rfl
    · rfl

end CnLaw.Semantics.Economic.AssetAppraisalAndAudit.AuditMandate
