import CnLaw.Semantics.CivilCommercial.SecuritiesFunds.Common

/-!
# 《中华人民共和国证券投资基金法》第三章 基金托管人（第 32–43 条）

正式法名：《中华人民共和国证券投资基金法》（2012 年修订，2015 年 4 月 24 日修正并施行，
法律编号 `cn_03_018`，版别键 `2015-04-24`）。
官方公开文本：https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_f70635e95c74402c878c9f9a0a362c16.html

## 模块范围与阅读导航
本模块完整建模第三章基金托管人全部 **12 条**（第 32–43 条）：
- 第 32–35 条：商业银行（证监会会同国务院银行业监管机构联合核准）vs 其他金融机构（证监会单独核准）双轨核准、担任托管人八项条件、专门托管部门人员准用第 15/17/18 条与高管准用第 16 条非对称界分、管理人与托管人彻底隔离（非同一机构且不得相互出资持股）；
- 第 36–38 条：十一项法定托管职责、违法/违约投资指令双轨处理（尚未生效须拒绝执行+立即通知+及时报告；依据交易程序已生效须立即通知+及时报告）、准用第 20 条禁止行为与第 22 条风险准备金；
- 第 39–43 条：两步监管措施及验收后 3 自然日内解除、取消托管资格三类事由（含连续 3 自然年未开展托管业务）、职责终止四类事由、6 自然月内选任新托管人与移交、离任审计公告备案。
-/

namespace CnLaw.Semantics.CivilCommercial.SecuritiesInvestmentFundDisjoint.FundCustodians
open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.LegalModel
open CnLaw.Semantics.CivilCommercial.SecuritiesInvestmentFundDisjoint

/-! ## 第 32 条 · 基金托管人主体资格与双轨核准权限 -/

/-- 第 32 条基金托管人主体类别与核准机关核验事实。 -/
@[legal_model] structure Art32Facts where
  isLawfulCommercialBank : FactStatus
  isLawfulOtherFinancialInstitution : FactStatus
  csrcApproved : FactStatus
  bankingRegulatorJointlyApproved : FactStatus

@[legal_model] def art32CustodianApproval : LegalModel (Art32Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 32) "1"
      "基金托管人由依法设立的商业银行或者其他金融机构担任。")
    "商业银行担任基金托管人须由国务院证券监督管理机构会同国务院银行业监督管理机构联合核准；其他金融机构担任基金托管人由国务院证券监督管理机构单独核准。"
    "精确刻画商业银行须双机关核准与其他金融机构仅须证监会核准的审批非对称性（注：机构名称保留 2015 年法定原文，现行国务院银行业监管职权对应国家金融监督管理总局）。"
    (fun f =>
      let bankPath :=
        FactStatus.all [f.isLawfulCommercialBank, f.csrcApproved, f.bankingRegulatorJointlyApproved]
      let otherPath :=
        FactStatus.all
          [f.isLawfulCommercialBank.not, f.isLawfulOtherFinancialInstitution, f.csrcApproved]
      bankPath.or otherPath)
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 32) "2"
          "商业银行担任基金托管人的，由国务院证券监督管理机构会同国务院银行业监督管理机构核准；其他金融机构担任基金托管人的，由国务院证券监督管理机构核准。",
        .relatedProvision, "第 32 条第 2 款区分商业银行与其他金融机构的托管核准权限。"⟩])
    (externalFacts := ["机构是否属依法设立的商业银行或其他金融机构，以及证监会与国务院银行业监管机构核准文件。"])

theorem art32_custodian_approval_iff (f : Art32Facts) :
    (art32CustodianApproval.expected f = .established ↔
      (f.isLawfulCommercialBank = .established ∧ f.csrcApproved = .established ∧
        f.bankingRegulatorJointlyApproved = .established) ∨
      (f.isLawfulCommercialBank = .negated ∧ f.isLawfulOtherFinancialInstitution = .established ∧
        f.csrcApproved = .established)) ∧
    (art32CustodianApproval.expected f = .negated ↔
      (f.isLawfulCommercialBank = .negated ∨ f.csrcApproved = .negated ∨
        f.bankingRegulatorJointlyApproved = .negated) ∧
      (f.isLawfulCommercialBank = .established ∨ f.isLawfulOtherFinancialInstitution = .negated ∨
        f.csrcApproved = .negated)) := by
  simp only [art32CustodianApproval, LegalModel.literal, FactStatus.all,
    fs_or_est, fs_or_neg, fs_and_est, fs_and_neg, fs_not_est, fs_not_neg]
  grind

/-! ## 第 33 条 · 担任基金托管人的八项法定条件 -/

/-- 第 33 条担任基金托管人八项条件事实。 -/
@[legal_model] structure Art33Facts where
  netAssetsAndRiskMetricsMet : FactStatus
  dedicatedCustodyDepartment : FactStatus
  qualifiedFullTimeStaffMeetsQuota : FactStatus
  safeCustodyConditions : FactStatus
  safeEfficientClearingSystem : FactStatus
  compliantPremisesAndFacilities : FactStatus
  soundInternalAuditAndRiskControl : FactStatus
  otherStatutoryConditionsMet : FactStatus

@[legal_model] def art33CustodianConditions : LegalModel (Art33Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 33) "1"
      "担任基金托管人，应当具备下列条件：\n\n（一）净资产和风险控制指标符合有关规定；\n\n（二）设有专门的基金托管部门；\n\n（三）取得基金从业资格的专职人员达到法定人数；\n\n（四）有安全保管基金财产的条件；\n\n（五）有安全高效的清算、交割系统；\n\n（六）有符合要求的营业场所、安全防范设施和与基金托管业务有关的其他设施；\n\n（七）有完善的内部稽核监控制度和风险控制制度；\n\n（八）法律、行政法规规定的和经国务院批准的国务院证券监督管理机构、国务院银行业监督管理机构规定的其他条件。")
    "担任基金托管人须同时具备净资产风控达标、专门托管部门、法定人数专职从业人员、安全保管条件、安全高效清算交割系统、场所设施、内控风控及法定其他条件全部八项。"
    "八项条件缺一即不具备担任基金托管人的法定条件。"
    (fun f => FactStatus.all
      [f.netAssetsAndRiskMetricsMet, f.dedicatedCustodyDepartment,
       f.qualifiedFullTimeStaffMeetsQuota, f.safeCustodyConditions,
       f.safeEfficientClearingSystem, f.compliantPremisesAndFacilities,
       f.soundInternalAuditAndRiskControl, f.otherStatutoryConditionsMet])
    (externalFacts := ["净资产与风险控制指标审计、专门托管部门建制、专职从业人数、保管与清算交割设施及内控验收材料。"])

theorem art33_custodian_conditions_iff (f : Art33Facts) :
    (art33CustodianConditions.expected f = .established ↔
      f.netAssetsAndRiskMetricsMet = .established ∧ f.dedicatedCustodyDepartment = .established ∧
      f.qualifiedFullTimeStaffMeetsQuota = .established ∧ f.safeCustodyConditions = .established ∧
      f.safeEfficientClearingSystem = .established ∧ f.compliantPremisesAndFacilities = .established ∧
      f.soundInternalAuditAndRiskControl = .established ∧ f.otherStatutoryConditionsMet = .established) ∧
    (art33CustodianConditions.expected f = .negated ↔
      f.netAssetsAndRiskMetricsMet = .negated ∨ f.dedicatedCustodyDepartment = .negated ∨
      f.qualifiedFullTimeStaffMeetsQuota = .negated ∨ f.safeCustodyConditions = .negated ∨
      f.safeEfficientClearingSystem = .negated ∨ f.compliantPremisesAndFacilities = .negated ∨
      f.soundInternalAuditAndRiskControl = .negated ∨ f.otherStatutoryConditionsMet = .negated) := by
  simp [art33CustodianConditions, LegalModel.literal, FactStatus.all, fs_and_est, fs_and_neg]

/-! ## 第 34 条 · 专门基金托管部门人员准用第 15–18 条之范围二分 -/

/-- 第 34 条人员准用核验事实。 -/
@[legal_model] structure Art34Facts where
  inDedicatedCustodyDept : FactStatus
  isCustodyDeptSeniorExec : FactStatus
  compliesWithArts15_17_18 : FactStatus
  compliesWithArt16 : FactStatus

/-- 第 34 条输出：第 15/17/18 条适用且合规、第 16 条（仅针对高管）适用且合规。 -/
@[legal_model] structure Art34Outcome where
  arts15_17_18Compliant : FactStatus
  art16SeniorExecCompliant : FactStatus

@[legal_model] def art34CustodyStaffCrossReference : LegalModel (Art34Facts → Art34Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 34) "1"
      "本法第十五条、第十七条、第十八条的规定，适用于基金托管人的专门基金托管部门的高级管理人员和其他从业人员。")
    "第 15、17、18 条适用于专门基金托管部门全体高管及其他从业人员；第 16 条仅适用于专门基金托管部门高级管理人员，不扩张至非高管一般从业人员。"
    "精确刻画两款准用主体范围之差异。"
    (fun f =>
      { arts15_17_18Compliant := fsImplies f.inDedicatedCustodyDept f.compliesWithArts15_17_18
        art16SeniorExecCompliant :=
          fsImplies (f.inDedicatedCustodyDept.and f.isCustodyDeptSeniorExec) f.compliesWithArt16 })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 34) "2"
          "本法第十六条的规定，适用于基金托管人的专门基金托管部门的高级管理人员。",
        .relatedProvision, "第 34 条第 2 款限定第 16 条仅准用于专门基金托管部门高管。"⟩])
    (externalFacts := ["人员是否隶属专门基金托管部门、是否属该部门高管及第 15–18 条实质核查结果。"])

theorem art34_cross_reference_iff (f : Art34Facts) :
    ((art34CustodyStaffCrossReference.expected f).arts15_17_18Compliant = .established ↔
      f.inDedicatedCustodyDept = .negated ∨ f.compliesWithArts15_17_18 = .established) ∧
    ((art34CustodyStaffCrossReference.expected f).arts15_17_18Compliant = .negated ↔
      f.inDedicatedCustodyDept = .established ∧ f.compliesWithArts15_17_18 = .negated) ∧
    ((art34CustodyStaffCrossReference.expected f).art16SeniorExecCompliant = .established ↔
      (f.inDedicatedCustodyDept = .negated ∨ f.isCustodyDeptSeniorExec = .negated) ∨
      f.compliesWithArt16 = .established) ∧
    ((art34CustodyStaffCrossReference.expected f).art16SeniorExecCompliant = .negated ↔
      (f.inDedicatedCustodyDept = .established ∧ f.isCustodyDeptSeniorExec = .established) ∧
      f.compliesWithArt16 = .negated) := by
  simp only [art34CustodyStaffCrossReference, LegalModel.literal,
    fs_implies_est, fs_implies_neg, fs_and_est, fs_and_neg]
  grind

/-! ## 第 35 条 · 管理人与托管人彻底隔离（非同一机构、禁相互出资/持股） -/

/-- 第 35 条隔离核验事实。 -/
@[legal_model] structure Art35Facts where
  isSameInstitution : FactStatus
  mutuallyContributesCapital : FactStatus
  mutuallyHoldsShares : FactStatus

@[legal_model] def art35ManagerCustodianSeparation : LegalModel (Art35Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 35) "1"
      "基金托管人与基金管理人不得为同一机构，不得相互出资或者持有股份。")
    "托管人与管理人必须非同一机构、不得相互出资且不得相互持有股份；任一违反即不满足隔离要求（相互出资/持股罚则衔接第 126 条）。"
    "返回 `.established` 表示满足完全隔离合规要求，`.negated` 表示违反三项禁令之一。"
    (fun f => FactStatus.all
      [f.isSameInstitution.not, f.mutuallyContributesCapital.not, f.mutuallyHoldsShares.not])
    (externalFacts := ["管理人与托管人的法人身份、股权出资及相互持股核查记录。"])

theorem art35_separation_iff (f : Art35Facts) :
    (art35ManagerCustodianSeparation.expected f = .established ↔
      f.isSameInstitution = .negated ∧ f.mutuallyContributesCapital = .negated ∧
      f.mutuallyHoldsShares = .negated) ∧
    (art35ManagerCustodianSeparation.expected f = .negated ↔
      f.isSameInstitution = .established ∨ f.mutuallyContributesCapital = .established ∨
      f.mutuallyHoldsShares = .established) := by
  simp [art35ManagerCustodianSeparation, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_not_est, fs_not_neg]

/-! ## 第 36 条 · 基金托管人十一项法定职责 -/

/-- 第 36 条十一项法定职责履职事实。 -/
@[legal_model] structure Art36Facts where
  safelyCustodiesProperty : FactStatus
  opensFundAndSecuritiesAccounts : FactStatus
  setsSeparateAccountsPerFund : FactStatus
  preservesCustodyRecords : FactStatus
  handlesClearingAndSettlement : FactStatus
  disclosesCustodyInfo : FactStatus
  issuesOpinionsOnReports : FactStatus
  reviewsNavAndPrices : FactStatus
  convenesHolderMeetings : FactStatus
  supervisesInvestmentOps : FactStatus
  performsOtherCsrcDuties : FactStatus

@[legal_model] def art36CustodianDuties : LegalModel (Art36Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 36) "1"
      "基金托管人应当履行下列职责：\n\n（一）安全保管基金财产；\n\n（二）按照规定开设基金财产的资金账户和证券账户；\n\n（三）对所托管的不同基金财产分别设置账户，确保基金财产的完整与独立；\n\n（四）保存基金托管业务活动的记录、账册、报表和其他相关资料；\n\n（五）按照基金合同的约定，根据基金管理人的投资指令，及时办理清算、交割事宜；\n\n（六）办理与基金托管业务活动有关的信息披露事项；\n\n（七）对基金财务会计报告、中期和年度基金报告出具意见；\n\n（八）复核、审查基金管理人计算的基金资产净值和基金份额申购、赎回价格；\n\n（九）按照规定召集基金份额持有人大会；\n\n（十）按照规定监督基金管理人的投资运作；\n\n（十一）国务院证券监督管理机构规定的其他职责。")
    "基金托管人须全面履行十一项法定职责，确保基金财产安全独立并有效监督管理人投资运作。"
    "未分账保管之行政责任另衔接第 122 条。"
    (fun f => FactStatus.all
      [f.safelyCustodiesProperty, f.opensFundAndSecuritiesAccounts, f.setsSeparateAccountsPerFund,
       f.preservesCustodyRecords, f.handlesClearingAndSettlement, f.disclosesCustodyInfo,
       f.issuesOpinionsOnReports, f.reviewsNavAndPrices, f.convenesHolderMeetings,
       f.supervisesInvestmentOps, f.performsOtherCsrcDuties])
    (externalFacts := ["托管人十一项法定职责的实际履职核查记录。"])

theorem art36_custodian_duties_iff (f : Art36Facts) :
    (art36CustodianDuties.expected f = .established ↔
      f.safelyCustodiesProperty = .established ∧ f.opensFundAndSecuritiesAccounts = .established ∧
      f.setsSeparateAccountsPerFund = .established ∧ f.preservesCustodyRecords = .established ∧
      f.handlesClearingAndSettlement = .established ∧ f.disclosesCustodyInfo = .established ∧
      f.issuesOpinionsOnReports = .established ∧ f.reviewsNavAndPrices = .established ∧
      f.convenesHolderMeetings = .established ∧ f.supervisesInvestmentOps = .established ∧
      f.performsOtherCsrcDuties = .established) ∧
    (art36CustodianDuties.expected f = .negated ↔
      f.safelyCustodiesProperty = .negated ∨ f.opensFundAndSecuritiesAccounts = .negated ∨
      f.setsSeparateAccountsPerFund = .negated ∨ f.preservesCustodyRecords = .negated ∨
      f.handlesClearingAndSettlement = .negated ∨ f.disclosesCustodyInfo = .negated ∨
      f.issuesOpinionsOnReports = .negated ∨ f.reviewsNavAndPrices = .negated ∨
      f.convenesHolderMeetings = .negated ∨ f.supervisesInvestmentOps = .negated ∨
      f.performsOtherCsrcDuties = .negated) := by
  simp [art36CustodianDuties, LegalModel.literal, FactStatus.all, fs_and_est, fs_and_neg]

/-! ## 第 37 条 · 违法/违约投资指令的双轨处置（未生效拒执 vs 已生效通知报告） -/

/-- 第 37 条违法或违约投资指令处置事实。 -/
@[legal_model] structure Art37Facts where
  instructionViolatesLawOrContract : FactStatus
  alreadyEffectiveUnderTradingProcedure : FactStatus
  refusedExecution : FactStatus
  immediatelyNotifiedManager : FactStatus
  timelyReportedToCsrc : FactStatus

/-- 第 37 条输出：是否须拒绝执行、托管人处置整体合规。 -/
@[legal_model] structure Art37Outcome where
  mustRefuseExecution : FactStatus
  custodianHandlingCompliant : FactStatus

@[legal_model] def art37UnlawfulInstructionHandling : LegalModel (Art37Facts → Art37Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 37) "1"
      "基金托管人发现基金管理人的投资指令违反法律、行政法规和其他有关规定，或者违反基金合同约定的，应当拒绝执行，立即通知基金管理人，并及时向国务院证券监督管理机构报告。")
    "投资指令违法或违约且尚未依交易程序生效时，托管人须同时拒绝执行、立即通知管理人并及时报告证监会；若指令依据交易程序已经生效，则须立即通知管理人并及时报告证监会，不强加不可能的拒绝执行义务。"
    "精确刻画第 1 款与第 2 款因指令是否已依交易程序生效产生的义务边界。"
    (fun f =>
      let mustRefuse := f.instructionViolatesLawOrContract.and f.alreadyEffectiveUnderTradingProcedure.not
      let notifyAndReport := f.immediatelyNotifiedManager.and f.timelyReportedToCsrc
      { mustRefuseExecution := mustRefuse
        custodianHandlingCompliant :=
          fsImplies f.instructionViolatesLawOrContract
            (notifyAndReport.and (fsImplies f.alreadyEffectiveUnderTradingProcedure.not f.refusedExecution)) })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 37) "2"
          "基金托管人发现基金管理人依据交易程序已经生效的投资指令违反法律、行政法规和其他有关规定，或者违反基金合同约定的，应当立即通知基金管理人，并及时向国务院证券监督管理机构报告。",
        .relatedProvision, "第 37 条第 2 款规定已生效违法指令的立即通知与及时报告义务。"⟩])
    (externalFacts := ["投资指令是否违法或违约、是否已依交易程序生效、托管人拒绝执行及通知报告时间记录。"])

theorem art37_instruction_handling_iff (f : Art37Facts) :
    ((art37UnlawfulInstructionHandling.expected f).mustRefuseExecution = .established ↔
      f.instructionViolatesLawOrContract = .established ∧
      f.alreadyEffectiveUnderTradingProcedure = .negated) ∧
    ((art37UnlawfulInstructionHandling.expected f).mustRefuseExecution = .negated ↔
      f.instructionViolatesLawOrContract = .negated ∨
      f.alreadyEffectiveUnderTradingProcedure = .established) ∧
    ((art37UnlawfulInstructionHandling.expected f).custodianHandlingCompliant = .established ↔
      f.instructionViolatesLawOrContract = .negated ∨
      ((f.immediatelyNotifiedManager = .established ∧ f.timelyReportedToCsrc = .established) ∧
        (f.alreadyEffectiveUnderTradingProcedure = .established ∨ f.refusedExecution = .established))) ∧
    ((art37UnlawfulInstructionHandling.expected f).custodianHandlingCompliant = .negated ↔
      f.instructionViolatesLawOrContract = .established ∧
      ((f.immediatelyNotifiedManager = .negated ∨ f.timelyReportedToCsrc = .negated) ∨
        (f.alreadyEffectiveUnderTradingProcedure = .negated ∧ f.refusedExecution = .negated))) := by
  simp only [art37UnlawfulInstructionHandling, LegalModel.literal,
    fs_and_est, fs_and_neg, fs_implies_est, fs_implies_neg, fs_not_est, fs_not_neg]
  grind

/-! ## 第 38 条 · 基金托管人准用第 20 条与第 22 条 -/

/-- 第 38 条托管人准用第 20 条禁令与第 22 条风险准备金核验事实。 -/
@[legal_model] structure Art38Facts where
  committedArt20ProhibitedAct : FactStatus
  maintainedArt22RiskReserve : FactStatus

@[legal_model] def art38CustodianCrossRefArts20And22 : LegalModel (Art38Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 38) "1"
      "本法第二十条、第二十二条的规定，适用于基金托管人。")
    "基金托管人须同时严守第 20 条八项禁止行为并按第 22 条计提风险准备金。"
    "违反第 20 条之罚则与侵占挪用收益归入同步衔接第 123 条。"
    (fun f => f.committedArt20ProhibitedAct.not.and f.maintainedArt22RiskReserve)
    (externalFacts := ["托管人是否触犯第 20 条禁止行为及是否依第 22 条计提风险准备金。"])

theorem art38_cross_ref_iff (f : Art38Facts) :
    (art38CustodianCrossRefArts20And22.expected f = .established ↔
      f.committedArt20ProhibitedAct = .negated ∧ f.maintainedArt22RiskReserve = .established) ∧
    (art38CustodianCrossRefArts20And22.expected f = .negated ↔
      f.committedArt20ProhibitedAct = .established ∨ f.maintainedArt22RiskReserve = .negated) := by
  simp [art38CustodianCrossRefArts20And22, LegalModel.literal,
    fs_and_est, fs_and_neg, fs_not_est, fs_not_neg]

/-! ## 第 39 条 · 托管人两步监管措施与验收后 3 日内解除 -/

/-- 第 39 条托管人监管措施与 3 自然日解除核验事实。 -/
@[legal_model] structure Art39Facts where
  lostConditionsOrMajorError : FactStatus
  overdueWithoutRectification : FactStatus
  severelyHarmsFundStabilityOrHolders : FactStatus
  rectificationReportSubmitted : FactStatus
  jointInspectionPassed : FactStatus
  inspectionPassedDate : Ymd
  measuresLiftedDate : Ymd

/-- 第 39 条输出：责令改正、两项升级措施权限及验收后 3 自然日内解除合规。 -/
@[legal_model] structure Art39Outcome where
  rectificationOrderRequired : FactStatus
  escalatedMeasuresPermitted : FactStatus
  timelyLiftWithin3DaysCompliant : FactStatus

@[legal_model] def art39CustodianSupervisoryMeasures : LegalModel (Art39Facts → Art39Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 39) "1"
      "基金托管人不再具备本法规定的条件，或者未能勤勉尽责，在履行本法规定的职责时存在重大失误的，国务院证券监督管理机构、国务院银行业监督管理机构应当责令其改正；逾期未改正，或者其行为严重影响所托管基金的稳健运行、损害基金份额持有人利益的，国务院证券监督管理机构、国务院银行业监督管理机构可以区别情形，对其采取下列措施：\n\n（一）限制业务活动，责令暂停办理新的基金托管业务；\n\n（二）责令更换负有责任的专门基金托管部门的高级管理人员。")
    "托管人不再具备法定条件或履职存在重大失误时，两监管机构应当责令改正；逾期未改正或严重影响基金稳健运行/损害持有人利益时，可限制业务或责令更换专门托管部门高管；整改验收合格后须自验收完毕起 3 自然日内解除措施。"
    "精确检验两步处罚前置条件与 `withinCalendarDays ... 3 false` 解除期限。"
    (fun f =>
      let passedAndReported := f.rectificationReportSubmitted.and f.jointInspectionPassed
      let liftedIn3Days := fsOfOptionBool (withinCalendarDays f.inspectionPassedDate f.measuresLiftedDate 3 false)
      { rectificationOrderRequired := f.lostConditionsOrMajorError
        escalatedMeasuresPermitted :=
          f.lostConditionsOrMajorError.and
            (f.overdueWithoutRectification.or f.severelyHarmsFundStabilityOrHolders)
        timelyLiftWithin3DaysCompliant := fsImplies passedAndReported liftedIn3Days })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 39) "2"
          "基金托管人整改后，应当向国务院证券监督管理机构、国务院银行业监督管理机构提交报告；经验收，符合有关要求的，应当自验收完毕之日起三日内解除对其采取的有关措施。",
        .relatedProvision, "第 39 条第 2 款规定验收合格后 3 日内解除措施。"⟩])
    (externalFacts := ["条件丧失或重大失误认定、逾期或严重危害事实、整改报告、验收完毕日期及解除措施日期。"])

theorem art39_custodian_measures_iff (f : Art39Facts) :
    ((art39CustodianSupervisoryMeasures.expected f).rectificationOrderRequired = .established ↔
      f.lostConditionsOrMajorError = .established) ∧
    ((art39CustodianSupervisoryMeasures.expected f).rectificationOrderRequired = .negated ↔
      f.lostConditionsOrMajorError = .negated) ∧
    ((art39CustodianSupervisoryMeasures.expected f).escalatedMeasuresPermitted = .established ↔
      f.lostConditionsOrMajorError = .established ∧
      (f.overdueWithoutRectification = .established ∨ f.severelyHarmsFundStabilityOrHolders = .established)) ∧
    ((art39CustodianSupervisoryMeasures.expected f).escalatedMeasuresPermitted = .negated ↔
      f.lostConditionsOrMajorError = .negated ∨
      (f.overdueWithoutRectification = .negated ∧ f.severelyHarmsFundStabilityOrHolders = .negated)) ∧
    ((art39CustodianSupervisoryMeasures.expected f).timelyLiftWithin3DaysCompliant = .established ↔
      (f.rectificationReportSubmitted = .negated ∨ f.jointInspectionPassed = .negated) ∨
      withinCalendarDays f.inspectionPassedDate f.measuresLiftedDate 3 false = some true) ∧
    ((art39CustodianSupervisoryMeasures.expected f).timelyLiftWithin3DaysCompliant = .negated ↔
      (f.rectificationReportSubmitted = .established ∧ f.jointInspectionPassed = .established) ∧
      withinCalendarDays f.inspectionPassedDate f.measuresLiftedDate 3 false = some false) := by
  simp only [art39CustodianSupervisoryMeasures, LegalModel.literal,
    fs_and_est, fs_and_neg, fs_or_est, fs_or_neg, fs_implies_est, fs_implies_neg,
    fsOfOptionBool_est, fsOfOptionBool_neg]
  grind

/-! ## 第 40–43 条 · 取消托管资格（连续 3 自然年未开展）、职责终止、6 个月选任移交与离任审计 -/

/-- 第 40 条取消基金托管资格三类事由事实。 -/
@[legal_model] structure Art40Facts where
  noCustodyBusinessSince? : Option Ymd
  assessmentDate : Ymd
  seriousViolationOfThisLaw : FactStatus
  otherStatutoryRevocationCause : FactStatus

@[legal_model] def art40RevokeCustodianQualification : LegalModel (Art40Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 40) "1"
      "国务院证券监督管理机构、国务院银行业监督管理机构对有下列情形之一的基金托管人，可以取消其基金托管资格：\n\n（一）连续三年没有开展基金托管业务的；\n\n（二）违反本法规定，情节严重的；\n\n（三）法律、行政法规规定的其他情形。")
    "连续 3 自然年未开展基金托管业务（`hasReachedCalendarYears` 精确核验）、违反本法情节严重或具其他法定情形的，监管机构可以取消其托管资格。"
    "若正常开展托管业务（`noCustodyBusinessSince? = none`），第（一）项为否定；若存在中断起始日，非法或倒序日期保持 `.undetermined`。"
    (fun f =>
      let inactive3Years :=
        match f.noCustodyBusinessSince? with
        | none => .negated
        | some d => fsOfOptionBool (hasReachedCalendarYears d f.assessmentDate 3)
      fsAny [inactive3Years, f.seriousViolationOfThisLaw, f.otherStatutoryRevocationCause])
    (externalFacts := ["托管业务停顿起始日期、核查日期、严重违法事实及其他法定取消资格事由。"])

theorem art40_revoke_custodian_iff (f : Art40Facts) :
    (art40RevokeCustodianQualification.expected f = .established ↔
      (match f.noCustodyBusinessSince? with
       | none => False
       | some d => hasReachedCalendarYears d f.assessmentDate 3 = some true) ∨
      f.seriousViolationOfThisLaw = .established ∨
      f.otherStatutoryRevocationCause = .established) ∧
    (art40RevokeCustodianQualification.expected f = .negated ↔
      (match f.noCustodyBusinessSince? with
       | none => True
       | some d => hasReachedCalendarYears d f.assessmentDate 3 = some false) ∧
      f.seriousViolationOfThisLaw = .negated ∧
      f.otherStatutoryRevocationCause = .negated) := by
  cases h : f.noCustodyBusinessSince? with
  | none =>
    simp only [art40RevokeCustodianQualification, LegalModel.literal, h, fsAny,
      fs_or_est, fs_or_neg]
    grind
  | some d =>
    simp only [art40RevokeCustodianQualification, LegalModel.literal, h, fsAny,
      fs_or_est, fs_or_neg, fsOfOptionBool_est, fsOfOptionBool_neg]
    grind

/-- 第 41 条基金托管人职责终止四类事由。 -/
@[legal_model] structure Art41Facts where
  qualificationRevoked : FactStatus
  dismissedByHolderMeeting : FactStatus
  dissolvedRevokedOrBankrupt : FactStatus
  otherContractualCause : FactStatus

@[legal_model] def art41CustodianDutyTermination : LegalModel (Art41Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 41) "1"
      "有下列情形之一的，基金托管人职责终止：\n\n（一）被依法取消基金托管资格；\n\n（二）被基金份额持有人大会解任；\n\n（三）依法解散、被依法撤销或者被依法宣告破产；\n\n（四）基金合同约定的其他情形。")
    "四类法定或合同事由具其一，基金托管人职责终止。"
    "职责终止后的 6 个月选任承接与合同终止分别衔接第 42 条与第 80 条第（三）项。"
    (fun f => fsAny
      [f.qualificationRevoked, f.dismissedByHolderMeeting,
       f.dissolvedRevokedOrBankrupt, f.otherContractualCause])
    (externalFacts := ["取消资格决定、持有人大会解任决议、解散撤销破产或合同约定事由。"])

theorem art41_custodian_termination_iff (f : Art41Facts) :
    (art41CustodianDutyTermination.expected f = .established ↔
      f.qualificationRevoked = .established ∨ f.dismissedByHolderMeeting = .established ∨
      f.dissolvedRevokedOrBankrupt = .established ∨ f.otherContractualCause = .established) ∧
    (art41CustodianDutyTermination.expected f = .negated ↔
      f.qualificationRevoked = .negated ∧ f.dismissedByHolderMeeting = .negated ∧
      f.dissolvedRevokedOrBankrupt = .negated ∧ f.otherContractualCause = .negated) := by
  simp [art41CustodianDutyTermination, LegalModel.literal, fsAny, fs_or_est, fs_or_neg]

/-- 第 42 条托管人职责终止后 6 自然月选任、指定临时托管人与移交接收事实。 -/
@[legal_model] structure Art42Facts where
  dutyTerminated : FactStatus
  terminationDate : Ymd
  newCustodianSelectedDate : Ymd
  interimCustodianAppointedBeforeNew : FactStatus
  propertyAndRecordsHandedOver : FactStatus
  successorReceivedTimely : FactStatus

@[legal_model] def art42CustodianSuccessionAndHandover : LegalModel (Art42Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 42) "1"
      "基金托管人职责终止的，基金份额持有人大会应当在六个月内选任新基金托管人；新基金托管人产生前，由国务院证券监督管理机构指定临时基金托管人。")
    "托管人职责终止时须于 6 自然月内选任新托管人、产生前由证监会指定临时托管人，并妥善保管财产与资料及时移交接收。"
    "采用 `withinCalendarMonths ... 6` 精确核验 6 自然月承接期。"
    (fun f =>
      let selectedIn6Months := fsOfOptionBool (withinCalendarMonths f.terminationDate f.newCustodianSelectedDate 6)
      fsImplies f.dutyTerminated
        (FactStatus.all
          [selectedIn6Months, f.interimCustodianAppointedBeforeNew,
           f.propertyAndRecordsHandedOver, f.successorReceivedTimely]))
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 42) "2"
          "基金托管人职责终止的，应当妥善保管基金财产和基金托管业务资料，及时办理基金财产和基金托管业务的移交手续，新基金托管人或者临时基金托管人应当及时接收。",
        .relatedProvision, "第 42 条第 2 款规定基金财产及托管业务资料保管与移交接收义务。"⟩])
    (externalFacts := ["终止日期、新托管人选任日期、临时托管人指定与财产资料交接记录。"])

theorem art42_custodian_succession_iff (f : Art42Facts) :
    (art42CustodianSuccessionAndHandover.expected f = .established ↔
      f.dutyTerminated = .negated ∨
      (withinCalendarMonths f.terminationDate f.newCustodianSelectedDate 6 = some true ∧
       f.interimCustodianAppointedBeforeNew = .established ∧
       f.propertyAndRecordsHandedOver = .established ∧
       f.successorReceivedTimely = .established)) ∧
    (art42CustodianSuccessionAndHandover.expected f = .negated ↔
      f.dutyTerminated = .established ∧
      (withinCalendarMonths f.terminationDate f.newCustodianSelectedDate 6 = some false ∨
       f.interimCustodianAppointedBeforeNew = .negated ∨
       f.propertyAndRecordsHandedOver = .negated ∨
       f.successorReceivedTimely = .negated)) := by
  simp only [art42CustodianSuccessionAndHandover, LegalModel.literal, FactStatus.all,
    fs_implies_est, fs_implies_neg, fs_and_est, fs_and_neg,
    fsOfOptionBool_est, fsOfOptionBool_neg]
  grind

/-- 第 43 条托管人职责终止离任审计、公告与备案三要件。 -/
@[legal_model] structure Art43Facts where
  dutyTerminated : FactStatus
  accountingFirmAudited : FactStatus
  auditResultAnnounced : FactStatus
  auditResultFiledWithCsrc : FactStatus

@[legal_model] def art43CustodianTerminationAudit : LegalModel (Art43Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 43) "1"
      "基金托管人职责终止的，应当按照规定聘请会计师事务所对基金财产进行审计，并将审计结果予以公告，同时报国务院证券监督管理机构备案。")
    "托管人职责终止时须按规定聘请会计师事务所审计基金财产，将结果公告并报证监会备案。"
    "未发生职责终止时不触发本条义务。"
    (fun f =>
      fsImplies f.dutyTerminated
        (FactStatus.all [f.accountingFirmAudited, f.auditResultAnnounced, f.auditResultFiledWithCsrc]))
    (externalFacts := ["托管人职责终止状态、会所审计报告、公告与证监会备案记录。"])

theorem art43_custodian_audit_iff (f : Art43Facts) :
    (art43CustodianTerminationAudit.expected f = .established ↔
      f.dutyTerminated = .negated ∨
      (f.accountingFirmAudited = .established ∧ f.auditResultAnnounced = .established ∧
        f.auditResultFiledWithCsrc = .established)) ∧
    (art43CustodianTerminationAudit.expected f = .negated ↔
      f.dutyTerminated = .established ∧
      (f.accountingFirmAudited = .negated ∨ f.auditResultAnnounced = .negated ∨
        f.auditResultFiledWithCsrc = .negated)) := by
  simp only [art43CustodianTerminationAudit, LegalModel.literal, FactStatus.all,
    fs_implies_est, fs_implies_neg, fs_and_est, fs_and_neg]
  grind

end CnLaw.Semantics.CivilCommercial.SecuritiesInvestmentFundDisjoint.FundCustodians
