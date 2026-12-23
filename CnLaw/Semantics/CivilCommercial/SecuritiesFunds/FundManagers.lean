import CnLaw.Semantics.CivilCommercial.SecuritiesFunds.Common

/-!
# 《中华人民共和国证券投资基金法》第二章 基金管理人（第 12–31 条）

正式法名：《中华人民共和国证券投资基金法》（2012 年修订，2015 年 4 月 24 日修正并施行，
法律编号 `cn_03_018`，版别键 `2015-04-24`）。
官方公开文本：https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_f70635e95c74402c878c9f9a0a362c16.html

## 模块范围与阅读导航
本模块完整建模第二章基金管理人全部 **20 条**（第 12–31 条）：
- 第 12–14 条：管理人组织形式二分（一般：公司/合伙企业；公募：基金管理公司或证监会核准机构）、设立八项条件（含实缴货币注册资本 ≥ 1 亿元人民币 = `10_000_000_000` 分、主要股东最近 3 自然年无违法记录）、设立 6 自然月与变更 ≥ 5% 股东/实控人/重大事项 60 自然日审批期限；
- 第 15–18 条：公募董监高及从业人员六类任职禁止（含破产/吊销未逾 5 自然年）、任职资格（3 自然年工作经历 + 高管额外须具从业资格之非对称）、本人/配偶/利害关系人证券投资事先申报及制度备案、竞业与利益冲突禁止；
- 第 19–22 条：十二项法定职责、八项禁止行为、内部治理与持有人利益优先原则、风险准备金计提与优先赔偿精确分额扣减；
- 第 23–27 条：股东/实控人四项禁止与限期改正/责令转股/限权三步措施、违规两步监管与验收后 3 自然日内解除、董监高未勤勉责令更换、重大风险五类重度监管及责任人边控/司法禁处分；
- 第 28–31 条：职责终止四类事由、6 自然月内选任新管理人及指定临时管理人与移交、离任审计公告备案、私募基金管理人规范授权。
-/

namespace CnLaw.Semantics.CivilCommercial.SecuritiesInvestmentFundDisjoint.FundManagers
open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.LegalModel
open CnLaw.Semantics.CivilCommercial.SecuritiesInvestmentFundDisjoint

/-! ## 第 12 条 · 基金管理人主体资格（一般与公募二分） -/

/-- 第 12 条管理人主体资格核验事实。 -/
@[legal_model] structure Art12Facts where
  isLawfulCompany : FactStatus
  isLawfulPartnership : FactStatus
  isFundManagementCompany : FactStatus
  isCsrcApprovedOtherInstitution : FactStatus

/-- 第 12 条输出：一般基金管理人资格与公募基金管理人资格。 -/
@[legal_model] structure Art12Outcome where
  eligibleGeneralManager : FactStatus
  eligiblePublicFundManager : FactStatus

@[legal_model] def art12ManagerQualification : LegalModel (Art12Facts → Art12Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 12) "1"
      "基金管理人由依法设立的公司或者合伙企业担任。")
    "一般基金管理人须由依法设立的公司或合伙企业担任；公开募集基金的基金管理人须由基金管理公司或经证监会按规定核准的其他机构担任。"
    "自然人不能直接担任基金管理人；专门私募管理人核准从事公募业务另衔接第 96 条。"
    (fun f =>
      { eligibleGeneralManager := f.isLawfulCompany.or f.isLawfulPartnership
        eligiblePublicFundManager :=
          f.isFundManagementCompany.or f.isCsrcApprovedOtherInstitution })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 12) "2"
          "公开募集基金的基金管理人，由基金管理公司或者经国务院证券监督管理机构按照规定核准的其他机构担任。",
        .relatedProvision, "第 12 条第 2 款限定公募基金管理人两类适格主体。"⟩])
    (externalFacts := ["机构法人或合伙设立状态、是否属基金管理公司及是否取得证监会公募核准。"])

theorem art12_manager_qualification_iff (f : Art12Facts) :
    ((art12ManagerQualification.expected f).eligibleGeneralManager = .established ↔
      f.isLawfulCompany = .established ∨ f.isLawfulPartnership = .established) ∧
    ((art12ManagerQualification.expected f).eligibleGeneralManager = .negated ↔
      f.isLawfulCompany = .negated ∧ f.isLawfulPartnership = .negated) ∧
    ((art12ManagerQualification.expected f).eligiblePublicFundManager = .established ↔
      f.isFundManagementCompany = .established ∨ f.isCsrcApprovedOtherInstitution = .established) ∧
    ((art12ManagerQualification.expected f).eligiblePublicFundManager = .negated ↔
      f.isFundManagementCompany = .negated ∧ f.isCsrcApprovedOtherInstitution = .negated) := by
  simp [art12ManagerQualification, LegalModel.literal, fs_or_est, fs_or_neg]

/-! ## 第 13 条 · 设立公募基金管理公司八项法定条件（实缴货币资本 ≥ 1 亿元） -/

/-- 第 13 条设立公募基金管理公司核验事实（注册资本单位：人民币分，1 亿元 = 10_000_000_000 分）。 -/
@[legal_model] structure Art13Facts where
  compliantArticles : FactStatus
  registeredCapitalFen : Nat
  isPaidInMonetaryCapital : FactStatus
  majorShareholderQualified : FactStatus
  majorShareholderLastViolationDate? : Option Ymd
  applicationDate : Ymd
  qualifiedStaffMeetsQuota : FactStatus
  officersQualified : FactStatus
  premisesAndFacilitiesQualified : FactStatus
  governanceAndRiskControlSound : FactStatus
  otherStatutoryConditionsMet : FactStatus
  csrcApproved : FactStatus

@[legal_model] def art13FundCompanyEstablishment : LegalModel (Art13Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 13) "1"
      "设立管理公开募集基金的基金管理公司，应当具备下列条件，并经国务院证券监督管理机构批准：\n\n（一）有符合本法和《中华人民共和国公司法》规定的章程；\n\n（二）注册资本不低于一亿元人民币，且必须为实缴货币资本；\n\n（三）主要股东应当具有经营金融业务或者管理金融机构的良好业绩、良好的财务状况和社会信誉，资产规模达到国务院规定的标准，最近三年没有违法记录；\n\n（四）取得基金从业资格的人员达到法定人数；\n\n（五）董事、监事、高级管理人员具备相应的任职条件；\n\n（六）有符合要求的营业场所、安全防范设施和与基金管理业务有关的其他设施；\n\n（七）有良好的内部治理结构、完善的内部稽核监控制度、风险控制制度；\n\n（八）法律、行政法规规定的和经国务院批准的国务院证券监督管理机构规定的其他条件。")
    "设立公募基金管理公司须经证监会批准并同时满足八项条件，其中注册资本须不低于 1 亿元人民币（10_000_000_000 分）且为实缴货币资本，主要股东须最近 3 个自然年无违法记录（按 `hasReachedCalendarYears` 精确核验）。"
    "若主要股东无历史违法记录（`none`），直接满足无违法要件；存在历史违法记录时，须申请日距最近违法日已满 3 自然年，非法或倒序日期保持 `.undetermined`。"
    (fun f =>
      let capitalOk :=
        (FactStatus.ofBool (decide (10_000_000_000 ≤ f.registeredCapitalFen))).and
          f.isPaidInMonetaryCapital
      let clean3Years :=
        match f.majorShareholderLastViolationDate? with
        | none => .established
        | some vDate => fsOfOptionBool (hasReachedCalendarYears vDate f.applicationDate 3)
      FactStatus.all
        [f.compliantArticles, capitalOk, f.majorShareholderQualified, clean3Years,
         f.qualifiedStaffMeetsQuota, f.officersQualified, f.premisesAndFacilitiesQualified,
         f.governanceAndRiskControlSound, f.otherStatutoryConditionsMet, f.csrcApproved])
    (externalFacts := ["章程合规性、实缴货币注册资本额、主要股东资质与最近违法日期、从业人员人数、董监高资质、场所设施、内控风控及证监会批准文件。"])

theorem art13_establishment_iff (f : Art13Facts) :
    (art13FundCompanyEstablishment.expected f = .established ↔
      f.compliantArticles = .established ∧
      10_000_000_000 ≤ f.registeredCapitalFen ∧
      f.isPaidInMonetaryCapital = .established ∧
      f.majorShareholderQualified = .established ∧
      (match f.majorShareholderLastViolationDate? with
       | none => True
       | some vDate => hasReachedCalendarYears vDate f.applicationDate 3 = some true) ∧
      f.qualifiedStaffMeetsQuota = .established ∧
      f.officersQualified = .established ∧
      f.premisesAndFacilitiesQualified = .established ∧
      f.governanceAndRiskControlSound = .established ∧
      f.otherStatutoryConditionsMet = .established ∧
      f.csrcApproved = .established) ∧
    (art13FundCompanyEstablishment.expected f = .negated ↔
      f.compliantArticles = .negated ∨
      f.registeredCapitalFen < 10_000_000_000 ∨
      f.isPaidInMonetaryCapital = .negated ∨
      f.majorShareholderQualified = .negated ∨
      (match f.majorShareholderLastViolationDate? with
       | none => False
       | some vDate => hasReachedCalendarYears vDate f.applicationDate 3 = some false) ∨
      f.qualifiedStaffMeetsQuota = .negated ∨
      f.officersQualified = .negated ∨
      f.premisesAndFacilitiesQualified = .negated ∨
      f.governanceAndRiskControlSound = .negated ∨
      f.otherStatutoryConditionsMet = .negated ∨
      f.csrcApproved = .negated) := by
  cases h : f.majorShareholderLastViolationDate? with
  | none =>
    simp only [art13FundCompanyEstablishment, LegalModel.literal, h, FactStatus.all,
      fs_and_est, fs_and_neg, fs_ofBool_est, fs_ofBool_neg,
      decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_le]
    grind
  | some vDate =>
    simp only [art13FundCompanyEstablishment, LegalModel.literal, h, FactStatus.all,
      fs_and_est, fs_and_neg, fs_ofBool_est, fs_ofBool_neg,
      fsOfOptionBool_est, fsOfOptionBool_neg,
      decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_le]
    grind

/-! ## 第 14 条 · 设立 6 个月审批与变更 ≥ 5% 股权/实控人/重大事项 60 日审批 -/

/-- 第 14 条行政审批期限、持股 ≥ 5% 触发与驳回说明理由核验事实。 -/
@[legal_model] structure Art14Facts where
  establishmentAcceptedDate : Ymd
  establishmentDecisionDate : Ymd
  establishmentNotified : FactStatus
  establishmentDenied : FactStatus
  establishmentReasonGiven : FactStatus
  totalShares : Nat
  changedShareholderShares : Nat
  changesActualController : FactStatus
  changesOtherMajorMatter : FactStatus
  changeCsrcApproved : FactStatus
  changeAcceptedDate : Ymd
  changeDecisionDate : Ymd
  changeNotified : FactStatus
  changeDenied : FactStatus
  changeReasonGiven : FactStatus

/-- 第 14 条输出：
- `establishmentReviewCompliant`：设立申请 6 个自然月内决定、通知及不予批准说明理由的机关审查程序合规；
- `changeRequiresApproval`：变更持股 ≥ 5% 股东、实际控制人或其他重大事项是否触发报批义务；
- `changeImplementationPermitted`：基金管理公司是否获准实施该变更（不需报批直接允许，需报批则须经证监会批准）；
- `changeAgencyProcedureCompliant`：证监会对需报批变更的审查程序是否合规（60 个自然日内决定、通知申请人及不予批准须说明理由；与是否批准的实体结论分离，确保合法驳回与无理由驳回可区分）。 -/
@[legal_model] structure Art14Outcome where
  establishmentReviewCompliant : FactStatus
  changeRequiresApproval : FactStatus
  changeImplementationPermitted : FactStatus
  changeAgencyProcedureCompliant : FactStatus

@[legal_model] def art14ApprovalTimelines : LegalModel (Art14Facts → Art14Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 14) "1"
      "国务院证券监督管理机构应当自受理基金管理公司设立申请之日起六个月内依照本法第十三条规定的条件和审慎监管原则进行审查，作出批准或者不予批准的决定，并通知申请人；不予批准的，应当说明理由。")
    "设立申请须自受理起 6 个自然月内作出决定并通知，不予批准须说明理由；变更持股 ≥ 5% 股东（精确交叉相乘 `totalShares ≤ 20 * changedShareholderShares`，分母为 0 或分子超分母保持待定）、变更实际控制人或其他重大事项须报证监会批准。模型将“公司是否获准实施变更（`changeImplementationPermitted`）”与“机关 60 日决定、通知及驳回说明理由程序合规（`changeAgencyProcedureCompliant`）”分列，确保依法不予批准且已说明理由时不再误判机关程序缺失。"
    "精确检验 6 个自然月（`withinCalendarMonths`）、60 个自然日（`withinCalendarDays`）与 5% 股权比例，分母无效时保持 `.undetermined`。"
    (fun f =>
      let estTimely := fsOfOptionBool (withinCalendarMonths f.establishmentAcceptedDate f.establishmentDecisionDate 6)
      let estReason := fsImplies f.establishmentDenied f.establishmentReasonGiven
      let fivePct :=
        if f.totalShares = 0 ∨ f.totalShares < f.changedShareholderShares then .undetermined
        else FactStatus.ofBool (decide (f.totalShares ≤ 20 * f.changedShareholderShares))
      let requiresApproval :=
        fivePct.or (f.changesActualController.or f.changesOtherMajorMatter)
      let chgTimely := fsOfOptionBool (withinCalendarDays f.changeAcceptedDate f.changeDecisionDate 60 false)
      let chgReason := fsImplies f.changeDenied f.changeReasonGiven
      { establishmentReviewCompliant := FactStatus.all [estTimely, f.establishmentNotified, estReason]
        changeRequiresApproval := requiresApproval
        changeImplementationPermitted := fsImplies requiresApproval f.changeCsrcApproved
        changeAgencyProcedureCompliant :=
          fsImplies requiresApproval (FactStatus.all [chgTimely, f.changeNotified, chgReason]) })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 14) "2"
          "基金管理公司变更持有百分之五以上股权的股东，变更公司的实际控制人，或者变更其他重大事项，应当报经国务院证券监督管理机构批准。国务院证券监督管理机构应当自受理申请之日起六十日内作出批准或者不予批准的决定，并通知申请人；不予批准的，应当说明理由。",
        .relatedProvision, "第 14 条第 2 款规定 5% 股权变更、实控人及重大事项审批与 60 日审查期限。"⟩])
    (externalFacts := ["受理日期、决定日期、通知与驳回理由记录、总股本及变动股东持股数、实控人及重大事项变动事实。"])

theorem art14_approval_timelines_iff (f : Art14Facts) :
    ((art14ApprovalTimelines.expected f).establishmentReviewCompliant = .established ↔
      withinCalendarMonths f.establishmentAcceptedDate f.establishmentDecisionDate 6 = some true ∧
      f.establishmentNotified = .established ∧
      (f.establishmentDenied = .negated ∨ f.establishmentReasonGiven = .established)) ∧
    ((art14ApprovalTimelines.expected f).establishmentReviewCompliant = .negated ↔
      withinCalendarMonths f.establishmentAcceptedDate f.establishmentDecisionDate 6 = some false ∨
      f.establishmentNotified = .negated ∨
      (f.establishmentDenied = .established ∧ f.establishmentReasonGiven = .negated)) ∧
    ((art14ApprovalTimelines.expected f).changeRequiresApproval = .established ↔
      (0 < f.totalShares ∧ f.changedShareholderShares ≤ f.totalShares ∧
        f.totalShares ≤ 20 * f.changedShareholderShares) ∨
      f.changesActualController = .established ∨
      f.changesOtherMajorMatter = .established) ∧
    ((art14ApprovalTimelines.expected f).changeRequiresApproval = .negated ↔
      (0 < f.totalShares ∧ f.changedShareholderShares ≤ f.totalShares ∧
        20 * f.changedShareholderShares < f.totalShares) ∧
      f.changesActualController = .negated ∧
      f.changesOtherMajorMatter = .negated) := by
  simp only [art14ApprovalTimelines, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_or_est, fs_or_neg, fs_implies_est, fs_implies_neg,
    fsOfOptionBool_est, fsOfOptionBool_neg]
  by_cases h : f.totalShares = 0 ∨ f.totalShares < f.changedShareholderShares
  · simp only [h, ↓reduceIte]
    constructor
    · grind
    · constructor
      · grind
      · constructor
        · constructor
          · intro h1
            rcases h1 with hfalse | hrest
            · cases hfalse
            · exact Or.inr hrest
          · intro h2
            rcases h2 with hpos | hrest
            · omega
            · exact Or.inr hrest
        · constructor
          · intro h1; cases h1.1
          · intro h2; omega
  · simp only [h, ↓reduceIte, fs_ofBool_est, fs_ofBool_neg,
      decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_le]
    have hpos : 0 < f.totalShares ∧ f.changedShareholderShares ≤ f.totalShares := by omega
    grind

theorem art14_change_review_iff (f : Art14Facts) :
    ((art14ApprovalTimelines.expected f).changeImplementationPermitted = .established ↔
      (art14ApprovalTimelines.expected f).changeRequiresApproval = .negated ∨
      f.changeCsrcApproved = .established) ∧
    ((art14ApprovalTimelines.expected f).changeImplementationPermitted = .negated ↔
      (art14ApprovalTimelines.expected f).changeRequiresApproval = .established ∧
      f.changeCsrcApproved = .negated) ∧
    ((art14ApprovalTimelines.expected f).changeAgencyProcedureCompliant = .established ↔
      (art14ApprovalTimelines.expected f).changeRequiresApproval = .negated ∨
      (withinCalendarDays f.changeAcceptedDate f.changeDecisionDate 60 false = some true ∧
       f.changeNotified = .established ∧
       (f.changeDenied = .negated ∨ f.changeReasonGiven = .established))) ∧
    ((art14ApprovalTimelines.expected f).changeAgencyProcedureCompliant = .negated ↔
      (art14ApprovalTimelines.expected f).changeRequiresApproval = .established ∧
      (withinCalendarDays f.changeAcceptedDate f.changeDecisionDate 60 false = some false ∨
       f.changeNotified = .negated ∨
       (f.changeDenied = .established ∧ f.changeReasonGiven = .negated))) := by
  simp only [art14ApprovalTimelines, LegalModel.literal, FactStatus.all,
    fs_implies_est, fs_implies_neg, fs_and_est, fs_and_neg,
    fsOfOptionBool_est, fsOfOptionBool_neg]
  grind

/-- 第 14 条第 2 款 5% 股权门槛与批准/有理由拒绝/无理由拒绝分离见证：
1. 持股 5/100 触发报批，受理后第 10 日批准并通知：`changeRequiresApproval`、`changeImplementationPermitted` 与 `changeAgencyProcedureCompliant` 均为 `.established`；
2. 同一 5/100 持股变更于第 10 日不予批准、已通知且已说明理由：未获准实施（`changeImplementationPermitted = .negated`），但机关审查程序合规（`changeAgencyProcedureCompliant = .established`）；
3. 仅删去说明理由（`changeReasonGiven = .negated`）：机关审查程序立即转为 `.negated`，严格区分合法驳回与无理由驳回；
4. 持股 4/100 且无实控人/重大事项变更：`changeRequiresApproval = .negated`，保留精确 5% 门槛边界。 -/
theorem art14_denial_reason_and_five_percent_witnesses :
    let mk (shares : Nat) (approved denied reason : FactStatus) : Art14Facts :=
      { establishmentAcceptedDate := ⟨2024, 1, 1⟩
        establishmentDecisionDate := ⟨2024, 3, 1⟩
        establishmentNotified := .established
        establishmentDenied := .negated
        establishmentReasonGiven := .negated
        totalShares := 100
        changedShareholderShares := shares
        changesActualController := .negated
        changesOtherMajorMatter := .negated
        changeCsrcApproved := approved
        changeAcceptedDate := ⟨2024, 5, 1⟩
        changeDecisionDate := ⟨2024, 5, 11⟩
        changeNotified := .established
        changeDenied := denied
        changeReasonGiven := reason }
    let oApproved := art14ApprovalTimelines.expected (mk 5 .established .negated .negated)
    let oDeniedWithReason := art14ApprovalTimelines.expected (mk 5 .negated .established .established)
    let oDeniedNoReason := art14ApprovalTimelines.expected (mk 5 .negated .established .negated)
    let oBelow5Pct := art14ApprovalTimelines.expected (mk 4 .negated .negated .negated)
    oApproved.changeRequiresApproval = .established ∧
    oApproved.changeImplementationPermitted = .established ∧
    oApproved.changeAgencyProcedureCompliant = .established ∧
    oDeniedWithReason.changeRequiresApproval = .established ∧
    oDeniedWithReason.changeImplementationPermitted = .negated ∧
    oDeniedWithReason.changeAgencyProcedureCompliant = .established ∧
    oDeniedNoReason.changeRequiresApproval = .established ∧
    oDeniedNoReason.changeImplementationPermitted = .negated ∧
    oDeniedNoReason.changeAgencyProcedureCompliant = .negated ∧
    oBelow5Pct.changeRequiresApproval = .negated := by
  decide

/-! ## 第 15 条 · 公募基金管理人董监高及从业人员六类任职禁止 -/

/-- 第 15 条六项任职禁止触发事实（含第（二）项破产清算终结/吊销执照未逾 5 自然年精确判定）。 -/
@[legal_model] structure Art15Facts where
  convictedSpecifiedEconomicCrimes : FactStatus
  personallyLiableForBankruptcyOrRevocation : FactStatus
  bankruptcyOrRevocationDate? : Option Ymd
  appointmentDate : Ymd
  largeOverduePersonalDebt : FactStatus
  expelledForViolationFromFinanceOrStateOrg : FactStatus
  revokedProfessionalLicenseForViolation : FactStatus
  otherStatutoryBar : FactStatus

@[legal_model] def art15Disqualification : LegalModel (Art15Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 15) "1"
      "有下列情形之一的，不得担任公开募集基金的基金管理人的董事、监事、高级管理人员和其他从业人员：\n\n（一）因犯有贪污贿赂、渎职、侵犯财产罪或者破坏社会主义市场经济秩序罪，被判处刑罚的；\n\n（二）对所任职的公司、企业因经营不善破产清算或者因违法被吊销营业执照负有个人责任的董事、监事、厂长、高级管理人员，自该公司、企业破产清算终结或者被吊销营业执照之日起未逾五年的；\n\n（三）个人所负债务数额较大，到期未清偿的；\n\n（四）因违法行为被开除的基金管理人、基金托管人、证券交易所、证券公司、证券登记结算机构、期货交易所、期货公司及其他机构的从业人员和国家机关工作人员；\n\n（五）因违法行为被吊销执业证书或者被取消资格的律师、注册会计师和资产评估机构、验证机构的从业人员、投资咨询从业人员；\n\n（六）法律、行政法规规定不得从事基金业务的其他人员。")
    "六类情形具其一即触发任职禁止（返回 `.established`）；第（二）项须同时存在个人责任且自破产清算终结或吊销营业执照之日起未逾 5 自然年（`withinCalendarYears` 精确公历判定）。"
    "返回值 `.established` 表示不得担任，`.negated` 表示六项禁止事由均不成立；第（二）项涉及未提供日期或非法日期且负有个人责任时保持 `.undetermined`。"
    (fun f =>
      let within5Years :=
        match f.bankruptcyOrRevocationDate? with
        | none => .undetermined
        | some d => fsOfOptionBool (withinCalendarYears d f.appointmentDate 5)
      let item2 := f.personallyLiableForBankruptcyOrRevocation.and within5Years
      fsAny
        [f.convictedSpecifiedEconomicCrimes, item2, f.largeOverduePersonalDebt,
         f.expelledForViolationFromFinanceOrStateOrg, f.revokedProfessionalLicenseForViolation,
         f.otherStatutoryBar])
    (externalFacts := ["刑事犯罪前科、破产/吊销个人责任与终结/吊销日期、到期未清偿大额债务、开除或吊销执业资格记录及其他法定禁入事由。"])

theorem art15_disqualification_iff (f : Art15Facts) :
    (art15Disqualification.expected f = .established ↔
      f.convictedSpecifiedEconomicCrimes = .established ∨
      (f.personallyLiableForBankruptcyOrRevocation = .established ∧
        match f.bankruptcyOrRevocationDate? with
        | none => False
        | some d => withinCalendarYears d f.appointmentDate 5 = some true) ∨
      f.largeOverduePersonalDebt = .established ∨
      f.expelledForViolationFromFinanceOrStateOrg = .established ∨
      f.revokedProfessionalLicenseForViolation = .established ∨
      f.otherStatutoryBar = .established) ∧
    (art15Disqualification.expected f = .negated ↔
      f.convictedSpecifiedEconomicCrimes = .negated ∧
      (f.personallyLiableForBankruptcyOrRevocation = .negated ∨
        match f.bankruptcyOrRevocationDate? with
        | none => False
        | some d => withinCalendarYears d f.appointmentDate 5 = some false) ∧
      f.largeOverduePersonalDebt = .negated ∧
      f.expelledForViolationFromFinanceOrStateOrg = .negated ∧
      f.revokedProfessionalLicenseForViolation = .negated ∧
      f.otherStatutoryBar = .negated) := by
  cases h : f.bankruptcyOrRevocationDate? with
  | none =>
    simp only [art15Disqualification, LegalModel.literal, h, fsAny,
      fs_or_est, fs_or_neg, fs_and_est, fs_and_neg]
    grind
  | some d =>
    simp only [art15Disqualification, LegalModel.literal, h, fsAny,
      fs_or_est, fs_or_neg, fs_and_est, fs_and_neg,
      fsOfOptionBool_est, fsOfOptionBool_neg]
    grind

/-! ## 第 16 条 · 公募董监高任职条件（3 自然年工作经历 + 高管额外从业资格非对称） -/

/-- 第 16 条任职条件核验事实。 -/
@[legal_model] structure Art16Facts where
  familiarWithSecuritiesFundLaws : FactStatus
  relevantWorkStartDate : Ymd
  appointmentDate : Ymd
  isSeniorExecutive : FactStatus
  holdsFundPractitionerQualification : FactStatus

@[legal_model] def art16OfficerQualifications : LegalModel (Art16Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 16) "1"
      "公开募集基金的基金管理人的董事、监事和高级管理人员，应当熟悉证券投资方面的法律、行政法规，具有三年以上与其所任职务相关的工作经历；高级管理人员还应当具备基金从业资格。")
    "公募基金管理人董事、监事、高管均须熟悉证券投资法规且具 3 自然年以上相关工作经历（`hasReachedCalendarYears`）；高级管理人员须额外具备基金从业资格，非高管董监不强制此项。"
    "第 34 条第 2 款将该条准用于基金托管人专门托管部门高级管理人员。"
    (fun f =>
      let threeYears := fsOfOptionBool (hasReachedCalendarYears f.relevantWorkStartDate f.appointmentDate 3)
      FactStatus.all
        [f.familiarWithSecuritiesFundLaws, threeYears,
         fsImplies f.isSeniorExecutive f.holdsFundPractitionerQualification])
    (externalFacts := ["对证券投资法规熟悉程度、相关工作起始与拟任日期、拟任职务是否属高级管理人员及基金从业资格状态。"])

theorem art16_officer_qualifications_iff (f : Art16Facts) :
    (art16OfficerQualifications.expected f = .established ↔
      f.familiarWithSecuritiesFundLaws = .established ∧
      hasReachedCalendarYears f.relevantWorkStartDate f.appointmentDate 3 = some true ∧
      (f.isSeniorExecutive = .negated ∨ f.holdsFundPractitionerQualification = .established)) ∧
    (art16OfficerQualifications.expected f = .negated ↔
      f.familiarWithSecuritiesFundLaws = .negated ∨
      hasReachedCalendarYears f.relevantWorkStartDate f.appointmentDate 3 = some false ∨
      (f.isSeniorExecutive = .established ∧ f.holdsFundPractitionerQualification = .negated)) := by
  simp only [art16OfficerQualifications, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_implies_est, fs_implies_neg,
    fsOfOptionBool_est, fsOfOptionBool_neg]
  grind

/-! ## 第 17 条 · 人员及利害关系人证券投资事先申报与管理制度备案 -/

/-- 第 17 条两款核验事实。 -/
@[legal_model] structure Art17Facts where
  personOrSpouseOrRelatedInvests : FactStatus
  declaredPriorToInvestment : FactStatus
  conflictsWithHolders : FactStatus
  managerEstablishedSystem : FactStatus
  systemFiledWithCsrc : FactStatus

/-- 第 17 条输出：个人申报与无冲突合规、管理人建制与备案合规。 -/
@[legal_model] structure Art17Outcome where
  personalInvestmentCompliant : FactStatus
  managerSystemCompliant : FactStatus

@[legal_model] def art17SecuritiesInvestmentDeclaration : LegalModel (Art17Facts → Art17Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 17) "1"
      "公开募集基金的基金管理人的董事、监事、高级管理人员和其他从业人员，其本人、配偶、利害关系人进行证券投资，应当事先向基金管理人申报，并不得与基金份额持有人发生利益冲突。")
    "相关人员本人、配偶或利害关系人进行证券投资须事先向管理人申报且不得与持有人利益冲突；管理人须建立申报、登记、审查、处置管理制度并报证监会备案。"
    "违反两款的行政罚款分别由第 120 条第 1、2 款独立规定。"
    (fun f =>
      { personalInvestmentCompliant :=
          fsImplies f.personOrSpouseOrRelatedInvests
            (f.declaredPriorToInvestment.and f.conflictsWithHolders.not)
        managerSystemCompliant := f.managerEstablishedSystem.and f.systemFiledWithCsrc })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 17) "2"
          "公开募集基金的基金管理人应当建立前款规定人员进行证券投资的申报、登记、审查、处置等管理制度，并报国务院证券监督管理机构备案。",
        .relatedProvision, "第 17 条第 2 款要求建立全流程管理制度并报证监会备案。"⟩])
    (externalFacts := ["投资主体范围、是否事先申报、是否存在利益冲突、内部管理制度建立及备案记录。"])

theorem art17_declaration_iff (f : Art17Facts) :
    ((art17SecuritiesInvestmentDeclaration.expected f).personalInvestmentCompliant = .established ↔
      f.personOrSpouseOrRelatedInvests = .negated ∨
      (f.declaredPriorToInvestment = .established ∧ f.conflictsWithHolders = .negated)) ∧
    ((art17SecuritiesInvestmentDeclaration.expected f).personalInvestmentCompliant = .negated ↔
      f.personOrSpouseOrRelatedInvests = .established ∧
      (f.declaredPriorToInvestment = .negated ∨ f.conflictsWithHolders = .established)) ∧
    ((art17SecuritiesInvestmentDeclaration.expected f).managerSystemCompliant = .established ↔
      f.managerEstablishedSystem = .established ∧ f.systemFiledWithCsrc = .established) ∧
    ((art17SecuritiesInvestmentDeclaration.expected f).managerSystemCompliant = .negated ↔
      f.managerEstablishedSystem = .negated ∨ f.systemFiledWithCsrc = .negated) := by
  simp only [art17SecuritiesInvestmentDeclaration, LegalModel.literal,
    fs_implies_est, fs_implies_neg, fs_and_est, fs_and_neg, fs_not_est, fs_not_neg]
  grind

/-! ## 第 18 条 · 兼职禁止与禁止损害基金及持有人利益活动 -/

/-- 第 18 条禁止行为核验事实。 -/
@[legal_model] structure Art18Facts where
  holdsPostAtCustodianOrOtherManager : FactStatus
  engagesInHarmfulTradingOrActivity : FactStatus

@[legal_model] def art18ConcurrentPostAndHarmProhibition : LegalModel (Art18Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 18) "1"
      "公开募集基金的基金管理人的董事、监事、高级管理人员和其他从业人员，不得担任基金托管人或者其他基金管理人的任何职务，不得从事损害基金财产和基金份额持有人利益的证券交易及其他活动。")
    "公募基金管理人董监高及其他从业人员既不得在基金托管人或其他基金管理人担任任何职务，亦不得从事损害基金财产和持有人利益的证券交易及其他活动（任一发生即构成违法）。"
    "返回 `.established` 表示构成第 18 条违法行为（衔接第 121 条双档处罚）。"
    (fun f => f.holdsPostAtCustodianOrOtherManager.or f.engagesInHarmfulTradingOrActivity)
    (externalFacts := ["是否兼任托管人或其他管理人职务、交易或活动是否损害基金财产及持有人利益。"])

theorem art18_prohibition_iff (f : Art18Facts) :
    (art18ConcurrentPostAndHarmProhibition.expected f = .established ↔
      f.holdsPostAtCustodianOrOtherManager = .established ∨
      f.engagesInHarmfulTradingOrActivity = .established) ∧
    (art18ConcurrentPostAndHarmProhibition.expected f = .negated ↔
      f.holdsPostAtCustodianOrOtherManager = .negated ∧
      f.engagesInHarmfulTradingOrActivity = .negated) := by
  simp [art18ConcurrentPostAndHarmProhibition, LegalModel.literal, fs_or_est, fs_or_neg]

/-! ## 第 19 条 · 公募基金管理人十二项法定职责 -/

/-- 第 19 条十二项职责履行事实。 -/
@[legal_model] structure Art19Facts where
  raisesSellsRegistersUnits : FactStatus
  handlesFundFiling : FactStatus
  managesAndBooksSeparately : FactStatus
  determinesAndDistributesIncome : FactStatus
  accountsAndPreparesFinancialReports : FactStatus
  preparesInterimAndAnnualReports : FactStatus
  computesNavAndPrices : FactStatus
  disclosesManagementInfo : FactStatus
  convenesHolderMeetings : FactStatus
  preservesManagementRecords : FactStatus
  litigatesInManagerNameForHolders : FactStatus
  performsOtherCsrcDuties : FactStatus

@[legal_model] def art19ManagerDuties : LegalModel (Art19Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 19) "1"
      "公开募集基金的基金管理人应当履行下列职责：\n\n（一）依法募集资金，办理基金份额的发售和登记事宜；\n\n（二）办理基金备案手续；\n\n（三）对所管理的不同基金财产分别管理、分别记账，进行证券投资；\n\n（四）按照基金合同的约定确定基金收益分配方案，及时向基金份额持有人分配收益；\n\n（五）进行基金会计核算并编制基金财务会计报告；\n\n（六）编制中期和年度基金报告；\n\n（七）计算并公告基金资产净值，确定基金份额申购、赎回价格；\n\n（八）办理与基金财产管理业务活动有关的信息披露事项；\n\n（九）按照规定召集基金份额持有人大会；\n\n（十）保存基金财产管理业务活动的记录、账册、报表和其他相关资料；\n\n（十一）以基金管理人名义，代表基金份额持有人利益行使诉讼权利或者实施其他法律行为；\n\n（十二）国务院证券监督管理机构规定的其他职责。")
    "公募基金管理人须全面履行十二项法定职责，任一职责未履行即构成履职缺失。"
    "各项职责可依第 101 条委托服务机构代办部分事务，但管理人法定责任不因委托而免除。"
    (fun f => FactStatus.all
      [f.raisesSellsRegistersUnits, f.handlesFundFiling, f.managesAndBooksSeparately,
       f.determinesAndDistributesIncome, f.accountsAndPreparesFinancialReports,
       f.preparesInterimAndAnnualReports, f.computesNavAndPrices, f.disclosesManagementInfo,
       f.convenesHolderMeetings, f.preservesManagementRecords,
       f.litigatesInManagerNameForHolders, f.performsOtherCsrcDuties])
    (externalFacts := ["十二项法定职责在具体基金运作期间的实际履职核查记录。"])

theorem art19_manager_duties_iff (f : Art19Facts) :
    (art19ManagerDuties.expected f = .established ↔
      f.raisesSellsRegistersUnits = .established ∧ f.handlesFundFiling = .established ∧
      f.managesAndBooksSeparately = .established ∧ f.determinesAndDistributesIncome = .established ∧
      f.accountsAndPreparesFinancialReports = .established ∧ f.preparesInterimAndAnnualReports = .established ∧
      f.computesNavAndPrices = .established ∧ f.disclosesManagementInfo = .established ∧
      f.convenesHolderMeetings = .established ∧ f.preservesManagementRecords = .established ∧
      f.litigatesInManagerNameForHolders = .established ∧ f.performsOtherCsrcDuties = .established) ∧
    (art19ManagerDuties.expected f = .negated ↔
      f.raisesSellsRegistersUnits = .negated ∨ f.handlesFundFiling = .negated ∨
      f.managesAndBooksSeparately = .negated ∨ f.determinesAndDistributesIncome = .negated ∨
      f.accountsAndPreparesFinancialReports = .negated ∨ f.preparesInterimAndAnnualReports = .negated ∨
      f.computesNavAndPrices = .negated ∨ f.disclosesManagementInfo = .negated ∨
      f.convenesHolderMeetings = .negated ∨ f.preservesManagementRecords = .negated ∨
      f.litigatesInManagerNameForHolders = .negated ∨ f.performsOtherCsrcDuties = .negated) := by
  simp [art19ManagerDuties, LegalModel.literal, FactStatus.all, fs_and_est, fs_and_neg]

/-! ## 第 20 条 · 公募基金管理人及人员八项禁止行为 -/

/-- 第 20 条八项禁止行为核验事实。 -/
@[legal_model] structure Art20Facts where
  comminglesAssets : FactStatus
  unfairTreatmentAcrossFunds : FactStatus
  benefitsThirdPartyUsingFundOrPost : FactStatus
  promisesReturnOrLossBearing : FactStatus
  embezzlesOrMisappropriates : FactStatus
  leaksOrTradesOnNonPublicInfo : FactStatus
  neglectsDuty : FactStatus
  otherProhibitedAct : FactStatus

@[legal_model] def art20ProhibitedActs : LegalModel (Art20Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 20) "1"
      "公开募集基金的基金管理人及其董事、监事、高级管理人员和其他从业人员不得有下列行为：\n\n（一）将其固有财产或者他人财产混同于基金财产从事证券投资；\n\n（二）不公平地对待其管理的不同基金财产；\n\n（三）利用基金财产或者职务之便为基金份额持有人以外的人牟取利益；\n\n（四）向基金份额持有人违规承诺收益或者承担损失；\n\n（五）侵占、挪用基金财产；\n\n（六）泄露因职务便利获取的未公开信息、利用该信息从事或者明示、暗示他人从事相关的交易活动；\n\n（七）玩忽职守，不按照规定履行职责；\n\n（八）法律、行政法规和国务院证券监督管理机构规定禁止的其他行为。")
    "公募基金管理人及其董监高和从业人员实施八项禁止行为中任一项即触发违法（第 38 条亦准用于基金托管人，第 123 条规定相应罚则与收益归入）。"
    "返回 `.established` 表示实施了禁止行为，`.negated` 表示八项禁止行为均未实施。"
    (fun f => fsAny
      [f.comminglesAssets, f.unfairTreatmentAcrossFunds, f.benefitsThirdPartyUsingFundOrPost,
       f.promisesReturnOrLossBearing, f.embezzlesOrMisappropriates,
       f.leaksOrTradesOnNonPublicInfo, f.neglectsDuty, f.otherProhibitedAct])
    (externalFacts := ["八类禁止行为的监管稽查或司法查明事实。"])

theorem art20_prohibited_acts_iff (f : Art20Facts) :
    (art20ProhibitedActs.expected f = .established ↔
      f.comminglesAssets = .established ∨ f.unfairTreatmentAcrossFunds = .established ∨
      f.benefitsThirdPartyUsingFundOrPost = .established ∨ f.promisesReturnOrLossBearing = .established ∨
      f.embezzlesOrMisappropriates = .established ∨ f.leaksOrTradesOnNonPublicInfo = .established ∨
      f.neglectsDuty = .established ∨ f.otherProhibitedAct = .established) ∧
    (art20ProhibitedActs.expected f = .negated ↔
      f.comminglesAssets = .negated ∧ f.unfairTreatmentAcrossFunds = .negated ∧
      f.benefitsThirdPartyUsingFundOrPost = .negated ∧ f.promisesReturnOrLossBearing = .negated ∧
      f.embezzlesOrMisappropriates = .negated ∧ f.leaksOrTradesOnNonPublicInfo = .negated ∧
      f.neglectsDuty = .negated ∧ f.otherProhibitedAct = .negated) := by
  simp [art20ProhibitedActs, LegalModel.literal, fsAny, fs_or_est, fs_or_neg]

/-! ## 第 21 条 · 内部治理、专业人士持股计划与持有人利益优先原则 -/

/-- 第 21 条公司治理与持有人利益优先核验事实。 -/
@[legal_model] structure Art21Facts where
  governanceAndIndependentOpsEstablished : FactStatus
  adoptsProfessionalShareholdingPlan : FactStatus
  holderInterestPriorityFollowed : FactStatus

/-- 第 21 条输出：法定强制治理与优先原则合规、是否启用允许的持股计划。 -/
@[legal_model] structure Art21Outcome where
  mandatoryGovernanceCompliant : FactStatus
  professionalIncentivePlanEnabled : FactStatus

@[legal_model] def art21GovernanceAndHolderPriority : LegalModel (Art21Facts → Art21Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 21) "1"
      "公开募集基金的基金管理人应当建立良好的内部治理结构，明确股东会、董事会、监事会和高级管理人员的职责权限，确保基金管理人独立运作。")
    "第 1、3 款为强制规范（建立良好内部治理确保独立运作，且股东/董监高履职遵循持有人利益优先原则）；第 2 款专业人士持股计划为授权性条款（“可以实行”），未实行不构成违法。"
    "严格区分强制合规要件与授权性激励安排，防止将授权性持股计划误判为强制义务。"
    (fun f =>
      { mandatoryGovernanceCompliant :=
          f.governanceAndIndependentOpsEstablished.and f.holderInterestPriorityFollowed
        professionalIncentivePlanEnabled := f.adoptsProfessionalShareholdingPlan })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 21) "2"
          "公开募集基金的基金管理人可以实行专业人士持股计划，建立长效激励约束机制。",
        .relatedProvision, "第 21 条第 2 款授权实行专业人士持股计划。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 21) "3"
          "公开募集基金的基金管理人的股东、董事、监事和高级管理人员在行使权利或者履行职责时，应当遵循基金份额持有人利益优先的原则。",
        .relatedProvision, "第 21 条第 3 款确立基金份额持有人利益优先强制原则。"⟩])
    (externalFacts := ["治理结构与独立运作状况、持股计划设立情况及持有人利益优先原则执行事实。"])

theorem art21_governance_iff (f : Art21Facts) :
    ((art21GovernanceAndHolderPriority.expected f).mandatoryGovernanceCompliant = .established ↔
      f.governanceAndIndependentOpsEstablished = .established ∧
      f.holderInterestPriorityFollowed = .established) ∧
    ((art21GovernanceAndHolderPriority.expected f).mandatoryGovernanceCompliant = .negated ↔
      f.governanceAndIndependentOpsEstablished = .negated ∨
      f.holderInterestPriorityFollowed = .negated) ∧
    ((art21GovernanceAndHolderPriority.expected f).professionalIncentivePlanEnabled = .established ↔
      f.adoptsProfessionalShareholdingPlan = .established) ∧
    ((art21GovernanceAndHolderPriority.expected f).professionalIncentivePlanEnabled = .negated ↔
      f.adoptsProfessionalShareholdingPlan = .negated) := by
  simp [art21GovernanceAndHolderPriority, LegalModel.literal, fs_and_est, fs_and_neg]

/-! ## 第 22 条 · 风险准备金计提与优先赔付精确分额扣减 -/

/-- 第 22 条风险准备金计提与优先赔偿计算输入（金额单位：人民币分）。 -/
@[legal_model] structure Art22Facts where
  provisionedFromManagementFee : FactStatus
  liabilityTriggered : FactStatus
  riskReserveBalanceFen : Nat
  compensationDueFen : Nat

/-- 第 22 条输出：计提合规、风险准备金可优先赔付额及剩余须由其他固有财产补足额。 -/
@[legal_model] structure Art22Outcome where
  provisioningCompliant : FactStatus
  priorityReserveUsagePermitted : FactStatus
  paidFromReserveFen : Nat
  shortfallForOtherOwnAssetsFen : Nat

@[legal_model] def art22RiskReserve : LegalModel (Art22Facts → Art22Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 22) "1"
      "公开募集基金的基金管理人应当从管理基金的报酬中计提风险准备金。")
    "公募基金管理人应当从管理报酬计提风险准备金；因违法违规或违约造成基金财产或持有人损失须担责时，可优先以风险准备金赔付（精确扣减 `min reserve due`），不足部分由其他固有财产补足（衔接第 151 条）。"
    "第 38 条将该条准用于基金托管人；具体计提比例另依证监会规章执行。"
    (fun f =>
      let fromReserve := min f.riskReserveBalanceFen f.compensationDueFen
      { provisioningCompliant := f.provisionedFromManagementFee
        priorityReserveUsagePermitted := f.liabilityTriggered
        paidFromReserveFen := fromReserve
        shortfallForOtherOwnAssetsFen := f.compensationDueFen - fromReserve })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 22) "2"
          "公开募集基金的基金管理人因违法违规、违反基金合同等原因给基金财产或者基金份额持有人合法权益造成损失，应当承担赔偿责任的，可以优先使用风险准备金予以赔偿。",
        .relatedProvision, "第 22 条第 2 款确立风险准备金优先赔付规则。"⟩])
    (externalFacts := ["是否依规从管理报酬计提风险准备金、违法违约赔偿责任是否成立及准备金余额与应赔金额。"])

theorem art22_risk_reserve_iff_and_conservation (f : Art22Facts) :
    ((art22RiskReserve.expected f).provisioningCompliant = .established ↔
      f.provisionedFromManagementFee = .established) ∧
    ((art22RiskReserve.expected f).provisioningCompliant = .negated ↔
      f.provisionedFromManagementFee = .negated) ∧
    ((art22RiskReserve.expected f).priorityReserveUsagePermitted = .established ↔
      f.liabilityTriggered = .established) ∧
    ((art22RiskReserve.expected f).priorityReserveUsagePermitted = .negated ↔
      f.liabilityTriggered = .negated) ∧
    ((art22RiskReserve.expected f).paidFromReserveFen =
      min f.riskReserveBalanceFen f.compensationDueFen) ∧
    ((art22RiskReserve.expected f).paidFromReserveFen +
      (art22RiskReserve.expected f).shortfallForOtherOwnAssetsFen = f.compensationDueFen) ∧
    ((art22RiskReserve.expected f).paidFromReserveFen ≤ f.riskReserveBalanceFen) := by
  simp only [art22RiskReserve, LegalModel.literal]
  refine ⟨by trivial, by trivial, by trivial, by trivial, trivial, by omega, by omega⟩

/-! ## 第 23 条 · 股东及实际控制人禁止行为与限期改正/转股/限权三步监管 -/

/-- 第 23 条股东与实际控制人行为及监管条件事实。 -/
@[legal_model] structure Art23Facts where
  timelyMajorMatterReport : FactStatus
  falseOrWithdrawnCapital : FactStatus
  unauthorizedIntervention : FactStatus
  demandsSelfServingFundUse : FactStatus
  otherCsrcProhibitedAct : FactStatus
  shareholderLostStatutoryQualification : FactStatus
  remediationAndTransferCompleted : FactStatus

/-- 第 23 条三款输出：禁止行为触发、应当责令限期改正/可视情节责令转股、整改转股前可限制股东权利。 -/
@[legal_model] structure Art23Outcome where
  prohibitedActOccurred : FactStatus
  mandatoryRectificationAndTransferPower : FactStatus
  shareholderRightsRestrictionPermitted : FactStatus

@[legal_model] def art23ShareholderAndControllerControls : LegalModel (Art23Facts → Art23Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 23) "1"
      "公开募集基金的基金管理人的股东、实际控制人应当按照国务院证券监督管理机构的规定及时履行重大事项报告义务，并不得有下列行为：\n\n（一）虚假出资或者抽逃出资；\n\n（二）未依法经股东会或者董事会决议擅自干预基金管理人的基金经营活动；\n\n（三）要求基金管理人利用基金财产为自己或者他人牟取利益，损害基金份额持有人利益；\n\n（四）国务院证券监督管理机构规定禁止的其他行为。")
    "股东或实控人实施四项禁止行为之一或股东不再符合法定条件时，证监会应当责令限期改正并可视情节责令转让股权；在其按要求改正及完成转股前，证监会可限制有关股东行使股东权利。"
    "及时报告重大事项义务另记入事实字段；违法所得罚款责任另衔接第 124 条。"
    (fun f =>
      let prohibited := fsAny
        [f.falseOrWithdrawnCapital, f.unauthorizedIntervention,
         f.demandsSelfServingFundUse, f.otherCsrcProhibitedAct]
      let trigger := prohibited.or f.shareholderLostStatutoryQualification
      { prohibitedActOccurred := prohibited.or f.timelyMajorMatterReport.not
        mandatoryRectificationAndTransferPower := trigger
        shareholderRightsRestrictionPermitted :=
          trigger.and f.remediationAndTransferCompleted.not })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 23) "2"
          "公开募集基金的基金管理人的股东、实际控制人有前款行为或者股东不再符合法定条件的，国务院证券监督管理机构应当责令其限期改正，并可视情节责令其转让所持有或者控制的基金管理人的股权。",
        .relatedProvision, "第 23 条第 2 款确立限期改正与责令转让股权措施。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 23) "3"
          "在前款规定的股东、实际控制人按照要求改正违法行为、转让所持有或者控制的基金管理人的股权前，国务院证券监督管理机构可以限制有关股东行使股东权利。",
        .relatedProvision, "第 23 条第 3 款规定完成改正与转股前的股东权利限制权。"⟩])
    (externalFacts := ["重大事项报告记录、四类禁止行为查明事实、股东法定资格状态及整改转股完成状态。"])

theorem art23_shareholder_controls_iff (f : Art23Facts) :
    ((art23ShareholderAndControllerControls.expected f).prohibitedActOccurred = .established ↔
      f.falseOrWithdrawnCapital = .established ∨ f.unauthorizedIntervention = .established ∨
      f.demandsSelfServingFundUse = .established ∨ f.otherCsrcProhibitedAct = .established ∨
      f.timelyMajorMatterReport = .negated) ∧
    ((art23ShareholderAndControllerControls.expected f).prohibitedActOccurred = .negated ↔
      f.falseOrWithdrawnCapital = .negated ∧ f.unauthorizedIntervention = .negated ∧
      f.demandsSelfServingFundUse = .negated ∧ f.otherCsrcProhibitedAct = .negated ∧
      f.timelyMajorMatterReport = .established) ∧
    ((art23ShareholderAndControllerControls.expected f).mandatoryRectificationAndTransferPower = .established ↔
      f.falseOrWithdrawnCapital = .established ∨ f.unauthorizedIntervention = .established ∨
      f.demandsSelfServingFundUse = .established ∨ f.otherCsrcProhibitedAct = .established ∨
      f.shareholderLostStatutoryQualification = .established) ∧
    ((art23ShareholderAndControllerControls.expected f).mandatoryRectificationAndTransferPower = .negated ↔
      f.falseOrWithdrawnCapital = .negated ∧ f.unauthorizedIntervention = .negated ∧
      f.demandsSelfServingFundUse = .negated ∧ f.otherCsrcProhibitedAct = .negated ∧
      f.shareholderLostStatutoryQualification = .negated) ∧
    ((art23ShareholderAndControllerControls.expected f).shareholderRightsRestrictionPermitted = .established ↔
      (f.falseOrWithdrawnCapital = .established ∨ f.unauthorizedIntervention = .established ∨
        f.demandsSelfServingFundUse = .established ∨ f.otherCsrcProhibitedAct = .established ∨
        f.shareholderLostStatutoryQualification = .established) ∧
      f.remediationAndTransferCompleted = .negated) ∧
    ((art23ShareholderAndControllerControls.expected f).shareholderRightsRestrictionPermitted = .negated ↔
      (f.falseOrWithdrawnCapital = .negated ∧ f.unauthorizedIntervention = .negated ∧
        f.demandsSelfServingFundUse = .negated ∧ f.otherCsrcProhibitedAct = .negated ∧
        f.shareholderLostStatutoryQualification = .negated) ∨
      f.remediationAndTransferCompleted = .established) := by
  simp only [art23ShareholderAndControllerControls, LegalModel.literal, fsAny,
    fs_or_est, fs_or_neg, fs_and_est, fs_and_neg, fs_not_est, fs_not_neg]
  grind

/-! ## 第 24 条 · 违规两步监管措施与验收后 3 日内解除 -/

/-- 第 24 条两步监管与 3 自然日解除期限核验事实。 -/
@[legal_model] structure Art24Facts where
  violatesLawOrInternalControl : FactStatus
  overdueWithoutRectification : FactStatus
  severelyEndangersSoundOpsOrHolders : FactStatus
  rectificationReportSubmitted : FactStatus
  csrcInspectionPassed : FactStatus
  inspectionPassedDate : Ymd
  measuresLiftedDate : Ymd

/-- 第 24 条输出：须责令限期改正、可采取五项强制措施、验收后 3 自然日内解除措施合规。 -/
@[legal_model] structure Art24Outcome where
  rectificationOrderRequired : FactStatus
  fiveSupervisoryMeasuresPermitted : FactStatus
  timelyLiftWithin3DaysCompliant : FactStatus

@[legal_model] def art24SupervisoryMeasuresAndLift : LegalModel (Art24Facts → Art24Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 24) "1"
      "公开募集基金的基金管理人违法违规，或者其内部治理结构、稽核监控和风险控制管理不符合规定的，国务院证券监督管理机构应当责令其限期改正；逾期未改正，或者其行为严重危及该基金管理人的稳健运行、损害基金份额持有人合法权益的，国务院证券监督管理机构可以区别情形，对其采取下列措施：\n\n（一）限制业务活动，责令暂停部分或者全部业务；\n\n（二）限制分配红利，限制向董事、监事、高级管理人员支付报酬、提供福利；\n\n（三）限制转让固有财产或者在固有财产上设定其他权利；\n\n（四）责令更换董事、监事、高级管理人员或者限制其权利；\n\n（五）责令有关股东转让股权或者限制有关股东行使股东权利。")
    "违法违规或治理内控不合规须责令限期改正；须在此前提下且出现逾期未改或严重危及稳健运行/损害持有人权益时方可采取五项监管措施；整改报告经验收合格的，证监会应当自验收完毕之日起 3 自然日内解除措施。"
    "采用 `withinCalendarDays ... 3 false` 精确核算验收完毕起 3 自然日解除义务。"
    (fun f =>
      let passedAndReported := f.rectificationReportSubmitted.and f.csrcInspectionPassed
      let liftedIn3Days := fsOfOptionBool (withinCalendarDays f.inspectionPassedDate f.measuresLiftedDate 3 false)
      { rectificationOrderRequired := f.violatesLawOrInternalControl
        fiveSupervisoryMeasuresPermitted :=
          f.violatesLawOrInternalControl.and
            (f.overdueWithoutRectification.or f.severelyEndangersSoundOpsOrHolders)
        timelyLiftWithin3DaysCompliant := fsImplies passedAndReported liftedIn3Days })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 24) "2"
          "公开募集基金的基金管理人整改后，应当向国务院证券监督管理机构提交报告。国务院证券监督管理机构经验收，符合有关要求的，应当自验收完毕之日起三日内解除对其采取的有关措施。",
        .relatedProvision, "第 24 条第 2 款规定整改验收合格后 3 日内解除监管措施。"⟩])
    (externalFacts := ["违法违规或内控缺陷事实、逾期未改或严重危害状态、整改报告、验收完毕日期与解除措施日期。"])

theorem art24_supervisory_measures_iff (f : Art24Facts) :
    ((art24SupervisoryMeasuresAndLift.expected f).rectificationOrderRequired = .established ↔
      f.violatesLawOrInternalControl = .established) ∧
    ((art24SupervisoryMeasuresAndLift.expected f).rectificationOrderRequired = .negated ↔
      f.violatesLawOrInternalControl = .negated) ∧
    ((art24SupervisoryMeasuresAndLift.expected f).fiveSupervisoryMeasuresPermitted = .established ↔
      f.violatesLawOrInternalControl = .established ∧
      (f.overdueWithoutRectification = .established ∨ f.severelyEndangersSoundOpsOrHolders = .established)) ∧
    ((art24SupervisoryMeasuresAndLift.expected f).fiveSupervisoryMeasuresPermitted = .negated ↔
      f.violatesLawOrInternalControl = .negated ∨
      (f.overdueWithoutRectification = .negated ∧ f.severelyEndangersSoundOpsOrHolders = .negated)) ∧
    ((art24SupervisoryMeasuresAndLift.expected f).timelyLiftWithin3DaysCompliant = .established ↔
      (f.rectificationReportSubmitted = .negated ∨ f.csrcInspectionPassed = .negated) ∨
      withinCalendarDays f.inspectionPassedDate f.measuresLiftedDate 3 false = some true) ∧
    ((art24SupervisoryMeasuresAndLift.expected f).timelyLiftWithin3DaysCompliant = .negated ↔
      (f.rectificationReportSubmitted = .established ∧ f.csrcInspectionPassed = .established) ∧
      withinCalendarDays f.inspectionPassedDate f.measuresLiftedDate 3 false = some false) := by
  simp only [art24SupervisoryMeasuresAndLift, LegalModel.literal,
    fs_and_est, fs_and_neg, fs_or_est, fs_or_neg, fs_implies_est, fs_implies_neg,
    fsOfOptionBool_est, fsOfOptionBool_neg]
  grind

/-! ## 第 25–27 条 · 责令更换董监高、重度风险处置与个人边控/财产禁处分 -/

/-- 第 25 条：董监高未勤勉尽责致重大违法违规或重大风险。 -/
@[legal_model] structure Art25Facts where
  officerFailedDiligence : FactStatus
  causedMajorViolationOrRisk : FactStatus

@[legal_model] def art25OrderOfficerReplacement : LegalModel (Art25Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 25) "1"
      "公开募集基金的基金管理人的董事、监事、高级管理人员未能勤勉尽责，致使基金管理人存在重大违法违规行为或者重大风险的，国务院证券监督管理机构可以责令更换。")
    "仅当董监高未能勤勉尽责且因此致使基金管理人存在重大违法违规行为或重大风险时，证监会方可责令更换。"
    "须同时具备未勤勉尽责与因果致生重大违法/重大风险两要件。"
    (fun f => f.officerFailedDiligence.and f.causedMajorViolationOrRisk)
    (externalFacts := ["董监高勤勉尽责事实及与重大违法违规或重大风险的因果关系。"])

theorem art25_replacement_iff (f : Art25Facts) :
    (art25OrderOfficerReplacement.expected f = .established ↔
      f.officerFailedDiligence = .established ∧ f.causedMajorViolationOrRisk = .established) ∧
    (art25OrderOfficerReplacement.expected f = .negated ↔
      f.officerFailedDiligence = .negated ∨ f.causedMajorViolationOrRisk = .negated) := by
  simp [art25OrderOfficerReplacement, LegalModel.literal, fs_and_est, fs_and_neg]

/-- 第 26 条：重度监管措施触发事实。 -/
@[legal_model] structure Art26Facts where
  illegalOperationOrMajorRisk : FactStatus
  severelyHarmsMarketOrderOrHolders : FactStatus

@[legal_model] def art26SevereRegulatoryIntervention : LegalModel (Art26Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 26) "1"
      "公开募集基金的基金管理人违法经营或者出现重大风险，严重危害证券市场秩序、损害基金份额持有人利益的，国务院证券监督管理机构可以对该基金管理人采取责令停业整顿、指定其他机构托管、接管、取消基金管理资格或者撤销等监管措施。")
    "基金管理人违法经营或出现重大风险，且严重危害证券市场秩序、损害持有人利益的，证监会可采取停业整顿、指定托管、接管、取消资格或撤销等重度措施。"
    "具体选择何种重度措施属证监会依法裁量范围。"
    (fun f => f.illegalOperationOrMajorRisk.and f.severelyHarmsMarketOrderOrHolders)
    (externalFacts := ["违法经营或重大风险状态及对证券市场秩序与持有人利益的严重危害程度。"])

theorem art26_severe_intervention_iff (f : Art26Facts) :
    (art26SevereRegulatoryIntervention.expected f = .established ↔
      f.illegalOperationOrMajorRisk = .established ∧
      f.severelyHarmsMarketOrderOrHolders = .established) ∧
    (art26SevereRegulatoryIntervention.expected f = .negated ↔
      f.illegalOperationOrMajorRisk = .negated ∨
      f.severelyHarmsMarketOrderOrHolders = .negated) := by
  simp [art26SevereRegulatoryIntervention, LegalModel.literal, fs_and_est, fs_and_neg]

/-- 第 27 条：边控与申请司法禁止处分财产的适用前提。 -/
@[legal_model] structure Art27Facts where
  inCrisisPeriod : FactStatus
  isDirectlyResponsiblePerson : FactStatus
  csrcApproved : FactStatus

@[legal_model] def art27PersonalExitAndAssetFreeze : LegalModel (Art27Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 27) "1"
      "在公开募集基金的基金管理人被责令停业整顿、被依法指定托管、接管或者清算期间，或者出现重大风险时，经国务院证券监督管理机构批准，可以对该基金管理人直接负责的董事、监事、高级管理人员和其他直接责任人员采取下列措施：\n\n（一）通知出境管理机关依法阻止其出境；\n\n（二）申请司法机关禁止其转移、转让或者以其他方式处分财产，或者在财产上设定其他权利。")
    "仅在停业整顿、指定托管、接管、清算或重大风险期间，针对直接负责的董监高及其他直接责任人员，且经国务院证券监督管理机构批准，方可采取通知边控或申请司法禁止处分财产措施。"
    "不涵盖非直接责任人员，且必须经证监会批准。"
    (fun f => FactStatus.all [f.inCrisisPeriod, f.isDirectlyResponsiblePerson, f.csrcApproved])
    (externalFacts := ["是否处于法定风险处置期间、个人是否为直接责任人员及证监会批准文件。"])

theorem art27_exit_and_freeze_iff (f : Art27Facts) :
    (art27PersonalExitAndAssetFreeze.expected f = .established ↔
      f.inCrisisPeriod = .established ∧ f.isDirectlyResponsiblePerson = .established ∧
      f.csrcApproved = .established) ∧
    (art27PersonalExitAndAssetFreeze.expected f = .negated ↔
      f.inCrisisPeriod = .negated ∨ f.isDirectlyResponsiblePerson = .negated ∨
      f.csrcApproved = .negated) := by
  simp [art27PersonalExitAndAssetFreeze, LegalModel.literal, FactStatus.all, fs_and_est, fs_and_neg]

/-! ## 第 28–31 条 · 职责终止、6 个月选任与移交、离任审计与私募管理人授权 -/

/-- 第 28 条公募基金管理人职责终止四类事由。 -/
@[legal_model] structure Art28Facts where
  qualificationRevoked : FactStatus
  dismissedByHolderMeeting : FactStatus
  dissolvedRevokedOrBankrupt : FactStatus
  otherContractualCause : FactStatus

@[legal_model] def art28ManagerDutyTermination : LegalModel (Art28Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 28) "1"
      "有下列情形之一的，公开募集基金的基金管理人职责终止：\n\n（一）被依法取消基金管理资格；\n\n（二）被基金份额持有人大会解任；\n\n（三）依法解散、被依法撤销或者被依法宣告破产；\n\n（四）基金合同约定的其他情形。")
    "四类法定或合同约定事由具其一，公募基金管理人职责即告终止。"
    "职责终止后的 6 个月选任义务及合同终止后果分别衔接第 29 条与第 80 条第（三）项。"
    (fun f => fsAny
      [f.qualificationRevoked, f.dismissedByHolderMeeting,
       f.dissolvedRevokedOrBankrupt, f.otherContractualCause])
    (externalFacts := ["资格取消决定、持有人大会解任决议、解散/撤销/破产状态或合同约定终止事由。"])

theorem art28_termination_iff (f : Art28Facts) :
    (art28ManagerDutyTermination.expected f = .established ↔
      f.qualificationRevoked = .established ∨ f.dismissedByHolderMeeting = .established ∨
      f.dissolvedRevokedOrBankrupt = .established ∨ f.otherContractualCause = .established) ∧
    (art28ManagerDutyTermination.expected f = .negated ↔
      f.qualificationRevoked = .negated ∧ f.dismissedByHolderMeeting = .negated ∧
      f.dissolvedRevokedOrBankrupt = .negated ∧ f.otherContractualCause = .negated) := by
  simp [art28ManagerDutyTermination, LegalModel.literal, fsAny, fs_or_est, fs_or_neg]

/-- 第 29 条职责终止后 6 个月选任、临时管理人指定及资料移交核验事实。 -/
@[legal_model] structure Art29Facts where
  dutyTerminated : FactStatus
  terminationDate : Ymd
  newManagerSelectedDate : Ymd
  interimManagerAppointedBeforeNew : FactStatus
  recordsSafeguardedAndHandedOver : FactStatus
  successorReceivedTimely : FactStatus

@[legal_model] def art29ManagerSuccessionAndHandover : LegalModel (Art29Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 29) "1"
      "公开募集基金的基金管理人职责终止的，基金份额持有人大会应当在六个月内选任新基金管理人；新基金管理人产生前，由国务院证券监督管理机构指定临时基金管理人。")
    "职责终止时须于 6 自然月内由持有人大会选任新管理人（`withinCalendarMonths`）、产生前由证监会指定临时管理人，并妥善保管资料及时办理移交与接收。"
    "若 6 个月内未能承接，依第 80 条第（三）项导致基金合同终止。"
    (fun f =>
      let selectedIn6Months := fsOfOptionBool (withinCalendarMonths f.terminationDate f.newManagerSelectedDate 6)
      fsImplies f.dutyTerminated
        (FactStatus.all
          [selectedIn6Months, f.interimManagerAppointedBeforeNew,
           f.recordsSafeguardedAndHandedOver, f.successorReceivedTimely]))
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 29) "2"
          "公开募集基金的基金管理人职责终止的，应当妥善保管基金管理业务资料，及时办理基金管理业务的移交手续，新基金管理人或者临时基金管理人应当及时接收。",
        .relatedProvision, "第 29 条第 2 款确立业务资料保管与移交接收双向义务。"⟩])
    (externalFacts := ["职责终止日期、新管理人选任日期、临时管理人指定及业务资料移交接收记录。"])

theorem art29_succession_iff (f : Art29Facts) :
    (art29ManagerSuccessionAndHandover.expected f = .established ↔
      f.dutyTerminated = .negated ∨
      (withinCalendarMonths f.terminationDate f.newManagerSelectedDate 6 = some true ∧
       f.interimManagerAppointedBeforeNew = .established ∧
       f.recordsSafeguardedAndHandedOver = .established ∧
       f.successorReceivedTimely = .established)) ∧
    (art29ManagerSuccessionAndHandover.expected f = .negated ↔
      f.dutyTerminated = .established ∧
      (withinCalendarMonths f.terminationDate f.newManagerSelectedDate 6 = some false ∨
       f.interimManagerAppointedBeforeNew = .negated ∨
       f.recordsSafeguardedAndHandedOver = .negated ∨
       f.successorReceivedTimely = .negated)) := by
  simp only [art29ManagerSuccessionAndHandover, LegalModel.literal, FactStatus.all,
    fs_implies_est, fs_implies_neg, fs_and_est, fs_and_neg,
    fsOfOptionBool_est, fsOfOptionBool_neg]
  grind

/-- 第 30 条：职责终止后审计、公告与备案三要件。 -/
@[legal_model] structure Art30Facts where
  dutyTerminated : FactStatus
  accountingFirmAudited : FactStatus
  auditResultAnnounced : FactStatus
  auditResultFiledWithCsrc : FactStatus

@[legal_model] def art30TerminationAudit : LegalModel (Art30Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 30) "1"
      "公开募集基金的基金管理人职责终止的，应当按照规定聘请会计师事务所对基金财产进行审计，并将审计结果予以公告，同时报国务院证券监督管理机构备案。")
    "公募基金管理人职责终止时须完成会计师事务所审计、结果公告及报证监会备案三项义务。"
    "未发生职责终止时不触发本条义务。"
    (fun f =>
      fsImplies f.dutyTerminated
        (FactStatus.all [f.accountingFirmAudited, f.auditResultAnnounced, f.auditResultFiledWithCsrc]))
    (externalFacts := ["管理人职责是否终止、会所审计报告、公告记录与证监会备案回执。"])

theorem art30_termination_audit_iff (f : Art30Facts) :
    (art30TerminationAudit.expected f = .established ↔
      f.dutyTerminated = .negated ∨
      (f.accountingFirmAudited = .established ∧ f.auditResultAnnounced = .established ∧
        f.auditResultFiledWithCsrc = .established)) ∧
    (art30TerminationAudit.expected f = .negated ↔
      f.dutyTerminated = .established ∧
      (f.accountingFirmAudited = .negated ∨ f.auditResultAnnounced = .negated ∨
        f.auditResultFiledWithCsrc = .negated)) := by
  simp only [art30TerminationAudit, LegalModel.literal, FactStatus.all,
    fs_implies_est, fs_implies_neg, fs_and_est, fs_and_neg]
  grind

/-- 第 31 条：非公开募集基金管理人规范制定权与原则一致性核验事实。 -/
@[legal_model] structure Art31Facts where
  issuedByStateCouncilFinancialRegulator : FactStatus
  followsChapterTwoPrinciples : FactStatus

@[legal_model] def art31PrivateManagerRulemaking : LegalModel (Art31Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 31) "1"
      "对非公开募集基金的基金管理人进行规范的具体办法，由国务院金融监督管理机构依照本章的原则制定。")
    "规范非公开募集基金管理人的具体办法须由国务院金融监督管理机构依照第二章原则制定。"
    "私募登记与备案基本要求另见第十章第 89、94 条。"
    (fun f => f.issuedByStateCouncilFinancialRegulator.and f.followsChapterTwoPrinciples)
    (externalFacts := ["规范制定机关是否属国务院金融监督管理机构及办法内容是否遵循第二章原则。"])

theorem art31_private_rulemaking_iff (f : Art31Facts) :
    (art31PrivateManagerRulemaking.expected f = .established ↔
      f.issuedByStateCouncilFinancialRegulator = .established ∧
      f.followsChapterTwoPrinciples = .established) ∧
    (art31PrivateManagerRulemaking.expected f = .negated ↔
      f.issuedByStateCouncilFinancialRegulator = .negated ∨
      f.followsChapterTwoPrinciples = .negated) := by
  simp [art31PrivateManagerRulemaking, LegalModel.literal, fs_and_est, fs_and_neg]

end CnLaw.Semantics.CivilCommercial.SecuritiesInvestmentFundDisjoint.FundManagers
