import CnLaw.Semantics.CivilCommercial.SecuritiesFunds.Common

/-!
# 《中华人民共和国证券投资基金法》第四章与第五章 基金运作方式、组织与公开募集（第 44–57 条）

正式法名：《中华人民共和国证券投资基金法》（2012 年修订，2015 年 4 月 24 日修正并施行，
法律编号 `cn_03_018`，版别键 `2015-04-24`）。
官方公开文本：https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_f70635e95c74402c878c9f9a0a362c16.html

## 模块范围与阅读导航
本模块完整建模第四章（第 44–49 条）与第五章未覆盖条款（第 50–57 条），共 **14 条**
（第五章第 58–60 条已由既有 `SecuritiesFunds.PublicOffering` 覆盖，本模块严格排除、零重叠）：
- 第 44–45 条：合同约定运作方式义务及封闭式（固定份额不得赎回）、开放式（份额不固定可依约申赎）与其他运作方式界分；
- 第 46–49 条：持有人七项基本权利与信息查阅权公私募二分、持有人大会五项决定权、日常机构五项职权（含提请权与决定权之别）及不得直接参与或干涉投资管理禁令；
- 第 50–54 条：公募注册前置与向特定对象累计 **超过 200 人**（`200 < investorCount`）之法定界线、注册六项申请文件、公募基金合同十七项必备内容（含封闭式总额期限 vs 开放式最低募集份额总额分叉）、招募说明书九项必备内容及证监会 **6 自然月** 注册审查期限；
- 第 55–57 条：注册后方可发售及发售主体、发售 **3 自然日前** 公布文件（附 `.unverified` 双候选解释精确刻画 `d ≥ 3` 与 `d > 3` 在 `d = 3` 处的分歧域）及禁止第 77 条宣传推介、收到注册文件起 **6 自然月** 内募集（超期未发生实质变化备案 vs 发生实质变化重新注册）与不超核准募集期限。
-/

namespace CnLaw.Semantics.CivilCommercial.SecuritiesInvestmentFundDisjoint.OperationAndPublicOffering
open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.Interpretation CnLaw.LegalModel
open CnLaw.Semantics.CivilCommercial.SecuritiesInvestmentFundDisjoint

/-! ## 第 44–45 条 · 运作方式约定与封闭式/开放式/其他运作方式界分 -/

/-- 第 44 条：基金合同是否约定运作方式。 -/
@[legal_model] structure Art44Facts where
  contractSpecifiesOperationMode : FactStatus

@[legal_model] def art44ContractOperationMode : LegalModel (Art44Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 44) "1"
      "基金合同应当约定基金的运作方式。")
    "基金合同必须明确约定基金的运作方式。"
    "具体运作方式类型界分见第 45 条。"
    (fun f => f.contractSpecifiesOperationMode)
    (externalFacts := ["基金合同文本是否明确载明基金运作方式。"])

theorem art44_operation_mode_iff (f : Art44Facts) :
    (art44ContractOperationMode.expected f = .established ↔
      f.contractSpecifiesOperationMode = .established) ∧
    (art44ContractOperationMode.expected f = .negated ↔
      f.contractSpecifiesOperationMode = .negated) := by
  simp [art44ContractOperationMode, LegalModel.literal]

/-- 第 45 条封闭式、开放式与其他运作方式特征核验事实。 -/
@[legal_model] structure Art45Facts where
  totalUnitsFixedDuringContract : FactStatus
  redemptionPermittedDuringContract : FactStatus
  purchaseOrRedemptionPerContractTimePlace : FactStatus
  otherModeCompliesWithCsrcRules : FactStatus

/-- 第 45 条输出：是否符合封闭式定义、开放式定义及其他方式合规。 -/
@[legal_model] structure Art45Outcome where
  isClosedEndFund : FactStatus
  isOpenEndFund : FactStatus
  otherModeCompliant : FactStatus

@[legal_model] def art45FundOperationModes : LegalModel (Art45Facts → Art45Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 45) "1"
      "基金的运作方式可以采用封闭式、开放式或者其他方式。")
    "封闭式基金须合同期内基金份额总额固定不变且持有人不得申请赎回；开放式基金须基金份额总额不固定且可在合同约定时间和场所申购或赎回；其他运作方式按证监会另行规定执行。"
    "同一基金不能同时既满足封闭式又满足开放式（`totalUnitsFixedDuringContract` 互斥）。"
    (fun f =>
      { isClosedEndFund := f.totalUnitsFixedDuringContract.and f.redemptionPermittedDuringContract.not
        isOpenEndFund :=
          f.totalUnitsFixedDuringContract.not.and f.purchaseOrRedemptionPerContractTimePlace
        otherModeCompliant := f.otherModeCompliesWithCsrcRules })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 45) "2"
          "采用封闭式运作方式的基金（以下简称封闭式基金），是指基金份额总额在基金合同期限内固定不变，基金份额持有人不得申请赎回的基金；采用开放式运作方式的基金（以下简称开放式基金），是指基金份额总额不固定，基金份额可以在基金合同约定的时间和场所申购或者赎回的基金。",
        .relatedProvision, "第 45 条第 2 款界定封闭式与开放式基金核心特征。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 45) "3"
          "采用其他运作方式的基金的基金份额发售、交易、申购、赎回的办法，由国务院证券监督管理机构另行规定。",
        .relatedProvision, "第 45 条第 3 款授权证监会另行规定其他运作方式办法。"⟩])
    (externalFacts := ["合同期内份额总额是否固定、是否允许赎回、申赎时间场所约定及其他方式规章合规状态。"])

theorem art45_operation_modes_iff (f : Art45Facts) :
    ((art45FundOperationModes.expected f).isClosedEndFund = .established ↔
      f.totalUnitsFixedDuringContract = .established ∧
      f.redemptionPermittedDuringContract = .negated) ∧
    ((art45FundOperationModes.expected f).isClosedEndFund = .negated ↔
      f.totalUnitsFixedDuringContract = .negated ∨
      f.redemptionPermittedDuringContract = .established) ∧
    ((art45FundOperationModes.expected f).isOpenEndFund = .established ↔
      f.totalUnitsFixedDuringContract = .negated ∧
      f.purchaseOrRedemptionPerContractTimePlace = .established) ∧
    ((art45FundOperationModes.expected f).isOpenEndFund = .negated ↔
      f.totalUnitsFixedDuringContract = .established ∨
      f.purchaseOrRedemptionPerContractTimePlace = .negated) ∧
    ((art45FundOperationModes.expected f).otherModeCompliant = .established ↔
      f.otherModeCompliesWithCsrcRules = .established) ∧
    ((art45FundOperationModes.expected f).otherModeCompliant = .negated ↔
      f.otherModeCompliesWithCsrcRules = .negated) := by
  simp only [art45FundOperationModes, LegalModel.literal,
    fs_and_est, fs_and_neg, fs_not_est, fs_not_neg]
  grind

theorem art45_closed_and_open_mutually_exclusive (f : Art45Facts) :
    ¬ ((art45FundOperationModes.expected f).isClosedEndFund = .established ∧
       (art45FundOperationModes.expected f).isOpenEndFund = .established) := by
  intro ⟨hc, ho⟩
  have h1 := (art45_operation_modes_iff f).1.mp hc
  have h2 := (art45_operation_modes_iff f).2.2.1.mp ho
  rw [h1.1] at h2
  cases h2.1

/-! ## 第 46–49 条 · 持有人权利、信息查阅权二分、持有人大会与日常机构职权及禁干涉红线 -/

/-- 第 46 条持有人基本权利与信息查阅权公私募二分事实。 -/
@[legal_model] structure Art46Facts where
  isUnitHolder : FactStatus
  isPublicFund : FactStatus
  isNonPublicFund : FactStatus
  concernsOwnInterests : FactStatus

/-- 第 46 条输出：享有七项基本持有人权、公募公开信息查阅复制权、私募涉己财务账簿查阅权。 -/
@[legal_model] structure Art46Outcome where
  holdsSevenCoreRights : FactStatus
  canInspectAndCopyPublicInfo : FactStatus
  canInspectPrivateAccountingBooks : FactStatus

@[legal_model] def art46UnitHolderRights : LegalModel (Art46Facts → Art46Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 46) "1"
      "基金份额持有人享有下列权利：\n\n（一）分享基金财产收益；\n\n（二）参与分配清算后的剩余基金财产；\n\n（三）依法转让或者申请赎回其持有的基金份额；\n\n（四）按照规定要求召开基金份额持有人大会或者召集基金份额持有人大会；\n\n（五）对基金份额持有人大会审议事项行使表决权；\n\n（六）对基金管理人、基金托管人、基金服务机构损害其合法权益的行为依法提起诉讼；\n\n（七）基金合同约定的其他权利。")
    "基金份额持有人享有七项法定及合同权利；公募基金份额持有人有权查阅或复制公开披露信息资料，私募基金份额持有人仅就涉及自身利益的情况有权查阅基金财务会计账簿等财务资料。"
    "精确刻画公募公开信息查阅复制权与私募“涉及自身利益”限定财务账簿查阅权的要件差异。"
    (fun f =>
      { holdsSevenCoreRights := f.isUnitHolder
        canInspectAndCopyPublicInfo := f.isUnitHolder.and f.isPublicFund
        canInspectPrivateAccountingBooks :=
          FactStatus.all [f.isUnitHolder, f.isNonPublicFund, f.concernsOwnInterests] })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 46) "2"
          "公开募集基金的基金份额持有人有权查阅或者复制公开披露的基金信息资料；非公开募集基金的基金份额持有人对涉及自身利益的情况，有权查阅基金的财务会计账簿等财务资料。",
        .relatedProvision, "第 46 条第 2 款区分公募与私募持有人的信息查阅权边界。"⟩])
    (externalFacts := ["持有人身份、公私募类别及拟查阅财务资料是否涉及自身利益。"])

theorem art46_holder_rights_iff (f : Art46Facts) :
    ((art46UnitHolderRights.expected f).holdsSevenCoreRights = .established ↔
      f.isUnitHolder = .established) ∧
    ((art46UnitHolderRights.expected f).holdsSevenCoreRights = .negated ↔
      f.isUnitHolder = .negated) ∧
    ((art46UnitHolderRights.expected f).canInspectAndCopyPublicInfo = .established ↔
      f.isUnitHolder = .established ∧ f.isPublicFund = .established) ∧
    ((art46UnitHolderRights.expected f).canInspectAndCopyPublicInfo = .negated ↔
      f.isUnitHolder = .negated ∨ f.isPublicFund = .negated) ∧
    ((art46UnitHolderRights.expected f).canInspectPrivateAccountingBooks = .established ↔
      f.isUnitHolder = .established ∧ f.isNonPublicFund = .established ∧
      f.concernsOwnInterests = .established) ∧
    ((art46UnitHolderRights.expected f).canInspectPrivateAccountingBooks = .negated ↔
      f.isUnitHolder = .negated ∨ f.isNonPublicFund = .negated ∨
      f.concernsOwnInterests = .negated) := by
  simp only [art46UnitHolderRights, LegalModel.literal, FactStatus.all, fs_and_est, fs_and_neg]
  grind

/-- 第 47 条基金份额持有人大会五项法定职权核验事实。 -/
@[legal_model] structure Art47Facts where
  composedOfAllUnitHolders : FactStatus
  itemExpandOrExtend : FactStatus
  itemAmendMajorOrTerminateEarly : FactStatus
  itemReplaceManagerOrCustodian : FactStatus
  itemAdjustRemuneration : FactStatus
  itemOtherContractualPower : FactStatus

@[legal_model] def art47HolderMeetingPowers : LegalModel (Art47Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 47) "1"
      "基金份额持有人大会由全体基金份额持有人组成，行使下列职权：\n\n（一）决定基金扩募或者延长基金合同期限；\n\n（二）决定修改基金合同的重要内容或者提前终止基金合同；\n\n（三）决定更换基金管理人、基金托管人；\n\n（四）决定调整基金管理人、基金托管人的报酬标准；\n\n（五）基金合同约定的其他职权。")
    "由全体基金份额持有人组成的持有人大会在五项法定或合同职权范围内享有决定权。"
    "具体召集、出席门槛与一般/特别决议表决比例由第 83–86 条（仓库既有模块）核验。"
    (fun f =>
      f.composedOfAllUnitHolders.and
        (fsAny [f.itemExpandOrExtend, f.itemAmendMajorOrTerminateEarly,
          f.itemReplaceManagerOrCustodian, f.itemAdjustRemuneration,
          f.itemOtherContractualPower]))
    (externalFacts := ["大会组成合规性及审议事项是否落入五项法定/合同职权。"])

theorem art47_meeting_powers_iff (f : Art47Facts) :
    (art47HolderMeetingPowers.expected f = .established ↔
      f.composedOfAllUnitHolders = .established ∧
      (f.itemExpandOrExtend = .established ∨ f.itemAmendMajorOrTerminateEarly = .established ∨
       f.itemReplaceManagerOrCustodian = .established ∨ f.itemAdjustRemuneration = .established ∨
       f.itemOtherContractualPower = .established)) ∧
    (art47HolderMeetingPowers.expected f = .negated ↔
      f.composedOfAllUnitHolders = .negated ∨
      (f.itemExpandOrExtend = .negated ∧ f.itemAmendMajorOrTerminateEarly = .negated ∧
       f.itemReplaceManagerOrCustodian = .negated ∧ f.itemAdjustRemuneration = .negated ∧
       f.itemOtherContractualPower = .negated)) := by
  simp only [art47HolderMeetingPowers, LegalModel.literal, fsAny,
    fs_and_est, fs_and_neg, fs_or_est, fs_or_neg]
  grind

/-- 第 48 条持有人大会日常机构设立、产生方式与五项职权核验事实。 -/
@[legal_model] structure Art48Facts where
  contractProvidesStandingBody : FactStatus
  membersElectedByHolderMeeting : FactStatus
  rulesAgreedInContract : FactStatus
  powerConveneMeeting : FactStatus
  powerProposeReplaceFiduciary : FactStatus
  powerSuperviseOpsAndCustody : FactStatus
  powerProposeAdjustRemuneration : FactStatus
  powerOtherContractual : FactStatus

@[legal_model] def art48StandingBody : LegalModel (Art48Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 48) "1"
      "按照基金合同约定，基金份额持有人大会可以设立日常机构，行使下列职权：\n\n（一）召集基金份额持有人大会；\n\n（二）提请更换基金管理人、基金托管人；\n\n（三）监督基金管理人的投资运作、基金托管人的托管活动；\n\n（四）提请调整基金管理人、基金托管人的报酬标准；\n\n（五）基金合同约定的其他职权。")
    "日常机构须依基金合同约定设立、由持有人大会选举人员组成且议事规则由合同约定，仅在召集、提请更换、监督、提请调酬及合同约定五项职权内履职（对更换与调酬仅享“提请权”而非大会之决定权）。"
    "若未经合同约定或未经选举产生，不得以日常机构名义行权。"
    (fun f =>
      FactStatus.all
        [f.contractProvidesStandingBody, f.membersElectedByHolderMeeting, f.rulesAgreedInContract,
         fsAny [f.powerConveneMeeting, f.powerProposeReplaceFiduciary,
           f.powerSuperviseOpsAndCustody, f.powerProposeAdjustRemuneration,
           f.powerOtherContractual]])
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 48) "2"
          "前款规定的日常机构，由基金份额持有人大会选举产生的人员组成；其议事规则，由基金合同约定。",
        .relatedProvision, "第 48 条第 2 款明确日常机构选举产生与合同议事规则要求。"⟩])
    (externalFacts := ["基金合同是否约定日常机构与议事规则、成员选举记录及所行职权类别。"])

theorem art48_standing_body_iff (f : Art48Facts) :
    (art48StandingBody.expected f = .established ↔
      f.contractProvidesStandingBody = .established ∧
      f.membersElectedByHolderMeeting = .established ∧
      f.rulesAgreedInContract = .established ∧
      (f.powerConveneMeeting = .established ∨ f.powerProposeReplaceFiduciary = .established ∨
       f.powerSuperviseOpsAndCustody = .established ∨ f.powerProposeAdjustRemuneration = .established ∨
       f.powerOtherContractual = .established)) ∧
    (art48StandingBody.expected f = .negated ↔
      f.contractProvidesStandingBody = .negated ∨
      f.membersElectedByHolderMeeting = .negated ∨
      f.rulesAgreedInContract = .negated ∨
      (f.powerConveneMeeting = .negated ∧ f.powerProposeReplaceFiduciary = .negated ∧
       f.powerSuperviseOpsAndCustody = .negated ∧ f.powerProposeAdjustRemuneration = .negated ∧
       f.powerOtherContractual = .negated)) := by
  simp only [art48StandingBody, LegalModel.literal, FactStatus.all, fsAny,
    fs_and_est, fs_and_neg, fs_or_est, fs_or_neg]
  grind

/-- 第 49 条：持有人大会及其日常机构不得直接参与或者干涉基金投资管理活动。 -/
@[legal_model] structure Art49Facts where
  isMeetingOrStandingBody : FactStatus
  directlyParticipatesInInvestment : FactStatus
  interferesWithInvestmentManagement : FactStatus

@[legal_model] def art49NoInvestmentInterference : LegalModel (Art49Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 49) "1"
      "基金份额持有人大会及其日常机构不得直接参与或者干涉基金的投资管理活动。")
    "持有人大会及其日常机构直接参与或干涉基金投资管理活动时，触发第 49 条禁止（返回 `.established` 表示构成越权禁止行为）。"
    "依法监督投资运作（第 48 条第（三）项）与直接参与/干涉之实质界限须结合事实核定。"
    (fun f =>
      f.isMeetingOrStandingBody.and
        (f.directlyParticipatesInInvestment.or f.interferesWithInvestmentManagement))
    (externalFacts := ["行为主体是否属持有人大会或日常机构、是否直接参与或干涉投资管理。"])

theorem art49_no_interference_iff (f : Art49Facts) :
    (art49NoInvestmentInterference.expected f = .established ↔
      f.isMeetingOrStandingBody = .established ∧
      (f.directlyParticipatesInInvestment = .established ∨
        f.interferesWithInvestmentManagement = .established)) ∧
    (art49NoInvestmentInterference.expected f = .negated ↔
      f.isMeetingOrStandingBody = .negated ∨
      (f.directlyParticipatesInInvestment = .negated ∧
        f.interferesWithInvestmentManagement = .negated)) := by
  simp [art49NoInvestmentInterference, LegalModel.literal,
    fs_and_est, fs_and_neg, fs_or_est, fs_or_neg]

/-! ## 第 50–54 条 · 公募法定界定（累计超 200 人）、注册申请文件、合同与招募书及 6 个月审查 -/

/-- 第 50 条公开募集界定与注册及双受托强制要件核验事实。 -/
@[legal_model] structure Art50Facts where
  toUnspecifiedTargets : FactStatus
  cumulativeSpecificTargetCount : Nat
  otherStatutoryPublicOffering : FactStatus
  registeredWithCsrc : FactStatus
  managedByManager : FactStatus
  custodiedByCustodian : FactStatus

/-- 第 50 条输出：是否构成公开募集基金、公开募集是否合法合规（经注册且双受托）。 -/
@[legal_model] structure Art50Outcome where
  constitutesPublicOffering : FactStatus
  publicOfferingLawful : FactStatus

@[legal_model] def art50PublicOfferingDefinitionAndRegistration :
    LegalModel (Art50Facts → Art50Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 50) "1"
      "公开募集基金，应当经国务院证券监督管理机构注册。未经注册，不得公开或者变相公开募集基金。")
    "向不特定对象募集、向特定对象募集累计超过 200 人（严格大于 `200 < cumulativeSpecificTargetCount`，恰为 200 人不因人数单点构成公募）或具其他法定情形均属公开募集基金；公开募集必须经证监会注册并由管理人管理、托管人托管。"
    "未经注册擅自公开或变相公开募集之法律责任衔接第 127 条。"
    (fun f =>
      let over200 := FactStatus.ofBool (decide (200 < f.cumulativeSpecificTargetCount))
      let isPublic := fsAny [f.toUnspecifiedTargets, over200, f.otherStatutoryPublicOffering]
      { constitutesPublicOffering := isPublic
        publicOfferingLawful :=
          fsImplies isPublic (FactStatus.all [f.registeredWithCsrc, f.managedByManager, f.custodiedByCustodian]) })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 50) "2"
          "前款所称公开募集基金，包括向不特定对象募集资金、向特定对象募集资金累计超过二百人，以及法律、行政法规规定的其他情形。",
        .relatedProvision, "第 50 条第 2 款界定公开募集的三种法定情形及超过 200 人红线。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 50) "3"
          "公开募集基金应当由基金管理人管理，基金托管人托管。",
        .relatedProvision, "第 50 条第 3 款强制公募基金双受托结构。"⟩])
    (externalFacts := ["募集对象是否特定、累计特定对象人数、其他法定公募情形、证监会注册及管理/托管安排。"])

theorem art50_public_offering_iff (f : Art50Facts) :
    ((art50PublicOfferingDefinitionAndRegistration.expected f).constitutesPublicOffering = .established ↔
      f.toUnspecifiedTargets = .established ∨ 200 < f.cumulativeSpecificTargetCount ∨
      f.otherStatutoryPublicOffering = .established) ∧
    ((art50PublicOfferingDefinitionAndRegistration.expected f).constitutesPublicOffering = .negated ↔
      f.toUnspecifiedTargets = .negated ∧ f.cumulativeSpecificTargetCount ≤ 200 ∧
      f.otherStatutoryPublicOffering = .negated) ∧
    ((art50PublicOfferingDefinitionAndRegistration.expected f).publicOfferingLawful = .established ↔
      (f.toUnspecifiedTargets = .negated ∧ f.cumulativeSpecificTargetCount ≤ 200 ∧
       f.otherStatutoryPublicOffering = .negated) ∨
      (f.registeredWithCsrc = .established ∧ f.managedByManager = .established ∧
       f.custodiedByCustodian = .established)) ∧
    ((art50PublicOfferingDefinitionAndRegistration.expected f).publicOfferingLawful = .negated ↔
      (f.toUnspecifiedTargets = .established ∨ 200 < f.cumulativeSpecificTargetCount ∨
       f.otherStatutoryPublicOffering = .established) ∧
      (f.registeredWithCsrc = .negated ∨ f.managedByManager = .negated ∨
       f.custodiedByCustodian = .negated)) := by
  simp only [art50PublicOfferingDefinitionAndRegistration, LegalModel.literal, FactStatus.all, fsAny,
    fs_or_est, fs_or_neg, fs_and_est, fs_and_neg, fs_implies_est, fs_implies_neg,
    fs_ofBool_est, fs_ofBool_neg, decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt]
  grind

/-- 第 51 条注册公开募集基金六项法定提交文件。 -/
@[legal_model] structure Art51Facts where
  submittedByProposedManager : FactStatus
  hasApplicationReport : FactStatus
  hasDraftFundContract : FactStatus
  hasDraftCustodyAgreement : FactStatus
  hasDraftProspectus : FactStatus
  hasLawFirmLegalOpinion : FactStatus
  hasOtherCsrcFiles : FactStatus

@[legal_model] def art51RegistrationFiles : LegalModel (Art51Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 51) "1"
      "注册公开募集基金，由拟任基金管理人向国务院证券监督管理机构提交下列文件：\n\n（一）申请报告；\n\n（二）基金合同草案；\n\n（三）基金托管协议草案；\n\n（四）招募说明书草案；\n\n（五）律师事务所出具的法律意见书；\n\n（六）国务院证券监督管理机构规定提交的其他文件。")
    "由拟任基金管理人提交全部六项文件方可满足公募基金注册申请材料齐备要件。"
    "文件实质内容合规性另由第 52、53 条及证监会审查决定核验。"
    (fun f => FactStatus.all
      [f.submittedByProposedManager, f.hasApplicationReport, f.hasDraftFundContract,
       f.hasDraftCustodyAgreement, f.hasDraftProspectus, f.hasLawFirmLegalOpinion,
       f.hasOtherCsrcFiles])
    (externalFacts := ["提交主体是否为拟任管理人及六项法定申请文件齐备状态。"])

theorem art51_registration_files_iff (f : Art51Facts) :
    (art51RegistrationFiles.expected f = .established ↔
      f.submittedByProposedManager = .established ∧ f.hasApplicationReport = .established ∧
      f.hasDraftFundContract = .established ∧ f.hasDraftCustodyAgreement = .established ∧
      f.hasDraftProspectus = .established ∧ f.hasLawFirmLegalOpinion = .established ∧
      f.hasOtherCsrcFiles = .established) ∧
    (art51RegistrationFiles.expected f = .negated ↔
      f.submittedByProposedManager = .negated ∨ f.hasApplicationReport = .negated ∨
      f.hasDraftFundContract = .negated ∨ f.hasDraftCustodyAgreement = .negated ∨
      f.hasDraftProspectus = .negated ∨ f.hasLawFirmLegalOpinion = .negated ∨
      f.hasOtherCsrcFiles = .negated) := by
  simp [art51RegistrationFiles, LegalModel.literal, FactStatus.all, fs_and_est, fs_and_neg]

/-- 第 52 条公募基金合同必备条款核验事实（含第（四）项封闭式 vs 开放式专项条款分叉）。 -/
@[legal_model] structure Art52Facts where
  hasPurposeNamePartiesMode : FactStatus
  isClosedEndFund : FactStatus
  hasClosedEndTotalUnitsAndTerm : FactStatus
  hasOpenEndMinRaisingUnits : FactStatus
  hasOfferingRightsMeetingAndTradingTerms : FactStatus
  hasIncomeFeesInvestmentNavTerms : FactStatus
  hasFailureTerminationDisputeAndOtherTerms : FactStatus

@[legal_model] def art52PublicContractMandatoryTerms : LegalModel (Art52Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 52) "1"
      "公开募集基金的基金合同应当包括下列内容：\n\n（一）募集基金的目的和基金名称；\n\n（二）基金管理人、基金托管人的名称和住所；\n\n（三）基金的运作方式；\n\n（四）封闭式基金的基金份额总额和基金合同期限，或者开放式基金的最低募集份额总额；\n\n（五）确定基金份额发售日期、价格和费用的原则；\n\n（六）基金份额持有人、基金管理人和基金托管人的权利、义务；\n\n（七）基金份额持有人大会召集、议事及表决的程序和规则；\n\n（八）基金份额发售、交易、申购、赎回的程序、时间、地点、费用计算方式，以及给付赎回款项的时间和方式；\n\n（九）基金收益分配原则、执行方式；\n\n（十）基金管理人、基金托管人报酬的提取、支付方式与比例；\n\n（十一）与基金财产管理、运用有关的其他费用的提取、支付方式；\n\n（十二）基金财产的投资方向和投资限制；\n\n（十三）基金资产净值的计算方法和公告方式；\n\n（十四）基金募集未达到法定要求的处理方式；\n\n（十五）基金合同解除和终止的事由、程序以及基金财产清算方式；\n\n（十六）争议解决方式；\n\n（十七）当事人约定的其他事项。")
    "公募基金合同须完整载明十七项必备内容，其中第（四）项依封闭式或开放式运作方式分别要求载明份额总额与合同期限或最低募集份额总额。"
    "封闭式与开放式第（四）项通过 `fsIf` 精确分叉，未知运作方式时保留 `.undetermined`。"
    (fun f =>
      let item4 := fsIf f.isClosedEndFund f.hasClosedEndTotalUnitsAndTerm f.hasOpenEndMinRaisingUnits
      FactStatus.all
        [f.hasPurposeNamePartiesMode, item4, f.hasOfferingRightsMeetingAndTradingTerms,
         f.hasIncomeFeesInvestmentNavTerms, f.hasFailureTerminationDisputeAndOtherTerms])
    (externalFacts := ["基金合同十七项必备条款逐项核查结果及封闭式/开放式分类。"])

theorem art52_public_contract_iff (f : Art52Facts) :
    (art52PublicContractMandatoryTerms.expected f = .established ↔
      f.hasPurposeNamePartiesMode = .established ∧
      ((f.isClosedEndFund = .established ∧ f.hasClosedEndTotalUnitsAndTerm = .established) ∨
       (f.isClosedEndFund = .negated ∧ f.hasOpenEndMinRaisingUnits = .established)) ∧
      f.hasOfferingRightsMeetingAndTradingTerms = .established ∧
      f.hasIncomeFeesInvestmentNavTerms = .established ∧
      f.hasFailureTerminationDisputeAndOtherTerms = .established) ∧
    (art52PublicContractMandatoryTerms.expected f = .negated ↔
      f.hasPurposeNamePartiesMode = .negated ∨
      ((f.isClosedEndFund = .negated ∨ f.hasClosedEndTotalUnitsAndTerm = .negated) ∧
       (f.isClosedEndFund = .established ∨ f.hasOpenEndMinRaisingUnits = .negated)) ∨
      f.hasOfferingRightsMeetingAndTradingTerms = .negated ∨
      f.hasIncomeFeesInvestmentNavTerms = .negated ∨
      f.hasFailureTerminationDisputeAndOtherTerms = .negated) := by
  simp only [art52PublicContractMandatoryTerms, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_if_est, fs_if_neg]
  grind

/-- 第 53 条公募基金招募说明书九项必备内容核验事实。 -/
@[legal_model] structure Art53Facts where
  hasRegistrationDocAndDate : FactStatus
  hasManagerAndCustodianProfile : FactStatus
  hasContractAndCustodySummary : FactStatus
  hasOfferingTermsAndInstitutions : FactStatus
  hasLawAndAccountingFirms : FactStatus
  hasFeesRiskWarningAndOther : FactStatus

@[legal_model] def art53ProspectusMandatoryTerms : LegalModel (Art53Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 53) "1"
      "公开募集基金的基金招募说明书应当包括下列内容：\n\n（一）基金募集申请的准予注册文件名称和注册日期；\n\n（二）基金管理人、基金托管人的基本情况；\n\n（三）基金合同和基金托管协议的内容摘要；\n\n（四）基金份额的发售日期、价格、费用和期限；\n\n（五）基金份额的发售方式、发售机构及登记机构名称；\n\n（六）出具法律意见书的律师事务所和审计基金财产的会计师事务所的名称和住所；\n\n（七）基金管理人、基金托管人报酬及其他有关费用的提取、支付方式与比例；\n\n（八）风险警示内容；\n\n（九）国务院证券监督管理机构规定的其他内容。")
    "公募基金招募说明书须完整包含九项法定内容，尤其须载明注册文件及日期、律所会所名称住所及风险警示内容。"
    "真实、准确、完整及发售三日前公布义务另由第 56 条核验。"
    (fun f => FactStatus.all
      [f.hasRegistrationDocAndDate, f.hasManagerAndCustodianProfile,
       f.hasContractAndCustodySummary, f.hasOfferingTermsAndInstitutions,
       f.hasLawAndAccountingFirms, f.hasFeesRiskWarningAndOther])
    (externalFacts := ["招募说明书九项法定必备内容的文本核查结果。"])

theorem art53_prospectus_iff (f : Art53Facts) :
    (art53ProspectusMandatoryTerms.expected f = .established ↔
      f.hasRegistrationDocAndDate = .established ∧ f.hasManagerAndCustodianProfile = .established ∧
      f.hasContractAndCustodySummary = .established ∧ f.hasOfferingTermsAndInstitutions = .established ∧
      f.hasLawAndAccountingFirms = .established ∧ f.hasFeesRiskWarningAndOther = .established) ∧
    (art53ProspectusMandatoryTerms.expected f = .negated ↔
      f.hasRegistrationDocAndDate = .negated ∨ f.hasManagerAndCustodianProfile = .negated ∨
      f.hasContractAndCustodySummary = .negated ∨ f.hasOfferingTermsAndInstitutions = .negated ∨
      f.hasLawAndAccountingFirms = .negated ∨ f.hasFeesRiskWarningAndOther = .negated) := by
  simp [art53ProspectusMandatoryTerms, LegalModel.literal, FactStatus.all, fs_and_est, fs_and_neg]

/-- 第 54 条证监会自受理公募注册申请起 6 自然月审查决定、通知及不予注册说明理由事实。 -/
@[legal_model] structure Art54Facts where
  acceptedDate : Ymd
  decisionDate : Ymd
  applicantNotified : FactStatus
  registrationDenied : FactStatus
  denialReasonExplained : FactStatus

@[legal_model] def art54RegistrationReviewTimeline : LegalModel (Art54Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 54) "1"
      "国务院证券监督管理机构应当自受理公开募集基金的募集注册申请之日起六个月内依照法律、行政法规及国务院证券监督管理机构的规定进行审查，作出注册或者不予注册的决定，并通知申请人；不予注册的，应当说明理由。")
    "证监会须自受理之日起 6 个自然月内（`withinCalendarMonths` 精确核验）作出注册或不予注册决定并通知申请人，不予注册时须说明理由。"
    "非法日期或决定日早于受理日保持 `.undetermined`。"
    (fun f =>
      let timely := fsOfOptionBool (withinCalendarMonths f.acceptedDate f.decisionDate 6)
      FactStatus.all [timely, f.applicantNotified, fsImplies f.registrationDenied f.denialReasonExplained])
    (externalFacts := ["注册申请受理日期、审查决定日期、通知记录及不予注册理由说明。"])

theorem art54_review_timeline_iff (f : Art54Facts) :
    (art54RegistrationReviewTimeline.expected f = .established ↔
      withinCalendarMonths f.acceptedDate f.decisionDate 6 = some true ∧
      f.applicantNotified = .established ∧
      (f.registrationDenied = .negated ∨ f.denialReasonExplained = .established)) ∧
    (art54RegistrationReviewTimeline.expected f = .negated ↔
      withinCalendarMonths f.acceptedDate f.decisionDate 6 = some false ∨
      f.applicantNotified = .negated ∨
      (f.registrationDenied = .established ∧ f.denialReasonExplained = .negated)) := by
  simp only [art54RegistrationReviewTimeline, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_implies_est, fs_implies_neg,
    fsOfOptionBool_est, fsOfOptionBool_neg]
  grind

/-! ## 第 55–57 条 · 注册后发售、发售 3 日前公布（双候选解释）与 6 个月募集期 -/

/-- 第 55 条发售前置条件与适格发售主体核验事实。 -/
@[legal_model] structure Art55Facts where
  applicationRegistered : FactStatus
  soldByManager : FactStatus
  soldByEntrustedSalesInstitution : FactStatus

@[legal_model] def art55FundUnitOffering : LegalModel (Art55Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 55) "1"
      "基金募集申请经注册后，方可发售基金份额。")
    "基金募集申请须经注册后方可发售，且须由基金管理人或其委托的基金销售机构办理。"
    "未注册擅自发售衔接第 127 条，擅自从事公募销售服务衔接第 136 条。"
    (fun f =>
      f.applicationRegistered.and (f.soldByManager.or f.soldByEntrustedSalesInstitution))
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 55) "2"
          "基金份额的发售，由基金管理人或者其委托的基金销售机构办理。",
        .relatedProvision, "第 55 条第 2 款限定公募基金份额发售主体。"⟩])
    (externalFacts := ["募集申请注册状态及实际发售机构是否为管理人或其委托销售机构。"])

theorem art55_offering_iff (f : Art55Facts) :
    (art55FundUnitOffering.expected f = .established ↔
      f.applicationRegistered = .established ∧
      (f.soldByManager = .established ∨ f.soldByEntrustedSalesInstitution = .established)) ∧
    (art55FundUnitOffering.expected f = .negated ↔
      f.applicationRegistered = .negated ∨
      (f.soldByManager = .negated ∧ f.soldByEntrustedSalesInstitution = .negated)) := by
  simp [art55FundUnitOffering, LegalModel.literal,
    fs_and_est, fs_and_neg, fs_or_est, fs_or_neg]

/-- 第 56 条发售 3 日前公布文件、真实准确完整与宣传推介禁令核验事实。 -/
@[legal_model] structure Art56Facts where
  publishDate : Ymd
  saleStartDate : Ymd
  strictThreeDayAdvance : Bool
  docsTrueAccurateComplete : FactStatus
  promotionConformsToLaw : FactStatus
  promotionHasArt77ProhibitedAct : FactStatus

@[legal_model] def art56PreSaleDisclosureAndPromotion : LegalModel (Art56Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 56) "1"
      "基金管理人应当在基金份额发售的三日前公布招募说明书、基金合同及其他有关文件。")
    "管理人须在发售 3 日前公布招募说明书、合同等文件并保证真实准确完整，宣传推介须合法且不得实施第 77 条禁止行为；参数 `strictThreeDayAdvance` 显式保留“发售的三日前”含端点（`d ≥ 3`）与严格早于（`d > 3`）两口径，不静默择一。"
    "两口径在恰好提前 3 日时分歧，由下方双候选解释与全称分歧定理严格刻画。"
    (fun f =>
      let timely := fsOfOptionBool (meetsAdvanceNoticeDays f.publishDate f.saleStartDate 3 f.strictThreeDayAdvance)
      FactStatus.all
        [timely, f.docsTrueAccurateComplete, f.promotionConformsToLaw,
         f.promotionHasArt77ProhibitedAct.not])
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 56) "2"
          "前款规定的文件应当真实、准确、完整。",
        .relatedProvision, "第 56 条第 2 款要求发售前公布文件真实、准确、完整。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 56) "3"
          "对基金募集所进行的宣传推介活动，应当符合有关法律、行政法规的规定，不得有本法第七十七条所列行为。",
        .relatedProvision, "第 56 条第 3 款要求宣传推介合法且禁止第 77 条行为。"⟩])
    (externalFacts := ["文件公布日期、基金份额发售起始日期、文件真实准确完整性及宣传推介合规核查结果。"])

theorem art56_disclosure_promotion_iff (f : Art56Facts) :
    (art56PreSaleDisclosureAndPromotion.expected f = .established ↔
      meetsAdvanceNoticeDays f.publishDate f.saleStartDate 3 f.strictThreeDayAdvance = some true ∧
      f.docsTrueAccurateComplete = .established ∧
      f.promotionConformsToLaw = .established ∧
      f.promotionHasArt77ProhibitedAct = .negated) ∧
    (art56PreSaleDisclosureAndPromotion.expected f = .negated ↔
      meetsAdvanceNoticeDays f.publishDate f.saleStartDate 3 f.strictThreeDayAdvance = some false ∨
      f.docsTrueAccurateComplete = .negated ∨
      f.promotionConformsToLaw = .negated ∨
      f.promotionHasArt77ProhibitedAct = .established) := by
  simp only [art56PreSaleDisclosureAndPromotion, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_not_est, fs_not_neg,
    fsOfOptionBool_est, fsOfOptionBool_neg]
  grind

/-- 第 56 条第 1 款候选解释 A（`.unverified`）：含端点读法，公历日距 `d ≥ 3` 即满足“发售的三日前”。 -/
@[legal_model] def art56Advance3DaysInclusiveCandidate : LegalModel (Candidate (Ymd × Ymd)) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 56) "1"
      "基金管理人应当在基金份额发售的三日前公布招募说明书、基金合同及其他有关文件。")
    "候选解释 A（含端点）：发售日与公布日公历日距不少于 3 日（`d ≥ 3`）即满足“发售的三日前”。"
    "标为 `.unverified`，与严格早于读法并列留待法学专家结合公募信息披露实务口径裁断。"
    { id := "cn_03_018_art56_3days_inclusive"
      provisionId := "cn_03_018:2015-04-24:56:1"
      methods := [.literal]
      basis :=
        { kind := .statutoryText
          sourceTitle := "中华人民共和国证券投资基金法（2015修正）第五十六条第一款"
          effectiveDate := some 20150424
          scopeNote := "含端点日距口径 d ≥ 3（待法学复核）。" }
      status := .unverified
      applies := fun p => p.1.valid = true ∧ p.2.valid = true ∧ p.1.toOrdinal ≤ p.2.toOrdinal
      holds := fun p => meetsAdvanceNoticeDays p.1 p.2 3 false = some true }

/-- 第 56 条第 1 款候选解释 B（`.unverified`）：严格早于读法，公历日距 `d > 3`（满 3 个完整间隔日）方满足“发售的三日前”。 -/
@[legal_model] def art56Advance3DaysStrictCandidate : LegalModel (Candidate (Ymd × Ymd)) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 56) "1"
      "基金管理人应当在基金份额发售的三日前公布招募说明书、基金合同及其他有关文件。")
    "候选解释 B（严格早于）：发售日与公布日公历日距严格超过 3 日（`d > 3`，保证中间间隔满 3 个整日）方满足“发售的三日前”。"
    "标为 `.unverified`，与含端点读法并列留待法学专家复核。"
    { id := "cn_03_018_art56_3days_strict"
      provisionId := "cn_03_018:2015-04-24:56:1"
      methods := [.literal, .systematic]
      basis :=
        { kind := .statutoryText
          sourceTitle := "中华人民共和国证券投资基金法（2015修正）第五十六条第一款"
          effectiveDate := some 20150424
          scopeNote := "严格早于日距口径 d > 3（待法学复核）。" }
      status := .unverified
      applies := fun p => p.1.valid = true ∧ p.2.valid = true ∧ p.1.toOrdinal ≤ p.2.toOrdinal
      holds := fun p => meetsAdvanceNoticeDays p.1 p.2 3 true = some true }

theorem art56_advance_3days_candidates_disagree_iff (pubDate saleDate : Ymd)
    (hv1 : pubDate.valid = true) (hv2 : saleDate.valid = true)
    (hord : pubDate.toOrdinal ≤ saleDate.toOrdinal) :
    (art56Advance3DaysInclusiveCandidate.expected.holds (pubDate, saleDate) ∧
      ¬ art56Advance3DaysStrictCandidate.expected.holds (pubDate, saleDate)) ↔
      saleDate.toOrdinal - pubDate.toOrdinal = 3 := by
  simp only [art56Advance3DaysInclusiveCandidate, art56Advance3DaysStrictCandidate,
    LegalModel.literal, meetsAdvanceNoticeDays, calendarDaysBetween?,
    hv1, hv2, hord, decide_true, Bool.and_self, ↓reduceIte, Option.map_some,
    Option.some.injEq, decide_eq_true_eq, Bool.false_eq_true]
  omega

theorem art56_advance_3days_disagreement_witness :
    DisagreeOn
      (fun p => p.1.valid = true ∧ p.2.valid = true ∧ p.1.toOrdinal ≤ p.2.toOrdinal)
      art56Advance3DaysInclusiveCandidate.expected.holds
      art56Advance3DaysStrictCandidate.expected.holds := by
  refine ⟨({ year := 2025, month := 6, day := 1 }, { year := 2025, month := 6, day := 4 }), ?_, ?_⟩
  · decide
  · simp only [art56Advance3DaysInclusiveCandidate, art56Advance3DaysStrictCandidate,
      LegalModel.literal]
    decide

/-- 第 57 条 6 个月启动募集（超期分流备案/重新注册）与不超核准募集期限核验事实。 -/
@[legal_model] structure Art57Facts where
  registrationReceivedDate : Ymd
  raisingStartDate : Ymd
  substantiveChangeOccurred : FactStatus
  filedWithCsrc : FactStatus
  reregisteredWithCsrc : FactStatus
  raisingEndDate : Ymd
  approvedRaisingPeriodDays : Nat

/-- 第 57 条输出：启动募集合规（6 个月内直接启动，或超 6 个月无实质变化备案/有实质变化重新注册）及未超核准募集期限。 -/
@[legal_model] structure Art57Outcome where
  raisingLaunchCompliant : FactStatus
  withinApprovedRaisingPeriod : FactStatus
  overallCompliant : FactStatus

@[legal_model] def art57RaisingLaunchAndPeriod : LegalModel (Art57Facts → Art57Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 57) "1"
      "基金管理人应当自收到准予注册文件之日起六个月内进行基金募集。超过六个月开始募集，原注册的事项未发生实质性变化的，应当报国务院证券监督管理机构备案；发生实质性变化的，应当向国务院证券监督管理机构重新提交注册申请。")
    "自收到注册文件起 6 自然月内（`withinCalendarMonths`）可直接启动募集；超 6 自然月启动的，未发生实质性变化须报证监会备案，发生实质性变化须重新提交注册申请；基金募集自发售之日起不得超过核准募集期限。"
    "精确检验 6 自然月启动线、超期双分流义务与核准募集日数上限，非法日期保持 `.undetermined`。"
    (fun f =>
      let within6m := fsOfOptionBool (withinCalendarMonths f.registrationReceivedDate f.raisingStartDate 6)
      let overdueBranch := fsIf f.substantiveChangeOccurred f.reregisteredWithCsrc f.filedWithCsrc
      let launchOk := fsIf within6m .established overdueBranch
      let withinPeriod := fsOfOptionBool (withinCalendarDays f.raisingStartDate f.raisingEndDate f.approvedRaisingPeriodDays false)
      { raisingLaunchCompliant := launchOk
        withinApprovedRaisingPeriod := withinPeriod
        overallCompliant := launchOk.and withinPeriod })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 57) "2"
          "基金募集不得超过国务院证券监督管理机构准予注册的基金募集期限。基金募集期限自基金份额发售之日起计算。",
        .relatedProvision, "第 57 条第 2 款规定不得超过核准募集期限且自发售之日起算。"⟩])
    (externalFacts := ["收到注册文件日期、实际发售起始与结束日期、原注册事项是否发生实质变化、备案或重新注册记录及核准募集期限日数。"])

theorem art57_raising_period_iff (f : Art57Facts) :
    ((art57RaisingLaunchAndPeriod.expected f).raisingLaunchCompliant = .established ↔
      withinCalendarMonths f.registrationReceivedDate f.raisingStartDate 6 = some true ∨
      (withinCalendarMonths f.registrationReceivedDate f.raisingStartDate 6 = some false ∧
        ((f.substantiveChangeOccurred = .established ∧ f.reregisteredWithCsrc = .established) ∨
         (f.substantiveChangeOccurred = .negated ∧ f.filedWithCsrc = .established)))) ∧
    ((art57RaisingLaunchAndPeriod.expected f).raisingLaunchCompliant = .negated ↔
      withinCalendarMonths f.registrationReceivedDate f.raisingStartDate 6 = some false ∧
      (f.substantiveChangeOccurred = .negated ∨ f.reregisteredWithCsrc = .negated) ∧
      (f.substantiveChangeOccurred = .established ∨ f.filedWithCsrc = .negated)) ∧
    ((art57RaisingLaunchAndPeriod.expected f).withinApprovedRaisingPeriod = .established ↔
      withinCalendarDays f.raisingStartDate f.raisingEndDate f.approvedRaisingPeriodDays false = some true) ∧
    ((art57RaisingLaunchAndPeriod.expected f).withinApprovedRaisingPeriod = .negated ↔
      withinCalendarDays f.raisingStartDate f.raisingEndDate f.approvedRaisingPeriodDays false = some false) := by
  simp only [art57RaisingLaunchAndPeriod, LegalModel.literal,
    fs_if_est, fs_if_neg, fsOfOptionBool_est, fsOfOptionBool_neg]
  grind

theorem art57_overall_compliant_iff (f : Art57Facts) :
    ((art57RaisingLaunchAndPeriod.expected f).overallCompliant = .established ↔
      (art57RaisingLaunchAndPeriod.expected f).raisingLaunchCompliant = .established ∧
      (art57RaisingLaunchAndPeriod.expected f).withinApprovedRaisingPeriod = .established) ∧
    ((art57RaisingLaunchAndPeriod.expected f).overallCompliant = .negated ↔
      (art57RaisingLaunchAndPeriod.expected f).raisingLaunchCompliant = .negated ∨
      (art57RaisingLaunchAndPeriod.expected f).withinApprovedRaisingPeriod = .negated) := by
  simp only [art57RaisingLaunchAndPeriod, LegalModel.literal, fs_and_est, fs_and_neg]
  grind

end CnLaw.Semantics.CivilCommercial.SecuritiesInvestmentFundDisjoint.OperationAndPublicOffering
