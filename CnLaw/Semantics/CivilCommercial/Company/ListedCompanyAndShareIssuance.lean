import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国公司法》第134至145条、第147至156条：上市公司组织机构特别规定与股份发行

本模块对《中华人民共和国公司法》（2023年12月29日第十四届全国人民代表大会常务委员会第七次会议第二次修订，
2024年7月1日起施行，`cn_03_007`）第五章第五节（上市公司组织机构的特别规定，第134至141条）与第六章第一节
（股份发行，第142至145条、第147至156条；第146条已由既有模块 `ReductionRepurchase` 覆盖）共 22 条条款建立纯内核
三态语义模型与全称性质证明。

## 阅读导航与核心边界
1. **上市公司特别治理（第134至141条）**：上市公司界定、1年内超资产总额30%重大资产买卖或担保的三分之二特别表决
   （精确整数交叉相乘，30%临界点不触发严格大于）、独立董事与章程必备治理事项、审计委员会全体成员过半数前置审批、
   董事会秘书四项法定职责、关联董事书面报告/表决回避/代理禁止/过半数出席与通过/无关联董事不足3人提交股东会、
   股东与实际控制人信息披露及禁止违法代持、控股子公司禁持母公司股份及被动持股的表决权限制与及时处分。
2. **股份发行规则（第142至145条、第147至156条）**：面额股与无面额股择一及转换（无面额股至少1/2股款计入注册资本）、
   同类别同权同价、四类类别股及其公开发行限制与监事/审计委员会选举表决权平等例外、类别股章程必备事项、记名股票强制、
   面额股禁止折价发行、纸面股票载明事项与发起人标注、成立前禁止交付股票、新股发行股东会决议五项、授权资本制（3年精确
   公历期间、不超过已发行股份50%、非货币财产出资须回股东会）、授权发股董事会全体三分之二表决、公开发行注册与招股说明书、
   证券公司承销与银行代收股款及募足公告。
3. **共用口径**：全部三态判断保留 `.established` / `.negated` / `.undetermined`；全部金额与比例采用精确整数交叉相乘；
   第152条“三年内”使用 `CnLaw.TimePeriod.Ymd.addYearsClamped?` 精确公历计算。
-/

namespace CnLaw.Semantics.CivilCommercial.CompanyLawPart2.ListedCompanyAndShareIssuance

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.Interpretation CnLaw.TimePeriod

/-! ## 三值逻辑通用充要引理 -/

@[legal_auxiliary "三值逻辑合取否定充要条件，不涉及具体法律判断"]
private theorem fs_and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑析取成立充要条件，不涉及具体法律判断"]
private theorem fs_or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定成立与否定充要条件，不涉及具体法律判断"]
private theorem fs_not_iff (a : FactStatus) :
    (a.not = .established ↔ a = .negated) ∧ (a.not = .negated ↔ a = .established) := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑列表全合取否定充要条件，不涉及具体法律判断"]
private theorem fs_all_eq_negated_iff : ∀ (xs : List FactStatus),
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated
  | [] => by simp [FactStatus.all]
  | x :: xs => by
    simp only [FactStatus.all, fs_and_eq_negated_iff, List.mem_cons, exists_eq_or_imp,
      fs_all_eq_negated_iff]

@[legal_auxiliary "三值逻辑条件蕴含（若前件成立则须满足后件）的辅助组合子，不涉及具体法律判断"]
private def fsImplies (cond req : FactStatus) : FactStatus :=
  cond.not.or req

@[legal_auxiliary "三值逻辑条件蕴含成立与否定充要条件，不涉及具体法律判断"]
private theorem fsImplies_iff (cond req : FactStatus) :
    (fsImplies cond req = .established ↔ cond = .negated ∨ req = .established) ∧
    (fsImplies cond req = .negated ↔ cond = .established ∧ req = .negated) := by
  cases cond <;> cases req <;> decide

@[legal_auxiliary "布尔转三值逻辑的成立与否定充要条件，不涉及具体法律判断"]
private theorem fs_ofBool_iff (b : Bool) :
    (FactStatus.ofBool b = .established ↔ b = true) ∧
    (FactStatus.ofBool b = .negated ↔ b = false) := by
  cases b <;> decide

/-! ## 第134条：上市公司定义 -/

/-- 第134条上市公司法定要件输入。 -/
@[legal_model] structure Art134ListedCompanyFacts where
  isJointStockCompany : FactStatus
  sharesListedOnStockExchange : FactStatus
  deriving DecidableEq, Repr

/-- 第134条上市公司资格三态判定。 -/
@[legal_model] def art134IsListedCompany (f : Art134ListedCompanyFacts) : FactStatus :=
  f.isJointStockCompany.and f.sharesListedOnStockExchange

@[legal_model] def art134Model : LegalModel (Art134ListedCompanyFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 134, "1"⟩,
     "本法所称上市公司，是指其股票在证券交易所上市交易的股份有限公司。"⟩
    "上市公司须同时满足股份有限公司组织形式与股票在证券交易所上市交易两项要件。"
    "仅界定本法语境下的上市公司身份，不含全国股转系统挂牌的非上市公众公司。"
    art134IsListedCompany
    (externalFacts := ["公司类型是否为股份有限公司、股票是否在依法设立的证券交易所上市交易。"])

theorem art134_listed_company_iff (f : Art134ListedCompanyFacts) :
    (art134IsListedCompany f = .established ↔
      f.isJointStockCompany = .established ∧ f.sharesListedOnStockExchange = .established) ∧
    (art134IsListedCompany f = .negated ↔
      f.isJointStockCompany = .negated ∨ f.sharesListedOnStockExchange = .negated) := by
  unfold art134IsListedCompany
  exact ⟨FactStatus.and_eq_established_iff _ _, fs_and_eq_negated_iff _ _⟩

/-! ## 第135条：上市公司重大资产买卖或担保超过总资产30%的特别决议 -/

/-- 第135条上市公司1年内重大资产买卖或担保表决事实输入（金额单位：分）。 -/
@[legal_model] structure Art135MajorAssetOrGuaranteeFacts where
  isListedCompany : FactStatus
  isWithinOneYearMajorAssetOrGuarantee : FactStatus
  totalAssetsFen : Nat
  transactionAmountFen : Nat
  shareholderMeetingResolved : FactStatus
  presentVotingRights : Nat
  affirmativeVotingRights : Nat
  deriving DecidableEq, Repr

/-- 第135条是否触发股东会特别决议（超过总资产30%为严格大于 `30 * totalAssets < 100 * amount`，且总资产须大于0或有正向金额）。 -/
@[legal_model] def art135TriggersSpecialResolution (f : Art135MajorAssetOrGuaranteeFacts) :
    FactStatus :=
  FactStatus.all
    [f.isListedCompany,
     f.isWithinOneYearMajorAssetOrGuarantee,
     FactStatus.ofBool (decide (30 * f.totalAssetsFen < 100 * f.transactionAmountFen))]

/-- 第135条触发特别决议后表决程序是否合规（须出席表决权大于0、赞成票不超过出席票、且经出席股东所持表决权2/3以上通过）。 -/
@[legal_model] def art135ResolutionCompliant (f : Art135MajorAssetOrGuaranteeFacts) : FactStatus :=
  let triggered := art135TriggersSpecialResolution f
  let votePassed :=
    FactStatus.ofBool
      (decide (0 < f.presentVotingRights ∧
               f.affirmativeVotingRights ≤ f.presentVotingRights ∧
               2 * f.presentVotingRights ≤ 3 * f.affirmativeVotingRights))
  fsImplies triggered (f.shareholderMeetingResolved.and votePassed)

@[legal_model] def art135Model : LegalModel (Art135MajorAssetOrGuaranteeFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 135, "1"⟩,
     "上市公司在一年内购买、出售重大资产或者向他人提供担保的金额超过公司资产总额百分之三十的，应当由股东会作出决议，并经出席会议的股东所持表决权的三分之二以上通过。"⟩
    "上市公司一年内购买出售重大资产或对外担保金额严格超过总资产30%的，须由股东会决议并经出席会议表决权三分之二以上通过。"
    "金额恰等于总资产30%不触发本条严格大于门槛；未触及本条时不推出免于其他监管规则或章程审批。"
    art135ResolutionCompliant
    (assumptions := ["金额以整数分计量，30%超过判断与2/3以上表决权判断均采用精确整数交叉相乘。"])
    (externalFacts := ["一年内累计交易金额、经审计资产总额、股东会决议及出席表决权统计。"])

theorem art135_trigger_and_compliance_iff (f : Art135MajorAssetOrGuaranteeFacts) :
    (art135TriggersSpecialResolution f = .established ↔
      f.isListedCompany = .established ∧
      f.isWithinOneYearMajorAssetOrGuarantee = .established ∧
      30 * f.totalAssetsFen < 100 * f.transactionAmountFen) ∧
    (art135TriggersSpecialResolution f = .negated ↔
      f.isListedCompany = .negated ∨
      f.isWithinOneYearMajorAssetOrGuarantee = .negated ∨
      ¬ (30 * f.totalAssetsFen < 100 * f.transactionAmountFen)) ∧
    (art135ResolutionCompliant f = .established ↔
      art135TriggersSpecialResolution f = .negated ∨
      (f.shareholderMeetingResolved = .established ∧
       0 < f.presentVotingRights ∧
       f.affirmativeVotingRights ≤ f.presentVotingRights ∧
       2 * f.presentVotingRights ≤ 3 * f.affirmativeVotingRights)) ∧
    (art135ResolutionCompliant f = .negated ↔
      art135TriggersSpecialResolution f = .established ∧
      (f.shareholderMeetingResolved = .negated ∨
       ¬ (0 < f.presentVotingRights ∧
          f.affirmativeVotingRights ≤ f.presentVotingRights ∧
          2 * f.presentVotingRights ≤ 3 * f.affirmativeVotingRights))) := by
  have hTrig :
      (art135TriggersSpecialResolution f = .established ↔
        f.isListedCompany = .established ∧
        f.isWithinOneYearMajorAssetOrGuarantee = .established ∧
        30 * f.totalAssetsFen < 100 * f.transactionAmountFen) ∧
      (art135TriggersSpecialResolution f = .negated ↔
        f.isListedCompany = .negated ∨
        f.isWithinOneYearMajorAssetOrGuarantee = .negated ∨
        ¬ (30 * f.totalAssetsFen < 100 * f.transactionAmountFen)) := by
    unfold art135TriggersSpecialResolution
    constructor
    · simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq]
      by_cases h : 30 * f.totalAssetsFen < 100 * f.transactionAmountFen <;>
        simp [h, FactStatus.ofBool]
    · simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, exists_eq_left]
      by_cases h : 30 * f.totalAssetsFen < 100 * f.transactionAmountFen <;>
        simp [h, FactStatus.ofBool]
  refine ⟨hTrig.1, hTrig.2, ?_, ?_⟩
  · unfold art135ResolutionCompliant
    rw [(fsImplies_iff _ _).1, FactStatus.and_eq_established_iff]
    by_cases hv :
        0 < f.presentVotingRights ∧
        f.affirmativeVotingRights ≤ f.presentVotingRights ∧
        2 * f.presentVotingRights ≤ 3 * f.affirmativeVotingRights <;>
      simp [hv, FactStatus.ofBool]
  · unfold art135ResolutionCompliant
    rw [(fsImplies_iff _ _).2, fs_and_eq_negated_iff]
    by_cases hv :
        0 < f.presentVotingRights ∧
        f.affirmativeVotingRights ≤ f.presentVotingRights ∧
        2 * f.presentVotingRights ≤ 3 * f.affirmativeVotingRights <;>
      simp [hv, FactStatus.ofBool]

/-- 第135条精确临界边界定理：交易金额恰等于资产总额30%时不触发“超过百分之三十”，增加1分即触发。 -/
theorem art135_exact_thirty_percent_boundary (assets : Nat) :
    art135TriggersSpecialResolution
      ⟨.established, .established, 100 * assets, 30 * assets, .established, 100, 100⟩ = .negated ∧
    art135TriggersSpecialResolution
      ⟨.established, .established, 100 * assets, 30 * assets + 1, .established, 100, 100⟩ = .established := by
  have h1 : ¬ (30 * (100 * assets) < 100 * (30 * assets)) := by omega
  have h2 : 30 * (100 * assets) < 100 * (30 * assets + 1) := by omega
  unfold art135TriggersSpecialResolution
  simp [h1, h2, FactStatus.ofBool, FactStatus.all, FactStatus.and]

/-! ## 第136条：上市公司独立董事与公司章程必备治理事项 -/

/-- 第136条上市公司独立董事与章程必备治理事项事实输入。 -/
@[legal_model] structure Art136GovernanceCharterFacts where
  isListedCompany : FactStatus
  hasIndependentDirectors : FactStatus
  compliesWithCsrcRules : FactStatus
  includesArt95Items : FactStatus
  specifiesBoardCommitteeCompositionAndPowers : FactStatus
  specifiesDoRemunerationAndAppraisal : FactStatus
  deriving DecidableEq, Repr

/-- 第136条合规三态判定。 -/
@[legal_model] def art136GovernanceCompliant (f : Art136GovernanceCharterFacts) : FactStatus :=
  fsImplies f.isListedCompany
    (FactStatus.all
      [f.hasIndependentDirectors,
       f.compliesWithCsrcRules,
       f.includesArt95Items,
       f.specifiesBoardCommitteeCompositionAndPowers,
       f.specifiesDoRemunerationAndAppraisal])

@[legal_model] def art136Model : LegalModel (Art136GovernanceCharterFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 136, "1"⟩,
     "上市公司设独立董事，具体管理办法由国务院证券监督管理机构规定。"⟩
    "上市公司须设独立董事并遵守证监会具体管理办法，且章程除第95条事项外还须载明董事会专门委员会组成职权及董监高薪酬考核机制。"
    "本模型合并核验第136条第1款与第2款必备治理要件，不替代证监会对独立董事比例及任职独立性的具体审查。"
    art136GovernanceCompliant
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 136, "2"⟩,
        "上市公司的公司章程除载明本法第九十五条规定的事项外，还应当依照法律、行政法规的规定载明董事会专门委员会的组成、职权以及董事、监事、高级管理人员薪酬考核机制等事项。"⟩
        "第136条第2款规定上市公司章程附加必备载明事项。"])
    (externalFacts := ["上市公司独立董事设置情况、章程载明条款完整性及证监会配套规则符合情况。"])

theorem art136_governance_iff (f : Art136GovernanceCharterFacts) :
    (art136GovernanceCompliant f = .established ↔
      f.isListedCompany = .negated ∨
      (f.hasIndependentDirectors = .established ∧
       f.compliesWithCsrcRules = .established ∧
       f.includesArt95Items = .established ∧
       f.specifiesBoardCommitteeCompositionAndPowers = .established ∧
       f.specifiesDoRemunerationAndAppraisal = .established)) ∧
    (art136GovernanceCompliant f = .negated ↔
      f.isListedCompany = .established ∧
      (f.hasIndependentDirectors = .negated ∨
       f.compliesWithCsrcRules = .negated ∨
       f.includesArt95Items = .negated ∨
       f.specifiesBoardCommitteeCompositionAndPowers = .negated ∨
       f.specifiesDoRemunerationAndAppraisal = .negated)) := by
  unfold art136GovernanceCompliant
  constructor
  · rw [(fsImplies_iff _ _).1]
    simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
  · rw [(fsImplies_iff _ _).2]
    simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left]

/-! ## 第137条：上市公司审计委员会前置过半数审批 -/

/-- 第137条明列的须经审计委员会前置通过的四类事项。 -/
@[legal_model, legal_non_action] inductive Art137AuditMatter where
  | auditorEngagementOrDismissal
  | cfoAppointmentOrDismissal
  | financialReportDisclosure
  | csrcPrescribedOther
  deriving DecidableEq, Repr

@[legal_model] def art137Matters : LegalModel (List Art137AuditMatter) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 137, "1"⟩,
       "上市公司在董事会中设置审计委员会的，董事会对下列事项作出决议前应当经审计委员会全体成员过半数通过："⟩
      "第137条明确设置审计委员会的上市公司对四类核心财务审计事项实行审计委员会全体成员过半数前置审批。"
      "第4项属于国务院证券监督管理机构授权兜底项，具体范围须以证监会现行规范核定。"
      (supporting :=
        [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 137, "1.1"⟩,
          "（一）聘用、解聘承办公司审计业务的会计师事务所；"⟩ "第137条第1款第1项。",
         .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 137, "1.2"⟩,
          "（二）聘任、解聘财务负责人；"⟩ "第137条第1款第2项。",
         .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 137, "1.3"⟩,
          "（三）披露财务会计报告；"⟩ "第137条第1款第3项。",
         .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 137, "1.4"⟩,
          "（四）国务院证券监督管理机构规定的其他事项。"⟩ "第137条第1款第4项。"]))
    [("聘用、解聘承办公司审计业务的会计师事务所", .auditorEngagementOrDismissal),
     ("聘任、解聘财务负责人", .cfoAppointmentOrDismissal),
     ("披露财务会计报告", .financialReportDisclosure),
     ("国务院证券监督管理机构规定的其他事项", .csrcPrescribedOther)]

@[legal_model] def art137MattersMapping : LegalModel.EnumerationMapping art137Matters :=
  art137Matters.mapAtoms
    [("聘用、解聘承办公司审计业务的会计师事务所", .auditorEngagementOrDismissal),
     ("聘任、解聘财务负责人", .cfoAppointmentOrDismissal),
     ("披露财务会计报告", .financialReportDisclosure),
     ("国务院证券监督管理机构规定的其他事项", .csrcPrescribedOther)]

/-- 第137条审计委员会前置审批事实输入。 -/
@[legal_model] structure Art137AuditApprovalFacts where
  isListedCompany : FactStatus
  hasAuditCommittee : FactStatus
  matter : Art137AuditMatter
  approvedBeforeBoardResolution : FactStatus
  auditCommitteeTotalMembers : Nat
  auditCommitteeApproveCount : Nat
  deriving DecidableEq, Repr

/-- 第137条前置审批合规三态判定：设置审计委员会的上市公司在董事会决议前须经审计委员会全体成员过半数（`total < 2 * approve` 且 `approve ≤ total`）通过。 -/
@[legal_model] def art137PriorApprovalCompliant (f : Art137AuditApprovalFacts) : FactStatus :=
  let coveredMatter : FactStatus :=
    match f.matter with
    | .auditorEngagementOrDismissal | .cfoAppointmentOrDismissal
    | .financialReportDisclosure | .csrcPrescribedOther => .established
  let triggered := FactStatus.all [f.isListedCompany, f.hasAuditCommittee, coveredMatter]
  let majorityMet :=
    FactStatus.ofBool
      (decide (f.auditCommitteeApproveCount ≤ f.auditCommitteeTotalMembers ∧
               f.auditCommitteeTotalMembers < 2 * f.auditCommitteeApproveCount))
  fsImplies triggered (f.approvedBeforeBoardResolution.and majorityMet)

@[legal_model] def art137Model : LegalModel (Art137AuditApprovalFacts → FactStatus) :=
  art137Matters.withExpected art137PriorApprovalCompliant
    "董事会就第137条所列四类事项作出决议前，须经审计委员会全体成员过半数通过；恰好半数（如2/4）不满足严格过半数要求。"
    "未设置审计委员会的非上市或传统监事会架构上市公司不触发本条前置程序。"

theorem art137_prior_approval_iff (f : Art137AuditApprovalFacts) :
    (art137PriorApprovalCompliant f = .established ↔
      (f.isListedCompany = .negated ∨ f.hasAuditCommittee = .negated) ∨
      (f.approvedBeforeBoardResolution = .established ∧
       f.auditCommitteeApproveCount ≤ f.auditCommitteeTotalMembers ∧
       f.auditCommitteeTotalMembers < 2 * f.auditCommitteeApproveCount)) ∧
    (art137PriorApprovalCompliant f = .negated ↔
      f.isListedCompany = .established ∧
      f.hasAuditCommittee = .established ∧
      (f.approvedBeforeBoardResolution = .negated ∨
       ¬ (f.auditCommitteeApproveCount ≤ f.auditCommitteeTotalMembers ∧
          f.auditCommitteeTotalMembers < 2 * f.auditCommitteeApproveCount))) := by
  unfold art137PriorApprovalCompliant
  have hm :
      (match f.matter with
        | .auditorEngagementOrDismissal | .cfoAppointmentOrDismissal
        | .financialReportDisclosure | .csrcPrescribedOther => FactStatus.established) = .established := by
    cases f.matter <;> rfl
  rw [hm]
  have hTrig :
      (FactStatus.all [f.isListedCompany, f.hasAuditCommittee, .established] = .established ↔
        f.isListedCompany = .established ∧ f.hasAuditCommittee = .established) ∧
      (FactStatus.all [f.isListedCompany, f.hasAuditCommittee, .established] = .negated ↔
        f.isListedCompany = .negated ∨ f.hasAuditCommittee = .negated) := by
    constructor
    · simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, and_true]
    · simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, exists_eq_left, reduceCtorEq, or_false]
  constructor
  · rw [(fsImplies_iff _ _).1, hTrig.2, FactStatus.and_eq_established_iff, (fs_ofBool_iff _).1,
      decide_eq_true_eq]
  · rw [(fsImplies_iff _ _).2, hTrig.1, fs_and_eq_negated_iff, (fs_ofBool_iff _).2,
      decide_eq_false_iff_not, and_assoc]

/-! ## 第138条：上市公司董事会秘书 -/

/-- 第138条上市公司董事会秘书设立与履职事实输入。 -/
@[legal_model] structure Art138BoardSecretaryFacts where
  isListedCompany : FactStatus
  hasBoardSecretary : FactStatus
  preparesShareholderAndBoardMeetings : FactStatus
  keepsCorporateDocuments : FactStatus
  managesShareholderRecords : FactStatus
  handlesInfoDisclosure : FactStatus
  deriving DecidableEq, Repr

/-- 第138条董事会秘书设立与法定职责合规三态判定。 -/
@[legal_model] def art138BoardSecretaryCompliant (f : Art138BoardSecretaryFacts) : FactStatus :=
  fsImplies f.isListedCompany
    (FactStatus.all
      [f.hasBoardSecretary,
       f.preparesShareholderAndBoardMeetings,
       f.keepsCorporateDocuments,
       f.managesShareholderRecords,
       f.handlesInfoDisclosure])

@[legal_model] def art138Model : LegalModel (Art138BoardSecretaryFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 138, "1"⟩,
     "上市公司设董事会秘书，负责公司股东会和董事会会议的筹备、文件保管以及公司股东资料的管理，办理信息披露事务等事宜。"⟩
    "上市公司必须设立董事会秘书，承担会议筹备、文件保管、股东资料管理及信息披露事务四项核心法定职责。"
    "本条“等事宜”允许章程或交易所规则赋予其他职责，本模型仅锁定四项明列核心职责。"
    art138BoardSecretaryCompliant
    (externalFacts := ["董事会秘书任职状态与四项法定职责的制度分配及实际履职情况。"])

theorem art138_board_secretary_iff (f : Art138BoardSecretaryFacts) :
    (art138BoardSecretaryCompliant f = .established ↔
      f.isListedCompany = .negated ∨
      (f.hasBoardSecretary = .established ∧
       f.preparesShareholderAndBoardMeetings = .established ∧
       f.keepsCorporateDocuments = .established ∧
       f.managesShareholderRecords = .established ∧
       f.handlesInfoDisclosure = .established)) ∧
    (art138BoardSecretaryCompliant f = .negated ↔
      f.isListedCompany = .established ∧
      (f.hasBoardSecretary = .negated ∨
       f.preparesShareholderAndBoardMeetings = .negated ∨
       f.keepsCorporateDocuments = .negated ∨
       f.managesShareholderRecords = .negated ∨
       f.handlesInfoDisclosure = .negated)) := by
  unfold art138BoardSecretaryCompliant
  constructor
  · rw [(fsImplies_iff _ _).1]
    simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
  · rw [(fsImplies_iff _ _).2]
    simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left]

/-! ## 第139条：上市公司关联董事回避与无关联董事不足三人提交股东会 -/

/-- 第139条上市公司关联董事回避表决事实输入。 -/
@[legal_model] structure Art139ConflictedDirectorFacts where
  isListedCompany : FactStatus
  hasConflictedDirector : FactStatus
  conflictedReportedInWritingTimely : FactStatus
  conflictedAbstainedFromOwnVote : FactStatus
  conflictedAbstainedFromProxyVote : FactStatus
  totalNonConflictedDirectors : Nat
  attendingNonConflictedDirectors : Nat
  affirmativeNonConflictedVotes : Nat
  submittedToShareholderMeeting : FactStatus
  deriving DecidableEq, Repr

/-- 第139条是否触发必须提交上市公司股东会审议（出席无关联关系董事人数不足3人，即 `< 3`）。 -/
@[legal_model] def art139MustEscalateToShareholders (f : Art139ConflictedDirectorFacts) :
    FactStatus :=
  FactStatus.all
    [f.isListedCompany,
     f.hasConflictedDirector,
     FactStatus.ofBool (decide (f.attendingNonConflictedDirectors < 3))]

/-- 第139条完整程序合规三态判定：
1. 关联董事及时书面报告、不行使自身表决权、不代理其他董事行使表决权；
2. 若出席无关联董事 `< 3` 人，则须提交股东会审议（董事会不得自行决议）；
3. 若出席无关联董事 `≥ 3` 人，则须过半数无关联董事出席（`total < 2 * attending` 且 `attending ≤ total`）
   且经全体无关联董事过半数通过（`total < 2 * affirmative` 且 `affirmative ≤ attending`）。 -/
@[legal_model] def art139ProcedureCompliant (f : Art139ConflictedDirectorFacts) : FactStatus :=
  let recusalDuties :=
    FactStatus.all
      [f.conflictedReportedInWritingTimely,
       f.conflictedAbstainedFromOwnVote,
       f.conflictedAbstainedFromProxyVote]
  let boardDecisionValid :=
    FactStatus.ofBool
      (decide (f.attendingNonConflictedDirectors ≤ f.totalNonConflictedDirectors ∧
               f.totalNonConflictedDirectors < 2 * f.attendingNonConflictedDirectors ∧
               f.affirmativeNonConflictedVotes ≤ f.attendingNonConflictedDirectors ∧
               f.totalNonConflictedDirectors < 2 * f.affirmativeNonConflictedVotes))
  let resolutionStep :=
    if f.attendingNonConflictedDirectors < 3 then
      f.submittedToShareholderMeeting
    else
      boardDecisionValid
  fsImplies (f.isListedCompany.and f.hasConflictedDirector) (recusalDuties.and resolutionStep)

@[legal_model] def art139Model : LegalModel (Art139ConflictedDirectorFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 139, "1"⟩,
     "上市公司董事与董事会会议决议事项所涉及的企业或者个人有关联关系的，该董事应当及时向董事会书面报告。有关联关系的董事不得对该项决议行使表决权，也不得代理其他董事行使表决权。该董事会会议由过半数的无关联关系董事出席即可举行，董事会会议所作决议须经无关联关系董事过半数通过。出席董事会会议的无关联关系董事人数不足三人的，应当将该事项提交上市公司股东会审议。"⟩
    "上市公司关联董事须及时书面报告且既不得自投票也不得代理投票；出席无关联董事不足3人时强制提交股东会，达3人以上时须无关联董事过半数出席并经无关联董事过半数通过。"
    "本条明文禁止关联董事代理其他董事行使表决权并明确“过半数的无关联关系董事出席即可举行”，可与第185条一般公司回避条款形成结构对照。"
    art139ProcedureCompliant
    (assumptions := ["“经无关联关系董事过半数通过”按全部无关联关系董事总人数过半数（total < 2 * yes）且赞成票不超过出席无关联董事数建模。"])
    (externalFacts := ["是否存在关联关系、书面报告时间、表决及代理记录、无关联董事总数/出席数/赞成票数与提交股东会情况。"])

@[legal_model] def art139EscalationModel :
    LegalModel (Art139ConflictedDirectorFacts → FactStatus) :=
  art139Model.withExpected art139MustEscalateToShareholders
    "上市公司董事会出席无关联关系董事人数不足三人时，强制触发提交股东会审议要件。"
    "单独暴露第139条末句“不足三人提交股东会”触发判定供全称边界证明复用。"

theorem art139_escalation_and_compliance_iff (f : Art139ConflictedDirectorFacts) :
    (art139MustEscalateToShareholders f = .established ↔
      f.isListedCompany = .established ∧
      f.hasConflictedDirector = .established ∧
      f.attendingNonConflictedDirectors < 3) ∧
    (art139MustEscalateToShareholders f = .negated ↔
      f.isListedCompany = .negated ∨
      f.hasConflictedDirector = .negated ∨
      ¬ (f.attendingNonConflictedDirectors < 3)) ∧
    (art139ProcedureCompliant f = .established ↔
      (f.isListedCompany = .negated ∨ f.hasConflictedDirector = .negated) ∨
      (f.conflictedReportedInWritingTimely = .established ∧
       f.conflictedAbstainedFromOwnVote = .established ∧
       f.conflictedAbstainedFromProxyVote = .established ∧
       (if f.attendingNonConflictedDirectors < 3 then
          f.submittedToShareholderMeeting = .established
        else
          f.attendingNonConflictedDirectors ≤ f.totalNonConflictedDirectors ∧
          f.totalNonConflictedDirectors < 2 * f.attendingNonConflictedDirectors ∧
          f.affirmativeNonConflictedVotes ≤ f.attendingNonConflictedDirectors ∧
          f.totalNonConflictedDirectors < 2 * f.affirmativeNonConflictedVotes))) ∧
    (art139ProcedureCompliant f = .negated ↔
      f.isListedCompany = .established ∧
      f.hasConflictedDirector = .established ∧
      (f.conflictedReportedInWritingTimely = .negated ∨
       f.conflictedAbstainedFromOwnVote = .negated ∨
       f.conflictedAbstainedFromProxyVote = .negated ∨
       (if f.attendingNonConflictedDirectors < 3 then
          f.submittedToShareholderMeeting = .negated
        else
          ¬ (f.attendingNonConflictedDirectors ≤ f.totalNonConflictedDirectors ∧
             f.totalNonConflictedDirectors < 2 * f.attendingNonConflictedDirectors ∧
             f.affirmativeNonConflictedVotes ≤ f.attendingNonConflictedDirectors ∧
             f.totalNonConflictedDirectors < 2 * f.affirmativeNonConflictedVotes)))) := by
  have hEsc :
      (art139MustEscalateToShareholders f = .established ↔
        f.isListedCompany = .established ∧
        f.hasConflictedDirector = .established ∧
        f.attendingNonConflictedDirectors < 3) ∧
      (art139MustEscalateToShareholders f = .negated ↔
        f.isListedCompany = .negated ∨
        f.hasConflictedDirector = .negated ∨
        ¬ (f.attendingNonConflictedDirectors < 3)) := by
    unfold art139MustEscalateToShareholders
    constructor
    · simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq]
      by_cases h : f.attendingNonConflictedDirectors < 3 <;> simp [h, FactStatus.ofBool]
    · simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, exists_eq_left]
      by_cases h : f.attendingNonConflictedDirectors < 3 <;> simp [h, FactStatus.ofBool]
  refine ⟨hEsc.1, hEsc.2, ?_, ?_⟩
  · unfold art139ProcedureCompliant
    rw [(fsImplies_iff _ _).1, fs_and_eq_negated_iff, FactStatus.and_eq_established_iff]
    simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, and_assoc]
    by_cases hlt : f.attendingNonConflictedDirectors < 3
    · simp [hlt]
    · by_cases hbv :
          f.attendingNonConflictedDirectors ≤ f.totalNonConflictedDirectors ∧
          f.totalNonConflictedDirectors < 2 * f.attendingNonConflictedDirectors ∧
          f.affirmativeNonConflictedVotes ≤ f.attendingNonConflictedDirectors ∧
          f.totalNonConflictedDirectors < 2 * f.affirmativeNonConflictedVotes <;>
        simp [hlt, hbv, FactStatus.ofBool]
  · unfold art139ProcedureCompliant
    rw [(fsImplies_iff _ _).2, FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]
    simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, or_assoc, and_assoc]
    by_cases hlt : f.attendingNonConflictedDirectors < 3
    · simp [hlt]
    · by_cases hbv :
          f.attendingNonConflictedDirectors ≤ f.totalNonConflictedDirectors ∧
          f.totalNonConflictedDirectors < 2 * f.attendingNonConflictedDirectors ∧
          f.affirmativeNonConflictedVotes ≤ f.attendingNonConflictedDirectors ∧
          f.totalNonConflictedDirectors < 2 * f.affirmativeNonConflictedVotes <;>
        simp [hlt, hbv, FactStatus.ofBool]

/-- 第139条“不足三人”硬断崖反例：即使全部2名无关联董事均出席并全票赞成（100%），仍必须提交股东会审议，董事会决议不合规。 -/
theorem art139_two_unconflicted_directors_must_escalate :
    let f : Art139ConflictedDirectorFacts :=
      ⟨.established, .established, .established, .established, .established, 2, 2, 2, .negated⟩
    art139MustEscalateToShareholders f = .established ∧
    art139ProcedureCompliant f = .negated := by
  decide

/-! ## 第140条：上市公司股东与实际控制人信息披露及禁止违法代持 -/

/-- 第140条上市公司信息披露与禁止代持事实输入。 -/
@[legal_model] structure Art140DisclosureAndNomineeFacts where
  isListedCompany : FactStatus
  disclosedShareholdersAndController : FactStatus
  infoTrueAccurateComplete : FactStatus
  hasUnlawfulNomineeHolding : FactStatus
  deriving DecidableEq, Repr

/-- 第140条合规三态判定。 -/
@[legal_model] def art140Compliant (f : Art140DisclosureAndNomineeFacts) : FactStatus :=
  fsImplies f.isListedCompany
    (FactStatus.all
      [f.disclosedShareholdersAndController,
       f.infoTrueAccurateComplete,
       f.hasUnlawfulNomineeHolding.not])

@[legal_model] def art140Model : LegalModel (Art140DisclosureAndNomineeFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 140, "1"⟩,
     "上市公司应当依法披露股东、实际控制人的信息，相关信息应当真实、准确、完整。"⟩
    "上市公司须真实、准确、完整披露股东与实际控制人信息，且禁止违反法律、行政法规的规定代持上市公司股票。"
    "第2款限定于“违反法律、行政法规的规定”的代持；合同效力认定仍须结合《民法典》及证券监管司法实践。"
    art140Compliant
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 140, "2"⟩,
        "禁止违反法律、行政法规的规定代持上市公司股票。"⟩
        "第140条第2款明文禁止违法代持上市公司股票。"])
    (externalFacts := ["信息披露是否依法完成且真实准确完整、是否存在违反法律行政法规的股票代持安排。"])

theorem art140_disclosure_and_nominee_iff (f : Art140DisclosureAndNomineeFacts) :
    (art140Compliant f = .established ↔
      f.isListedCompany = .negated ∨
      (f.disclosedShareholdersAndController = .established ∧
       f.infoTrueAccurateComplete = .established ∧
       f.hasUnlawfulNomineeHolding = .negated)) ∧
    (art140Compliant f = .negated ↔
      f.isListedCompany = .established ∧
      (f.disclosedShareholdersAndController = .negated ∨
       f.infoTrueAccurateComplete = .negated ∨
       f.hasUnlawfulNomineeHolding = .established)) := by
  unfold art140Compliant
  constructor
  · rw [(fsImplies_iff _ _).1]
    simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, (fs_not_iff _).1]
  · rw [(fsImplies_iff _ _).2]
    simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, (fs_not_iff _).2]

/-! ## 第141条：上市公司控股子公司交叉持股禁止与被动持股处置 -/

/-- 第141条上市公司控股子公司取得或持有母公司股份事实输入。 -/
@[legal_model] structure Art141SubsidiaryCrossHoldingFacts where
  isControlledSubsidiaryOfListed : FactStatus
  holdsParentShares : FactStatus
  acquiredByPassiveCause : FactStatus
  refrainedFromVoting : FactStatus
  disposedTimely : FactStatus
  deriving DecidableEq, Repr

/-- 第141条合规三态判定：控股子公司原则上不得取得母公司股份；若因合并、质权行使等被动原因持有，则须同时不行使表决权并及时处分。 -/
@[legal_model] def art141Compliant (f : Art141SubsidiaryCrossHoldingFacts) : FactStatus :=
  fsImplies (f.isControlledSubsidiaryOfListed.and f.holdsParentShares)
    (FactStatus.all [f.acquiredByPassiveCause, f.refrainedFromVoting, f.disposedTimely])

@[legal_model] def art141Model : LegalModel (Art141SubsidiaryCrossHoldingFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 141, "1"⟩,
     "上市公司控股子公司不得取得该上市公司的股份。"⟩
    "上市公司控股子公司禁止主动取得母公司股份；因合并、质权行使等原因被动持有的，须同步遵守不得行使表决权与及时处分两项义务。"
    "未对“及时处分”设定具体天数上限，具体处置期限留交证券监管规则及外部事实认定。"
    art141Compliant
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 141, "2"⟩,
        "上市公司控股子公司因公司合并、质权行使等原因持有上市公司股份的，不得行使所持股份对应的表决权，并应当及时处分相关上市公司股份。"⟩
        "第141条第2款规定被动持股的表决权冻结与及时处分义务。"])
    (externalFacts := ["是否属控股子公司、持股成因是否为被动法定事由、表决权行使与处分及时性。"])

theorem art141_cross_holding_iff (f : Art141SubsidiaryCrossHoldingFacts) :
    (art141Compliant f = .established ↔
      (f.isControlledSubsidiaryOfListed = .negated ∨ f.holdsParentShares = .negated) ∨
      (f.acquiredByPassiveCause = .established ∧
       f.refrainedFromVoting = .established ∧
       f.disposedTimely = .established)) ∧
    (art141Compliant f = .negated ↔
      f.isControlledSubsidiaryOfListed = .established ∧
      f.holdsParentShares = .established ∧
      (f.acquiredByPassiveCause = .negated ∨
       f.refrainedFromVoting = .negated ∨
       f.disposedTimely = .negated)) := by
  unfold art141Compliant
  constructor
  · rw [(fsImplies_iff _ _).1, fs_and_eq_negated_iff]
    simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
  · rw [(fsImplies_iff _ _).2, FactStatus.and_eq_established_iff]
    simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, and_assoc]

/-! ## 第142条：面额股与无面额股择一、全部转换及无面额股股款二分之一计入注册资本 -/

/-- 第142条股份面额与注册资本计入事实输入（金额单位：分）。 -/
@[legal_model] structure Art142ShareCapitalFacts where
  usesParValueShares : FactStatus
  exclusiveSingleRegimePerCharter : FactStatus
  allParValuesEqual : FactStatus
  conversionIsAllOrNone : FactStatus
  issuanceProceedsFen : Nat
  creditedToRegisteredCapitalFen : Nat
  deriving DecidableEq, Repr

/-- 第142条合规三态判定：择一采用面额股或无面额股、若转换须全部转换；面额股须每股金额相等，无面额股（`usesParValueShares = .negated`）须将发行所得股款的1/2以上计入注册资本（`proceeds ≤ 2 * credited` 且 `credited ≤ proceeds`）。 -/
@[legal_model] def art142Compliant (f : Art142ShareCapitalFacts) : FactStatus :=
  let parRule := fsImplies f.usesParValueShares f.allParValuesEqual
  let noParRule :=
    fsImplies f.usesParValueShares.not
      (FactStatus.ofBool
        (decide (f.creditedToRegisteredCapitalFen ≤ f.issuanceProceedsFen ∧
                 f.issuanceProceedsFen ≤ 2 * f.creditedToRegisteredCapitalFen)))
  FactStatus.all [f.exclusiveSingleRegimePerCharter, f.conversionIsAllOrNone, parRule, noParRule]

@[legal_model] def art142Model : LegalModel (Art142ShareCapitalFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 142, "1"⟩,
     "公司的资本划分为股份。公司的全部股份，根据公司章程的规定择一采用面额股或者无面额股。采用面额股的，每一股的金额相等。"⟩
    "公司全部股份须依章程择一面额股或无面额股并实行全部转换；面额股每股金额须相等，无面额股至少二分之一股款须计入注册资本。"
    "无面额股未计入注册资本的余款归入第213条资本公积金；是否采用面额股未查明时保持三态未决。"
    art142Compliant
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 142, "2"⟩,
        "公司可以根据公司章程的规定将已发行的面额股全部转换为无面额股或者将无面额股全部转换为面额股。"⟩ "第142条第2款。",
       .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 142, "3"⟩,
        "采用无面额股的，应当将发行股份所得股款的二分之一以上计入注册资本。"⟩ "第142条第3款。"])
    (externalFacts := ["公司章程所选股份面额制度、转换完整性、每股金额及无面额股股款计入注册资本数额。"])

theorem art142_share_par_regime_iff (f : Art142ShareCapitalFacts) :
    (art142Compliant f = .established ↔
      f.exclusiveSingleRegimePerCharter = .established ∧
      f.conversionIsAllOrNone = .established ∧
      (f.usesParValueShares = .negated ∨ f.allParValuesEqual = .established) ∧
      (f.usesParValueShares = .established ∨
       (f.creditedToRegisteredCapitalFen ≤ f.issuanceProceedsFen ∧
        f.issuanceProceedsFen ≤ 2 * f.creditedToRegisteredCapitalFen))) ∧
    (art142Compliant f = .negated ↔
      f.exclusiveSingleRegimePerCharter = .negated ∨
      f.conversionIsAllOrNone = .negated ∨
      (f.usesParValueShares = .established ∧ f.allParValuesEqual = .negated) ∨
      (f.usesParValueShares = .negated ∧
       ¬ (f.creditedToRegisteredCapitalFen ≤ f.issuanceProceedsFen ∧
          f.issuanceProceedsFen ≤ 2 * f.creditedToRegisteredCapitalFen))) := by
  unfold art142Compliant
  constructor
  · simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, (fsImplies_iff _ _).1, (fs_not_iff _).2,
      (fs_ofBool_iff _).1, decide_eq_true_eq]
  · simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, (fsImplies_iff _ _).2, (fs_not_iff _).1,
      (fs_ofBool_iff _).2, decide_eq_false_iff_not]

/-! ## 第143条：股份发行公平公正与同股同权同价 -/

/-- 第143条股份发行同权同价事实输入。 -/
@[legal_model] structure Art143FairIssuanceFacts where
  fairAndJustPrincipleObserved : FactStatus
  sameClassEqualRights : FactStatus
  sameIssuanceEqualTermsAndPrice : FactStatus
  subscribersPayEqualPerSharePrice : FactStatus
  deriving DecidableEq, Repr

/-- 第143条合规三态判定。 -/
@[legal_model] def art143Compliant (f : Art143FairIssuanceFacts) : FactStatus :=
  FactStatus.all
    [f.fairAndJustPrincipleObserved,
     f.sameClassEqualRights,
     f.sameIssuanceEqualTermsAndPrice,
     f.subscribersPayEqualPerSharePrice]

@[legal_model] def art143Model : LegalModel (Art143FairIssuanceFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 143, "1"⟩,
     "股份的发行，实行公平、公正的原则，同类别的每一股份应当具有同等权利。"⟩
    "股份发行须遵循公平公正原则，同类别股份同股同权，且同次发行的同类别股份发行条件、价格及认购人每股支付价额均须相同。"
    "不同类别股之间按第144条可设权利差异，本条同权同价限定于“同类别”及“同次发行”。"
    art143Compliant
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 143, "2"⟩,
        "同次发行的同类别股份，每股的发行条件和价格应当相同；认购人所认购的股份，每股应当支付相同价额。"⟩
        "第143条第2款规定同次同类别股份同条件同价额。"])
    (externalFacts := ["同类别股份权利配置及同次发行中各认购人实际发行条件与每股对价。"])

theorem art143_fair_issuance_iff (f : Art143FairIssuanceFacts) :
    (art143Compliant f = .established ↔
      f.fairAndJustPrincipleObserved = .established ∧
      f.sameClassEqualRights = .established ∧
      f.sameIssuanceEqualTermsAndPrice = .established ∧
      f.subscribersPayEqualPerSharePrice = .established) ∧
    (art143Compliant f = .negated ↔
      f.fairAndJustPrincipleObserved = .negated ∨
      f.sameClassEqualRights = .negated ∨
      f.sameIssuanceEqualTermsAndPrice = .negated ∨
      f.subscribersPayEqualPerSharePrice = .negated) := by
  unfold art143Compliant
  constructor
  · simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
  · simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left]

/-! ## 第144条：类别股发行、公开发行限制与监事/审计委员会选举表决权平等 -/

/-- 第144条明列的四类类别股。 -/
@[legal_model, legal_non_action] inductive Art144ClassShareKind where
  | profitOrResidualPreference
  | differentialVoting
  | transferRestricted
  | stateCouncilOther
  deriving DecidableEq, Repr

@[legal_model] def art144ClassShareKinds : LegalModel (List Art144ClassShareKind) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 144, "1"⟩,
       "公司可以按照公司章程的规定发行下列与普通股权利不同的类别股："⟩
      "第144条第1款明列优先/劣后股、特别表决权股、转让受限股及国务院规定其他类别股四类。"
      "第2款禁止公开发行股份的公司新发第2、3项类别股（公开发行前已发行除外），第3款要求选举更换监事或审计委员会成员时特别表决权股与普通股同权。"
      (supporting :=
        [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 144, "1.1"⟩,
          "（一）优先或者劣后分配利润或者剩余财产的股份；"⟩ "第144条第1款第1项。",
         .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 144, "1.2"⟩,
          "（二）每一股的表决权数多于或者少于普通股的股份；"⟩ "第144条第1款第2项。",
         .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 144, "1.3"⟩,
          "（三）转让须经公司同意等转让受限的股份；"⟩ "第144条第1款第3项。",
         .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 144, "1.4"⟩,
          "（四）国务院规定的其他类别股。"⟩ "第144条第1款第4项。"]))
    [("优先或者劣后分配利润或者剩余财产的股份", .profitOrResidualPreference),
     ("每一股的表决权数多于或者少于普通股的股份", .differentialVoting),
     ("转让须经公司同意等转让受限的股份", .transferRestricted),
     ("国务院规定的其他类别股", .stateCouncilOther)]

@[legal_model] def art144ClassShareKindsMapping :
    LegalModel.EnumerationMapping art144ClassShareKinds :=
  art144ClassShareKinds.mapAtoms
    [("优先或者劣后分配利润或者剩余财产的股份", .profitOrResidualPreference),
     ("每一股的表决权数多于或者少于普通股的股份", .differentialVoting),
     ("转让须经公司同意等转让受限的股份", .transferRestricted),
     ("国务院规定的其他类别股", .stateCouncilOther)]

/-- 第144条类别股发行及表决权限制事实输入。 -/
@[legal_model] structure Art144ClassShareFacts where
  kind : Art144ClassShareKind
  authorizedByCharter : FactStatus
  isPublicOfferingCompany : FactStatus
  issuedPriorToPublicOffering : FactStatus
  isSupervisorOrAuditCommitteeElection : FactStatus
  equalVotesWithCommonSharesApplied : FactStatus
  deriving DecidableEq, Repr

/-- 第144条类别股发行与选举表决合规三态判定。 -/
@[legal_model] def art144Compliant (f : Art144ClassShareFacts) : FactStatus :=
  let publicOfferingRule :=
    match f.kind with
    | .differentialVoting | .transferRestricted =>
        fsImplies f.isPublicOfferingCompany f.issuedPriorToPublicOffering
    | .profitOrResidualPreference | .stateCouncilOther => .established
  let oversightEqualVoteRule :=
    match f.kind with
    | .differentialVoting =>
        fsImplies f.isSupervisorOrAuditCommitteeElection f.equalVotesWithCommonSharesApplied
    | .profitOrResidualPreference | .transferRestricted | .stateCouncilOther => .established
  FactStatus.all [f.authorizedByCharter, publicOfferingRule, oversightEqualVoteRule]

@[legal_model] def art144Model : LegalModel (Art144ClassShareFacts → FactStatus) :=
  art144ClassShareKinds.withExpected art144Compliant
    "类别股须由公司章程规定；公开发行股份的公司不得新发特别表决权股和转让受限股（公开发行前已发行除外）；特别表决权股在选举或更换监事、审计委员会成员时须与普通股每股表决权数相同。"
    "第146条类别股股东会议三分之二表决由既有模块 `ReductionRepurchase` 单独覆盖。"

theorem art144_class_share_iff (f : Art144ClassShareFacts) :
    (art144Compliant f = .established ↔
      f.authorizedByCharter = .established ∧
      (match f.kind with
       | .differentialVoting =>
           (f.isPublicOfferingCompany = .negated ∨ f.issuedPriorToPublicOffering = .established) ∧
           (f.isSupervisorOrAuditCommitteeElection = .negated ∨ f.equalVotesWithCommonSharesApplied = .established)
       | .transferRestricted =>
           f.isPublicOfferingCompany = .negated ∨ f.issuedPriorToPublicOffering = .established
       | .profitOrResidualPreference | .stateCouncilOther => True)) ∧
    (art144Compliant f = .negated ↔
      f.authorizedByCharter = .negated ∨
      (match f.kind with
       | .differentialVoting =>
           (f.isPublicOfferingCompany = .established ∧ f.issuedPriorToPublicOffering = .negated) ∨
           (f.isSupervisorOrAuditCommitteeElection = .established ∧ f.equalVotesWithCommonSharesApplied = .negated)
       | .transferRestricted =>
           f.isPublicOfferingCompany = .established ∧ f.issuedPriorToPublicOffering = .negated
       | .profitOrResidualPreference | .stateCouncilOther => False)) := by
  unfold art144Compliant
  cases f.kind <;> constructor
  all_goals
    simp only [FactStatus.all_eq_established_iff, fs_all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      exists_eq_or_imp, exists_eq_left, (fsImplies_iff _ _).1, (fsImplies_iff _ _).2,
      reduceCtorEq, and_true, or_false]

/-! ## 第145条：发行类别股的公司章程必备载明事项 -/

/-- 第145条类别股章程载明事实输入。 -/
@[legal_model] structure Art145ClassShareCharterFacts where
  issuesClassShares : FactStatus
  statesDistributionOrder : FactStatus
  statesVotingRightsCount : FactStatus
  statesTransferRestrictions : FactStatus
  statesMinorityProtectionMeasures : FactStatus
  statesShareholderMeetingOtherItems : FactStatus
  deriving DecidableEq, Repr

/-- 第145条类别股章程必备事项合规三态判定。 -/
@[legal_model] def art145CharterCompliant (f : Art145ClassShareCharterFacts) : FactStatus :=
  fsImplies f.issuesClassShares
    (FactStatus.all
      [f.statesDistributionOrder,
       f.statesVotingRightsCount,
       f.statesTransferRestrictions,
       f.statesMinorityProtectionMeasures,
       f.statesShareholderMeetingOtherItems])

@[legal_model] def art145Model : LegalModel (Art145ClassShareCharterFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 145, "1"⟩,
     "发行类别股的公司，应当在公司章程中载明以下事项："⟩
    "发行类别股的公司须在章程中完整载明分配顺序、表决权数、转让限制、中小股东保护措施及股东会认为需规定的其他事项。"
    "未发行类别股的公司不触发本条强制章程载明要求。"
    art145CharterCompliant
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 145, "1.1"⟩,
        "（一）类别股分配利润或者剩余财产的顺序；"⟩ "第145条第1款第1项。",
       .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 145, "1.4"⟩,
        "（四）保护中小股东权益的措施；"⟩ "第145条第1款第4项。"])
    (externalFacts := ["公司是否发行类别股以及章程对五项法定事项的载明情况。"])

theorem art145_class_share_charter_iff (f : Art145ClassShareCharterFacts) :
    (art145CharterCompliant f = .established ↔
      f.issuesClassShares = .negated ∨
      (f.statesDistributionOrder = .established ∧
       f.statesVotingRightsCount = .established ∧
       f.statesTransferRestrictions = .established ∧
       f.statesMinorityProtectionMeasures = .established ∧
       f.statesShareholderMeetingOtherItems = .established)) ∧
    (art145CharterCompliant f = .negated ↔
      f.issuesClassShares = .established ∧
      (f.statesDistributionOrder = .negated ∨
       f.statesVotingRightsCount = .negated ∨
       f.statesTransferRestrictions = .negated ∨
       f.statesMinorityProtectionMeasures = .negated ∨
       f.statesShareholderMeetingOtherItems = .negated)) := by
  unfold art145CharterCompliant
  constructor
  · rw [(fsImplies_iff _ _).1]
    simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
  · rw [(fsImplies_iff _ _).2]
    simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left]

/-! ## 第147条：股票凭证与强制记名股票 -/

/-- 第147条股票形式与记名要求事实输入。 -/
@[legal_model] structure Art147RegisteredStockFacts where
  issuedByCompanyAsShareCertificate : FactStatus
  isRegisteredStock : FactStatus
  deriving DecidableEq, Repr

/-- 第147条合规三态判定（2023年修订全面取消无记名股票，公司发行的股票须为记名股票）。 -/
@[legal_model] def art147Compliant (f : Art147RegisteredStockFacts) : FactStatus :=
  f.issuedByCompanyAsShareCertificate.and f.isRegisteredStock

@[legal_model] def art147Model : LegalModel (Art147RegisteredStockFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 147, "1"⟩,
     "公司的股份采取股票的形式。股票是公司签发的证明股东所持股份的凭证。"⟩
    "公司股份采取股票形式，且公司发行的全部股票均应当为记名股票（不再允许发行无记名股票）。"
    "电子登记簿记形式仍须符合记名要求。"
    art147Compliant
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 147, "2"⟩,
        "公司发行的股票，应当为记名股票。"⟩
        "第147条第2款强制公司发行记名股票。"])
    (externalFacts := ["股份凭证签发情况及是否为记名股票。"])

theorem art147_registered_stock_iff (f : Art147RegisteredStockFacts) :
    (art147Compliant f = .established ↔
      f.issuedByCompanyAsShareCertificate = .established ∧ f.isRegisteredStock = .established) ∧
    (art147Compliant f = .negated ↔
      f.issuedByCompanyAsShareCertificate = .negated ∨ f.isRegisteredStock = .negated) := by
  unfold art147Compliant
  exact ⟨FactStatus.and_eq_established_iff _ _, fs_and_eq_negated_iff _ _⟩

/-! ## 第148条：面额股禁止折价发行 -/

/-- 第148条面额股发行价格事实输入（单位：分）。 -/
@[legal_model] structure Art148ParIssuePriceFacts where
  isParValueShare : FactStatus
  parValueFen : Nat
  issuePriceFen : Nat
  deriving DecidableEq, Repr

/-- 第148条面额股发行价格合规三态判定：面额股发行价格不得低于票面金额（`parValueFen ≤ issuePriceFen`）。 -/
@[legal_model] def art148PriceCompliant (f : Art148ParIssuePriceFacts) : FactStatus :=
  fsImplies f.isParValueShare (FactStatus.ofBool (decide (f.parValueFen ≤ f.issuePriceFen)))

@[legal_model] def art148Model : LegalModel (Art148ParIssuePriceFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 148, "1"⟩,
     "面额股股票的发行价格可以按票面金额，也可以超过票面金额，但不得低于票面金额。"⟩
    "面额股股票可平价或溢价发行，严禁低于票面金额折价发行。"
    "无面额股不适用票面金额下限约束，其资本计入由第142条第3款规制。"
    art148PriceCompliant
    (assumptions := ["票面金额与发行价格均采用精确整数分表示。"])
    (externalFacts := ["股份是否采用面额股、票面金额与实际发行价格。"])

theorem art148_par_issue_price_iff (f : Art148ParIssuePriceFacts) :
    (art148PriceCompliant f = .established ↔
      f.isParValueShare = .negated ∨ f.parValueFen ≤ f.issuePriceFen) ∧
    (art148PriceCompliant f = .negated ↔
      f.isParValueShare = .established ∧ f.issuePriceFen < f.parValueFen) := by
  unfold art148PriceCompliant
  constructor
  · rw [(fsImplies_iff _ _).1]
    by_cases h : f.parValueFen ≤ f.issuePriceFen <;> simp [h, FactStatus.ofBool]
  · rw [(fsImplies_iff _ _).2, (fs_ofBool_iff _).2, decide_eq_false_iff_not, Nat.not_le]

/-! ## 第149条：股票载体形式与纸面股票载明事项 -/

/-- 第149条股票形式与纸面载明事实输入。 -/
@[legal_model] structure Art149ShareCertificateFormFacts where
  isPaperForm : FactStatus
  isCsrcPrescribedOtherForm : FactStatus
  statesCompanyName : FactStatus
  statesEstablishmentOrIssueDate : FactStatus
  statesClassAndShareCountDetails : FactStatus
  statesSerialNumber : FactStatus
  signedByLegalRepAndSealed : FactStatus
  isPromoterShare : FactStatus
  markedAsPromoterStock : FactStatus
  deriving DecidableEq, Repr

/-- 第149条股票形式与纸面载明事项合规三态判定。 -/
@[legal_model] def art149CertificateCompliant (f : Art149ShareCertificateFormFacts) : FactStatus :=
  let validMedium := f.isPaperForm.or f.isCsrcPrescribedOtherForm
  let paperFields :=
    FactStatus.all
      [f.statesCompanyName,
       f.statesEstablishmentOrIssueDate,
       f.statesClassAndShareCountDetails,
       f.statesSerialNumber,
       f.signedByLegalRepAndSealed,
       fsImplies f.isPromoterShare f.markedAsPromoterStock]
  validMedium.and (fsImplies f.isPaperForm paperFields)

@[legal_model] def art149Model : LegalModel (Art149ShareCertificateFormFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 149, "1"⟩,
     "股票采用纸面形式或者国务院证券监督管理机构规定的其他形式。"⟩
    "股票须采用纸面形式或证监会规定其他形式；采用纸面形式的须载明公司名称、成立或发行日期、种类及股数（面额股含票面金额）、编号、法定代表人签名并加盖公章，发起人股票还须标明发起人股票字样。"
    "非纸面形式的登记记载要素适用证监会配套规则。"
    art149CertificateCompliant
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 149, "2"⟩,
        "股票采用纸面形式的，应当载明下列主要事项："⟩ "第149条第2款。",
       .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 149, "3"⟩,
        "股票采用纸面形式的，还应当载明股票的编号，由法定代表人签名，公司盖章。"⟩ "第149条第3款。",
       .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 149, "4"⟩,
        "发起人股票采用纸面形式的，应当标明发起人股票字样。"⟩ "第149条第4款。"])
    (externalFacts := ["股票实际载体形式、纸面载明要素及是否为发起人股票。"])

theorem art149_certificate_form_iff (f : Art149ShareCertificateFormFacts) :
    (art149CertificateCompliant f = .established ↔
      (f.isPaperForm = .established ∨ f.isCsrcPrescribedOtherForm = .established) ∧
      (f.isPaperForm = .negated ∨
       (f.statesCompanyName = .established ∧
        f.statesEstablishmentOrIssueDate = .established ∧
        f.statesClassAndShareCountDetails = .established ∧
        f.statesSerialNumber = .established ∧
        f.signedByLegalRepAndSealed = .established ∧
        (f.isPromoterShare = .negated ∨ f.markedAsPromoterStock = .established)))) ∧
    (art149CertificateCompliant f = .negated ↔
      (f.isPaperForm = .negated ∧ f.isCsrcPrescribedOtherForm = .negated) ∨
      (f.isPaperForm = .established ∧
       (f.statesCompanyName = .negated ∨
        f.statesEstablishmentOrIssueDate = .negated ∨
        f.statesClassAndShareCountDetails = .negated ∨
        f.statesSerialNumber = .negated ∨
        f.signedByLegalRepAndSealed = .negated ∨
        (f.isPromoterShare = .established ∧ f.markedAsPromoterStock = .negated)))) := by
  unfold art149CertificateCompliant
  constructor
  · rw [FactStatus.and_eq_established_iff, fs_or_eq_established_iff, (fsImplies_iff _ _).1]
    simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, (fsImplies_iff _ _).1]
  · rw [fs_and_eq_negated_iff, FactStatus.or_eq_negated_iff, (fsImplies_iff _ _).2]
    simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, (fsImplies_iff _ _).2]

/-! ## 第150条：股份有限公司成立后正式交付股票 -/

/-- 第150条股票交付时点事实输入。 -/
@[legal_model] structure Art150StockDeliveryFacts where
  companyEstablished : FactStatus
  stockDeliveredToShareholders : FactStatus
  deriving DecidableEq, Repr

/-- 第150条合规三态判定：公司成立前不得交付股票（若已交付，则公司必须已成立）。 -/
@[legal_model] def art150DeliveryLawful (f : Art150StockDeliveryFacts) : FactStatus :=
  fsImplies f.stockDeliveredToShareholders f.companyEstablished

@[legal_model] def art150Model : LegalModel (Art150StockDeliveryFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 150, "1"⟩,
     "股份有限公司成立后，即向股东正式交付股票。公司成立前不得向股东交付股票。"⟩
    "股份有限公司成立前严禁向股东交付股票；成立后方得并应当正式交付。"
    "成立日期以公司登记机关签发营业执照之日核定。"
    art150DeliveryLawful
    (externalFacts := ["股份有限公司是否已完成设立登记成立、股票实际交付状态。"])

theorem art150_stock_delivery_iff (f : Art150StockDeliveryFacts) :
    (art150DeliveryLawful f = .established ↔
      f.stockDeliveredToShareholders = .negated ∨ f.companyEstablished = .established) ∧
    (art150DeliveryLawful f = .negated ↔
      f.stockDeliveredToShareholders = .established ∧ f.companyEstablished = .negated) := by
  unfold art150DeliveryLawful
  exact fsImplies_iff _ _

/-! ## 第151条：发行新股股东会决议事项与作价方案 -/

/-- 第151条发行新股股东会决议事实输入。 -/
@[legal_model] structure Art151NewShareResolutionFacts where
  resolvedNewShareClassAndCount : FactStatus
  resolvedIssuePrice : FactStatus
  resolvedIssuanceStartEndDates : FactStatus
  resolvedExistingShareholderAllocation : FactStatus
  isNoParValueShare : FactStatus
  resolvedNoParRegisteredCapitalAmount : FactStatus
  pricingSchemeDetermined : FactStatus
  deriving DecidableEq, Repr

/-- 第151条新股发行股东会决议完整性三态判定。 -/
@[legal_model] def art151ResolutionComplete (f : Art151NewShareResolutionFacts) : FactStatus :=
  FactStatus.all
    [f.resolvedNewShareClassAndCount,
     f.resolvedIssuePrice,
     f.resolvedIssuanceStartEndDates,
     f.resolvedExistingShareholderAllocation,
     fsImplies f.isNoParValueShare f.resolvedNoParRegisteredCapitalAmount,
     f.pricingSchemeDetermined]

@[legal_model] def art151Model : LegalModel (Art151NewShareResolutionFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 151, "1"⟩,
     "公司发行新股，股东会应当对下列事项作出决议："⟩
    "公司发行新股由股东会对种类数额、发行价格、起止日期、向原有股东发行的种类数额作出决议，发行无面额股的还须决议计入注册资本金额，并确定作价方案。"
    "在符合第152条授权资本制条件时，董事会可依授权决定发股；本条刻画股东会决议发股的法定必备内容。"
    art151ResolutionComplete
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 151, "1.5"⟩,
        "（五）发行无面额股的，新股发行所得股款计入注册资本的金额。"⟩ "第151条第1款第5项。",
       .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 151, "2"⟩,
        "公司发行新股，可以根据公司经营情况和财务状况，确定其作价方案。"⟩ "第151条第2款。"])
    (externalFacts := ["股东会决议对各项内容的载明情况、是否发行无面额股及作价方案确定情况。"])

theorem art151_new_share_resolution_iff (f : Art151NewShareResolutionFacts) :
    (art151ResolutionComplete f = .established ↔
      f.resolvedNewShareClassAndCount = .established ∧
      f.resolvedIssuePrice = .established ∧
      f.resolvedIssuanceStartEndDates = .established ∧
      f.resolvedExistingShareholderAllocation = .established ∧
      (f.isNoParValueShare = .negated ∨ f.resolvedNoParRegisteredCapitalAmount = .established) ∧
      f.pricingSchemeDetermined = .established) ∧
    (art151ResolutionComplete f = .negated ↔
      f.resolvedNewShareClassAndCount = .negated ∨
      f.resolvedIssuePrice = .negated ∨
      f.resolvedIssuanceStartEndDates = .negated ∨
      f.resolvedExistingShareholderAllocation = .negated ∨
      (f.isNoParValueShare = .established ∧ f.resolvedNoParRegisteredCapitalAmount = .negated) ∨
      f.pricingSchemeDetermined = .negated) := by
  unfold art151ResolutionComplete
  constructor
  · simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, (fsImplies_iff _ _).1]
  · simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, (fsImplies_iff _ _).2]

/-! ## 第152条：授权资本制（三年精确公历期间、50%上限、非货币出资除外与章程免再表决） -/

/-- 第152条董事会授权发股事实输入（使用 `Ymd` 精确公历计算三年授权窗口）。 -/
@[legal_model] structure Art152AuthorizedCapitalFacts where
  authorizedByCharterOrShareholders : FactStatus
  authorizationStartDate : Ymd
  boardDecisionDate : Ymd
  existingIssuedShares : Nat
  newSharesToIssue : Nat
  usesNonMonetaryPropertyContribution : FactStatus
  shareholderMeetingResolvedNonMonetary : FactStatus
  deriving DecidableEq, Repr

/-- 第152条三年授权期间精确公历检查（`authorizationStartDate ≤ boardDecisionDate ≤ addYearsClamped? start 3`；非法日期失败关闭返回 `.undetermined`）。 -/
@[legal_model] def art152WithinThreeYearWindow (startDate decisionDate : Ymd) : FactStatus :=
  if !startDate.valid || !decisionDate.valid then .undetermined
  else
    match startDate.addYearsClamped? 3 with
    | none => .undetermined
    | some endDate =>
        FactStatus.ofBool (startDate.le decisionDate && decisionDate.le endDate)

/-- 第152条董事会授权发股合规与免再修改章程表决综合结果。 -/
@[legal_model] structure Art152Outcome where
  boardIssuancePermitted : FactStatus
  charterAmendmentNoShareholderVoteNeeded : FactStatus
  deriving DecidableEq, Repr

/-- 第152条全规则评估：
- 须经章程或股东会授权、在三年精确公历授权期内、拟发新股不超过已发行股份的50%（`2 * new ≤ existing` 且 `0 < existing`）；
- 以非货币财产作价出资的须经股东会决议（董事会不得单独决定）；
- 依前款决定发股导致注册资本或已发行股份数变化的，对章程该项记载事项修改不需再由股东会表决。 -/
@[legal_model] def art152Evaluate (f : Art152AuthorizedCapitalFacts) : Art152Outcome :=
  let withinCap :=
    FactStatus.ofBool (decide (0 < f.existingIssuedShares ∧ 2 * f.newSharesToIssue ≤ f.existingIssuedShares))
  let nonMonetaryGuard :=
    fsImplies f.usesNonMonetaryPropertyContribution f.shareholderMeetingResolvedNonMonetary
  let permitted :=
    FactStatus.all
      [f.authorizedByCharterOrShareholders,
       art152WithinThreeYearWindow f.authorizationStartDate f.boardDecisionDate,
       withinCap,
       nonMonetaryGuard]
  { boardIssuancePermitted := permitted
    charterAmendmentNoShareholderVoteNeeded :=
      permitted.and f.usesNonMonetaryPropertyContribution.not }

@[legal_model] def art152Model : LegalModel (Art152AuthorizedCapitalFacts → Art152Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 152, "1"⟩,
     "公司章程或者股东会可以授权董事会在三年内决定发行不超过已发行股份百分之五十的股份。但以非货币财产作价出资的应当经股东会决议。"⟩
    "授权资本制下董事会可在三年精确公历授权期内决定发行不超过已发行股份50%的股份，但非货币财产作价出资强制回归股东会决议；董事会依授权发股引起注册资本及已发行股份数变化的，章程相应记载修改免再由股东会表决。"
    "三年期间采用 `Ymd.addYearsClamped? 3` 精确公历计算，无365天硬编码近似；还须同步满足第153条全体董事三分之二以上表决门槛。"
    art152Evaluate
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 152, "2"⟩,
        "董事会依照前款规定决定发行股份导致公司注册资本、已发行股份数发生变化的，对公司章程该项记载事项的修改不需再由股东会表决。"⟩
        "第152条第2款规定授权发股后章程相应记载事项修改免再表决。"])
    (externalFacts := ["授权起算日与董事会决议日、已发行与拟发行股份数、是否涉及非货币财产作价出资及股东会决议状态。"])

theorem art152_three_year_window_full_characterization (s d : Ymd) :
    (art152WithinThreeYearWindow s d = .established ↔
      s.valid = true ∧ d.valid = true ∧
      ∃ e, s.addYearsClamped? 3 = some e ∧ s.le d = true ∧ d.le e = true) ∧
    (art152WithinThreeYearWindow s d = .negated ↔
      s.valid = true ∧ d.valid = true ∧
      ∃ e, s.addYearsClamped? 3 = some e ∧ ¬ (s.le d = true ∧ d.le e = true)) ∧
    (art152WithinThreeYearWindow s d = .undetermined ↔
      s.valid = false ∨ d.valid = false ∨ s.addYearsClamped? 3 = none) := by
  unfold art152WithinThreeYearWindow
  cases hs : s.valid <;> cases hd : d.valid
  · simp
  · simp
  · simp
  · simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, true_and]
    cases he : s.addYearsClamped? 3 with
    | none => simp
    | some e =>
      cases h1 : s.le d <;> cases h2 : d.le e <;> simp [FactStatus.ofBool, h2]

theorem art152_authorized_capital_full_iff (f : Art152AuthorizedCapitalFacts) :
    ((art152Evaluate f).boardIssuancePermitted = .established ↔
      f.authorizedByCharterOrShareholders = .established ∧
      art152WithinThreeYearWindow f.authorizationStartDate f.boardDecisionDate = .established ∧
      0 < f.existingIssuedShares ∧
      2 * f.newSharesToIssue ≤ f.existingIssuedShares ∧
      (f.usesNonMonetaryPropertyContribution = .negated ∨
       f.shareholderMeetingResolvedNonMonetary = .established)) ∧
    ((art152Evaluate f).boardIssuancePermitted = .negated ↔
      f.authorizedByCharterOrShareholders = .negated ∨
      art152WithinThreeYearWindow f.authorizationStartDate f.boardDecisionDate = .negated ∨
      ¬ (0 < f.existingIssuedShares ∧ 2 * f.newSharesToIssue ≤ f.existingIssuedShares) ∨
      (f.usesNonMonetaryPropertyContribution = .established ∧
       f.shareholderMeetingResolvedNonMonetary = .negated)) ∧
    ((art152Evaluate f).charterAmendmentNoShareholderVoteNeeded = .established ↔
      (art152Evaluate f).boardIssuancePermitted = .established ∧
      f.usesNonMonetaryPropertyContribution = .negated) ∧
    ((art152Evaluate f).charterAmendmentNoShareholderVoteNeeded = .negated ↔
      (art152Evaluate f).boardIssuancePermitted = .negated ∨
      f.usesNonMonetaryPropertyContribution = .established) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold art152Evaluate
    simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, (fsImplies_iff _ _).1, (fs_ofBool_iff _).1, decide_eq_true_eq,
      and_assoc]
  · unfold art152Evaluate
    simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, (fsImplies_iff _ _).2, (fs_ofBool_iff _).2,
      decide_eq_false_iff_not]
  · unfold art152Evaluate
    simp only [FactStatus.and_eq_established_iff, (fs_not_iff _).1]
  · unfold art152Evaluate
    simp only [fs_and_eq_negated_iff, (fs_not_iff _).2]

/-! ## 第153条：授权董事会发股的全体董事三分之二以上表决 -/

/-- 第153条授权董事会发行新股表决事实输入。 -/
@[legal_model] structure Art153BoardIssuanceVoteFacts where
  isBoardAuthorizedNewShareIssuance : FactStatus
  totalDirectors : Nat
  affirmativeDirectors : Nat
  deriving DecidableEq, Repr

/-- 第153条表决合规三态判定：经全体董事2/3以上通过（`0 < total`、`yes ≤ total`、`2 * total ≤ 3 * yes`）。 -/
@[legal_model] def art153VoteCompliant (f : Art153BoardIssuanceVoteFacts) : FactStatus :=
  fsImplies f.isBoardAuthorizedNewShareIssuance
    (FactStatus.ofBool
      (decide (0 < f.totalDirectors ∧
               f.affirmativeDirectors ≤ f.totalDirectors ∧
               2 * f.totalDirectors ≤ 3 * f.affirmativeDirectors)))

@[legal_model] def art153Model : LegalModel (Art153BoardIssuanceVoteFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 153, "1"⟩,
     "公司章程或者股东会授权董事会决定发行新股的，董事会决议应当经全体董事三分之二以上通过。"⟩
    "董事会行使第152条授权决定发行新股时，决议须经全体董事（而非仅出席董事）三分之二以上通过。"
    "与一般董事会决议“全体董事过半数”形成更高表决门槛。"
    art153VoteCompliant
    (assumptions := ["“三分之二以上”含本数，采用精确整数交叉相乘 `2 * total ≤ 3 * yes`。"])
    (externalFacts := ["全体董事法定在任人数与赞成票数。"])

theorem art153_board_issuance_vote_iff (f : Art153BoardIssuanceVoteFacts) :
    (art153VoteCompliant f = .established ↔
      f.isBoardAuthorizedNewShareIssuance = .negated ∨
      (0 < f.totalDirectors ∧
       f.affirmativeDirectors ≤ f.totalDirectors ∧
       2 * f.totalDirectors ≤ 3 * f.affirmativeDirectors)) ∧
    (art153VoteCompliant f = .negated ↔
      f.isBoardAuthorizedNewShareIssuance = .established ∧
      ¬ (0 < f.totalDirectors ∧
         f.affirmativeDirectors ≤ f.totalDirectors ∧
         2 * f.totalDirectors ≤ 3 * f.affirmativeDirectors)) := by
  unfold art153VoteCompliant
  constructor
  · rw [(fsImplies_iff _ _).1]
    by_cases h :
        0 < f.totalDirectors ∧
        f.affirmativeDirectors ≤ f.totalDirectors ∧
        2 * f.totalDirectors ≤ 3 * f.affirmativeDirectors <;>
      simp [h, FactStatus.ofBool]
  · rw [(fsImplies_iff _ _).2]
    by_cases h :
        0 < f.totalDirectors ∧
        f.affirmativeDirectors ≤ f.totalDirectors ∧
        2 * f.totalDirectors ≤ 3 * f.affirmativeDirectors <;>
      simp [h, FactStatus.ofBool]

/-! ## 第154条：公开发行股份注册与招股说明书载明事项 -/

/-- 第154条公开募股注册与招股说明书事实输入。 -/
@[legal_model] structure Art154PublicOfferingFacts where
  isPublicShareOffering : FactStatus
  registeredWithCsrc : FactStatus
  prospectusPublishedWithCharterAttached : FactStatus
  statesTotalSharesAndPricing : FactStatus
  statesUseOfProceeds : FactStatus
  statesSubscriberRightsAndShareClasses : FactStatus
  statesOfferingPeriodAndWithdrawalNotice : FactStatus
  isAtCompanyFormation : FactStatus
  statesPromoterSubscribedShares : FactStatus
  deriving DecidableEq, Repr

/-- 第154条合规三态判定。 -/
@[legal_model] def art154Compliant (f : Art154PublicOfferingFacts) : FactStatus :=
  fsImplies f.isPublicShareOffering
    (FactStatus.all
      [f.registeredWithCsrc,
       f.prospectusPublishedWithCharterAttached,
       f.statesTotalSharesAndPricing,
       f.statesUseOfProceeds,
       f.statesSubscriberRightsAndShareClasses,
       f.statesOfferingPeriodAndWithdrawalNotice,
       fsImplies f.isAtCompanyFormation f.statesPromoterSubscribedShares])

@[legal_model] def art154Model : LegalModel (Art154PublicOfferingFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 154, "1"⟩,
     "公司向社会公开募集股份，应当经国务院证券监督管理机构注册，公告招股说明书。"⟩
    "向社会公开募集股份须经证监会注册并公告附有章程及6项法定事项的招股说明书；设立时公开募股的还须载明发起人认购股份数。"
    "注册条件的具体审核标准适用《证券法》及证监会注册管理办法。"
    art154Compliant
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 154, "2"⟩,
        "招股说明书应当附有公司章程，并载明下列事项："⟩ "第154条第2款。",
       .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 154, "3"⟩,
        "公司设立时发行股份的，还应当载明发起人认购的股份数。"⟩ "第154条第3款。"])
    (externalFacts := ["是否公开募股、证监会注册状态、招股说明书公告及法定载明事项完整性。"])

theorem art154_public_offering_iff (f : Art154PublicOfferingFacts) :
    (art154Compliant f = .established ↔
      f.isPublicShareOffering = .negated ∨
      (f.registeredWithCsrc = .established ∧
       f.prospectusPublishedWithCharterAttached = .established ∧
       f.statesTotalSharesAndPricing = .established ∧
       f.statesUseOfProceeds = .established ∧
       f.statesSubscriberRightsAndShareClasses = .established ∧
       f.statesOfferingPeriodAndWithdrawalNotice = .established ∧
       (f.isAtCompanyFormation = .negated ∨ f.statesPromoterSubscribedShares = .established))) ∧
    (art154Compliant f = .negated ↔
      f.isPublicShareOffering = .established ∧
      (f.registeredWithCsrc = .negated ∨
       f.prospectusPublishedWithCharterAttached = .negated ∨
       f.statesTotalSharesAndPricing = .negated ∨
       f.statesUseOfProceeds = .negated ∨
       f.statesSubscriberRightsAndShareClasses = .negated ∨
       f.statesOfferingPeriodAndWithdrawalNotice = .negated ∨
       (f.isAtCompanyFormation = .established ∧ f.statesPromoterSubscribedShares = .negated))) := by
  unfold art154Compliant
  constructor
  · rw [(fsImplies_iff _ _).1]
    simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, (fsImplies_iff _ _).1]
  · rw [(fsImplies_iff _ _).2]
    simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, (fsImplies_iff _ _).2]

/-! ## 第155条：公开募股证券公司承销 -/

/-- 第155条公开募股证券公司承销事实输入。 -/
@[legal_model] structure Art155UnderwritingFacts where
  isPublicShareOffering : FactStatus
  underwrittenByLawfulSecuritiesFirm : FactStatus
  underwritingAgreementSigned : FactStatus
  deriving DecidableEq, Repr

/-- 第155条合规三态判定。 -/
@[legal_model] def art155Compliant (f : Art155UnderwritingFacts) : FactStatus :=
  fsImplies f.isPublicShareOffering
    (f.underwrittenByLawfulSecuritiesFirm.and f.underwritingAgreementSigned)

@[legal_model] def art155Model : LegalModel (Art155UnderwritingFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 155, "1"⟩,
     "公司向社会公开募集股份，应当由依法设立的证券公司承销，签订承销协议。"⟩
    "向社会公开募集股份必须由依法设立的证券公司承销并签订承销协议。"
    "非公开发行不适用本条强制承销要求。"
    art155Compliant
    (externalFacts := ["是否属公开募股、承销机构是否为依法设立的证券公司及承销协议签署情况。"])

theorem art155_underwriting_iff (f : Art155UnderwritingFacts) :
    (art155Compliant f = .established ↔
      f.isPublicShareOffering = .negated ∨
      (f.underwrittenByLawfulSecuritiesFirm = .established ∧
       f.underwritingAgreementSigned = .established)) ∧
    (art155Compliant f = .negated ↔
      f.isPublicShareOffering = .established ∧
      (f.underwrittenByLawfulSecuritiesFirm = .negated ∨
       f.underwritingAgreementSigned = .negated)) := by
  unfold art155Compliant
  constructor
  · rw [(fsImplies_iff _ _).1, FactStatus.and_eq_established_iff]
  · rw [(fsImplies_iff _ _).2, fs_and_eq_negated_iff]

/-! ## 第156条：公开募股银行代收股款与募足公告 -/

/-- 第156条银行代收股款与募足公告事实输入。 -/
@[legal_model] structure Art156BankCollectionFacts where
  isPublicShareOffering : FactStatus
  collectionAgreementSignedWithBank : FactStatus
  bankCollectsKeepsAndIssuesReceipts : FactStatus
  bankIssuesCertificatesToAuthorities : FactStatus
  sharesFullySubscribed : FactStatus
  announcedAfterFullSubscription : FactStatus
  deriving DecidableEq, Repr

/-- 第156条合规三态判定。 -/
@[legal_model] def art156Compliant (f : Art156BankCollectionFacts) : FactStatus :=
  FactStatus.all
    [fsImplies f.isPublicShareOffering
       (FactStatus.all
         [f.collectionAgreementSignedWithBank,
          f.bankCollectsKeepsAndIssuesReceipts,
          f.bankIssuesCertificatesToAuthorities]),
     fsImplies f.sharesFullySubscribed f.announcedAfterFullSubscription]

@[legal_model] def art156Model : LegalModel (Art156BankCollectionFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 156, "1"⟩,
     "公司向社会公开募集股份，应当同银行签订代收股款协议。"⟩
    "公开募股须同银行签订代收股款协议，由银行依约代收保存、出具收款单据并向有关部门出具收款证明；发行股份募足股款后公司须予公告。"
    "第3款募足公告义务独立作用于发行股份募足股款后的阶段。"
    art156Compliant
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 156, "2"⟩,
        "代收股款的银行应当按照协议代收和保存股款，向缴纳股款的认股人出具收款单据，并负有向有关部门出具收款证明的义务。"⟩
        "第156条第2款规定银行代收、单据及证明义务。",
       .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 156, "3"⟩,
        "公司发行股份募足股款后，应予公告。"⟩
        "第156条第3款规定募足股款后的公告义务。"])
    (externalFacts := ["是否公开募股、银行代收协议及履约情况、是否募足股款及公告情况。"])

theorem art156_bank_collection_iff (f : Art156BankCollectionFacts) :
    (art156Compliant f = .established ↔
      (f.isPublicShareOffering = .negated ∨
       (f.collectionAgreementSignedWithBank = .established ∧
        f.bankCollectsKeepsAndIssuesReceipts = .established ∧
        f.bankIssuesCertificatesToAuthorities = .established)) ∧
      (f.sharesFullySubscribed = .negated ∨ f.announcedAfterFullSubscription = .established)) ∧
    (art156Compliant f = .negated ↔
      (f.isPublicShareOffering = .established ∧
       (f.collectionAgreementSignedWithBank = .negated ∨
        f.bankCollectsKeepsAndIssuesReceipts = .negated ∨
        f.bankIssuesCertificatesToAuthorities = .negated)) ∨
      (f.sharesFullySubscribed = .established ∧ f.announcedAfterFullSubscription = .negated)) := by
  unfold art156Compliant
  constructor
  · simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, (fsImplies_iff _ _).1]
  · simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, (fsImplies_iff _ _).2]

end CnLaw.Semantics.CivilCommercial.CompanyLawPart2.ListedCompanyAndShareIssuance
