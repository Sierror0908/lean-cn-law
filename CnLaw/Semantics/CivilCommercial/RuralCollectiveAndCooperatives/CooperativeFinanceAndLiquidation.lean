import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation

/-!
# 《中华人民共和国农民专业合作社法》财务审计、解散清算、财政补助锁定与破产农民优先清偿

2017 年 12 月 27 日修订，2018 年 7 月 1 日起施行，现行有效（`cn_03_021`）。
官方文本来源：全国人大网（`http://www.npc.gov.cn/npc/c2/c12435/201905/t20190521_275660.html`），
逐字核对自固定镜像 `lexifina/china-law@8cfb75cf/法律/农民专业合作社法`。

本模块建模并证明第五章未覆盖条文（第 39–43、45 条）与第六章未覆盖条文（第 48–50、52–55 条），合计 13 条：
- 第 39–43、45 条：国务院财政部门财务会计制度、会前十五日置备四类年度文件供查阅（精确 14/15 日边界）、
  成员交易与非成员交易分别核算（联动第 44 条总账线索 `8c6028280338` 零成员交易盈余分母为零断裂）、
  公积金提取与三类法定用途及量化、成员账户三项必备记载、内部监事审计与外部中介审计双轨机制；
- 第 48–50 条：四类解散事由（排除合并分立情形）、十五日内组建清算组及逾期申请法院指定、清算组五项法定职责、
  十日通知/六十日公告及全员债权人已收通知免除公告例外、三十日/四十五日债权申报期限与申报期间严禁清偿禁令；
- 第 52–55 条：清算方案四级清偿顺序与资不抵债强制申请破产、**国家财政直接补助形成财产在解散破产清算时严禁分配给成员的锁定规则**、
  清算组成员故意或重大过失赔偿责任，以及**破产财产在清偿破产费用和共益债务后优先清偿农民成员未结清交易款项的精确瀑布分配引擎（单位：分）**。
-/

namespace CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives.CooperativeFinanceAndLiquidation

open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取成立的纯逻辑辅助定理，不承载独立法律判断"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-! ## 第五章 财务管理、分别核算与审计（第 39–43、45 条） -/

/-- 第 39 条：依照国务院财政部门制定的财务会计制度进行财务管理和会计核算。 -/
@[legal_model] def financeSystemCompliant : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 39 "1"
       "农民专业合作社应当按照国务院财政部门制定的财务会计制度进行财务管理和会计核算。"
     methods := [.literal]
     conclusion := "财务管理与会计核算均须符合国务院财政部门制定的农民专业合作社财务会计制度。"
     scopeNote := "对比《农村集体经济组织法》第44条“国务院有关部门”，本法明确指定国务院财政部门。"
     externalFacts := ["财务管理与会计核算是否遵循国务院财政部门制定的制度。"] },
   fun managementCompliant accountingCompliant => managementCompliant.and accountingCompliant⟩

theorem art39_finance_system_iff (m a : FactStatus) :
    financeSystemCompliant.expected m a = .established ↔ m = .established ∧ a = .established :=
  FactStatus.and_eq_established_iff m a

/-- 第 40 条：成员大会召开十五日前须置备于办公地点供成员查阅的四类法定文件。 -/
@[legal_model, legal_non_action] inductive AnnualMeetingReportDoc where
  | annualBusinessReport
  | surplusDistributionPlan
  | lossHandlingPlan
  | financialAccountingReport
  deriving DecidableEq, Repr

@[legal_model] def annualMeetingReportDocs : LegalModel (List AnnualMeetingReportDoc) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 40 "1"
       "农民专业合作社的理事长或者理事会应当按照章程规定，组织编制年度业务报告、盈余分配方案、亏损处理方案以及财务会计报告，于成员大会召开的十五日前，置备于办公地点，供成员查阅。"
     methods := [.literal]
     conclusion := "须齐备年度业务报告、盈余分配方案、亏损处理方案与财务会计报告四份文件，并于会前十五日前置备办公地点供成员查阅。"
     scopeNote := "提前期为十五日（严格长于《农村集体经济组织法》第46条的十日）。" },
   [.annualBusinessReport, .surplusDistributionPlan,
    .lossHandlingPlan, .financialAccountingReport]⟩

@[legal_model] def annualMeetingReportDocsMapping :
    LegalModel.EnumerationMapping annualMeetingReportDocs :=
  { entries := [
      ("年度业务报告", [.annualBusinessReport]),
      ("盈余分配方案", [.surplusDistributionPlan]),
      ("亏损处理方案", [.lossHandlingPlan]),
      ("财务会计报告", [.financialAccountingReport])] }

@[legal_model] def preMeetingPlacementCompliant :
    LegalModel ((AnnualMeetingReportDoc → FactStatus) → Option Nat → FactStatus) :=
  ⟨{ source := annualMeetingReportDocs.reading.source
     methods := [.literal]
     conclusion := "四类文件全部置备办公地点且提前不少于十五日（含第十五日）方满足第40条。"
     scopeNote := "14 日不合限，15 日合限，未查明提前日数返回未定。"
     externalFacts := ["四份文件置备状态及会议召开前提前的自然日数。"] },
   fun docPlaced daysBefore =>
     let timing := match daysBefore with
       | none => .undetermined
       | some d => FactStatus.ofBool (decide (15 ≤ d))
     (FactStatus.all (annualMeetingReportDocs.expected.map docPlaced)).and timing⟩

theorem art40_fifteen_day_boundary :
    preMeetingPlacementCompliant.expected (fun _ => .established) (some 14) = .negated ∧
    preMeetingPlacementCompliant.expected (fun _ => .established) (some 15) = .established ∧
    preMeetingPlacementCompliant.expected (fun _ => .established) none = .undetermined := by
  decide

/-- 第 41 条：成员交易与非成员交易分别核算模型（同时刻画与第 44 条联动时的零成员交易可分配盈余情形，总账线索 `8c6028280338`）。 -/
@[legal_model] structure SeparateAccountingBooks where
  separatelyAccounted : FactStatus
  memberTradeTotal : Nat
  nonMemberTradeTotal : Nat
  distributableSurplusFen : Nat

/-- 第 41 条合规及与第 44 条 60% 成员交易返还下限的衔接状态：
`separateAccountingCompliant` 核第 41 条分别核算义务；`art44ZeroMemberTradeConflict` 判定是否出现
“分别核算合法成立、存在正的非成员交易及正的可分配盈余，但成员交易合计为零导致第 44 条 60% 返还分母为零”的规范断裂。 -/
@[legal_model] def separateAccountingAssessment :
    LegalModel (SeparateAccountingBooks → FactStatus × Bool) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 41 "1"
       "农民专业合作社与其成员的交易、与利用其提供的服务的非成员的交易，应当分别核算。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 44 "2"
          "可分配盈余按成员与本社的交易量（额）比例返还的返还总额不得低于可分配盈余的百分之六十；返还后的剩余部分，以成员账户中记载的出资额和公积金份额，以及本社接受国家财政直接补助和他人捐赠形成的财产平均量化到成员的份额，按比例分配给本社成员。",
        .relatedProvision, "第41条允许非成员交易并分别核算，使全体成员交易量为零时仍可产生正的可分配盈余，从而触发第44条60%按成员交易量返还的分母为零空白。"⟩]
     conclusion := "成员交易与非成员交易必须分别核算；在分别核算下若非成员服务产生正的可分配盈余而当年成员交易合计为零，则第44条60%按成员交易比例返还规则面临分母为零的解释空白。"
     scopeNote := "是否应以章程/决议（第44条第4款）或出资比例填补零成员交易情形，保留待法学专家复核（interpretiveGap）。"
     externalFacts := ["是否对成员交易与非成员交易分别核算、当年成员交易量（额）、非成员交易量（额）及可分配盈余（分）。"] },
   fun b =>
     (b.separatelyAccounted,
      decide (b.memberTradeTotal = 0 ∧ 0 < b.nonMemberTradeTotal ∧ 0 < b.distributableSurplusFen))⟩

/-- 总账线索 `8c6028280338` 联动定理：在严格遵守第 41 条分别核算的前提下，
只要非成员交易产生正的可分配盈余（`distributableSurplusFen > 0`）且成员交易总额为 `0`，
第 41 条合法而第 44 条按成员交易量比例返还 60% 面临零分母断裂。 -/
theorem art41_art44_separate_accounting_enables_zero_member_trade_surplus
    (nonMemberTrade surplus : Nat) (hNT : 0 < nonMemberTrade) (hS : 0 < surplus) :
    separateAccountingAssessment.expected ⟨.established, 0, nonMemberTrade, surplus⟩ = (.established, true) := by
  unfold separateAccountingAssessment
  dsimp only
  simp [hNT, hS]

/-- 第 42 条：公积金的三类法定用途。 -/
@[legal_model, legal_non_action] inductive ReserveFundUse where
  | coverLoss
  | expandProductionOperation
  | convertToMemberContribution
  deriving DecidableEq, Repr

@[legal_model] def reserveFundUses : LegalModel (List ReserveFundUse) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 42 "1"
       "农民专业合作社可以按照章程规定或者成员大会决议从当年盈余中提取公积金。公积金用于弥补亏损、扩大生产经营或者转为成员出资。"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 42 "2"
          "每年提取的公积金按照章程规定量化为每个成员的份额。",
        .relatedProvision, "第42条第2款强制要求每年提取的公积金按章程量化为成员份额。"⟩]
     conclusion := "公积金提取依据章程或成员大会决议，限于弥补亏损、扩大生产经营或转为成员出资三种用途，且每年提取额须按章程量化到每个成员。"
     scopeNote := "提取额不得超过当年盈余（超额提取失败关闭）。" },
   [.coverLoss, .expandProductionOperation, .convertToMemberContribution]⟩

@[legal_model] def reserveFundUsesMapping : LegalModel.EnumerationMapping reserveFundUses :=
  { entries := [
      ("弥补亏损", [.coverLoss]),
      ("扩大生产经营", [.expandProductionOperation]),
      ("转为成员出资", [.convertToMemberContribution])] }

@[legal_model] def reserveExtractionCompliant :
    LegalModel (FactStatus → Nat → Nat → ReserveFundUse → FactStatus → FactStatus) :=
  ⟨{ source := reserveFundUses.reading.source
     methods := [.literal]
     supporting := reserveFundUses.reading.supporting
     conclusion := "公积金提取须有章程或决议授权、提取额不超过当年盈余、用途属于三类法定用途之一且按章程量化为成员份额。"
     scopeNote := "金额单位为分。"
     externalFacts := ["是否有章程或成员大会授权、当年盈余（分）、拟提取公积金（分）、用途类别、是否按章程量化给成员。"] },
   fun authorized annualSurplusFen extractedFen use quantifiedToMembers =>
     FactStatus.all [authorized, FactStatus.ofBool (decide (extractedFen ≤ annualSurplusFen)),
       FactStatus.ofBool (reserveFundUses.expected.contains use), quantifiedToMembers]⟩

theorem art42_reserve_over_surplus_rejected (auth quant : FactStatus) (s e : Nat) (u : ReserveFundUse)
    (hOver : s < e) :
    reserveExtractionCompliant.expected auth s e u quant = .negated := by
  have hNotLe : ¬ (e ≤ s) := by omega
  unfold reserveExtractionCompliant
  dsimp only
  simp only [hNotLe, decide_false, FactStatus.ofBool]
  cases auth <;> cases u <;> cases quant <;> rfl

/-- 第 43 条：成员账户须记载的三项主要内容。 -/
@[legal_model, legal_non_action] inductive MemberAccountEntry where
  | capitalContribution
  | quantifiedReserveShare
  | memberTradeVolume
  deriving DecidableEq, Repr

@[legal_model] def memberAccountEntries : LegalModel (List MemberAccountEntry) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 43 "1"
       "农民专业合作社应当为每个成员设立成员账户，主要记载下列内容："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 43 "1.1" "（一）该成员的出资额；", .relatedProvision, "第1项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 43 "1.2" "（二）量化为该成员的公积金份额；", .relatedProvision, "第2项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 43 "1.3" "（三）该成员与本社的交易量（额）。", .relatedProvision, "第3项"⟩]
     conclusion := "须为每名成员单独设立成员账户，记载出资额、量化公积金份额和与本社的交易量（额）三项核心数据。"
     scopeNote := "此三项数据直接作为第6条责任限额、第28条退社结算与第44条两段盈余分配的账簿依据。" },
   [.capitalContribution, .quantifiedReserveShare, .memberTradeVolume]⟩

@[legal_model] def memberAccountEntriesMapping :
    LegalModel.EnumerationMapping memberAccountEntries :=
  { entries := [
      ("该成员的出资额", [.capitalContribution]),
      ("量化为该成员的公积金份额", [.quantifiedReserveShare]),
      ("该成员与本社的交易量（额）", [.memberTradeVolume])] }

@[legal_model] def memberAccountCompliant :
    LegalModel (FactStatus → (MemberAccountEntry → FactStatus) → FactStatus) :=
  ⟨{ source := memberAccountEntries.reading.source
     methods := [.literal]
     conclusion := "已为成员设立独立账户且三项法定记载齐全方满足第43条。"
     scopeNote := "任一项漏记即不完备。"
     externalFacts := ["是否设立成员账户、三项内容的记载完整状态。"] },
   fun accountOpened entryRecorded =>
     accountOpened.and (FactStatus.all (memberAccountEntries.expected.map entryRecorded))⟩

theorem art43_account_iff (o : FactStatus) (r : MemberAccountEntry → FactStatus) :
    memberAccountCompliant.expected o r = .established ↔
      o = .established ∧ ∀ e ∈ memberAccountEntries.expected, r e = .established := by
  simp [memberAccountCompliant, FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff]

/-- 第 45 条：内部监事审计与外部社会中介机构审计双轨机制。 -/
@[legal_model] def coopAuditMechanismCompliant :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 45 "1"
       "设立执行监事或者监事会的农民专业合作社，由执行监事或者监事会负责对本社的财务进行内部审计，审计结果应当向成员大会报告。"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 45 "2"
          "成员大会也可以委托社会中介机构对本社的财务进行审计。",
        .relatedProvision, "第45条第2款赋予成员大会委托社会中介机构外部审计权限。"⟩]
     conclusion := "设有执行监事或监事会的合作社须由其实施内部财务审计并将审计结果向成员大会报告；未设监督机构时可依第2款由成员大会委托社会中介机构审计。"
     scopeNote := "设有监督机构但未向成员大会报告审计结果的，仍不满足第45条第1款。"
     externalFacts := ["是否设立执行监事或监事会、是否完成内部审计、是否向成员大会报告审计结果、成员大会是否委托外部社会中介机构审计。"] },
   fun hasSupervisoryBody internalAuditDone reportedToAssembly externalAuditCommissioned =>
     match hasSupervisoryBody with
     | .established => internalAuditDone.and reportedToAssembly
     | .negated => externalAuditCommissioned
     | .undetermined => .undetermined⟩

theorem art45_internal_audit_requires_report (ext : FactStatus) :
    coopAuditMechanismCompliant.expected .established .established .negated ext = .negated ∧
    coopAuditMechanismCompliant.expected .established .established .established ext = .established := by
  exact ⟨rfl, rfl⟩

/-! ## 第六章 解散、清算、财政补助锁定与破产优先清偿（第 48–50、52–55 条） -/

/-- 第 48 条第 1 款：农民专业合作社的四类解散原因。 -/
@[legal_model, legal_non_action] inductive CoopDissolutionCause where
  | charterCauseOccurred
  | assemblyResolution
  | mergerOrDivision
  | licenseRevokedOrCancelled
  deriving DecidableEq, Repr

@[legal_model] def coopDissolutionCauses : LegalModel (List CoopDissolutionCause) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 48 "1"
       "农民专业合作社因下列原因解散："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 48 "1.1" "（一）章程规定的解散事由出现；", .relatedProvision, "第1项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 48 "1.2" "（二）成员大会决议解散；", .relatedProvision, "第2项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 48 "1.3" "（三）因合并或者分立需要解散；", .relatedProvision, "第3项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 48 "1.4" "（四）依法被吊销营业执照或者被撤销。", .relatedProvision, "第4项"⟩]
     conclusion := "第48条第1款穷尽列举四类解散原因；第1、2、4项触发清算组设立义务，第3项因合并或分立解散不适用第2款清算程序。"
     scopeNote := "成员大会决议解散还须达到第30条第2款三分之二以上表决权数。" },
   [.charterCauseOccurred, .assemblyResolution, .mergerOrDivision, .licenseRevokedOrCancelled]⟩

@[legal_model] def coopDissolutionCausesMapping :
    LegalModel.EnumerationMapping coopDissolutionCauses :=
  { entries := [
      ("章程规定的解散事由出现", [.charterCauseOccurred]),
      ("成员大会决议解散", [.assemblyResolution]),
      ("因合并或者分立需要解散", [.mergerOrDivision]),
      ("依法被吊销营业执照或者被撤销", [.licenseRevokedOrCancelled])] }

/-- 第 48 条第 2 款：清算组 15 日组建义务与逾期向法院申请指定清算组状态。 -/
@[legal_model] structure LiquidationTriggerOutput where
  liquidationRequired : Bool
  selfFormationTimely : FactStatus
  courtDesignationAvailable : FactStatus

@[legal_model] def dissolutionLiquidationTrigger :
    LegalModel (CoopDissolutionCause → Option Nat → FactStatus → LiquidationTriggerOutput) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 48 "2"
       "因前款第一项、第二项、第四项原因解散的，应当在解散事由出现之日起十五日内由成员大会推举成员组成清算组，开始解散清算。逾期不能组成清算组的，成员、债权人可以向人民法院申请指定成员组成清算组进行清算，人民法院应当受理该申请，并及时指定成员组成清算组进行清算。"
     methods := [.literal, .systematic]
     supporting := [⟨coopDissolutionCauses.reading.source, .relatedProvision, "第48条第1款四类解散原因，第3项合并分立不适用清算。"⟩]
     conclusion := "因第1、2、4项解散须在15日内（含第15日）由成员大会推举成员组成清算组；超过15日（15 < d）仍未组成的，成员或债权人有权申请法院指定成员组成清算组。"
     scopeNote := "第3项因合并或分立解散不触发解散清算；法院指定清算组仍限于“指定成员组成清算组”。"
     externalFacts := ["解散原因类别、解散事由出现后经过自然日数、是否已由成员大会推举成员组成清算组。"] },
   fun cause daysElapsed groupFormed =>
     let req := match cause with
       | .mergerOrDivision => false
       | _ => true
     if !req then
       { liquidationRequired := false
         selfFormationTimely := .established
         courtDesignationAvailable := .negated }
     else
       let within15 : FactStatus := match daysElapsed with
         | none => .undetermined
         | some d => FactStatus.ofBool (decide (d ≤ 15))
       let overdue : FactStatus := match daysElapsed with
         | none => .undetermined
         | some d => FactStatus.ofBool (decide (15 < d))
       { liquidationRequired := true
         selfFormationTimely := groupFormed.and within15
         courtDesignationAvailable := overdue.and groupFormed.not }⟩

theorem art48_merger_exempt_and_fifteen_day_boundary :
    (dissolutionLiquidationTrigger.expected .mergerOrDivision (some 30) .negated).liquidationRequired = false ∧
    (dissolutionLiquidationTrigger.expected .assemblyResolution (some 15) .established).selfFormationTimely = .established ∧
    (dissolutionLiquidationTrigger.expected .assemblyResolution (some 15) .negated).courtDesignationAvailable = .negated ∧
    (dissolutionLiquidationTrigger.expected .assemblyResolution (some 16) .negated).courtDesignationAvailable = .established := by
  decide

/-- 第 49 条：清算组自成立之日起接管合作社并履行的五项法定职责。 -/
@[legal_model, legal_non_action] inductive LiquidationGroupDuty where
  | handleUnfinishedBusiness
  | cleanUpPropertyAndClaimsDebts
  | distributeResidualProperty
  | representInLitigationOrArbitration
  | applyForDeregistration
  deriving DecidableEq, Repr

@[legal_model] def liquidationGroupDuties : LegalModel (List LiquidationGroupDuty) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 49 "1"
       "清算组自成立之日起接管农民专业合作社，负责处理与清算有关未了结业务，清理财产和债权、债务，分配清偿债务后的剩余财产，代表农民专业合作社参与诉讼、仲裁或者其他法律程序，并在清算结束时办理注销登记。"
     methods := [.literal]
     conclusion := "清算组自成立起接管合作社，依次履行了结清算相关业务、清理财产与债权债务、分配剩余财产、代表参与诉讼仲裁等程序、办结注销登记五项核心职责。"
     scopeNote := "剩余财产分配须同时遵守第53条财政直接补助财产不得分配给成员的禁止规则。" },
   [.handleUnfinishedBusiness, .cleanUpPropertyAndClaimsDebts,
    .distributeResidualProperty, .representInLitigationOrArbitration, .applyForDeregistration]⟩

@[legal_model] def liquidationGroupDutiesMapping :
    LegalModel.EnumerationMapping liquidationGroupDuties :=
  { entries := [
      ("处理与清算有关未了结业务", [.handleUnfinishedBusiness]),
      ("清理财产和债权、债务", [.cleanUpPropertyAndClaimsDebts]),
      ("分配清偿债务后的剩余财产", [.distributeResidualProperty]),
      ("代表农民专业合作社参与诉讼、仲裁或者其他法律程序", [.representInLitigationOrArbitration]),
      ("在清算结束时办理注销登记", [.applyForDeregistration])] }

theorem art49_duties_complete (d : LiquidationGroupDuty) :
    liquidationGroupDuties.expected.contains d = true := by
  cases d <;> decide

/-- 第 50 条：清算通知（10 日）、报纸公告（60 日）及全员债权人收到通知免除公告例外、
债权申报期限（30 日 / 45 日）与申报期间严禁清偿规则。 -/
@[legal_model] structure LiquidationNoticeFacts where
  daysToNotify : Option Nat
  allMembersAndCreditorsNotifiedInTime : FactStatus
  daysToAnnounce : Option Nat
  creditorNotified : Bool
  daysToDeclareClaim : Option Nat
  paidCreditorDuringDeclarationPeriod : FactStatus

@[legal_model] structure LiquidationNoticeOutcome where
  noticeAndAnnouncementCompliant : FactStatus
  announcementDutyWaived : FactStatus
  creditorClaimTimely : FactStatus
  moratoriumCompliant : FactStatus

@[legal_model] def liquidationNoticeAndDeclaration :
    LegalModel (LiquidationNoticeFacts → LiquidationNoticeOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 50 "1"
       "清算组应当自成立之日起十日内通知农民专业合作社成员和债权人，并于六十日内在报纸上公告。债权人应当自接到通知之日起三十日内，未接到通知的自公告之日起四十五日内，向清算组申报债权。如果在规定期间内全部成员、债权人均已收到通知，免除清算组的公告义务。"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 50 "2"
          "债权人申报债权，应当说明债权的有关事项，并提供证明材料。清算组应当对债权进行审查、登记。",
        .relatedProvision, "第50条第2款债权申报说明材料与清算组审查登记义务。"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 50 "3"
          "在申报债权期间，清算组不得对债权人进行清偿。",
        .relatedProvision, "第50条第3款严禁清算组在申报债权期间对债权人清偿。"⟩]
     conclusion := "清算组成立后10日内通知成员和债权人、60日内公告（但在规定期间内全部成员和债权人均已收到通知的免除公告）；已通知债权人30日内、未通知债权人自公告起45日内申报；申报期间严禁清偿。"
     scopeNote := "自然日界限均含端点日（10/60/30/45 日合限，+1 日超限）。"
     externalFacts := ["通知耗时、全部成员与债权人是否按期收到通知、公告耗时、具体债权人是否接到通知及申报耗时、申报期是否实施清偿。"] },
   fun f =>
     let noticeOk : FactStatus := match f.daysToNotify with
       | none => .undetermined
       | some d => FactStatus.ofBool (decide (d ≤ 10))
     let announceOk : FactStatus := match f.daysToAnnounce with
       | none => .undetermined
       | some d => FactStatus.ofBool (decide (d ≤ 60))
     let waived := noticeOk.and f.allMembersAndCreditorsNotifiedInTime
     let claimOk : FactStatus := match f.daysToDeclareClaim with
       | none => .undetermined
       | some d =>
         let limit := if f.creditorNotified then 30 else 45
         FactStatus.ofBool (decide (d ≤ limit))
     { noticeAndAnnouncementCompliant := noticeOk.and (waived.or announceOk)
       announcementDutyWaived := waived
       creditorClaimTimely := claimOk
       moratoriumCompliant := f.paidCreditorDuringDeclarationPeriod.not }⟩

theorem art50_deadlines_waiver_and_moratorium :
    let allNotified : LiquidationNoticeFacts :=
      ⟨some 10, .established, none, true, some 30, .negated⟩
    (liquidationNoticeAndDeclaration.expected allNotified).announcementDutyWaived = .established ∧
    (liquidationNoticeAndDeclaration.expected allNotified).noticeAndAnnouncementCompliant = .established ∧
    (liquidationNoticeAndDeclaration.expected allNotified).creditorClaimTimely = .established ∧
    (liquidationNoticeAndDeclaration.expected { allNotified with daysToDeclareClaim := some 31 }).creditorClaimTimely = .negated ∧
    (liquidationNoticeAndDeclaration.expected { allNotified with creditorNotified := false, daysToDeclareClaim := some 45 }).creditorClaimTimely = .established ∧
    (liquidationNoticeAndDeclaration.expected { allNotified with creditorNotified := false, daysToDeclareClaim := some 46 }).creditorClaimTimely = .negated ∧
    (liquidationNoticeAndDeclaration.expected { allNotified with paidCreditorDuringDeclarationPeriod := .established }).moratoriumCompliant = .negated := by
  decide

/-- 第 52、53、54 条：清算方案生效、资不抵债强制申请破产、国家财政直接补助财产清算锁定及清算组成员过错赔偿责任。 -/
@[legal_model] structure LiquidationSettlementFacts where
  planCoversWagesTaxDebtsResidual : FactStatus
  approvedByAssembly : FactStatus
  confirmedByCourt : FactStatus
  totalAssetsFen : Nat
  totalDebtsFen : Nat
  residualAssetsAfterDebtsFen : Nat
  fiscalSubsidyPropertyFen : Nat
  liquidatorIntentionalBreach : FactStatus
  liquidatorGrossNegligence : FactStatus
  causedLossToMembersOrCreditors : FactStatus

@[legal_model] structure LiquidationSettlementOutcome where
  planExecutable : FactStatus
  mustPetitionBankruptcy : Bool
  distributableResidualToMembersFen : Nat
  liquidatorCompensationLiability : FactStatus

@[legal_model] def liquidationSettlementAssessment :
    LegalModel (LiquidationSettlementFacts → LiquidationSettlementOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 52 "1"
       "清算组负责制定包括清偿农民专业合作社员工的工资及社会保险费用，清偿所欠税款和其他各项债务，以及分配剩余财产在内的清算方案，经成员大会通过或者申请人民法院确认后实施。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 52 "2"
          "清算组发现农民专业合作社的财产不足以清偿债务的，应当依法向人民法院申请破产。",
        .relatedProvision, "第52条第2款规定资不抵债时强制申请破产义务。"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 53 "1"
          "农民专业合作社接受国家财政直接补助形成的财产，在解散、破产清算时，不得作为可分配剩余资产分配给成员，具体按照国务院财政部门有关规定执行。",
        .relatedProvision, "第53条强制隔离国家财政直接补助形成财产，禁止作为可分配剩余资产分配给成员。"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 54 "1"
          "清算组成员应当忠于职守，依法履行清算义务，因故意或者重大过失给农民专业合作社成员及债权人造成损失的，应当承担赔偿责任。",
        .relatedProvision, "第54条规定清算组成员因故意或重大过失致损的赔偿责任。"⟩]
     conclusion := "清算方案须涵盖工资社保、税款、其他债务与剩余财产分配并经成员大会通过或法院确认；资产严格小于债务时须依法申请破产；清算剩余资产中须扣除国家财政直接补助形成财产（不得分给成员）；清算组成员因故意或重大过失致损须赔偿。"
     scopeNote := "国家财政直接补助财产归属与处置按国务院财政部门有关规定执行；一般轻过失不触发第54条赔偿责任。"
     externalFacts := ["清算方案完备性及审批确认状态、资产总额（分）、债务总额（分）、清偿后剩余资产（分）、国家财政直接补助财产（分）、清算组成员故意/重大过失及致损事实。"] },
   fun f =>
     let planOk := f.planCoversWagesTaxDebtsResidual.and (f.approvedByAssembly.or f.confirmedByCourt)
     let insolvent := decide (f.totalAssetsFen < f.totalDebtsFen)
     let distributable := f.residualAssetsAfterDebtsFen - f.fiscalSubsidyPropertyFen
     let fault := f.liquidatorIntentionalBreach.or f.liquidatorGrossNegligence
     { planExecutable := planOk
       mustPetitionBankruptcy := insolvent
       distributableResidualToMembersFen := distributable
       liquidatorCompensationLiability := fault.and f.causedLossToMembersOrCreditors }⟩

theorem art52_insolvency_mandates_bankruptcy (f : LiquidationSettlementFacts) :
    (liquidationSettlementAssessment.expected f).mustPetitionBankruptcy = true ↔
      f.totalAssetsFen < f.totalDebtsFen := by
  simp [liquidationSettlementAssessment]

/-- **第 53 条财政补助资产锁定定理**：国家财政直接补助形成的财产恒从成员可分配剩余资产中扣除，
当全部剩余资产均由财政直接补助构成（`residualAssetsAfterDebtsFen ≤ fiscalSubsidyPropertyFen`）时，成员可分配剩余资产恒为 `0`。 -/
theorem art53_fiscal_subsidy_excluded_from_member_distribution (f : LiquidationSettlementFacts) :
    (liquidationSettlementAssessment.expected f).distributableResidualToMembersFen +
      min f.residualAssetsAfterDebtsFen f.fiscalSubsidyPropertyFen = f.residualAssetsAfterDebtsFen ∧
    (f.residualAssetsAfterDebtsFen ≤ f.fiscalSubsidyPropertyFen →
      (liquidationSettlementAssessment.expected f).distributableResidualToMembersFen = 0) := by
  simp only [liquidationSettlementAssessment]
  omega

theorem art54_liquidator_liability_iff (f : LiquidationSettlementFacts) :
    (liquidationSettlementAssessment.expected f).liquidatorCompensationLiability = .established ↔
      (f.liquidatorIntentionalBreach = .established ∨ f.liquidatorGrossNegligence = .established) ∧
      f.causedLossToMembersOrCreditors = .established := by
  simp only [liquidationSettlementAssessment, FactStatus.and_eq_established_iff, or_eq_established_iff]

/-! ### 第 55 条：破产适用企业破产法及农民成员未结清交易款项特别优先清偿瀑布（单位：分） -/

/-- 第 55 条破产财产清偿瀑布输入（单位：分）：
- `estateFen`：可供清偿的破产财产总额；
- `expensesAndCommonDebtsFen`：破产费用与共益债务合计；
- `farmerUnsettledTradeClaimsFen`：破产前与农民成员已发生交易但尚未结清的款项合计；
- `otherBankruptcyClaimsFen`：其余破产债权合计。 -/
@[legal_model] structure CoopBankruptcyEstate where
  estateFen : Nat
  expensesAndCommonDebtsFen : Nat
  farmerUnsettledTradeClaimsFen : Nat
  otherBankruptcyClaimsFen : Nat

@[legal_model] structure CoopBankruptcyWaterfall where
  paidExpensesAndCommonFen : Nat
  paidFarmerTradeClaimsFen : Nat
  paidOtherClaimsFen : Nat
  unallocatedSurplusFen : Nat
  deriving DecidableEq, Repr

/-- 第 55 条：破产财产先清偿破产费用和共益债务，随后优先清偿破产前与农民成员已发生交易但尚未结清的款项，
仍有剩余再按《企业破产法》清偿其余破产债权（对比《农村集体经济组织法》第 6 条第 2 款不适用破产法）。 -/
@[legal_model] def coopBankruptcyDistribution :
    LegalModel (CoopBankruptcyEstate → CoopBankruptcyWaterfall) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 55 "1"
       "农民专业合作社破产适用企业破产法的有关规定。但是，破产财产在清偿破产费用和共益债务后，应当优先清偿破产前与农民成员已发生交易但尚未结清的款项。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 53 "1"
          "农民专业合作社接受国家财政直接补助形成的财产，在解散、破产清算时，不得作为可分配剩余资产分配给成员，具体按照国务院财政部门有关规定执行。",
        .relatedProvision, "第53条亦适用于破产清算后的财政补助财产处置。"⟩]
     conclusion := "破产财产严格按三阶顺序清偿：（1）破产费用和共益债务；（2）破产前与农民成员已发生交易但尚未结清的款项；（3）其余破产债权。"
     scopeNote := "仅建模第55条特别优先清偿顺位，其余破产债权内部的职工债权/税款/普通债权细分顺位依《企业破产法》第113条确定。"
     externalFacts := ["可供分配的破产财产总额、破产费用和共益债务总额、农民成员破产前未结清交易款项总额、其余破产债权总额（均以分计）。"] },
   fun e =>
     let p1 := min e.estateFen e.expensesAndCommonDebtsFen
     let r1 := e.estateFen - p1
     let p2 := min r1 e.farmerUnsettledTradeClaimsFen
     let r2 := r1 - p2
     let p3 := min r2 e.otherBankruptcyClaimsFen
     let r3 := r2 - p3
     { paidExpensesAndCommonFen := p1
       paidFarmerTradeClaimsFen := p2
       paidOtherClaimsFen := p3
       unallocatedSurplusFen := r3 }⟩

/-- 破产财产严格守恒定理：三阶实付金额与余额之和恒等于破产财产总额，且任何债权清偿额不超过其申报额。 -/
theorem art55_waterfall_conserves_estate (e : CoopBankruptcyEstate) :
    let w := coopBankruptcyDistribution.expected e
    w.paidExpensesAndCommonFen + w.paidFarmerTradeClaimsFen +
      w.paidOtherClaimsFen + w.unallocatedSurplusFen = e.estateFen ∧
    w.paidExpensesAndCommonFen ≤ e.expensesAndCommonDebtsFen ∧
    w.paidFarmerTradeClaimsFen ≤ e.farmerUnsettledTradeClaimsFen ∧
    w.paidOtherClaimsFen ≤ e.otherBankruptcyClaimsFen := by
  simp only [coopBankruptcyDistribution]
  omega

/-- 绝对优先定理：只要其余破产债权获得哪怕 1 分清偿（`paidOtherClaimsFen > 0`），
则破产费用与共益债务以及农民成员破产前未结清交易款项必然均已获得 100% 全额清偿。 -/
theorem art55_farmer_trade_claims_strict_priority (e : CoopBankruptcyEstate)
    (hOtherPaid : 0 < (coopBankruptcyDistribution.expected e).paidOtherClaimsFen) :
    (coopBankruptcyDistribution.expected e).paidExpensesAndCommonFen = e.expensesAndCommonDebtsFen ∧
    (coopBankruptcyDistribution.expected e).paidFarmerTradeClaimsFen = e.farmerUnsettledTradeClaimsFen := by
  simp only [coopBankruptcyDistribution] at hOtherPaid ⊢
  omega

/-! ### 匿名纯内核回归例 -/

example :
    coopBankruptcyDistribution.expected ⟨10_000_000, 2_000_000, 6_000_000, 5_000_000⟩ =
      ⟨2_000_000, 6_000_000, 2_000_000, 0⟩ ∧
    coopBankruptcyDistribution.expected ⟨5_000_000, 2_000_000, 6_000_000, 5_000_000⟩ =
      ⟨2_000_000, 3_000_000, 0, 0⟩ ∧
    (liquidationSettlementAssessment.expected
      ⟨.established, .established, .negated, 10_000_000, 8_000_000, 2_000_000, 1_500_000,
       .negated, .established, .established⟩).distributableResidualToMembersFen = 500_000 := by
  decide

/-! ## 三态否定与完整刻画补充定理 -/

theorem art39_finance_system_negated_iff (m a : FactStatus) :
    financeSystemCompliant.expected m a = .negated ↔
      m = .negated ∨ a = .negated := by
  simp [financeSystemCompliant, FactStatus.and_eq_negated_iff]

theorem art40_placement_tristate_iff (docPlaced : AnnualMeetingReportDoc → FactStatus)
    (days : Option Nat) :
    (preMeetingPlacementCompliant.expected docPlaced days = .established ↔
      (∀ doc ∈ annualMeetingReportDocs.expected, docPlaced doc = .established) ∧
      ∃ d, days = some d ∧ 15 ≤ d) ∧
    (preMeetingPlacementCompliant.expected docPlaced days = .negated ↔
      (∃ doc ∈ annualMeetingReportDocs.expected, docPlaced doc = .negated) ∨
      ∃ d, days = some d ∧ d < 15) := by
  cases days with
  | none =>
    simp [preMeetingPlacementCompliant, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_negated_iff, FactStatus.all_eq_negated_iff]
  | some d =>
    simp [preMeetingPlacementCompliant, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_negated_iff, FactStatus.all_eq_established_iff,
      FactStatus.all_eq_negated_iff, FactStatus.ofBool_eq_established_iff,
      FactStatus.ofBool_eq_negated_iff, Nat.not_le]

theorem art41_separateAccounting_fst_eq (b : SeparateAccountingBooks) :
    (separateAccountingAssessment.expected b).1 = b.separatelyAccounted :=
  rfl

theorem art42_reserveExtraction_tristate_iff (auth : FactStatus) (s e : Nat)
    (u : ReserveFundUse) (quant : FactStatus) :
    (reserveExtractionCompliant.expected auth s e u quant = .established ↔
      auth = .established ∧ e ≤ s ∧ quant = .established) ∧
    (reserveExtractionCompliant.expected auth s e u quant = .negated ↔
      auth = .negated ∨ s < e ∨ quant = .negated) := by
  cases u <;>
    simp [reserveExtractionCompliant, reserveFundUses, FactStatus.all,
      FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
      FactStatus.ofBool_eq_established_iff, FactStatus.ofBool_eq_negated_iff, Nat.not_le]

theorem art43_account_negated_iff (o : FactStatus) (r : MemberAccountEntry → FactStatus) :
    memberAccountCompliant.expected o r = .negated ↔
      o = .negated ∨ ∃ e ∈ memberAccountEntries.expected, r e = .negated := by
  simp [memberAccountCompliant, FactStatus.and_eq_negated_iff, FactStatus.all_eq_negated_iff]

theorem art45_auditMechanism_tristate_iff (sup intA rep ext : FactStatus) :
    (coopAuditMechanismCompliant.expected sup intA rep ext = .established ↔
      (sup = .established ∧ intA = .established ∧ rep = .established) ∨
      (sup = .negated ∧ ext = .established)) ∧
    (coopAuditMechanismCompliant.expected sup intA rep ext = .negated ↔
      (sup = .established ∧ (intA = .negated ∨ rep = .negated)) ∨
      (sup = .negated ∧ ext = .negated)) := by
  cases sup <;>
    simp [coopAuditMechanismCompliant, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_negated_iff]

theorem art51_art54_liquidationSettlement_tristate_iff (f : LiquidationSettlementFacts) :
    ((liquidationSettlementAssessment.expected f).planExecutable = .established ↔
      f.planCoversWagesTaxDebtsResidual = .established ∧
      (f.approvedByAssembly = .established ∨ f.confirmedByCourt = .established)) ∧
    ((liquidationSettlementAssessment.expected f).planExecutable = .negated ↔
      f.planCoversWagesTaxDebtsResidual = .negated ∨
      (f.approvedByAssembly = .negated ∧ f.confirmedByCourt = .negated)) ∧
    ((liquidationSettlementAssessment.expected f).liquidatorCompensationLiability = .negated ↔
      (f.liquidatorIntentionalBreach = .negated ∧ f.liquidatorGrossNegligence = .negated) ∨
      f.causedLossToMembersOrCreditors = .negated) := by
  simp [liquidationSettlementAssessment, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

end CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives.CooperativeFinanceAndLiquidation
