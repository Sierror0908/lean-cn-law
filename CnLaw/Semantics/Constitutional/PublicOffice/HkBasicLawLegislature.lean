import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.VotingThreshold
import CnLaw.Semantics.Constitutional.PublicOffice.HkBasicLawCommon

/-!
# 《中华人民共和国香港特别行政区基本法》立法机关（第66至79条）

- **正式法名**：《中华人民共和国香港特别行政区基本法》（全国目录 `cn_02_017`）
- **版本与施行**：1990 年 4 月 4 日通过，1997 年 7 月 1 日施行（版本键 `1997-07-01`；
  原文逐字核对固定镜像 `lexifina/china-law@8cfb75cfc5/法律/香港特别行政区基本法`）。
- **已建模条款**：第四章第三节立法机关（第 66 至 79 条），共 14 条。
- **阅读导航**：
  1. 第 66 至 71 条：立法会定位、组成及非中国籍/有外国居留权永久性居民不超过全体议员 20% 精确整数上限
     （`5 * exemptCount ≤ totalMembers`）、选举产生与附件二、第一届两年/此后每届四年任期（0 届 fail-closed）、
     解散后三个公历月内重选、立法会主席议员互选及年满 40 周岁且连续通常居住满 20 年资格；
  2. 第 72 至 76 条：主席六项职权（含政府议案优先列入议程）、立法会十项职权（含第 73 条第 9 项
     四分之一全体议员联名动议→终审法院首席法官牵头独立调查委员会→三分之二全体议员通过弹劾案报中央决定）、
     议员提案三项禁区（公共开支/政治体制/政府运作）与涉及政府政策须行政长官书面同意四因子闸门、
     全体议员二分之一法定人数与议事规则不抵触基本法、法案须经行政长官签署公布生效；
  3. 第 77 至 79 条：会议发言不受法律追究、出席会议与赴会途中不受逮捕、七项丧失议员资格事由
     （含连续三个公历月未经主席同意且无合理解释缺席、监禁满一个月且出席会议议员三分之二通过解除职务、
     行为不检或违反誓言且出席会议议员三分之二通过谴责，以及“出席三分之二”与“全体三分之二”分母分离定理）。
- **共用计算口径与边界**：
  - 三个月重选期限（第 70 条）与连续三个月缺席（第 79 条第 2 项）均采用 `CnLaw.Kernel.TimePeriod.Ymd.addMonthsClamped? 3`；
  - 二分之一法定人数（第 75 条）、四分之一弹劾动议与三分之二弹劾通过（第 73 条第 9 项）、出席会议三分之二（第 79 条第 6、7 项）
    统一复用 `CnLaw.VotingThreshold`；
  - 第 67 条 20% 上限采用精确整数乘法 `5 * nonChineseOrForeignAbodeCount ≤ totalMembers`，无浮点误差。
-/

namespace CnLaw.Semantics.Constitutional.HongKongBasicLaw.Legislature

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.VotingThreshold CnLaw.LegalModel
open CnLaw.Semantics.Constitutional.HongKongBasicLaw

@[legal_auxiliary "第73条第9项：全体议员四分之一联名动议规则"]
def quarterTotalRule : VoteRule :=
  { quorum := none, approval := atLeastQuarter, approvalBase := .totalEligible, minTotal := 1 }

@[legal_auxiliary "第73条第9项：全体议员三分之二通过弹劾案规则"]
def twoThirdsTotalRule : VoteRule :=
  { quorum := none, approval := atLeastTwoThirds, approvalBase := .totalEligible, minTotal := 1 }

@[legal_auxiliary "第75条：不少于全体议员二分之一法定人数基准"]
def halfTotalQuorumRule : VoteRule :=
  { quorum := some atLeastHalf, approval := atLeastHalf, approvalBase := .presentEligible, minTotal := 1 }

@[legal_auxiliary "第79条第6、7项：经出席会议的议员三分之二通过规则（带第75条二分之一法定人数）"]
def twoThirdsPresentRule : VoteRule :=
  { quorum := some atLeastHalf, approval := atLeastTwoThirds, approvalBase := .presentEligible, minTotal := 1 }

/-! ## 第 66 至 71 条：立法会地位、组成上限、选举、任期、重选与主席资格 -/

/-- 第 66 条：立法会作为香港特区立法机关地位要件。 -/
@[legal_model] structure Art66Facts where
  isLegCo : FactStatus
  exercisesLegislativeAuthority : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art66LegislatureStatus : LegalModel (Art66Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 66) "1" "香港特别行政区立法会是香港特别行政区的立法机关。")
    "香港特别行政区立法会是特区唯一宪制立法机关。"
    "立法权的具体备案发回边界见第17条，具体职权见第73条。"
    (fun f => f.isLegCo.and f.exercisesLegislativeAuthority)
    (externalFacts := ["主体是否为香港特区立法会", "是否行使特区立法权"])

theorem art66_legco_is_legislature (f : Art66Facts) :
    art66LegislatureStatus.expected f = .established ↔
      f.isLegCo = .established ∧ f.exercisesLegislativeAuthority = .established := by
  simp [art66LegislatureStatus, LegalModel.literal, FactStatus.and_eq_established_iff]

/-- 第 67 条：立法会成员永久性居民身份与非中国籍/有外国居留权议员不超过 20% 精确比例上限要件。 -/
@[legal_model] structure Art67Facts where
  allMembersHkPermanentResidents : FactStatus
  totalMembers : Nat
  nonChineseOrForeignAbodeMembers : Nat
  deriving DecidableEq, Repr

@[legal_model] structure Art67Outcome where
  proportionWithinTwentyPercent : FactStatus
  compositionCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art67LegCoCompositionCap : LegalModel (Art67Facts → Art67Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 67) "1"
      "香港特别行政区立法会由在外国无居留权的香港特别行政区永久性居民中的中国公民组成。但非中国籍的香港特别行政区永久性居民和在外国有居留权的香港特别行政区永久性居民也可以当选为香港特别行政区立法会议员，其所占比例不得超过立法会全体议员的百分之二十。")
    "立法会全体议员须为香港永久性居民，其中非中国籍或有外国居留权之永久性居民人数不得超过全体议员的20%（精确等价于 `5 * exempt ≤ total` 且 `total > 0`）。"
    "当 `totalMembers = 0` 或 `nonChineseOrForeignAbodeMembers > totalMembers` 时数据无效返回未决（fail-closed）。"
    (fun f =>
      let propOk :=
        if f.totalMembers == 0 || f.totalMembers < f.nonChineseOrForeignAbodeMembers then
          .undetermined
        else
          FactStatus.ofBool (decide (5 * f.nonChineseOrForeignAbodeMembers ≤ f.totalMembers))
      ⟨propOk, f.allMembersHkPermanentResidents.and propOk⟩)
    (externalFacts := ["全体议员是否均为香港永久性居民", "立法会全体议员总数", "非中国籍及在外国有居留权议员人数"])

theorem art67_twenty_percent_exact_boundary :
    (art67LegCoCompositionCap.expected ⟨.established, 90, 18⟩).compositionCompliant = .established ∧
    (art67LegCoCompositionCap.expected ⟨.established, 90, 19⟩).compositionCompliant = .negated ∧
    (art67LegCoCompositionCap.expected ⟨.established, 0, 0⟩).compositionCompliant = .undetermined := by
  decide

/-- 第 68 条：立法会选举产生与附件二产生办法要件。 -/
@[legal_model] structure Art68Facts where
  constitutedByElection : FactStatus
  compliesWithAnnexII : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art68LegCoElectionBasis : LegalModel (Art68Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 68) "1" "香港特别行政区立法会由选举产生。")
    "香港特区立法会由选举产生，其具体产生办法与法案议案表决程序须符合附件二规定。"
    "第2款最终达至全部议员由普选产生的目标作为循序渐进宪制原则，不替代现行附件二产生办法。"
    (fun f => f.constitutedByElection.and f.compliesWithAnnexII)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 68) "2"
        "立法会的产生办法根据香港特别行政区的实际情况和循序渐进的原则而规定，最终达至全部议员由普选产生的目标。")
        "第2款规定实际情况、循序渐进与普选最终目标。",
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 68) "3"
        "立法会产生的具体办法和法案、议案的表决程序由附件二《香港特别行政区立法会的产生办法和表决程序》规定。")
        "第3款转致附件二具体办法和表决程序。"
    ])
    (externalFacts := ["立法会是否通过选举产生", "是否符合附件二具体产生办法与表决程序"])

theorem art68_requires_election_and_annex2 (f : Art68Facts) :
    art68LegCoElectionBasis.expected f = .established ↔
      f.constitutedByElection = .established ∧ f.compliesWithAnnexII = .established := by
  simp [art68LegCoElectionBasis, LegalModel.literal, FactStatus.and_eq_established_iff]

/-- 第 69 条：立法会第一届任期两年、此后每届任期四年要件。 -/
@[legal_model] structure Art69Facts where
  termIndex : Nat
  deriving DecidableEq, Repr

@[legal_model] def art69LegCoTermLengthYears : LegalModel (Art69Facts → Option Nat) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 69) "1"
      "香港特别行政区立法会除第一届任期为两年外，每届任期四年。")
    "立法会第一届任期为2年，第二届及以后每届任期为4年；无效届次0返回 `none`（fail-closed）。"
    "因突发公共事件经全国人大常委会决定继续履行职责等特别情形不在第69条一般任期规则内。"
    (fun f =>
      match f.termIndex with
      | 0 => none
      | 1 => some 2
      | _ => some 4)
    (externalFacts := ["立法会届次正整数编号（1 起算）"])

theorem art69_first_term_two_years_subsequent_four_years (n : Nat) (h : 2 ≤ n) :
    art69LegCoTermLengthYears.expected ⟨0⟩ = none ∧
    art69LegCoTermLengthYears.expected ⟨1⟩ = some 2 ∧
    art69LegCoTermLengthYears.expected ⟨n⟩ = some 4 := by
  cases n with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ m => simp [art69LegCoTermLengthYears, LegalModel.literal]

/-- 第 70 条：立法会经行政长官依法解散后三个月内重行选举要件。 -/
@[legal_model] structure Art70Facts where
  dissolvedLawfullyByCe : FactStatus
  dissolutionDate : Ymd
  reelectionDate : Ymd
  reelectedPerArt68 : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art70ReelectionWithinThreeMonths : LegalModel (Art70Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 70) "1"
      "香港特别行政区立法会如经行政长官依本法规定解散，须于三个月内依本法第六十八条的规定，重行选举产生。")
    "立法会经行政长官依法解散后，必须在三个公历月内依第68条重行选举产生。"
    "三个月采用 `Ymd.addMonthsClamped? 3` 精确公历月运算，含截止当日；日期无效或倒序返回未决。"
    (fun f =>
      f.dissolvedLawfullyByCe.not.or
        (withinCalendarMonths f.dissolutionDate f.reelectionDate 3 |>.and f.reelectedPerArt68))
    (assumptions := ["三个月期限按公历加月 `Ymd.addMonthsClamped? 3` 计算，含截止当日。"])
    (externalFacts := ["是否经行政长官依法解散", "解散日与重选产生日", "重选是否符合第68条规定"])

theorem art70_three_month_reelection_boundary :
    art70ReelectionWithinThreeMonths.expected ⟨.established, ⟨2024, 11, 30⟩, ⟨2025, 2, 28⟩, .established⟩ = .established ∧
    art70ReelectionWithinThreeMonths.expected ⟨.established, ⟨2024, 11, 30⟩, ⟨2025, 3, 1⟩, .established⟩ = .negated := by
  decide

/-- 第 71 条：立法会主席由议员互选及年满 40 周岁、连续通常居住满 20 年、无外国居留权中国公民资格要件。 -/
@[legal_model] structure Art71Facts where
  electedByAndFromLegCoMembers : FactStatus
  isChineseCitizen : FactStatus
  isHkPermanentResident : FactStatus
  hasForeignRightOfAbode : FactStatus
  ageYears : Option Nat
  continuousOrdinaryResidenceYears : Option Nat
  deriving DecidableEq, Repr

@[legal_model] def art71LegCoPresidentQualification : LegalModel (Art71Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 71) "2"
      "香港特别行政区立法会主席由年满四十周岁，在香港通常居住连续满二十年并在外国无居留权的香港特别行政区永久性居民中的中国公民担任。")
    "立法会主席须由立法会议员互选产生，且须年满40周岁、在港连续通常居住满20年、在外国无居留权的香港永久性居民中的中国公民担任。"
    "其身份、年龄与连续居港年限门槛与第44条行政长官资格完全一致。"
    (fun f => FactStatus.all [f.electedByAndFromLegCoMembers, f.isChineseCitizen,
      f.isHkPermanentResident, f.hasForeignRightOfAbode.not,
      geNatStatus f.ageYears 40, geNatStatus f.continuousOrdinaryResidenceYears 20])
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 71) "1" "香港特别行政区立法会主席由立法会议员互选产生。")
        "第1款规定立法会主席由立法会议员互选产生。"
    ])
    (externalFacts := ["是否由立法会议员互选产生", "中国公民及永久性居民身份与外国居留权", "周岁年龄与在港连续通常居住完整年数"])

theorem art71_age40_and_residence20_boundaries :
    art71LegCoPresidentQualification.expected ⟨.established, .established, .established, .negated, some 40, some 20⟩ = .established ∧
    art71LegCoPresidentQualification.expected ⟨.established, .established, .established, .negated, some 39, some 20⟩ = .negated ∧
    art71LegCoPresidentQualification.expected ⟨.established, .established, .established, .negated, some 40, some 19⟩ = .negated := by
  decide

/-! ## 第 72 至 76 条：主席职权、立法会职权与弹劾、议员提案四因子闸门、法定人数与法案生效 -/

/-- 第 72 条明列的立法会主席六项职权。 -/
@[legal_model, legal_non_action] inductive Art72PresidentPower where
  | presideOverMeetings
  | decideAgendaWithGovPriority
  | decideTimeOfMeetings
  | callSpecialSessionsDuringRecess
  | callEmergencySessionsOnCeRequest
  | exerciseOtherRulesOfProcedurePowers
  deriving DecidableEq, Repr

@[legal_model] def art72PresidentPowers : LegalModel (List Art72PresidentPower) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 72) "1"
      "香港特别行政区立法会主席行使下列职权：\n（一）主持会议；\n（二）决定议程，政府提出的议案须优先列入议程；\n（三）决定开会时间；\n（四）在休会期间可召开特别会议；\n（五）应行政长官的要求召开紧急会议；\n（六）立法会议事规则所规定的其他职权。")
    "第72条明列立法会主席六项职权，其中第（二）项强制要求政府提出的议案须优先列入议程，第（五）项规定应行政长官要求召开紧急会议。"
    "议事规则赋予的其他职权受第75条第2款不得与基本法抵触的限制。"
    [.presideOverMeetings, .decideAgendaWithGovPriority, .decideTimeOfMeetings,
     .callSpecialSessionsDuringRecess, .callEmergencySessionsOnCeRequest,
     .exerciseOtherRulesOfProcedurePowers]

@[legal_model] def art72PresidentPowerTerms : LegalModel.EnumerationMapping art72PresidentPowers :=
  art72PresidentPowers.mapAtoms [
    ("主持会议", .presideOverMeetings),
    ("决定议程，政府提出的议案须优先列入议程", .decideAgendaWithGovPriority),
    ("决定开会时间", .decideTimeOfMeetings),
    ("在休会期间可召开特别会议", .callSpecialSessionsDuringRecess),
    ("应行政长官的要求召开紧急会议", .callEmergencySessionsOnCeRequest),
    ("立法会议事规则所规定的其他职权", .exerciseOtherRulesOfProcedurePowers)
  ]

/-- 第 72 条：立法会主席议程优先权与紧急会议召集义务要件。 -/
@[legal_model] structure Art72Facts where
  power : Art72PresidentPower
  hasGovernmentBillOrMotion : FactStatus
  govMotionGivenAgendaPriority : FactStatus
  ceRequestedEmergencySession : FactStatus
  emergencySessionConvened : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art72PresidentDutyCompliance : LegalModel (Art72Facts → FactStatus) :=
  art72PresidentPowers.withExpected
    (fun f =>
      let listed := FactStatus.ofBool (art72PresidentPowers.expected.contains f.power)
      let agendaOk := f.hasGovernmentBillOrMotion.not.or f.govMotionGivenAgendaPriority
      let emergOk := f.ceRequestedEmergencySession.not.or f.emergencySessionConvened
      FactStatus.all [listed, agendaOk, emergOk])
    "立法会主席决定议程时须确保政府议案优先列入，并在行政长官要求时召开紧急会议。"
    "政府议案无待审项或行政长官未提出紧急会议要求时对应门控不触发违约。"

theorem art72_gov_motion_must_have_agenda_priority (f : Art72Facts)
    (hgov : f.hasGovernmentBillOrMotion = .established)
    (hnoprio : f.govMotionGivenAgendaPriority = .negated) :
    art72PresidentDutyCompliance.expected f = .negated := by
  cases f.power <;>
    simp [art72PresidentDutyCompliance, LegalModel.withExpected, art72PresidentPowers, LegalModel.literal,
      FactStatus.ofBool, hgov, hnoprio, FactStatus.all, FactStatus.not, fs_negated_or,
      fs_negated_and, fs_and_negated]

/-- 第 73 条明列的立法会十项职权。 -/
@[legal_model, legal_non_action] inductive Art73LegCoPower where
  | enactAmendRepealLaws
  | examineAndApproveBudgets
  | approveTaxationAndPublicExpenditure
  | receiveAndDebatePolicyAddresses
  | raiseQuestionsOnGovWork
  | debatePublicInterestIssues
  | endorseSeniorJudicialAppointmentsAndRemovals
  | receiveAndHandleResidentComplaints
  | impeachChiefExecutive
  | summonPersonsToTestifyAndGiveEvidence
  deriving DecidableEq, Repr

@[legal_model] def art73LegCoPowers : LegalModel (List Art73LegCoPower) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 73) "1"
      "香港特别行政区立法会行使下列职权：\n（一）根据本法规定并依照法定程序制定、修改和废除法律；\n（二）根据政府的提案，审核、通过财政预算；\n（三）批准税收和公共开支；\n（四）听取行政长官的施政报告并进行辩论；\n（五）对政府的工作提出质询；\n（六）就任何有关公共利益问题进行辩论；\n（七）同意终审法院法官和高等法院首席法官的任免；\n（八）接受香港居民申诉并作出处理；\n（九）如立法会全体议员的四分之一联合动议，指控行政长官有严重违法或渎职行为而不辞职，经立法会通过进行调查，立法会可委托终审法院首席法官负责组成独立的调查委员会，并担任主席。调查委员会负责进行调查，并向立法会提出报告。如该调查委员会认为有足够证据构成上述指控，立法会以全体议员三分之二多数通过，可提出弹劾案，报请中央人民政府决定。\n（十）在行使上述各项职权时，如有需要，可传召有关人士出席作证和提供证据。")
    "第73条明列立法会十项职权，包括第（九）项多阶段弹劾行政长官程序及第（十）项传召作证权。"
    "第（十）项传召政府官员作证仍受第48条第11项行政长官基于安全和重大公共利益决定权制约。"
    [.enactAmendRepealLaws, .examineAndApproveBudgets, .approveTaxationAndPublicExpenditure,
     .receiveAndDebatePolicyAddresses, .raiseQuestionsOnGovWork, .debatePublicInterestIssues,
     .endorseSeniorJudicialAppointmentsAndRemovals, .receiveAndHandleResidentComplaints,
     .impeachChiefExecutive, .summonPersonsToTestifyAndGiveEvidence]

@[legal_model] def art73LegCoPowerTerms : LegalModel.EnumerationMapping art73LegCoPowers :=
  art73LegCoPowers.mapAtoms [
    ("制定、修改和废除法律", .enactAmendRepealLaws),
    ("审核、通过财政预算", .examineAndApproveBudgets),
    ("批准税收和公共开支", .approveTaxationAndPublicExpenditure),
    ("听取行政长官的施政报告并进行辩论", .receiveAndDebatePolicyAddresses),
    ("对政府的工作提出质询", .raiseQuestionsOnGovWork),
    ("就任何有关公共利益问题进行辩论", .debatePublicInterestIssues),
    ("同意终审法院法官和高等法院首席法官的任免", .endorseSeniorJudicialAppointmentsAndRemovals),
    ("接受香港居民申诉并作出处理", .receiveAndHandleResidentComplaints),
    ("提出弹劾案，报请中央人民政府决定", .impeachChiefExecutive),
    ("传召有关人士出席作证和提供证据", .summonPersonsToTestifyAndGiveEvidence)
  ]

/-- 第 73 条第 9 项：弹劾行政长官完整六阶段程序要件（区分调查委员会向立法会提交报告与立法会报请中央人民政府决定两步）。 -/
@[legal_model] structure Art73ImpeachmentFacts where
  motionTally : Tally
  allegedSeriousBreachOrDerelictionAndRefusedResign : FactStatus
  legCoPassedInvestigationMotion : FactStatus
  cfaChiefJusticeChairedIndependentCommittee : FactStatus
  committeeReportedToLegCo : FactStatus
  committeeFoundSufficientEvidence : FactStatus
  impeachmentVoteTally : Tally
  reportedToCpgForDecision : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art73ImpeachmentOutcome where
  quarterMotionMet : FactStatus
  committeeReportSubmittedToLegCo : FactStatus
  twoThirdsImpeachmentMet : FactStatus
  validImpeachmentSubmittedToCpg : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art73ImpeachmentProcedure : LegalModel (Art73ImpeachmentFacts → Art73ImpeachmentOutcome) :=
  art73LegCoPowers.withExpected
    (fun f =>
      let qMet := voteOutcomeToStatus quarterTotalRule f.motionTally
      let t23Met := voteOutcomeToStatus twoThirdsTotalRule f.impeachmentVoteTally
      let valid := FactStatus.all [qMet, f.allegedSeriousBreachOrDerelictionAndRefusedResign,
        f.legCoPassedInvestigationMotion, f.cfaChiefJusticeChairedIndependentCommittee,
        f.committeeReportedToLegCo, f.committeeFoundSufficientEvidence, t23Met,
        f.reportedToCpgForDecision]
      ⟨qMet, f.committeeReportedToLegCo, t23Met, valid⟩)
    "第73条第9项弹劾行政长官须依次满足：全体议员四分之一联名动议、指控严重违法或渎职而不辞职、立法会通过调查、委托终审法院首席法官组成并主持独立调查委员会、调查委员会进行调查并向立法会提出报告且认为有足够证据、立法会以全体议员三分之二多数通过弹劾案，并报请中央人民政府决定。"
    "“调查委员会向立法会提出报告”与“立法会报请中央人民政府决定”主体及对象不同，须分步独立核验；立法会通过弹劾案仅构成报请中央决定的法定前置，不得据此推定当然罢免，最终决定权归属中央人民政府。"

theorem art73_impeachment_exact_quarter_and_two_thirds_thresholds :
    let t22 : Tally := { total := 90, present := 90, yes := 22 }
    let t23 : Tally := { total := 90, present := 90, yes := 23 }
    let t59 : Tally := { total := 90, present := 90, yes := 59 }
    let t60 : Tally := { total := 90, present := 90, yes := 60 }
    (art73ImpeachmentProcedure.expected ⟨t22, .established, .established, .established, .established, .established, t60, .established⟩).quarterMotionMet = .negated ∧
    (art73ImpeachmentProcedure.expected ⟨t23, .established, .established, .established, .established, .established, t59, .established⟩).twoThirdsImpeachmentMet = .negated ∧
    (art73ImpeachmentProcedure.expected ⟨t23, .established, .established, .established, .established, .established, t60, .established⟩).validImpeachmentSubmittedToCpg = .established := by
  decide

/-- 第 73 条第 9 项调查委员会向立法会提交报告独立必要要件定理：
即使动议票数、弹劾票数、内部证据认定与报请中央均已成立，未向立法会提交报告仍使弹劾合规为 `.negated`、报告未明时保持 `.undetermined`，同时保留两项表决票数输出不变。 -/
theorem art73_impeachment_requires_committee_report_to_legco (f : Art73ImpeachmentFacts)
    (hq : voteOutcomeToStatus quarterTotalRule f.motionTally = .established)
    (halleg : f.allegedSeriousBreachOrDerelictionAndRefusedResign = .established)
    (hinv : f.legCoPassedInvestigationMotion = .established)
    (hcfa : f.cfaChiefJusticeChairedIndependentCommittee = .established)
    (hevid : f.committeeFoundSufficientEvidence = .established)
    (h23 : voteOutcomeToStatus twoThirdsTotalRule f.impeachmentVoteTally = .established)
    (hcpg : f.reportedToCpgForDecision = .established) :
    (art73ImpeachmentProcedure.expected f).quarterMotionMet = .established ∧
    (art73ImpeachmentProcedure.expected f).twoThirdsImpeachmentMet = .established ∧
    (art73ImpeachmentProcedure.expected f).committeeReportSubmittedToLegCo = f.committeeReportedToLegCo ∧
    (art73ImpeachmentProcedure.expected f).validImpeachmentSubmittedToCpg = f.committeeReportedToLegCo := by
  simp [art73ImpeachmentProcedure, LegalModel.withExpected, art73LegCoPowers, LegalModel.literal,
    hq, halleg, hinv, hcfa, hevid, h23, hcpg, FactStatus.all, FactStatus.established_and,
    FactStatus.and_established]

/-- 第 74 条：立法会议员提出法律草案的三项禁止领域与涉及政府政策书面同意四因子要件。 -/
@[legal_model] structure Art74Facts where
  relatesToPublicExpenditure : FactStatus
  relatesToPoliticalStructure : FactStatus
  relatesToOperationOfGovernment : FactStatus
  relatesToGovernmentPolicy : FactStatus
  hasCeWrittenConsentBeforeIntroduction : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art74PrivateMemberBillGate : LegalModel (Art74Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 74) "1"
      "香港特别行政区立法会议员根据本法规定并依照法定程序提出法律草案，凡不涉及公共开支或政治体制或政府运作者，可由立法会议员个别或联名提出。凡涉及政府政策者，在提出前必须得到行政长官的书面同意。")
    "立法会议员个别或联名提出法律草案须同时满足：（一）不涉及公共开支、政治体制或政府运作任一领域；（二）若涉及政府政策，提出前必须获得行政长官书面同意。"
    "公共开支、政治体制、政府运作三者任一确立即直接禁止议员提案，即使行政长官同意亦不得突破第74条第一句禁止范围。"
    (fun f =>
      let forbiddenDomain := f.relatesToPublicExpenditure.or
        (f.relatesToPoliticalStructure.or f.relatesToOperationOfGovernment)
      let policyGate := f.relatesToGovernmentPolicy.not.or f.hasCeWrittenConsentBeforeIntroduction
      forbiddenDomain.not.and policyGate)
    (externalFacts := ["草案是否涉及公共开支", "是否涉及政治体制", "是否涉及政府运作", "是否涉及政府政策", "提出前是否获得行政长官书面同意"])

theorem art74_forbidden_domains_bar_even_with_ce_consent (f : Art74Facts)
    (hspend : f.relatesToPublicExpenditure = .established) :
    art74PrivateMemberBillGate.expected f = .negated := by
  simp [art74PrivateMemberBillGate, LegalModel.literal, hspend,
    fs_established_or, FactStatus.not, fs_negated_and]

theorem art74_policy_bill_requires_written_ce_consent (f : Art74Facts)
    (h1 : f.relatesToPublicExpenditure = .negated)
    (h2 : f.relatesToPoliticalStructure = .negated)
    (h3 : f.relatesToOperationOfGovernment = .negated)
    (hpol : f.relatesToGovernmentPolicy = .established) :
    art74PrivateMemberBillGate.expected f = .established ↔
      f.hasCeWrittenConsentBeforeIntroduction = .established := by
  simp [art74PrivateMemberBillGate, LegalModel.literal, h1, h2, h3, hpol,
    fs_negated_or, FactStatus.not, FactStatus.established_and]

/-- 第 75 条：立法会不少于全体议员二分之一法定人数及议事规则不得抵触基本法要件。 -/
@[legal_model] structure Art75Facts where
  sessionTally : Tally
  rulesMadeByLegCo : FactStatus
  rulesContraveneBasicLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art75Outcome where
  quorumMet : FactStatus
  rulesOfProcedureValid : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art75QuorumAndRulesOfProcedure : LegalModel (Art75Facts → Art75Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 75) "1"
      "香港特别行政区立法会举行会议的法定人数为不少于全体议员的二分之一。")
    "立法会会议须达到不少于全体议员二分之一的法定人数（精确等价于 `2 * present ≥ total`）；立法会自行制定的议事规则不得与基本法相抵触。"
    "空票盘或无效计数返回未决（fail-closed）。"
    (fun f =>
      let qMet :=
        if !f.sessionTally.valid 1 then .undetermined
        else FactStatus.ofBool (halfTotalQuorumRule.hasQuorum f.sessionTally)
      let rulesOk := f.rulesMadeByLegCo.and f.rulesContraveneBasicLaw.not
      ⟨qMet, rulesOk⟩)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 75) "2"
        "立法会议事规则由立法会自行制定，但不得与本法相抵触。")
        "第2款规定议事规则自行制定权与不抵触基本法红线。"
    ])
    (externalFacts := ["会议出席与缺席人数计数", "议事规则是否由立法会制定及是否与基本法抵触"])

theorem art75_quorum_half_exact_boundary :
    (art75QuorumAndRulesOfProcedure.expected ⟨{ total := 90, present := 45, yes := 45 }, .established, .negated⟩).quorumMet = .established ∧
    (art75QuorumAndRulesOfProcedure.expected ⟨{ total := 90, present := 44, yes := 44 }, .established, .negated⟩).quorumMet = .negated := by
  decide

/-- 第 76 条：立法会通过的法案须经行政长官签署、公布方能生效要件。 -/
@[legal_model] structure Art76Facts where
  passedByLegCo : FactStatus
  signedByCe : FactStatus
  promulgatedByCe : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art76BillEffectiveGate : LegalModel (Art76Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 76) "1"
      "香港特别行政区立法会通过的法案，须经行政长官签署、公布，方能生效。")
    "立法会通过的法案必须同时经行政长官签署并公布后方能生效；缺签署或公布均不生效。"
    "生效后报全国人大常委会备案不影响生效（见第17条第2款）。"
    (fun f => FactStatus.all [f.passedByLegCo, f.signedByCe, f.promulgatedByCe])
    (externalFacts := ["法案是否经立法会通过", "是否经行政长官签署", "是否经行政长官公布"])

theorem art76_requires_pass_sign_and_promulgate (f : Art76Facts) :
    art76BillEffectiveGate.expected f = .established ↔
      f.passedByLegCo = .established ∧
      f.signedByCe = .established ∧
      f.promulgatedByCe = .established := by
  simp [art76BillEffectiveGate, LegalModel.literal, FactStatus.all_eq_established_iff]

/-! ## 第 77 至 79 条：议员豁免权与七项丧失资格事由（含出席三分之二 vs 全体三分之二分母分离） -/

/-- 第 77 条：立法会议员在立法会会议上发言不受法律追究要件。 -/
@[legal_model] structure Art77Facts where
  isLegCoMember : FactStatus
  statementMadeAtLegCoMeeting : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art77SpeechImmunity : LegalModel (Art77Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 77) "1"
      "香港特别行政区立法会议员在立法会的会议上发言，不受法律追究。")
    "立法会议员仅就其在立法会会议上所作发言享有不受法律追究的豁免权；会外发言不落入第77条豁免。"
    "不涵盖会外媒体发言或非发言类刑事行为。"
    (fun f => f.isLegCoMember.and f.statementMadeAtLegCoMeeting)
    (externalFacts := ["行为人是否为立法会议员", "涉案发言是否发生在立法会会议上"])

theorem art77_immunity_limited_to_meeting_statements (f : Art77Facts)
    (houtside : f.statementMadeAtLegCoMeeting = .negated) :
    art77SpeechImmunity.expected f = .negated := by
  simp [art77SpeechImmunity, LegalModel.literal, houtside, fs_and_negated]

/-- 第 78 条：立法会议员出席会议时和赴会途中不受逮捕要件。 -/
@[legal_model] structure Art78Facts where
  isLegCoMember : FactStatus
  attendingLegCoMeeting : FactStatus
  onWayToLegCoMeeting : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art78ArrestImmunity : LegalModel (Art78Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 78) "1"
      "香港特别行政区立法会议员在出席会议时和赴会途中不受逮捕。")
    "立法会议员在出席立法会会议时或赴会途中不受逮捕；非出席会议且非赴会途中不享有该项免捕豁免。"
    "仅刻画免受逮捕时点范围，不排除会后依法追究刑事责任。"
    (fun f => f.isLegCoMember.and (f.attendingLegCoMeeting.or f.onWayToLegCoMeeting))
    (externalFacts := ["是否为立法会议员", "逮捕时是否正在出席会议", "逮捕时是否正在赴会途中"])

theorem art78_immunity_covers_attending_or_en_route (f : Art78Facts)
    (hmem : f.isLegCoMember = .established) :
    art78ArrestImmunity.expected f = .established ↔
      f.attendingLegCoMeeting = .established ∨ f.onWayToLegCoMeeting = .established := by
  simp [art78ArrestImmunity, LegalModel.literal, hmem, FactStatus.established_and,
    fs_or_eq_established_iff]

/-- 第 79 条明列的七项丧失立法会议员资格事由。 -/
@[legal_model, legal_non_action] inductive Art79DisqualificationGround where
  | inabilityToDischargeDuties
  | threeMonthsUnexplainedAbsenceWithoutConsent
  | lossOfPermanentResidentStatus
  | becomesPublicServantByGovAppointment
  | bankruptcyOrUnsatisfiedCourtDebtOrder
  | criminalImprisonmentOneMonthAndTwoThirdsRemoval
  | misbehaviourOrOathBreachAndTwoThirdsCensure
  deriving DecidableEq, Repr

@[legal_model] def art79DisqualificationGrounds : LegalModel (List Art79DisqualificationGround) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 79) "1"
      "香港特别行政区立法会议员如有下列情况之一，由立法会主席宣告其丧失立法会议员的资格：\n（一）因严重疾病或其他情况无力履行职务；\n（二）未得到立法会主席的同意，连续三个月不出席会议而无合理解释者；\n（三）丧失或放弃香港特别行政区永久性居民的身份；\n（四）接受政府的委任而出任公务人员；\n（五）破产或经法庭裁定偿还债务而不履行；\n（六）在香港特别行政区区内或区外被判犯有刑事罪行，判处监禁一个月以上，并经立法会出席会议的议员三分之二通过解除其职务；\n（七）行为不检或违反誓言而经立法会出席会议的议员三分之二通过谴责。")
    "第79条明列由立法会主席宣告丧失议员资格的七项法定事由，其中第（二）项须连续满三个公历月缺席、未经主席同意且无合理解释，第（六）、（七）项须经“出席会议的议员”三分之二通过。"
    "第（六）项“判处监禁一个月以上”按中文立法惯例含本数（满一个月）；若实务争议刑期日历折算边界应另行外部核定。"
    [.inabilityToDischargeDuties, .threeMonthsUnexplainedAbsenceWithoutConsent,
     .lossOfPermanentResidentStatus, .becomesPublicServantByGovAppointment,
     .bankruptcyOrUnsatisfiedCourtDebtOrder, .criminalImprisonmentOneMonthAndTwoThirdsRemoval,
     .misbehaviourOrOathBreachAndTwoThirdsCensure]

@[legal_model] def art79DisqualificationGroundTerms : LegalModel.EnumerationMapping art79DisqualificationGrounds :=
  art79DisqualificationGrounds.mapAtoms [
    ("因严重疾病或其他情况无力履行职务", .inabilityToDischargeDuties),
    ("未得到立法会主席的同意，连续三个月不出席会议而无合理解释者", .threeMonthsUnexplainedAbsenceWithoutConsent),
    ("丧失或放弃香港特别行政区永久性居民的身份", .lossOfPermanentResidentStatus),
    ("接受政府的委任而出任公务人员", .becomesPublicServantByGovAppointment),
    ("破产或经法庭裁定偿还债务而不履行", .bankruptcyOrUnsatisfiedCourtDebtOrder),
    ("在香港特别行政区区内或区外被判犯有刑事罪行，判处监禁一个月以上，并经立法会出席会议的议员三分之二通过解除其职务",
      .criminalImprisonmentOneMonthAndTwoThirdsRemoval),
    ("行为不检或违反誓言而经立法会出席会议的议员三分之二通过谴责",
      .misbehaviourOrOathBreachAndTwoThirdsCensure)
  ]

/-- 第 79 条：七项丧失议员资格触发判定要件。 -/
@[legal_model] structure Art79Facts where
  unableDueToIllnessOrOther : FactStatus
  absenceStartDate : Ymd
  absenceCheckDate : Ymd
  presidentConsentedAbsence : FactStatus
  hasValidExplanationForAbsence : FactStatus
  lostOrRenouncedPermanentResidency : FactStatus
  acceptedGovAppointmentAsPublicServant : FactStatus
  bankruptOrFailedCourtDebtOrder : FactStatus
  convictedOfCriminalOffence : FactStatus
  imprisonmentSentenceAtLeastOneMonth : FactStatus
  removalVoteTally : Tally
  misbehaviourOrBreachOfOath : FactStatus
  censureVoteTally : Tally
  deriving DecidableEq, Repr

@[legal_model] structure Art79Outcome where
  ground2AbsenceTriggered : FactStatus
  ground6CriminalRemovalTriggered : FactStatus
  ground7CensureTriggered : FactStatus
  presidentMustDeclareDisqualified : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art79MemberDisqualification : LegalModel (Art79Facts → Art79Outcome) :=
  art79DisqualificationGrounds.withExpected
    (fun f =>
      let abs3m := reachedCalendarMonths f.absenceStartDate f.absenceCheckDate 3
      let g2 := FactStatus.all [abs3m, f.presidentConsentedAbsence.not, f.hasValidExplanationForAbsence.not]
      let g6Vote := voteOutcomeToStatus twoThirdsPresentRule f.removalVoteTally
      let g6 := FactStatus.all [f.convictedOfCriminalOffence, f.imprisonmentSentenceAtLeastOneMonth, g6Vote]
      let g7Vote := voteOutcomeToStatus twoThirdsPresentRule f.censureVoteTally
      let g7 := f.misbehaviourOrBreachOfOath.and g7Vote
      let anyGround := f.unableDueToIllnessOrOther.or
        (g2.or (f.lostOrRenouncedPermanentResidency.or
          (f.acceptedGovAppointmentAsPublicServant.or
            (f.bankruptOrFailedCourtDebtOrder.or (g6.or g7)))))
      ⟨g2, g6, g7, anyGround⟩)
    "七项事由任一项确证成立即触发立法会主席宣告丧失立法会议员资格；第（二）项具有主席同意或合理解释两项阻却事由，第（六）、（七）项均以出席会议议员三分之二多数（且满足第75条二分之一法定人数）为必要条件。"
    "监禁刑期是否满一个月作为独立核定事实入参，避免将自然月刑期硬编码为30天。"

/-- 跨条分母分离定理（第 79 条第 6、7 项“出席会议的议员三分之二” vs 第 73 条第 9 项“全体议员三分之二”）：
在全体 90 名议员、出席 60 名（满足第 75 条 ≥ 45 法定人数）、赞成 40 票、反对 20 票时，
赞成票达到出席会议议员三分之二（40/60 = 2/3）而触发第 79 条第 7 项谴责除名，
但未达到全体议员三分之二（40/90 < 2/3，需 60 票），无法通过第 73 条第 9 项弹劾案。 -/
theorem art79_present_vs_total_two_thirds_separation :
    let t : Tally := { total := 90, present := 60, yes := 40 }
    (art79MemberDisqualification.expected
      ⟨.negated, ⟨2025, 1, 1⟩, ⟨2025, 2, 1⟩, .established, .established,
       .negated, .negated, .negated, .negated, .negated, t, .established, t⟩).ground7CensureTriggered = .established ∧
    (art73ImpeachmentProcedure.expected
      ⟨{ total := 90, present := 90, yes := 23 }, .established, .established, .established, .established, .established, t, .established⟩).twoThirdsImpeachmentMet = .negated := by
  decide

theorem art79_absence_consent_or_explanation_blocks_ground2 :
    let emptyTally : Tally := { total := 90, present := 0, yes := 0 }
    (art79MemberDisqualification.expected
      ⟨.negated, ⟨2025, 1, 31⟩, ⟨2025, 4, 30⟩, .negated, .negated,
       .negated, .negated, .negated, .negated, .negated, emptyTally, .negated, emptyTally⟩).ground2AbsenceTriggered = .established ∧
    (art79MemberDisqualification.expected
      ⟨.negated, ⟨2025, 1, 31⟩, ⟨2025, 4, 30⟩, .established, .negated,
       .negated, .negated, .negated, .negated, .negated, emptyTally, .negated, emptyTally⟩).ground2AbsenceTriggered = .negated ∧
    (art79MemberDisqualification.expected
      ⟨.negated, ⟨2025, 1, 31⟩, ⟨2025, 4, 29⟩, .negated, .negated,
       .negated, .negated, .negated, .negated, .negated, emptyTally, .negated, emptyTally⟩).ground2AbsenceTriggered = .negated := by
  decide

/-! ## 全输出字段三态普遍刻画定理（第 66 至 79 条） -/

theorem art66_to_art79_full_tristate_spec
    (f66 : Art66Facts) (f67 : Art67Facts) (f68 : Art68Facts) (f70 : Art70Facts)
    (f71 : Art71Facts) (f72 : Art72Facts) (f73 : Art73ImpeachmentFacts) (f74 : Art74Facts)
    (f75 : Art75Facts) (f76 : Art76Facts) (f77 : Art77Facts) (f78 : Art78Facts)
    (f79 : Art79Facts) :
    (art66LegislatureStatus.expected f66 = .negated ↔
      f66.isLegCo = .negated ∨ f66.exercisesLegislativeAuthority = .negated) ∧
    ((art67LegCoCompositionCap.expected f67).proportionWithinTwentyPercent = .established ↔
      f67.totalMembers ≠ 0 ∧ f67.nonChineseOrForeignAbodeMembers ≤ f67.totalMembers ∧
      5 * f67.nonChineseOrForeignAbodeMembers ≤ f67.totalMembers) ∧
    ((art67LegCoCompositionCap.expected f67).proportionWithinTwentyPercent = .negated ↔
      f67.totalMembers ≠ 0 ∧ f67.nonChineseOrForeignAbodeMembers ≤ f67.totalMembers ∧
      f67.totalMembers < 5 * f67.nonChineseOrForeignAbodeMembers) ∧
    ((art67LegCoCompositionCap.expected f67).compositionCompliant =
      f67.allMembersHkPermanentResidents.and
        (art67LegCoCompositionCap.expected f67).proportionWithinTwentyPercent) ∧
    (art68LegCoElectionBasis.expected f68 = .negated ↔
      f68.constitutedByElection = .negated ∨ f68.compliesWithAnnexII = .negated) ∧
    (art70ReelectionWithinThreeMonths.expected f70 =
      f70.dissolvedLawfullyByCe.not.or
        ((withinCalendarMonths f70.dissolutionDate f70.reelectionDate 3).and f70.reelectedPerArt68)) ∧
    (art71LegCoPresidentQualification.expected f71 = .established ↔
      f71.electedByAndFromLegCoMembers = .established ∧ f71.isChineseCitizen = .established ∧
      f71.isHkPermanentResident = .established ∧ f71.hasForeignRightOfAbode = .negated ∧
      (∃ a, f71.ageYears = some a ∧ 40 ≤ a) ∧
      (∃ r, f71.continuousOrdinaryResidenceYears = some r ∧ 20 ≤ r)) ∧
    (art71LegCoPresidentQualification.expected f71 = .negated ↔
      f71.electedByAndFromLegCoMembers = .negated ∨ f71.isChineseCitizen = .negated ∨
      f71.isHkPermanentResident = .negated ∨ f71.hasForeignRightOfAbode = .established ∨
      (∃ a, f71.ageYears = some a ∧ a < 40) ∨
      (∃ r, f71.continuousOrdinaryResidenceYears = some r ∧ r < 20)) ∧
    (art72PresidentDutyCompliance.expected f72 = .established ↔
      (f72.hasGovernmentBillOrMotion = .negated ∨ f72.govMotionGivenAgendaPriority = .established) ∧
      (f72.ceRequestedEmergencySession = .negated ∨ f72.emergencySessionConvened = .established)) ∧
    (art72PresidentDutyCompliance.expected f72 = .negated ↔
      (f72.hasGovernmentBillOrMotion = .established ∧ f72.govMotionGivenAgendaPriority = .negated) ∨
      (f72.ceRequestedEmergencySession = .established ∧ f72.emergencySessionConvened = .negated)) ∧
    ((art73ImpeachmentProcedure.expected f73).quarterMotionMet =
      voteOutcomeToStatus quarterTotalRule f73.motionTally) ∧
    ((art73ImpeachmentProcedure.expected f73).committeeReportSubmittedToLegCo =
      f73.committeeReportedToLegCo) ∧
    ((art73ImpeachmentProcedure.expected f73).twoThirdsImpeachmentMet =
      voteOutcomeToStatus twoThirdsTotalRule f73.impeachmentVoteTally) ∧
    ((art73ImpeachmentProcedure.expected f73).validImpeachmentSubmittedToCpg =
      FactStatus.all [(art73ImpeachmentProcedure.expected f73).quarterMotionMet,
        f73.allegedSeriousBreachOrDerelictionAndRefusedResign,
        f73.legCoPassedInvestigationMotion, f73.cfaChiefJusticeChairedIndependentCommittee,
        f73.committeeReportedToLegCo, f73.committeeFoundSufficientEvidence,
        (art73ImpeachmentProcedure.expected f73).twoThirdsImpeachmentMet,
        f73.reportedToCpgForDecision]) ∧
    (art74PrivateMemberBillGate.expected f74 = .established ↔
      (f74.relatesToPublicExpenditure = .negated ∧ f74.relatesToPoliticalStructure = .negated ∧
       f74.relatesToOperationOfGovernment = .negated) ∧
      (f74.relatesToGovernmentPolicy = .negated ∨ f74.hasCeWrittenConsentBeforeIntroduction = .established)) ∧
    (art74PrivateMemberBillGate.expected f74 = .negated ↔
      (f74.relatesToPublicExpenditure = .established ∨ f74.relatesToPoliticalStructure = .established ∨
       f74.relatesToOperationOfGovernment = .established) ∨
      (f74.relatesToGovernmentPolicy = .established ∧ f74.hasCeWrittenConsentBeforeIntroduction = .negated)) ∧
    ((art75QuorumAndRulesOfProcedure.expected f75).quorumMet =
      if !f75.sessionTally.valid 1 then .undetermined
      else FactStatus.ofBool (halfTotalQuorumRule.hasQuorum f75.sessionTally)) ∧
    ((art75QuorumAndRulesOfProcedure.expected f75).rulesOfProcedureValid = .established ↔
      f75.rulesMadeByLegCo = .established ∧ f75.rulesContraveneBasicLaw = .negated) ∧
    ((art75QuorumAndRulesOfProcedure.expected f75).rulesOfProcedureValid = .negated ↔
      f75.rulesMadeByLegCo = .negated ∨ f75.rulesContraveneBasicLaw = .established) ∧
    (art76BillEffectiveGate.expected f76 = .negated ↔
      f76.passedByLegCo = .negated ∨ f76.signedByCe = .negated ∨ f76.promulgatedByCe = .negated) ∧
    (art77SpeechImmunity.expected f77 = .established ↔
      f77.isLegCoMember = .established ∧ f77.statementMadeAtLegCoMeeting = .established) ∧
    (art77SpeechImmunity.expected f77 = .negated ↔
      f77.isLegCoMember = .negated ∨ f77.statementMadeAtLegCoMeeting = .negated) ∧
    (art78ArrestImmunity.expected f78 = .established ↔
      f78.isLegCoMember = .established ∧
      (f78.attendingLegCoMeeting = .established ∨ f78.onWayToLegCoMeeting = .established)) ∧
    (art78ArrestImmunity.expected f78 = .negated ↔
      f78.isLegCoMember = .negated ∨
      (f78.attendingLegCoMeeting = .negated ∧ f78.onWayToLegCoMeeting = .negated)) ∧
    ((art79MemberDisqualification.expected f79).ground2AbsenceTriggered =
      FactStatus.all [reachedCalendarMonths f79.absenceStartDate f79.absenceCheckDate 3,
        f79.presidentConsentedAbsence.not, f79.hasValidExplanationForAbsence.not]) ∧
    ((art79MemberDisqualification.expected f79).ground6CriminalRemovalTriggered =
      FactStatus.all [f79.convictedOfCriminalOffence, f79.imprisonmentSentenceAtLeastOneMonth,
        voteOutcomeToStatus twoThirdsPresentRule f79.removalVoteTally]) ∧
    ((art79MemberDisqualification.expected f79).ground7CensureTriggered =
      f79.misbehaviourOrBreachOfOath.and (voteOutcomeToStatus twoThirdsPresentRule f79.censureVoteTally)) ∧
    ((art79MemberDisqualification.expected f79).presidentMustDeclareDisqualified =
      f79.unableDueToIllnessOrOther.or
        ((art79MemberDisqualification.expected f79).ground2AbsenceTriggered.or
          (f79.lostOrRenouncedPermanentResidency.or
            (f79.acceptedGovAppointmentAsPublicServant.or
              (f79.bankruptOrFailedCourtDebtOrder.or
                ((art79MemberDisqualification.expected f79).ground6CriminalRemovalTriggered.or
                  (art79MemberDisqualification.expected f79).ground7CensureTriggered)))))) := by
  have h72 : f72.power ∈ art72PresidentPowers.expected := by cases h : f72.power <;> decide
  have h67 :
      ((art67LegCoCompositionCap.expected f67).proportionWithinTwentyPercent = .established ↔
        f67.totalMembers ≠ 0 ∧ f67.nonChineseOrForeignAbodeMembers ≤ f67.totalMembers ∧
        5 * f67.nonChineseOrForeignAbodeMembers ≤ f67.totalMembers) ∧
      ((art67LegCoCompositionCap.expected f67).proportionWithinTwentyPercent = .negated ↔
        f67.totalMembers ≠ 0 ∧ f67.nonChineseOrForeignAbodeMembers ≤ f67.totalMembers ∧
        f67.totalMembers < 5 * f67.nonChineseOrForeignAbodeMembers) := by
    simp only [art67LegCoCompositionCap, LegalModel.literal]
    by_cases hbad : (f67.totalMembers == 0 || f67.totalMembers < f67.nonChineseOrForeignAbodeMembers) = true
    · simp only [hbad, ↓reduceIte]
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hbad
      refine ⟨Iff.intro (fun h => nomatch h) (fun h => by omega),
              Iff.intro (fun h => nomatch h) (fun h => by omega)⟩
    · have hbad' : (f67.totalMembers == 0 || f67.totalMembers < f67.nonChineseOrForeignAbodeMembers) = false := by
        cases h : (f67.totalMembers == 0 || f67.totalMembers < f67.nonChineseOrForeignAbodeMembers) <;> simp_all
      simp only [hbad', Bool.false_eq_true, ↓reduceIte, fs_ofBool_eq_established_iff,
        fs_ofBool_eq_negated_iff, decide_eq_true_eq, decide_eq_false_iff_not]
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hbad'
      constructor <;> omega
  refine ⟨?_, h67.1, h67.2, rfl, ?_, rfl, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩ <;>
    simp [art66LegislatureStatus, art68LegCoElectionBasis, art71LegCoPresidentQualification,
      art72PresidentDutyCompliance, art74PrivateMemberBillGate, art75QuorumAndRulesOfProcedure,
      art76BillEffectiveGate, art77SpeechImmunity, art78ArrestImmunity,
      LegalModel.literal, LegalModel.withExpected, h72, FactStatus.ofBool,
      FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
      fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
      FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff,
      fs_not_eq_established_iff, fs_not_eq_negated_iff, geNatStatus_spec]

end CnLaw.Semantics.Constitutional.HongKongBasicLaw.Legislature
