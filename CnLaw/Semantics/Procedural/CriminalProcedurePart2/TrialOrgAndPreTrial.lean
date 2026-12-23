import CnLaw.Semantics.Procedural.CriminalProcedurePart2.Common
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国刑事诉讼法》审判组织与一审庭前及法庭调查（第183–196条）

- 官方法源：《中华人民共和国刑事诉讼法》（2018年10月26日修正施行，`cn_09_001`）。
- 覆盖范围：第三编第一章审判组织（第183–185条）及第二章第一节公诉案件前半部分（第186–196条），共 14 条。
- 建模要点：
  1. 第183条各级法院一审/二审审判组织组成规则及合议庭单数不变量全称证明；
  2. 第187条开庭十日前送达起诉书副本、三日前送达传票通知书及先期公告边界；
  3. 第188条公开审判原则、国家秘密/个人隐私强制不公开、商业秘密依申请不公开及当庭宣理义务；
  4. 第192–193条证人/人民警察/鉴定人出庭义务、鉴定人拒不出庭意见排除、配偶父母子女强制到庭豁免及十日以下拘留复议不停止执行；
  5. 第196条庭外调查核实证据七项法定手段完整枚举与词项映射。
-/

namespace CnLaw.Semantics.Procedural.CriminalProcedurePart2.TrialOrgAndPreTrial

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.LegalModel
open CnLaw.Semantics.Procedural.CriminalProcedurePart2.Common

/-! ## 第183–185条：审判组织、评议与审委会决定 -/

/-- 第183条适用的人民法院审级分类。 -/
@[legal_model, legal_non_action] inductive Art183CourtLevel where
  | basic
  | intermediate
  | high
  | supreme
  deriving DecidableEq, Repr

/-- 第183条审判程序类别。 -/
@[legal_model, legal_non_action] inductive Art183ProcedureKind where
  | firstInstanceOrdinary
  | firstInstanceSummaryOrExpedited
  | secondInstanceAppealOrProtest
  deriving DecidableEq, Repr

/-- 第183条审判组织形式（纯审判员合议庭、审判员与人民陪审员合议庭、独任审判）。 -/
@[legal_model, legal_non_action] inductive Art183PanelComposition where
  | judgesOnly
  | judgesAndAssessors
  | soleJudge
  deriving DecidableEq, Repr

/-- 第183条法院层级清单。 -/
@[legal_model] def art183CourtLevels : LegalModel (List Art183CourtLevel) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 183, "1"⟩, "基层人民法院、中级人民法院审判第一审案件，应当由审判员三人或者由审判员和人民陪审员共三人或者七人组成合议庭进行，但是基层人民法院适用简易程序、速裁程序的案件可以由审判员一人独任审判。"⟩
    "第183条第1至3款覆盖基层、中级、高级与最高四级人民法院的审判组织组成。"
    "各级法院审级组成须与各自法定人数和陪审员规则配对核验。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 183, "2"⟩, "高级人民法院审判第一审案件，应当由审判员三人至七人或者由审判员和人民陪审员共三人或者七人组成合议庭进行。"⟩ "高级人民法院一审组成。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 183, "3"⟩, "最高人民法院审判第一审案件，应当由审判员三人至七人组成合议庭进行。"⟩ "最高人民法院一审组成。"])
    [.basic, .intermediate, .high, .supreme]

/-- 第183条法院层级词项映射。 -/
@[legal_model] def art183CourtLevelTerms : LegalModel.EnumerationMapping art183CourtLevels :=
  art183CourtLevels.mapAtoms [
    ("基层人民法院", .basic),
    ("中级人民法院", .intermediate),
    ("高级人民法院", .high),
    ("最高人民法院", .supreme)
  ]

/-- 第183条法院层级中“最高人民法院”绑定至宪法既有登记机关身份 `supremeCourtOrgId`。 -/
@[legal_model, legal_organization_use] def art183CourtLevelOrgRefs :
    CnLaw.Organization.OrganizationReferences art183CourtLevelTerms :=
  art183CourtLevelTerms.orgRefs fun
    | .supreme => some (.organization CnLaw.Semantics.OrganizationAuthority.supremeCourtOrgId)
    | _ => none

/-- 第183条审判组织形式清单。 -/
@[legal_model] def art183PanelCompositions : LegalModel (List Art183PanelComposition) :=
  LegalModel.literal
    art183CourtLevels.reading.source
    "审判组织分为纯审判员合议庭、审判员与人民陪审员合议庭以及基层简易/速裁独任审判三种法定形式。"
    "具体审级是否允许陪审员或独任由 `art183TrialOrganizationValid` 核验。"
    [.judgesOnly, .judgesAndAssessors, .soleJudge]

/-- 第183条审判组织形式词项映射。 -/
@[legal_model] def art183PanelCompositionTerms :
    LegalModel.EnumerationMapping art183PanelCompositions :=
  art183PanelCompositions.mapAtoms [
    ("由审判员三人", .judgesOnly),
    ("由审判员和人民陪审员", .judgesAndAssessors),
    ("由审判员一人独任审判", .soleJudge)
  ]

/-- 第183条程序类别清单。 -/
@[legal_model] def art183ProcedureKinds : LegalModel (List Art183ProcedureKind) :=
  LegalModel.literal
    art183CourtLevels.reading.source
    "区分一审普通程序、一审简易或速裁程序与上诉抗诉二审程序三类审判组织场景。"
    "上诉抗诉案件另见第183条第4款。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 183, "4"⟩, "人民法院审判上诉和抗诉案件，由审判员三人或者五人组成合议庭进行。"⟩ "第183条第4款上诉抗诉合议庭。"])
    [.firstInstanceOrdinary, .firstInstanceSummaryOrExpedited, .secondInstanceAppealOrProtest]

/-- 第183条程序类别词项映射。 -/
@[legal_model] def art183ProcedureKindTerms :
    LegalModel.EnumerationMapping art183ProcedureKinds :=
  art183ProcedureKinds.mapAtoms [
    ("审判第一审案件", .firstInstanceOrdinary),
    ("适用简易程序、速裁程序的案件", .firstInstanceSummaryOrExpedited),
    ("审判上诉和抗诉案件", .secondInstanceAppealOrProtest)
  ]

/-- 第183条审判组织合法性核验输入。 -/
@[legal_model] structure Art183PanelFacts where
  level : Art183CourtLevel
  procedure : Art183ProcedureKind
  composition : Art183PanelComposition
  memberCount : Nat
  deriving DecidableEq, Repr

/-- 第183条第1–5款：各级法院一审与上诉抗诉案件审判组织组成及单数合议庭要求。 -/
@[legal_model] def art183TrialOrganizationValid :
    LegalModel (Art183PanelFacts → Bool) :=
  LegalModel.literal
    art183CourtLevels.reading.source
    "按审级、程序类别与组织形式精确核验法定人数：基层/中院一审为3人审判员或3/7人陪审合议庭（基层简易/速裁可1人独任）；高院一审为3/5/7人审判员或3/7人陪审合议庭；最高院一审为3/5/7人审判员；二审上诉抗诉为3/5人审判员；合议庭成员人数恒为单数。"
    "未核验简易程序可能判处超过三年有期徒刑必须组成合议庭的限制（另见第216条）。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 183, "2"⟩, "高级人民法院审判第一审案件，应当由审判员三人至七人或者由审判员和人民陪审员共三人或者七人组成合议庭进行。"⟩ "第2款。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 183, "3"⟩, "最高人民法院审判第一审案件，应当由审判员三人至七人组成合议庭进行。"⟩ "第3款。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 183, "4"⟩, "人民法院审判上诉和抗诉案件，由审判员三人或者五人组成合议庭进行。"⟩ "第4款。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 183, "5"⟩, "合议庭的成员人数应当是单数。"⟩ "第5款合议庭人数须为单数。"])
    (fun f =>
      match f.procedure with
      | .secondInstanceAppealOrProtest =>
        f.composition == .judgesOnly && (f.memberCount == 3 || f.memberCount == 5)
      | .firstInstanceSummaryOrExpedited =>
        match f.level, f.composition with
        | .basic, .soleJudge => f.memberCount == 1
        | .basic, .judgesOnly => f.memberCount == 3
        | .basic, .judgesAndAssessors => f.memberCount == 3 || f.memberCount == 7
        | _, _ => false
      | .firstInstanceOrdinary =>
        match f.level, f.composition with
        | .basic, .judgesOnly | .intermediate, .judgesOnly => f.memberCount == 3
        | .basic, .judgesAndAssessors | .intermediate, .judgesAndAssessors =>
          f.memberCount == 3 || f.memberCount == 7
        | .high, .judgesOnly =>
          f.memberCount == 3 || f.memberCount == 5 || f.memberCount == 7
        | .high, .judgesAndAssessors =>
          f.memberCount == 3 || f.memberCount == 7
        | .supreme, .judgesOnly =>
          f.memberCount == 3 || f.memberCount == 5 || f.memberCount == 7
        | _, _ => false)

/-- 第183条全称不变量：凡通过第183条审判组织合法性核验的组成，其人数必为单数且满足审级人数限制。 -/
theorem art183_valid_panel_always_odd (f : Art183PanelFacts)
    (h : art183TrialOrganizationValid.expected f = true) :
    f.memberCount % 2 = 1 := by
  rcases f with ⟨level, proc, comp, count⟩
  cases proc <;> cases level <;> cases comp <;>
    simp [art183TrialOrganizationValid] at h ⊢ <;> omega

/-- 第183条二审合议庭与独任审判互斥全称刻画。 -/
theorem art183_second_instance_and_sole_judge_iff (f : Art183PanelFacts) :
    (f.procedure = .secondInstanceAppealOrProtest →
      (art183TrialOrganizationValid.expected f = true ↔
        f.composition = .judgesOnly ∧ (f.memberCount = 3 ∨ f.memberCount = 5))) ∧
    (f.composition = .soleJudge →
      (art183TrialOrganizationValid.expected f = true ↔
        f.level = .basic ∧ f.procedure = .firstInstanceSummaryOrExpedited ∧ f.memberCount = 1)) := by
  constructor
  · intro hp
    simp [art183TrialOrganizationValid, hp]
  · intro hc
    cases hp : f.procedure <;> cases hl : f.level <;>
      simp [art183TrialOrganizationValid, hp, hl, hc]

/-- 第184条合议庭评议输入。 -/
@[legal_model] structure Art184DeliberationFacts where
  opinionDivergence : FactStatus
  followsMajorityOpinion : FactStatus
  minorityOpinionRecorded : FactStatus
  signedByPanelMembers : FactStatus
  deriving DecidableEq, Repr

/-- 第184条双输出：分歧时按多数决并记入少数意见合规、评议笔录由组成人员签名合规。 -/
@[legal_auxiliary "第184条评议规则双输出结构"]
structure Art184DeliberationOutcome where
  divergenceDecisionAndMinorityRecordCompliant : FactStatus
  minutesSignatureCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第184条：合议庭评议意见分歧按多数决定，少数意见应当写入笔录；评议笔录由合议庭组成人员签名。 -/
@[legal_model] def art184Deliberation :
    LegalModel (Art184DeliberationFacts → Art184DeliberationOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 184, "1"⟩, "合议庭进行评议的时候，如果意见分歧，应当按多数人的意见作出决定，但是少数人的意见应当写入笔录。评议笔录由合议庭的组成人员签名。"⟩
    "存在意见分歧时须同时满足按多数意见决定与少数意见写入笔录；无分歧时不受分歧多数决分支限制；评议笔录无论有无分歧均须合议庭组成人员签名。"
    "评议意见是否分歧与票数认定由外部事实核定。"
    (externalFacts := ["评议意见分歧、按多数意见决定、少数意见写入笔录、合议庭组成人员签名。"])
    (fun f =>
      let divOk := f.opinionDivergence.not.or (f.followsMajorityOpinion.and f.minorityOpinionRecorded)
      ⟨divOk, f.signedByPanelMembers⟩)

/-- 第184条全称充要刻画。 -/
theorem art184_deliberation_iff (f : Art184DeliberationFacts) :
    ((art184Deliberation.expected f).divergenceDecisionAndMinorityRecordCompliant = .established ↔
      f.opinionDivergence = .negated ∨
      (f.followsMajorityOpinion = .established ∧ f.minorityOpinionRecorded = .established)) ∧
    ((art184Deliberation.expected f).divergenceDecisionAndMinorityRecordCompliant = .negated ↔
      f.opinionDivergence = .established ∧
      (f.followsMajorityOpinion = .negated ∨ f.minorityOpinionRecorded = .negated)) ∧
    ((art184Deliberation.expected f).minutesSignatureCompliant = .established ↔
      f.signedByPanelMembers = .established) ∧
    ((art184Deliberation.expected f).minutesSignatureCompliant = .negated ↔
      f.signedByPanelMembers = .negated) := by
  simp [art184Deliberation, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-- 第185条提请审判委员会讨论决定输入。 -/
@[legal_model] structure Art185TrialCommitteeFacts where
  difficultComplexMajor : FactStatus
  panelFindsHardToDecide : FactStatus
  panelRequestedPresident : FactStatus
  presidentSubmittedToCommittee : FactStatus
  committeeMadeDecision : FactStatus
  deriving DecidableEq, Repr

/-- 第185条双输出：提请审委会程序合法成立、合议庭必须执行审委会决定。 -/
@[legal_auxiliary "第185条审委会提请与执行双输出结构"]
structure Art185TrialCommitteeOutcome where
  referralToTrialCommitteeValid : FactStatus
  panelMustExecuteCommitteeDecision : FactStatus
  deriving DecidableEq, Repr

/-- 第185条：疑难复杂重大案件合议庭难以决定时提请院长决定提交审判委员会讨论决定，审委会决定合议庭应当执行。 -/
@[legal_model] def art185TrialCommittee :
    LegalModel (Art185TrialCommitteeFacts → Art185TrialCommitteeOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 185, "1"⟩, "合议庭开庭审理并且评议后，应当作出判决。对于疑难、复杂、重大的案件，合议庭认为难以作出决定的，由合议庭提请院长决定提交审判委员会讨论决定。审判委员会的决定，合议庭应当执行。"⟩
    "提交审委会须具备疑难复杂重大、合议庭认为难以决定、合议庭提请院长、院长决定提交四要件；审委会作出决定后合议庭负有法定执行义务。"
    "限合议庭开庭审理并评议后的提请程序。"
    (externalFacts := ["疑难复杂重大案件、合议庭难以决定、合议庭提请院长、院长决定提交审委会、审委会作出决定。"])
    (fun f =>
      let ref := f.difficultComplexMajor.and
        (f.panelFindsHardToDecide.and (f.panelRequestedPresident.and f.presidentSubmittedToCommittee))
      ⟨ref, ref.and f.committeeMadeDecision⟩)

/-- 第185条全称充要刻画。 -/
theorem art185_trial_committee_iff (f : Art185TrialCommitteeFacts) :
    ((art185TrialCommittee.expected f).referralToTrialCommitteeValid = .established ↔
      f.difficultComplexMajor = .established ∧ f.panelFindsHardToDecide = .established ∧
      f.panelRequestedPresident = .established ∧ f.presidentSubmittedToCommittee = .established) ∧
    ((art185TrialCommittee.expected f).referralToTrialCommitteeValid = .negated ↔
      f.difficultComplexMajor = .negated ∨ f.panelFindsHardToDecide = .negated ∨
      f.panelRequestedPresident = .negated ∨ f.presidentSubmittedToCommittee = .negated) ∧
    ((art185TrialCommittee.expected f).panelMustExecuteCommitteeDecision = .established ↔
      f.difficultComplexMajor = .established ∧ f.panelFindsHardToDecide = .established ∧
      f.panelRequestedPresident = .established ∧ f.presidentSubmittedToCommittee = .established ∧
      f.committeeMadeDecision = .established) ∧
    ((art185TrialCommittee.expected f).panelMustExecuteCommitteeDecision = .negated ↔
      f.difficultComplexMajor = .negated ∨ f.panelFindsHardToDecide = .negated ∨
      f.panelRequestedPresident = .negated ∨ f.presidentSubmittedToCommittee = .negated ∨
      f.committeeMadeDecision = .negated) := by
  simp [art185TrialCommittee, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    and_assoc, or_assoc]

/-! ## 第186–190条：庭前审查、送达期限、公开审判、出庭支持公诉与开庭告知 -/

/-- 第186条：起诉书中有明确指控犯罪事实的，人民法院审查后应当决定开庭审判。 -/
@[legal_model] def art186DecideToOpenTrial :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 186, "1"⟩, "人民法院对提起公诉的案件进行审查后，对于起诉书中有明确的指控犯罪事实的，应当决定开庭审判。"⟩
    "提起公诉案件起诉书具有明确指控犯罪事实即触发决定开庭审判义务，庭前不作实体定罪预断。"
    "限公诉案件开庭审查门槛。"
    (externalFacts := ["属于提起公诉案件、起诉书有明确指控犯罪事实。"])
    (fun isPublicProsecution hasClearFacts => isPublicProsecution.and hasClearFacts)

/-- 第186条全称充要刻画。 -/
theorem art186_decide_open_trial_iff (p c : FactStatus) :
    (art186DecideToOpenTrial.expected p c = .established ↔ p = .established ∧ c = .established) ∧
    (art186DecideToOpenTrial.expected p c = .negated ↔ p = .negated ∨ c = .negated) := by
  simp [art186DecideToOpenTrial, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第187条开庭前送达、公告与庭前准备笔录输入。 -/
@[legal_model] structure Art187PreTrialNoticeFacts where
  indictmentDaysBeforeTrial : Option Nat
  summonsNoticeDaysBeforeTrial : Option Nat
  isOpenTrial : FactStatus
  announcementDaysBeforeTrial : Option Nat
  recordedAndSignedByJudgeAndClerk : FactStatus
  deriving DecidableEq, Repr

/-- 第187条四项输出：起诉书十日前送达合限、传票通知书三日前送达合限、公开审判三日前先期公告合限、上述活动笔录签名完备。 -/
@[legal_auxiliary "第187条开庭前通知与公告四输出结构"]
structure Art187PreTrialNoticeOutcome where
  indictmentServedAtLeast10DaysBefore : FactStatus
  summonsServedAtLeast3DaysBefore : FactStatus
  publicAnnouncementCompliant : FactStatus
  preTrialRecordSigned : FactStatus
  deriving DecidableEq, Repr

/-- 第187条第1–4款：起诉书副本至迟开庭十日前送达、庭前会议、传票通知书及公开审判先期公告至迟开庭三日前、活动写入笔录签名。 -/
@[legal_model] def art187PreTrialNotices :
    LegalModel (Art187PreTrialNoticeFacts → Art187PreTrialNoticeOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 187, "1"⟩, "人民法院决定开庭审判后，应当确定合议庭的组成人员，将人民检察院的起诉书副本至迟在开庭十日以前送达被告人及其辩护人。"⟩
    "起诉书副本须至迟开庭10日以前送达（≥10日），传票和通知书须至迟开庭3日以前送达（≥3日）；公开审判须在开庭3日以前先期公布案由、姓名与时间地点（不公开审判免公告）；全部活动须写入笔录并由审判人员和书记员签名。"
    "简易与速裁程序对本条送达期限的豁免另见第219条、第224条。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 187, "2"⟩, "在开庭以前，审判人员可以召集公诉人、当事人和辩护人、诉讼代理人，对回避、出庭证人名单、非法证据排除等与审判相关的问题，了解情况，听取意见。"⟩ "第2款庭前会议。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 187, "3"⟩, "人民法院确定开庭日期后，应当将开庭的时间、地点通知人民检察院，传唤当事人，通知辩护人、诉讼代理人、证人、鉴定人和翻译人员，传票和通知书至迟在开庭三日以前送达。公开审判的案件，应当在开庭三日以前先期公布案由、被告人姓名、开庭时间和地点。"⟩ "第3款三日前送达与先期公告。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 187, "4"⟩, "上述活动情形应当写入笔录，由审判人员和书记员签名。"⟩ "第4款笔录签名。"])
    (externalFacts := ["起诉书副本提前送达日数、传票通知书提前送达日数、是否公开审判、先期公告提前日数、笔录由审判人员和书记员签名。"])
    (fun f =>
      ⟨atLeast 10 f.indictmentDaysBeforeTrial,
       atLeast 3 f.summonsNoticeDaysBeforeTrial,
       f.isOpenTrial.not.or (atLeast 3 f.announcementDaysBeforeTrial),
       f.recordedAndSignedByJudgeAndClerk⟩)

/-- 第187条全称充要刻画。 -/
theorem art187_pretrial_notices_iff (f : Art187PreTrialNoticeFacts) :
    ((art187PreTrialNotices.expected f).indictmentServedAtLeast10DaysBefore = .established ↔
      ∃ d, f.indictmentDaysBeforeTrial = some d ∧ 10 ≤ d) ∧
    ((art187PreTrialNotices.expected f).indictmentServedAtLeast10DaysBefore = .negated ↔
      ∃ d, f.indictmentDaysBeforeTrial = some d ∧ d < 10) ∧
    ((art187PreTrialNotices.expected f).summonsServedAtLeast3DaysBefore = .established ↔
      ∃ d, f.summonsNoticeDaysBeforeTrial = some d ∧ 3 ≤ d) ∧
    ((art187PreTrialNotices.expected f).summonsServedAtLeast3DaysBefore = .negated ↔
      ∃ d, f.summonsNoticeDaysBeforeTrial = some d ∧ d < 3) ∧
    ((art187PreTrialNotices.expected f).publicAnnouncementCompliant = .established ↔
      f.isOpenTrial = .negated ∨ ∃ d, f.announcementDaysBeforeTrial = some d ∧ 3 ≤ d) ∧
    ((art187PreTrialNotices.expected f).publicAnnouncementCompliant = .negated ↔
      f.isOpenTrial = .established ∧ ∃ d, f.announcementDaysBeforeTrial = some d ∧ d < 3) ∧
    ((art187PreTrialNotices.expected f).preTrialRecordSigned = .established ↔
      f.recordedAndSignedByJudgeAndClerk = .established) ∧
    ((art187PreTrialNotices.expected f).preTrialRecordSigned = .negated ↔
      f.recordedAndSignedByJudgeAndClerk = .negated) := by
  simp [art187PreTrialNotices, atLeast_eq_established_iff, atLeast_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-- 第188条公开审判与不公开例外输入。 -/
@[legal_model] structure Art188PublicTrialFacts where
  involvesStateSecrets : FactStatus
  involvesPersonalPrivacy : FactStatus
  involvesTradeSecrets : FactStatus
  partyAppliedClosedForTradeSecrets : FactStatus
  trialActuallyClosed : FactStatus
  deriving DecidableEq, Repr

/-- 第188条三项输出：必须不公开审理、可以依申请不公开审理、不公开审理时应当当庭宣布理由。 -/
@[legal_auxiliary "第188条公开审判与例外三输出结构"]
structure Art188PublicTrialOutcome where
  mustCloseTrial : FactStatus
  mayCloseOnApplication : FactStatus
  mustAnnounceClosedReasonInCourt : FactStatus
  deriving DecidableEq, Repr

/-- 第188条第1、2款：公开审判原则、国家秘密/个人隐私强制不公开、商业秘密依申请可以不公开、不公开审理当庭宣布理由。 -/
@[legal_model] def art188PublicTrial :
    LegalModel (Art188PublicTrialFacts → Art188PublicTrialOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 188, "1"⟩, "人民法院审判第一审案件应当公开进行。但是有关国家秘密或者个人隐私的案件，不公开审理；涉及商业秘密的案件，当事人申请不公开审理的，可以不公开审理。"⟩
    "国家秘密或个人隐私案件强制不公开；商业秘密案件须当事人申请方可不公开；凡不公开审理均须当庭宣布不公开理由。"
    "未成年人不满十八周岁案件强制不公开另见第285条。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 188, "2"⟩, "不公开审理的案件，应当当庭宣布不公开审理的理由。"⟩ "第2款当庭宣布不公开理由。"])
    (externalFacts := ["涉及国家秘密、涉及个人隐私、涉及商业秘密、当事人申请不公开审理、实际采取不公开审理。"])
    (fun f =>
      ⟨f.involvesStateSecrets.or f.involvesPersonalPrivacy,
       f.involvesTradeSecrets.and f.partyAppliedClosedForTradeSecrets,
       f.trialActuallyClosed⟩)

/-- 第188条全称充要刻画。 -/
theorem art188_public_trial_iff (f : Art188PublicTrialFacts) :
    ((art188PublicTrial.expected f).mustCloseTrial = .established ↔
      f.involvesStateSecrets = .established ∨ f.involvesPersonalPrivacy = .established) ∧
    ((art188PublicTrial.expected f).mustCloseTrial = .negated ↔
      f.involvesStateSecrets = .negated ∧ f.involvesPersonalPrivacy = .negated) ∧
    ((art188PublicTrial.expected f).mayCloseOnApplication = .established ↔
      f.involvesTradeSecrets = .established ∧ f.partyAppliedClosedForTradeSecrets = .established) ∧
    ((art188PublicTrial.expected f).mayCloseOnApplication = .negated ↔
      f.involvesTradeSecrets = .negated ∨ f.partyAppliedClosedForTradeSecrets = .negated) ∧
    ((art188PublicTrial.expected f).mustAnnounceClosedReasonInCourt = .established ↔
      f.trialActuallyClosed = .established) ∧
    ((art188PublicTrial.expected f).mustAnnounceClosedReasonInCourt = .negated ↔
      f.trialActuallyClosed = .negated) := by
  simp [art188PublicTrial, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 第189条：人民法院审判公诉案件，人民检察院应当派员出席法庭支持公诉。 -/
@[legal_model] def art189ProsecutorCourtAttendance :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 189, "1"⟩, "人民法院审判公诉案件，人民检察院应当派员出席法庭支持公诉。"⟩
    "公诉案件开庭审理时人民检察院派员出庭支持公诉为法定必经程序义务。"
    "限公诉案件，自诉案件不适用。"
    (externalFacts := ["属于公诉案件审理、人民检察院已派员出席法庭支持公诉。"])
    (fun isPublicProsecution prosecutorAppeared =>
      isPublicProsecution.not.or prosecutorAppeared)

/-- 第189条全称充要刻画。 -/
theorem art189_prosecutor_attendance_iff (p a : FactStatus) :
    (art189ProsecutorCourtAttendance.expected p a = .established ↔
      p = .negated ∨ a = .established) ∧
    (art189ProsecutorCourtAttendance.expected p a = .negated ↔
      p = .established ∧ a = .negated) := by
  simp [art189ProsecutorCourtAttendance, or_eq_established_iff, FactStatus.or_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-- 第190条开庭查明、权利告知与认罪认罚庭审审查输入。 -/
@[legal_model] structure Art190OpeningProcedureFacts where
  partiesCheckedAndRosterAnnounced : FactStatus
  recusalAndDefenseRightsNotified : FactStatus
  defendantPleaLeniency : FactStatus
  pleaRightsAndRulesNotified : FactStatus
  voluntarinessAndRecognizanceReviewed : FactStatus
  deriving DecidableEq, Repr

/-- 第190条双输出：开庭一般告知程序完备、认罪认罚专项告知与自愿性/真实性合法性审查完备。 -/
@[legal_auxiliary "第190条开庭告知与认罪认罚审查双输出结构"]
structure Art190OpeningProcedureOutcome where
  generalOpeningCompliant : FactStatus
  pleaLeniencyReviewCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第190条第1、2款：开庭查明到庭与名单宣布、回避与辩护权告知、认罪认罚自愿性及具结书真实性合法性审查。 -/
@[legal_model] def art190OpeningProcedure :
    LegalModel (Art190OpeningProcedureFacts → Art190OpeningProcedureOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 190, "1"⟩, "开庭的时候，审判长查明当事人是否到庭，宣布案由；宣布合议庭的组成人员、书记员、公诉人、辩护人、诉讼代理人、鉴定人和翻译人员的名单；告知当事人有权对合议庭组成人员、书记员、公诉人、鉴定人和翻译人员申请回避；告知被告人享有辩护权利。"⟩
    "一般开庭须完成到庭查明、名单宣布、回避权与辩护权告知；若被告人认罪认罚，进一步须告知认罪认罚规定并审查自愿性与具结书真实性合法性。"
    "非认罪认罚案件不触发第二款专项审查义务。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 190, "2"⟩, "被告人认罪认罚的，审判长应当告知被告人享有的诉讼权利和认罪认罚的法律规定，审查认罪认罚的自愿性和认罪认罚具结书内容的真实性、合法性。"⟩
        "第190条第2款认罪认罚庭审审查义务。"])
    (externalFacts := ["查明到庭并宣布案由名单、告知回避权与辩护权、被告人认罪认罚、告知认罪认罚权利规定、审查自愿性及具结书真实性合法性。"])
    (fun f =>
      ⟨f.partiesCheckedAndRosterAnnounced.and f.recusalAndDefenseRightsNotified,
       f.defendantPleaLeniency.not.or
         (f.pleaRightsAndRulesNotified.and f.voluntarinessAndRecognizanceReviewed)⟩)

/-- 第190条全称充要刻画。 -/
theorem art190_opening_procedure_iff (f : Art190OpeningProcedureFacts) :
    ((art190OpeningProcedure.expected f).generalOpeningCompliant = .established ↔
      f.partiesCheckedAndRosterAnnounced = .established ∧ f.recusalAndDefenseRightsNotified = .established) ∧
    ((art190OpeningProcedure.expected f).generalOpeningCompliant = .negated ↔
      f.partiesCheckedAndRosterAnnounced = .negated ∨ f.recusalAndDefenseRightsNotified = .negated) ∧
    ((art190OpeningProcedure.expected f).pleaLeniencyReviewCompliant = .established ↔
      f.defendantPleaLeniency = .negated ∨
      (f.pleaRightsAndRulesNotified = .established ∧ f.voluntarinessAndRecognizanceReviewed = .established)) ∧
    ((art190OpeningProcedure.expected f).pleaLeniencyReviewCompliant = .negated ↔
      f.defendantPleaLeniency = .established ∧
      (f.pleaRightsAndRulesNotified = .negated ∨ f.voluntarinessAndRecognizanceReviewed = .negated)) := by
  simp [art190OpeningProcedure, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-! ## 第191–196条：起诉书宣读、证人鉴定人出庭、强制到庭豁免与庭外核实证据 -/

/-- 第191条宣读起诉书后陈述、讯问与许可发问输入。 -/
@[legal_model] structure Art191IndictmentQuestioningFacts where
  indictmentReadInCourt : FactStatus
  presidingJudgePermitted : FactStatus
  deriving DecidableEq, Repr

/-- 第191条双输出：宣读起诉书后被告人被害人可陈述且公诉人可讯问、经审判长许可被害人/附民原告/辩护人/诉讼代理人可向被告人发问。 -/
@[legal_auxiliary "第191条陈述讯问与发问双输出结构"]
structure Art191IndictmentQuestioningOutcome where
  statementsAndProsecutorInterrogationUnlocked : FactStatus
  partyAndCounselQuestioningPermitted : FactStatus
  deriving DecidableEq, Repr

/-- 第191条第1–3款：宣读起诉书后的陈述讯问顺位及经审判长许可向被告人发问。 -/
@[legal_model] def art191IndictmentQuestioning :
    LegalModel (Art191IndictmentQuestioningFacts → Art191IndictmentQuestioningOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 191, "1"⟩, "公诉人在法庭上宣读起诉书后，被告人、被害人可以就起诉书指控的犯罪进行陈述，公诉人可以讯问被告人。"⟩
    "公诉人宣读起诉书是陈述与公诉人讯问的法定前置；被害人、附民原告人、辩护人、诉讼代理人向被告人发问须额外经审判长许可。"
    "审判人员讯问权见第3款，不以审判长另行许可为前提。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 191, "2"⟩, "被害人、附带民事诉讼的原告人和辩护人、诉讼代理人，经审判长许可，可以向被告人发问。"⟩ "第2款经许可发问。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 191, "3"⟩, "审判人员可以讯问被告人。"⟩ "第3款审判人员讯问权。"])
    (externalFacts := ["公诉人已当庭宣读起诉书、审判长已许可发问。"])
    (fun f => ⟨f.indictmentReadInCourt, f.indictmentReadInCourt.and f.presidingJudgePermitted⟩)

/-- 第191条全称充要刻画。 -/
theorem art191_indictment_questioning_iff (f : Art191IndictmentQuestioningFacts) :
    ((art191IndictmentQuestioning.expected f).statementsAndProsecutorInterrogationUnlocked = .established ↔
      f.indictmentReadInCourt = .established) ∧
    ((art191IndictmentQuestioning.expected f).statementsAndProsecutorInterrogationUnlocked = .negated ↔
      f.indictmentReadInCourt = .negated) ∧
    ((art191IndictmentQuestioning.expected f).partyAndCounselQuestioningPermitted = .established ↔
      f.indictmentReadInCourt = .established ∧ f.presidingJudgePermitted = .established) ∧
    ((art191IndictmentQuestioning.expected f).partyAndCounselQuestioningPermitted = .negated ↔
      f.indictmentReadInCourt = .negated ∨ f.presidingJudgePermitted = .negated) := by
  simp [art191IndictmentQuestioning, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第192条证人、目击职务警察及鉴定人出庭作证输入。 -/
@[legal_model] structure Art192WitnessExpertFacts where
  objectionToTestimony : FactStatus
  materialImpactOnConvictionOrSentence : FactStatus
  courtDeemsWitnessNecessary : FactStatus
  objectionToExpertOpinion : FactStatus
  courtDeemsExpertNecessary : FactStatus
  courtNotifiedExpert : FactStatus
  expertRefusedToAttend : FactStatus
  deriving DecidableEq, Repr

/-- 第192条三项输出：证人（含目击职务警察）应当出庭、鉴定人应当出庭、鉴定意见依法不得作为定案根据。 -/
@[legal_auxiliary "第192条证人与鉴定人出庭三输出结构"]
structure Art192WitnessExpertOutcome where
  witnessMustAttend : FactStatus
  expertMustAttend : FactStatus
  expertOpinionExcludedFromBasis : FactStatus
  deriving DecidableEq, Repr

/-- 第192条第1–3款：证人（含执行职务目击警察）三要件强制出庭、鉴定人二要件强制出庭及拒不出庭鉴定意见排除规则。 -/
@[legal_model] def art192WitnessAndExpertAttendance :
    LegalModel (Art192WitnessExpertFacts → Art192WitnessExpertOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 192, "1"⟩, "公诉人、当事人或者辩护人、诉讼代理人对证人证言有异议，且该证人证言对案件定罪量刑有重大影响，人民法院认为证人有必要出庭作证的，证人应当出庭作证。"⟩
    "证人（含执行职务目击犯罪的人民警察）出庭须同时具备有异议、对定罪量刑有重大影响、法院认为有必要三要件；鉴定人出庭须有异议且法院认为有必要；经通知拒不出庭的，鉴定意见不得作为定案根据。"
    "三项法律效果分列，防止混淆证人出庭与鉴定人出庭要件。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 192, "2"⟩, "人民警察就其执行职务时目击的犯罪情况作为证人出庭作证，适用前款规定。"⟩ "第2款人民警察目击作证准用第1款。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 192, "3"⟩, "公诉人、当事人或者辩护人、诉讼代理人对鉴定意见有异议，人民法院认为鉴定人有必要出庭的，鉴定人应当出庭作证。经人民法院通知，鉴定人拒不出庭作证的，鉴定意见不得作为定案的根据。"⟩
        "第3款鉴定人出庭及拒不出庭排除规则。"])
    (externalFacts := ["对证言有异议、对定罪量刑有重大影响、法院认为证人有必要出庭、对鉴定意见有异议、法院认为鉴定人有必要出庭、经法院通知、鉴定人拒不出庭。"])
    (fun f =>
      let w := f.objectionToTestimony.and (f.materialImpactOnConvictionOrSentence.and f.courtDeemsWitnessNecessary)
      let e := f.objectionToExpertOpinion.and f.courtDeemsExpertNecessary
      let excl := f.courtNotifiedExpert.and f.expertRefusedToAttend
      ⟨w, e, excl⟩)

/-- 第192条全称充要刻画。 -/
theorem art192_witness_expert_attendance_iff (f : Art192WitnessExpertFacts) :
    ((art192WitnessAndExpertAttendance.expected f).witnessMustAttend = .established ↔
      f.objectionToTestimony = .established ∧ f.materialImpactOnConvictionOrSentence = .established ∧
      f.courtDeemsWitnessNecessary = .established) ∧
    ((art192WitnessAndExpertAttendance.expected f).witnessMustAttend = .negated ↔
      f.objectionToTestimony = .negated ∨ f.materialImpactOnConvictionOrSentence = .negated ∨
      f.courtDeemsWitnessNecessary = .negated) ∧
    ((art192WitnessAndExpertAttendance.expected f).expertMustAttend = .established ↔
      f.objectionToExpertOpinion = .established ∧ f.courtDeemsExpertNecessary = .established) ∧
    ((art192WitnessAndExpertAttendance.expected f).expertMustAttend = .negated ↔
      f.objectionToExpertOpinion = .negated ∨ f.courtDeemsExpertNecessary = .negated) ∧
    ((art192WitnessAndExpertAttendance.expected f).expertOpinionExcludedFromBasis = .established ↔
      f.courtNotifiedExpert = .established ∧ f.expertRefusedToAttend = .established) ∧
    ((art192WitnessAndExpertAttendance.expected f).expertOpinionExcludedFromBasis = .negated ↔
      f.courtNotifiedExpert = .negated ∨ f.expertRefusedToAttend = .negated) := by
  simp [art192WitnessAndExpertAttendance, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第193条第1款免予强制到庭的三类近亲属身份。 -/
@[legal_model, legal_non_action] inductive Art193CompulsionExemption where
  | spouse
  | parent
  | child
  deriving DecidableEq, Repr

/-- 第193条第1款免予强制到庭亲属清单。 -/
@[legal_model] def art193CompulsionExemptions : LegalModel (List Art193CompulsionExemption) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 193, "1"⟩, "经人民法院通知，证人没有正当理由不出庭作证的，人民法院可以强制其到庭，但是被告人的配偶、父母、子女除外。"⟩
    "仅被告人的配偶、父母、子女豁免强制到庭，不得任意扩充至其他亲属。"
    "豁免强制到庭不当然豁免出庭后拒不作证的训诫规则。"
    [.spouse, .parent, .child]

/-- 第193条第1款豁免亲属词项映射。 -/
@[legal_model] def art193CompulsionExemptionTerms :
    LegalModel.EnumerationMapping art193CompulsionExemptions :=
  art193CompulsionExemptions.mapAtoms [
    ("配偶", .spouse),
    ("父母", .parent),
    ("子女", .child)
  ]

/-- 第193条强制证人到庭与十日以下拘留制裁输入。 -/
@[legal_model] structure Art193WitnessCompulsionFacts where
  notifiedByCourt : FactStatus
  noJustifiableReason : FactStatus
  failedToAttend : FactStatus
  refusedToTestifyInCourt : FactStatus
  exemptRelation : Art193CompulsionExemption → FactStatus
  seriousCircumstance : FactStatus
  presidentApproved : FactStatus
  detentionDays : Option Nat

/-- 第193条四项输出：可强制到庭、应予训诫、可处十日以下拘留（含期限合限）、复议不停止执行（对拘留决定不服）。 -/
@[legal_auxiliary "第193条证人强制到庭与制裁四输出结构"]
structure Art193WitnessCompulsionOutcome where
  mayCompelAttendance : FactStatus
  mustReprimand : FactStatus
  detentionWithin10DaysAuthorized : FactStatus
  reconsiderationDoesNotSuspendExecution : FactStatus
  deriving DecidableEq, Repr

/-- 第193条第1、2款：证人无正当理由不出庭强制到庭（配偶父母子女除外）、训诫、院长批准十日以下拘留及复议不停止执行。 -/
@[legal_model] def art193WitnessCompulsionAndSanction :
    LegalModel (Art193WitnessCompulsionFacts → Art193WitnessCompulsionOutcome) :=
  LegalModel.literal
    art193CompulsionExemptions.reading.source
    "强制到庭须经通知、无正当理由、不出庭且排除配偶/父母/子女三类豁免；无正当理由拒绝出庭或出庭后拒绝作证应予训诫，情节严重经院长批准可处10日以下拘留（≤10日），复议期间不停止执行。"
    "亲属豁免三态待证时不强制判定可以强制到庭。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 193, "2"⟩, "证人没有正当理由拒绝出庭或者出庭后拒绝作证的，予以训诫，情节严重的，经院长批准，处以十日以下的拘留。被处罚人对拘留决定不服的，可以向上一级人民法院申请复议。复议期间不停止执行。"⟩
        "第193条第2款训诫、十日以下拘留及复议不停止执行。"])
    (externalFacts := ["经法院通知、无正当理由、不出庭、出庭后拒绝作证、系配偶/父母/子女、情节严重、院长批准、拘留日数。"])
    (fun f =>
      let exempt := anyStatus (art193CompulsionExemptions.expected.map f.exemptRelation)
      let compel := f.notifiedByCourt.and (f.noJustifiableReason.and (f.failedToAttend.and exempt.not))
      let misconduct := f.noJustifiableReason.and (f.failedToAttend.or f.refusedToTestifyInCourt)
      let detain := misconduct.and
        (f.seriousCircumstance.and (f.presidentApproved.and (withinLimit 10 f.detentionDays)))
      ⟨compel, misconduct, detain, detain⟩)

/-- 第193条全称充要刻画。 -/
theorem art193_witness_compulsion_iff (f : Art193WitnessCompulsionFacts) :
    ((art193WitnessCompulsionAndSanction.expected f).mayCompelAttendance = .established ↔
      f.notifiedByCourt = .established ∧ f.noJustifiableReason = .established ∧
      f.failedToAttend = .established ∧
      f.exemptRelation .spouse = .negated ∧ f.exemptRelation .parent = .negated ∧
      f.exemptRelation .child = .negated) ∧
    ((art193WitnessCompulsionAndSanction.expected f).mayCompelAttendance = .negated ↔
      f.notifiedByCourt = .negated ∨ f.noJustifiableReason = .negated ∨
      f.failedToAttend = .negated ∨
      f.exemptRelation .spouse = .established ∨ f.exemptRelation .parent = .established ∨
      f.exemptRelation .child = .established) ∧
    ((art193WitnessCompulsionAndSanction.expected f).mustReprimand = .established ↔
      f.noJustifiableReason = .established ∧
      (f.failedToAttend = .established ∨ f.refusedToTestifyInCourt = .established)) ∧
    ((art193WitnessCompulsionAndSanction.expected f).mustReprimand = .negated ↔
      f.noJustifiableReason = .negated ∨
      (f.failedToAttend = .negated ∧ f.refusedToTestifyInCourt = .negated)) ∧
    ((art193WitnessCompulsionAndSanction.expected f).detentionWithin10DaysAuthorized = .established ↔
      f.noJustifiableReason = .established ∧
      (f.failedToAttend = .established ∨ f.refusedToTestifyInCourt = .established) ∧
      f.seriousCircumstance = .established ∧ f.presidentApproved = .established ∧
      ∃ d, f.detentionDays = some d ∧ d ≤ 10) ∧
    ((art193WitnessCompulsionAndSanction.expected f).detentionWithin10DaysAuthorized = .negated ↔
      f.noJustifiableReason = .negated ∨
      (f.failedToAttend = .negated ∧ f.refusedToTestifyInCourt = .negated) ∨
      f.seriousCircumstance = .negated ∨ f.presidentApproved = .negated ∨
      ∃ d, f.detentionDays = some d ∧ 10 < d) := by
  simp [art193WitnessCompulsionAndSanction, art193CompulsionExemptions, anyStatus,
    FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff,
    withinLimit_eq_established_iff, withinLimit_eq_negated_iff, and_assoc, or_assoc]

/-- 第194条证人告知、发问许可与无关发问制止输入。 -/
@[legal_model] structure Art194WitnessExaminationFacts where
  witnessTestifying : FactStatus
  perjuryWarningGiven : FactStatus
  presidingJudgePermittedQuestion : FactStatus
  questionIrrelevantToCase : FactStatus
  deriving DecidableEq, Repr

/-- 第194条三项输出：作证前如实作证及伪证责任告知完备、经许可对证人鉴定人发问成立、发问与案无关应当制止。 -/
@[legal_auxiliary "第194条询问证人鉴定人三输出结构"]
structure Art194WitnessExaminationOutcome where
  perjuryWarningCompliant : FactStatus
  partyQuestioningPermitted : FactStatus
  mustStopIrrelevantQuestion : FactStatus
  deriving DecidableEq, Repr

/-- 第194条第1、2款：证人伪证责任告知、经审判长许可发问及无关内容制止。 -/
@[legal_model] def art194WitnessExamination :
    LegalModel (Art194WitnessExaminationFacts → Art194WitnessExaminationOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 194, "1"⟩, "证人作证，审判人员应当告知他要如实地提供证言和有意作伪证或者隐匿罪证要负的法律责任。公诉人、当事人和辩护人、诉讼代理人经审判长许可，可以对证人、鉴定人发问。审判长认为发问的内容与案件无关的时候，应当制止。"⟩
    "证人作证须完成伪证法律责任告知；控辩双方发问须经审判长许可；发问内容与案件无关时审判长负有制止义务。"
    "审判人员自行询问见第2款，不受审判长另行许可限制。"
    (supporting := [.related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 194, "2"⟩, "审判人员可以询问证人、鉴定人。"⟩ "第2款审判人员询问权。"])
    (externalFacts := ["证人作证、已告知伪证法律责任、审判长许可发问、发问内容与案件无关。"])
    (fun f =>
      ⟨f.witnessTestifying.not.or f.perjuryWarningGiven,
       f.presidingJudgePermittedQuestion,
       f.questionIrrelevantToCase⟩)

/-- 第194条全称充要刻画。 -/
theorem art194_witness_examination_iff (f : Art194WitnessExaminationFacts) :
    ((art194WitnessExamination.expected f).perjuryWarningCompliant = .established ↔
      f.witnessTestifying = .negated ∨ f.perjuryWarningGiven = .established) ∧
    ((art194WitnessExamination.expected f).perjuryWarningCompliant = .negated ↔
      f.witnessTestifying = .established ∧ f.perjuryWarningGiven = .negated) ∧
    ((art194WitnessExamination.expected f).partyQuestioningPermitted = .established ↔
      f.presidingJudgePermittedQuestion = .established) ∧
    ((art194WitnessExamination.expected f).partyQuestioningPermitted = .negated ↔
      f.presidingJudgePermittedQuestion = .negated) ∧
    ((art194WitnessExamination.expected f).mustStopIrrelevantQuestion = .established ↔
      f.questionIrrelevantToCase = .established) ∧
    ((art194WitnessExamination.expected f).mustStopIrrelevantQuestion = .negated ↔
      f.questionIrrelevantToCase = .negated) := by
  simp [art194WitnessExamination, or_eq_established_iff, FactStatus.or_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-- 第195条当庭出示物证、宣读文书证据与听取质证意见输入。 -/
@[legal_model] structure Art195EvidencePresentationFacts where
  physicalEvidenceShownForId : FactStatus
  absentTestimonyAndDocsReadInCourt : FactStatus
  opinionsOfAllSidesHeard : FactStatus
  deriving DecidableEq, Repr

/-- 第195条：物证当庭出示辨认、未到庭证言及鉴定/勘验等文书当庭宣读、审判人员听取各方质证意见。 -/
@[legal_model] def art195EvidencePresentation :
    LegalModel (Art195EvidencePresentationFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 195, "1"⟩, "公诉人、辩护人应当向法庭出示物证，让当事人辨认，对未到庭的证人的证言笔录、鉴定人的鉴定意见、勘验笔录和其他作为证据的文书，应当当庭宣读。审判人员应当听取公诉人、当事人和辩护人、诉讼代理人的意见。"⟩
    "物证出示辨认、书面证据当庭宣读与听取各方质证意见三要件合取构成本条举证质证合规标准。"
    "无物证或无书面证据场景以对应前提取 `.established`（无应出示未出示事项）或分别核验。"
    (externalFacts := ["物证已当庭出示并由当事人辨认、未到庭证言及鉴定勘验文书已当庭宣读、已听取各方意见。"])
    (fun f =>
      f.physicalEvidenceShownForId.and (f.absentTestimonyAndDocsReadInCourt.and f.opinionsOfAllSidesHeard))

/-- 第195条全称充要刻画。 -/
theorem art195_evidence_presentation_iff (f : Art195EvidencePresentationFacts) :
    (art195EvidencePresentation.expected f = .established ↔
      f.physicalEvidenceShownForId = .established ∧
      f.absentTestimonyAndDocsReadInCourt = .established ∧
      f.opinionsOfAllSidesHeard = .established) ∧
    (art195EvidencePresentation.expected f = .negated ↔
      f.physicalEvidenceShownForId = .negated ∨
      f.absentTestimonyAndDocsReadInCourt = .negated ∨
      f.opinionsOfAllSidesHeard = .negated) := by
  simp [art195EvidencePresentation, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第196条第2款明列的人民法院庭外调查核实证据七项法定手段。 -/
@[legal_model, legal_non_action] inductive Art196VerificationMeasure where
  | siteInspection
  | examination
  | sealing
  | seizure
  | appraisal
  | inquiry
  | freezing
  deriving DecidableEq, Repr

/-- 第196条第2款庭外核实证据手段清单。 -/
@[legal_model] def art196VerificationMeasures : LegalModel (List Art196VerificationMeasure) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 196, "2"⟩, "人民法院调查核实证据，可以进行勘验、检查、查封、扣押、鉴定和查询、冻结。"⟩
    "人民法院调查核实证据依法可行使勘验、检查、查封、扣押、鉴定、查询、冻结七项措施。"
    "本条未授权人民法院采取搜查等侦查专属强制手段。"
    [.siteInspection, .examination, .sealing, .seizure, .appraisal, .inquiry, .freezing]

/-- 第196条第2款七项手段词项映射。 -/
@[legal_model] def art196VerificationMeasureTerms :
    LegalModel.EnumerationMapping art196VerificationMeasures :=
  art196VerificationMeasures.mapAtoms [
    ("勘验", .siteInspection),
    ("检查", .examination),
    ("查封", .sealing),
    ("扣押", .seizure),
    ("鉴定", .appraisal),
    ("查询", .inquiry),
    ("冻结", .freezing)
  ]

/-- 第196条第1、2款：合议庭对证据有疑问可宣布休庭核实，并可行使七项法定调查核实手段。 -/
@[legal_model] def art196CourtEvidenceVerification :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 196, "1"⟩, "法庭审理过程中，合议庭对证据有疑问的，可以宣布休庭，对证据进行调查核实。"⟩
    "庭审中合议庭对证据有疑问可宣布休庭核实，并相应触发第2款七项核实手段权限。"
    "限法庭审理过程中；具体单项查封扣押冻结另须遵循财产保全程序规范。"
    (supporting := [.related art196VerificationMeasures.reading.source "第196条第2款七项核实手段。"])
    (externalFacts := ["处于法庭审理过程中、合议庭对证据有疑问。"])
    (fun duringTrial panelDoubtsEvidence =>
      let ok := duringTrial.and panelDoubtsEvidence
      (ok, ok))

/-- 第196条全称充要刻画。 -/
theorem art196_evidence_verification_iff (t d : FactStatus) :
    ((art196CourtEvidenceVerification.expected t d).1 = .established ↔
      t = .established ∧ d = .established) ∧
    ((art196CourtEvidenceVerification.expected t d).1 = .negated ↔
      t = .negated ∨ d = .negated) ∧
    ((art196CourtEvidenceVerification.expected t d).2 = .established ↔
      t = .established ∧ d = .established) ∧
    ((art196CourtEvidenceVerification.expected t d).2 = .negated ↔
      t = .negated ∨ d = .negated) := by
  simp [art196CourtEvidenceVerification, FactStatus.and_eq_established_iff, and_eq_negated_iff]

end CnLaw.Semantics.Procedural.CriminalProcedurePart2.TrialOrgAndPreTrial
