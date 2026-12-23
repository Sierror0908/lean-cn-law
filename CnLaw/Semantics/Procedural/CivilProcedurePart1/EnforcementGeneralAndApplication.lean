import CnLaw.Semantics.Procedural.CivilProcedurePart1.Common

/-!
# 《中华人民共和国民事诉讼法》（2023 年修正）第十九章与第二十章（执行一般规定与执行申请）语义模型

本模块覆盖《中华人民共和国民事诉讼法》（`cn_09_003`，2023-09-01 修正，2024-01-01 施行）第三编第十九章与
第二十章全部 18 条条款（第 235 条至第 252 条）：
- **第十九章（一般规定，第 235–246 条）**：执行管辖分工、执行行为异议（15 日审查/10 日复议）、超六个月未执行向上级院申请执行、
  案外人执行标的异议（15 日审查/15 日执行异议之诉）、执行员出示证件与笔录、委托执行（15 日开始/30 日函告）、
  执行和解与恢复执行、执行担保与暂缓执行、被执行人死亡/终止承受、执行回转、调解书执行准用与检察执行监督；
- **第二十章（执行的申请和移送，第 247–252 条）**：申请执行与移送执行边界、国内仲裁裁决六项不予执行事由及社会公共利益条款、
  公证债权文书执行与确有错误不予执行、二年公历申请执行时效与三类起算点、执行通知与立即采取强制措施、以及前一年公历财产报告义务与拒报/虚报惩戒。
-/

namespace CnLaw.Semantics.Procedural.CivilProcedurePart2.EnforcementGeneralAndApplication

open CnLaw CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.Procedural.CivilProcedurePart2

/-! ## 第 235 条：执行管辖 -/

/-- 第 235 条：执行管辖法院输入。 -/
@[legal_model] structure Art235Facts where
  isEffectiveCivilOrCriminalPropertyDecision : FactStatus
  filedAtFirstInstanceCourt : FactStatus
  filedAtSameLevelPropertyLocationCourt : FactStatus
  isOtherStatutoryEnforceableInstrument : FactStatus
  filedAtDebtorDomicileCourt : FactStatus
  filedAtPropertyLocationCourt : FactStatus
  deriving DecidableEq, Repr

/-- 第 235 条输出：裁判文书执行管辖、其他法律文书执行管辖与总管辖合规。 -/
@[legal_model] structure Art235Outcome where
  courtDecisionJurisdictionOk : FactStatus
  otherInstrumentJurisdictionOk : FactStatus
  jurisdictionProper : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art235EnforcementJurisdiction : LegalModel (Art235Facts → Art235Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 235) "1-2"
      "发生法律效力的民事判决、裁定，以及刑事判决、裁定中的财产部分，由第一审人民法院或者与第一审人民法院同级的被执行的财产所在地人民法院执行。\n法律规定由人民法院执行的其他法律文书，由被执行人住所地或者被执行的财产所在地人民法院执行。")
    "生效民事裁判及刑事裁判财产部分由一审法院或与一审同级的财产所在地法院执行；其他法定执行文书由被执行人住所地或财产所在地法院执行。"
    "对第1款裁判文书的财产所在地管辖须满足与第一审人民法院同级的级别要求。"
    (fun f =>
      let p1 := f.isEffectiveCivilOrCriminalPropertyDecision.and
        (f.filedAtFirstInstanceCourt.or f.filedAtSameLevelPropertyLocationCourt)
      let p2 := f.isOtherStatutoryEnforceableInstrument.and
        (f.filedAtDebtorDomicileCourt.or f.filedAtPropertyLocationCourt)
      ⟨p1, p2, p1.or p2⟩)
    (externalFacts := ["文书性质与所选执行法院级别地域"])

theorem art235_full_tristate_spec (f : Art235Facts) :
    ((art235EnforcementJurisdiction.expected f).courtDecisionJurisdictionOk = .established ↔
      f.isEffectiveCivilOrCriminalPropertyDecision = .established ∧
      (f.filedAtFirstInstanceCourt = .established ∨ f.filedAtSameLevelPropertyLocationCourt = .established)) ∧
    ((art235EnforcementJurisdiction.expected f).courtDecisionJurisdictionOk = .negated ↔
      f.isEffectiveCivilOrCriminalPropertyDecision = .negated ∨
      (f.filedAtFirstInstanceCourt = .negated ∧ f.filedAtSameLevelPropertyLocationCourt = .negated)) ∧
    ((art235EnforcementJurisdiction.expected f).otherInstrumentJurisdictionOk = .established ↔
      f.isOtherStatutoryEnforceableInstrument = .established ∧
      (f.filedAtDebtorDomicileCourt = .established ∨ f.filedAtPropertyLocationCourt = .established)) ∧
    ((art235EnforcementJurisdiction.expected f).otherInstrumentJurisdictionOk = .negated ↔
      f.isOtherStatutoryEnforceableInstrument = .negated ∨
      (f.filedAtDebtorDomicileCourt = .negated ∧ f.filedAtPropertyLocationCourt = .negated)) ∧
    ((art235EnforcementJurisdiction.expected f).jurisdictionProper =
      (art235EnforcementJurisdiction.expected f).courtDecisionJurisdictionOk.or
        (art235EnforcementJurisdiction.expected f).otherInstrumentJurisdictionOk) := by
  simp [art235EnforcementJurisdiction, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-! ## 第 236 条：执行行为异议（15 日审查与 10 日向上级院复议） -/

/-- 第 236 条：执行行为异议与复议输入。 -/
@[legal_model] structure Art236Facts where
  isPartyOrInterestedParty : FactStatus
  writtenObjectionSubmitted : FactStatus
  objectionReceivedDate : Ymd
  reviewRulingDate : Ymd
  groundsMeritorious : FactStatus
  rulingServedDate : Ymd
  reconsiderationDate : Ymd
  appliedToNextHigherCourt : FactStatus
  deriving DecidableEq, Repr

/-- 第 236 条输出：15 日审查、撤销改正、驳回及 10 日复议合规。 -/
@[legal_model] structure Art236Outcome where
  reviewWithinFifteenDays : FactStatus
  ruleRevokeOrRectify : FactStatus
  ruleDismiss : FactStatus
  reconsiderationTimelyAndProper : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art236ExecutionActObjection : LegalModel (Art236Facts → Art236Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 236) "1"
      "当事人、利害关系人认为执行行为违反法律规定的，可以向负责执行的人民法院提出书面异议。当事人、利害关系人提出书面异议的，人民法院应当自收到书面异议之日起十五日内审查，理由成立的，裁定撤销或者改正；理由不成立的，裁定驳回。当事人、利害关系人对裁定不服的，可以自裁定送达之日起十日内向上一级人民法院申请复议。")
    "当事人或利害关系人书面异议执行行为违法的，执行法院15日内审查并分别裁定撤销/改正或驳回；不服裁定的自送达起10日内可向上一级法院申请复议。"
    "针对程序性执行行为异议，救济途径为10日复议，有别于第238条案外人执行标的异议之诉。"
    (fun f =>
      let validObj := f.isPartyOrInterestedParty.and f.writtenObjectionSubmitted
      let timelyRev := validObj.and (withinCalendarDays f.objectionReceivedDate f.reviewRulingDate 15)
      let recon := FactStatus.all [f.isPartyOrInterestedParty, f.appliedToNextHigherCourt,
        withinCalendarDays f.rulingServedDate f.reconsiderationDate 10]
      ⟨timelyRev, validObj.and f.groundsMeritorious, validObj.and f.groundsMeritorious.not, recon⟩)
    (externalFacts := ["异议人身份、书面异议、收件与裁定日、理由是否成立及复议送达与申请日"])

theorem art236_full_tristate_spec (f : Art236Facts) :
    ((art236ExecutionActObjection.expected f).reviewWithinFifteenDays = .established ↔
      (f.isPartyOrInterestedParty = .established ∧ f.writtenObjectionSubmitted = .established) ∧
      withinCalendarDays f.objectionReceivedDate f.reviewRulingDate 15 = .established) ∧
    ((art236ExecutionActObjection.expected f).reviewWithinFifteenDays = .negated ↔
      (f.isPartyOrInterestedParty = .negated ∨ f.writtenObjectionSubmitted = .negated) ∨
      withinCalendarDays f.objectionReceivedDate f.reviewRulingDate 15 = .negated) ∧
    ((art236ExecutionActObjection.expected f).ruleRevokeOrRectify = .established ↔
      (f.isPartyOrInterestedParty = .established ∧ f.writtenObjectionSubmitted = .established) ∧
      f.groundsMeritorious = .established) ∧
    ((art236ExecutionActObjection.expected f).ruleRevokeOrRectify = .negated ↔
      (f.isPartyOrInterestedParty = .negated ∨ f.writtenObjectionSubmitted = .negated) ∨
      f.groundsMeritorious = .negated) ∧
    ((art236ExecutionActObjection.expected f).ruleDismiss = .established ↔
      (f.isPartyOrInterestedParty = .established ∧ f.writtenObjectionSubmitted = .established) ∧
      f.groundsMeritorious = .negated) ∧
    ((art236ExecutionActObjection.expected f).ruleDismiss = .negated ↔
      (f.isPartyOrInterestedParty = .negated ∨ f.writtenObjectionSubmitted = .negated) ∨
      f.groundsMeritorious = .established) ∧
    ((art236ExecutionActObjection.expected f).reconsiderationTimelyAndProper = .established ↔
      f.isPartyOrInterestedParty = .established ∧ f.appliedToNextHigherCourt = .established ∧
      withinCalendarDays f.rulingServedDate f.reconsiderationDate 10 = .established) ∧
    ((art236ExecutionActObjection.expected f).reconsiderationTimelyAndProper = .negated ↔
      f.isPartyOrInterestedParty = .negated ∨ f.appliedToNextHigherCourt = .negated ∨
      withinCalendarDays f.rulingServedDate f.reconsiderationDate 10 = .negated) := by
  simp [art236ExecutionActObjection, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第 237 条：超过六个月未执行的向上一级人民法院申请执行 -/

/-- 第 237 条：超过六个月未执行输入。 -/
@[legal_model] structure Art237Facts where
  applicationReceivedDate : Ymd
  checkDate : Ymd
  stillNotExecuted : FactStatus
  deriving DecidableEq, Repr

/-- 第 237 条输出：严格超过六个公历月与可向上一级法院申请执行。 -/
@[legal_model] structure Art237Outcome where
  exceededSixMonths : FactStatus
  applyToHigherCourtPermitted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art237DelayedEnforcementEscalation : LegalModel (Art237Facts → Art237Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 237) "1"
      "人民法院自收到申请执行书之日起超过六个月未执行的，申请执行人可以向上一级人民法院申请执行。上一级人民法院经审查，可以责令原人民法院在一定期限内执行，也可以决定由本院执行或者指令其他人民法院执行。")
    "法院自收到申请执行书起严格超过六个公历月仍未执行的，申请执行人可向上一级法院申请执行。"
    "“超过六个月”采用严格大于精确公历月判定（`exceededCalendarMonths`），满六个月当日尚未超过。"
    (fun f =>
      let exc := exceededCalendarMonths f.applicationReceivedDate f.checkDate 6
      ⟨exc, exc.and f.stillNotExecuted⟩)
    (externalFacts := ["法院收到申请执行书公历日、核查日与是否仍未执行"])

theorem art237_full_tristate_spec (f : Art237Facts) :
    ((art237DelayedEnforcementEscalation.expected f).exceededSixMonths = .established ↔
      f.applicationReceivedDate.valid = true ∧ f.checkDate.valid = true ∧
      f.checkDate.lt f.applicationReceivedDate = false ∧
      ∃ c, f.applicationReceivedDate.addMonthsClamped? 6 = some c ∧ c.lt f.checkDate = true) ∧
    ((art237DelayedEnforcementEscalation.expected f).exceededSixMonths = .negated ↔
      f.applicationReceivedDate.valid = true ∧ f.checkDate.valid = true ∧
      f.checkDate.lt f.applicationReceivedDate = false ∧
      ∃ c, f.applicationReceivedDate.addMonthsClamped? 6 = some c ∧ c.lt f.checkDate = false) ∧
    ((art237DelayedEnforcementEscalation.expected f).applyToHigherCourtPermitted = .established ↔
      (art237DelayedEnforcementEscalation.expected f).exceededSixMonths = .established ∧
      f.stillNotExecuted = .established) ∧
    ((art237DelayedEnforcementEscalation.expected f).applyToHigherCourtPermitted = .negated ↔
      (art237DelayedEnforcementEscalation.expected f).exceededSixMonths = .negated ∨
      f.stillNotExecuted = .negated) := by
  simp [art237DelayedEnforcementEscalation, LegalModel.literal, exceededCalendarMonths_spec,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-- 第 237 条严格超过六个公历月边界见证（2024-01-31 收件：2024-07-31 未超，2024-08-01 触发）。 -/
theorem art237_six_month_strict_exceeding_boundary :
    (art237DelayedEnforcementEscalation.expected ⟨⟨2024, 1, 31⟩, ⟨2024, 7, 31⟩, .established⟩).applyToHigherCourtPermitted = .negated ∧
    (art237DelayedEnforcementEscalation.expected ⟨⟨2024, 1, 31⟩, ⟨2024, 8, 1⟩, .established⟩).applyToHigherCourtPermitted = .established := by
  decide

/-! ## 第 238 条：案外人对执行标的异议（15 日审查与 15 日异议之诉 / 审判监督分流） -/

/-- 第 238 条：案外人执行标的异议输入。 -/
@[legal_model] structure Art238Facts where
  duringEnforcement : FactStatus
  nonPartyWrittenObjectionOnSubject : FactStatus
  objectionReceivedDate : Ymd
  reviewRulingDate : Ymd
  groundsMeritorious : FactStatus
  claimsOriginalDecisionErroneous : FactStatus
  rulingServedDate : Ymd
  objectionSuitDate : Ymd
  deriving DecidableEq, Repr

/-- 第 238 条输出：15 日审查、中止标的执行、驳回、审判监督分流、15 日异议之诉分流。 -/
@[legal_model] structure Art238Outcome where
  reviewWithinFifteenDays : FactStatus
  ruleStayOnSubject : FactStatus
  ruleDismiss : FactStatus
  routeToTrialSupervision : FactStatus
  routeToObjectionSuitWithinFifteenDays : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art238NonPartySubjectObjection : LegalModel (Art238Facts → Art238Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 238) "1"
      "执行过程中，案外人对执行标的提出书面异议的，人民法院应当自收到书面异议之日起十五日内审查，理由成立的，裁定中止对该标的的执行；理由不成立的，裁定驳回。案外人、当事人对裁定不服，认为原判决、裁定错误的，依照审判监督程序办理；与原判决、裁定无关的，可以自裁定送达之日起十五日内向人民法院提起诉讼。")
    "执行中案外人对执行标的书面异议的，15日内审查并分别裁定中止该标的执行或驳回；不服裁定时按是否认为原裁判错误分流为审判监督或15日内执行异议之诉。"
    "认为原裁判错误的走审判监督程序，与原裁判无关的方可提起15日内执行异议之诉。"
    (fun f =>
      let valid := f.duringEnforcement.and f.nonPartyWrittenObjectionOnSubject
      let rev15 := valid.and (withinCalendarDays f.objectionReceivedDate f.reviewRulingDate 15)
      let suit15 := f.claimsOriginalDecisionErroneous.not.and
        (withinCalendarDays f.rulingServedDate f.objectionSuitDate 15)
      ⟨rev15, valid.and f.groundsMeritorious, valid.and f.groundsMeritorious.not,
       f.claimsOriginalDecisionErroneous, suit15⟩)
    (externalFacts := ["执行阶段与案外人书面异议、收件与裁定日、理由是否成立、是否认为原裁判错误及起诉日"])

theorem art238_full_tristate_spec (f : Art238Facts) :
    ((art238NonPartySubjectObjection.expected f).reviewWithinFifteenDays = .established ↔
      (f.duringEnforcement = .established ∧ f.nonPartyWrittenObjectionOnSubject = .established) ∧
      withinCalendarDays f.objectionReceivedDate f.reviewRulingDate 15 = .established) ∧
    ((art238NonPartySubjectObjection.expected f).reviewWithinFifteenDays = .negated ↔
      (f.duringEnforcement = .negated ∨ f.nonPartyWrittenObjectionOnSubject = .negated) ∨
      withinCalendarDays f.objectionReceivedDate f.reviewRulingDate 15 = .negated) ∧
    ((art238NonPartySubjectObjection.expected f).ruleStayOnSubject = .established ↔
      (f.duringEnforcement = .established ∧ f.nonPartyWrittenObjectionOnSubject = .established) ∧
      f.groundsMeritorious = .established) ∧
    ((art238NonPartySubjectObjection.expected f).ruleStayOnSubject = .negated ↔
      (f.duringEnforcement = .negated ∨ f.nonPartyWrittenObjectionOnSubject = .negated) ∨
      f.groundsMeritorious = .negated) ∧
    ((art238NonPartySubjectObjection.expected f).ruleDismiss = .established ↔
      (f.duringEnforcement = .established ∧ f.nonPartyWrittenObjectionOnSubject = .established) ∧
      f.groundsMeritorious = .negated) ∧
    ((art238NonPartySubjectObjection.expected f).ruleDismiss = .negated ↔
      (f.duringEnforcement = .negated ∨ f.nonPartyWrittenObjectionOnSubject = .negated) ∨
      f.groundsMeritorious = .established) ∧
    ((art238NonPartySubjectObjection.expected f).routeToTrialSupervision = .established ↔
      f.claimsOriginalDecisionErroneous = .established) ∧
    ((art238NonPartySubjectObjection.expected f).routeToTrialSupervision = .negated ↔
      f.claimsOriginalDecisionErroneous = .negated) ∧
    ((art238NonPartySubjectObjection.expected f).routeToObjectionSuitWithinFifteenDays = .established ↔
      f.claimsOriginalDecisionErroneous = .negated ∧
      withinCalendarDays f.rulingServedDate f.objectionSuitDate 15 = .established) ∧
    ((art238NonPartySubjectObjection.expected f).routeToObjectionSuitWithinFifteenDays = .negated ↔
      f.claimsOriginalDecisionErroneous = .established ∨
      withinCalendarDays f.rulingServedDate f.objectionSuitDate 15 = .negated) := by
  simp [art238NonPartySubjectObjection, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第 239 条：执行员出示证件与制作执行笔录 -/

/-- 第 239 条：执行员程序合规输入。 -/
@[legal_model] structure Art239Facts where
  conductedByEnforcementOfficer : FactStatus
  takingCompulsoryMeasure : FactStatus
  credentialsShown : FactStatus
  enforcementCompleted : FactStatus
  recordPreparedAndSignedByPresent : FactStatus
  deriving DecidableEq, Repr

/-- 第 239 条输出：强制措施出示证件合规与执行完毕笔录合规。 -/
@[legal_model] structure Art239Outcome where
  credentialsCompliant : FactStatus
  completionRecordCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art239EnforcementOfficerDuties : LegalModel (Art239Facts → Art239Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 239) "1-3"
      "执行工作由执行员进行。\n采取强制执行措施时，执行员应当出示证件。执行完毕后，应当将执行情况制作笔录，由在场的有关人员签名或者盖章。\n人民法院根据需要可以设立执行机构。")
    "执行工作由执行员进行；采取强制执行措施时须出示证件，执行完毕后须制作笔录并由在场有关人员签名或盖章。"
    "非强制措施时不触发出示证件前提，执行尚未完毕时不触发完毕笔录义务。"
    (fun f =>
      ⟨f.conductedByEnforcementOfficer.and (f.takingCompulsoryMeasure.not.or f.credentialsShown),
       f.conductedByEnforcementOfficer.and (f.enforcementCompleted.not.or f.recordPreparedAndSignedByPresent)⟩)
    (externalFacts := ["是否由执行员进行", "是否采取强制措施及是否出示证件", "是否执行完毕及是否制作并签章笔录"])

theorem art239_full_tristate_spec (f : Art239Facts) :
    ((art239EnforcementOfficerDuties.expected f).credentialsCompliant = .established ↔
      f.conductedByEnforcementOfficer = .established ∧
      (f.takingCompulsoryMeasure = .negated ∨ f.credentialsShown = .established)) ∧
    ((art239EnforcementOfficerDuties.expected f).credentialsCompliant = .negated ↔
      f.conductedByEnforcementOfficer = .negated ∨
      (f.takingCompulsoryMeasure = .established ∧ f.credentialsShown = .negated)) ∧
    ((art239EnforcementOfficerDuties.expected f).completionRecordCompliant = .established ↔
      f.conductedByEnforcementOfficer = .established ∧
      (f.enforcementCompleted = .negated ∨ f.recordPreparedAndSignedByPresent = .established)) ∧
    ((art239EnforcementOfficerDuties.expected f).completionRecordCompliant = .negated ↔
      f.conductedByEnforcementOfficer = .negated ∨
      (f.enforcementCompleted = .established ∧ f.recordPreparedAndSignedByPresent = .negated)) := by
  simp [art239EnforcementOfficerDuties, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第 240 条：委托执行（15 日内开始、30 日内函告及上级院指令） -/

/-- 第 240 条：委托执行期限与监督输入。 -/
@[legal_model] structure Art240Facts where
  debtorOrPropertyOutOfLocality : FactStatus
  entrustmentReceivedDate : Ymd
  enforcementStarted : FactStatus
  enforcementStartDate : Ymd
  statusReportedDate : Ymd
  checkDate : Ymd
  deriving DecidableEq, Repr

/-- 第 240 条输出：可委托执行、15 日内启动合规、30 日内函告合规及超 15 日未执行可请上级院指令。 -/
@[legal_model] structure Art240Outcome where
  entrustmentPermitted : FactStatus
  startedWithinFifteenDays : FactStatus
  reportedWithinThirtyDays : FactStatus
  superiorInstructionRequestPermitted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art240EntrustedEnforcement : LegalModel (Art240Facts → Art240Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 240) "1-2"
      "被执行人或者被执行的财产在外地的，可以委托当地人民法院代为执行。受委托人民法院收到委托函件后，必须在十五日内开始执行，不得拒绝。执行完毕后，应当将执行结果及时函复委托人民法院；在三十日内如果还未执行完毕，也应当将执行情况函告委托人民法院。\n受委托人民法院自收到委托函件之日起十五日内不执行的，委托人民法院可以请求受委托人民法院的上级人民法院指令受委托人民法院执行。")
    "被执行人或财产在外地的可委托当地法院代为执行；受托院须15日内开始执行且不得拒绝、30日内未执毕须函告；15日内不执行的委托院可请求受托院上级法院指令执行。"
    "采用精确公历加日（15日、30日）；受托院超过15日仍未启动即触发请求上级院指令条件。"
    (fun f =>
      let s15 := f.enforcementStarted.and (withinCalendarDays f.entrustmentReceivedDate f.enforcementStartDate 15)
      let r30 := withinCalendarDays f.entrustmentReceivedDate f.statusReportedDate 30
      let sup := f.enforcementStarted.not.and ((withinCalendarDays f.entrustmentReceivedDate f.checkDate 15).not)
      ⟨f.debtorOrPropertyOutOfLocality, s15, r30, sup⟩)
    (externalFacts := ["被执行人或财产是否在外地", "收到委托函件日、开始执行日、函告日与核查日", "受托法院是否已开始执行"])

theorem art240_full_tristate_spec (f : Art240Facts) :
    ((art240EntrustedEnforcement.expected f).entrustmentPermitted = .established ↔
      f.debtorOrPropertyOutOfLocality = .established) ∧
    ((art240EntrustedEnforcement.expected f).entrustmentPermitted = .negated ↔
      f.debtorOrPropertyOutOfLocality = .negated) ∧
    ((art240EntrustedEnforcement.expected f).startedWithinFifteenDays = .established ↔
      f.enforcementStarted = .established ∧
      withinCalendarDays f.entrustmentReceivedDate f.enforcementStartDate 15 = .established) ∧
    ((art240EntrustedEnforcement.expected f).startedWithinFifteenDays = .negated ↔
      f.enforcementStarted = .negated ∨
      withinCalendarDays f.entrustmentReceivedDate f.enforcementStartDate 15 = .negated) ∧
    ((art240EntrustedEnforcement.expected f).reportedWithinThirtyDays = .established ↔
      withinCalendarDays f.entrustmentReceivedDate f.statusReportedDate 30 = .established) ∧
    ((art240EntrustedEnforcement.expected f).reportedWithinThirtyDays = .negated ↔
      withinCalendarDays f.entrustmentReceivedDate f.statusReportedDate 30 = .negated) ∧
    ((art240EntrustedEnforcement.expected f).superiorInstructionRequestPermitted = .established ↔
      f.enforcementStarted = .negated ∧
      withinCalendarDays f.entrustmentReceivedDate f.checkDate 15 = .negated) ∧
    ((art240EntrustedEnforcement.expected f).superiorInstructionRequestPermitted = .negated ↔
      f.enforcementStarted = .established ∨
      withinCalendarDays f.entrustmentReceivedDate f.checkDate 15 = .established) := by
  simp [art240EntrustedEnforcement, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第 241 条：执行和解笔录及欺诈胁迫/不履行恢复执行 -/

/-- 第 241 条：执行和解与恢复执行输入。 -/
@[legal_model] structure Art241Facts where
  settlementReached : FactStatus
  recordedAndSignedByBothParties : FactStatus
  reachedUnderFraudOrCoercion : FactStatus
  partyFailedToPerformSettlement : FactStatus
  partyAppliedToResume : FactStatus
  deriving DecidableEq, Repr

/-- 第 241 条输出：和解笔录合规与可恢复原生效文书执行。 -/
@[legal_model] structure Art241Outcome where
  settlementRecordCompliant : FactStatus
  resumeOriginalEnforcementPermitted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art241ExecutionSettlement : LegalModel (Art241Facts → Art241Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 241) "1-2"
      "在执行中，双方当事人自行和解达成协议的，执行员应当将协议内容记入笔录，由双方当事人签名或者盖章。\n申请执行人因受欺诈、胁迫与被执行人达成和解协议，或者当事人不履行和解协议的，人民法院可以根据当事人的申请，恢复对原生效法律文书的执行。")
    "执行和解须由执行员记入笔录并由双方签章；因受欺诈胁迫达成和解或当事人不履行和解协议的，法院可依当事人申请恢复对原生效法律文书的执行。"
    "恢复执行须依当事人申请，不得无申请径行恢复。"
    (fun f =>
      ⟨f.settlementReached.and f.recordedAndSignedByBothParties,
       FactStatus.all [f.settlementReached,
         f.reachedUnderFraudOrCoercion.or f.partyFailedToPerformSettlement, f.partyAppliedToResume]⟩)
    (externalFacts := ["是否达成执行和解并记入笔录签章", "是否存在欺诈胁迫或不履行和解协议", "当事人是否申请恢复执行"])

theorem art241_full_tristate_spec (f : Art241Facts) :
    ((art241ExecutionSettlement.expected f).settlementRecordCompliant = .established ↔
      f.settlementReached = .established ∧ f.recordedAndSignedByBothParties = .established) ∧
    ((art241ExecutionSettlement.expected f).settlementRecordCompliant = .negated ↔
      f.settlementReached = .negated ∨ f.recordedAndSignedByBothParties = .negated) ∧
    ((art241ExecutionSettlement.expected f).resumeOriginalEnforcementPermitted = .established ↔
      f.settlementReached = .established ∧
      (f.reachedUnderFraudOrCoercion = .established ∨ f.partyFailedToPerformSettlement = .established) ∧
      f.partyAppliedToResume = .established) ∧
    ((art241ExecutionSettlement.expected f).resumeOriginalEnforcementPermitted = .negated ↔
      f.settlementReached = .negated ∨
      (f.reachedUnderFraudOrCoercion = .negated ∧ f.partyFailedToPerformSettlement = .negated) ∨
      f.partyAppliedToResume = .negated) := by
  simp [art241ExecutionSettlement, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-! ## 第 242 条：执行担保暂缓执行及逾期执行担保财产 -/

/-- 第 242 条：执行担保与逾期执行输入。 -/
@[legal_model] structure Art242Facts where
  debtorProvidedSecurity : FactStatus
  applicantConsented : FactStatus
  debtorDefaultedAfterDeferralPeriod : FactStatus
  deriving DecidableEq, Repr

/-- 第 242 条输出：可决定暂缓执行与逾期有权执行担保财产或担保人财产。 -/
@[legal_model] structure Art242Outcome where
  deferralPermitted : FactStatus
  enforceSecurityOrGuarantorPermitted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art242ExecutionGuarantee : LegalModel (Art242Facts → Art242Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 242) "1"
      "在执行中，被执行人向人民法院提供担保，并经申请执行人同意的，人民法院可以决定暂缓执行及暂缓执行的期限。被执行人逾期仍不履行的，人民法院有权执行被执行人的担保财产或者担保人的财产。")
    "被执行人提供担保且经申请执行人同意的，法院可决定暂缓执行及期限；逾期仍不履行的，法院有权直接执行担保财产或担保人财产。"
    "未经申请执行人同意，单方提供担保不能触发暂缓执行。"
    (fun f =>
      let defer := f.debtorProvidedSecurity.and f.applicantConsented
      ⟨defer, defer.and f.debtorDefaultedAfterDeferralPeriod⟩)
    (externalFacts := ["被执行人是否向法院提供担保", "申请执行人是否同意暂缓执行", "被执行人暂缓期满是否仍不履行"])

theorem art242_full_tristate_spec (f : Art242Facts) :
    ((art242ExecutionGuarantee.expected f).deferralPermitted = .established ↔
      f.debtorProvidedSecurity = .established ∧ f.applicantConsented = .established) ∧
    ((art242ExecutionGuarantee.expected f).deferralPermitted = .negated ↔
      f.debtorProvidedSecurity = .negated ∨ f.applicantConsented = .negated) ∧
    ((art242ExecutionGuarantee.expected f).enforceSecurityOrGuarantorPermitted = .established ↔
      (f.debtorProvidedSecurity = .established ∧ f.applicantConsented = .established) ∧
      f.debtorDefaultedAfterDeferralPeriod = .established) ∧
    ((art242ExecutionGuarantee.expected f).enforceSecurityOrGuarantorPermitted = .negated ↔
      (f.debtorProvidedSecurity = .negated ∨ f.applicantConsented = .negated) ∨
      f.debtorDefaultedAfterDeferralPeriod = .negated) := by
  simp [art242ExecutionGuarantee, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 243 条：被执行人死亡以遗产偿债、法人/组织终止由承受人履行 -/

/-- 第 243 条：执行主体变更承受输入。 -/
@[legal_model] structure Art243Facts where
  citizenDebtorDied : FactStatus
  orgDebtorTerminated : FactStatus
  deriving DecidableEq, Repr

/-- 第 243 条输出：以遗产偿还债务与由权利义务承受人履行义务。 -/
@[legal_model] structure Art243Outcome where
  repayFromEstate : FactStatus
  successorPerformsObligation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art243DebtorDeathOrTermination : LegalModel (Art243Facts → Art243Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 243) "1"
      "作为被执行人的公民死亡的，以其遗产偿还债务。作为被执行人的法人或者其他组织终止的，由其权利义务承受人履行义务。")
    "被执行人公民死亡的以其遗产清偿债务；被执行人法人或其他组织终止的由其权利义务承受人履行义务。"
    "公民死亡无遗产且无义务承担人时按第268条第3项终结执行。"
    (fun f => ⟨f.citizenDebtorDied, f.orgDebtorTerminated⟩)
    (externalFacts := ["作为被执行人的公民是否死亡", "作为被执行人的法人或其他组织是否终止"])

theorem art243_full_tristate_spec (f : Art243Facts) :
    ((art243DebtorDeathOrTermination.expected f).repayFromEstate = .established ↔
      f.citizenDebtorDied = .established) ∧
    ((art243DebtorDeathOrTermination.expected f).repayFromEstate = .negated ↔
      f.citizenDebtorDied = .negated) ∧
    ((art243DebtorDeathOrTermination.expected f).successorPerformsObligation = .established ↔
      f.orgDebtorTerminated = .established) ∧
    ((art243DebtorDeathOrTermination.expected f).successorPerformsObligation = .negated ↔
      f.orgDebtorTerminated = .negated) := by
  simp [art243DebtorDeathOrTermination, LegalModel.literal]

/-! ## 第 244 条：执行回转 -/

/-- 第 244 条：执行回转要件输入。 -/
@[legal_model] structure Art244Facts where
  enforcementCompleted : FactStatus
  underlyingInstrumentRevokedForError : FactStatus
  recipientRefusesToReturn : FactStatus
  deriving DecidableEq, Repr

/-- 第 244 条输出：应当裁定责令返还与拒不返还强制执行。 -/
@[legal_model] structure Art244Outcome where
  orderReturnRulingRequired : FactStatus
  compulsoryReturnEnforcementRequired : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art244ExecutionReversal : LegalModel (Art244Facts → Art244Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 244) "1"
      "执行完毕后，据以执行的判决、裁定和其他法律文书确有错误，被人民法院撤销的，对已被执行的财产，人民法院应当作出裁定，责令取得财产的人返还；拒不返还的，强制执行。")
    "执行完毕后据以执行的法律文书确有错误被法院撤销的，法院须裁定责令取得财产人返还；拒不返还的强制执行。"
    "执行尚未完毕而原依据被撤销的，适用第268条第2项终结执行并就已执行部分回转。"
    (fun f =>
      let orderRet := f.enforcementCompleted.and f.underlyingInstrumentRevokedForError
      ⟨orderRet, orderRet.and f.recipientRefusesToReturn⟩)
    (externalFacts := ["是否已执行完毕", "据以执行的法律文书是否确有错误并已被法院撤销", "取得财产人是否拒不返还"])

theorem art244_full_tristate_spec (f : Art244Facts) :
    ((art244ExecutionReversal.expected f).orderReturnRulingRequired = .established ↔
      f.enforcementCompleted = .established ∧ f.underlyingInstrumentRevokedForError = .established) ∧
    ((art244ExecutionReversal.expected f).orderReturnRulingRequired = .negated ↔
      f.enforcementCompleted = .negated ∨ f.underlyingInstrumentRevokedForError = .negated) ∧
    ((art244ExecutionReversal.expected f).compulsoryReturnEnforcementRequired = .established ↔
      (f.enforcementCompleted = .established ∧ f.underlyingInstrumentRevokedForError = .established) ∧
      f.recipientRefusesToReturn = .established) ∧
    ((art244ExecutionReversal.expected f).compulsoryReturnEnforcementRequired = .negated ↔
      (f.enforcementCompleted = .negated ∨ f.underlyingInstrumentRevokedForError = .negated) ∨
      f.recipientRefusesToReturn = .negated) := by
  simp [art244ExecutionReversal, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]


/-! ## 第 245 条：调解书执行适用第三编 -/

/-- 第 245 条：人民法院制作调解书执行适用输入。 -/
@[legal_model] structure Art245Facts where
  isCourtPreparedMediationStatement : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art245MediationStatementEnforcement : LegalModel (Art245Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 245) "1"
      "人民法院制作的调解书的执行，适用本编的规定。")
    "人民法院制作的调解书进入执行阶段一律适用第三编执行程序规定。"
    "非法院制作的人民调解协议须先经第205、206条司法确认裁定有效后方具强制执行力。"
    (fun f => f.isCourtPreparedMediationStatement)
    (externalFacts := ["执行依据是否为人民法院制作的调解书"])

theorem art245_full_tristate_spec (f : Art245Facts) :
    (art245MediationStatementEnforcement.expected f = .established ↔
      f.isCourtPreparedMediationStatement = .established) ∧
    (art245MediationStatementEnforcement.expected f = .negated ↔
      f.isCourtPreparedMediationStatement = .negated) := by
  simp [art245MediationStatementEnforcement, LegalModel.literal]

/-! ## 第 246 条：人民检察院民事执行法律监督权 -/

/-- 第 246 条：民事执行检察监督输入。 -/
@[legal_model] structure Art246Facts where
  isCivilEnforcementActivity : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art246ProcuratorialEnforcementSupervision : LegalModel (Art246Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 246) "1"
      "人民检察院有权对民事执行活动实行法律监督。")
    "凡属民事执行活动，人民检察院依法享有法律监督权。"
    "具体执行监督检察建议程序另见人民检察院民事诉讼监督规则。"
    (fun f => f.isCivilEnforcementActivity)
    (externalFacts := ["对象是否属于人民法院民事执行活动"])

theorem art246_full_tristate_spec (f : Art246Facts) :
    (art246ProcuratorialEnforcementSupervision.expected f = .established ↔
      f.isCivilEnforcementActivity = .established) ∧
    (art246ProcuratorialEnforcementSupervision.expected f = .negated ↔
      f.isCivilEnforcementActivity = .negated) := by
  simp [art246ProcuratorialEnforcementSupervision, LegalModel.literal]

/-! ## 第 247 条：执行申请与审判员移送执行区分 -/

/-- 第 247 条：申请执行与移送执行输入。 -/
@[legal_model] structure Art247Facts where
  isEffectiveCivilJudgmentOrRuling : FactStatus
  isMediationOrOtherEnforceableInstrument : FactStatus
  onePartyRefusesPerformance : FactStatus
  deriving DecidableEq, Repr

/-- 第 247 条输出：对方可申请执行与审判员可移送执行（仅限第 1 款民事判决、裁定）。 -/
@[legal_model] structure Art247Outcome where
  partyEnforcementApplicationPermitted : FactStatus
  judgeTransferToOfficerPermitted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art247ApplicationAndJudgeTransfer : LegalModel (Art247Facts → Art247Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 247) "1-2"
      "发生法律效力的民事判决、裁定，当事人必须履行。一方拒绝履行的，对方当事人可以向人民法院申请执行，也可以由审判员移送执行员执行。\n调解书和其他应当由人民法院执行的法律文书，当事人必须履行。一方拒绝履行的，对方当事人可以向人民法院申请执行。")
    "生效民事判决、裁定一方拒绝履行时，对方可申请执行且审判员亦可移送执行；调解书和其他法定执行文书一方拒绝履行时仅规定对方可申请执行，未设审判员移送条款。"
    "保留第1款与第2款在审判员移送执行权限上的文本非对称性。"
    (fun f =>
      ⟨(f.isEffectiveCivilJudgmentOrRuling.or f.isMediationOrOtherEnforceableInstrument).and
          f.onePartyRefusesPerformance,
       f.isEffectiveCivilJudgmentOrRuling.and f.onePartyRefusesPerformance⟩)
    (externalFacts := ["执行依据属民事判决/裁定还是调解书/其他执行文书", "是否有一方拒绝履行"])

theorem art247_full_tristate_spec (f : Art247Facts) :
    ((art247ApplicationAndJudgeTransfer.expected f).partyEnforcementApplicationPermitted = .established ↔
      (f.isEffectiveCivilJudgmentOrRuling = .established ∨
        f.isMediationOrOtherEnforceableInstrument = .established) ∧
      f.onePartyRefusesPerformance = .established) ∧
    ((art247ApplicationAndJudgeTransfer.expected f).partyEnforcementApplicationPermitted = .negated ↔
      (f.isEffectiveCivilJudgmentOrRuling = .negated ∧
        f.isMediationOrOtherEnforceableInstrument = .negated) ∨
      f.onePartyRefusesPerformance = .negated) ∧
    ((art247ApplicationAndJudgeTransfer.expected f).judgeTransferToOfficerPermitted = .established ↔
      f.isEffectiveCivilJudgmentOrRuling = .established ∧ f.onePartyRefusesPerformance = .established) ∧
    ((art247ApplicationAndJudgeTransfer.expected f).judgeTransferToOfficerPermitted = .negated ↔
      f.isEffectiveCivilJudgmentOrRuling = .negated ∨ f.onePartyRefusesPerformance = .negated) := by
  simp [art247ApplicationAndJudgeTransfer, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-! ## 第 248 条：国内仲裁裁决执行与六项不予执行事由及社会公共利益条款 -/

/-- 第 248 条第 2 款明列的六项被申请人举证不予执行国内仲裁裁决事由。 -/
@[legal_model, legal_non_action] inductive Art248NonEnforcementGround where
  | noArbitrationAgreement
  | outsideScopeOrNoAuthority
  | unlawfulCompositionOrProcedure
  | forgedEvidence
  | concealedMaterialEvidence
  | arbitratorCorruptionOrPerversion
  deriving DecidableEq, Repr

@[legal_model] def art248NonEnforcementGrounds : LegalModel (List Art248NonEnforcementGround) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 248) "2"
      "被申请人提出证据证明仲裁裁决有下列情形之一的，经人民法院组成合议庭审查核实，裁定不予执行：\n（一）当事人在合同中没有订有仲裁条款或者事后没有达成书面仲裁协议的；\n（二）裁决的事项不属于仲裁协议的范围或者仲裁机构无权仲裁的；\n（三）仲裁庭的组成或者仲裁的程序违反法定程序的；\n（四）裁决所根据的证据是伪造的；\n（五）对方当事人向仲裁机构隐瞒了足以影响公正裁决的证据的；\n（六）仲裁员在仲裁该案时有贪污受贿，徇私舞弊，枉法裁决行为的。")
    "第248条第2款明列国内仲裁裁决六项不予执行事由，包含证据伪造（第4项）与隐瞒足以影响公正裁决证据（第5项）两项实体证据审查事由。"
    "涉外仲裁裁决不予执行（第291条）仅列四项程序性事由，不设伪造证据与隐瞒证据条款，构成两轨审查非对称。"
    [.noArbitrationAgreement, .outsideScopeOrNoAuthority, .unlawfulCompositionOrProcedure,
     .forgedEvidence, .concealedMaterialEvidence, .arbitratorCorruptionOrPerversion]

@[legal_model] def art248NonEnforcementGroundTerms :
    LegalModel.EnumerationMapping art248NonEnforcementGrounds :=
  art248NonEnforcementGrounds.mapAtoms [
    ("当事人在合同中没有订有仲裁条款或者事后没有达成书面仲裁协议的", .noArbitrationAgreement),
    ("裁决的事项不属于仲裁协议的范围或者仲裁机构无权仲裁的", .outsideScopeOrNoAuthority),
    ("仲裁庭的组成或者仲裁的程序违反法定程序的", .unlawfulCompositionOrProcedure),
    ("裁决所根据的证据是伪造的", .forgedEvidence),
    ("对方当事人向仲裁机构隐瞒了足以影响公正裁决的证据的", .concealedMaterialEvidence),
    ("仲裁员在仲裁该案时有贪污受贿，徇私舞弊，枉法裁决行为的", .arbitratorCorruptionOrPerversion)
  ]

/-- 第 248 条：国内仲裁裁决执行、不予执行及后续仲裁/起诉救济输入。 -/
@[legal_model] structure Art248Facts where
  lawfullyEstablishedAwardAndDefault : FactStatus
  collegialPanelVerifiedGround : Art248NonEnforcementGround → FactStatus
  violatesPublicInterest : FactStatus
  hasWrittenArbitrationAgreementForRearbitration : FactStatus

/-- 第 248 条输出：裁定不予执行、应当执行、不予执行后可重新仲裁及可向法院起诉。 -/
@[legal_model] structure Art248Outcome where
  ruleNonEnforcement : FactStatus
  mustEnforce : FactStatus
  rearbitrationPermitted : FactStatus
  litigationPermitted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art248DomesticArbitralAwardEnforcement : LegalModel (Art248Facts → Art248Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 248) "1"
      "对依法设立的仲裁机构的裁决，一方当事人不履行的，对方当事人可以向有管辖权的人民法院申请执行。受申请的人民法院应当执行。")
    "国内仲裁裁决经合议庭审查核实存在六项法定事由之一或法院认定违背社会公共利益的，裁定不予执行（送达双方与仲裁机构），当事人可依书面仲裁协议重新仲裁或起诉；无不予执行事由的应当执行。"
    "六项事由均须经合议庭审查核实；社会公共利益条款法院可依职权审查。"
    (fun f =>
      let anyGround := fsAny (art248NonEnforcementGrounds.expected.map f.collegialPanelVerifiedGround)
      let refuse := anyGround.or f.violatesPublicInterest
      let enforce := f.lawfullyEstablishedAwardAndDefault.and refuse.not
      ⟨refuse, enforce, refuse.and f.hasWrittenArbitrationAgreementForRearbitration, refuse⟩)
    (supporting := [
      art248NonEnforcementGrounds.asRelatedSupport "第248条第2款六项不予执行事由。",
      .related
        (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 248) "3-5"
          "人民法院认定执行该裁决违背社会公共利益的，裁定不予执行。\n裁定书应当送达双方当事人和仲裁机构。\n仲裁裁决被人民法院裁定不予执行的，当事人可以根据双方达成的书面仲裁协议重新申请仲裁，也可以向人民法院起诉。")
        "第248条第3至5款社会公共利益不予执行、裁定送达及重裁/起诉救济。"
    ])
    (externalFacts := ["是否属依法设立仲裁机构裁决且一方不履行", "合议庭是否核实六项事由之一", "执行裁决是否违背社会公共利益", "双方是否达成书面仲裁协议"])

theorem art248_full_tristate_spec (f : Art248Facts) :
    ((art248DomesticArbitralAwardEnforcement.expected f).ruleNonEnforcement = .established ↔
      (∃ g : Art248NonEnforcementGround, f.collegialPanelVerifiedGround g = .established) ∨
      f.violatesPublicInterest = .established) ∧
    ((art248DomesticArbitralAwardEnforcement.expected f).ruleNonEnforcement = .negated ↔
      (∀ g : Art248NonEnforcementGround, f.collegialPanelVerifiedGround g = .negated) ∧
      f.violatesPublicInterest = .negated) ∧
    ((art248DomesticArbitralAwardEnforcement.expected f).mustEnforce = .established ↔
      f.lawfullyEstablishedAwardAndDefault = .established ∧
      (∀ g : Art248NonEnforcementGround, f.collegialPanelVerifiedGround g = .negated) ∧
      f.violatesPublicInterest = .negated) ∧
    ((art248DomesticArbitralAwardEnforcement.expected f).mustEnforce = .negated ↔
      f.lawfullyEstablishedAwardAndDefault = .negated ∨
      (∃ g : Art248NonEnforcementGround, f.collegialPanelVerifiedGround g = .established) ∨
      f.violatesPublicInterest = .established) ∧
    ((art248DomesticArbitralAwardEnforcement.expected f).rearbitrationPermitted = .established ↔
      ((∃ g : Art248NonEnforcementGround, f.collegialPanelVerifiedGround g = .established) ∨
        f.violatesPublicInterest = .established) ∧
      f.hasWrittenArbitrationAgreementForRearbitration = .established) ∧
    ((art248DomesticArbitralAwardEnforcement.expected f).rearbitrationPermitted = .negated ↔
      ((∀ g : Art248NonEnforcementGround, f.collegialPanelVerifiedGround g = .negated) ∧
        f.violatesPublicInterest = .negated) ∨
      f.hasWrittenArbitrationAgreementForRearbitration = .negated) ∧
    ((art248DomesticArbitralAwardEnforcement.expected f).litigationPermitted =
      (art248DomesticArbitralAwardEnforcement.expected f).ruleNonEnforcement) := by
  have hmem : ∀ g : Art248NonEnforcementGround, g ∈ art248NonEnforcementGrounds.expected := by
    intro g; cases g <;> decide
  have hex : fsAny (art248NonEnforcementGrounds.expected.map f.collegialPanelVerifiedGround) = .established ↔
      ∃ g : Art248NonEnforcementGround, f.collegialPanelVerifiedGround g = .established := by
    simp only [fs_any_eq_established_iff, List.mem_map]
    exact ⟨fun ⟨_, ⟨g, _, rfl⟩, hg⟩ => ⟨g, hg⟩,
      fun ⟨g, hg⟩ => ⟨f.collegialPanelVerifiedGround g, ⟨g, hmem g, rfl⟩, hg⟩⟩
  have hneg : fsAny (art248NonEnforcementGrounds.expected.map f.collegialPanelVerifiedGround) = .negated ↔
      ∀ g : Art248NonEnforcementGround, f.collegialPanelVerifiedGround g = .negated := by
    simp only [fs_any_eq_negated_iff, List.mem_map]
    exact ⟨fun h g => h (f.collegialPanelVerifiedGround g) ⟨g, hmem g, rfl⟩,
      fun h _ ⟨g, _, heq⟩ => heq ▸ h g⟩
  simp [art248DomesticArbitralAwardEnforcement, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff, hex, hneg]

/-! ## 第 249 条：公证债权文书执行与确有错误不予执行 -/

/-- 第 249 条：公证债权文书执行与审查输入。 -/
@[legal_model] structure Art249Facts where
  lawfullyEndowedNotarizedDebtAndDefault : FactStatus
  notarizedInstrumentDefinitelyErroneous : FactStatus
  deriving DecidableEq, Repr

/-- 第 249 条输出：应当执行与裁定不予执行（送达双方和公证机关）。 -/
@[legal_model] structure Art249Outcome where
  mustEnforce : FactStatus
  ruleNonEnforcementAndServeNotary : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art249NotarizedDebtEnforcement : LegalModel (Art249Facts → Art249Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 249) "1-2"
      "对公证机关依法赋予强制执行效力的债权文书，一方当事人不履行的，对方当事人可以向有管辖权的人民法院申请执行，受申请的人民法院应当执行。\n公证债权文书确有错误的，人民法院裁定不予执行，并将裁定书送达双方当事人和公证机关。")
    "依法赋予强制执行效力的公证债权文书一方不履行时受申请法院应当执行；但公证债权文书确有错误的裁定不予执行并送达双方与公证机关。"
    "不予执行裁定送达对象包含公证机关，便于后续救济与执业监督。"
    (fun f =>
      ⟨f.lawfullyEndowedNotarizedDebtAndDefault.and f.notarizedInstrumentDefinitelyErroneous.not,
       f.notarizedInstrumentDefinitelyErroneous⟩)
    (externalFacts := ["是否属依法赋予强制执行效力的公证债权文书且一方不履行", "公证债权文书是否确有错误"])

theorem art249_full_tristate_spec (f : Art249Facts) :
    ((art249NotarizedDebtEnforcement.expected f).mustEnforce = .established ↔
      f.lawfullyEndowedNotarizedDebtAndDefault = .established ∧
      f.notarizedInstrumentDefinitelyErroneous = .negated) ∧
    ((art249NotarizedDebtEnforcement.expected f).mustEnforce = .negated ↔
      f.lawfullyEndowedNotarizedDebtAndDefault = .negated ∨
      f.notarizedInstrumentDefinitelyErroneous = .established) ∧
    ((art249NotarizedDebtEnforcement.expected f).ruleNonEnforcementAndServeNotary = .established ↔
      f.notarizedInstrumentDefinitelyErroneous = .established) ∧
    ((art249NotarizedDebtEnforcement.expected f).ruleNonEnforcementAndServeNotary = .negated ↔
      f.notarizedInstrumentDefinitelyErroneous = .negated) := by
  simp [art249NotarizedDebtEnforcement, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第 250 条：二年公历申请执行期间与三类起算点 -/

/-- 第 250 条第 2 款明列的三类申请执行期间起算点。 -/
@[legal_model, legal_non_action] inductive Art250AccrualTrigger where
  | specifiedPerformancePeriodEnd
  | installmentFinalPeriodEnd
  | unspecifiedPeriodEffectiveDate
  deriving DecidableEq, Repr

@[legal_model] def art250AccrualTriggers : LegalModel (List Art250AccrualTrigger) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 250) "2"
      "前款规定的期间，从法律文书规定履行期间的最后一日起计算；法律文书规定分期履行的，从最后一期履行期限届满之日起计算；法律文书未规定履行期间的，从法律文书生效之日起计算。")
    "第250条第2款区分规定履行期间最后一日、分期履行最后一期届满日及未规定履行期间之文书生效日三类起算点。"
    "注意2021年修正后分期履行统一自最后一期履行期限届满日起算（不再逐期分别起算）。"
    [.specifiedPerformancePeriodEnd, .installmentFinalPeriodEnd, .unspecifiedPeriodEffectiveDate]

@[legal_model] def art250AccrualTriggerTerms : LegalModel.EnumerationMapping art250AccrualTriggers :=
  art250AccrualTriggers.mapAtoms [
    ("从法律文书规定履行期间的最后一日起计算", .specifiedPerformancePeriodEnd),
    ("从最后一期履行期限届满之日起计算", .installmentFinalPeriodEnd),
    ("从法律文书生效之日起计算", .unspecifiedPeriodEffectiveDate)
  ]

/-- 第 250 条：二年公历申请执行时效输入。 -/
@[legal_model] structure Art250Facts where
  accrualTrigger : Art250AccrualTrigger
  accrualStartDate : Ymd
  applicationDate : Ymd
  limitationSuspendedOrInterrupted : FactStatus
  deriving DecidableEq, Repr

/-- 第 250 条输出：二年公历基准期内及考虑中止中断后的时效有效判定。 -/
@[legal_model] structure Art250Outcome where
  withinBaseTwoYears : FactStatus
  timelyWithSuspensionOrInterruption : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art250TwoYearEnforcementLimitation : LegalModel (Art250Facts → Art250Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 250) "1"
      "申请执行的期间为二年。申请执行时效的中止、中断，适用法律有关诉讼时效中止、中断的规定。")
    "申请执行期间为两个公历年，起算点依第250条第2款三类情形确定；存在法定诉讼时效中止、中断事由时准用民法典有关规则。"
    "采用精确公历加年（`Ymd.addYearsClamped? 2`），不以730天近似。"
    (fun f =>
      let base := withinCalendarYears f.accrualStartDate f.applicationDate 2
      ⟨base, base.or f.limitationSuspendedOrInterrupted⟩)
    (supporting := [art250AccrualTriggers.asRelatedSupport "第250条第2款三类起算点。"])
    (externalFacts := ["所属起算点类别与起算公历日", "申请执行公历日", "是否存在法定申请执行时效中止或中断事由"])

theorem art250_full_tristate_spec (f : Art250Facts) :
    ((art250TwoYearEnforcementLimitation.expected f).withinBaseTwoYears = .established ↔
      f.accrualStartDate.valid = true ∧ f.applicationDate.valid = true ∧
      f.applicationDate.lt f.accrualStartDate = false ∧
      ∃ c, f.accrualStartDate.addYearsClamped? 2 = some c ∧ f.applicationDate.le c = true) ∧
    ((art250TwoYearEnforcementLimitation.expected f).withinBaseTwoYears = .negated ↔
      f.accrualStartDate.valid = true ∧ f.applicationDate.valid = true ∧
      f.applicationDate.lt f.accrualStartDate = false ∧
      ∃ c, f.accrualStartDate.addYearsClamped? 2 = some c ∧ f.applicationDate.le c = false) ∧
    ((art250TwoYearEnforcementLimitation.expected f).timelyWithSuspensionOrInterruption =
      (art250TwoYearEnforcementLimitation.expected f).withinBaseTwoYears.or
        f.limitationSuspendedOrInterrupted) := by
  simp [art250TwoYearEnforcementLimitation, LegalModel.literal, withinCalendarYears_spec]

/-! ## 第 251 条：发出执行通知并可立即采取强制执行措施 -/

/-- 第 251 条：执行通知与立即强制执行输入。 -/
@[legal_model] structure Art251Facts where
  receivedApplicationOrTransfer : FactStatus
  deriving DecidableEq, Repr

/-- 第 251 条输出：应当发出执行通知与可立即采取强制执行措施。 -/
@[legal_model] structure Art251Outcome where
  mustIssueEnforcementNotice : FactStatus
  immediateCompulsoryMeasuresPermitted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art251NoticeAndImmediateMeasures : LegalModel (Art251Facts → Art251Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 251) "1"
      "执行员接到申请执行书或者移交执行书，应当向被执行人发出执行通知，并可以立即采取强制执行措施。")
    "执行员接到申请执行书或移交执行书后须向被执行人发出执行通知，并可直接立即采取强制执行措施（无需等待履行宽限期届满）。"
    "立即采取强制措施防范被执行人收到通知后转移财产。"
    (fun f => ⟨f.receivedApplicationOrTransfer, f.receivedApplicationOrTransfer⟩)
    (externalFacts := ["执行员是否已接到申请执行书或者移交执行书"])

theorem art251_full_tristate_spec (f : Art251Facts) :
    ((art251NoticeAndImmediateMeasures.expected f).mustIssueEnforcementNotice = .established ↔
      f.receivedApplicationOrTransfer = .established) ∧
    ((art251NoticeAndImmediateMeasures.expected f).mustIssueEnforcementNotice = .negated ↔
      f.receivedApplicationOrTransfer = .negated) ∧
    ((art251NoticeAndImmediateMeasures.expected f).immediateCompulsoryMeasuresPermitted =
      (art251NoticeAndImmediateMeasures.expected f).mustIssueEnforcementNotice) := by
  simp [art251NoticeAndImmediateMeasures, LegalModel.literal]

/-! ## 第 252 条：当前及前一年公历财产报告义务与拒报/虚报罚款拘留 -/

/-- 第 252 条：财产报告义务及回溯一年窗口输入。 -/
@[legal_model] structure Art252Facts where
  failedToPerformPerNotice : FactStatus
  noticeReceivedDate : Ymd
  assetEventDate : Ymd
  refusedOrFalselyReported : FactStatus
  deriving DecidableEq, Repr

/-- 第 252 条输出：触发财产报告义务、该笔历史财产落入前一年回溯窗口、可予罚款或拘留惩戒。 -/
@[legal_model] structure Art252Outcome where
  assetReportRequired : FactStatus
  eventInPriorOneYearReportWindow : FactStatus
  fineOrDetentionPermitted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art252AssetReportAndSanction : LegalModel (Art252Facts → Art252Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 252) "1"
      "被执行人未按执行通知履行法律文书确定的义务，应当报告当前以及收到执行通知之日前一年的财产情况。被执行人拒绝报告或者虚假报告的，人民法院可以根据情节轻重对被执行人或者其法定代理人、有关单位的主要负责人或者直接责任人员予以罚款、拘留。")
    "被执行人未按执行通知履行的，须报告当前及收到执行通知之日前一个公历年（前12个公历月）内的财产变动情况；拒绝报告或虚假报告的，法院可对被执行人或其法定代表人/主要负责人/直接责任人罚款、拘留。"
    "前一年回溯窗口采用精确公历月回溯（`Ymd.subMonthsClamped? 12`），不以365天近似；罚款拘留具体上限见第118、119条。"
    (fun f =>
      let inWin := inPriorCalendarMonthsWindow f.noticeReceivedDate f.assetEventDate 12
      ⟨f.failedToPerformPerNotice,
       f.failedToPerformPerNotice.and inWin,
       f.failedToPerformPerNotice.and f.refusedOrFalselyReported⟩)
    (externalFacts := ["被执行人是否未按执行通知履行义务", "收到执行通知公历日与待核查财产变动日", "是否存在拒绝报告或虚假报告行为"])

theorem art252_full_tristate_spec (f : Art252Facts) :
    ((art252AssetReportAndSanction.expected f).assetReportRequired = .established ↔
      f.failedToPerformPerNotice = .established) ∧
    ((art252AssetReportAndSanction.expected f).assetReportRequired = .negated ↔
      f.failedToPerformPerNotice = .negated) ∧
    ((art252AssetReportAndSanction.expected f).eventInPriorOneYearReportWindow = .established ↔
      f.failedToPerformPerNotice = .established ∧
      f.noticeReceivedDate.valid = true ∧ f.assetEventDate.valid = true ∧
      ∃ w, f.noticeReceivedDate.subMonthsClamped? 12 = some w ∧
        w.le f.assetEventDate = true ∧ f.assetEventDate.le f.noticeReceivedDate = true) ∧
    ((art252AssetReportAndSanction.expected f).eventInPriorOneYearReportWindow = .negated ↔
      f.failedToPerformPerNotice = .negated ∨
        (f.noticeReceivedDate.valid = true ∧ f.assetEventDate.valid = true ∧
          ∃ w, f.noticeReceivedDate.subMonthsClamped? 12 = some w ∧
            (w.le f.assetEventDate = false ∨ f.assetEventDate.le f.noticeReceivedDate = false))) ∧
    ((art252AssetReportAndSanction.expected f).fineOrDetentionPermitted = .established ↔
      f.failedToPerformPerNotice = .established ∧ f.refusedOrFalselyReported = .established) ∧
    ((art252AssetReportAndSanction.expected f).fineOrDetentionPermitted = .negated ↔
      f.failedToPerformPerNotice = .negated ∨ f.refusedOrFalselyReported = .negated) := by
  simp [art252AssetReportAndSanction, LegalModel.literal, inPriorCalendarMonthsWindow_spec,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 匿名临界回归样例 -/

example : (art250TwoYearEnforcementLimitation.expected
    ⟨.installmentFinalPeriodEnd, ⟨2024, 2, 29⟩, ⟨2026, 2, 28⟩, .negated⟩).withinBaseTwoYears = .established := by decide
example : (art250TwoYearEnforcementLimitation.expected
    ⟨.installmentFinalPeriodEnd, ⟨2024, 2, 29⟩, ⟨2026, 3, 1⟩, .negated⟩).withinBaseTwoYears = .negated := by decide
example : (art252AssetReportAndSanction.expected
    ⟨.established, ⟨2024, 3, 15⟩, ⟨2023, 3, 15⟩, .negated⟩).eventInPriorOneYearReportWindow = .established := by decide
example : (art252AssetReportAndSanction.expected
    ⟨.established, ⟨2024, 3, 15⟩, ⟨2023, 3, 14⟩, .negated⟩).eventInPriorOneYearReportWindow = .negated := by decide

end CnLaw.Semantics.Procedural.CivilProcedurePart2.EnforcementGeneralAndApplication
