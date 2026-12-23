import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.Interpretation
import CnLaw.Semantics.Administrative.PrisonLaw.GeneralAndGovernance

/-!
# 《中华人民共和国监狱法》暂予监外执行、释放和安置帮教（第44–48、58–62条）

2026 年 4 月 30 日十四届全国人大常委会第二十二次会议修订，自 2026 年 11 月 1 日起施行
（全国目录 `cn_04_022`，官方文本锚点 `lexifina/china-law@8cfb75cfc5/法律/监狱法`）。

## 已建模条款与阅读导航
1. **第44–48条（第三章第三节 · 暂予监外执行）**：
   - 第44条：无期徒刑/有期徒刑适用范围（排除死缓）与病情诊断/妊娠检查/生活不能自理鉴别触发；
   - 第45条：监狱评审委员会评审、3个工作日公示与异议复核、病情严重必须立即暂予监外执行免公示但须3个工作日以内公告的紧急例外，以及省级监狱管理机关审核及疑难复杂重大集体讨论；
   - 第46条：批准决定送达与抄送主体，以及检察院1个自然月内递交书面意见、省级机关1个自然月内重新核查处理（使用精确 `TimePeriod.Ymd.addMonthsClamped?`，并登记起算日双候选解释与 `DisagreeOn` 见证）；
   - 第47条：收到决定书之日起10日以内移送社区矫正机构并通报改造情况与检察院；
   - 第48条：应当收监建议与决定、刑期届满办理释放、死亡通知及四类文书同时抄送检察院。
2. **第58–62条（第三章第五节 · 释放和安置帮教）**：
   - 第58条：期满或假释前出监教育；
   - 第59条：期满或赦免按期释放、发给释放证明书、衔接县级安置帮教机构、剥夺政治权利释放前通知公安机关及凭释放证明书办理户籍登记；
   - 第60–62条：地方政府教育引导与困难救助帮扶、社会力量参与安置帮教、就业就学社会保障平等权与反歧视。

## 共用计算口径与模型边界
- 全部事实前提采用三态 `FactStatus`，未知或无效公历日期失败关闭为 `.undetermined`。
- 全部自然月期限采用 `CnLaw.TimePeriod.Ymd.addMonthsClamped?`，零固定天数近似。
-/

namespace CnLaw.Semantics.Administrative.PrisonLaw.TemporaryExecutionAndRelease

open CnLaw CnLaw.Organization CnLaw.LegalModel CnLaw.TimePeriod CnLaw.Interpretation
open CnLaw.Semantics.Administrative.PrisonLaw.GeneralAndGovernance

@[legal_auxiliary "三态析取肯定充要引理"]
private theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三态否定肯定充要引理"]
private theorem not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三态合取否定充要引理"]
private theorem and_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三态否定之否定充要引理"]
private theorem not_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "三态布尔转换肯定充要引理"]
private theorem ofBool_established_iff (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

@[legal_auxiliary "三态布尔转换否定充要引理"]
private theorem ofBool_negated_iff (b : Bool) :
    FactStatus.ofBool b = .negated ↔ b = false := by
  cases b <;> decide


@[legal_auxiliary "精确自然月期限比较助手（排除起算日对应日规则，无效或倒置日期返回未定）"]
private def withinMonths (startDate actionDate : Ymd) (months : Nat) : FactStatus :=
  if !startDate.valid || !actionDate.valid then .undetermined
  else if actionDate.lt startDate then .undetermined
  else
    match startDate.addMonthsClamped? months with
    | none => .undetermined
    | some deadline => FactStatus.ofBool (actionDate.le deadline)

@[legal_auxiliary "精确自然月期限比较助手（计入起算日口径，供候选解释对照）"]
private def withinMonthsInclusive (startDate actionDate : Ymd) (months : Nat) : FactStatus :=
  if !startDate.valid || !actionDate.valid then .undetermined
  else if actionDate.lt startDate then .undetermined
  else
    match startDate.addMonthsInclusive? months with
    | none => .undetermined
    | some deadline => FactStatus.ofBool (actionDate.le deadline)

/-! ## 第44条：暂予监外执行适用对象、书面申请与医学鉴别 -/

/-- 第44条第2款明列的三类诊断、检查与鉴别程序。 -/
@[legal_model, legal_non_action] inductive OutsideExecutionAssessmentKind where
  | medicalDiagnosis
  | pregnancyExamination
  | selfCareInabilityAssessment
  deriving DecidableEq, Repr

@[legal_model] def art44Assessments : LegalModel (List OutsideExecutionAssessmentKind) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 44) "2"
    "罪犯本人或者其亲属、监护人可以向监狱提出暂予监外执行的书面申请。监狱根据书面申请或者实际情况认为罪犯需要暂予监外执行的，应当组织对罪犯进行病情诊断、妊娠检查或者生活不能自理鉴别。").literalModel
    "罪犯本人、亲属或监护人可书面申请；监狱依书面申请或实际情况认为需要暂予监外执行的，应当组织病情诊断、妊娠检查或生活不能自理鉴别。"
    "三类鉴别依对应法定情形启动。"
    [.medicalDiagnosis, .pregnancyExamination, .selfCareInabilityAssessment]

@[legal_model] def art44AssessmentsMap : EnumerationMapping art44Assessments :=
  art44Assessments.mapAtoms
    [("病情诊断", .medicalDiagnosis),
     ("妊娠检查", .pregnancyExamination),
     ("生活不能自理鉴别", .selfCareInabilityAssessment)]

/-- 第44条核查输入。 -/
@[legal_model] structure Art44OutsideExecutionFacts where
  sentenceKind : Option PrisonSentenceKind
  servingInPrison : FactStatus
  meetsCplOutsideConditions : FactStatus
  writtenApplicationSubmitted : FactStatus
  prisonDeemsNecessaryFromActualSituation : FactStatus
  deriving DecidableEq, Repr

/-- 第44条双输出：`(第1款可以暂予监外执行资格, 第2款应当组织医学诊断/检查/鉴别)`。 -/
@[legal_model] structure Art44OutsideExecutionResult where
  eligibleForOutsideExecution : FactStatus
  assessmentDutyTriggered : FactStatus
  deriving DecidableEq, Repr

/-- 第44条：仅限被判处无期徒刑、有期徒刑在监狱内服刑的罪犯（死刑缓期二年执行恒否定）；依申请或实际情形认为需要时须组织鉴别。 -/
@[legal_model] def art44OutsideExecutionModel :
    LegalModel (Art44OutsideExecutionFacts → Art44OutsideExecutionResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 44) "1"
    "对于被判处无期徒刑、有期徒刑在监狱内服刑的罪犯，符合《中华人民共和国刑事诉讼法》规定的暂予监外执行条件的，可以暂予监外执行。").literalModel
    "暂予监外执行适用对象为在监狱内服刑的无期徒刑或有期徒刑罪犯（排除死刑缓期二年执行），且须符合刑诉法条件；监狱依书面申请或实际情况认为需要时应当组织诊断、检查或鉴别。"
    "是否最终批准另依第45条程序核定。"
    (fun f =>
      let sentenceOk : FactStatus :=
        match f.sentenceKind with
        | none => .undetermined
        | some .deathSentenceTwoYearReprieve => .negated
        | some .lifeImprisonment | some .fixedTermImprisonment => .established
      { eligibleForOutsideExecution := FactStatus.all [sentenceOk, f.servingInPrison, f.meetsCplOutsideConditions]
        assessmentDutyTriggered := f.writtenApplicationSubmitted.or f.prisonDeemsNecessaryFromActualSituation })
    (supporting := [.related art44Assessments.reading.source "第44条第2款规定书面申请与组织诊断检查鉴别义务。"])

theorem art44_outside_execution_iff (f : Art44OutsideExecutionFacts) :
    ((art44OutsideExecutionModel.expected f).eligibleForOutsideExecution = .established ↔
      (f.sentenceKind = some .lifeImprisonment ∨ f.sentenceKind = some .fixedTermImprisonment) ∧
      f.servingInPrison = .established ∧
      f.meetsCplOutsideConditions = .established) ∧
    ((art44OutsideExecutionModel.expected f).eligibleForOutsideExecution = .negated ↔
      f.sentenceKind = some .deathSentenceTwoYearReprieve ∨
      f.servingInPrison = .negated ∨
      f.meetsCplOutsideConditions = .negated) ∧
    ((art44OutsideExecutionModel.expected f).assessmentDutyTriggered = .established ↔
      f.writtenApplicationSubmitted = .established ∨ f.prisonDeemsNecessaryFromActualSituation = .established) ∧
    ((art44OutsideExecutionModel.expected f).assessmentDutyTriggered = .negated ↔
      f.writtenApplicationSubmitted = .negated ∧ f.prisonDeemsNecessaryFromActualSituation = .negated) := by
  rcases f with ⟨sk, srv, cpl, app, act⟩
  cases sk with
  | none =>
    simp [art44OutsideExecutionModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.all, FactStatus.and_eq_established_iff, and_negated_iff,
      or_established_iff, FactStatus.or_eq_negated_iff]
  | some s =>
    cases s <;>
      simp [art44OutsideExecutionModel, LawSource.SourceText.literalModel, LegalModel.literal,
        FactStatus.all, FactStatus.and_eq_established_iff, and_negated_iff,
        or_established_iff, FactStatus.or_eq_negated_iff]

/-! ## 第45条：暂予监外执行评审、3个工作日公示与紧急公告例外、省级审核 -/

/-- 第45条核查输入。 -/
@[legal_model] structure Art45ApprovalProcedureFacts where
  prisonCommitteeApproved : FactStatus
  criticallyIllNeedsImmediate : FactStatus
  publicityWorkdays : Option Nat
  prisonerObjected : FactStatus
  objectionReviewedAndRejected : FactStatus
  prisonLeadershipCollectiveDecision : FactStatus
  copiedToProcuratorate : FactStatus
  emergencyPostAnnouncementWorkdays : Option Nat
  provincialCommitteeReviewed : FactStatus
  isDifficultComplexOrMajor : FactStatus
  provincialLeadershipCollectiveDecision : FactStatus
  deriving DecidableEq, Repr

/-- 第45条三输出：`(监狱提出建议程序合规, 紧急免公示情形下事后3个工作日公告合规, 省级监狱管理机关审核程序合规)`。 -/
@[legal_model] structure Art45ApprovalProcedureResult where
  prisonProposalProcedureValid : FactStatus
  emergencyPostAnnouncementValid : FactStatus
  provincialReviewValid : FactStatus
  deriving DecidableEq, Repr

/-- 第45条：常规路径须3个工作日公示、异议复核不成立或无异议且集体讨论并抄送检察院；病情严重必须立即执行的免事前公示但须事后3个工作日以内公告；省级审核遇疑难复杂重大须负责人集体讨论。 -/
@[legal_model] def art45ApprovalProcedureModel :
    LegalModel (Art45ApprovalProcedureFacts → Art45ApprovalProcedureResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 45) "2"
    "提出暂予监外执行建议，应当经监狱暂予监外执行评审委员会评审。评审后同意对罪犯提请暂予监外执行的，应当在监狱内进行公示。公示期为三个工作日。公示期内，罪犯对公示内容提出异议的，监狱暂予监外执行评审委员会应当进行复核。公示无异议或者经复核异议不成立的，经监狱负责人集体讨论决定提出暂予监外执行建议。对病情严重必须立即暂予监外执行的，可以不公示，但应当在暂予监外执行后三个工作日以内在监狱内进行公告。").literalModel
    "监狱提请暂予监外执行须经评审委员会评审、3个工作日公示（遇异议须复核不成立）、负责人集体讨论并抄送检察院；病情严重必须立即暂予监外执行时可免事前公示，但须于执行后3个工作日以内公告；省级机关须经评审委员会审核，疑难复杂重大须负责人集体讨论决定。"
    "公示期满3个工作日（≥3）与紧急事后公告3个工作日以内（≤3）均按第120条含本数。"
    (fun f =>
      let pubDaysOk : FactStatus :=
        match f.publicityWorkdays with | none => .undetermined | some d => .ofBool (decide (3 ≤ d))
      let pubClear := pubDaysOk.and (f.prisonerObjected.not.or f.objectionReviewedAndRejected)
      let pubStep := f.criticallyIllNeedsImmediate.or pubClear
      let postDaysOk : FactStatus :=
        match f.emergencyPostAnnouncementWorkdays with | none => .undetermined | some d => .ofBool (decide (d ≤ 3))
      { prisonProposalProcedureValid := FactStatus.all
          [f.prisonCommitteeApproved, pubStep, f.prisonLeadershipCollectiveDecision, f.copiedToProcuratorate]
        emergencyPostAnnouncementValid := f.criticallyIllNeedsImmediate.not.or postDaysOk
        provincialReviewValid := f.provincialCommitteeReviewed.and
          (f.isDifficultComplexOrMajor.not.or f.provincialLeadershipCollectiveDecision) })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 45) "1"
         "暂予监外执行，由监狱提出书面建议，报省、自治区、直辖市监狱管理机关批准，并抄送人民检察院。人民检察院可以向监狱管理机关提出书面意见。")
         "第45条第1款规定书面建议、省级批准及抄送检察院。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 45) "3"
         "暂予监外执行建议，应当经省、自治区、直辖市监狱管理机关暂予监外执行评审委员会审核，疑难、复杂、重大的，由监狱管理机关负责人集体讨论决定。")
         "第45条第3款规定省级评审委员会审核及疑难复杂重大集体讨论决定。"])

theorem art45_approval_procedure_iff (f : Art45ApprovalProcedureFacts) :
    ((art45ApprovalProcedureModel.expected f).prisonProposalProcedureValid = .established ↔
      f.prisonCommitteeApproved = .established ∧
      (f.criticallyIllNeedsImmediate = .established ∨
        ((∃ d, f.publicityWorkdays = some d ∧ 3 ≤ d) ∧
         (f.prisonerObjected = .negated ∨ f.objectionReviewedAndRejected = .established))) ∧
      f.prisonLeadershipCollectiveDecision = .established ∧
      f.copiedToProcuratorate = .established) ∧
    ((art45ApprovalProcedureModel.expected f).prisonProposalProcedureValid = .negated ↔
      f.prisonCommitteeApproved = .negated ∨
      (f.criticallyIllNeedsImmediate = .negated ∧
        ((∃ d, f.publicityWorkdays = some d ∧ d < 3) ∨
         (f.prisonerObjected = .established ∧ f.objectionReviewedAndRejected = .negated))) ∨
      f.prisonLeadershipCollectiveDecision = .negated ∨
      f.copiedToProcuratorate = .negated) ∧
    ((art45ApprovalProcedureModel.expected f).emergencyPostAnnouncementValid = .established ↔
      f.criticallyIllNeedsImmediate = .negated ∨
      (∃ d, f.emergencyPostAnnouncementWorkdays = some d ∧ d ≤ 3)) ∧
    ((art45ApprovalProcedureModel.expected f).emergencyPostAnnouncementValid = .negated ↔
      f.criticallyIllNeedsImmediate = .established ∧
      (∃ d, f.emergencyPostAnnouncementWorkdays = some d ∧ 3 < d)) ∧
    ((art45ApprovalProcedureModel.expected f).provincialReviewValid = .established ↔
      f.provincialCommitteeReviewed = .established ∧
      (f.isDifficultComplexOrMajor = .negated ∨ f.provincialLeadershipCollectiveDecision = .established)) ∧
    ((art45ApprovalProcedureModel.expected f).provincialReviewValid = .negated ↔
      f.provincialCommitteeReviewed = .negated ∨
      (f.isDifficultComplexOrMajor = .established ∧ f.provincialLeadershipCollectiveDecision = .negated)) := by
  rcases f with ⟨pca, crit, pub, obj, rej, lead, cop, post, prev, diff, plead⟩
  cases pub <;> cases post <;>
    simp [art45ApprovalProcedureModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.all, FactStatus.and_eq_established_iff, and_negated_iff,
      or_established_iff, FactStatus.or_eq_negated_iff,
      not_established_iff, not_negated_iff, ofBool_established_iff, ofBool_negated_iff]

/-! ## 第46条：批准决定送达抄送与检察院一个月监督及一个月重新核查 -/

/-- 第46条第1款明列的暂予监外执行决定书送达与抄送机关。 -/
@[legal_model, legal_non_action] inductive Art46DecisionRecipient where
  | prison
  | communityCorrectionsInstitution
  | sameLevelProcuratorate
  | sentencingPeoplesCourt
  | executionPlacePublicSecurity
  deriving DecidableEq, Repr

@[legal_model] def art46Recipients : LegalModel (List Art46DecisionRecipient) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 46) "1"
    "省、自治区、直辖市监狱管理机关批准暂予监外执行的，应当将暂予监外执行决定书送达监狱和执行地社区矫正机构，并抄送同级人民检察院、作出生效裁判的人民法院以及社区矫正执行地公安机关。").literalModel
    "决定书送达监狱与执行地社区矫正机构，并抄送同级检察院、原生效裁判法院与社区矫正执行地公安机关。"
    "五类机关送达/抄送缺一不可。"
    [.prison, .communityCorrectionsInstitution, .sameLevelProcuratorate,
     .sentencingPeoplesCourt, .executionPlacePublicSecurity]

@[legal_model] def art46RecipientsMap : EnumerationMapping art46Recipients :=
  art46Recipients.mapAtoms
    [("监狱", .prison),
     ("执行地社区矫正机构", .communityCorrectionsInstitution),
     ("同级人民检察院", .sameLevelProcuratorate),
     ("作出生效裁判的人民法院", .sentencingPeoplesCourt),
     ("社区矫正执行地公安机关", .executionPlacePublicSecurity)]

/-- 第46条核查输入。 -/
@[legal_model] structure Art46ReviewAndServiceFacts where
  approvedByProvincialAdmin : FactStatus
  servedToPrisonAndCommunityCorrections : FactStatus
  copiedToProcuratorateCourtAndPolice : FactStatus
  procuratorateDeemsImproper : FactStatus
  decisionReceiptDate : Ymd
  procuratorateOpinionDate : Ymd
  reexaminationDecisionDate : Ymd
  reexaminedImmediately : FactStatus
  deriving DecidableEq, Repr

/-- 第46条三输出：`(第1款送达抄送完备, 第2款检察院1个月内递交书面意见合限, 第2款省级机关立即核查并于1个月内处理合限)`。 -/
@[legal_model] structure Art46ReviewAndServiceResult where
  serviceAndCopyComplete : FactStatus
  procuratorateOpinionTimely : FactStatus
  reexaminationTimely : FactStatus
  deriving DecidableEq, Repr

/-- 第46条：送达抄送五类机关，及检察院1个月内递交意见、省级机关1个月内重新核查处理（精确公历月）。 -/
@[legal_model] def art46ReviewAndServiceModel :
    LegalModel (Art46ReviewAndServiceFacts → Art46ReviewAndServiceResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 46) "2"
    "人民检察院认为对罪犯适用暂予监外执行不当的，应当自接到暂予监外执行决定书之日起一个月以内将书面意见递交批准暂予监外执行的监狱管理机关，批准暂予监外执行的监狱管理机关接到人民检察院的书面意见后，应当立即对该决定进行重新核查，并在一个月以内作出处理。").literalModel
    "批准后须送达并抄送五类法定机关；检察院认为不当的须自接到决定书之日起1个自然月内递交书面意见，省级监狱管理机关须立即重新核查并于接到意见后1个自然月内作出处理。"
    "两段一个月均使用精确 `Ymd.addMonthsClamped? 1`，无效日期或时间倒置均失败关闭为 `.undetermined`。"
    (fun f =>
      let opTimely := withinMonths f.decisionReceiptDate f.procuratorateOpinionDate 1
      let reTimely := withinMonths f.procuratorateOpinionDate f.reexaminationDecisionDate 1
      { serviceAndCopyComplete := FactStatus.all
          [f.approvedByProvincialAdmin, f.servedToPrisonAndCommunityCorrections,
           f.copiedToProcuratorateCourtAndPolice]
        procuratorateOpinionTimely := f.procuratorateDeemsImproper.and opTimely
        reexaminationTimely := FactStatus.all
          [f.procuratorateDeemsImproper, f.reexaminedImmediately, reTimely] })
    (supporting := [.related art46Recipients.reading.source "第46条第1款规定批准决定书的送达与抄送机关。"])

theorem art46_review_and_service_iff (f : Art46ReviewAndServiceFacts) :
    ((art46ReviewAndServiceModel.expected f).serviceAndCopyComplete = .established ↔
      f.approvedByProvincialAdmin = .established ∧
      f.servedToPrisonAndCommunityCorrections = .established ∧
      f.copiedToProcuratorateCourtAndPolice = .established) ∧
    ((art46ReviewAndServiceModel.expected f).serviceAndCopyComplete = .negated ↔
      f.approvedByProvincialAdmin = .negated ∨
      f.servedToPrisonAndCommunityCorrections = .negated ∨
      f.copiedToProcuratorateCourtAndPolice = .negated) ∧
    ((art46ReviewAndServiceModel.expected f).procuratorateOpinionTimely = .established ↔
      f.procuratorateDeemsImproper = .established ∧
      f.decisionReceiptDate.valid = true ∧ f.procuratorateOpinionDate.valid = true ∧
      f.procuratorateOpinionDate.lt f.decisionReceiptDate = false ∧
      ∃ d, f.decisionReceiptDate.addMonthsClamped? 1 = some d ∧ f.procuratorateOpinionDate.le d = true) ∧
    ((art46ReviewAndServiceModel.expected f).procuratorateOpinionTimely = .negated ↔
      f.procuratorateDeemsImproper = .negated ∨
      (f.decisionReceiptDate.valid = true ∧ f.procuratorateOpinionDate.valid = true ∧
       f.procuratorateOpinionDate.lt f.decisionReceiptDate = false ∧
       ∃ d, f.decisionReceiptDate.addMonthsClamped? 1 = some d ∧ f.procuratorateOpinionDate.le d = false)) ∧
    ((art46ReviewAndServiceModel.expected f).reexaminationTimely = .established ↔
      f.procuratorateDeemsImproper = .established ∧
      f.reexaminedImmediately = .established ∧
      f.procuratorateOpinionDate.valid = true ∧ f.reexaminationDecisionDate.valid = true ∧
      f.reexaminationDecisionDate.lt f.procuratorateOpinionDate = false ∧
      ∃ d, f.procuratorateOpinionDate.addMonthsClamped? 1 = some d ∧ f.reexaminationDecisionDate.le d = true) ∧
    ((art46ReviewAndServiceModel.expected f).reexaminationTimely = .negated ↔
      f.procuratorateDeemsImproper = .negated ∨
      f.reexaminedImmediately = .negated ∨
      (f.procuratorateOpinionDate.valid = true ∧ f.reexaminationDecisionDate.valid = true ∧
       f.reexaminationDecisionDate.lt f.procuratorateOpinionDate = false ∧
       ∃ d, f.procuratorateOpinionDate.addMonthsClamped? 1 = some d ∧ f.reexaminationDecisionDate.le d = false)) := by
  rcases f with ⟨app, srv, cop, imp, dr, op, re, imm⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [art46ReviewAndServiceModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.all, FactStatus.and_eq_established_iff]
  · simp [art46ReviewAndServiceModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.all, and_negated_iff]
  · simp only [art46ReviewAndServiceModel, LawSource.SourceText.literalModel, LegalModel.literal, withinMonths]
    cases hv1 : dr.valid <;> cases hv2 : op.valid <;> cases hlt : op.lt dr
    all_goals try simp [FactStatus.and_eq_established_iff]
    cases hm : dr.addMonthsClamped? 1 <;>
      simp [ofBool_established_iff]
  · simp only [art46ReviewAndServiceModel, LawSource.SourceText.literalModel, LegalModel.literal, withinMonths]
    cases hv1 : dr.valid <;> cases hv2 : op.valid <;> cases hlt : op.lt dr
    all_goals try simp [and_negated_iff]
    cases hm : dr.addMonthsClamped? 1 <;>
      simp [ofBool_negated_iff]
  · simp only [art46ReviewAndServiceModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.all, withinMonths]
    cases hv1 : op.valid <;> cases hv2 : re.valid <;> cases hlt : re.lt op
    all_goals try simp [FactStatus.and_eq_established_iff]
    cases hm : op.addMonthsClamped? 1 <;>
      simp [ofBool_established_iff]
  · simp only [art46ReviewAndServiceModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.all, withinMonths]
    cases hv1 : op.valid <;> cases hv2 : re.valid <;> cases hlt : re.lt op
    all_goals try simp [and_negated_iff]
    cases hm : op.addMonthsClamped? 1 <;>
      simp [ofBool_negated_iff]

/-- 第46条“自接到之日起一个月以内”双候选起算日读法（排除起算日 vs 计入起算日）。 -/
@[legal_model] def art46StartDayExcludedCandidate : Candidate (Ymd × Ymd) where
  id := "prison_art46_one_month_start_excluded"
  provisionId := "cn_04_022#art46"
  methods := [.systematic]
  basis := { kind := .statutoryText, sourceTitle := "监狱法第46条结合刑诉法期间排除起算日通则", effectiveDate := some 20261101 }
  status := .unverified
  applies := fun p => p.1.valid = true ∧ p.2.valid = true ∧ p.2.lt p.1 = false
  holds := fun p => withinMonths p.1 p.2 1 = .established

@[legal_model] def art46StartDayIncludedCandidate : Candidate (Ymd × Ymd) where
  id := "prison_art46_one_month_start_included"
  provisionId := "cn_04_022#art46"
  methods := [.literal]
  basis := { kind := .statutoryText, sourceTitle := "监狱法第46条“自接到之日起”含起算日字面读法", effectiveDate := some 20261101 }
  status := .unverified
  applies := fun p => p.1.valid = true ∧ p.2.valid = true ∧ p.2.lt p.1 = false
  holds := fun p => withinMonthsInclusive p.1 p.2 1 = .established

@[legal_model] def art46StartDayCandidatesModel : LegalModel (Candidate (Ymd × Ymd) × Candidate (Ymd × Ymd)) :=
  art46ReviewAndServiceModel.withExpected (art46StartDayExcludedCandidate, art46StartDayIncludedCandidate)

theorem art46_start_day_disagree_domain_iff (rd op : Ymd)
    (hrv : rd.valid = true) (hov : op.valid = true) (hlt : op.lt rd = false) :
    (art46StartDayExcludedCandidate.holds (rd, op) ∧ ¬ art46StartDayIncludedCandidate.holds (rd, op)) ↔
      (∃ dEx dIn, rd.addMonthsClamped? 1 = some dEx ∧ rd.addMonthsInclusive? 1 = some dIn ∧
        op.le dEx = true ∧ op.le dIn = false) := by
  have hInNe : rd.addMonthsInclusive? 1 ≠ none := by
    unfold Ymd.addMonthsInclusive?
    simp [hrv]
    split <;> simp
  simp only [art46StartDayExcludedCandidate, art46StartDayIncludedCandidate,
    withinMonths, withinMonthsInclusive, hrv, hov, hlt]
  cases hEx : rd.addMonthsClamped? 1 <;> cases hIn : rd.addMonthsInclusive? 1
  · exact absurd hIn hInNe
  · simp [ofBool_established_iff]
  · exact absurd hIn hInNe
  · simp [ofBool_established_iff]

theorem art46_start_day_disagreeOn :
    DisagreeOn (fun p : Ymd × Ymd => p.1.valid = true ∧ p.2.valid = true ∧ p.2.lt p.1 = false)
      art46StartDayExcludedCandidate.holds art46StartDayIncludedCandidate.holds := by
  refine ⟨({ year := 2026, month := 11, day := 15 }, { year := 2026, month := 12, day := 15 }), ?_, ?_⟩
  · decide
  · left
    simp only [art46StartDayExcludedCandidate, art46StartDayIncludedCandidate]
    constructor <;> decide

/-! ## 第47条：十日以内移送社区矫正机构并通报改造情况与检察院 -/

/-- 第47条核查输入。 -/
@[legal_model] structure Art47TransferFacts where
  receivedDecision : FactStatus
  transferElapsedDays : Option Nat
  transferredToCommunityCorrections : FactStatus
  briefedReformStatus : FactStatus
  notifiedProcuratorateTimely : FactStatus
  deriving DecidableEq, Repr

/-- 第47条：收到决定书之日起十日以内（含第10日）移送社区矫正机构、通报改造情况并及时通报检察院。 -/
@[legal_model] def art47TransferModel : LegalModel (Art47TransferFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 47) "1"
    "对暂予监外执行的罪犯，依法实行社区矫正，由社区矫正机构负责执行。原关押监狱应当自收到暂予监外执行决定书之日起十日以内将罪犯移送社区矫正机构，通报罪犯改造情况，并及时将罪犯移送情况通报人民检察院。").literalModel
    "原关押监狱须自收到决定书之日起10日以内（含第10日）移送社区矫正机构、通报罪犯改造情况并及时通报人民检察院。"
    "移送日数未核定时保持 `.undetermined`；第10日合规、第11日超期。"
    (fun f =>
      let timely : FactStatus :=
        match f.transferElapsedDays with | none => .undetermined | some d => .ofBool (decide (d ≤ 10))
      FactStatus.all
        [f.receivedDecision, timely, f.transferredToCommunityCorrections,
         f.briefedReformStatus, f.notifiedProcuratorateTimely])

theorem art47_transfer_iff (f : Art47TransferFacts) :
    (art47TransferModel.expected f = .established ↔
      f.receivedDecision = .established ∧
      (∃ d, f.transferElapsedDays = some d ∧ d ≤ 10) ∧
      f.transferredToCommunityCorrections = .established ∧
      f.briefedReformStatus = .established ∧
      f.notifiedProcuratorateTimely = .established) ∧
    (art47TransferModel.expected f = .negated ↔
      f.receivedDecision = .negated ∨
      (∃ d, f.transferElapsedDays = some d ∧ 10 < d) ∨
      f.transferredToCommunityCorrections = .negated ∨
      f.briefedReformStatus = .negated ∨
      f.notifiedProcuratorateTimely = .negated) := by
  rcases f with ⟨r, td, tr, br, np⟩
  cases td <;>
    simp [art47TransferModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.all, FactStatus.and_eq_established_iff, and_negated_iff,
      ofBool_established_iff, ofBool_negated_iff]

/-! ## 第48条：暂予监外执行收监、期满释放、死亡通知与四类文书同时抄送检察院 -/

/-- 第48条第3款明列应当同时抄送人民检察院的四类文书。 -/
@[legal_model, legal_non_action] inductive Art48ProcuratorateCopyDoc where
  | reincarcerationProposal
  | reincarcerationDecision
  | releaseCertificate
  | deathProofMaterials
  deriving DecidableEq, Repr

@[legal_model] def art48CopyDocs : LegalModel (List Art48ProcuratorateCopyDoc) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 48) "3"
    "收监执行建议书、收监执行决定书、刑满释放证明书、死亡证明材料应当同时抄送人民检察院。").literalModel
    "暂予监外执行终结环节形成的四类文书一律应当同时抄送人民检察院。"
    "四类文书与前两款收监、期满释放、死亡情形一一衔接。"
    [.reincarcerationProposal, .reincarcerationDecision, .releaseCertificate, .deathProofMaterials]

@[legal_model] def art48CopyDocsMap : EnumerationMapping art48CopyDocs :=
  art48CopyDocs.mapAtoms
    [("收监执行建议书", .reincarcerationProposal),
     ("收监执行决定书", .reincarcerationDecision),
     ("刑满释放证明书", .releaseCertificate),
     ("死亡证明材料", .deathProofMaterials)]

/-- 第48条核查输入。 -/
@[legal_model] structure Art48TerminationFacts where
  hasCplReincarcerationGround : FactStatus
  sentenceExpired : FactStatus
  diedDuringOutsideExecution : FactStatus
  docKind : Art48ProcuratorateCopyDoc
  docIssued : FactStatus
  copiedToProcuratorateSimultaneously : FactStatus
  deriving DecidableEq, Repr

/-- 第48条四输出：`(社区矫正机构提出收监建议, 监狱办理刑满释放, 及时通知原批准机关死亡, 文书同时抄送检察院合规)`。 -/
@[legal_model] structure Art48TerminationResult where
  reincarcerationProposalRequired : FactStatus
  expiryReleaseRequired : FactStatus
  deathNoticeRequired : FactStatus
  procuratorateCopyCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第48条：区分收监建议、刑满释放、死亡通知及对应文书同时抄送人民检察院四项义务。 -/
@[legal_model] def art48TerminationModel :
    LegalModel (Art48TerminationFacts → Art48TerminationResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 48) "1"
    "暂予监外执行的罪犯具有《中华人民共和国刑事诉讼法》规定的应当收监情形的，社区矫正机构应当向执行地或者原批准暂予监外执行的监狱管理机关提出收监执行建议，监狱管理机关应当依法作出决定；刑期届满的，由原关押或者接收罪犯档案的监狱依法办理刑满释放手续。").literalModel
    "暂予监外执行罪犯遇法定收监情形须由社区矫正机构向执行地或原批准省级监狱管理机关提请收监；刑期届满由原关押或接收档案监狱办释放；死亡时及时通知原批准机关；四类文书出具时均须同时抄送检察院。"
    "四项结果独立输出，文书抄送按实际出具文书种类逐件核验。"
    (fun f =>
      { reincarcerationProposalRequired := f.hasCplReincarcerationGround
        expiryReleaseRequired := f.sentenceExpired
        deathNoticeRequired := f.diedDuringOutsideExecution
        procuratorateCopyCompliant := f.docIssued.not.or f.copiedToProcuratorateSimultaneously })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 48) "2"
         "罪犯在暂予监外执行期间死亡的，社区矫正机构应当及时通知原批准暂予监外执行的监狱管理机关。")
         "第48条第2款规定暂予监外执行期间死亡通知义务。",
       .related art48CopyDocs.reading.source "第48条第3款规定四类文书同时抄送人民检察院。"])

theorem art48_termination_iff (f : Art48TerminationFacts) :
    ((art48TerminationModel.expected f).reincarcerationProposalRequired = .established ↔
      f.hasCplReincarcerationGround = .established) ∧
    ((art48TerminationModel.expected f).reincarcerationProposalRequired = .negated ↔
      f.hasCplReincarcerationGround = .negated) ∧
    ((art48TerminationModel.expected f).expiryReleaseRequired = .established ↔
      f.sentenceExpired = .established) ∧
    ((art48TerminationModel.expected f).expiryReleaseRequired = .negated ↔
      f.sentenceExpired = .negated) ∧
    ((art48TerminationModel.expected f).deathNoticeRequired = .established ↔
      f.diedDuringOutsideExecution = .established) ∧
    ((art48TerminationModel.expected f).deathNoticeRequired = .negated ↔
      f.diedDuringOutsideExecution = .negated) ∧
    ((art48TerminationModel.expected f).procuratorateCopyCompliant = .established ↔
      f.docIssued = .negated ∨ f.copiedToProcuratorateSimultaneously = .established) ∧
    ((art48TerminationModel.expected f).procuratorateCopyCompliant = .negated ↔
      f.docIssued = .established ∧ f.copiedToProcuratorateSimultaneously = .negated) := by
  rcases f with ⟨rc, ex, died, dk, iss, cop⟩
  cases dk <;>
    simp [art48TerminationModel, LawSource.SourceText.literalModel, LegalModel.literal,
      or_established_iff, FactStatus.or_eq_negated_iff,
      not_established_iff, not_negated_iff]

/-! ## 第58条：服刑期满或者假释前的出监教育 -/

/-- 第58条核查输入。 -/
@[legal_model] structure Art58PreReleaseEducationFacts where
  approachingSentenceExpiry : FactStatus
  approachingParole : FactStatus
  preReleaseEducationProvided : FactStatus
  deriving DecidableEq, Repr

/-- 第58条双输出：`(触发出监教育义务, 出监教育履行合规)`。 -/
@[legal_model] structure Art58PreReleaseEducationResult where
  educationRequired : FactStatus
  educationFulfilled : FactStatus
  deriving DecidableEq, Repr

/-- 第58条：罪犯服刑期满或者假释之前，监狱应当对其进行一定时间的出监教育。 -/
@[legal_model] def art58PreReleaseEducationModel :
    LegalModel (Art58PreReleaseEducationFacts → Art58PreReleaseEducationResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 58) "1"
    "监狱在罪犯服刑期满或者假释之前，应当对其进行一定时间的出监教育，以巩固教育改造成果，提高其出狱后尽快适应社会生活的能力，促进其顺利回归社会。").literalModel
    "服刑期满前与假释前均触发出监教育义务；具体“一定时间”由配套规章核定。"
    "两类出监路径任一成立即触发义务。"
    (fun f =>
      let req := f.approachingSentenceExpiry.or f.approachingParole
      { educationRequired := req
        educationFulfilled := req.and f.preReleaseEducationProvided })

theorem art58_pre_release_education_iff (f : Art58PreReleaseEducationFacts) :
    ((art58PreReleaseEducationModel.expected f).educationRequired = .established ↔
      f.approachingSentenceExpiry = .established ∨ f.approachingParole = .established) ∧
    ((art58PreReleaseEducationModel.expected f).educationRequired = .negated ↔
      f.approachingSentenceExpiry = .negated ∧ f.approachingParole = .negated) ∧
    ((art58PreReleaseEducationModel.expected f).educationFulfilled = .established ↔
      (f.approachingSentenceExpiry = .established ∨ f.approachingParole = .established) ∧
      f.preReleaseEducationProvided = .established) ∧
    ((art58PreReleaseEducationModel.expected f).educationFulfilled = .negated ↔
      (f.approachingSentenceExpiry = .negated ∧ f.approachingParole = .negated) ∨
      f.preReleaseEducationProvided = .negated) := by
  rcases f with ⟨a, b, c⟩
  simp [art58PreReleaseEducationModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, and_negated_iff,
    or_established_iff, FactStatus.or_eq_negated_iff]

/-! ## 第59条：按期释放、释放证明书、安置帮教衔接、剥政通知与户籍登记 -/

/-- 第59条核查输入。 -/
@[legal_model] structure Art59ReleaseFacts where
  sentenceExpired : FactStatus
  pardoned : FactStatus
  releasedOnTimeWithCertAndHandover : FactStatus
  sentencedToPoliticalRightsDeprivation : FactStatus
  notifiedPoliceBeforeRelease : FactStatus
  presentsReleaseCertificate : FactStatus
  deriving DecidableEq, Repr

/-- 第59条三输出：`(第1款按期释放发证衔接合规, 第2款剥政释放前通知公安合规, 第3款凭释放证明书办理户籍登记)`。 -/
@[legal_model] structure Art59ReleaseResult where
  releaseAndHandoverCompliant : FactStatus
  politicalRightsNoticeCompliant : FactStatus
  householdRegistrationEligible : FactStatus
  deriving DecidableEq, Repr

/-- 第59条：期满或赦免须按期释放、发给释放证明书并衔接县级安置帮教机构；附加剥政的须于释放前通知公安机关；释放后凭释放证明书办理户籍登记。 -/
@[legal_model] def art59ReleaseModel : LegalModel (Art59ReleaseFacts → Art59ReleaseResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 59) "1"
    "罪犯服刑期满或者被赦免后，监狱应当按期释放，发给释放证明书，并与罪犯户籍所在地或者居住地县级安置帮教机构做好人员衔接。").literalModel
    "服刑期满或被赦免触发按期释放、发给释放证明书与县级安置帮教衔接；判处剥夺政治权利的另须在释放前通知户籍地或居住地公安机关；释放后公安机关凭释放证明书办理户籍登记。"
    "未判处剥夺政治权利时，第2款前置通知义务不触发（合规输出成立）。"
    (fun f =>
      let due := f.sentenceExpired.or f.pardoned
      { releaseAndHandoverCompliant := due.and f.releasedOnTimeWithCertAndHandover
        politicalRightsNoticeCompliant := f.sentencedToPoliticalRightsDeprivation.not.or f.notifiedPoliceBeforeRelease
        householdRegistrationEligible := due.and f.presentsReleaseCertificate })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 59) "2"
         "罪犯被判处剥夺政治权利的，监狱应当在罪犯释放前通知其户籍所在地或者居住地公安机关，由公安机关执行。")
         "第59条第2款规定附加剥夺政治权利的释放前通知义务。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 59) "3"
         "罪犯释放后，公安机关凭释放证明书办理户籍登记。")
         "第59条第3款规定凭释放证明书办理户籍登记。"])

theorem art59_release_iff (f : Art59ReleaseFacts) :
    ((art59ReleaseModel.expected f).releaseAndHandoverCompliant = .established ↔
      (f.sentenceExpired = .established ∨ f.pardoned = .established) ∧
      f.releasedOnTimeWithCertAndHandover = .established) ∧
    ((art59ReleaseModel.expected f).releaseAndHandoverCompliant = .negated ↔
      (f.sentenceExpired = .negated ∧ f.pardoned = .negated) ∨
      f.releasedOnTimeWithCertAndHandover = .negated) ∧
    ((art59ReleaseModel.expected f).politicalRightsNoticeCompliant = .established ↔
      f.sentencedToPoliticalRightsDeprivation = .negated ∨ f.notifiedPoliceBeforeRelease = .established) ∧
    ((art59ReleaseModel.expected f).politicalRightsNoticeCompliant = .negated ↔
      f.sentencedToPoliticalRightsDeprivation = .established ∧ f.notifiedPoliceBeforeRelease = .negated) ∧
    ((art59ReleaseModel.expected f).householdRegistrationEligible = .established ↔
      (f.sentenceExpired = .established ∨ f.pardoned = .established) ∧
      f.presentsReleaseCertificate = .established) ∧
    ((art59ReleaseModel.expected f).householdRegistrationEligible = .negated ↔
      (f.sentenceExpired = .negated ∧ f.pardoned = .negated) ∨
      f.presentsReleaseCertificate = .negated) := by
  rcases f with ⟨ex, par, rel, pol, np, cert⟩
  simp [art59ReleaseModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, and_negated_iff,
    or_established_iff, FactStatus.or_eq_negated_iff,
    not_established_iff, not_negated_iff]

/-! ## 第60条：地方政府教育引导、就业社保支持与困难救助帮扶 -/

/-- 第60条核查输入。 -/
@[legal_model] structure Art60ResettlementFacts where
  isReleasedPerson : FactStatus
  inDomicileOrResidenceJurisdiction : FactStatus
  livingInDifficulty : FactStatus
  meetsPrescribedReliefConditions : FactStatus
  deriving DecidableEq, Repr

/-- 第60条双输出：`(第1款教育引导与就业社保支持触发, 第2款安置生活与依法救助帮扶触发)`。 -/
@[legal_model] structure Art60ResettlementResult where
  guidanceAndInsuranceSupportRequired : FactStatus
  difficultyReliefRequired : FactStatus
  deriving DecidableEq, Repr

/-- 第60条：一般刑满释放人员享第1款教育引导及创业社保支持；生活困难且符合规定条件者另触发第2款安置生活与救助帮扶。 -/
@[legal_model] def art60ResettlementModel : LegalModel (Art60ResettlementFacts → Art60ResettlementResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 60) "1"
    "对刑满释放人员，户籍所在地或者居住地人民政府组织开展教育引导，鼓励支持其自主创业、自谋职业，引导其参加社会保险，促进其重新融入社会。").literalModel
    "户籍所在地或居住地人民政府对刑满释放人员承担教育引导和创业就业社保支持职责；对生活困难且符合规定条件者另负安置生活与依法救助帮扶义务。"
    "两款要件分层触发，生活困难与符合规定条件须同时成立方触发第2款救助帮扶。"
    (fun f =>
      let base := f.isReleasedPerson.and f.inDomicileOrResidenceJurisdiction
      { guidanceAndInsuranceSupportRequired := base
        difficultyReliefRequired := FactStatus.all [base, f.livingInDifficulty, f.meetsPrescribedReliefConditions] })
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 60) "2"
      "刑满释放人员生活困难且符合规定条件的，户籍所在地或者居住地人民政府帮助其安置生活，依法给予救助帮扶。")
      "第60条第2款规定困难刑满释放人员安置与救助帮扶。"])

theorem art60_resettlement_iff (f : Art60ResettlementFacts) :
    ((art60ResettlementModel.expected f).guidanceAndInsuranceSupportRequired = .established ↔
      f.isReleasedPerson = .established ∧ f.inDomicileOrResidenceJurisdiction = .established) ∧
    ((art60ResettlementModel.expected f).guidanceAndInsuranceSupportRequired = .negated ↔
      f.isReleasedPerson = .negated ∨ f.inDomicileOrResidenceJurisdiction = .negated) ∧
    ((art60ResettlementModel.expected f).difficultyReliefRequired = .established ↔
      f.isReleasedPerson = .established ∧
      f.inDomicileOrResidenceJurisdiction = .established ∧
      f.livingInDifficulty = .established ∧
      f.meetsPrescribedReliefConditions = .established) ∧
    ((art60ResettlementModel.expected f).difficultyReliefRequired = .negated ↔
      f.isReleasedPerson = .negated ∨
      f.inDomicileOrResidenceJurisdiction = .negated ∨
      f.livingInDifficulty = .negated ∨
      f.meetsPrescribedReliefConditions = .negated) := by
  rcases f with ⟨a, b, c, d⟩
  simp [art60ResettlementModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, and_negated_iff, and_assoc, or_assoc]

/-! ## 第61条：社会力量参与刑满释放人员安置帮教 -/

/-- 第61条核查输入。 -/
@[legal_model] structure Art61SocialSupportFacts where
  isSocialForce : FactStatus
  participatesInResettlementAndAssistance : FactStatus
  compliesWithLaw : FactStatus
  deriving DecidableEq, Repr

/-- 第61条：国家鼓励、引导和支持社会力量依法参与刑满释放人员安置帮教工作。 -/
@[legal_model] def art61SocialSupportModel : LegalModel (Art61SocialSupportFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 61) "1" "国家鼓励、引导和支持社会力量参与刑满释放人员安置帮教工作。").literalModel
    "社会力量依法参与刑满释放人员安置帮教工作属于国家鼓励、引导和支持范围。"
    "具体扶持政策由配套办法另核。"
    (fun f => FactStatus.all [f.isSocialForce, f.participatesInResettlementAndAssistance, f.compliesWithLaw])

theorem art61_social_support_iff (f : Art61SocialSupportFacts) :
    (art61SocialSupportModel.expected f = .established ↔
      f.isSocialForce = .established ∧
      f.participatesInResettlementAndAssistance = .established ∧
      f.compliesWithLaw = .established) ∧
    (art61SocialSupportModel.expected f = .negated ↔
      f.isSocialForce = .negated ∨
      f.participatesInResettlementAndAssistance = .negated ∨
      f.compliesWithLaw = .negated) := by
  rcases f with ⟨a, b, c⟩
  simp [art61SocialSupportModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, and_negated_iff]

/-! ## 第62条：刑满释放人员平等权与就业就学社会保障反歧视 -/

/-- 第62条明列的反歧视重点领域。 -/
@[legal_model, legal_non_action] inductive Art62EqualityDomain where
  | employment
  | education
  | socialSecurity
  | otherCitizenRights
  deriving DecidableEq, Repr

@[legal_model] def art62EqualityDomains : LegalModel (List Art62EqualityDomain) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 62) "1"
    "刑满释放人员依法享有与其他公民平等的权利，在就业、就学和享受社会保障等方面不受歧视。").literalModel
    "刑满释放人员依法享有与其他公民平等的权利，在就业、就学、享受社会保障等方面不受歧视。"
    "法律另有从业禁止或资格限制特别规定的，须另依对应特别法核定。"
    [.employment, .education, .socialSecurity, .otherCitizenRights]

@[legal_model] def art62EqualityDomainsMap : EnumerationMapping art62EqualityDomains :=
  art62EqualityDomains.mapAtoms
    [("就业", .employment), ("就学", .education),
     ("享受社会保障", .socialSecurity), ("与其他公民平等的权利", .otherCitizenRights)]

/-- 第62条核查输入。 -/
@[legal_model] structure Art62NonDiscriminationFacts where
  isReleasedPerson : FactStatus
  domain : Art62EqualityDomain
  adverseTreatmentDueToConvictionRecord : FactStatus
  hasExpressStatutoryRestriction : FactStatus
  deriving DecidableEq, Repr

/-- 第62条：无法定特别限制依据而基于服刑前科实施就业、就学、社保等领域差别对待的，构成第62条禁止的歧视。 -/
@[legal_model] def art62NonDiscriminationModel : LegalModel (Art62NonDiscriminationFacts → FactStatus) :=
  art62EqualityDomains.withExpected
    (fun f => FactStatus.all
      [f.isReleasedPerson, f.adverseTreatmentDueToConvictionRecord, f.hasExpressStatutoryRestriction.not])

theorem art62_non_discrimination_iff (f : Art62NonDiscriminationFacts) :
    (art62NonDiscriminationModel.expected f = .established ↔
      f.isReleasedPerson = .established ∧
      f.adverseTreatmentDueToConvictionRecord = .established ∧
      f.hasExpressStatutoryRestriction = .negated) ∧
    (art62NonDiscriminationModel.expected f = .negated ↔
      f.isReleasedPerson = .negated ∨
      f.adverseTreatmentDueToConvictionRecord = .negated ∨
      f.hasExpressStatutoryRestriction = .established) := by
  rcases f with ⟨a, d, b, c⟩
  cases d <;>
    simp [art62NonDiscriminationModel, LegalModel.withExpected, FactStatus.all,
      FactStatus.and_eq_established_iff, and_negated_iff,
      not_established_iff, not_negated_iff]

end CnLaw.Semantics.Administrative.PrisonLaw.TemporaryExecutionAndRelease
