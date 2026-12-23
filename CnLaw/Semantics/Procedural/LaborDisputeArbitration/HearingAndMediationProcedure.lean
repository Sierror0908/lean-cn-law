import CnLaw.Kernel.Organization
import CnLaw.Semantics.Procedural.LaborDisputeArbitration.Editions
import CnLaw.Semantics.Procedural.LaborDisputeArbitration.ArbitrationInstitutionsAndParties

/-!
# 《中华人民共和国劳动争议调解仲裁法》开庭通知、缺席、鉴定、质证、笔录与庭前调解（第35至38、40至42条）

- 官方法源：《中华人民共和国劳动争议调解仲裁法》（2007年12月29日通过，2008年5月1日施行，
  `cn_09_007`，固定语料 `corpus/labor_arbitration_law.md`）。
- 覆盖范围：第三章第三节开庭和裁决第35、36、37、38、40、41、42条。
  第31至34条已由 `CnLaw.Semantics.Procedural.LaborArbitration.FormationRecusal` 覆盖，
  第39条已由 `CnLaw.Semantics.Procedural.LaborArbitration.MediationAccess` 覆盖，本文件不重复登记。
- 计日口径说明：第35条“开庭五日前”“开庭三日前”在本法原文未明示自然日或工作日，
  《劳动人事争议仲裁办案规则》（2017-07-01施行）第80条明确“三日”“五日”指工作日；
  本模块输入经外部日历核定的提前整日数（`Option Nat`），避免在未查明提前日数时误判逾期。
-/

namespace CnLaw.Semantics.Procedural.LaborDisputeArbitration.HearingAndMediationProcedure

open CnLaw CnLaw.Organization CnLaw.LawSource
open CnLaw.Semantics.Procedural.LaborDisputeArbitration.Editions
open CnLaw.Semantics.Procedural.LaborDisputeArbitration.ArbitrationInstitutionsAndParties

/-! ## 第35条：开庭五日前书面通知与三日前延期请求 -/

/-- 第35条开庭通知合规性事实输入。 -/
@[legal_model] structure Art35NoticeFacts where
  leadDaysBeforeHearing : Option Nat
  inWriting : FactStatus
  includesDateAndVenue : FactStatus
  notifiedApplicant : FactStatus
  notifiedRespondent : FactStatus
  deriving DecidableEq, Repr

/-- 第35条第1句：仲裁庭应当在开庭五日前，将开庭日期、地点书面通知双方当事人。 -/
@[legal_model] def art35HearingNoticeValid : LegalModel (Art35NoticeFacts → FactStatus) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 35) "1"
      "仲裁庭应当在开庭五日前，将开庭日期、地点书面通知双方当事人。当事人有正当理由的，可以在开庭三日前请求延期开庭。是否延期，由劳动争议仲裁委员会决定。")
    "合法开庭通知须在开庭前满5日（`leadDaysBeforeHearing ≥ 5`）以书面形式载明开庭日期与地点并送达双方当事人。"
    "提前日数按配套规则（《办案规则》第80条）为工作日；本模型对外部核定的整日数执行 `≥ 5` 临界判定，缺证返回未决。"
    (assumptions := ["“开庭五日前”以开庭日前提前完整经过的法定计期日数 `leadDaysBeforeHearing ≥ 5` 核验。"])
    (externalFacts := ["通知至开庭的法定提前日数、是否书面、是否载明日期地点以及是否通知双方当事人。"])
    (fun f =>
      let timely : FactStatus := match f.leadDaysBeforeHearing with
        | some d => FactStatus.ofBool (decide (5 ≤ d))
        | none => .undetermined
      FactStatus.all [timely, f.inWriting, f.includesDateAndVenue,
                      f.notifiedApplicant, f.notifiedRespondent])

/-- 第35条第2、3句：当事人延期开庭请求受理与决定权事实输入。 -/
@[legal_model] structure Art35PostponementFacts where
  hasJustifiableReason : FactStatus
  leadDaysBeforeHearing : Option Nat
  decidedByArbitrationCommission : FactStatus
  commissionApproved : FactStatus
  deriving DecidableEq, Repr

/-- 第35条第2、3句：当事人有正当理由且在开庭三日前请求的，可提出延期请求；最终是否延期由仲裁委员会决定。 -/
@[legal_model] def art35PostponementGranted : LegalModel (Art35PostponementFacts → FactStatus) :=
  LegalModel.literal
    art35HearingNoticeValid.reading.source
    "获准延期开庭须同时满足当事人有正当理由、在开庭三日前（`leadDaysBeforeHearing ≥ 3`）提出请求，且经劳动争议仲裁委员会依法作出准予延期决定。"
    "当事人单方提出正当理由并不自动产生延期效力，决定权归属劳动争议仲裁委员会。"
    (assumptions := ["“开庭三日前”以提前完整经过的法定计期日数 `leadDaysBeforeHearing ≥ 3` 核验。"])
    (externalFacts := ["当事人是否具正当理由、请求距开庭提前日数、决定主体是否为仲裁委员会以及决定结论。"])
    (fun f =>
      let timely : FactStatus := match f.leadDaysBeforeHearing with
        | some d => FactStatus.ofBool (decide (3 ≤ d))
        | none => .undetermined
      FactStatus.all [f.hasJustifiableReason, timely,
                      f.decidedByArbitrationCommission, f.commissionApproved])

/-- 第35条全称三态刻画：开庭通知合规与延期获准在成立与否定两态的完整充要条件（含5日/3日临界，提前日数缺失保持未决）。 -/
theorem art35_notice_and_postponement_iff (nf : Art35NoticeFacts) (pf : Art35PostponementFacts) :
    (art35HearingNoticeValid.expected nf = .established ↔
      (∃ d, nf.leadDaysBeforeHearing = some d ∧ 5 ≤ d) ∧
      nf.inWriting = .established ∧ nf.includesDateAndVenue = .established ∧
      nf.notifiedApplicant = .established ∧ nf.notifiedRespondent = .established) ∧
    (art35HearingNoticeValid.expected nf = .negated ↔
      (∃ d, nf.leadDaysBeforeHearing = some d ∧ d < 5) ∨
      nf.inWriting = .negated ∨ nf.includesDateAndVenue = .negated ∨
      nf.notifiedApplicant = .negated ∨ nf.notifiedRespondent = .negated) ∧
    (art35PostponementGranted.expected pf = .established ↔
      pf.hasJustifiableReason = .established ∧
      (∃ d, pf.leadDaysBeforeHearing = some d ∧ 3 ≤ d) ∧
      pf.decidedByArbitrationCommission = .established ∧
      pf.commissionApproved = .established) ∧
    (art35PostponementGranted.expected pf = .negated ↔
      pf.hasJustifiableReason = .negated ∨
      (∃ d, pf.leadDaysBeforeHearing = some d ∧ d < 3) ∨
      pf.decidedByArbitrationCommission = .negated ∨
      pf.commissionApproved = .negated) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases nf with
    | mk ld w dv na nr =>
      cases ld with
      | none =>
        simp [art35HearingNoticeValid, LegalModel.literal, FactStatus.all_eq_established_iff]
      | some d =>
        by_cases h : 5 ≤ d <;>
          simp [art35HearingNoticeValid, LegalModel.literal, h, FactStatus.ofBool,
            FactStatus.all_eq_established_iff]
  · cases nf with
    | mk ld w dv na nr =>
      cases ld with
      | none =>
        simp [art35HearingNoticeValid, LegalModel.literal, FactStatus.all, factAnd_eq_negated_iff]
      | some d =>
        by_cases h : 5 ≤ d
        · have hlt : ¬ d < 5 := by omega
          simp [art35HearingNoticeValid, LegalModel.literal, h, hlt,
            FactStatus.ofBool, FactStatus.all, factAnd_eq_negated_iff]
        · have hlt : d < 5 := by omega
          simp [art35HearingNoticeValid, LegalModel.literal, h, hlt,
            FactStatus.ofBool, FactStatus.all, factAnd_eq_negated_iff]
  · cases pf with
    | mk r ld dec app =>
      cases ld with
      | none =>
        simp [art35PostponementGranted, LegalModel.literal, FactStatus.all_eq_established_iff]
      | some d =>
        by_cases h : 3 ≤ d <;>
          simp [art35PostponementGranted, LegalModel.literal, h, FactStatus.ofBool,
            FactStatus.all_eq_established_iff]
  · cases pf with
    | mk r ld dec app =>
      cases ld with
      | none =>
        simp [art35PostponementGranted, LegalModel.literal, FactStatus.all, factAnd_eq_negated_iff]
      | some d =>
        by_cases h : 3 ≤ d
        · have hlt : ¬ d < 3 := by omega
          simp [art35PostponementGranted, LegalModel.literal, h, hlt,
            FactStatus.ofBool, FactStatus.all, factAnd_eq_negated_iff]
        · have hlt : d < 3 := by omega
          simp [art35PostponementGranted, LegalModel.literal, h, hlt,
            FactStatus.ofBool, FactStatus.all, factAnd_eq_negated_iff]

/-- 第35条五日前通知与三日前延期请求临界值验证（4日否/5日成；2日否/3日成；未经仲裁委员会决定不成立）。 -/
theorem art35_five_day_notice_and_three_day_postponement :
    art35HearingNoticeValid.expected
      ⟨some 4, .established, .established, .established, .established⟩ = .negated ∧
    art35HearingNoticeValid.expected
      ⟨some 5, .established, .established, .established, .established⟩ = .established ∧
    art35PostponementGranted.expected
      ⟨.established, some 2, .established, .established⟩ = .negated ∧
    art35PostponementGranted.expected
      ⟨.established, some 3, .established, .established⟩ = .established ∧
    art35PostponementGranted.expected
      ⟨.established, some 3, .negated, .established⟩ = .negated := by
  decide

/-! ## 第36条：无正当理由拒不到庭或未经同意中途退庭的双向差异后果 -/

/-- 第36条区分的当事人诉讼地位（申请人、被申请人）。 -/
@[legal_model, legal_non_action] inductive Art36PartyRole where
  | applicant
  | respondent
  deriving DecidableEq, Repr

/-- 第36条当事人地位清单。 -/
@[legal_model] def art36PartyRoles : LegalModel (List Art36PartyRole) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 36) "1"
      "申请人收到书面通知，无正当理由拒不到庭或者未经仲裁庭同意中途退庭的，可以视为撤回仲裁申请。")
    "第36条第1款针对申请人规定视为撤回仲裁申请，第2款针对被申请人规定缺席裁决。"
    "两款均以收到书面通知为前提，且“可以”表明仲裁庭享有裁量权。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 36) "2"
        "被申请人收到书面通知，无正当理由拒不到庭或者未经仲裁庭同意中途退庭的，可以缺席裁决。")
        "第36条第2款规定被申请人对应情形。"
    ])
    [.applicant, .respondent]

/-- 第36条当事人地位原文词项映射。 -/
@[legal_model] def art36PartyRoleTerms : LegalModel.EnumerationMapping art36PartyRoles :=
  art36PartyRoles.mapAtoms [
    ("申请人", .applicant),
    ("被申请人", .respondent)
  ]

/-- 第36条缺席或中途退庭的程序后果判定输出（模型输出标签，非条文明列）。 -/
@[legal_auxiliary "第36条缺席或中途退庭可适用后果输出状态"]
inductive Art36Outcome where
  | mayDeemWithdrawn
  | mayRenderDefaultAward
  | noDefaultConsequence
  | undetermined
  deriving DecidableEq, Repr

/-- 第36条缺席与中途退庭事实输入。 -/
@[legal_model] structure Art36AttendanceFacts where
  role : Art36PartyRole
  receivedWrittenNotice : FactStatus
  absentFromHearing : FactStatus
  hasJustifiableReason : FactStatus
  departedMidHearing : FactStatus
  hasTribunalConsent : FactStatus
  deriving DecidableEq, Repr

/-- 第36条：收到书面通知后，无正当理由拒不到庭或未经仲裁庭同意中途退庭的，申请人可按撤回申请处理，被申请人可缺席裁决。 -/
@[legal_model] def art36DefaultConsequence : LegalModel (Art36AttendanceFacts → Art36Outcome) :=
  LegalModel.literal
    art36PartyRoles.reading.source
    "须先满足收到书面通知，并满足“拒不到庭且无正当理由”或“中途退庭且未经仲裁庭同意”任一情形；申请人触发可按撤回申请处理，被申请人触发可缺席裁决。"
    "未收到书面通知、具备正当理由或经仲裁庭同意退庭的，不得适用缺席不利后果；关键事实未决时保持未决。"
    (methods := [.literal, .systematic])
    (supporting := art36PartyRoles.reading.supporting)
    (externalFacts := ["是否收到书面通知、是否拒不到庭及有无正当理由、是否中途退庭及是否获仲裁庭同意。"])
    (fun f =>
      let unjustifiedAbsence := f.absentFromHearing.and (negateStatus f.hasJustifiableReason)
      let unconsentedDeparture := f.departedMidHearing.and (negateStatus f.hasTribunalConsent)
      let trigger := f.receivedWrittenNotice.and (unjustifiedAbsence.or unconsentedDeparture)
      match trigger with
      | .established =>
        match f.role with
        | .applicant => .mayDeemWithdrawn
        | .respondent => .mayRenderDefaultAward
      | .negated => .noDefaultConsequence
      | .undetermined => .undetermined)

/-- 第36条全称四态刻画：完整区分申请人视为撤回、被申请人缺席裁决、无缺席不利后果与未决（前三种以外即未决）。 -/
theorem art36_default_full_spec (f : Art36AttendanceFacts) :
    (art36DefaultConsequence.expected f = .mayDeemWithdrawn ↔
      f.role = .applicant ∧ f.receivedWrittenNotice = .established ∧
      ((f.absentFromHearing = .established ∧ f.hasJustifiableReason = .negated) ∨
       (f.departedMidHearing = .established ∧ f.hasTribunalConsent = .negated))) ∧
    (art36DefaultConsequence.expected f = .mayRenderDefaultAward ↔
      f.role = .respondent ∧ f.receivedWrittenNotice = .established ∧
      ((f.absentFromHearing = .established ∧ f.hasJustifiableReason = .negated) ∨
       (f.departedMidHearing = .established ∧ f.hasTribunalConsent = .negated))) ∧
    (art36DefaultConsequence.expected f = .noDefaultConsequence ↔
      f.receivedWrittenNotice = .negated ∨
      ((f.absentFromHearing = .negated ∨ f.hasJustifiableReason = .established) ∧
       (f.departedMidHearing = .negated ∨ f.hasTribunalConsent = .established))) := by
  cases f with
  | mk role n a j d c =>
    cases role <;> cases n <;> cases a <;> cases j <;> cases d <;> cases c <;> decide

/-- 第36条：相同触发条件下申请人与被申请人后果严格区分；未收到书面通知或具正当理由均阻断不利后果。 -/
theorem art36_asymmetric_consequences_and_guards :
    art36DefaultConsequence.expected
      ⟨.applicant, .established, .established, .negated, .negated, .negated⟩ = .mayDeemWithdrawn ∧
    art36DefaultConsequence.expected
      ⟨.respondent, .established, .established, .negated, .negated, .negated⟩ = .mayRenderDefaultAward ∧
    art36DefaultConsequence.expected
      ⟨.respondent, .negated, .established, .negated, .negated, .negated⟩ = .noDefaultConsequence ∧
    art36DefaultConsequence.expected
      ⟨.applicant, .established, .established, .established, .negated, .negated⟩ = .noDefaultConsequence ∧
    art36DefaultConsequence.expected
      ⟨.respondent, .established, .negated, .negated, .established, .undetermined⟩ = .undetermined := by
  decide

/-! ## 第37条：专门性问题鉴定机构选定顺位、鉴定人出庭与许可提问 -/

/-- 第37条第1款鉴定机构选定输出（模型输出标签，非条文明列）。 -/
@[legal_auxiliary "第37条第1款鉴定机构确定路径输出"]
inductive Art37InstitutionOutcome where
  | notNeeded
  | partyAgreedInstitution
  | tribunalDesignatedInstitution
  | undetermined
  deriving DecidableEq, Repr

/-- 第37条第1款鉴定启动与机构选定事实输入。 -/
@[legal_model] structure Art37SelectionFacts where
  tribunalDeemsAppraisalNeeded : FactStatus
  partiesReachedAgreementOnInstitution : FactStatus
  deriving DecidableEq, Repr

/-- 第37条第1款：仲裁庭认为需要鉴定的，优先交当事人约定的鉴定机构；无约定或无法达成约定的，由仲裁庭指定。 -/
@[legal_model] def art37AppraisalInstitution :
    LegalModel (Art37SelectionFacts → Art37InstitutionOutcome) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 37) "1"
      "仲裁庭对专门性问题认为需要鉴定的，可以交由当事人约定的鉴定机构鉴定；当事人没有约定或者无法达成约定的，由仲裁庭指定的鉴定机构鉴定。")
    "需要鉴定时优先采用当事人约定的鉴定机构；仅在当事人无约定或无法达成约定时，方由仲裁庭指定鉴定机构。"
    "当事人是否达成约定事实未决时保持未决，不得径行由仲裁庭指定。"
    (externalFacts := ["仲裁庭是否认为专门性问题需要鉴定、双方是否就鉴定机构达成约定。"])
    (fun f =>
      match f.tribunalDeemsAppraisalNeeded with
      | .negated => .notNeeded
      | .undetermined => .undetermined
      | .established =>
        match f.partiesReachedAgreementOnInstitution with
        | .established => .partyAgreedInstitution
        | .negated => .tribunalDesignatedInstitution
        | .undetermined => .undetermined)

/-- 第37条第2款鉴定人出庭与当事人提问事实输入。 -/
@[legal_model] structure Art37HearingFacts where
  partyRequestedAttendance : FactStatus
  tribunalRequiredAttendance : FactStatus
  tribunalPermittedQuestioning : FactStatus
  deriving DecidableEq, Repr

/-- 第37条第2款出庭义务与提问权并行判定结果（模型输出结构，非条文明列）。 -/
@[legal_auxiliary "第37条第2款鉴定人出庭义务与当事人提问权并行结果"]
structure Art37HearingResult where
  mustSendAppraiserToHearing : FactStatus
  partyMayQuestionAppraiser : FactStatus
  deriving DecidableEq, Repr

/-- 第37条第2款：根据当事人请求或仲裁庭要求，鉴定机构应当派鉴定人出庭；当事人经仲裁庭许可可以向鉴定人提问。 -/
@[legal_model] def art37AppraiserAttendanceAndQuestioning :
    LegalModel (Art37HearingFacts → Art37HearingResult) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 37) "2"
      "根据当事人的请求或者仲裁庭的要求，鉴定机构应当派鉴定人参加开庭。当事人经仲裁庭许可，可以向鉴定人提问。")
    "当事人请求或仲裁庭要求任一成立即触发鉴定机构派鉴定人出庭义务；当事人向鉴定人提问以获得仲裁庭许可为前提。"
    "不涵盖鉴定意见采信标准及重新鉴定条件。"
    (externalFacts := ["当事人是否请求或仲裁庭是否要求鉴定人出庭，以及仲裁庭是否许可当事人提问。"])
    (fun f =>
      let attendanceDuty := f.partyRequestedAttendance.or f.tribunalRequiredAttendance
      ⟨attendanceDuty, attendanceDuty.and f.tribunalPermittedQuestioning⟩)

/-- 第37条全称完整刻画：鉴定机构选定全部四态，以及出庭义务与许可提问权双输出字段在成立与否定两态的充要条件。 -/
theorem art37_appraisal_full_spec (sf : Art37SelectionFacts) (hf : Art37HearingFacts) :
    (art37AppraisalInstitution.expected sf = .notNeeded ↔
      sf.tribunalDeemsAppraisalNeeded = .negated) ∧
    (art37AppraisalInstitution.expected sf = .partyAgreedInstitution ↔
      sf.tribunalDeemsAppraisalNeeded = .established ∧
      sf.partiesReachedAgreementOnInstitution = .established) ∧
    (art37AppraisalInstitution.expected sf = .tribunalDesignatedInstitution ↔
      sf.tribunalDeemsAppraisalNeeded = .established ∧
      sf.partiesReachedAgreementOnInstitution = .negated) ∧
    ((art37AppraiserAttendanceAndQuestioning.expected hf).mustSendAppraiserToHearing = .established ↔
      hf.partyRequestedAttendance = .established ∨ hf.tribunalRequiredAttendance = .established) ∧
    ((art37AppraiserAttendanceAndQuestioning.expected hf).mustSendAppraiserToHearing = .negated ↔
      hf.partyRequestedAttendance = .negated ∧ hf.tribunalRequiredAttendance = .negated) ∧
    ((art37AppraiserAttendanceAndQuestioning.expected hf).partyMayQuestionAppraiser = .established ↔
      (hf.partyRequestedAttendance = .established ∨ hf.tribunalRequiredAttendance = .established) ∧
      hf.tribunalPermittedQuestioning = .established) ∧
    ((art37AppraiserAttendanceAndQuestioning.expected hf).partyMayQuestionAppraiser = .negated ↔
      (hf.partyRequestedAttendance = .negated ∧ hf.tribunalRequiredAttendance = .negated) ∨
      hf.tribunalPermittedQuestioning = .negated) := by
  cases sf with
  | mk n ag =>
    cases hf with
    | mk pr tr perm =>
      cases n <;> cases ag <;> cases pr <;> cases tr <;> cases perm <;> decide

/-- 第37条：约定机构优先于指定机构；当事人请求即可触发出庭义务，但提问须经仲裁庭许可。 -/
theorem art37_agreed_priority_and_questioning_permission :
    art37AppraisalInstitution.expected ⟨.established, .established⟩ = .partyAgreedInstitution ∧
    art37AppraisalInstitution.expected ⟨.established, .negated⟩ = .tribunalDesignatedInstitution ∧
    art37AppraisalInstitution.expected ⟨.established, .undetermined⟩ = .undetermined ∧
    art37AppraiserAttendanceAndQuestioning.expected ⟨.established, .negated, .negated⟩ =
      ⟨.established, .negated⟩ ∧
    art37AppraiserAttendanceAndQuestioning.expected ⟨.established, .negated, .established⟩ =
      ⟨.established, .established⟩ := by
  decide

/-! ## 第38条：质证、辩论与终结时征询最后意见 -/

/-- 第38条明列的有权征询当事人最后意见的主持仲裁员角色。 -/
@[legal_model, legal_non_action] inductive Art38PresidingRole where
  | chiefArbitrator
  | soleArbitrator
  deriving DecidableEq, Repr

/-- 第38条征询最后意见主持角色清单。 -/
@[legal_model] def art38PresidingRoles : LegalModel (List Art38PresidingRole) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 38) "1"
      "当事人在仲裁过程中有权进行质证和辩论。质证和辩论终结时，首席仲裁员或者独任仲裁员应当征询当事人的最后意见。")
    "三人合议庭由首席仲裁员、独任庭由独任仲裁员在质证与辩论终结时征询当事人最后意见。"
    "与第31条三人庭设首席仲裁员及独任仲裁规定相衔接。"
    [.chiefArbitrator, .soleArbitrator]

/-- 第38条主持角色原文词项映射。 -/
@[legal_model] def art38PresidingRoleTerms : LegalModel.EnumerationMapping art38PresidingRoles :=
  art38PresidingRoles.mapAtoms [
    ("首席仲裁员", .chiefArbitrator),
    ("独任仲裁员", .soleArbitrator)
  ]

/-- 第38条庭审质证、辩论与最后意见程序事实输入。 -/
@[legal_model] structure Art38DebateFacts where
  presidingRole : Art38PresidingRole
  crossExamAndDebateAllowed : FactStatus
  crossExamAndDebateConcluded : FactStatus
  presidingOfficerSolicitedFinalOpinions : FactStatus
  deriving DecidableEq, Repr

/-- 第38条：保障当事人质证与辩论权利，并在质证和辩论终结时由首席或独任仲裁员征询最后意见。 -/
@[legal_model] def art38DebateAndFinalOpinionValid : LegalModel (Art38DebateFacts → FactStatus) :=
  LegalModel.literal
    art38PresidingRoles.reading.source
    "庭审须保障质证和辩论权利；在质证和辩论终结时，相应主持仲裁员（首席或独任）须履行征询当事人最后意见义务。"
    "若质证和辩论尚未终结，不要求提前征询最后意见；一旦终结却未征询则程序不合规。"
    (externalFacts := ["是否保障当事人质证和辩论、质证辩论是否已终结以及主持仲裁员是否征询最后意见。"])
    (fun f =>
      let _ := f.presidingRole
      let finalOpinionOk : FactStatus := match f.crossExamAndDebateConcluded with
        | .established => f.presidingOfficerSolicitedFinalOpinions
        | .negated => .established
        | .undetermined => .undetermined
      f.crossExamAndDebateAllowed.and finalOpinionOk)

/-- 第38条全称三态刻画：完整刻画质证辩论与征询最后意见在成立、否定与未决三态的充要条件。 -/
theorem art38_debate_full_spec (f : Art38DebateFacts) :
    (art38DebateAndFinalOpinionValid.expected f = .established ↔
      f.crossExamAndDebateAllowed = .established ∧
      (f.crossExamAndDebateConcluded = .negated ∨
       (f.crossExamAndDebateConcluded = .established ∧
        f.presidingOfficerSolicitedFinalOpinions = .established))) ∧
    (art38DebateAndFinalOpinionValid.expected f = .negated ↔
      f.crossExamAndDebateAllowed = .negated ∨
      (f.crossExamAndDebateConcluded = .established ∧
       f.presidingOfficerSolicitedFinalOpinions = .negated)) ∧
    (f.crossExamAndDebateAllowed = .established →
     f.crossExamAndDebateConcluded = .undetermined →
     art38DebateAndFinalOpinionValid.expected f = .undetermined) := by
  cases f with
  | mk r a c s =>
    cases r <;> cases a <;> cases c <;> cases s <;> decide

/-- 第38条：质证辩论终结后未征询最后意见即不合规；未终结前不提前触发该义务。 -/
theorem art38_final_opinion_triggered_at_conclusion (role : Art38PresidingRole) :
    art38DebateAndFinalOpinionValid.expected ⟨role, .established, .established, .negated⟩ = .negated ∧
    art38DebateAndFinalOpinionValid.expected ⟨role, .established, .established, .established⟩ = .established ∧
    art38DebateAndFinalOpinionValid.expected ⟨role, .established, .negated, .negated⟩ = .established := by
  cases role <;> decide

/-! ## 第40条：开庭笔录、申请补正及不予补正记录、多方签章 -/

/-- 第40条开庭笔录合规性事实输入。 -/
@[legal_model] structure Art40MinutesFacts where
  hearingRecordedInMinutes : FactStatus
  correctionAppliedByParticipant : FactStatus
  correctionGranted : FactStatus
  refusalApplicationRecorded : FactStatus
  arbitratorSignedOrSealed : FactStatus
  clerkSignedOrSealed : FactStatus
  partiesSignedOrSealed : FactStatus
  otherParticipantsPresent : FactStatus
  otherParticipantsSignedOrSealed : FactStatus
  deriving DecidableEq, Repr

/-- 第40条：开庭须记入笔录；当事人或其他参加人申请补正而不予补正的须记录该申请；须各方签名或盖章。 -/
@[legal_model] def art40MinutesCompliant : LegalModel (Art40MinutesFacts → FactStatus) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 40) "1"
      "仲裁庭应当将开庭情况记入笔录。当事人和其他仲裁参加人认为对自己陈述的记录有遗漏或者差错的，有权申请补正。如果不予补正，应当记录该申请。")
    "笔录合规须同时满足记入开庭情况、妥善处理补正申请（准予补正或不予补正时记录该申请），以及第2款要求的仲裁员、记录人员、当事人及在场其他仲裁参加人签名或盖章。"
    "不涵盖当事人拒绝签章时办案规则关于注明情况的补充处理。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 40) "2"
        "笔录由仲裁员、记录人员、当事人和其他仲裁参加人签名或者盖章。")
        "第40条第2款规定笔录签章主体范围。"
    ])
    (externalFacts := ["是否制作开庭笔录、是否提出补正申请及处理记录，以及各主体签章情况。"])
    (fun f =>
      let correctionOk : FactStatus := match f.correctionAppliedByParticipant with
        | .negated => .established
        | .established => f.correctionGranted.or f.refusalApplicationRecorded
        | .undetermined => .undetermined
      let othersSignOk : FactStatus := match f.otherParticipantsPresent with
        | .negated => .established
        | .established => f.otherParticipantsSignedOrSealed
        | .undetermined => .undetermined
      FactStatus.all
        [f.hearingRecordedInMinutes, correctionOk, f.arbitratorSignedOrSealed,
         f.clerkSignedOrSealed, f.partiesSignedOrSealed, othersSignOk])

/-- 第40条全称三态刻画：笔录合规在成立与否定两态的完整充要条件（未决项绝不塌缩为否定）。 -/
theorem art40_minutes_iff (f : Art40MinutesFacts) :
    (art40MinutesCompliant.expected f = .established ↔
      f.hearingRecordedInMinutes = .established ∧
      (f.correctionAppliedByParticipant = .negated ∨
       (f.correctionAppliedByParticipant = .established ∧
        (f.correctionGranted = .established ∨ f.refusalApplicationRecorded = .established))) ∧
      f.arbitratorSignedOrSealed = .established ∧
      f.clerkSignedOrSealed = .established ∧
      f.partiesSignedOrSealed = .established ∧
      (f.otherParticipantsPresent = .negated ∨
       (f.otherParticipantsPresent = .established ∧
        f.otherParticipantsSignedOrSealed = .established))) ∧
    (art40MinutesCompliant.expected f = .negated ↔
      f.hearingRecordedInMinutes = .negated ∨
      (f.correctionAppliedByParticipant = .established ∧
       f.correctionGranted = .negated ∧ f.refusalApplicationRecorded = .negated) ∨
      f.arbitratorSignedOrSealed = .negated ∨
      f.clerkSignedOrSealed = .negated ∨
      f.partiesSignedOrSealed = .negated ∨
      (f.otherParticipantsPresent = .established ∧
       f.otherParticipantsSignedOrSealed = .negated)) := by
  cases f with
  | mk rec ca cg rr as_ cs ps op os =>
    constructor
    · cases ca <;> cases op <;>
        simp only [art40MinutesCompliant, LegalModel.literal, FactStatus.all_eq_established_iff,
          List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
          factOr_eq_established_iff, reduceCtorEq, false_and, true_and, false_or, and_true]
    · cases ca <;> cases op <;>
        simp only [art40MinutesCompliant, LegalModel.literal, FactStatus.all, factAnd_eq_negated_iff,
          FactStatus.or_eq_negated_iff, reduceCtorEq, false_and, true_and, false_or, or_false]

/-- 第40条：拒绝补正却未记录该补正申请的不合规；记录了该申请则补正程序合规。 -/
theorem art40_unrecorded_refusal_of_correction_fails :
    art40MinutesCompliant.expected
      ⟨.established, .established, .negated, .negated,
       .established, .established, .established, .negated, .negated⟩ = .negated ∧
    art40MinutesCompliant.expected
      ⟨.established, .established, .negated, .established,
       .established, .established, .established, .negated, .negated⟩ = .established ∧
    art40MinutesCompliant.expected
      ⟨.established, .negated, .negated, .negated,
       .established, .established, .established, .established, .negated⟩ = .negated := by
  decide

/-! ## 第41条：申请仲裁后自行和解与撤回申请 -/

/-- 第41条仲裁中自行和解与撤回申请事实输入。 -/
@[legal_model] structure Art41SettlementFacts where
  arbitrationApplied : FactStatus
  voluntarySettlementReached : FactStatus
  deriving DecidableEq, Repr

/-- 第41条：当事人申请劳动争议仲裁后可以自行和解；达成和解协议的，可以撤回仲裁申请。 -/
@[legal_model] def art41MayWithdrawAfterSettlement : LegalModel (Art41SettlementFacts → FactStatus) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 41) "1"
      "当事人申请劳动争议仲裁后，可以自行和解。达成和解协议的，可以撤回仲裁申请。")
    "已申请劳动争议仲裁且双方达成自行和解协议的，申请人具备依第41条撤回仲裁申请的法定事由。"
    "撤回申请系任意性权利（“可以”），不排除当事人请求仲裁庭依据和解协议制作调解书（见第42条）。"
    (externalFacts := ["是否已申请仲裁以及双方是否已达成自行和解协议。"])
    (fun f => f.arbitrationApplied.and f.voluntarySettlementReached)

/-- 第41条全称三态刻画：撤回权成立当且仅当已申请仲裁且达成和解协议；否定当且仅当二者任一否定。 -/
theorem art41_withdrawal_iff (f : Art41SettlementFacts) :
    (art41MayWithdrawAfterSettlement.expected f = .established ↔
      f.arbitrationApplied = .established ∧ f.voluntarySettlementReached = .established) ∧
    (art41MayWithdrawAfterSettlement.expected f = .negated ↔
      f.arbitrationApplied = .negated ∨ f.voluntarySettlementReached = .negated) := by
  constructor
  · simp only [art41MayWithdrawAfterSettlement, LegalModel.literal, FactStatus.and_eq_established_iff]
  · simp only [art41MayWithdrawAfterSettlement, LegalModel.literal, factAnd_eq_negated_iff]

/-! ## 第42条：裁决前先行调解、调解书签收生效与送达前反悔及时裁决 -/

/-- 第42条裁决前调解与调解书效力事实输入。 -/
@[legal_model] structure Art42MediationFacts where
  preAwardMediationConducted : FactStatus
  mediationAgreementReached : FactStatus
  statementListsClaimsAndResult : FactStatus
  signedByArbitrator : FactStatus
  sealedByCommission : FactStatus
  servedOnBothParties : FactStatus
  workerSignedReceipt : FactStatus
  employerSignedReceipt : FactStatus
  eitherPartyRetractedBeforeService : FactStatus
  deriving DecidableEq, Repr

/-- 第42条第1至4款：调解书生效与反悔转裁决并行判定结果（模型输出结构，非条文明列）。 -/
@[legal_auxiliary "第42条调解书生效状态与仲裁庭及时裁决义务并行输出"]
structure Art42Outcome where
  mediationStatementEffective : FactStatus
  tribunalMustPromptlyRenderAward : FactStatus
  deriving DecidableEq, Repr

/-- 第42条：裁决前须先行调解；调解书经仲裁员签名、加盖委员会印章、送达且双方签收（且送达前无反悔）方生效；
调解不成或送达前一方反悔的，仲裁庭应当及时作出裁决。 -/
@[legal_model] def art42PreAwardMediationAndEffect : LegalModel (Art42MediationFacts → Art42Outcome) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 42) "3"
      "调解书应当写明仲裁请求和当事人协议的结果。调解书由仲裁员签名，加盖劳动争议仲裁委员会印章，送达双方当事人。调解书经双方当事人签收后，发生法律效力。")
    "调解书发生法律效力须经先行调解达成协议、内容齐备、仲裁员签名与委员会盖章、送达双方、双方签收且送达前无人反悔；调解不成或送达前任一方反悔即触发及时裁决义务。"
    "第1款规定裁决前先行调解义务，第2款规定制作调解书义务，第4款规定调解不成或送达前反悔时及时裁决义务。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 42) "1" "仲裁庭在作出裁决前，应当先行调解。") "第42条第1款",
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 42) "2" "调解达成协议的，仲裁庭应当制作调解书。") "第42条第2款",
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 42) "4" "调解不成或者调解书送达前，一方当事人反悔的，仲裁庭应当及时作出裁决。")
        "第42条第4款"
    ])
    (externalFacts := ["是否先行调解、是否达成协议、调解书形式签章送达与双方签收情况，以及送达前是否有反悔。"])
    (fun f =>
      let effective := FactStatus.all
        [f.preAwardMediationConducted, f.mediationAgreementReached,
         f.statementListsClaimsAndResult, f.signedByArbitrator, f.sealedByCommission,
         f.servedOnBothParties, f.workerSignedReceipt, f.employerSignedReceipt,
         negateStatus f.eitherPartyRetractedBeforeService]
      let mustAward := f.preAwardMediationConducted.and
        ((negateStatus f.mediationAgreementReached).or f.eitherPartyRetractedBeforeService)
      ⟨effective, mustAward⟩)

/-- 第42条全称双输出三态刻画：同时精确刻画调解书生效与仲裁庭及时裁决义务两项输出在成立与否定两态的充要条件。 -/
theorem art42_mediation_full_spec (f : Art42MediationFacts) :
    ((art42PreAwardMediationAndEffect.expected f).mediationStatementEffective = .established ↔
      f.preAwardMediationConducted = .established ∧
      f.mediationAgreementReached = .established ∧
      f.statementListsClaimsAndResult = .established ∧
      f.signedByArbitrator = .established ∧
      f.sealedByCommission = .established ∧
      f.servedOnBothParties = .established ∧
      f.workerSignedReceipt = .established ∧
      f.employerSignedReceipt = .established ∧
      f.eitherPartyRetractedBeforeService = .negated) ∧
    ((art42PreAwardMediationAndEffect.expected f).mediationStatementEffective = .negated ↔
      f.preAwardMediationConducted = .negated ∨
      f.mediationAgreementReached = .negated ∨
      f.statementListsClaimsAndResult = .negated ∨
      f.signedByArbitrator = .negated ∨
      f.sealedByCommission = .negated ∨
      f.servedOnBothParties = .negated ∨
      f.workerSignedReceipt = .negated ∨
      f.employerSignedReceipt = .negated ∨
      f.eitherPartyRetractedBeforeService = .established) ∧
    ((art42PreAwardMediationAndEffect.expected f).tribunalMustPromptlyRenderAward = .established ↔
      f.preAwardMediationConducted = .established ∧
      (f.mediationAgreementReached = .negated ∨
       f.eitherPartyRetractedBeforeService = .established)) ∧
    ((art42PreAwardMediationAndEffect.expected f).tribunalMustPromptlyRenderAward = .negated ↔
      f.preAwardMediationConducted = .negated ∨
      (f.mediationAgreementReached = .established ∧
       f.eitherPartyRetractedBeforeService = .negated)) := by
  have hNegE : ∀ s : FactStatus, negateStatus s = .established ↔ s = .negated := by
    intro s; cases s <;> decide
  have hNegN : ∀ s : FactStatus, negateStatus s = .negated ↔ s = .established := by
    intro s; cases s <;> decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [art42PreAwardMediationAndEffect, LegalModel.literal,
      FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, hNegE]
  · simp only [art42PreAwardMediationAndEffect, LegalModel.literal,
      FactStatus.all, factAnd_eq_negated_iff, reduceCtorEq, or_false, hNegN]
  · simp only [art42PreAwardMediationAndEffect, LegalModel.literal,
      FactStatus.and_eq_established_iff, factOr_eq_established_iff, hNegE]
  · simp only [art42PreAwardMediationAndEffect, LegalModel.literal,
      factAnd_eq_negated_iff, FactStatus.or_eq_negated_iff, hNegN]

/-- 第42条：送达前一方反悔阻断调解书生效并触发及时裁决义务；单方签收尚未生效；双方签收且无反悔方生效。 -/
theorem art42_receipt_effectiveness_and_retraction :
    art42PreAwardMediationAndEffect.expected
      ⟨.established, .established, .established, .established, .established,
       .established, .established, .established, .negated⟩ = ⟨.established, .negated⟩ ∧
    art42PreAwardMediationAndEffect.expected
      ⟨.established, .established, .established, .established, .established,
       .established, .established, .negated, .negated⟩ = ⟨.negated, .negated⟩ ∧
    art42PreAwardMediationAndEffect.expected
      ⟨.established, .established, .established, .established, .established,
       .negated, .negated, .negated, .established⟩ = ⟨.negated, .established⟩ ∧
    art42PreAwardMediationAndEffect.expected
      ⟨.established, .negated, .negated, .negated, .negated,
       .negated, .negated, .negated, .negated⟩ = ⟨.negated, .established⟩ := by
  decide

end CnLaw.Semantics.Procedural.LaborDisputeArbitration.HearingAndMediationProcedure
