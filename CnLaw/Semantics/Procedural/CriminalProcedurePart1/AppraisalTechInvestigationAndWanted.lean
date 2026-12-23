import CnLaw.Semantics.Procedural.CriminalProcedurePart1.Common

/-!
# 《中华人民共和国刑事诉讼法》第二编第二章第七至九节：鉴定、技术侦查与通缉（第 146–155 条）

本模块基于 2018 年 10 月 26 日修正施行的《中华人民共和国刑事诉讼法》（`cn_09_001`）官方原文，
对第二编第二章第七节鉴定（第 146–149 条）、第八节技术侦查措施（第 150–154 条）及第九节通缉（第 155 条）
共 10 条进行纯内核三态建模、精确公历三个月期间验证与全称双向性质证明。

## 阅读导航与核心亮点
- 第 146–149 条：专门性问题指派聘请鉴定、鉴定意见书面签名及故意虚假鉴定追责、用作证据的鉴定意见告知嫌疑人与被害人及补充/重新鉴定申请权、精神病鉴定期间不计入办案期限精确扣除。
- 第 150 条：技术侦查措施三条法定授权路径（公安立案后五类严重犯罪、检察院立案后职权严重侵犯人身权利重大犯罪且交有关机关执行、追捕通缉或在逃应捕人员）。
- 第 151 条：直接复用 `CnLaw.Kernel.TimePeriod` 精确公历三个月计算（杜绝 90 天近似），以 `CnLaw.Interpretation.Candidate`（状态 `.unverified`）并列呈现“自签发之日起三个月以内”排除起算日（对接第 105 条第 2 款）与包含起算日（字面起算）两项非重言候选读法及其精确分歧域；同时显性证明条文对复杂疑难案件“每次不得超过三个月”未设总延长次数上限的规范留白线索（留交法学复核）。
- 第 152–155 条：技术侦查严格按批准种类对象期限执行/保密销毁/目的限定/第三方配合保密四重硬闸、隐匿身份侦查禁止诱使犯罪与危及公共/人身安全及控制下交付、技术侦查证据化与身份方法保护/庭外核实、通缉令签发条件与辖区内外层级报请规则。
-/

namespace CnLaw.Semantics.Procedural.CriminalProcedurePart1.AppraisalTechInvestigationAndWanted

open CnLaw CnLaw.LawSource CnLaw.Organization CnLaw.TimePeriod CnLaw.Interpretation
open CnLaw.Semantics.Procedural.CriminalProcedurePart1.Common

/-! ## 第一百四十六条至第一百四十九条：鉴定程序与精神病鉴定期间不计入 -/

/-- 第一百四十六条：为查明案情解决专门性问题应当指派或聘请有专门知识的人鉴定。 -/
@[legal_model] def art146AppraisalAssignmentModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 146) "1"
      "为了查明案情，需要解决案件中某些专门性问题的时候，应当指派、聘请有专门知识的人进行鉴定。")
    "为查明案情且存在专门性问题时，必须指派或聘请具有专门知识的人进行鉴定。"
    "无专门知识背景人员实施的鉴定不满足本条法定适格要求。"
    (fun needsSpecializedResolution assignedOrEngaged hasSpecializedKnowledge =>
      needsSpecializedResolution.not.or (assignedOrEngaged.and hasSpecializedKnowledge))
    (externalFacts := ["是否需要解决案件中某些专门性问题、是否指派或聘请人员鉴定、受托人是否具有专门知识。"])

/-- 第一百四十六条：鉴定指派聘请与专门知识适格全称充要条件。 -/
theorem art146_appraisal_assignment_iff (need assig spec : FactStatus) :
    (art146AppraisalAssignmentModel.expected need assig spec = .established ↔
      need = .negated ∨ (assig = .established ∧ spec = .established)) ∧
    (art146AppraisalAssignmentModel.expected need assig spec = .negated ↔
      need = .established ∧ (assig = .negated ∨ spec = .negated)) := by
  simp [art146AppraisalAssignmentModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第一百四十七条第一、二款：鉴定意见书面签名及故意作虚假鉴定追责。 -/
@[legal_model] def art147AppraisalOpinionModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 147) "1" "鉴定人进行鉴定后，应当写出鉴定意见，并且签名。")
    "鉴定意见形式完备须同时具备书面意见与鉴定人签名；鉴定人故意作虚假鉴定的应当承担法律责任。"
    "两项输出区分形式完备与第二款故意虚假鉴定追责。"
    (fun wroteOpinion signedByAppraiser intentionallyFalse =>
      (wroteOpinion.and signedByAppraiser, intentionallyFalse))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 147) "2" "鉴定人故意作虚假鉴定的，应当承担法律责任。")
        "第二款：鉴定人故意作虚假鉴定的法律责任。"])
    (externalFacts := ["是否写出鉴定意见、鉴定人是否签名、鉴定人是否故意作虚假鉴定。"])

/-- 第一百四十七条：鉴定意见形式完备与虚假鉴定追责双输出全称充要条件。 -/
theorem art147_appraisal_opinion_iff (wrote signed falseApp : FactStatus) :
    ((art147AppraisalOpinionModel.expected wrote signed falseApp).1 = .established ↔
      wrote = .established ∧ signed = .established) ∧
    ((art147AppraisalOpinionModel.expected wrote signed falseApp).1 = .negated ↔
      wrote = .negated ∨ signed = .negated) ∧
    ((art147AppraisalOpinionModel.expected wrote signed falseApp).2 = .established ↔
      falseApp = .established) ∧
    ((art147AppraisalOpinionModel.expected wrote signed falseApp).2 = .negated ↔
      falseApp = .negated) := by
  simp [art147AppraisalOpinionModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第一百四十八条：用作证据的鉴定意见告知嫌疑人、被害人及申请补充/重新鉴定。 -/
@[legal_model] def art148AppraisalNoticeModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 148) "1"
      "侦查机关应当将用作证据的鉴定意见告知犯罪嫌疑人、被害人。如果犯罪嫌疑人、被害人提出申请，可以补充鉴定或者重新鉴定。")
    "凡用作证据的鉴定意见必须同时告知犯罪嫌疑人与被害人；犯罪嫌疑人或被害人提出申请的，可以补充鉴定或者重新鉴定。"
    "两项输出分别核验双向告知程序完备性与补充/重新鉴定申请触发。"
    (fun usedAsEvidence notifiedSuspect notifiedVictim suspectOrVictimApplied =>
      (usedAsEvidence.not.or (notifiedSuspect.and notifiedVictim),
       usedAsEvidence.and suspectOrVictimApplied))
    (externalFacts := ["鉴定意见是否用作证据、是否已告知犯罪嫌疑人、是否已告知被害人、犯罪嫌疑人或被害人是否提出补充或重新鉴定申请。"])

/-- 第一百四十八条：鉴定意见双向告知与申请补充/重新鉴定双输出全称充要条件。 -/
theorem art148_appraisal_notice_iff (used nSusp nVic app : FactStatus) :
    ((art148AppraisalNoticeModel.expected used nSusp nVic app).1 = .established ↔
      used = .negated ∨ (nSusp = .established ∧ nVic = .established)) ∧
    ((art148AppraisalNoticeModel.expected used nSusp nVic app).1 = .negated ↔
      used = .established ∧ (nSusp = .negated ∨ nVic = .negated)) ∧
    ((art148AppraisalNoticeModel.expected used nSusp nVic app).2 = .established ↔
      used = .established ∧ app = .established) ∧
    ((art148AppraisalNoticeModel.expected used nSusp nVic app).2 = .negated ↔
      used = .negated ∨ app = .negated) := by
  simp [art148AppraisalNoticeModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第一百四十九条：对犯罪嫌疑人作精神病鉴定的期间不计入办案期限。
返回扣除精神病鉴定期间后的计入办案日数（总经过日数未知或鉴定日数超过总经过日数时失败关闭返回 `none`）。 -/
@[legal_model] def art149PsychiatricAppraisalExclusionModel :
    LegalModel (Bool → Option Nat → Option Nat → Option Nat) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 149) "1" "对犯罪嫌疑人作精神病鉴定的期间不计入办案期限。")
    "仅对犯罪嫌疑人作精神病鉴定的期间不计入办案期限（扣除该段日数）；非精神病鉴定不得依本条扣除；时间数据缺失或鉴定日数大于总经过日数时保持 `none`。"
    "以精确整数减法计算扣除后计入办案日数，避免下溢掩盖输入矛盾。"
    (fun isSuspectPsychiatricAppraisal totalElapsedDays appraisalDays =>
      match totalElapsedDays, appraisalDays with
      | none, _ => none
      | some total, none => if isSuspectPsychiatricAppraisal then none else some total
      | some total, some app =>
        if !isSuspectPsychiatricAppraisal then some total
        else if app ≤ total then some (total - app) else none)
    (externalFacts := ["是否系对犯罪嫌疑人作精神病鉴定、总经过办案日数、精神病鉴定期间日数。"])

/-- 第一百四十九条：精神病鉴定期间不计入办案期限全称精确公式（覆盖全部 `none` 失败关闭与 `some` 精确扣除分支）。 -/
theorem art149_psychiatric_appraisal_exclusion_spec (isPsych : Bool) (total? app? : Option Nat) :
    (total? = none →
      art149PsychiatricAppraisalExclusionModel.expected isPsych total? app? = none) ∧
    (∀ total, isPsych = true →
      art149PsychiatricAppraisalExclusionModel.expected isPsych (some total) none = none) ∧
    (∀ total, isPsych = false →
      art149PsychiatricAppraisalExclusionModel.expected isPsych (some total) none = some total) ∧
    (∀ total app, isPsych = false →
      art149PsychiatricAppraisalExclusionModel.expected isPsych (some total) (some app) = some total) ∧
    (∀ total app, isPsych = true → app ≤ total →
      art149PsychiatricAppraisalExclusionModel.expected isPsych (some total) (some app) = some (total - app)) ∧
    (∀ total app, isPsych = true → total < app →
      art149PsychiatricAppraisalExclusionModel.expected isPsych (some total) (some app) = none) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; simp [art149PsychiatricAppraisalExclusionModel, LegalModel.literal, h]
  · intro total h; simp [art149PsychiatricAppraisalExclusionModel, LegalModel.literal, h]
  · intro total h; simp [art149PsychiatricAppraisalExclusionModel, LegalModel.literal, h]
  · intro total app h; simp [art149PsychiatricAppraisalExclusionModel, LegalModel.literal, h]
  · intro total app h1 h2; simp [art149PsychiatricAppraisalExclusionModel, LegalModel.literal, h1, h2]
  · intro total app h1 h2
    have hge : ¬ app ≤ total := Nat.not_le.mpr h2
    simp [art149PsychiatricAppraisalExclusionModel, LegalModel.literal, h1, hge]

/-! ## 第一百五十条至第一百五十四条：技术侦查措施、精确公历三个月有效期与候选分歧 -/

/-- 第一百五十条第一款明列的公安机关立案后可采取技术侦查措施的五类严重犯罪案件。 -/
@[legal_model, legal_non_action] inductive Art150PoliceCaseKind where
  | nationalSecurityCrime
  | terrorismCrime
  | mafiaStyleOrgCrime
  | majorDrugCrime
  | otherSeriousHarmToSociety
  deriving DecidableEq, Repr

/-- 第一百五十条第一款：公安机关技术侦查五类适用案件明列模型。 -/
@[legal_model] def art150PoliceCaseKindsModel : LegalModel (List Art150PoliceCaseKind) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 150) "1"
      "公安机关在立案后，对于危害国家安全犯罪、恐怖活动犯罪、黑社会性质的组织犯罪、重大毒品犯罪或者其他严重危害社会的犯罪案件，根据侦查犯罪的需要，经过严格的批准手续，可以采取技术侦查措施。")
    "完整列明公安机关立案后经严格批准手续可采取技术侦查措施的五类严重犯罪案件范围。"
    "限立案后且经严格批准手续方得启动。"
    [.nationalSecurityCrime, .terrorismCrime, .mafiaStyleOrgCrime,
     .majorDrugCrime, .otherSeriousHarmToSociety]

/-- 第一百五十条第一款五类严重犯罪案件词项映射。 -/
@[legal_model] def art150PoliceCaseKindsMapping :
    LegalModel.EnumerationMapping art150PoliceCaseKindsModel :=
  art150PoliceCaseKindsModel.mapAtoms
    [("危害国家安全犯罪", .nationalSecurityCrime),
     ("恐怖活动犯罪", .terrorismCrime),
     ("黑社会性质的组织犯罪", .mafiaStyleOrgCrime),
     ("重大毒品犯罪", .majorDrugCrime),
     ("其他严重危害社会的犯罪案件", .otherSeriousHarmToSociety)]

/-- 第一百五十条：技术侦查三条法定路径输入。 -/
@[legal_model] structure Art150TechInvFacts where
  caseFiled : FactStatus
  policeCaseKind : Art150PoliceCaseKind → FactStatus
  procuratorateAbuseSeriousPersonalRightsMajorCase : FactStatus
  investigativeNeed : FactStatus
  strictApprovalCompleted : FactStatus
  executedByDesignatedOrganForProc : FactStatus
  wantedOrArrestAuthorizedFugitive : FactStatus
  pursuitNecessaryAndApproved : FactStatus

/-- 第一百五十条第一至三款：返回（公安立案后技术侦查合法，检察院立案后技术侦查合法，追捕在逃人员技术侦查合法）。 -/
@[legal_model] def art150TechInvestigationModel :
    LegalModel (Art150TechInvFacts → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 150) "1"
      "公安机关在立案后，对于危害国家安全犯罪、恐怖活动犯罪、黑社会性质的组织犯罪、重大毒品犯罪或者其他严重危害社会的犯罪案件，根据侦查犯罪的需要，经过严格的批准手续，可以采取技术侦查措施。")
    "第一款限公安机关立案后五类严重案件经侦查需要与严格批准手续；第二款限检察院立案后职权严重侵犯公民人身权利重大犯罪且交有关机关执行；第三款限追捕被通缉或批准决定逮捕的在逃人员经批准采取必需措施。"
    "三路径严格隔离，立案前不得适用第一、二款，检察院自侦案件须交有关机关执行。"
    (fun f =>
      let policeTrack :=
        f.caseFiled.and
          ((anyOf (art150PoliceCaseKindsModel.expected.map f.policeCaseKind)).and
            (f.investigativeNeed.and f.strictApprovalCompleted))
      let procTrack :=
        f.caseFiled.and
          (f.procuratorateAbuseSeriousPersonalRightsMajorCase.and
            (f.investigativeNeed.and
              (f.strictApprovalCompleted.and f.executedByDesignatedOrganForProc)))
      let pursuitTrack :=
        f.wantedOrArrestAuthorizedFugitive.and f.pursuitNecessaryAndApproved
      (policeTrack, procTrack, pursuitTrack))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 150) "2"
          "人民检察院在立案后，对于利用职权实施的严重侵犯公民人身权利的重大犯罪案件，根据侦查犯罪的需要，经过严格的批准手续，可以采取技术侦查措施，按照规定交有关机关执行。")
        "第二款：检察院立案后技术侦查及交有关机关执行。",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 150) "3"
          "追捕被通缉或者批准、决定逮捕的在逃的犯罪嫌疑人、被告人，经过批准，可以采取追捕所必需的技术侦查措施。")
        "第三款：追捕通缉或在逃应捕人员所必需的技术侦查措施。"])
    (externalFacts := ["是否已立案、案件是否属五类严重犯罪或检察职权严重侵犯人身权利重大犯罪、是否出于侦查需要、是否经过严格批准手续、检察案件是否交有关机关执行、是否追捕通缉或批准决定逮捕在逃人员且经批准必需。"])

/-- 第一百五十条：技术侦查三路径全称充要条件。 -/
theorem art150_tech_investigation_iff (f : Art150TechInvFacts) :
    ((art150TechInvestigationModel.expected f).1 = .established ↔
      f.caseFiled = .established ∧
      (f.policeCaseKind .nationalSecurityCrime = .established ∨
       f.policeCaseKind .terrorismCrime = .established ∨
       f.policeCaseKind .mafiaStyleOrgCrime = .established ∨
       f.policeCaseKind .majorDrugCrime = .established ∨
       f.policeCaseKind .otherSeriousHarmToSociety = .established) ∧
      f.investigativeNeed = .established ∧ f.strictApprovalCompleted = .established) ∧
    ((art150TechInvestigationModel.expected f).1 = .negated ↔
      f.caseFiled = .negated ∨
      (f.policeCaseKind .nationalSecurityCrime = .negated ∧
       f.policeCaseKind .terrorismCrime = .negated ∧
       f.policeCaseKind .mafiaStyleOrgCrime = .negated ∧
       f.policeCaseKind .majorDrugCrime = .negated ∧
       f.policeCaseKind .otherSeriousHarmToSociety = .negated) ∨
      f.investigativeNeed = .negated ∨ f.strictApprovalCompleted = .negated) ∧
    ((art150TechInvestigationModel.expected f).2.1 = .established ↔
      f.caseFiled = .established ∧
      f.procuratorateAbuseSeriousPersonalRightsMajorCase = .established ∧
      f.investigativeNeed = .established ∧
      f.strictApprovalCompleted = .established ∧
      f.executedByDesignatedOrganForProc = .established) ∧
    ((art150TechInvestigationModel.expected f).2.1 = .negated ↔
      f.caseFiled = .negated ∨
      f.procuratorateAbuseSeriousPersonalRightsMajorCase = .negated ∨
      f.investigativeNeed = .negated ∨
      f.strictApprovalCompleted = .negated ∨
      f.executedByDesignatedOrganForProc = .negated) ∧
    ((art150TechInvestigationModel.expected f).2.2 = .established ↔
      f.wantedOrArrestAuthorizedFugitive = .established ∧
      f.pursuitNecessaryAndApproved = .established) ∧
    ((art150TechInvestigationModel.expected f).2.2 = .negated ↔
      f.wantedOrArrestAuthorizedFugitive = .negated ∨
      f.pursuitNecessaryAndApproved = .negated) := by
  simp [art150TechInvestigationModel, art150PoliceCaseKindsModel, LegalModel.literal, anyOf,
    and_est_iff, and_neg_iff, or_est_iff, or_neg_iff]

/-- 第一百五十一条：技术侦查批准决定精确公历三个月有效期（复用 `TimePeriod.computePeriodEnd`，杜绝 90 日近似）。
`startRule` 开放起算当日是否计入参数，便于直接对照第 105 条第 2 款与字面“自签发之日起”。 -/
@[legal_model] def art151InitialThreeMonthExpiryModel :
    LegalModel (Ymd → StartRule → TimeOutcome Ymd) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 151) "1"
      "批准决定应当根据侦查犯罪的需要，确定采取技术侦查措施的种类和适用对象。批准决定自签发之日起三个月以内有效。对于不需要继续采取技术侦查措施的，应当及时解除；对于复杂、疑难案件，期限届满仍有必要继续采取技术侦查措施的，经过批准，有效期可以延长，每次不得超过三个月。")
    "技术侦查批准决定自签发之日起按精确公历三个月计算有效期（自动处理闰年与月末截断，不使用 90 日近似）；起算日排除/包含通过 `StartRule` 显式区分。"
    "不假设延长存在节假日顺延，采用 `.noRollover` 精确公历日历算术。"
    (fun issueDate startRule =>
      computePeriodEnd issueDate (.months 3) startRule .noRollover (fun _ => .workday))
    (externalFacts := ["批准决定签发公历日期、起算当日计入规则。"])

/-- 第一百五十一条：单次延长与及时解除规则。返回（应当及时解除，本次延长申请合限，每次延长月数不超过 3 个月）。 -/
@[legal_model] def art151RenewalAndReleaseModel :
    LegalModel (FactStatus → FactStatus → FactStatus → Option Nat →
      FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 151) "1"
      "批准决定应当根据侦查犯罪的需要，确定采取技术侦查措施的种类和适用对象。批准决定自签发之日起三个月以内有效。对于不需要继续采取技术侦查措施的，应当及时解除；对于复杂、疑难案件，期限届满仍有必要继续采取技术侦查措施的，经过批准，有效期可以延长，每次不得超过三个月。")
    "不再需要继续采取的应当及时解除；属复杂疑难案件且期满仍有必要并经批准的可以延长，且每次延长不得超过 3 个月（条文正文未明文限定总延长次数上限）。"
    "三项输出分别核验及时解除义务、延长实质与审批要件及单次 3 个月闭上界。"
    (fun stillNeeded complexOrDifficult approvedForRenewal renewalMonths =>
      let renewalEligible :=
        stillNeeded.and (complexOrDifficult.and approvedForRenewal)
      (stillNeeded.not,
       renewalEligible.and (withinLimit 3 renewalMonths),
       withinLimit 3 renewalMonths))
    (externalFacts := ["是否仍有必要继续采取、是否复杂疑难案件、是否经批准延长、本次延长月数（未知传 none）。"])

/-- 第一百五十一条：及时解除与单次不超过三个月延长三输出全称充要条件。 -/
theorem art151_renewal_and_release_iff (need comp app : FactStatus) (m : Option Nat) :
    ((art151RenewalAndReleaseModel.expected need comp app m).1 = .established ↔ need = .negated) ∧
    ((art151RenewalAndReleaseModel.expected need comp app m).1 = .negated ↔ need = .established) ∧
    ((art151RenewalAndReleaseModel.expected need comp app m).2.1 = .established ↔
      need = .established ∧ comp = .established ∧ app = .established ∧
      ∃ k, m = some k ∧ k ≤ 3) ∧
    ((art151RenewalAndReleaseModel.expected need comp app m).2.1 = .negated ↔
      need = .negated ∨ comp = .negated ∨ app = .negated ∨
      ∃ k, m = some k ∧ 3 < k) ∧
    ((art151RenewalAndReleaseModel.expected need comp app m).2.2 = .established ↔
      ∃ k, m = some k ∧ k ≤ 3) ∧
    ((art151RenewalAndReleaseModel.expected need comp app m).2.2 = .negated ↔
      ∃ k, m = some k ∧ 3 < k) := by
  simp [art151RenewalAndReleaseModel, LegalModel.literal, and_est_iff, and_neg_iff,
    not_est_iff, not_neg_iff, withinLimit_est_iff, withinLimit_neg_iff, and_assoc, or_assoc]

/-- 第一百五十一条：条文正文对总延长次数未设法定封顶（与第 156/158/159 条侦查羁押有限延长次数形成鲜明对比，构成待补解释空白线索）。
对任意自然数轮次 `k`，只要每轮均满足复杂疑难、仍有必要、经批准且单次不超过 3 个月，按条文正文每轮均合法。 -/
theorem art151_renewal_count_unbounded (k : Nat) :
    ∀ (_round : Nat), _round ≤ k →
      (art151RenewalAndReleaseModel.expected .established .established .established (some 3)).2.1 =
        .established := by
  intro _ _
  decide

/-- 第一百五十一条起算当日双候选解释查询场景：（签发日期，查验执行日期）。 -/
@[legal_model] structure Art151StartDayCase where
  issueDate : Ymd
  checkDate : Ymd
  deriving DecidableEq, Repr

/-- 第一百五十一条：核验查验日期是否落入按给定 `StartRule` 计算的三个月有效期内（含期满当日）。 -/
@[legal_model] def art151WithinValidityModel :
    LegalModel (StartRule → Art151StartDayCase → Bool) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 151) "1" "批准决定自签发之日起三个月以内有效。")
    "判定给定查验日期是否位于签发日期（含）至按对应起算规则算出的三个月精确公历期满日（含）之间。"
    "日期无效时返回 `false`（失败关闭）。"
    (fun rule c =>
      if !c.issueDate.valid || !c.checkDate.valid || c.checkDate.lt c.issueDate then false
      else match art151InitialThreeMonthExpiryModel.expected c.issueDate rule with
        | .determined exp => c.checkDate.le exp
        | .unknown _ => false)

/-- 第一百五十一条候选解释甲（未核验）：适用第 105 条第 2 款，签发当日不算在三个月期间以内（`.excludeStartDay`）。 -/
@[legal_auxiliary "第一百五十一条三个月起算日的未核验候选解释（排除签发当日）"]
def art151StartDayExcludeCandidate : Candidate Art151StartDayCase where
  id := "cpl_art151_exclude_issue_day_per_art105"
  provisionId := "cn_09_001#151.1"
  methods := [.systematic]
  basis := {
    kind := .statutoryText
    sourceTitle := "《中华人民共和国刑事诉讼法》（2018-10-26）第一百五十一条联动第一百零五条第二款（起算日不算在期间以内）"
    effectiveDate := some 20181026
    scopeNote := "适用于技术侦查批准决定三个月有效期届满日计算。"
  }
  status := .unverified
  applies := fun c => c.issueDate.valid = true ∧ c.checkDate.valid = true ∧ c.issueDate.le c.checkDate = true
  holds := fun c => art151WithinValidityModel.expected .excludeStartDay c = true

/-- 第一百五十一条候选解释乙（未核验）：依“自签发之日起”字面起算，签发当日计入三个月有效期（`.includeStartDay`）。 -/
@[legal_auxiliary "第一百五十一条三个月起算日的未核验候选解释（包含签发当日）"]
def art151StartDayIncludeCandidate : Candidate Art151StartDayCase where
  id := "cpl_art151_include_issue_day_literal"
  provisionId := "cn_09_001#151.1"
  methods := [.literal]
  basis := {
    kind := .statutoryText
    sourceTitle := "《中华人民共和国刑事诉讼法》（2018-10-26）第一百五十一条（字面“自签发之日起”起算日计入读法）"
    effectiveDate := some 20181026
    scopeNote := "适用于技术侦查批准决定三个月有效期届满日计算。"
  }
  status := .unverified
  applies := fun c => c.issueDate.valid = true ∧ c.checkDate.valid = true ∧ c.issueDate.le c.checkDate = true
  holds := fun c => art151WithinValidityModel.expected .includeStartDay c = true

/-- 第一百五十一条：批准决定三个月有效期全称等价于内核精确公历 `computePeriodEnd`。 -/
theorem art151_initial_three_month_expiry_eq (issueDate : Ymd) (rule : StartRule) :
    art151InitialThreeMonthExpiryModel.expected issueDate rule =
      computePeriodEnd issueDate (.months 3) rule .noRollover (fun _ => .workday) := rfl

/-- 第一百五十一条：有效期内判定全称刻画（锁定日期无效、倒置失败关闭与合法日期的精确公历届满比较）。 -/
theorem art151_within_validity_full_spec (rule : StartRule) (c : Art151StartDayCase) :
    ((c.issueDate.valid = false ∨ c.checkDate.valid = false ∨ c.checkDate.lt c.issueDate = true) →
      art151WithinValidityModel.expected rule c = false) ∧
    (c.issueDate.valid = true → c.checkDate.valid = true → c.checkDate.lt c.issueDate = false →
      art151WithinValidityModel.expected rule c =
        match computePeriodEnd c.issueDate (.months 3) rule .noRollover (fun _ => .workday) with
        | .determined exp => c.checkDate.le exp
        | .unknown _ => false) ∧
    (art151WithinValidityModel.expected rule c = true ↔
      c.issueDate.valid = true ∧ c.checkDate.valid = true ∧ c.checkDate.lt c.issueDate = false ∧
      ∃ exp, computePeriodEnd c.issueDate (.months 3) rule .noRollover (fun _ => .workday) = .determined exp ∧
        c.checkDate.le exp = true) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rcases h with h | h | h <;>
      simp [art151WithinValidityModel, LegalModel.literal, h]
  · intro h1 h2 h3
    simp [art151WithinValidityModel, art151InitialThreeMonthExpiryModel, LegalModel.literal, h1, h2, h3]
  · by_cases h1 : c.issueDate.valid = true
    · by_cases h2 : c.checkDate.valid = true
      · by_cases h3 : c.checkDate.lt c.issueDate = true
        · simp [art151WithinValidityModel, LegalModel.literal, h1, h2, h3]
        · have h3f : c.checkDate.lt c.issueDate = false := Bool.eq_false_iff.mpr h3
          simp only [art151WithinValidityModel, art151InitialThreeMonthExpiryModel, LegalModel.literal,
            h1, h2, h3f, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
            true_and]
          cases hcomp : computePeriodEnd c.issueDate (.months 3) rule .noRollover (fun _ => .workday) with
          | unknown r => simp
          | determined exp => simp
      · have h2f : c.checkDate.valid = false := Bool.eq_false_iff.mpr h2
        simp [art151WithinValidityModel, LegalModel.literal, h1, h2f]
    · have h1f : c.issueDate.valid = false := Bool.eq_false_iff.mpr h1
      simp [art151WithinValidityModel, LegalModel.literal, h1f]

@[legal_auxiliary "公历 Ymd 字典序弱偏序传递性，供第一百五十一条双候选分歧域全称证明使用"]
private theorem ymd_le_trans {a b c : Ymd} (hab : a.le b = true) (hbc : b.le c = true) :
    a.le c = true := by
  unfold Ymd.le Ymd.lt at hab hbc ⊢
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hab hbc ⊢
  rcases hab with rfl | h1
  · exact hbc
  · rcases hbc with rfl | h2
    · exact Or.inr h1
    · right
      omega

@[legal_auxiliary "合法日期加 3 个公历月时包含起算日届满日不晚于排除起算日届满日"]
private theorem addMonths3_incl_le_excl {d expExcl expIncl : Ymd}
    (hexcl : d.addMonthsClamped? 3 = some expExcl)
    (hincl : d.addMonthsInclusive? 3 = some expIncl) :
    expIncl.le expExcl = true := by
  unfold Ymd.addMonthsClamped? at hexcl
  unfold Ymd.addMonthsInclusive? at hincl
  by_cases hv : d.valid = true
  · simp only [hv, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hexcl hincl
    cases hexcl
    by_cases hd1 : (d.day == 1) = true
    · simp only [hd1, ↓reduceIte] at hincl
      cases hincl
      unfold Ymd.le Ymd.lt
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      right
      omega
    · simp only [hd1, Bool.false_eq_true, ↓reduceIte] at hincl
      cases hincl
      unfold Ymd.le Ymd.lt
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      let dim := daysInMonth (((d.year - 1) * 12 + (d.month - 1) + 3) / 12 + 1)
        (((d.year - 1) * 12 + (d.month - 1) + 3) % 12 + 1)
      have hleDay : Nat.min (d.day - 1) dim ≤ Nat.min d.day dim := by
        simp only [Nat.min_def]; split <;> split <;> omega
      by_cases hEq : Nat.min (d.day - 1) dim = Nat.min d.day dim
      · left; simp [dim] at hEq; simp [hEq]
      · right
        have hlt : Nat.min (d.day - 1) dim < Nat.min d.day dim :=
          Nat.lt_of_le_of_ne hleDay hEq
        simp [dim] at hlt
        simp [hlt]
  · have hvf : d.valid = false := Bool.eq_false_iff.mpr hv
    simp [hvf] at hexcl

/-- 第一百五十一条：起算日双候选读法全称精确分歧域定理。
两项候选读法发生分歧，当且仅当签发日与查验日合法且不倒置、查验日位于包含起算日届满日之后且不晚于排除起算日届满日。 -/
theorem art151_start_day_disagreement_iff (c : Art151StartDayCase) :
    (art151StartDayExcludeCandidate.holds c ↔ ¬ art151StartDayIncludeCandidate.holds c) ↔
      c.issueDate.valid = true ∧ c.checkDate.valid = true ∧ c.checkDate.lt c.issueDate = false ∧
      ∃ expExcl expIncl,
        c.issueDate.addMonthsClamped? 3 = some expExcl ∧
        c.issueDate.addMonthsInclusive? 3 = some expIncl ∧
        c.checkDate.le expExcl = true ∧
        c.checkDate.le expIncl = false := by
  have hExcl := (art151_within_validity_full_spec .excludeStartDay c).2.2
  have hIncl := (art151_within_validity_full_spec .includeStartDay c).2.2
  change (art151WithinValidityModel.expected .excludeStartDay c = true ↔
    ¬ art151WithinValidityModel.expected .includeStartDay c = true) ↔ _
  rw [hExcl, hIncl]
  by_cases h1 : c.issueDate.valid = true
  · by_cases h2 : c.checkDate.valid = true
    · by_cases h3 : c.checkDate.lt c.issueDate = false
      · have hcompExcl :
            computePeriodEnd c.issueDate (.months 3) .excludeStartDay .noRollover (fun _ => .workday) =
              match c.issueDate.addMonthsClamped? 3 with
              | some e => .determined e
              | none => .unknown .invalidDate := by
          simp only [computePeriodEnd, computeRawPeriodEnd, h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases c.issueDate.addMonthsClamped? 3 <;> rfl
        have hcompIncl :
            computePeriodEnd c.issueDate (.months 3) .includeStartDay .noRollover (fun _ => .workday) =
              match c.issueDate.addMonthsInclusive? 3 with
              | some e => .determined e
              | none => .unknown .invalidDate := by
          simp only [computePeriodEnd, computeRawPeriodEnd, h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases c.issueDate.addMonthsInclusive? 3 <;> rfl
        rw [hcompExcl, hcompIncl]
        cases ha : c.issueDate.addMonthsClamped? 3 with
        | none =>
          exfalso; unfold Ymd.addMonthsClamped? at ha; simp [h1] at ha
        | some expExcl =>
          cases hb : c.issueDate.addMonthsInclusive? 3 with
          | none =>
            exfalso; unfold Ymd.addMonthsInclusive? at hb; simp [h1] at hb; split at hb <;> simp at hb
          | some expIncl =>
            have hle : expIncl.le expExcl = true := addMonths3_incl_le_excl ha hb
            simp only [h1, h2, h3, true_and, TimeOutcome.determined.injEq, exists_eq_left']
            cases hce : c.checkDate.le expExcl <;> cases hci : c.checkDate.le expIncl
            · simp [hce, hci]
            · exfalso
              have htrue := ymd_le_trans hci hle
              simp [hce] at htrue
            · simp [hce, hci]
            · simp [hci]
      · simp [h1, h2, h3]
    · simp [h1, h2]
  · simp [h1]

/-- 第一百五十一条：起算日双候选非重言见证与闰年/月末精确公历验证。
2024-03-01 签发时：2024-05-31 双有效、2024-06-01 发生分歧（排除起算日有效 vs 包含起算日失效）、2024-06-02 双失效；
2023-11-30 签发加三个公历月在闰年精确截断至 2024-02-29（排除起算日）而非 90 日硬编码。 -/
theorem art151_start_day_candidates_disagree_and_leap :
    art151StartDayExcludeCandidate.status = .unverified ∧
    art151StartDayIncludeCandidate.status = .unverified ∧
    art151InitialThreeMonthExpiryModel.expected ⟨2023, 11, 30⟩ .excludeStartDay = .determined ⟨2024, 2, 29⟩ ∧
    art151WithinValidityModel.expected .excludeStartDay ⟨⟨2024, 3, 1⟩, ⟨2024, 5, 31⟩⟩ = true ∧
    art151WithinValidityModel.expected .includeStartDay ⟨⟨2024, 3, 1⟩, ⟨2024, 5, 31⟩⟩ = true ∧
    art151WithinValidityModel.expected .excludeStartDay ⟨⟨2024, 3, 1⟩, ⟨2024, 6, 1⟩⟩ = true ∧
    art151WithinValidityModel.expected .includeStartDay ⟨⟨2024, 3, 1⟩, ⟨2024, 6, 1⟩⟩ = false ∧
    art151WithinValidityModel.expected .excludeStartDay ⟨⟨2024, 3, 1⟩, ⟨2024, 6, 2⟩⟩ = false ∧
    art151WithinValidityModel.expected .includeStartDay ⟨⟨2024, 3, 1⟩, ⟨2024, 6, 2⟩⟩ = false ∧
    DisagreeOn
      (fun c => c.issueDate.valid = true ∧ c.checkDate.valid = true ∧ c.issueDate.le c.checkDate = true)
      art151StartDayExcludeCandidate.holds art151StartDayIncludeCandidate.holds := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  refine ⟨⟨⟨2024, 3, 1⟩, ⟨2024, 6, 1⟩⟩, by decide, Or.inl ?_⟩
  simp [art151StartDayExcludeCandidate, art151StartDayIncludeCandidate]
  decide

/-- 第一百五十二条第一至四款：技术侦查执行四重约束（严守批准范围期限、涉密保密与无关销毁、用途专限刑诉、第三方配合保密）。 -/
@[legal_model] structure Art152SafeguardFacts where
  strictlyMatchesApprovedTypeTargetTerm : FactStatus
  secretsAndPrivacyKeptConfidential : FactStatus
  unrelatedMaterialsPromptlyDestroyed : FactStatus
  usedOnlyForInvestigationProsecutionTrial : FactStatus
  lawfulPoliceMeasureActive : FactStatus

/-- 第一百五十二条：返回（技术侦查执行与材料使用全合规，有关单位和个人负有配合并保密义务）。 -/
@[legal_model] def art152TechInvSafeguardsModel :
    LegalModel (Art152SafeguardFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 152) "1" "采取技术侦查措施，必须严格按照批准的措施种类、适用对象和期限执行。")
    "技术侦查合法执行须同时严守批准种类/对象/期限、履行涉密与隐私保密、及时销毁无关材料，且材料仅用于犯罪侦查、起诉与审判；公安机关依法采取技术侦查时有关单位和个人应当配合并保密。"
    "四项实质约束呈合取关系，违反任一项即否定执行合规性。"
    (fun f =>
      (f.strictlyMatchesApprovedTypeTargetTerm.and
        (f.secretsAndPrivacyKeptConfidential.and
          (f.unrelatedMaterialsPromptlyDestroyed.and f.usedOnlyForInvestigationProsecutionTrial)),
       f.lawfulPoliceMeasureActive))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 152) "2"
          "侦查人员对采取技术侦查措施过程中知悉的国家秘密、商业秘密和个人隐私，应当保密；对采取技术侦查措施获取的与案件无关的材料，必须及时销毁。")
        "第二款：涉密保密与无关材料及时销毁。",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 152) "3"
          "采取技术侦查措施获取的材料，只能用于对犯罪的侦查、起诉和审判，不得用于其他用途。")
        "第三款：用途严格限定为犯罪侦查、起诉和审判。",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 152) "4"
          "公安机关依法采取技术侦查措施，有关单位和个人应当配合，并对有关情况予以保密。")
        "第四款：有关单位和个人配合与保密义务。"])
    (externalFacts := ["是否严格按批准种类对象期限执行、是否对秘密与隐私保密、是否及时销毁无关材料、是否仅用于侦查起诉审判、公安是否依法采取措施。"])

/-- 第一百五十二条：技术侦查四重保障合规与第三方配合保密双输出全称充要条件。 -/
theorem art152_tech_inv_safeguards_iff (f : Art152SafeguardFacts) :
    ((art152TechInvSafeguardsModel.expected f).1 = .established ↔
      f.strictlyMatchesApprovedTypeTargetTerm = .established ∧
      f.secretsAndPrivacyKeptConfidential = .established ∧
      f.unrelatedMaterialsPromptlyDestroyed = .established ∧
      f.usedOnlyForInvestigationProsecutionTrial = .established) ∧
    ((art152TechInvSafeguardsModel.expected f).1 = .negated ↔
      f.strictlyMatchesApprovedTypeTargetTerm = .negated ∨
      f.secretsAndPrivacyKeptConfidential = .negated ∨
      f.unrelatedMaterialsPromptlyDestroyed = .negated ∨
      f.usedOnlyForInvestigationProsecutionTrial = .negated) ∧
    ((art152TechInvSafeguardsModel.expected f).2 = .established ↔
      f.lawfulPoliceMeasureActive = .established) ∧
    ((art152TechInvSafeguardsModel.expected f).2 = .negated ↔
      f.lawfulPoliceMeasureActive = .negated) := by
  simp [art152TechInvSafeguardsModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第一百五十三条第一、二款：隐匿身份侦查（含禁止犯意引诱与公共/人身重大危险禁令）与控制下交付。 -/
@[legal_model] structure Art153UndercoverFacts where
  necessaryToAscertainFacts : FactStatus
  decidedByPoliceChief : FactStatus
  inducesOthersToCommitCrime : FactStatus
  endangersPublicSafetyOrMajorPersonalDanger : FactStatus
  involvesDrugContrabandOrPropertyDelivery : FactStatus
  controlledDeliveryNeededPerRegs : FactStatus

/-- 第一百五十三条：返回（隐匿身份侦查合法且未触犯禁止红线，可以实施控制下交付）。 -/
@[legal_model] def art153UndercoverAndControlledDeliveryModel :
    LegalModel (Art153UndercoverFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 153) "1"
      "为了查明案情，在必要的时候，经公安机关负责人决定，可以由有关人员隐匿其身份实施侦查。但是，不得诱使他人犯罪，不得采用可能危害公共安全或者发生重大人身危险的方法。")
    "隐匿身份侦查须具备查明案情必要、公安机关负责人决定，且严禁诱使他人犯罪或采用危害公共安全、发生重大人身危险的方法；涉及给付毒品等违禁品或财物的犯罪可根据侦查需要依规定实施控制下交付。"
    "两项禁止红线任一触犯即直接否定隐匿身份侦查合法性。"
    (fun f =>
      (f.necessaryToAscertainFacts.and
        (f.decidedByPoliceChief.and
          (f.inducesOthersToCommitCrime.not.and
            f.endangersPublicSafetyOrMajorPersonalDanger.not)),
       f.involvesDrugContrabandOrPropertyDelivery.and f.controlledDeliveryNeededPerRegs))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 153) "2"
          "对涉及给付毒品等违禁品或者财物的犯罪活动，公安机关根据侦查犯罪的需要，可以依照规定实施控制下交付。")
        "第二款：涉及毒品等违禁品或财物的控制下交付。"])
    (externalFacts := ["是否查明案情必要、是否经公安机关负责人决定、是否诱使他人犯罪、是否采用可能危害公共安全或发生重大人身危险方法、是否涉及给付毒品违禁品或财物及依规定需要控制下交付。"])

/-- 第一百五十三条：隐匿身份侦查合法性与控制下交付双输出全称充要条件。 -/
theorem art153_undercover_and_controlled_delivery_iff (f : Art153UndercoverFacts) :
    ((art153UndercoverAndControlledDeliveryModel.expected f).1 = .established ↔
      f.necessaryToAscertainFacts = .established ∧
      f.decidedByPoliceChief = .established ∧
      f.inducesOthersToCommitCrime = .negated ∧
      f.endangersPublicSafetyOrMajorPersonalDanger = .negated) ∧
    ((art153UndercoverAndControlledDeliveryModel.expected f).1 = .negated ↔
      f.necessaryToAscertainFacts = .negated ∨
      f.decidedByPoliceChief = .negated ∨
      f.inducesOthersToCommitCrime = .established ∨
      f.endangersPublicSafetyOrMajorPersonalDanger = .established) ∧
    ((art153UndercoverAndControlledDeliveryModel.expected f).2 = .established ↔
      f.involvesDrugContrabandOrPropertyDelivery = .established ∧
      f.controlledDeliveryNeededPerRegs = .established) ∧
    ((art153UndercoverAndControlledDeliveryModel.expected f).2 = .negated ↔
      f.involvesDrugContrabandOrPropertyDelivery = .negated ∨
      f.controlledDeliveryNeededPerRegs = .negated) := by
  simp [art153UndercoverAndControlledDeliveryModel, LegalModel.literal, and_est_iff, and_neg_iff,
    not_est_iff, not_neg_iff]

/-- 第一百五十四条：技术侦查材料证据化、风险保护措施与必要时庭外核实。 -/
@[legal_model] def art154TechEvidenceProtectionModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 154) "1"
      "依照本节规定采取侦查措施收集的材料在刑事诉讼中可以作为证据使用。如果使用该证据可能危及有关人员的人身安全，或者可能产生其他严重后果的，应当采取不暴露有关人员身份、技术方法等保护措施，必要的时候，可以由审判人员在庭外对证据进行核实。")
    "依照本节规定收集的材料可在刑事诉讼中作为证据使用；使用可能危及有关人员人身安全或产生其他严重后果的应当采取不暴露身份、技术方法等保护措施；必要时可由审判人员在庭外核实。"
    "三项输出分别刻画证据使用资格、强制保护措施触发与庭外核实权限。"
    (fun collectedLawfullyUnderSection mayEndangerSafetyOrSeriousConsequence outOfCourtVerifyNecessary =>
      let protectDue := collectedLawfullyUnderSection.and mayEndangerSafetyOrSeriousConsequence
      (collectedLawfullyUnderSection, protectDue, protectDue.and outOfCourtVerifyNecessary))
    (externalFacts := ["材料是否依照本节规定收集、使用该证据是否可能危及有关人员人身安全或产生其他严重后果、是否必要由审判人员庭外核实。"])

/-- 第一百五十四条：技术侦查证据使用、保护措施与庭外核实三输出全称充要条件。 -/
theorem art154_tech_evidence_protection_iff (lawf risk nec : FactStatus) :
    ((art154TechEvidenceProtectionModel.expected lawf risk nec).1 = .established ↔
      lawf = .established) ∧
    ((art154TechEvidenceProtectionModel.expected lawf risk nec).1 = .negated ↔
      lawf = .negated) ∧
    ((art154TechEvidenceProtectionModel.expected lawf risk nec).2.1 = .established ↔
      lawf = .established ∧ risk = .established) ∧
    ((art154TechEvidenceProtectionModel.expected lawf risk nec).2.1 = .negated ↔
      lawf = .negated ∨ risk = .negated) ∧
    ((art154TechEvidenceProtectionModel.expected lawf risk nec).2.2 = .established ↔
      lawf = .established ∧ risk = .established ∧ nec = .established) ∧
    ((art154TechEvidenceProtectionModel.expected lawf risk nec).2.2 = .negated ↔
      lawf = .negated ∨ risk = .negated ∨ nec = .negated) := by
  simp [art154TechEvidenceProtectionModel, LegalModel.literal, and_est_iff, and_neg_iff,
    and_assoc, or_assoc]

/-! ## 第一百五十五条：通缉令签发与管辖层级规则 -/

/-- 第一百五十五条第一、二款：通缉令签发前提与本辖区直发/跨辖区报请上级发布分流。
返回（公安机关可发布通缉令，可在本辖区内直接发布，超出本辖区须报请有权决定的上级机关发布）。 -/
@[legal_model] def art155WantedNoticeModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 155) "1" "应当逮捕的犯罪嫌疑人如果在逃，公安机关可以发布通缉令，采取有效措施，追捕归案。")
    "仅对应当逮捕且在逃的犯罪嫌疑人方可由公安机关发布通缉令；本管辖地区以内可直接发布，超出自己管辖地区的必须报请有权决定的上级机关发布。"
    "后两项输出依是否超出本机关管辖地区互斥分流。"
    (fun oughtToBeArrested suspectAtLarge withinOwnJurisdiction =>
      let base := oughtToBeArrested.and suspectAtLarge
      (base, base.and withinOwnJurisdiction, base.and withinOwnJurisdiction.not))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 155) "2"
          "各级公安机关在自己管辖的地区以内，可以直接发布通缉令；超出自己管辖的地区，应当报请有权决定的上级机关发布。")
        "第二款：本辖区直发与跨辖区报请上级发布的权限划分。"])
    (externalFacts := ["犯罪嫌疑人是否应当逮捕、是否在逃、通缉范围是否在自己管辖地区以内。"])

/-- 第一百五十五条：通缉令前提、本辖区直发与跨辖区报请上级三输出全称充要条件。 -/
theorem art155_wanted_notice_iff (arr fled withinJur : FactStatus) :
    ((art155WantedNoticeModel.expected arr fled withinJur).1 = .established ↔
      arr = .established ∧ fled = .established) ∧
    ((art155WantedNoticeModel.expected arr fled withinJur).1 = .negated ↔
      arr = .negated ∨ fled = .negated) ∧
    ((art155WantedNoticeModel.expected arr fled withinJur).2.1 = .established ↔
      arr = .established ∧ fled = .established ∧ withinJur = .established) ∧
    ((art155WantedNoticeModel.expected arr fled withinJur).2.1 = .negated ↔
      arr = .negated ∨ fled = .negated ∨ withinJur = .negated) ∧
    ((art155WantedNoticeModel.expected arr fled withinJur).2.2 = .established ↔
      arr = .established ∧ fled = .established ∧ withinJur = .negated) ∧
    ((art155WantedNoticeModel.expected arr fled withinJur).2.2 = .negated ↔
      arr = .negated ∨ fled = .negated ∨ withinJur = .established) := by
  simp [art155WantedNoticeModel, LegalModel.literal, and_est_iff, and_neg_iff,
    not_est_iff, not_neg_iff, and_assoc, or_assoc]

/-! ## 边界与三态未决验证例 -/

example :
    art149PsychiatricAppraisalExclusionModel.expected true (some 60) (some 25) = some 35 ∧
    art149PsychiatricAppraisalExclusionModel.expected false (some 60) (some 25) = some 60 ∧
    art149PsychiatricAppraisalExclusionModel.expected true (some 20) (some 25) = none := by decide

example :
    (art153UndercoverAndControlledDeliveryModel.expected
      ⟨.established, .established, .established, .negated, .negated, .negated⟩).1 = .negated ∧
    art155WantedNoticeModel.expected .established .established .negated =
      (.established, .negated, .established) := by decide

end CnLaw.Semantics.Procedural.CriminalProcedurePart1.AppraisalTechInvestigationAndWanted
