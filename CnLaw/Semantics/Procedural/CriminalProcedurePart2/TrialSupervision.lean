import CnLaw.Semantics.Procedural.CriminalProcedurePart2.Common

/-!
# 《中华人民共和国刑事诉讼法》审判监督程序（第252–258条）

- 官方法源：《中华人民共和国刑事诉讼法》（2018年10月26日修正施行，`cn_09_001`）。
- 覆盖范围：第三编第五章审判监督程序全部 7 条（第252–258条）。
- 建模要点：
  1. 第252条申诉不停止执行与第257条法院再审可决定中止执行的明确区隔；
  2. 第253条五项应当重新审判法定事由完整枚举与全称充要刻画；
  3. 第254–256条院长提交审委会、上级法院提审/指令异地或原审再审、最高检/上级检抗诉、另行组成合议庭及一/二审程序与终审效力区分；
  4. 第258条再审审理期限精确公历三个月/延长至六个月及抗诉指令下级再审一个月决定期限（`CnLaw.TimePeriod`）。
-/

namespace CnLaw.Semantics.Procedural.CriminalProcedurePart2.TrialSupervision

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.TimePeriod CnLaw.LegalModel
open CnLaw.Semantics.Procedural.CriminalProcedurePart2.Common

/-! ## 第252–253条：生效裁判申诉不停止执行与五项应当再审事由 -/

/-- 第252条：当事人及其法定代理人、近亲属对生效判决裁定可向法院或检察院申诉，但不能停止执行。 -/
@[legal_model] def art252PetitionNoSuspension :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 252, "1"⟩, "当事人及其法定代理人、近亲属，对已经发生法律效力的判决、裁定，可以向人民法院或者人民检察院提出申诉，但是不能停止判决、裁定的执行。"⟩
    "适格主体针对已生效裁判享有申诉权；单纯提出申诉本身不产生停止原裁判执行的效力（决定再审后法院另依第257条第2款裁量中止）。"
    "第二输出为申诉能否自动停止执行（始终在有效申诉前提下被否定）。"
    (externalFacts := ["属于当事人、法定代理人或近亲属、针对已发生法律效力的判决或裁定。"])
    (fun qualifiedPetitioner effectiveDecision =>
      let ok := qualifiedPetitioner.and effectiveDecision
      (ok, ok.not))

/-- 第252条全称充要刻画。 -/
theorem art252_petition_no_suspension_iff (q e : FactStatus) :
    ((art252PetitionNoSuspension.expected q e).1 = .established ↔ q = .established ∧ e = .established) ∧
    ((art252PetitionNoSuspension.expected q e).1 = .negated ↔ q = .negated ∨ e = .negated) ∧
    ((art252PetitionNoSuspension.expected q e).2 = .established ↔ q = .negated ∨ e = .negated) ∧
    ((art252PetitionNoSuspension.expected q e).2 = .negated ↔ q = .established ∧ e = .established) := by
  simp [art252PetitionNoSuspension, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-- 第253条明列的人民法院应当重新审判的五项法定事由。 -/
@[legal_model, legal_non_action] inductive Art253RetrialGround where
  | newEvidenceProvesFactualError
  | evidenceUnreliableExcludedOrContradictory
  | erroneousApplicationOfLaw
  | proceduralViolationAffectingFairTrial
  | judicialCorruptionOrPerversionOfLaw
  deriving DecidableEq, Repr

/-- 第253条五项应当再审事由清单。 -/
@[legal_model] def art253RetrialGrounds : LegalModel (List Art253RetrialGround) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 253, "1"⟩, "当事人及其法定代理人、近亲属的申诉符合下列情形之一的，人民法院应当重新审判："⟩
    "申诉满足五项法定事由之一的，人民法院负有应当重新审判的法定义务。"
    "各项事由独立触发再审义务。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 253, "1.1"⟩, "（一）有新的证据证明原判决、裁定认定的事实确有错误，可能影响定罪量刑的；"⟩ "第一项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 253, "1.2"⟩, "（二）据以定罪量刑的证据不确实、不充分、依法应当予以排除，或者证明案件事实的主要证据之间存在矛盾的；"⟩ "第二项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 253, "1.3"⟩, "（三）原判决、裁定适用法律确有错误的；"⟩ "第三项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 253, "1.4"⟩, "（四）违反法律规定的诉讼程序，可能影响公正审判的；"⟩ "第四项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 253, "1.5"⟩, "（五）审判人员在审理该案件的时候，有贪污受贿，徇私舞弊，枉法裁判行为的。"⟩ "第五项。"])
    [.newEvidenceProvesFactualError, .evidenceUnreliableExcludedOrContradictory,
     .erroneousApplicationOfLaw, .proceduralViolationAffectingFairTrial,
     .judicialCorruptionOrPerversionOfLaw]

/-- 第253条五项再审事由词项映射。 -/
@[legal_model] def art253RetrialGroundTerms :
    LegalModel.EnumerationMapping art253RetrialGrounds :=
  art253RetrialGrounds.mapAtoms [
    ("有新的证据证明原判决、裁定认定的事实确有错误，可能影响定罪量刑的", .newEvidenceProvesFactualError),
    ("据以定罪量刑的证据不确实、不充分、依法应当予以排除，或者证明案件事实的主要证据之间存在矛盾的",
      .evidenceUnreliableExcludedOrContradictory),
    ("原判决、裁定适用法律确有错误的", .erroneousApplicationOfLaw),
    ("违反法律规定的诉讼程序，可能影响公正审判的", .proceduralViolationAffectingFairTrial),
    ("审判人员在审理该案件的时候，有贪污受贿，徇私舞弊，枉法裁判行为的", .judicialCorruptionOrPerversionOfLaw)
  ]

/-- 第253条：申诉具备五项法定事由之一时，人民法院应当重新审判。 -/
@[legal_model] def art253MandatoryRetrial :
    LegalModel (FactStatus → (Art253RetrialGround → FactStatus) → FactStatus) :=
  LegalModel.literal
    art253RetrialGrounds.reading.source
    "适格申诉且五项法定事由至少一项成立时，人民法院应当决定重新审判。"
    "全部五项否定时否定，有待证项且无成立项时保留未决。"
    (externalFacts := ["适格主体提出申诉、五项法定再审事由。"])
    (fun validPetition groundHolds =>
      validPetition.and (anyStatus (art253RetrialGrounds.expected.map groundHolds)))

/-- 第253条全称充要刻画。 -/
theorem art253_mandatory_retrial_iff (p : FactStatus) (g : Art253RetrialGround → FactStatus) :
    (art253MandatoryRetrial.expected p g = .established ↔
      p = .established ∧
      (g .newEvidenceProvesFactualError = .established ∨
       g .evidenceUnreliableExcludedOrContradictory = .established ∨
       g .erroneousApplicationOfLaw = .established ∨
       g .proceduralViolationAffectingFairTrial = .established ∨
       g .judicialCorruptionOrPerversionOfLaw = .established)) ∧
    (art253MandatoryRetrial.expected p g = .negated ↔
      p = .negated ∨
      (g .newEvidenceProvesFactualError = .negated ∧
       g .evidenceUnreliableExcludedOrContradictory = .negated ∧
       g .erroneousApplicationOfLaw = .negated ∧
       g .proceduralViolationAffectingFairTrial = .negated ∧
       g .judicialCorruptionOrPerversionOfLaw = .negated)) := by
  simp [art253MandatoryRetrial, art253RetrialGrounds, anyStatus,
    FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-! ## 第254–258条：依职权启动再审、异地指令、再审程序、强制措施与审限 -/

/-- 第254条审判监督启动路径输入。 -/
@[legal_model] structure Art254SupervisionInitiationFacts where
  effectiveDecision : FactStatus
  presidentFoundError : FactStatus
  superiorOrSpcFoundError : FactStatus
  superiorOrSppFoundError : FactStatus
  procuratorateProtested : FactStatus
  factsUnclearOrEvidenceInsufficient : FactStatus
  deriving DecidableEq, Repr

/-- 第254条五项输出：院长必须提交审委会、上级法院或最高院可提审或指令再审、最高检或上级检可向同级法院抗诉、受抗诉法院须组合议庭重审、抗诉案事实不清可指令下级再审。 -/
@[legal_auxiliary "第254条审判监督启动五输出结构"]
structure Art254SupervisionInitiationOutcome where
  presidentMustSubmitToCommittee : FactStatus
  superiorCourtMayBringUpOrInstruct : FactStatus
  superiorProcuratorateMayProtest : FactStatus
  protestCourtMustRetryWithPanel : FactStatus
  protestCourtMayInstructLower : FactStatus
  deriving DecidableEq, Repr

/-- 第254条第1–4款：院长提交审委会、最高院/上级法院提审或指令再审、最高检/上级检抗诉及受抗诉法院重审或指令下级再审。 -/
@[legal_model] def art254SupervisionInitiation :
    LegalModel (Art254SupervisionInitiationFacts → Art254SupervisionInitiationOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 254, "1"⟩, "各级人民法院院长对本院已经发生法律效力的判决和裁定，如果发现在认定事实上或者在适用法律上确有错误，必须提交审判委员会处理。"⟩
    "本院院长发现生效裁判确有错误必须提交审委会；最高院或上级法院发现确有错误可提审或指令下级再审；最高检或上级检发现确有错误可按审监程序向同级法院抗诉；受抗诉法院必须组成合议庭重审，原判事实不清或证据不足可指令下级法院再审。"
    "四款不同启动主体权限分别建模，杜绝越级或错位混同。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 254, "2"⟩, "最高人民法院对各级人民法院已经发生法律效力的判决和裁定，上级人民法院对下级人民法院已经发生法律效力的判决和裁定，如果发现确有错误，有权提审或者指令下级人民法院再审。"⟩ "第2款上级法院提审或指令再审。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 254, "3"⟩, "最高人民检察院对各级人民法院已经发生法律效力的判决和裁定，上级人民检察院对下级人民法院已经发生法律效力的判决和裁定，如果发现确有错误，有权按照审判监督程序向同级人民法院提出抗诉。"⟩ "第3款检察抗诉。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 254, "4"⟩, "人民检察院抗诉的案件，接受抗诉的人民法院应当组成合议庭重新审理，对于原判决事实不清楚或者证据不足的，可以指令下级人民法院再审。"⟩ "第4款受抗诉法院重审与指令下级再审。"])
    (externalFacts := ["生效裁判、本院院长发现确有错误、最高院或上级法院发现确有错误、最高检或上级检发现确有错误、检察院已提出审监抗诉、原判事实不清或证据不足。"])
    (fun f =>
      let protestActive := f.effectiveDecision.and f.procuratorateProtested
      ⟨f.effectiveDecision.and f.presidentFoundError,
       f.effectiveDecision.and f.superiorOrSpcFoundError,
       f.effectiveDecision.and f.superiorOrSppFoundError,
       protestActive,
       protestActive.and f.factsUnclearOrEvidenceInsufficient⟩)

/-- 第254条全称充要刻画。 -/
theorem art254_supervision_initiation_iff (f : Art254SupervisionInitiationFacts) :
    ((art254SupervisionInitiation.expected f).presidentMustSubmitToCommittee = .established ↔
      f.effectiveDecision = .established ∧ f.presidentFoundError = .established) ∧
    ((art254SupervisionInitiation.expected f).presidentMustSubmitToCommittee = .negated ↔
      f.effectiveDecision = .negated ∨ f.presidentFoundError = .negated) ∧
    ((art254SupervisionInitiation.expected f).superiorCourtMayBringUpOrInstruct = .established ↔
      f.effectiveDecision = .established ∧ f.superiorOrSpcFoundError = .established) ∧
    ((art254SupervisionInitiation.expected f).superiorCourtMayBringUpOrInstruct = .negated ↔
      f.effectiveDecision = .negated ∨ f.superiorOrSpcFoundError = .negated) ∧
    ((art254SupervisionInitiation.expected f).superiorProcuratorateMayProtest = .established ↔
      f.effectiveDecision = .established ∧ f.superiorOrSppFoundError = .established) ∧
    ((art254SupervisionInitiation.expected f).superiorProcuratorateMayProtest = .negated ↔
      f.effectiveDecision = .negated ∨ f.superiorOrSppFoundError = .negated) ∧
    ((art254SupervisionInitiation.expected f).protestCourtMustRetryWithPanel = .established ↔
      f.effectiveDecision = .established ∧ f.procuratorateProtested = .established) ∧
    ((art254SupervisionInitiation.expected f).protestCourtMustRetryWithPanel = .negated ↔
      f.effectiveDecision = .negated ∨ f.procuratorateProtested = .negated) ∧
    ((art254SupervisionInitiation.expected f).protestCourtMayInstructLower = .established ↔
      f.effectiveDecision = .established ∧ f.procuratorateProtested = .established ∧
      f.factsUnclearOrEvidenceInsufficient = .established) ∧
    ((art254SupervisionInitiation.expected f).protestCourtMayInstructLower = .negated ↔
      f.effectiveDecision = .negated ∨ f.procuratorateProtested = .negated ∨
      f.factsUnclearOrEvidenceInsufficient = .negated) := by
  simp [art254SupervisionInitiation, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    and_assoc, or_assoc]

/-- 第255条：上级法院指令下级法院再审，原则指令原审法院以外的下级法院审理，原审审理更适宜的可指令原审法院。 -/
@[legal_model] def art255InstructLowerCourtAllocation :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 255, "1"⟩, "上级人民法院指令下级人民法院再审的，应当指令原审人民法院以外的下级人民法院审理；由原审人民法院审理更为适宜的，也可以指令原审人民法院审理。"⟩
    "原则上指令原审以外下级法院异地再审；仅在由原审法院审理更为适宜时方可指令原审法院审理。"
    "两项输出分别刻画原则异地指令与例外原审指令。"
    (externalFacts := ["上级法院指令下级法院再审、由原审法院审理更为适宜。"])
    (fun instructingLower originalMoreAppropriate =>
      (instructingLower.and originalMoreAppropriate.not,
       instructingLower.and originalMoreAppropriate))

/-- 第255条全称充要刻画。 -/
theorem art255_instruct_lower_iff (i o : FactStatus) :
    ((art255InstructLowerCourtAllocation.expected i o).1 = .established ↔
      i = .established ∧ o = .negated) ∧
    ((art255InstructLowerCourtAllocation.expected i o).1 = .negated ↔
      i = .negated ∨ o = .established) ∧
    ((art255InstructLowerCourtAllocation.expected i o).2 = .established ↔
      i = .established ∧ o = .established) ∧
    ((art255InstructLowerCourtAllocation.expected i o).2 = .negated ↔
      i = .negated ∨ o = .negated) := by
  simp [art255InstructLowerCourtAllocation, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-- 第256条再审审理程序、合议庭重组与终审效力输入。 -/
@[legal_model] structure Art256RetrialProcedureFacts where
  retriedByOriginalCourt : FactStatus
  formedNewCollegialPanel : FactStatus
  originallyFirstInstance : FactStatus
  broughtUpBySuperiorCourt : FactStatus
  openCourtRetrial : FactStatus
  procuratorateAppeared : FactStatus
  deriving DecidableEq, Repr

/-- 第256条四项输出：原审法院再审另组合议庭合规、适用一审程序可上诉抗诉、适用二审程序为终审、开庭再审同级检察院出庭合规。 -/
@[legal_auxiliary "第256条再审程序与终审效力四输出结构"]
structure Art256RetrialProcedureOutcome where
  originalCourtNewPanelCompliant : FactStatus
  usesFirstInstanceAndAppealable : FactStatus
  usesSecondInstanceAndFinal : FactStatus
  openCourtProsecutorCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第256条第1、2款：原审再审另行组成合议庭；原一审且非上级提审依一审可上诉抗诉，原二审或上级提审依二审为终审；开庭再审同级检察院出庭。 -/
@[legal_model] def art256RetrialProcedure :
    LegalModel (Art256RetrialProcedureFacts → Art256RetrialProcedureOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 256, "1"⟩, "人民法院按照审判监督程序重新审判的案件，由原审人民法院审理的，应当另行组成合议庭进行。如果原来是第一审案件，应当依照第一审程序进行审判，所作的判决、裁定，可以上诉、抗诉；如果原来是第二审案件，或者是上级人民法院提审的案件，应当依照第二审程序进行审判，所作的判决、裁定，是终审的判决、裁定。"⟩
    "原审法院再审须另组合议庭；原属一审且未经上级法院提审的依一审程序并可上诉抗诉；原属二审或由上级法院提审的依二审程序且裁判为终审；开庭再审须由同级检察院派员出庭。"
    "准确锁定上级法院提审优先适用二审终审程序。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 256, "2"⟩, "人民法院开庭审理的再审案件，同级人民检察院应当派员出席法庭。"⟩ "第2款开庭再审检察院出庭。"])
    (externalFacts := ["由原审法院再审、另行组成合议庭、原为第一审案件、上级法院提审、开庭审理再审案件、同级检察院派员出庭。"])
    (fun f =>
      ⟨f.retriedByOriginalCourt.not.or f.formedNewCollegialPanel,
       f.originallyFirstInstance.and f.broughtUpBySuperiorCourt.not,
       f.originallyFirstInstance.not.or f.broughtUpBySuperiorCourt,
       f.openCourtRetrial.not.or f.procuratorateAppeared⟩)

/-- 第256条全称充要刻画。 -/
theorem art256_retrial_procedure_iff (f : Art256RetrialProcedureFacts) :
    ((art256RetrialProcedure.expected f).originalCourtNewPanelCompliant = .established ↔
      f.retriedByOriginalCourt = .negated ∨ f.formedNewCollegialPanel = .established) ∧
    ((art256RetrialProcedure.expected f).originalCourtNewPanelCompliant = .negated ↔
      f.retriedByOriginalCourt = .established ∧ f.formedNewCollegialPanel = .negated) ∧
    ((art256RetrialProcedure.expected f).usesFirstInstanceAndAppealable = .established ↔
      f.originallyFirstInstance = .established ∧ f.broughtUpBySuperiorCourt = .negated) ∧
    ((art256RetrialProcedure.expected f).usesFirstInstanceAndAppealable = .negated ↔
      f.originallyFirstInstance = .negated ∨ f.broughtUpBySuperiorCourt = .established) ∧
    ((art256RetrialProcedure.expected f).usesSecondInstanceAndFinal = .established ↔
      f.originallyFirstInstance = .negated ∨ f.broughtUpBySuperiorCourt = .established) ∧
    ((art256RetrialProcedure.expected f).usesSecondInstanceAndFinal = .negated ↔
      f.originallyFirstInstance = .established ∧ f.broughtUpBySuperiorCourt = .negated) ∧
    ((art256RetrialProcedure.expected f).openCourtProsecutorCompliant = .established ↔
      f.openCourtRetrial = .negated ∨ f.procuratorateAppeared = .established) ∧
    ((art256RetrialProcedure.expected f).openCourtProsecutorCompliant = .negated ↔
      f.openCourtRetrial = .established ∧ f.procuratorateAppeared = .negated) := by
  simp [art256RetrialProcedure, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-- 第257条再审强制措施权限与中止原判执行输入。 -/
@[legal_model] structure Art257RetrialCoerciveSuspensionFacts where
  courtInitiatedRetrial : FactStatus
  protestInitiatedRetrial : FactStatus
  needsCoerciveMeasure : FactStatus
  inTrialSupervisionRetrial : FactStatus
  deriving DecidableEq, Repr

/-- 第257条三项输出：法院依法决定强制措施、检察院依法决定强制措施、法院可决定中止原判决裁定执行。 -/
@[legal_auxiliary "第257条再审强制措施与中止执行三输出结构"]
structure Art257RetrialCoerciveSuspensionOutcome where
  courtDecidesCoerciveMeasure : FactStatus
  procuratorateDecidesCoerciveMeasure : FactStatus
  courtMaySuspendOriginalExecution : FactStatus
  deriving DecidableEq, Repr

/-- 第257条第1、2款：法院决定再审由法院决定强制措施、检察院抗诉再审由检察院决定强制措施，审监程序审判的案件法院可决定中止原裁判执行。 -/
@[legal_model] def art257RetrialCoerciveAndSuspension :
    LegalModel (Art257RetrialCoerciveSuspensionFacts → Art257RetrialCoerciveSuspensionOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 257, "1"⟩, "人民法院决定再审的案件，需要对被告人采取强制措施的，由人民法院依法决定；人民检察院提出抗诉的再审案件，需要对被告人采取强制措施的，由人民检察院依法决定。"⟩
    "依再审启动来源区隔强制措施决定权（法院决定再审归法院，检察院抗诉再审归检察院）；进入审监程序审理后法院可决定中止原裁判执行。"
    "与第252条单纯申诉不停止执行形成完整对照。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 257, "2"⟩, "人民法院按照审判监督程序审判的案件，可以决定中止原判决、裁定的执行。"⟩ "第2款决定中止原裁判执行。"])
    (externalFacts := ["法院决定再审、检察院抗诉再审、需采取强制措施、处于审监程序审判中。"])
    (fun f =>
      ⟨f.courtInitiatedRetrial.and f.needsCoerciveMeasure,
       f.protestInitiatedRetrial.and f.needsCoerciveMeasure,
       f.inTrialSupervisionRetrial⟩)

/-- 第257条全称充要刻画。 -/
theorem art257_retrial_coercive_suspension_iff (f : Art257RetrialCoerciveSuspensionFacts) :
    ((art257RetrialCoerciveAndSuspension.expected f).courtDecidesCoerciveMeasure = .established ↔
      f.courtInitiatedRetrial = .established ∧ f.needsCoerciveMeasure = .established) ∧
    ((art257RetrialCoerciveAndSuspension.expected f).courtDecidesCoerciveMeasure = .negated ↔
      f.courtInitiatedRetrial = .negated ∨ f.needsCoerciveMeasure = .negated) ∧
    ((art257RetrialCoerciveAndSuspension.expected f).procuratorateDecidesCoerciveMeasure = .established ↔
      f.protestInitiatedRetrial = .established ∧ f.needsCoerciveMeasure = .established) ∧
    ((art257RetrialCoerciveAndSuspension.expected f).procuratorateDecidesCoerciveMeasure = .negated ↔
      f.protestInitiatedRetrial = .negated ∨ f.needsCoerciveMeasure = .negated) ∧
    ((art257RetrialCoerciveAndSuspension.expected f).courtMaySuspendOriginalExecution = .established ↔
      f.inTrialSupervisionRetrial = .established) ∧
    ((art257RetrialCoerciveAndSuspension.expected f).courtMaySuspendOriginalExecution = .negated ↔
      f.inTrialSupervisionRetrial = .negated) := by
  simp [art257RetrialCoerciveAndSuspension, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第258条再审审理期限与抗诉指令下级期限输入（复用 `TimePeriod` 精确三个月、六个月、一个月）。 -/
@[legal_model] structure Art258RetrialDeadlineFacts where
  decisionDate : Ymd
  conclusionDate : Ymd
  needsExtension : FactStatus
  protestReceiptDate : Ymd
  instructLowerDecisionDate : Ymd
  needsInstructLower : FactStatus
  startRule : StartRule := .excludeStartDay
  policy : HolidayPolicy := .noRollover
  schedule : DaySchedule := calendarOnlySchedule

/-- 第258条三项输出：三个月基本审限合限、延长不超过六个月合限、抗诉指令下级再审一个月内作出决定合限。 -/
@[legal_auxiliary "第258条再审期限三输出结构"]
structure Art258RetrialDeadlineOutcome where
  withinRegularThreeMonths : FactStatus
  withinExtendedSixMonths : FactStatus
  instructLowerWithinOneMonth : FactStatus
  deriving DecidableEq, Repr

/-- 第258条第1、2款：提审/再审决定日起三个月内审结，需要延长不得超过六个月；接受抗诉需指令下级再审的在一个月内作出决定。 -/
@[legal_model] def art258RetrialDeadlines :
    LegalModel (Art258RetrialDeadlineFacts → Art258RetrialDeadlineOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 258, "1"⟩, "人民法院按照审判监督程序重新审判的案件，应当在作出提审、再审决定之日起三个月以内审结，需要延长期限的，不得超过六个月。"⟩
    "再审基本期限为精确公历3个月，延长后总期限不超过精确公历6个月；受抗诉法院需指令下级法院再审的须自接受抗诉日起精确公历1个月内作出决定。"
    "全部采用精确公历月运算，杜绝90/180/30日近似。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 258, "2"⟩, "接受抗诉的人民法院按照审判监督程序审判抗诉的案件，审理期限适用前款规定；对需要指令下级人民法院再审的，应当自接受抗诉之日起一个月以内作出决定，下级人民法院审理案件的期限适用前款规定。"⟩
        "第258条第2款抗诉再审及一个月指令决定期限。"])
    (externalFacts := ["提审或再审决定日、审结日、需要延长、接受抗诉日、指令下级决定日、需指令下级再审。"])
    (fun f =>
      ⟨withinCalendarPeriod f.decisionDate f.conclusionDate (.months 3) f.startRule f.policy f.schedule,
       f.needsExtension.and
         (withinCalendarPeriod f.decisionDate f.conclusionDate (.months 6) f.startRule f.policy f.schedule),
       f.needsInstructLower.and
         (withinCalendarPeriod f.protestReceiptDate f.instructLowerDecisionDate (.months 1) f.startRule f.policy f.schedule)⟩)

/-- 第258条全称充要刻画。 -/
theorem art258_retrial_deadlines_iff (f : Art258RetrialDeadlineFacts) :
    ((art258RetrialDeadlines.expected f).withinRegularThreeMonths = .established ↔
      ∃ endDay,
        exactPeriodEnd f.decisionDate (.months 3) f.startRule f.policy f.schedule = .determined endDay ∧
        f.decisionDate.valid = true ∧ f.conclusionDate.valid = true ∧ endDay.valid = true ∧
        f.decisionDate.toOrdinal ≤ f.conclusionDate.toOrdinal ∧ f.conclusionDate.toOrdinal ≤ endDay.toOrdinal) ∧
    ((art258RetrialDeadlines.expected f).withinRegularThreeMonths = .negated ↔
      ∃ endDay,
        exactPeriodEnd f.decisionDate (.months 3) f.startRule f.policy f.schedule = .determined endDay ∧
        f.decisionDate.valid = true ∧ f.conclusionDate.valid = true ∧ endDay.valid = true ∧
        f.decisionDate.toOrdinal ≤ f.conclusionDate.toOrdinal ∧ endDay.toOrdinal < f.conclusionDate.toOrdinal) ∧
    ((art258RetrialDeadlines.expected f).withinExtendedSixMonths = .established ↔
      f.needsExtension = .established ∧
      ∃ endDay,
        exactPeriodEnd f.decisionDate (.months 6) f.startRule f.policy f.schedule = .determined endDay ∧
        f.decisionDate.valid = true ∧ f.conclusionDate.valid = true ∧ endDay.valid = true ∧
        f.decisionDate.toOrdinal ≤ f.conclusionDate.toOrdinal ∧ f.conclusionDate.toOrdinal ≤ endDay.toOrdinal) ∧
    ((art258RetrialDeadlines.expected f).withinExtendedSixMonths = .negated ↔
      f.needsExtension = .negated ∨
      ∃ endDay,
        exactPeriodEnd f.decisionDate (.months 6) f.startRule f.policy f.schedule = .determined endDay ∧
        f.decisionDate.valid = true ∧ f.conclusionDate.valid = true ∧ endDay.valid = true ∧
        f.decisionDate.toOrdinal ≤ f.conclusionDate.toOrdinal ∧ endDay.toOrdinal < f.conclusionDate.toOrdinal) ∧
    ((art258RetrialDeadlines.expected f).instructLowerWithinOneMonth = .established ↔
      f.needsInstructLower = .established ∧
      ∃ endDay,
        exactPeriodEnd f.protestReceiptDate (.months 1) f.startRule f.policy f.schedule = .determined endDay ∧
        f.protestReceiptDate.valid = true ∧ f.instructLowerDecisionDate.valid = true ∧ endDay.valid = true ∧
        f.protestReceiptDate.toOrdinal ≤ f.instructLowerDecisionDate.toOrdinal ∧
        f.instructLowerDecisionDate.toOrdinal ≤ endDay.toOrdinal) ∧
    ((art258RetrialDeadlines.expected f).instructLowerWithinOneMonth = .negated ↔
      f.needsInstructLower = .negated ∨
      ∃ endDay,
        exactPeriodEnd f.protestReceiptDate (.months 1) f.startRule f.policy f.schedule = .determined endDay ∧
        f.protestReceiptDate.valid = true ∧ f.instructLowerDecisionDate.valid = true ∧ endDay.valid = true ∧
        f.protestReceiptDate.toOrdinal ≤ f.instructLowerDecisionDate.toOrdinal ∧
        endDay.toOrdinal < f.instructLowerDecisionDate.toOrdinal) := by
  simp [art258RetrialDeadlines, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    withinCalendarPeriod_eq_established_iff, withinCalendarPeriod_eq_negated_iff]

/-- 第258条闰年精确公历边界校验：2023-11-30 起三个月精确届满 2024-02-29（03-01 否定），六个月精确届满 2024-05-30（05-31 否定）。 -/
theorem art258_retrial_leap_calendar :
    (art258RetrialDeadlines.expected
      { decisionDate := ⟨2023, 11, 30⟩, conclusionDate := ⟨2024, 2, 29⟩,
        needsExtension := .established, protestReceiptDate := ⟨2024, 1, 31⟩,
        instructLowerDecisionDate := ⟨2024, 2, 29⟩, needsInstructLower := .established }).withinRegularThreeMonths = .established ∧
    (art258RetrialDeadlines.expected
      { decisionDate := ⟨2023, 11, 30⟩, conclusionDate := ⟨2024, 3, 1⟩,
        needsExtension := .established, protestReceiptDate := ⟨2024, 1, 31⟩,
        instructLowerDecisionDate := ⟨2024, 2, 29⟩, needsInstructLower := .established }).withinRegularThreeMonths = .negated ∧
    (art258RetrialDeadlines.expected
      { decisionDate := ⟨2023, 11, 30⟩, conclusionDate := ⟨2024, 5, 30⟩,
        needsExtension := .established, protestReceiptDate := ⟨2024, 1, 31⟩,
        instructLowerDecisionDate := ⟨2024, 2, 29⟩, needsInstructLower := .established }).withinExtendedSixMonths = .established ∧
    (art258RetrialDeadlines.expected
      { decisionDate := ⟨2023, 11, 30⟩, conclusionDate := ⟨2024, 5, 31⟩,
        needsExtension := .established, protestReceiptDate := ⟨2024, 1, 31⟩,
        instructLowerDecisionDate := ⟨2024, 2, 29⟩, needsInstructLower := .established }).withinExtendedSixMonths = .negated := by
  decide

end CnLaw.Semantics.Procedural.CriminalProcedurePart2.TrialSupervision
