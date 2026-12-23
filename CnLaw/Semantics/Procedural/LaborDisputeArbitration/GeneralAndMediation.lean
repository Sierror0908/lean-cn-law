import CnLaw.Kernel.Organization
import CnLaw.Semantics.Procedural.LaborDisputeArbitration.Editions

/-!
# 《中华人民共和国劳动争议调解仲裁法》总则与调解程序（第1至4、7至13条）

- 官方法源：《中华人民共和国劳动争议调解仲裁法》（2007年12月29日通过，2008年5月1日施行，
  `cn_09_007`，固定语料 `corpus/labor_arbitration_law.md`）。
- 覆盖范围：第一章总则第1、2、3、4、7、8、9条，以及第二章调解第10、11、12、13条。
  第5、6、14、15、16条已由同法律专题 `CnLaw.Semantics.Procedural.LaborArbitration.MediationAccess` 建模覆盖，
  本文件不重复登记。
- 通用口径：所有待证事实均采用三值 `FactStatus`（`.established` / `.negated` / `.undetermined`），
  绝不将未查明事实塌缩为否定；数值门槛（第7条“十人以上”、第11条“成年公民”）缺证输入采用 `Option Nat`
  失败关闭为 `.undetermined`。
-/

namespace CnLaw.Semantics.Procedural.LaborDisputeArbitration.GeneralAndMediation

open CnLaw CnLaw.Organization CnLaw.LawSource
open CnLaw.Semantics.Procedural.LaborDisputeArbitration.Editions

/-! ## 第1条：立法目的 -/

/-- 第1条规定的劳动争议处理制度立法目的要件。 -/
@[legal_model] structure Art1PurposeFacts where
  fairResolution : FactStatus
  timelyResolution : FactStatus
  protectLawfulRights : FactStatus
  promoteHarmoniousStability : FactStatus
  deriving DecidableEq, Repr

/-- 第1条：公正及时解决劳动争议、保护当事人合法权益、促进劳动关系和谐稳定。 -/
@[legal_model] def art1LegislativePurpose : LegalModel (Art1PurposeFacts → FactStatus) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 1) "1"
      "为了公正及时解决劳动争议，保护当事人合法权益，促进劳动关系和谐稳定，制定本法。")
    "第1条确立公正及时解决争议、保护合法权益与促进劳动关系和谐稳定四项立法目标，须同时具备。"
    "仅刻画总则目的要素的规范核对框架，不单独创设具体程序请求权。"
    (externalFacts := ["拟评估制度安排或处理结果是否满足公正、及时、保护权益及和谐稳定四项目标。"])
    (fun f => FactStatus.all
      [f.fairResolution, f.timelyResolution, f.protectLawfulRights, f.promoteHarmoniousStability])

/-- 第1条全称三态刻画：成立当且仅当四项目标要素全成立；否定当且仅当任一项否定（从而其余情形必保持未决）。 -/
theorem art1_purpose_iff (f : Art1PurposeFacts) :
    (art1LegislativePurpose.expected f = .established ↔
      f.fairResolution = .established ∧
      f.timelyResolution = .established ∧
      f.protectLawfulRights = .established ∧
      f.promoteHarmoniousStability = .established) ∧
    (art1LegislativePurpose.expected f = .negated ↔
      f.fairResolution = .negated ∨
      f.timelyResolution = .negated ∨
      f.protectLawfulRights = .negated ∨
      f.promoteHarmoniousStability = .negated) := by
  constructor
  · simp only [art1LegislativePurpose, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art1LegislativePurpose, LegalModel.literal, FactStatus.all, factAnd_eq_negated_iff,
      reduceCtorEq, or_false]

/-- 任一目的要素未决而其余成立时，第1条评估保持未决而不塌缩为否定。 -/
theorem art1_purpose_preserves_undetermined :
    art1LegislativePurpose.expected ⟨.established, .undetermined, .established, .established⟩ =
      .undetermined ∧
    art1LegislativePurpose.expected ⟨.established, .negated, .established, .established⟩ =
      .negated := by
  decide

/-! ## 第2条：本法适用范围 -/

/-- 第2条明列的六类劳动争议事项（第6项为法律、法规规定的其他劳动争议开放兜底）。 -/
@[legal_model, legal_non_action] inductive DisputeCategory where
  | confirmLaborRelationship
  | laborContractLifecycle
  | expulsionDismissalResignation
  | workTimeRestInsuranceWelfareTrainingProtection
  | remunerationMedicalCompensationDamages
  | otherStatutoryDispute
  deriving DecidableEq, Repr

/-- 第2条适用范围的六项劳动争议清单。 -/
@[legal_model] def art2DisputeCategories : LegalModel (List DisputeCategory) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 2) "1"
      "中华人民共和国境内的用人单位与劳动者发生的下列劳动争议，适用本法：")
    "第2条以五项明列劳动争议及一项法律、法规规定的其他劳动争议界定本法受案范围。"
    "第6项兜底须另有法律或行政法规/地方性法规明确依据，不得自动扩张适用。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 2) "1.1" "（一）因确认劳动关系发生的争议；") "第2条第1项",
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 2) "1.2" "（二）因订立、履行、变更、解除和终止劳动合同发生的争议；") "第2条第2项",
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 2) "1.3" "（三）因除名、辞退和辞职、离职发生的争议；") "第2条第3项",
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 2) "1.4" "（四）因工作时间、休息休假、社会保险、福利、培训以及劳动保护发生的争议；") "第2条第4项",
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 2) "1.5" "（五）因劳动报酬、工伤医疗费、经济补偿或者赔偿金等发生的争议；") "第2条第5项",
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 2) "1.6" "（六）法律、法规规定的其他劳动争议。") "第2条第6项"
    ])
    [.confirmLaborRelationship, .laborContractLifecycle, .expulsionDismissalResignation,
     .workTimeRestInsuranceWelfareTrainingProtection, .remunerationMedicalCompensationDamages,
     .otherStatutoryDispute]

/-- 第2条六类劳动争议的原文词项映射。 -/
@[legal_model] def art2DisputeCategoryTerms : LegalModel.EnumerationMapping art2DisputeCategories :=
  art2DisputeCategories.mapAtoms [
    ("因确认劳动关系发生的争议", .confirmLaborRelationship),
    ("因订立、履行、变更、解除和终止劳动合同发生的争议", .laborContractLifecycle),
    ("因除名、辞退和辞职、离职发生的争议", .expulsionDismissalResignation),
    ("因工作时间、休息休假、社会保险、福利、培训以及劳动保护发生的争议", .workTimeRestInsuranceWelfareTrainingProtection),
    ("因劳动报酬、工伤医疗费、经济补偿或者赔偿金等发生的争议", .remunerationMedicalCompensationDamages),
    ("法律、法规规定的其他劳动争议", .otherStatutoryDispute)
  ]

/-- 第2条适用性判定的外部事实输入。 -/
@[legal_model] structure Art2ScopeFacts where
  withinPrcTerritory : FactStatus
  betweenEmployerAndWorker : FactStatus
  category : DisputeCategory
  categoryFactEstablished : FactStatus
  otherLawOrRegProvides : FactStatus
  deriving DecidableEq, Repr

/-- 第2条：同时满足境内、用人单位与劳动者主体以及法定争议类型（第6项另须法律、法规明确规定）方适用本法。 -/
@[legal_model] def art2ScopeApplicability : LegalModel (Art2ScopeFacts → FactStatus) :=
  LegalModel.literal
    art2DisputeCategories.reading.source
    "本法仅适用于中华人民共和国境内用人单位与劳动者之间落入第2条六项范围的劳动争议；第6项兜底须另具法律、法规明文规定。"
    "事业单位聘用制工作人员适用规则另见第52条；不替代实体法上劳动关系成立的认定。"
    (methods := [.literal, .systematic])
    (supporting := art2DisputeCategories.reading.supporting)
    (externalFacts := [
      "争议发生地或用人单位用工关系是否处于中华人民共和国境内。",
      "双方主体是否构成用人单位与劳动者关系。",
      "争议事项是否符合所选分类，以及落入第6项时是否确有法律、法规规定。"
    ])
    (fun f =>
      let subjectAndTerritory := f.withinPrcTerritory.and f.betweenEmployerAndWorker
      match f.category with
      | .otherStatutoryDispute =>
        FactStatus.all [subjectAndTerritory, f.categoryFactEstablished, f.otherLawOrRegProvides]
      | _ =>
        FactStatus.all [subjectAndTerritory, f.categoryFactEstablished])

/-- 第2条前五类全称三态刻画：适用成立当且仅当境内、主体与争议事实均成立；否定当且仅当三者任一否定。 -/
theorem art2_enumerated_categories_iff (f : Art2ScopeFacts)
    (hcat : f.category ≠ .otherStatutoryDispute) :
    (art2ScopeApplicability.expected f = .established ↔
      f.withinPrcTerritory = .established ∧
      f.betweenEmployerAndWorker = .established ∧
      f.categoryFactEstablished = .established) ∧
    (art2ScopeApplicability.expected f = .negated ↔
      f.withinPrcTerritory = .negated ∨
      f.betweenEmployerAndWorker = .negated ∨
      f.categoryFactEstablished = .negated) := by
  cases hc : f.category with
  | otherStatutoryDispute => exact absurd hc hcat
  | confirmLaborRelationship | laborContractLifecycle | expulsionDismissalResignation
  | workTimeRestInsuranceWelfareTrainingProtection | remunerationMedicalCompensationDamages =>
    constructor
    · simp only [art2ScopeApplicability, LegalModel.literal, hc,
        FactStatus.all_eq_established_iff, FactStatus.and_eq_established_iff,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, and_assoc]
    · simp only [art2ScopeApplicability, LegalModel.literal, hc,
        FactStatus.all, factAnd_eq_negated_iff, reduceCtorEq, or_false, or_assoc]

/-- 第2条第6项兜底全称三态刻画：适用成立当且仅当境内、主体、争议事实与法律/法规依据四者全成立；否定当且仅当任一否定。 -/
theorem art2_other_statutory_requires_norm_basis (f : Art2ScopeFacts)
    (hcat : f.category = .otherStatutoryDispute) :
    (art2ScopeApplicability.expected f = .established ↔
      f.withinPrcTerritory = .established ∧
      f.betweenEmployerAndWorker = .established ∧
      f.categoryFactEstablished = .established ∧
      f.otherLawOrRegProvides = .established) ∧
    (art2ScopeApplicability.expected f = .negated ↔
      f.withinPrcTerritory = .negated ∨
      f.betweenEmployerAndWorker = .negated ∨
      f.categoryFactEstablished = .negated ∨
      f.otherLawOrRegProvides = .negated) := by
  constructor
  · simp only [art2ScopeApplicability, LegalModel.literal, hcat,
      FactStatus.all_eq_established_iff, FactStatus.and_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, and_assoc]
  · simp only [art2ScopeApplicability, LegalModel.literal, hcat,
      FactStatus.all, factAnd_eq_negated_iff, reduceCtorEq, or_false, or_assoc]

/-- 第2条：缺少法律、法规依据时，第6项兜底不得自动适用；境外争议亦不适用本法。 -/
theorem art2_catchall_and_territory_boundaries :
    art2ScopeApplicability.expected
      ⟨.established, .established, .otherStatutoryDispute, .established, .negated⟩ = .negated ∧
    art2ScopeApplicability.expected
      ⟨.established, .established, .otherStatutoryDispute, .established, .undetermined⟩ = .undetermined ∧
    art2ScopeApplicability.expected
      ⟨.negated, .established, .remunerationMedicalCompensationDamages, .established, .negated⟩ = .negated ∧
    art2ScopeApplicability.expected
      ⟨.established, .established, .remunerationMedicalCompensationDamages, .established, .negated⟩ = .established := by
  decide

/-! ## 第3条：解决劳动争议的基本原则 -/

/-- 第3条规定的解决劳动争议六项基本原则要件。 -/
@[legal_model] structure Art3PrincipleFacts where
  basedOnFacts : FactStatus
  lawful : FactStatus
  fair : FactStatus
  timely : FactStatus
  emphasisOnMediation : FactStatus
  protectLawfulRights : FactStatus
  deriving DecidableEq, Repr

/-- 第3条：根据事实，遵循合法、公正、及时、着重调解的原则，依法保护当事人合法权益。 -/
@[legal_model] def art3ResolutionPrinciples : LegalModel (Art3PrincipleFacts → FactStatus) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 3) "1"
      "解决劳动争议，应当根据事实，遵循合法、公正、及时、着重调解的原则，依法保护当事人的合法权益。")
    "劳动争议解决过程须同时满足以事实为根据、合法、公正、及时、着重调解与依法保护权益六项要求。"
    "刻画一般原则合规性核对；不替代具体撤裁或程序违法撤销事由（见第49条）。"
    (externalFacts := ["案件处理是否以事实为根据并遵循合法、公正、及时、着重调解与保护权益原则。"])
    (fun f => FactStatus.all
      [f.basedOnFacts, f.lawful, f.fair, f.timely, f.emphasisOnMediation, f.protectLawfulRights])

/-- 第3条全称三态刻画：原则合规成立当且仅当六项基本原则要件全成立；否定当且仅当任一项否定。 -/
theorem art3_principles_iff (f : Art3PrincipleFacts) :
    (art3ResolutionPrinciples.expected f = .established ↔
      f.basedOnFacts = .established ∧ f.lawful = .established ∧ f.fair = .established ∧
      f.timely = .established ∧ f.emphasisOnMediation = .established ∧
      f.protectLawfulRights = .established) ∧
    (art3ResolutionPrinciples.expected f = .negated ↔
      f.basedOnFacts = .negated ∨ f.lawful = .negated ∨ f.fair = .negated ∨
      f.timely = .negated ∨ f.emphasisOnMediation = .negated ∨
      f.protectLawfulRights = .negated) := by
  constructor
  · simp only [art3ResolutionPrinciples, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art3ResolutionPrinciples, LegalModel.literal, FactStatus.all, factAnd_eq_negated_iff,
      reduceCtorEq, or_false]

/-! ## 第4条：自行协商与工会/第三方共同协商 -/

/-- 第4条明列的劳动者与用人单位协商参与方式。 -/
@[legal_model, legal_non_action] inductive NegotiationMode where
  | directWithEmployer
  | jointWithTradeUnion
  | jointWithThirdParty
  deriving DecidableEq, Repr

/-- 第4条协商参与方式清单。 -/
@[legal_model] def art4NegotiationModes : LegalModel (List NegotiationMode) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 4) "1"
      "发生劳动争议，劳动者可以与用人单位协商，也可以请工会或者第三方共同与用人单位协商，达成和解协议。")
    "发生劳动争议后，劳动者既可直接与用人单位协商，也可邀请工会或第三方共同参与协商。"
    "仅刻画协商参与方式范围，不认定和解协议内容本身的实体效力。"
    [.directWithEmployer, .jointWithTradeUnion, .jointWithThirdParty]

/-- 第4条协商参与方式的原文词项映射。 -/
@[legal_model] def art4NegotiationModeTerms : LegalModel.EnumerationMapping art4NegotiationModes :=
  art4NegotiationModes.mapAtoms [
    ("与用人单位协商", .directWithEmployer),
    ("请工会", .jointWithTradeUnion),
    ("第三方", .jointWithThirdParty)
  ]

/-- 第4条协商程序要件输入。 -/
@[legal_model] structure Art4NegotiationFacts where
  laborDisputeOccurred : FactStatus
  mode : NegotiationMode
  workerWilling : FactStatus
  employerWilling : FactStatus
  invitedAssistantParticipated : FactStatus
  deriving DecidableEq, Repr

/-- 第4条：协商以发生劳动争议及双方自愿为前提；请工会或第三方共同协商的，另核查受邀方参与事实。 -/
@[legal_model] def art4NegotiationPermitted : LegalModel (Art4NegotiationFacts → FactStatus) :=
  LegalModel.literal
    art4NegotiationModes.reading.source
    "劳动争议协商属于任意性前置途径；直接协商无需工会或第三方介入，共同协商须核查受邀方参与事实。"
    "和解协议达成后一方不履行的救济路径另见第5条（已覆盖）。"
    (externalFacts := ["是否已发生劳动争议、双方是否自愿协商，以及选择共同协商时受邀工会或第三方是否实际参与。"])
    (fun f =>
      let core := FactStatus.all [f.laborDisputeOccurred, f.workerWilling, f.employerWilling]
      match f.mode with
      | .directWithEmployer => core
      | .jointWithTradeUnion | .jointWithThirdParty => core.and f.invitedAssistantParticipated)

/-- 第4条全称三态刻画：精确刻画直接协商与共同协商在成立与否定两态的充要条件（未决项绝不塌缩为否定）。 -/
theorem art4_negotiation_iff (f : Art4NegotiationFacts) :
    (art4NegotiationPermitted.expected f = .established ↔
      f.laborDisputeOccurred = .established ∧
      f.workerWilling = .established ∧
      f.employerWilling = .established ∧
      (f.mode = .directWithEmployer ∨ f.invitedAssistantParticipated = .established)) ∧
    (art4NegotiationPermitted.expected f = .negated ↔
      f.laborDisputeOccurred = .negated ∨
      f.workerWilling = .negated ∨
      f.employerWilling = .negated ∨
      (f.mode ≠ .directWithEmployer ∧ f.invitedAssistantParticipated = .negated)) := by
  constructor
  · cases hm : f.mode <;>
      simp only [art4NegotiationPermitted, LegalModel.literal, hm,
        FactStatus.all_eq_established_iff, FactStatus.and_eq_established_iff,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        and_assoc, true_or, and_true, reduceCtorEq, false_or]
  · cases hm : f.mode <;>
      simp only [art4NegotiationPermitted, LegalModel.literal, hm,
        FactStatus.all, factAnd_eq_negated_iff, reduceCtorEq, or_false,
        or_assoc, ne_eq, not_true_eq_false, false_and, not_false_eq_true, true_and]

/-- 第4条：直接协商不以工会或第三方参与为前提；共同协商须核查受邀方参与且未决保持未决。 -/
theorem art4_direct_vs_joint_negotiation :
    art4NegotiationPermitted.expected
      ⟨.established, .directWithEmployer, .established, .established, .negated⟩ = .established ∧
    art4NegotiationPermitted.expected
      ⟨.established, .jointWithTradeUnion, .established, .established, .negated⟩ = .negated ∧
    art4NegotiationPermitted.expected
      ⟨.established, .jointWithThirdParty, .established, .established, .undetermined⟩ = .undetermined := by
  decide

/-! ## 第7条：十人以上共同请求劳动争议推举代表 -/

/-- 第7条明列的劳动者代表可参与的三类争议处理活动。 -/
@[legal_model, legal_non_action] inductive CollectiveActivityStage where
  | mediation
  | arbitration
  | litigation
  deriving DecidableEq, Repr

/-- 第7条劳动者代表可参与的活动阶段清单。 -/
@[legal_model] def art7ActivityStages : LegalModel (List CollectiveActivityStage) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 7) "1"
      "发生劳动争议的劳动者一方在十人以上，并有共同请求的，可以推举代表参加调解、仲裁或者诉讼活动。")
    "推举产生的劳动者代表可参加调解、仲裁或者诉讼三类争议解决活动。"
    "不涵盖具体代表人数上限及推举程序细则（详见配套办案规则）。"
    [.mediation, .arbitration, .litigation]

/-- 第7条活动阶段的原文词项映射。 -/
@[legal_model] def art7ActivityStageTerms : LegalModel.EnumerationMapping art7ActivityStages :=
  art7ActivityStages.mapAtoms [
    ("调解", .mediation),
    ("仲裁", .arbitration),
    ("诉讼", .litigation)
  ]

/-- 第7条群体劳动争议推举代表的事实输入。 -/
@[legal_model] structure Art7CollectiveFacts where
  laborDisputeOccurred : FactStatus
  workerCount : Option Nat
  hasCommonClaim : FactStatus
  stage : CollectiveActivityStage
  deriving DecidableEq, Repr

/-- 第7条：劳动者一方在十人以上（含十人）并有共同请求的，可推举代表参加调解、仲裁或诉讼。 -/
@[legal_model] def art7RepresentativeEligibility : LegalModel (Art7CollectiveFacts → FactStatus) :=
  LegalModel.literal
    art7ActivityStages.reading.source
    "劳动者一方达十人及以上且具备共同请求时，方具备第7条推举代表参加调解、仲裁或诉讼的资格。"
    "“十人以上”按我国立法惯例含本数十人；人数未查明时返回未决，不推定不满足。"
    (assumptions := ["“十人以上”按《民法典》第1259条等通例解释为包含本数十人（workerCount ≥ 10）。"])
    (externalFacts := ["是否已发生劳动争议、争议劳动者实际人数以及是否具有共同请求。"])
    (fun f =>
      let countOk : FactStatus := match f.workerCount with
        | some n => FactStatus.ofBool (decide (10 ≤ n))
        | none => .undetermined
      let stageAllowed : FactStatus := match f.stage with
        | .mediation | .arbitration | .litigation => .established
      FactStatus.all [f.laborDisputeOccurred, countOk, f.hasCommonClaim, stageAllowed])

/-- 第7条全称三态刻画：推举代表资格成立当且仅当发生争议、人数≥10且具共同请求；否定当且仅当任一否定或人数<10（人数未知保留未决）。 -/
theorem art7_representative_iff (f : Art7CollectiveFacts) :
    (art7RepresentativeEligibility.expected f = .established ↔
      f.laborDisputeOccurred = .established ∧
      (∃ n, f.workerCount = some n ∧ 10 ≤ n) ∧
      f.hasCommonClaim = .established) ∧
    (art7RepresentativeEligibility.expected f = .negated ↔
      f.laborDisputeOccurred = .negated ∨
      (∃ n, f.workerCount = some n ∧ n < 10) ∨
      f.hasCommonClaim = .negated) := by
  cases f with
  | mk disp cnt claim stage =>
    constructor
    · cases stage <;> cases cnt with
      | none =>
        simp only [art7RepresentativeEligibility, LegalModel.literal,
          FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, reduceCtorEq, false_and, exists_false, and_false]
      | some n =>
        by_cases h : 10 ≤ n <;>
          simp [art7RepresentativeEligibility, LegalModel.literal, h, FactStatus.ofBool,
            FactStatus.all_eq_established_iff]
    · cases stage <;> cases cnt with
      | none =>
        simp [art7RepresentativeEligibility, LegalModel.literal, FactStatus.all, factAnd_eq_negated_iff]
      | some n =>
        by_cases h : 10 ≤ n
        · have hlt : ¬ n < 10 := by omega
          simp [art7RepresentativeEligibility, LegalModel.literal, h, hlt, FactStatus.ofBool,
            FactStatus.all, factAnd_eq_negated_iff]
        · have hlt : n < 10 := by omega
          simp [art7RepresentativeEligibility, LegalModel.literal, h, hlt, FactStatus.ofBool,
            FactStatus.all, factAnd_eq_negated_iff]

/-- 第7条人数临界值与缺证保持未决：9人否定、10人成立、人数未知未决，且缺少共同请求即便达到10人仍否定。 -/
theorem art7_headcount_boundary (st : CollectiveActivityStage) :
    art7RepresentativeEligibility.expected ⟨.established, some 9, .established, st⟩ = .negated ∧
    art7RepresentativeEligibility.expected ⟨.established, some 10, .established, st⟩ = .established ∧
    art7RepresentativeEligibility.expected ⟨.established, none, .established, st⟩ = .undetermined ∧
    art7RepresentativeEligibility.expected ⟨.established, some 15, .negated, st⟩ = .negated := by
  cases st <;> decide

/-! ## 第8条：协调劳动关系三方机制 -/

/-- 第8条三方机制组成方类别。 -/
@[legal_model, legal_non_action] inductive TripartiteMember where
  | laborAdminDept
  | tradeUnion
  | enterpriseRepresentative
  deriving DecidableEq, Repr

/-- 第8条三方机制的法定组成方清单。 -/
@[legal_model] def art8TripartiteMembers : LegalModel (List TripartiteMember) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 8) "1"
      "县级以上人民政府劳动行政部门会同工会和企业方面代表建立协调劳动关系三方机制，共同研究解决劳动争议的重大问题。")
    "协调劳动关系三方机制由县级以上人民政府劳动行政部门、工会和企业方面代表三方共同组成。"
    "仅刻画三方机制法定组成方与行政层级门槛，不涵盖具体议事细则。"
    [.laborAdminDept, .tradeUnion, .enterpriseRepresentative]

/-- 第8条三方机制组成方的原文词项映射。 -/
@[legal_model] def art8TripartiteMemberTerms : LegalModel.EnumerationMapping art8TripartiteMembers :=
  art8TripartiteMembers.mapAtoms [
    ("县级以上人民政府劳动行政部门", .laborAdminDept),
    ("工会", .tradeUnion),
    ("企业方面代表", .enterpriseRepresentative)
  ]

/-- 第8条三方机制建立与议事的事实输入。 -/
@[legal_model] structure Art8TripartiteFacts where
  countyOrAboveLaborDept : FactStatus
  tradeUnionJoined : FactStatus
  enterpriseRepsJoined : FactStatus
  majorLaborDisputeIssue : FactStatus
  deriving DecidableEq, Repr

/-- 第8条：县级以上劳动行政部门会同工会与企业方面代表建立三方机制，共同研究解决劳动争议重大问题。 -/
@[legal_model] def art8TripartiteMechanism : LegalModel (Art8TripartiteFacts → FactStatus) :=
  LegalModel.literal
    art8TripartiteMembers.reading.source
    "三方机制须由县级以上劳动行政部门牵头会同工会和企业方面代表共同建立，聚焦劳动争议重大问题。"
    "乡级政府部门不满足“县级以上”层级要求；缺任一方即不构成法定三方机制。"
    (externalFacts := ["劳动行政部门是否属县级以上人民政府部门、工会与企业方面代表是否均参加及是否属重大问题。"])
    (fun f => FactStatus.all
      [f.countyOrAboveLaborDept, f.tradeUnionJoined, f.enterpriseRepsJoined, f.majorLaborDisputeIssue])

/-- 第8条全称三态刻画：三方机制成立当且仅当四要件全成立；否定当且仅当任一要件否定。 -/
theorem art8_tripartite_iff (f : Art8TripartiteFacts) :
    (art8TripartiteMechanism.expected f = .established ↔
      f.countyOrAboveLaborDept = .established ∧
      f.tradeUnionJoined = .established ∧
      f.enterpriseRepsJoined = .established ∧
      f.majorLaborDisputeIssue = .established) ∧
    (art8TripartiteMechanism.expected f = .negated ↔
      f.countyOrAboveLaborDept = .negated ∨
      f.tradeUnionJoined = .negated ∨
      f.enterpriseRepsJoined = .negated ∨
      f.majorLaborDisputeIssue = .negated) := by
  constructor
  · simp only [art8TripartiteMechanism, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art8TripartiteMechanism, LegalModel.literal, FactStatus.all, factAnd_eq_negated_iff,
      reduceCtorEq, or_false]

/-! ## 第9条：向劳动行政部门投诉 -/

/-- 第9条明列的劳动者可向劳动行政部门投诉的四类给付事项。 -/
@[legal_model, legal_non_action] inductive ComplaintMatter where
  | laborRemuneration
  | workInjuryMedicalFee
  | economicCompensation
  | damages
  deriving DecidableEq, Repr

/-- 第9条行政投诉事项清单。 -/
@[legal_model] def art9ComplaintMatters : LegalModel (List ComplaintMatter) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 9) "1"
      "用人单位违反国家规定，拖欠或者未足额支付劳动报酬，或者拖欠工伤医疗费、经济补偿或者赔偿金的，劳动者可以向劳动行政部门投诉，劳动行政部门应当依法处理。")
    "第9条明列劳动报酬、工伤医疗费、经济补偿与赔偿金四类可投诉事项。"
    "仅刻画第9条投诉受案要件，不排除劳动者依法另行申请调解或仲裁的权利。"
    [.laborRemuneration, .workInjuryMedicalFee, .economicCompensation, .damages]

/-- 第9条行政投诉事项的原文词项映射。 -/
@[legal_model] def art9ComplaintMatterTerms : LegalModel.EnumerationMapping art9ComplaintMatters :=
  art9ComplaintMatters.mapAtoms [
    ("劳动报酬", .laborRemuneration),
    ("工伤医疗费", .workInjuryMedicalFee),
    ("经济补偿", .economicCompensation),
    ("赔偿金", .damages)
  ]

/-- 第9条投诉及劳动行政部门处理义务的事实输入。 -/
@[legal_model] structure Art9ComplaintFacts where
  violatedStateProvisions : FactStatus
  matter : ComplaintMatter
  delayedPayment : FactStatus
  underpaid : FactStatus
  deriving DecidableEq, Repr

/-- 第9条：用人单位违反国家规定，对劳动报酬拖欠或未足额支付，或对工伤医疗费、经济补偿、赔偿金拖欠的，
劳动者有权投诉且劳动行政部门应当依法处理。 -/
@[legal_model] def art9AdminComplaintTrigger : LegalModel (Art9ComplaintFacts → FactStatus) :=
  LegalModel.literal
    art9ComplaintMatters.reading.source
    "劳动报酬项下“拖欠”或“未足额支付”均触发第9条投诉与处理义务；工伤医疗费、经济补偿与赔偿金项下按原文核查“拖欠”，且均以用人单位违反国家规定为前提。"
    "劳动行政部门具体责令限期支付或行政处罚幅度另见《劳动保障监察条例》及《劳动合同法》第85条。"
    (externalFacts := ["用人单位是否违反国家规定、是否存在拖欠或未足额支付的事实。"])
    (fun f =>
      let paymentBreach := match f.matter with
        | .laborRemuneration => f.delayedPayment.or f.underpaid
        | .workInjuryMedicalFee | .economicCompensation | .damages => f.delayedPayment
      f.violatedStateProvisions.and paymentBreach)

/-- 第9条全称三态刻画：精确刻画劳动报酬（拖欠或未足额）与其他三项（拖欠）在成立与否定两态的充要条件。 -/
theorem art9_complaint_iff (f : Art9ComplaintFacts) :
    (art9AdminComplaintTrigger.expected f = .established ↔
      f.violatedStateProvisions = .established ∧
      (match f.matter with
        | .laborRemuneration => f.delayedPayment = .established ∨ f.underpaid = .established
        | .workInjuryMedicalFee | .economicCompensation | .damages =>
          f.delayedPayment = .established)) ∧
    (art9AdminComplaintTrigger.expected f = .negated ↔
      f.violatedStateProvisions = .negated ∨
      (match f.matter with
        | .laborRemuneration => f.delayedPayment = .negated ∧ f.underpaid = .negated
        | .workInjuryMedicalFee | .economicCompensation | .damages =>
          f.delayedPayment = .negated)) := by
  constructor
  · cases hm : f.matter <;>
      simp only [art9AdminComplaintTrigger, LegalModel.literal, hm,
        FactStatus.and_eq_established_iff, factOr_eq_established_iff]
  · cases hm : f.matter <;>
      simp only [art9AdminComplaintTrigger, LegalModel.literal, hm,
        factAnd_eq_negated_iff, FactStatus.or_eq_negated_iff]

/-- 第9条：劳动报酬未足额支付（即便未逾期拖欠）仍触发投诉权；未违反国家规定则不触发。 -/
theorem art9_remuneration_underpayment_and_violation_gate :
    art9AdminComplaintTrigger.expected ⟨.established, .laborRemuneration, .negated, .established⟩ =
      .established ∧
    art9AdminComplaintTrigger.expected ⟨.negated, .laborRemuneration, .established, .established⟩ =
      .negated ∧
    art9AdminComplaintTrigger.expected ⟨.established, .economicCompensation, .negated, .established⟩ =
      .negated ∧
    art9AdminComplaintTrigger.expected ⟨.established, .economicCompensation, .undetermined, .negated⟩ =
      .undetermined := by
  decide

/-! ## 第10条：三类调解组织与企业调解委员会组成 -/

/-- 第10条第1款明列的三类劳动争议调解组织。 -/
@[legal_model, legal_non_action] inductive MediationOrgKind where
  | enterpriseMediationCommittee
  | grassrootsPeoplesMediationOrg
  | townshipOrSubdistrictMediationOrg
  deriving DecidableEq, Repr

/-- 第10条第1款三类法定调解组织清单。 -/
@[legal_model] def art10MediationOrgs : LegalModel (List MediationOrgKind) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 10) "1"
      "发生劳动争议，当事人可以到下列调解组织申请调解：")
    "发生劳动争议时，当事人可向企业劳动争议调解委员会、依法设立的基层人民调解组织或乡镇、街道设立的具有劳动争议调解职能的组织申请调解。"
    "不限定当事人必须在三类调解组织中按先后顺序选择。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 10) "1.1" "（一）企业劳动争议调解委员会；") "第10条第1款第1项",
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 10) "1.2" "（二）依法设立的基层人民调解组织；") "第10条第1款第2项",
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 10) "1.3" "（三）在乡镇、街道设立的具有劳动争议调解职能的组织。") "第10条第1款第3项"
    ])
    [.enterpriseMediationCommittee, .grassrootsPeoplesMediationOrg, .townshipOrSubdistrictMediationOrg]

/-- 第10条第1款调解组织类别的原文词项映射。 -/
@[legal_model] def art10MediationOrgTerms : LegalModel.EnumerationMapping art10MediationOrgs :=
  art10MediationOrgs.mapAtoms [
    ("企业劳动争议调解委员会", .enterpriseMediationCommittee),
    ("依法设立的基层人民调解组织", .grassrootsPeoplesMediationOrg),
    ("在乡镇、街道设立的具有劳动争议调解职能的组织", .townshipOrSubdistrictMediationOrg)
  ]

/-- 第10条第2款企业劳动争议调解委员会组成要件输入。 -/
@[legal_model] structure Art10EnterpriseCommitteeFacts where
  workerRepFromUnion : FactStatus
  workerRepElectedByAllEmployees : FactStatus
  enterpriseRepDesignatedByHead : FactStatus
  chairFromUnion : FactStatus
  chairJointlyElectedByBothSides : FactStatus
  deriving DecidableEq, Repr

/-- 第10条第2款：企业劳动争议调解委员会由职工代表（工会成员或全体职工推举）与企业代表（企业负责人指定）组成，
主任由工会成员或者双方推举的人员担任。 -/
@[legal_model] def art10EnterpriseCommitteeValid :
    LegalModel (Art10EnterpriseCommitteeFacts → FactStatus) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 10) "2"
      "企业劳动争议调解委员会由职工代表和企业代表组成。职工代表由工会成员担任或者由全体职工推举产生，企业代表由企业负责人指定。企业劳动争议调解委员会主任由工会成员或者双方推举的人员担任。")
    "企业调解委员会须同时具备合法产生的职工代表、企业负责人指定的企业代表，以及由工会成员或双方推举产生的主任。"
    "仅核对第10条第2款法定组成来源；未涉委员会成员具体人数比例。"
    (externalFacts := [
      "职工代表是否由工会成员担任或全体职工推举产生。",
      "企业代表是否由企业负责人指定。",
      "委员会主任是否由工会成员担任或双方共同推举产生。"
    ])
    (fun f =>
      let workerRepOk := f.workerRepFromUnion.or f.workerRepElectedByAllEmployees
      let chairOk := f.chairFromUnion.or f.chairJointlyElectedByBothSides
      FactStatus.all [workerRepOk, f.enterpriseRepDesignatedByHead, chairOk])

/-- 第10条第2款全称三态刻画：精确刻画企业调委会组成的成立与否定充要条件（双途径之一未决且另一否定时保持未决）。 -/
theorem art10_enterprise_committee_iff (f : Art10EnterpriseCommitteeFacts) :
    (art10EnterpriseCommitteeValid.expected f = .established ↔
      (f.workerRepFromUnion = .established ∨ f.workerRepElectedByAllEmployees = .established) ∧
      f.enterpriseRepDesignatedByHead = .established ∧
      (f.chairFromUnion = .established ∨ f.chairJointlyElectedByBothSides = .established)) ∧
    (art10EnterpriseCommitteeValid.expected f = .negated ↔
      (f.workerRepFromUnion = .negated ∧ f.workerRepElectedByAllEmployees = .negated) ∨
      f.enterpriseRepDesignatedByHead = .negated ∨
      (f.chairFromUnion = .negated ∧ f.chairJointlyElectedByBothSides = .negated)) := by
  constructor
  · simp only [art10EnterpriseCommitteeValid, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      factOr_eq_established_iff]
  · simp only [art10EnterpriseCommitteeValid, LegalModel.literal, FactStatus.all, factAnd_eq_negated_iff,
      reduceCtorEq, or_false, FactStatus.or_eq_negated_iff]

/-! ## 第11条：调解员任职条件 -/

/-- 第11条规定的调解员任职资格事实输入。 -/
@[legal_model] structure Art11MediatorFacts where
  ageYears : Option Nat
  isCitizen : FactStatus
  fairAndUpright : FactStatus
  closeToMasses : FactStatus
  enthusiasticAboutMediation : FactStatus
  hasLegalKnowledge : FactStatus
  hasPolicyLevel : FactStatus
  hasCulturalLevel : FactStatus
  deriving DecidableEq, Repr

/-- 第11条：调解员须为成年公民（满18周岁）并具备品行、群众联系、热心调解及法律、政策、文化水平全部要件。 -/
@[legal_model] def art11MediatorQualification : LegalModel (Art11MediatorFacts → FactStatus) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 11) "1"
      "劳动争议调解组织的调解员应当由公道正派、联系群众、热心调解工作，并具有一定法律知识、政策水平和文化水平的成年公民担任。")
    "调解员任职须同时满足年满18周岁公民身份及公道正派、联系群众、热心调解、法律知识、政策水平与文化水平要件。"
    "“成年公民”以满18周岁为客观年龄基准；“一定法律知识、政策水平和文化水平”属需外部核定的评价性事实。"
    (assumptions := ["“成年公民”按中国民事法律通例以年满18周岁（ageYears ≥ 18）作为成年年龄边界。"])
    (externalFacts := ["候选人国籍与年龄、品行及是否具备相应法律知识、政策水平和文化水平。"])
    (fun f =>
      let adultOk : FactStatus := match f.ageYears with
        | some age => FactStatus.ofBool (decide (18 ≤ age))
        | none => .undetermined
      FactStatus.all
        [adultOk, f.isCitizen, f.fairAndUpright, f.closeToMasses,
         f.enthusiasticAboutMediation, f.hasLegalKnowledge, f.hasPolicyLevel, f.hasCulturalLevel])

/-- 第11条全称三态刻画：任职资格成立当且仅当满18周岁且七项要件全成立；否定当且仅当未满18周岁或任一要件否定（年龄未知保留未决）。 -/
theorem art11_mediator_iff (f : Art11MediatorFacts) :
    (art11MediatorQualification.expected f = .established ↔
      (∃ age, f.ageYears = some age ∧ 18 ≤ age) ∧
      f.isCitizen = .established ∧ f.fairAndUpright = .established ∧
      f.closeToMasses = .established ∧ f.enthusiasticAboutMediation = .established ∧
      f.hasLegalKnowledge = .established ∧ f.hasPolicyLevel = .established ∧
      f.hasCulturalLevel = .established) ∧
    (art11MediatorQualification.expected f = .negated ↔
      (∃ age, f.ageYears = some age ∧ age < 18) ∨
      f.isCitizen = .negated ∨ f.fairAndUpright = .negated ∨
      f.closeToMasses = .negated ∨ f.enthusiasticAboutMediation = .negated ∨
      f.hasLegalKnowledge = .negated ∨ f.hasPolicyLevel = .negated ∨
      f.hasCulturalLevel = .negated) := by
  cases f with
  | mk age cit fair mass enth leg pol cult =>
    constructor
    · cases age with
      | none =>
        simp only [art11MediatorQualification, LegalModel.literal,
          FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, reduceCtorEq, false_and, exists_false]
      | some a =>
        by_cases h : 18 ≤ a <;>
          simp [art11MediatorQualification, LegalModel.literal, h, FactStatus.ofBool,
            FactStatus.all_eq_established_iff]
    · cases age with
      | none =>
        simp [art11MediatorQualification, LegalModel.literal, FactStatus.all, factAnd_eq_negated_iff]
      | some a =>
        by_cases h : 18 ≤ a
        · have hlt : ¬ a < 18 := by omega
          simp [art11MediatorQualification, LegalModel.literal, h, hlt, FactStatus.ofBool,
            FactStatus.all, factAnd_eq_negated_iff]
        · have hlt : a < 18 := by omega
          simp [art11MediatorQualification, LegalModel.literal, h, hlt, FactStatus.ofBool,
            FactStatus.all, factAnd_eq_negated_iff]

/-- 第11条成年年龄边界（17岁否定、18岁成立、年龄未知保持未决）。 -/
theorem art11_mediator_adult_boundary :
    art11MediatorQualification.expected
      ⟨some 17, .established, .established, .established, .established,
       .established, .established, .established⟩ = .negated ∧
    art11MediatorQualification.expected
      ⟨some 18, .established, .established, .established, .established,
       .established, .established, .established⟩ = .established ∧
    art11MediatorQualification.expected
      ⟨none, .established, .established, .established, .established,
       .established, .established, .established⟩ = .undetermined := by
  decide

/-! ## 第12条：调解申请方式与口头申请当场记录 -/

/-- 第12条明列的两种调解申请方式（书面申请、口头申请）。 -/
@[legal_model, legal_non_action] inductive MediationApplicationForm where
  | written
  | oral
  deriving DecidableEq, Repr

/-- 第12条调解申请方式清单。 -/
@[legal_model] def art12ApplicationForms : LegalModel (List MediationApplicationForm) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 12) "1"
      "当事人申请劳动争议调解可以书面申请，也可以口头申请。口头申请的，调解组织应当当场记录申请人基本情况、申请调解的争议事项、理由和时间。")
    "当事人申请劳动争议调解可采用书面申请或口头申请两种方式。"
    "口头申请同时触发调解组织当场记录四项内容的法定义务。"
    [.written, .oral]

/-- 第12条调解申请方式的原文词项映射。 -/
@[legal_model] def art12ApplicationFormTerms : LegalModel.EnumerationMapping art12ApplicationForms :=
  art12ApplicationForms.mapAtoms [
    ("书面申请", .written),
    ("口头申请", .oral)
  ]

/-- 第12条调解申请受理记录合规性事实输入。 -/
@[legal_model] structure Art12ApplicationFacts where
  form : MediationApplicationForm
  applicationSubmitted : FactStatus
  recordedOnSpot : FactStatus
  recordedBasicInfo : FactStatus
  recordedDisputedMatters : FactStatus
  recordedReasons : FactStatus
  recordedTime : FactStatus
  deriving DecidableEq, Repr

/-- 第12条：书面申请已提交即满足形式要件；口头申请另须调解组织当场记录基本情况、争议事项、理由与时间。 -/
@[legal_model] def art12ApplicationCompliant : LegalModel (Art12ApplicationFacts → FactStatus) :=
  LegalModel.literal
    art12ApplicationForms.reading.source
    "书面申请不触发口头当场笔录义务；口头申请须由调解组织当场完整记录申请人基本情况、争议事项、理由与时间四项内容。"
    "仅核对第12条申请形式与口头记录义务，不判断后续15日调解期限（见第14条）。"
    (externalFacts := ["申请提交方式及口头申请时调解组织是否当场完整记录四项法定要素。"])
    (fun f =>
      match f.form with
      | .written => f.applicationSubmitted
      | .oral => FactStatus.all
          [f.applicationSubmitted, f.recordedOnSpot, f.recordedBasicInfo,
           f.recordedDisputedMatters, f.recordedReasons, f.recordedTime])

/-- 第12条全称三态刻画：书面与口头申请在成立与否定两态的完整充要条件（未决项绝不塌缩为否定）。 -/
theorem art12_application_iff (f : Art12ApplicationFacts) :
    (art12ApplicationCompliant.expected f = .established ↔
      match f.form with
      | .written => f.applicationSubmitted = .established
      | .oral =>
        f.applicationSubmitted = .established ∧ f.recordedOnSpot = .established ∧
        f.recordedBasicInfo = .established ∧ f.recordedDisputedMatters = .established ∧
        f.recordedReasons = .established ∧ f.recordedTime = .established) ∧
    (art12ApplicationCompliant.expected f = .negated ↔
      match f.form with
      | .written => f.applicationSubmitted = .negated
      | .oral =>
        f.applicationSubmitted = .negated ∨ f.recordedOnSpot = .negated ∨
        f.recordedBasicInfo = .negated ∨ f.recordedDisputedMatters = .negated ∨
        f.recordedReasons = .negated ∨ f.recordedTime = .negated) := by
  constructor
  · cases hf : f.form <;>
      simp only [art12ApplicationCompliant, LegalModel.literal, hf,
        FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq]
  · cases hf : f.form <;>
      simp only [art12ApplicationCompliant, LegalModel.literal, hf,
        FactStatus.all, factAnd_eq_negated_iff, reduceCtorEq, or_false]

/-- 第12条：书面申请无需口头当场记录；口头申请漏记任一项（如时间）即不合规，未查明保持未决。 -/
theorem art12_written_vs_oral_record :
    art12ApplicationCompliant.expected
      ⟨.written, .established, .negated, .negated, .negated, .negated, .negated⟩ = .established ∧
    art12ApplicationCompliant.expected
      ⟨.oral, .established, .established, .established, .established, .established, .negated⟩ =
      .negated ∧
    art12ApplicationCompliant.expected
      ⟨.oral, .established, .established, .established, .established, .established, .undetermined⟩ =
      .undetermined ∧
    art12ApplicationCompliant.expected
      ⟨.oral, .established, .established, .established, .established, .established, .established⟩ =
      .established := by
  decide

/-! ## 第13条：调解程序中的双边听取陈述与疏导 -/

/-- 第13条调解程序实施要件输入。 -/
@[legal_model] structure Art13MediationConductFacts where
  heardWorkerFactsAndReasons : FactStatus
  heardEmployerFactsAndReasons : FactStatus
  patientGuidance : FactStatus
  assistedAgreement : FactStatus
  deriving DecidableEq, Repr

/-- 第13条：调解应当充分听取双方当事人对事实和理由的陈述，耐心疏导，帮助其达成协议。 -/
@[legal_model] def art13MediationConduct : LegalModel (Art13MediationConductFacts → FactStatus) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 13) "1"
      "调解劳动争议，应当充分听取双方当事人对事实和理由的陈述，耐心疏导，帮助其达成协议。")
    "调解过程须对称听取劳动者与用人单位双方陈述，并进行耐心疏导以协助达成协议。"
    "仅核对调解开展方式是否符合第13条要求，不以最终达成协议作为程序合法的前提。"
    (externalFacts := ["调解组织是否充分听取双方对事实与理由的陈述、是否耐心疏导并帮助达成协议。"])
    (fun f => FactStatus.all
      [f.heardWorkerFactsAndReasons, f.heardEmployerFactsAndReasons,
       f.patientGuidance, f.assistedAgreement])

/-- 第13条全称三态刻画：调解程序合规成立当且仅当四要件全成立；否定当且仅当任一要件否定（从而任一项未决且其余成立时保持未决）。 -/
theorem art13_conduct_iff (f : Art13MediationConductFacts) :
    (art13MediationConduct.expected f = .established ↔
      f.heardWorkerFactsAndReasons = .established ∧
      f.heardEmployerFactsAndReasons = .established ∧
      f.patientGuidance = .established ∧
      f.assistedAgreement = .established) ∧
    (art13MediationConduct.expected f = .negated ↔
      f.heardWorkerFactsAndReasons = .negated ∨
      f.heardEmployerFactsAndReasons = .negated ∨
      f.patientGuidance = .negated ∨
      f.assistedAgreement = .negated) := by
  constructor
  · simp only [art13MediationConduct, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art13MediationConduct, LegalModel.literal, FactStatus.all, factAnd_eq_negated_iff,
      reduceCtorEq, or_false]

/-- 第13条：单方听取而未充分听取另一方陈述的，不符合第13条要求。 -/
theorem art13_symmetric_hearing_required :
    art13MediationConduct.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art13MediationConduct.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art13MediationConduct.expected ⟨.established, .established, .established, .established⟩ =
      .established := by
  decide

end CnLaw.Semantics.Procedural.LaborDisputeArbitration.GeneralAndMediation
