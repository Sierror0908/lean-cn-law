import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Procedural.CivilProcedurePart1.GeneralPrinciples

/-!
# 《中华人民共和国民事诉讼法》第六章：证据（第66—84条）

- 官方法源：《中华人民共和国民事诉讼法》（2023年修正，2024年1月1日施行，`cn_09_003`）。
- 覆盖范围：第六章证据全部 19 条（第66—84条），涵盖八类法定证据、举证责任与法院依职权调取、逾期举证制裁、证据收据、调查取证、质证与保密例外、公证证据推翻、原件原物及外文译本、视听资料补强、证人作证资格与替代出庭、证人费用最终负担与先行垫付双轨、当事人陈述补强及拒述不阻断认定、鉴定人选定与出庭义务及拒不出庭双制裁、专家辅助人、勘验程序以及诉中/诉前证据保全。
- 全部规则采用三值 `FactStatus`，均附覆盖全输入与全输出分量的全称成立/否定充要定理。
-/

namespace CnLaw.Semantics.Procedural.CivilProcedurePart1.Evidence

open CnLaw CnLaw.Organization CnLaw.LawSource
open CnLaw.Semantics.Procedural.CivilProcedurePart1.GeneralPrinciples

/-! ## 第66条：八类法定证据与查证属实原则 -/

/-- 第66条第1款明列的八类法定证据形式。 -/
@[legal_model, legal_non_action] inductive Art66EvidenceKind where
  | partyStatement
  | documentaryEvidence
  | physicalEvidence
  | audiovisualMaterial
  | electronicData
  | witnessTestimony
  | appraisalOpinion
  | inspectionRecord
  deriving DecidableEq, Repr

/-- 第66条八类法定证据清单。 -/
@[legal_model] def art66EvidenceKinds : LegalModel (List Art66EvidenceKind) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 66, "1"⟩,
      "证据包括：\n\n（一）当事人的陈述；\n\n（二）书证；\n\n（三）物证；\n\n（四）视听资料；\n\n（五）电子数据；\n\n（六）证人证言；\n\n（七）鉴定意见；\n\n（八）勘验笔录。"⟩)
    "第66条第1款列明八类民事诉讼证据形式，第2款确立证据必须查证属实方能作为认定事实根据的底线。"
    "八类形式任一成立且经查证属实，始具作为定案根据的资格。"
    [.partyStatement, .documentaryEvidence, .physicalEvidence, .audiovisualMaterial,
      .electronicData, .witnessTestimony, .appraisalOpinion, .inspectionRecord]

/-- 第66条八类法定证据原文词项映射。 -/
@[legal_model] def art66EvidenceKindsMapping :
    LegalModel.EnumerationMapping art66EvidenceKinds :=
  art66EvidenceKinds.mapAtoms [
    ("当事人的陈述", .partyStatement),
    ("书证", .documentaryEvidence),
    ("物证", .physicalEvidence),
    ("视听资料", .audiovisualMaterial),
    ("电子数据", .electronicData),
    ("证人证言", .witnessTestimony),
    ("鉴定意见", .appraisalOpinion),
    ("勘验笔录", .inspectionRecord)
  ]

/-- 第66条核验输入。 -/
@[legal_model] structure Art66Facts where
  isRecognizedForm : Art66EvidenceKind → FactStatus
  verifiedAsTrue : FactStatus

/-- 第66条：属于八类法定证据形式之一且经查证属实，方可作为认定事实的根据。 -/
@[legal_model] def art66Model : LegalModel (Art66Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 66, "2"⟩, "证据必须查证属实，才能作为认定事实的根据。"⟩)
    "证据同时具备八类法定形式之一并经查证属实时，方可作为认定事实的根据。"
    "未经查证属实即不得作为定案根据。"
    (fun f => (factAny (art66EvidenceKinds.expected.map f.isRecognizedForm)).and f.verifiedAsTrue)
    (supporting := [.related art66EvidenceKinds.reading.source "第66条第1款八类法定证据形式"])
    (externalFacts := ["材料是否属于八类法定证据形式之一、是否已经查证属实。"])

/-- 第66条全称充要定理。 -/
theorem art66_evidence_admissibility_iff (f : Art66Facts) :
    (art66Model.expected f = .established ↔
      (∃ k : Art66EvidenceKind, f.isRecognizedForm k = .established) ∧
      f.verifiedAsTrue = .established) ∧
    (art66Model.expected f = .negated ↔
      (∀ k : Art66EvidenceKind, f.isRecognizedForm k = .negated) ∨
      f.verifiedAsTrue = .negated) := by
  have hEst :
      factAny (art66EvidenceKinds.expected.map f.isRecognizedForm) = .established ↔
      ∃ k : Art66EvidenceKind, f.isRecognizedForm k = .established := by
    simp only [art66EvidenceKinds, LegalModel.literal, factAny_eq_established_iff,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨_, ⟨k, _, rfl⟩, hk⟩; exact ⟨k, hk⟩
    · rintro ⟨k, hk⟩; exact ⟨_, ⟨k, by cases k <;> simp, rfl⟩, hk⟩
  have hNeg :
      factAny (art66EvidenceKinds.expected.map f.isRecognizedForm) = .negated ↔
      ∀ k : Art66EvidenceKind, f.isRecognizedForm k = .negated := by
    simp only [art66EvidenceKinds, LegalModel.literal, factAny_eq_negated_iff,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h k; exact h _ ⟨k, by cases k <;> simp, rfl⟩
    · rintro h _ ⟨k, _, rfl⟩; exact h k
  simp only [art66Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, hEst, hNeg, and_self]

/-! ## 第67条：举证责任、法院依职权调查收集与全面客观审查 -/

/-- 第67条核验输入。 -/
@[legal_model] structure Art67Facts where
  partyAssertsClaim : FactStatus
  cannotCollectDueToObjectiveReasons : FactStatus
  courtDeemsNecessaryForTrial : FactStatus
  reviewedByStatutoryProcedure : FactStatus
  reviewedComprehensivelyAndObjectively : FactStatus

/-- 第67条三轨输出：当事人举证责任触发、法院应当调查收集触发、法院审查核实合规。 -/
@[legal_model] structure Art67Result where
  partyBearsBurdenOfProof : FactStatus
  courtMustInvestigateAndCollect : FactStatus
  courtReviewCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第67条：谁主张谁举证、两类法院应当调查收集情形及法定程序全面客观审查义务。 -/
@[legal_model] def art67Model : LegalModel (Art67Facts → Art67Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 67, "1"⟩, "当事人对自己提出的主张，有责任提供证据。"⟩)
    "当事人对自身主张负举证责任；因客观原因不能自行收集或法院认为审理需要的，法院应当调查收集；法院须依律全面客观审查核实证据。"
    "三个输出分量对应第67条第1、2、3款。"
    (fun f =>
      { partyBearsBurdenOfProof := f.partyAssertsClaim
        courtMustInvestigateAndCollect :=
          f.cannotCollectDueToObjectiveReasons.or f.courtDeemsNecessaryForTrial
        courtReviewCompliant :=
          f.reviewedByStatutoryProcedure.and f.reviewedComprehensivelyAndObjectively })
    (supporting := [
      .related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 67, "2"⟩,
        "当事人及其诉讼代理人因客观原因不能自行收集的证据，或者人民法院认为审理案件需要的证据，人民法院应当调查收集。"⟩)
        "第67条第2款法院应当调查收集证据情形",
      .related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 67, "3"⟩,
        "人民法院应当按照法定程序，全面地、客观地审查核实证据。"⟩)
        "第67条第3款全面客观审查核实证据"
    ])
    (externalFacts := ["当事人是否提出主张、是否存在客观不能收集或法院审理需要、审查是否遵循法定程序且全面客观。"])

/-- 第67条全称三轨充要定理。 -/
theorem art67_burden_and_court_collection_iff (f : Art67Facts) :
    ((art67Model.expected f).partyBearsBurdenOfProof = .established ↔ f.partyAssertsClaim = .established) ∧
    ((art67Model.expected f).partyBearsBurdenOfProof = .negated ↔ f.partyAssertsClaim = .negated) ∧
    ((art67Model.expected f).courtMustInvestigateAndCollect = .established ↔
      f.cannotCollectDueToObjectiveReasons = .established ∨ f.courtDeemsNecessaryForTrial = .established) ∧
    ((art67Model.expected f).courtMustInvestigateAndCollect = .negated ↔
      f.cannotCollectDueToObjectiveReasons = .negated ∧ f.courtDeemsNecessaryForTrial = .negated) ∧
    ((art67Model.expected f).courtReviewCompliant = .established ↔
      f.reviewedByStatutoryProcedure = .established ∧ f.reviewedComprehensivelyAndObjectively = .established) ∧
    ((art67Model.expected f).courtReviewCompliant = .negated ↔
      f.reviewedByStatutoryProcedure = .negated ∨ f.reviewedComprehensivelyAndObjectively = .negated) := by
  simp only [art67Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff, and_self]

/-! ## 第68条：及时举证、申请延期与逾期举证处理 -/

/-- 第68条核验输入。 -/
@[legal_model] structure Art68Facts where
  hasGenuineDifficultyWithinDeadline : FactStatus
  partyAppliedForExtension : FactStatus
  submittedOverdue : FactStatus
  refusedToExplainReason : FactStatus
  explanationValid : FactStatus

/-- 第68条三轨输出：允许适当延长期限、应当责令说明理由、可不予采纳或采纳并训诫罚款。 -/
@[legal_model] structure Art68Result where
  extensionPermitted : FactStatus
  courtMustOrderExplanation : FactStatus
  exclusionOrSanctionPermitted : FactStatus
  deriving DecidableEq, Repr

/-- 第68条：举证期限延长申请、逾期责令说明理由及无正当理由逾期时的不予采纳/训诫罚款裁量权。 -/
@[legal_model] def art68Model : LegalModel (Art68Facts → Art68Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 68, "2"⟩,
      "人民法院根据当事人的主张和案件审理情况，确定当事人应当提供的证据及其期限。当事人在该期限内提供证据确有困难的，可以向人民法院申请延长期限，人民法院根据当事人的申请适当延长。当事人逾期提供证据的，人民法院应当责令其说明理由；拒不说明理由或者理由不成立的，人民法院根据不同情形可以不予采纳该证据，或者采纳该证据但予以训诫、罚款。"⟩)
    "期限内举证确有困难经申请可适当延长；逾期举证须责令说明理由，拒不说明或理由不成立时法院可选择不予采纳，或采纳但予以训诫、罚款。"
    "若逾期当事人说明了成立的正当理由，则不触发不予采纳或训诫罚款制裁。"
    (fun f =>
      { extensionPermitted := f.hasGenuineDifficultyWithinDeadline.and f.partyAppliedForExtension
        courtMustOrderExplanation := f.submittedOverdue
        exclusionOrSanctionPermitted :=
          f.submittedOverdue.and (f.refusedToExplainReason.or f.explanationValid.not) })
    (supporting := [.related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 68, "1"⟩, "当事人对自己提出的主张应当及时提供证据。"⟩)
      "第68条第1款及时举证义务"])
    (externalFacts := ["期限内举证困难与延期申请、是否逾期举证、是否拒不说明理由及理由是否成立。"])

/-- 第68条全称三轨充要定理。 -/
theorem art68_overdue_evidence_iff (f : Art68Facts) :
    ((art68Model.expected f).extensionPermitted = .established ↔
      f.hasGenuineDifficultyWithinDeadline = .established ∧ f.partyAppliedForExtension = .established) ∧
    ((art68Model.expected f).extensionPermitted = .negated ↔
      f.hasGenuineDifficultyWithinDeadline = .negated ∨ f.partyAppliedForExtension = .negated) ∧
    ((art68Model.expected f).courtMustOrderExplanation = .established ↔
      f.submittedOverdue = .established) ∧
    ((art68Model.expected f).courtMustOrderExplanation = .negated ↔
      f.submittedOverdue = .negated) ∧
    ((art68Model.expected f).exclusionOrSanctionPermitted = .established ↔
      f.submittedOverdue = .established ∧
      (f.refusedToExplainReason = .established ∨ f.explanationValid = .negated)) ∧
    ((art68Model.expected f).exclusionOrSanctionPermitted = .negated ↔
      f.submittedOverdue = .negated ∨
      (f.refusedToExplainReason = .negated ∧ f.explanationValid = .established)) := by
  simp only [art68Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff,
    factNot_eq_established_iff, factNot_eq_negated_iff, and_self]

/-! ## 第69条：法院收到证据材料出具收据 -/

/-- 第69条明列的证据收据必备记载与签章要素。 -/
@[legal_model, legal_non_action] inductive Art69ReceiptItem where
  | evidenceName
  | pageCount
  | copyCount
  | originalOrCopyMark
  | receivedTime
  | handlerSignatureOrSeal
  deriving DecidableEq, Repr

/-- 第69条证据收据必备要素清单。 -/
@[legal_model] def art69ReceiptItems : LegalModel (List Art69ReceiptItem) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 69, "1"⟩,
      "人民法院收到当事人提交的证据材料，应当出具收据，写明证据名称、页数、份数、原件或者复印件以及收到时间等，并由经办人员签名或者盖章。"⟩)
    "法院收取证据材料须出具收据，载明证据名称、页数、份数、原件或复印件、收到时间并由经办人员签名或盖章。"
    "六项法定必备要素缺一即收据形式不完备。"
    [.evidenceName, .pageCount, .copyCount, .originalOrCopyMark, .receivedTime, .handlerSignatureOrSeal]

/-- 第69条收据要素原文词项映射。 -/
@[legal_model] def art69ReceiptItemsMapping : LegalModel.EnumerationMapping art69ReceiptItems :=
  art69ReceiptItems.mapAtoms [
    ("证据名称", .evidenceName),
    ("页数", .pageCount),
    ("份数", .copyCount),
    ("原件或者复印件", .originalOrCopyMark),
    ("收到时间", .receivedTime),
    ("经办人员签名或者盖章", .handlerSignatureOrSeal)
  ]

/-- 第69条核验输入。 -/
@[legal_model] structure Art69Facts where
  receiptIssued : FactStatus
  itemRecorded : Art69ReceiptItem → FactStatus

/-- 第69条：法院出具证据收据的完备性核验。 -/
@[legal_model] def art69Model : LegalModel (Art69Facts → FactStatus) :=
  art69ReceiptItems.withExpected
    (fun f => f.receiptIssued.and (FactStatus.all (art69ReceiptItems.expected.map f.itemRecorded)))
    (conclusion := "须出具收据且载齐六项法定记载及经办人员签章。")

/-- 第69条全称充要定理。 -/
theorem art69_evidence_receipt_iff (f : Art69Facts) :
    (art69Model.expected f = .established ↔
      f.receiptIssued = .established ∧ ∀ i : Art69ReceiptItem, f.itemRecorded i = .established) ∧
    (art69Model.expected f = .negated ↔
      f.receiptIssued = .negated ∨ ∃ i : Art69ReceiptItem, f.itemRecorded i = .negated) := by
  constructor
  · simp only [art69Model, LegalModel.withExpected, art69ReceiptItems, LegalModel.literal,
      FactStatus.and_eq_established_iff, factAll_eq_established_iff, List.mem_map,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun i => h2 _ ⟨i, by cases i <;> simp, rfl⟩⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rintro _ ⟨i, _, rfl⟩
      exact h2 i
  · simp only [art69Model, LegalModel.withExpected, art69ReceiptItems, LegalModel.literal,
      factAnd_eq_negated_iff, factAll_eq_negated_iff, List.mem_map,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h1 | ⟨_, ⟨i, _, rfl⟩, hi⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨i, hi⟩
    · rintro (h1 | ⟨i, hi⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨_, ⟨i, by cases i <;> simp, rfl⟩, hi⟩

/-! ## 第70条：法院向有关单位和个人调查取证及证明文书审查 -/

/-- 第70条核验输入。 -/
@[legal_model] structure Art70Facts where
  courtRequestsEvidenceFromUnitOrIndividual : FactStatus
  unitOrIndividualCooperated : FactStatus
  documentAuthenticityExamined : FactStatus
  documentProbativeForceReviewed : FactStatus

/-- 第70条双轨输出：协助调查义务合规、证明文书辨真及效力审查合规。 -/
@[legal_model] structure Art70Result where
  cooperationDutyFulfilled : FactStatus
  documentReviewCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第70条：有关单位和个人不得拒绝法院调查取证；法院须对证明文书辨别真伪并审查确定其效力。 -/
@[legal_model] def art70Model : LegalModel (Art70Facts → Art70Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 70, "1"⟩, "人民法院有权向有关单位和个人调查取证，有关单位和个人不得拒绝。"⟩)
    "法院调查取证时有关单位和个人负有不得拒绝的配合义务；对取得的证明文书法院须辨别真伪并审查确定其效力。"
    "拒绝协助调查的单位另依第117条第1款第1项承担强制措施责任。"
    (fun f =>
      { cooperationDutyFulfilled :=
          f.courtRequestsEvidenceFromUnitOrIndividual.and f.unitOrIndividualCooperated
        documentReviewCompliant :=
          f.documentAuthenticityExamined.and f.documentProbativeForceReviewed })
    (supporting := [.related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 70, "2"⟩,
      "人民法院对有关单位和个人提出的证明文书，应当辨别真伪，审查确定其效力。"⟩)
      "第70条第2款证明文书辨别真伪与效力审查"])
    (externalFacts := ["法院是否依法调查取证、单位或个人是否配合、是否完成证明文书辨伪与效力审查。"])

/-- 第70条全称双轨充要定理。 -/
theorem art70_court_investigation_and_doc_review_iff (f : Art70Facts) :
    ((art70Model.expected f).cooperationDutyFulfilled = .established ↔
      f.courtRequestsEvidenceFromUnitOrIndividual = .established ∧ f.unitOrIndividualCooperated = .established) ∧
    ((art70Model.expected f).cooperationDutyFulfilled = .negated ↔
      f.courtRequestsEvidenceFromUnitOrIndividual = .negated ∨ f.unitOrIndividualCooperated = .negated) ∧
    ((art70Model.expected f).documentReviewCompliant = .established ↔
      f.documentAuthenticityExamined = .established ∧ f.documentProbativeForceReviewed = .established) ∧
    ((art70Model.expected f).documentReviewCompliant = .negated ↔
      f.documentAuthenticityExamined = .negated ∨ f.documentProbativeForceReviewed = .negated) := by
  simp only [art70Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-! ## 第71条：当庭出示质证与涉密证据禁止公开出示 -/

/-- 第71条明列的三类应当保密且不得在公开开庭时出示的证据内容。 -/
@[legal_model, legal_non_action] inductive Art71ConfidentialScope where
  | stateSecret
  | tradeSecret
  | personalPrivacy
  deriving DecidableEq, Repr

/-- 第71条保密证据范围清单。 -/
@[legal_model] def art71ConfidentialScopes : LegalModel (List Art71ConfidentialScope) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 71, "1"⟩,
      "证据应当在法庭上出示，并由当事人互相质证。对涉及国家秘密、商业秘密和个人隐私的证据应当保密，需要在法庭出示的，不得在公开开庭时出示。"⟩)
    "证据须经当庭出示并由当事人互相质证；涉及国家秘密、商业秘密或个人隐私的证据须保密且绝对禁止在公开开庭时出示。"
    "三类保密事由任一成立即触发保密义务并禁止公开开庭出示。"
    [.stateSecret, .tradeSecret, .personalPrivacy]

/-- 第71条保密证据范围原文词项映射。 -/
@[legal_model] def art71ConfidentialScopesMapping :
    LegalModel.EnumerationMapping art71ConfidentialScopes :=
  art71ConfidentialScopes.mapAtoms [
    ("国家秘密", .stateSecret),
    ("商业秘密", .tradeSecret),
    ("个人隐私", .personalPrivacy)
  ]

/-- 第71条核验输入。 -/
@[legal_model] structure Art71Facts where
  presentedInCourt : FactStatus
  crossExaminedByParties : FactStatus
  involvesConfidential : Art71ConfidentialScope → FactStatus
  shownInPublicHearing : FactStatus

/-- 第71条双轨输出：一般出示质证合规、保密与禁止公开出示合规。 -/
@[legal_model] structure Art71Result where
  crossExaminationCompliant : FactStatus
  confidentialityCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第71条：当庭出示质证与涉三类秘密/隐私证据禁止公开开庭出示。 -/
@[legal_model] def art71Model : LegalModel (Art71Facts → Art71Result) :=
  art71ConfidentialScopes.withExpected
    (fun f =>
      let isConf := factAny (art71ConfidentialScopes.expected.map f.involvesConfidential)
      { crossExaminationCompliant := f.presentedInCourt.and f.crossExaminedByParties
        confidentialityCompliant := isConf.not.or f.shownInPublicHearing.not })
    (conclusion := "当庭出示并互相质证构成质证合规；凡涉国家秘密、商业秘密或个人隐私，禁止在公开开庭时出示。")

/-- 第71条全称双轨充要定理。 -/
theorem art71_cross_examination_and_secrecy_iff (f : Art71Facts) :
    ((art71Model.expected f).crossExaminationCompliant = .established ↔
      f.presentedInCourt = .established ∧ f.crossExaminedByParties = .established) ∧
    ((art71Model.expected f).crossExaminationCompliant = .negated ↔
      f.presentedInCourt = .negated ∨ f.crossExaminedByParties = .negated) ∧
    ((art71Model.expected f).confidentialityCompliant = .established ↔
      (∀ c : Art71ConfidentialScope, f.involvesConfidential c = .negated) ∨
      f.shownInPublicHearing = .negated) ∧
    ((art71Model.expected f).confidentialityCompliant = .negated ↔
      (∃ c : Art71ConfidentialScope, f.involvesConfidential c = .established) ∧
      f.shownInPublicHearing = .established) := by
  have hEst :
      factAny (art71ConfidentialScopes.expected.map f.involvesConfidential) = .established ↔
      ∃ c : Art71ConfidentialScope, f.involvesConfidential c = .established := by
    simp only [art71ConfidentialScopes, LegalModel.literal, factAny_eq_established_iff,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨_, ⟨c, _, rfl⟩, hc⟩; exact ⟨c, hc⟩
    · rintro ⟨c, hc⟩; exact ⟨_, ⟨c, by cases c <;> simp, rfl⟩, hc⟩
  have hNeg :
      factAny (art71ConfidentialScopes.expected.map f.involvesConfidential) = .negated ↔
      ∀ c : Art71ConfidentialScope, f.involvesConfidential c = .negated := by
    simp only [art71ConfidentialScopes, LegalModel.literal, factAny_eq_negated_iff,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h c; exact h _ ⟨c, by cases c <;> simp, rfl⟩
    · rintro h _ ⟨c, _, rfl⟩; exact h c
  simp only [art71Model, LegalModel.withExpected, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff,
    factNot_eq_established_iff, factNot_eq_negated_iff, hEst, hNeg, and_self]

/-! ## 第72条：公证证明的推定效力与反证推翻 -/

/-- 第72条核验输入。 -/
@[legal_model] structure Art72Facts where
  notarizedByStatutoryProcedure : FactStatus
  sufficientContraryEvidenceRebuts : FactStatus

/-- 第72条：经过法定程序公证证明的法律事实和文书应当作为认定事实的根据，有相反证据足以推翻的除外。 -/
@[legal_model] def art72Model : LegalModel (Art72Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 72, "1"⟩,
      "经过法定程序公证证明的法律事实和文书，人民法院应当作为认定事实的根据，但有相反证据足以推翻公证证明的除外。"⟩)
    "法定公证证明的事实和文书在无足以推翻的相反证据时应当直接作为定案根据；一旦存在足以推翻的相反证据即排除推定拘束力。"
    "精确刻画公证推定与反证推翻的但书逻辑。"
    (fun f => f.notarizedByStatutoryProcedure.and f.sufficientContraryEvidenceRebuts.not)
    (externalFacts := ["事实或文书是否经过法定程序公证证明、是否存在足以推翻公证证明的相反证据。"])

/-- 第72条全称充要定理。 -/
theorem art72_notarized_evidence_iff (f : Art72Facts) :
    (art72Model.expected f = .established ↔
      f.notarizedByStatutoryProcedure = .established ∧ f.sufficientContraryEvidenceRebuts = .negated) ∧
    (art72Model.expected f = .negated ↔
      f.notarizedByStatutoryProcedure = .negated ∨ f.sufficientContraryEvidenceRebuts = .established) := by
  simp only [art72Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factNot_eq_established_iff, factNot_eq_negated_iff, and_self]

/-! ## 第73条：书证原件、物证原物及外文书证中文译本 -/

/-- 第73条核验输入。 -/
@[legal_model] structure Art73Facts where
  originalSubmitted : FactStatus
  genuineDifficultySubmittingOriginal : FactStatus
  substituteCopyOrPhotoSubmitted : FactStatus
  isForeignLanguageDocument : FactStatus
  chineseTranslationAttached : FactStatus

/-- 第73条：书证原件/物证原物（确有困难可交复制品等）且外文书证必须附中文译本。 -/
@[legal_model] def art73Model : LegalModel (Art73Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 73, "1"⟩,
      "书证应当提交原件。物证应当提交原物。提交原件或者原物确有困难的，可以提交复制品、照片、副本、节录本。"⟩)
    "书证/物证须提交原件原物，或在确有困难时提交复制品/照片/副本/节录本；如属外文书证，必须同时附有中文译本。"
    "外文书证未附中文译本即使提交原件亦不符合第73条第2款强制要求。"
    (fun f =>
      let formOk :=
        f.originalSubmitted.or
          (f.genuineDifficultySubmittingOriginal.and f.substituteCopyOrPhotoSubmitted)
      let translationOk := f.isForeignLanguageDocument.not.or f.chineseTranslationAttached
      formOk.and translationOk)
    (supporting := [.related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 73, "2"⟩, "提交外文书证，必须附有中文译本。"⟩)
      "第73条第2款外文书证强制中文译本"])
    (externalFacts := ["是否提交原件/原物、提交原件/原物是否确有困难、是否交替代件、是否外文书证及是否附中文译本。"])

/-- 第73条全称充要定理。 -/
theorem art73_originals_and_translation_iff (f : Art73Facts) :
    (art73Model.expected f = .established ↔
      (f.originalSubmitted = .established ∨
        (f.genuineDifficultySubmittingOriginal = .established ∧
          f.substituteCopyOrPhotoSubmitted = .established)) ∧
      (f.isForeignLanguageDocument = .negated ∨ f.chineseTranslationAttached = .established)) ∧
    (art73Model.expected f = .negated ↔
      (f.originalSubmitted = .negated ∧
        (f.genuineDifficultySubmittingOriginal = .negated ∨
          f.substituteCopyOrPhotoSubmitted = .negated)) ∨
      (f.isForeignLanguageDocument = .established ∧ f.chineseTranslationAttached = .negated)) := by
  simp only [art73Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff,
    factNot_eq_established_iff, factNot_eq_negated_iff, and_self]

/-! ## 第74条：视听资料辨伪与结合其他证据审查 -/

/-- 第74条核验输入。 -/
@[legal_model] structure Art74Facts where
  authenticityVerified : FactStatus
  corroboratedWithOtherCaseEvidence : FactStatus

/-- 第74条：视听资料应当辨别真伪并结合本案其他证据审查确定能否作为定案根据。 -/
@[legal_model] def art74Model : LegalModel (Art74Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 74, "1"⟩,
      "人民法院对视听资料，应当辨别真伪，并结合本案的其他证据，审查确定能否作为认定事实的根据。"⟩)
    "视听资料须经辨别真伪且结合本案其他证据综合审查，方可作为认定事实的根据。"
    "两项前置审查均须满足，缺一即不得采信。"
    (fun f => f.authenticityVerified.and f.corroboratedWithOtherCaseEvidence)
    (externalFacts := ["视听资料是否经辨别真伪、是否结合本案其他证据审查确认。"])

/-- 第74条全称充要定理。 -/
theorem art74_audiovisual_verification_iff (f : Art74Facts) :
    (art74Model.expected f = .established ↔
      f.authenticityVerified = .established ∧ f.corroboratedWithOtherCaseEvidence = .established) ∧
    (art74Model.expected f = .negated ↔
      f.authenticityVerified = .negated ∨ f.corroboratedWithOtherCaseEvidence = .negated) := by
  simp only [art74Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-! ## 第75条：作证义务与不能正确表达意思者无作证资格 -/

/-- 第75条核验输入。 -/
@[legal_model] structure Art75Facts where
  knowsCaseFacts : FactStatus
  canExpressWillProperly : FactStatus

/-- 第75条双轨输出：具备作证资格、负有出庭作证义务。 -/
@[legal_model] structure Art75Result where
  qualifiedToTestify : FactStatus
  obligatedToTestifyInCourt : FactStatus
  deriving DecidableEq, Repr

/-- 第75条：知道案情的单位和个人负出庭作证义务，但不能正确表达意思的人不能作证。 -/
@[legal_model] def art75Model : LegalModel (Art75Facts → Art75Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 75, "1"⟩,
      "凡是知道案件情况的单位和个人，都有义务出庭作证。有关单位的负责人应当支持证人作证。"⟩)
    "不能正确表达意思的人不具备证人资格；具备正确表达意思能力且知道案件情况的单位和个人负有出庭作证义务。"
    "自然人是否能够正确表达意思以审理时客观认知表达能力为准。"
    (fun f =>
      { qualifiedToTestify := f.canExpressWillProperly
        obligatedToTestifyInCourt := f.knowsCaseFacts.and f.canExpressWillProperly })
    (supporting := [.related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 75, "2"⟩, "不能正确表达意思的人，不能作证。"⟩)
      "第75条第2款无作证能力排除"])
    (externalFacts := ["主体是否知道案件情况、是否能够正确表达意思。"])

/-- 第75条全称双轨充要定理。 -/
theorem art75_witness_duty_and_capacity_iff (f : Art75Facts) :
    ((art75Model.expected f).qualifiedToTestify = .established ↔ f.canExpressWillProperly = .established) ∧
    ((art75Model.expected f).qualifiedToTestify = .negated ↔ f.canExpressWillProperly = .negated) ∧
    ((art75Model.expected f).obligatedToTestifyInCourt = .established ↔
      f.knowsCaseFacts = .established ∧ f.canExpressWillProperly = .established) ∧
    ((art75Model.expected f).obligatedToTestifyInCourt = .negated ↔
      f.knowsCaseFacts = .negated ∨ f.canExpressWillProperly = .negated) := by
  simp only [art75Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-! ## 第76条：证人经通知出庭及四类经许可替代作证方式 -/

/-- 第76条明列的四类证人不能出庭的正当替代情形。 -/
@[legal_model, legal_non_action] inductive Art76AlternativeExcuse where
  | healthReason
  | remoteLocationOrTransportInconvenience
  | forceMajeureSuchAsNaturalDisaster
  | otherJustifiableReason
  deriving DecidableEq, Repr

/-- 第76条证人替代出庭四类情形清单。 -/
@[legal_model] def art76Excuses : LegalModel (List Art76AlternativeExcuse) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 76, "1"⟩,
      "经人民法院通知，证人应当出庭作证。有下列情形之一的，经人民法院许可，可以通过书面证言、视听传输技术或者视听资料等方式作证：\n\n（一）因健康原因不能出庭的；\n\n（二）因路途遥远，交通不便不能出庭的；\n\n（三）因自然灾害等不可抗力不能出庭的；\n\n（四）其他有正当理由不能出庭的。"⟩)
    "经法院通知证人原则应出庭；具备四项事由之一并经人民法院许可，方可通过书面证言、视听传输技术或视听资料等方式作证。"
    "法院许可与四项事由之一须同时成立。"
    [.healthReason, .remoteLocationOrTransportInconvenience,
      .forceMajeureSuchAsNaturalDisaster, .otherJustifiableReason]

/-- 第76条证人替代出庭事由原文词项映射。 -/
@[legal_model] def art76ExcusesMapping : LegalModel.EnumerationMapping art76Excuses :=
  art76Excuses.mapAtoms [
    ("因健康原因不能出庭的", .healthReason),
    ("因路途遥远，交通不便不能出庭的", .remoteLocationOrTransportInconvenience),
    ("因自然灾害等不可抗力不能出庭的", .forceMajeureSuchAsNaturalDisaster),
    ("其他有正当理由不能出庭的", .otherJustifiableReason)
  ]

/-- 第76条核验输入。 -/
@[legal_model] structure Art76Facts where
  notifiedByCourt : FactStatus
  excusePresent : Art76AlternativeExcuse → FactStatus
  courtPermittedAlternativeMode : FactStatus

/-- 第76条双轨输出：触发应当出庭义务、允许采取替代方式作证。 -/
@[legal_model] structure Art76Result where
  mustAppearUnlessExcused : FactStatus
  alternativeTestimonyPermitted : FactStatus
  deriving DecidableEq, Repr

/-- 第76条：证人出庭原则与四类法定事由经法院许可替代作证规则。 -/
@[legal_model] def art76Model : LegalModel (Art76Facts → Art76Result) :=
  art76Excuses.withExpected
    (fun f =>
      let altOk :=
        (factAny (art76Excuses.expected.map f.excusePresent)).and f.courtPermittedAlternativeMode
      { mustAppearUnlessExcused := f.notifiedByCourt.and altOk.not
        alternativeTestimonyPermitted := f.notifiedByCourt.and altOk })
    (conclusion := "经法院通知后，替代作证须同时满足四项事由之一及法院许可；未获许可或无正当免出庭事由者仍应出庭。")

/-- 第76条全称双轨充要定理。 -/
theorem art76_witness_appearance_and_alternatives_iff (f : Art76Facts) :
    ((art76Model.expected f).alternativeTestimonyPermitted = .established ↔
      f.notifiedByCourt = .established ∧
      (∃ e : Art76AlternativeExcuse, f.excusePresent e = .established) ∧
      f.courtPermittedAlternativeMode = .established) ∧
    ((art76Model.expected f).alternativeTestimonyPermitted = .negated ↔
      f.notifiedByCourt = .negated ∨
      (∀ e : Art76AlternativeExcuse, f.excusePresent e = .negated) ∨
      f.courtPermittedAlternativeMode = .negated) ∧
    ((art76Model.expected f).mustAppearUnlessExcused = .established ↔
      f.notifiedByCourt = .established ∧
      ((∀ e : Art76AlternativeExcuse, f.excusePresent e = .negated) ∨
        f.courtPermittedAlternativeMode = .negated)) ∧
    ((art76Model.expected f).mustAppearUnlessExcused = .negated ↔
      f.notifiedByCourt = .negated ∨
      ((∃ e : Art76AlternativeExcuse, f.excusePresent e = .established) ∧
        f.courtPermittedAlternativeMode = .established)) := by
  have hEst :
      factAny (art76Excuses.expected.map f.excusePresent) = .established ↔
      ∃ e : Art76AlternativeExcuse, f.excusePresent e = .established := by
    simp only [art76Excuses, LegalModel.literal, factAny_eq_established_iff,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨_, ⟨e, _, rfl⟩, he⟩; exact ⟨e, he⟩
    · rintro ⟨e, he⟩; exact ⟨_, ⟨e, by cases e <;> simp, rfl⟩, he⟩
  have hNeg :
      factAny (art76Excuses.expected.map f.excusePresent) = .negated ↔
      ∀ e : Art76AlternativeExcuse, f.excusePresent e = .negated := by
    simp only [art76Excuses, LegalModel.literal, factAny_eq_negated_iff,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h e; exact h _ ⟨e, by cases e <;> simp, rfl⟩
    · rintro h _ ⟨e, _, rfl⟩; exact h e
  simp only [art76Model, LegalModel.withExpected, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factNot_eq_established_iff, factNot_eq_negated_iff,
    hEst, hNeg, and_self]

/-! ## 第77条：证人出庭必要费用与误工损失负担及先行垫付 -/

/-- 第77条核验输入。 -/
@[legal_model] structure Art77Facts where
  witnessIncurredNecessaryExpenseOrLostWages : FactStatus
  partyRequestedWitness : FactStatus
  courtNotifiedWithoutPartyRequest : FactStatus

/-- 第77条三轨输出：由败诉一方最终负担、由申请当事人先行垫付、由人民法院先行垫付。 -/
@[legal_model] structure Art77Result where
  losingPartyFinallyBears : FactStatus
  requestingPartyAdvances : FactStatus
  courtAdvances : FactStatus
  deriving DecidableEq, Repr

/-- 第77条：证人出庭交通/住宿/就餐及误工损失由败诉方负担，按申请主体区分当事人垫付或法院垫付。 -/
@[legal_model] def art77Model : LegalModel (Art77Facts → Art77Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 77, "1"⟩,
      "证人因履行出庭作证义务而支出的交通、住宿、就餐等必要费用以及误工损失，由败诉一方当事人负担。当事人申请证人作证的，由该当事人先行垫付；当事人没有申请，人民法院通知证人作证的，由人民法院先行垫付。"⟩)
    "证人出庭必要费用与误工损失最终由败诉一方负担；先行垫付依是否由当事人申请严格二分为申请当事人垫付或人民法院垫付。"
    "严格区分最终负担主体与先行垫付主体，防止将垫付义务混同为最终负担。"
    (fun f =>
      { losingPartyFinallyBears := f.witnessIncurredNecessaryExpenseOrLostWages
        requestingPartyAdvances :=
          f.witnessIncurredNecessaryExpenseOrLostWages.and f.partyRequestedWitness
        courtAdvances :=
          f.witnessIncurredNecessaryExpenseOrLostWages.and
            (f.partyRequestedWitness.not.and f.courtNotifiedWithoutPartyRequest) })
    (externalFacts := ["证人是否支出必要出庭费用或误工损失、是否系当事人申请作证、是否系法院依职权通知。"])

/-- 第77条全称三轨充要定理。 -/
theorem art77_witness_expenses_iff (f : Art77Facts) :
    ((art77Model.expected f).losingPartyFinallyBears = .established ↔
      f.witnessIncurredNecessaryExpenseOrLostWages = .established) ∧
    ((art77Model.expected f).losingPartyFinallyBears = .negated ↔
      f.witnessIncurredNecessaryExpenseOrLostWages = .negated) ∧
    ((art77Model.expected f).requestingPartyAdvances = .established ↔
      f.witnessIncurredNecessaryExpenseOrLostWages = .established ∧ f.partyRequestedWitness = .established) ∧
    ((art77Model.expected f).requestingPartyAdvances = .negated ↔
      f.witnessIncurredNecessaryExpenseOrLostWages = .negated ∨ f.partyRequestedWitness = .negated) ∧
    ((art77Model.expected f).courtAdvances = .established ↔
      f.witnessIncurredNecessaryExpenseOrLostWages = .established ∧
      f.partyRequestedWitness = .negated ∧
      f.courtNotifiedWithoutPartyRequest = .established) ∧
    ((art77Model.expected f).courtAdvances = .negated ↔
      f.witnessIncurredNecessaryExpenseOrLostWages = .negated ∨
      f.partyRequestedWitness = .established ∨
      f.courtNotifiedWithoutPartyRequest = .negated) := by
  simp only [art77Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factNot_eq_established_iff, factNot_eq_negated_iff, and_self]

/-! ## 第78条：当事人陈述审查与拒绝陈述不阻断事实认定 -/

/-- 第78条核验输入。 -/
@[legal_model] structure Art78Facts where
  corroboratedWithOtherCaseEvidence : FactStatus
  partyRefusesToMakeStatement : FactStatus
  otherEvidenceSufficient : FactStatus

/-- 第78条双轨输出：当事人陈述可作为认定事实根据、法院仍可依其他证据认定案件事实。 -/
@[legal_model] structure Art78Result where
  statementAdmissibleWithCorroboration : FactStatus
  factFindingNotBlockedByRefusal : FactStatus
  deriving DecidableEq, Repr

/-- 第78条：当事人陈述须结合其他证据审查；当事人拒绝陈述不影响法院根据证据认定事实。 -/
@[legal_model] def art78Model : LegalModel (Art78Facts → Art78Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 78, "1"⟩,
      "人民法院对当事人的陈述，应当结合本案的其他证据，审查确定能否作为认定事实的根据。"⟩)
    "当事人陈述结合其他证据审查后方可定案；当事人拒绝陈述不阻断法院根据在案证据认定案件事实。"
    "即使 `partyRefusesToMakeStatement = .established`，只要 `otherEvidenceSufficient` 成立，事实认定即不受影响。"
    (fun f =>
      { statementAdmissibleWithCorroboration :=
          f.partyRefusesToMakeStatement.not.and f.corroboratedWithOtherCaseEvidence
        factFindingNotBlockedByRefusal := f.otherEvidenceSufficient })
    (supporting := [.related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 78, "2"⟩,
      "当事人拒绝陈述的，不影响人民法院根据证据认定案件事实。"⟩)
      "第78条第2款当事人拒绝陈述不阻断认定事实"])
    (externalFacts := ["当事人陈述是否结合其他证据审查确认、当事人是否拒绝陈述、在案证据是否足以认定事实。"])

/-- 第78条全称双轨充要定理。 -/
theorem art78_party_statement_and_refusal_iff (f : Art78Facts) :
    ((art78Model.expected f).statementAdmissibleWithCorroboration = .established ↔
      f.partyRefusesToMakeStatement = .negated ∧ f.corroboratedWithOtherCaseEvidence = .established) ∧
    ((art78Model.expected f).statementAdmissibleWithCorroboration = .negated ↔
      f.partyRefusesToMakeStatement = .established ∨ f.corroboratedWithOtherCaseEvidence = .negated) ∧
    ((art78Model.expected f).factFindingNotBlockedByRefusal = .established ↔
      f.otherEvidenceSufficient = .established) ∧
    ((art78Model.expected f).factFindingNotBlockedByRefusal = .negated ↔
      f.otherEvidenceSufficient = .negated) := by
  simp only [art78Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factNot_eq_established_iff, factNot_eq_negated_iff, and_self]

/-! ## 第79条：专门性问题鉴定人协商选定、指定与法院依职权委托 -/

/-- 第79条核验输入。 -/
@[legal_model] structure Art79Facts where
  specializedFactIssuePresent : FactStatus
  partyAppliedForAppraisal : FactStatus
  partiesAgreedQualifiedAppraiser : FactStatus
  courtDesignatedQualifiedAppraiser : FactStatus
  courtDeemsAppraisalNeededExOfficio : FactStatus

/-- 第79条三轨输出：双方协商选定有效、协商不成由法院指定有效、未申请时法院应当委托具备资格的鉴定人。 -/
@[legal_model] structure Art79Result where
  partyAgreedAppraiserValid : FactStatus
  courtDesignatedAppraiserValid : FactStatus
  courtMustCommissionExOfficio : FactStatus
  deriving DecidableEq, Repr

/-- 第79条：鉴定人选定顺位（先协商、不成再指定）与当事人未申请时法院依职权委托具备资格的鉴定人。 -/
@[legal_model] def art79Model : LegalModel (Art79Facts → Art79Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 79, "1"⟩,
      "当事人可以就查明事实的专门性问题向人民法院申请鉴定。当事人申请鉴定的，由双方当事人协商确定具备资格的鉴定人；协商不成的，由人民法院指定。"⟩)
    "当事人申请鉴定的，优先由双方协商确定具备资格的鉴定人，协商不成由法院指定；当事人未申请但法院认为专门性问题需要鉴定的，应当委托具备资格的鉴定人。"
    "三个输出分量覆盖协商选定、法院指定与依职权委托三条路径。"
    (fun f =>
      { partyAgreedAppraiserValid :=
          f.specializedFactIssuePresent.and
            (f.partyAppliedForAppraisal.and f.partiesAgreedQualifiedAppraiser)
        courtDesignatedAppraiserValid :=
          f.specializedFactIssuePresent.and
            (f.partyAppliedForAppraisal.and
              (f.partiesAgreedQualifiedAppraiser.not.and f.courtDesignatedQualifiedAppraiser))
        courtMustCommissionExOfficio :=
          f.specializedFactIssuePresent.and
            (f.partyAppliedForAppraisal.not.and f.courtDeemsAppraisalNeededExOfficio) })
    (supporting := [.related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 79, "2"⟩,
      "当事人未申请鉴定，人民法院对专门性问题认为需要鉴定的，应当委托具备资格的鉴定人进行鉴定。"⟩)
      "第79条第2款法院依职权委托鉴定"])
    (externalFacts := ["是否存在查明事实的专门性问题、当事人是否申请、双方是否协商一致选定、法院是否指定以及法院是否认为需依职权鉴定。"])

/-- 第79条全称三轨充要定理。 -/
theorem art79_appraisal_selection_iff (f : Art79Facts) :
    ((art79Model.expected f).partyAgreedAppraiserValid = .established ↔
      f.specializedFactIssuePresent = .established ∧
      f.partyAppliedForAppraisal = .established ∧
      f.partiesAgreedQualifiedAppraiser = .established) ∧
    ((art79Model.expected f).partyAgreedAppraiserValid = .negated ↔
      f.specializedFactIssuePresent = .negated ∨
      f.partyAppliedForAppraisal = .negated ∨
      f.partiesAgreedQualifiedAppraiser = .negated) ∧
    ((art79Model.expected f).courtDesignatedAppraiserValid = .established ↔
      f.specializedFactIssuePresent = .established ∧
      f.partyAppliedForAppraisal = .established ∧
      f.partiesAgreedQualifiedAppraiser = .negated ∧
      f.courtDesignatedQualifiedAppraiser = .established) ∧
    ((art79Model.expected f).courtDesignatedAppraiserValid = .negated ↔
      f.specializedFactIssuePresent = .negated ∨
      f.partyAppliedForAppraisal = .negated ∨
      f.partiesAgreedQualifiedAppraiser = .established ∨
      f.courtDesignatedQualifiedAppraiser = .negated) ∧
    ((art79Model.expected f).courtMustCommissionExOfficio = .established ↔
      f.specializedFactIssuePresent = .established ∧
      f.partyAppliedForAppraisal = .negated ∧
      f.courtDeemsAppraisalNeededExOfficio = .established) ∧
    ((art79Model.expected f).courtMustCommissionExOfficio = .negated ↔
      f.specializedFactIssuePresent = .negated ∨
      f.partyAppliedForAppraisal = .established ∨
      f.courtDeemsAppraisalNeededExOfficio = .negated) := by
  simp only [art79Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factNot_eq_established_iff, factNot_eq_negated_iff, and_self]

/-! ## 第80条：鉴定人了解材料与书面签章鉴定意见 -/

/-- 第80条核验输入。 -/
@[legal_model] structure Art80Facts where
  isAppointedAppraiser : FactStatus
  inquiryNecessary : FactStatus
  writtenOpinionSubmitted : FactStatus
  signedOrSealedOnOpinion : FactStatus

/-- 第80条三轨输出：有权了解所需案件材料、必要时可询问当事人证人、书面鉴定意见形式合规。 -/
@[legal_model] structure Art80Result where
  mayAccessNeededCaseMaterials : FactStatus
  mayInquirePartiesAndWitnesses : FactStatus
  writtenOpinionFormCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第80条：鉴定人阅卷权、必要询问权及书面鉴定意见签名或盖章形式要求。 -/
@[legal_model] def art80Model : LegalModel (Art80Facts → Art80Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 80, "2"⟩, "鉴定人应当提出书面鉴定意见，在鉴定书上签名或者盖章。"⟩)
    "鉴定人有权了解鉴定所需案件材料、必要时询问当事人及证人，且必须出具经签名或盖章的书面鉴定意见。"
    "缺少书面形式或缺少签名盖章均导致鉴定意见形式不合规。"
    (fun f =>
      { mayAccessNeededCaseMaterials := f.isAppointedAppraiser
        mayInquirePartiesAndWitnesses := f.isAppointedAppraiser.and f.inquiryNecessary
        writtenOpinionFormCompliant := f.writtenOpinionSubmitted.and f.signedOrSealedOnOpinion })
    (supporting := [.related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 80, "1"⟩,
      "鉴定人有权了解进行鉴定所需要的案件材料，必要时可以询问当事人、证人。"⟩)
      "第80条第1款鉴定人了解案件材料及必要时询问"])
    (externalFacts := ["是否系受委鉴定人、询问是否必要、是否提出书面意见及是否签名或盖章。"])

/-- 第80条全称三轨充要定理。 -/
theorem art80_appraiser_rights_and_form_iff (f : Art80Facts) :
    ((art80Model.expected f).mayAccessNeededCaseMaterials = .established ↔
      f.isAppointedAppraiser = .established) ∧
    ((art80Model.expected f).mayAccessNeededCaseMaterials = .negated ↔
      f.isAppointedAppraiser = .negated) ∧
    ((art80Model.expected f).mayInquirePartiesAndWitnesses = .established ↔
      f.isAppointedAppraiser = .established ∧ f.inquiryNecessary = .established) ∧
    ((art80Model.expected f).mayInquirePartiesAndWitnesses = .negated ↔
      f.isAppointedAppraiser = .negated ∨ f.inquiryNecessary = .negated) ∧
    ((art80Model.expected f).writtenOpinionFormCompliant = .established ↔
      f.writtenOpinionSubmitted = .established ∧ f.signedOrSealedOnOpinion = .established) ∧
    ((art80Model.expected f).writtenOpinionFormCompliant = .negated ↔
      f.writtenOpinionSubmitted = .negated ∨ f.signedOrSealedOnOpinion = .negated) := by
  simp only [art80Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-! ## 第81条：鉴定人出庭义务与拒不出庭双刚性后果 -/

/-- 第81条核验输入。 -/
@[legal_model] structure Art81Facts where
  partyObjectsToOpinion : FactStatus
  courtDeemsAppearanceNecessary : FactStatus
  courtNotifiedAppraiser : FactStatus
  appraiserRefusedToAppear : FactStatus

/-- 第81条三轨输出：鉴定人应当出庭作证、鉴定意见绝对排除不得作为定案根据、缴费当事人可要求返还鉴定费用。 -/
@[legal_model] structure Art81Result where
  appraiserMustAppear : FactStatus
  opinionInadmissibleAsBasis : FactStatus
  payingPartyMayDemandFeeRefund : FactStatus
  deriving DecidableEq, Repr

/-- 第81条：当事人有异议或法院认为必要时鉴定人须出庭；经通知拒不出庭则鉴定意见不得采信且缴费方有权要求退费。 -/
@[legal_model] def art81Model : LegalModel (Art81Facts → Art81Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 81, "1"⟩,
      "当事人对鉴定意见有异议或者人民法院认为鉴定人有必要出庭的，鉴定人应当出庭作证。经人民法院通知，鉴定人拒不出庭作证的，鉴定意见不得作为认定事实的根据；支付鉴定费用的当事人可以要求返还鉴定费用。"⟩)
    "有异议或法院认为必要即触发鉴定人出庭义务；经通知拒不出庭同时触发排除鉴定意见与返还鉴定费用两项刚性法律后果。"
    "两项刚性后果均以经法院通知且鉴定人拒不出庭为共同前提。"
    (fun f =>
      let refusalConsequence := f.courtNotifiedAppraiser.and f.appraiserRefusedToAppear
      { appraiserMustAppear := f.partyObjectsToOpinion.or f.courtDeemsAppearanceNecessary
        opinionInadmissibleAsBasis := refusalConsequence
        payingPartyMayDemandFeeRefund := refusalConsequence })
    (externalFacts := ["当事人是否提出异议、法院是否认为有必要出庭、是否经法院通知以及鉴定人是否拒不出庭。"])

/-- 第81条全称三轨充要定理。 -/
theorem art81_appraiser_appearance_and_refusal_iff (f : Art81Facts) :
    ((art81Model.expected f).appraiserMustAppear = .established ↔
      f.partyObjectsToOpinion = .established ∨ f.courtDeemsAppearanceNecessary = .established) ∧
    ((art81Model.expected f).appraiserMustAppear = .negated ↔
      f.partyObjectsToOpinion = .negated ∧ f.courtDeemsAppearanceNecessary = .negated) ∧
    ((art81Model.expected f).opinionInadmissibleAsBasis = .established ↔
      f.courtNotifiedAppraiser = .established ∧ f.appraiserRefusedToAppear = .established) ∧
    ((art81Model.expected f).opinionInadmissibleAsBasis = .negated ↔
      f.courtNotifiedAppraiser = .negated ∨ f.appraiserRefusedToAppear = .negated) ∧
    ((art81Model.expected f).payingPartyMayDemandFeeRefund = .established ↔
      f.courtNotifiedAppraiser = .established ∧ f.appraiserRefusedToAppear = .established) ∧
    ((art81Model.expected f).payingPartyMayDemandFeeRefund = .negated ↔
      f.courtNotifiedAppraiser = .negated ∨ f.appraiserRefusedToAppear = .negated) := by
  simp only [art81Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff, and_self]

/-! ## 第82条：申请有专门知识的人出庭提出意见 -/

/-- 第82条核验输入。 -/
@[legal_model] structure Art82Facts where
  partyApplied : FactStatus
  personHasSpecializedKnowledge : FactStatus
  addressesAppraisalOpinion : FactStatus
  addressesSpecializedQuestion : FactStatus

/-- 第82条：当事人可申请法院通知有专门知识的人出庭，就鉴定意见或专业问题提出意见。 -/
@[legal_model] def art82Model : LegalModel (Art82Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 82, "1"⟩,
      "当事人可以申请人民法院通知有专门知识的人出庭，就鉴定人作出的鉴定意见或者专业问题提出意见。"⟩)
    "经当事人申请、受邀人具备专门知识且意见针对鉴定意见或专业问题时，可申请法院通知其出庭发表意见。"
    "是否准许通知及人数限制由司法解释进一步细化。"
    (fun f =>
      f.partyApplied.and
        (f.personHasSpecializedKnowledge.and
          (f.addressesAppraisalOpinion.or f.addressesSpecializedQuestion)))
    (externalFacts := ["当事人是否提出申请、拟出庭人是否具有专门知识及是否针对鉴定意见或专业问题。"])

/-- 第82条全称充要定理。 -/
theorem art82_expert_assistant_iff (f : Art82Facts) :
    (art82Model.expected f = .established ↔
      f.partyApplied = .established ∧
      f.personHasSpecializedKnowledge = .established ∧
      (f.addressesAppraisalOpinion = .established ∨ f.addressesSpecializedQuestion = .established)) ∧
    (art82Model.expected f = .negated ↔
      f.partyApplied = .negated ∨
      f.personHasSpecializedKnowledge = .negated ∨
      (f.addressesAppraisalOpinion = .negated ∧ f.addressesSpecializedQuestion = .negated)) := by
  simp only [art82Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff, and_self]

/-! ## 第83条：勘验物证或现场的程序要件与笔录签章 -/

/-- 第83条核验输入。 -/
@[legal_model] structure Art83Facts where
  inspectorShowedCourtCredentials : FactStatus
  invitedLocalGrassrootsOrUnitRep : FactStatus
  partyOrAdultFamilyRefusedToAttend : FactStatus
  notifiedUnitOrPersonAssists : FactStatus
  recordPreparedAndSignedOrSealed : FactStatus

/-- 第83条三轨输出：现场勘验启动程序合规（拒不到场不阻断）、受通知单位/个人协助义务合规、勘验笔录制作签章合规。 -/
@[legal_model] structure Art83Result where
  inspectionProcedureValid : FactStatus
  siteProtectionAssistanceMet : FactStatus
  inspectionRecordCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第83条：勘验出示证件与邀请基层/单位代表、当事人或成年家属拒不到场不影响勘验、协助保护现场及制作签章笔录。 -/
@[legal_model] def art83Model : LegalModel (Art83Facts → Art83Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 83, "1"⟩,
      "勘验物证或者现场，勘验人必须出示人民法院的证件，并邀请当地基层组织或者当事人所在单位派人参加。当事人或者当事人的成年家属应当到场，拒不到场的，不影响勘验的进行。"⟩)
    "勘验人出示法院证件并邀请当地基层组织或当事人所在单位派人参加即满足启动程序要件，当事人或其成年家属拒不到场不影响勘验进行；有关单位和个人负保护现场与协助勘验义务；勘验笔录须由勘验人、当事人和被邀参加人签名或盖章。"
    "`partyOrAdultFamilyRefusedToAttend` 不阻断 `inspectionProcedureValid`。"
    (fun f =>
      { inspectionProcedureValid :=
          f.inspectorShowedCourtCredentials.and f.invitedLocalGrassrootsOrUnitRep
        siteProtectionAssistanceMet := f.notifiedUnitOrPersonAssists
        inspectionRecordCompliant := f.recordPreparedAndSignedOrSealed })
    (supporting := [
      .related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 83, "2"⟩,
        "有关单位和个人根据人民法院的通知，有义务保护现场，协助勘验工作。"⟩)
        "第83条第2款现场保护与协助勘验义务",
      .related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 83, "3"⟩,
        "勘验人应当将勘验情况和结果制作笔录，由勘验人、当事人和被邀参加人签名或者盖章。"⟩)
        "第83条第3款勘验笔录制作与签章"
    ])
    (externalFacts := ["勘验人是否出示证件、是否邀请当地基层组织或当事人所在单位代表、单位个人协助及笔录签章状态。"])

/-- 第83条全称三轨充要定理（显式证出当事人拒不到场不影响勘验程序有效）。 -/
theorem art83_inspection_procedure_iff (f : Art83Facts) :
    ((art83Model.expected f).inspectionProcedureValid = .established ↔
      f.inspectorShowedCourtCredentials = .established ∧ f.invitedLocalGrassrootsOrUnitRep = .established) ∧
    ((art83Model.expected f).inspectionProcedureValid = .negated ↔
      f.inspectorShowedCourtCredentials = .negated ∨ f.invitedLocalGrassrootsOrUnitRep = .negated) ∧
    ((art83Model.expected f).siteProtectionAssistanceMet = .established ↔
      f.notifiedUnitOrPersonAssists = .established) ∧
    ((art83Model.expected f).siteProtectionAssistanceMet = .negated ↔
      f.notifiedUnitOrPersonAssists = .negated) ∧
    ((art83Model.expected f).inspectionRecordCompliant = .established ↔
      f.recordPreparedAndSignedOrSealed = .established) ∧
    ((art83Model.expected f).inspectionRecordCompliant = .negated ↔
      f.recordPreparedAndSignedOrSealed = .negated) := by
  simp only [art83Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-! ## 第84条：诉中证据保全与诉前紧急证据保全 -/

/-- 第84条核验输入。 -/
@[legal_model] structure Art84Facts where
  evidenceMayBeLost : FactStatus
  evidenceHardToObtainLater : FactStatus
  inLitigationStage : FactStatus
  partyAppliedOrCourtExOfficio : FactStatus
  urgentCircumstance : FactStatus
  beforeSuitOrArbitrationByInterestedParty : FactStatus
  courtAtEvidenceLocation : FactStatus
  courtAtRespondentDomicile : FactStatus
  courtHasCaseJurisdiction : FactStatus

/-- 第84条双轨输出：诉中证据保全适格、诉前紧急证据保全适格（三选一管辖法院）。 -/
@[legal_model] structure Art84Result where
  inLitigationPreservationEligible : FactStatus
  preActionPreservationEligible : FactStatus
  deriving DecidableEq, Repr

/-- 第84条：诉中证据保全（当事人申请或法院主动）与诉前紧急证据保全（三类管辖法院之一）。 -/
@[legal_model] def art84Model : LegalModel (Art84Facts → Art84Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 84, "1"⟩,
      "在证据可能灭失或者以后难以取得的情况下，当事人可以在诉讼过程中向人民法院申请保全证据，人民法院也可以主动采取保全措施。"⟩)
    "证据可能灭失或以后难以取得时，诉讼中可依申请或法院主动保全；诉前或仲裁前须额外满足情况紧急、利害关系人申请及向证据所在地、被申请人住所地或对案件有管辖权法院之一提出。"
    "证据保全的其他程序依第84条第3款参照适用第九章保全的有关规定。"
    (fun f =>
      let risk := f.evidenceMayBeLost.or f.evidenceHardToObtainLater
      let preForum :=
        f.courtAtEvidenceLocation.or (f.courtAtRespondentDomicile.or f.courtHasCaseJurisdiction)
      { inLitigationPreservationEligible :=
          risk.and (f.inLitigationStage.and f.partyAppliedOrCourtExOfficio)
        preActionPreservationEligible :=
          risk.and (f.urgentCircumstance.and (f.beforeSuitOrArbitrationByInterestedParty.and preForum)) })
    (supporting := [
      .related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 84, "2"⟩,
        "因情况紧急，在证据可能灭失或者以后难以取得的情况下，利害关系人可以在提起诉讼或者申请仲裁前向证据所在地、被申请人住所地或者对案件有管辖权的人民法院申请保全证据。"⟩)
        "第84条第2款诉前/仲裁前紧急证据保全",
      .related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 84, "3"⟩, "证据保全的其他程序，参照适用本法第九章保全的有关规定。"⟩)
        "第84条第3款参照适用第九章保全规定"
    ])
    (externalFacts := ["证据灭失或难以取得风险、是否诉讼中/诉前、是否情况紧急以及受案法院连结点。"])

/-- 第84条全称双轨充要定理。 -/
theorem art84_evidence_preservation_iff (f : Art84Facts) :
    ((art84Model.expected f).inLitigationPreservationEligible = .established ↔
      (f.evidenceMayBeLost = .established ∨ f.evidenceHardToObtainLater = .established) ∧
      f.inLitigationStage = .established ∧
      f.partyAppliedOrCourtExOfficio = .established) ∧
    ((art84Model.expected f).inLitigationPreservationEligible = .negated ↔
      (f.evidenceMayBeLost = .negated ∧ f.evidenceHardToObtainLater = .negated) ∨
      f.inLitigationStage = .negated ∨
      f.partyAppliedOrCourtExOfficio = .negated) ∧
    ((art84Model.expected f).preActionPreservationEligible = .established ↔
      (f.evidenceMayBeLost = .established ∨ f.evidenceHardToObtainLater = .established) ∧
      f.urgentCircumstance = .established ∧
      f.beforeSuitOrArbitrationByInterestedParty = .established ∧
      (f.courtAtEvidenceLocation = .established ∨
        f.courtAtRespondentDomicile = .established ∨
        f.courtHasCaseJurisdiction = .established)) ∧
    ((art84Model.expected f).preActionPreservationEligible = .negated ↔
      (f.evidenceMayBeLost = .negated ∧ f.evidenceHardToObtainLater = .negated) ∨
      f.urgentCircumstance = .negated ∨
      f.beforeSuitOrArbitrationByInterestedParty = .negated ∨
      (f.courtAtEvidenceLocation = .negated ∧
        f.courtAtRespondentDomicile = .negated ∧
        f.courtHasCaseJurisdiction = .negated)) := by
  simp only [art84Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff, and_self]

end CnLaw.Semantics.Procedural.CivilProcedurePart1.Evidence
