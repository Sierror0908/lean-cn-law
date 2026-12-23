import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Procedural.CivilProcedurePart1.GeneralPrinciples

/-!
# 《中华人民共和国民事诉讼法》第九章保全和先予执行、第十章强制措施与第十一章诉讼费用（第105—121条）

- 官方法源：《中华人民共和国民事诉讼法》（2023年修正，2024年1月1日施行，`cn_09_003`）。
- 覆盖范围：
  - 第九章 保全和先予执行（第105—111条；第103、104条诉中/诉前保全及48小时裁定已由既有模块 `CivilProcedure.OrdinaryTrial` 覆盖，本文件不重复建模或登记）；
  - 第十章 对妨害民事诉讼的强制措施（第112—120条）：拘传两传票门槛、扰乱法庭秩序、六类妨害诉讼行为与单位双罚、虚假诉讼（恶意串通与单方捏造）、恶意逃避执行、四类拒不协助执行单位制裁、第118条整数分罚款上限/区间与十五日拘留及双候选解释分歧、院长批准与上一级法院一次复议、强制措施法院专属与禁止私力扣押拘禁；
  - 第十一章 诉讼费用（第121条）：受理费与财产案件其他费用及缓减免交。
- 共计 17 条；第118条全部金额统一采用精确整数“分”（`Nat` fen，1 元 = 100 分），杜绝浮点误差。
-/

namespace CnLaw.Semantics.Procedural.CivilProcedurePart1.PreservationCoercionAndFees

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.Interpretation
open CnLaw.Semantics.Procedural.CivilProcedurePart1.GeneralPrinciples

/-! ## 第九章 保全和先予执行（第105—111条；第103—104条由既有模块覆盖） -/

/-- 第105条核验输入：保全范围限制。 -/
@[legal_model] structure Art105Facts where
  withinClaimScope : FactStatus
  propertyRelatedToCase : FactStatus

/-- 第105条：保全限于请求的范围，或者与本案有关的财物。 -/
@[legal_model] def art105Model : LegalModel (Art105Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 105, "1"⟩, "保全限于请求的范围，或者与本案有关的财物。"⟩)
    "合法保全范围须处于诉讼请求范围之内，或限于与本案有关的财物。"
    "超标的额或与本案无关财物的保全违背本条限度要求。"
    (fun f => f.withinClaimScope.or f.propertyRelatedToCase)
    (externalFacts := ["保全标的价值是否限于请求范围、保全财物是否与本案有关。"])

/-- 第105条全称充要定理。 -/
theorem art105_preservation_scope_iff (f : Art105Facts) :
    (art105Model.expected f = .established ↔
      f.withinClaimScope = .established ∨ f.propertyRelatedToCase = .established) ∧
    (art105Model.expected f = .negated ↔
      f.withinClaimScope = .negated ∧ f.propertyRelatedToCase = .negated) := by
  simp only [art105Model, LegalModel.literal, factOr_eq_established_iff,
    factOr_eq_negated_iff, and_self]

/-- 第106条第1款明列的财产保全措施方法。 -/
@[legal_model, legal_non_action] inductive Art106Measure where
  | seizure
  | distraint
  | freezing
  | otherStatutoryMethod
  deriving DecidableEq, Repr

/-- 第106条财产保全方法清单。 -/
@[legal_model] def art106Measures : LegalModel (List Art106Measure) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 106, "1"⟩,
      "财产保全采取查封、扣押、冻结或者法律规定的其他方法。人民法院保全财产后，应当立即通知被保全财产的人。"⟩)
    "财产保全采用查封、扣押、冻结或其他法定方法，实施后须立即通知被保全财产的人；已被查封、冻结的财产禁止重复查封、冻结。"
    "第106条第2款轮候查封机制由执行司法解释补充，本条正文原则禁止重复查封、冻结。"
    [.seizure, .distraint, .freezing, .otherStatutoryMethod]

/-- 第106条财产保全方法原文词项映射。 -/
@[legal_model] def art106MeasuresMapping : LegalModel.EnumerationMapping art106Measures :=
  art106Measures.mapAtoms [
    ("查封", .seizure),
    ("扣押", .distraint),
    ("冻结", .freezing),
    ("法律规定的其他方法", .otherStatutoryMethod)
  ]

/-- 第106条核验输入。 -/
@[legal_model] structure Art106Facts where
  measureUsed : Art106Measure → FactStatus
  immediatelyNotifiedPropertyHolder : FactStatus
  alreadySeizedOrFrozen : FactStatus

/-- 第106条双轨输出：保全实施与立即通知合规、允许实施新的查封冻结（非重复）。 -/
@[legal_model] structure Art106Result where
  measureAndNoticeCompliant : FactStatus
  newSeizureOrFreezingPermitted : FactStatus
  deriving DecidableEq, Repr

/-- 第106条：法定保全措施与立即通知义务、以及禁止重复查封冻结规则。 -/
@[legal_model] def art106Model : LegalModel (Art106Facts → Art106Result) :=
  art106Measures.withExpected
    (fun f =>
      let hasMethod := factAny (art106Measures.expected.map f.measureUsed)
      { measureAndNoticeCompliant := hasMethod.and f.immediatelyNotifiedPropertyHolder
        newSeizureOrFreezingPermitted := hasMethod.and f.alreadySeizedOrFrozen.not })
    (conclusion := "实施保全须采法定方法并立即通知被保全财产的人；财产已被查封或冻结的禁止重复查封、冻结。")

/-- 第106条全称双轨充要定理。 -/
theorem art106_property_preservation_methods_iff (f : Art106Facts) :
    ((art106Model.expected f).measureAndNoticeCompliant = .established ↔
      (∃ m : Art106Measure, f.measureUsed m = .established) ∧
      f.immediatelyNotifiedPropertyHolder = .established) ∧
    ((art106Model.expected f).measureAndNoticeCompliant = .negated ↔
      (∀ m : Art106Measure, f.measureUsed m = .negated) ∨
      f.immediatelyNotifiedPropertyHolder = .negated) ∧
    ((art106Model.expected f).newSeizureOrFreezingPermitted = .established ↔
      (∃ m : Art106Measure, f.measureUsed m = .established) ∧
      f.alreadySeizedOrFrozen = .negated) ∧
    ((art106Model.expected f).newSeizureOrFreezingPermitted = .negated ↔
      (∀ m : Art106Measure, f.measureUsed m = .negated) ∨
      f.alreadySeizedOrFrozen = .established) := by
  have hEst :
      factAny (art106Measures.expected.map f.measureUsed) = .established ↔
      ∃ m : Art106Measure, f.measureUsed m = .established := by
    simp only [art106Measures, LegalModel.literal, factAny_eq_established_iff,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨_, ⟨m, _, rfl⟩, hm⟩; exact ⟨m, hm⟩
    · rintro ⟨m, hm⟩; exact ⟨_, ⟨m, by cases m <;> simp, rfl⟩, hm⟩
  have hNeg :
      factAny (art106Measures.expected.map f.measureUsed) = .negated ↔
      ∀ m : Art106Measure, f.measureUsed m = .negated := by
    simp only [art106Measures, LegalModel.literal, factAny_eq_negated_iff,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h m; exact h _ ⟨m, by cases m <;> simp, rfl⟩
    · rintro h _ ⟨m, _, rfl⟩; exact h m
  simp only [art106Model, LegalModel.withExpected, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factNot_eq_established_iff, factNot_eq_negated_iff,
    hEst, hNeg, and_self]

/-- 第107条核验输入：财产纠纷案件被申请人提供担保解除保全。 -/
@[legal_model] structure Art107Facts where
  isPropertyDisputeCase : FactStatus
  respondentProvidedSecurity : FactStatus

/-- 第107条：财产纠纷案件，被申请人提供担保的，人民法院应当裁定解除保全。 -/
@[legal_model] def art107Model : LegalModel (Art107Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 107, "1"⟩, "财产纠纷案件，被申请人提供担保的，人民法院应当裁定解除保全。"⟩)
    "财产纠纷案件中被申请人提供有效担保的，触发人民法院应当裁定解除保全的强制义务。"
    "非财产纠纷或行为保全不直接落入本条解除义务。"
    (fun f => f.isPropertyDisputeCase.and f.respondentProvidedSecurity)
    (externalFacts := ["案件是否为财产纠纷案件、被申请人是否提供担保。"])

/-- 第107条全称充要定理。 -/
theorem art107_lift_preservation_on_security_iff (f : Art107Facts) :
    (art107Model.expected f = .established ↔
      f.isPropertyDisputeCase = .established ∧ f.respondentProvidedSecurity = .established) ∧
    (art107Model.expected f = .negated ↔
      f.isPropertyDisputeCase = .negated ∨ f.respondentProvidedSecurity = .negated) := by
  simp only [art107Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-- 第108条核验输入：申请保全错误赔偿责任。 -/
@[legal_model] structure Art108Facts where
  applicationErroneous : FactStatus
  respondentSufferedLossFromPreservation : FactStatus

/-- 第108条：申请有错误的，申请人应当赔偿被申请人因保全所遭受的损失。 -/
@[legal_model] def art108Model : LegalModel (Art108Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 108, "1"⟩, "申请有错误的，申请人应当赔偿被申请人因保全所遭受的损失。"⟩)
    "保全申请确有错误且导致被申请人因保全遭受损失时，申请人负赔偿责任。"
    "申请有错误的主观过错及因果关系判断结合具体案情由外部事实核定。"
    (fun f => f.applicationErroneous.and f.respondentSufferedLossFromPreservation)
    (externalFacts := ["保全申请是否有错误、被申请人是否因保全遭受损失。"])

/-- 第108条全称充要定理。 -/
theorem art108_wrongful_preservation_liability_iff (f : Art108Facts) :
    (art108Model.expected f = .established ↔
      f.applicationErroneous = .established ∧ f.respondentSufferedLossFromPreservation = .established) ∧
    (art108Model.expected f = .negated ↔
      f.applicationErroneous = .negated ∨ f.respondentSufferedLossFromPreservation = .negated) := by
  simp only [art108Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-- 第109条明列的三类可申请先予执行的案件范围。 -/
@[legal_model, legal_non_action] inductive Art109AdvanceExecScope where
  | supportAlimonyPensionOrMedicalExpense
  | laborRemuneration
  | urgentCircumstancesRequiringAdvanceExec
  deriving DecidableEq, Repr

/-- 第109条先予执行案件范围清单。 -/
@[legal_model] def art109Scopes : LegalModel (List Art109AdvanceExecScope) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 109, "1"⟩,
      "人民法院对下列案件，根据当事人的申请，可以裁定先予执行：\n\n（一）追索赡养费、扶养费、抚养费、抚恤金、医疗费用的；\n\n（二）追索劳动报酬的；\n\n（三）因情况紧急需要先予执行的。"⟩)
    "先予执行严格限定在三类案件范围且必须根据当事人申请启动，人民法院不得依职权主动裁定先予执行。"
    "实质审查要件与担保规则另见第110条。"
    [.supportAlimonyPensionOrMedicalExpense, .laborRemuneration, .urgentCircumstancesRequiringAdvanceExec]

/-- 第109条先予执行范围原文词项映射。 -/
@[legal_model] def art109ScopesMapping : LegalModel.EnumerationMapping art109Scopes :=
  art109Scopes.mapAtoms [
    ("追索赡养费、扶养费、抚养费、抚恤金、医疗费用的", .supportAlimonyPensionOrMedicalExpense),
    ("追索劳动报酬的", .laborRemuneration),
    ("因情况紧急需要先予执行的", .urgentCircumstancesRequiringAdvanceExec)
  ]

/-- 第109条核验输入。 -/
@[legal_model] structure Art109Facts where
  partyApplied : FactStatus
  scopeMet : Art109AdvanceExecScope → FactStatus

/-- 第109条：经当事人申请且属于三类先予执行案件之一时进入先予执行范围。 -/
@[legal_model] def art109Model : LegalModel (Art109Facts → FactStatus) :=
  art109Scopes.withExpected
    (fun f => f.partyApplied.and (factAny (art109Scopes.expected.map f.scopeMet)))
    (conclusion := "须同时满足当事人提出申请及案件属于三类先予执行范围之一。")

/-- 第109条全称充要定理。 -/
theorem art109_advance_execution_scope_iff (f : Art109Facts) :
    (art109Model.expected f = .established ↔
      f.partyApplied = .established ∧ ∃ s : Art109AdvanceExecScope, f.scopeMet s = .established) ∧
    (art109Model.expected f = .negated ↔
      f.partyApplied = .negated ∨ ∀ s : Art109AdvanceExecScope, f.scopeMet s = .negated) := by
  constructor
  · simp only [art109Model, LegalModel.withExpected, art109Scopes, LegalModel.literal,
      FactStatus.and_eq_established_iff, factAny_eq_established_iff,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨h1, _, ⟨s, _, rfl⟩, hs⟩; exact ⟨h1, s, hs⟩
    · rintro ⟨h1, s, hs⟩; exact ⟨h1, _, ⟨s, by cases s <;> simp, rfl⟩, hs⟩
  · simp only [art109Model, LegalModel.withExpected, art109Scopes, LegalModel.literal,
      factAnd_eq_negated_iff, factAny_eq_negated_iff,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h1 | h2)
      · exact Or.inl h1
      · exact Or.inr (fun s => h2 _ ⟨s, by cases s <;> simp, rfl⟩)
    · rintro (h1 | h2)
      · exact Or.inl h1
      · exact Or.inr (by rintro _ ⟨s, _, rfl⟩; exact h2 s)

/-- 第110条核验输入：先予执行实质要件、法院责令担保与申请人败诉赔偿。 -/
@[legal_model] structure Art110Facts where
  rightsObligationsClear : FactStatus
  seriousImpactWithoutAdvanceExec : FactStatus
  respondentHasPerformanceCapacity : FactStatus
  courtOrderedSecurity : FactStatus
  applicantProvidedSecurity : FactStatus
  applicantLostSuit : FactStatus
  respondentSufferedPropertyLoss : FactStatus

/-- 第110条三轨输出：符合先予执行裁定条件、因拒不提供担保应驳回申请、申请人败诉负财产损失赔偿责任。 -/
@[legal_model] structure Art110Result where
  advanceExecutionOrderPermitted : FactStatus
  mustDismissForLackOfSecurity : FactStatus
  applicantMustCompensateLoss : FactStatus
  deriving DecidableEq, Repr

/-- 第110条：先予执行双要件、责令担保未供驳回及申请人败诉赔偿被申请人财产损失。 -/
@[legal_model] def art110Model : LegalModel (Art110Facts → Art110Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 110, "1"⟩,
      "人民法院裁定先予执行的，应当符合下列条件：\n\n（一）当事人之间权利义务关系明确，不先予执行将严重影响申请人的生活或者生产经营的；\n\n（二）被申请人有履行能力。"⟩)
    "裁定先予执行须满足权利义务明确、不先予执行严重影响生活或生产经营、被申请人有履行能力，且若法院责令提供担保则须提供；未提供被责令担保的驳回申请；申请人败诉则赔偿被申请人因先予执行遭受的财产损失。"
    "三个输出分量完整刻画第110条第1款与第2款。"
    (fun f =>
      let securityOk := f.courtOrderedSecurity.not.or f.applicantProvidedSecurity
      { advanceExecutionOrderPermitted :=
          f.rightsObligationsClear.and
            (f.seriousImpactWithoutAdvanceExec.and (f.respondentHasPerformanceCapacity.and securityOk))
        mustDismissForLackOfSecurity := f.courtOrderedSecurity.and f.applicantProvidedSecurity.not
        applicantMustCompensateLoss := f.applicantLostSuit.and f.respondentSufferedPropertyLoss })
    (supporting := [.related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 110, "2"⟩,
      "人民法院可以责令申请人提供担保，申请人不提供担保的，驳回申请。申请人败诉的，应当赔偿被申请人因先予执行遭受的财产损失。"⟩)
      "第110条第2款责令担保与败诉赔偿"])
    (externalFacts := ["权利义务明确性、不先予执行的严重影响、被申请人履行能力、责令与提供担保状态、败诉及财产损失。"])

/-- 第110条全称三轨充要定理。 -/
theorem art110_advance_execution_conditions_iff (f : Art110Facts) :
    ((art110Model.expected f).advanceExecutionOrderPermitted = .established ↔
      f.rightsObligationsClear = .established ∧
      f.seriousImpactWithoutAdvanceExec = .established ∧
      f.respondentHasPerformanceCapacity = .established ∧
      (f.courtOrderedSecurity = .negated ∨ f.applicantProvidedSecurity = .established)) ∧
    ((art110Model.expected f).advanceExecutionOrderPermitted = .negated ↔
      f.rightsObligationsClear = .negated ∨
      f.seriousImpactWithoutAdvanceExec = .negated ∨
      f.respondentHasPerformanceCapacity = .negated ∨
      (f.courtOrderedSecurity = .established ∧ f.applicantProvidedSecurity = .negated)) ∧
    ((art110Model.expected f).mustDismissForLackOfSecurity = .established ↔
      f.courtOrderedSecurity = .established ∧ f.applicantProvidedSecurity = .negated) ∧
    ((art110Model.expected f).mustDismissForLackOfSecurity = .negated ↔
      f.courtOrderedSecurity = .negated ∨ f.applicantProvidedSecurity = .established) ∧
    ((art110Model.expected f).applicantMustCompensateLoss = .established ↔
      f.applicantLostSuit = .established ∧ f.respondentSufferedPropertyLoss = .established) ∧
    ((art110Model.expected f).applicantMustCompensateLoss = .negated ↔
      f.applicantLostSuit = .negated ∨ f.respondentSufferedPropertyLoss = .negated) := by
  simp only [art110Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff,
    factNot_eq_established_iff, factNot_eq_negated_iff, and_self]

/-- 第111条核验输入：对保全或先予执行裁定不服申请复议一次且复议期间不停止执行。 -/
@[legal_model] structure Art111Facts where
  dissatisfiedWithPreservationOrAdvanceExecRuling : FactStatus
  priorReconsiderationCount : Nat

/-- 第111条双轨输出：允许申请复议一次、复议期间不停止裁定执行（恒真）。 -/
@[legal_model] structure Art111Result where
  reconsiderationPermitted : FactStatus
  executionContinuesDuringReconsideration : Bool
  deriving DecidableEq, Repr

/-- 第111条：对保全或先予执行裁定不服可申请复议一次，复议期间不停止裁定的执行。 -/
@[legal_model] def art111Model : LegalModel (Art111Facts → Art111Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 111, "1"⟩,
      "当事人对保全或者先予执行的裁定不服的，可以申请复议一次。复议期间不停止裁定的执行。"⟩)
    "对保全或先予执行裁定不服仅可申请复议一次（`priorReconsiderationCount = 0`），且复议期间不停止裁定执行。"
    "本类裁定不得上诉，仅设一次复议救济且无中止执行效力。"
    (fun f =>
      { reconsiderationPermitted :=
          f.dissatisfiedWithPreservationOrAdvanceExecRuling.and
            (if f.priorReconsiderationCount = 0 then .established else .negated)
        executionContinuesDuringReconsideration := true })
    (externalFacts := ["当事人是否对保全或先予执行裁定不服及此前已申请复议次数。"])

/-- 第111条全称双轨充要定理。 -/
theorem art111_preservation_reconsideration_iff (f : Art111Facts) :
    ((art111Model.expected f).reconsiderationPermitted = .established ↔
      f.dissatisfiedWithPreservationOrAdvanceExecRuling = .established ∧
      f.priorReconsiderationCount = 0) ∧
    ((art111Model.expected f).reconsiderationPermitted = .negated ↔
      f.dissatisfiedWithPreservationOrAdvanceExecRuling = .negated ∨
      f.priorReconsiderationCount ≠ 0) ∧
    (art111Model.expected f).executionContinuesDuringReconsideration = true := by
  by_cases h0 : f.priorReconsiderationCount = 0 <;>
    simp [art111Model, LegalModel.literal, h0, FactStatus.and_eq_established_iff,
      factAnd_eq_negated_iff]

/-! ## 第十章 对妨害民事诉讼的强制措施（第112—120条） -/

/-- 第112条核验输入：拘传四要件（必须到庭被告、两次传票传唤、无正当理由、拒不到庭）。 -/
@[legal_model] structure Art112Facts where
  isDefendantRequiredToAppear : FactStatus
  summonsCount : Option Nat
  hasJustifiableReason : FactStatus
  refusedToAppear : FactStatus

/-- 第112条：对必须到庭的被告经两次传票传唤无正当理由拒不到庭的，可以拘传。 -/
@[legal_model] def art112Model : LegalModel (Art112Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 112, "1"⟩,
      "人民法院对必须到庭的被告，经两次传票传唤，无正当理由拒不到庭的，可以拘传。"⟩)
    "拘传须同时满足必须到庭被告、经至少两次传票传唤（`2 ≤ n`）、无正当理由且拒不到庭四项要件。"
    "一次传票传唤或有正当理由均不满足拘传前提；传票次数未知（`none`）保持 `.undetermined`。"
    (fun f =>
      f.isDefendantRequiredToAppear.and
        ((atLeastMinOpt 2 f.summonsCount).and (f.hasJustifiableReason.not.and f.refusedToAppear)))
    (externalFacts := ["是否属必须到庭被告、传票传唤次数、是否存在正当理由及是否拒不到庭。"])

/-- 第112条全称充要定理。 -/
theorem art112_compulsory_summons_iff (f : Art112Facts) :
    (art112Model.expected f = .established ↔
      f.isDefendantRequiredToAppear = .established ∧
      (∃ n, f.summonsCount = some n ∧ 2 ≤ n) ∧
      f.hasJustifiableReason = .negated ∧
      f.refusedToAppear = .established) ∧
    (art112Model.expected f = .negated ↔
      f.isDefendantRequiredToAppear = .negated ∨
      (∃ n, f.summonsCount = some n ∧ n < 2) ∨
      f.hasJustifiableReason = .established ∨
      f.refusedToAppear = .negated) := by
  simp only [art112Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factNot_eq_established_iff, factNot_eq_negated_iff,
    atLeastMinOpt_eq_established_iff, atLeastMinOpt_eq_negated_iff, and_self]

/-- 第113条核验输入：违反法庭规则与严重扰乱法庭秩序分级制裁。 -/
@[legal_model] structure Art113Facts where
  violatedCourtroomRules : FactStatus
  severeDisruptionOrAssaultOnJudges : FactStatus
  circumstancesRelativelyMinor : FactStatus

/-- 第113条三轨输出：可训诫/责令退庭/罚款/拘留、依法追究刑事责任、情节较轻予以罚款拘留。 -/
@[legal_model] structure Art113Result where
  generalViolationSanctionPermitted : FactStatus
  criminalLiabilityTriggered : FactStatus
  minorDisruptionFineOrDetention : FactStatus
  deriving DecidableEq, Repr

/-- 第113条：违反法庭规则的一般制裁与哄闹冲击法庭/侮辱殴打审判人员严重扰乱秩序的刑责与较轻情节分流。 -/
@[legal_model] def art113Model : LegalModel (Art113Facts → Art113Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 113, "3"⟩,
      "人民法院对哄闹、冲击法庭，侮辱、诽谤、威胁、殴打审判人员，严重扰乱法庭秩序的人，依法追究刑事责任；情节较轻的，予以罚款、拘留。"⟩)
    "一般违反法庭规则可予训诫、责令退庭或罚款拘留；哄闹冲击法庭或侮辱诽谤威胁殴打审判人员严重扰乱秩序的，非较轻情节依法追刑责，情节较轻的予以罚款拘留。"
    "三个输出分量覆盖第113条第2、3款分层制裁。"
    (fun f =>
      { generalViolationSanctionPermitted := f.violatedCourtroomRules
        criminalLiabilityTriggered :=
          f.severeDisruptionOrAssaultOnJudges.and f.circumstancesRelativelyMinor.not
        minorDisruptionFineOrDetention :=
          f.severeDisruptionOrAssaultOnJudges.and f.circumstancesRelativelyMinor })
    (supporting := [
      .related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 113, "1"⟩, "诉讼参与人和其他人应当遵守法庭规则。"⟩)
        "第113条第1款遵守法庭规则义务",
      .related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 113, "2"⟩,
        "人民法院对违反法庭规则的人，可以予以训诫，责令退出法庭或者予以罚款、拘留。"⟩)
        "第113条第2款违反法庭规则一般制裁"
    ])
    (externalFacts := ["是否违反法庭规则、是否实施严重扰乱秩序或侵害审判人员行为及情节是否较轻。"])

/-- 第113条全称三轨充要定理。 -/
theorem art113_courtroom_order_sanctions_iff (f : Art113Facts) :
    ((art113Model.expected f).generalViolationSanctionPermitted = .established ↔
      f.violatedCourtroomRules = .established) ∧
    ((art113Model.expected f).generalViolationSanctionPermitted = .negated ↔
      f.violatedCourtroomRules = .negated) ∧
    ((art113Model.expected f).criminalLiabilityTriggered = .established ↔
      f.severeDisruptionOrAssaultOnJudges = .established ∧ f.circumstancesRelativelyMinor = .negated) ∧
    ((art113Model.expected f).criminalLiabilityTriggered = .negated ↔
      f.severeDisruptionOrAssaultOnJudges = .negated ∨ f.circumstancesRelativelyMinor = .established) ∧
    ((art113Model.expected f).minorDisruptionFineOrDetention = .established ↔
      f.severeDisruptionOrAssaultOnJudges = .established ∧ f.circumstancesRelativelyMinor = .established) ∧
    ((art113Model.expected f).minorDisruptionFineOrDetention = .negated ↔
      f.severeDisruptionOrAssaultOnJudges = .negated ∨ f.circumstancesRelativelyMinor = .negated) := by
  simp only [art113Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factNot_eq_established_iff, factNot_eq_negated_iff, and_self]

/-- 第114条第1款明列的六类妨害民事诉讼行为。 -/
@[legal_model, legal_non_action] inductive Art114ObstructionAct where
  | forgeOrDestroyKeyEvidence
  | obstructWitnessOrSubornPerjury
  | disposeSeizedOrFrozenProperty
  | insultAssaultOrRetaliateParticipants
  | obstructJudicialStaffDuties
  | refuseToPerformEffectiveJudgmentOrRuling
  deriving DecidableEq, Repr

/-- 第114条六类妨害民事诉讼行为清单。 -/
@[legal_model] def art114Acts : LegalModel (List Art114ObstructionAct) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 114, "1"⟩,
      "诉讼参与人或者其他人有下列行为之一的，人民法院可以根据情节轻重予以罚款、拘留；构成犯罪的，依法追究刑事责任：\n\n（一）伪造、毁灭重要证据，妨碍人民法院审理案件的；\n\n（二）以暴力、威胁、贿买方法阻止证人作证或者指使、贿买、胁迫他人作伪证的；\n\n（三）隐藏、转移、变卖、毁损已被查封、扣押的财产，或者已被清点并责令其保管的财产，转移已被冻结的财产的；\n\n（四）对司法工作人员、诉讼参加人、证人、翻译人员、鉴定人、勘验人、协助执行的人，进行侮辱、诽谤、诬陷、殴打或者打击报复的；\n\n（五）以暴力、威胁或者其他方法阻碍司法工作人员执行职务的；\n\n（六）拒不履行人民法院已经发生法律效力的判决、裁定的。"⟩)
    "实施六类妨害民事诉讼行为之一的，可予罚款、拘留，构成犯罪追刑责；单位实施的并可对其主要负责人或直接责任人员罚款、拘留或追刑责。"
    "精确区分行为人一般责任、单位责任人双罚与刑事责任三轨输出。"
    [.forgeOrDestroyKeyEvidence, .obstructWitnessOrSubornPerjury, .disposeSeizedOrFrozenProperty,
      .insultAssaultOrRetaliateParticipants, .obstructJudicialStaffDuties,
      .refuseToPerformEffectiveJudgmentOrRuling]

/-- 第114条妨害诉讼行为原文词项映射。 -/
@[legal_model] def art114ActsMapping : LegalModel.EnumerationMapping art114Acts :=
  art114Acts.mapAtoms [
    ("伪造、毁灭重要证据，妨碍人民法院审理案件的", .forgeOrDestroyKeyEvidence),
    ("以暴力、威胁、贿买方法阻止证人作证或者指使、贿买、胁迫他人作伪证的", .obstructWitnessOrSubornPerjury),
    ("隐藏、转移、变卖、毁损已被查封、扣押的财产，或者已被清点并责令其保管的财产，转移已被冻结的财产的", .disposeSeizedOrFrozenProperty),
    ("对司法工作人员、诉讼参加人、证人、翻译人员、鉴定人、勘验人、协助执行的人，进行侮辱、诽谤、诬陷、殴打或者打击报复的", .insultAssaultOrRetaliateParticipants),
    ("以暴力、威胁或者其他方法阻碍司法工作人员执行职务的", .obstructJudicialStaffDuties),
    ("拒不履行人民法院已经发生法律效力的判决、裁定的", .refuseToPerformEffectiveJudgmentOrRuling)
  ]

/-- 第114条核验输入。 -/
@[legal_model] structure Art114Facts where
  actCommitted : Art114ObstructionAct → FactStatus
  offenderIsUnit : FactStatus
  constitutesCrime : FactStatus

/-- 第114条三轨输出：可予罚款拘留、单位主要负责人/直接责任人双罚、依法追究刑事责任。 -/
@[legal_model] structure Art114Result where
  fineOrDetentionPermitted : FactStatus
  unitOfficersSanctionPermitted : FactStatus
  criminalLiabilityTriggered : FactStatus
  deriving DecidableEq, Repr

/-- 第114条：六类妨害诉讼行为的罚款拘留、单位双罚与刑事责任判定。 -/
@[legal_model] def art114Model : LegalModel (Art114Facts → Art114Result) :=
  art114Acts.withExpected
    (fun f =>
      let anyAct := factAny (art114Acts.expected.map f.actCommitted)
      { fineOrDetentionPermitted := anyAct
        unitOfficersSanctionPermitted := anyAct.and f.offenderIsUnit
        criminalLiabilityTriggered := anyAct.and f.constitutesCrime })
    (conclusion := "实施六类行为之一即触发罚款拘留权限；系单位实施的同步触发对主要负责人或直接责任人员双罚；构成犯罪的依法追究刑事责任。")

/-- 第114条全称三轨充要定理。 -/
theorem art114_obstruction_acts_iff (f : Art114Facts) :
    ((art114Model.expected f).fineOrDetentionPermitted = .established ↔
      ∃ a : Art114ObstructionAct, f.actCommitted a = .established) ∧
    ((art114Model.expected f).fineOrDetentionPermitted = .negated ↔
      ∀ a : Art114ObstructionAct, f.actCommitted a = .negated) ∧
    ((art114Model.expected f).unitOfficersSanctionPermitted = .established ↔
      (∃ a : Art114ObstructionAct, f.actCommitted a = .established) ∧ f.offenderIsUnit = .established) ∧
    ((art114Model.expected f).unitOfficersSanctionPermitted = .negated ↔
      (∀ a : Art114ObstructionAct, f.actCommitted a = .negated) ∨ f.offenderIsUnit = .negated) ∧
    ((art114Model.expected f).criminalLiabilityTriggered = .established ↔
      (∃ a : Art114ObstructionAct, f.actCommitted a = .established) ∧ f.constitutesCrime = .established) ∧
    ((art114Model.expected f).criminalLiabilityTriggered = .negated ↔
      (∀ a : Art114ObstructionAct, f.actCommitted a = .negated) ∨ f.constitutesCrime = .negated) := by
  have hEst :
      factAny (art114Acts.expected.map f.actCommitted) = .established ↔
      ∃ a : Art114ObstructionAct, f.actCommitted a = .established := by
    simp only [art114Acts, LegalModel.literal, factAny_eq_established_iff,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨_, ⟨a, _, rfl⟩, ha⟩; exact ⟨a, ha⟩
    · rintro ⟨a, ha⟩; exact ⟨_, ⟨a, by cases a <;> simp, rfl⟩, ha⟩
  have hNeg :
      factAny (art114Acts.expected.map f.actCommitted) = .negated ↔
      ∀ a : Art114ObstructionAct, f.actCommitted a = .negated := by
    simp only [art114Acts, LegalModel.literal, factAny_eq_negated_iff,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h a; exact h _ ⟨a, by cases a <;> simp, rfl⟩
    · rintro h _ ⟨a, _, rfl⟩; exact h a
  simp only [art114Model, LegalModel.withExpected, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, hEst, hNeg, and_self]

/-- 第115条核验输入：恶意串通虚假诉讼或单方捏造基本事实起诉。 -/
@[legal_model] structure Art115Facts where
  maliciousCollusionViaLitigationOrMediation : FactStatus
  unilateralFabricationOfBasicFactsInSuit : FactStatus
  intendsToHarmStatePublicOrThirdPartyInterest : FactStatus
  constitutesCrime : FactStatus

/-- 第115条双轨输出：应当驳回请求并予罚款拘留、构成犯罪依法追究刑事责任。 -/
@[legal_model] structure Art115Result where
  mustDismissClaimAndSanction : FactStatus
  criminalLiabilityTriggered : FactStatus
  deriving DecidableEq, Repr

/-- 第115条：双方恶意串通或单方捏造基本事实企图侵害国家/社会公共/他人合法权益的，驳回请求并罚款拘留，构成犯罪追刑责。 -/
@[legal_model] def art115Model : LegalModel (Art115Facts → Art115Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 115, "1"⟩,
      "当事人之间恶意串通，企图通过诉讼、调解等方式侵害国家利益、社会公共利益或者他人合法权益的，人民法院应当驳回其请求，并根据情节轻重予以罚款、拘留；构成犯罪的，依法追究刑事责任。"⟩)
    "2023年修正新增第2款单方捏造基本事实条款，与第1款双方恶意串通并列触发强制驳回请求与罚款、拘留制裁，构成犯罪的依法追究刑事责任。"
    "两项行为路径呈析取关系，均须同时具备侵害国家、社会公共或他人合法权益的企图。"
    (fun f =>
      let sham :=
        (f.maliciousCollusionViaLitigationOrMediation.or f.unilateralFabricationOfBasicFactsInSuit).and
          f.intendsToHarmStatePublicOrThirdPartyInterest
      { mustDismissClaimAndSanction := sham
        criminalLiabilityTriggered := sham.and f.constitutesCrime })
    (supporting := [.related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 115, "2"⟩,
      "当事人单方捏造民事案件基本事实，向人民法院提起诉讼，企图侵害国家利益、社会公共利益或者他人合法权益的，适用前款规定。"⟩)
      "第115条第2款单方捏造基本事实虚假诉讼"])
    (externalFacts := ["是否存在双方恶意串通或单方捏造基本事实、是否企图侵害三类合法权益以及是否构成犯罪。"])

/-- 第115条全称双轨充要定理。 -/
theorem art115_sham_litigation_iff (f : Art115Facts) :
    ((art115Model.expected f).mustDismissClaimAndSanction = .established ↔
      (f.maliciousCollusionViaLitigationOrMediation = .established ∨
        f.unilateralFabricationOfBasicFactsInSuit = .established) ∧
      f.intendsToHarmStatePublicOrThirdPartyInterest = .established) ∧
    ((art115Model.expected f).mustDismissClaimAndSanction = .negated ↔
      (f.maliciousCollusionViaLitigationOrMediation = .negated ∧
        f.unilateralFabricationOfBasicFactsInSuit = .negated) ∨
      f.intendsToHarmStatePublicOrThirdPartyInterest = .negated) ∧
    ((art115Model.expected f).criminalLiabilityTriggered = .established ↔
      (f.maliciousCollusionViaLitigationOrMediation = .established ∨
        f.unilateralFabricationOfBasicFactsInSuit = .established) ∧
      f.intendsToHarmStatePublicOrThirdPartyInterest = .established ∧
      f.constitutesCrime = .established) ∧
    ((art115Model.expected f).criminalLiabilityTriggered = .negated ↔
      (f.maliciousCollusionViaLitigationOrMediation = .negated ∧
        f.unilateralFabricationOfBasicFactsInSuit = .negated) ∨
      f.intendsToHarmStatePublicOrThirdPartyInterest = .negated ∨
      f.constitutesCrime = .negated) := by
  simp only [art115Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff,
    and_assoc, or_assoc, and_self]

/-- 第116条核验输入：被执行人与他人恶意串通逃避履行法律文书确定义务。 -/
@[legal_model] structure Art116Facts where
  judgmentDebtorColludesWithOthers : FactStatus
  viaLitigationArbitrationOrMediationToEvadeObligation : FactStatus
  constitutesCrime : FactStatus

/-- 第116条双轨输出：应当罚款拘留、构成犯罪依法追究刑事责任。 -/
@[legal_model] structure Art116Result where
  mustFineOrDetain : FactStatus
  criminalLiabilityTriggered : FactStatus
  deriving DecidableEq, Repr

/-- 第116条：被执行人与他人恶意串通通过诉讼、仲裁、调解等方式逃避履行法律文书义务的强制制裁。 -/
@[legal_model] def art116Model : LegalModel (Art116Facts → Art116Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 116, "1"⟩,
      "被执行人与他人恶意串通，通过诉讼、仲裁、调解等方式逃避履行法律文书确定的义务的，人民法院应当根据情节轻重予以罚款、拘留；构成犯罪的，依法追究刑事责任。"⟩)
    "被执行人与他人恶意串通通过诉讼、仲裁或调解逃避履行法律文书确定义务的，法院应当按情节罚款拘留，构成犯罪追刑责。"
    "须同时具备主体为被执行人与他人恶意串通及以诉讼/仲裁/调解方式逃避履行两个要件。"
    (fun f =>
      let evade :=
        f.judgmentDebtorColludesWithOthers.and f.viaLitigationArbitrationOrMediationToEvadeObligation
      { mustFineOrDetain := evade
        criminalLiabilityTriggered := evade.and f.constitutesCrime })
    (externalFacts := ["是否系被执行人与他人恶意串通、是否借诉讼/仲裁/调解逃避履行法律文书义务及是否构成犯罪。"])

/-- 第116条全称双轨充要定理。 -/
theorem art116_evasion_of_enforcement_iff (f : Art116Facts) :
    ((art116Model.expected f).mustFineOrDetain = .established ↔
      f.judgmentDebtorColludesWithOthers = .established ∧
      f.viaLitigationArbitrationOrMediationToEvadeObligation = .established) ∧
    ((art116Model.expected f).mustFineOrDetain = .negated ↔
      f.judgmentDebtorColludesWithOthers = .negated ∨
      f.viaLitigationArbitrationOrMediationToEvadeObligation = .negated) ∧
    ((art116Model.expected f).criminalLiabilityTriggered = .established ↔
      f.judgmentDebtorColludesWithOthers = .established ∧
      f.viaLitigationArbitrationOrMediationToEvadeObligation = .established ∧
      f.constitutesCrime = .established) ∧
    ((art116Model.expected f).criminalLiabilityTriggered = .negated ↔
      f.judgmentDebtorColludesWithOthers = .negated ∨
      f.viaLitigationArbitrationOrMediationToEvadeObligation = .negated ∨
      f.constitutesCrime = .negated) := by
  simp only [art116Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_assoc, or_assoc, and_self]

/-- 第117条第1款明列的四类有义务协助调查、执行单位拒不协助行为。 -/
@[legal_model, legal_non_action] inductive Art117RefusalAct where
  | obstructCourtInvestigation
  | refusePropertyQuerySeizureFreezeTransferSale
  | refuseIncomeWithholdingOrTitleTransfer
  | otherRefusalToAssistEnforcement
  deriving DecidableEq, Repr

/-- 第117条协助单位拒不协助四类行为清单。 -/
@[legal_model] def art117RefusalActs : LegalModel (List Art117RefusalAct) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 117, "1"⟩,
      "有义务协助调查、执行的单位有下列行为之一的，人民法院除责令其履行协助义务外，并可以予以罚款：\n\n（一）有关单位拒绝或者妨碍人民法院调查取证的；\n\n（二）有关单位接到人民法院协助执行通知书后，拒不协助查询、扣押、冻结、划拨、变价财产的；\n\n（三）有关单位接到人民法院协助执行通知书后，拒不协助扣留被执行人的收入、办理有关财产权证照转移手续、转交有关票证、证照或者其他财产的；\n\n（四）其他拒绝协助执行的。"⟩)
    "第117条第1款明列有义务协助调查、执行的单位拒不协助的四类行为清单。"
    "本清单仅锚定第1款四类行为；对责任人罚款、拘留及纪律处分司法建议的完整法源绑定见 `art117Model`（关联第2款）。"
    [.obstructCourtInvestigation, .refusePropertyQuerySeizureFreezeTransferSale,
      .refuseIncomeWithholdingOrTitleTransfer, .otherRefusalToAssistEnforcement]

/-- 第117条拒不协助行为原文词项映射。 -/
@[legal_model] def art117RefusalActsMapping : LegalModel.EnumerationMapping art117RefusalActs :=
  art117RefusalActs.mapAtoms [
    ("有关单位拒绝或者妨碍人民法院调查取证的", .obstructCourtInvestigation),
    ("有关单位接到人民法院协助执行通知书后，拒不协助查询、扣押、冻结、划拨、变价财产的", .refusePropertyQuerySeizureFreezeTransferSale),
    ("有关单位接到人民法院协助执行通知书后，拒不协助扣留被执行人的收入、办理有关财产权证照转移手续、转交有关票证、证照或者其他财产的", .refuseIncomeWithholdingOrTitleTransfer),
    ("其他拒绝协助执行的", .otherRefusalToAssistEnforcement)
  ]

/-- 第117条核验输入。 -/
@[legal_model] structure Art117Facts where
  unitObligatedToAssist : FactStatus
  refusalCommitted : Art117RefusalAct → FactStatus
  stillRefusesAfterOrder : FactStatus

/-- 第117条三轨输出：严格区分第1款应当责令履行协助义务（强制指令）、第1款对单位可罚款及第2款对主要负责人或直接责任人员可罚款并可提纪律处分司法建议（裁量可处罚权限），以及第2款对仍不履行责任人可予拘留（进阶人身强制权限）。 -/
@[legal_model] structure Art117Result where
  mustOrderAssistanceFulfillment : FactStatus
  fineAndJudicialSuggestionPermitted : FactStatus
  officerDetentionPermitted : FactStatus
  deriving DecidableEq, Repr

/-- 第117条：协助单位拒不协助调查/执行的责令履行、双罚、司法建议与拒不改正拘留进阶机制（显式绑定第1款与第2款同版法源）。 -/
@[legal_model] def art117Model : LegalModel (Art117Facts → Art117Result) :=
  art117RefusalActs.withRelatedSources
    [(⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 117, "2"⟩,
       "人民法院对有前款规定的行为之一的单位，可以对其主要负责人或者直接责任人员予以罚款；对仍不履行协助义务的，可以予以拘留；并可以向监察机关或者有关机关提出予以纪律处分的司法建议。"⟩,
      "第117条第2款规定对主要负责人或者直接责任人员可予罚款、对仍不履行协助义务的可予拘留以及向监察机关或者有关机关提出纪律处分司法建议。")]
    (fun f =>
      let base := f.unitObligatedToAssist.and (factAny (art117RefusalActs.expected.map f.refusalCommitted))
      { mustOrderAssistanceFulfillment := base
        fineAndJudicialSuggestionPermitted := base
        officerDetentionPermitted := base.and f.stillRefusesAfterOrder })
    (conclusion := "拒不协助触发第1款应当责令履行协助义务与对单位可予罚款，并依第2款触发对主要负责人或者直接责任人员可予罚款及提纪律处分司法建议；对仍不履行协助义务的责任人进阶触发可予拘留权限。")
    (scopeNote := "第1款锚定责令履行协助义务（非裁量指令）及单位可罚款，第2款锚定对责任人可罚款、仍不履行可拘留与纪律处分司法建议；拘留以“仍不履行协助义务”为进阶前置条件。")

/-- 第117条法源完备性定理：确认 `art117Model` 实际可回查法源同时包含第117条第1款（主法源）与第2款（同版关联法源），缺任一款即编译失败。 -/
theorem art117_model_sources_include_both_paragraphs :
    art117Model.reading.source.provision = ⟨.registered "cn_09_003", "2024-01-01", .ordinary 117, "1"⟩ ∧
    ∃ s ∈ art117Model.reading.supporting,
      s.role = .relatedProvision ∧
      s.source.provision = ⟨.registered "cn_09_003", "2024-01-01", .ordinary 117, "2"⟩ := by
  refine ⟨rfl, ?_⟩
  exact ⟨_, List.mem_cons_self .., rfl, rfl⟩

/-- 第117条全称三轨充要定理（区分责令履行、裁量罚款/司法建议与仍不履行拘留）。 -/
theorem art117_assistance_refusal_sanctions_iff (f : Art117Facts) :
    ((art117Model.expected f).mustOrderAssistanceFulfillment = .established ↔
      f.unitObligatedToAssist = .established ∧
      ∃ r : Art117RefusalAct, f.refusalCommitted r = .established) ∧
    ((art117Model.expected f).mustOrderAssistanceFulfillment = .negated ↔
      f.unitObligatedToAssist = .negated ∨
      ∀ r : Art117RefusalAct, f.refusalCommitted r = .negated) ∧
    ((art117Model.expected f).fineAndJudicialSuggestionPermitted = .established ↔
      f.unitObligatedToAssist = .established ∧
      ∃ r : Art117RefusalAct, f.refusalCommitted r = .established) ∧
    ((art117Model.expected f).fineAndJudicialSuggestionPermitted = .negated ↔
      f.unitObligatedToAssist = .negated ∨
      ∀ r : Art117RefusalAct, f.refusalCommitted r = .negated) ∧
    ((art117Model.expected f).officerDetentionPermitted = .established ↔
      f.unitObligatedToAssist = .established ∧
      (∃ r : Art117RefusalAct, f.refusalCommitted r = .established) ∧
      f.stillRefusesAfterOrder = .established) ∧
    ((art117Model.expected f).officerDetentionPermitted = .negated ↔
      f.unitObligatedToAssist = .negated ∨
      (∀ r : Art117RefusalAct, f.refusalCommitted r = .negated) ∨
      f.stillRefusesAfterOrder = .negated) := by
  have hEst :
      factAny (art117RefusalActs.expected.map f.refusalCommitted) = .established ↔
      ∃ r : Art117RefusalAct, f.refusalCommitted r = .established := by
    simp only [art117RefusalActs, LegalModel.literal, factAny_eq_established_iff,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨_, ⟨r, _, rfl⟩, hr⟩; exact ⟨r, hr⟩
    · rintro ⟨r, hr⟩; exact ⟨_, ⟨r, by cases r <;> simp, rfl⟩, hr⟩
  have hNeg :
      factAny (art117RefusalActs.expected.map f.refusalCommitted) = .negated ↔
      ∀ r : Art117RefusalAct, f.refusalCommitted r = .negated := by
    simp only [art117RefusalActs, LegalModel.literal, factAny_eq_negated_iff,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h r; exact h _ ⟨r, by cases r <;> simp, rfl⟩
    · rintro h _ ⟨r, _, rfl⟩; exact h r
  simp only [art117Model, LegalModel.withRelatedSources, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, hEst, hNeg, and_assoc, or_assoc, and_self]

/-- 第117条首次拒绝、仍不履行与无拒绝正反例对照定理（显性分离责令履行、裁量处罚与进阶拘留）。 -/
theorem art117_escalation_and_order_vs_sanction_contrasts :
    let obstructOnly : Art117RefusalAct → FactStatus := fun
      | .obstructCourtInvestigation => .established
      | _ => .negated
    art117Model.expected ⟨.established, obstructOnly, .negated⟩ =
      ⟨.established, .established, .negated⟩ ∧
    art117Model.expected ⟨.established, obstructOnly, .established⟩ =
      ⟨.established, .established, .established⟩ ∧
    art117Model.expected ⟨.established, obstructOnly, .undetermined⟩ =
      ⟨.established, .established, .undetermined⟩ ∧
    art117Model.expected ⟨.established, fun _ => .negated, .established⟩ =
      ⟨.negated, .negated, .negated⟩ := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ### 第118条：精确整数分罚款限额、十五日拘留上限与个人罚款零元下限双候选读法 -/

/-- 第118条罚款主体类别（个人 vs 单位）。 -/
@[legal_model, legal_non_action] inductive Art118FinedTarget where
  | individual
  | unit
  deriving DecidableEq, Repr

/-- 第118条罚款主体清单。 -/
@[legal_model] def art118Targets : LegalModel (List Art118FinedTarget) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 118, "1"⟩,
      "对个人的罚款金额，为人民币十万元以下。对单位的罚款金额，为人民币五万元以上一百万元以下。"⟩)
    "个人罚款上限为人民币十万元（10,000,000 分）；单位罚款区间为人民币五万元以上一百万元以下（5,000,000 分至 100,000,000 分）。"
    "所有金额采用精确整数“分”（1 元 = 100 分）；个人罚款是否隐含严格大于 0 分下限由下方双候选解释显式对照。"
    [.individual, .unit]

/-- 第118条罚款主体原文词项映射。 -/
@[legal_model] def art118TargetsMapping : LegalModel.EnumerationMapping art118Targets :=
  art118Targets.mapAtoms [
    ("个人", .individual),
    ("单位", .unit)
  ]

/-- 第118条核验输入（金额单位均为精确整数“分”，`10_000_000` 分 = 10 万元，`5_000_000` 分 = 5 万元，`100_000_000` 分 = 100 万元）。 -/
@[legal_model] structure Art118Facts where
  target : Art118FinedTarget
  fineAmountFen : Option Nat
  detentionDays : Option Nat
  admittedAndCorrectedMistakeInDetention : FactStatus

/-- 第118条三轨输出：罚款金额合法（按主体与精确分）、拘留天数在 1 至 15 日内合法、可决定提前解除拘留。 -/
@[legal_model] structure Art118Result where
  fineAmountLawfulPositive : FactStatus
  detentionDaysLawful : FactStatus
  earlyReleasePermitted : FactStatus
  deriving DecidableEq, Repr

/-- 第118条：个人十万元以下（10,000,000分）/单位五万至一百万元（5,000,000–100,000,000分）、拘留十五日以下及悔改提前解除。 -/
@[legal_model] def art118Model : LegalModel (Art118Facts → Art118Result) :=
  art118Targets.withExpected
    (fun f =>
      let fineOk :=
        match f.target with
        | .individual =>
            (atLeastMinOpt 1 f.fineAmountFen).and (withinMaxOpt 10000000 f.fineAmountFen)
        | .unit =>
            (atLeastMinOpt 5000000 f.fineAmountFen).and (withinMaxOpt 100000000 f.fineAmountFen)
      let detOk :=
        (atLeastMinOpt 1 f.detentionDays).and (withinMaxOpt 15 f.detentionDays)
      { fineAmountLawfulPositive := fineOk
        detentionDaysLawful := detOk
        earlyReleasePermitted := detOk.and f.admittedAndCorrectedMistakeInDetention })
    (conclusion := "严格按精确整数分核验个人与单位罚款界限，拘留限 1 至 15 日，悔改可提前解除拘留。")

/-- 第118条全称三轨充要定理（锁定全部个人/单位精确整数分界限与15日拘留界限）。 -/
theorem art118_fine_and_detention_bounds_iff (f : Art118Facts) :
    ((art118Model.expected f).fineAmountLawfulPositive = .established ↔
      match f.target with
      | .individual => ∃ a, f.fineAmountFen = some a ∧ 1 ≤ a ∧ a ≤ 10000000
      | .unit => ∃ a, f.fineAmountFen = some a ∧ 5000000 ≤ a ∧ a ≤ 100000000) ∧
    ((art118Model.expected f).fineAmountLawfulPositive = .negated ↔
      match f.target with
      | .individual => ∃ a, f.fineAmountFen = some a ∧ (a < 1 ∨ 10000000 < a)
      | .unit => ∃ a, f.fineAmountFen = some a ∧ (a < 5000000 ∨ 100000000 < a)) ∧
    ((art118Model.expected f).detentionDaysLawful = .established ↔
      ∃ d, f.detentionDays = some d ∧ 1 ≤ d ∧ d ≤ 15) ∧
    ((art118Model.expected f).detentionDaysLawful = .negated ↔
      ∃ d, f.detentionDays = some d ∧ (d < 1 ∨ 15 < d)) ∧
    ((art118Model.expected f).earlyReleasePermitted = .established ↔
      (∃ d, f.detentionDays = some d ∧ 1 ≤ d ∧ d ≤ 15) ∧
      f.admittedAndCorrectedMistakeInDetention = .established) ∧
    ((art118Model.expected f).earlyReleasePermitted = .negated ↔
      (∃ d, f.detentionDays = some d ∧ (d < 1 ∨ 15 < d)) ∨
      f.admittedAndCorrectedMistakeInDetention = .negated) := by
  have hDetEst :
      (atLeastMinOpt 1 f.detentionDays).and (withinMaxOpt 15 f.detentionDays) = .established ↔
      ∃ d, f.detentionDays = some d ∧ 1 ≤ d ∧ d ≤ 15 := by
    cases f.detentionDays with
    | none => simp [atLeastMinOpt, withinMaxOpt, FactStatus.and]
    | some d =>
      simp only [FactStatus.and_eq_established_iff, atLeastMinOpt_eq_established_iff,
        withinMaxOpt_eq_established_iff, Option.some.injEq, exists_eq_left']
  have hDetNeg :
      (atLeastMinOpt 1 f.detentionDays).and (withinMaxOpt 15 f.detentionDays) = .negated ↔
      ∃ d, f.detentionDays = some d ∧ (d < 1 ∨ 15 < d) := by
    cases f.detentionDays with
    | none => simp [atLeastMinOpt, withinMaxOpt, FactStatus.and]
    | some d =>
      simp only [factAnd_eq_negated_iff, atLeastMinOpt_eq_negated_iff,
        withinMaxOpt_eq_negated_iff, Option.some.injEq, exists_eq_left']
  cases ht : f.target <;> cases hf : f.fineAmountFen <;>
    simp only [art118Model, LegalModel.withExpected, ht, hf,
      FactStatus.and_eq_established_iff, factAnd_eq_negated_iff,
      atLeastMinOpt_eq_established_iff, atLeastMinOpt_eq_negated_iff,
      withinMaxOpt_eq_established_iff, withinMaxOpt_eq_negated_iff,
      Option.some.injEq, exists_eq_left', reduceCtorEq,
      hDetEst, hDetNeg, and_self]
  · simp
  · simp

/-- 第118条单位罚款与个人罚款精确整数分临界点见证（含 `4_999_999` / `5_000_000` / `10_000_000` / `10_000_001` / `100_000_000` / `100_000_001` 分及 15/16 日）。 -/
theorem art118_exact_fen_and_day_endpoints :
    (art118Model.expected ⟨.unit, some 4999999, some 15, .established⟩).fineAmountLawfulPositive = .negated ∧
    (art118Model.expected ⟨.unit, some 5000000, some 15, .established⟩).fineAmountLawfulPositive = .established ∧
    (art118Model.expected ⟨.unit, some 100000000, some 15, .established⟩).fineAmountLawfulPositive = .established ∧
    (art118Model.expected ⟨.unit, some 100000001, some 15, .established⟩).fineAmountLawfulPositive = .negated ∧
    (art118Model.expected ⟨.individual, some 10000000, some 15, .established⟩).fineAmountLawfulPositive = .established ∧
    (art118Model.expected ⟨.individual, some 10000001, some 15, .established⟩).fineAmountLawfulPositive = .negated ∧
    (art118Model.expected ⟨.individual, some 10000000, some 15, .established⟩).detentionDaysLawful = .established ∧
    (art118Model.expected ⟨.individual, some 10000000, some 16, .established⟩).detentionDaysLawful = .negated := by
  decide

/-- 第118条第1款个人罚款零元下限双候选对照容器。 -/
@[legal_auxiliary "第118条个人罚款下限双候选解释并行容器"]
structure Art118IndividualLowerBoundPair where
  positiveLowerBound : Candidate Nat
  literalUpperBoundOnly : Candidate Nat

/-- 第118条第1款个人罚款双候选解释：原文仅明示“人民币十万元以下”（对比单位明示“五万元以上”），并列正数下限（`1 ≤ a ≤ 10_000_000`）与纯字面上限（`a ≤ 10_000_000`）两项 `.unverified` 候选读法。 -/
@[legal_model] def art118IndividualLowerBoundCandidates :
    LegalModel Art118IndividualLowerBoundPair :=
  art118Targets.withExpected
    { positiveLowerBound :=
        { id := "cn_09_003_art118_individual_fine_positive_min"
          provisionId := "cn_09_003#art118_1"
          methods := [.purposive, .systematic]
          basis :=
            { kind := .statutoryText
              sourceTitle := "中华人民共和国民事诉讼法第118条第1款"
              effectiveDate := some 20240101
              scopeNote := "罚款作为财产制裁实质要求数额严格大于0分且不超过10,000,000分。" }
          status := .unverified
          applies := fun _ => True
          holds := fun amountFen => 1 ≤ amountFen ∧ amountFen ≤ 10000000 }
      literalUpperBoundOnly :=
        { id := "cn_09_003_art118_individual_fine_literal_upper_only"
          provisionId := "cn_09_003#art118_1"
          methods := [.literal]
          basis :=
            { kind := .statutoryText
              sourceTitle := "中华人民共和国民事诉讼法第118条第1款"
              effectiveDate := some 20240101
              scopeNote := "字面仅设定十万元（10,000,000分）上限，未明写正数下限。" }
          status := .unverified
          applies := fun _ => True
          holds := fun amountFen => amountFen ≤ 10000000 } }
    (conclusion := "并列个人罚款正数下限与纯字面上限两项 `.unverified` 候选读法，留交法学复核。")

/-- 第118条第1款个人罚款全称分歧域定理与三点非重言见证：两候选精确当且仅当 `amountFen = 0` 时分歧。 -/
theorem art118_individual_lower_bound_disagreement_iff (amountFen : Nat) :
    ((art118IndividualLowerBoundCandidates.expected.positiveLowerBound.holds amountFen ∧
        ¬ art118IndividualLowerBoundCandidates.expected.literalUpperBoundOnly.holds amountFen) ∨
     (art118IndividualLowerBoundCandidates.expected.literalUpperBoundOnly.holds amountFen ∧
        ¬ art118IndividualLowerBoundCandidates.expected.positiveLowerBound.holds amountFen) ↔
      amountFen = 0) := by
  simp only [art118IndividualLowerBoundCandidates, LegalModel.withExpected]
  omega

/-- 第118条个人罚款非重言见证（0 分分歧、10,000,000 分双成立、10,000,001 分双否定，均保持 `.unverified`）。 -/
theorem art118_individual_lower_bound_witness :
    Interpretation.DisagreeOn (fun _ => True)
      art118IndividualLowerBoundCandidates.expected.positiveLowerBound.holds
      art118IndividualLowerBoundCandidates.expected.literalUpperBoundOnly.holds ∧
    (art118IndividualLowerBoundCandidates.expected.positiveLowerBound.holds 10000000 ∧
      art118IndividualLowerBoundCandidates.expected.literalUpperBoundOnly.holds 10000000) ∧
    (¬ art118IndividualLowerBoundCandidates.expected.positiveLowerBound.holds 10000001 ∧
      ¬ art118IndividualLowerBoundCandidates.expected.literalUpperBoundOnly.holds 10000001) ∧
    art118IndividualLowerBoundCandidates.expected.positiveLowerBound.status = .unverified ∧
    art118IndividualLowerBoundCandidates.expected.literalUpperBoundOnly.status = .unverified := by
  refine ⟨⟨0, trivial, Or.inr ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, rfl, rfl⟩ <;>
    (simp only [art118IndividualLowerBoundCandidates, LegalModel.withExpected]; omega)

/-- 第119条明列的三类须经院长批准的强制措施。 -/
@[legal_model, legal_non_action] inductive Art119CoerciveMeasure where
  | compulsorySummons
  | fine
  | detention
  deriving DecidableEq, Repr

/-- 第119条须经院长批准的强制措施清单。 -/
@[legal_model] def art119Measures : LegalModel (List Art119CoerciveMeasure) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 119, "1"⟩, "拘传、罚款、拘留必须经院长批准。"⟩)
    "拘传、罚款、拘留三项强制措施一律须经院长批准；拘传发拘传票，罚款与拘留用决定书并可向上一级法院申请复议一次（复议期间不停止执行）。"
    "严格区分拘传票与决定书形式及罚款/拘留的上一级法院一次复议救济。"
    [.compulsorySummons, .fine, .detention]

/-- 第119条强制措施原文词项映射。 -/
@[legal_model] def art119MeasuresMapping : LegalModel.EnumerationMapping art119Measures :=
  art119Measures.mapAtoms [
    ("拘传", .compulsorySummons),
    ("罚款", .fine),
    ("拘留", .detention)
  ]

/-- 第119条核验输入。 -/
@[legal_model] structure Art119Facts where
  measure : Art119CoerciveMeasure
  approvedByCourtPresident : FactStatus
  compulsorySummonsWarrantIssued : FactStatus
  writtenDecisionIssued : FactStatus
  dissatisfiedPartyRequestsHigherCourtRecon : FactStatus
  priorReconsiderationCount : Nat

/-- 第119条三轨输出：审批与文书形式合法、允许向上一级法院申请复议一次、复议期间不停止执行（恒真）。 -/
@[legal_model] structure Art119Result where
  measureProcedureValid : FactStatus
  higherCourtReconsiderationPermitted : FactStatus
  executionContinuesDuringReconsideration : Bool
  deriving DecidableEq, Repr

/-- 第119条：院长批准、拘传票/决定书文书形式及罚款/拘留向上一级法院一次复议（不停止执行）。 -/
@[legal_model] def art119Model : LegalModel (Art119Facts → Art119Result) :=
  art119Measures.withExpected
    (fun f =>
      let docOk :=
        match f.measure with
        | .compulsorySummons => f.compulsorySummonsWarrantIssued
        | .fine | .detention => f.writtenDecisionIssued
      let reconEligible :=
        match f.measure with
        | .compulsorySummons => .negated
        | .fine | .detention =>
            f.dissatisfiedPartyRequestsHigherCourtRecon.and
              (if f.priorReconsiderationCount = 0 then .established else .negated)
      { measureProcedureValid := f.approvedByCourtPresident.and docOk
        higherCourtReconsiderationPermitted := reconEligible
        executionContinuesDuringReconsideration := true })
    (conclusion := "三项措施均须院长批准，拘传须发拘传票，罚款与拘留须发决定书且可向上一级法院复议一次，复议期间不停止执行。")

/-- 第119条全称三轨充要定理。 -/
theorem art119_coercive_approval_and_reconsideration_iff (f : Art119Facts) :
    ((art119Model.expected f).measureProcedureValid = .established ↔
      f.approvedByCourtPresident = .established ∧
      match f.measure with
      | .compulsorySummons => f.compulsorySummonsWarrantIssued = .established
      | .fine | .detention => f.writtenDecisionIssued = .established) ∧
    ((art119Model.expected f).measureProcedureValid = .negated ↔
      f.approvedByCourtPresident = .negated ∨
      match f.measure with
      | .compulsorySummons => f.compulsorySummonsWarrantIssued = .negated
      | .fine | .detention => f.writtenDecisionIssued = .negated) ∧
    ((art119Model.expected f).higherCourtReconsiderationPermitted = .established ↔
      (f.measure = .fine ∨ f.measure = .detention) ∧
      f.dissatisfiedPartyRequestsHigherCourtRecon = .established ∧
      f.priorReconsiderationCount = 0) ∧
    ((art119Model.expected f).higherCourtReconsiderationPermitted = .negated ↔
      f.measure = .compulsorySummons ∨
      f.dissatisfiedPartyRequestsHigherCourtRecon = .negated ∨
      f.priorReconsiderationCount ≠ 0) ∧
    (art119Model.expected f).executionContinuesDuringReconsideration = true := by
  cases hm : f.measure <;> by_cases h0 : f.priorReconsiderationCount = 0 <;>
    simp [art119Model, LegalModel.withExpected, hm, h0,
      FactStatus.and_eq_established_iff, factAnd_eq_negated_iff]

/-- 第120条核验输入：强制措施法院专属决定权及私力非法拘禁/扣押财产追债追责。 -/
@[legal_model] structure Art120Facts where
  decidedByPeoplesCourt : FactStatus
  unlawfulDetentionToCollectDebt : FactStatus
  unlawfulPrivateSeizureToCollectDebt : FactStatus

/-- 第120条双轨输出：强制措施决定主体合法、触发私力非法追债刑责或拘留罚款制裁。 -/
@[legal_model] structure Art120Result where
  coerciveDecisionAuthorityValid : FactStatus
  unlawfulSelfHelpSanctionTriggered : FactStatus
  deriving DecidableEq, Repr

/-- 第120条：对妨害民事诉讼的强制措施必须由人民法院决定；禁止任何单位和个人非法拘禁或私自扣押财产追索债务。 -/
@[legal_model] def art120Model : LegalModel (Art120Facts → Art120Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 120, "1"⟩,
      "采取对妨害民事诉讼的强制措施必须由人民法院决定。任何单位和个人采取非法拘禁他人或者非法私自扣押他人财产追索债务的，应当依法追究刑事责任，或者予以拘留、罚款。"⟩)
    "对妨害民事诉讼的强制措施专属人民法院决定；任何单位或个人非法拘禁他人或私自扣押财产追债的，依法追刑责或予拘留罚款。"
    "两项输出分别刻画决定权专属性与私力非法追债触发追责。"
    (fun f =>
      { coerciveDecisionAuthorityValid := f.decidedByPeoplesCourt
        unlawfulSelfHelpSanctionTriggered :=
          f.unlawfulDetentionToCollectDebt.or f.unlawfulPrivateSeizureToCollectDebt })
    (externalFacts := ["强制措施是否由人民法院决定、是否存在非法拘禁或私自扣押他人财产追债行为。"])

/-- 第120条全称双轨充要定理。 -/
theorem art120_court_exclusivity_and_no_self_help_iff (f : Art120Facts) :
    ((art120Model.expected f).coerciveDecisionAuthorityValid = .established ↔
      f.decidedByPeoplesCourt = .established) ∧
    ((art120Model.expected f).coerciveDecisionAuthorityValid = .negated ↔
      f.decidedByPeoplesCourt = .negated) ∧
    ((art120Model.expected f).unlawfulSelfHelpSanctionTriggered = .established ↔
      f.unlawfulDetentionToCollectDebt = .established ∨
      f.unlawfulPrivateSeizureToCollectDebt = .established) ∧
    ((art120Model.expected f).unlawfulSelfHelpSanctionTriggered = .negated ↔
      f.unlawfulDetentionToCollectDebt = .negated ∧
      f.unlawfulPrivateSeizureToCollectDebt = .negated) := by
  simp only [art120Model, LegalModel.literal, factOr_eq_established_iff,
    factOr_eq_negated_iff, and_self]

/-! ## 第十一章 诉讼费用（第121条） -/

/-- 第121条第2款明列的三类诉讼费用司法救助方式。 -/
@[legal_model, legal_non_action] inductive Art121FeeRelief where
  | deferral
  | reduction
  | exemption
  deriving DecidableEq, Repr

/-- 第121条诉讼费用缓减免方式清单。 -/
@[legal_model] def art121FeeReliefs : LegalModel (List Art121FeeRelief) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 121, "2"⟩,
      "当事人交纳诉讼费用确有困难的，可以按照规定向人民法院申请缓交、减交或者免交。"⟩)
    "交纳诉讼费用确有困难的当事人可按规定申请缓交、减交或免交。"
    "具体收费标准与司法救助细则依《诉讼费用交纳办法》（国务院令第481号）另行确定。"
    [.deferral, .reduction, .exemption]

/-- 第121条费用救助原文词项映射。 -/
@[legal_model] def art121FeeReliefsMapping : LegalModel.EnumerationMapping art121FeeReliefs :=
  art121FeeReliefs.mapAtoms [
    ("缓交", .deferral),
    ("减交", .reduction),
    ("免交", .exemption)
  ]

/-- 第121条核验输入。 -/
@[legal_model] structure Art121Facts where
  litigatingCivilCase : FactStatus
  isPropertyCase : FactStatus
  caseAcceptanceFeePaidOrRelieved : FactStatus
  otherLitigationFeesPaidOrRelieved : FactStatus
  genuineDifficultyPayingFees : FactStatus

/-- 第121条双轨输出：诉讼费用交纳义务合规（财产案件兼含其他诉讼费用）、具备申请缓减免交资格。 -/
@[legal_model] structure Art121Result where
  feeObligationMet : FactStatus
  reliefApplicationEligible : FactStatus
  deriving DecidableEq, Repr

/-- 第121条：民事诉讼交纳案件受理费（财产案件并交其他诉讼费用）及确有困难申请缓交、减交或免交。 -/
@[legal_model] def art121Model : LegalModel (Art121Facts → Art121Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 121, "1"⟩,
      "当事人进行民事诉讼，应当按照规定交纳案件受理费。财产案件除交纳案件受理费外，并按照规定交纳其他诉讼费用。"⟩)
    "一般民事案件须交纳案件受理费；财产案件除案件受理费外还须交纳其他诉讼费用；交纳确有困难的可申请缓交、减交或免交。"
    "非财产案件不因未交其他诉讼费用而否定交费合规性。"
    (fun f =>
      let otherFeeOk := f.isPropertyCase.not.or f.otherLitigationFeesPaidOrRelieved
      { feeObligationMet :=
          f.litigatingCivilCase.and (f.caseAcceptanceFeePaidOrRelieved.and otherFeeOk)
        reliefApplicationEligible :=
          f.litigatingCivilCase.and f.genuineDifficultyPayingFees })
    (supporting := [
      .related art121FeeReliefs.reading.source "第121条第2款缓交、减交或者免交",
      .related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 121, "3"⟩, "收取诉讼费用的办法另行制定。"⟩) "第121条第3款授权另行制定收费办法"
    ])
    (externalFacts := ["是否进行民事诉讼、是否财产案件、受理费与其他诉讼费用缴纳或减免状态、是否存在交费困难。"])

/-- 第121条全称双轨充要定理。 -/
theorem art121_litigation_fees_iff (f : Art121Facts) :
    ((art121Model.expected f).feeObligationMet = .established ↔
      f.litigatingCivilCase = .established ∧
      f.caseAcceptanceFeePaidOrRelieved = .established ∧
      (f.isPropertyCase = .negated ∨ f.otherLitigationFeesPaidOrRelieved = .established)) ∧
    ((art121Model.expected f).feeObligationMet = .negated ↔
      f.litigatingCivilCase = .negated ∨
      f.caseAcceptanceFeePaidOrRelieved = .negated ∨
      (f.isPropertyCase = .established ∧ f.otherLitigationFeesPaidOrRelieved = .negated)) ∧
    ((art121Model.expected f).reliefApplicationEligible = .established ↔
      f.litigatingCivilCase = .established ∧ f.genuineDifficultyPayingFees = .established) ∧
    ((art121Model.expected f).reliefApplicationEligible = .negated ↔
      f.litigatingCivilCase = .negated ∨ f.genuineDifficultyPayingFees = .negated) := by
  simp only [art121Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff,
    factNot_eq_established_iff, factNot_eq_negated_iff, and_self]

end CnLaw.Semantics.Procedural.CivilProcedurePart1.PreservationCoercionAndFees
