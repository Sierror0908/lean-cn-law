import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Procedural.CivilProcedurePart1.GeneralPrinciples

/-!
# 《中华人民共和国民事诉讼法》第五章：诉讼参加人（第51—65条）

- 官方法源：《中华人民共和国民事诉讼法》（2023年修正，2024年1月1日施行，`cn_09_003`）。
- 覆盖范围：
  - 第一节 当事人（第51—59条）：当事人资格与代表机制、诉讼权利义务、自行和解、诉请变更与反诉、共同诉讼（必要/普通）、人数确定与不确定代表人诉讼、民事公益诉讼（检察院前置顺位）、有独三/无独三及第三人撤销之诉（精确公历六个月起诉窗口）；
  - 第二节 诉讼代理人（第60—65条）：法定代理人指定、一至二人委托代理人数上限与三类适格人员、授权委托书及特别授权六项与侨居国外认证三路径、权限变更解除书面告知与通知、调查取证查阅权、离婚案件本人出庭及特殊情况书面意见。
- 共计 15 条；第59条第3款六个月起诉期间复用 `CnLaw.TimePeriod.computePeriodEnd`（`PeriodSpec.months 6`），杜绝 180 天近似。
-/

namespace CnLaw.Semantics.Procedural.CivilProcedurePart1.PartiesAndAgents

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.TimePeriod
open CnLaw.Semantics.Procedural.CivilProcedurePart1.GeneralPrinciples

/-! ## 第一节 当事人（第51—59条） -/

/-- 第51条明列的三类民事诉讼当事人主体形态。 -/
@[legal_model, legal_non_action] inductive Art51PartyKind where
  | citizen
  | legalPerson
  | otherOrganization
  deriving DecidableEq, Repr

/-- 第51条当事人主体形态清单。 -/
@[legal_model] def art51PartyKinds : LegalModel (List Art51PartyKind) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 51, "1"⟩, "公民、法人和其他组织可以作为民事诉讼的当事人。"⟩)
    "公民、法人和其他组织具有民事诉讼当事人资格；法人由法定代表人诉讼，其他组织由主要负责人诉讼。"
    "第51条第1款界定当事人资格，第2款界定非自然人当事人的法定诉讼代表人。"
    [.citizen, .legalPerson, .otherOrganization]

/-- 第51条当事人形态原文词项映射。 -/
@[legal_model] def art51PartyKindsMapping : LegalModel.EnumerationMapping art51PartyKinds :=
  art51PartyKinds.mapAtoms [
    ("公民", .citizen),
    ("法人", .legalPerson),
    ("其他组织", .otherOrganization)
  ]

/-- 第51条核验输入。 -/
@[legal_model] structure Art51Facts where
  partyKind : Art51PartyKind
  actedByLegalRepresentative : FactStatus
  actedByPrincipalPersonInCharge : FactStatus

/-- 第51条：按当事人形态核验诉讼代表行为适格性（公民自身诉讼、法人由法定代表人、其他组织由主要负责人）。 -/
@[legal_model] def art51Model : LegalModel (Art51Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 51, "2"⟩, "法人由其法定代表人进行诉讼。其他组织由其主要负责人进行诉讼。"⟩)
    "公民作为当事人直接具有适格主体身份；法人须由法定代表人进行诉讼；其他组织须由主要负责人进行诉讼。"
    "委托诉讼代理人及无行为能力人法定代理另由第60—62条规范。"
    (fun f =>
      match f.partyKind with
      | .citizen => .established
      | .legalPerson => f.actedByLegalRepresentative
      | .otherOrganization => f.actedByPrincipalPersonInCharge)
    (supporting := [.related art51PartyKinds.reading.source "第51条第1款当事人主体资格"])
    (externalFacts := ["当事人主体类别、法人是否由法定代表人进行诉讼、其他组织是否由主要负责人进行诉讼。"])

/-- 第51条全称充要定理。 -/
theorem art51_party_capacity_and_representative_iff (f : Art51Facts) :
    (art51Model.expected f = .established ↔
      match f.partyKind with
      | .citizen => True
      | .legalPerson => f.actedByLegalRepresentative = .established
      | .otherOrganization => f.actedByPrincipalPersonInCharge = .established) ∧
    (art51Model.expected f = .negated ↔
      match f.partyKind with
      | .citizen => False
      | .legalPerson => f.actedByLegalRepresentative = .negated
      | .otherOrganization => f.actedByPrincipalPersonInCharge = .negated) := by
  cases hk : f.partyKind <;> simp [art51Model, LegalModel.literal, hk]

/-- 第52条第1款明列的七项当事人基本诉讼权利。 -/
@[legal_model, legal_non_action] inductive Art52LitigationRight where
  | appointAgent
  | applyForRecusal
  | collectAndProvideEvidence
  | conductDebate
  | requestMediation
  | fileAppeal
  | applyForEnforcement
  deriving DecidableEq, Repr

/-- 第52条当事人基本诉讼权利清单。 -/
@[legal_model] def art52Rights : LegalModel (List Art52LitigationRight) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 52, "1"⟩,
      "当事人有权委托代理人，提出回避申请，收集、提供证据，进行辩论，请求调解，提起上诉，申请执行。"⟩)
    "第52条第1款明列七项当事人核心诉讼权利，第2款赋予查阅复制权，第3款科以依法行权、守序及履行生效文书三项义务。"
    "查阅复制的具体范围和办法由最高人民法院规定。"
    [.appointAgent, .applyForRecusal, .collectAndProvideEvidence, .conductDebate,
      .requestMediation, .fileAppeal, .applyForEnforcement]

/-- 第52条基本诉讼权利原文词项映射。 -/
@[legal_model] def art52RightsMapping : LegalModel.EnumerationMapping art52Rights :=
  art52Rights.mapAtoms [
    ("委托代理人", .appointAgent),
    ("提出回避申请", .applyForRecusal),
    ("收集、提供证据", .collectAndProvideEvidence),
    ("进行辩论", .conductDebate),
    ("请求调解", .requestMediation),
    ("提起上诉", .fileAppeal),
    ("申请执行", .applyForEnforcement)
  ]

/-- 第52条核验输入。 -/
@[legal_model] structure Art52Facts where
  isCaseParty : FactStatus
  withinSPCAccessScope : FactStatus
  exercisesRightsLawfully : FactStatus
  observesLitigationOrder : FactStatus
  performsEffectiveInstrument : FactStatus

/-- 第52条三轨输出：享有七项基本诉讼权、享有查阅复制权、全面履行三项诉讼义务。 -/
@[legal_model] structure Art52Result where
  coreRightsGuaranteed : FactStatus
  inspectAndCopyPermitted : FactStatus
  statutoryDutiesFulfilled : FactStatus
  deriving DecidableEq, Repr

/-- 第52条：当事人权利保障、查阅复制权及依法行权/守序/履行生效文书义务。 -/
@[legal_model] def art52Model : LegalModel (Art52Facts → Art52Result) :=
  art52Rights.withExpected
    (fun f =>
      { coreRightsGuaranteed := f.isCaseParty
        inspectAndCopyPermitted := f.isCaseParty.and f.withinSPCAccessScope
        statutoryDutiesFulfilled :=
          f.exercisesRightsLawfully.and
            (f.observesLitigationOrder.and f.performsEffectiveInstrument) })
    (conclusion := "三项输出分别刻画第1款基本诉讼权、第2款查阅复制权及第3款三项强制义务。")

/-- 第52条全称三轨充要定理。 -/
theorem art52_party_rights_and_duties_iff (f : Art52Facts) :
    ((art52Model.expected f).coreRightsGuaranteed = .established ↔ f.isCaseParty = .established) ∧
    ((art52Model.expected f).coreRightsGuaranteed = .negated ↔ f.isCaseParty = .negated) ∧
    ((art52Model.expected f).inspectAndCopyPermitted = .established ↔
      f.isCaseParty = .established ∧ f.withinSPCAccessScope = .established) ∧
    ((art52Model.expected f).inspectAndCopyPermitted = .negated ↔
      f.isCaseParty = .negated ∨ f.withinSPCAccessScope = .negated) ∧
    ((art52Model.expected f).statutoryDutiesFulfilled = .established ↔
      f.exercisesRightsLawfully = .established ∧
      f.observesLitigationOrder = .established ∧
      f.performsEffectiveInstrument = .established) ∧
    ((art52Model.expected f).statutoryDutiesFulfilled = .negated ↔
      f.exercisesRightsLawfully = .negated ∨
      f.observesLitigationOrder = .negated ∨
      f.performsEffectiveInstrument = .negated) := by
  simp only [art52Model, LegalModel.withExpected, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-- 第53条核验输入：双方当事人自行和解。 -/
@[legal_model] structure Art53Facts where
  bothPartiesConsent : FactStatus
  withinLawfulDisposalLimits : FactStatus

/-- 第53条：双方当事人可以自行和解。 -/
@[legal_model] def art53Model : LegalModel (Art53Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 53, "1"⟩, "双方当事人可以自行和解。"⟩)
    "双方当事人达成合意且不违背第13条合法处分边界时，可以自行和解。"
    "和解协议与法院调解书效力不同，本条仅刻画双方自行和解的合法成立前提。"
    (fun f => f.bothPartiesConsent.and f.withinLawfulDisposalLimits)
    (externalFacts := ["双方当事人是否自愿达成和解合意、和解内容是否在依法可处分范围内。"])

/-- 第53条全称充要定理。 -/
theorem art53_voluntary_settlement_iff (f : Art53Facts) :
    (art53Model.expected f = .established ↔
      f.bothPartiesConsent = .established ∧ f.withinLawfulDisposalLimits = .established) ∧
    (art53Model.expected f = .negated ↔
      f.bothPartiesConsent = .negated ∨ f.withinLawfulDisposalLimits = .negated) := by
  simp only [art53Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-- 第54条核验输入：原告放弃/变更诉讼请求及被告承认/反驳诉讼请求、提起反诉。 -/
@[legal_model] structure Art54Facts where
  isPlaintiff : FactStatus
  isDefendant : FactStatus
  withinLawfulDisposal : FactStatus

/-- 第54条双轨输出：原告放弃或变更诉讼请求权、被告承认/反驳诉讼请求及提起反诉权。 -/
@[legal_model] structure Art54Result where
  plaintiffMayWaiveOrModifyClaim : FactStatus
  defendantMayAdmitRebutOrCounterclaim : FactStatus
  deriving DecidableEq, Repr

/-- 第54条：原告放弃或变更诉讼请求，被告承认或反驳诉讼请求并有权提起反诉。 -/
@[legal_model] def art54Model : LegalModel (Art54Facts → Art54Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 54, "1"⟩,
      "原告可以放弃或者变更诉讼请求。被告可以承认或者反驳诉讼请求，有权提起反诉。"⟩)
    "原告在合法处分边界内可放弃或变更诉讼请求，被告可承认或反驳诉讼请求并提起反诉。"
    "撤诉准许与反诉合并审理另见第143、148条。"
    (fun f =>
      { plaintiffMayWaiveOrModifyClaim := f.isPlaintiff.and f.withinLawfulDisposal
        defendantMayAdmitRebutOrCounterclaim := f.isDefendant.and f.withinLawfulDisposal })
    (externalFacts := ["诉讼地位（原告/被告）及行为是否在依法处分范围内。"])

/-- 第54条全称双轨充要定理。 -/
theorem art54_claim_disposal_and_counterclaim_iff (f : Art54Facts) :
    ((art54Model.expected f).plaintiffMayWaiveOrModifyClaim = .established ↔
      f.isPlaintiff = .established ∧ f.withinLawfulDisposal = .established) ∧
    ((art54Model.expected f).plaintiffMayWaiveOrModifyClaim = .negated ↔
      f.isPlaintiff = .negated ∨ f.withinLawfulDisposal = .negated) ∧
    ((art54Model.expected f).defendantMayAdmitRebutOrCounterclaim = .established ↔
      f.isDefendant = .established ∧ f.withinLawfulDisposal = .established) ∧
    ((art54Model.expected f).defendantMayAdmitRebutOrCounterclaim = .negated ↔
      f.isDefendant = .negated ∨ f.withinLawfulDisposal = .negated) := by
  simp only [art54Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-- 第55条核验输入：共同诉讼构成（必要共同诉讼 vs 普通共同诉讼）与单人诉讼行为效力。 -/
@[legal_model] structure Art55Facts where
  sidePartyCount : Option Nat
  commonSubjectMatter : FactStatus
  sameKindSubjectMatter : FactStatus
  courtFindsJoinderAppropriate : FactStatus
  partiesConsentToJoinder : FactStatus
  commonRightsAndObligations : FactStatus
  otherCoLitigantsRatifyAct : FactStatus

/-- 第55条三轨输出：必要共同诉讼成立、普通共同诉讼成立、单人诉讼行为对其他共同诉讼人发生效力。 -/
@[legal_model] structure Art55Result where
  necessaryJoinder : FactStatus
  ordinaryJoinder : FactStatus
  singleActBindsCoLitigants : FactStatus
  deriving DecidableEq, Repr

/-- 第55条：共同诉讼两类构成要件（一方或双方二人以上）及共同诉讼人诉讼行为效力规则。 -/
@[legal_model] def art55Model : LegalModel (Art55Facts → Art55Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 55, "1"⟩,
      "当事人一方或者双方为二人以上，其诉讼标的是共同的，或者诉讼标的是同一种类、人民法院认为可以合并审理并经当事人同意的，为共同诉讼。"⟩)
    "一方或双方达二人以上时，诉讼标的共同构成必要共同诉讼，同一种类且法院认为可合并并经当事人同意构成普通共同诉讼；仅在有共同权利义务且经其他共同诉讼人承认时，一人诉讼行为对他人发生效力。"
    "精确核验人数下限 `2 ≤ n`（`none` 保持未决）；无共同权利义务时即使他人同意也不依本款直接发生共同诉讼效力扩张。"
    (fun f =>
      let atLeastTwo := atLeastMinOpt 2 f.sidePartyCount
      { necessaryJoinder := atLeastTwo.and f.commonSubjectMatter
        ordinaryJoinder :=
          atLeastTwo.and
            (f.sameKindSubjectMatter.and
              (f.courtFindsJoinderAppropriate.and f.partiesConsentToJoinder))
        singleActBindsCoLitigants :=
          f.commonRightsAndObligations.and f.otherCoLitigantsRatifyAct })
    (supporting := [.related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 55, "2"⟩,
      "共同诉讼的一方当事人对诉讼标的有共同权利义务的，其中一人的诉讼行为经其他共同诉讼人承认，对其他共同诉讼人发生效力；对诉讼标的没有共同权利义务的，其中一人的诉讼行为对其他共同诉讼人不发生效力。"⟩)
      "第55条第2款共同诉讼人诉讼行为效力"])
    (externalFacts := ["一方或双方当事人人数、诉讼标的是否共同或同一种类、法院合并评估、当事人同意、共同权利义务及承认状态。"])

/-- 第55条全称三轨充要定理。 -/
theorem art55_joint_litigation_iff (f : Art55Facts) :
    ((art55Model.expected f).necessaryJoinder = .established ↔
      (∃ n, f.sidePartyCount = some n ∧ 2 ≤ n) ∧ f.commonSubjectMatter = .established) ∧
    ((art55Model.expected f).necessaryJoinder = .negated ↔
      (∃ n, f.sidePartyCount = some n ∧ n < 2) ∨ f.commonSubjectMatter = .negated) ∧
    ((art55Model.expected f).ordinaryJoinder = .established ↔
      (∃ n, f.sidePartyCount = some n ∧ 2 ≤ n) ∧
      f.sameKindSubjectMatter = .established ∧
      f.courtFindsJoinderAppropriate = .established ∧
      f.partiesConsentToJoinder = .established) ∧
    ((art55Model.expected f).ordinaryJoinder = .negated ↔
      (∃ n, f.sidePartyCount = some n ∧ n < 2) ∨
      f.sameKindSubjectMatter = .negated ∨
      f.courtFindsJoinderAppropriate = .negated ∨
      f.partiesConsentToJoinder = .negated) ∧
    ((art55Model.expected f).singleActBindsCoLitigants = .established ↔
      f.commonRightsAndObligations = .established ∧ f.otherCoLitigantsRatifyAct = .established) ∧
    ((art55Model.expected f).singleActBindsCoLitigants = .negated ↔
      f.commonRightsAndObligations = .negated ∨ f.otherCoLitigantsRatifyAct = .negated) := by
  simp only [art55Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, atLeastMinOpt_eq_established_iff, atLeastMinOpt_eq_negated_iff,
    and_self]

/-- 第56、57条共同明列的四类代表人须经被代表当事人同意的重大处分行为。 -/
@[legal_model, legal_non_action] inductive RepresentativeMajorAct where
  | modifyClaim
  | waiveClaim
  | admitOpposingClaim
  | enterSettlement
  deriving DecidableEq, Repr

/-- 第56条代表人须经特别同意的四类重大行为清单。 -/
@[legal_model] def art56MajorActs : LegalModel (List RepresentativeMajorAct) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 56, "1"⟩,
      "当事人一方人数众多的共同诉讼，可以由当事人推选代表人进行诉讼。代表人的诉讼行为对其所代表的当事人发生效力，但代表人变更、放弃诉讼请求或者承认对方当事人的诉讼请求，进行和解，必须经被代表的当事人同意。"⟩)
    "人数众多共同诉讼中，代表人一般诉讼行为直接对被代表人生效；但变更/放弃诉讼请求、承认对方请求、和解四类行为必须经被代表当事人同意。"
    "一般行为与四类重大处分行为在效力要件上严格分流。"
    [.modifyClaim, .waiveClaim, .admitOpposingClaim, .enterSettlement]

/-- 第56条代表人重大处分行为原文词项映射。 -/
@[legal_model] def art56MajorActsMapping : LegalModel.EnumerationMapping art56MajorActs :=
  art56MajorActs.mapAtoms [
    ("变更", .modifyClaim),
    ("放弃诉讼请求", .waiveClaim),
    ("承认对方当事人的诉讼请求", .admitOpposingClaim),
    ("进行和解", .enterSettlement)
  ]

/-- 第56条核验输入。 -/
@[legal_model] structure Art56Facts where
  isNumerousJointLitigation : FactStatus
  representativeElected : FactStatus
  majorActPerformed : RepresentativeMajorAct → FactStatus
  representedPartiesConsented : FactStatus

/-- 第56条：人数确定代表人诉讼中代表人诉讼行为对被代表当事人发生效力的判定。 -/
@[legal_model] def art56Model : LegalModel (Art56Facts → FactStatus) :=
  art56MajorActs.withExpected
    (fun f =>
      let isMajor := factAny (art56MajorActs.expected.map f.majorActPerformed)
      f.isNumerousJointLitigation.and
        (f.representativeElected.and (isMajor.not.or f.representedPartiesConsented)))
    (conclusion := "非重大处分行为经合法推选即生效；任一重大处分行为必须同时经被代表当事人同意方发生效力。")

/-- 第56条全称充要定理。 -/
theorem art56_fixed_representative_litigation_iff (f : Art56Facts) :
    (art56Model.expected f = .established ↔
      f.isNumerousJointLitigation = .established ∧
      f.representativeElected = .established ∧
      ((∀ a : RepresentativeMajorAct, f.majorActPerformed a = .negated) ∨
        f.representedPartiesConsented = .established)) ∧
    (art56Model.expected f = .negated ↔
      f.isNumerousJointLitigation = .negated ∨
      f.representativeElected = .negated ∨
      ((∃ a : RepresentativeMajorAct, f.majorActPerformed a = .established) ∧
        f.representedPartiesConsented = .negated)) := by
  have hAnyEst :
      factAny (art56MajorActs.expected.map f.majorActPerformed) = .established ↔
      ∃ a : RepresentativeMajorAct, f.majorActPerformed a = .established := by
    simp only [art56MajorActs, LegalModel.literal, factAny_eq_established_iff,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨_, ⟨a, _, rfl⟩, ha⟩; exact ⟨a, ha⟩
    · rintro ⟨a, ha⟩; exact ⟨_, ⟨a, by cases a <;> simp, rfl⟩, ha⟩
  have hAnyNeg :
      factAny (art56MajorActs.expected.map f.majorActPerformed) = .negated ↔
      ∀ a : RepresentativeMajorAct, f.majorActPerformed a = .negated := by
    simp only [art56MajorActs, LegalModel.literal, factAny_eq_negated_iff,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h a; exact h _ ⟨a, by cases a <;> simp, rfl⟩
    · rintro h _ ⟨a, _, rfl⟩; exact h a
  simp only [art56Model, LegalModel.withExpected, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff,
    factNot_eq_established_iff, factNot_eq_negated_iff, hAnyEst, hAnyNeg, and_self]

/-- 第57条核验输入：起诉时人数尚未确定的代表人诉讼公告登记、代表人产生、重大处分同意与裁判扩张效力。 -/
@[legal_model] structure Art57Facts where
  sameKindSubjectMatter : FactStatus
  numerousAndUnfixedAtFiling : FactStatus
  registeredClaimantsElectedRep : FactStatus
  courtConsultedAndAgreedRepWithRegistered : FactStatus
  isMajorDisposalAct : FactStatus
  representedPartiesConsented : FactStatus
  claimantRegistered : FactStatus
  unregisteredSuesWithinLimitation : FactStatus

/-- 第57条四轨输出：允许公告登记、代表人适格产生、代表行为生效、判决裁定约束该权利人（含未登记时效内起诉扩张）。 -/
@[legal_model] structure Art57Result where
  publicNoticeForRegistrationPermitted : FactStatus
  representativeValidlyDesignated : FactStatus
  representativeActEffective : FactStatus
  judgmentAppliesToClaimant : FactStatus
  deriving DecidableEq, Repr

/-- 第57条：人数不确定代表人诉讼的公告登记、代表人推选/商定、重大处分同意与判决扩张效力。 -/
@[legal_model] def art57Model : LegalModel (Art57Facts → Art57Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 57, "1"⟩,
      "诉讼标的是同一种类、当事人一方人数众多在起诉时人数尚未确定的，人民法院可以发出公告，说明案件情况和诉讼请求，通知权利人在一定期间向人民法院登记。"⟩)
    "起诉时人数未定的同种标的众多诉讼可公告登记；登记权利人推选代表人（推选不出由法院与登记权利人商定）；重大处分仍须经同意；裁判对全体登记人有效，未登记但在时效内起诉的亦适用该裁判。"
    "四个输出分量分别对应第57条第1、2、3、4款。"
    (fun f =>
      let repValid :=
        f.registeredClaimantsElectedRep.or
          (f.registeredClaimantsElectedRep.not.and f.courtConsultedAndAgreedRepWithRegistered)
      { publicNoticeForRegistrationPermitted :=
          f.sameKindSubjectMatter.and f.numerousAndUnfixedAtFiling
        representativeValidlyDesignated := repValid
        representativeActEffective :=
          repValid.and (f.isMajorDisposalAct.not.or f.representedPartiesConsented)
        judgmentAppliesToClaimant :=
          f.claimantRegistered.or (f.claimantRegistered.not.and f.unregisteredSuesWithinLimitation) })
    (supporting := [
      .related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 57, "2"⟩,
        "向人民法院登记的权利人可以推选代表人进行诉讼；推选不出代表人的，人民法院可以与参加登记的权利人商定代表人。"⟩)
        "第57条第2款代表人推选与商定",
      .related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 57, "3"⟩,
        "代表人的诉讼行为对其所代表的当事人发生效力，但代表人变更、放弃诉讼请求或者承认对方当事人的诉讼请求，进行和解，必须经被代表的当事人同意。"⟩)
        "第57条第3款代表人行为效力与重大处分同意",
      .related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 57, "4"⟩,
        "人民法院作出的判决、裁定，对参加登记的全体权利人发生效力。未参加登记的权利人在诉讼时效期间提起诉讼的，适用该判决、裁定。"⟩)
        "第57条第4款裁判扩张效力"
    ])
    (externalFacts := ["诉讼标的同种与人数未定事实、推选或商定代表人情况、是否重大处分及同意、权利人登记与时效内起诉状态。"])

/-- 第57条全称四轨充要定理。 -/
theorem art57_unfixed_representative_litigation_iff (f : Art57Facts) :
    ((art57Model.expected f).publicNoticeForRegistrationPermitted = .established ↔
      f.sameKindSubjectMatter = .established ∧ f.numerousAndUnfixedAtFiling = .established) ∧
    ((art57Model.expected f).publicNoticeForRegistrationPermitted = .negated ↔
      f.sameKindSubjectMatter = .negated ∨ f.numerousAndUnfixedAtFiling = .negated) ∧
    ((art57Model.expected f).representativeValidlyDesignated = .established ↔
      f.registeredClaimantsElectedRep = .established ∨
      (f.registeredClaimantsElectedRep = .negated ∧ f.courtConsultedAndAgreedRepWithRegistered = .established)) ∧
    ((art57Model.expected f).representativeValidlyDesignated = .negated ↔
      f.registeredClaimantsElectedRep = .negated ∧
      (f.registeredClaimantsElectedRep = .established ∨ f.courtConsultedAndAgreedRepWithRegistered = .negated)) ∧
    ((art57Model.expected f).representativeActEffective = .established ↔
      (f.registeredClaimantsElectedRep = .established ∨
        (f.registeredClaimantsElectedRep = .negated ∧ f.courtConsultedAndAgreedRepWithRegistered = .established)) ∧
      (f.isMajorDisposalAct = .negated ∨ f.representedPartiesConsented = .established)) ∧
    ((art57Model.expected f).representativeActEffective = .negated ↔
      (f.registeredClaimantsElectedRep = .negated ∧
        (f.registeredClaimantsElectedRep = .established ∨ f.courtConsultedAndAgreedRepWithRegistered = .negated)) ∨
      (f.isMajorDisposalAct = .established ∧ f.representedPartiesConsented = .negated)) ∧
    ((art57Model.expected f).judgmentAppliesToClaimant = .established ↔
      f.claimantRegistered = .established ∨
      (f.claimantRegistered = .negated ∧ f.unregisteredSuesWithinLimitation = .established)) ∧
    ((art57Model.expected f).judgmentAppliesToClaimant = .negated ↔
      f.claimantRegistered = .negated ∧
      (f.claimantRegistered = .established ∨ f.unregisteredSuesWithinLimitation = .negated)) := by
  simp only [art57Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff,
    factNot_eq_established_iff, factNot_eq_negated_iff, and_self]

/-- 第58条核验输入：民事公益诉讼（法定机关/组织起诉，及检察院在无适格主体或不诉时兜底起诉或支持起诉）。 -/
@[legal_model] structure Art58Facts where
  harmsSocialPublicInterest : FactStatus
  isStatutoryOrganOrRelevantOrg : FactStatus
  inEcoResourcesOrFoodDrugOrPublicInterestDomain : FactStatus
  eligibleOrganOrOrgExists : FactStatus
  eligibleOrganOrOrgFilesSuit : FactStatus

/-- 第58条三轨输出：法定机关/组织可提起公益诉讼、检察院可提起民事公益诉讼（前置顺位）、检察院可支持起诉。 -/
@[legal_model] structure Art58Result where
  organOrOrgMaySue : FactStatus
  procuratorateMaySue : FactStatus
  procuratorateMaySupportSuit : FactStatus
  deriving DecidableEq, Repr

/-- 第58条：民事公益诉讼双轨与检察机关后置顺位起诉及支持起诉规则。 -/
@[legal_model] def art58Model : LegalModel (Art58Facts → Art58Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 58, "2"⟩,
      "人民检察院在履行职责中发现破坏生态环境和资源保护、食品药品安全领域侵害众多消费者合法权益等损害社会公共利益的行为，在没有前款规定的机关和组织或者前款规定的机关和组织不提起诉讼的情况下，可以向人民法院提起诉讼。前款规定的机关或者组织提起诉讼的，人民检察院可以支持起诉。"⟩)
    "损害社会公共利益时，法定机关和有关组织有权起诉；人民检察院在无该等机关/组织或其不提起诉讼时方可自行提起民事公益诉讼，若该等机关/组织已起诉则检察院可支持起诉。"
    "精确刻画检察院起诉与支持起诉的互斥前置顺位，并保持三态未决。"
    (fun f =>
      { organOrOrgMaySue := f.harmsSocialPublicInterest.and f.isStatutoryOrganOrRelevantOrg
        procuratorateMaySue :=
          f.harmsSocialPublicInterest.and
            (f.inEcoResourcesOrFoodDrugOrPublicInterestDomain.and
              (f.eligibleOrganOrOrgExists.not.or f.eligibleOrganOrOrgFilesSuit.not))
        procuratorateMaySupportSuit :=
          f.harmsSocialPublicInterest.and
            (f.eligibleOrganOrOrgExists.and f.eligibleOrganOrOrgFilesSuit) })
    (supporting := [.related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 58, "1"⟩,
      "对污染环境、侵害众多消费者合法权益等损害社会公共利益的行为，法律规定的机关和有关组织可以向人民法院提起诉讼。"⟩)
      "第58条第1款法定机关和有关组织公益诉讼原告资格"])
    (externalFacts := ["行为是否损害社会公共利益、主体是否属法定机关/有关组织、是否涉生态环境/食药安全等公益领域、适格机关/组织是否存在及是否起诉。"])

/-- 第58条全称三轨充要定理。 -/
theorem art58_public_interest_litigation_iff (f : Art58Facts) :
    ((art58Model.expected f).organOrOrgMaySue = .established ↔
      f.harmsSocialPublicInterest = .established ∧ f.isStatutoryOrganOrRelevantOrg = .established) ∧
    ((art58Model.expected f).organOrOrgMaySue = .negated ↔
      f.harmsSocialPublicInterest = .negated ∨ f.isStatutoryOrganOrRelevantOrg = .negated) ∧
    ((art58Model.expected f).procuratorateMaySue = .established ↔
      f.harmsSocialPublicInterest = .established ∧
      f.inEcoResourcesOrFoodDrugOrPublicInterestDomain = .established ∧
      (f.eligibleOrganOrOrgExists = .negated ∨ f.eligibleOrganOrOrgFilesSuit = .negated)) ∧
    ((art58Model.expected f).procuratorateMaySue = .negated ↔
      f.harmsSocialPublicInterest = .negated ∨
      f.inEcoResourcesOrFoodDrugOrPublicInterestDomain = .negated ∨
      (f.eligibleOrganOrOrgExists = .established ∧ f.eligibleOrganOrOrgFilesSuit = .established)) ∧
    ((art58Model.expected f).procuratorateMaySupportSuit = .established ↔
      f.harmsSocialPublicInterest = .established ∧
      f.eligibleOrganOrOrgExists = .established ∧
      f.eligibleOrganOrOrgFilesSuit = .established) ∧
    ((art58Model.expected f).procuratorateMaySupportSuit = .negated ↔
      f.harmsSocialPublicInterest = .negated ∨
      f.eligibleOrganOrOrgExists = .negated ∨
      f.eligibleOrganOrOrgFilesSuit = .negated) := by
  simp only [art58Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff,
    factNot_eq_established_iff, factNot_eq_negated_iff, and_self]

/-- 第59条核验输入：有独三、无独三及第三人撤销之诉（含精确公历六个月起诉期限）。 -/
@[legal_model] structure Art59Facts where
  hasIndependentClaim : FactStatus
  hasLegalInterestInOutcome : FactStatus
  orderedToBearCivilLiability : FactStatus
  absentWithoutFaultOfSelf : FactStatus
  evidenceOfErroneousEffectiveInstrument : FactStatus
  harmsThirdPartyCivilRights : FactStatus
  filedAtOriginalIssuingCourt : FactStatus
  knowledgeDate : Ymd
  filingDate : Ymd
  schedule : DaySchedule

/-- 第59条四轨输出：有独三起诉权、无独三参加资格、判责无独三享当事人权义、第三人撤销之诉受理适格（含精确六个月公历期）。 -/
@[legal_model] structure Art59Result where
  independentThirdPartyMaySue : FactStatus
  nonIndependentThirdPartyMayJoin : FactStatus
  liableThirdPartyHasPartyRights : FactStatus
  revocationActionTimelyAndEligible : FactStatus
  deriving DecidableEq, Repr

/-- 第59条：第三人参加诉讼与第三人撤销之诉（自知道或应当知道权益受损之日起精确公历六个月内向原裁判法院起诉）。 -/
@[legal_model] def art59Model : LegalModel (Art59Facts → Art59Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 59, "3"⟩,
      "前两款规定的第三人，因不能归责于本人的事由未参加诉讼，但有证据证明发生法律效力的判决、裁定、调解书的部分或者全部内容错误，损害其民事权益的，可以自知道或者应当知道其民事权益受到损害之日起六个月内，向作出该判决、裁定、调解书的人民法院提起诉讼。人民法院经审理，诉讼请求成立的，应当改变或者撤销原判决、裁定、调解书；诉讼请求不成立的，驳回诉讼请求。"⟩)
    "有独立请求权第三人有权起诉；无独立请求权但有法律利害关系的第三人可申请或被通知参加诉讼，判决承担民事责任时享有当事人诉讼权义；前两款第三人因非归责于本人事由未参诉且举证生效文书错误受损时，可在知道或应当知道之日起精确公历六个月内向原审法院提起撤销之诉。"
    "六个月起诉期严格复用 `TimePeriod.computePeriodEnd (.months 6)`，精确处理月末截断（如 8 月 31 日至次年 2 月 28 日）并杜绝 180 天近似。"
    (fun f =>
      let isThirdParty := f.hasIndependentClaim.or f.hasLegalInterestInOutcome
      let withinSixMonths :=
        match computePeriodEnd f.knowledgeDate (.months 6) .excludeStartDay .rolloverToNextWorkday f.schedule with
        | .determined due => optBoolToFact (ymdLe? f.filingDate due)
        | .unknown _ => .undetermined
      { independentThirdPartyMaySue := f.hasIndependentClaim
        nonIndependentThirdPartyMayJoin := f.hasIndependentClaim.not.and f.hasLegalInterestInOutcome
        liableThirdPartyHasPartyRights :=
          f.hasIndependentClaim.not.and (f.hasLegalInterestInOutcome.and f.orderedToBearCivilLiability)
        revocationActionTimelyAndEligible :=
          isThirdParty.and
            (f.absentWithoutFaultOfSelf.and
              (f.evidenceOfErroneousEffectiveInstrument.and
                (f.harmsThirdPartyCivilRights.and
                  (f.filedAtOriginalIssuingCourt.and withinSixMonths)))) })
    (supporting := [
      .related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 59, "1"⟩,
        "对当事人双方的诉讼标的，第三人认为有独立请求权的，有权提起诉讼。"⟩)
        "第59条第1款有独立请求权第三人",
      .related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 59, "2"⟩,
        "对当事人双方的诉讼标的，第三人虽然没有独立请求权，但案件处理结果同他有法律上的利害关系的，可以申请参加诉讼，或者由人民法院通知他参加诉讼。人民法院判决承担民事责任的第三人，有当事人的诉讼权利义务。"⟩)
        "第59条第2款无独立请求权第三人及判责后当事人权义"
    ])
    (externalFacts := ["独立请求权或法律利害关系、是否判令担责、未参诉是否不可归责于本人、错判证据、权益受损、原裁判法院、知悉日与起诉日。"])

/-- 第59条全称四轨充要定理：锁定有独三、无独三、判责权义及第三人撤销之诉全量条件。 -/
theorem art59_third_party_and_revocation_iff (f : Art59Facts) :
    ((art59Model.expected f).independentThirdPartyMaySue = .established ↔
      f.hasIndependentClaim = .established) ∧
    ((art59Model.expected f).independentThirdPartyMaySue = .negated ↔
      f.hasIndependentClaim = .negated) ∧
    ((art59Model.expected f).nonIndependentThirdPartyMayJoin = .established ↔
      f.hasIndependentClaim = .negated ∧ f.hasLegalInterestInOutcome = .established) ∧
    ((art59Model.expected f).nonIndependentThirdPartyMayJoin = .negated ↔
      f.hasIndependentClaim = .established ∨ f.hasLegalInterestInOutcome = .negated) ∧
    ((art59Model.expected f).liableThirdPartyHasPartyRights = .established ↔
      f.hasIndependentClaim = .negated ∧ f.hasLegalInterestInOutcome = .established ∧
      f.orderedToBearCivilLiability = .established) ∧
    ((art59Model.expected f).liableThirdPartyHasPartyRights = .negated ↔
      f.hasIndependentClaim = .established ∨ f.hasLegalInterestInOutcome = .negated ∨
      f.orderedToBearCivilLiability = .negated) ∧
    ((art59Model.expected f).revocationActionTimelyAndEligible =
      ((f.hasIndependentClaim.or f.hasLegalInterestInOutcome).and
        (f.absentWithoutFaultOfSelf.and
          (f.evidenceOfErroneousEffectiveInstrument.and
            (f.harmsThirdPartyCivilRights.and
              (f.filedAtOriginalIssuingCourt.and
                (match computePeriodEnd f.knowledgeDate (.months 6) .excludeStartDay .rolloverToNextWorkday f.schedule with
                 | .determined due => optBoolToFact (ymdLe? f.filingDate due)
                 | .unknown _ => .undetermined))))))) := by
  simp only [art59Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factNot_eq_established_iff, factNot_eq_negated_iff, and_self]

/-- 第59条第3款精确公历六个月与月末截断边界见证：2024-08-31 知悉，2025-02-28 届满按期、2025-03-01 逾期。 -/
theorem art59_six_month_calendar_month_end_boundaries :
    (art59Model.expected
      { hasIndependentClaim := .established
        hasLegalInterestInOutcome := .negated
        orderedToBearCivilLiability := .negated
        absentWithoutFaultOfSelf := .established
        evidenceOfErroneousEffectiveInstrument := .established
        harmsThirdPartyCivilRights := .established
        filedAtOriginalIssuingCourt := .established
        knowledgeDate := ⟨2024, 8, 31⟩
        filingDate := ⟨2025, 2, 28⟩
        schedule := calendarOnlySchedule }).revocationActionTimelyAndEligible = .established ∧
    (art59Model.expected
      { hasIndependentClaim := .established
        hasLegalInterestInOutcome := .negated
        orderedToBearCivilLiability := .negated
        absentWithoutFaultOfSelf := .established
        evidenceOfErroneousEffectiveInstrument := .established
        harmsThirdPartyCivilRights := .established
        filedAtOriginalIssuingCourt := .established
        knowledgeDate := ⟨2024, 8, 31⟩
        filingDate := ⟨2025, 3, 1⟩
        schedule := calendarOnlySchedule }).revocationActionTimelyAndEligible = .negated := by
  decide

/-! ## 第二节 诉讼代理人（第60—65条） -/

/-- 第60条核验输入：无诉讼行为能力人法定代理与监护人互相推诿时法院指定。 -/
@[legal_model] structure Art60Facts where
  lacksLitigationCapacity : FactStatus
  isGuardian : FactStatus
  guardiansShirkResponsibilityMutually : FactStatus

/-- 第60条双轨输出：由监护人作为法定代理人代为诉讼、由法院指定其中一人代为诉讼。 -/
@[legal_model] structure Art60Result where
  guardianActsAsStatutoryAgent : FactStatus
  courtMustDesignateOneGuardian : FactStatus
  deriving DecidableEq, Repr

/-- 第60条：无诉讼行为能力人由监护人作为法定代理人；法定代理人互相推诿时由法院指定一人。 -/
@[legal_model] def art60Model : LegalModel (Art60Facts → Art60Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 60, "1"⟩,
      "无诉讼行为能力人由他的监护人作为法定代理人代为诉讼。法定代理人之间互相推诿代理责任的，由人民法院指定其中一人代为诉讼。"⟩)
    "无诉讼行为能力人由监护人法定代理；监护人之间互相推诿代理责任时触发人民法院指定一人代为诉讼的职权义务。"
    "自然人民事行为能力与监护人顺位另依《民法典》实体规定核定。"
    (fun f =>
      { guardianActsAsStatutoryAgent := f.lacksLitigationCapacity.and f.isGuardian
        courtMustDesignateOneGuardian :=
          f.lacksLitigationCapacity.and f.guardiansShirkResponsibilityMutually })
    (externalFacts := ["当事人是否无诉讼行为能力、代理人是否为监护人以及法定代理人之间是否互相推诿。"])

/-- 第60条全称双轨充要定理。 -/
theorem art60_statutory_agent_iff (f : Art60Facts) :
    ((art60Model.expected f).guardianActsAsStatutoryAgent = .established ↔
      f.lacksLitigationCapacity = .established ∧ f.isGuardian = .established) ∧
    ((art60Model.expected f).guardianActsAsStatutoryAgent = .negated ↔
      f.lacksLitigationCapacity = .negated ∨ f.isGuardian = .negated) ∧
    ((art60Model.expected f).courtMustDesignateOneGuardian = .established ↔
      f.lacksLitigationCapacity = .established ∧ f.guardiansShirkResponsibilityMutually = .established) ∧
    ((art60Model.expected f).courtMustDesignateOneGuardian = .negated ↔
      f.lacksLitigationCapacity = .negated ∨ f.guardiansShirkResponsibilityMutually = .negated) := by
  simp only [art60Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-- 第61条第2款明列的三类可被委托为诉讼代理人的人员身份。 -/
@[legal_model, legal_non_action] inductive Art61AgentQualification where
  | lawyerOrBasicLegalServiceWorker
  | closeRelativeOrStaffMember
  | recommendedCitizenByCommunityUnitOrOrg
  deriving DecidableEq, Repr

/-- 第61条适格委托诉讼代理人清单。 -/
@[legal_model] def art61Qualifications : LegalModel (List Art61AgentQualification) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 61, "2"⟩,
      "下列人员可以被委托为诉讼代理人：\n\n（一）律师、基层法律服务工作者；\n\n（二）当事人的近亲属或者工作人员；\n\n（三）当事人所在社区、单位以及有关社会团体推荐的公民。"⟩)
    "委托诉讼代理人严格限定在三类法定身份范围之内，且每方当事人/法定代理人可委托人数为 1 至 2 人。"
    "封闭列举三类资格，不扩展至无推荐的普通公民。"
    [.lawyerOrBasicLegalServiceWorker, .closeRelativeOrStaffMember, .recommendedCitizenByCommunityUnitOrOrg]

/-- 第61条适格代理人原文词项映射。 -/
@[legal_model] def art61QualificationsMapping :
    LegalModel.EnumerationMapping art61Qualifications :=
  art61Qualifications.mapAtoms [
    ("律师、基层法律服务工作者", .lawyerOrBasicLegalServiceWorker),
    ("当事人的近亲属或者工作人员", .closeRelativeOrStaffMember),
    ("当事人所在社区、单位以及有关社会团体推荐的公民", .recommendedCitizenByCommunityUnitOrOrg)
  ]

/-- 第61条核验输入：委托人数（1至2人）与代理人身份资格。 -/
@[legal_model] structure Art61Facts where
  appointedCount : Option Nat
  qualificationMet : Art61AgentQualification → FactStatus

/-- 第61条：委托一至二人且代理人符合三类法定资格之一。 -/
@[legal_model] def art61Model : LegalModel (Art61Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 61, "1"⟩, "当事人、法定代理人可以委托一至二人作为诉讼代理人。"⟩)
    "合法委托诉讼代理人须同时满足人数在 1 至 2 人区间（`1 ≤ n ≤ 2`）且代理人属于第2款三类法定人员之一。"
    "0 人不构成委托代理，3 人及以上超额禁止；人数未知（`none`）保留 `.undetermined`。"
    (fun f =>
      let countValid := (atLeastMinOpt 1 f.appointedCount).and (withinMaxOpt 2 f.appointedCount)
      countValid.and (factAny (art61Qualifications.expected.map f.qualificationMet)))
    (supporting := [.related art61Qualifications.reading.source "第61条第2款三类委托诉讼代理人资格"])
    (externalFacts := ["委托诉讼代理人人数及受托人是否符合三类法定资格之一。"])

/-- 第61条全称充要定理：锁定 `1 ≤ n ≤ 2` 精确区间与三类资格析取。 -/
theorem art61_entrusted_agent_limit_and_qual_iff (f : Art61Facts) :
    (art61Model.expected f = .established ↔
      (∃ n, f.appointedCount = some n ∧ 1 ≤ n ∧ n ≤ 2) ∧
      ∃ q : Art61AgentQualification, f.qualificationMet q = .established) ∧
    (art61Model.expected f = .negated ↔
      (∃ n, f.appointedCount = some n ∧ (n < 1 ∨ 2 < n)) ∨
      ∀ q : Art61AgentQualification, f.qualificationMet q = .negated) := by
  have hCountEst :
      (atLeastMinOpt 1 f.appointedCount).and (withinMaxOpt 2 f.appointedCount) = .established ↔
      ∃ n, f.appointedCount = some n ∧ 1 ≤ n ∧ n ≤ 2 := by
    cases f.appointedCount with
    | none => simp [atLeastMinOpt, withinMaxOpt, FactStatus.and]
    | some n =>
      simp only [FactStatus.and_eq_established_iff, atLeastMinOpt_eq_established_iff,
        withinMaxOpt_eq_established_iff, Option.some.injEq, exists_eq_left']
  have hCountNeg :
      (atLeastMinOpt 1 f.appointedCount).and (withinMaxOpt 2 f.appointedCount) = .negated ↔
      ∃ n, f.appointedCount = some n ∧ (n < 1 ∨ 2 < n) := by
    cases f.appointedCount with
    | none => simp [atLeastMinOpt, withinMaxOpt, FactStatus.and]
    | some n =>
      simp only [factAnd_eq_negated_iff, atLeastMinOpt_eq_negated_iff,
        withinMaxOpt_eq_negated_iff, Option.some.injEq, exists_eq_left']
  have hQEst :
      factAny (art61Qualifications.expected.map f.qualificationMet) = .established ↔
      ∃ q : Art61AgentQualification, f.qualificationMet q = .established := by
    simp only [art61Qualifications, LegalModel.literal, factAny_eq_established_iff,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨_, ⟨q, _, rfl⟩, hq⟩; exact ⟨q, hq⟩
    · rintro ⟨q, hq⟩; exact ⟨_, ⟨q, by cases q <;> simp, rfl⟩, hq⟩
  have hQNeg :
      factAny (art61Qualifications.expected.map f.qualificationMet) = .negated ↔
      ∀ q : Art61AgentQualification, f.qualificationMet q = .negated := by
    simp only [art61Qualifications, LegalModel.literal, factAny_eq_negated_iff,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h q; exact h _ ⟨q, by cases q <;> simp, rfl⟩
    · rintro h _ ⟨q, _, rfl⟩; exact h q
  simp only [art61Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, hCountEst, hCountNeg, hQEst, hQNeg, and_self]

/-- 第62条第2款明列的六类必须取得特别授权的诉讼行为。 -/
@[legal_model, legal_non_action] inductive Art62SpecialAuthAct where
  | admitClaim
  | waiveClaim
  | modifyClaim
  | settle
  | fileCounterclaim
  | fileAppeal
  deriving DecidableEq, Repr

/-- 第62条特别授权六项行为清单。 -/
@[legal_model] def art62SpecialActs : LegalModel (List Art62SpecialAuthAct) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 62, "2"⟩,
      "授权委托书必须记明委托事项和权限。诉讼代理人代为承认、放弃、变更诉讼请求，进行和解，提起反诉或者上诉，必须有委托人的特别授权。"⟩)
    "授权委托书须记明委托事项和权限，实施承认/放弃/变更诉讼请求、和解、提起反诉或上诉六项行为之一必须取得特别授权。"
    "一般授权不含此六项处分权。"
    [.admitClaim, .waiveClaim, .modifyClaim, .settle, .fileCounterclaim, .fileAppeal]

/-- 第62条特别授权行为原文词项映射。 -/
@[legal_model] def art62SpecialActsMapping : LegalModel.EnumerationMapping art62SpecialActs :=
  art62SpecialActs.mapAtoms [
    ("承认", .admitClaim),
    ("放弃", .waiveClaim),
    ("变更诉讼请求", .modifyClaim),
    ("进行和解", .settle),
    ("提起反诉", .fileCounterclaim),
    ("上诉", .fileAppeal)
  ]

/-- 第62条核验输入：授权委托书形式、特别授权及侨居国外中国公民公证/证明路径。 -/
@[legal_model] structure Art62Facts where
  poaSubmittedWithSignatureOrSeal : FactStatus
  scopeAndAuthoritySpecified : FactStatus
  specialActPerformed : Art62SpecialAuthAct → FactStatus
  hasSpecialAuthorization : FactStatus
  sentFromAbroadByOverseasPRCCitizen : FactStatus
  certifiedByPRCEmbassyOrConsulate : FactStatus
  noPRCEmbassyInHostCountry : FactStatus
  certifiedByThirdCountryThenPRC : FactStatus
  certifiedByLocalPatrioticOverseasChineseOrg : FactStatus

/-- 第62条：授权委托书形式要件、特别授权要件与侨居国外认证三路径全量核验。 -/
@[legal_model] def art62Model : LegalModel (Art62Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 62, "1"⟩,
      "委托他人代为诉讼，必须向人民法院提交由委托人签名或者盖章的授权委托书。"⟩)
    "合法委托代理须提交签名或盖章并载明事项权限的授权委托书；涉及六类特别授权行为须具特别授权；侨居国外中国公民从国外寄交或托交时，须经驻该国使领馆证明，无使领馆时经第三国使领馆转驻该第三国中国使领馆证明或当地爱国华侨团体证明。"
    "三款要求层层合取，境外认证仅在从国外寄交/托交时激活。"
    (fun f =>
      let needsSpecial := factAny (art62SpecialActs.expected.map f.specialActPerformed)
      let specialOk := needsSpecial.not.or f.hasSpecialAuthorization
      let overseasCertOk :=
        f.sentFromAbroadByOverseasPRCCitizen.not.or
          (f.certifiedByPRCEmbassyOrConsulate.or
            (f.noPRCEmbassyInHostCountry.and
              (f.certifiedByThirdCountryThenPRC.or f.certifiedByLocalPatrioticOverseasChineseOrg)))
      f.poaSubmittedWithSignatureOrSeal.and
        (f.scopeAndAuthoritySpecified.and (specialOk.and overseasCertOk)))
    (supporting := [
      .related art62SpecialActs.reading.source "第62条第2款委托事项权限及六项特别授权",
      .related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 62, "3"⟩,
        "侨居在国外的中华人民共和国公民从国外寄交或者托交的授权委托书，必须经中华人民共和国驻该国的使领馆证明；没有使领馆的，由与中华人民共和国有外交关系的第三国驻该国的使领馆证明，再转由中华人民共和国驻该第三国使领馆证明，或者由当地的爱国华侨团体证明。"⟩)
        "第62条第3款侨居国外中国公民授权委托书认证路径"
    ])
    (externalFacts := ["授权委托书签章及事项权限记载、是否涉及六类特别授权及是否获特别授权、是否侨居国外寄交托交及认证完成状态。"])

/-- 第62条全称充要定理。 -/
theorem art62_power_of_attorney_iff (f : Art62Facts) :
    (art62Model.expected f = .established ↔
      f.poaSubmittedWithSignatureOrSeal = .established ∧
      f.scopeAndAuthoritySpecified = .established ∧
      ((∀ a : Art62SpecialAuthAct, f.specialActPerformed a = .negated) ∨
        f.hasSpecialAuthorization = .established) ∧
      (f.sentFromAbroadByOverseasPRCCitizen = .negated ∨
        f.certifiedByPRCEmbassyOrConsulate = .established ∨
        (f.noPRCEmbassyInHostCountry = .established ∧
          (f.certifiedByThirdCountryThenPRC = .established ∨
            f.certifiedByLocalPatrioticOverseasChineseOrg = .established)))) ∧
    (art62Model.expected f = .negated ↔
      f.poaSubmittedWithSignatureOrSeal = .negated ∨
      f.scopeAndAuthoritySpecified = .negated ∨
      ((∃ a : Art62SpecialAuthAct, f.specialActPerformed a = .established) ∧
        f.hasSpecialAuthorization = .negated) ∨
      (f.sentFromAbroadByOverseasPRCCitizen = .established ∧
        f.certifiedByPRCEmbassyOrConsulate = .negated ∧
        (f.noPRCEmbassyInHostCountry = .negated ∨
          (f.certifiedByThirdCountryThenPRC = .negated ∧
            f.certifiedByLocalPatrioticOverseasChineseOrg = .negated)))) := by
  have hSpecEst :
      factAny (art62SpecialActs.expected.map f.specialActPerformed) = .established ↔
      ∃ a : Art62SpecialAuthAct, f.specialActPerformed a = .established := by
    simp only [art62SpecialActs, LegalModel.literal, factAny_eq_established_iff,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨_, ⟨a, _, rfl⟩, ha⟩; exact ⟨a, ha⟩
    · rintro ⟨a, ha⟩; exact ⟨_, ⟨a, by cases a <;> simp, rfl⟩, ha⟩
  have hSpecNeg :
      factAny (art62SpecialActs.expected.map f.specialActPerformed) = .negated ↔
      ∀ a : Art62SpecialAuthAct, f.specialActPerformed a = .negated := by
    simp only [art62SpecialActs, LegalModel.literal, factAny_eq_negated_iff,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h a; exact h _ ⟨a, by cases a <;> simp, rfl⟩
    · rintro h _ ⟨a, _, rfl⟩; exact h a
  simp only [art62Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff,
    factNot_eq_established_iff, factNot_eq_negated_iff, hSpecEst, hSpecNeg, and_self]

/-- 第63条核验输入：诉讼代理权限变更或解除的程序义务。 -/
@[legal_model] structure Art63Facts where
  authorityModifiedOrRevoked : FactStatus
  partyNotifiedCourtInWriting : FactStatus
  courtNotifiedOpposingParty : FactStatus

/-- 第63条：权限变更或解除时须书面告知法院并由法院通知对方当事人。 -/
@[legal_model] def art63Model : LegalModel (Art63Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 63, "1"⟩,
      "诉讼代理人的权限如果变更或者解除，当事人应当书面告知人民法院，并由人民法院通知对方当事人。"⟩)
    "诉讼代理权限发生变更或解除时，须完成当事人书面告知法院与法院通知对方当事人两步程序。"
    "未发生权限变更或解除时不触发本条程序义务（返回否定表示本条变更程序未启动）。"
    (fun f =>
      f.authorityModifiedOrRevoked.and
        (f.partyNotifiedCourtInWriting.and f.courtNotifiedOpposingParty))
    (externalFacts := ["代理权限是否变更或解除、当事人是否书面告知法院以及法院是否已通知对方当事人。"])

/-- 第63条全称充要定理。 -/
theorem art63_authority_change_notice_iff (f : Art63Facts) :
    (art63Model.expected f = .established ↔
      f.authorityModifiedOrRevoked = .established ∧
      f.partyNotifiedCourtInWriting = .established ∧
      f.courtNotifiedOpposingParty = .established) ∧
    (art63Model.expected f = .negated ↔
      f.authorityModifiedOrRevoked = .negated ∨
      f.partyNotifiedCourtInWriting = .negated ∨
      f.courtNotifiedOpposingParty = .negated) := by
  simp only [art63Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-- 第64条核验输入：代理诉讼的律师和其他诉讼代理人调查取证与查阅材料权。 -/
@[legal_model] structure Art64Facts where
  isEntrustedLawyerOrOtherAgent : FactStatus
  withinSPCAccessScope : FactStatus

/-- 第64条双轨输出：享有调查收集证据权、享有查阅本案有关材料权。 -/
@[legal_model] structure Art64Result where
  mayInvestigateAndCollectEvidence : FactStatus
  mayInspectCaseMaterials : FactStatus
  deriving DecidableEq, Repr

/-- 第64条：代理诉讼的律师和其他诉讼代理人有权调查收集证据，可以按最高院规定查阅本案有关材料。 -/
@[legal_model] def art64Model : LegalModel (Art64Facts → Art64Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 64, "1"⟩,
      "代理诉讼的律师和其他诉讼代理人有权调查收集证据，可以查阅本案有关材料。查阅本案有关材料的范围和办法由最高人民法院规定。"⟩)
    "代理诉讼的律师及其他诉讼代理人享有调查收集证据权，并在最高人民法院规定范围内享有查阅本案有关材料权。"
    "律师与其他诉讼代理人在实务调查令细则上的差异由配套司法解释另行规范。"
    (fun f =>
      { mayInvestigateAndCollectEvidence := f.isEntrustedLawyerOrOtherAgent
        mayInspectCaseMaterials := f.isEntrustedLawyerOrOtherAgent.and f.withinSPCAccessScope })
    (externalFacts := ["主体是否为本案代理诉讼的律师或其他诉讼代理人、查阅范围是否符合最高院规定。"])

/-- 第64条全称双轨充要定理。 -/
theorem art64_agent_evidence_and_inspection_iff (f : Art64Facts) :
    ((art64Model.expected f).mayInvestigateAndCollectEvidence = .established ↔
      f.isEntrustedLawyerOrOtherAgent = .established) ∧
    ((art64Model.expected f).mayInvestigateAndCollectEvidence = .negated ↔
      f.isEntrustedLawyerOrOtherAgent = .negated) ∧
    ((art64Model.expected f).mayInspectCaseMaterials = .established ↔
      f.isEntrustedLawyerOrOtherAgent = .established ∧ f.withinSPCAccessScope = .established) ∧
    ((art64Model.expected f).mayInspectCaseMaterials = .negated ↔
      f.isEntrustedLawyerOrOtherAgent = .negated ∨ f.withinSPCAccessScope = .negated) := by
  simp only [art64Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-- 第65条核验输入：离婚案件有诉讼代理人时的本人出庭义务及例外处理。 -/
@[legal_model] structure Art65Facts where
  isDivorceCaseWithAgent : FactStatus
  unableToExpressWill : FactStatus
  partyAppearedInPerson : FactStatus
  specialCircumstancesPreventAppearance : FactStatus
  writtenOpinionSubmitted : FactStatus

/-- 第65条：离婚案件有诉讼代理人时的出庭/书面意见合规判定。 -/
@[legal_model] def art65Model : LegalModel (Art65Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 65, "1"⟩,
      "离婚案件有诉讼代理人的，本人除不能表达意思的以外，仍应出庭；确因特殊情况无法出庭的，必须向人民法院提交书面意见。"⟩)
    "离婚案件虽有诉讼代理人，除本人不能表达意思外仍应亲自出庭；确因特殊情况无法出庭的，必须向法院提交书面意见方为合规。"
    "三条合法路径（不能表达意思、本人亲自出庭、确因特殊情况无法出庭并提交书面意见）清晰分流，缺一即违背本条义务。"
    (fun f =>
      f.isDivorceCaseWithAgent.and
        (f.unableToExpressWill.or
          (f.partyAppearedInPerson.or
            (f.specialCircumstancesPreventAppearance.and f.writtenOpinionSubmitted))))
    (externalFacts := ["是否属有诉讼代理人的离婚案件、本人能否表达意思、是否亲自出庭、是否存在无法出庭特殊情况及是否提交书面意见。"])

/-- 第65条全称充要定理。 -/
theorem art65_divorce_personal_appearance_iff (f : Art65Facts) :
    (art65Model.expected f = .established ↔
      f.isDivorceCaseWithAgent = .established ∧
      (f.unableToExpressWill = .established ∨
       f.partyAppearedInPerson = .established ∨
       (f.specialCircumstancesPreventAppearance = .established ∧
        f.writtenOpinionSubmitted = .established))) ∧
    (art65Model.expected f = .negated ↔
      f.isDivorceCaseWithAgent = .negated ∨
      (f.unableToExpressWill = .negated ∧
       f.partyAppearedInPerson = .negated ∧
       (f.specialCircumstancesPreventAppearance = .negated ∨
        f.writtenOpinionSubmitted = .negated))) := by
  simp only [art65Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff, and_self]

end CnLaw.Semantics.Procedural.CivilProcedurePart1.PartiesAndAgents
