import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Procedural.CivilProcedurePart1.GeneralPrinciples

/-!
# 《中华人民共和国民事诉讼法》第一编总则第二章：管辖（第18—34、36—39条）

- 官方法源：《中华人民共和国民事诉讼法》（2023年修正，2024年1月1日施行，`cn_09_003`）。
- 覆盖范围：
  - 第一节 级别管辖（第18—21条）；
  - 第二节 地域管辖（第22—34条；第35条协议管辖已由仓库既有专题 `CivilProcedure.OrdinaryTrial` 覆盖，本文件不重复建模或登记）；
  - 第三节 移送管辖和指定管辖（第36—39条）。
- 共计 21 条未登记条款；全部采用三值 `FactStatus` 并证成覆盖所有输入与输出分量的全称成立/否定充要定理。
-/

namespace CnLaw.Semantics.Procedural.CivilProcedurePart1.Jurisdiction

open CnLaw CnLaw.Organization CnLaw.LawSource
open CnLaw.Semantics.Procedural.CivilProcedurePart1.GeneralPrinciples

/-! ## 第一节 级别管辖（第18—21条） -/

/-- 第18条核验输入：第一审民事案件及是否存在本法另有规定的级别管辖例外。 -/
@[legal_model] structure Art18Facts where
  isFirstInstanceCivilCase : FactStatus
  otherStatutoryJurisdictionRuleApplies : FactStatus

/-- 第18条：基层人民法院管辖第一审民事案件，但本法另有规定的除外。 -/
@[legal_model] def art18Model : LegalModel (Art18Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 18, "1"⟩, "基层人民法院管辖第一审民事案件，但本法另有规定的除外。"⟩)
    "第一审民事案件原则上由基层人民法院管辖，仅当本法另有规定（如第19—21条）时排除基层法院管辖。"
    "仅刻画基层法院第一审级别管辖原则及但书排除结构。"
    (fun f => f.isFirstInstanceCivilCase.and f.otherStatutoryJurisdictionRuleApplies.not)
    (externalFacts := ["案件是否为第一审民事案件、是否存在本法另行规定的中级/高级/最高法院级别管辖情形。"])

/-- 第18条全称充要定理。 -/
theorem art18_basic_court_jurisdiction_iff (f : Art18Facts) :
    (art18Model.expected f = .established ↔
      f.isFirstInstanceCivilCase = .established ∧
      f.otherStatutoryJurisdictionRuleApplies = .negated) ∧
    (art18Model.expected f = .negated ↔
      f.isFirstInstanceCivilCase = .negated ∨
      f.otherStatutoryJurisdictionRuleApplies = .established) := by
  simp only [art18Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factNot_eq_established_iff, factNot_eq_negated_iff, and_self]

/-- 第19条明列的中级人民法院第一审管辖三类情形。 -/
@[legal_model, legal_non_action] inductive Art19Ground where
  | majorForeignRelated
  | majorImpactInJurisdiction
  | spcDesignated
  deriving DecidableEq, Repr

/-- 第19条中级人民法院一审管辖事由清单。 -/
@[legal_model] def art19Grounds : LegalModel (List Art19Ground) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 19, "1"⟩,
      "中级人民法院管辖下列第一审民事案件：\n\n（一）重大涉外案件；\n\n（二）在本辖区有重大影响的案件；\n\n（三）最高人民法院确定由中级人民法院管辖的案件。"⟩)
    "中级人民法院管辖重大涉外、本辖区有重大影响或最高人民法院确定由中院管辖的第一审民事案件。"
    "三项事由呈析取关系，任一成立即触发中级人民法院第一审级别管辖。"
    [.majorForeignRelated, .majorImpactInJurisdiction, .spcDesignated]

/-- 第19条中级法院管辖事由原文词项映射。 -/
@[legal_model] def art19GroundsMapping : LegalModel.EnumerationMapping art19Grounds :=
  art19Grounds.mapAtoms [
    ("重大涉外案件", .majorForeignRelated),
    ("在本辖区有重大影响的案件", .majorImpactInJurisdiction),
    ("最高人民法院确定由中级人民法院管辖的案件", .spcDesignated)
  ]

/-- 第19条核验输入。 -/
@[legal_model] structure Art19Facts where
  isFirstInstanceCivilCase : FactStatus
  groundPresent : Art19Ground → FactStatus

/-- 第19条：第一审民事案件符合三类情形之一时，由中级人民法院管辖。 -/
@[legal_model] def art19Model : LegalModel (Art19Facts → FactStatus) :=
  art19Grounds.withExpected
    (fun f => f.isFirstInstanceCivilCase.and (factAny (art19Grounds.expected.map f.groundPresent)))
    (conclusion := "第一审民事案件符合重大涉外、本辖区重大影响或最高院指定三项之一即由中院管辖。")

/-- 第19条全称充要定理。 -/
theorem art19_intermediate_court_jurisdiction_iff (f : Art19Facts) :
    (art19Model.expected f = .established ↔
      f.isFirstInstanceCivilCase = .established ∧
      ∃ g : Art19Ground, f.groundPresent g = .established) ∧
    (art19Model.expected f = .negated ↔
      f.isFirstInstanceCivilCase = .negated ∨
      ∀ g : Art19Ground, f.groundPresent g = .negated) := by
  constructor
  · simp only [art19Model, LegalModel.withExpected, art19Grounds, LegalModel.literal,
      FactStatus.and_eq_established_iff, factAny_eq_established_iff,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨h1, _, ⟨g, _, rfl⟩, hg⟩
      exact ⟨h1, g, hg⟩
    · rintro ⟨h1, g, hg⟩
      exact ⟨h1, _, ⟨g, by cases g <;> simp, rfl⟩, hg⟩
  · simp only [art19Model, LegalModel.withExpected, art19Grounds, LegalModel.literal,
      factAnd_eq_negated_iff, factAny_eq_negated_iff,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h1 | h2)
      · exact Or.inl h1
      · exact Or.inr (fun g => h2 _ ⟨g, by cases g <;> simp, rfl⟩)
    · rintro (h1 | h2)
      · exact Or.inl h1
      · exact Or.inr (by rintro _ ⟨g, _, rfl⟩; exact h2 g)

/-- 第20条核验输入。 -/
@[legal_model] structure Art20Facts where
  isFirstInstanceCivilCase : FactStatus
  majorImpactInHighCourtJurisdiction : FactStatus

/-- 第20条：高级人民法院管辖在本辖区有重大影响的第一审民事案件。 -/
@[legal_model] def art20Model : LegalModel (Art20Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 20, "1"⟩, "高级人民法院管辖在本辖区有重大影响的第一审民事案件。"⟩)
    "第一审民事案件在本高级人民法院辖区有重大影响时由高级人民法院管辖。"
    "具体标的额与重大影响认定标准由最高人民法院级别管辖规定进一步细化。"
    (fun f => f.isFirstInstanceCivilCase.and f.majorImpactInHighCourtJurisdiction)
    (externalFacts := ["案件是否为第一审民事案件、是否在本高级人民法院辖区有重大影响。"])

/-- 第20条全称充要定理。 -/
theorem art20_high_court_jurisdiction_iff (f : Art20Facts) :
    (art20Model.expected f = .established ↔
      f.isFirstInstanceCivilCase = .established ∧
      f.majorImpactInHighCourtJurisdiction = .established) ∧
    (art20Model.expected f = .negated ↔
      f.isFirstInstanceCivilCase = .negated ∨
      f.majorImpactInHighCourtJurisdiction = .negated) := by
  simp only [art20Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-- 第21条明列的最高人民法院第一审管辖两类情形。 -/
@[legal_model, legal_non_action] inductive Art21Ground where
  | nationwideMajorImpact
  | spcDeemsAppropriate
  deriving DecidableEq, Repr

/-- 第21条最高人民法院一审管辖事由清单。 -/
@[legal_model] def art21Grounds : LegalModel (List Art21Ground) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 21, "1"⟩,
      "最高人民法院管辖下列第一审民事案件：\n\n（一）在全国有重大影响的案件；\n\n（二）认为应当由本院审理的案件。"⟩)
    "最高人民法院管辖在全国有重大影响或认为应当由本院审理的第一审民事案件。"
    "两项事由呈析取关系，任一成立即触发最高人民法院第一审管辖。"
    [.nationwideMajorImpact, .spcDeemsAppropriate]

/-- 第21条最高法院管辖事由原文词项映射。 -/
@[legal_model] def art21GroundsMapping : LegalModel.EnumerationMapping art21Grounds :=
  art21Grounds.mapAtoms [
    ("在全国有重大影响的案件", .nationwideMajorImpact),
    ("认为应当由本院审理的案件", .spcDeemsAppropriate)
  ]

/-- 第21条核验输入。 -/
@[legal_model] structure Art21Facts where
  isFirstInstanceCivilCase : FactStatus
  groundPresent : Art21Ground → FactStatus

/-- 第21条：第一审民事案件符合全国重大影响或最高院认为应当由本院审理之一即由最高院管辖。 -/
@[legal_model] def art21Model : LegalModel (Art21Facts → FactStatus) :=
  art21Grounds.withExpected
    (fun f => f.isFirstInstanceCivilCase.and (factAny (art21Grounds.expected.map f.groundPresent)))
    (conclusion := "第一审民事案件满足全国重大影响或最高院认为应当审理两项之一即由最高院管辖。")

/-- 第21条全称充要定理。 -/
theorem art21_supreme_court_jurisdiction_iff (f : Art21Facts) :
    (art21Model.expected f = .established ↔
      f.isFirstInstanceCivilCase = .established ∧
      ∃ g : Art21Ground, f.groundPresent g = .established) ∧
    (art21Model.expected f = .negated ↔
      f.isFirstInstanceCivilCase = .negated ∨
      ∀ g : Art21Ground, f.groundPresent g = .negated) := by
  constructor
  · simp only [art21Model, LegalModel.withExpected, art21Grounds, LegalModel.literal,
      FactStatus.and_eq_established_iff, factAny_eq_established_iff,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨h1, _, ⟨g, _, rfl⟩, hg⟩
      exact ⟨h1, g, hg⟩
    · rintro ⟨h1, g, hg⟩
      exact ⟨h1, _, ⟨g, by cases g <;> simp, rfl⟩, hg⟩
  · simp only [art21Model, LegalModel.withExpected, art21Grounds, LegalModel.literal,
      factAnd_eq_negated_iff, factAny_eq_negated_iff,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h1 | h2)
      · exact Or.inl h1
      · exact Or.inr (fun g => h2 _ ⟨g, by cases g <;> simp, rfl⟩)
    · rintro (h1 | h2)
      · exact Or.inl h1
      · exact Or.inr (by rintro _ ⟨g, _, rfl⟩; exact h2 g)

/-! ## 第二节 地域管辖（第22—34条；第35条由既有模块覆盖） -/

/-- 第22条核验输入：被告类型（公民 vs 法人或其他组织）、住所地/经常居住地一致与否及多被告跨辖区情形。 -/
@[legal_model] structure Art22Facts where
  defendantIsCitizen : FactStatus
  domicileDiffersFromHabitualResidence : FactStatus
  courtAtDefendantDomicile : FactStatus
  courtAtDefendantHabitualResidence : FactStatus
  defendantIsLegalPersonOrOtherOrg : FactStatus
  multipleDefendantsAcrossDistricts : FactStatus
  courtAtAnyDefendantsForum : FactStatus

/-- 第22条三款输出：对公民一般管辖、对法人或其他组织一般管辖、多被告跨辖区共同管辖。 -/
@[legal_model] structure Art22Result where
  citizenForumJurisdiction : FactStatus
  orgForumJurisdiction : FactStatus
  multiDefendantJurisdiction : FactStatus
  deriving DecidableEq, Repr

/-- 第22条：原告就被告一般地域管辖规则（含经常居住地优先及多被告共同管辖）。 -/
@[legal_model] def art22Model : LegalModel (Art22Facts → Art22Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 22, "1"⟩,
      "对公民提起的民事诉讼，由被告住所地人民法院管辖；被告住所地与经常居住地不一致的，由经常居住地人民法院管辖。"⟩)
    "对公民起诉在住所地与经常居住地不一致时优先由经常居住地法院管辖、一致时由住所地法院管辖；对法人或其他组织起诉由被告住所地法院管辖；多被告跨辖区时各该法院均有管辖权。"
    "三个输出分量分别对应第22条第1、2、3款，互不覆盖。"
    (fun f =>
      let citizenByDomicile := f.domicileDiffersFromHabitualResidence.not.and f.courtAtDefendantDomicile
      let citizenByHabitual := f.domicileDiffersFromHabitualResidence.and f.courtAtDefendantHabitualResidence
      { citizenForumJurisdiction := f.defendantIsCitizen.and (citizenByDomicile.or citizenByHabitual)
        orgForumJurisdiction := f.defendantIsLegalPersonOrOtherOrg.and f.courtAtDefendantDomicile
        multiDefendantJurisdiction := f.multipleDefendantsAcrossDistricts.and f.courtAtAnyDefendantsForum })
    (supporting := [
      .related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 22, "2"⟩, "对法人或者其他组织提起的民事诉讼，由被告住所地人民法院管辖。"⟩)
        "第22条第2款对法人或其他组织的一般地域管辖",
      .related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 22, "3"⟩,
        "同一诉讼的几个被告住所地、经常居住地在两个以上人民法院辖区的，各该人民法院都有管辖权。"⟩)
        "第22条第3款多被告跨辖区共同管辖"
    ])
    (externalFacts := ["被告身份类别、住所地与经常居住地是否一致、受诉法院所在地及是否存在多个被告跨辖区。"])

/-- 第22条全称三款充要定理：精确锁定经常居住地优先切换、法人住所地及多被告共同管辖。 -/
theorem art22_general_territorial_jurisdiction_iff (f : Art22Facts) :
    ((art22Model.expected f).citizenForumJurisdiction = .established ↔
      f.defendantIsCitizen = .established ∧
      ((f.domicileDiffersFromHabitualResidence = .negated ∧ f.courtAtDefendantDomicile = .established) ∨
       (f.domicileDiffersFromHabitualResidence = .established ∧ f.courtAtDefendantHabitualResidence = .established))) ∧
    ((art22Model.expected f).citizenForumJurisdiction = .negated ↔
      f.defendantIsCitizen = .negated ∨
      ((f.domicileDiffersFromHabitualResidence = .established ∨ f.courtAtDefendantDomicile = .negated) ∧
       (f.domicileDiffersFromHabitualResidence = .negated ∨ f.courtAtDefendantHabitualResidence = .negated))) ∧
    ((art22Model.expected f).orgForumJurisdiction = .established ↔
      f.defendantIsLegalPersonOrOtherOrg = .established ∧ f.courtAtDefendantDomicile = .established) ∧
    ((art22Model.expected f).orgForumJurisdiction = .negated ↔
      f.defendantIsLegalPersonOrOtherOrg = .negated ∨ f.courtAtDefendantDomicile = .negated) ∧
    ((art22Model.expected f).multiDefendantJurisdiction = .established ↔
      f.multipleDefendantsAcrossDistricts = .established ∧ f.courtAtAnyDefendantsForum = .established) ∧
    ((art22Model.expected f).multiDefendantJurisdiction = .negated ↔
      f.multipleDefendantsAcrossDistricts = .negated ∨ f.courtAtAnyDefendantsForum = .negated) := by
  simp only [art22Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff,
    factNot_eq_established_iff, factNot_eq_negated_iff, and_self]

/-- 第23条明列的四类由原告住所地/经常居住地法院管辖的特殊情形。 -/
@[legal_model, legal_non_action] inductive Art23Exception where
  | overseasDefendantPersonalStatus
  | missingOrDeclaredMissingPersonalStatus
  | compulsoryEducationDefendant
  | imprisonedDefendant
  deriving DecidableEq, Repr

/-- 第23条四项特殊情形清单。 -/
@[legal_model] def art23Exceptions : LegalModel (List Art23Exception) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 23, "1"⟩,
      "下列民事诉讼，由原告住所地人民法院管辖；原告住所地与经常居住地不一致的，由原告经常居住地人民法院管辖：\n\n（一）对不在中华人民共和国领域内居住的人提起的有关身份关系的诉讼；\n\n（二）对下落不明或者宣告失踪的人提起的有关身份关系的诉讼；\n\n（三）对被采取强制性教育措施的人提起的诉讼；\n\n（四）对被监禁的人提起的诉讼。"⟩)
    "符合四项情形之一时适用原告住所地管辖，且原告住所地与经常居住地不一致时由原告经常居住地法院管辖。"
    "前两项限定为有关身份关系的诉讼，后两项涵盖各类民事诉讼。"
    [.overseasDefendantPersonalStatus, .missingOrDeclaredMissingPersonalStatus,
      .compulsoryEducationDefendant, .imprisonedDefendant]

/-- 第23条四项特殊情形原文词项映射。 -/
@[legal_model] def art23ExceptionsMapping : LegalModel.EnumerationMapping art23Exceptions :=
  art23Exceptions.mapAtoms [
    ("对不在中华人民共和国领域内居住的人提起的有关身份关系的诉讼", .overseasDefendantPersonalStatus),
    ("对下落不明或者宣告失踪的人提起的有关身份关系的诉讼", .missingOrDeclaredMissingPersonalStatus),
    ("对被采取强制性教育措施的人提起的诉讼", .compulsoryEducationDefendant),
    ("对被监禁的人提起的诉讼", .imprisonedDefendant)
  ]

/-- 第23条核验输入。 -/
@[legal_model] structure Art23Facts where
  exceptionPresent : Art23Exception → FactStatus
  plaintiffDomicileDiffersFromHabitual : FactStatus
  courtAtPlaintiffDomicile : FactStatus
  courtAtPlaintiffHabitualResidence : FactStatus

/-- 第23条：符合四项特殊情形之一且受诉法院为原告住所地（不一致时为原告经常居住地）法院。 -/
@[legal_model] def art23Model : LegalModel (Art23Facts → FactStatus) :=
  art23Exceptions.withExpected
    (fun f =>
      let forumMatch :=
        (f.plaintiffDomicileDiffersFromHabitual.not.and f.courtAtPlaintiffDomicile).or
          (f.plaintiffDomicileDiffersFromHabitual.and f.courtAtPlaintiffHabitualResidence)
      (factAny (art23Exceptions.expected.map f.exceptionPresent)).and forumMatch)
    (conclusion := "须满足四类特殊情形之一且受诉法院与原告经常居住地优先规则一致。")

/-- 第23条全称充要定理。 -/
theorem art23_plaintiff_forum_exceptions_iff (f : Art23Facts) :
    (art23Model.expected f = .established ↔
      (∃ e : Art23Exception, f.exceptionPresent e = .established) ∧
      ((f.plaintiffDomicileDiffersFromHabitual = .negated ∧ f.courtAtPlaintiffDomicile = .established) ∨
       (f.plaintiffDomicileDiffersFromHabitual = .established ∧ f.courtAtPlaintiffHabitualResidence = .established))) ∧
    (art23Model.expected f = .negated ↔
      (∀ e : Art23Exception, f.exceptionPresent e = .negated) ∨
      ((f.plaintiffDomicileDiffersFromHabitual = .established ∨ f.courtAtPlaintiffDomicile = .negated) ∧
       (f.plaintiffDomicileDiffersFromHabitual = .negated ∨ f.courtAtPlaintiffHabitualResidence = .negated))) := by
  constructor
  · simp only [art23Model, LegalModel.withExpected, art23Exceptions, LegalModel.literal,
      FactStatus.and_eq_established_iff, factAny_eq_established_iff, factOr_eq_established_iff,
      factNot_eq_established_iff, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨⟨_, ⟨e, _, rfl⟩, he⟩, hforum⟩
      exact ⟨⟨e, he⟩, hforum⟩
    · rintro ⟨⟨e, he⟩, hforum⟩
      exact ⟨⟨_, ⟨e, by cases e <;> simp, rfl⟩, he⟩, hforum⟩
  · simp only [art23Model, LegalModel.withExpected, art23Exceptions, LegalModel.literal,
      factAnd_eq_negated_iff, factAny_eq_negated_iff, factOr_eq_negated_iff,
      factNot_eq_negated_iff, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h1 | h2)
      · exact Or.inl (fun e => h1 _ ⟨e, by cases e <;> simp, rfl⟩)
      · exact Or.inr h2
    · rintro (h1 | h2)
      · exact Or.inl (by rintro _ ⟨e, _, rfl⟩; exact h1 e)
      · exact Or.inr h2

/-- 第24条核验输入：合同纠纷管辖。 -/
@[legal_model] structure Art24Facts where
  isContractDispute : FactStatus
  courtAtDefendantDomicile : FactStatus
  courtAtPlaceOfPerformance : FactStatus

/-- 第24条：因合同纠纷提起的诉讼，由被告住所地或者合同履行地人民法院管辖。 -/
@[legal_model] def art24Model : LegalModel (Art24Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 24, "1"⟩, "因合同纠纷提起的诉讼，由被告住所地或者合同履行地人民法院管辖。"⟩)
    "合同纠纷诉讼由被告住所地或合同履行地人民法院管辖。"
    "不覆盖协议管辖（第35条）与专属管辖（第34条）的优先适用判断。"
    (fun f => f.isContractDispute.and (f.courtAtDefendantDomicile.or f.courtAtPlaceOfPerformance))
    (externalFacts := ["是否属合同纠纷、受诉法院是否为被告住所地或合同履行地法院。"])

/-- 第24条全称充要定理。 -/
theorem art24_contract_jurisdiction_iff (f : Art24Facts) :
    (art24Model.expected f = .established ↔
      f.isContractDispute = .established ∧
      (f.courtAtDefendantDomicile = .established ∨ f.courtAtPlaceOfPerformance = .established)) ∧
    (art24Model.expected f = .negated ↔
      f.isContractDispute = .negated ∨
      (f.courtAtDefendantDomicile = .negated ∧ f.courtAtPlaceOfPerformance = .negated)) := by
  simp only [art24Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff, and_self]

/-- 第25条核验输入：保险合同纠纷管辖。 -/
@[legal_model] structure Art25Facts where
  isInsuranceContractDispute : FactStatus
  courtAtDefendantDomicile : FactStatus
  courtAtInsuredSubjectLocation : FactStatus

/-- 第25条：因保险合同纠纷提起的诉讼，由被告住所地或者保险标的物所在地人民法院管辖。 -/
@[legal_model] def art25Model : LegalModel (Art25Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 25, "1"⟩, "因保险合同纠纷提起的诉讼，由被告住所地或者保险标的物所在地人民法院管辖。"⟩)
    "保险合同纠纷诉讼由被告住所地或保险标的物所在地人民法院管辖。"
    "财产保险标的物所在地与人身保险等细化认定由民诉法司法解释另行补充。"
    (fun f =>
      f.isInsuranceContractDispute.and (f.courtAtDefendantDomicile.or f.courtAtInsuredSubjectLocation))
    (externalFacts := ["是否属保险合同纠纷、受诉法院是否为被告住所地或保险标的物所在地法院。"])

/-- 第25条全称充要定理。 -/
theorem art25_insurance_jurisdiction_iff (f : Art25Facts) :
    (art25Model.expected f = .established ↔
      f.isInsuranceContractDispute = .established ∧
      (f.courtAtDefendantDomicile = .established ∨ f.courtAtInsuredSubjectLocation = .established)) ∧
    (art25Model.expected f = .negated ↔
      f.isInsuranceContractDispute = .negated ∨
      (f.courtAtDefendantDomicile = .negated ∧ f.courtAtInsuredSubjectLocation = .negated)) := by
  simp only [art25Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff, and_self]

/-- 第26条核验输入：票据纠纷管辖。 -/
@[legal_model] structure Art26Facts where
  isNegotiableInstrumentDispute : FactStatus
  courtAtPlaceOfPayment : FactStatus
  courtAtDefendantDomicile : FactStatus

/-- 第26条：因票据纠纷提起的诉讼，由票据支付地或者被告住所地人民法院管辖。 -/
@[legal_model] def art26Model : LegalModel (Art26Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 26, "1"⟩, "因票据纠纷提起的诉讼，由票据支付地或者被告住所地人民法院管辖。"⟩)
    "票据纠纷诉讼由票据支付地或被告住所地人民法院管辖。"
    "票据支付地的具体确定依《票据法》及司法解释核定。"
    (fun f =>
      f.isNegotiableInstrumentDispute.and (f.courtAtPlaceOfPayment.or f.courtAtDefendantDomicile))
    (externalFacts := ["是否属票据纠纷、受诉法院是否为票据支付地或被告住所地法院。"])

/-- 第26条全称充要定理。 -/
theorem art26_negotiable_instrument_jurisdiction_iff (f : Art26Facts) :
    (art26Model.expected f = .established ↔
      f.isNegotiableInstrumentDispute = .established ∧
      (f.courtAtPlaceOfPayment = .established ∨ f.courtAtDefendantDomicile = .established)) ∧
    (art26Model.expected f = .negated ↔
      f.isNegotiableInstrumentDispute = .negated ∨
      (f.courtAtPlaceOfPayment = .negated ∧ f.courtAtDefendantDomicile = .negated)) := by
  simp only [art26Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff, and_self]

/-- 第27条明列的四类公司组织内部纠纷（原文含“等”字保持开放）。 -/
@[legal_model, legal_non_action] inductive Art27CompanyDispute where
  | incorporation
  | shareholderQualificationConfirmation
  | profitDistribution
  | dissolution
  deriving DecidableEq, Repr

/-- 第27条公司纠纷明列清单。 -/
@[legal_model] def art27Disputes : LegalModel (List Art27CompanyDispute) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 27, "1"⟩,
      "因公司设立、确认股东资格、分配利润、解散等纠纷提起的诉讼，由公司住所地人民法院管辖。"⟩)
    "公司设立、确认股东资格、分配利润、解散等公司组织纠纷由公司住所地人民法院管辖。"
    "原文使用“等”字开放兜底（如决议效力、知情权等同类纠纷），由外部事实字段 `otherSimilarCompanyDispute` 单独保留，不强行封闭。"
    [.incorporation, .shareholderQualificationConfirmation, .profitDistribution, .dissolution]

/-- 第27条公司纠纷原文词项映射。 -/
@[legal_model] def art27DisputesMapping : LegalModel.EnumerationMapping art27Disputes :=
  art27Disputes.mapAtoms [
    ("公司设立", .incorporation),
    ("确认股东资格", .shareholderQualificationConfirmation),
    ("分配利润", .profitDistribution),
    ("解散", .dissolution)
  ]

/-- 第27条核验输入。 -/
@[legal_model] structure Art27Facts where
  enumeratedDispute : Art27CompanyDispute → FactStatus
  otherSimilarCompanyDispute : FactStatus
  courtAtCompanyDomicile : FactStatus

/-- 第27条：公司设立、确认股东资格、分配利润、解散等纠纷由公司住所地法院管辖。 -/
@[legal_model] def art27Model : LegalModel (Art27Facts → FactStatus) :=
  art27Disputes.withExpected
    (fun f =>
      ((factAny (art27Disputes.expected.map f.enumeratedDispute)).or f.otherSimilarCompanyDispute).and
        f.courtAtCompanyDomicile)
    (conclusion := "明列四类或同类兜底公司纠纷之一成立且受诉法院为公司住所地法院时管辖成立。")

/-- 第27条全称充要定理。 -/
theorem art27_company_dispute_jurisdiction_iff (f : Art27Facts) :
    (art27Model.expected f = .established ↔
      ((∃ d : Art27CompanyDispute, f.enumeratedDispute d = .established) ∨
        f.otherSimilarCompanyDispute = .established) ∧
      f.courtAtCompanyDomicile = .established) ∧
    (art27Model.expected f = .negated ↔
      ((∀ d : Art27CompanyDispute, f.enumeratedDispute d = .negated) ∧
        f.otherSimilarCompanyDispute = .negated) ∨
      f.courtAtCompanyDomicile = .negated) := by
  constructor
  · simp only [art27Model, LegalModel.withExpected, art27Disputes, LegalModel.literal,
      FactStatus.and_eq_established_iff, factOr_eq_established_iff, factAny_eq_established_iff,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨(⟨_, ⟨d, _, rfl⟩, hd⟩ | ho), hc⟩
      · exact ⟨Or.inl ⟨d, hd⟩, hc⟩
      · exact ⟨Or.inr ho, hc⟩
    · rintro ⟨(⟨d, hd⟩ | ho), hc⟩
      · exact ⟨Or.inl ⟨_, ⟨d, by cases d <;> simp, rfl⟩, hd⟩, hc⟩
      · exact ⟨Or.inr ho, hc⟩
  · simp only [art27Model, LegalModel.withExpected, art27Disputes, LegalModel.literal,
      factAnd_eq_negated_iff, factOr_eq_negated_iff, factAny_eq_negated_iff,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨h1, h2⟩ | h3)
      · exact Or.inl ⟨fun d => h1 _ ⟨d, by cases d <;> simp, rfl⟩, h2⟩
      · exact Or.inr h3
    · rintro (⟨h1, h2⟩ | h3)
      · exact Or.inl ⟨by rintro _ ⟨d, _, rfl⟩; exact h1 d, h2⟩
      · exact Or.inr h3

/-- 第28条明列的五类运输合同。 -/
@[legal_model, legal_non_action] inductive Art28TransportMode where
  | railway
  | highway
  | waterway
  | aviation
  | multimodal
  deriving DecidableEq, Repr

/-- 第28条运输方式清单。 -/
@[legal_model] def art28TransportModes : LegalModel (List Art28TransportMode) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 28, "1"⟩,
      "因铁路、公路、水上、航空运输和联合运输合同纠纷提起的诉讼，由运输始发地、目的地或者被告住所地人民法院管辖。"⟩)
    "铁路、公路、水上、航空运输及联合运输合同纠纷由运输始发地、目的地或被告住所地法院管辖。"
    "五类运输合同任一成立且受诉法院落入三类法定地点之一即具管辖权。"
    [.railway, .highway, .waterway, .aviation, .multimodal]

/-- 第28条运输方式原文词项映射。 -/
@[legal_model] def art28TransportModesMapping :
    LegalModel.EnumerationMapping art28TransportModes :=
  art28TransportModes.mapAtoms [
    ("铁路", .railway),
    ("公路", .highway),
    ("水上", .waterway),
    ("航空运输", .aviation),
    ("联合运输", .multimodal)
  ]

/-- 第28条核验输入。 -/
@[legal_model] structure Art28Facts where
  isTransportContractDispute : Art28TransportMode → FactStatus
  courtAtDeparturePlace : FactStatus
  courtAtDestinationPlace : FactStatus
  courtAtDefendantDomicile : FactStatus

/-- 第28条：五类运输合同纠纷由运输始发地、目的地或者被告住所地人民法院管辖。 -/
@[legal_model] def art28Model : LegalModel (Art28Facts → FactStatus) :=
  art28TransportModes.withExpected
    (fun f =>
      (factAny (art28TransportModes.expected.map f.isTransportContractDispute)).and
        (f.courtAtDeparturePlace.or (f.courtAtDestinationPlace.or f.courtAtDefendantDomicile)))
    (conclusion := "须属五类运输合同纠纷之一且受诉法院为始发地、目的地或被告住所地法院。")

/-- 第28条全称充要定理。 -/
theorem art28_transport_contract_jurisdiction_iff (f : Art28Facts) :
    (art28Model.expected f = .established ↔
      (∃ m : Art28TransportMode, f.isTransportContractDispute m = .established) ∧
      (f.courtAtDeparturePlace = .established ∨
       f.courtAtDestinationPlace = .established ∨
       f.courtAtDefendantDomicile = .established)) ∧
    (art28Model.expected f = .negated ↔
      (∀ m : Art28TransportMode, f.isTransportContractDispute m = .negated) ∨
      (f.courtAtDeparturePlace = .negated ∧
       f.courtAtDestinationPlace = .negated ∧
       f.courtAtDefendantDomicile = .negated)) := by
  constructor
  · simp only [art28Model, LegalModel.withExpected, art28TransportModes, LegalModel.literal,
      FactStatus.and_eq_established_iff, factOr_eq_established_iff, factAny_eq_established_iff,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨⟨_, ⟨m, _, rfl⟩, hm⟩, hf⟩
      exact ⟨⟨m, hm⟩, hf⟩
    · rintro ⟨⟨m, hm⟩, hf⟩
      exact ⟨⟨_, ⟨m, by cases m <;> simp, rfl⟩, hm⟩, hf⟩
  · simp only [art28Model, LegalModel.withExpected, art28TransportModes, LegalModel.literal,
      factAnd_eq_negated_iff, factOr_eq_negated_iff, factAny_eq_negated_iff,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h1 | h2)
      · exact Or.inl (fun m => h1 _ ⟨m, by cases m <;> simp, rfl⟩)
      · exact Or.inr h2
    · rintro (h1 | h2)
      · exact Or.inl (by rintro _ ⟨m, _, rfl⟩; exact h1 m)
      · exact Or.inr h2

/-- 第29条核验输入：侵权行为纠纷管辖。 -/
@[legal_model] structure Art29Facts where
  isTortAction : FactStatus
  courtAtPlaceOfTort : FactStatus
  courtAtDefendantDomicile : FactStatus

/-- 第29条：因侵权行为提起的诉讼，由侵权行为地或者被告住所地人民法院管辖。 -/
@[legal_model] def art29Model : LegalModel (Art29Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 29, "1"⟩, "因侵权行为提起的诉讼，由侵权行为地或者被告住所地人民法院管辖。"⟩)
    "侵权之诉由侵权行为地或被告住所地人民法院管辖。"
    "侵权行为地包含侵权行为实施地与侵权结果发生地（依司法解释），由外部事实综合核定。"
    (fun f => f.isTortAction.and (f.courtAtPlaceOfTort.or f.courtAtDefendantDomicile))
    (externalFacts := ["是否属侵权之诉、受诉法院是否为侵权行为地或被告住所地法院。"])

/-- 第29条全称充要定理。 -/
theorem art29_tort_jurisdiction_iff (f : Art29Facts) :
    (art29Model.expected f = .established ↔
      f.isTortAction = .established ∧
      (f.courtAtPlaceOfTort = .established ∨ f.courtAtDefendantDomicile = .established)) ∧
    (art29Model.expected f = .negated ↔
      f.isTortAction = .negated ∨
      (f.courtAtPlaceOfTort = .negated ∧ f.courtAtDefendantDomicile = .negated)) := by
  simp only [art29Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff, and_self]

/-- 第30条核验输入：铁路、公路、水上和航空事故损害赔偿管辖。 -/
@[legal_model] structure Art30Facts where
  isTransportAccidentDamagesClaim : FactStatus
  courtAtAccidentSite : FactStatus
  courtAtFirstArrivalOfVehicleOrVessel : FactStatus
  courtAtFirstLandingOfAircraft : FactStatus
  courtAtDefendantDomicile : FactStatus

/-- 第30条：运输事故损害赔偿由事故发生地、车辆/船舶最先到达地、航空器最先降落地或被告住所地法院管辖。 -/
@[legal_model] def art30Model : LegalModel (Art30Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 30, "1"⟩,
      "因铁路、公路、水上和航空事故请求损害赔偿提起的诉讼，由事故发生地或者车辆、船舶最先到达地、航空器最先降落地或者被告住所地人民法院管辖。"⟩)
    "铁路、公路、水上和航空事故损害赔偿诉讼由事故发生地、车辆/船舶最先到达地、航空器最先降落地或被告住所地法院管辖。"
    "四类连结点呈析取关系，任一成立即具管辖权。"
    (fun f =>
      f.isTransportAccidentDamagesClaim.and
        (f.courtAtAccidentSite.or
          (f.courtAtFirstArrivalOfVehicleOrVessel.or
            (f.courtAtFirstLandingOfAircraft.or f.courtAtDefendantDomicile))))
    (externalFacts := ["是否属四类运输事故损害赔偿之诉及受诉法院是否落入四类法定连结点之一。"])

/-- 第30条全称充要定理。 -/
theorem art30_transport_accident_jurisdiction_iff (f : Art30Facts) :
    (art30Model.expected f = .established ↔
      f.isTransportAccidentDamagesClaim = .established ∧
      (f.courtAtAccidentSite = .established ∨
       f.courtAtFirstArrivalOfVehicleOrVessel = .established ∨
       f.courtAtFirstLandingOfAircraft = .established ∨
       f.courtAtDefendantDomicile = .established)) ∧
    (art30Model.expected f = .negated ↔
      f.isTransportAccidentDamagesClaim = .negated ∨
      (f.courtAtAccidentSite = .negated ∧
       f.courtAtFirstArrivalOfVehicleOrVessel = .negated ∧
       f.courtAtFirstLandingOfAircraft = .negated ∧
       f.courtAtDefendantDomicile = .negated)) := by
  simp only [art30Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff, and_self]

/-- 第31条核验输入：船舶碰撞或其他海事损害事故损害赔偿管辖。 -/
@[legal_model] structure Art31Facts where
  isShipCollisionOrMaritimeDamageClaim : FactStatus
  courtAtCollisionSite : FactStatus
  courtAtFirstArrivalOfCollidedShip : FactStatus
  courtAtDetentionPlaceOfOffendingShip : FactStatus
  courtAtDefendantDomicile : FactStatus

/-- 第31条：船舶碰撞或其他海事损害事故损害赔偿四连结点管辖。 -/
@[legal_model] def art31Model : LegalModel (Art31Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 31, "1"⟩,
      "因船舶碰撞或者其他海事损害事故请求损害赔偿提起的诉讼，由碰撞发生地、碰撞船舶最先到达地、加害船舶被扣留地或者被告住所地人民法院管辖。"⟩)
    "船舶碰撞或其他海事损害事故损害赔偿之诉由碰撞发生地、碰撞船舶最先到达地、加害船舶被扣留地或被告住所地法院管辖。"
    "海事法院专门管辖分工另依《海事诉讼特别程序法》衔接。"
    (fun f =>
      f.isShipCollisionOrMaritimeDamageClaim.and
        (f.courtAtCollisionSite.or
          (f.courtAtFirstArrivalOfCollidedShip.or
            (f.courtAtDetentionPlaceOfOffendingShip.or f.courtAtDefendantDomicile))))
    (externalFacts := ["是否属船舶碰撞或其他海事损害赔偿之诉及受诉法院是否落入四类法定连结点之一。"])

/-- 第31条全称充要定理。 -/
theorem art31_ship_collision_jurisdiction_iff (f : Art31Facts) :
    (art31Model.expected f = .established ↔
      f.isShipCollisionOrMaritimeDamageClaim = .established ∧
      (f.courtAtCollisionSite = .established ∨
       f.courtAtFirstArrivalOfCollidedShip = .established ∨
       f.courtAtDetentionPlaceOfOffendingShip = .established ∨
       f.courtAtDefendantDomicile = .established)) ∧
    (art31Model.expected f = .negated ↔
      f.isShipCollisionOrMaritimeDamageClaim = .negated ∨
      (f.courtAtCollisionSite = .negated ∧
       f.courtAtFirstArrivalOfCollidedShip = .negated ∧
       f.courtAtDetentionPlaceOfOffendingShip = .negated ∧
       f.courtAtDefendantDomicile = .negated)) := by
  simp only [art31Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff, and_self]

/-- 第32条核验输入：海难救助费用诉讼管辖。 -/
@[legal_model] structure Art32Facts where
  isMaritimeSalvageFeeClaim : FactStatus
  courtAtSalvageSite : FactStatus
  courtAtFirstArrivalOfSalvedShip : FactStatus

/-- 第32条：因海难救助费用提起的诉讼，由救助地或者被救助船舶最先到达地人民法院管辖。 -/
@[legal_model] def art32Model : LegalModel (Art32Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 32, "1"⟩,
      "因海难救助费用提起的诉讼，由救助地或者被救助船舶最先到达地人民法院管辖。"⟩)
    "海难救助费用诉讼由救助地或被救助船舶最先到达地人民法院管辖（本条未列被告住所地）。"
    "仅刻画第32条明列的两项特殊连结点。"
    (fun f =>
      f.isMaritimeSalvageFeeClaim.and (f.courtAtSalvageSite.or f.courtAtFirstArrivalOfSalvedShip))
    (externalFacts := ["是否属海难救助费用之诉、受诉法院是否为救助地或被救助船舶最先到达地法院。"])

/-- 第32条全称充要定理。 -/
theorem art32_maritime_salvage_jurisdiction_iff (f : Art32Facts) :
    (art32Model.expected f = .established ↔
      f.isMaritimeSalvageFeeClaim = .established ∧
      (f.courtAtSalvageSite = .established ∨ f.courtAtFirstArrivalOfSalvedShip = .established)) ∧
    (art32Model.expected f = .negated ↔
      f.isMaritimeSalvageFeeClaim = .negated ∨
      (f.courtAtSalvageSite = .negated ∧ f.courtAtFirstArrivalOfSalvedShip = .negated)) := by
  simp only [art32Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff, and_self]

/-- 第33条核验输入：共同海损诉讼管辖。 -/
@[legal_model] structure Art33Facts where
  isGeneralAverageClaim : FactStatus
  courtAtFirstArrivalOfShip : FactStatus
  courtAtAdjustmentPlace : FactStatus
  courtAtVoyageTerminationPlace : FactStatus

/-- 第33条：因共同海损提起的诉讼，由船舶最先到达地、共同海损理算地或者航程终止地人民法院管辖。 -/
@[legal_model] def art33Model : LegalModel (Art33Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 33, "1"⟩,
      "因共同海损提起的诉讼，由船舶最先到达地、共同海损理算地或者航程终止地的人民法院管辖。"⟩)
    "共同海损诉讼由船舶最先到达地、共同海损理算地或航程终止地人民法院管辖。"
    "三项连结点呈析取关系，任一成立即具管辖权。"
    (fun f =>
      f.isGeneralAverageClaim.and
        (f.courtAtFirstArrivalOfShip.or
          (f.courtAtAdjustmentPlace.or f.courtAtVoyageTerminationPlace)))
    (externalFacts := ["是否属共同海损之诉及受诉法院是否落入三项法定连结点之一。"])

/-- 第33条全称充要定理。 -/
theorem art33_general_average_jurisdiction_iff (f : Art33Facts) :
    (art33Model.expected f = .established ↔
      f.isGeneralAverageClaim = .established ∧
      (f.courtAtFirstArrivalOfShip = .established ∨
       f.courtAtAdjustmentPlace = .established ∨
       f.courtAtVoyageTerminationPlace = .established)) ∧
    (art33Model.expected f = .negated ↔
      f.isGeneralAverageClaim = .negated ∨
      (f.courtAtFirstArrivalOfShip = .negated ∧
       f.courtAtAdjustmentPlace = .negated ∧
       f.courtAtVoyageTerminationPlace = .negated)) := by
  simp only [art33Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff, and_self]

/-- 第34条明列的三类专属管辖案件类型。 -/
@[legal_model, legal_non_action] inductive Art34ExclusiveCategory where
  | realEstate
  | portOperation
  | estateInheritance
  deriving DecidableEq, Repr

/-- 第34条专属管辖案件类别清单。 -/
@[legal_model] def art34Categories : LegalModel (List Art34ExclusiveCategory) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 34, "1"⟩,
      "下列案件，由本条规定的人民法院专属管辖：\n\n（一）因不动产纠纷提起的诉讼，由不动产所在地人民法院管辖；\n\n（二）因港口作业中发生纠纷提起的诉讼，由港口所在地人民法院管辖；\n\n（三）因继承遗产纠纷提起的诉讼，由被继承人死亡时住所地或者主要遗产所在地人民法院管辖。"⟩)
    "不动产纠纷、港口作业纠纷、继承遗产纠纷适用强行性专属管辖，排除协议管辖与一般地域管辖。"
    "三类案件按类别精确对应各自专属连结点，不可交叉混用。"
    [.realEstate, .portOperation, .estateInheritance]

/-- 第34条专属管辖类别原文词项映射。 -/
@[legal_model] def art34CategoriesMapping : LegalModel.EnumerationMapping art34Categories :=
  art34Categories.mapAtoms [
    ("因不动产纠纷提起的诉讼", .realEstate),
    ("因港口作业中发生纠纷提起的诉讼", .portOperation),
    ("因继承遗产纠纷提起的诉讼", .estateInheritance)
  ]

/-- 第34条核验输入。 -/
@[legal_model] structure Art34Facts where
  category : Art34ExclusiveCategory
  courtAtRealEstateLocation : FactStatus
  courtAtPortLocation : FactStatus
  courtAtDecedentDomicileAtDeath : FactStatus
  courtAtMainEstateLocation : FactStatus

/-- 第34条：按三类专属管辖案件分别核验受诉法院是否具有专属管辖权。 -/
@[legal_model] def art34Model : LegalModel (Art34Facts → FactStatus) :=
  art34Categories.withExpected
    (fun f =>
      match f.category with
      | .realEstate => f.courtAtRealEstateLocation
      | .portOperation => f.courtAtPortLocation
      | .estateInheritance => f.courtAtDecedentDomicileAtDeath.or f.courtAtMainEstateLocation)
    (conclusion := "不动产限不动产所在地，港口作业限港口所在地，继承遗产限被继承人死亡时住所地或主要遗产所在地。")

/-- 第34条全称分类充要定理。 -/
theorem art34_exclusive_jurisdiction_iff (f : Art34Facts) :
    (art34Model.expected f = .established ↔
      match f.category with
      | .realEstate => f.courtAtRealEstateLocation = .established
      | .portOperation => f.courtAtPortLocation = .established
      | .estateInheritance =>
          f.courtAtDecedentDomicileAtDeath = .established ∨ f.courtAtMainEstateLocation = .established) ∧
    (art34Model.expected f = .negated ↔
      match f.category with
      | .realEstate => f.courtAtRealEstateLocation = .negated
      | .portOperation => f.courtAtPortLocation = .negated
      | .estateInheritance =>
          f.courtAtDecedentDomicileAtDeath = .negated ∧ f.courtAtMainEstateLocation = .negated) := by
  cases hc : f.category <;>
    simp only [art34Model, LegalModel.withExpected, hc,
      factOr_eq_established_iff, factOr_eq_negated_iff, and_self]

/-! ## 第三节 移送管辖和指定管辖（第36—39条） -/

/-- 第36条核验输入：共同管辖与最先立案管辖规则。 -/
@[legal_model] structure Art36Facts where
  twoOrMoreCourtsCompetent : FactStatus
  plaintiffFiledAtMultipleCompetentCourts : FactStatus
  thisCourtDocketedFirst : FactStatus

/-- 第36条双轨输出：原告选择其一起诉权、多院起诉时最先立案法院排他管辖。 -/
@[legal_model] structure Art36Result where
  plaintiffMayChooseOne : FactStatus
  firstDocketingCourtHasJurisdiction : FactStatus
  deriving DecidableEq, Repr

/-- 第36条：共同管辖下原告可选其一起诉；向两个以上有管辖权法院起诉的由最先立案法院管辖。 -/
@[legal_model] def art36Model : LegalModel (Art36Facts → Art36Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 36, "1"⟩,
      "两个以上人民法院都有管辖权的诉讼，原告可以向其中一个人民法院起诉；原告向两个以上有管辖权的人民法院起诉的，由最先立案的人民法院管辖。"⟩)
    "共同管辖下原告有权任选其一；重复起诉于多院时，由最先立案的法院排他管辖。"
    "两项输出分别刻画选择权触发条件与最先立案确定规则。"
    (fun f =>
      { plaintiffMayChooseOne := f.twoOrMoreCourtsCompetent
        firstDocketingCourtHasJurisdiction :=
          f.twoOrMoreCourtsCompetent.and
            (f.plaintiffFiledAtMultipleCompetentCourts.and f.thisCourtDocketedFirst) })
    (externalFacts := ["是否两个以上法院均有管辖权、原告是否向多院起诉以及本院是否最先立案。"])

/-- 第36条全称双轨充要定理。 -/
theorem art36_concurrent_jurisdiction_iff (f : Art36Facts) :
    ((art36Model.expected f).plaintiffMayChooseOne = .established ↔
      f.twoOrMoreCourtsCompetent = .established) ∧
    ((art36Model.expected f).plaintiffMayChooseOne = .negated ↔
      f.twoOrMoreCourtsCompetent = .negated) ∧
    ((art36Model.expected f).firstDocketingCourtHasJurisdiction = .established ↔
      f.twoOrMoreCourtsCompetent = .established ∧
      f.plaintiffFiledAtMultipleCompetentCourts = .established ∧
      f.thisCourtDocketedFirst = .established) ∧
    ((art36Model.expected f).firstDocketingCourtHasJurisdiction = .negated ↔
      f.twoOrMoreCourtsCompetent = .negated ∨
      f.plaintiffFiledAtMultipleCompetentCourts = .negated ∨
      f.thisCourtDocketedFirst = .negated) := by
  simp only [art36Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-- 第37条核验输入：移送管辖与受移送法院禁止再自行移送。 -/
@[legal_model] structure Art37Facts where
  originalCourtLacksJurisdiction : FactStatus
  alreadyTransferredOnce : FactStatus
  transfereeBelievesNoJurisdiction : FactStatus

/-- 第37条三轨输出：初次应当移送、受移送法院应当报请上级指定管辖、禁止再自行移送。 -/
@[legal_model] structure Art37Result where
  mustTransferToCompetentCourt : FactStatus
  mustRequestSuperiorDesignation : FactStatus
  selfRetransferProhibited : FactStatus
  deriving DecidableEq, Repr

/-- 第37条：无管辖权应当移送且受移送法院应当受理；受移送法院认为无管辖权时须报请上级指定，不得再自行移送。 -/
@[legal_model] def art37Model : LegalModel (Art37Facts → Art37Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 37, "1"⟩,
      "人民法院发现受理的案件不属于本院管辖的，应当移送有管辖权的人民法院，受移送的人民法院应当受理。受移送的人民法院认为受移送的案件依照规定不属于本院管辖的，应当报请上级人民法院指定管辖，不得再自行移送。"⟩)
    "初次受理法院发现无管辖权时应当移送；受移送法院认为仍无管辖权时须报请上级法院指定管辖，绝对禁止再自行移送。"
    "严格区分初次移送（`alreadyTransferredOnce = .negated`）与受移送后再移送禁令（`alreadyTransferredOnce = .established`）。"
    (fun f =>
      { mustTransferToCompetentCourt := f.originalCourtLacksJurisdiction.and f.alreadyTransferredOnce.not
        mustRequestSuperiorDesignation := f.alreadyTransferredOnce.and f.transfereeBelievesNoJurisdiction
        selfRetransferProhibited := f.alreadyTransferredOnce })
    (externalFacts := ["受诉法院是否发现无管辖权、案件是否属受移送案件及受移送法院是否认为无管辖权。"])

/-- 第37条全称三轨充要定理：锁定初次移送与禁止再自行移送的互斥边界。 -/
theorem art37_transfer_and_no_retransfer_iff (f : Art37Facts) :
    ((art37Model.expected f).mustTransferToCompetentCourt = .established ↔
      f.originalCourtLacksJurisdiction = .established ∧ f.alreadyTransferredOnce = .negated) ∧
    ((art37Model.expected f).mustTransferToCompetentCourt = .negated ↔
      f.originalCourtLacksJurisdiction = .negated ∨ f.alreadyTransferredOnce = .established) ∧
    ((art37Model.expected f).mustRequestSuperiorDesignation = .established ↔
      f.alreadyTransferredOnce = .established ∧ f.transfereeBelievesNoJurisdiction = .established) ∧
    ((art37Model.expected f).mustRequestSuperiorDesignation = .negated ↔
      f.alreadyTransferredOnce = .negated ∨ f.transfereeBelievesNoJurisdiction = .negated) ∧
    ((art37Model.expected f).selfRetransferProhibited = .established ↔
      f.alreadyTransferredOnce = .established) ∧
    ((art37Model.expected f).selfRetransferProhibited = .negated ↔
      f.alreadyTransferredOnce = .negated) := by
  simp only [art37Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factNot_eq_established_iff, factNot_eq_negated_iff, and_self]

/-- 第38条核验输入：特殊原因指定管辖与管辖权争议协商/报请共同上级指定。 -/
@[legal_model] structure Art38Facts where
  competentCourtCannotExerciseForSpecialReason : FactStatus
  jurisdictionDisputeBetweenCourts : FactStatus
  negotiationResolved : FactStatus

/-- 第38条三轨输出：上级因特殊原因指定、争议双方先行协商、协商不成报请共同上级指定。 -/
@[legal_model] structure Art38Result where
  superiorDesignatesForSpecialReason : FactStatus
  courtsNegotiateFirst : FactStatus
  commonSuperiorDesignates : FactStatus
  deriving DecidableEq, Repr

/-- 第38条：第1款特殊原因上级指定管辖；第2款管辖争议先协商，协商不成报请共同上级指定。 -/
@[legal_model] def art38Model : LegalModel (Art38Facts → Art38Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 38, "1"⟩,
      "有管辖权的人民法院由于特殊原因，不能行使管辖权的，由上级人民法院指定管辖。"⟩)
    "特殊原因不能行使管辖权时由上级法院直接指定；法院间管辖争议须先协商，协商解决不了才报请共同上级法院指定。"
    "三个输出分量分别刻画第1款指定、第2款先行协商与第2款协商失败后报请共同上级指定。"
    (fun f =>
      { superiorDesignatesForSpecialReason := f.competentCourtCannotExerciseForSpecialReason
        courtsNegotiateFirst := f.jurisdictionDisputeBetweenCourts
        commonSuperiorDesignates := f.jurisdictionDisputeBetweenCourts.and f.negotiationResolved.not })
    (supporting := [.related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 38, "2"⟩,
      "人民法院之间因管辖权发生争议，由争议双方协商解决；协商解决不了的，报请它们的共同上级人民法院指定管辖。"⟩)
      "第38条第2款管辖争议协商与共同上级指定"])
    (externalFacts := ["有管辖权法院是否因特殊原因不能行使管辖权、法院间是否存在管辖争议及协商是否解决。"])

/-- 第38条全称三轨充要定理。 -/
theorem art38_designated_jurisdiction_iff (f : Art38Facts) :
    ((art38Model.expected f).superiorDesignatesForSpecialReason = .established ↔
      f.competentCourtCannotExerciseForSpecialReason = .established) ∧
    ((art38Model.expected f).superiorDesignatesForSpecialReason = .negated ↔
      f.competentCourtCannotExerciseForSpecialReason = .negated) ∧
    ((art38Model.expected f).courtsNegotiateFirst = .established ↔
      f.jurisdictionDisputeBetweenCourts = .established) ∧
    ((art38Model.expected f).courtsNegotiateFirst = .negated ↔
      f.jurisdictionDisputeBetweenCourts = .negated) ∧
    ((art38Model.expected f).commonSuperiorDesignates = .established ↔
      f.jurisdictionDisputeBetweenCourts = .established ∧ f.negotiationResolved = .negated) ∧
    ((art38Model.expected f).commonSuperiorDesignates = .negated ↔
      f.jurisdictionDisputeBetweenCourts = .negated ∨ f.negotiationResolved = .established) := by
  simp only [art38Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factNot_eq_established_iff, factNot_eq_negated_iff, and_self]

/-- 第39条核验输入：管辖权转移（提审、下交须报其上级批准、下级报请上级审理）。 -/
@[legal_model] structure Art39Facts where
  isLowerCourtFirstInstanceCase : FactStatus
  isOwnCourtFirstInstanceCase : FactStatus
  transferDownTrulyNecessary : FactStatus
  approvedByOwnSuperiorCourt : FactStatus
  lowerCourtDeemsSuperiorTrialNeeded : FactStatus

/-- 第39条三轨输出：上级提审权、上级合法交下级审理（须其上级批准）、下级报请上级审理权。 -/
@[legal_model] structure Art39Result where
  superiorMayAssumeTrial : FactStatus
  delegationToLowerLawful : FactStatus
  lowerMayRequestSuperiorTrial : FactStatus
  deriving DecidableEq, Repr

/-- 第39条：上级提审、上级确有必要交下级审理须报其上级批准、下级可报请上级审理。 -/
@[legal_model] def art39Model : LegalModel (Art39Facts → Art39Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 39, "1"⟩,
      "上级人民法院有权审理下级人民法院管辖的第一审民事案件；确有必要将本院管辖的第一审民事案件交下级人民法院审理的，应当报请其上级人民法院批准。"⟩)
    "上级法院有权直接提审下级一审案件；将本院一审案件交下级审理须同时满足确有必要且报请其上级法院批准；下级法院认为需要由上级审理的可报请上级。"
    "严格保留提审无需批准与交下级审理须报其上级批准的非对称制度设计。"
    (fun f =>
      { superiorMayAssumeTrial := f.isLowerCourtFirstInstanceCase
        delegationToLowerLawful :=
          f.isOwnCourtFirstInstanceCase.and
            (f.transferDownTrulyNecessary.and f.approvedByOwnSuperiorCourt)
        lowerMayRequestSuperiorTrial :=
          f.isLowerCourtFirstInstanceCase.and f.lowerCourtDeemsSuperiorTrialNeeded })
    (supporting := [.related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 39, "2"⟩,
      "下级人民法院对它所管辖的第一审民事案件，认为需要由上级人民法院审理的，可以报请上级人民法院审理。"⟩)
      "第39条第2款下级法院报请上级审理"])
    (externalFacts := ["案件归属一审管辖层级、交下级是否确有必要、是否获其上级法院批准及下级是否认为需要上级审理。"])

/-- 第39条全称三轨充要定理。 -/
theorem art39_jurisdiction_transfer_iff (f : Art39Facts) :
    ((art39Model.expected f).superiorMayAssumeTrial = .established ↔
      f.isLowerCourtFirstInstanceCase = .established) ∧
    ((art39Model.expected f).superiorMayAssumeTrial = .negated ↔
      f.isLowerCourtFirstInstanceCase = .negated) ∧
    ((art39Model.expected f).delegationToLowerLawful = .established ↔
      f.isOwnCourtFirstInstanceCase = .established ∧
      f.transferDownTrulyNecessary = .established ∧
      f.approvedByOwnSuperiorCourt = .established) ∧
    ((art39Model.expected f).delegationToLowerLawful = .negated ↔
      f.isOwnCourtFirstInstanceCase = .negated ∨
      f.transferDownTrulyNecessary = .negated ∨
      f.approvedByOwnSuperiorCourt = .negated) ∧
    ((art39Model.expected f).lowerMayRequestSuperiorTrial = .established ↔
      f.isLowerCourtFirstInstanceCase = .established ∧
      f.lowerCourtDeemsSuperiorTrialNeeded = .established) ∧
    ((art39Model.expected f).lowerMayRequestSuperiorTrial = .negated ↔
      f.isLowerCourtFirstInstanceCase = .negated ∨
      f.lowerCourtDeemsSuperiorTrialNeeded = .negated) := by
  simp only [art39Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

end CnLaw.Semantics.Procedural.CivilProcedurePart1.Jurisdiction
