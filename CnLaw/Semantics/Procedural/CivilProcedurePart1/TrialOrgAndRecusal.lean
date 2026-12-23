import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Procedural.CivilProcedurePart1.GeneralPrinciples

/-!
# 《中华人民共和国民事诉讼法》第三章审判组织与第四章回避（第40—50条）

- 官方法源：《中华人民共和国民事诉讼法》（2023年修正，2024年1月1日施行，`cn_09_003`）。
- 覆盖范围：
  - 第三章 审判组织（第40—46条）：一审/二审/发回重审/再审合议与独任条件、六类禁止独任情形、独任转合议异议审查、审判长确定、评议少数服从多数与不同意见记入笔录、审判人员廉洁义务；
  - 第四章 回避（第47—50条）：回避事由与七类适用人员、申请时机与决定前暂停（紧急措施除外）、三级决定权限、三日决定及复议一次（复议期间不停止参与工作）。
- 共计 11 条；第50条三日决定及三日复议期限复用 `CnLaw.TimePeriod.computePeriodEnd` 精确公历运算。
-/

namespace CnLaw.Semantics.Procedural.CivilProcedurePart1.TrialOrgAndRecusal

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.TimePeriod
open CnLaw.Semantics.Procedural.CivilProcedurePart1.GeneralPrinciples

/-- 校验合议庭成员人数是否为合法单数（至少 3 人且为奇数，`none` 保持 `.undetermined`）。 -/
@[legal_auxiliary "合议庭成员单数且不少于3人三值核验"]
def isValidOddPanelSize : Option Nat → FactStatus
  | none => .undetermined
  | some n => if 3 ≤ n ∧ n % 2 = 1 then .established else .negated

/-- `isValidOddPanelSize` 成立充要条件。 -/
@[legal_auxiliary "isValidOddPanelSize 成立充要条件"]
theorem isValidOddPanelSize_eq_established_iff (x : Option Nat) :
    isValidOddPanelSize x = .established ↔ ∃ n, x = some n ∧ 3 ≤ n ∧ n % 2 = 1 := by
  cases x with
  | none => simp [isValidOddPanelSize]
  | some n =>
    by_cases h : 3 ≤ n ∧ n % 2 = 1
    · simp [isValidOddPanelSize, h]
    · simp [isValidOddPanelSize, h]

/-- `isValidOddPanelSize` 否定充要条件。 -/
@[legal_auxiliary "isValidOddPanelSize 否定充要条件"]
theorem isValidOddPanelSize_eq_negated_iff (x : Option Nat) :
    isValidOddPanelSize x = .negated ↔ ∃ n, x = some n ∧ ¬(3 ≤ n ∧ n % 2 = 1) := by
  cases x with
  | none => simp [isValidOddPanelSize]
  | some n =>
    by_cases h : 3 ≤ n ∧ n % 2 = 1
    · simp [isValidOddPanelSize, h]
    · simp [isValidOddPanelSize, h]
      omega

/-! ## 第三章 审判组织（第40—46条） -/

/-- 第40条核验输入：第一审合议庭组成、简易程序独任、基层普通程序独任与陪审员同等权利义务。 -/
@[legal_model] structure Art40Facts where
  isFirstInstanceCase : FactStatus
  composedOfJudgesOnly : FactStatus
  composedOfJudgesAndAssessors : FactStatus
  panelSize : Option Nat
  isSummaryProcedure : FactStatus
  isBasicCourt : FactStatus
  basicFactsClear : FactStatus
  rightsObligationsClear : FactStatus
  prohibitedFromSingleJudge : FactStatus
  isAssessorInTrial : FactStatus
  otherLawProvidesOtherwiseForAssessor : FactStatus

/-- 第40条四轨输出：一审合议庭合法、简易程序独任、基层普通程序独任、陪审员享有与审判员同等权利义务。 -/
@[legal_model] structure Art40Result where
  collegialPanelLawful : FactStatus
  summarySingleJudgeRequired : FactStatus
  ordinarySingleJudgePermitted : FactStatus
  assessorHasEqualRightsObligations : FactStatus
  deriving DecidableEq, Repr

/-- 第40条：第一审民事案件合议庭单数规则、简易程序及基层普通程序独任规则与人民陪审员同等权利义务。 -/
@[legal_model] def art40Model : LegalModel (Art40Facts → Art40Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 40, "1"⟩,
      "人民法院审理第一审民事案件，由审判员、人民陪审员共同组成合议庭或者由审判员组成合议庭。合议庭的成员人数，必须是单数。"⟩)
    "一审合议庭可由审判员或审判员与陪审员共同组成且成员人数须为不少于3人的单数；简易程序由审判员一人独任；基层法院事实清楚权利义务明确且不触及第42条禁令的一审案件可适用普通程序独任；陪审员除法律另有规定外与审判员权利义务同等。"
    "第42条禁止独任情形作为负向排除条件接入普通程序独任许可分支。"
    (fun f =>
      { collegialPanelLawful :=
          f.isFirstInstanceCase.and
            ((f.composedOfJudgesOnly.or f.composedOfJudgesAndAssessors).and
              (isValidOddPanelSize f.panelSize))
        summarySingleJudgeRequired := f.isFirstInstanceCase.and f.isSummaryProcedure
        ordinarySingleJudgePermitted :=
          f.isFirstInstanceCase.and
            (f.isBasicCourt.and
              (f.basicFactsClear.and
                (f.rightsObligationsClear.and f.prohibitedFromSingleJudge.not)))
        assessorHasEqualRightsObligations :=
          f.isAssessorInTrial.and f.otherLawProvidesOtherwiseForAssessor.not })
    (supporting := [
      .related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 40, "2"⟩,
        "适用简易程序审理的民事案件，由审判员一人独任审理。基层人民法院审理的基本事实清楚、权利义务关系明确的第一审民事案件，可以由审判员一人适用普通程序独任审理。"⟩)
        "第40条第2款简易程序与基层普通程序独任审理",
      .related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 40, "3"⟩,
        "人民陪审员在参加审判活动时，除法律另有规定外，与审判员有同等的权利义务。"⟩)
        "第40条第3款人民陪审员同等权利义务"
    ])
    (externalFacts := ["审级、合议庭成员身份与人数、是否适用简易程序、是否基层法院且事实与权利义务明确、是否受第42条禁止及陪审员例外规定。"])

/-- 第40条全称四轨充要定理。 -/
theorem art40_first_instance_trial_org_iff (f : Art40Facts) :
    ((art40Model.expected f).collegialPanelLawful = .established ↔
      f.isFirstInstanceCase = .established ∧
      (f.composedOfJudgesOnly = .established ∨ f.composedOfJudgesAndAssessors = .established) ∧
      ∃ n, f.panelSize = some n ∧ 3 ≤ n ∧ n % 2 = 1) ∧
    ((art40Model.expected f).collegialPanelLawful = .negated ↔
      f.isFirstInstanceCase = .negated ∨
      (f.composedOfJudgesOnly = .negated ∧ f.composedOfJudgesAndAssessors = .negated) ∨
      ∃ n, f.panelSize = some n ∧ ¬(3 ≤ n ∧ n % 2 = 1)) ∧
    ((art40Model.expected f).summarySingleJudgeRequired = .established ↔
      f.isFirstInstanceCase = .established ∧ f.isSummaryProcedure = .established) ∧
    ((art40Model.expected f).summarySingleJudgeRequired = .negated ↔
      f.isFirstInstanceCase = .negated ∨ f.isSummaryProcedure = .negated) ∧
    ((art40Model.expected f).ordinarySingleJudgePermitted = .established ↔
      f.isFirstInstanceCase = .established ∧ f.isBasicCourt = .established ∧
      f.basicFactsClear = .established ∧ f.rightsObligationsClear = .established ∧
      f.prohibitedFromSingleJudge = .negated) ∧
    ((art40Model.expected f).ordinarySingleJudgePermitted = .negated ↔
      f.isFirstInstanceCase = .negated ∨ f.isBasicCourt = .negated ∨
      f.basicFactsClear = .negated ∨ f.rightsObligationsClear = .negated ∨
      f.prohibitedFromSingleJudge = .established) ∧
    ((art40Model.expected f).assessorHasEqualRightsObligations = .established ↔
      f.isAssessorInTrial = .established ∧ f.otherLawProvidesOtherwiseForAssessor = .negated) ∧
    ((art40Model.expected f).assessorHasEqualRightsObligations = .negated ↔
      f.isAssessorInTrial = .negated ∨ f.otherLawProvidesOtherwiseForAssessor = .established) := by
  simp only [art40Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff,
    factNot_eq_established_iff, factNot_eq_negated_iff,
    isValidOddPanelSize_eq_established_iff, isValidOddPanelSize_eq_negated_iff, and_self]

/-- 第41条核验输入：二审合议庭（全审判员单数）、中院二审独任条件、发回重审与再审另行组成合议庭。 -/
@[legal_model] structure Art41Facts where
  isSecondInstanceCase : FactStatus
  composedOfJudgesOnly : FactStatus
  panelSize : Option Nat
  isIntermediateCourt : FactStatus
  firstInstanceWasSummary : FactStatus
  appealAgainstRuling : FactStatus
  factsClear : FactStatus
  rightsObligationsClear : FactStatus
  bothPartiesConsented : FactStatus
  isRemandedForRetrial : FactStatus
  newPanelFormedAtOriginalCourt : FactStatus
  isRetrialCase : FactStatus
  originallyFirstInstance : FactStatus
  originallySecondOrSuperiorAssume : FactStatus

/-- 第41条四轨输出：二审合议庭合法、中院二审独任许可、发回重审另组合议庭、再审按原审程序另组合议庭。 -/
@[legal_model] structure Art41Result where
  secondInstancePanelLawful : FactStatus
  secondInstanceSingleJudgePermitted : FactStatus
  remandNewPanelRequiredAndMet : FactStatus
  retrialNewPanelProcedureMet : FactStatus
  deriving DecidableEq, Repr

/-- 第41条：第二审全审判员单数合议、中院特定二审合意独任、发回重审及再审另行组成合议庭。 -/
@[legal_model] def art41Model : LegalModel (Art41Facts → Art41Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 41, "1"⟩,
      "人民法院审理第二审民事案件，由审判员组成合议庭。合议庭的成员人数，必须是单数。"⟩)
    "二审原则由纯审判员组成单数合议庭；中级法院对一审简易程序审结或不服裁定上诉的事实清楚、权利义务明确案件，经双方当事人同意可独任审理；发回重审与再审均须另行组成合议庭（再审按原一审或原二审/提审程序）。"
    "严格要求中院二审独任须双方当事人共同同意且限两类上诉来源。"
    (fun f =>
      { secondInstancePanelLawful :=
          f.isSecondInstanceCase.and (f.composedOfJudgesOnly.and (isValidOddPanelSize f.panelSize))
        secondInstanceSingleJudgePermitted :=
          f.isSecondInstanceCase.and
            (f.isIntermediateCourt.and
              ((f.firstInstanceWasSummary.or f.appealAgainstRuling).and
                (f.factsClear.and (f.rightsObligationsClear.and f.bothPartiesConsented))))
        remandNewPanelRequiredAndMet :=
          f.isRemandedForRetrial.and f.newPanelFormedAtOriginalCourt
        retrialNewPanelProcedureMet :=
          f.isRetrialCase.and
            ((f.originallyFirstInstance.or f.originallySecondOrSuperiorAssume).and
              f.newPanelFormedAtOriginalCourt) })
    (supporting := [
      .related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 41, "2"⟩,
        "中级人民法院对第一审适用简易程序审结或者不服裁定提起上诉的第二审民事案件，事实清楚、权利义务关系明确的，经双方当事人同意，可以由审判员一人独任审理。"⟩)
        "第41条第2款中院二审独任审理",
      .related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 41, "3"⟩,
        "发回重审的案件，原审人民法院应当按照第一审程序另行组成合议庭。"⟩)
        "第41条第3款发回重审另行组成合议庭",
      .related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 41, "4"⟩,
        "审理再审案件，原来是第一审的，按照第一审程序另行组成合议庭；原来是第二审的或者是上级人民法院提审的，按照第二审程序另行组成合议庭。"⟩)
        "第41条第4款再审按原审程序另行组成合议庭"
    ])
    (externalFacts := ["审级与法院级别、成员身份与人数、一审程序类型、双方同意状态、发回重审与再审另行组成合议庭事实。"])

/-- 第41条全称四轨充要定理。 -/
theorem art41_second_instance_and_retrial_org_iff (f : Art41Facts) :
    ((art41Model.expected f).secondInstancePanelLawful = .established ↔
      f.isSecondInstanceCase = .established ∧ f.composedOfJudgesOnly = .established ∧
      ∃ n, f.panelSize = some n ∧ 3 ≤ n ∧ n % 2 = 1) ∧
    ((art41Model.expected f).secondInstancePanelLawful = .negated ↔
      f.isSecondInstanceCase = .negated ∨ f.composedOfJudgesOnly = .negated ∨
      ∃ n, f.panelSize = some n ∧ ¬(3 ≤ n ∧ n % 2 = 1)) ∧
    ((art41Model.expected f).secondInstanceSingleJudgePermitted = .established ↔
      f.isSecondInstanceCase = .established ∧ f.isIntermediateCourt = .established ∧
      (f.firstInstanceWasSummary = .established ∨ f.appealAgainstRuling = .established) ∧
      f.factsClear = .established ∧ f.rightsObligationsClear = .established ∧
      f.bothPartiesConsented = .established) ∧
    ((art41Model.expected f).secondInstanceSingleJudgePermitted = .negated ↔
      f.isSecondInstanceCase = .negated ∨ f.isIntermediateCourt = .negated ∨
      (f.firstInstanceWasSummary = .negated ∧ f.appealAgainstRuling = .negated) ∨
      f.factsClear = .negated ∨ f.rightsObligationsClear = .negated ∨
      f.bothPartiesConsented = .negated) ∧
    ((art41Model.expected f).remandNewPanelRequiredAndMet = .established ↔
      f.isRemandedForRetrial = .established ∧ f.newPanelFormedAtOriginalCourt = .established) ∧
    ((art41Model.expected f).remandNewPanelRequiredAndMet = .negated ↔
      f.isRemandedForRetrial = .negated ∨ f.newPanelFormedAtOriginalCourt = .negated) ∧
    ((art41Model.expected f).retrialNewPanelProcedureMet = .established ↔
      f.isRetrialCase = .established ∧
      (f.originallyFirstInstance = .established ∨ f.originallySecondOrSuperiorAssume = .established) ∧
      f.newPanelFormedAtOriginalCourt = .established) ∧
    ((art41Model.expected f).retrialNewPanelProcedureMet = .negated ↔
      f.isRetrialCase = .negated ∨
      (f.originallyFirstInstance = .negated ∧ f.originallySecondOrSuperiorAssume = .negated) ∨
      f.newPanelFormedAtOriginalCourt = .negated) := by
  simp only [art41Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff,
    isValidOddPanelSize_eq_established_iff, isValidOddPanelSize_eq_negated_iff, and_self]

/-- 第42条明列的六类不得由审判员一人独任审理的案件情形。 -/
@[legal_model, legal_non_action] inductive Art42SingleJudgeBar where
  | stateOrPublicInterest
  | massDisputeAffectingStability
  | widePublicAttentionOrMajorImpact
  | novelOrComplexDifficult
  | lawRequiresCollegialPanel
  | otherUnsuitableForSingleJudge
  deriving DecidableEq, Repr

/-- 第42条禁止独任审理情形清单。 -/
@[legal_model] def art42SingleJudgeBars : LegalModel (List Art42SingleJudgeBar) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 42, "1"⟩,
      "人民法院审理下列民事案件，不得由审判员一人独任审理：\n\n（一）涉及国家利益、社会公共利益的案件；\n\n（二）涉及群体性纠纷，可能影响社会稳定的案件；\n\n（三）人民群众广泛关注或者其他社会影响较大的案件；\n\n（四）属于新类型或者疑难复杂的案件；\n\n（五）法律规定应当组成合议庭审理的案件；\n\n（六）其他不宜由审判员一人独任审理的案件。"⟩)
    "符合六项禁止情形之一即绝对禁止适用审判员一人独任审理。"
    "第6项保留“其他不宜”开放兜底，需结合具体案情由外部事实核定。"
    [.stateOrPublicInterest, .massDisputeAffectingStability, .widePublicAttentionOrMajorImpact,
      .novelOrComplexDifficult, .lawRequiresCollegialPanel, .otherUnsuitableForSingleJudge]

/-- 第42条禁止独任情形原文词项映射。 -/
@[legal_model] def art42SingleJudgeBarsMapping :
    LegalModel.EnumerationMapping art42SingleJudgeBars :=
  art42SingleJudgeBars.mapAtoms [
    ("涉及国家利益、社会公共利益的案件", .stateOrPublicInterest),
    ("涉及群体性纠纷，可能影响社会稳定的案件", .massDisputeAffectingStability),
    ("人民群众广泛关注或者其他社会影响较大的案件", .widePublicAttentionOrMajorImpact),
    ("属于新类型或者疑难复杂的案件", .novelOrComplexDifficult),
    ("法律规定应当组成合议庭审理的案件", .lawRequiresCollegialPanel),
    ("其他不宜由审判员一人独任审理的案件", .otherUnsuitableForSingleJudge)
  ]

/-- 第42条核验输入。 -/
@[legal_model] structure Art42Facts where
  barPresent : Art42SingleJudgeBar → FactStatus

/-- 第42条：任一禁止独任情形存在即禁止独任审理。 -/
@[legal_model] def art42Model : LegalModel (Art42Facts → FactStatus) :=
  art42SingleJudgeBars.withExpected
    (fun f => factAny (art42SingleJudgeBars.expected.map f.barPresent))
    (conclusion := "六类禁止独任情形呈析取关系，任一成立即不得独任审理；六类均否定才排除本条禁令。")

/-- 第42条全称充要定理。 -/
theorem art42_single_judge_prohibition_iff (f : Art42Facts) :
    (art42Model.expected f = .established ↔ ∃ b : Art42SingleJudgeBar, f.barPresent b = .established) ∧
    (art42Model.expected f = .negated ↔ ∀ b : Art42SingleJudgeBar, f.barPresent b = .negated) := by
  constructor
  · simp only [art42Model, LegalModel.withExpected, art42SingleJudgeBars, LegalModel.literal,
      factAny_eq_established_iff, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨_, ⟨b, _, rfl⟩, hb⟩; exact ⟨b, hb⟩
    · rintro ⟨b, hb⟩; exact ⟨_, ⟨b, by cases b <;> simp, rfl⟩, hb⟩
  · simp only [art42Model, LegalModel.withExpected, art42SingleJudgeBars, LegalModel.literal,
      factAny_eq_negated_iff, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h b; exact h _ ⟨b, by cases b <;> simp, rfl⟩
    · rintro h _ ⟨b, _, rfl⟩; exact h b

/-- 第43条核验输入：法院依职权发现不宜独任或当事人提出违法独任异议。 -/
@[legal_model] structure Art43Facts where
  courtFindsUnsuitableDuringTrial : FactStatus
  partyFiledSingleJudgeObjection : FactStatus
  objectionMeritorious : FactStatus

/-- 第43条双轨输出：应当裁定转由合议庭审理、应当裁定驳回当事人异议。 -/
@[legal_model] structure Art43Result where
  mustConvertToCollegialPanel : FactStatus
  mustDismissPartyObjection : FactStatus
  deriving DecidableEq, Repr

/-- 第43条：法院发现不宜独任或当事人异议成立时裁定转合议庭；当事人异议不成立时裁定驳回。 -/
@[legal_model] def art43Model : LegalModel (Art43Facts → Art43Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 43, "1"⟩,
      "人民法院在审理过程中，发现案件不宜由审判员一人独任审理的，应当裁定转由合议庭审理。"⟩)
    "审理中法院主动发现不宜独任，或当事人提出异议经审查成立的，均须裁定转由合议庭审理；仅当当事人提出异议且经审查不成立时裁定驳回。"
    "两项输出分量完整覆盖第1款依职权转换与第2款异议审查双结果。"
    (fun f =>
      { mustConvertToCollegialPanel :=
          f.courtFindsUnsuitableDuringTrial.or
            (f.partyFiledSingleJudgeObjection.and f.objectionMeritorious)
        mustDismissPartyObjection :=
          f.partyFiledSingleJudgeObjection.and f.objectionMeritorious.not })
    (supporting := [.related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 43, "2"⟩,
      "当事人认为案件由审判员一人独任审理违反法律规定的，可以向人民法院提出异议。人民法院对当事人提出的异议应当审查，异议成立的，裁定转由合议庭审理；异议不成立的，裁定驳回。"⟩)
      "第43条第2款当事人对独任审理提出异议及审查处理"])
    (externalFacts := ["审理中法院是否发现不宜独任、当事人是否提出异议及异议是否成立。"])

/-- 第43条全称双轨充要定理。 -/
theorem art43_conversion_to_panel_iff (f : Art43Facts) :
    ((art43Model.expected f).mustConvertToCollegialPanel = .established ↔
      f.courtFindsUnsuitableDuringTrial = .established ∨
      (f.partyFiledSingleJudgeObjection = .established ∧ f.objectionMeritorious = .established)) ∧
    ((art43Model.expected f).mustConvertToCollegialPanel = .negated ↔
      f.courtFindsUnsuitableDuringTrial = .negated ∧
      (f.partyFiledSingleJudgeObjection = .negated ∨ f.objectionMeritorious = .negated)) ∧
    ((art43Model.expected f).mustDismissPartyObjection = .established ↔
      f.partyFiledSingleJudgeObjection = .established ∧ f.objectionMeritorious = .negated) ∧
    ((art43Model.expected f).mustDismissPartyObjection = .negated ↔
      f.partyFiledSingleJudgeObjection = .negated ∨ f.objectionMeritorious = .established) := by
  simp only [art43Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff,
    factNot_eq_established_iff, factNot_eq_negated_iff, and_self]

/-- 第44条核验输入：院长或庭长是否参加合议庭审判，以及审判长身份核验。 -/
@[legal_model] structure Art44Facts where
  presidentOrDivisionChiefParticipates : FactStatus
  presidingJudgeIsParticipatingLeader : FactStatus
  presidingJudgeDesignatedByLeaderFromJudges : FactStatus

/-- 第44条：合议庭审判长确定规则（院长/庭长参审则当然担任，否则由其指定审判员一人担任）。 -/
@[legal_model] def art44Model : LegalModel (Art44Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 44, "1"⟩,
      "合议庭的审判长由院长或者庭长指定审判员一人担任；院长或者庭长参加审判的，由院长或者庭长担任。"⟩)
    "院长或庭长参加审判时由其担任审判长；未参加审判时由院长或庭长指定审判员一人担任。"
    "两分支以院长/庭长是否参审严格互斥切换，并保持未决状态。"
    (fun f =>
      (f.presidentOrDivisionChiefParticipates.and f.presidingJudgeIsParticipatingLeader).or
        (f.presidentOrDivisionChiefParticipates.not.and f.presidingJudgeDesignatedByLeaderFromJudges))
    (externalFacts := ["院长或庭长是否参加本合议庭审判、审判长是否为参审院长/庭长或由其指定的审判员。"])

/-- 第44条全称充要定理。 -/
theorem art44_presiding_judge_iff (f : Art44Facts) :
    (art44Model.expected f = .established ↔
      (f.presidentOrDivisionChiefParticipates = .established ∧
        f.presidingJudgeIsParticipatingLeader = .established) ∨
      (f.presidentOrDivisionChiefParticipates = .negated ∧
        f.presidingJudgeDesignatedByLeaderFromJudges = .established)) ∧
    (art44Model.expected f = .negated ↔
      (f.presidentOrDivisionChiefParticipates = .negated ∨
        f.presidingJudgeIsParticipatingLeader = .negated) ∧
      (f.presidentOrDivisionChiefParticipates = .established ∨
        f.presidingJudgeDesignatedByLeaderFromJudges = .negated)) := by
  simp only [art44Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff,
    factNot_eq_established_iff, factNot_eq_negated_iff, and_self]

/-- 第45条核验输入：合议庭评议多数表决、评议笔录制作、成员签名及不同意见如实记入。 -/
@[legal_model] structure Art45Facts where
  majorityVotes : Nat
  panelMembers : Nat
  minutesPrepared : FactStatus
  signedByPanelMembers : FactStatus
  dissentingOpinionExists : FactStatus
  dissentFaithfullyRecorded : FactStatus

/-- 第45条双轨输出：多数决成立（`2 * majorityVotes > panelMembers` 且 `majorityVotes ≤ panelMembers`）、笔录与不同意见记录合规。 -/
@[legal_model] structure Art45Result where
  majorityAdopted : Bool
  minutesAndDissentCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第45条：合议庭评议实行少数服从多数原则，制作笔录由成员签名，不同意见必须如实记入笔录。 -/
@[legal_model] def art45Model : LegalModel (Art45Facts → Art45Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 45, "1"⟩,
      "合议庭评议案件，实行少数服从多数的原则。评议应当制作笔录，由合议庭成员签名。评议中的不同意见，必须如实记入笔录。"⟩)
    "合议庭表决以严格过半数通过，且必须制作笔录、由全体合议庭成员签名；存在不同意见时必须如实记入笔录。"
    "若无不同意见，则不因未记录不同意见而否定笔录合规性。"
    (fun f =>
      { majorityAdopted := decide (0 < f.panelMembers ∧ f.majorityVotes ≤ f.panelMembers ∧ f.panelMembers < 2 * f.majorityVotes)
        minutesAndDissentCompliant :=
          f.minutesPrepared.and
            (f.signedByPanelMembers.and
              (f.dissentingOpinionExists.not.or f.dissentFaithfullyRecorded)) })
    (externalFacts := ["支持票数与合议庭总人数、是否制作笔录、成员是否签名、是否存在不同意见及是否如实记入笔录。"])

/-- 第45条全称双轨充要定理：精确锁定过半数算术不等式及三态笔录/不同意见合规条件。 -/
theorem art45_deliberation_rules_iff (f : Art45Facts) :
    ((art45Model.expected f).majorityAdopted = true ↔
      0 < f.panelMembers ∧ f.majorityVotes ≤ f.panelMembers ∧ f.panelMembers < 2 * f.majorityVotes) ∧
    ((art45Model.expected f).minutesAndDissentCompliant = .established ↔
      f.minutesPrepared = .established ∧ f.signedByPanelMembers = .established ∧
      (f.dissentingOpinionExists = .negated ∨ f.dissentFaithfullyRecorded = .established)) ∧
    ((art45Model.expected f).minutesAndDissentCompliant = .negated ↔
      f.minutesPrepared = .negated ∨ f.signedByPanelMembers = .negated ∨
      (f.dissentingOpinionExists = .established ∧ f.dissentFaithfullyRecorded = .negated)) := by
  simp only [art45Model, LegalModel.literal, decide_eq_true_eq,
    FactStatus.and_eq_established_iff, factAnd_eq_negated_iff,
    factOr_eq_established_iff, factOr_eq_negated_iff,
    factNot_eq_established_iff, factNot_eq_negated_iff, and_self]

/-- 第46条第3款明列的三类审判人员严重违法行为。 -/
@[legal_model, legal_non_action] inductive Art46Misconduct where
  | embezzlementOrBribery
  | bendingLawForPersonalGain
  | pervertingLawInAdjudication
  deriving DecidableEq, Repr

/-- 第46条严重违法行为清单。 -/
@[legal_model] def art46Misconducts : LegalModel (List Art46Misconduct) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 46, "3"⟩,
      "审判人员有贪污受贿，徇私舞弊，枉法裁判行为的，应当追究法律责任；构成犯罪的，依法追究刑事责任。"⟩)
    "审判人员实施贪污受贿、徇私舞弊或枉法裁判行为须追究法律责任，构成犯罪的依法追究刑事责任。"
    "结合第1款秉公办案与第2款禁受请客送礼构成完整廉洁合规框架。"
    [.embezzlementOrBribery, .bendingLawForPersonalGain, .pervertingLawInAdjudication]

/-- 第46条违法行为原文词项映射。 -/
@[legal_model] def art46MisconductsMapping : LegalModel.EnumerationMapping art46Misconducts :=
  art46Misconducts.mapAtoms [
    ("贪污受贿", .embezzlementOrBribery),
    ("徇私舞弊", .bendingLawForPersonalGain),
    ("枉法裁判", .pervertingLawInAdjudication)
  ]

/-- 第46条核验输入。 -/
@[legal_model] structure Art46Facts where
  handlesCaseImpartiallyByLaw : FactStatus
  acceptedTreatOrGift : FactStatus
  misconductCommitted : Art46Misconduct → FactStatus
  constitutesCrime : FactStatus

/-- 第46条三轨输出：廉洁秉公合规、触发法律责任追究、触发刑事责任追究。 -/
@[legal_model] structure Art46Result where
  judicialConductCompliant : FactStatus
  legalLiabilityTriggered : FactStatus
  criminalLiabilityTriggered : FactStatus
  deriving DecidableEq, Repr

/-- 第46条：审判人员依法秉公办案、禁受请客送礼及贪污受贿/徇私舞弊/枉法裁判双层追责。 -/
@[legal_model] def art46Model : LegalModel (Art46Facts → Art46Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 46, "1"⟩, "审判人员应当依法秉公办案。"⟩)
    "审判人员须依法秉公办案且不得接受请客送礼；实施三类严重违法行为之一触发法律责任，构成犯罪进一步触发刑事责任。"
    "刑事责任追诉以存在严重违法行为且构成犯罪双重成立为前提。"
    (fun f =>
      let anyMisconduct := factAny (art46Misconducts.expected.map f.misconductCommitted)
      { judicialConductCompliant :=
          f.handlesCaseImpartiallyByLaw.and (f.acceptedTreatOrGift.not.and anyMisconduct.not)
        legalLiabilityTriggered := anyMisconduct
        criminalLiabilityTriggered := anyMisconduct.and f.constitutesCrime })
    (supporting := [
      .related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 46, "2"⟩, "审判人员不得接受当事人及其诉讼代理人请客送礼。"⟩)
        "第46条第2款禁止接受请客送礼",
      .related art46Misconducts.reading.source "第46条第3款法律责任与刑事责任"
    ])
    (externalFacts := ["是否依法秉公办案、是否接受请客送礼、是否实施三类严重违法行为及是否构成犯罪。"])

/-- 第46条全称三轨充要定理。 -/
theorem art46_judicial_integrity_iff (f : Art46Facts) :
    ((art46Model.expected f).judicialConductCompliant = .established ↔
      f.handlesCaseImpartiallyByLaw = .established ∧
      f.acceptedTreatOrGift = .negated ∧
      ∀ m : Art46Misconduct, f.misconductCommitted m = .negated) ∧
    ((art46Model.expected f).judicialConductCompliant = .negated ↔
      f.handlesCaseImpartiallyByLaw = .negated ∨
      f.acceptedTreatOrGift = .established ∨
      ∃ m : Art46Misconduct, f.misconductCommitted m = .established) ∧
    ((art46Model.expected f).legalLiabilityTriggered = .established ↔
      ∃ m : Art46Misconduct, f.misconductCommitted m = .established) ∧
    ((art46Model.expected f).legalLiabilityTriggered = .negated ↔
      ∀ m : Art46Misconduct, f.misconductCommitted m = .negated) ∧
    ((art46Model.expected f).criminalLiabilityTriggered = .established ↔
      (∃ m : Art46Misconduct, f.misconductCommitted m = .established) ∧ f.constitutesCrime = .established) ∧
    ((art46Model.expected f).criminalLiabilityTriggered = .negated ↔
      (∀ m : Art46Misconduct, f.misconductCommitted m = .negated) ∨ f.constitutesCrime = .negated) := by
  have hAnyEst :
      factAny (art46Misconducts.expected.map f.misconductCommitted) = .established ↔
      ∃ m : Art46Misconduct, f.misconductCommitted m = .established := by
    simp only [art46Misconducts, LegalModel.literal, factAny_eq_established_iff,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨_, ⟨m, _, rfl⟩, hm⟩; exact ⟨m, hm⟩
    · rintro ⟨m, hm⟩; exact ⟨_, ⟨m, by cases m <;> simp, rfl⟩, hm⟩
  have hAnyNeg :
      factAny (art46Misconducts.expected.map f.misconductCommitted) = .negated ↔
      ∀ m : Art46Misconduct, f.misconductCommitted m = .negated := by
    simp only [art46Misconducts, LegalModel.literal, factAny_eq_negated_iff,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h m; exact h _ ⟨m, by cases m <;> simp, rfl⟩
    · rintro h _ ⟨m, _, rfl⟩; exact h m
  simp only [art46Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factNot_eq_established_iff, factNot_eq_negated_iff,
    hAnyEst, hAnyNeg, and_self]

/-! ## 第四章 回避（第47—50条） -/

/-- 第47条第1款明列的三项应当自行回避事由。 -/
@[legal_model, legal_non_action] inductive Art47RecusalGround where
  | partyOrCloseRelative
  | materialInterestInCase
  | otherRelationshipAffectingImpartiality
  deriving DecidableEq, Repr

/-- 第47条第4款明列的准用回避规定的六类司法辅助及专业人员。 -/
@[legal_model, legal_non_action] inductive Art47ExtendedStaff where
  | judgeAssistant
  | courtClerk
  | judicialTechnician
  | interpreter
  | appraiser
  | inspector
  deriving DecidableEq, Repr

/-- 第47条第1款回避事由清单。 -/
@[legal_model] def art47RecusalGrounds : LegalModel (List Art47RecusalGround) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 47, "1"⟩,
      "审判人员有下列情形之一的，应当自行回避，当事人有权用口头或者书面方式申请他们回避：\n\n（一）是本案当事人或者当事人、诉讼代理人近亲属的；\n\n（二）与本案有利害关系的；\n\n（三）与本案当事人、诉讼代理人有其他关系，可能影响对案件公正审理的。"⟩)
    "存在三项法定情形之一时，审判人员及准用人员应当自行回避，当事人有权口头或书面申请回避。"
    "第2款请客送礼或违规会见另独立赋予当事人要求回避权及触发追责。"
    [.partyOrCloseRelative, .materialInterestInCase, .otherRelationshipAffectingImpartiality]

/-- 第47条第1款回避事由原文词项映射。 -/
@[legal_model] def art47RecusalGroundsMapping :
    LegalModel.EnumerationMapping art47RecusalGrounds :=
  art47RecusalGrounds.mapAtoms [
    ("是本案当事人或者当事人、诉讼代理人近亲属的", .partyOrCloseRelative),
    ("与本案有利害关系的", .materialInterestInCase),
    ("与本案当事人、诉讼代理人有其他关系，可能影响对案件公正审理的", .otherRelationshipAffectingImpartiality)
  ]

/-- 第47条第4款准用回避人员清单。 -/
@[legal_model] def art47ExtendedStaff : LegalModel (List Art47ExtendedStaff) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 47, "4"⟩,
      "前三款规定，适用于法官助理、书记员、司法技术人员、翻译人员、鉴定人、勘验人。"⟩)
    "回避事由、违规会见/请客送礼回避与追责规则同样适用于法官助理、书记员、司法技术人员、翻译人员、鉴定人、勘验人六类人员。"
    "审判人员与六类准用人员合并构成第47条全适用人员范围。"
    [.judgeAssistant, .courtClerk, .judicialTechnician, .interpreter, .appraiser, .inspector]

/-- 第47条第4款准用人员原文词项映射。 -/
@[legal_model] def art47ExtendedStaffMapping :
    LegalModel.EnumerationMapping art47ExtendedStaff :=
  art47ExtendedStaff.mapAtoms [
    ("法官助理", .judgeAssistant),
    ("书记员", .courtClerk),
    ("司法技术人员", .judicialTechnician),
    ("翻译人员", .interpreter),
    ("鉴定人", .appraiser),
    ("勘验人", .inspector)
  ]

/-- 第47条核验输入。 -/
@[legal_model] structure Art47Facts where
  isJudicialOfficer : FactStatus
  isExtendedStaff : Art47ExtendedStaff → FactStatus
  para1Ground : Art47RecusalGround → FactStatus
  acceptedTreatOrGift : FactStatus
  metLitigantOrAgentInViolation : FactStatus

/-- 第47条三轨输出：应当自行回避、当事人有权申请/要求回避、触发第3款依法追究法律责任。 -/
@[legal_model] structure Art47Result where
  mustSelfRecuse : FactStatus
  partyRightToDemandRecusal : FactStatus
  para3LegalLiabilityTriggered : FactStatus
  deriving DecidableEq, Repr

/-- 第47条：审判人员及六类准用人员的自行回避、当事人申请回避与违规会见/受礼追责。 -/
@[legal_model] def art47Model : LegalModel (Art47Facts → Art47Result) :=
  art47RecusalGrounds.withExpected
    (fun f =>
      let covered := f.isJudicialOfficer.or (factAny (art47ExtendedStaff.expected.map f.isExtendedStaff))
      let p1 := factAny (art47RecusalGrounds.expected.map f.para1Ground)
      let p2 := f.acceptedTreatOrGift.or f.metLitigantOrAgentInViolation
      { mustSelfRecuse := covered.and p1
        partyRightToDemandRecusal := covered.and (p1.or p2)
        para3LegalLiabilityTriggered := covered.and p2 })
    (conclusion := "严格区分第1款自行回避+申请回避、第2款当事人要求回避+第3款追责，并将前三款统一扩展至第4款六类准用人员。")

/-- 第47条全称三轨充要定理。 -/
theorem art47_recusal_grounds_and_scope_iff (f : Art47Facts) :
    ((art47Model.expected f).mustSelfRecuse = .established ↔
      (f.isJudicialOfficer = .established ∨ ∃ s : Art47ExtendedStaff, f.isExtendedStaff s = .established) ∧
      ∃ g : Art47RecusalGround, f.para1Ground g = .established) ∧
    ((art47Model.expected f).mustSelfRecuse = .negated ↔
      (f.isJudicialOfficer = .negated ∧ ∀ s : Art47ExtendedStaff, f.isExtendedStaff s = .negated) ∨
      ∀ g : Art47RecusalGround, f.para1Ground g = .negated) ∧
    ((art47Model.expected f).partyRightToDemandRecusal = .established ↔
      (f.isJudicialOfficer = .established ∨ ∃ s : Art47ExtendedStaff, f.isExtendedStaff s = .established) ∧
      ((∃ g : Art47RecusalGround, f.para1Ground g = .established) ∨
        f.acceptedTreatOrGift = .established ∨ f.metLitigantOrAgentInViolation = .established)) ∧
    ((art47Model.expected f).partyRightToDemandRecusal = .negated ↔
      (f.isJudicialOfficer = .negated ∧ ∀ s : Art47ExtendedStaff, f.isExtendedStaff s = .negated) ∨
      ((∀ g : Art47RecusalGround, f.para1Ground g = .negated) ∧
        f.acceptedTreatOrGift = .negated ∧ f.metLitigantOrAgentInViolation = .negated)) ∧
    ((art47Model.expected f).para3LegalLiabilityTriggered = .established ↔
      (f.isJudicialOfficer = .established ∨ ∃ s : Art47ExtendedStaff, f.isExtendedStaff s = .established) ∧
      (f.acceptedTreatOrGift = .established ∨ f.metLitigantOrAgentInViolation = .established)) ∧
    ((art47Model.expected f).para3LegalLiabilityTriggered = .negated ↔
      (f.isJudicialOfficer = .negated ∧ ∀ s : Art47ExtendedStaff, f.isExtendedStaff s = .negated) ∨
      (f.acceptedTreatOrGift = .negated ∧ f.metLitigantOrAgentInViolation = .negated)) := by
  have hStaffEst :
      factAny (art47ExtendedStaff.expected.map f.isExtendedStaff) = .established ↔
      ∃ s : Art47ExtendedStaff, f.isExtendedStaff s = .established := by
    simp only [art47ExtendedStaff, LegalModel.literal, factAny_eq_established_iff,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨_, ⟨s, _, rfl⟩, hs⟩; exact ⟨s, hs⟩
    · rintro ⟨s, hs⟩; exact ⟨_, ⟨s, by cases s <;> simp, rfl⟩, hs⟩
  have hStaffNeg :
      factAny (art47ExtendedStaff.expected.map f.isExtendedStaff) = .negated ↔
      ∀ s : Art47ExtendedStaff, f.isExtendedStaff s = .negated := by
    simp only [art47ExtendedStaff, LegalModel.literal, factAny_eq_negated_iff,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h s; exact h _ ⟨s, by cases s <;> simp, rfl⟩
    · rintro h _ ⟨s, _, rfl⟩; exact h s
  have hGroundEst :
      factAny (art47RecusalGrounds.expected.map f.para1Ground) = .established ↔
      ∃ g : Art47RecusalGround, f.para1Ground g = .established := by
    simp only [art47RecusalGrounds, LegalModel.literal, factAny_eq_established_iff,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨_, ⟨g, _, rfl⟩, hg⟩; exact ⟨g, hg⟩
    · rintro ⟨g, hg⟩; exact ⟨_, ⟨g, by cases g <;> simp, rfl⟩, hg⟩
  have hGroundNeg :
      factAny (art47RecusalGrounds.expected.map f.para1Ground) = .negated ↔
      ∀ g : Art47RecusalGround, f.para1Ground g = .negated := by
    simp only [art47RecusalGrounds, LegalModel.literal, factAny_eq_negated_iff,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h g; exact h _ ⟨g, by cases g <;> simp, rfl⟩
    · rintro h _ ⟨g, _, rfl⟩; exact h g
  simp only [art47Model, LegalModel.withExpected, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff,
    hStaffEst, hStaffNeg, hGroundEst, hGroundNeg, and_self]

/-- 第48条核验输入：回避申请说明理由、提出时机与决定前暂停工作（紧急措施除外）。 -/
@[legal_model] structure Art48Facts where
  reasonsStated : FactStatus
  filedAtStartOfTrial : FactStatus
  groundKnownAfterStart : FactStatus
  filedBeforeEndOfCourtDebate : FactStatus
  recusalDecisionPending : FactStatus
  urgentMeasureRequired : FactStatus

/-- 第48条双轨输出：回避申请程序适格、被申请人员决定前应当暂停参与本案工作。 -/
@[legal_model] structure Art48Result where
  applicationProcedurallyValid : FactStatus
  mustSuspendParticipationBeforeDecision : FactStatus
  deriving DecidableEq, Repr

/-- 第48条：回避申请须说明理由且在开庭审理时（或事后知悉则在辩论终结前）提出；决定前暂停工作但紧急措施除外。 -/
@[legal_model] def art48Model : LegalModel (Art48Facts → Art48Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 48, "1"⟩,
      "当事人提出回避申请，应当说明理由，在案件开始审理时提出；回避事由在案件开始审理后知道的，也可以在法庭辩论终结前提出。"⟩)
    "回避申请须说明理由并满足开始审理时提出或事后知悉于辩论终结前提出二选一时限；法院作出决定前被申请人员须暂停参与本案工作，唯需采取紧急措施时除外。"
    "与第50条复议期间不停止参与工作形成两阶段制度区分。"
    (fun f =>
      { applicationProcedurallyValid :=
          f.reasonsStated.and
            (f.filedAtStartOfTrial.or (f.groundKnownAfterStart.and f.filedBeforeEndOfCourtDebate))
        mustSuspendParticipationBeforeDecision :=
          f.recusalDecisionPending.and f.urgentMeasureRequired.not })
    (supporting := [.related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 48, "2"⟩,
      "被申请回避的人员在人民法院作出是否回避的决定前，应当暂停参与本案的工作，但案件需要采取紧急措施的除外。"⟩)
      "第48条第2款决定前暂停参与本案工作及紧急措施例外"])
    (externalFacts := ["是否说明理由、提出时点及知悉时点、是否尚待决定及是否需要采取紧急措施。"])

/-- 第48条全称双轨充要定理。 -/
theorem art48_recusal_timing_and_suspension_iff (f : Art48Facts) :
    ((art48Model.expected f).applicationProcedurallyValid = .established ↔
      f.reasonsStated = .established ∧
      (f.filedAtStartOfTrial = .established ∨
        (f.groundKnownAfterStart = .established ∧ f.filedBeforeEndOfCourtDebate = .established))) ∧
    ((art48Model.expected f).applicationProcedurallyValid = .negated ↔
      f.reasonsStated = .negated ∨
      (f.filedAtStartOfTrial = .negated ∧
        (f.groundKnownAfterStart = .negated ∨ f.filedBeforeEndOfCourtDebate = .negated))) ∧
    ((art48Model.expected f).mustSuspendParticipationBeforeDecision = .established ↔
      f.recusalDecisionPending = .established ∧ f.urgentMeasureRequired = .negated) ∧
    ((art48Model.expected f).mustSuspendParticipationBeforeDecision = .negated ↔
      f.recusalDecisionPending = .negated ∨ f.urgentMeasureRequired = .established) := by
  simp only [art48Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff,
    factNot_eq_established_iff, factNot_eq_negated_iff, and_self]

/-- 第49条明列的三类被申请回避人员层级。 -/
@[legal_model, legal_non_action] inductive Art49RecusalTarget where
  | presidentAsPresidingOrSingleJudge
  | judicialOfficer
  | otherPersonnel
  deriving DecidableEq, Repr

/-- 第49条明列的三类回避决定机关/主体。 -/
@[legal_model, legal_non_action] inductive Art49DecisionAuthority where
  | adjudicationCommittee
  | courtPresident
  | presidingOrSingleJudge
  deriving DecidableEq, Repr

/-- 第49条被申请回避人员类别清单。 -/
@[legal_model] def art49Targets : LegalModel (List Art49RecusalTarget) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 49, "1"⟩,
      "院长担任审判长或者独任审判员时的回避，由审判委员会决定；审判人员的回避，由院长决定；其他人员的回避，由审判长或者独任审判员决定。"⟩)
    "第49条按被申请回避人员身份将决定权严格分流给审判委员会、院长与审判长或独任审判员。"
    "三类对象与三类决定主体呈一一对应关系。"
    [.presidentAsPresidingOrSingleJudge, .judicialOfficer, .otherPersonnel]

/-- 第49条被申请回避对象原文词项映射。 -/
@[legal_model] def art49TargetsMapping : LegalModel.EnumerationMapping art49Targets :=
  art49Targets.mapAtoms [
    ("院长担任审判长或者独任审判员", .presidentAsPresidingOrSingleJudge),
    ("审判人员", .judicialOfficer),
    ("其他人员", .otherPersonnel)
  ]

/-- 第49条决定主体清单。 -/
@[legal_model] def art49Authorities : LegalModel (List Art49DecisionAuthority) :=
  art49Targets.withExpected [.adjudicationCommittee, .courtPresident, .presidingOrSingleJudge]
    (conclusion := "三类回避决定主体分别为审判委员会、院长、审判长或者独任审判员。")

/-- 第49条决定主体原文词项映射。 -/
@[legal_model] def art49AuthoritiesMapping : LegalModel.EnumerationMapping art49Authorities :=
  art49Authorities.mapAtoms [
    ("审判委员会", .adjudicationCommittee),
    ("院长", .courtPresident),
    ("审判长或者独任审判员", .presidingOrSingleJudge)
  ]

/-- 第49条决定主体中的审判委员会组织类别关联。 -/
@[legal_model, legal_organization_use] def art49AuthoritiesRefs :
    OrganizationReferences art49AuthoritiesMapping :=
  art49AuthoritiesMapping.orgRefs fun
    | .adjudicationCommittee =>
        some (.organizationType CnLaw.Semantics.OrganizationAuthority.judicialCommitteeType)
    | .courtPresident | .presidingOrSingleJudge => none

/-- 第49条：确定各类人员回避的法定有权决定主体。 -/
@[legal_model] def art49Model : LegalModel (Art49RecusalTarget → Art49DecisionAuthority) :=
  art49Targets.withExpected
    (fun t =>
      match t with
      | .presidentAsPresidingOrSingleJudge => .adjudicationCommittee
      | .judicialOfficer => .courtPresident
      | .otherPersonnel => .presidingOrSingleJudge)
    (conclusion := "院长任审判长/独任审判员由审委会决定，审判人员由院长决定，其他人员由审判长或独任审判员决定。")

/-- 第49条全称一一对应定理。 -/
theorem art49_recusal_decision_authority_iff (t : Art49RecusalTarget) (a : Art49DecisionAuthority) :
    art49Model.expected t = a ↔
      (t = .presidentAsPresidingOrSingleJudge ∧ a = .adjudicationCommittee) ∨
      (t = .judicialOfficer ∧ a = .courtPresident) ∨
      (t = .otherPersonnel ∧ a = .presidingOrSingleJudge) := by
  cases t <;> cases a <;> decide

/-- 第50条核验输入：三日决定期限、一次复议申请资格、复议期间不停止工作与三日复议决定。 -/
@[legal_model] structure Art50Facts where
  applicationDate : Ymd
  decisionDate : Ymd
  schedule : DaySchedule
  applicantDissatisfied : FactStatus
  filedUponReceivingDecision : FactStatus
  priorReconsiderationCount : Nat
  reconsiderationDate : Ymd
  reconsiderationDecisionDate : Ymd
  applicantNotifiedOfReconsideration : FactStatus

/-- 第50条四轨输出：初审决定按三日作结、允许申请复议一次、复议期间不停止工作（恒真）、复议决定按三日作结并通知。 -/
@[legal_model] structure Art50Result where
  initialDecisionTimely : FactStatus
  reconsiderationPermitted : FactStatus
  workContinuesDuringReconsideration : Bool
  reconsiderationDecisionTimelyAndNotified : FactStatus
  deriving DecidableEq, Repr

/-- 第50条：三日内决定回避、可申请复议一次、复议期间不停止参与工作、三日内作出复议决定并通知（精确复用 `TimePeriod.computePeriodEnd`）。 -/
@[legal_model] def art50Model : LegalModel (Art50Facts → Art50Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 50, "1"⟩,
      "人民法院对当事人提出的回避申请，应当在申请提出的三日内，以口头或者书面形式作出决定。申请人对决定不服的，可以在接到决定时申请复议一次。复议期间，被申请回避的人员，不停止参与本案的工作。人民法院对复议申请，应当在三日内作出复议决定，并通知复议申请人。"⟩)
    "回避初审决定与复议决定均适用精确三日届满计算（排除起算日并遵循第85条第3款法定休假日顺延）；复议严格限一次，且复议期间被申请人员不停止参与本案工作。"
    "精确公历三日由 `TimePeriod.computePeriodEnd` 计算；日期无效时自动保留 `.undetermined`。"
    (fun f =>
      let initialWithin3 :=
        match computePeriodEnd f.applicationDate (.days 3) .excludeStartDay .rolloverToNextWorkday f.schedule with
        | .determined due => optBoolToFact (ymdLe? f.decisionDate due)
        | .unknown _ => .undetermined
      let reconWithin3 :=
        match computePeriodEnd f.reconsiderationDate (.days 3) .excludeStartDay .rolloverToNextWorkday f.schedule with
        | .determined due => optBoolToFact (ymdLe? f.reconsiderationDecisionDate due)
        | .unknown _ => .undetermined
      { initialDecisionTimely := initialWithin3
        reconsiderationPermitted :=
          f.applicantDissatisfied.and
            (f.filedUponReceivingDecision.and
              (if f.priorReconsiderationCount = 0 then .established else .negated))
        workContinuesDuringReconsideration := true
        reconsiderationDecisionTimelyAndNotified :=
          reconWithin3.and f.applicantNotifiedOfReconsideration })
    (supporting := [.related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 85, "2"⟩,
      "期间以时、日、月、年计算。期间开始的时和日，不计算在期间内。"⟩)
      "第85条第2款起算日不计入期间"])
    (externalFacts := ["申请日、初审决定日、法定休假日历、复议申请次数、复议申请日、复议决定日及通知状态。"])

/-- 第50条全称复议、三日时效与工作继续定理：精确锁定全部四个输出分量的充要条件。 -/
theorem art50_reconsideration_and_continuity_iff (f : Art50Facts) :
    (art50Model.expected f).initialDecisionTimely =
      (match computePeriodEnd f.applicationDate (.days 3) .excludeStartDay .rolloverToNextWorkday f.schedule with
       | .determined due => optBoolToFact (ymdLe? f.decisionDate due)
       | .unknown _ => .undetermined) ∧
    ((art50Model.expected f).reconsiderationPermitted = .established ↔
      f.applicantDissatisfied = .established ∧
      f.filedUponReceivingDecision = .established ∧
      f.priorReconsiderationCount = 0) ∧
    ((art50Model.expected f).reconsiderationPermitted = .negated ↔
      f.applicantDissatisfied = .negated ∨
      f.filedUponReceivingDecision = .negated ∨
      f.priorReconsiderationCount ≠ 0) ∧
    (art50Model.expected f).workContinuesDuringReconsideration = true ∧
    (art50Model.expected f).reconsiderationDecisionTimelyAndNotified =
      ((match computePeriodEnd f.reconsiderationDate (.days 3) .excludeStartDay .rolloverToNextWorkday f.schedule with
        | .determined due => optBoolToFact (ymdLe? f.reconsiderationDecisionDate due)
        | .unknown _ => .undetermined).and f.applicantNotifiedOfReconsideration) := by
  by_cases h0 : f.priorReconsiderationCount = 0
  · simp [art50Model, LegalModel.literal, h0, FactStatus.and_eq_established_iff,
      factAnd_eq_negated_iff]
  · simp [art50Model, LegalModel.literal, h0, FactStatus.and_eq_established_iff,
      factAnd_eq_negated_iff]

/-- 第50条三日精确公历与第3/4日边界见证（2024-03-01 起算排除当日，2024-03-04 届满按期，2024-03-05 逾期）。 -/
theorem art50_three_day_deadline_boundaries :
    (art50Model.expected
      { applicationDate := ⟨2024, 3, 1⟩
        decisionDate := ⟨2024, 3, 4⟩
        schedule := calendarOnlySchedule
        applicantDissatisfied := .established
        filedUponReceivingDecision := .established
        priorReconsiderationCount := 0
        reconsiderationDate := ⟨2024, 3, 4⟩
        reconsiderationDecisionDate := ⟨2024, 3, 7⟩
        applicantNotifiedOfReconsideration := .established }).initialDecisionTimely = .established ∧
    (art50Model.expected
      { applicationDate := ⟨2024, 3, 1⟩
        decisionDate := ⟨2024, 3, 5⟩
        schedule := calendarOnlySchedule
        applicantDissatisfied := .established
        filedUponReceivingDecision := .established
        priorReconsiderationCount := 1
        reconsiderationDate := ⟨2024, 3, 5⟩
        reconsiderationDecisionDate := ⟨2024, 3, 9⟩
        applicantNotifiedOfReconsideration := .established }).initialDecisionTimely = .negated ∧
    (art50Model.expected
      { applicationDate := ⟨2024, 3, 1⟩
        decisionDate := ⟨2024, 3, 5⟩
        schedule := calendarOnlySchedule
        applicantDissatisfied := .established
        filedUponReceivingDecision := .established
        priorReconsiderationCount := 1
        reconsiderationDate := ⟨2024, 3, 5⟩
        reconsiderationDecisionDate := ⟨2024, 3, 9⟩
        applicantNotifiedOfReconsideration := .established }).reconsiderationPermitted = .negated ∧
    (art50Model.expected
      { applicationDate := ⟨2024, 3, 1⟩
        decisionDate := ⟨2024, 3, 4⟩
        schedule := calendarOnlySchedule
        applicantDissatisfied := .established
        filedUponReceivingDecision := .established
        priorReconsiderationCount := 0
        reconsiderationDate := ⟨2024, 3, 4⟩
        reconsiderationDecisionDate := ⟨2024, 3, 7⟩
        applicantNotifiedOfReconsideration := .established }).reconsiderationDecisionTimelyAndNotified = .established := by
  decide

end CnLaw.Semantics.Procedural.CivilProcedurePart1.TrialOrgAndRecusal
