import CnLaw.Semantics.Procedural.CivilProcedurePart1.Common

/-!
# 《中华人民共和国民事诉讼法》（2023 年修正）第十二章第五节、第十三章与第十四章语义模型

本模块覆盖《中华人民共和国民事诉讼法》（`cn_09_003`，2023-09-01 修正，2024-01-01 施行）第 156 条至
第 183 条中尚未在主干登记的全部 25 条条款（第 156–164、166–177、179、181–183 条；不触动主干已登记的
第 165、178、180 条）：
- **第十二章第五节（判决和裁定，第 156–159 条）**：先行判决、十一项裁定适用范围与前三项可上诉边界、
  生效裁判三路径、公众查阅生效裁判与三类保密例外；
- **第十三章（简易程序，第 160–164、166–170 条）**：简易程序法定与约定适用、口头起诉与即时审理、
  简便方式保障陈述权、独任制豁免范围、三个月加一个月公历审限、小额诉讼六项排除与两个月加一个月审限、
  小额异议与程序转换；
- **第十四章（第二审程序，第 171–177、179、181–183 条）**：判决 15 日与裁定 10 日上诉期、上诉状必备项、
  副本份数与五日移交、五/十五/五/五日送达与不答辩不阻断、上诉请求审查、不开庭审理严苛例外、
  四种二审处理方式与禁止二次发回重审、二回调解书送达即撤销原判、准用一审普通程序、二审终审及
  判决三个月与裁定三十日审限非对称规则。
-/

namespace CnLaw.Semantics.Procedural.CivilProcedurePart2.SummarySmallClaimsAndAppeal

open CnLaw CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.Procedural.CivilProcedurePart2

/-! ## 第 156 条：先行判决 -/

/-- 第 156 条：部分事实清楚先行判决要件输入。 -/
@[legal_model] structure Art156Facts where
  caseUnderTrial : FactStatus
  partOfFactsClear : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art156PartialJudgment : LegalModel (Art156Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 156) "1"
      "人民法院审理案件，其中一部分事实已经清楚，可以就该部分先行判决。")
    "人民法院审理案件中一部分事实已经清楚时，可就该部分先行判决。"
    "仅刻画法定许可条件；是否行使先行判决裁量权另由审理法院决定。"
    (fun f => f.caseUnderTrial.and f.partOfFactsClear)
    (externalFacts := ["案件是否处于人民法院审理阶段", "案件中是否存在一部分已经查清的事实"])

theorem art156_full_tristate_spec (f : Art156Facts) :
    (art156PartialJudgment.expected f = .established ↔
      f.caseUnderTrial = .established ∧ f.partOfFactsClear = .established) ∧
    (art156PartialJudgment.expected f = .negated ↔
      f.caseUnderTrial = .negated ∨ f.partOfFactsClear = .negated) := by
  simp [art156PartialJudgment, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 157 条：裁定适用范围、前三项可上诉及裁定书形式 -/

/-- 第 157 条第 1 款明列的十一项裁定适用范围。 -/
@[legal_model, legal_non_action] inductive Art157RulingScope where
  | inadmissible
  | jurisdictionObjection
  | dismissAction
  | preservationAndAdvanceExecution
  | withdrawalPermission
  | stayOrTerminateSuit
  | clericalErrorCorrection
  | stayOrTerminateEnforcement
  | setAsideOrNonEnforcementArbitralAward
  | nonEnforcementNotarizedDebt
  | otherRulingMatters
  deriving DecidableEq, Repr

@[legal_model] def art157RulingScopes : LegalModel (List Art157RulingScope) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 157) "1"
      "裁定适用于下列范围：\n（一）不予受理；\n（二）对管辖权有异议的；\n（三）驳回起诉；\n（四）保全和先予执行；\n（五）准许或者不准许撤诉；\n（六）中止或者终结诉讼；\n（七）补正判决书中的笔误；\n（八）中止或者终结执行；\n（九）撤销或者不予执行仲裁裁决；\n（十）不予执行公证机关赋予强制执行效力的债权文书；\n（十一）其他需要裁定解决的事项。")
    "第157条第1款明列裁定适用的十一项法定范围，其中第11项为兜底事项。"
    "可上诉范围另受第157条第2款限定，仅涵盖第一项至第三项。"
    [.inadmissible, .jurisdictionObjection, .dismissAction,
     .preservationAndAdvanceExecution, .withdrawalPermission, .stayOrTerminateSuit,
     .clericalErrorCorrection, .stayOrTerminateEnforcement,
     .setAsideOrNonEnforcementArbitralAward, .nonEnforcementNotarizedDebt, .otherRulingMatters]

@[legal_model] def art157RulingScopeTerms : LegalModel.EnumerationMapping art157RulingScopes :=
  art157RulingScopes.mapAtoms [
    ("不予受理", .inadmissible),
    ("对管辖权有异议的", .jurisdictionObjection),
    ("驳回起诉", .dismissAction),
    ("保全和先予执行", .preservationAndAdvanceExecution),
    ("准许或者不准许撤诉", .withdrawalPermission),
    ("中止或者终结诉讼", .stayOrTerminateSuit),
    ("补正判决书中的笔误", .clericalErrorCorrection),
    ("中止或者终结执行", .stayOrTerminateEnforcement),
    ("撤销或者不予执行仲裁裁决", .setAsideOrNonEnforcementArbitralAward),
    ("不予执行公证机关赋予强制执行效力的债权文书", .nonEnforcementNotarizedDebt),
    ("其他需要裁定解决的事项", .otherRulingMatters)
  ]

/-- 第 157 条第 2、3 款：裁定上诉资格与书面/口头形式要件输入。 -/
@[legal_model] structure Art157Facts where
  scope : Art157RulingScope
  isOralRuling : FactStatus
  statesResultAndReasons : FactStatus
  signedByJudgeAndClerk : FactStatus
  affixedCourtSeal : FactStatus
  recordedInMinutes : FactStatus
  deriving DecidableEq, Repr

/-- 第 157 条综合输出：可上诉性及裁定形式合规性。 -/
@[legal_model] structure Art157Outcome where
  appealableUnderArt157 : FactStatus
  writtenFormCompliant : FactStatus
  oralFormCompliant : FactStatus
  formCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art157RulingRules : LegalModel (Art157Facts → Art157Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 157) "2-3"
      "对前款第一项至第三项裁定，可以上诉。\n裁定书应当写明裁定结果和作出该裁定的理由。裁定书由审判人员、书记员署名，加盖人民法院印章。口头裁定的，记入笔录。")
    "第157条第2款限定仅第一项至第三项裁定可上诉；第3款要求书面裁定书载明结果、理由并署名盖章，口头裁定须记入笔录。"
    "对不予受理、管辖权异议、驳回起诉以外的其他裁定，本款不赋予上诉权；是否可申请复议依专门条款另核。"
    (fun f =>
      let appealable :=
        FactStatus.ofBool (decide (f.scope = .inadmissible ∨ f.scope = .jurisdictionObjection ∨
          f.scope = .dismissAction))
      let written :=
        FactStatus.all [f.isOralRuling.not, f.statesResultAndReasons,
          f.signedByJudgeAndClerk, f.affixedCourtSeal]
      let oral := f.isOralRuling.and f.recordedInMinutes
      ⟨appealable, written, oral, written.or oral⟩)
    (supporting := [art157RulingScopes.asRelatedSupport "第157条第1款十一项裁定范围枚举。"])
    (externalFacts := ["裁定事项所属项别", "是否为口头裁定", "书面裁定书是否载明结果理由并署名盖章", "口头裁定是否记入笔录"])

theorem art157_full_tristate_spec (f : Art157Facts) :
    ((art157RulingRules.expected f).appealableUnderArt157 = .established ↔
      f.scope = .inadmissible ∨ f.scope = .jurisdictionObjection ∨ f.scope = .dismissAction) ∧
    ((art157RulingRules.expected f).appealableUnderArt157 = .negated ↔
      f.scope ≠ .inadmissible ∧ f.scope ≠ .jurisdictionObjection ∧ f.scope ≠ .dismissAction) ∧
    ((art157RulingRules.expected f).writtenFormCompliant = .established ↔
      f.isOralRuling = .negated ∧ f.statesResultAndReasons = .established ∧
      f.signedByJudgeAndClerk = .established ∧ f.affixedCourtSeal = .established) ∧
    ((art157RulingRules.expected f).writtenFormCompliant = .negated ↔
      f.isOralRuling = .established ∨ f.statesResultAndReasons = .negated ∨
      f.signedByJudgeAndClerk = .negated ∨ f.affixedCourtSeal = .negated) ∧
    ((art157RulingRules.expected f).oralFormCompliant = .established ↔
      f.isOralRuling = .established ∧ f.recordedInMinutes = .established) ∧
    ((art157RulingRules.expected f).oralFormCompliant = .negated ↔
      f.isOralRuling = .negated ∨ f.recordedInMinutes = .negated) ∧
    ((art157RulingRules.expected f).formCompliant =
      (art157RulingRules.expected f).writtenFormCompliant.or
        (art157RulingRules.expected f).oralFormCompliant) := by
  simp [art157RulingRules, LegalModel.literal, fs_ofBool_eq_established_iff,
    fs_ofBool_eq_negated_iff,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第 158 条：发生法律效力的判决、裁定 -/

/-- 第 158 条：生效裁判三路径输入。 -/
@[legal_model] structure Art158Facts where
  isSpcDecision : FactStatus
  appealNotPermittedByLaw : FactStatus
  appealPeriodExpired : FactStatus
  appealFiled : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art158EffectiveDecision : LegalModel (Art158Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 158) "1"
      "最高人民法院的判决、裁定，以及依法不准上诉或者超过上诉期没有上诉的判决、裁定，是发生法律效力的判决、裁定。")
    "最高人民法院裁判、依法不准上诉裁判、或已超过上诉期且未上诉的裁判，均发生法律效力。"
    "第二审裁判终审生效另见第182条，特别程序一审终审另见第185条。"
    (fun f =>
      f.isSpcDecision.or (f.appealNotPermittedByLaw.or (f.appealPeriodExpired.and f.appealFiled.not)))
    (externalFacts := ["是否为最高人民法院作出的判决或裁定", "是否依法不准上诉", "法定上诉期是否已届满", "当事人是否已提起上诉"])

theorem art158_full_tristate_spec (f : Art158Facts) :
    (art158EffectiveDecision.expected f = .established ↔
      f.isSpcDecision = .established ∨ f.appealNotPermittedByLaw = .established ∨
        (f.appealPeriodExpired = .established ∧ f.appealFiled = .negated)) ∧
    (art158EffectiveDecision.expected f = .negated ↔
      f.isSpcDecision = .negated ∧ f.appealNotPermittedByLaw = .negated ∧
        (f.appealPeriodExpired = .negated ∨ f.appealFiled = .established)) := by
  simp [art158EffectiveDecision, LegalModel.literal,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第 159 条：公众查阅生效裁判文书及保密例外 -/

/-- 第 159 条：公众查阅生效裁判文书要件输入。 -/
@[legal_model] structure Art159Facts where
  isEffectiveJudgmentOrRuling : FactStatus
  involvesStateSecret : FactStatus
  involvesTradeSecret : FactStatus
  involvesPersonalPrivacy : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art159PublicInspection : LegalModel (Art159Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 159) "1"
      "公众可以查阅发生法律效力的判决书、裁定书，但涉及国家秘密、商业秘密和个人隐私的内容除外。")
    "公众对已发生法律效力的判决书、裁定书享有查阅权，但涉及国家秘密、商业秘密或个人隐私的内容排除查阅。"
    "对包含部分保密内容的文书，仅排除涉密或隐私内容部分；具体脱敏与上网公开规范另见司法解释。"
    (fun f =>
      FactStatus.all [f.isEffectiveJudgmentOrRuling, f.involvesStateSecret.not,
        f.involvesTradeSecret.not, f.involvesPersonalPrivacy.not])
    (externalFacts := ["裁判文书是否已发生法律效力", "内容是否涉及国家秘密、商业秘密或个人隐私"])

theorem art159_full_tristate_spec (f : Art159Facts) :
    (art159PublicInspection.expected f = .established ↔
      f.isEffectiveJudgmentOrRuling = .established ∧ f.involvesStateSecret = .negated ∧
      f.involvesTradeSecret = .negated ∧ f.involvesPersonalPrivacy = .negated) ∧
    (art159PublicInspection.expected f = .negated ↔
      f.isEffectiveJudgmentOrRuling = .negated ∨ f.involvesStateSecret = .established ∨
      f.involvesTradeSecret = .established ∨ f.involvesPersonalPrivacy = .established) := by
  simp [art159PublicInspection, LegalModel.literal,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第 160 条：简易程序的法定适用与约定适用 -/

/-- 第 160 条：简易程序适用条件输入。 -/
@[legal_model] structure Art160Facts where
  isBasicCourtOrTribunal : FactStatus
  factsClear : FactStatus
  rightsObligationsClear : FactStatus
  disputeMinor : FactStatus
  bothPartiesAgreedSummary : FactStatus
  deriving DecidableEq, Repr

/-- 第 160 条输出：法定简易适用、约定简易适用与总适用性。 -/
@[legal_model] structure Art160Outcome where
  directSummaryApplicable : FactStatus
  agreedSummaryApplicable : FactStatus
  summaryApplicable : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art160SummaryApplicability : LegalModel (Art160Facts → Art160Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 160) "1-2"
      "基层人民法院和它派出的法庭审理事实清楚、权利义务关系明确、争议不大的简单的民事案件，适用本章规定。\n基层人民法院和它派出的法庭审理前款规定以外的民事案件，当事人双方也可以约定适用简易程序。")
    "基层法院及其派出法庭审理事实清楚、权利义务关系明确、争议不大的简单民事案件直接适用简易程序；审理其他民事案件时双方亦可约定适用。"
    "中级以上人民法院一审案件不适用简易程序；当事人约定不得违反司法解释禁止适用简易程序的情形。"
    (fun f =>
      let simple := FactStatus.all [f.factsClear, f.rightsObligationsClear, f.disputeMinor]
      let direct := f.isBasicCourtOrTribunal.and simple
      let agreed := f.isBasicCourtOrTribunal.and f.bothPartiesAgreedSummary
      ⟨direct, agreed, direct.or agreed⟩)
    (externalFacts := ["审理法院是否为基层人民法院或其派出法庭", "案件是否事实清楚、权利义务明确、争议不大", "双方当事人是否约定适用简易程序"])

theorem art160_full_tristate_spec (f : Art160Facts) :
    ((art160SummaryApplicability.expected f).directSummaryApplicable = .established ↔
      f.isBasicCourtOrTribunal = .established ∧ f.factsClear = .established ∧
      f.rightsObligationsClear = .established ∧ f.disputeMinor = .established) ∧
    ((art160SummaryApplicability.expected f).directSummaryApplicable = .negated ↔
      f.isBasicCourtOrTribunal = .negated ∨ f.factsClear = .negated ∨
      f.rightsObligationsClear = .negated ∨ f.disputeMinor = .negated) ∧
    ((art160SummaryApplicability.expected f).agreedSummaryApplicable = .established ↔
      f.isBasicCourtOrTribunal = .established ∧ f.bothPartiesAgreedSummary = .established) ∧
    ((art160SummaryApplicability.expected f).agreedSummaryApplicable = .negated ↔
      f.isBasicCourtOrTribunal = .negated ∨ f.bothPartiesAgreedSummary = .negated) ∧
    ((art160SummaryApplicability.expected f).summaryApplicable =
      (art160SummaryApplicability.expected f).directSummaryApplicable.or
        (art160SummaryApplicability.expected f).agreedSummaryApplicable) := by
  simp [art160SummaryApplicability, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff]

/-! ## 第 161 条：口头起诉与双方同时到庭请求解决 -/

/-- 第 161 条：口头起诉与双方同时到庭要件输入。 -/
@[legal_model] structure Art161Facts where
  isSimpleCivilCase : FactStatus
  bothPartiesAppearAtBasicCourt : FactStatus
  requestDisputeResolution : FactStatus
  deriving DecidableEq, Repr

/-- 第 161 条输出：允许口头起诉与允许当即或另定日期审理。 -/
@[legal_model] structure Art161Outcome where
  oralComplaintPermitted : FactStatus
  immediateOrScheduledHearingPermitted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art161OralComplaintAndImmediateHearing : LegalModel (Art161Facts → Art161Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 161) "1-2"
      "对简单的民事案件，原告可以口头起诉。\n当事人双方可以同时到基层人民法院或者它派出的法庭，请求解决纠纷。基层人民法院或者它派出的法庭可以当即审理，也可以另定日期审理。")
    "简单民事案件允许原告口头起诉；双方同时到基层法院或派出法庭请求解决纠纷的，法院可当即审理或另定日期审理。"
    "口头起诉仍须满足起诉实质条件；当即审理与另定日期均属法院审理安排裁量。"
    (fun f =>
      ⟨f.isSimpleCivilCase, f.bothPartiesAppearAtBasicCourt.and f.requestDisputeResolution⟩)
    (externalFacts := ["是否属于简单民事案件", "双方是否同时到基层法院或派出法庭", "是否共同请求解决纠纷"])

theorem art161_full_tristate_spec (f : Art161Facts) :
    ((art161OralComplaintAndImmediateHearing.expected f).oralComplaintPermitted = .established ↔
      f.isSimpleCivilCase = .established) ∧
    ((art161OralComplaintAndImmediateHearing.expected f).oralComplaintPermitted = .negated ↔
      f.isSimpleCivilCase = .negated) ∧
    ((art161OralComplaintAndImmediateHearing.expected f).immediateOrScheduledHearingPermitted = .established ↔
      f.bothPartiesAppearAtBasicCourt = .established ∧ f.requestDisputeResolution = .established) ∧
    ((art161OralComplaintAndImmediateHearing.expected f).immediateOrScheduledHearingPermitted = .negated ↔
      f.bothPartiesAppearAtBasicCourt = .negated ∨ f.requestDisputeResolution = .negated) := by
  simp [art161OralComplaintAndImmediateHearing, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 162 条：简便方式审理与当事人陈述权保障 -/

/-- 第 162 条：简便方式审理合规性输入。 -/
@[legal_model] structure Art162Facts where
  isBasicCourtSimpleCase : FactStatus
  partyStatementRightProtected : FactStatus
  deriving DecidableEq, Repr

/-- 第 162 条输出：简便方式可用性与合法合规性。 -/
@[legal_model] structure Art162Outcome where
  simplifiedWaysAvailable : FactStatus
  simplifiedProceedingsLawful : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art162SimplifiedWays : LegalModel (Art162Facts → Art162Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 162) "1"
      "基层人民法院和它派出的法庭审理简单的民事案件，可以用简便方式传唤当事人和证人、送达诉讼文书、审理案件，但应当保障当事人陈述意见的权利。")
    "基层法院及其派出法庭审理简单民事案件可采用简便方式传唤、送达和审理，但须以保障当事人陈述意见权为底线。"
    "剥夺当事人陈述意见权构成程序违法，不因适用简便方式而豁免。"
    (fun f => ⟨f.isBasicCourtSimpleCase, f.isBasicCourtSimpleCase.and f.partyStatementRightProtected⟩)
    (externalFacts := ["是否为基层法院或派出法庭审理的简单民事案件", "审理过程是否保障了当事人陈述意见的权利"])

theorem art162_full_tristate_spec (f : Art162Facts) :
    ((art162SimplifiedWays.expected f).simplifiedWaysAvailable = .established ↔
      f.isBasicCourtSimpleCase = .established) ∧
    ((art162SimplifiedWays.expected f).simplifiedWaysAvailable = .negated ↔
      f.isBasicCourtSimpleCase = .negated) ∧
    ((art162SimplifiedWays.expected f).simplifiedProceedingsLawful = .established ↔
      f.isBasicCourtSimpleCase = .established ∧ f.partyStatementRightProtected = .established) ∧
    ((art162SimplifiedWays.expected f).simplifiedProceedingsLawful = .negated ↔
      f.isBasicCourtSimpleCase = .negated ∨ f.partyStatementRightProtected = .negated) := by
  simp [art162SimplifiedWays, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 163 条：简单案件独任审理及程序豁免 -/

/-- 第 163 条：简单民事案件独任审理输入。 -/
@[legal_model] structure Art163Facts where
  isSimpleCivilCase : FactStatus
  triedBySingleJudge : FactStatus
  deriving DecidableEq, Repr

/-- 第 163 条输出：独任审理合规性与豁免第 139、141、144 条限制。 -/
@[legal_model] structure Art163Outcome where
  soleJudgeCompliant : FactStatus
  exemptFromArts139_141_144 : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art163SoleJudgeTrial : LegalModel (Art163Facts → Art163Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 163) "1"
      "简单的民事案件由审判员一人独任审理，并不受本法第一百三十九条、第一百四十一条、第一百四十四条规定的限制。")
    "简单民事案件由审判员一人独任审理，且不受第139条开庭三日前通知、第141条法庭调查顺序及第144条法庭辩论顺序限制。"
    "普通程序独任制规则另见第40条，本条仅刻画简易程序简单案件的独任及三项庭审程序豁免。"
    (fun f => ⟨f.isSimpleCivilCase.and f.triedBySingleJudge, f.isSimpleCivilCase⟩)
    (externalFacts := ["是否属于简单民事案件", "是否由审判员一人独任审理"])

theorem art163_full_tristate_spec (f : Art163Facts) :
    ((art163SoleJudgeTrial.expected f).soleJudgeCompliant = .established ↔
      f.isSimpleCivilCase = .established ∧ f.triedBySingleJudge = .established) ∧
    ((art163SoleJudgeTrial.expected f).soleJudgeCompliant = .negated ↔
      f.isSimpleCivilCase = .negated ∨ f.triedBySingleJudge = .negated) ∧
    ((art163SoleJudgeTrial.expected f).exemptFromArts139_141_144 = .established ↔
      f.isSimpleCivilCase = .established) ∧
    ((art163SoleJudgeTrial.expected f).exemptFromArts139_141_144 = .negated ↔
      f.isSimpleCivilCase = .negated) := by
  simp [art163SoleJudgeTrial, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 164 条：简易程序三个月公历审限与院长批准延长一个月 -/

/-- 第 164 条：简易程序公历审限输入。 -/
@[legal_model] structure Art164Facts where
  filingDate : Ymd
  closeDate : Ymd
  specialCircumstances : FactStatus
  presidentApprovedExtension : FactStatus
  deriving DecidableEq, Repr

/-- 第 164 条输出：三个月基本审限、一个月延长期资格与总体按期审结判定。 -/
@[legal_model] structure Art164Outcome where
  withinBaseThreeMonths : FactStatus
  extensionValid : FactStatus
  withinExtendedFourMonths : FactStatus
  timelyConcluded : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art164SummaryTrialLimit : LegalModel (Art164Facts → Art164Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 164) "1"
      "人民法院适用简易程序审理案件，应当在立案之日起三个月内审结。有特殊情况需要延长的，经本院院长批准，可以延长一个月。")
    "简易程序审限自立案之日起三个公历月；确有特殊情况且经本院院长批准的，可延长一个公历月（累计四个月）。"
    "采用精确公历月计算（`Ymd.addMonthsClamped?`），不以90天/120天近似；法定扣除审限情形依司法解释另核。"
    (fun f =>
      let base := withinCalendarMonths f.filingDate f.closeDate 3
      let ext := f.specialCircumstances.and f.presidentApprovedExtension
      let extended := withinCalendarMonths f.filingDate f.closeDate 4
      ⟨base, ext, extended, base.or (ext.and extended)⟩)
    (externalFacts := ["立案公历日期与审结公历日期", "是否存在需要延长的特殊情况", "是否经本院院长批准延长一个月"])

theorem art164_full_tristate_spec (f : Art164Facts) :
    ((art164SummaryTrialLimit.expected f).withinBaseThreeMonths = .established ↔
      f.filingDate.valid = true ∧ f.closeDate.valid = true ∧ f.closeDate.lt f.filingDate = false ∧
      ∃ c, f.filingDate.addMonthsClamped? 3 = some c ∧ f.closeDate.le c = true) ∧
    ((art164SummaryTrialLimit.expected f).withinBaseThreeMonths = .negated ↔
      f.filingDate.valid = true ∧ f.closeDate.valid = true ∧ f.closeDate.lt f.filingDate = false ∧
      ∃ c, f.filingDate.addMonthsClamped? 3 = some c ∧ f.closeDate.le c = false) ∧
    ((art164SummaryTrialLimit.expected f).extensionValid = .established ↔
      f.specialCircumstances = .established ∧ f.presidentApprovedExtension = .established) ∧
    ((art164SummaryTrialLimit.expected f).extensionValid = .negated ↔
      f.specialCircumstances = .negated ∨ f.presidentApprovedExtension = .negated) ∧
    ((art164SummaryTrialLimit.expected f).withinExtendedFourMonths = .established ↔
      f.filingDate.valid = true ∧ f.closeDate.valid = true ∧ f.closeDate.lt f.filingDate = false ∧
      ∃ c, f.filingDate.addMonthsClamped? 4 = some c ∧ f.closeDate.le c = true) ∧
    ((art164SummaryTrialLimit.expected f).withinExtendedFourMonths = .negated ↔
      f.filingDate.valid = true ∧ f.closeDate.valid = true ∧ f.closeDate.lt f.filingDate = false ∧
      ∃ c, f.filingDate.addMonthsClamped? 4 = some c ∧ f.closeDate.le c = false) ∧
    ((art164SummaryTrialLimit.expected f).timelyConcluded =
      (art164SummaryTrialLimit.expected f).withinBaseThreeMonths.or
        ((art164SummaryTrialLimit.expected f).extensionValid.and
          (art164SummaryTrialLimit.expected f).withinExtendedFourMonths)) := by
  simp [art164SummaryTrialLimit, LegalModel.literal, withinCalendarMonths_spec,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 166 条：不适用小额诉讼程序的六类案件 -/

/-- 第 166 条明列的六类不适用小额诉讼程序的案件情形。 -/
@[legal_model, legal_non_action] inductive Art166ExclusionGround where
  | personalOrPropertyTitle
  | foreignRelated
  | appraisalOrObjectionNeeded
  | partyWhereaboutsUnknown
  | counterclaimFiled
  | otherUnsuitable
  deriving DecidableEq, Repr

@[legal_model] def art166ExclusionGrounds : LegalModel (List Art166ExclusionGround) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 166) "1"
      "人民法院审理下列民事案件，不适用小额诉讼的程序：\n（一）人身关系、财产确权案件；\n（二）涉外案件；\n（三）需要评估、鉴定或者对诉前评估、鉴定结果有异议的案件；\n（四）一方当事人下落不明的案件；\n（五）当事人提出反诉的案件；\n（六）其他不宜适用小额诉讼的程序审理的案件。")
    "第166条列举六类禁止适用小额诉讼程序的案件，任一情形具备即排除小额诉讼。"
    "小额诉讼的正面适用门槛（第165条）已在主干其他模块覆盖，本条仅刻画负面排除清单。"
    [.personalOrPropertyTitle, .foreignRelated, .appraisalOrObjectionNeeded,
     .partyWhereaboutsUnknown, .counterclaimFiled, .otherUnsuitable]

@[legal_model] def art166ExclusionGroundTerms : LegalModel.EnumerationMapping art166ExclusionGrounds :=
  art166ExclusionGrounds.mapAtoms [
    ("人身关系、财产确权案件", .personalOrPropertyTitle),
    ("涉外案件", .foreignRelated),
    ("需要评估、鉴定或者对诉前评估、鉴定结果有异议的案件", .appraisalOrObjectionNeeded),
    ("一方当事人下落不明的案件", .partyWhereaboutsUnknown),
    ("当事人提出反诉的案件", .counterclaimFiled),
    ("其他不宜适用小额诉讼的程序审理的案件", .otherUnsuitable)
  ]

/-- 第 166 条：小额诉讼排除判定输入。 -/
@[legal_model] structure Art166Facts where
  groundPresent : Art166ExclusionGround → FactStatus

@[legal_model] def art166SmallClaimsExcluded : LegalModel (Art166Facts → FactStatus) :=
  art166ExclusionGrounds.withExpected
    (fun f => fsAny (art166ExclusionGrounds.expected.map f.groundPresent))
    "只要案件落入第166条六项排除情形之一，即不得适用小额诉讼程序。"
    "任一排除项未查明且其余项均否定时，保持未决不静默放行。"

theorem art166_full_tristate_spec (f : Art166Facts) :
    (art166SmallClaimsExcluded.expected f = .established ↔
      ∃ g : Art166ExclusionGround, f.groundPresent g = .established) ∧
    (art166SmallClaimsExcluded.expected f = .negated ↔
      ∀ g : Art166ExclusionGround, f.groundPresent g = .negated) := by
  simp only [art166SmallClaimsExcluded, LegalModel.withExpected, art166ExclusionGrounds,
    LegalModel.literal, fs_any_eq_established_iff, fs_any_eq_negated_iff, List.mem_map]
  constructor
  · constructor
    · rintro ⟨_, ⟨g, _, rfl⟩, h⟩
      exact ⟨g, h⟩
    · rintro ⟨g, h⟩
      exact ⟨f.groundPresent g, ⟨g, by cases g <;> decide, rfl⟩, h⟩
  · constructor
    · intro h g
      exact h (f.groundPresent g) ⟨g, by cases g <;> decide, rfl⟩
    · rintro h _ ⟨g, _, rfl⟩
      exact h g

/-! ## 第 167 条：小额诉讼一次开庭审结并当庭宣判 -/

/-- 第 167 条：小额诉讼一次开庭与当庭宣判输入。 -/
@[legal_model] structure Art167Facts where
  applyingSmallClaimsProcedure : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art167OneHearingPronouncement : LegalModel (Art167Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 167) "1"
      "人民法院适用小额诉讼的程序审理案件，可以一次开庭审结并且当庭宣判。")
    "适用小额诉讼程序审理案件时，人民法院可以一次开庭审结并且当庭宣判。"
    "属于法定授权性规则，不排除确有必要时的再次开庭或定期宣判。"
    (fun f => f.applyingSmallClaimsProcedure)
    (externalFacts := ["案件是否依法适用小额诉讼程序审理"])

theorem art167_full_tristate_spec (f : Art167Facts) :
    (art167OneHearingPronouncement.expected f = .established ↔
      f.applyingSmallClaimsProcedure = .established) ∧
    (art167OneHearingPronouncement.expected f = .negated ↔
      f.applyingSmallClaimsProcedure = .negated) := by
  simp [art167OneHearingPronouncement, LegalModel.literal]

/-! ## 第 168 条：小额诉讼两个月公历审限与院长批准延长一个月 -/

/-- 第 168 条：小额诉讼公历审限输入。 -/
@[legal_model] structure Art168Facts where
  filingDate : Ymd
  closeDate : Ymd
  specialCircumstances : FactStatus
  presidentApprovedExtension : FactStatus
  deriving DecidableEq, Repr

/-- 第 168 条输出：两个月基本审限、一个月延期资格与总体按期审结判定。 -/
@[legal_model] structure Art168Outcome where
  withinBaseTwoMonths : FactStatus
  extensionValid : FactStatus
  withinExtendedThreeMonths : FactStatus
  timelyConcluded : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art168SmallClaimsLimit : LegalModel (Art168Facts → Art168Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 168) "1"
      "人民法院适用小额诉讼的程序审理案件，应当在立案之日起两个月内审结。有特殊情况需要延长的，经本院院长批准，可以延长一个月。")
    "小额诉讼审限自立案之日起两个公历月；有特殊情况且经本院院长批准的，可延长一个公历月（累计三个月）。"
    "采用精确公历月计算（`Ymd.addMonthsClamped?`），不以60天/90天近似。"
    (fun f =>
      let base := withinCalendarMonths f.filingDate f.closeDate 2
      let ext := f.specialCircumstances.and f.presidentApprovedExtension
      let extended := withinCalendarMonths f.filingDate f.closeDate 3
      ⟨base, ext, extended, base.or (ext.and extended)⟩)
    (externalFacts := ["立案公历日期与审结公历日期", "是否存在特殊情况", "是否经本院院长批准延长一个月"])

theorem art168_full_tristate_spec (f : Art168Facts) :
    ((art168SmallClaimsLimit.expected f).withinBaseTwoMonths = .established ↔
      f.filingDate.valid = true ∧ f.closeDate.valid = true ∧ f.closeDate.lt f.filingDate = false ∧
      ∃ c, f.filingDate.addMonthsClamped? 2 = some c ∧ f.closeDate.le c = true) ∧
    ((art168SmallClaimsLimit.expected f).withinBaseTwoMonths = .negated ↔
      f.filingDate.valid = true ∧ f.closeDate.valid = true ∧ f.closeDate.lt f.filingDate = false ∧
      ∃ c, f.filingDate.addMonthsClamped? 2 = some c ∧ f.closeDate.le c = false) ∧
    ((art168SmallClaimsLimit.expected f).extensionValid = .established ↔
      f.specialCircumstances = .established ∧ f.presidentApprovedExtension = .established) ∧
    ((art168SmallClaimsLimit.expected f).extensionValid = .negated ↔
      f.specialCircumstances = .negated ∨ f.presidentApprovedExtension = .negated) ∧
    ((art168SmallClaimsLimit.expected f).withinExtendedThreeMonths = .established ↔
      f.filingDate.valid = true ∧ f.closeDate.valid = true ∧ f.closeDate.lt f.filingDate = false ∧
      ∃ c, f.filingDate.addMonthsClamped? 3 = some c ∧ f.closeDate.le c = true) ∧
    ((art168SmallClaimsLimit.expected f).withinExtendedThreeMonths = .negated ↔
      f.filingDate.valid = true ∧ f.closeDate.valid = true ∧ f.closeDate.lt f.filingDate = false ∧
      ∃ c, f.filingDate.addMonthsClamped? 3 = some c ∧ f.closeDate.le c = false) ∧
    ((art168SmallClaimsLimit.expected f).timelyConcluded =
      (art168SmallClaimsLimit.expected f).withinBaseTwoMonths.or
        ((art168SmallClaimsLimit.expected f).extensionValid.and
          (art168SmallClaimsLimit.expected f).withinExtendedThreeMonths)) := by
  simp [art168SmallClaimsLimit, LegalModel.literal, withinCalendarMonths_spec,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 169 条：小额诉讼程序依职权转换与当事人异议审查 -/

/-- 第 169 条：小额诉讼转换与异议审查输入。 -/
@[legal_model] structure Art169Facts where
  courtFindsUnsuitable : FactStatus
  partyFiledObjection : FactStatus
  objectionMeritorious : FactStatus
  deriving DecidableEq, Repr

/-- 第 169 条输出：依职权转换、须审查异议、异议成立转换、异议不成立裁定驳回。 -/
@[legal_model] structure Art169Outcome where
  courtMustConvert : FactStatus
  courtMustReviewObjection : FactStatus
  convertOnSustainedObjection : FactStatus
  dismissMeritlessObjection : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art169SmallClaimsConversionAndObjection :
    LegalModel (Art169Facts → Art169Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 169) "1-2"
      "人民法院在审理过程中，发现案件不宜适用小额诉讼的程序的，应当适用简易程序的其他规定审理或者裁定转为普通程序。\n当事人认为案件适用小额诉讼的程序审理违反法律规定的，可以向人民法院提出异议。人民法院对当事人提出的异议应当审查，异议成立的，应当适用简易程序的其他规定审理或者裁定转为普通程序；异议不成立的，裁定驳回。")
    "法院审理中发现不宜适用小额诉讼的须转为简易程序其他规定或裁定转普通程序；当事人提出异议的须审查，成立则转换、不成立则裁定驳回。"
    "转换后具体适用简易程序其他规定还是普通程序，依案件简繁与第170条另行裁量。"
    (fun f =>
      ⟨f.courtFindsUnsuitable,
       f.partyFiledObjection,
       f.partyFiledObjection.and f.objectionMeritorious,
       f.partyFiledObjection.and f.objectionMeritorious.not⟩)
    (externalFacts := ["法院审理中是否发现案件不宜适用小额诉讼程序", "当事人是否提出违法适用小额诉讼异议", "异议经审查是否成立"])

theorem art169_full_tristate_spec (f : Art169Facts) :
    ((art169SmallClaimsConversionAndObjection.expected f).courtMustConvert = .established ↔
      f.courtFindsUnsuitable = .established) ∧
    ((art169SmallClaimsConversionAndObjection.expected f).courtMustConvert = .negated ↔
      f.courtFindsUnsuitable = .negated) ∧
    ((art169SmallClaimsConversionAndObjection.expected f).courtMustReviewObjection = .established ↔
      f.partyFiledObjection = .established) ∧
    ((art169SmallClaimsConversionAndObjection.expected f).courtMustReviewObjection = .negated ↔
      f.partyFiledObjection = .negated) ∧
    ((art169SmallClaimsConversionAndObjection.expected f).convertOnSustainedObjection = .established ↔
      f.partyFiledObjection = .established ∧ f.objectionMeritorious = .established) ∧
    ((art169SmallClaimsConversionAndObjection.expected f).convertOnSustainedObjection = .negated ↔
      f.partyFiledObjection = .negated ∨ f.objectionMeritorious = .negated) ∧
    ((art169SmallClaimsConversionAndObjection.expected f).dismissMeritlessObjection = .established ↔
      f.partyFiledObjection = .established ∧ f.objectionMeritorious = .negated) ∧
    ((art169SmallClaimsConversionAndObjection.expected f).dismissMeritlessObjection = .negated ↔
      f.partyFiledObjection = .negated ∨ f.objectionMeritorious = .established) := by
  simp [art169SmallClaimsConversionAndObjection, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第 170 条：简易程序裁定转为普通程序 -/

/-- 第 170 条：简易程序转普通程序输入。 -/
@[legal_model] structure Art170Facts where
  inSummaryTrial : FactStatus
  discoveredUnsuitableForSummary : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art170ConvertToOrdinary : LegalModel (Art170Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 170) "1"
      "人民法院在审理过程中，发现案件不宜适用简易程序的，裁定转为普通程序。")
    "人民法院在简易程序审理中发现案件不宜适用简易程序的，应当裁定转为普通程序。"
    "转为普通程序须以裁定方式作出；审限起算衔接依司法解释另核。"
    (fun f => f.inSummaryTrial.and f.discoveredUnsuitableForSummary)
    (externalFacts := ["案件是否处于简易程序审理中", "法院是否发现案件不宜适用简易程序"])

theorem art170_full_tristate_spec (f : Art170Facts) :
    (art170ConvertToOrdinary.expected f = .established ↔
      f.inSummaryTrial = .established ∧ f.discoveredUnsuitableForSummary = .established) ∧
    (art170ConvertToOrdinary.expected f = .negated ↔
      f.inSummaryTrial = .negated ∨ f.discoveredUnsuitableForSummary = .negated) := by
  simp [art170ConvertToOrdinary, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 171 条：第一审判决 15 日与第一审裁定 10 日上诉期间 -/

/-- 第 171 条明列的两类第一审可上诉裁判类型。 -/
@[legal_model, legal_non_action] inductive Art171Instrument where
  | firstInstanceJudgment
  | firstInstanceRuling
  deriving DecidableEq, Repr

@[legal_model] def art171Instruments : LegalModel (List Art171Instrument) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 171) "1-2"
      "当事人不服地方人民法院第一审判决的，有权在判决书送达之日起十五日内向上一级人民法院提起上诉。\n当事人不服地方人民法院第一审裁定的，有权在裁定书送达之日起十日内向上一级人民法院提起上诉。")
    "第171条区分地方人民法院第一审判决（15日）与第一审裁定（10日）两类上诉客体。"
    "对在中华人民共和国领域内没有住所的当事人，上诉期适用第286条三十日特别规定。"
    [.firstInstanceJudgment, .firstInstanceRuling]

@[legal_model] def art171InstrumentTerms : LegalModel.EnumerationMapping art171Instruments :=
  art171Instruments.mapAtoms [
    ("第一审判决", .firstInstanceJudgment),
    ("第一审裁定", .firstInstanceRuling)
  ]

/-- 第 171 条：上诉期限与对象判定输入。 -/
@[legal_model] structure Art171Facts where
  instrument : Art171Instrument
  isLocalCourtFirstInstance : FactStatus
  appealableInstrument : FactStatus
  appealingToNextHigherCourt : FactStatus
  serviceDate : Ymd
  appealDate : Ymd
  deriving DecidableEq, Repr

/-- 第 171 条输出：法定上诉天数（15 日或 10 日）、是否按期及上诉权总体成立判定。 -/
@[legal_model] structure Art171Outcome where
  statutoryDays : Nat
  timelyAppeal : FactStatus
  validAppealRight : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art171AppealPeriod : LegalModel (Art171Facts → Art171Outcome) :=
  art171Instruments.withExpected
    (fun f =>
      let days := match f.instrument with
        | .firstInstanceJudgment => 15
        | .firstInstanceRuling => 10
      let timely := withinCalendarDays f.serviceDate f.appealDate days
      let valid := FactStatus.all [f.isLocalCourtFirstInstance, f.appealableInstrument,
        f.appealingToNextHigherCourt, timely]
      ⟨days, timely, valid⟩)
    "当事人不服地方人民法院一审判决的在送达之日起15日内、不服一审可上诉裁定的在送达之日起10日内有权向上一级法院提起上诉。"
    "采用精确公历加日（`Ymd.addDays?`）；涉外无住所当事人三十日上诉期见第286条，期间届满日遇法定休假日顺延依第85条另核。"

theorem art171_full_tristate_spec (f : Art171Facts) :
    (art171AppealPeriod.expected f).statutoryDays =
      (match f.instrument with | .firstInstanceJudgment => 15 | .firstInstanceRuling => 10) ∧
    ((art171AppealPeriod.expected f).timelyAppeal = .established ↔
      f.serviceDate.valid = true ∧ f.appealDate.valid = true ∧ f.appealDate.lt f.serviceDate = false ∧
      ∃ c, f.serviceDate.addDays? (art171AppealPeriod.expected f).statutoryDays = some c ∧
        f.appealDate.le c = true) ∧
    ((art171AppealPeriod.expected f).timelyAppeal = .negated ↔
      f.serviceDate.valid = true ∧ f.appealDate.valid = true ∧ f.appealDate.lt f.serviceDate = false ∧
      ∃ c, f.serviceDate.addDays? (art171AppealPeriod.expected f).statutoryDays = some c ∧
        f.appealDate.le c = false) ∧
    ((art171AppealPeriod.expected f).validAppealRight = .established ↔
      f.isLocalCourtFirstInstance = .established ∧ f.appealableInstrument = .established ∧
      f.appealingToNextHigherCourt = .established ∧
      (art171AppealPeriod.expected f).timelyAppeal = .established) ∧
    ((art171AppealPeriod.expected f).validAppealRight = .negated ↔
      f.isLocalCourtFirstInstance = .negated ∨ f.appealableInstrument = .negated ∨
      f.appealingToNextHigherCourt = .negated ∨
      (art171AppealPeriod.expected f).timelyAppeal = .negated) := by
  simp [art171AppealPeriod, LegalModel.withExpected, withinCalendarDays_spec,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff]

/-! ## 第 172 条：上诉状必备内容 -/

/-- 第 172 条：上诉状形式与必备内容输入。 -/
@[legal_model] structure Art172Facts where
  writtenAppealSubmitted : FactStatus
  statesPartyAndOrgIdentity : FactStatus
  statesOriginalCourtCaseNoAndCause : FactStatus
  statesAppealClaimsAndReasons : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art172AppealPetitionContents : LegalModel (Art172Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 172) "1"
      "上诉应当递交上诉状。上诉状的内容，应当包括当事人的姓名，法人的名称及其法定代表人的姓名或者其他组织的名称及其主要负责人的姓名；原审人民法院名称、案件的编号和案由；上诉的请求和理由。")
    "上诉应当递交书面上诉状，且须完整载明当事人与机构代表人信息、原审法院名称与案号案由、上诉请求与理由。"
    "仅检验上诉状书面形式及法定三类必备事项是否齐全。"
    (fun f =>
      FactStatus.all [f.writtenAppealSubmitted, f.statesPartyAndOrgIdentity,
        f.statesOriginalCourtCaseNoAndCause, f.statesAppealClaimsAndReasons])
    (externalFacts := ["是否递交书面上诉状", "是否载明当事人/法定代表人/主要负责人信息", "是否载明原审法院、案号与案由", "是否载明上诉请求和理由"])

theorem art172_full_tristate_spec (f : Art172Facts) :
    (art172AppealPetitionContents.expected f = .established ↔
      f.writtenAppealSubmitted = .established ∧ f.statesPartyAndOrgIdentity = .established ∧
      f.statesOriginalCourtCaseNoAndCause = .established ∧
      f.statesAppealClaimsAndReasons = .established) ∧
    (art172AppealPetitionContents.expected f = .negated ↔
      f.writtenAppealSubmitted = .negated ∨ f.statesPartyAndOrgIdentity = .negated ∨
      f.statesOriginalCourtCaseNoAndCause = .negated ∨
      f.statesAppealClaimsAndReasons = .negated) := by
  simp [art172AppealPetitionContents, LegalModel.literal,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff]

/-! ## 第 173 条：上诉状提出途径、副本份数与五日移交 -/

/-- 第 173 条：上诉状提出与二审法院五日移交输入。 -/
@[legal_model] structure Art173Facts where
  submittedViaOriginalCourt : FactStatus
  copiesSubmitted : Option Nat
  opposingPartyOrRepCount : Nat
  filedDirectlyWithSecondInstance : FactStatus
  directFilingDate : Ymd
  transferToOriginalDate : Ymd
  deriving DecidableEq, Repr

/-- 第 173 条输出：副本份数充足、原审提出合规及二审法院五日内移交合规。 -/
@[legal_model] structure Art173Outcome where
  copiesSufficient : FactStatus
  originalCourtSubmissionCompliant : FactStatus
  directAppealTransferTimely : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art173AppealSubmissionAndTransfer : LegalModel (Art173Facts → Art173Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 173) "1-2"
      "上诉状应当通过原审人民法院提出，并按照对方当事人或者代表人的人数提出副本。\n当事人直接向第二审人民法院上诉的，第二审人民法院应当在五日内将上诉状移交原审人民法院。")
    "上诉状应通过原审法院提出并按对方当事人或代表人人数提交不少于该人数的副本；直接向二审法院上诉的，二审法院须在五日内移交原审法院。"
    "副本份数未查明时保持未决；直接向二审法院上诉的五日移交义务采用精确公历加日。"
    (fun f =>
      let copiesOk := geNatStatus f.copiesSubmitted f.opposingPartyOrRepCount
      let origOk := f.submittedViaOriginalCourt.and copiesOk
      let transferTimely :=
        f.filedDirectlyWithSecondInstance.not.or
          (withinCalendarDays f.directFilingDate f.transferToOriginalDate 5)
      ⟨copiesOk, origOk, transferTimely⟩)
    (externalFacts := ["是否通过原审法院提出", "提交副本份数与对方当事人/代表人人数", "是否直接向二审法院上诉及收件与移交公历日期"])

theorem art173_full_tristate_spec (f : Art173Facts) :
    ((art173AppealSubmissionAndTransfer.expected f).copiesSufficient = .established ↔
      ∃ n, f.copiesSubmitted = some n ∧ f.opposingPartyOrRepCount ≤ n) ∧
    ((art173AppealSubmissionAndTransfer.expected f).copiesSufficient = .negated ↔
      ∃ n, f.copiesSubmitted = some n ∧ n < f.opposingPartyOrRepCount) ∧
    ((art173AppealSubmissionAndTransfer.expected f).originalCourtSubmissionCompliant = .established ↔
      f.submittedViaOriginalCourt = .established ∧
      ∃ n, f.copiesSubmitted = some n ∧ f.opposingPartyOrRepCount ≤ n) ∧
    ((art173AppealSubmissionAndTransfer.expected f).originalCourtSubmissionCompliant = .negated ↔
      f.submittedViaOriginalCourt = .negated ∨
      ∃ n, f.copiesSubmitted = some n ∧ n < f.opposingPartyOrRepCount) ∧
    ((art173AppealSubmissionAndTransfer.expected f).directAppealTransferTimely = .established ↔
      f.filedDirectlyWithSecondInstance = .negated ∨
        (f.directFilingDate.valid = true ∧ f.transferToOriginalDate.valid = true ∧
          f.transferToOriginalDate.lt f.directFilingDate = false ∧
          ∃ c, f.directFilingDate.addDays? 5 = some c ∧ f.transferToOriginalDate.le c = true)) ∧
    ((art173AppealSubmissionAndTransfer.expected f).directAppealTransferTimely = .negated ↔
      f.filedDirectlyWithSecondInstance = .established ∧
        (f.directFilingDate.valid = true ∧ f.transferToOriginalDate.valid = true ∧
          f.transferToOriginalDate.lt f.directFilingDate = false ∧
          ∃ c, f.directFilingDate.addDays? 5 = some c ∧ f.transferToOriginalDate.le c = false)) := by
  simp [art173AppealSubmissionAndTransfer, LegalModel.literal, geNatStatus_spec,
    withinCalendarDays_spec, FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第 174 条：原审法院送达上诉状、十五日答辩、五日送达答辩状与五日报送案卷 -/

/-- 第 174 条：二审前送达、答辩与报送案卷各节点输入。 -/
@[legal_model] structure Art174Facts where
  petitionReceivedDate : Ymd
  petitionServedDate : Ymd
  defenseFiled : FactStatus
  defenseFiledDate : Ymd
  defenseServedDate : Ymd
  allFilesAndEvidenceIncluded : FactStatus
  transmitReadyDate : Ymd
  transmittedDate : Ymd
  deriving DecidableEq, Repr

/-- 第 174 条输出：四段法定公历期限及不提交答辩状不影响审理保障。 -/
@[legal_model] structure Art174Outcome where
  petitionServedWithin5Days : FactStatus
  defenseTimelyWithin15Days : FactStatus
  defenseServedWithin5Days : FactStatus
  trialProceedsWithoutDefense : FactStatus
  fileTransmittedWithin5Days : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art174AppealExchangeAndTransmission : LegalModel (Art174Facts → Art174Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 174) "1-2"
      "原审人民法院收到上诉状，应当在五日内将上诉状副本送达对方当事人，对方当事人在收到之日起十五日内提出答辩状。人民法院应当在收到答辩状之日起五日内将副本送达上诉人。对方当事人不提出答辩状的，不影响人民法院审理。\n原审人民法院收到上诉状、答辩状，应当在五日内连同全部案卷和证据，报送第二审人民法院。")
    "原审法院收上诉状后5日内送达对方、对方15日内答辩、法院收答辩状5日内送达上诉人、5日内连同全部案卷证据报送二审；对方不答辩不影响审理。"
    "对涉外无住所被上诉人的三十日答辩期另见第286条；未提交答辩状时答辩期限与答辩状送达不阻断审理。"
    (fun f =>
      let servePet := withinCalendarDays f.petitionReceivedDate f.petitionServedDate 5
      let defTimely := f.defenseFiled.and (withinCalendarDays f.petitionServedDate f.defenseFiledDate 15)
      let serveDef := f.defenseFiled.not.or (withinCalendarDays f.defenseFiledDate f.defenseServedDate 5)
      let noDefOk := .established
      let transmit := f.allFilesAndEvidenceIncluded.and (withinCalendarDays f.transmitReadyDate f.transmittedDate 5)
      ⟨servePet, defTimely, serveDef, noDefOk, transmit⟩)
    (externalFacts := ["上诉状收件日与送达对方日", "对方是否提出答辩状及提交与转送日", "是否附具全部案卷和证据及报送二审日"])

theorem art174_full_tristate_spec (f : Art174Facts) :
    ((art174AppealExchangeAndTransmission.expected f).petitionServedWithin5Days = .established ↔
      f.petitionReceivedDate.valid = true ∧ f.petitionServedDate.valid = true ∧
      f.petitionServedDate.lt f.petitionReceivedDate = false ∧
      ∃ c, f.petitionReceivedDate.addDays? 5 = some c ∧ f.petitionServedDate.le c = true) ∧
    ((art174AppealExchangeAndTransmission.expected f).petitionServedWithin5Days = .negated ↔
      f.petitionReceivedDate.valid = true ∧ f.petitionServedDate.valid = true ∧
      f.petitionServedDate.lt f.petitionReceivedDate = false ∧
      ∃ c, f.petitionReceivedDate.addDays? 5 = some c ∧ f.petitionServedDate.le c = false) ∧
    ((art174AppealExchangeAndTransmission.expected f).defenseTimelyWithin15Days = .established ↔
      f.defenseFiled = .established ∧ f.petitionServedDate.valid = true ∧
      f.defenseFiledDate.valid = true ∧ f.defenseFiledDate.lt f.petitionServedDate = false ∧
      ∃ c, f.petitionServedDate.addDays? 15 = some c ∧ f.defenseFiledDate.le c = true) ∧
    ((art174AppealExchangeAndTransmission.expected f).defenseTimelyWithin15Days = .negated ↔
      f.defenseFiled = .negated ∨
        (f.petitionServedDate.valid = true ∧ f.defenseFiledDate.valid = true ∧
          f.defenseFiledDate.lt f.petitionServedDate = false ∧
          ∃ c, f.petitionServedDate.addDays? 15 = some c ∧ f.defenseFiledDate.le c = false)) ∧
    ((art174AppealExchangeAndTransmission.expected f).defenseServedWithin5Days = .established ↔
      f.defenseFiled = .negated ∨
        (f.defenseFiledDate.valid = true ∧ f.defenseServedDate.valid = true ∧
          f.defenseServedDate.lt f.defenseFiledDate = false ∧
          ∃ c, f.defenseFiledDate.addDays? 5 = some c ∧ f.defenseServedDate.le c = true)) ∧
    ((art174AppealExchangeAndTransmission.expected f).defenseServedWithin5Days = .negated ↔
      f.defenseFiled = .established ∧
        (f.defenseFiledDate.valid = true ∧ f.defenseServedDate.valid = true ∧
          f.defenseServedDate.lt f.defenseFiledDate = false ∧
          ∃ c, f.defenseFiledDate.addDays? 5 = some c ∧ f.defenseServedDate.le c = false)) ∧
    ((art174AppealExchangeAndTransmission.expected f).trialProceedsWithoutDefense = .established) ∧
    ((art174AppealExchangeAndTransmission.expected f).fileTransmittedWithin5Days = .established ↔
      f.allFilesAndEvidenceIncluded = .established ∧ f.transmitReadyDate.valid = true ∧
      f.transmittedDate.valid = true ∧ f.transmittedDate.lt f.transmitReadyDate = false ∧
      ∃ c, f.transmitReadyDate.addDays? 5 = some c ∧ f.transmittedDate.le c = true) ∧
    ((art174AppealExchangeAndTransmission.expected f).fileTransmittedWithin5Days = .negated ↔
      f.allFilesAndEvidenceIncluded = .negated ∨
        (f.transmitReadyDate.valid = true ∧ f.transmittedDate.valid = true ∧
          f.transmittedDate.lt f.transmitReadyDate = false ∧
          ∃ c, f.transmitReadyDate.addDays? 5 = some c ∧ f.transmittedDate.le c = false)) := by
  simp [art174AppealExchangeAndTransmission, LegalModel.literal, withinCalendarDays_spec,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第 175 条：第二审审理范围（上诉请求的有关事实和适用法律） -/

/-- 第 175 条：二审审查范围输入。 -/
@[legal_model] structure Art175Facts where
  reviewsFactsRelatedToAppealClaims : FactStatus
  reviewsApplicableLawForAppealClaims : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art175AppellateReviewScope : LegalModel (Art175Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 175) "1"
      "第二审人民法院应当对上诉请求的有关事实和适用法律进行审查。")
    "第二审人民法院须围绕上诉请求同时对有关事实和适用法律进行审查。"
    "涉及公益、程序重大违法等依职权超越上诉请求审查的例外另见民诉法司法解释第321条。"
    (fun f => f.reviewsFactsRelatedToAppealClaims.and f.reviewsApplicableLawForAppealClaims)
    (externalFacts := ["二审法院是否审查上诉请求的有关事实", "二审法院是否审查上诉请求的适用法律"])

theorem art175_full_tristate_spec (f : Art175Facts) :
    (art175AppellateReviewScope.expected f = .established ↔
      f.reviewsFactsRelatedToAppealClaims = .established ∧
      f.reviewsApplicableLawForAppealClaims = .established) ∧
    (art175AppellateReviewScope.expected f = .negated ↔
      f.reviewsFactsRelatedToAppealClaims = .negated ∨
      f.reviewsApplicableLawForAppealClaims = .negated) := by
  simp [art175AppellateReviewScope, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 176 条：第二审开庭原则、不开庭例外与审理地点 -/

/-- 第 176 条第 2 款明列的三个第二审审理地点。 -/
@[legal_model, legal_non_action] inductive Art176TrialVenue where
  | secondInstanceCourt
  | placeOfOccurrence
  | originalCourtLocation
  deriving DecidableEq, Repr

@[legal_model] def art176TrialVenues : LegalModel (List Art176TrialVenue) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 176) "2"
      "第二审人民法院审理上诉案件，可以在本院进行，也可以到案件发生地或者原审人民法院所在地进行。")
    "第176条第2款明列第二审审理案件的三处法定地点：本院、案件发生地、原审人民法院所在地。"
    "具体审理地点由二审法院结合查明事实与便民需要选择。"
    [.secondInstanceCourt, .placeOfOccurrence, .originalCourtLocation]

@[legal_model] def art176TrialVenueTerms : LegalModel.EnumerationMapping art176TrialVenues :=
  art176TrialVenues.mapAtoms [
    ("本院", .secondInstanceCourt),
    ("案件发生地", .placeOfOccurrence),
    ("原审人民法院所在地", .originalCourtLocation)
  ]

/-- 第 176 条：二审开庭与不开庭例外要件输入。 -/
@[legal_model] structure Art176Facts where
  venue : Art176TrialVenue
  reviewedFileInvestigatedAndQuestioned : FactStatus
  newFactsEvidenceOrReasonsRaised : FactStatus
  courtDeemsHearingUnnecessary : FactStatus
  deriving DecidableEq, Repr

/-- 第 176 条输出：地点合法性与允许不开庭审理判定。 -/
@[legal_model] structure Art176Outcome where
  venuePermitted : FactStatus
  nonHearingTrialPermitted : FactStatus
  hearingRequired : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art176HearingAndVenue : LegalModel (Art176Facts → Art176Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 176) "1"
      "第二审人民法院对上诉案件应当开庭审理。经过阅卷、调查和询问当事人，对没有提出新的事实、证据或者理由，人民法院认为不需要开庭审理的，可以不开庭审理。")
    "二审上诉案件以开庭审理为原则；须同时满足已阅卷调查询问、无新事实证据理由且法院认为无需开庭三项要件，方可不开庭审理。"
    "只要存在新事实、新证据或新理由，或未经阅卷调查询问，即不得适用不开庭审理例外。"
    (fun f =>
      let venueOk := FactStatus.ofBool (art176TrialVenues.expected.contains f.venue)
      let nonHearing := FactStatus.all [f.reviewedFileInvestigatedAndQuestioned,
        f.newFactsEvidenceOrReasonsRaised.not, f.courtDeemsHearingUnnecessary]
      ⟨venueOk, nonHearing, nonHearing.not⟩)
    (supporting := [art176TrialVenues.asRelatedSupport "第176条第2款审理地点范围。"])
    (externalFacts := ["审理地点选项", "合议庭是否已完成阅卷、调查和询问当事人", "当事人是否提出新的事实、证据或者理由", "法院是否认为不需要开庭审理"])

theorem art176_full_tristate_spec (f : Art176Facts) :
    ((art176HearingAndVenue.expected f).venuePermitted = .established) ∧
    ((art176HearingAndVenue.expected f).nonHearingTrialPermitted = .established ↔
      f.reviewedFileInvestigatedAndQuestioned = .established ∧
      f.newFactsEvidenceOrReasonsRaised = .negated ∧
      f.courtDeemsHearingUnnecessary = .established) ∧
    ((art176HearingAndVenue.expected f).nonHearingTrialPermitted = .negated ↔
      f.reviewedFileInvestigatedAndQuestioned = .negated ∨
      f.newFactsEvidenceOrReasonsRaised = .established ∨
      f.courtDeemsHearingUnnecessary = .negated) ∧
    ((art176HearingAndVenue.expected f).hearingRequired = .established ↔
      f.reviewedFileInvestigatedAndQuestioned = .negated ∨
      f.newFactsEvidenceOrReasonsRaised = .established ∨
      f.courtDeemsHearingUnnecessary = .negated) ∧
    ((art176HearingAndVenue.expected f).hearingRequired = .negated ↔
      f.reviewedFileInvestigatedAndQuestioned = .established ∧
      f.newFactsEvidenceOrReasonsRaised = .negated ∧
      f.courtDeemsHearingUnnecessary = .established) := by
  have hv : f.venue ∈ art176TrialVenues.expected := by
    cases f.venue <;> decide
  simp [art176HearingAndVenue, LegalModel.literal, hv, FactStatus.ofBool,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第 177 条：第二审四种处理方式及禁止二次发回重审 -/

/-- 第 177 条第 1 款明列的四种二审审查情形。 -/
@[legal_model, legal_non_action] inductive Art177AppellateCase where
  | factsClearAndLawCorrect
  | factsOrLawErroneous
  | basicFactsUnclear
  | seriousProceduralViolation
  deriving DecidableEq, Repr

@[legal_model] def art177AppellateCases : LegalModel (List Art177AppellateCase) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 177) "1"
      "第二审人民法院对上诉案件，经过审理，按照下列情形，分别处理：\n（一）原判决、裁定认定事实清楚，适用法律正确的，以判决、裁定方式驳回上诉，维持原判决、裁定；\n（二）原判决、裁定认定事实错误或者适用法律错误的，以判决、裁定方式依法改判、撤销或者变更；\n（三）原判决认定基本事实不清的，裁定撤销原判决，发回原审人民法院重审，或者查清事实后改判；\n（四）原判决遗漏当事人或者违法缺席判决等严重违反法定程序的，裁定撤销原判决，发回原审人民法院重审。")
    "第177条第1款将二审案件区分为事实清楚法律正确、认定事实或适用法律错误、基本事实不清、严重违反法定程序四类情形。"
    "发回重审还受第177条第2款不得再次发回重审的刚性限制。"
    [.factsClearAndLawCorrect, .factsOrLawErroneous, .basicFactsUnclear, .seriousProceduralViolation]

@[legal_model] def art177AppellateCaseTerms : LegalModel.EnumerationMapping art177AppellateCases :=
  art177AppellateCases.mapAtoms [
    ("原判决、裁定认定事实清楚，适用法律正确的", .factsClearAndLawCorrect),
    ("原判决、裁定认定事实错误或者适用法律错误的", .factsOrLawErroneous),
    ("原判决认定基本事实不清的", .basicFactsUnclear),
    ("原判决遗漏当事人或者违法缺席判决等严重违反法定程序的", .seriousProceduralViolation)
  ]

/-- 第 177 条：二审裁判方式与禁止二次发回重审输入。 -/
@[legal_model] structure Art177Facts where
  factsClear : FactStatus
  lawCorrect : FactStatus
  basicFactsUnclear : FactStatus
  seriousProceduralViolation : FactStatus
  isAppealAfterPriorRemand : FactStatus
  deriving DecidableEq, Repr

/-- 第 177 条输出：维持、改判/撤销/变更、允许发回重审及禁止二次发回红线。 -/
@[legal_model] structure Art177Outcome where
  affirmOriginal : FactStatus
  amendRevokeOrModify : FactStatus
  remandPermitted : FactStatus
  secondRemandProhibited : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art177AppellateDispositions : LegalModel (Art177Facts → Art177Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 177) "2"
      "原审人民法院对发回重审的案件作出判决后，当事人提起上诉的，第二审人民法院不得再次发回重审。")
    "结合第177条第1款与第2款：事实清楚且适用法律正确时维持原判；事实或法律错误时改判/撤销/变更；基本事实不清或严重违法定程序时可发回重审，但对发回重审后再上诉的案件绝对禁止再次发回重审。"
    "第177条第2款以刚性禁令终结循环发回重审；存在严重程序违法且属二次上诉时亦不得再次发回，须由二审法院自行审理裁判。"
    (fun f =>
      let affirm := FactStatus.all [f.factsClear, f.lawCorrect,
        f.basicFactsUnclear.not, f.seriousProceduralViolation.not]
      let amend := (f.factsClear.not.or f.lawCorrect.not).or f.basicFactsUnclear
      let remand := (f.basicFactsUnclear.or f.seriousProceduralViolation).and
        f.isAppealAfterPriorRemand.not
      ⟨affirm, amend, remand, f.isAppealAfterPriorRemand⟩)
    (supporting := [art177AppellateCases.asRelatedSupport "第177条第1款四种二审处理情形。"])
    (externalFacts := ["原裁判认定事实是否清楚", "原裁判适用法律是否正确", "是否基本事实不清", "是否遗漏当事人或违法缺席等严重违法定程序", "本案是否属于发回重审后重作判决再次上诉"])

theorem art177_full_tristate_spec (f : Art177Facts) :
    ((art177AppellateDispositions.expected f).affirmOriginal = .established ↔
      f.factsClear = .established ∧ f.lawCorrect = .established ∧
      f.basicFactsUnclear = .negated ∧ f.seriousProceduralViolation = .negated) ∧
    ((art177AppellateDispositions.expected f).affirmOriginal = .negated ↔
      f.factsClear = .negated ∨ f.lawCorrect = .negated ∨
      f.basicFactsUnclear = .established ∨ f.seriousProceduralViolation = .established) ∧
    ((art177AppellateDispositions.expected f).amendRevokeOrModify = .established ↔
      (f.factsClear = .negated ∨ f.lawCorrect = .negated) ∨ f.basicFactsUnclear = .established) ∧
    ((art177AppellateDispositions.expected f).amendRevokeOrModify = .negated ↔
      (f.factsClear = .established ∧ f.lawCorrect = .established) ∧ f.basicFactsUnclear = .negated) ∧
    ((art177AppellateDispositions.expected f).remandPermitted = .established ↔
      (f.basicFactsUnclear = .established ∨ f.seriousProceduralViolation = .established) ∧
      f.isAppealAfterPriorRemand = .negated) ∧
    ((art177AppellateDispositions.expected f).remandPermitted = .negated ↔
      (f.basicFactsUnclear = .negated ∧ f.seriousProceduralViolation = .negated) ∨
      f.isAppealAfterPriorRemand = .established) ∧
    ((art177AppellateDispositions.expected f).secondRemandProhibited = .established ↔
      f.isAppealAfterPriorRemand = .established) ∧
    ((art177AppellateDispositions.expected f).secondRemandProhibited = .negated ↔
      f.isAppealAfterPriorRemand = .negated) := by
  simp [art177AppellateDispositions, LegalModel.literal,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

theorem art177_second_remand_strictly_barred (f : Art177Facts)
    (hprior : f.isAppealAfterPriorRemand = .established) :
    (art177AppellateDispositions.expected f).remandPermitted = .negated ∧
    (art177AppellateDispositions.expected f).secondRemandProhibited = .established := by
  simp [art177AppellateDispositions, LegalModel.literal, hprior, FactStatus.not, fs_and_negated]

/-! ## 第 179 条：第二审调解书制作与送达即撤销原判 -/

/-- 第 179 条：二回调解及原判撤销输入。 -/
@[legal_model] structure Art179Facts where
  agreementReached : FactStatus
  mediationStatementPrepared : FactStatus
  signedByJudgeAndClerk : FactStatus
  affixedCourtSeal : FactStatus
  mediationStatementServed : FactStatus
  deriving DecidableEq, Repr

/-- 第 179 条输出：调解书形式合规与原审法院判决视为撤销。 -/
@[legal_model] structure Art179Outcome where
  mediationStatementCompliant : FactStatus
  originalJudgmentDeemedRevoked : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art179AppellateMediation : LegalModel (Art179Facts → Art179Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 179) "1"
      "第二审人民法院审理上诉案件，可以进行调解。调解达成协议，应当制作调解书，由审判人员、书记员署名，加盖人民法院印章。调解书送达后，原审人民法院的判决即视为撤销。")
    "二回调解达成协议的应当制作署名盖章的调解书；调解书依法制作并送达后，原审人民法院判决即视为撤销。"
    "调解书未送达或一方签收前反悔的，原判决不视为撤销。"
    (fun f =>
      let compliant := FactStatus.all [f.agreementReached, f.mediationStatementPrepared,
        f.signedByJudgeAndClerk, f.affixedCourtSeal]
      ⟨compliant, compliant.and f.mediationStatementServed⟩)
    (externalFacts := ["二审中是否达成调解协议", "是否制作调解书并由审判人员、书记员署名及加盖院印", "调解书是否已依法送达"])

theorem art179_full_tristate_spec (f : Art179Facts) :
    ((art179AppellateMediation.expected f).mediationStatementCompliant = .established ↔
      f.agreementReached = .established ∧ f.mediationStatementPrepared = .established ∧
      f.signedByJudgeAndClerk = .established ∧ f.affixedCourtSeal = .established) ∧
    ((art179AppellateMediation.expected f).mediationStatementCompliant = .negated ↔
      f.agreementReached = .negated ∨ f.mediationStatementPrepared = .negated ∨
      f.signedByJudgeAndClerk = .negated ∨ f.affixedCourtSeal = .negated) ∧
    ((art179AppellateMediation.expected f).originalJudgmentDeemedRevoked = .established ↔
      (f.agreementReached = .established ∧ f.mediationStatementPrepared = .established ∧
        f.signedByJudgeAndClerk = .established ∧ f.affixedCourtSeal = .established) ∧
      f.mediationStatementServed = .established) ∧
    ((art179AppellateMediation.expected f).originalJudgmentDeemedRevoked = .negated ↔
      (f.agreementReached = .negated ∨ f.mediationStatementPrepared = .negated ∨
        f.signedByJudgeAndClerk = .negated ∨ f.affixedCourtSeal = .negated) ∨
      f.mediationStatementServed = .negated) := by
  simp [art179AppellateMediation, LegalModel.literal,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 181 条：第二审准用第一审普通程序 -/

/-- 第 181 条：二审程序准用规则输入。 -/
@[legal_model] structure Art181Facts where
  isSecondInstanceAppeal : FactStatus
  chapter14HasSpecificRule : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art181FallbackToFirstInstanceOrdinary : LegalModel (Art181Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 181) "1"
      "第二审人民法院审理上诉案件，除依照本章规定外，适用第一审普通程序。")
    "第二审程序审理上诉案件时，第十四章无特别规定的事项准用第一审普通程序规定。"
    "第十四章已有特别规定时优先适用本章特别规定。"
    (fun f => f.isSecondInstanceAppeal.and f.chapter14HasSpecificRule.not)
    (externalFacts := ["是否为第二审上诉案件审理", "第十四章对该程序事项是否已有特别规定"])

theorem art181_full_tristate_spec (f : Art181Facts) :
    (art181FallbackToFirstInstanceOrdinary.expected f = .established ↔
      f.isSecondInstanceAppeal = .established ∧ f.chapter14HasSpecificRule = .negated) ∧
    (art181FallbackToFirstInstanceOrdinary.expected f = .negated ↔
      f.isSecondInstanceAppeal = .negated ∨ f.chapter14HasSpecificRule = .established) := by
  simp [art181FallbackToFirstInstanceOrdinary, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第 182 条：第二审裁判的终审效力 -/

/-- 第 182 条：二审终审效力输入。 -/
@[legal_model] structure Art182Facts where
  renderedBySecondInstanceCourt : FactStatus
  isJudgmentOrRuling : FactStatus
  deriving DecidableEq, Repr

/-- 第 182 条输出：是否终审裁判及是否排除普通再上诉。 -/
@[legal_model] structure Art182Outcome where
  isFinalDecision : FactStatus
  ordinaryAppealBarred : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art182SecondInstanceFinality : LegalModel (Art182Facts → Art182Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 182) "1"
      "第二审人民法院的判决、裁定，是终审的判决、裁定。")
    "第二审人民法院作出的判决和裁定一经作出即为终审裁判，不得再行普通上诉。"
    "终审裁判仍可通过第十六章审判监督程序寻求救济，本条仅刻画两审终审效力。"
    (fun f =>
      let fin := f.renderedBySecondInstanceCourt.and f.isJudgmentOrRuling
      ⟨fin, fin⟩)
    (externalFacts := ["是否由第二审人民法院作出", "文书是否属于判决或裁定"])

theorem art182_full_tristate_spec (f : Art182Facts) :
    ((art182SecondInstanceFinality.expected f).isFinalDecision = .established ↔
      f.renderedBySecondInstanceCourt = .established ∧ f.isJudgmentOrRuling = .established) ∧
    ((art182SecondInstanceFinality.expected f).isFinalDecision = .negated ↔
      f.renderedBySecondInstanceCourt = .negated ∨ f.isJudgmentOrRuling = .negated) ∧
    ((art182SecondInstanceFinality.expected f).ordinaryAppealBarred =
      (art182SecondInstanceFinality.expected f).isFinalDecision) := by
  simp [art182SecondInstanceFinality, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 183 条：第二审审限（判决三个月可经院长批准延长，裁定三十日无延长条款） -/

/-- 第 183 条：二审审限输入。 -/
@[legal_model] structure Art183Facts where
  isJudgmentAppeal : FactStatus
  secondInstanceFilingDate : Ymd
  closeDate : Ymd
  specialCircumstances : FactStatus
  presidentApprovedExtension : FactStatus
  deriving DecidableEq, Repr

/-- 第 183 条输出：判决上诉三个月基本审限与院长批准延期、裁定上诉三十日刚性审限。 -/
@[legal_model] structure Art183Outcome where
  judgmentAppealWithinThreeMonths : FactStatus
  judgmentExtensionApproved : FactStatus
  rulingAppealWithinThirtyDays : FactStatus
  timelyConcluded : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art183SecondInstanceTrialLimit : LegalModel (Art183Facts → Art183Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 183) "1-2"
      "人民法院审理对判决的上诉案件，应当在第二审立案之日起三个月内审结。有特殊情况需要延长的，由本院院长批准。\n人民法院审理对裁定的上诉案件，应当在第二审立案之日起三十日内作出终审裁定。")
    "对判决的上诉审限为二审立案起三个公历月且有特殊情况可经院长批准延长；对裁定的上诉须在二审立案起三十日内作出终审裁定，法条正文未设延期条款。"
    "涉外民事案件依据第287条不受本条审限限制；第1款批准延长的具体上限天数法条正文未作明文数字封顶。"
    (fun f =>
      let jBase := withinCalendarMonths f.secondInstanceFilingDate f.closeDate 3
      let jExt := f.specialCircumstances.and f.presidentApprovedExtension
      let rBase := withinCalendarDays f.secondInstanceFilingDate f.closeDate 30
      let timely :=
        (f.isJudgmentAppeal.and (jBase.or jExt)).or (f.isJudgmentAppeal.not.and rBase)
      ⟨jBase, jExt, rBase, timely⟩)
    (externalFacts := ["上诉客体为判决（established）还是裁定（negated）", "第二审立案公历日期与审结公历日期", "是否存在特殊情况及是否经本院院长批准延长"])

theorem art183_full_tristate_spec (f : Art183Facts) :
    ((art183SecondInstanceTrialLimit.expected f).judgmentAppealWithinThreeMonths = .established ↔
      f.secondInstanceFilingDate.valid = true ∧ f.closeDate.valid = true ∧
      f.closeDate.lt f.secondInstanceFilingDate = false ∧
      ∃ c, f.secondInstanceFilingDate.addMonthsClamped? 3 = some c ∧ f.closeDate.le c = true) ∧
    ((art183SecondInstanceTrialLimit.expected f).judgmentAppealWithinThreeMonths = .negated ↔
      f.secondInstanceFilingDate.valid = true ∧ f.closeDate.valid = true ∧
      f.closeDate.lt f.secondInstanceFilingDate = false ∧
      ∃ c, f.secondInstanceFilingDate.addMonthsClamped? 3 = some c ∧ f.closeDate.le c = false) ∧
    ((art183SecondInstanceTrialLimit.expected f).judgmentExtensionApproved = .established ↔
      f.specialCircumstances = .established ∧ f.presidentApprovedExtension = .established) ∧
    ((art183SecondInstanceTrialLimit.expected f).judgmentExtensionApproved = .negated ↔
      f.specialCircumstances = .negated ∨ f.presidentApprovedExtension = .negated) ∧
    ((art183SecondInstanceTrialLimit.expected f).rulingAppealWithinThirtyDays = .established ↔
      f.secondInstanceFilingDate.valid = true ∧ f.closeDate.valid = true ∧
      f.closeDate.lt f.secondInstanceFilingDate = false ∧
      ∃ c, f.secondInstanceFilingDate.addDays? 30 = some c ∧ f.closeDate.le c = true) ∧
    ((art183SecondInstanceTrialLimit.expected f).rulingAppealWithinThirtyDays = .negated ↔
      f.secondInstanceFilingDate.valid = true ∧ f.closeDate.valid = true ∧
      f.closeDate.lt f.secondInstanceFilingDate = false ∧
      ∃ c, f.secondInstanceFilingDate.addDays? 30 = some c ∧ f.closeDate.le c = false) ∧
    ((art183SecondInstanceTrialLimit.expected f).timelyConcluded =
      (f.isJudgmentAppeal.and
        ((art183SecondInstanceTrialLimit.expected f).judgmentAppealWithinThreeMonths.or
          (art183SecondInstanceTrialLimit.expected f).judgmentExtensionApproved)).or
      (f.isJudgmentAppeal.not.and
        (art183SecondInstanceTrialLimit.expected f).rulingAppealWithinThirtyDays)) := by
  simp [art183SecondInstanceTrialLimit, LegalModel.literal, withinCalendarMonths_spec,
    withinCalendarDays_spec, FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-- 第 164 条与第 168 条公历月末截断及延期临界验证（2024-01-31 立案，闰年 2 月截断）。 -/
theorem art164_art168_leap_year_month_clamping :
    (art168SmallClaimsLimit.expected
      ⟨⟨2024, 1, 31⟩, ⟨2024, 3, 31⟩, .negated, .negated⟩).timelyConcluded = .established ∧
    (art168SmallClaimsLimit.expected
      ⟨⟨2024, 1, 31⟩, ⟨2024, 4, 1⟩, .negated, .negated⟩).timelyConcluded = .negated ∧
    (art168SmallClaimsLimit.expected
      ⟨⟨2024, 1, 31⟩, ⟨2024, 4, 30⟩, .established, .established⟩).timelyConcluded = .established ∧
    (art164SummaryTrialLimit.expected
      ⟨⟨2024, 1, 31⟩, ⟨2024, 4, 30⟩, .negated, .negated⟩).timelyConcluded = .established ∧
    (art164SummaryTrialLimit.expected
      ⟨⟨2024, 1, 31⟩, ⟨2024, 5, 1⟩, .negated, .negated⟩).timelyConcluded = .negated ∧
    (art164SummaryTrialLimit.expected
      ⟨⟨2024, 1, 31⟩, ⟨2024, 5, 31⟩, .established, .established⟩).timelyConcluded = .established := by
  decide

/-! ## 匿名临界回归样例 -/

example : (art157RulingRules.expected
    ⟨.dismissAction, .negated, .established, .established, .established, .negated⟩).appealableUnderArt157 = .established := by decide
example : (art157RulingRules.expected
    ⟨.preservationAndAdvanceExecution, .negated, .established, .established, .established, .negated⟩).appealableUnderArt157 = .negated := by decide
example : (art171AppealPeriod.expected
    ⟨.firstInstanceJudgment, .established, .established, .established, ⟨2024, 3, 1⟩, ⟨2024, 3, 16⟩⟩).validAppealRight = .established := by decide
example : (art171AppealPeriod.expected
    ⟨.firstInstanceRuling, .established, .established, .established, ⟨2024, 3, 1⟩, ⟨2024, 3, 12⟩⟩).validAppealRight = .negated := by decide
example : (art183SecondInstanceTrialLimit.expected
    ⟨.negated, ⟨2024, 3, 1⟩, ⟨2024, 4, 1⟩, .established, .established⟩).timelyConcluded = .negated := by decide

end CnLaw.Semantics.Procedural.CivilProcedurePart2.SummarySmallClaimsAndAppeal
