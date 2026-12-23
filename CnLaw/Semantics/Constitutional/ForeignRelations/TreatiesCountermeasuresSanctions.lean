import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国对外关系法》第四章核心制度：条约边界、反制措施与安理会制裁执行

本模块建模《中华人民共和国对外关系法》（`cn_02_051`，2023年6月28日第十四届全国人民代表大会常务委员会
第三次会议通过，自2023年7月1日起施行）第30、31、33、35、45条的可判定规则与边界：

1. **施行日期边界（第45条）**：以 `20230701` 为施行日界线，区分施行前与施行后。
2. **条约缔结与实施红线（第30、31条）**：区分缔结/参加阶段的合宪性底线（不得同宪法相抵触）与实施/适用阶段
   的利益红线（不得损害国家主权、安全和社会公共利益）；合法缔结不自动豁免实施阶段的红线限制。
3. **反制和限制措施及终局决定（第33条）**：按“反隐藏冲突铁律”并列建模第一款“违反国际法和国际关系基本准则”的
   严格合取读法与广义析取读法，证出二者在仅满足单一前提时的实质分歧；同时界定国务院及其部门的实施主体范围与
   第三款“最终决定”的依附前提。
4. **联合国安理会第七章制裁决议国内执行（第35条）**：刻画安理会决议、宪章第七章依据、具有约束力三项合取前提，
   外交部通知公告与有关部门/省级人民政府依职权执行的分工边界，以及中国境内组织和个人的属地遵守义务边界。

## 建模口径与边界
- 所有事实与法律定性均采用 `CnLaw.Organization.FactStatus` 三值逻辑，未核定事实保持 `.undetermined`，
  合取中已知否定优先，其余前提成立时保留未知。
- 本模块仅判断《对外关系法》上述条文自身的适用要件与边界，不替代《反外国制裁法》《缔结条约程序法》等单行法的
  具体程序与实体要件审查。
-/

namespace CnLaw.Semantics.Constitutional.ForeignRelations

open CnLaw.Organization

/-! ## 第45条：施行日期边界 -/

/-- 第45条规定的本法施行日期（YYYYMMDD 整数表示：2023年7月1日）。 -/
@[legal_model] def effectiveDay : Nat := 20230701

/-- 判断给定日期（YYYYMMDD 整数）是否落入本法施行区间（含施行日当天）。 -/
@[legal_model] def isInForceOn (queryDay : Nat) : Bool :=
  decide (effectiveDay ≤ queryDay)

@[legal_source] def art45p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_02_051", "2023-06-28", 45, "1"⟩
  quotation := "本法自2023年7月1日起施行。"

@[legal_model] def effectiveDateModelBinding : CnLaw.LegalModel (Nat → Bool) :=
  ⟨{ source := art45p1
     methods := [.literal]
     conclusion := "本法自2023年7月1日起施行，施行日当天即发生效力，施行日前一日尚未施行。"
     scopeNote := "仅表达本法施行时间起点，不判断具体涉外行为是否适用溯及力规则。"
     assumptions := ["日期采用 YYYYMMDD 整数口径（2023年7月1日记为 20230701）。"] },
   isInForceOn⟩

theorem in_force_iff (queryDay : Nat) :
    isInForceOn queryDay = true ↔ 20230701 ≤ queryDay :=
  decide_eq_true_iff

theorem not_in_force_before_effective_day (queryDay : Nat) (h : queryDay < 20230701) :
    isInForceOn queryDay = false :=
  decide_eq_false (by unfold effectiveDay; omega)

/-! ## 第30条、第31条：条约和协定的缔结、参加与实施适用底线 -/

@[legal_source] def art30p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_02_051", "2023-06-28", 30, "1"⟩
  quotation := "国家依照宪法和法律缔结或者参加条约和协定，善意履行有关条约和协定规定的义务。"

@[legal_source] def art30p2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_02_051", "2023-06-28", 30, "2"⟩
  quotation := "国家缔结或者参加的条约和协定不得同宪法相抵触。"

/-- 第30条缔结或参加条约和协定的合法与合宪边界：须依照宪法和法律且不同宪法相抵触。 -/
@[legal_model] def treatyConclusionPermitted
    (accordingToConstitutionAndLaw conflictsWithConstitution : FactStatus) : FactStatus :=
  FactStatus.all [accordingToConstitutionAndLaw, conflictsWithConstitution.not]

@[legal_model] def treatyConclusionModelBinding :
    CnLaw.LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30p2
     methods := [.literal, .systematic]
     conclusion := "缔结或者参加条约和协定须同时满足依照宪法和法律且不得同宪法相抵触。"
     scopeNote := "仅审查第30条的一般合法与合宪红线；具体缔约权限与批准程序须另核宪法及《缔结条约程序法》。"
     supporting := [⟨art30p1, .relatedProvision, "第30条第1款规定依照宪法和法律缔结或者参加条约和协定。"⟩]
     externalFacts := ["是否依照宪法和法律履行程序、以及条约和协定内容是否同宪法相抵触，须经有权机关核定。"] },
   treatyConclusionPermitted⟩

/-- 第31条第2款明列在条约和协定实施和适用中不得损害的三项国家与社会利益。 -/
@[legal_model, legal_non_action] inductive TreatyProtectedInterest where
  | stateSovereignty
  | nationalSecurity
  | publicInterest
  deriving DecidableEq, Repr

@[legal_source] def art31p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_02_051", "2023-06-28", 31, "1"⟩
  quotation := "国家采取适当措施实施和适用条约和协定。"

@[legal_source] def art31p2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_02_051", "2023-06-28", 31, "2"⟩
  quotation := "条约和协定的实施和适用不得损害国家主权、安全和社会公共利益。"

/-- 第31条第2款明列的三项保护利益列表。 -/
@[legal_model] def treatyProtectedInterests : CnLaw.LegalModel (List TreatyProtectedInterest) :=
  ⟨{ source := art31p2
     methods := [.literal]
     conclusion := "第31条第2款明列国家主权、安全、社会公共利益三项不可损害红线。"
     scopeNote := "仅限本款原文列举的三项保护利益，不扩张解释其他政策考量。" },
   [.stateSovereignty, .nationalSecurity, .publicInterest]⟩

@[legal_model] def treatyProtectedInterestMapping :
    CnLaw.LegalModel.EnumerationMapping treatyProtectedInterests :=
  { entries :=
      [("国家主权", [.stateSovereignty]),
       ("安全", [.nationalSecurity]),
       ("社会公共利益", [.publicInterest])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第31条第2款条约和协定实施与适用的红线审查：任一项法定利益受损即禁止如此实施或适用。 -/
@[legal_model] def treatyImplementationPermitted
    (harm : TreatyProtectedInterest → FactStatus) : FactStatus :=
  FactStatus.all
    [(harm .stateSovereignty).not,
     (harm .nationalSecurity).not,
     (harm .publicInterest).not]

@[legal_model] def treatyImplementationModelBinding :
    CnLaw.LegalModel ((TreatyProtectedInterest → FactStatus) → FactStatus) :=
  ⟨{ source := art31p2
     methods := [.literal]
     conclusion := "条约和协定的实施与适用须同时不损害国家主权、安全和社会公共利益；任一项受损即不得如此实施或适用。"
     scopeNote := "仅审查第31条第2款的三项禁止性红线，不判断具体转化立法或司法直接适用方式。"
     supporting := [⟨art31p1, .relatedProvision, "第31条第1款规定国家采取适当措施实施和适用条约和协定。"⟩]
     externalFacts := ["拟议实施或适用方式是否损害国家主权、安全或社会公共利益须分别核定。"] },
   treatyImplementationPermitted⟩

theorem treaty_conclusion_permitted_iff (lawful conflicts : FactStatus) :
    treatyConclusionPermitted lawful conflicts = .established ↔
      lawful = .established ∧ conflicts = .negated := by
  cases lawful <;> cases conflicts <;> decide

theorem treaty_constitutional_conflict_bars_conclusion (lawful : FactStatus) :
    treatyConclusionPermitted lawful .established = .negated := by
  cases lawful <;> decide

theorem treaty_implementation_permitted_iff (harm : TreatyProtectedInterest → FactStatus) :
    treatyImplementationPermitted harm = .established ↔
      harm .stateSovereignty = .negated ∧
      harm .nationalSecurity = .negated ∧
      harm .publicInterest = .negated := by
  simp only [treatyImplementationPermitted, FactStatus.all_eq_established_iff,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  cases harm .stateSovereignty <;> cases harm .nationalSecurity <;> cases harm .publicInterest <;> decide

/-- 即使条约已依第30条合法、合宪缔结，若某项实施或适用方式损害国家主权、安全或社会公共利益之一，
第31条第2款仍禁止该实施或适用方式。 -/
theorem treaty_valid_conclusion_still_barred_by_implementation_harm
    (harm : TreatyProtectedInterest → FactStatus) (i : TreatyProtectedInterest)
    (hi : harm i = .established) :
    treatyConclusionPermitted .established .negated = .established ∧
      treatyImplementationPermitted harm = .negated := by
  constructor
  · decide
  · cases i <;>
      simp only [treatyImplementationPermitted, FactStatus.all, hi, FactStatus.not] <;>
      cases harm .stateSovereignty <;> cases harm .nationalSecurity <;> cases harm .publicInterest <;> decide

/-! ## 第33条：反制和限制措施及其最终决定效力 -/

@[legal_source] def art33p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_02_051", "2023-06-28", 33, "1"⟩
  quotation := "对于违反国际法和国际关系基本准则，危害中华人民共和国主权、安全、发展利益的行为，中华人民共和国有权采取相应反制和限制措施。"

@[legal_source] def art33p2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_02_051", "2023-06-28", 33, "2"⟩
  quotation := "国务院及其部门制定必要的行政法规、部门规章，建立相应工作制度和机制，加强部门协同配合，确定和实施有关反制和限制措施。"

@[legal_source] def art33p3 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_02_051", "2023-06-28", 33, "3"⟩
  quotation := "依据本条第一款、第二款作出的决定为最终决定。"

/-- 第33条第1款明列受危害的三类国家核心利益。 -/
@[legal_model, legal_non_action] inductive CoreNationalInterest where
  | sovereignty
  | security
  | developmentInterest
  deriving DecidableEq, Repr

@[legal_model] def coreNationalInterests : CnLaw.LegalModel (List CoreNationalInterest) :=
  ⟨{ source := art33p1
     methods := [.literal]
     conclusion := "第33条第1款明列主权、安全、发展利益三类受保护核心利益。"
     scopeNote := "仅限本条第1款所列利益类别。" },
   [.sovereignty, .security, .developmentInterest]⟩

@[legal_model] def coreNationalInterestMapping :
    CnLaw.LegalModel.EnumerationMapping coreNationalInterests :=
  { entries :=
      [("主权", [.sovereignty]),
       ("安全", [.security]),
       ("发展利益", [.developmentInterest])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第33条第1款明列的两类应对举措：反制措施与限制措施。 -/
@[legal_model, legal_action] inductive CountermeasureKind where
  | countermeasure
  | restrictiveMeasure
  deriving DecidableEq, Repr

@[legal_model] def countermeasureKinds : CnLaw.LegalModel (List CountermeasureKind) :=
  ⟨{ source := art33p1
     methods := [.literal]
     conclusion := "第33条第1款明列反制和限制两类措施。"
     scopeNote := "具体措施清单与程序由国务院及其部门依第2款及有关法律另行确定。" },
   [.countermeasure, .restrictiveMeasure]⟩

@[legal_model] def countermeasureKindMapping :
    CnLaw.LegalModel.EnumerationMapping countermeasureKinds :=
  { entries :=
      [("反制", [.countermeasure]),
       ("限制措施", [.restrictiveMeasure])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 共享动作概念适配：将本条“反制”“限制措施”映射至抽象动作 `takeMeasure`。 -/
@[legal_model] def countermeasureActionConcepts :
    CnLaw.LegalModel (CountermeasureKind → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk countermeasureKinds.reading
    (fun
      | .countermeasure => [.takeMeasure]
      | .restrictiveMeasure => [.takeMeasure])

/-- 第33条第2款明列的确定和实施反制与限制措施的主体类别。 -/
@[legal_model, legal_non_action] inductive CountermeasureBody where
  | stateCouncil
  | stateCouncilDepartment
  | otherBody
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第33条第2款未明列的国务院及其部门以外的其他机关或主体，用于验证越权或范围外边界"]
  CountermeasureBody.otherBody

@[legal_model] def countermeasureBodies : CnLaw.LegalModel (List CountermeasureBody) :=
  ⟨{ source := art33p2
     methods := [.literal]
     conclusion := "第33条第2款明列国务院及其部门为确定和实施有关反制和限制措施的主体。"
     scopeNote := "不含未获本款明列授权的其他机关或地方主体。" },
   [.stateCouncil, .stateCouncilDepartment]⟩

@[legal_model] def countermeasureBodyMapping :
    CnLaw.LegalModel.EnumerationMapping countermeasureBodies :=
  { entries :=
      [("国务院", [.stateCouncil]),
       ("及其部门", [.stateCouncilDepartment])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 判断某行为是否危害主权、安全、发展利益中的至少一项。 -/
@[legal_model] def endangersAnyCoreInterest (endangers : CoreNationalInterest → FactStatus) : FactStatus :=
  FactStatus.or (endangers .sovereignty)
    (FactStatus.or (endangers .security) (endangers .developmentInterest))

/-- 第33条第1款严格文义读法：要求同时违反“国际法”和“国际关系基本准则”，且危害至少一项核心利益。 -/
@[legal_model] def countermeasureTriggerStrict
    (violatesIntlLaw violatesBasicNorms : FactStatus)
    (endangers : CoreNationalInterest → FactStatus) : FactStatus :=
  FactStatus.all [violatesIntlLaw, violatesBasicNorms, endangersAnyCoreInterest endangers]

/-- 第33条第1款广义目的读法：违反“国际法”或者“国际关系基本准则”之一，且危害至少一项核心利益即触发。 -/
@[legal_model] def countermeasureTriggerBroad
    (violatesIntlLaw violatesBasicNorms : FactStatus)
    (endangers : CoreNationalInterest → FactStatus) : FactStatus :=
  FactStatus.all [FactStatus.or violatesIntlLaw violatesBasicNorms, endangersAnyCoreInterest endangers]

@[legal_model] def countermeasureTriggerStrictBinding :
    CnLaw.LegalModel (FactStatus → FactStatus → (CoreNationalInterest → FactStatus) → FactStatus) :=
  ⟨{ source := art33p1
     methods := [.literal]
     conclusion := "严格按连词“和”的文义理解，需同时违反国际法与国际关系基本准则，并危害主权、安全、发展利益之一。"
     scopeNote := "候选解释之一；与广义析取读法并列保留，具体口径待法学与实务复核。"
     assumptions := ["危害主权、安全、发展利益三者之一即满足危害利益要件。"]
     externalFacts := ["行为是否违反国际法、是否违反国际关系基本准则、是否危害三类核心利益须外部认定。"] },
   countermeasureTriggerStrict⟩

@[legal_model] def countermeasureTriggerBroadBinding :
    CnLaw.LegalModel (FactStatus → FactStatus → (CoreNationalInterest → FactStatus) → FactStatus) :=
  ⟨{ source := art33p1
     methods := [.purposive, .systematic]
     conclusion := "按目的与体系解释，违反国际法或违反国际关系基本准则之一并危害核心利益，即可触发反制或限制措施权。"
     scopeNote := "候选解释之一；与严格合取读法并列保留，避免隐性排除单边规范违背情形。"
     assumptions := ["危害主权、安全、发展利益三者之一即满足危害利益要件。"]
     externalFacts := ["行为是否违反国际法、是否违反国际关系基本准则、是否危害三类核心利益须外部认定。"] },
   countermeasureTriggerBroad⟩

/-- 第33条第2款实施主体适格性判断。 -/
@[legal_model] def countermeasureBodyAuthorized : CountermeasureBody → FactStatus
  | .stateCouncil | .stateCouncilDepartment => .established
  | .otherBody => .negated

@[legal_model] def countermeasureBodyAuthBinding :
    CnLaw.LegalModel (CountermeasureBody → FactStatus) :=
  ⟨{ source := art33p2
     methods := [.literal]
     conclusion := "仅国务院及其部门属于第33条第2款明列的确定和实施反制与限制措施的主体。"
     scopeNote := "不判断具体国务院部门之间的内部职责分工，亦不替代具体行政法规或部门规章授权。" },
   countermeasureBodyAuthorized⟩

/-- 第33条第3款最终决定效力判断：须同时满足第1款触发前提、第2款有权主体且确系依据本条第1、2款作出。 -/
@[legal_model] def isFinalCountermeasureDecision
    (triggerStatus : FactStatus) (body : CountermeasureBody) (madePursuantToArt33 : FactStatus) :
    FactStatus :=
  FactStatus.all [triggerStatus, countermeasureBodyAuthorized body, madePursuantToArt33]

@[legal_model] def finalCountermeasureDecisionBinding :
    CnLaw.LegalModel (FactStatus → CountermeasureBody → FactStatus → FactStatus) :=
  ⟨{ source := art33p3
     methods := [.literal, .systematic]
     conclusion := "仅当满足第33条第1款触发前提、由第2款有权主体且依据本条第1、2款作出时，决定才落入第3款最终决定效力。"
     scopeNote := "仅判定是否符合第33条第3款终局决定条件，不判断具体司法审查或行政复议受理边界（另须衔接《反外国制裁法》第7条）。"
     supporting :=
       [⟨art33p1, .relatedProvision, "第33条第1款界定反制和限制措施的实质触发前提。"⟩,
        ⟨art33p2, .relatedProvision, "第33条第2款界定国务院及其部门的确定和实施主体范围。"⟩]
     externalFacts := ["决定是否确系依据第33条第1、2款作出须依决定文书与程序核定。"] },
   isFinalCountermeasureDecision⟩

theorem countermeasure_trigger_strict_iff (intl norms : FactStatus)
    (endangers : CoreNationalInterest → FactStatus) :
    countermeasureTriggerStrict intl norms endangers = .established ↔
      intl = .established ∧ norms = .established ∧
      (endangers .sovereignty = .established ∨
       endangers .security = .established ∨
       endangers .developmentInterest = .established) := by
  simp only [countermeasureTriggerStrict, endangersAnyCoreInterest, FactStatus.all_eq_established_iff,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  cases intl <;> cases norms <;>
    cases endangers .sovereignty <;> cases endangers .security <;>
    cases endangers .developmentInterest <;> decide

/-- 反隐藏冲突显性分歧定理：当某行为被认定违反国际关系基本准则并危害我国核心利益，
但未被认定违反成文或习惯国际法时，第33条第1款的严格合取读法与广义析取读法给出相反结论。 -/
theorem countermeasure_trigger_divergence
    (endangers : CoreNationalInterest → FactStatus)
    (h : endangersAnyCoreInterest endangers = .established) :
    countermeasureTriggerStrict .negated .established endangers = .negated ∧
      countermeasureTriggerBroad .negated .established endangers = .established := by
  simp [countermeasureTriggerStrict, countermeasureTriggerBroad, FactStatus.all, FactStatus.or, h]
  decide

theorem final_decision_iff (trigger : FactStatus) (body : CountermeasureBody) (pursuant : FactStatus) :
    isFinalCountermeasureDecision trigger body pursuant = .established ↔
      trigger = .established ∧
      (body = .stateCouncil ∨ body = .stateCouncilDepartment) ∧
      pursuant = .established := by
  cases trigger <;> cases body <;> cases pursuant <;> decide

theorem unauthorized_body_not_final (trigger pursuant : FactStatus) :
    isFinalCountermeasureDecision trigger .otherBody pursuant = .negated := by
  cases trigger <;> cases pursuant <;> decide

/-! ## 第35条：联合国安全理事会第七章制裁决议的国内执行 -/

@[legal_source] def art35p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_02_051", "2023-06-28", 35, "1"⟩
  quotation := "国家采取措施执行联合国安全理事会根据联合国宪章第七章作出的具有约束力的制裁决议和相关措施。"

@[legal_source] def art35p2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_02_051", "2023-06-28", 35, "2"⟩
  quotation := "对前款所述制裁决议和措施的执行，由外交部发出通知并予公告。国家有关部门和省、自治区、直辖市人民政府在各自职权范围内采取措施予以执行。"

@[legal_source] def art35p3 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_02_051", "2023-06-28", 35, "3"⟩
  quotation := "在中国境内的组织和个人应当遵守外交部公告内容和各部门、各地区有关措施，不得从事违反上述制裁决议和措施的行为。"

/-- 第35条第1款启动国内执行机制的三项合取前提：安理会作出、依据联合国宪章第七章、具有约束力的制裁决议或相关措施。 -/
@[legal_model] def unscSanctionTrigger
    (byUNSC underChapterVII bindingSanctions : FactStatus) : FactStatus :=
  FactStatus.all [byUNSC, underChapterVII, bindingSanctions]

@[legal_model] def unscSanctionTriggerBinding :
    CnLaw.LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art35p1
     methods := [.literal]
     conclusion := "第35条第1款仅适用于联合国安理会根据《联合国宪章》第七章作出的具有约束力的制裁决议和相关措施。"
     scopeNote := "非安理会决议、非依据宪章第七章作出的决议或无约束力的建议性措施，不触发本款强制执行机制。"
     externalFacts := ["决议作出机关、宪章依据及是否具有法律约束力须核对联合国正式文本。"] },
   unscSanctionTrigger⟩

/-- 第35条第2款明列的国内公告与执行机关类别。 -/
@[legal_model, legal_non_action] inductive UnscExecutingOrgan where
  | ministryOfForeignAffairs
  | relevantStateDepartment
  | provincialGovernment
  | otherOrgan
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第35条第2款未明列的设区的市、县级人民政府或其他机关，用于验证法定主体边界"]
  UnscExecutingOrgan.otherOrgan

@[legal_model] def unscExecutingOrgans : CnLaw.LegalModel (List UnscExecutingOrgan) :=
  ⟨{ source := art35p2
     methods := [.literal]
     conclusion := "第35条第2款明列外交部、国家有关部门、省/自治区/直辖市人民政府三类机关。"
     scopeNote := "设区的市及以下地方人民政府不直接列为本款执行主体。" },
   [.ministryOfForeignAffairs, .relevantStateDepartment, .provincialGovernment]⟩

@[legal_model] def unscExecutingOrganMapping :
    CnLaw.LegalModel.EnumerationMapping unscExecutingOrgans :=
  { entries :=
      [("外交部", [.ministryOfForeignAffairs]),
       ("国家有关部门", [.relevantStateDepartment]),
       ("省、自治区、直辖市人民政府", [.provincialGovernment])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第35条第2款明列的两类机关行为：发出通知并予公告、采取措施予以执行。 -/
@[legal_model, legal_action] inductive UnscOrganRole where
  | issueNoticeAndAnnouncement
  | takeExecutionMeasures
  deriving DecidableEq, Repr

@[legal_model] def unscOrganRoles : CnLaw.LegalModel (List UnscOrganRole) :=
  ⟨{ source := art35p2
     methods := [.literal]
     conclusion := "第35条第2款区分发出通知并予公告与在职权范围内采取措施予以执行两项职能。"
     scopeNote := "两项职能分别对应不同法定主体，不相互替代。" },
   [.issueNoticeAndAnnouncement, .takeExecutionMeasures]⟩

@[legal_model] def unscOrganRoleMapping :
    CnLaw.LegalModel.EnumerationMapping unscOrganRoles :=
  { entries :=
      [("发出通知并予公告", [.issueNoticeAndAnnouncement]),
       ("采取措施予以执行", [.takeExecutionMeasures])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 共享动作概念适配：通知公告对应 `issue` 与 `publish`，采取措施执行对应 `takeMeasure` 与 `execute`。 -/
@[legal_model] def unscOrganRoleActionConcepts :
    CnLaw.LegalModel (UnscOrganRole → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk
    (unscOrganRoles.reading.withRelated
      [(CnLaw.LawSource.SourceText.inEdition ⟨"cn_02_051", "2023-06-28"⟩ (.ordinary 35) "2"
          "对前款所述制裁决议和措施的执行，由外交部发出通知并予公告。",
        "第35条第2款第1句外交部发出通知并予公告。"),
       (CnLaw.LawSource.SourceText.inEdition ⟨"cn_02_051", "2023-06-28"⟩ (.ordinary 35) "2"
          "国家有关部门和省、自治区、直辖市人民政府在各自职权范围内采取措施予以执行。",
        "第35条第2款第2句部门与省级政府依职权采取措施执行。")])
    (fun
      | .issueNoticeAndAnnouncement => [.issue, .publish]
      | .takeExecutionMeasures => [.takeMeasure, .execute])

/-- 第35条第2款机关分工与职权范围审查：
- 发出通知并予公告专属外交部；
- 采取措施予以执行由国家有关部门和省、自治区、直辖市人民政府在各自职权范围内实施（若外交部在其部门职权内采取执行措施，按 `relevantStateDepartment` 归类）。 -/
@[legal_model] def unscOrganAuthorized
    (organ : UnscExecutingOrgan) (role : UnscOrganRole) (withinStatutoryPower : FactStatus) :
    FactStatus :=
  match organ, role with
  | .ministryOfForeignAffairs, .issueNoticeAndAnnouncement => .established
  | .relevantStateDepartment, .takeExecutionMeasures => withinStatutoryPower
  | .provincialGovernment, .takeExecutionMeasures => withinStatutoryPower
  | _, _ => .negated

@[legal_model] def unscOrganAuthorizedBinding :
    CnLaw.LegalModel (UnscExecutingOrgan → UnscOrganRole → FactStatus → FactStatus) :=
  ⟨{ source := art35p2
     methods := [.literal]
     conclusion := "发出通知并予公告由外交部行使；采取措施予以执行由国家有关部门和省级人民政府在各自职权范围内行使。"
     scopeNote := "外交部作为国务院组成部门在自身职权范围内执行措施时，可另按“国家有关部门”审查；本模型严格区分其专属公告职能。"
     externalFacts := ["拟采取的执行措施是否属于该部门或省级人民政府的法定职权范围须另行核定。"] },
   unscOrganAuthorized⟩

/-- 第35条第3款整体公告前提读法（待复核，分项读法见 domesticComplianceByObject）：
须满足第1款安理会第七章约束力制裁前提、外交部已公告，且主体位于中国境内。 -/
@[legal_model] def domesticComplianceRequired
    (byUNSC underChapterVII bindingSanctions mfaAnnounced inChinaTerritory : FactStatus) :
    FactStatus :=
  FactStatus.all
    [unscSanctionTrigger byUNSC underChapterVII bindingSanctions,
     mfaAnnounced,
     inChinaTerritory]

@[legal_model] def domesticComplianceBinding :
    CnLaw.LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art35p3
     methods := [.literal, .systematic]
     conclusion := "按整体公告前提读法，中国境内的组织和个人在第1款制裁决议成立且外交部已公告时，负有遵守公告内容和各部门、各地区有关措施的义务，不得从事违反行为。"
     scopeNote := "仅界定第35条第3款基于“在中国境内”的属地遵守义务；境外主体是否依其他法律承担义务另行审查，不由此推定免责。"
     supporting :=
       [⟨art35p1, .relatedProvision, "第35条第1款限定制裁决议的安理会与宪章第七章来源及约束力。"⟩,
        ⟨art35p2, .relatedProvision, "第35条第2款规定外交部发出通知并予公告作为国内执行衔接环节。"⟩]
     assumptions := ["将公告作为全部义务的共同前提是额外解释，不能仅由第2款公告职责推出。"]
     externalFacts := ["外交部是否已发布相应公告、以及组织或个人是否位于中国境内须依事实核定。"] },
   domesticComplianceRequired⟩

theorem unsc_sanction_trigger_iff (byUNSC ch7 binding : FactStatus) :
    unscSanctionTrigger byUNSC ch7 binding = .established ↔
      byUNSC = .established ∧ ch7 = .established ∧ binding = .established := by
  cases byUNSC <;> cases ch7 <;> cases binding <;> decide

theorem unsc_non_chapter7_not_triggered (byUNSC binding : FactStatus) :
    unscSanctionTrigger byUNSC .negated binding = .negated := by
  cases byUNSC <;> cases binding <;> decide

theorem unsc_notice_exclusive_to_mfa (organ : UnscExecutingOrgan) (withinPower : FactStatus) :
    unscOrganAuthorized organ .issueNoticeAndAnnouncement withinPower = .established ↔
      organ = .ministryOfForeignAffairs := by
  cases organ <;> cases withinPower <;> decide

theorem domestic_compliance_required_iff
    (byUNSC ch7 binding mfaAnnounced inChina : FactStatus) :
    domesticComplianceRequired byUNSC ch7 binding mfaAnnounced inChina = .established ↔
      byUNSC = .established ∧ ch7 = .established ∧ binding = .established ∧
      mfaAnnounced = .established ∧ inChina = .established := by
  cases byUNSC <;> cases ch7 <;> cases binding <;> cases mfaAnnounced <;> cases inChina <;> decide

/-- 属地边界定理：不在中国境内的组织或个人不直接触发第35条第3款属地遵守义务。 -/
theorem extraterritorial_outside_art35p3
    (byUNSC ch7 binding mfaAnnounced : FactStatus) :
    domesticComplianceRequired byUNSC ch7 binding mfaAnnounced .negated = .negated := by
  cases byUNSC <;> cases ch7 <;> cases binding <;> cases mfaAnnounced <;> decide

/-- 仅就整体公告前提读法：外交部尚未公告（或公告状态未核定）时，第35条第3款遵守义务尚未确立。 -/
theorem unannounced_sanction_not_established
    (byUNSC ch7 binding inChina : FactStatus) :
    domesticComplianceRequired byUNSC ch7 binding .undetermined inChina ≠ .established ∧
      domesticComplianceRequired byUNSC ch7 binding .negated inChina = .negated := by
  cases byUNSC <;> cases ch7 <;> cases binding <;> cases inChina <;> decide

/-- 第35条第3款分项读法。三项均判断义务是否触发，不判断具体行为是否违法。 -/
@[legal_model] structure DomesticDuties where
  followAnnouncement : FactStatus
  followMeasure : FactStatus
  prohibitViolation : FactStatus
  deriving DecidableEq, Repr

/-- 对每一项部门或地区措施分别输入其是否存在、有效且适用于该主体的综合核定结果。
禁止违反第1款制裁决议和相关措施的义务单独判断。各项合取中已知否定优先。 -/
@[legal_model] def domesticComplianceByObject
    (byUNSC ch7 binding mfaAnnounced inChina applicableMeasure : FactStatus) : DomesticDuties :=
  let common := (unscSanctionTrigger byUNSC ch7 binding).and inChina
  ⟨common.and mfaAnnounced, common.and applicableMeasure, common⟩

@[legal_model] def domesticComplianceByObjectBinding :
    CnLaw.LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → DomesticDuties) :=
  ⟨{ source := art35p3
     methods := [.literal, .systematic]
     conclusion := "分项读法下，遵守公告内容取决于公告，遵守有关措施取决于该措施的效力与适用性，禁止违反制裁决议和相关措施单列。"
     scopeNote := "三项均以第1款条件及境内身份为共同前提。未公告时后两项能否独立触发待法学复核。"
     supporting :=
       [⟨art35p1, .relatedProvision, "限定制裁决议和相关措施的范围。"⟩,
        ⟨art35p2, .relatedProvision, "分别规定公告职责与依职权采取执行措施的职责。"⟩]
     assumptions := ["将禁止违反的对象理解为第1款决议和相关措施，后两项均不另设公告前提。"]
     externalFacts := ["境内身份、公告状态及具体部门或地区措施的存在、效力与适用性分别核定。"] },
   domesticComplianceByObject⟩

/-- 共同前提成立时两种外部事实独立传递，未知仍未知。共同前提被否定时三项均否定，
共同前提未定时各项只有另有已知否定才为否定。 -/
theorem domestic_duties_by_object
    (byUNSC ch7 binding announced inChina measure : FactStatus) :
    domesticComplianceByObject byUNSC ch7 binding announced inChina measure =
      match (unscSanctionTrigger byUNSC ch7 binding).and inChina with
      | .established => ⟨announced, measure, .established⟩
      | .negated => ⟨.negated, .negated, .negated⟩
      | .undetermined => ⟨FactStatus.and .undetermined announced, FactStatus.and .undetermined measure, .undetermined⟩ := by
  unfold domesticComplianceByObject
  cases (unscSanctionTrigger byUNSC ch7 binding).and inChina <;>
    cases announced <;> cases measure <;> rfl

/-- 同一境内主体、同一合格决议，未公告但已有有效适用措施。两种读法的分歧待法学复核。 -/
theorem domestic_compliance_divergence :
    domesticComplianceRequired .established .established .established .negated .established = .negated ∧
    domesticComplianceByObject .established .established .established .negated .established
      .established = ⟨.negated, .established, .established⟩ := by decide

/-- 第33条第2款复用国务院身份。“部门”不指定具体机关。 -/
@[legal_model, legal_organization_use] def countermeasureBodyRefs :
    CnLaw.Organization.OrganizationReferences countermeasureBodyMapping :=
  ⟨fun
    | .stateCouncil => some (.organization CnLaw.Semantics.OrganizationAuthority.stateCouncilOrgId)
    | _ => none⟩

/-! ## 临界边界与反例回归（匿名 example） -/

-- 第45条：施行日前一日未施行，施行日当天生效。
example : isInForceOn 20230630 = false ∧ isInForceOn 20230701 = true := by decide

-- 第30条：未核定是否与宪法抵触时保持 undetermined，不推定合宪。
example : treatyConclusionPermitted .established .undetermined = .undetermined := by decide

-- 第31条：三项均无损害方允许；仅社会公共利益受损即禁止。
example : treatyImplementationPermitted (fun _ => .negated) = .established := by decide
example : treatyImplementationPermitted
    (fun | .publicInterest => .established | _ => .negated) = .negated := by decide

-- 第33条：仅违反国际关系基本准则、未违反国际法且危害发展利益时，两种读法分歧。
example :
    let harm : CoreNationalInterest → FactStatus :=
      fun | .developmentInterest => .established | _ => .negated
    countermeasureTriggerStrict .negated .established harm = .negated ∧
    countermeasureTriggerBroad .negated .established harm = .established := by decide

-- 第33条第3款：非国务院及其部门作出的决定不具有最终决定效力。
example : isFinalCountermeasureDecision .established .otherBody .established = .negated := by decide

-- 第35条：非安理会第七章决议（如联大建议性决议）不触发国内强制执行；设区的市不在第2款明列主体中。
example : unscSanctionTrigger .negated .negated .negated = .negated := by decide
example : unscOrganAuthorized .otherOrgan .takeExecutionMeasures .established = .negated := by decide
example : unscOrganAuthorized .provincialGovernment .issueNoticeAndAnnouncement .established = .negated := by decide
example : domesticComplianceRequired .established .established .established .established .established = .established := by decide
example : domesticComplianceRequired .established .established .established .negated .established = .negated := by decide

-- 第35条第3款分项读法，依次为公告、具体措施、禁止违反决议和相关措施。
example : domesticComplianceByObject .established .established .established .negated .established
    .negated = ⟨.negated, .negated, .established⟩ := by decide
example : domesticComplianceByObject .established .established .established .negated .established
    .undetermined = ⟨.negated, .undetermined, .established⟩ := by decide
example : domesticComplianceByObject .established .established .established .undetermined .established
    .established = ⟨.undetermined, .established, .established⟩ := by decide
example : domesticComplianceByObject .established .established .established .undetermined .negated
    .undetermined = ⟨.negated, .negated, .negated⟩ := by decide


/-! ## NormVerify 逐条明列与投影对照（第30、31、33、35、45条） -/

/-- 第45条施行日规范条款项。 -/
@[legal_model, legal_non_action] inductive Art45CommencementClause where
  | effectiveDate
  deriving DecidableEq, Repr

@[legal_model] def art45ClauseScope : CnLaw.LegalModel (List Art45CommencementClause) :=
  ⟨effectiveDateModelBinding.reading, [.effectiveDate]⟩

@[legal_model] def art45ClauseMapping : CnLaw.LegalModel.EnumerationMapping art45ClauseScope :=
  art45ClauseScope.mapSingle "本法自2023年7月1日起施行"

@[norm_projection] def art45ClauseProjection : CnLaw.LegalModel.EnumerationProjection art45ClauseScope :=
  art45ClauseMapping.statement .effect "本法"
    (decode := art45ClauseMapping.decodeWrapped "本法")
    (proceduralTiming := some "2023年7月1日")

/-- 第30条第1款缔约与善意履约两项义务。 -/
@[legal_model, legal_non_action] inductive Art30p1Duty where
  | concludeOrAccedeLawfully
  | performInGoodFaith
  deriving DecidableEq, Repr

@[legal_model] def art30p1DutyScope : CnLaw.LegalModel (List Art30p1Duty) :=
  art30p1.literalModel
    "国家须依照宪法和法律缔结或参加条约和协定，并善意履行有关条约和协定规定的义务。"
    "仅刻画第30条第1款的两项法定基本义务，具体缔约审批程序另依宪法和缔结条约程序法。"
    [.concludeOrAccedeLawfully, .performInGoodFaith]

@[legal_model] def art30p1DutyMapping : CnLaw.LegalModel.EnumerationMapping art30p1DutyScope :=
  art30p1DutyScope.mapAtoms
    [("国家依照宪法和法律缔结或者参加条约和协定", .concludeOrAccedeLawfully),
     ("善意履行有关条约和协定规定的义务", .performInGoodFaith)]

@[norm_projection] def art30p1DutyProjection : CnLaw.LegalModel.EnumerationProjection art30p1DutyScope :=
  art30p1DutyMapping.statement .duty "国家"
    (decode := art30p1DutyMapping.decodeHeadTail "，" "国家")

/-- 第30条第2款合宪底线禁令项。 -/
@[legal_model, legal_non_action] inductive Art30p2Prohibition where
  | noConstitutionalConflict
  deriving DecidableEq, Repr

@[legal_model] def art30p2Scope : CnLaw.LegalModel (List Art30p2Prohibition) :=
  ⟨treatyConclusionModelBinding.reading, [.noConstitutionalConflict]⟩

@[legal_model] def art30p2Mapping : CnLaw.LegalModel.EnumerationMapping art30p2Scope :=
  art30p2Scope.mapSingle "国家缔结或者参加的条约和协定不得同宪法相抵触"

@[norm_projection] def art30p2Projection : CnLaw.LegalModel.EnumerationProjection art30p2Scope :=
  art30p2Mapping.statement .prohibition "国家"
    (decode := art30p2Mapping.decodeWrapped "国家")

/-- 第31条第1款采取适当措施实施和适用条约协定之义务。 -/
@[legal_model, legal_non_action] inductive Art31p1Duty where
  | takeAppropriateMeasures
  deriving DecidableEq, Repr

@[legal_model] def art31p1Scope : CnLaw.LegalModel (List Art31p1Duty) :=
  art31p1.literalModel
    "国家负有采取适当措施实施和适用条约和协定的义务。"
    "仅刻画第31条第1款的一般实施适用职责，不预断具体国内转化或直接适用方式。"
    [.takeAppropriateMeasures]

@[legal_model] def art31p1Mapping : CnLaw.LegalModel.EnumerationMapping art31p1Scope :=
  art31p1Scope.mapSingle "国家采取适当措施实施和适用条约和协定"

@[norm_projection] def art31p1Projection : CnLaw.LegalModel.EnumerationProjection art31p1Scope :=
  art31p1Mapping.statement .duty "国家"
    (decode := art31p1Mapping.decodeWrapped "国家")

/-- 第31条第2款全句禁令与三项保护利益联合映射。 -/
@[legal_model] def art31p2ProhibitionScope : CnLaw.LegalModel (List TreatyProtectedInterest) :=
  ⟨treatyProtectedInterests.reading, [.stateSovereignty, .nationalSecurity, .publicInterest]⟩

@[legal_model] def art31p2ProhibitionMapping : CnLaw.LegalModel.EnumerationMapping art31p2ProhibitionScope :=
  art31p2ProhibitionScope.mapAtoms
    [("条约和协定的实施和适用不得损害国家主权", .stateSovereignty),
     ("安全", .nationalSecurity),
     ("和社会公共利益", .publicInterest)]

@[norm_projection] def art31p2ProhibitionProjection :
    CnLaw.LegalModel.EnumerationProjection art31p2ProhibitionScope :=
  art31p2ProhibitionMapping.statement .prohibition "国家"
    (decode := fun text => do
      let [head, tail] := text.splitOn "、" | none
      let [sec, pub] := tail.splitOn "和" | none
      let a ← art31p2ProhibitionMapping.decode head
      let b ← art31p2ProhibitionMapping.decode sec
      let c ← art31p2ProhibitionMapping.decode ("和" ++ pub)
      return a ++ b ++ c)

/-- 第33条第1款全句与反制、限制两类措施联合映射。 -/
@[legal_model] def art33p1ClauseScope : CnLaw.LegalModel (List CountermeasureKind) :=
  ⟨countermeasureKinds.reading, [.countermeasure, .restrictiveMeasure]⟩

@[legal_model] def art33p1ClauseMapping : CnLaw.LegalModel.EnumerationMapping art33p1ClauseScope :=
  art33p1ClauseScope.mapAtoms
    [("对于违反国际法和国际关系基本准则，危害中华人民共和国主权、安全、发展利益的行为，中华人民共和国有权采取相应反制",
      .countermeasure),
     ("和限制措施", .restrictiveMeasure)]

@[norm_projection] def art33p1ClauseProjection :
    CnLaw.LegalModel.EnumerationProjection art33p1ClauseScope :=
  art33p1ClauseMapping.statement .right "中华人民共和国"
    (decode := art33p1ClauseMapping.decodeWrappedParts "和"
      [("对于违反国际法和国际关系基本准则，危害中华人民共和国主权、安全、发展利益的行为，中华人民共和国", ""),
       ("和", "")])
    (prerequisites := ["对于违反国际法和国际关系基本准则，危害中华人民共和国主权、安全、发展利益的行为"])

/-- 第33条第2款国务院及其部门的四项职责环节。 -/
@[legal_model, legal_non_action] inductive Art33p2Duty where
  | enactRegulationsAndRules
  | establishMechanisms
  | strengthenCoordination
  | determineAndImplement
  deriving DecidableEq, Repr

@[legal_model] def art33p2DutyScope : CnLaw.LegalModel (List Art33p2Duty) :=
  art33p2.literalModel
    "国务院及其部门制定必要行政法规和部门规章、建立工作制度机制、加强协同配合并确定实施反制和限制措施。"
    "仅刻画第33条第2款列明的四项法定职责环节。"
    [.enactRegulationsAndRules, .establishMechanisms, .strengthenCoordination, .determineAndImplement]

@[legal_model] def art33p2DutyMapping : CnLaw.LegalModel.EnumerationMapping art33p2DutyScope :=
  art33p2DutyScope.mapAtoms
    [("国务院及其部门制定必要的行政法规、部门规章", .enactRegulationsAndRules),
     ("建立相应工作制度和机制", .establishMechanisms),
     ("加强部门协同配合", .strengthenCoordination),
     ("确定和实施有关反制和限制措施", .determineAndImplement)]

@[norm_projection] def art33p2DutyProjection :
    CnLaw.LegalModel.EnumerationProjection art33p2DutyScope :=
  art33p2DutyMapping.statement .authority "国务院及其部门"
    (decode := art33p2DutyMapping.decodeHeadTail "，" "国务院及其部门")

/-- 第33条第3款最终决定效力项。 -/
@[legal_model, legal_non_action] inductive Art33p3Effect where
  | finalDecision
  deriving DecidableEq, Repr

@[legal_model] def art33p3Scope : CnLaw.LegalModel (List Art33p3Effect) :=
  ⟨finalCountermeasureDecisionBinding.reading, [.finalDecision]⟩

@[legal_model] def art33p3Mapping : CnLaw.LegalModel.EnumerationMapping art33p3Scope :=
  art33p3Scope.mapSingle "依据本条第一款、第二款作出的决定为最终决定"

@[norm_projection] def art33p3Projection : CnLaw.LegalModel.EnumerationProjection art33p3Scope :=
  art33p3Mapping.statement .effect "依据本条第一款、第二款作出的决定"
    (decode := art33p3Mapping.decodeWrapped "依据本条第一款、第二款作出的决定")
    (prerequisites := ["依据本条第一款、第二款作出决定"])

/-- 第35条第1款执行安理会第七章制裁决议之义务。 -/
@[legal_model, legal_non_action] inductive Art35p1Duty where
  | executeUnscChapterVIISanctions
  deriving DecidableEq, Repr

@[legal_model] def art35p1Scope : CnLaw.LegalModel (List Art35p1Duty) :=
  ⟨unscSanctionTriggerBinding.reading, [.executeUnscChapterVIISanctions]⟩

@[legal_model] def art35p1Mapping : CnLaw.LegalModel.EnumerationMapping art35p1Scope :=
  art35p1Scope.mapSingle "国家采取措施执行联合国安全理事会根据联合国宪章第七章作出的具有约束力的制裁决议和相关措施"

@[norm_projection] def art35p1Projection : CnLaw.LegalModel.EnumerationProjection art35p1Scope :=
  art35p1Mapping.statement .duty "国家"
    (decode := art35p1Mapping.decodeWrapped "国家")

/-- 第35条第2款前句：外交部发出通知并予公告。 -/
@[legal_model] def art35p2NoticeScope : CnLaw.LegalModel (List UnscOrganRole) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_02_051", "2023-06-28"⟩ (.ordinary 35) "2"
    "对前款所述制裁决议和措施的执行，由外交部发出通知并予公告。").literalModel
    "对安理会第七章制裁决议和措施的执行，由外交部发出通知并予公告。"
    "对应第35条第2款第1句外交部专属公告职能。"
    [.issueNoticeAndAnnouncement]

@[legal_model] def art35p2NoticeMapping : CnLaw.LegalModel.EnumerationMapping art35p2NoticeScope :=
  art35p2NoticeScope.mapSingle "对前款所述制裁决议和措施的执行，由外交部发出通知并予公告"

@[norm_projection] def art35p2NoticeProjection :
    CnLaw.LegalModel.EnumerationProjection art35p2NoticeScope :=
  art35p2NoticeMapping.statement .procedure "外交部"
    (decode := art35p2NoticeMapping.decodeWrapped "对前款所述制裁决议和措施的执行，由外交部")
    (prerequisites := ["对前款所述制裁决议和措施的执行"])

/-- 第35条第2款后句：国家有关部门和省级人民政府采取措施予以执行。 -/
@[legal_model] def art35p2ExecuteScope : CnLaw.LegalModel (List UnscOrganRole) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_02_051", "2023-06-28"⟩ (.ordinary 35) "2"
    "国家有关部门和省、自治区、直辖市人民政府在各自职权范围内采取措施予以执行。").literalModel
    "国家有关部门和省、自治区、直辖市人民政府在各自职权范围内采取措施予以执行。"
    "对应第35条第2款第2句部门与省级政府职权执行职责。"
    [.takeExecutionMeasures]

@[legal_model] def art35p2ExecuteMapping : CnLaw.LegalModel.EnumerationMapping art35p2ExecuteScope :=
  art35p2ExecuteScope.mapSingle "国家有关部门和省、自治区、直辖市人民政府在各自职权范围内采取措施予以执行"

@[norm_projection] def art35p2ExecuteProjection :
    CnLaw.LegalModel.EnumerationProjection art35p2ExecuteScope :=
  art35p2ExecuteMapping.statement .duty "国家有关部门和省、自治区、直辖市人民政府"
    (decode := art35p2ExecuteMapping.decodeWrapped "国家有关部门和省、自治区、直辖市人民政府")

/-- 第35条第3款中国境内组织和个人的遵守义务与禁止违反义务。 -/
@[legal_model, legal_non_action] inductive Art35p3Obligation where
  | complyWithNoticeAndMeasures
  | noViolationOfSanctions
  deriving DecidableEq, Repr

@[legal_model] def art35p3DutyScope : CnLaw.LegalModel (List Art35p3Obligation) :=
  ⟨domesticComplianceByObjectBinding.reading, [.complyWithNoticeAndMeasures]⟩

@[legal_model] def art35p3DutyMapping : CnLaw.LegalModel.EnumerationMapping art35p3DutyScope :=
  art35p3DutyScope.mapSingle "在中国境内的组织和个人应当遵守外交部公告内容和各部门、各地区有关措施"

@[norm_projection] def art35p3DutyProjection :
    CnLaw.LegalModel.EnumerationProjection art35p3DutyScope :=
  art35p3DutyMapping.statement .duty "在中国境内的组织和个人"
    (decode := art35p3DutyMapping.decodeWrapped "在中国境内的组织和个人")

@[legal_model] def art35p3ProhibitionScope : CnLaw.LegalModel (List Art35p3Obligation) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_02_051", "2023-06-28"⟩ (.ordinary 35) "3"
    "不得从事违反上述制裁决议和措施的行为。").literalModel
    "在中国境内的组织和个人不得从事违反上述安理会制裁决议和措施的行为。"
    "对应第35条第3款后半句禁止性规定。"
    [.noViolationOfSanctions]

@[legal_model] def art35p3ProhibitionMapping :
    CnLaw.LegalModel.EnumerationMapping art35p3ProhibitionScope :=
  art35p3ProhibitionScope.mapSingle "不得从事违反上述制裁决议和措施的行为"

@[norm_projection] def art35p3ProhibitionProjection :
    CnLaw.LegalModel.EnumerationProjection art35p3ProhibitionScope :=
  art35p3ProhibitionMapping.statement .prohibition "在中国境内的组织和个人"

end CnLaw.Semantics.Constitutional.ForeignRelations
