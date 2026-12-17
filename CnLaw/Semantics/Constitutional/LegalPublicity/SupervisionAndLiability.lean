import CnLaw.Kernel.Edition
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 形式化范围：《中华人民共和国法治宣传教育法》（2025年9月12日通过，2025年11月1日起施行）

本模块首次形式化登记全国目录 `cn_02_054`（《中华人民共和国法治宣传教育法》，
第十四届全国人民代表大会常务委员会第十七次会议通过，2025 年 11 月 1 日起施行）的
**主管体制、普法提示、人大监督、法律责任阶梯与施行衔接**条款（第 7、57、58、59、
60、61、62、63、64、65 条）。

## 阅读导航
1. **版本与施行时间（第 65 条）**：登记 2025 年现行版本 `legalPublicity2025` 及生效日边界（2025-10-31 尚未施行，2025-11-01 起施行）。
2. **主管机关层级（第 7 条）**：区分国务院司法行政部门（全国）、县级以上地方人民政府司法行政部门（本行政区域）与低于县级（无本款主管权限），并与中央和国家机关各部门的本部门本系统部署职责区分。
3. **普法提示与双项义务（第 57 条）**：三值逻辑刻画县级以上人民政府司法行政部门对同级负有法治宣传教育职责的部门、单位发出普法提示的四项法定前提，以及收到提示后的“采取改进措施”与“反馈相关情况”两项义务。
4. **人大常委会监督与政府报告（第 58 条）**：明列四种法定监督方式（听取和审议专项工作报告、执法检查、专题询问、专题调研）及县级以上人民政府向本级人大常委会报告义务。
5. **法律责任阶梯与结构留白（第 59—62 条）**：
   - 第 59 条第 1 款：司法行政部门未依法履职的三级责任与双处置机关（本级人民政府或者上级司法行政部门）；对“情节严重”是否以“逾期未改正”为前提并列建模两种候选读法，显性证明解释分歧。
   - 第 59 条第 2 款：收到普法提示未及时采取改进措施的通报批评与处分；如实显性化两处规范留白——（a）条文未明示通报批评的作出主体（`none`）；（b）第 57 条规定的“反馈相关情况”义务未在第 59 条第 2 款中配置对应责任（已及时改进但未反馈时触发第 57 条违约而第 59 条第 2 款无罚则）。
   - 第 60 条：违反经费管理规定的两级责任（无“通报批评”中间档）。
   - 第 61 条：侵占、破坏设施或损毁展品、器材的直接并用措施（责令限期改正 + 批评教育，无不良社会影响门槛）。
   - 第 62 条：违规开展法治宣传教育须以“造成不良社会影响”为要件，措施为予以制止 + 批评教育。
6. **民/行/刑三轨衔接与军队武警特别适用（第 63、64 条）**：证明三类候选转致入口的列入条件；区分解放军、武警部队依照本法和中央军委有关规定开展工作的特别衔接。

## 共用计算口径与模型边界
- 第 63 条只接受已给定的布尔筛查条件。三值模型中未核定的事实保留为 `CnLaw.Organization.FactStatus.undetermined`，不以 `false` 代替。
- 仅反映法定原文的规范结构，不替代现实个案事实认定、处分程序、治安管理处罚法或刑法构成要件的具体适用。
- 官方文本来源：中国人大网（`http://www.npc.gov.cn/npc/c2/c30834/202509/t20250912_447756.html`），已与仓库镜像 `lexifina/china-law@8cfb75cf` 逐字核对一致。
-/

namespace CnLaw.Semantics.Constitutional.LegalPublicity
open CnLaw CnLaw.Edition CnLaw.Organization CnLaw.Semantics.Shared.ActionVocabulary
/-! ## 一、版本与施行时间（第 65 条） -/
inductive PublicityEdition where | enacted2025 deriving DecidableEq
@[legal_edition_family] def publicityFamily : Edition.Family PublicityEdition :=
  { instrument := "cn_02_054", registered := [(.enacted2025, ⟨⟨"cn_02_054", "2025-11-01"⟩, "中华人民共和国法治宣传教育法"⟩)]
    nonempty := by decide, sameInstrument := by decide, uniqueKeys := by decide, uniqueValues := by decide }
@[legal_source] def source2025Art65 : LawSource.SourceText where
  provision := LawSource.Provision.fromFamily publicityFamily .enacted2025 65 "1"
  quotation := "本法自2025年11月1日起施行。"

/-- 《中华人民共和国法治宣传教育法》2025 年首次颁行版本（2025 年 9 月 12 日通过，2025 年 11 月 1 日施行）。 -/
@[legal_model] def legalPublicity2025 : Edition.Version where
  instrument := "cn_02_054"
  corpusId := "法律/法治宣传教育法"
  sha256 := "1b2ac8cfaa2c29494d967a317a77ee8c4e7abb84c0c846824a77a51601a844dc"
  firstDay := 20251101
  ending := none

/-- 按给定公历日期（`YYYYMMDD`）查询《法治宣传教育法》在案生效版本。 -/
@[legal_model] def lookupEdition (day : Edition.Day) : Edition.Lookup :=
  Edition.lookup [legalPublicity2025] "cn_02_054" day

@[legal_model] def art65EffectiveBinding : LegalModel (Edition.Day → Edition.Lookup) :=
  ⟨{ source := source2025Art65
     methods := [.literal]
     conclusion := "本法自 2025 年 11 月 1 日起施行；该日之前无在案生效版本，该日及之后唯一适用 2025 年版。"
     scopeNote := "仅判定文本时间效力，不替代具体行为发生日与溯及力认定。"
     externalFacts := ["待核验事项或行为的实际发生日期。"] },
   lookupEdition⟩

/-- 第 65 条时间边界：2025 年 11 月 1 日前尚未施行。 -/
theorem edition_not_in_force_before_effective_day (day : Edition.Day)
    (h : day < 20251101) :
    lookupEdition day = .outsideRecordedPeriods := by
  simp [lookupEdition, Edition.lookup, legalPublicity2025, Edition.Version.stateAt, h]

/-- 第 65 条时间边界：2025 年 11 月 1 日及之后唯一指向 2025 年现行版本。 -/
theorem edition_in_force_on_or_after_effective_day (day : Edition.Day)
    (h : ¬ day < 20251101) :
    lookupEdition day = .unique legalPublicity2025 := by
  simp [lookupEdition, Edition.lookup, legalPublicity2025, Edition.Version.stateAt, h]

-- 回归：施行前一日（2025-10-31）与施行当日（2025-11-01）边界。
example : lookupEdition 20251031 = .outsideRecordedPeriods := by decide
example : lookupEdition 20251101 = .unique legalPublicity2025 := by decide

/-! ## 二、主管机关层级划分（第 7 条） -/

@[legal_source] def source2025Art7p1 : LawSource.SourceText where
  provision := LawSource.Provision.fromFamily publicityFamily .enacted2025 7 "1"
  quotation := "国务院司法行政部门主管全国法治宣传教育工作。县级以上地方人民政府司法行政部门主管本行政区域的法治宣传教育工作。"

@[legal_source] def source2025Art7p2 : LawSource.SourceText where
  provision := LawSource.Provision.fromFamily publicityFamily .enacted2025 7 "2"
  quotation := "中央和国家机关各部门应当将法治宣传教育工作纳入本部门、本系统法治建设总体部署并组织落实。"

/-- 本法第 7、57、58、59 条所涉行政层级划分。 -/
@[legal_model, legal_non_action] inductive AdminLevel where
  | stateCouncil
  | countyOrAboveLocal
  | belowCounty
  deriving DecidableEq, Repr

attribute [legal_auxiliary "用于表达低于县级行政层级（如乡、镇）的反例边界，非第7条明列主管主体"] AdminLevel.belowCounty

/-- 第 7 条第 1 款明列的两类司法行政主管层级。 -/
@[legal_model] def competentJusticeLevels : LegalModel (List AdminLevel) :=
  ⟨{ source := source2025Art7p1
     methods := [.literal]
     conclusion := "仅国务院司法行政部门与县级以上地方人民政府司法行政部门具有本法明文主管权限。"
     scopeNote := "仅限本法主管权限层级，不否定乡镇人民政府依第 25、26 条承担的基层普法职责。" },
   [.stateCouncil, .countyOrAboveLocal]⟩

@[legal_model] def competentJusticeLevelsMapping : LegalModel.EnumerationMapping competentJusticeLevels :=
  { entries := [("国务院司法行政部门", [.stateCouncil]),
                ("县级以上地方人民政府司法行政部门", [.countyOrAboveLocal])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 7 条第 1 款主管权限管辖范围。 -/
@[legal_model, legal_non_action] inductive JurisdictionScope where
  | nationwide
  | localAdministrativeRegion
  deriving DecidableEq, Repr

@[legal_model] def statutoryJurisdictionScopes : LegalModel (List JurisdictionScope) :=
  ⟨{ source := source2025Art7p1
     methods := [.literal]
     conclusion := "国务院司法行政部门主管全国，县级以上地方人民政府司法行政部门主管本行政区域。"
     scopeNote := "抽象管辖层级，不替代具体行政区划归属核查。" },
   [.nationwide, .localAdministrativeRegion]⟩

@[legal_model] def statutoryJurisdictionScopesMapping : LegalModel.EnumerationMapping statutoryJurisdictionScopes :=
  { entries := [("全国", [.nationwide]), ("本行政区域", [.localAdministrativeRegion])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 判断给定层级的司法行政部门是否对目标范围享有第 7 条第 1 款法定主管权。
`none` 表示层级尚未核定。 -/
@[legal_model] def hasJusticeCompetence (level : Option AdminLevel) (scope : JurisdictionScope) : FactStatus :=
  match level, scope with
  | some .stateCouncil, .nationwide => .established
  | some .stateCouncil, .localAdministrativeRegion => .negated
  | some .countyOrAboveLocal, .localAdministrativeRegion => .established
  | some .countyOrAboveLocal, .nationwide => .negated
  | some .belowCounty, _ => .negated
  | none, _ => .undetermined

@[legal_model] def art7CompetenceBinding : LegalModel (Option AdminLevel → JurisdictionScope → FactStatus) :=
  ⟨{ source := source2025Art7p1
     methods := [.literal, .systematic]
     conclusion := "国务院司法行政部门主管全国，县级以上地方人民政府司法行政部门主管本行政区域；低于县级无主管权，未核定层级保持待定。"
     scopeNote := "仅判定第 7 条第 1 款主管权；中央和国家机关各部门另依第 7 条第 2 款负责本部门本系统部署落实。"
     supporting := [⟨source2025Art7p2, .relatedProvision, "中央和国家机关各部门对本部门、本系统的总体部署与落实职责。"⟩]
     externalFacts := ["机关是否确属司法行政部门及其实际行政层级。"] },
   hasJusticeCompetence⟩

/-- 第 7 条第 1 款：低于县级对任何范围均不享有司法行政主管权。 -/
theorem art7_below_county_no_competence (scope : JurisdictionScope) :
    hasJusticeCompetence (some .belowCounty) scope = .negated := by
  cases scope <;> rfl

/-- 第 7 条第 1 款：全国主管权与本行政区域主管权按层级严格对应。 -/
theorem art7_competence_established_iff (level : Option AdminLevel) (scope : JurisdictionScope) :
    hasJusticeCompetence level scope = .established ↔
      (level = some .stateCouncil ∧ scope = .nationwide) ∨
      (level = some .countyOrAboveLocal ∧ scope = .localAdministrativeRegion) := by
  cases level with
  | none => cases scope <;> decide
  | some lv => cases lv <;> cases scope <;> decide

-- 回归：层级未核定时保持待定，不误判为否定或成立。
example : hasJusticeCompetence none .localAdministrativeRegion = .undetermined := by decide
example : hasJusticeCompetence (some .countyOrAboveLocal) .nationwide = .negated := by decide

/-! ## 三、普法提示与双项义务（第 57 条） -/

@[legal_source] def source2025Art57 : LawSource.SourceText where
  provision := LawSource.Provision.fromFamily publicityFamily .enacted2025 57 "1"
  quotation := "县级以上人民政府司法行政部门发现同级负有法治宣传教育职责的部门、单位，未依法履行法治宣传教育职责的，应当及时发出普法提示。有关部门、单位收到普法提示后，应当及时采取改进措施并反馈相关情况。"

/-- 判断县级以上人民政府司法行政部门发出普法提示的法定前提是否齐备（第 57 条前句）。
四项前提缺一不可：
1. 发出机关为县级以上人民政府司法行政部门（`issuerLevel`）；
2. 对象为同级部门或单位（`isSameLevel`）；
3. 对象负有法治宣传教育职责（`hasStatutoryDuty`）；
4. 已发现其未依法履行法治宣传教育职责（`unfulfilledDuty`）。 -/
@[legal_model] def shouldIssuePublicityPrompt
    (issuerLevel : Option AdminLevel)
    (isSameLevel hasStatutoryDuty unfulfilledDuty : FactStatus) : FactStatus :=
  let issuerOk : FactStatus := match issuerLevel with
    | some .stateCouncil | some .countyOrAboveLocal => .established
    | some .belowCounty => .negated
    | none => .undetermined
  FactStatus.all [issuerOk, isSameLevel, hasStatutoryDuty, unfulfilledDuty]

@[legal_model] def art57PromptIssuanceBinding :
    LegalModel (Option AdminLevel → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := source2025Art57
     methods := [.literal]
     conclusion := "发出普法提示须同时满足发出机关为县级以上司法行政部门、对象为同级、对象负有普法职责、以及未依法履职四项条件。"
     scopeNote := "不适用于跨级发出提示，也不适用于第 8 条第 2 款仅属鼓励支持对象而不负法定普法职责的主体。"
     externalFacts := ["发出机关层级、对象是否同级且负有法定普法职责、未依法履职事实是否查明。"] },
   shouldIssuePublicityPrompt⟩

/-- 第 57 条前句：发出普法提示成立当且仅当四项法定前提全部成立。 -/
theorem art57_prompt_established_iff
    (issuerLevel : Option AdminLevel)
    (isSameLevel hasStatutoryDuty unfulfilledDuty : FactStatus) :
    shouldIssuePublicityPrompt issuerLevel isSameLevel hasStatutoryDuty unfulfilledDuty = .established ↔
      (issuerLevel = some .stateCouncil ∨ issuerLevel = some .countyOrAboveLocal) ∧
      isSameLevel = .established ∧
      hasStatutoryDuty = .established ∧
      unfulfilledDuty = .established := by
  cases issuerLevel with
  | none =>
    simp [shouldIssuePublicityPrompt, FactStatus.all, FactStatus.and_eq_established_iff]
  | some lv =>
    cases lv <;>
      simp [shouldIssuePublicityPrompt, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 第 57 条前句：跨级发出（非同级）直接被否定，即使其他前提均成立。 -/
theorem art57_cross_level_prompt_negated
    (issuerLevel : Option AdminLevel) (hasStatutoryDuty unfulfilledDuty : FactStatus) :
    shouldIssuePublicityPrompt issuerLevel .negated hasStatutoryDuty unfulfilledDuty = .negated := by
  cases issuerLevel with
  | none => rfl
  | some lv => cases lv <;> rfl

/-- 第 57 条后句明列的收到普法提示后的两项法定义务。 -/
@[legal_model, legal_action] inductive PromptDuty where
  | takeImprovementMeasures
  | feedbackStatus
  deriving DecidableEq, Repr

@[legal_model] def promptDuties : LegalModel (List PromptDuty) :=
  ⟨{ source := source2025Art57
     methods := [.literal]
     conclusion := "收到普法提示的有关部门、单位负有及时采取改进措施和反馈相关情况两项并列义务。"
     scopeNote := "仅限已收到合法发出的普法提示之情形。" },
   [.takeImprovementMeasures, .feedbackStatus]⟩

@[legal_model] def promptDutiesMapping : LegalModel.EnumerationMapping promptDuties :=
  { entries := [("采取改进措施", [.takeImprovementMeasures]),
                ("反馈相关情况", [.feedbackStatus])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def promptDutyActionConcepts : LegalModel (PromptDuty → List Action) :=
  ⟨promptDuties.reading,
   fun
   | .takeImprovementMeasures => [.takeMeasure]
   | .feedbackStatus => [.report]⟩

/-- 判定收到普法提示后的义务履行是否存在违背（第 57 条后句）。
未及时采取改进措施或未反馈相关情况，均构成对第 57 条后句义务的违背。 -/
@[legal_model] def breachedArt57PromptDuty
    (receivedPrompt failedTimelyImprovement failedFeedback : Bool) : Bool :=
  receivedPrompt && (failedTimelyImprovement || failedFeedback)

@[legal_model] def art57DutyBreachBinding : LegalModel (Bool → Bool → Bool → Bool) :=
  ⟨{ source := source2025Art57
     methods := [.literal]
     conclusion := "第 57 条后句以‘并’连接采取改进措施与反馈相关情况，缺任一项均违背该条义务。"
     scopeNote := "此处仅判定第 57 条义务违背，与第 59 条第 2 款是否触发法定处罚分置核验。"
     externalFacts := ["是否已收到普法提示、是否及时采取改进措施、是否反馈相关情况。"] },
   breachedArt57PromptDuty⟩

-- 回归：任一前提未核定（且无否定前提）时普法提示保持待定。
example : shouldIssuePublicityPrompt (some .countyOrAboveLocal) .established .established .undetermined = .undetermined := by decide
example : shouldIssuePublicityPrompt (some .belowCounty) .established .established .established = .negated := by decide

/-! ## 四、人大常委会监督方式与政府报告（第 58 条） -/

@[legal_source] def source2025Art58p1 : LawSource.SourceText where
  provision := LawSource.Provision.fromFamily publicityFamily .enacted2025 58 "1"
  quotation := "各级人民代表大会常务委员会应当通过听取和审议专项工作报告、执法检查、专题询问、专题调研等方式，加强对法治宣传教育工作的监督。"

@[legal_source] def source2025Art58p2 : LawSource.SourceText where
  provision := LawSource.Provision.fromFamily publicityFamily .enacted2025 58 "2"
  quotation := "县级以上人民政府应当向本级人民代表大会常务委员会报告法治宣传教育工作情况，依法接受监督。"

/-- 第 58 条第 1 款明列的各级人大常委会四种法定监督方式。 -/
@[legal_model, legal_action] inductive NpcSupervisionMethod where
  | hearAndDeliberateReport
  | lawEnforcementInspection
  | specialInquiry
  | specialResearch
  deriving DecidableEq, Repr

@[legal_model] def npcSupervisionMethods : LegalModel (List NpcSupervisionMethod) :=
  ⟨{ source := source2025Art58p1
     methods := [.literal]
     conclusion := "各级人大常委会通过听取和审议专项工作报告、执法检查、专题询问、专题调研等方式加强监督；原文含‘等方式’，不排除监督法规定的其他法定监督方式。"
     scopeNote := "本列表仅刻画第 58 条第 1 款明列的四种方式，不将‘等方式’封闭化。" },
   [.hearAndDeliberateReport, .lawEnforcementInspection, .specialInquiry, .specialResearch]⟩

@[legal_model] def npcSupervisionMethodsMapping : LegalModel.EnumerationMapping npcSupervisionMethods :=
  { entries := [("听取和审议专项工作报告", [.hearAndDeliberateReport]),
                ("执法检查", [.lawEnforcementInspection]),
                ("专题询问", [.specialInquiry]),
                ("专题调研", [.specialResearch])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def npcSupervisionActionConcepts :
    LegalModel (NpcSupervisionMethod → List Action) :=
  ⟨npcSupervisionMethods.reading,
   fun
   | .hearAndDeliberateReport => [.hear, .deliberate]
   | .lawEnforcementInspection => [.supervise]
   | .specialInquiry => [.supervise]
   | .specialResearch => [.research]⟩

/-- 第 58 条第 2 款：县级以上人民政府向本级人大常委会报告法治宣传教育工作情况的义务。 -/
@[legal_model] def mustReportToSameLevelStandingCommittee (govLevel : Option AdminLevel) : FactStatus :=
  match govLevel with
  | some .stateCouncil | some .countyOrAboveLocal => .established
  | some .belowCounty => .negated
  | none => .undetermined

@[legal_model] def art58GovReportBinding : LegalModel (Option AdminLevel → FactStatus) :=
  ⟨{ source := source2025Art58p2
     methods := [.literal, .systematic]
     conclusion := "县级以上人民政府（含国务院及县级以上地方人民政府）应当向本级人大常委会报告法治宣传教育工作情况；乡镇人民政府无本级人大常委会，不适用本款。"
     scopeNote := "仅判定第 58 条第 2 款报告义务，不替代监督法关于专项工作报告议程的具体程序。"
     externalFacts := ["主体是否为人民政府及其行政层级。"] },
   mustReportToSameLevelStandingCommittee⟩

/-- 第 58 条第 2 款：县级以上人民政府负有报告义务，低于县级为否定。 -/
theorem art58_gov_report_established_iff (govLevel : Option AdminLevel) :
    mustReportToSameLevelStandingCommittee govLevel = .established ↔
      govLevel = some .stateCouncil ∨ govLevel = some .countyOrAboveLocal := by
  cases govLevel with
  | none => decide
  | some lv => cases lv <;> decide

/-! ## 五、法律责任阶梯、处置主体与规范留白（第 59—62 条） -/

@[legal_source] def source2025Art59p1 : LawSource.SourceText where
  provision := LawSource.Provision.fromFamily publicityFamily .enacted2025 59 "1"
  quotation := "县级以上人民政府司法行政部门未依法履行法治宣传教育工作职责的，由本级人民政府或者上级司法行政部门责令限期改正；逾期未改正的，予以通报批评；情节严重的，对负有责任的领导人员和直接责任人员依法给予处分。"

@[legal_source] def source2025Art59p2 : LawSource.SourceText where
  provision := LawSource.Provision.fromFamily publicityFamily .enacted2025 59 "2"
  quotation := "有关部门、单位收到普法提示后，未及时采取改进措施的，予以通报批评；情节严重的，对负有责任的领导人员和直接责任人员依法给予处分。"

@[legal_source] def source2025Art60 : LawSource.SourceText where
  provision := LawSource.Provision.fromFamily publicityFamily .enacted2025 60 "1"
  quotation := "违反法治宣传教育经费管理规定的，由有关主管部门责令限期改正；情节严重的，对负有责任的领导人员和直接责任人员依法给予处分。"

@[legal_source] def source2025Art61 : LawSource.SourceText where
  provision := LawSource.Provision.fromFamily publicityFamily .enacted2025 61 "1"
  quotation := "侵占、破坏法治宣传教育设施，损毁展品、器材的，由有关主管部门责令限期改正，并给予批评教育。"

@[legal_source] def source2025Art62 : LawSource.SourceText where
  provision := LawSource.Provision.fromFamily publicityFamily .enacted2025 62 "1"
  quotation := "违反本法规定开展法治宣传教育，造成不良社会影响的，由有关主管部门予以制止，并给予批评教育。"

/-- 第 59—62 条明列的五类行政与纪律处置措施。 -/
@[legal_model, legal_action] inductive SanctionMeasure where
  | orderRectification
  | circulateCriticism
  | disciplinarySanction
  | criticismEducation
  | orderStop
  deriving DecidableEq, Repr

/-- 第 59—62 条明列的法定处置机关类别。 -/
@[legal_model, legal_non_action] inductive SanctionAuthority where
  | sameLevelGov
  | higherJusticeDept
  | competentDept
  deriving DecidableEq, Repr

@[legal_model] def art59p1Measures : LegalModel (List SanctionMeasure) :=
  ⟨{ source := source2025Art59p1
     methods := [.literal]
     conclusion := "第 59 条第 1 款规定责令限期改正、通报批评、依法给予处分三档措施。"
     scopeNote := "仅限本款所列三档措施，不含治安管理处罚或刑事责任。" },
   [.orderRectification, .circulateCriticism, .disciplinarySanction]⟩

@[legal_model] def art59p1MeasuresMapping : LegalModel.EnumerationMapping art59p1Measures :=
  { entries := [("责令限期改正", [.orderRectification]),
                ("通报批评", [.circulateCriticism]),
                ("依法给予处分", [.disciplinarySanction])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def art61Measures : LegalModel (List SanctionMeasure) :=
  ⟨{ source := source2025Art61
     methods := [.literal]
     conclusion := "第 61 条并用责令限期改正与给予批评教育两项措施。"
     scopeNote := "不排除依第 63 条另行承担民事、治安或刑事责任。" },
   [.orderRectification, .criticismEducation]⟩

@[legal_model] def art61MeasuresMapping : LegalModel.EnumerationMapping art61Measures :=
  { entries := [("责令限期改正", [.orderRectification]),
                ("给予批评教育", [.criticismEducation])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def art62Measures : LegalModel (List SanctionMeasure) :=
  ⟨{ source := source2025Art62
     methods := [.literal]
     conclusion := "第 62 条并用予以制止与给予批评教育两项措施。"
     scopeNote := "须以造成不良社会影响为要件。" },
   [.orderStop, .criticismEducation]⟩

@[legal_model] def art62MeasuresMapping : LegalModel.EnumerationMapping art62Measures :=
  { entries := [("予以制止", [.orderStop]),
                ("给予批评教育", [.criticismEducation])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def sanctionMeasureActionConcepts :
    LegalModel (SanctionMeasure → List Action) :=
  ⟨{ source := source2025Art59p1
     methods := [.literal, .systematic]
     conclusion := "将第 59—62 条五类处置措施映射到跨专题抽象动作概念，不改变各自适用条件与处置机关。"
     scopeNote := "仅提供动作词义成分，不赋予任何机关未明示权限。"
     supporting := [⟨source2025Art61, .relatedProvision, "第 61 条责令限期改正与给予批评教育。"⟩,
                    ⟨source2025Art62, .relatedProvision, "第 62 条予以制止与给予批评教育。"⟩] },
   fun
   | .orderRectification => [.takeMeasure]
   | .circulateCriticism => [.discipline]
   | .disciplinarySanction => [.discipline]
   | .criticismEducation => [.discipline]
   | .orderStop => [.takeMeasure]⟩

@[legal_model] def art59p1Authorities : LegalModel (List SanctionAuthority) :=
  ⟨{ source := source2025Art59p1
     methods := [.literal]
     conclusion := "第 59 条第 1 款的处置机关为本级人民政府或者上级司法行政部门。"
     scopeNote := "两者为选择关系（‘或者’）。" },
   [.sameLevelGov, .higherJusticeDept]⟩

@[legal_model] def art59p1AuthoritiesMapping : LegalModel.EnumerationMapping art59p1Authorities :=
  { entries := [("本级人民政府", [.sameLevelGov]),
                ("上级司法行政部门", [.higherJusticeDept])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def art60Authorities : LegalModel (List SanctionAuthority) :=
  ⟨{ source := source2025Art60
     methods := [.literal]
     conclusion := "第 60、61、62 条均指向有关主管部门。"
     scopeNote := "具体主管部门依财政、设施管理及行业监管职责另行确定。"
     supporting := [⟨source2025Art61, .relatedProvision, "第 61 条由有关主管部门处置。"⟩,
                    ⟨source2025Art62, .relatedProvision, "第 62 条由有关主管部门处置。"⟩] },
   [.competentDept]⟩

@[legal_model] def art60AuthoritiesMapping : LegalModel.EnumerationMapping art60Authorities :=
  { entries := [("有关主管部门", [.competentDept])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 59 条第 1 款“情节严重”触发处分是否以“逾期未改正”为前提的两种候选解释读法。
按反隐藏冲突铁律并列保留，交由法学复核定性。 -/
@[legal_auxiliary "候选解释标签：区分第59条第1款‘情节严重’是否以‘逾期未改正’为前提，非条文直接明列实体"]
inductive SeriousTierReading where
  | independentOfOverdue
  | requiresOverdue
  deriving DecidableEq, Repr

/-- 第 59 条第 1 款：县级以上人民政府司法行政部门未依法履行职责的责任阶梯。 -/
@[legal_model] def evalArt59p1 (reading : SeriousTierReading)
    (breach overdue serious : Bool) : List SanctionMeasure :=
  if !breach then []
  else
    let base := [SanctionMeasure.orderRectification]
    let withCrit := if overdue then base ++ [.circulateCriticism] else base
    let triggerDisc := match reading with
      | .independentOfOverdue => serious
      | .requiresOverdue => overdue && serious
    if triggerDisc then withCrit ++ [.disciplinarySanction] else withCrit

@[legal_model] def art59p1Binding :
    LegalModel (SeriousTierReading → Bool → Bool → Bool → List SanctionMeasure) :=
  ⟨{ source := source2025Art59p1
     methods := [.literal, .systematic]
     conclusion := "未依法履职必触发责令限期改正；逾期未改正叠加通报批评；情节严重是否须以逾期未改正为前提，以两种候选读法并列呈现。"
     scopeNote := "仅适用于县级以上人民政府司法行政部门；处分对象为负有责任的领导人员和直接责任人员。"
     assumptions := ["未依法履职为后续各档责任的共同前提。"]
     externalFacts := ["未依法履职、责令限期改正后逾期未改正、情节严重三项事实。"] },
   evalArt59p1⟩

/-- 反隐藏冲突证明（第 59 条第 1 款）：当未依法履职且情节严重但尚未逾期未改正时，
并列独立读法与递进前提读法在是否触发“依法给予处分”上产生直接分歧。 -/
theorem art59p1_serious_reading_divergence :
    evalArt59p1 .independentOfOverdue true false true ≠
      evalArt59p1 .requiresOverdue true false true := by
  decide

/-- 第 59 条第 1 款：未发生违背职责时，两种读法下均不触发任何责任措施。 -/
theorem art59p1_no_breach_empty (reading : SeriousTierReading) (overdue serious : Bool) :
    evalArt59p1 reading false overdue serious = [] := by
  rfl

/-- 第 59 条第 2 款：收到普法提示的部门、单位未及时采取改进措施时的法定责任。
注意：条文仅以 `failedTimelyImprovement` 为触发条件，未将第 57 条的 `failedFeedback` 列入罚则。 -/
@[legal_model] def evalArt59p2
    (receivedPrompt failedTimelyImprovement serious : Bool) : List SanctionMeasure :=
  if !(receivedPrompt && failedTimelyImprovement) then []
  else if serious then [.circulateCriticism, .disciplinarySanction]
  else [.circulateCriticism]

/-- 第 59 条第 2 款的法定处置主体：`none` 如实记录条文原文未明示通报批评的作出机关（`interpretiveGap`）。 -/
@[legal_model] def art59p2Authority : Option (List SanctionAuthority) := none

@[legal_model] def art59p2Binding :
    LegalModel ((Bool → Bool → Bool → List SanctionMeasure) × Option (List SanctionAuthority)) :=
  ⟨{ source := source2025Art59p2
     methods := [.literal, .systematic]
     conclusion := "收到普法提示后未及时采取改进措施，直接予以通报批评（不再另设责令限期改正缓冲）；情节严重的叠加处分。条文未明示通报批评作出主体，且未对‘已改进但未反馈’配置罚则。"
     scopeNote := "处置主体归属（同级司法行政部门、本级政府或上级主管部门）须由配套实施细则或有权解释明确。"
     supporting := [⟨source2025Art57, .relatedProvision, "第 57 条同时规定采取改进措施与反馈相关情况两项义务。"⟩]
     externalFacts := ["是否收到普法提示、是否及时采取改进措施、是否情节严重。"] },
   (evalArt59p2, art59p2Authority)⟩

/-- 第 57 条与第 59 条第 2 款衔接留白证明：收到普法提示后已及时采取改进措施、但未反馈相关情况时，
构成对第 57 条后句义务的违背，但第 59 条第 2 款未规定任何法律责任措施。 -/
theorem art57_art59p2_feedback_gap (serious : Bool) :
    breachedArt57PromptDuty true false true = true ∧
    evalArt59p2 true false serious = [] := by
  cases serious <;> decide

/-- 第 59 条第 2 款处置主体未明示证明：与第 59 条第 1 款（本级政府/上级司法行政部门）及第 60—62 条（有关主管部门）不同，
第 59 条第 2 款原文未写明通报批评的作出机关。 -/
theorem art59p2_authority_unspecified :
    art59p2Authority = none ∧
    art59p1Authorities.expected ≠ [] ∧
    art60Authorities.expected ≠ [] := by
  decide

/-- 第 60 条：违反法治宣传教育经费管理规定的两级责任（无通报批评中间档）。 -/
@[legal_model] def evalArt60 (fundingViolation serious : Bool) : List SanctionMeasure :=
  if !fundingViolation then []
  else if serious then [.orderRectification, .disciplinarySanction]
  else [.orderRectification]

@[legal_model] def art60Binding : LegalModel (Bool → Bool → List SanctionMeasure) :=
  ⟨{ source := source2025Art60
     methods := [.literal]
     conclusion := "违反经费管理规定由有关主管部门责令限期改正；情节严重的对负有责任的领导人员和直接责任人员依法给予处分；条文未设通报批评中间档。"
     scopeNote := "不替代预算法、财政违法行为处罚处分条例等其他法律责任。"
     externalFacts := ["是否违反法治宣传教育经费管理规定、是否情节严重。"] },
   evalArt60⟩

/-- 第 60 条结构性质：无论是否情节严重，第 60 条均不包含“通报批评”档次。 -/
theorem art60_no_circulate_criticism_tier (fundingViolation serious : Bool) :
    SanctionMeasure.circulateCriticism ∉ evalArt60 fundingViolation serious := by
  cases fundingViolation <;> cases serious <;> decide

/-- 第 61 条：侵占、破坏法治宣传教育设施或损毁展品、器材的直接并用措施。 -/
@[legal_model] def evalArt61 (encroachOrDestroyFacility damageExhibitsOrEquipment : Bool) :
    List SanctionMeasure :=
  if encroachOrDestroyFacility || damageExhibitsOrEquipment then
    [.orderRectification, .criticismEducation]
  else []

@[legal_model] def art61Binding : LegalModel (Bool → Bool → List SanctionMeasure) :=
  ⟨{ source := source2025Art61
     methods := [.literal]
     conclusion := "侵占、破坏法治宣传教育设施或损毁展品、器材之一的，即由有关主管部门责令限期改正并给予批评教育，不以造成不良社会影响或情节严重为前提。"
     scopeNote := "造成损害、违反治安管理或构成犯罪的，另依第 63 条衔接。"
     externalFacts := ["是否存在侵占、破坏设施或损毁展品、器材的行为。"] },
   evalArt61⟩

/-- 第 61 条全称性质：两类侵害行为具备其一即同时触发责令限期改正与批评教育。 -/
theorem art61_triggers_both_measures_iff (facility exhibits : Bool) :
    evalArt61 facility exhibits = [.orderRectification, .criticismEducation] ↔
      facility = true ∨ exhibits = true := by
  cases facility <;> cases exhibits <;> decide

/-- 第 62 条：违反本法规定开展法治宣传教育并造成不良社会影响的处置措施。 -/
@[legal_model] def evalArt62 (violatedLaw causedAdverseImpact : Bool) : List SanctionMeasure :=
  if violatedLaw && causedAdverseImpact then
    [.orderStop, .criticismEducation]
  else []

@[legal_model] def art62Binding : LegalModel (Bool → Bool → List SanctionMeasure) :=
  ⟨{ source := source2025Art62
     methods := [.literal]
     conclusion := "违反本法规定开展法治宣传教育且造成不良社会影响的，由有关主管部门予以制止并给予批评教育；未造成不良社会影响的，不触发本条措施。"
     scopeNote := "‘不良社会影响’的裁量标准需结合个案与配套规范认定。"
     externalFacts := ["是否违反本法规定开展法治宣传教育、是否造成不良社会影响。"] },
   evalArt62⟩

/-- 第 62 条全称性质：必须同时具备违法开展与造成不良社会影响两项要件，且首项措施为予以制止而非责令限期改正。 -/
theorem art62_requires_adverse_impact (violatedLaw causedAdverseImpact : Bool) :
    evalArt62 violatedLaw causedAdverseImpact = [.orderStop, .criticismEducation] ↔
      violatedLaw = true ∧ causedAdverseImpact = true := by
  cases violatedLaw <;> cases causedAdverseImpact <;> decide

-- 回归：第 62 条仅违法但未造成不良社会影响时不触发；第 61 条任一侵害行为即触发。
example : evalArt62 true false = [] := by decide
example : evalArt61 false true = [.orderRectification, .criticismEducation] := by decide

/-! ## 六、民/行/刑三轨责任衔接与军队武警特别适用（第 63、64 条） -/

@[legal_source] def source2025Art63 : LawSource.SourceText where
  provision := LawSource.Provision.fromFamily publicityFamily .enacted2025 63 "1"
  quotation := "违反本法规定，造成他人损害的，依法承担民事责任；构成违反治安管理行为的，依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。"

/-- 第 63 条列出的三类候选转致入口，均待核验。 -/
@[legal_model, legal_non_action] inductive ExternalLiabilityTrack where
  | civilLiability
  | publicSecurityPenalty
  | criminalLiability
  deriving DecidableEq, Repr

@[legal_model] def statutoryExternalTracks : LegalModel (List ExternalLiabilityTrack) :=
  ⟨{ source := source2025Art63
     methods := [.literal]
     conclusion := "第 63 条明列民事责任、治安管理处罚、刑事责任三类候选转致入口。"
     scopeNote := "具体构成要件与责任形式分别依民法典、治安管理处罚法、刑法等另行核验。" },
   [.civilLiability, .publicSecurityPenalty, .criminalLiability]⟩

@[legal_model] def statutoryExternalTracksMapping : LegalModel.EnumerationMapping statutoryExternalTracks :=
  { entries := [("民事责任", [.civilLiability]),
                ("治安管理处罚", [.publicSecurityPenalty]),
                ("刑事责任", [.criminalLiability])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 63 条仅列出待核责任路径。治安与刑事入口同时列入时，须先区分同一行为与数个行为。 -/
@[legal_model] def evalArt63 (violatedLaw causedHarm publicSecurityOffense crime : Bool) :
    List ExternalLiabilityTrack :=
  if !violatedLaw then []
  else
    (if causedHarm then [.civilLiability] else []) ++
    (if publicSecurityOffense then [.publicSecurityPenalty] else []) ++
    (if crime then [.criminalLiability] else [])

@[legal_model] def art63Binding : LegalModel (Bool → Bool → Bool → Bool → List ExternalLiabilityTrack) :=
  ⟨{ source := source2025Art63
     methods := [.literal]
     conclusion := "给定违反本法的前提，按损害、治安、犯罪三项输入分别列出待核的民事、治安、刑事转致入口。"
     scopeNote := "同一行为须依适用版本核对治安处罚与刑事追责的分流，数个行为须逐一核验。入口并列不证明责任成立或可并处。"
     externalFacts := ["是否违反本法规定、是否造成他人损害、是否构成违反治安管理行为、是否构成犯罪。"] },
   evalArt63⟩

/-- 第 63 条全称性质：每个候选入口列入清单当且仅当违反本法及相应筛查条件均取真。 -/
theorem art63_candidate_membership_iff
    (violatedLaw causedHarm publicSecurityOffense crime : Bool) :
    (ExternalLiabilityTrack.civilLiability ∈ evalArt63 violatedLaw causedHarm publicSecurityOffense crime ↔
      violatedLaw = true ∧ causedHarm = true) ∧
    (ExternalLiabilityTrack.publicSecurityPenalty ∈ evalArt63 violatedLaw causedHarm publicSecurityOffense crime ↔
      violatedLaw = true ∧ publicSecurityOffense = true) ∧
    (ExternalLiabilityTrack.criminalLiability ∈ evalArt63 violatedLaw causedHarm publicSecurityOffense crime ↔
      violatedLaw = true ∧ crime = true) := by
  cases violatedLaw <;> cases causedHarm <;> cases publicSecurityOffense <;> cases crime <;> decide

@[legal_source] def source2025Art64 : LawSource.SourceText where
  provision := LawSource.Provision.fromFamily publicityFamily .enacted2025 64 "1"
  quotation := "中国人民解放军、中国人民武装警察部队依照本法和中央军事委员会的有关规定开展法治宣传教育工作。"

/-- 第 64 条明列的两类武装力量适用主体。 -/
@[legal_model, legal_non_action] inductive ArmedForceBranch where
  | pla
  | pap
  deriving DecidableEq, Repr

@[legal_model] def armedForceBranches : LegalModel (List ArmedForceBranch) :=
  ⟨{ source := source2025Art64
     methods := [.literal]
     conclusion := "中国人民解放军与中国人民武装警察部队共同适用第 64 条的特别衔接规范。"
     scopeNote := "仅限本条明列两类主体。" },
   [.pla, .pap]⟩

@[legal_model] def armedForceBranchesMapping : LegalModel.EnumerationMapping armedForceBranches :=
  { entries := [("中国人民解放军", [.pla]),
                ("中国人民武装警察部队", [.pap])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 复用第 64 条原文映射中的解放军身份，武警部队保留独立枚举值。 -/
@[legal_model, legal_organization_use] def armedForceBranchRefs : OrganizationReferences armedForceBranchesMapping :=
  ⟨fun branch => match branch with
    | .pla => some (.organization CnLaw.Semantics.Constitution.StateInstitutions.peoplesLiberationArmyId)
    | .pap => none⟩

/-- 第 64 条适用规范依据：同时依照本法和中央军事委员会的有关规定。 -/
@[legal_model, legal_non_action] inductive ArmedForcesBasis where
  | thisLaw
  | cmcRegulations
  deriving DecidableEq, Repr

@[legal_model] def armedForcesBases : LegalModel (List ArmedForcesBasis) :=
  ⟨{ source := source2025Art64
     methods := [.literal]
     conclusion := "军队和武警部队同时依照本法和中央军事委员会的有关规定开展法治宣传教育工作。"
     scopeNote := "不自动推定地方司法行政部门对军队、武警部队享有第 57 条普法提示或第 59 条处分权。" },
   [.thisLaw, .cmcRegulations]⟩

@[legal_model] def armedForcesBasesMapping : LegalModel.EnumerationMapping armedForcesBases :=
  { entries := [("本法", [.thisLaw]),
                ("中央军事委员会的有关规定", [.cmcRegulations])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 64 条：判定军队与武警部队开展法治宣传教育工作的双重规范依据。 -/
@[legal_model] def governingBasesForArmedForces (_branch : ArmedForceBranch) : List ArmedForcesBasis :=
  [.thisLaw, .cmcRegulations]

@[legal_model] def art64Binding : LegalModel (ArmedForceBranch → List ArmedForcesBasis) :=
  ⟨{ source := source2025Art64
     methods := [.literal]
     conclusion := "解放军和武警部队均须同时依照本法和中央军委有关规定开展工作。"
     scopeNote := "中央军委具体规定须另查军内规范文本。" },
   governingBasesForArmedForces⟩

/-- 第 64 条全称性质：解放军与武警部队均适用“本法 + 中央军委有关规定”双重规范依据。 -/
theorem art64_armed_forces_dual_basis (branch : ArmedForceBranch) :
    governingBasesForArmedForces branch = [.thisLaw, .cmcRegulations] := by
  cases branch <;> rfl

-- 回归：第 63 条未违反本法时候选清单为空；全真时保留三个待核入口，仍须核对刑行衔接。
example : evalArt63 false true true true = [] := by decide
example : evalArt63 true true true true = [.civilLiability, .publicSecurityPenalty, .criminalLiability] := by decide

end CnLaw.Semantics.Constitutional.LegalPublicity
