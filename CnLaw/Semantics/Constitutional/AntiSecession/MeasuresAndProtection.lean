import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《反分裂国家法》核心措施、触发条件、决定实施权限与保护义务（第5–10条）

正式法名：《反分裂国家法》（全国目录编号 `cn_02_037`）。
版本与施行：2005年3月14日第十届全国人民代表大会第三次会议通过，中华人民共和国主席令第三十四号公布，自2005年3月14日起施行。

## 已建模条款与阅读导航
1. **第10条**：施行日期边界（2005年3月14日）。
2. **第5条第3款**：和平统一后台湾实行不同于大陆的制度与高度自治的许可前提。
3. **第6条第1款、第7条第2款**：维护台海和平稳定、发展两岸关系的五类明列措施（含开放兜底）与两岸平等协商谈判的六类明列事项（含开放兜底）。
4. **第8条第1款、第2款**：采取非和平方式及其他必要措施的三项择一触发条件、国务院与中央军事委员会的决定和组织实施权限、向全国人民代表大会常务委员会及时报告义务，以及「国务院、中央军事委员会」顿号在合取（共同决定）与析取（分工/择一决定）两种候选读法下的显性分歧证明。
5. **第6条第2款、第9条**：平时依法保护台湾同胞权益，以及非和平方式组织实施期间对台湾平民、在台湾的外国人与中国其他地区台湾同胞的区分保护标准与地域边界。

## 共用计算口径与模型边界
- 事实与有权机关认定统一采用 `CnLaw.Organization.FactStatus`（三值强 Kleene 逻辑：`established` / `negated` / `undetermined`），未核定事实永不静默塌缩为布尔否定或肯定。
- 本模块仅核验《反分裂国家法》上述条款的法定文本条件、明列范围与程序结构，不预断具体历史或现实事实的认定，不替代宪法第62条、第67条、第89条关于战争状态与紧急状态的体系协调判断。
-/

namespace CnLaw.Semantics.Constitutional.AntiSecession

open CnLaw CnLaw.Organization

/-! ## 一、第10条：施行日期边界 -/

@[legal_source] def art10Source : LawSource.SourceText where
  provision := ⟨.registered "cn_02_037", "2005-03-14", 10, "1"⟩
  quotation := "本法自公布之日起施行。"

/-- 《反分裂国家法》由中华人民共和国主席令第三十四号于2005年3月14日公布并自同日起施行。 -/
@[legal_model] def effectiveDay : DatedReference.Day := 20050314

/-- 按公历 `YYYYMMDD` 日期判定《反分裂国家法》是否已届施行日。 -/
@[legal_model] def isStatuteInForceOn (day : DatedReference.Day) : Bool :=
  decide (effectiveDay ≤ day)

@[legal_model] def effectiveDateModel : LegalModel (DatedReference.Day → Bool) :=
  ⟨{ source := art10Source
     methods := [.literal, .historical]
     conclusion := "本法自2005年3月14日公布之日起施行，当日及之后处于施行期间，此前尚未施行。"
     scopeNote := "仅判定文本施行起点，不涉及后续修法、废止或具体事项溯及力。"
     assumptions := ["日期以 YYYYMMDD 整数表示，施行当日计入有效区间。"]
     externalFacts := ["主席令第三十四号公布日为2005年3月14日。"] },
   isStatuteInForceOn⟩

/-- 第10条施行边界充要条件：当且仅当查询日不早于2005年3月14日时本法处于施行状态。 -/
theorem statute_in_force_iff (day : DatedReference.Day) :
    isStatuteInForceOn day = true ↔ 20050314 ≤ day := by
  unfold isStatuteInForceOn effectiveDay
  exact decide_eq_true_iff

/-- 2005年3月14日公布前，本法尚未施行。 -/
theorem statute_not_in_force_before_promulgation (day : DatedReference.Day) (h : day < 20050314) :
    isStatuteInForceOn day = false := by
  simp [isStatuteInForceOn, effectiveDay, Nat.not_le.mpr h]

example : isStatuteInForceOn 20050313 = false ∧
    isStatuteInForceOn 20050314 = true ∧
    isStatuteInForceOn 20050315 = true := by decide

/-! ## 二、第5条第3款：和平统一后的制度安排许可前提 -/

@[legal_source] def art5p3Source : LawSource.SourceText where
  provision := ⟨.registered "cn_02_037", "2005-03-14", 5, "3"⟩
  quotation := "国家和平统一后，台湾可以实行不同于大陆的制度，高度自治。"

/-- 核验第5条第3款适用前提所需的两项外部事实状态：是否已实现国家统一、是否以和平方式实现。 -/
@[legal_model] structure PostReunificationFacts where
  reunified : FactStatus
  peacefulManner : FactStatus
  deriving DecidableEq

/-- 判定第5条第3款「可以实行不同于大陆的制度，高度自治」的法定前提是否成立。 -/
@[legal_model] def postPeacefulAutonomyPermitted (f : PostReunificationFacts) : FactStatus :=
  FactStatus.and f.reunified f.peacefulManner

@[legal_model] def postPeacefulAutonomyModel : LegalModel (PostReunificationFacts → FactStatus) :=
  ⟨{ source := art5p3Source
     methods := [.literal]
     conclusion := "第5条第3款以国家已实现统一且以和平方式实现为合取前提，法律效果为「可以」实行不同于大陆的制度、高度自治。"
     scopeNote := "仅刻画本款许可性前提；不将「可以」强行读作强制义务，亦不从本款反推非和平方式统一后的制度安排。"
     externalFacts := ["国家是否已实现统一以及统一方式是否属于和平方式。"] },
   postPeacefulAutonomyPermitted⟩

/-- 第5条第3款前提成立当且仅当统一事实与和平方式两项均经确认成立。 -/
theorem post_peaceful_autonomy_iff (f : PostReunificationFacts) :
    postPeacefulAutonomyPermitted f = .established ↔
      f.reunified = .established ∧ f.peacefulManner = .established := by
  exact FactStatus.and_eq_established_iff f.reunified f.peacefulManner

/-- 若已确认并非以和平方式实现统一，则不落入第5条第3款明文前提（其他制度安排须另行依据）。 -/
theorem post_peaceful_autonomy_negated_if_nonpeaceful (f : PostReunificationFacts)
    (h : f.peacefulManner = .negated) :
    postPeacefulAutonomyPermitted f = .negated := by
  cases hr : f.reunified <;> simp [postPeacefulAutonomyPermitted, FactStatus.and, hr, h]

/-- 统一事实虽已确认但和平方式属性未决时，保持 `undetermined` 而非静默否定或放行。 -/
theorem post_peaceful_autonomy_undetermined_if_manner_unknown (f : PostReunificationFacts)
    (hr : f.reunified = .established) (hp : f.peacefulManner = .undetermined) :
    postPeacefulAutonomyPermitted f = .undetermined := by
  simp [postPeacefulAutonomyPermitted, FactStatus.and, hr, hp]

example : postPeacefulAutonomyPermitted ⟨.established, .established⟩ = .established ∧
    postPeacefulAutonomyPermitted ⟨.established, .negated⟩ = .negated ∧
    postPeacefulAutonomyPermitted ⟨.established, .undetermined⟩ = .undetermined := by decide

/-! ## 三、第6条第1款与第7条第2款：明列措施与协商谈判事项 -/

@[legal_source] def art6p1Source : LawSource.SourceText where
  provision := ⟨.registered "cn_02_037", "2005-03-14", 6, "1"⟩
  quotation := "国家采取下列措施，维护台湾海峡地区和平稳定，发展两岸关系：\n\n（一）鼓励和推动两岸人员往来，增进了解，增强互信；\n\n（二）鼓励和推动两岸经济交流与合作，直接通邮通航通商，密切两岸经济关系，互利互惠；\n\n（三）鼓励和推动两岸教育、科技、文化、卫生、体育交流，共同弘扬中华文化的优秀传统；\n\n（四）鼓励和推动两岸共同打击犯罪；\n\n（五）鼓励和推动有利于维护台湾海峡地区和平稳定、发展两岸关系的其他活动。"

/-- 第6条第1款明列的五类维护台海和平稳定、发展两岸关系措施（第（五）项为开放兜底）。 -/
@[legal_model, legal_non_action] inductive PeacefulMeasure where
  | personnelExchange
  | economicCooperation
  | culturalScienceExchange
  | jointCrimeCombat
  | otherPeacefulActivities
  deriving DecidableEq

/-- 第6条第1款第（一）至（五）项完整措施列表。 -/
@[legal_model] def statutoryPeacefulMeasures : List PeacefulMeasure :=
  [.personnelExchange, .economicCooperation, .culturalScienceExchange,
   .jointCrimeCombat, .otherPeacefulActivities]

@[legal_model] def peacefulMeasuresModel : LegalModel (List PeacefulMeasure) :=
  ⟨{ source := art6p1Source
     methods := [.literal]
     conclusion := "第6条第1款以五项结构列举国家采取的和平发展措施，其中第（五）项为开放兜底条款。"
     scopeNote := "仅表达本款明列类别结构，不自动认定具体个案活动满足第（五）项「有利于维护台湾海峡地区和平稳定、发展两岸关系」的实质评价。" },
   statutoryPeacefulMeasures⟩

@[legal_model] def peacefulMeasuresMapping : LegalModel.EnumerationMapping peacefulMeasuresModel :=
  { entries :=
      [("鼓励和推动两岸人员往来，增进了解，增强互信", [.personnelExchange]),
       ("鼓励和推动两岸经济交流与合作，直接通邮通航通商，密切两岸经济关系，互利互惠", [.economicCooperation]),
       ("鼓励和推动两岸教育、科技、文化、卫生、体育交流，共同弘扬中华文化的优秀传统", [.culturalScienceExchange]),
       ("鼓励和推动两岸共同打击犯罪", [.jointCrimeCombat]),
       ("鼓励和推动有利于维护台湾海峡地区和平稳定、发展两岸关系的其他活动", [.otherPeacefulActivities])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 识别第6条第1款中需要外部实质评价的开放兜底项（第（五）项）。 -/
@[legal_model] def isOpenCatchAllMeasure : PeacefulMeasure → Bool
  | .otherPeacefulActivities => true
  | _ => false

@[legal_model] def openCatchAllMeasureModel : LegalModel (PeacefulMeasure → Bool) :=
  ⟨{ source := art6p1Source
     methods := [.literal]
     conclusion := "仅第（五）项「其他活动」属于开放兜底项，前四项为具体列举类别。"
     scopeNote := "标记开放兜底项以提示需另行核查实质条件，不赋予兜底项自动授权效果。" },
   isOpenCatchAllMeasure⟩

/-- 第6条第1款明列措施穷尽 `PeacefulMeasure` 全部五类构造子。 -/
theorem peaceful_measures_complete (m : PeacefulMeasure) : m ∈ statutoryPeacefulMeasures := by
  cases m <;> decide

/-- 第6条第1款中唯一开放兜底项为 `otherPeacefulActivities`。 -/
theorem peaceful_measures_catchall_unique (m : PeacefulMeasure) :
    isOpenCatchAllMeasure m = true ↔ m = .otherPeacefulActivities := by
  cases m <;> decide

@[legal_source] def art7p2Source : LawSource.SourceText where
  provision := ⟨.registered "cn_02_037", "2005-03-14", 7, "2"⟩
  quotation := "台湾海峡两岸可以就下列事项进行协商和谈判：\n\n（一）正式结束两岸敌对状态；\n\n（二）发展两岸关系的规划；\n\n（三）和平统一的步骤和安排；\n\n（四）台湾当局的政治地位；\n\n（五）台湾地区在国际上与其地位相适应的活动空间；\n\n（六）与实现和平统一有关的其他任何问题。"

/-- 第7条第2款明列的六类两岸可协商和谈判事项（第（六）项为开放兜底）。 -/
@[legal_model, legal_non_action] inductive NegotiationTopic where
  | endHostilities
  | relationsDevelopmentPlan
  | peacefulReunificationSteps
  | politicalStatusOfTaiwanAuthorities
  | internationalActivitySpace
  | otherPeacefulReunificationIssues
  deriving DecidableEq

/-- 第7条第2款第（一）至（六）项完整协商谈判事项列表。 -/
@[legal_model] def statutoryNegotiationTopics : List NegotiationTopic :=
  [.endHostilities, .relationsDevelopmentPlan, .peacefulReunificationSteps,
   .politicalStatusOfTaiwanAuthorities, .internationalActivitySpace,
   .otherPeacefulReunificationIssues]

@[legal_model] def negotiationTopicsModel : LegalModel (List NegotiationTopic) :=
  ⟨{ source := art7p2Source
     methods := [.literal]
     conclusion := "第7条第2款列举六类两岸可以协商和谈判的事项，第（六）项以「与实现和平统一有关的其他任何问题」作开放兜底。"
     scopeNote := "仅表达法定可协商议题清单，不替代第5条第1款「坚持一个中国原则」的基础要求或第7条第1款关于平等协商、分阶段与方式灵活的规定。" },
   statutoryNegotiationTopics⟩

@[legal_model] def negotiationTopicsMapping : LegalModel.EnumerationMapping negotiationTopicsModel :=
  { entries :=
      [("正式结束两岸敌对状态", [.endHostilities]),
       ("发展两岸关系的规划", [.relationsDevelopmentPlan]),
       ("和平统一的步骤和安排", [.peacefulReunificationSteps]),
       ("台湾当局的政治地位", [.politicalStatusOfTaiwanAuthorities]),
       ("台湾地区在国际上与其地位相适应的活动空间", [.internationalActivitySpace]),
       ("与实现和平统一有关的其他任何问题", [.otherPeacefulReunificationIssues])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 识别第7条第2款中的开放兜底议题（第（六）项）。 -/
@[legal_model] def isOpenCatchAllTopic : NegotiationTopic → Bool
  | .otherPeacefulReunificationIssues => true
  | _ => false

@[legal_model] def openCatchAllTopicModel : LegalModel (NegotiationTopic → Bool) :=
  ⟨{ source := art7p2Source
     methods := [.literal]
     conclusion := "仅第（六）项「与实现和平统一有关的其他任何问题」为开放兜底议题，前五项为具体列举议题。"
     scopeNote := "用于区分具名议题与开放兜底条款，不自动判定某一具体议题与和平统一存在关联。" },
   isOpenCatchAllTopic⟩

/-- 第7条第2款明列协商事项穷尽 `NegotiationTopic` 全部六类构造子。 -/
theorem negotiation_topics_complete (t : NegotiationTopic) : t ∈ statutoryNegotiationTopics := by
  cases t <;> decide

/-- 第7条第2款中唯一开放兜底议题为 `otherPeacefulReunificationIssues`。 -/
theorem negotiation_topics_catchall_unique (t : NegotiationTopic) :
    isOpenCatchAllTopic t = true ↔ t = .otherPeacefulReunificationIssues := by
  cases t <;> decide

/-! ## 四、第8条：非和平方式触发条件、决定与实施权限及报告义务 -/

@[legal_source] def art8p1Source : LawSource.SourceText where
  provision := ⟨.registered "cn_02_037", "2005-03-14", 8, "1"⟩
  quotation := "“台独”分裂势力以任何名义、任何方式造成台湾从中国分裂出去的事实，或者发生将会导致台湾从中国分裂出去的重大事变，或者和平统一的可能性完全丧失，国家得采取非和平方式及其他必要措施，捍卫国家主权和领土完整。"

/-- 第8条第1款明列的三项择一法定触发情形。 -/
@[legal_model, legal_non_action] inductive NonPeacefulTrigger where
  | secessionFact
  | majorSecessionIncident
  | peacefulReunificationExhausted
  deriving DecidableEq

/-- 第8条第1款三项择一触发情形列表。 -/
@[legal_model] def statutoryNonPeacefulTriggers : List NonPeacefulTrigger :=
  [.secessionFact, .majorSecessionIncident, .peacefulReunificationExhausted]

@[legal_model] def nonPeacefulTriggersModel : LegalModel (List NonPeacefulTrigger) :=
  ⟨{ source := art8p1Source
     methods := [.literal]
     conclusion := "第8条第1款以「或者」并列三项法定触发情形，满足其一即达到采取非和平方式及其他必要措施的前提门槛。"
     scopeNote := "仅表达三项法定情形的枚举结构，三项事实本身均须经外部有权机关核定。" },
   statutoryNonPeacefulTriggers⟩

@[legal_model] def nonPeacefulTriggersMapping :
    LegalModel.EnumerationMapping nonPeacefulTriggersModel :=
  { entries :=
      [("造成台湾从中国分裂出去的事实", [.secessionFact]),
       ("发生将会导致台湾从中国分裂出去的重大事变", [.majorSecessionIncident]),
       ("和平统一的可能性完全丧失", [.peacefulReunificationExhausted])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第8条第1款三项法定触发情形的外部事实状态。 -/
@[legal_model] structure TriggerFacts where
  secessionFact : FactStatus
  majorSecessionIncident : FactStatus
  peacefulReunificationExhausted : FactStatus
  deriving DecidableEq

/-- 判定第8条第1款三项择一触发条件是否成立（采用强 Kleene 析取）。 -/
@[legal_model] def nonPeacefulAuthorized (f : TriggerFacts) : FactStatus :=
  FactStatus.or (FactStatus.or f.secessionFact f.majorSecessionIncident)
    f.peacefulReunificationExhausted

@[legal_model] def nonPeacefulAuthorizationModel : LegalModel (TriggerFacts → FactStatus) :=
  ⟨{ source := art8p1Source
     methods := [.literal]
     conclusion := "三项触发情形中任一项确认成立即满足第8条第1款「国家得采取非和平方式及其他必要措施」的前提；三项均确认不成立时前提否定；其余情形保持未决。"
     scopeNote := "「得采取」为许可性授权而非自动强制触发；具体采取仍须经第8条第2款法定机关决定和组织实施。"
     externalFacts :=
       ["“台独”分裂势力是否已造成台湾从中国分裂出去的事实。",
        "是否发生将会导致台湾从中国分裂出去的重大事变。",
        "和平统一的可能性是否已完全丧失。"] },
   nonPeacefulAuthorized⟩

/-- 第8条第1款触发前提成立当且仅当三项情形至少有一项成立。 -/
theorem nonpeaceful_authorized_iff (f : TriggerFacts) :
    nonPeacefulAuthorized f = .established ↔
      f.secessionFact = .established ∨
      f.majorSecessionIncident = .established ∨
      f.peacefulReunificationExhausted = .established := by
  rcases f with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

/-- 第8条第1款触发前提否定当且仅当三项情形均确认不成立。 -/
theorem nonpeaceful_negated_iff (f : TriggerFacts) :
    nonPeacefulAuthorized f = .negated ↔
      f.secessionFact = .negated ∧
      f.majorSecessionIncident = .negated ∧
      f.peacefulReunificationExhausted = .negated := by
  rcases f with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

/-- 三项触发情形均未成立且至少一项事实未决时，前提判定保持 `undetermined`。 -/
theorem nonpeaceful_undetermined_when_none_established_and_some_unknown (f : TriggerFacts)
    (h1 : f.secessionFact ≠ .established)
    (h2 : f.majorSecessionIncident ≠ .established)
    (h3 : f.peacefulReunificationExhausted ≠ .established)
    (hu : f.secessionFact = .undetermined ∨ f.majorSecessionIncident = .undetermined ∨
      f.peacefulReunificationExhausted = .undetermined) :
    nonPeacefulAuthorized f = .undetermined := by
  cases hf1 : f.secessionFact <;> cases hf2 : f.majorSecessionIncident <;>
    cases hf3 : f.peacefulReunificationExhausted <;>
    simp_all [nonPeacefulAuthorized, FactStatus.or]

@[legal_source] def art8p2Source : LawSource.SourceText where
  provision := ⟨.registered "cn_02_037", "2005-03-14", 8, "2"⟩
  quotation := "依照前款规定采取非和平方式及其他必要措施，由国务院、中央军事委员会决定和组织实施，并及时向全国人民代表大会常务委员会报告。"

/-- 第8条第2款明列的国家机关：国务院、中央军事委员会、全国人民代表大会常务委员会。 -/
@[legal_model, legal_non_action] inductive StatutoryOrgan where
  | stateCouncil
  | centralMilitaryCommission
  | npcStandingCommittee
  deriving DecidableEq

/-- 第8条第2款明列的决定与组织实施机关：国务院、中央军事委员会。 -/
@[legal_model] def decidingAndImplementingOrgans : List StatutoryOrgan :=
  [.stateCouncil, .centralMilitaryCommission]

/-- 第8条第2款明列的接收及时报告机关：全国人民代表大会常务委员会。 -/
@[legal_model] def reportingRecipientOrgans : List StatutoryOrgan :=
  [.npcStandingCommittee]

@[legal_model] def decidingOrgansModel : LegalModel (List StatutoryOrgan) :=
  ⟨{ source := art8p2Source
     methods := [.literal]
     conclusion := "第8条第2款明列国务院、中央军事委员会为决定和组织实施主体。"
     scopeNote := "仅识别本款明列机关，不替代两机关内部合议、分工或与其他宪法机关职权衔接的另行核验。" },
   decidingAndImplementingOrgans⟩

@[legal_model] def decidingOrgansMapping : LegalModel.EnumerationMapping decidingOrgansModel :=
  { entries :=
      [("国务院", [.stateCouncil]),
       ("中央军事委员会", [.centralMilitaryCommission])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def reportingOrgansModel : LegalModel (List StatutoryOrgan) :=
  ⟨{ source := art8p2Source
     methods := [.literal]
     conclusion := "第8条第2款明列全国人民代表大会常务委员会为及时报告的接收机关。"
     scopeNote := "仅识别法定接收报告机关，不据此推定本款增设事前批准程序。" },
   reportingRecipientOrgans⟩

@[legal_model] def reportingOrgansMapping : LegalModel.EnumerationMapping reportingOrgansModel :=
  { entries := [("全国人民代表大会常务委员会", [.npcStandingCommittee])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第8条第2款明列的机关法定行为：决定、组织实施、及时向全国人大常委会报告。 -/
@[legal_model, legal_action] inductive OrganAction where
  | decide
  | organizeAndImplement
  | timelyReport
  deriving DecidableEq

/-- 第8条第2款明列的行为列表。 -/
@[legal_model] def decidingOrganActions : List OrganAction :=
  [.decide, .organizeAndImplement, .timelyReport]

@[legal_model] def decidingOrganActionsModel : LegalModel (List OrganAction) :=
  ⟨{ source := art8p2Source
     methods := [.literal]
     conclusion := "第8条第2款包含决定、组织实施以及及时向全国人大常委会报告三项法定行为。"
     scopeNote := "行为枚举仅刻画本款词义成分，不将「及时报告」混同为事前批准。" },
   decidingOrganActions⟩

@[legal_model] def decidingOrganActionsMapping :
    LegalModel.EnumerationMapping decidingOrganActionsModel :=
  { entries :=
      [("决定", [.decide]),
       ("组织实施", [.organizeAndImplement]),
       ("及时向全国人民代表大会常务委员会报告", [.timelyReport])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第8条第2款行为与跨专题共享抽象动作词汇的适配绑定。 -/
@[legal_model] def organActionConcepts :
    LegalModel (OrganAction → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := art8p2Source
     methods := [.literal]
     conclusion := "将「决定」映射为 decide，「组织实施」保留 organize 与 implement 两项成分，「及时报告」映射为 report。"
     scopeNote := "仅提供本条语境下的抽象动作成分，不改变法定主体、触发条件或程序顺序。" },
   fun
     | .decide => [.decide]
     | .organizeAndImplement => [.organize, .implement]
     | .timelyReport => [.report]⟩

/-- 核验第8条第1、2款触发与程序要件的输入事实。 -/
@[legal_model] structure OrganProcedureFacts where
  triggers : TriggerFacts
  stateCouncilDecided : FactStatus
  cmcDecided : FactStatus
  organizedAndImplemented : FactStatus
  reportedTimelyToNpcsc : FactStatus
  deriving DecidableEq

/-- 候选解释 A（共同决定说）：第8条第2款「由国务院、中央军事委员会决定和组织实施」要求两机关共同决定，且须先满足第8条第1款触发条件。 -/
@[legal_model] def decisionAuthorizedJoint (p : OrganProcedureFacts) : FactStatus :=
  FactStatus.and (nonPeacefulAuthorized p.triggers)
    (FactStatus.and p.stateCouncilDecided p.cmcDecided)

@[legal_model] def decisionAuthorizedJointModel : LegalModel (OrganProcedureFacts → FactStatus) :=
  ⟨{ source := art8p2Source
     methods := [.literal, .systematic]
     conclusion := "按共同决定说，顿号连接的「国务院、中央军事委员会」构成合取主体要件，须两机关均作出决定且第8条第1款触发条件成立。"
     scopeNote := "属并列呈现的候选解释之一（与分工/择一决定说对照），并非有权解释结论；及时报告属并行程序义务而非事前批准要件。"
     supporting :=
       [⟨art8p1Source, .relatedProvision, "第8条第2款明示「依照前款规定」，故须以第1款三项择一触发条件成立为前提。"⟩]
     externalFacts :=
       ["国务院是否作出决定、中央军事委员会是否作出决定，以及第8条第1款三项触发情形的核定状态。"] },
   decisionAuthorizedJoint⟩

/-- 候选解释 B（分工/择一决定说）：按两机关各自宪法职权分工，任一机关在其职权内作出决定且第8条第1款触发条件成立即满足主体决定要件。 -/
@[legal_model] def decisionAuthorizedEither (p : OrganProcedureFacts) : FactStatus :=
  FactStatus.and (nonPeacefulAuthorized p.triggers)
    (FactStatus.or p.stateCouncilDecided p.cmcDecided)

@[legal_model] def decisionAuthorizedEitherModel : LegalModel (OrganProcedureFacts → FactStatus) :=
  ⟨{ source := art8p2Source
     methods := [.systematic, .purposive]
     conclusion := "按分工/择一决定说，国务院（行政措施）与中央军事委员会（军事措施）可依各自宪法职权分别决定，但仍须满足第8条第1款触发条件。"
     scopeNote := "与共同决定说并列呈现以遵守反隐藏冲突铁律，不预断两种读法何者为实务通说或有权解释。"
     supporting :=
       [⟨art8p1Source, .relatedProvision, "「依照前款规定」使第1款触发条件在两种读法下均为必要前提。"⟩]
     externalFacts :=
       ["两机关具体决定状态及措施归属行政或军事职权范围的外部认定。"] },
   decisionAuthorizedEither⟩

/-- 共同决定说下，分别核验决定授权、法定机关组织实施和及时报告。 -/
@[legal_model] def fullProcedureCompliantJoint (p : OrganProcedureFacts) : FactStatus :=
  FactStatus.and (FactStatus.and (decisionAuthorizedJoint p) p.organizedAndImplemented)
    p.reportedTimelyToNpcsc

@[legal_model] def fullProcedureCompliantJointModel : LegalModel (OrganProcedureFacts → FactStatus) :=
  ⟨{ source := art8p2Source
     methods := [.literal]
     conclusion := "完整程序合规除满足第1款触发与第2款共同决定外，还须由法定机关组织实施并及时向全国人大常委会报告。"
     scopeNote := "及时报告不构成事前批准。任一必要条件已否定则整体否定，否则有未核定项则整体未决。"
     supporting :=
       [⟨art8p1Source, .relatedProvision, "前款触发条件是完整程序合规的前提。"⟩]
     externalFacts := ["国务院、中央军事委员会是否已依本款组织实施。",
                       "是否已「及时」向全国人民代表大会常务委员会报告（开放纹理时间评价）。"] },
   fullProcedureCompliantJoint⟩

/-- 共同决定说下，决定授权成立当且仅当第1款触发成立且国务院、中央军委均已决定。 -/
theorem decision_joint_requires_trigger_and_both_organs (p : OrganProcedureFacts) :
    decisionAuthorizedJoint p = .established ↔
      nonPeacefulAuthorized p.triggers = .established ∧
      p.stateCouncilDecided = .established ∧
      p.cmcDecided = .established := by
  simp [decisionAuthorizedJoint, FactStatus.and_eq_established_iff]

/-- 分工/择一决定说下，决定授权成立当且仅当第1款触发成立且国务院或中央军委至少一方已决定。 -/
theorem decision_either_requires_trigger_and_some_organ (p : OrganProcedureFacts) :
    decisionAuthorizedEither p = .established ↔
      nonPeacefulAuthorized p.triggers = .established ∧
      (p.stateCouncilDecided = .established ∨ p.cmcDecided = .established) := by
  rcases p with ⟨t, sc, cmc, impl, rep⟩
  rw [decisionAuthorizedEither, FactStatus.and_eq_established_iff]
  cases sc <;> cases cmc <;> simp [FactStatus.or]

/-- 反隐藏分歧定理：当第1款触发成立、国务院已决定而中央军委未决定时，共同决定说与分工/择一决定说给出相反结论。 -/
theorem joint_vs_either_divergence (p : OrganProcedureFacts)
    (ht : nonPeacefulAuthorized p.triggers = .established)
    (hsc : p.stateCouncilDecided = .established)
    (hcmc : p.cmcDecided = .negated) :
    decisionAuthorizedJoint p = .negated ∧ decisionAuthorizedEither p = .established := by
  simp [decisionAuthorizedJoint, decisionAuthorizedEither, FactStatus.and, FactStatus.or, ht, hsc, hcmc]

/-- 仅向全国人大常委会报告不能补正第8条第1款触发条件缺失：在两种读法下授权均为否定。 -/
theorem report_alone_cannot_cure_missing_trigger (p : OrganProcedureFacts)
    (hno : nonPeacefulAuthorized p.triggers = .negated)
    (_hrep : p.reportedTimelyToNpcsc = .established) :
    decisionAuthorizedJoint p = .negated ∧ decisionAuthorizedEither p = .negated := by
  simp [decisionAuthorizedJoint, decisionAuthorizedEither, FactStatus.and, hno]

/-- 是否已向全国人大常委会报告不改变决定授权本身（及时报告系事后/并行报告义务，非事前批准要件）。 -/
theorem report_change_does_not_alter_decision_authorization (p : OrganProcedureFacts) (r : FactStatus) :
    decisionAuthorizedJoint { p with reportedTimelyToNpcsc := r } = decisionAuthorizedJoint p ∧
    decisionAuthorizedEither { p with reportedTimelyToNpcsc := r } = decisionAuthorizedEither p := by
  exact ⟨rfl, rfl⟩

/-- 即使决定授权成立，若确认未及时向全国人大常委会报告，整体程序合规判定为否定。 -/
theorem full_procedure_joint_requires_timely_report (p : OrganProcedureFacts)
    (hrep : p.reportedTimelyToNpcsc = .negated) :
    fullProcedureCompliantJoint p = .negated := by
  unfold fullProcedureCompliantJoint
  rw [hrep]
  cases FactStatus.and (decisionAuthorizedJoint p) p.organizedAndImplemented <;> rfl

example :
    let trig : TriggerFacts := ⟨.established, .negated, .negated⟩
    let pOnlySC : OrganProcedureFacts := ⟨trig, .established, .negated, .established, .established⟩
    let pBoth : OrganProcedureFacts := ⟨trig, .established, .established, .established, .established⟩
    let pNoReport : OrganProcedureFacts := ⟨trig, .established, .established, .established, .negated⟩
    decisionAuthorizedJoint pOnlySC = .negated ∧
    decisionAuthorizedEither pOnlySC = .established ∧
    fullProcedureCompliantJoint pBoth = .established ∧
    fullProcedureCompliantJoint pNoReport = .negated := by decide

/-- 完整合规要求触发、双机关决定、组织实施和及时报告均成立。 -/
theorem full_procedure_joint_iff (p : OrganProcedureFacts) :
    fullProcedureCompliantJoint p = .established ↔
      nonPeacefulAuthorized p.triggers = .established ∧
      p.stateCouncilDecided = .established ∧ p.cmcDecided = .established ∧
      p.organizedAndImplemented = .established ∧ p.reportedTimelyToNpcsc = .established := by
  simp [fullProcedureCompliantJoint, FactStatus.and_eq_established_iff,
    decision_joint_requires_trigger_and_both_organs, and_assoc]

/-- 其余要件成立时，组织实施的三种核定状态原样传递至完整程序判定。 -/
theorem full_procedure_joint_eq_implementation (p : OrganProcedureFacts)
    (hd : decisionAuthorizedJoint p = .established)
    (hr : p.reportedTimelyToNpcsc = .established) :
    fullProcedureCompliantJoint p = p.organizedAndImplemented := by
  rw [fullProcedureCompliantJoint, hd, hr]
  cases p.organizedAndImplemented <;> rfl

/-- 已确认未组织实施时，即使其他要件未决也可否定完整合规。 -/
theorem full_procedure_joint_requires_implementation (p : OrganProcedureFacts)
    (hi : p.organizedAndImplemented = .negated) :
    fullProcedureCompliantJoint p = .negated := by
  rw [fullProcedureCompliantJoint, hi]
  cases decisionAuthorizedJoint p <;> rfl

example :
    let p : OrganProcedureFacts :=
      ⟨⟨.established, .negated, .negated⟩, .established, .established, .undetermined, .established⟩
    fullProcedureCompliantJoint p = .undetermined ∧
    fullProcedureCompliantJoint { p with organizedAndImplemented := .negated } = .negated ∧
    fullProcedureCompliantJoint { p with reportedTimelyToNpcsc := .negated } = .negated := by decide

/-! ## 五、第6条第2款与第9条：平时与非和平方式实施期间的分类保护义务 -/

@[legal_source] def art6p2Source : LawSource.SourceText where
  provision := ⟨.registered "cn_02_037", "2005-03-14", 6, "2"⟩
  quotation := "国家依法保护台湾同胞的权利和利益。"

@[legal_source] def art9Source : LawSource.SourceText where
  provision := ⟨.registered "cn_02_037", "2005-03-14", 9, "1"⟩
  quotation := "依照本法规定采取非和平方式及其他必要措施并组织实施时，国家尽最大可能保护台湾平民和在台湾的外国人的生命财产安全和其他正当权益，减少损失；同时，国家依法保护台湾同胞在中国其他地区的权利和利益。"

/-- 第9条明列的三类受保护人群与地域组合。 -/
@[legal_model, legal_non_action] inductive Art9ProtectedGroup where
  | taiwanCivilians
  | foreignersInTaiwan
  | taiwanCompatriotsInOtherRegions
  deriving DecidableEq

/-- 第9条明列受保护对象列表。 -/
@[legal_model] def art9ProtectedGroups : List Art9ProtectedGroup :=
  [.taiwanCivilians, .foreignersInTaiwan, .taiwanCompatriotsInOtherRegions]

@[legal_model] def art9ProtectedGroupsModel : LegalModel (List Art9ProtectedGroup) :=
  ⟨{ source := art9Source
     methods := [.literal]
     conclusion := "第9条区分在台湾的「台湾平民」与「在台湾的外国人」，以及「台湾同胞在中国其他地区」两类地域—身份保护对象。"
     scopeNote := "仅表达本条明列保护对象；不否定未列入本条的其他人员依宪法、国际法或其他中国法律所享有的保护。" },
   art9ProtectedGroups⟩

@[legal_model] def art9ProtectedGroupsMapping :
    LegalModel.EnumerationMapping art9ProtectedGroupsModel :=
  { entries :=
      [("台湾平民", [.taiwanCivilians]),
       ("在台湾的外国人", [.foreignersInTaiwan]),
       ("台湾同胞在中国其他地区", [.taiwanCompatriotsInOtherRegions])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第6条第2款与第9条所区分的法定保护标准。 -/
@[legal_model, legal_non_action] inductive ProtectionStandard where
  | bestEffortsMinimizeLoss
  | accordingToLaw
  | outsideThisProvision
  deriving DecidableEq

attribute [legal_auxiliary "用于表示本条未直接规定的情形，不否定宪法或其他法律的保护义务"]
  ProtectionStandard.outsideThisProvision

/-- 第9条明文规定的两项保护标准：尽最大可能保护（减少损失）与依法保护。 -/
@[legal_model] def art9Standards : List ProtectionStandard :=
  [.bestEffortsMinimizeLoss, .accordingToLaw]

@[legal_model] def art9StandardsModel : LegalModel (List ProtectionStandard) :=
  ⟨{ source := art9Source
     methods := [.literal]
     conclusion := "第9条在台湾地区适用「尽最大可能保护……减少损失」标准，在中国其他地区对台湾同胞适用「依法保护」标准。"
     scopeNote := "两种标准并列存在于本条同一时间窗口（「同时」），其具体实操尺度须结合个案事实评估。" },
   art9Standards⟩

@[legal_model] def art9StandardsMapping : LegalModel.EnumerationMapping art9StandardsModel :=
  { entries :=
      [("尽最大可能保护", [.bestEffortsMinimizeLoss]),
       ("依法保护", [.accordingToLaw])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第9条区分的地域范围：在台湾、在中国其他地区，以及本条地域范围之外（对照状态）。 -/
@[legal_model, legal_non_action] inductive LocationScope where
  | taiwan
  | otherRegionsOfChina
  | outsideChina
  deriving DecidableEq

attribute [legal_auxiliary "用于对照本法第9条地域范围之外的情形，不否定领事保护或其他法律义务"]
  LocationScope.outsideChina

/-- 第9条明列的两个中国境内地域区分。 -/
@[legal_model] def art9Locations : List LocationScope :=
  [.taiwan, .otherRegionsOfChina]

@[legal_model] def art9LocationsModel : LegalModel (List LocationScope) :=
  ⟨{ source := art9Source
     methods := [.literal]
     conclusion := "第9条按「在台湾」与「在中国其他地区」划分两套保护义务的地域边界。"
     scopeNote := "仅表达本条明文地域区分；位于中国境外的台湾同胞仍受第6条第2款一般保护及领事保护等其他规范调整。" },
   art9Locations⟩

@[legal_model] def art9LocationsMapping : LegalModel.EnumerationMapping art9LocationsModel :=
  { entries :=
      [("在台湾", [.taiwan]),
       ("在中国其他地区", [.otherRegionsOfChina])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 受保护主体身份与所在地域的外部核定信息。 -/
@[legal_model] structure ProtectionSubject where
  isTaiwanCompatriot : Bool
  isCivilian : Bool
  isForeigner : Bool
  location : LocationScope
  deriving DecidableEq

/-- 第6条第2款一般保护规则：国家依法保护台湾同胞的权利和利益（不限定地域）。 -/
@[legal_model] def art6ProtectionStandard (s : ProtectionSubject) : ProtectionStandard :=
  if s.isTaiwanCompatriot then .accordingToLaw else .outsideThisProvision

@[legal_model] def art6ProtectionModel : LegalModel (ProtectionSubject → ProtectionStandard) :=
  ⟨{ source := art6p2Source
     methods := [.literal]
     conclusion := "只要主体经核定属于台湾同胞，国家即依第6条第2款负有依法保护其权利和利益的义务，不以所在地域为限。"
     scopeNote := "返回 outsideThisProvision 仅表示不直接落入第6条第2款，不否定其他法律的保护义务。"
     externalFacts := ["主体是否属于台湾同胞的外部身份核定。"] },
   art6ProtectionStandard⟩

/-- 第9条特别保护规则：仅在依照本法采取非和平方式及其他必要措施并组织实施时启动；实施状态未决时 fail-closed 返回 `none`。 -/
@[legal_model] def art9ProtectionStandard (nonPeacefulImplemented : FactStatus)
    (s : ProtectionSubject) : Option ProtectionStandard :=
  match nonPeacefulImplemented with
  | .undetermined => none
  | .negated => some .outsideThisProvision
  | .established =>
    match s.location with
    | .taiwan =>
      if (s.isTaiwanCompatriot && s.isCivilian) || s.isForeigner then
        some .bestEffortsMinimizeLoss
      else
        some .outsideThisProvision
    | .otherRegionsOfChina =>
      if s.isTaiwanCompatriot then
        some .accordingToLaw
      else
        some .outsideThisProvision
    | .outsideChina => some .outsideThisProvision

@[legal_model] def art9ProtectionModel :
    LegalModel (FactStatus → ProtectionSubject → Option ProtectionStandard) :=
  ⟨{ source := art9Source
     methods := [.literal]
     conclusion := "非和平方式组织实施时：在台湾的台湾平民和外国人适用尽最大可能保护并减少损失标准；在中国其他地区的台湾同胞适用依法保护标准；未实施时不触发本条；实施状态未决时返回 none。"
     scopeNote := "在台湾的外国人无须另具平民身份。以非平民身份排除第一分句适用时，还须确认其非外国人。中国其他地区的第二分句以台湾同胞身份为准。本模型不判断其他规范下的保护。"
     supporting :=
       [⟨art6p2Source, .relatedProvision, "对照第6条第2款不限地域的「台湾同胞」一般保护条款，凸显第9条在台湾地区改用「台湾平民」的规范区分。"⟩]
     externalFacts :=
       ["是否已依照本法规定采取非和平方式及其他必要措施并组织实施。",
        "相关人员的台湾同胞身份、平民身份、外国人身份及所在地域。"] },
   art9ProtectionStandard⟩

/-- 第6条第2款覆盖充要条件：当且仅当主体为台湾同胞时适用依法保护标准（不受地域限制）。 -/
theorem art6_protects_taiwan_compatriot_iff (s : ProtectionSubject) :
    art6ProtectionStandard s = .accordingToLaw ↔ s.isTaiwanCompatriot = true := by
  rcases s with ⟨tc, civ, f, loc⟩
  cases tc <;> simp [art6ProtectionStandard]

/-- 第9条正例性质（台湾平民）：非和平方式组织实施时，在台湾的台湾平民受尽最大可能保护并减少损失。 -/
theorem art9_taiwan_civilian_protected (s : ProtectionSubject)
    (hloc : s.location = .taiwan) (hc : s.isTaiwanCompatriot = true) (hciv : s.isCivilian = true) :
    art9ProtectionStandard .established s = some .bestEffortsMinimizeLoss := by
  simp [art9ProtectionStandard, hloc, hc, hciv]

/-- 第9条正例性质（在台湾的外国人）：非和平方式组织实施时，在台湾的外国人同样受尽最大可能保护并减少损失。 -/
theorem art9_foreigner_in_taiwan_protected (s : ProtectionSubject)
    (hloc : s.location = .taiwan) (hf : s.isForeigner = true) :
    art9ProtectionStandard .established s = some .bestEffortsMinimizeLoss := by
  simp [art9ProtectionStandard, hloc, hf]

/-- 第9条身份边界：在台湾的非平民且非外国人不落入第9条第一分句「台湾平民和在台湾的外国人」保护范围。 -/
theorem art9_noncivilian_in_taiwan_outside (s : ProtectionSubject)
    (hloc : s.location = .taiwan) (hciv : s.isCivilian = false) (hf : s.isForeigner = false) :
    art9ProtectionStandard .established s = some .outsideThisProvision := by
  simp [art9ProtectionStandard, hloc, hciv, hf]

/-- 第9条正例性质（中国其他地区的台湾同胞）：非和平方式组织实施时，在中国其他地区的台湾同胞受依法保护。 -/
theorem art9_taiwan_compatriot_other_regions_protected (s : ProtectionSubject)
    (hloc : s.location = .otherRegionsOfChina) (hc : s.isTaiwanCompatriot = true) :
    art9ProtectionStandard .established s = some .accordingToLaw := by
  simp [art9ProtectionStandard, hloc, hc]

/-- 第9条地域—身份边界：在中国其他地区的非台湾同胞（如外国人）不直接落入第9条第二分句（须另依宪法第32条等规范保护）。 -/
theorem art9_noncompatriot_other_regions_outside (s : ProtectionSubject)
    (hloc : s.location = .otherRegionsOfChina) (hc : s.isTaiwanCompatriot = false) :
    art9ProtectionStandard .established s = some .outsideThisProvision := by
  simp [art9ProtectionStandard, hloc, hc]

/-- 未组织实施非和平方式时，不触发第9条特别保护条款。 -/
theorem art9_inactive_when_not_implemented (s : ProtectionSubject) :
    art9ProtectionStandard .negated s = some .outsideThisProvision := by
  rfl

/-- 非和平方式组织实施状态未决时，第9条 fail-closed 返回 `none`。 -/
theorem art9_undetermined_when_implementation_unknown (s : ProtectionSubject) :
    art9ProtectionStandard .undetermined s = none := by
  rfl

example :
    let twCiv : ProtectionSubject := ⟨true, true, false, .taiwan⟩
    let twNonCiv : ProtectionSubject := ⟨true, false, false, .taiwan⟩
    let foreignInTw : ProtectionSubject := ⟨false, true, true, .taiwan⟩
    let twInMainland : ProtectionSubject := ⟨true, true, false, .otherRegionsOfChina⟩
    let foreignInMainland : ProtectionSubject := ⟨false, true, true, .otherRegionsOfChina⟩
    art9ProtectionStandard .established twCiv = some .bestEffortsMinimizeLoss ∧
    art9ProtectionStandard .established twNonCiv = some .outsideThisProvision ∧
    art9ProtectionStandard .established foreignInTw = some .bestEffortsMinimizeLoss ∧
    art9ProtectionStandard .established { foreignInTw with isCivilian := false } = some .bestEffortsMinimizeLoss ∧
    art9ProtectionStandard .established twInMainland = some .accordingToLaw ∧
    art9ProtectionStandard .established foreignInMainland = some .outsideThisProvision ∧
    art6ProtectionStandard twInMainland = .accordingToLaw ∧
    art6ProtectionStandard foreignInMainland = .outsideThisProvision ∧
    art9ProtectionStandard .undetermined twCiv = none := by decide

/-- 复用机关身份，决定、组织实施和接收报告的角色仍由第8条第2款各自的映射限定。 -/
@[legal_model] def statutoryOrganRef : StatutoryOrgan → Option OrgRef
  | .stateCouncil => some (.organization OrganizationAuthority.stateCouncilOrgId)
  | .centralMilitaryCommission => some (.organization OrganizationAuthority.centralMilitaryCommissionOrgId)
  | .npcStandingCommittee => some (.organization OrganizationAuthority.npcscOrgId)

@[legal_model, legal_organization_use] def decidingOrgansRefs :
    OrganizationReferences decidingOrgansMapping := ⟨statutoryOrganRef⟩

@[legal_model, legal_organization_use] def reportingOrgansRefs :
    OrganizationReferences reportingOrgansMapping := ⟨statutoryOrganRef⟩

end CnLaw.Semantics.Constitutional.AntiSecession
