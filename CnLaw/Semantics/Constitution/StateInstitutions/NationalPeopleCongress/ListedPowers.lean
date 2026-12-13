import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers

/-!
# 全国人大其他明列及开放职权（第62条第10—16项）

2018年文本：计划预算、改变或撤销不适当决定、区划及特别行政区、战争和平与其他职权。
开放职权的实际依据须外部核对，不由条文兜底自动产生权限。

## 明列职权和剩余事项
第62条第10、11项审查及批准计划、预算和执行报告；第12项改变或者撤销常委会不适当决定；
第13、14项批准省级单位建置及决定特别行政区设立制度，第15项决定战争和平问题。
行为与事项的对应关系为封闭明列，不把“其他职权”混入上述集合。
第16项的额外权力属于应由最高国家权力机关行使的其他职权，具体事项仍须有相应依据；空证据返回待定而非授权。
实际计划预算内容、决定不适当的认定、特别行政区制度及决议是否生效不由本模型作出。
-/

namespace CnLaw.Semantics.Constitution.ListedPowers

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 第62条第10—15项：明列职权及行为对象 -/

/-- 第62条第10—15项中的审查、批准、改变、撤销和决定为不同法定动作，不能仅凭同一事项认定所有动作都属于职权。 -/
@[legal_model, legal_action] inductive Action where
  | examine | approve | change | revoke | decide
  deriving DecidableEq, Repr

/-- 第62条第10—15项按计划、预算、常委会决定、区划、特别行政区及战争和平区分对象。 -/
@[legal_model, legal_non_action] inductive Subject where
  | developmentPlan | planExecutionReport | stateBudget | budgetExecutionReport
  | standingCommitteeDecision | provinceEstablishment | autonomousRegionEstablishment
  | municipalityEstablishment | sarEstablishment | sarSystem | warAndPeace
  deriving DecidableEq, Repr

/-- 第10至15项明列职权。第12项要求对象确为常委会的决定，其是否不适当另行认定。
对 actor、action、subject 联合匹配；仅对常委会决定这个对象行使改变或撤销权时才使用不适当事实，其它明列事项按各自行为判断。 -/
@[legal_model] def listed (actor : OrgId) (action : Action) (subject : Subject)
    (impropriety : FactStatus) : FactStatus :=
  if some actor != orgIdOfBody .npc then .negated else
  match subject with
  | .developmentPlan | .planExecutionReport | .stateBudget | .budgetExecutionReport =>
    FactStatus.ofBool (action == .examine || action == .approve)
  | .standingCommitteeDecision =>
    (FactStatus.ofBool (action == .change || action == .revoke)).and impropriety
  | .provinceEstablishment | .autonomousRegionEstablishment | .municipalityEstablishment =>
    FactStatus.ofBool (action == .approve)
  | .sarEstablishment | .sarSystem | .warAndPeace => FactStatus.ofBool (action == .decide)

@[legal_source] def source2018Art62p1Item10 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（十）审查和批准国民经济和社会发展计划和计划执行情况的报告；"

@[legal_source] def source2018Art62p1Item11 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（十一）审查和批准国家的预算和预算执行情况的报告；"

@[legal_source] def source2018Art62p1Item12 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（十二）改变或者撤销全国人民代表大会常务委员会不适当的决定；"

@[legal_source] def source2018Art62p1Item13 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（十三）批准省、自治区和直辖市的建置；"

@[legal_source] def source2018Art62p1Item14 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（十四）决定特别行政区的设立及其制度；"

@[legal_source] def source2018Art62p1Item15 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（十五）决定战争和和平的问题；"

@[legal_model] def listedFunctionsModelBinding :=
  CnLaw.LegalModel.mk
    { source := source2018Art62p1Item10, methods := [.literal]
      conclusion := "计划预算审查批准、常委会不适当决定的改变撤销、行政区建置及特别行政区制度、战争和平决定分列。"
      scopeNote := "各项行为与对象分别核对；不适当为外部认定。"
      supporting := [⟨source2018Art62p1Item11,.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨source2018Art62p1Item12,.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨source2018Art62p1Item13,.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨source2018Art62p1Item14,.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨source2018Art62p1Item15,.relatedProvision,"同一判断所涉独立条文。"⟩] }
    ((listed))

/-! ## 明列行为与对象的配对
逐项从已存在的 listed 判断过滤全部表示动作；不把相同术语的动作扩到其他对象。 -/
@[legal_auxiliary "穷尽表示动作的有限输入集合，并非每项职权"]
def actionUniverse : List Action := [.examine,.approve,.change,.revoke,.decide]

@[legal_auxiliary "有限表示的完备性证明，不是法定结论"]
theorem actionUniverse_complete (a : Action) : a ∈ actionUniverse := by cases a <;> decide

@[legal_model] def allowedPairs (subjects : List Subject) : List (Action × Subject) :=
  subjects.flatMap (fun s => (actionUniverse.filter (fun a => listed npcOrgId a s .established == .established)).map (fun a => (a,s)))

@[legal_model] def listedPairsItem10 : CnLaw.LegalModel (List (Action × Subject)) :=
  ⟨{ source := source2018Art62p1Item10, methods := [.literal]
     conclusion := "第10项行为和对象的法定配对。"
     scopeNote := "仅明列范围；本项外部事实仍应单独核验。" }, (allowedPairs [.developmentPlan,.planExecutionReport])⟩

@[legal_model] def listedPairsItem10Mapping : CnLaw.LegalModel.EnumerationMapping listedPairsItem10 :=
  { entries := [("审查和批准国民经济和社会发展计划和计划执行情况的报告",[(.examine,.developmentPlan),(.approve,.developmentPlan),(.examine,.planExecutionReport),(.approve,.planExecutionReport)])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def listedPairsItem11 : CnLaw.LegalModel (List (Action × Subject)) :=
  ⟨{ source := source2018Art62p1Item11, methods := [.literal]
     conclusion := "第11项行为和对象的法定配对。"
     scopeNote := "仅明列范围；本项外部事实仍应单独核验。" }, (allowedPairs [.stateBudget,.budgetExecutionReport])⟩

@[legal_model] def listedPairsItem11Mapping : CnLaw.LegalModel.EnumerationMapping listedPairsItem11 :=
  { entries := [("审查和批准国家的预算和预算执行情况的报告",[(.examine,.stateBudget),(.approve,.stateBudget),(.examine,.budgetExecutionReport),(.approve,.budgetExecutionReport)])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def listedPairsItem12 : CnLaw.LegalModel (List (Action × Subject)) :=
  ⟨{ source := source2018Art62p1Item12, methods := [.literal]
     conclusion := "第12项行为和对象的法定配对。"
     scopeNote := "仅明列范围；本项外部事实仍应单独核验。" }, (allowedPairs [.standingCommitteeDecision])⟩

@[legal_model] def listedPairsItem12Mapping : CnLaw.LegalModel.EnumerationMapping listedPairsItem12 :=
  { entries := [("改变或者撤销全国人民代表大会常务委员会不适当的决定",[(.change,.standingCommitteeDecision),(.revoke,.standingCommitteeDecision)])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def listedPairsItem13 : CnLaw.LegalModel (List (Action × Subject)) :=
  ⟨{ source := source2018Art62p1Item13, methods := [.literal]
     conclusion := "第13项行为和对象的法定配对。"
     scopeNote := "仅明列范围；本项外部事实仍应单独核验。" }, (allowedPairs [.provinceEstablishment,.autonomousRegionEstablishment,.municipalityEstablishment])⟩

@[legal_model] def listedPairsItem13Mapping : CnLaw.LegalModel.EnumerationMapping listedPairsItem13 :=
  { entries := [("批准省、自治区和直辖市的建置",[(.approve,.provinceEstablishment),(.approve,.autonomousRegionEstablishment),(.approve,.municipalityEstablishment)])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def listedPairsItem14 : CnLaw.LegalModel (List (Action × Subject)) :=
  ⟨{ source := source2018Art62p1Item14, methods := [.literal]
     conclusion := "第14项行为和对象的法定配对。"
     scopeNote := "仅明列范围；本项外部事实仍应单独核验。" }, (allowedPairs [.sarEstablishment,.sarSystem])⟩

@[legal_model] def listedPairsItem14Mapping : CnLaw.LegalModel.EnumerationMapping listedPairsItem14 :=
  { entries := [("决定特别行政区的设立及其制度",[(.decide,.sarEstablishment),(.decide,.sarSystem)])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def listedPairsItem15 : CnLaw.LegalModel (List (Action × Subject)) :=
  ⟨{ source := source2018Art62p1Item15, methods := [.literal]
     conclusion := "第15项行为和对象的法定配对。"
     scopeNote := "仅明列范围；本项外部事实仍应单独核验。" }, (allowedPairs [.warAndPeace])⟩

@[legal_model] def listedPairsItem15Mapping : CnLaw.LegalModel.EnumerationMapping listedPairsItem15 :=
  { entries := [("决定战争和和平的问题",[(.decide,.warAndPeace)])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-! ## 第62条第16项：其他职权的依据 -/

/-- 第16项要求有权主体就该具体事项是否应由最高国家权力机关行使作出认定；缺少认定时职权依据待定。
basis 是针对具体 matter 的外部依据评估；即使机关为人大，缺少依据仍不会从第16项自动产生具体权力。 -/
@[legal_model] def otherPower {Matter : Type} (actor : OrgId) (matter : Matter)
    (basis : Option (Matter → FactStatus)) : FactStatus :=
  let other : ComparisonConditions.Residual Matter :=
    .explicit (fun m => (basis.map (fun assess => assess m)).getD .undetermined)
  (FactStatus.ofBool (some actor == orgIdOfBody .npc)).and (other.assess .negated matter)

@[legal_source] def source2018Art62p1Item16 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（十六）应当由最高国家权力机关行使的其他职权。"

@[legal_model] def residualPowerModelBinding :=
  CnLaw.LegalModel.mk
    { source := source2018Art62p1Item16, methods := [.literal]
      conclusion := "全国人大行使应当由最高国家权力机关行使的其他职权。"
      scopeNote := "其他事项是否应属最高国家权力机关须有依据，缺证待定。" }
    (((fun actor matter basis => otherPower (Matter := _root_.Unit) actor matter basis)))

/-! ## 共享动作概念的本条解释适配
只提供该法律语境下的动作词义成分，不改变主体、对象、程序及外部事实条件。 -/

@[legal_model] def listedActionConcepts : CnLaw.LegalModel (Action → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk listedFunctionsModelBinding.reading
    (fun
      | .examine => [.examine]
      | .approve => [.approve]
      | .change => [.change]
      | .revoke => [.revoke]
      | .decide => [.decide])


/-! ## 第62条第10—15项的原子动作术语
复用法域无关的动作概念；具体词项仅在本条解释内有效。逐字核验词项及对象，
不将一个动词的出现视为对任意事项拥有该动作权限。 -/

@[legal_model] def listedVerbTerms : CnLaw.LegalModel (List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk listedFunctionsModelBinding.reading
    (actionUniverse.flatMap listedActionConcepts.expected)

@[legal_model] def listedVerbMapping : CnLaw.LegalModel.EnumerationMapping listedVerbTerms :=
  { entries := [("审查",[.examine]), ("批准",[.approve]), ("改变",[.change]), ("撤销",[.revoke]), ("决定",[.decide])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def listedSubjectTerms : CnLaw.LegalModel (List Subject) :=
  CnLaw.LegalModel.mk listedFunctionsModelBinding.reading
    [.developmentPlan,.planExecutionReport,.stateBudget,.budgetExecutionReport,.standingCommitteeDecision,
     .provinceEstablishment,.autonomousRegionEstablishment,.municipalityEstablishment,.sarEstablishment,.sarSystem,.warAndPeace]

@[legal_model] def listedSubjectMapping : CnLaw.LegalModel.EnumerationMapping listedSubjectTerms :=
  { entries := [("国民经济和社会发展计划和计划执行情况的报告",[.developmentPlan,.planExecutionReport]),
      ("国家的预算和预算执行情况的报告",[.stateBudget,.budgetExecutionReport]),
      ("全国人民代表大会常务委员会不适当的决定",[.standingCommitteeDecision]),
      ("省、自治区和直辖市的建置",[.provinceEstablishment,.autonomousRegionEstablishment,.municipalityEstablishment]),
      ("特别行政区的设立及其制度",[.sarEstablishment,.sarSystem]), ("战争和和平的问题",[.warAndPeace])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 本条明确核对的动作组合。分词通用，许可范围仍由 listed 决定。 -/
@[legal_model] def listedSentencePairs (text : String) : Option (List (Action × Subject)) := do
  let (words, rest) ← CnLaw.Semantics.Shared.ActionVocabulary.leadingWords
    [("审查和批准",["审查","批准"]), ("改变或者撤销",["改变","撤销"]),
     ("审查",["审查"]), ("批准",["批准"]), ("改变",["改变"]), ("撤销",["撤销"]), ("决定",["决定"])] text
  let atoms ← words.mapM listedVerbMapping.decode
  let actions ← atoms.flatten.mapM (fun verb => actionUniverse.find? (fun a => listedActionConcepts.expected a == [verb]))
  let subjects ← listedSubjectMapping.decode rest
  return subjects.flatMap (fun subject => actions.map (fun action => (action,subject)))

@[legal_model] def listedSentenceModel :=
  CnLaw.LegalModel.mk listedFunctionsModelBinding.reading listedSentencePairs

@[norm_projection] def listedItem10Projection : CnLaw.LegalModel.EnumerationProjection listedPairsItem10 :=
  { relation := .authority, paragraphRelations := [.authority], actor := "全国人民代表大会"
    prerequisites := [], decode := listedSentencePairs
    variants := [(fun s => s.replace "国民经济和社会发展计划和计划执行情况的报告" "国家的预算和预算执行情况的报告", some false)] }

@[norm_projection] def listedItem11Projection : CnLaw.LegalModel.EnumerationProjection listedPairsItem11 :=
  { relation := .authority, paragraphRelations := [.authority], actor := "全国人民代表大会"
    prerequisites := [], decode := listedSentencePairs }

@[norm_projection] def listedItem12Projection : CnLaw.LegalModel.EnumerationProjection listedPairsItem12 :=
  { relation := .authority, paragraphRelations := [.authority], actor := "全国人民代表大会"
    prerequisites := [], decode := listedSentencePairs }

@[norm_projection] def listedItem13Projection : CnLaw.LegalModel.EnumerationProjection listedPairsItem13 :=
  { relation := .authority, paragraphRelations := [.authority], actor := "全国人民代表大会"
    prerequisites := [], decode := listedSentencePairs }

@[norm_projection] def listedItem14Projection : CnLaw.LegalModel.EnumerationProjection listedPairsItem14 :=
  { relation := .authority, paragraphRelations := [.authority], actor := "全国人民代表大会"
    prerequisites := [], decode := listedSentencePairs
    variants := [(fun s => s.replace "决定" "批准", some false)] }

@[norm_projection] def listedItem15Projection : CnLaw.LegalModel.EnumerationProjection listedPairsItem15 :=
  { relation := .authority, paragraphRelations := [.authority], actor := "全国人民代表大会"
    prerequisites := [], decode := listedSentencePairs }

end CnLaw.Semantics.Constitution.ListedPowers
