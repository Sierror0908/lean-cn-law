import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Semantics.Constitution.Editions
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Establishment

/-!
# 形式化范围：中华人民共和国宪法第97—99条
- 第97条第一、二款：地方人大代表选举方式、法定名额及产生办法。
- 第98条：1982、1993、2004、2018版本的地方人大届期。
- 第99条第一至三款：地方人大职权及各款的地域、主体、依法等条件。
第100条的不抵触条件在 LocalLegislation 中另行建模；个案事实及有关授权须另核。

## 法定分类、版本与外部事实
第97条按条文明列的九类地方行政单位区分直接与下一级人大选举；设区的市和不设区的市必须区分。
第98条不复用选举方式推导届期：1982年县为三年、1993年改为五年，乡镇仍三年，2004年统一五年；
2018年保留。1993年“市”映射至现有两类市为已说明的建模读法，不宣称独立历史抽取已覆盖。
第99条的三款分别处理本行政区域、依法权限、县级以上审查批准、同级常委会不适当决定以及民族乡具体措施。
输入中的地域、法定权限、同级、不适当和适合民族特点均针对同一实际事项，未知必须保留待定。
局部例子证明县届期跨版变化、两类市选举方式不同，以及审查预算、改变决定在条件缺失时不自动成立。
-/
namespace CnLaw.Semantics.Constitution.LocalOrgans.DeputiesAndPowers

open CnLaw CnLaw.Organization

/-! ## 共用类型（非独立法律判断） -/

/-- 第97、98条共享的九类行政层级。设区市与不设区市、乡与民族乡分为不同构造子，供选择方法和历史届期使用。 -/
@[legal_model, legal_non_action] inductive District where
  | province | municipality | dividedCity | county | undividedCity | municipalDistrict
  | township | ethnicTownship | town
  deriving DecidableEq

/-- 第97条区分间接选举和直接选举，具体选举办法由法律另行规定。 -/
@[legal_model, legal_non_action] inductive Election where | direct | lowerCongress deriving DecidableEq

/-- 代表名额及产生办法是法律规定的事项，不据此确定一地具体名额。 -/
@[legal_model, legal_non_action] inductive ElectionMatter where | allocation | method deriving DecidableEq

/-- 第98条各版届期的计算共用此版本参数，版本须由已核对法源确定。 -/
@[legal_auxiliary "复用统一宪法版别身份；不另定义版本或扩大本专题已核对范围"]
abbrev Edition := CnLaw.Semantics.Constitution.ScopedEdition [.enacted1982, .amended1993, .amended2004, .amended2018]

/-- 第99条列举的地方人大职能；具体行权的地域、事实及依据分别作为条件。 -/
@[legal_model, legal_action] inductive Function where
  | ensureCompliance | publishResolution | passResolution | reviewLocalPlan | decideLocalPlan
  | reviewDevelopmentPlan | approveDevelopmentPlan | reviewBudget | approveBudget
  | reviewExecutionReport | approveExecutionReport | alterCommitteeDecision | revokeCommitteeDecision
  | ethnicMeasure
  deriving DecidableEq

/-! ## 第97条第一款：代表选举方式 -/


/-- 按第97条后半句保留六类直接选举单位，不能把设区市加入；选民资格由选举法及具体事实另外认定。 -/
@[legal_model] def directDistricts : List District := [.county,.undividedCity,.municipalDistrict,.township,.ethnicTownship,.town]

/-- 第97条第一款明列由下一级人大选举代表的地方层级，仅列举该条所称类别。 -/
@[legal_model] def indirectDistricts : List District := [.province,.municipality,.dividedCity]

/-- 按第97条明列层级区分选举方式，不判断某次选举的程序是否合法。 -/
@[legal_model] def electionMethod (d : District) : Election :=
  if directDistricts.contains d then .direct else .lowerCongress

@[legal_source] def indirectElectionScopeSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨97,0⟩,"1"⟩
  quotation := "省、直辖市、设区的市的人民代表大会代表由下一级的人民代表大会选举；"

def indirectElectionReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := indirectElectionScopeSource
  methods := [.literal]
  conclusion := "省、直辖市和设区的市的人大代表由下一级人大选举。"
  scopeNote := "第97条第一款前段；不把间接选举泛化到未列举的单位。"

@[legal_model] def indirectElectionScope : CnLaw.LegalModel (List District) :=
  ⟨indirectElectionReading, indirectDistricts⟩

@[legal_model] def indirectElectionMapping : CnLaw.LegalModel.EnumerationMapping indirectElectionScope :=
  { entries := [("省",[.province]), ("直辖市",[.municipality]), ("设区的市",[.dividedCity])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }



@[legal_source] def directElectionScopeSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨97,0⟩,"1"⟩
  quotation := "县、不设区的市、市辖区、乡、民族乡、镇的人民代表大会代表由选民直接选举。"

def directElectionReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := directElectionScopeSource
  methods := [.literal]
  conclusion := "县、不设区的市、市辖区、乡、民族乡和镇的人大代表由选民直接选举。"
  scopeNote := "第97条第一款后段；实际选民资格另行核定。"

@[legal_model] def directElectionScope : CnLaw.LegalModel (List District) :=
  ⟨directElectionReading, directDistricts⟩

@[legal_model] def directElectionMapping : CnLaw.LegalModel.EnumerationMapping directElectionScope :=
  { entries := [("县",[.county]), ("不设区的市",[.undividedCity]), ("市辖区",[.municipalDistrict]), ("乡",[.township]), ("民族乡",[.ethnicTownship]), ("镇",[.town])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }



@[legal_source] def source2018Art97p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨97,0⟩,"1"⟩
  quotation := "省、直辖市、设区的市的人民代表大会代表由下一级的人民代表大会选举；县、不设区的市、市辖区、乡、民族乡、镇的人民代表大会代表由选民直接选举。"

def electionMethodReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := source2018Art97p1
  methods := [.literal]
  conclusion := "两段列举互相区分下一级人大选举与选民直接选举。"
  scopeNote := "按第97条第一款明列的九类行政单位；不推定未建模类别的规则。"
  externalFacts := ["具体人大所属行政单位。"]

@[legal_model] def electionMethodModelBinding :=
  CnLaw.LegalModel.mk electionMethodReading (electionMethod)

/-- 层级与选举方式的关联必须完整保留；不分别比较九个层级和两个选举方式。 -/
@[legal_model] def electionMethodPairs : CnLaw.LegalModel (List (District × Election)) :=
  CnLaw.LegalModel.mk electionMethodReading
    ((indirectDistricts ++ directDistricts).map (fun district => (district,electionMethod district)))

@[legal_model] def electionMethodPairMapping : CnLaw.LegalModel.EnumerationMapping electionMethodPairs :=
  { entries := [("由下一级的人民代表大会选举",[(.province,.lowerCongress),(.municipality,.lowerCongress),(.dividedCity,.lowerCongress)]),
      ("由选民直接选举",[(.county,.direct),(.undividedCity,.direct),(.municipalDistrict,.direct),(.township,.direct),(.ethnicTownship,.direct),(.town,.direct)])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-! ### 模型回归 -/

-- 设置区的市走下一级人大选举路径，避免把所有市视为直接选举。
example : electionMethod .dividedCity = .lowerCongress := by decide
-- 不设区的市走直接选举路径；共同的“市”后缀不足以确定方式。
example : electionMethod .undividedCity = .direct := by decide

/-! ## 第97条第二款：名额与产生办法 -/


/-- 第97条第二款把名额和产生办法两个事项转交法律规定，类型列表不包含名额数字或选举程序细节。 -/
@[legal_model] def statutoryElectionMatters : List ElectionMatter := [.allocation,.method]

@[legal_source] def electionMattersScopeSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨97,0⟩,"2"⟩
  quotation := "地方各级人民代表大会代表名额和代表产生办法由法律规定。"

def electionMattersReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := electionMattersScopeSource
  methods := [.literal]
  conclusion := "地方人大代表名额、代表产生办法两项均由法律规定。"
  scopeNote := "仅规定法定事项，不直接推定名额或具体程序。"

@[legal_model] def electionMattersScope : CnLaw.LegalModel (List ElectionMatter) :=
  ⟨electionMattersReading, statutoryElectionMatters⟩

@[legal_model] def electionMattersMapping : CnLaw.LegalModel.EnumerationMapping electionMattersScope :=
  { entries := [("代表名额",[.allocation]), ("代表产生办法",[.method])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }



/-! ### 模型回归 -/

-- 第二款恰好列出名额与产生办法两个依法规定事项。
example : statutoryElectionMatters = [.allocation,.method] := by decide

/-! ## 第98条：各版届期（共用计算、不共用版别法源） -/


/-- 1982年制定文本第98条。 -/
@[legal_source] def enactedTermSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","1982-12-04",⟨98,0⟩,"1"⟩
  quotation := "省、直辖市、设区的市的人民代表大会每届任期五年。县、不设区的市、市辖区、乡、民族乡、镇的人民代表大会每届任期三年。"

/-- 1993年修正案第11条给出的第98条新文；不是独立公布的全文。 -/
@[legal_source] def amended1993TermSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","1993-03-29",⟨98,0⟩,"1"⟩
  quotation := "省、直辖市、县、市、市辖区的人民代表大会每届任期五年。乡、民族乡、镇的人民代表大会每届任期三年。"

/-- 2004年修正案第30条，另有该版正文。 -/
@[legal_source] def amended2004TermSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2004-03-14",⟨98,0⟩,"1"⟩
  quotation := "地方各级人民代表大会每届任期五年。"

@[legal_source] def currentTermSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨98,0⟩,"1"⟩
  quotation := "地方各级人民代表大会每届任期五年。"

/-- 版本选择法源；相同条文的两个版本依然有各自的定位。 -/
@[legal_model] def termSource : Edition → CnLaw.LawSource.SourceText
  | ⟨.enacted1982, _⟩ => enactedTermSource
  | ⟨.amended1993, _⟩ => amended1993TermSource
  | ⟨.amended2004, _⟩ => amended2004TermSource
  | ⟨.amended2018, _⟩ => currentTermSource

/-- 同一届期模型的版本化解释；即使2004、2018内容相同，也各自绑定独立原文。 -/
def termReading (e : Edition) : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText :=
  { source := termSource e, methods := [.literal,.historical]
    conclusion := match e with
      | ⟨.enacted1982, _⟩ => "省、直辖市、设区的市五年；其余明列地方人大三年。"
      | ⟨.amended1993, _⟩ => "省、直辖市、县、市、市辖区五年；乡、民族乡、镇三年。"
      | ⟨.amended2004, _⟩ | ⟨.amended2018, _⟩ => "地方各级人民代表大会每届任期均为五年。"
    scopeNote := "各自宪法版本的通常届期，按届期条文选择范围，不以选举方式作为法律依据。"
    assumptions := ["1993年的市用现有两类市表示；2004和2018均在已建模的九类地方层级内核验。"]
    externalFacts := ["所适用的宪法版本和该人大实际行政层级。"] }

/-- 各版只改变五年届期的明列范围。不把选举方式当成届期的独立法律依据。 -/
@[legal_model] def fiveYearDistricts : Edition → List District
  | ⟨.enacted1982, _⟩ => [.province,.municipality,.dividedCity]
  | ⟨.amended1993, _⟩ => [.province,.municipality,.dividedCity,.county,.undividedCity,.municipalDistrict]
  | ⟨.amended2004, _⟩ | ⟨.amended2018, _⟩ => [.province,.municipality,.dividedCity,.county,.undividedCity,.municipalDistrict,.township,.ethnicTownship,.town]

/-- 共有届期计算，版本仅提供适用范围。 -/
@[legal_model] def termYears (e : Edition) (d : District) : Nat :=
  if (fiveYearDistricts e).contains d then 5 else 3

/-- 历史版本无结构化 Norm 时，仍保留类型化模型及各版原文绑定。 -/
@[legal_model] def enactedTermBinding : CnLaw.LegalModel (District → Nat) :=
  ⟨termReading .enacted1982, termYears .enacted1982⟩

@[legal_model] def enactedTermScope : CnLaw.LegalModel (List District) :=
  ⟨termReading .enacted1982, fiveYearDistricts .enacted1982⟩

@[legal_model] def enactedTermScopeMapping : CnLaw.LegalModel.EnumerationMapping enactedTermScope :=
  { entries := [("省",[.province]), ("直辖市",[.municipality]), ("设区的市",[.dividedCity])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def enactedThreeYearScope : CnLaw.LegalModel (List District) :=
  ⟨{ (termReading .enacted1982) with source := ⟨(termSource .enacted1982).provision,
       "县、不设区的市、市辖区、乡、民族乡、镇的人民代表大会每届任期三年。"⟩ },
   (indirectDistricts ++ directDistricts).filter (fun district => termYears .enacted1982 district == 3)⟩

@[legal_model] def enactedThreeYearMapping : CnLaw.LegalModel.EnumerationMapping enactedThreeYearScope :=
  { entries := [("县",[.county]), ("不设区的市",[.undividedCity]), ("市辖区",[.municipalDistrict]), ("乡",[.township]), ("民族乡",[.ethnicTownship]), ("镇",[.town])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }



@[legal_model] def amended1993TermBinding : CnLaw.LegalModel (District → Nat) :=
  ⟨termReading .amended1993, termYears .amended1993⟩

@[legal_model] def amended1993TermScope : CnLaw.LegalModel (List District) :=
  ⟨termReading .amended1993, fiveYearDistricts .amended1993⟩

@[legal_model] def amended1993TermScopeMapping : CnLaw.LegalModel.EnumerationMapping amended1993TermScope :=
  { entries := [("省",[.province]), ("直辖市",[.municipality]), ("县",[.county]), ("市",[.dividedCity,.undividedCity]), ("市辖区",[.municipalDistrict])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def amended1993ThreeYearScope : CnLaw.LegalModel (List District) :=
  ⟨{ (termReading .amended1993) with source := ⟨(termSource .amended1993).provision,
       "乡、民族乡、镇的人民代表大会每届任期三年。"⟩ },
   (indirectDistricts ++ directDistricts).filter (fun district => termYears .amended1993 district == 3)⟩

@[legal_model] def amended1993ThreeYearMapping : CnLaw.LegalModel.EnumerationMapping amended1993ThreeYearScope :=
  { entries := [("乡",[.township]), ("民族乡",[.ethnicTownship]), ("镇",[.town])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }



@[legal_model] def amended2004TermBinding : CnLaw.LegalModel (District → Nat) :=
  ⟨termReading .amended2004, termYears .amended2004⟩

@[legal_model] def amended2004TermScope : CnLaw.LegalModel (List District) :=
  ⟨termReading .amended2004, fiveYearDistricts .amended2004⟩

@[legal_model] def amended2004TermScopeMapping : CnLaw.LegalModel.EnumerationMapping amended2004TermScope :=
  { entries := [("地方各级人民代表大会",[.province,.municipality,.dividedCity,.county,.undividedCity,.municipalDistrict,.township,.ethnicTownship,.town])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }



/-- 2018年各类地方人大届期均以同一法定值核验。 -/
@[legal_model] def currentTermBinding : CnLaw.LegalModel (Nat) :=
  ⟨termReading .amended2018, termYears .amended2018 .county⟩

@[legal_model] def currentTermScope : CnLaw.LegalModel (List District) :=
  ⟨termReading .amended2018, fiveYearDistricts .amended2018⟩

@[legal_model] def currentTermScopeMapping : CnLaw.LegalModel.EnumerationMapping currentTermScope :=
  { entries := [("地方各级人民代表大会",[.province,.municipality,.dividedCity,.county,.undividedCity,.municipalDistrict,.township,.ethnicTownship,.town])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }



/-! ### 模型回归 -/

-- 1982年县届期三年，不能将现行五年规则倒投旧版。
example : termYears .enacted1982 .county = 3 := by decide
-- 1993修正后县届期五年，而非仍按1982年间接或直接选举推导。
example : termYears .amended1993 .county = 5 := by decide
-- 2004统一五年后乡人大同样五年。
example : termYears .amended2004 .township = 5 := by decide

/-! ## 第99条第一至三款：分别限定的地方人大职权（共用三态模型） -/


/-- 各事实对应同一拟议行为。第99条的条件按各款分别规定；
不适当、同级、行政区域、依法权限以及适合民族特点均须外部核定。
inRegion 表示行为涉及本行政区域，legalPower 表示对应行为具备法定权限，sameLevel 与 inappropriate 是本级常委会决定监督的两个前提，suitable 限民族乡具体措施。模型按不同行为使用相应参数，而不是把所有前提套用每款。 -/
@[legal_model] def competence (f : Function) (level : Option Level) (district : Option District)
    (inRegion legalPower sameLevel inappropriate suitable : FactStatus) : FactStatus :=
  let countyPlus := requiresStandingCommittee .congress level
  match f with
  | .ensureCompliance => inRegion
  | .publishResolution | .passResolution | .reviewLocalPlan | .decideLocalPlan => legalPower
  | .reviewDevelopmentPlan | .approveDevelopmentPlan | .reviewBudget | .approveBudget
  | .reviewExecutionReport | .approveExecutionReport => countyPlus.and inRegion
  | .alterCommitteeDecision | .revokeCommitteeDecision => FactStatus.all [countyPlus,sameLevel,inappropriate]
  | .ethnicMeasure => FactStatus.all [
      (district.map (fun d => FactStatus.ofBool (d == .ethnicTownship))).getD .undetermined,
      legalPower,suitable]

@[legal_source] def source2018Art99p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨99,0⟩,"1"⟩
  quotation := "地方各级人民代表大会在本行政区域内，保证宪法、法律、行政法规的遵守和执行；依照法律规定的权限，通过和发布决议，审查和决定地方的经济建设、文化建设和公共事业建设的计划。"

@[legal_source] def source2018Art99p2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨99,0⟩,"2"⟩
  quotation := "县级以上的地方各级人民代表大会审查和批准本行政区域内的国民经济和社会发展计划、预算以及它们的执行情况的报告；有权改变或者撤销本级人民代表大会常务委员会不适当的决定。"

@[legal_source] def source2018Art99p3 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨99,0⟩,"3"⟩
  quotation := "民族乡的人民代表大会可以依照法律规定的权限采取适合民族特点的具体措施。"

def localPowersReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := source2018Art99p1
  methods := [.literal,.systematic]
  conclusion := "三款分别限定本区域遵守执行、依法决定事项、县级以上审查批准及改变撤销本级常委会不适当决定、民族乡依法采取适合民族特点措施。"
  scopeNote := "第99条三个独立适用范围，不能把同级或地域限制任意扩张至别款。"
  supporting := [⟨source2018Art99p2,.relatedProvision,"审查批准与同级常委会决定的监督条件。"⟩,
    ⟨source2018Art99p3,.relatedProvision,"民族乡依法采取适合民族特点措施。"⟩]
  externalFacts := ["地域、层级、依法权限、决定是否同级及不适当、措施是否适合民族特点。"]

@[legal_model] def localPowersModelBinding :=
  CnLaw.LegalModel.mk localPowersReading (competence)

@[legal_model] def ordinaryLocalFunctions : CnLaw.LegalModel (List Function) :=
  ⟨{ source := source2018Art99p1, methods := [.literal]
     conclusion := "本款保证遵守执行、通过发布决议及审查决定地方建设计划。"
     scopeNote := "各前提与对应行为独立核验。" }, [.ensureCompliance,.publishResolution,.passResolution,.reviewLocalPlan,.decideLocalPlan]⟩

@[legal_model] def ordinaryLocalFunctionMapping : CnLaw.LegalModel.EnumerationMapping ordinaryLocalFunctions :=
  { entries := [("保证宪法、法律、行政法规的遵守和执行",[.ensureCompliance]), ("通过和发布决议",[.passResolution,.publishResolution]), ("审查和决定地方的经济建设、文化建设和公共事业建设的计划",[.reviewLocalPlan,.decideLocalPlan])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def countyPlusFunctions : CnLaw.LegalModel (List Function) :=
  ⟨{ source := source2018Art99p2, methods := [.literal]
     conclusion := "县级以上审查批准计划、预算及执行报告，改变或撤销本级常委会不适当决定。"
     scopeNote := "地域、层级、同级及不适当事实按各项分别核定。" }, [.reviewDevelopmentPlan,.approveDevelopmentPlan,.reviewBudget,.approveBudget,.reviewExecutionReport,.approveExecutionReport,.alterCommitteeDecision,.revokeCommitteeDecision]⟩

@[legal_model] def countyPlusFunctionMapping : CnLaw.LegalModel.EnumerationMapping countyPlusFunctions :=
  { entries := [("审查和批准本行政区域内的国民经济和社会发展计划、预算以及它们的执行情况的报告",[.reviewDevelopmentPlan,.approveDevelopmentPlan,.reviewBudget,.approveBudget,.reviewExecutionReport,.approveExecutionReport]), ("改变或者撤销本级人民代表大会常务委员会不适当的决定",[.alterCommitteeDecision,.revokeCommitteeDecision])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def ethnicTownshipFunctions : CnLaw.LegalModel (List Function) :=
  ⟨{ source := source2018Art99p3, methods := [.literal]
     conclusion := "民族乡人大可依法采取适合民族特点的具体措施。"
     scopeNote := "依法权限与具体措施的适合性另查。" }, [.ethnicMeasure]⟩

@[legal_model] def ethnicTownshipFunctionMapping : CnLaw.LegalModel.EnumerationMapping ethnicTownshipFunctions :=
  { entries := [("采取适合民族特点的具体措施",[.ethnicMeasure])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }



@[legal_source] def budgetScopeSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨99,0⟩,"2"⟩
  quotation := "县级以上的地方各级人民代表大会审查和批准本行政区域内的国民经济和社会发展计划、预算以及它们的执行情况的报告；"

def budgetReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := budgetScopeSource
  methods := [.literal]
  conclusion := "县级以上含县级；审查批准预算、发展计划及执行情况报告限本行政区域。"
  scopeNote := "第99条第二款前段，仅所列审查批准事项。"
  externalFacts := ["地方人大实际层级及事项是否属于本行政区域。"]

/-- 第99条第二款的审查批准范围，地域条件由具体事实提供。 -/
@[legal_model] def budgetScope : CnLaw.LegalModel (List Level) :=
  ⟨budgetReading, [Level.belowCounty,.county,.aboveCounty].filter fun level =>
    competence .approveBudget (some level) none .established .undetermined .undetermined .undetermined .undetermined == .established⟩

@[legal_model] def budgetScopeMapping : CnLaw.LegalModel.EnumerationMapping budgetScope :=
  { entries := [("县级以上",[.county,.aboveCounty])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }



/-! ### 模型回归 -/

-- 县级、同级等部分事实已知时，仍缺乏不适当认定，本项不能默认为可撤销。
example : competence .revokeCommitteeDecision (some .county) none .undetermined .undetermined .established .undetermined .undetermined = .undetermined := by decide
-- 即便层级和地域适当，依法权限未经认定，不自动满足通过决议的条件。
example : competence .passResolution (some .county) none .established .undetermined .undetermined .undetermined .undetermined = .undetermined := by decide
-- 预算审查批准须对应本行政区域；未知地域不自动成立。
example : competence .approveBudget (some .county) none .undetermined .undetermined .undetermined .undetermined .undetermined = .undetermined := by decide

/-! ## 共享动作概念的本条解释适配
只提供该法律语境下的动作词义成分，不改变主体、对象、程序及外部事实条件。 -/

@[legal_model] def localCongressActionConcepts : CnLaw.LegalModel (Function → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk localPowersModelBinding.reading
    (fun
      | .ensureCompliance => [.guarantee,.comply,.implement]
      | .publishResolution => [.publish]
      | .passResolution => [.pass]
      | .reviewLocalPlan => [.examine]
      | .decideLocalPlan => [.decide]
      | .reviewDevelopmentPlan => [.examine]
      | .approveDevelopmentPlan => [.approve]
      | .reviewBudget => [.examine]
      | .approveBudget => [.approve]
      | .reviewExecutionReport => [.examine]
      | .approveExecutionReport => [.approve]
      | .alterCommitteeDecision => [.change]
      | .revokeCommitteeDecision => [.revoke]
      | .ethnicMeasure => [.takeMeasure])


end CnLaw.Semantics.Constitution.LocalOrgans.DeputiesAndPowers
