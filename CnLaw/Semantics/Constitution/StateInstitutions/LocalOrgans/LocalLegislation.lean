import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.DeputiesAndPowers
import CnLaw.Semantics.Constitutional.Legislation.LocalLegislation

/-!
# 形式化范围：中华人民共和国宪法第100条
- 2004年文本第一款及2018年文本第一、二款：地方性法规制定权、不抵触条件、备案与批准。
- 2018年修正案第47条增列设区的市地方性法规制定权。
- 配套来源：2023年立法法第11、80、81、82条中的普通地方立法权限；复用既有模型，不覆盖该法全部程序。

## 法律版本、权限和程序分层
2004年第100条与2018年第一款的省级地方立法规则分别留存；2018年新增第二款设区的市规则。
模型仅核对所引条文中的主体和不抵触范围：省级与设区的市所需比较的上位法不完全相同。
备案和批准不是相互替代的程序，设区的市须由省级人大常委会批准后施行；事实未知时不得推断程序已完成。
普通地方立法的事项、权限及“法律另有规定”由2023年立法法规则补充，桥接复用原有计算而非复制规则；
适用法律的版本与具体地方需要、抵触认定及程序状态均需外部核实。回归区分旧版未明列、新版依法可能成立和程序缺证。
本模块不判断历史上全部地方立法授权，也不否定其他法律规定的特定权限。
-/
namespace CnLaw.Semantics.Constitution.LocalOrgans.LocalLegislation

open CnLaw CnLaw.Organization
/-- 本专题核对2004及2018版第100条；其他版本不自动采用这两个文本。 -/
@[legal_auxiliary "复用宪法统一版别身份，仅接收本专题有法源的两个版本"]
abbrev Edition := CnLaw.Semantics.Constitution.ScopedEdition [.amended2004, .amended2018]

/-! ## 共用类型（非独立法律判断） -/

/-- 按第100条明列的省级相关范围及设区的市区分输入；省类用语的具体行政区事实须另核。 -/
@[legal_model, legal_non_action] inductive Region where | province | municipality | dividedCity deriving DecidableEq

/-- 第100条地方性法规的制定主体类别，具体授权须依相应法律。 -/
@[legal_model, legal_non_action] inductive Body where | congress | standingCommittee deriving DecidableEq

/-- 第100条不抵触要求所指规范种类；实际位阶和冲突另行证明。 -/
@[legal_model, legal_non_action] inductive HigherSource where | constitution | statute | administrativeRegulation | provincialRegulation
  deriving DecidableEq

/-- 备案与批准是不同程序，不以完成备案代替法定批准。 -/
@[legal_model, legal_action] inductive Procedure where | fileWithNationalSC | provincialApprovalBeforeEffect deriving DecidableEq

/-! ## 第100条第一、二款：地方立法权限及历史版本（共用三态模型） -/


@[legal_model] def expressRegions (edition : Edition) : List Region :=
  [.province,.municipality] ++ (if edition == .amended2018 then [.dividedCity] else [])

/-- 依第100条列明的主体范围确定机关类别，不判断具体人员或措施。 -/
@[legal_model] def expressBodies : List Body := [.congress,.standingCommittee]

/-- 依主体及地区区分不抵触的规范范围，是否抵触由外部核定。 -/
@[legal_model] def superiorSources (region : Region) : List HigherSource :=
  [.constitution,.statute,.administrativeRegulation] ++
    (if region == .dividedCity then [.provincialRegulation] else [])

/-- 省级与设区的市的不同法定程序，不作具体程序完成推定。 -/
@[legal_model] def requiredProcedure (region : Region) : Procedure :=
  if region == .dividedCity then .provincialApprovalBeforeEffect else .fileWithNationalSC

/-- 仅核验本条明列制定权限及不抵触条件。相应法源的抵触认定须由外部证据提供。
先按版本与主体判断条文明列范围，再要求各项不抵触证据；设区的市的依法条件单独输入。不抵触事实未知不推出合法。 -/
@[legal_model] def competence (edition : Edition) (region : Region) (body : Body)
    (compatible : HigherSource → FactStatus) (statutoryScope : FactStatus) : FactStatus :=
  FactStatus.all ([.ofBool ((expressRegions edition).contains region && expressBodies.contains body),
    if region == .dividedCity then statutoryScope else .established] ++
    (superiorSources region).map compatible)

/-- 第2款生效前的批准由本省、自治区常委会作出；第1款备案另行核查。
按第100条区分省级备案及市级批准后施行。两个输入都描述本次法规的事实；非相关程序不能替代应满足的程序。 -/
@[legal_model] def proceduralCompliance (region : Region) (filedWithNationalSC approvedByOwnProvincialSCBeforeEffect : FactStatus) :=
  match requiredProcedure region with
  | .fileWithNationalSC => filedWithNationalSC
  | .provincialApprovalBeforeEffect => approvedByOwnProvincialSCBeforeEffect

@[legal_source] def provincialLegislationScopeSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨100,0⟩,"1"⟩
  quotation := "省、直辖市的人民代表大会和它们的常务委员会，在不同宪法、法律、行政法规相抵触的前提下，可以制定地方性法规，报全国人民代表大会常务委员会备案。"

def provincialLegislationReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := provincialLegislationScopeSource
  methods := [.literal]
  conclusion := "省、直辖市人大及常委会在不抵触三类上位法的前提下可制定地方性法规，报全国人大常委会备案。"
  scopeNote := "宪法第100条第一款明示的主体，并非所有其他法源的主体名录。"
  externalFacts := ["不抵触的事实判断及实际备案情况。"]

/-- 按法定程序分别声明各款的明列范围和上位法清单。 -/
@[legal_model] def provincialLegislationScope : CnLaw.LegalModel (List Region) :=
  ⟨provincialLegislationReading, (expressRegions .amended2018).filter (fun region => requiredProcedure region == .fileWithNationalSC)⟩

@[legal_model] def provincialRegionMapping : CnLaw.LegalModel.EnumerationMapping provincialLegislationScope :=
  { entries := [("省",[.province]), ("直辖市",[.municipality])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def provincialBodies : CnLaw.LegalModel (List Body) :=
  CnLaw.LegalModel.mk provincialLegislationReading expressBodies

@[legal_model] def provincialBodyMapping : CnLaw.LegalModel.EnumerationMapping provincialBodies :=
  { entries := [("人民代表大会",[.congress]), ("它们的常务委员会",[.standingCommittee])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def provincialHigherSources : CnLaw.LegalModel (List HigherSource) :=
  CnLaw.LegalModel.mk provincialLegislationReading (superiorSources .province)

@[legal_model] def provincialHigherSourceMapping : CnLaw.LegalModel.EnumerationMapping provincialHigherSources :=
  { entries := [("宪法",[.constitution]), ("法律",[.statute]), ("行政法规",[.administrativeRegulation])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def provincialProcedures : CnLaw.LegalModel (List Procedure) :=
  CnLaw.LegalModel.mk provincialLegislationReading [requiredProcedure .province]

@[legal_model] def provincialProcedureMapping : CnLaw.LegalModel.EnumerationMapping provincialProcedures :=
  { entries := [("报全国人民代表大会常务委员会备案",[.fileWithNationalSC])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }



@[legal_source] def cityLegislationScopeSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨100,0⟩,"2"⟩
  quotation := "设区的市的人民代表大会和它们的常务委员会，在不同宪法、法律、行政法规和本省、自治区的地方性法规相抵触的前提下，可以依照法律规定制定地方性法规，报本省、自治区人民代表大会常务委员会批准后施行。"

def cityLegislationReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := cityLegislationScopeSource
  methods := [.literal]
  conclusion := "设区市人大及常委会依法制定地方性法规，须不抵触四类上位法，并经本省、自治区常委会批准后施行。"
  scopeNote := "宪法第100条第二款，不将备案等同于批准。"
  externalFacts := ["权限依据、四类规范抵触认定、批准机关及批准时间。"]

@[legal_model] def cityLegislationScope : CnLaw.LegalModel (List Region) :=
  ⟨cityLegislationReading, (expressRegions .amended2018).filter (fun region => requiredProcedure region == .provincialApprovalBeforeEffect)⟩

@[legal_model] def cityRegionMapping : CnLaw.LegalModel.EnumerationMapping cityLegislationScope :=
  { entries := [("设区的市",[.dividedCity])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def cityBodies : CnLaw.LegalModel (List Body) :=
  CnLaw.LegalModel.mk cityLegislationReading expressBodies

@[legal_model] def cityBodyMapping : CnLaw.LegalModel.EnumerationMapping cityBodies :=
  { entries := [("人民代表大会",[.congress]), ("它们的常务委员会",[.standingCommittee])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def cityHigherSources : CnLaw.LegalModel (List HigherSource) :=
  CnLaw.LegalModel.mk cityLegislationReading (superiorSources .dividedCity)

@[legal_model] def cityHigherSourceMapping : CnLaw.LegalModel.EnumerationMapping cityHigherSources :=
  { entries := [("宪法",[.constitution]), ("法律",[.statute]), ("行政法规",[.administrativeRegulation]), ("本省、自治区的地方性法规",[.provincialRegulation])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def cityProcedures : CnLaw.LegalModel (List Procedure) :=
  CnLaw.LegalModel.mk cityLegislationReading [requiredProcedure .dividedCity]

@[legal_model] def cityProcedureMapping : CnLaw.LegalModel.EnumerationMapping cityProcedures :=
  { entries := [("报本省、自治区人民代表大会常务委员会批准后施行",[.provincialApprovalBeforeEffect])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }



@[legal_source] def source2004Art100p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2004-03-14",⟨100,0⟩,"1"⟩
  quotation := "省、直辖市的人民代表大会和它们的常务委员会，在不同宪法、法律、行政法规相抵触的前提下，可以制定地方性法规，报全国人民代表大会常务委员会备案。"

def ordinaryLocalPowersReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := provincialLegislationScopeSource
  methods := [.literal,.systematic,.historical]
  conclusion := "分别检查制定机关、抵触范围和程序：设区市另受依法权限与本省、自治区地方性法规限制，批准后施行。"
  scopeNote := "现行两款与2004年第一款对照；不把未核定的兼容或权限当成已建立，也不宣称实际批准。"
  supporting := [⟨cityLegislationScopeSource,.relatedProvision,"2018年增列设区市路径。"⟩,
    ⟨source2004Art100p1,.historicalText,"2004年文本未明列设区市；不据此否定其他法源的权限。"⟩]
  externalFacts := ["适用版本、机关与地域、各上位法抵触认定、设区市法定权限、实际备案或批准。"]

@[legal_model] def ordinaryLocalPowersModelBinding :=
  CnLaw.LegalModel.mk ordinaryLocalPowersReading ((competence, expressRegions, expressBodies, superiorSources, requiredProcedure, proceduralCompliance))

def historicLocalRegionsReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := source2004Art100p1
  methods := [.literal,.historical]
  conclusion := "2004年宪法第100条仅明列省、直辖市人大及常委会；现行第二款系后来增列。"
  scopeNote := "2004年宪法条文的明列范围，不推定设区市在其他法源下无任何权限。"

@[legal_model] def historicLocalRegionsBinding :=
  CnLaw.LegalModel.mk historicLocalRegionsReading (expressRegions .amended2004)

@[legal_model] def historicRegionMapping : CnLaw.LegalModel.EnumerationMapping historicLocalRegionsBinding :=
  { entries := [("省",[.province]), ("直辖市",[.municipality])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }



/-! ### 模型回归 -/

-- 2004年该条未明列设区的市权限，不能自动套用2018新增第二款。
example : competence .amended2004 .dividedCity .congress (fun _ => .established) .established = .negated := by decide
-- 2018年设区的市虽已纳入条文范围，但本省地方性法规的不抵触事实未经认定，结果仍待定。
example : competence .amended2018 .dividedCity .congress
  (fun s => if s == .provincialRegulation then .undetermined else .established) .established = .undetermined := by decide
-- 已备案不等于省级常委会已经批准，批准未知就不能认定市级法规程序完成。
example : proceduralCompliance .dividedCity .established .undetermined = .undetermined := by decide
-- 主体和版本符合时仍缺依法权限，模型保持未定。
example : competence .amended2018 .dividedCity .congress (fun _ => .established) .undetermined = .undetermined := by decide

/-! ## 第100条与2023年立法法：普通地方立法权限的配套解释 -/


/-- 2023年立法法的普通地方立法模型同时包含更多法定条件。
这里仅说明在该法已核定具备普通立法权限时，可满足本条相应兼容条件的布尔部分。
使用配套立法法模型核对普通地方立法权限；LocalFacts 含需要、规范相容及特别规定等，不从宪法条文直接猜测其值。 -/
@[legal_model] def statutoryCompetence (region : Region) (facts : Legislation.LocalLegislation.LocalFacts) :=
  Legislation.LocalLegislation.ordinaryLocalCompetence
    (if region == .dividedCity then .city else .province) facts

@[legal_source] def legislationReservedHeading : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_02_035","2023-03-13",⟨11,0⟩,"1"⟩
  quotation := "下列事项只能制定法律："

@[legal_source] def legislationProvinceCompetence : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_02_035","2023-03-13",⟨80,0⟩,"1"⟩
  quotation := "省、自治区、直辖市的人民代表大会及其常务委员会根据本行政区域的具体情况和实际需要，在不同宪法、法律、行政法规相抵触的前提下，可以制定地方性法规。"

@[legal_source] def legislationCityCompetence : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_02_035","2023-03-13",⟨81,0⟩,"1"⟩
  quotation := "设区的市的人民代表大会及其常务委员会根据本市的具体情况和实际需要，在不同宪法、法律、行政法规和本省、自治区的地方性法规相抵触的前提下，可以对城乡建设与管理、生态文明建设、历史文化保护、基层治理等方面的事项制定地方性法规，法律对设区的市制定地方性法规的事项另有规定的，从其规定。"

@[legal_source] def legislationCityStart : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_02_035","2023-03-13",⟨81,0⟩,"3"⟩
  quotation := "除省、自治区的人民政府所在地的市，经济特区所在地的市和国务院已经批准的较大的市以外，其他设区的市开始制定地方性法规的具体步骤和时间，由省、自治区的人民代表大会常务委员会综合考虑本省、自治区所辖的设区的市的人口数量、地域面积、经济社会发展情况以及立法需求、立法能力等因素确定，并报全国人民代表大会常务委员会和国务院备案。"

@[legal_source] def legislationLocalMatters : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_02_035","2023-03-13",⟨82,0⟩,"1"⟩
  quotation := "地方性法规可以就下列事项作出规定：（一）为执行法律、行政法规的规定，需要根据本行政区域的实际情况作具体规定的事项；（二）属于地方性事务需要制定地方性法规的事项。"

@[legal_source] def legislationPriorRoute : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_02_035","2023-03-13",⟨82,0⟩,"2"⟩
  quotation := "除本法第十一条规定的事项外，其他事项国家尚未制定法律或者行政法规的，省、自治区、直辖市和设区的市、自治州根据本地方的具体情况和实际需要，可以先制定地方性法规。"

@[legal_source] def legislationCityMatterLimit : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_02_035","2023-03-13",⟨82,0⟩,"3"⟩
  quotation := "设区的市、自治州根据本条第一款、第二款制定地方性法规，限于本法第八十一条第一款规定的事项。"

def ordinaryLocalLawBridgeReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := cityLegislationScopeSource
  methods := [.systematic,.literal]
  conclusion := "普通地方立法权限还取决于立法法明示的实际需要、事项范围、启动权限、法定保留及三类立法路径；不得仅据宪法机关名称推出权限。"
  scopeNote := "2023年立法法规范与2018年宪法的省、直辖市、设区市普通立法权限交集；此处仅处理已核定布尔前提，不判断自治州独立授权、批准、生效或个案事实。"
  supporting := [⟨provincialLegislationScopeSource,.relatedProvision,"宪法第100条第一款的制定权。"⟩,
    ⟨legislationReservedHeading,.companionNorm,"立法保留规则；具体事项的归类另行核定，不凭标题判定。"⟩,
    ⟨legislationProvinceCompetence,.companionNorm,"第80条实际需要与不抵触条件。"⟩,
    ⟨legislationCityCompetence,.companionNorm,"第81条第一款事项范围、另有规定及抵触条件。"⟩,
    ⟨legislationCityStart,.companionNorm,"第81条第三款启动步骤与时间。"⟩,
    ⟨legislationLocalMatters,.companionNorm,"第82条第一款实施上位法及地方事务路径。"⟩,
    ⟨legislationPriorRoute,.companionNorm,"第82条第二款先行立法及法定保留例外。"⟩,
    ⟨legislationCityMatterLimit,.companionNorm,"第82条第三款再次限定设区市事项范围。"⟩]
  assumptions := ["布尔输入均是外部已经核定的前提；未核定不能直接选择布尔值，本绑定不代替三态宪法权限判断。"]
  externalFacts := ["实际需要、兼容性、事项分类、特别法适用及启动依据、国家规范是否已经制定。"]

@[legal_model] def ordinaryLocalLawBridgeModelBinding :=
  CnLaw.LegalModel.mk ordinaryLocalLawBridgeReading (statutoryCompetence)


/-! ### 模型回归 -/

-- 对任意给定地方事实，将立法法第11条保留事项设为真时，设区的市普通立法权限必为否；直接复用既有排除定理。
example (facts : Legislation.LocalLegislation.LocalFacts) :
    statutoryCompetence .dividedCity {facts with art11Reserved := true} = false := by
  exact Legislation.LocalLegislation.reserved_matter_excluded .city facts

/-! ## 共享动作概念的本条解释适配
只提供该法律语境下的动作词义成分，不改变主体、对象、程序及外部事实条件。 -/

@[legal_model] def localLegislationActionConcepts : CnLaw.LegalModel (Procedure → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk ordinaryLocalPowersModelBinding.reading
    (fun
      | .fileWithNationalSC => [.file]
      | .provincialApprovalBeforeEffect => [.approve])


end CnLaw.Semantics.Constitution.LocalOrgans.LocalLegislation
