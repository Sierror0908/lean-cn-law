import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Semantics.Constitution.Editions
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers

/-!
# 形式化范围：中华人民共和国宪法第89条第一至十二项
- 2018年文本第一至十二项的明列国务院职权。
- 1982、2004年文本第六、八项与2018年的变化共用一个版本化模型。
- 第一项依法依据、第八项明文开放范围分别判断；对应其他权力/授权在其他专题。
不推定具体措施的合法性。

## 国务院职能与版本化范围
第89条第一至十二项每项有独立的法定动作及对象，执行法律、提案、领导管理、计划预算、外交及其他工作不混同。
同一 Function 类型包含跨版代表性情形，具体版别 item 才决定明列项号；1990年代等未建模版本不由近似版自动补齐。
第一项“根据宪法和法律”保留依据参数，缺依据不得认定实际行政措施合法。
第八项2018年范围改变，不能把2004年“监察”直接保留在2018年国务院名列事项；另行开放授权有独立证据路径。
回归检验错议案相对机关、生态文明建设的版本变化及监察的删移；历史正文核对不能替代历史 Norm。
-/
namespace CnLaw.Semantics.Constitution.CouncilFunctions

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 第一至十二项共用模型
各项的独立法源、解释及适用集合紧随其后。类型及函数全集是建模表示，
不是某一版法条赋予全部职权的结论。
-/

/-- 只建模1982、2004及2018的明列字样；版本选择由相关法源确定，其他历史版本不在此默认外推。 -/
@[legal_auxiliary "复用统一宪法版别身份；不另定义版本或扩大本专题已核对范围"]
abbrev Edition := CnLaw.Semantics.Constitution.ScopedEdition [.enacted1982, .amended2004, .amended2018]

/-- 国务院第89条明列动作和事项的共用表示；跨版构造子全集不是某一版的授权全集。 -/
@[legal_model, legal_action] inductive Function where
  | prescribeMeasures | makeAdministrativeRegulations | issueDecisions | issueOrders
  | submitBill (recipient : OrgId)
  | assignMinistryAndCommissionDuties | leadMinistriesAndCommissions
  | leadNationalAdministrationOutsideDepartments
  | leadLocalAdministrativeOrgans | divideCentralAndProvincialAdministrativePowers
  | prepareDevelopmentPlan | implementDevelopmentPlan | prepareBudget | executeBudget
  | leadAndManageEconomy | leadAndManageUrbanRuralConstruction | leadAndManageEcologicalCivilization
  | leadManageEducation | leadManageScience | leadManageCulture | leadManageHealth | leadManageSports | leadManageFamilyPlanning
  | leadManageCivilAffairs | leadManagePublicSecurity | leadManageJudicialAdministration | leadManageSupervision
  | manageForeignAffairs | concludeTreatiesWithForeignStates | concludeAgreementsWithForeignStates
  | leadManageDefenseConstruction | leadManageEthnicAffairs | safeguardMinorityEquality | safeguardRegionalAutonomy
  | protectOverseasChineseLegitimateInterests | protectReturneeLawfulInterests | protectRelativesLawfulInterests
  deriving DecidableEq, Repr

/-- 核对该版本为指定机关明列的职权；提出议案时还核对受案机关。
结合版别、国务院主体及动作映射到明列第1—12项；none 表示本次输入不属于所引用明列模型范围，不否定其它法源授权。 -/
@[legal_model] def item (edition : Edition) (actor : OrgId) (action : Function) : Option Nat := do
  guard (actor == stateCouncilOrgId)
  match action with
  | .prescribeMeasures | .makeAdministrativeRegulations | .issueDecisions | .issueOrders => return 1
  | .submitBill recipient =>
    guard (recipient == npcOrgId || recipient == npcscOrgId)
    return 2
  | .assignMinistryAndCommissionDuties | .leadMinistriesAndCommissions
  | .leadNationalAdministrationOutsideDepartments => return 3
  | .leadLocalAdministrativeOrgans | .divideCentralAndProvincialAdministrativePowers => return 4
  | .prepareDevelopmentPlan | .implementDevelopmentPlan | .prepareBudget | .executeBudget => return 5
  | .leadAndManageEconomy | .leadAndManageUrbanRuralConstruction => return 6
  | .leadAndManageEcologicalCivilization =>
    guard (edition == .amended2018)
    return 6

  | .leadManageEducation | .leadManageScience | .leadManageCulture | .leadManageHealth
  | .leadManageSports | .leadManageFamilyPlanning => return 7
  | .leadManageCivilAffairs | .leadManagePublicSecurity | .leadManageJudicialAdministration => return 8
  | .leadManageSupervision =>
    guard (edition != .amended2018)
    return 8
  | .manageForeignAffairs | .concludeTreatiesWithForeignStates | .concludeAgreementsWithForeignStates => return 9
  | .leadManageDefenseConstruction => return 10
  | .leadManageEthnicAffairs | .safeguardMinorityEquality | .safeguardRegionalAutonomy => return 11
  | .protectOverseasChineseLegitimateInterests | .protectReturneeLawfulInterests | .protectRelativesLawfulInterests => return 12

/-- 供逐项逐版比较的有限代表输入全集，具体行权及另行授予须额外依据。 -/
@[legal_auxiliary "供 item 计算各版明列范围的有限输入全集，不是某版法定权限名单"] def functionUniverse : List Function :=
  [.prescribeMeasures,.makeAdministrativeRegulations,.issueDecisions,.issueOrders,
    .submitBill npcOrgId,.submitBill npcscOrgId,.assignMinistryAndCommissionDuties,.leadMinistriesAndCommissions,
    .leadNationalAdministrationOutsideDepartments,.leadLocalAdministrativeOrgans,.divideCentralAndProvincialAdministrativePowers,
    .prepareDevelopmentPlan,.implementDevelopmentPlan,.prepareBudget,.executeBudget,.leadAndManageEconomy,
    .leadAndManageUrbanRuralConstruction,.leadAndManageEcologicalCivilization,
    .leadManageEducation,.leadManageScience,.leadManageCulture,.leadManageHealth,.leadManageSports,.leadManageFamilyPlanning,
    .leadManageCivilAffairs,.leadManagePublicSecurity,.leadManageJudicialAdministration,.leadManageSupervision,
    .manageForeignAffairs,.concludeTreatiesWithForeignStates,.concludeAgreementsWithForeignStates,.leadManageDefenseConstruction,
    .leadManageEthnicAffairs,.safeguardMinorityEquality,.safeguardRegionalAutonomy,.protectOverseasChineseLegitimateInterests,
    .protectReturneeLawfulInterests,.protectRelativesLawfulInterests]

/-! ## 第89条第1项：行政措施、行政法规及决定命令 -/

@[legal_source] def functionSource1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨89,0⟩,"1"⟩
  quotation := "（一）根据宪法和法律，规定行政措施，制定行政法规，发布决定和命令；"

@[legal_model] def functionBinding1 : LegalModel (List Function) :=
  ⟨{ source := functionSource1, methods := [.literal]
     conclusion := "行政措施、行政法规、决定、命令四类动作均以宪法和法律为依据。"
     scopeNote := "明列动作不意味着具体措施已有合法依据。" }, functionUniverse.filter (fun a => item .amended2018 stateCouncilOrgId a == some 1)⟩

@[legal_model] def functionMapping1 : CnLaw.LegalModel.EnumerationMapping functionBinding1 :=
  { entries := [("规定行政措施",[.prescribeMeasures]), ("制定行政法规",[.makeAdministrativeRegulations]), ("发布决定和命令",[.issueDecisions,.issueOrders])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }


/-- 第89条第1项规定“根据宪法和法律”。具体行为的依据由调用方提供，机关职权归属不能单独证明个案合法。
只有第一项的动作才参与相应依据事实核验；不由行政措施或行政法规名称推断其已取得宪法法律依据。 -/
@[legal_model] def firstItemBasis (actor : OrgId) (action : Function) (basis : FactStatus) :=
  (FactStatus.ofBool (item .amended2018 actor action == some 1)).and basis

@[legal_model] def firstItemBasisBinding : LegalModel (OrgId → Function → FactStatus → FactStatus) :=
  ⟨{ source := functionSource1, methods := [.literal,.systematic]
     conclusion := "明列第一项职权并不替代根据宪法和法律的事实核验。"
     scopeNote := "第89条第一项；配套立法法仅对制定行政法规明确依据，不覆盖所有其他动作。"
     supporting := [⟨⟨⟨.registered "cn_02_035","2023-03-13",⟨72,0⟩,"1"⟩,
       "国务院根据宪法和法律，制定行政法规。"⟩,.companionNorm,"2023年立法法第72条第一款。"⟩]
     externalFacts := ["具体行为的适用法源及依据是否成立。"] }, firstItemBasis⟩

example : firstItemBasis stateCouncilOrgId .makeAdministrativeRegulations .undetermined = .undetermined := by decide

/-! ## 第89条第2项：提出议案 -/

@[legal_source] def functionSource2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨89,0⟩,"1"⟩
  quotation := "（二）向全国人民代表大会或者全国人民代表大会常务委员会提出议案；"

@[legal_model] def functionBinding2 : LegalModel (List Function) :=
  ⟨{ source := functionSource2, methods := [.literal]
     conclusion := "向全国人大或其常委会提出议案，不是最终制定法律。"
     scopeNote := "仅两类受案机关，Function.submitBill 可接收其他机关作为反例。" }, functionUniverse.filter (fun a => item .amended2018 stateCouncilOrgId a == some 2)⟩

@[legal_model] def functionMapping2 : CnLaw.LegalModel.EnumerationMapping functionBinding2 :=
  { entries := [("向全国人民代表大会或者全国人民代表大会常务委员会提出议案",[.submitBill npcOrgId,.submitBill npcscOrgId])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }


example : item .amended2018 stateCouncilOrgId (.submitBill stateCouncilOrgId) = none := by decide

/-! ## 第89条第3项：部门职责与全国性行政工作 -/

@[legal_source] def functionSource3 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨89,0⟩,"1"⟩
  quotation := "（三）规定各部和各委员会的任务和职责，统一领导各部和各委员会的工作，并且领导不属于各部和各委员会的全国性的行政工作；"

@[legal_model] def functionBinding3 : LegalModel (List Function) :=
  ⟨{ source := functionSource3, methods := [.literal]
     conclusion := "规定各部委任务职责、统一领导其工作及不属于各部委的全国性行政工作。"
     scopeNote := "分别保留部门内与部门外的行政工作范围。" }, functionUniverse.filter (fun a => item .amended2018 stateCouncilOrgId a == some 3)⟩

@[legal_model] def functionMapping3 : CnLaw.LegalModel.EnumerationMapping functionBinding3 :=
  { entries := [("规定各部和各委员会的任务和职责",[.assignMinistryAndCommissionDuties]), ("统一领导各部和各委员会的工作",[.leadMinistriesAndCommissions]),
      ("领导不属于各部和各委员会的全国性的行政工作",[.leadNationalAdministrationOutsideDepartments])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }


/-! ## 第89条第4项：地方行政机关及职权划分 -/

@[legal_source] def functionSource4 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨89,0⟩,"1"⟩
  quotation := "（四）统一领导全国地方各级国家行政机关的工作，规定中央和省、自治区、直辖市的国家行政机关的职权的具体划分；"

@[legal_model] def functionBinding4 : LegalModel (List Function) :=
  ⟨{ source := functionSource4, methods := [.literal]
     conclusion := "统一领导全国地方各级国家行政机关，并规定中央与省级行政机关职权的具体划分。"
     scopeNote := "领导与划分是不同的明列动作，非任何地方事务的个案授权。" }, functionUniverse.filter (fun a => item .amended2018 stateCouncilOrgId a == some 4)⟩

@[legal_model] def functionMapping4 : CnLaw.LegalModel.EnumerationMapping functionBinding4 :=
  { entries := [("统一领导全国地方各级国家行政机关的工作",[.leadLocalAdministrativeOrgans]), ("规定中央和省、自治区、直辖市的国家行政机关的职权的具体划分",[.divideCentralAndProvincialAdministrativePowers])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }


/-! ## 第89条第5项：计划与预算 -/

@[legal_source] def functionSource5 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨89,0⟩,"1"⟩
  quotation := "（五）编制和执行国民经济和社会发展计划和国家预算；"

@[legal_model] def functionBinding5 : LegalModel (List Function) :=
  ⟨{ source := functionSource5, methods := [.literal]
     conclusion := "分别明列发展计划和国家预算的编制及执行。"
     scopeNote := "四个动作不等同于最终审批。" }, functionUniverse.filter (fun a => item .amended2018 stateCouncilOrgId a == some 5)⟩

@[legal_model] def functionMapping5 : CnLaw.LegalModel.EnumerationMapping functionBinding5 :=
  { entries := [("编制和执行国民经济和社会发展计划和国家预算",[.prepareDevelopmentPlan,.implementDevelopmentPlan,.prepareBudget,.executeBudget])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }


/-! ## 第89条第6项：经济、城乡及生态文明 -/


@[legal_source] def functionSource6 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨89,0⟩,"1"⟩
  quotation := "（六）领导和管理经济工作和城乡建设、生态文明建设；"

@[legal_model] def functionBinding6 : LegalModel (List Function) :=
  ⟨{ source := functionSource6, methods := [.literal,.historical]
     conclusion := "2018版明确增加生态文明建设，与经济和城乡建设同列。"
     scopeNote := "Function 的生态文明构造子在1982、2004版不属此项。" }, functionUniverse.filter (fun a => item .amended2018 stateCouncilOrgId a == some 6)⟩

@[legal_model] def functionMapping6 : CnLaw.LegalModel.EnumerationMapping functionBinding6 :=
  { entries := [("经济工作",[.leadAndManageEconomy]), ("城乡建设",[.leadAndManageUrbanRuralConstruction]), ("生态文明建设",[.leadAndManageEcologicalCivilization])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }


example : item .amended2004 stateCouncilOrgId .leadAndManageEcologicalCivilization = none := by decide
example : item .amended2018 stateCouncilOrgId .leadAndManageEcologicalCivilization = some 6 := by decide

/-! ## 第89条第7项：教育等六方面 -/

@[legal_source] def functionSource7 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨89,0⟩,"1"⟩
  quotation := "（七）领导和管理教育、科学、文化、卫生、体育和计划生育工作；"

@[legal_model] def functionBinding7 : LegalModel (List Function) :=
  ⟨{ source := functionSource7, methods := [.literal]
     conclusion := "明确列举教育、科学、文化、卫生、体育和计划生育工作。"
     scopeNote := "仅比较该款明列事项。" }, functionUniverse.filter (fun a => item .amended2018 stateCouncilOrgId a == some 7)⟩

@[legal_model] def functionMapping7 : CnLaw.LegalModel.EnumerationMapping functionBinding7 :=
  { entries := [("教育",[.leadManageEducation]), ("科学",[.leadManageScience]), ("文化",[.leadManageCulture]), ("卫生",[.leadManageHealth]), ("体育",[.leadManageSports]), ("计划生育",[.leadManageFamilyPlanning])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }


/-! ## 第89条第8项：民政、公安与司法行政等 -/


@[legal_source] def functionSource8 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨89,0⟩,"1"⟩
  quotation := "（八）领导和管理民政、公安、司法行政等工作；"

@[legal_model] def functionBinding8 : LegalModel (List Function) :=
  ⟨{ source := functionSource8, methods := [.literal,.historical]
     conclusion := "2018版明列民政、公安、司法行政等工作，不再明列监察。"
     scopeNote := "构造子全集跨版保留监察；未明列事项须另有适用依据，不以等字自行授权。" }, functionUniverse.filter (fun a => item .amended2018 stateCouncilOrgId a == some 8)⟩

@[legal_model] def functionMapping8 : CnLaw.LegalModel.EnumerationMapping functionBinding8 :=
  { entries := [("民政",[.leadManageCivilAffairs]), ("公安",[.leadManagePublicSecurity]), ("司法行政",[.leadManageJudicialAdministration])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }


/-- 第89条第8项明列的工作可直接核对。其他事项须有适用于该版本及事项的依据。 -/
@[legal_model] def eighthItemScope (edition : Edition) (action : Function)
    (applicableBasis : Edition → Function → FactStatus) : FactStatus :=
  if item edition stateCouncilOrgId action == some 8 then .established
  else applicableBasis edition action

@[legal_model] def eighthItemScopeBinding : LegalModel (Function → (Edition → Function → FactStatus) → FactStatus) :=
  ⟨{ source := functionSource8, methods := [.literal,.historical]
     conclusion := "明列的三类工作可以核对；其他工作包括未再明列的监察，须另有适用依据。"
     scopeNote := "2018版第八项，不能由等字作无范围的自授权。"
     externalFacts := ["是否另有适用于该版本与具体事项的依据。"] }, eighthItemScope .amended2018⟩

@[legal_source] def source1982Item6 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","1982-12-04",⟨89,0⟩,"1"⟩
  quotation := "（六）领导和管理经济工作和城乡建设；"

@[legal_source] def source1982Item8 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","1982-12-04",⟨89,0⟩,"1"⟩
  quotation := "（八）领导和管理民政、公安、司法行政和监察等工作；"

/-- 两个历史版本保留同一计算与各自第六、八项法源。 -/
@[legal_model] def historicFunctions1982 : LegalModel
    ((OrgId → Function → Option Nat) × (Function → (Edition → Function → FactStatus) → FactStatus)) :=
  ⟨{ source := source1982Item6, methods := [.literal,.historical]
     conclusion := "1982版第六项未列生态文明，第八项明列监察；其他事项不能无证扩张。"
     scopeNote := "仅核对两处变动，对其他项的历史证明仍依既有正文回归。"
     supporting := [⟨source1982Item8,.relatedProvision,"本版第八项。"⟩] },
   (item .enacted1982, eighthItemScope .enacted1982)⟩

@[legal_source] def source2004Item6 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2004-03-14",⟨89,0⟩,"1"⟩
  quotation := "（六）领导和管理经济工作和城乡建设；"

@[legal_source] def source2004Item8 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2004-03-14",⟨89,0⟩,"1"⟩
  quotation := "（八）领导和管理民政、公安、司法行政和监察等工作；"

@[legal_model] def historicFunctions2004 : LegalModel
    ((OrgId → Function → Option Nat) × (Function → (Edition → Function → FactStatus) → FactStatus)) :=
  ⟨{ source := source2004Item6, methods := [.literal,.historical]
     conclusion := "2004版第六项未列生态文明，第八项明列监察；其他事项不能无证扩张。"
     scopeNote := "仅核对两处变动，虽原文同1982版仍保留本版法源。"
     supporting := [⟨source2004Item8,.relatedProvision,"本版第八项。"⟩] },
   (item .amended2004, eighthItemScope .amended2004)⟩

example : item .amended2004 stateCouncilOrgId .leadManageSupervision = some 8 := by decide
example : item .amended2018 stateCouncilOrgId .leadManageSupervision = none := by decide
example : eighthItemScope .amended2018 .leadManageSupervision (fun _ _ => .undetermined) = .undetermined := by decide

@[legal_model] def historicalFunctions1982Item6 : CnLaw.LegalModel (List Function) :=
  ⟨{ source := source1982Item6, methods := [.literal]
     conclusion := "1982版第6项明列职能。"
     scopeNote := "历史文本见证，具体适用与结构化Norm另核。" }, (functionUniverse.filter (fun a => item .enacted1982 stateCouncilOrgId a == some 6))⟩

@[legal_model] def historicalFunctions1982Item6Mapping : CnLaw.LegalModel.EnumerationMapping historicalFunctions1982Item6 :=
  { entries := [("经济工作",[.leadAndManageEconomy]), ("城乡建设",[.leadAndManageUrbanRuralConstruction])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def historicalFunctions1982Item8 : CnLaw.LegalModel (List Function) :=
  ⟨{ source := source1982Item8, methods := [.literal]
     conclusion := "1982版第8项明列职能。"
     scopeNote := "历史文本见证，具体适用与结构化Norm另核。" }, (functionUniverse.filter (fun a => item .enacted1982 stateCouncilOrgId a == some 8))⟩

@[legal_model] def historicalFunctions1982Item8Mapping : CnLaw.LegalModel.EnumerationMapping historicalFunctions1982Item8 :=
  { entries := [("民政",[.leadManageCivilAffairs]), ("公安",[.leadManagePublicSecurity]), ("司法行政",[.leadManageJudicialAdministration]), ("监察",[.leadManageSupervision])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def historicalFunctions2004Item6 : CnLaw.LegalModel (List Function) :=
  ⟨{ source := source2004Item6, methods := [.literal]
     conclusion := "2004版第6项明列职能。"
     scopeNote := "历史文本见证，具体适用与结构化Norm另核。" }, (functionUniverse.filter (fun a => item .amended2004 stateCouncilOrgId a == some 6))⟩

@[legal_model] def historicalFunctions2004Item6Mapping : CnLaw.LegalModel.EnumerationMapping historicalFunctions2004Item6 :=
  { entries := [("经济工作",[.leadAndManageEconomy]), ("城乡建设",[.leadAndManageUrbanRuralConstruction])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def historicalFunctions2004Item8 : CnLaw.LegalModel (List Function) :=
  ⟨{ source := source2004Item8, methods := [.literal]
     conclusion := "2004版第8项明列职能。"
     scopeNote := "历史文本见证，具体适用与结构化Norm另核。" }, (functionUniverse.filter (fun a => item .amended2004 stateCouncilOrgId a == some 8))⟩

@[legal_model] def historicalFunctions2004Item8Mapping : CnLaw.LegalModel.EnumerationMapping historicalFunctions2004Item8 :=
  { entries := [("民政",[.leadManageCivilAffairs]), ("公安",[.leadManagePublicSecurity]), ("司法行政",[.leadManageJudicialAdministration]), ("监察",[.leadManageSupervision])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-! ## 第89条第9项：对外事务及条约协定 -/

@[legal_source] def functionSource9 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨89,0⟩,"1"⟩
  quotation := "（九）管理对外事务，同外国缔结条约和协定；"

@[legal_model] def functionBinding9 : LegalModel (List Function) :=
  ⟨{ source := functionSource9, methods := [.literal]
     conclusion := "管理对外事务并同外国缔结条约和协定。"
     scopeNote := "缔结不等于其他机关的批准、废除程序。" }, functionUniverse.filter (fun a => item .amended2018 stateCouncilOrgId a == some 9)⟩

@[legal_model] def functionMapping9 : CnLaw.LegalModel.EnumerationMapping functionBinding9 :=
  { entries := [("管理对外事务",[.manageForeignAffairs]), ("同外国缔结条约和协定",[.concludeTreatiesWithForeignStates,.concludeAgreementsWithForeignStates])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }


/-! ## 第89条第10项：国防建设 -/

@[legal_source] def functionSource10 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨89,0⟩,"1"⟩
  quotation := "（十）领导和管理国防建设事业；"

@[legal_model] def functionBinding10 : LegalModel (List Function) :=
  ⟨{ source := functionSource10, methods := [.literal]
     conclusion := "领导和管理国防建设事业。"
     scopeNote := "国防建设不等同于最高军事指挥。" }, functionUniverse.filter (fun a => item .amended2018 stateCouncilOrgId a == some 10)⟩

@[legal_model] def functionMapping10 : CnLaw.LegalModel.EnumerationMapping functionBinding10 :=
  { entries := [("领导和管理国防建设事业",[.leadManageDefenseConstruction])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }


/-! ## 第89条第11项：民族事务及两类保障 -/

@[legal_source] def functionSource11 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨89,0⟩,"1"⟩
  quotation := "（十一）领导和管理民族事务，保障少数民族的平等权利和民族自治地方的自治权利；"

@[legal_model] def functionBinding11 : LegalModel (List Function) :=
  ⟨{ source := functionSource11, methods := [.literal]
     conclusion := "领导管理民族事务，保障少数民族平等权利、民族自治地方自治权利。"
     scopeNote := "两个保障对象不同，不把形式化存在当个案权利认定。" }, functionUniverse.filter (fun a => item .amended2018 stateCouncilOrgId a == some 11)⟩

@[legal_model] def functionMapping11 : CnLaw.LegalModel.EnumerationMapping functionBinding11 :=
  { entries := [("领导和管理民族事务",[.leadManageEthnicAffairs]), ("保障少数民族的平等权利",[.safeguardMinorityEquality]), ("民族自治地方的自治权利",[.safeguardRegionalAutonomy])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }


/-! ## 第89条第12项：华侨、归侨和侨眷权益 -/

@[legal_source] def functionSource12 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨89,0⟩,"1"⟩
  quotation := "（十二）保护华侨的正当的权利和利益，保护归侨和侨眷的合法的权利和利益；"

@[legal_model] def functionBinding12 : LegalModel (List Function) :=
  ⟨{ source := functionSource12, methods := [.literal]
     conclusion := "分别保护华侨正当权益、归侨和侨眷合法权益。"
     scopeNote := "三类身份与权益是否正当或合法需要实际证据。" }, functionUniverse.filter (fun a => item .amended2018 stateCouncilOrgId a == some 12)⟩

@[legal_model] def functionMapping12 : CnLaw.LegalModel.EnumerationMapping functionBinding12 :=
  { entries := [("华侨的正当的权利和利益",[.protectOverseasChineseLegitimateInterests]), ("归侨和侨眷的合法的权利和利益",[.protectReturneeLawfulInterests,.protectRelativesLawfulInterests])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }


/-- 已有审核入口复用明确的各项绑定，避免另建第二份法源清单。 -/
@[legal_auxiliary "按零基索引读取已经独立绑定的职权清单，供审核入口使用，不新增权限判断"]
def councilFunctionBinding (i : Nat) : Option (CnLaw.LegalModel (List Function)) :=
  [functionBinding1, functionBinding2, functionBinding3, functionBinding4, functionBinding5, functionBinding6, functionBinding7, functionBinding8, functionBinding9, functionBinding10, functionBinding11, functionBinding12][i]?

/-! ## 共享动作概念的本条解释适配
只提供该法律语境下的动作词义成分，不改变主体、对象、程序及外部事实条件。 -/

@[legal_model] def councilActionConcepts : CnLaw.LegalModel (Function → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk { functionBinding1.reading with supporting := [⟨functionSource2,.relatedProvision,"本版明列职能。"⟩, ⟨functionSource3,.relatedProvision,"本版明列职能。"⟩, ⟨functionSource4,.relatedProvision,"本版明列职能。"⟩, ⟨functionSource5,.relatedProvision,"本版明列职能。"⟩, ⟨functionSource6,.relatedProvision,"本版明列职能。"⟩, ⟨functionSource7,.relatedProvision,"本版明列职能。"⟩, ⟨functionSource8,.relatedProvision,"本版明列职能。"⟩, ⟨functionSource9,.relatedProvision,"本版明列职能。"⟩, ⟨functionSource10,.relatedProvision,"本版明列职能。"⟩, ⟨functionSource11,.relatedProvision,"本版明列职能。"⟩, ⟨functionSource12,.relatedProvision,"本版明列职能。"⟩, ⟨source2004Item8,.historicalText,"2004版监察工作。"⟩,
      ⟨historicalFunctions1982Item6.reading.source,.historicalText,"1982版经济、城乡建设职能的动作。"⟩,
      ⟨historicalFunctions1982Item8.reading.source,.historicalText,"1982版民政、公安、司法行政和监察职能的动作。"⟩,
      ⟨historicalFunctions2004Item6.reading.source,.historicalText,"2004版经济、城乡建设职能的动作。"⟩] }
    (fun
      | .prescribeMeasures => [.prescribe]
      | .makeAdministrativeRegulations => [.enact]
      | .issueDecisions => [.issue]
      | .issueOrders => [.issue]
      | .submitBill _ => [.submit]
      | .assignMinistryAndCommissionDuties => [.prescribe]
      | .leadMinistriesAndCommissions => [.lead]
      | .leadNationalAdministrationOutsideDepartments => [.lead]
      | .leadLocalAdministrativeOrgans => [.lead]
      | .divideCentralAndProvincialAdministrativePowers => [.prescribe,.divide]
      | .prepareDevelopmentPlan => [.prepare]
      | .implementDevelopmentPlan => [.execute]
      | .prepareBudget => [.prepare]
      | .executeBudget => [.execute]
      | .leadAndManageEconomy => [.lead,.manage]
      | .leadAndManageUrbanRuralConstruction => [.lead,.manage]
      | .leadAndManageEcologicalCivilization => [.lead,.manage]
      | .leadManageEducation => [.lead,.manage]
      | .leadManageScience => [.lead,.manage]
      | .leadManageCulture => [.lead,.manage]
      | .leadManageHealth => [.lead,.manage]
      | .leadManageSports => [.lead,.manage]
      | .leadManageFamilyPlanning => [.lead,.manage]
      | .leadManageCivilAffairs => [.lead,.manage]
      | .leadManagePublicSecurity => [.lead,.manage]
      | .leadManageJudicialAdministration => [.lead,.manage]
      | .leadManageSupervision => [.lead,.manage]
      | .manageForeignAffairs => [.manage]
      | .concludeTreatiesWithForeignStates => [.conclude]
      | .concludeAgreementsWithForeignStates => [.conclude]
      | .leadManageDefenseConstruction => [.lead,.manage]
      | .leadManageEthnicAffairs => [.lead,.manage]
      | .safeguardMinorityEquality => [.guarantee]
      | .safeguardRegionalAutonomy => [.guarantee]
      | .protectOverseasChineseLegitimateInterests => [.protect]
      | .protectReturneeLawfulInterests => [.protect]
      | .protectRelativesLawfulInterests => [.protect])


end CnLaw.Semantics.Constitution.CouncilFunctions
