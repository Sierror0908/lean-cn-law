import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.CouncilAdministration

/-!
# 国务院部门工作、审计与负责关系（第90—92条）

第90条部门主管、会议及发文依据；第91条审计对象、领导与依法独立；第92条相对机关及闭会条件。
现行2018年法源与配套立法法的重合范围分别声明，不推定具体授权或个案事实。

## 部门职权、审计与负责义务
第90条第一款区分部门负责人和会议事项；第二款部委发文须有适用依据并在本部门权限内。
配套立法法规定规章制定主体范围较广，只按两法重合部委比较，不能从同名发文动作推出相同授权。
第91条第一款分别列审计对象及财政、财务收支；第二款总理领导与依法独立行使审计监督权并存。
不受其他行政机关、社会团体和个人干涉不等同于从法律领导关系完全脱离。
第92条国务院向人大负责并报告；向常委会的两项义务以闭会为条件。本模型不从负责关系自动推断授权或现实报告。
-/

namespace CnLaw.Semantics.Constitution.DepartmentalWork

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 第90条第1款：部门负责与会议 -/

/-- 部长对应部务会议，委员会主任对应委员会会议或委务会议；会议类别与具体重大问题分别核验。 -/
@[legal_model, legal_non_action] inductive DepartmentMeeting where | ministry | commission | commissionAffairs deriving DecidableEq

/-- 第90条第一款。部长或主任召集并主持所属部门的相应会议，讨论决定本部门工作的重大问题。
body、head 与 meeting 必须匹配，实际事项还须为本部门重大问题，不从开会事实推知事项重大。 -/
@[legal_model] def departmentMeeting (body : StateCouncil.Body) (head : Personnel.Office) (meeting : DepartmentMeeting)
    (majorMatterOfDepartment : FactStatus) :=
  let matchesBody := match body, meeting with
    | .ministry, .ministry | .commission, .commission | .commission, .commissionAffairs => true
    | _, _ => false
  (FactStatus.ofBool (matchesBody && head == StateCouncil.responsibleOffice body)).and majorMatterOfDepartment

@[legal_source] def departmentalHeadsBindingSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨90,0⟩,"1"⟩
  quotation := "国务院各部部长、各委员会主任负责本部门的工作；召集和主持部务会议或者委员会会议、委务会议，讨论决定本部门工作的重大问题。"

@[legal_model] def departmentalHeadsBinding : CnLaw.LegalModel (List Personnel.Office) :=
  ⟨{ source := departmentalHeadsBindingSource, methods := [.literal]
     conclusion := "各部部长与各委员会主任负责本部门工作。"
     scopeNote := "仅两类主管职务，不推定个案负责者。" },
   [StateCouncil.Body.ministry,.commission].map StateCouncil.responsibleOffice⟩

@[legal_model] def departmentalHeadsMapping : CnLaw.LegalModel.EnumerationMapping departmentalHeadsBinding :=
  { entries := [("各部部长",[.minister]), ("各委员会主任",[.commissionDirector])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }


@[legal_model] def departmentMeetingsModelBinding : CnLaw.LegalModel (StateCouncil.Body → Personnel.Office → DepartmentMeeting → FactStatus → FactStatus) :=
  ⟨{ source := departmentalHeadsBindingSource, methods := [.literal]
     conclusion := "部长或主任主持对应会议，讨论决定本部门工作重大问题。"
     scopeNote := "会议种类、负责人与本部门事项须分别对应。" },
   departmentMeeting⟩

@[legal_model] def departmentMeetingTypes : CnLaw.LegalModel (List DepartmentMeeting) :=
  CnLaw.LegalModel.mk departmentMeetingsModelBinding.reading [.ministry,.commission,.commissionAffairs]

@[legal_model] def departmentMeetingMapping : CnLaw.LegalModel.EnumerationMapping departmentMeetingTypes :=
  { entries := [("部务会议",[.ministry]), ("委员会会议",[.commission]), ("委务会议",[.commissionAffairs])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }


/-! ## 第90条第2款：部门发文权限与依据 -/

/-- 第90条第二款。依据指适用于本次发文的法律或国务院行政法规、决定、命令；职权范围须另核。
本部门的权限范围和适用法律或国务院文件是独立条件；文件类别与制定机关不匹配不得通过本条判断。 -/
@[legal_model] def issue (body : StateCouncil.Body) (document : CouncilAdministration.Instrument)
    (applicableBasis withinDepartment : FactStatus) :=
  FactStatus.all [.ofBool (body != .council && document != .decision),applicableBasis,withinDepartment]

@[legal_source] def departmentIssuingSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨90,0⟩,"2"⟩
  quotation := "各部、各委员会根据法律和国务院的行政法规、决定、命令，在本部门的权限内，发布命令、指示和规章。"

@[legal_source] def departmentRuleCompanion : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_02_035","2023-03-13",⟨91,0⟩,"1"⟩
  quotation := "国务院各部、委员会、中国人民银行、审计署和具有行政管理职能的直属机构以及法律规定的机构，可以根据法律和国务院的行政法规、决定、命令，在本部门的权限范围内，制定规章。"

@[legal_model] def departmentIssuingBinding : CnLaw.LegalModel (StateCouncil.Body → CouncilAdministration.Instrument → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := departmentIssuingSource, methods := [.literal]
     conclusion := "各部委在本部门权限内依适用法律或国务院文件发布命令、指示与规章。"
     scopeNote := "配套立法法主体更广；只比较重合的部委规章权限。"
     supporting := [⟨departmentRuleCompanion,.relatedProvision,"2023年立法法第91条第1款的规章依据。"⟩] },
   issue⟩

/-! ## 第91条第1款：设立审计机关及审计对象 -/

/-- 第91条第一款区分国务院部门、地方政府、国家财政金融机构及企业事业组织四类审计对象。 -/
@[legal_model, legal_non_action] inductive AuditSubject where | councilDepartment | localGovernment | stateFinancialInstitution | enterpriseOrInstitution
  deriving DecidableEq

/-- 第91条第1款区分财政收支与财务收支，须针对实际审计对象分类。 -/
@[legal_model, legal_non_action] inductive Accounts where | budgetary | financial deriving DecidableEq

/-- 第91条第一款按对象分别列举财政收支、财务收支。个案对象性质由调用者核定。
依第91条所列对象给出财政收支或财务收支的类别；具体交易分类由事实与其他法律决定。 -/
@[legal_model] def auditedAccounts : AuditSubject → Accounts
  | .councilDepartment | .localGovernment => .budgetary
  | .stateFinancialInstitution | .enterpriseOrInstitution => .financial

/-- 国务院设立审计机关；总理领导与依法独立行使审计监督权同时成立。
本条设立审计机关的组织主体是国务院，与审计监督权本身的行使主体分离。 -/
@[legal_model] def auditFounder := stateCouncilOrgId

@[legal_source] def source2018Art91p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨91,0⟩,"1"⟩
  quotation := "国务院设立审计机关，对国务院各部门和地方各级政府的财政收支，对国家的财政金融机构和企业事业组织的财务收支，进行审计监督。"

@[legal_model] def auditObjectsModelBinding : CnLaw.LegalModel (OrgId × (AuditSubject → Accounts)) :=
  ⟨{ source := source2018Art91p1, methods := [.literal]
     conclusion := "国务院设立审计机关，财政收支与财务收支对应不同审计对象。"
     scopeNote := "个案对象所属类别须核实，不以称谓自动认定。" },
   (auditFounder, auditedAccounts)⟩

@[legal_model] def auditSubjects : CnLaw.LegalModel (List AuditSubject) :=
  CnLaw.LegalModel.mk auditObjectsModelBinding.reading [.councilDepartment,.localGovernment,.stateFinancialInstitution,.enterpriseOrInstitution]

@[legal_model] def auditSubjectsMapping : CnLaw.LegalModel.EnumerationMapping auditSubjects :=
  { entries := [("国务院各部门",[.councilDepartment]), ("地方各级政府",[.localGovernment]), ("国家的财政金融机构",[.stateFinancialInstitution]), ("企业事业组织",[.enterpriseOrInstitution])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def auditedAccountTypes : CnLaw.LegalModel (List Accounts) :=
  CnLaw.LegalModel.mk auditObjectsModelBinding.reading [.budgetary,.financial]

@[legal_model] def auditedAccountTypesMapping : CnLaw.LegalModel.EnumerationMapping auditedAccountTypes :=
  { entries := [("财政收支",[.budgetary]), ("财务收支",[.financial])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }


/-! ## 第91条第2款：领导、依法独立与免受干涉 -/

/-- 第91条所称领导职务为国务院总理；不把领导直接等同于有权干涉具体审计。 -/
@[legal_model] def auditLeader : Personnel.Office := .premier

/-- 第91条第2款在总理领导下依法独立行使审计监督权，具体依法依据须另核。 -/
@[legal_model] def independentExercise (actor : OrgId) (lawfulBasis : FactStatus) :=
  (FactStatus.ofBool (actor == naoOrgId)).and lawfulBasis

/-- 第91条第2款明确免受干涉的主体种类，与法定领导关系不同。 -/
@[legal_model, legal_non_action] inductive Interferer where | otherAdministrativeOrgan | socialGroup | person deriving DecidableEq

/-- 本款的完整明列干涉主体清单，不推定实际已有干涉。 -/
@[legal_model] def protectedFrom : List Interferer := [.otherAdministrativeOrgan,.socialGroup,.person]

@[legal_source] def source2018Art91p2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨91,0⟩,"2"⟩
  quotation := "审计机关在国务院总理领导下，依照法律规定独立行使审计监督权，不受其他行政机关、社会团体和个人的干涉。"

@[legal_model] def auditIndependenceModelBinding : CnLaw.LegalModel (Personnel.Office × (OrgId → FactStatus → FactStatus) × List Interferer) :=
  ⟨{ source := source2018Art91p2, methods := [.literal]
     conclusion := "总理领导与审计机关依法独立行使审计监督权并存，不受三类主体干涉。"
     scopeNote := "领导不是具体外部干涉权限；依法行使的依据须核实。" },
   (auditLeader, independentExercise, protectedFrom)⟩

@[legal_model] def auditInterferers : CnLaw.LegalModel (List Interferer) :=
  CnLaw.LegalModel.mk auditIndependenceModelBinding.reading protectedFrom

@[legal_model] def auditInterferersMapping : CnLaw.LegalModel.EnumerationMapping auditInterferers :=
  { entries := [("其他行政机关",[.otherAdministrativeOrgan]), ("社会团体",[.socialGroup]), ("个人",[.person])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }


/-! ## 第92条：负责及报告工作 -/

@[legal_model, legal_action] inductive Accountability where | beResponsible | reportWork deriving DecidableEq

/-- 第92条首句对全国人大的义务未附闭会条件；后句向常委会负责并报告工作以闭会为条件。
国务院向全国人大负责并报告工作；向常委会的相同义务取决于闭会事实。未知闭会时对该分支保留待定。 -/
@[legal_model] def owes (actor recipient : OrgId) (_ : Accountability) (recess : FactStatus) : FactStatus :=
  if actor != stateCouncilOrgId then .negated
  else if recipient == npcOrgId then .established
  else if recipient == npcscOrgId then recess
  else .negated

@[legal_source] def source2018Art92p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨92,0⟩,"1"⟩
  quotation := "国务院对全国人民代表大会负责并报告工作；在全国人民代表大会闭会期间，对全国人民代表大会常务委员会负责并报告工作。"

@[legal_model] def councilReportingModelBinding : CnLaw.LegalModel (OrgId → OrgId → Accountability → FactStatus → FactStatus) :=
  ⟨{ source := source2018Art92p1, methods := [.literal]
     conclusion := "国务院向人大负责并报告工作；向常委会两项义务均以闭会期间为条件。"
     scopeNote := "闭会是后句条件，不扩至首句。" },
   owes⟩

@[legal_model] def councilAccountabilities : CnLaw.LegalModel (List Accountability) :=
  CnLaw.LegalModel.mk councilReportingModelBinding.reading [.beResponsible,.reportWork]

@[legal_model] def councilAccountabilitiesMapping : CnLaw.LegalModel.EnumerationMapping councilAccountabilities :=
  { entries := [("负责",[.beResponsible]), ("报告工作",[.reportWork])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }


/-! ## 共享动作概念的本条解释适配
只提供该法律语境下的动作词义成分，不改变主体、对象、程序及外部事实条件。 -/

@[legal_model] def reportingActionConcepts : CnLaw.LegalModel (Accountability → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk councilReportingModelBinding.reading
    (fun
      | .beResponsible => [.beResponsible]
      | .reportWork => [.report])


end CnLaw.Semantics.Constitution.DepartmentalWork
