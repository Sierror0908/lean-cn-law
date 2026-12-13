import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.StandingCommitteeTerm
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeLists

/-!
# 全国人大常委会工作与委员会程序（第68—71条）

第68条主持、召集及委员长会议；第69条负责及报告；第70条专门委员会；第71条调查及必要材料。
2004、2018年版本分别核对。具体重要性、必要性、报告、领导及材料范围不是模型自动认定的事实。

## 机构职能、报告义务及调查程序
第68条分别规定委员长主持和召集、副委员长及秘书长协助，以及委员长会议的组成和重要日常工作。
第69条同时列负责及报告，不将义务理解为另一项授权。第70条明确专门委员会、其他需要设立的委员会、
闭会领导关系及议案工作；2004法律委员会与2018宪法和法律委员会使用不同版本范围。
第71条组织特定调查委员会、据其报告作相应决议和调查中材料供给是独立判断。
必要性、相关事项、具体调查、报告和材料的相应性均须针对实际事件查证。未知不得默认为成立。
-/

namespace CnLaw.Semantics.Constitution.CommitteeWork

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority StandingCommitteeTerm

/-! ## 第68条第1款：主持、召集与协助 -/

/-- 区分主持工作、召集会议和协助工作三种动作；不是委员长会议组成的职位列表。 -/
@[legal_model, legal_action] inductive OfficerTask where | preside | convene | assist deriving DecidableEq, Repr

/-- 第68条第1款将主持、召集和协助分别关联职务；不认定实际履职情况。 -/
@[legal_model] def officerTask (o : Office) : OfficerTask → Bool
  | .preside | .convene => o == .chair
  | .assist => o == .viceChair || o == .secretaryGeneral

@[legal_source] def source2018Art68p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨68,0⟩,"1"⟩
  quotation := "全国人民代表大会常务委员会委员长主持全国人民代表大会常务委员会的工作，召集全国人民代表大会常务委员会会议。副委员长、秘书长协助委员长工作。"

@[legal_model] def committeeOfficersModelBinding :=
  CnLaw.LegalModel.mk
    { source := source2018Art68p1, methods := [.literal]
      conclusion := "委员长主持常委会工作、召集常委会会议；副委员长和秘书长协助。"
      scopeNote := "主持、召集及协助不是同一职权。" }
    ((officerTask))

@[legal_model] def officerTaskPairs : CnLaw.LegalModel (List (Office × OfficerTask)) :=
  CnLaw.LegalModel.mk committeeOfficersModelBinding.reading (committeeOfficeTypeModel.expected.flatMap (fun o => ([OfficerTask.preside,.convene,.assist].filter (officerTask o)).map (fun t => (o,t))))

@[legal_model] def officerTaskPairMapping : CnLaw.LegalModel.EnumerationMapping officerTaskPairs :=
  { entries := [("委员长主持全国人民代表大会常务委员会的工作",[(.chair,.preside)]), ("召集全国人民代表大会常务委员会会议",[(.chair,.convene)]), ("副委员长、秘书长协助委员长工作",[(.viceChair,.assist),(.secretaryGeneral,.assist)])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }



/-! ## 第68条第2款：委员长会议 -/

/-- 第68条第二款名单为委员长、副委员长、秘书长，不含普通委员。名单描述职务类别而非人员数。 -/
@[legal_model] def chairMeetingOffices : List Office := [.chair,.viceChair,.secretaryGeneral]

/-- 第68条第2款同时要求事务重要且属于日常工作，二者缺证不作成立判断。 -/
@[legal_model] def chairMeetingWork (important daily : FactStatus) := important.and daily

@[legal_source] def chairMeetingBindingSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨68,0⟩,"2"⟩
  quotation := "委员长、副委员长、秘书长组成委员长会议，处理全国人民代表大会常务委员会的重要日常工作。"

@[legal_model] def chairMeetingBinding :=
  CnLaw.LegalModel.mk
    { source := chairMeetingBindingSource, methods := [.literal]
      conclusion := "委员长、副委员长、秘书长组成委员长会议。"
      scopeNote := "仅明列职务类别，不推定人数或具体权限。" }
    ((chairMeetingOffices))

@[legal_model] def chairMeetingMapping : CnLaw.LegalModel.EnumerationMapping chairMeetingBinding :=
  { entries := [("委员长",[.chair]), ("副委员长",[.viceChair]), ("秘书长",[.secretaryGeneral])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }



@[legal_model] def chairMeetingWorkModelBinding :=
  CnLaw.LegalModel.mk
    { source := chairMeetingBindingSource, methods := [.literal]
      conclusion := "委员长会议处理常委会的重要日常工作。"
      scopeNote := "事项的重要性及日常工作归属须核实。" }
    ((chairMeetingWork))

/-! ## 第69条：向全国人大负责及报告 -/

/-- 第69条规定常委会向全国人大负责并报告工作，两项义务的相对机关相同。 -/
@[legal_model, legal_action] inductive Accountability where | beResponsible | reportWork deriving DecidableEq, Repr

/-- 第69条承担负责和报告义务的相对主体相同，义务并不是权限授予。 -/
@[legal_model] def owes (actor recipient : OrgId) (_ : Accountability) :=
  actor == npcscOrgId && recipient == npcOrgId

@[legal_source] def source2018Art69p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨69,0⟩,"1"⟩
  quotation := "全国人民代表大会常务委员会对全国人民代表大会负责并报告工作。"

@[legal_model] def committeeAccountabilityModelBinding :=
  CnLaw.LegalModel.mk
    { source := source2018Art69p1, methods := [.literal]
      conclusion := "常委会向全国人大负责并报告工作。"
      scopeNote := "两项义务相对主体相同，不等于授权。" }
    ((owes))

@[legal_model] def committeeAccountabilities : CnLaw.LegalModel (List Accountability) :=
  CnLaw.LegalModel.mk committeeAccountabilityModelBinding.reading [.beResponsible,.reportWork]

@[legal_model] def committeeAccountabilityMapping : CnLaw.LegalModel.EnumerationMapping committeeAccountabilities :=
  { entries := [("负责",[.beResponsible]), ("报告工作",[.reportWork])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }



/-! ## 第70条第1款：专门委员会与领导关系（2004、2018版） -/

/-- 跨版并存法律委员会和宪法和法律委员会；由版别确定各自的明列性。other 表示其他需要设立的专门委员会，必须有需要的依据。 -/
@[legal_model, legal_non_action] inductive Specialty where
  | ethnic | law | constitutionAndLaw | finance | educationScienceCultureHealth | foreignAffairs | overseasChinese | other
  deriving DecidableEq, Repr

/-- 第70条区分各版本明列委员会及因需要设立的其他委员会。后者需外部依据。 -/
@[legal_model] def establish (edition : CommitteeLists.Edition) (actor : OrgId) (s : Specialty)
    (needed : FactStatus) : FactStatus :=
  if actor != npcOrgId then .negated else
  match s with
  | .other => needed
  | .law => .ofBool (edition == .amended2004)
  | .constitutionAndLaw => .ofBool (edition == .amended2018)
  | _ => .established

/-- 第70条第1款常委会的领导关系以闭会为前提。 -/
@[legal_model] def recessLeadership (leader : OrgId) (recess : FactStatus) :=
  (FactStatus.ofBool (leader == npcscOrgId)).and recess

@[legal_source] def source2018Art70p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨70,0⟩,"1"⟩
  quotation := "全国人民代表大会设立民族委员会、宪法和法律委员会、财政经济委员会、教育科学文化卫生委员会、外事委员会、华侨委员会和其他需要设立的专门委员会。在全国人民代表大会闭会期间，各专门委员会受全国人民代表大会常务委员会的领导。"

@[legal_model] def specialCommitteeEstablishmentModelBinding :=
  CnLaw.LegalModel.mk
    { source := source2018Art70p1, methods := [.literal]
      conclusion := "人大设立明列专门委员会；其他专门委员会取决于需要，闭会时受常委会领导。"
      scopeNote := "委员会类型按版本区分；需要及闭会为事实。" }
    (((establish, recessLeadership)))

@[legal_source] def source2004Art70p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2004-03-14",⟨70,0⟩,"1"⟩
  quotation := "全国人民代表大会设立民族委员会、法律委员会、财政经济委员会、教育科学文化卫生委员会、外事委员会、华侨委员会和其他需要设立的专门委员会。在全国人民代表大会闭会期间，各专门委员会受全国人民代表大会常务委员会的领导。"

@[legal_model] def historicSpecialCommitteeBinding :=
  CnLaw.LegalModel.mk
    { source := source2004Art70p1, methods := [.literal]
      conclusion := "2004年本款明列法律委员会；其他委员会须有需要。"
      scopeNote := "不把后版宪法和法律委员会名称反投历史版本。" }
    ((establish .amended2004))

/-- other 仅是条文明确的开放列举表示，须另查设立需要；不得从该构造子生成一个具体委员会。 -/
@[legal_model] def specialtyTypes2018 : CnLaw.LegalModel (List Specialty) :=
  CnLaw.LegalModel.mk specialCommitteeEstablishmentModelBinding.reading (([.ethnic,.law,.constitutionAndLaw,.finance,.educationScienceCultureHealth,.foreignAffairs,.overseasChinese,.other] : List Specialty).filter (fun s => establish .amended2018 npcOrgId s .established == .established))

@[legal_model] def specialtyMapping2018 : CnLaw.LegalModel.EnumerationMapping specialtyTypes2018 :=
  { entries := [("民族委员会",[.ethnic]), ("宪法和法律委员会",[.constitutionAndLaw]), ("财政经济委员会",[.finance]), ("教育科学文化卫生委员会",[.educationScienceCultureHealth]), ("外事委员会",[.foreignAffairs]), ("华侨委员会",[.overseasChinese]), ("其他需要设立的专门委员会",[.other])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def specialtyTypes2004 : CnLaw.LegalModel (List Specialty) :=
  CnLaw.LegalModel.mk historicSpecialCommitteeBinding.reading (([.ethnic,.law,.constitutionAndLaw,.finance,.educationScienceCultureHealth,.foreignAffairs,.overseasChinese,.other] : List Specialty).filter (fun s => establish .amended2004 npcOrgId s .established == .established))

@[legal_model] def specialtyMapping2004 : CnLaw.LegalModel.EnumerationMapping specialtyTypes2004 :=
  { entries := [("民族委员会",[.ethnic]), ("法律委员会",[.law]), ("财政经济委员会",[.finance]), ("教育科学文化卫生委员会",[.educationScienceCultureHealth]), ("外事委员会",[.foreignAffairs]), ("华侨委员会",[.overseasChinese]), ("其他需要设立的专门委员会",[.other])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }



/-! ## 第70条第2款：研究、审议及拟订议案 -/

/-- 研究、审议、拟订是第70条第二款的三项独立动作，不证明通过议案的权限。 -/
@[legal_model, legal_action] inductive ProposalTask where | research | deliberate | draft deriving DecidableEq, Repr

/-- underLeadership 表示第70条所定全国人大及其常委会的领导关系，不能据此推定需要两份签署。
related 和 underLeadership 只核实议案相关性及法定领导关系，不把人大和常委会的共同领导解释为两份逐案授权。 -/
@[legal_model] def committeeProposalTask (_ : ProposalTask) (related underLeadership : FactStatus) :=
  related.and underLeadership

@[legal_source] def source2018Art70p2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨70,0⟩,"2"⟩
  quotation := "各专门委员会在全国人民代表大会和全国人民代表大会常务委员会领导下，研究、审议和拟订有关议案。"

@[legal_model] def committeeProposalModelBinding :=
  CnLaw.LegalModel.mk
    { source := source2018Art70p2, methods := [.literal]
      conclusion := "专门委员会在领导关系下研究、审议和拟订有关议案。"
      scopeNote := "有关事项与领导关系须核实，不推定两份签署。" }
    ((committeeProposalTask))

@[legal_model] def proposalTasks : CnLaw.LegalModel (List ProposalTask) :=
  CnLaw.LegalModel.mk committeeProposalModelBinding.reading [.research,.deliberate,.draft]

@[legal_model] def proposalTaskMapping : CnLaw.LegalModel.EnumerationMapping proposalTasks :=
  { entries := [("研究",[.research]), ("审议",[.deliberate]), ("拟订",[.draft])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }



/-! ## 第71条第1款：特定问题调查及决议 -/

/-- 人大或常委会是可能组织者，还必须证明机关认为必要且对象为特定问题；不直接从调查请求推出必要性。 -/
@[legal_model] def mayOrganizeInquiry (actor : OrgId) (deemsNecessary specificQuestion : FactStatus) :=
  FactStatus.all [.ofBool (actor == npcOrgId || actor == npcscOrgId), deemsNecessary, specificQuestion]

/-- 第71条第1款作相应决议须对应具体调查报告；不由组织调查直接推出决议已成立。 -/
@[legal_model] def inquiryResolution (actor : OrgId) (onThisCommissionReport corresponding : FactStatus) :=
  FactStatus.all [.ofBool (actor == npcOrgId || actor == npcscOrgId), onThisCommissionReport, corresponding]

@[legal_source] def source2018Art71p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨71,0⟩,"1"⟩
  quotation := "全国人民代表大会和全国人民代表大会常务委员会认为必要的时候，可以组织关于特定问题的调查委员会，并且根据调查委员会的报告，作出相应的决议。"

@[legal_model] def inquiryModelBinding :=
  CnLaw.LegalModel.mk
    { source := source2018Art71p1, methods := [.literal]
      conclusion := "全国人大或常委会在认为必要时组织特定问题调查委员会，并据其报告作相应决议。"
      scopeNote := "必要、特定问题、报告及相应性均须核实。" }
    (((mayOrganizeInquiry, inquiryResolution)))

/-! ## 第71条第2款：必要材料供给义务 -/

/-- 第71条明列相关国家机关、社会团体、公民；other 用于类别反例，不因调查存在而自动负担材料义务。 -/
@[legal_model, legal_non_action] inductive Supplier where | stateOrgan | socialGroup | citizen | other deriving DecidableEq, Repr

/-- 第71条第2款限定主体、调查事实及必要材料，所有前提均须与该委员会相对应。 -/
@[legal_model] def owesMaterial (supplier : Supplier) (investigating related necessary forThisCommission : FactStatus) :=
  FactStatus.all [.ofBool (supplier != .other), investigating, related, necessary, forThisCommission]

@[legal_source] def source2018Art71p2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨71,0⟩,"2"⟩
  quotation := "调查委员会进行调查的时候，一切有关的国家机关、社会团体和公民都有义务向它提供必要的材料。"

@[legal_model] def inquiryMaterialsModelBinding :=
  CnLaw.LegalModel.mk
    { source := source2018Art71p2, methods := [.literal]
      conclusion := "有关国家机关、社会团体和公民有义务向调查委员会供给必要材料。"
      scopeNote := "须确认调查、关联性、必要性及具体委员会。" }
    ((owesMaterial))

/- 范围外比较标签，不属于第71条明列有关主体。 -/
attribute [legal_auxiliary "不是本条明列提供材料义务主体"] Supplier.other

@[legal_model] def materialSuppliers : CnLaw.LegalModel (List Supplier) :=
  CnLaw.LegalModel.mk inquiryMaterialsModelBinding.reading [.stateOrgan,.socialGroup,.citizen]

@[legal_model] def materialSupplierMapping : CnLaw.LegalModel.EnumerationMapping materialSuppliers :=
  { entries := [("国家机关",[.stateOrgan]), ("社会团体",[.socialGroup]), ("公民",[.citizen])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }



/-! ## 共享动作概念的本条解释适配
只提供该法律语境下的动作词义成分，不改变主体、对象、程序及外部事实条件。 -/

@[legal_model] def officerTaskConcepts : CnLaw.LegalModel (OfficerTask → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk committeeOfficersModelBinding.reading
    (fun
      | .preside => [.preside]
      | .convene => [.convene]
      | .assist => [.assist])

@[legal_model] def committeeReportingConcepts : CnLaw.LegalModel (Accountability → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk committeeAccountabilityModelBinding.reading
    (fun
      | .beResponsible => [.beResponsible]
      | .reportWork => [.report])

@[legal_model] def proposalTaskConcepts : CnLaw.LegalModel (ProposalTask → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk committeeProposalModelBinding.reading
    (fun
      | .research => [.research]
      | .deliberate => [.deliberate]
      | .draft => [.draft])


end CnLaw.Semantics.Constitution.CommitteeWork
