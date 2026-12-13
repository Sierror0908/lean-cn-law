import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers

/-!
# 全国人大代表保障、义务及监督（第75—78条）

第75条会议发言及表决保障；第76条责任和活动范围；第77条监督与罢免；第78条组织和工作程序。
以2018年文本为锚点；个人身份、实际事件及具体法律程序须另行认定。

## 保障、义务及选举单位关系
第75条的免追究限定于人大代表在人大各种会议中的发言与表决，不与第74条的人身措施保障混同。
第76条把遵法保密、协助实施、联系群众及服务等义务分开；生产、工作和社会活动的限定只施加于协助实施一项。
第77条监督与依法罢免分列；实际选举单位及程序状态须核实。第78条组织和工作程序由法律规定，不能由形式化自行补造程序。
各谓词只判断所引条文所涉事项，不认定特定个人承担法律责任或罢免已经生效。
-/

namespace CnLaw.Semantics.Constitution.DeputyMandate

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 第75条：会议发言及表决保障 -/

/-- 发言及表决是第75条明文保障行为，other 为对照用的未明列行为类型，不表示会外行为当然违法。 -/
@[legal_model, legal_action] inductive Conduct where | speech | vote | other deriving DecidableEq, Repr

/-- 第75条保障的是代表在全国人大各种会议上的发言和表决；与第74条的人身措施保障分开。 -/
@[legal_model] def meetingProtection (deputy atNpcMeeting : FactStatus) (act : Conduct) :=
  FactStatus.all [deputy, atNpcMeeting, .ofBool (act != .other)]

@[legal_source] def speechVoteBindingSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨75,0⟩,"1"⟩
  quotation := "全国人民代表大会代表在全国人民代表大会各种会议上的发言和表决，不受法律追究。"

@[legal_model] def speechVoteBinding :=
  CnLaw.LegalModel.mk
    { source := speechVoteBindingSource, methods := [.literal]
      conclusion := "全国人大代表在全国人大各种会议上的发言和表决不受法律追究。"
      scopeNote := "仅所列行为和会议范围，不扩展到会外行为。" }
    ((meetingProtection))

/- other 表示会外或其他未明列行为的比较类别。 -/
attribute [legal_auxiliary "并非第75条明列发言和表决的行为"] Conduct.other

@[legal_model] def protectedConduct : CnLaw.LegalModel (List Conduct) :=
  CnLaw.LegalModel.mk speechVoteBinding.reading [.speech,.vote]

@[legal_model] def protectedConductMapping : CnLaw.LegalModel.EnumerationMapping protectedConduct :=
  { entries := [("发言",[.speech]), ("表决",[.vote])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }



/-! ## 第76条：代表的法定义务 -/

/-- 第76条把遵法、秘密保护、协助实施、联系选举单位和群众、听取反映意见、服务各项义务分别记录。 -/
@[legal_model, legal_action] inductive Duty where
  | observeConstitutionAndLaw | preserveStateSecrets | assistImplementation
  | contactElectingUnit | contactPeople | hearViewsAndRequests | conveyViewsAndRequests | striveToServe
  deriving DecidableEq, Repr

/-- 第76条“在生产、工作和社会活动中”的限定对应协助宪法和法律实施。 -/
@[legal_model] def dutyApplies (d : Duty) (deputy inOwnProductionWorkOrSocialActivity : FactStatus) :=
  if d == .assistImplementation then deputy.and inOwnProductionWorkOrSocialActivity else deputy

@[legal_source] def source2018Art76p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨76,0⟩,"1"⟩
  quotation := "全国人民代表大会代表必须模范地遵守宪法和法律，保守国家秘密，并且在自己参加的生产、工作和社会活动中，协助宪法和法律的实施。"

@[legal_source] def source2018Art76p2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨76,0⟩,"2"⟩
  quotation := "全国人民代表大会代表应当同原选举单位和人民保持密切的联系，听取和反映人民的意见和要求，努力为人民服务。"

@[legal_model] def deputyDutiesModelBinding :=
  CnLaw.LegalModel.mk
    { source := source2018Art76p1, methods := [.literal]
      conclusion := "代表遵法保密、在自己的生产工作社会活动中协助实施，以及联系群众、听取反映意见和服务义务分列。"
      scopeNote := "活动范围限定协助实施一项；个案代表身份须核实。"
      supporting := [⟨source2018Art76p2,.relatedProvision,"同一判断所涉独立条文。"⟩] }
    ((dutyApplies))

@[legal_model] def deputyDutiesFirst : CnLaw.LegalModel (List Duty) :=
  ⟨{ source := source2018Art76p1, methods := [.literal]
     conclusion := "第76条第一款列遵法、保密、协助实施。"
     scopeNote := "协助实施的活动场合须另核。" }, [.observeConstitutionAndLaw,.preserveStateSecrets,.assistImplementation]⟩

@[legal_model] def deputyDutiesFirstMapping : CnLaw.LegalModel.EnumerationMapping deputyDutiesFirst :=
  { entries := [("模范地遵守宪法和法律",[.observeConstitutionAndLaw]), ("保守国家秘密",[.preserveStateSecrets]), ("协助宪法和法律的实施",[.assistImplementation])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def deputyDutiesSecond : CnLaw.LegalModel (List Duty) :=
  ⟨{ source := source2018Art76p2, methods := [.literal]
     conclusion := "第76条第二款列联系、听取反映和服务义务。"
     scopeNote := "针对代表身份及具体义务，不能移入第一款活动范围限制。" }, [.contactElectingUnit,.contactPeople,.hearViewsAndRequests,.conveyViewsAndRequests,.striveToServe]⟩

@[legal_model] def deputyDutiesSecondMapping : CnLaw.LegalModel.EnumerationMapping deputyDutiesSecond :=
  { entries := [("同原选举单位和人民保持密切的联系",[.contactElectingUnit,.contactPeople]), ("听取和反映人民的意见和要求",[.hearViewsAndRequests,.conveyViewsAndRequests]), ("努力为人民服务",[.striveToServe])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }



/-! ## 第77条：原选举单位监督及依法罢免 -/

/-- 原选举单位监督以代表身份和由本单位选出的事实为前提；不从所在地域或现居地推知原选举单位。 -/
@[legal_model] def supervision (isDeputy electedByThisUnit : FactStatus) := isDeputy.and electedByThisUnit

/-- 第77条原选举单位的罢免权另须依法定程序；监督关系本身不证明已完成程序。
在原选举单位监督关系成立之外，还核验本次罢免的适用法定程序。三态缺证不自动成立。 -/
@[legal_model] def mayRecall (isDeputy electedByThisUnit applicableProcedureSatisfied : FactStatus) :=
  (supervision isDeputy electedByThisUnit).and applicableProcedureSatisfied

@[legal_source] def source2018Art77p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨77,0⟩,"1"⟩
  quotation := "全国人民代表大会代表受原选举单位的监督。原选举单位有权依照法律规定的程序罢免本单位选出的代表。"

@[legal_model] def deputySupervisionModelBinding :=
  CnLaw.LegalModel.mk
    { source := source2018Art77p1, methods := [.literal]
      conclusion := "代表受原选举单位监督，原选举单位有权依法罢免。"
      scopeNote := "监督不自动证明罢免程序已满足。" }
    (((supervision, mayRecall)))

/-! ## 第78条：组织与工作程序的法定依据 -/

@[legal_model, legal_non_action] inductive StatutorySubject where | organization | workingProcedure | other deriving DecidableEq, Repr

/-- 第78条指向法律规定，须核对适用于具体组织安排或工作程序的法律条款。 -/
@[legal_model] def statutoryBasis (organ : OrgId) (s : StatutorySubject) (applicableLaw : FactStatus) :=
  (FactStatus.ofBool ((organ == npcOrgId || organ == npcscOrgId) && s != .other)).and applicableLaw

@[legal_source] def source2018Art78p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨78,0⟩,"1"⟩
  quotation := "全国人民代表大会和全国人民代表大会常务委员会的组织和工作程序由法律规定。"

@[legal_model] def statutoryOrganizationModelBinding :=
  CnLaw.LegalModel.mk
    { source := source2018Art78p1, methods := [.literal]
      conclusion := "全国人大和常委会组织与工作程序由法律规定。"
      scopeNote := "具体适用法律须另行确认。" }
    ((statutoryBasis))

/- other 为不属于本条组织/工作程序的比较事项。 -/
attribute [legal_auxiliary "不属于第78条两个明列法定事项"] StatutorySubject.other

@[legal_model] def statutorySubjects : CnLaw.LegalModel (List StatutorySubject) :=
  CnLaw.LegalModel.mk statutoryOrganizationModelBinding.reading [.organization,.workingProcedure]

@[legal_model] def statutorySubjectMapping : CnLaw.LegalModel.EnumerationMapping statutorySubjects :=
  { entries := [("组织",[.organization]), ("工作程序",[.workingProcedure])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }



/-! ## 共享动作概念的本条解释适配
只提供该法律语境下的动作词义成分，不改变主体、对象、程序及外部事实条件。 -/

@[legal_model] def deputyConductConcepts : CnLaw.LegalModel (Conduct → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk speechVoteBinding.reading
    (fun
      | .speech => [.speak]
      | .vote => [.vote]
      | .other => [])

@[legal_model] def deputyDutyConcepts : CnLaw.LegalModel (Duty → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk deputyDutiesModelBinding.reading
    (fun
      | .observeConstitutionAndLaw => [.comply]
      | .preserveStateSecrets => [.preserveSecret]
      | .assistImplementation => [.assist,.implement]
      | .contactElectingUnit => [.contact]
      | .contactPeople => [.contact]
      | .hearViewsAndRequests => [.hear]
      | .conveyViewsAndRequests => [.convey]
      | .striveToServe => [.serve])


end CnLaw.Semantics.Constitution.DeputyMandate
