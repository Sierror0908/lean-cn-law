import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Congress

/-!
# 全国人大的人事选举、决定人选与罢免（第62条第4—9项、第63条第1—6项）

2018年修正文本以职务、行为、必要提名依据分别建模；个案资格、投票与程序不在本模块内。

## 职务列举与提名证据
第62条既包括选举主席、副主席、军委主席以及监察、法院、检察机关负责人，也包括按特定提名者决定国务院或军委有关人选。
“选举”与“决定人选”不是同一动作；模型中提名依据由职务路线确定，缺证不得等同于提名条件满足。
第63条罢免列举与第62条人选路线共用职务类型，但本条并未明示与选择路线相同的提名条件。
具体资格、投票有效性、提名提请是否真实及实际任免程序由其他法源与事实核对。
-/

namespace CnLaw.Semantics.Constitution.Personnel

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 第62条第4—9项：选举与决定人选 -/

/-- 第62、63条人事事项的职务全集，用类型保存不同职务，避免由相同机关名称合并主席、总理等职位。 -/
@[legal_model, legal_non_action] inductive Office where
  | president | vicePresident | premier | vicePremier | stateCouncillor | minister
  | commissionDirector | auditorGeneral | secretaryGeneral | militaryChair | militaryMember
  | supervisionDirector | courtPresident | procuratorGeneral
  deriving DecidableEq, Repr

/-- 有限表示类型的全部构造子，用于穷尽输入而非法定范围假设。 -/
@[legal_auxiliary "穷尽表示类型供选任与罢免模型计算，不作为任何版本的法定职务名单"]
def officeUniverse : List Office :=
  [.president,.vicePresident,.premier,.vicePremier,.stateCouncillor,.minister,
   .commissionDirector,.auditorGeneral,.secretaryGeneral,.militaryChair,.militaryMember,
   .supervisionDirector,.courtPresident,.procuratorGeneral]

@[legal_auxiliary "有限类型全集的覆盖证明，不是法律职权判断"]
theorem officeUniverse_complete (office : Office) : office ∈ officeUniverse := by
  cases office <;> decide

/-- 第62条选举、决定人选与第63条罢免的动作不同，即使职务相同也不合并。 -/
@[legal_model, legal_action] inductive Action where
  | elect | decideNominee | remove
  deriving DecidableEq, Repr

/-- 第62条明列的提名职务，不能从机关身份推定本次提名已经作出。 -/
@[legal_model, legal_non_action] inductive Nominator where
  | president | premier | militaryChair
  deriving DecidableEq, Repr

/-- 这里只核验所引条款的权限范围。其中选举与罢免条款未列提名条件；其他法源中的程序要求另查。
人事权限记录包含有权机关、动作、职位及可能的提名来源。none 是本条没有明列提名条件，不意味着所有程序均可省略。 -/
@[legal_model] structure Power where
  actor : OrgId
  action : Action
  office : Office
  nomination : Option Nominator
  deriving DecidableEq, Repr

/-- 按第62条明列职务给出全国人大的选举或决定人选路径及提名主体。 -/
@[legal_model] def selection (office : Office) : Power :=
  match office with
  | .premier => ⟨npcOrgId, .decideNominee, office, some .president⟩
  | .vicePremier | .stateCouncillor | .minister | .commissionDirector | .auditorGeneral | .secretaryGeneral =>
    ⟨npcOrgId, .decideNominee, office, some .premier⟩
  | .militaryMember => ⟨npcOrgId, .decideNominee, office, some .militaryChair⟩
  | .president | .vicePresident | .militaryChair | .courtPresident | .procuratorGeneral =>
    ⟨npcOrgId, .elect, office, none⟩
  | .supervisionDirector => ⟨Congress.Function.electSupervisionDirector.holder, .elect, office, none⟩

/-- 外部认定须对应指定提名人及本次人选。此处核验提名条件，任命最终效力另行判断。
有提名者时核对相应外部认定，没有本条明列提名条件时不增造该事实要求；不判断其他任职手续。 -/
@[legal_model] def Power.nominationEvidence (power : Power) (assessment : Nominator → FactStatus) : FactStatus :=
  power.nomination.elim .established assessment

@[legal_source] def source2018Art62p1Item4 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（四）选举中华人民共和国主席、副主席；"

@[legal_source] def source2018Art62p1Item5 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（五）根据中华人民共和国主席的提名，决定国务院总理的人选；根据国务院总理的提名，决定国务院副总理、国务委员、各部部长、各委员会主任、审计长、秘书长的人选；"

@[legal_source] def source2018Art62p1Item6 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（六）选举中央军事委员会主席；根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选；"

@[legal_source] def source2018Art62p1Item7 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（七）选举国家监察委员会主任；"

@[legal_source] def source2018Art62p1Item8 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（八）选举最高人民法院院长；"

@[legal_source] def source2018Art62p1Item9 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（九）选举最高人民检察院检察长；"

@[legal_model] def selectionRouteModelBinding :=
  CnLaw.LegalModel.mk
    { source := source2018Art62p1Item4, methods := [.literal]
      conclusion := "全国人大按所列职务分别选举或根据特定提名人决定人选。"
      scopeNote := "提名须针对该次人选；决定人选不等同于任命生效。"
      supporting := [⟨source2018Art62p1Item5,.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨source2018Art62p1Item6,.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨source2018Art62p1Item7,.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨source2018Art62p1Item8,.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨source2018Art62p1Item9,.relatedProvision,"同一判断所涉独立条文。"⟩] }
    (((selection, Power.nominationEvidence)))

/-- 保留完整职务—动作—提名人记录；交换不同职务的提名或决定方式会改变这份名单。 -/
@[legal_model] def selectionPowers : CnLaw.LegalModel (List Power) :=
  CnLaw.LegalModel.mk selectionRouteModelBinding.reading (officeUniverse.map selection)

@[legal_model] def selectionPowerMapping : CnLaw.LegalModel.EnumerationMapping selectionPowers :=
  { entries := [("中华人民共和国主席、副主席",[⟨npcOrgId,.elect,.president,none⟩,⟨npcOrgId,.elect,.vicePresident,none⟩]),
      ("国务院总理的人选",[⟨npcOrgId,.decideNominee,.premier,some .president⟩]),
      ("副总理、国务委员、各部部长、各委员会主任、审计长、秘书长",[⟨npcOrgId,.decideNominee,.vicePremier,some .premier⟩,⟨npcOrgId,.decideNominee,.stateCouncillor,some .premier⟩,⟨npcOrgId,.decideNominee,.minister,some .premier⟩,⟨npcOrgId,.decideNominee,.commissionDirector,some .premier⟩,⟨npcOrgId,.decideNominee,.auditorGeneral,some .premier⟩,⟨npcOrgId,.decideNominee,.secretaryGeneral,some .premier⟩]),
      ("选举中央军事委员会主席",[⟨npcOrgId,.elect,.militaryChair,none⟩]),
      ("中央军事委员会其他组成人员",[⟨npcOrgId,.decideNominee,.militaryMember,some .militaryChair⟩]),
      ("选举国家监察委员会主任",[⟨npcOrgId,.elect,.supervisionDirector,none⟩]),
      ("选举最高人民法院院长",[⟨npcOrgId,.elect,.courtPresident,none⟩]),
      ("选举最高人民检察院检察长",[⟨npcOrgId,.elect,.procuratorGeneral,none⟩])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-! ## 第63条第1—6项：罢免职务 -/

/-- 第63条按所列 Office 给出全国人大罢免动作。本条未明定提名路线，不套用第62条决定人选的提名条件。 -/
@[legal_model] def removal (office : Office) : Power := ⟨npcOrgId, .remove, office, none⟩

@[legal_source] def source2018Art63p1Item1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨63,0⟩,"1"⟩
  quotation := "（一）中华人民共和国主席、副主席；"

@[legal_source] def source2018Art63p1Item2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨63,0⟩,"1"⟩
  quotation := "（二）国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长；"

@[legal_source] def source2018Art63p1Item3 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨63,0⟩,"1"⟩
  quotation := "（三）中央军事委员会主席和中央军事委员会其他组成人员；"

@[legal_source] def source2018Art63p1Item4 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨63,0⟩,"1"⟩
  quotation := "（四）国家监察委员会主任；"

@[legal_source] def source2018Art63p1Item5 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨63,0⟩,"1"⟩
  quotation := "（五）最高人民法院院长；"

@[legal_source] def source2018Art63p1Item6 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨63,0⟩,"1"⟩
  quotation := "（六）最高人民检察院检察长。"

@[legal_model] def removalRouteModelBinding :=
  CnLaw.LegalModel.mk
    { source := source2018Art63p1Item1, methods := [.literal]
      conclusion := "全国人大有权罢免各项所列职务。"
      scopeNote := "本条未列提名条件，其他程序法源另查。"
      supporting := [⟨source2018Art63p1Item2,.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨source2018Art63p1Item3,.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨source2018Art63p1Item4,.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨source2018Art63p1Item5,.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨source2018Art63p1Item6,.relatedProvision,"同一判断所涉独立条文。"⟩] }
    ((removal))

@[legal_source] def source2018Art63Heading : CnLaw.LawSource.SourceText :=
  ⟨source2018Art63p1Item1.provision,"全国人民代表大会有权罢免下列人员："⟩

/-- 第63条总句的罢免行为与各项对象共同作为解释依据，不把提名路线移入罢免。 -/
@[legal_model] def removalPowers : CnLaw.LegalModel (List Power) :=
  ⟨{ removalRouteModelBinding.reading with
      source := source2018Art63Heading
      supporting := ⟨source2018Art63p1Item1,.relatedProvision,"首项明列职务。"⟩ :: removalRouteModelBinding.reading.supporting },
   officeUniverse.map removal⟩

@[legal_model] def removalPowerMapping : CnLaw.LegalModel.EnumerationMapping removalPowers :=
  { entries := [("中华人民共和国主席、副主席",[⟨npcOrgId,.remove,.president,none⟩,⟨npcOrgId,.remove,.vicePresident,none⟩]),
      ("国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长",[⟨npcOrgId,.remove,.premier,none⟩,⟨npcOrgId,.remove,.vicePremier,none⟩,⟨npcOrgId,.remove,.stateCouncillor,none⟩,⟨npcOrgId,.remove,.minister,none⟩,⟨npcOrgId,.remove,.commissionDirector,none⟩,⟨npcOrgId,.remove,.auditorGeneral,none⟩,⟨npcOrgId,.remove,.secretaryGeneral,none⟩]),
      ("中央军事委员会主席和中央军事委员会其他组成人员",[⟨npcOrgId,.remove,.militaryChair,none⟩,⟨npcOrgId,.remove,.militaryMember,none⟩]),
      ("国家监察委员会主任",[⟨npcOrgId,.remove,.supervisionDirector,none⟩]),
      ("最高人民法院院长",[⟨npcOrgId,.remove,.courtPresident,none⟩]),
      ("最高人民检察院检察长",[⟨npcOrgId,.remove,.procuratorGeneral,none⟩])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-! ## 共享动作概念的本条解释适配
只提供该法律语境下的动作词义成分，不改变主体、对象、程序及外部事实条件。 -/

@[legal_model] def congressPersonnelActionConcepts : CnLaw.LegalModel (Action → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk { selectionRouteModelBinding.reading with supporting := selectionRouteModelBinding.reading.supporting ++ [⟨source2018Art63Heading,.relatedProvision,"罢免的共同动作。"⟩] }
    (fun
      | .elect => [.elect]
      | .decideNominee => [.decide]
      | .remove => [.remove])


end CnLaw.Semantics.Constitution.Personnel
