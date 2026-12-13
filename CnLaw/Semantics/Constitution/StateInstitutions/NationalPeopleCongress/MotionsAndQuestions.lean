import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers

/-!
# 全国人大及常委会议案、质询（第72、73条）

2004及2018年文本按身份、程序、会议及相对机关区分议案与质询。
不推定某次质询实际提出或相关程序完成。

## 提案权与质询权的范围
第72条分别规定人大代表及常委会组成人员依法在各自机关职权范围内提出议案。
第73条限定在全国人大会议期间或常委会会议期间依法律程序提出质询；国务院及各部委是明列受质询机关，
受质询者须答复。提出行为与答复义务的法律方向不同，不把受质询机关也作为提出权主体。
会议、身份、程序、实际质询相对机关均须外部核定；形式化不预测答复内容、期限或具体程序。
-/

namespace CnLaw.Semantics.Constitution.MotionsAndQuestions

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 第72条：依权限与程序提出议案 -/

/-- 第72、73条按人大代表或常委会组成人员区分提出动作的身份，不代表同一人拥有两种资格。 -/
@[legal_model, legal_non_action] inductive Capacity where | deputy | committeeMember deriving DecidableEq, Repr

/-- 把提出者身份映射到相应机关，仅供核验提出范围与会期条件，不从机关直接推断现实身份。 -/
@[legal_model] def Capacity.body : Capacity → OrgId
  | .deputy => npcOrgId
  | .committeeMember => npcscOrgId

/-- 本议案是否属于相应机关职权范围、是否符合法定程序，由调用方核验。
withinCompetence 和 procedure 分别表示议案在该机关职权范围内及依照法律程序提出；同时要求输入机关与提出者身份对应。 -/
@[legal_model] def mayPropose (capacity : Capacity) (body : OrgId) (withinCompetence procedure : FactStatus) :=
  FactStatus.all [.ofBool (capacity.body == body), withinCompetence, procedure]

@[legal_source] def proposalBindingSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨72,0⟩,"1"⟩
  quotation := "全国人民代表大会代表和全国人民代表大会常务委员会组成人员，有权依照法律规定的程序分别提出属于全国人民代表大会和全国人民代表大会常务委员会职权范围内的议案。"

@[legal_model] def proposalBinding :=
  CnLaw.LegalModel.mk
    { source := proposalBindingSource, methods := [.literal]
      conclusion := "人大代表及常委会组成人员分别依各自机关职权和法律程序提出议案。"
      scopeNote := "职权范围及依法程序是独立事实条件。" }
    ((mayPropose))

@[legal_model] def proposalCapacities : CnLaw.LegalModel (List Capacity) :=
  CnLaw.LegalModel.mk proposalBinding.reading [.deputy,.committeeMember]

@[legal_model] def proposalCapacityMapping : CnLaw.LegalModel.EnumerationMapping proposalCapacities :=
  { entries := [("全国人民代表大会代表",[.deputy]), ("全国人民代表大会常务委员会组成人员",[.committeeMember])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }



/-! ## 第73条：质询与答复义务 -/

/-- 第73条明列国务院及各部、各委员会，用 other 保留未在本条范围的比较对象。 -/
@[legal_model, legal_non_action] inductive Respondent where
  | stateCouncil | councilMinistry | councilCommission | other
  deriving DecidableEq, Repr

/- other 为不在第73条明列范围的受质询对象。 -/
attribute [legal_auxiliary "不属于本条明列受质询机关的比较标签"] Respondent.other

/-- 第73条以对应会议期间、明列受质询对象及法律程序为共同前提，身份不自动生成权限。 -/
@[legal_model] def mayInterpellate (capacity : Capacity) (sitting : OrgId → FactStatus) (target : Respondent)
    (procedure : FactStatus) :=
  FactStatus.all [sitting capacity.body, .ofBool (target != .other), procedure]

/-- 受质询机关负有答复义务。须查明该机关身份以及本质询案实际向其提出的事实。
实际向哪一机关提出质询是外部事实；只有被质询者与应答者匹配且 addressed 成立，才核验本条对应答义务。 -/
@[legal_model] def mustAnswer (queried respondent : OrgId) (addressed : FactStatus) :=
  (FactStatus.ofBool (queried == respondent)).and addressed

@[legal_source] def source2018Art73p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨73,0⟩,"1"⟩
  quotation := "全国人民代表大会代表在全国人民代表大会开会期间，全国人民代表大会常务委员会组成人员在常务委员会开会期间，有权依照法律规定的程序提出对国务院或者国务院各部、各委员会的质询案。受质询的机关必须负责答复。"

@[legal_model] def interpellationModelBinding :=
  CnLaw.LegalModel.mk
    { source := source2018Art73p1, methods := [.literal]
      conclusion := "人大代表或常委会组成人员在对应会议期间依法向国务院及部委质询，受质询机关必须答复。"
      scopeNote := "会议、程序与本次质询相对机关须核实。" }
    (((mayInterpellate, mustAnswer)))

@[legal_model] def interpellationTargets : CnLaw.LegalModel (List Respondent) :=
  CnLaw.LegalModel.mk interpellationModelBinding.reading [.stateCouncil,.councilMinistry,.councilCommission]

@[legal_model] def interpellationTargetMapping : CnLaw.LegalModel.EnumerationMapping interpellationTargets :=
  { entries := [("国务院或者",[.stateCouncil]), ("国务院各部",[.councilMinistry]), ("各委员会",[.councilCommission])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }



end CnLaw.Semantics.Constitution.MotionsAndQuestions
