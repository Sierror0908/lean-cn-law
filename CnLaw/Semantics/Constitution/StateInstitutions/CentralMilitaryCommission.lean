import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeLists
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Personnel
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.StandingCommitteeTerm

/-!
# 中央军事委员会（第93、94条）

第93条分别涉及机关定位、职务组成、主席负责制与届期；第94条明列负责对象。
1982、2004及2018年正文相同；历史正文见证不等于历史抽取核验。

## 法律含义与核验边界
第93条中的领导全国武装力量、主席负责制、委员会组成及届期属于不同规范命题。
组成名单的“主席”是单数职务表述，本模型采用一席的普通文义解释；“若干”只表达未确定数量，不补写人数。
第94条明示主席向全国人大和常委会负责。与国务院第92条明列“负责并报告工作”相比，这里没有把报告义务纳入本条模型；
不据此否定其他法源可能规定报告义务。有关真实人员、人数、任职及具体职权均需外部证据。
回归以主席对人大负责和总理不属于本条责任主体为对照；1982、2004、2018正文见证不等同于旧版结构化数据审核。
-/

namespace CnLaw.Semantics.Constitution.CentralMilitaryCommission

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 第93条第1款：机关定位 -/

/-- 第93条第一款只把领导全国武装力量的机关确定为中央军委；此识别不是对任何具体命令、个人职权或行动条件的授权。 -/
@[legal_model] def leadershipHolder : CommitteeLists.OversightTarget := .militaryCommission

@[legal_source] def source2018Art93p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨93,0⟩,"1"⟩
  quotation := "中华人民共和国中央军事委员会领导全国武装力量。"

@[legal_model] def militaryLeadershipModelBinding : CnLaw.LegalModel (CommitteeLists.OversightTarget) :=
  ⟨{ source := source2018Art93p1, methods := [.literal]
     conclusion := "中央军委是该条规定的领导机关。"
     scopeNote := "仅机关识别，不推定具体行动权限。" },
   leadershipHolder⟩

/-! ## 第93条第2—5款：组成人员与人数表述 -/

/-- 第93条第二至五款所列的三个职务类别：主席、副主席、委员。类型不含实际任职人，人数另由数量表述记录。 -/
@[legal_model, legal_non_action] inductive Seat where | chair | viceChair | member deriving DecidableEq

/-- 第93条第3—5款的数量表述：一席为单数职务的模型读法，若干不设定具体人数。 -/
@[legal_model, legal_non_action] inductive NumberSpecified where | one | several deriving DecidableEq

/-- 第93条明列主席、副主席和委员三类职务；列表表达组成类型，并非实际在任人员名册。 -/
@[legal_model] def composition : List (Seat × NumberSpecified) :=
  [(.chair,.one),(.viceChair,.several),(.member,.several)]

@[legal_source] def compositionBindingSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨93,0⟩,"2"⟩
  quotation := "中央军事委员会由下列人员组成："

@[legal_model] def compositionBinding : CnLaw.LegalModel (List (Seat × NumberSpecified)) :=
  ⟨{ source := compositionBindingSource, methods := [.literal]
     conclusion := "条文列主席、副主席若干人、委员若干人；模型将单数主席解释为一席。"
     scopeNote := "职务类别和人数表述，不推定实际人数。"
     supporting := [⟨⟨⟨.registered "cn_01_001","2018-03-11",⟨93,0⟩,"3"⟩,"主席，"⟩,.relatedProvision,"主席的单数职务表述。"⟩,
       ⟨⟨⟨.registered "cn_01_001","2018-03-11",⟨93,0⟩,"4"⟩,"副主席若干人，"⟩,.relatedProvision,"副主席人数。"⟩,
       ⟨⟨⟨.registered "cn_01_001","2018-03-11",⟨93,0⟩,"5"⟩,"委员若干人。"⟩,.relatedProvision,"委员人数。"⟩] },
   composition⟩

/-- 明列三类职务及其数量读法以各子款原文为依据；单数主席不是补写“一人”。 -/
@[legal_model] def compositionMapping : CnLaw.LegalModel.EnumerationMapping compositionBinding :=
  { entries := [("主席，",[(.chair,.one)]), ("副主席若干人",[(.viceChair,.several)]),
      ("委员若干人",[(.member,.several)])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 真实组成核验只声明本条实际词义；抽取可省去主席后的逗号。
漏项、错配、换序等一般行为由通用核验回归覆盖，不为本条另造反例。 -/
@[norm_projection] def compositionProjection : CnLaw.LegalModel.EnumerationProjection compositionBinding :=
  { relation := .composition, paragraphRelations := [.composition], actor := "中央军事委员会",
    prerequisites := []
    decode := fun text => do
      guard (text.startsWith "由" && text.endsWith "组成")
      ((text.drop 1 |>.dropEnd 2).toString.splitOn "、").mapM fun token => do
        let canonical := if token == "主席" then "主席，" else token
        let [value] ← compositionMapping.decode canonical | none
        return value }

/-! ## 第93条第6款：主席负责制 -/

/-- 主席负责制中的负责职务是中央军委主席；不要与国务院总理负责制混用。 -/
@[legal_model] def responsibleOffice : Personnel.Office := .militaryChair

@[legal_source] def source2018Art93p6 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨93,0⟩,"6"⟩
  quotation := "中央军事委员会实行主席负责制。"

@[legal_model] def militaryChairResponsibilityModelBinding : CnLaw.LegalModel (Personnel.Office) :=
  ⟨{ source := source2018Art93p6, methods := [.literal]
     conclusion := "中央军委实行主席负责制。"
     scopeNote := "仅负责职务，不等同于所有具体授权。" },
   responsibleOffice⟩

/-! ## 第93条第7款：任期 -/

/-- 复用届期相等的一般判断，由本条的解释关联确定适用机关。 -/
@[legal_model] abbrev sameTerm := StandingCommitteeTerm.sameTerm

@[legal_source] def source2018Art93p7 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨93,0⟩,"7"⟩
  quotation := "中央军事委员会每届任期同全国人民代表大会每届任期相同。"

@[legal_model] def militaryTermModelBinding : CnLaw.LegalModel (Nat → Nat → Bool) :=
  ⟨{ source := source2018Art93p7, methods := [.literal]
     conclusion := "中央军委每届任期同全国人大每届任期相同。"
     scopeNote := "任期相等，不推定个案任期起止。" },
   sameTerm⟩

/-! ## 第94条：负责对象与义务范围 -/

/-- 第94条明列两个负责对象；本条未规定报告工作的义务，其他法源另查。
仅当输入职务为军委主席时返回第94条两项负责对象；其它职务的空名单只表示不由本条明列。 -/
@[legal_model] def answerableTo (office : Personnel.Office) : List OrgId :=
  if office == responsibleOffice then [npcOrgId,npcscOrgId] else []

/-- 负责与报告工作是可区分的义务类型；第94条只明列前者。 -/
@[legal_model, legal_action] inductive Duty where | responsibility | reporting deriving DecidableEq

/- 报告工作为比较用的非本条义务类型，不以第94条的沉默否定其他法源。 -/
attribute [legal_auxiliary "用于区别本条未列的报告工作义务，不是第94条明列"] Duty.reporting

/-- 限定为第94条明文的义务类型。其他法源中的义务另行核对。
在本条列明的负责对象中仅返回负责义务，不返回报告工作义务；受任职、相对机关的实际事实约束。 -/
@[legal_model] def expressDuties (office : Personnel.Office) (recipient : OrgId) : List Duty :=
  if (answerableTo office).contains recipient then [.responsibility] else []

@[legal_source] def responsibilityBindingSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨94,0⟩,"1"⟩
  quotation := "中央军事委员会主席对全国人民代表大会和全国人民代表大会常务委员会负责。"

@[legal_model] def responsibilityBinding : CnLaw.LegalModel (List OrgId) :=
  ⟨{ source := responsibilityBindingSource, methods := [.literal]
     conclusion := "主席对全国人大和常委会负责。"
     scopeNote := "仅第94条明列负责对象。" },
   answerableTo responsibleOffice⟩

@[legal_model] def militaryAccountabilityModelBinding : CnLaw.LegalModel (Personnel.Office → OrgId → List Duty) :=
  ⟨{ source := responsibilityBindingSource, methods := [.literal]
     conclusion := "主席对两个机关负责，本条未明列报告义务。"
     scopeNote := "本条明列义务；其他法源另查。" },
   expressDuties⟩

@[legal_model] def responsibilityMapping : CnLaw.LegalModel.EnumerationMapping responsibilityBinding :=
  { entries := [("全国人民代表大会和", [npcOrgId]), ("全国人民代表大会常务委员会", [npcscOrgId])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def dutyBinding : CnLaw.LegalModel (List Duty) :=
  CnLaw.LegalModel.mk militaryAccountabilityModelBinding.reading
    (expressDuties .militaryChair npcOrgId)
@[legal_model] def dutyMapping : CnLaw.LegalModel.EnumerationMapping dutyBinding :=
  { entries := [("负责", [.responsibility])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-! ## 模型回归 -/

-- 第94条第一正例：军委主席对全国人大承担本条明示负责义务，不增加报告义务。
example : expressDuties .militaryChair npcOrgId = [.responsibility] := by decide

-- 相同相对机关但职务换为总理，不能适用第94条；这不否定总理依其他条款承担责任。
example : expressDuties .premier npcOrgId = [] := by decide

/-! ## 共享动作概念的本条解释适配
只提供该法律语境下的动作词义成分，不改变主体、对象、程序及外部事实条件。 -/

@[legal_model] def militaryDutyActionConcepts : CnLaw.LegalModel (Duty → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk militaryAccountabilityModelBinding.reading
    (fun
      | .responsibility => [.beResponsible]
      | .reporting => [])


end CnLaw.Semantics.Constitution.CentralMilitaryCommission
