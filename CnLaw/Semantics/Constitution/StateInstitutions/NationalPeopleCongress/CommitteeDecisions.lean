import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers

/-!
# 形式化范围：宪法第67条第18至22项（2018年；2004年对应17至21项正文核对）。列举决定权及全国人大另行授予的权力。

## 明列决定权与开放授权
2018年第18—21项分别涉及特赦、战争状态宣布、总/局部动员、全国或个别省级地区紧急状态。
第19项须闭会并具备武装侵犯或履行共同防止侵略条约的法定事实之一；第21项范围不含省级范围内部分地区。
这些事实为抽象法律输入，不涉及现实行动或操作方法。旧版项号因增列监察机关而移动，历史引句与现行 Norm 分开。
第22项另由全国人大授予其他职权，不能把该条本身当成具体授权凭据。
回归验证错地域及条件未知不会自动成立；具名授权须交权限内核核验授予者、受授者与具体范围。
-/
namespace CnLaw.Semantics.Constitution.CommitteeDecisions

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 第18至21项共同决定权表示与模型 -/

/-- 紧急状态地域类型区分全国、个别省级地区和其范围内部分地区，以避免混淆常委会与国务院的地域权限。 -/
@[legal_model, legal_non_action] inductive Area where
  | nationwide | individualProvince | individualAutonomousRegion | individualMunicipality | subprovincial
  deriving DecidableEq, Repr

/-- 第67条第18—22项的决定事项类别；有关触发事实、权限和地域范围均须另核。 -/
@[legal_model, legal_action] inductive Decision where
  | specialPardon | generalMobilization | partialMobilization | emergency (area : Area)
  | declarationOfWarState
  deriving DecidableEq, Repr

/-- 条约条件由外部证据确定，须核实为履行国际间共同防止侵略的特定条约所必需。
actor 必须为常委会。战争状态分支额外要求闭会与两个法定事由之一；其他已列事项按各自范围判断，不附加战争分支的条件。动员和紧急状态仅作规范类型区分。 -/
@[legal_model] def authority (actor : OrgId) (d : Decision) (recess armedInfringement treatyNecessity : FactStatus) :=
  if actor != npcscOrgId then .negated else
  match d with
  | .declarationOfWarState => recess.and (armedInfringement.or treatyNecessity)
  | .emergency .subprovincial => .negated
  | _ => .established

/-! ## 第18、20、21项：特赦、总或局部动员、紧急状态 -/


@[legal_source] def source2018Art67p1Item18 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（十八）决定特赦；"

@[legal_source] def source2018Art67p1Item20 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（二十）决定全国总动员或者局部动员；"

@[legal_source] def source2018Art67p1Item21 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（二十一）决定全国或者个别省、自治区、直辖市进入紧急状态；"

@[legal_model] def otherListedDecisionsModelBinding : LegalModel (OrgId → Decision → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := source2018Art67p1Item18, methods := [.literal]
     conclusion := "常委会决定特赦、总或局部动员，以及全国或个别省级地区进入紧急状态。"
     scopeNote := "仅核定抽象法定机关及明列地域，不能推定事实发生或具体决定已作出。"
     supporting := [⟨source2018Art67p1Item20,.relatedProvision,"总动员或局部动员。"⟩,⟨source2018Art67p1Item21,.relatedProvision,"全国或个别省级紧急状态。"⟩] }, authority⟩

@[legal_model] def pardonDecisions : CnLaw.LegalModel (List Decision) :=
  ⟨{ source := source2018Art67p1Item18, methods := [.literal]
     conclusion := "第18项特赦决定。"
     scopeNote := "只作抽象法律权限识别。" }, [.specialPardon]⟩

@[legal_model] def pardonDecisionMapping : CnLaw.LegalModel.EnumerationMapping pardonDecisions :=
  { entries := [("特赦",[.specialPardon])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def mobilizationDecisions : CnLaw.LegalModel (List Decision) :=
  ⟨{ source := source2018Art67p1Item20, methods := [.literal]
     conclusion := "第20项两类动员决定。"
     scopeNote := "只作抽象法定事项识别。" }, [.generalMobilization,.partialMobilization]⟩

@[legal_model] def mobilizationDecisionMapping : CnLaw.LegalModel.EnumerationMapping mobilizationDecisions :=
  { entries := [("全国总动员",[.generalMobilization]), ("局部动员",[.partialMobilization])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def emergencyAreas : CnLaw.LegalModel (List Area) :=
  ⟨{ source := source2018Art67p1Item21, methods := [.literal]
     conclusion := "第21项列全国或个别省级地区。"
     scopeNote := "不包括省级行政区内部分地区。" }, [.nationwide,.individualProvince,.individualAutonomousRegion,.individualMunicipality]⟩

@[legal_model] def emergencyAreaMapping : CnLaw.LegalModel.EnumerationMapping emergencyAreas :=
  { entries := [("全国",[.nationwide]), ("个别省、自治区、直辖市",[.individualProvince,.individualAutonomousRegion,.individualMunicipality])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def emergencyDecisions : CnLaw.LegalModel (List Decision) :=
  ⟨{ source := source2018Art67p1Item21, methods := [.literal]
     conclusion := "该项决定事项附明列地域。"
     scopeNote := "不推定个案紧急状态。" }, (emergencyAreas.expected.map Decision.emergency)⟩

@[legal_model] def emergencyDecisionMapping : CnLaw.LegalModel.EnumerationMapping emergencyDecisions :=
  { entries := [("全国",[.emergency .nationwide]), ("个别省、自治区、直辖市",[.emergency .individualProvince,.emergency .individualAutonomousRegion,.emergency .individualMunicipality])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 地域类型另含第89条国务院权限所用的部分地区，不能当作第67条明列。 -/
@[legal_source] def subprovincialScopeSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨89,0⟩,"1"⟩
  quotation := "（十六）依照法律规定决定省、自治区、直辖市的范围内部分地区进入紧急状态；"

@[legal_model] def subprovincialAreas : CnLaw.LegalModel (List Area) :=
  ⟨{ source := subprovincialScopeSource, methods := [.literal]
     conclusion := "第89条另列省级行政单位范围内部分地区。"
     scopeNote := "仅为地域类别比较，国务院具体授权及条件由相应专题另行核验。" }, [.subprovincial]⟩

@[legal_model] def subprovincialAreaMapping : CnLaw.LegalModel.EnumerationMapping subprovincialAreas :=
  { entries := [("省、自治区、直辖市的范围内部分地区",[.subprovincial])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }



-- 省级区域内部分地区不属第21项常委会的明列紧急状态地域，区别于国务院第89条。
example : authority npcscOrgId (.emergency .subprovincial) .undetermined .undetermined .undetermined = .negated := by decide

/-! ## 第19项：战争状态宣布的法定决定权限 -/

@[legal_source] def warDecisionSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（十九）在全国人民代表大会闭会期间，如果遇到国家遭受武装侵犯或者必须履行国际间共同防止侵略的条约的情况，决定战争状态的宣布；"

@[legal_model] def warDecisionBinding : LegalModel (OrgId → Decision → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := warDecisionSource, methods := [.literal]
     conclusion := "闭会且发生武装侵犯或必须履行国际共同防止侵略条约之一，方满足本项法定行权条件。"
     scopeNote := "仅法定决定权限及抽象外部事实；不是实际军事、外交措施判断。"
     externalFacts := ["全国人大闭会、武装侵犯事实或特定条约履行必要性。"] }, authority⟩

@[legal_model] def warDecisions : CnLaw.LegalModel (List Decision) :=
  CnLaw.LegalModel.mk warDecisionBinding.reading [.declarationOfWarState]

@[legal_model] def warDecisionMapping : CnLaw.LegalModel.EnumerationMapping warDecisions :=
  { entries := [("决定战争状态的宣布",[.declarationOfWarState])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }



-- 即使闭会已成立，两个法定事由之一尚未核定、另一已否定，不能推导战争状态宣布条件成立。
example : authority npcscOrgId .declarationOfWarState .established .undetermined .negated = .undetermined := by decide

/-! ## 第22项：其他授予职权 -/


/-- 其他职权须有全国人大另行授予的依据。授权档案缺失或不匹配时结论待定；匹配后由内核核验时间、事项、地域和条件。
先据授权 ID 找到唯一档案、验证请求主体、受授人和全国人大授予人；交由 evaluateAuthority 继续判断，不以授权记录名称代替实际权限。 -/
@[legal_model] def assessOtherPower (archive : List AuthorityGrant) (orgs : List OrgRecord)
    (id : String) (request : AuthorityRequest) : Option AuthorityDecision := do
  let g ← resolveGrantById archive id
  guard (request.actor == npcscOrgId && g.grantee == npcscOrgId && g.grantor == some npcOrgId)
  return evaluateAuthority orgs g request

@[legal_source] def otherPowerSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（二十二）全国人民代表大会授予的其他职权。"

@[legal_model] def otherPowerBinding : LegalModel (List AuthorityGrant → List OrgRecord → String → AuthorityRequest → Option AuthorityDecision) :=
  ⟨{ source := otherPowerSource, methods := [.literal]
     conclusion := "其他职权须全国人大另行授权，常委会不能由兜底条款自行取得未授权事项。"
     scopeNote := "仅真实匹配授权决定且符合适用范围时进入原权限内核，不自动确认个案授权。"
     externalFacts := ["授权档案真实性、日期、事项、地域与条件。"] }, assessOtherPower⟩

/-! ## 共享动作概念的本条解释适配
只提供该法律语境下的动作词义成分，不改变主体、对象、程序及外部事实条件。 -/

@[legal_model] def committeeDecisionConcepts : CnLaw.LegalModel (Decision → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk { otherListedDecisionsModelBinding.reading with supporting := otherListedDecisionsModelBinding.reading.supporting ++ [⟨warDecisionSource,.relatedProvision,"战争状态宣布决定。"⟩] }
    (fun
      | .specialPardon => [.decide,.pardon]
      | .generalMobilization => [.decide,.mobilize]
      | .partialMobilization => [.decide,.mobilize]
      | .emergency _ => [.decide]
      | .declarationOfWarState => [.decide,.announce])


end CnLaw.Semantics.Constitution.CommitteeDecisions
