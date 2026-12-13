import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers
import CnLaw.Semantics.Constitutional.Legislation.Authority

/-!
# 全国人大常委会的立法权限（宪法第67条第2、3项）

以2018年修正文本为现行锚点，2004年正文有独立对照。
第2项为其他法律的制定、修改权限；第3项为全国人大所制定法律的有限补充、修改权限。
两条的适用类别不同：第2项排除全国人大保留的法律；第3项要求闭会、部分变更、该法由全国人大制定，
且不得抵触该法基本原则。其余制定程序、具体保留范围和原则抵触事实均须依法另核。
这里的三态结果仅对应所引条文的权限条件，不等于个案生效或合法性判断。

## 前提的可追溯性与独立对照
第2项的排除对象是应由全国人大制定的法律；“未找到保留依据”与“已核定并非保留”不同。
第3项的部分修改、原制定主体、闭会和不得抵触基本原则分别关联同一拟议修改，不能把其中任一条件应用至其他法律。
已知布尔输入与2023年立法法既有计算的桥接定理只证明该输入域内一致，不同时证明2023年规则适用于历史事项。
真实结构抽取保存闭会条件和抵触例外；独立回归进一步核对行为文字中的制定者及“部分”，并测试漏部分、错制定者和例外反极性。
缺少条件或者遇到未知表达时，核验保留待定，不能用程序生成新法律判断。
-/
namespace CnLaw.Semantics.Constitution.CommitteeLegislation

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority CnLaw.Semantics.Legislation

/-! ## 共用立法动作类型 -/

@[legal_model, legal_action] inductive Action where | enact | amend | supplement deriving DecidableEq, Repr

/-! ## 第2项：制定、修改其他法律 -/

/-- 第2项：以全国人大保留为排除条件。若保留类别未核定，不能因为未查到保留依据认定常委会已有权限。
reservedToNpc 表示该法律是否依法属于人大保留；否定该事实才可能成立常委会的本项权限。补充不属于本项行为，适用第三项须另查。 -/
@[legal_model] def otherLaw (actor : OrgId) (action : Action) (reservedToNpc : FactStatus) : FactStatus :=
  (FactStatus.ofBool (actor == npcscOrgId && action != .supplement)).and reservedToNpc.not

@[legal_source] def source2018Art67p1Item2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（二）制定和修改除应当由全国人民代表大会制定的法律以外的其他法律；"

@[legal_model] def otherLawsModelBinding : LegalModel (OrgId → Action → FactStatus → FactStatus) :=
  ⟨{ source := source2018Art67p1Item2, methods := [.literal]
     conclusion := "制定与修改应由全国人大制定以外的其他法律，不包括第三项的部分补充路径。"
     scopeNote := "只核验明列机关和法律类别；是否为全国人大保留须另核。"
     externalFacts := ["拟议法律是否应当由全国人大制定。"] }, otherLaw⟩

/-- 两项权限的动作范围分别出自各自法条，不能因共用 Action 认定均可补充。 -/
@[legal_model] def otherLawActions : CnLaw.LegalModel (List Action) :=
  CnLaw.LegalModel.mk otherLawsModelBinding.reading [.enact,.amend]

@[legal_model] def otherLawActionMapping : CnLaw.LegalModel.EnumerationMapping otherLawActions :=
  { entries := [("制定和修改",[.enact,.amend])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

-- 第2项保留类别未知，就不能确认属于常委会的“其他法律”。
example : otherLaw npcscOrgId .enact .undetermined = .undetermined := by decide

/-! ## 第3项：闭会期间部分补充修改 -/

/-- 第3项：限定机关、法律制定者、部分变更、闭会四个方面，并要求不抵触该法基本原则。
五项条件合取；抵触事实取否定后参与判断，未知不等于不抵触。
参数仅代表针对同一拟议补充或修改所核定的事实，不由机关名称推知该法基本原则。
npcEnacted、partialChange、recess 对应制定机关、部分变更、闭会，conflictsWithPrinciples 对应基本原则抵触。后者取否定后加入合取；未知抵触不能被解释为不抵触。 -/
@[legal_model] def npcLawChange (actor : OrgId) (action : Action)
    (npcEnacted partialChange recess conflictsWithPrinciples : FactStatus) : FactStatus :=
  FactStatus.all [FactStatus.ofBool (actor == npcscOrgId && action != .enact),
    npcEnacted, partialChange, recess, conflictsWithPrinciples.not]

@[legal_source] def source2018Art67p1Item3 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（三）在全国人民代表大会闭会期间，对全国人民代表大会制定的法律进行部分补充和修改，但是不得同该法律的基本原则相抵触；"

@[legal_model] def partialNpcLawAmendmentModelBinding : LegalModel (OrgId → Action → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := source2018Art67p1Item3, methods := [.literal]
     conclusion := "闭会期间只对全国人大制定的法律部分补充修改，且不得抵触其基本原则。"
     scopeNote := "四项事实均对应同一法案；不得以缺证认定不抵触。"
     externalFacts := ["全国人大制定、部分变更、闭会及基本原则抵触认定。"] }, npcLawChange⟩

@[legal_model] def partialChangeActions : CnLaw.LegalModel (List Action) :=
  CnLaw.LegalModel.mk partialNpcLawAmendmentModelBinding.reading [.supplement,.amend]

@[legal_model] def partialChangeActionMapping : CnLaw.LegalModel.EnumerationMapping partialChangeActions :=
  { entries := [("部分补充和修改",[.supplement,.amend])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 对两个已知布尔输入复用立法法的计算。这里只证明计算一致，2023年立法法的时间效力另行判断。 -/
private theorem known_partial_bridge (r conflict : Bool) :
    npcLawChange npcscOrgId .amend .established .established (.ofBool r) (.ofBool conflict) =
      .ofBool (art10Authority .standingCommittee (.partialNpcAmendment r (!conflict))) := by
  cases r <;> cases conflict <;> rfl

-- 第3项即使制定主体、部分变更与闭会均已成立，基本原则抵触未知仍返回待定。
example : npcLawChange npcscOrgId .amend .established .established .established .undetermined = .undetermined := by decide

/-! ## 共享动作概念的本条解释适配
只提供该法律语境下的动作词义成分，不改变主体、对象、程序及外部事实条件。 -/

@[legal_model] def legislativeActionConcepts : CnLaw.LegalModel (Action → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk { otherLawsModelBinding.reading with supporting := [⟨source2018Art67p1Item3,.relatedProvision,"部分补充和修改。"⟩] }
    (fun
      | .enact => [.enact]
      | .amend => [.amend]
      | .supplement => [.supplement])


end CnLaw.Semantics.Constitution.CommitteeLegislation
