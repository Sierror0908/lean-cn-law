import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.InterpretiveAuthority
import CnLaw.Semantics.Constitutional.Organization.Authority
import CnLaw.Semantics.Shared.OpenEnumeration

/-!
# 形式化范围：中华人民共和国宪法第57、58条、第67条第一、四项及第89条第18项（2018年文本）
机关性质、国家立法权、宪法解释与实施监督及法律解释，以及国务院另行授予的职权。
有权解释的程序、生效与具体授权另查；不把明列职权当作个案事实。
法源：https://www.cac.gov.cn/2018-03/22/c_1122572643.htm

## 阅读导航与解释层次
第57、58条分别处理机关性质、常设关系和国家立法权归属；组织标识来自既有立法机关模型，
不能由机关相同推定第67条各项具体职权相同。第67条第一项同时含解释宪法和监督实施，第四项只列解释法律。
解释事项的类型化投影与既有有权解释组件相衔接；关于主体的定理不证明某一文件已经依法通过且生效。
第89条第18项的“其他职权”以全国人大或常委会实际另行授予为依据。模型先核对具名授权、授予人和受授人，
再交既有权限内核判断事项、期限及地域。授权记录缺失、重号或请求机关错误时，不凭兜底产生权力。
本文件证明三类区分：立法机关范围、同机关不同解释事项以及缺授权不得认定。
-/
namespace CnLaw.Semantics.Constitution

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 第57条：最高权力机关及其常设机关 -/


/-- 2018年修正文本第57条的两个组织定位，复用立法机关与组织标识的既有映射。
第57条“最高国家权力机关”以全国人大机关标识判定；常委会虽是其常设机关，但在此不与全国人大相等。 -/
@[legal_model] def highestOrganOfStatePower (actor : OrgId) : Prop := some actor = orgIdOfBody .npc

/-- 第57条所定常设关系，区分全国人大与其常委会；不从常设地位推导全部职权。 -/
@[legal_model] def isStandingOrganOf (standing principal : OrgId) : Prop :=
  some standing = orgIdOfBody .standingCommittee ∧ highestOrganOfStatePower principal

@[legal_source] def source2018Art57p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨57,0⟩,"1"⟩
  quotation := "中华人民共和国全国人民代表大会是最高国家权力机关。它的常设机关是全国人民代表大会常务委员会。"

@[legal_model] def statePowerStatusModelBinding : LegalModel ((OrgId → Prop) × (OrgId → OrgId → Prop)) :=
  ⟨{ source := source2018Art57p1, methods := [.literal]
     conclusion := "全国人大是最高国家权力机关，常委会是其常设机关。"
     scopeNote := "机关性质与常设关系，不由此推定每项法律的具体职权或行权。" },
   (highestOrganOfStatePower, isStandingOrganOf)⟩

/-! ## 第58条：国家立法权机关 -/


/-- 第58条列明国家立法权的两个行使机关；具体法律的制定、修改程序另行判断。 -/
@[legal_model] def exercisesStateLegislativePower (actor : OrgId) : Prop :=
  highestOrganOfStatePower actor ∨ some actor = orgIdOfBody .standingCommittee

@[legal_source] def source2018Art58p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨58,0⟩,"1"⟩
  quotation := "全国人民代表大会和全国人民代表大会常务委员会行使国家立法权。"

@[legal_model] def legislativePowerModelBinding : LegalModel (OrgId → Prop) :=
  ⟨{ source := source2018Art58p1, methods := [.literal]
     conclusion := "全国人大与常委会均行使国家立法权。"
     scopeNote := "机关归属；制定修改具体法律的范围及程序由相关法源另行判断。" }, exercisesStateLegislativePower⟩

/-- 双向刻画第58条模型中的国家立法权主体恰为人大或常委会。它不证明一类法律的制定权必然归于某个机关。 -/
theorem stateLegislativePower_iff (actor : OrgId) :
    exercisesStateLegislativePower actor ↔ actor = npcOrgId ∨ actor = npcscOrgId := by
  simp [exercisesStateLegislativePower, highestOrganOfStatePower, orgIdOfBody]

/-! ## 第67条第一、四项：共同机关，三项明列职能 -/


/-- 第67条第1项包含两项职能，第4项单列解释法律。 -/
@[legal_model, legal_action] inductive StandingCommitteeFunction where
  | interpretConstitution | superviseImplementation | interpretStatute
  deriving DecidableEq, Repr

/-- 第67条第一项含宪法解释和实施监督两项职能，第四项另列法律解释。 -/
@[legal_model] def StandingCommitteeFunction.item : StandingCommitteeFunction → Nat
  | .interpretConstitution | .superviseImplementation => 1
  | .interpretStatute => 4

/-- 本条所列职权的行使机关。具体解释文件的通过、公布和效力另行核验。 -/
@[legal_model] def holdsArt67Function (actor : OrgId) (_ : StandingCommitteeFunction) : Prop :=
  some actor = orgIdOfBody .standingCommittee

/-- 将法律解释接入既有有权解释事项类型；其他两个职能不据此转化为法律解释。 -/
@[legal_model] def StandingCommitteeFunction.interpretiveMatter :
    StandingCommitteeFunction → Option InterpretiveAuthority.InterpretiveMatter
  | .interpretStatute => some .statuteMeaning
  | _ => none

@[legal_source] def source2018Art67p1Item1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（一）解释宪法，监督宪法的实施；"

@[legal_source] def source2018Art67p1Item4 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（四）解释法律；"

@[legal_model] def standingFunctionsModelBinding : LegalModel
    ((OrgId → StandingCommitteeFunction → Prop) × (StandingCommitteeFunction → Option InterpretiveAuthority.InterpretiveMatter)) :=
  ⟨{ source := source2018Art67p1Item1, methods := [.literal,.systematic]
     conclusion := "常委会解释宪法、监督宪法实施以及解释法律；三项权力同属该机关，但解释对象与监督行为不同。"
     scopeNote := "第一项有两项职能，第四项法律解释单列；不自动认定具体解释文件有效。"
     supporting := [⟨source2018Art67p1Item4,.relatedProvision,"解释法律的独立依据。"⟩] },
   (holdsArt67Function, StandingCommitteeFunction.interpretiveMatter)⟩

@[legal_model] def standingItem1Binding : LegalModel (List StandingCommitteeFunction) :=
  ⟨{ source := source2018Art67p1Item1, methods := [.literal]
     conclusion := "第一项同时包括解释宪法和监督宪法实施，不能漏掉其一。"
     scopeNote := "本项所列二项职能，不包含第四项解释法律。" },
   ([.interpretConstitution,.superviseImplementation,.interpretStatute] : List StandingCommitteeFunction).filter
     (fun f => f.item == 1)⟩

@[legal_model] def standingItem4Binding : LegalModel (List StandingCommitteeFunction) :=
  ⟨{ source := source2018Art67p1Item4, methods := [.literal]
     conclusion := "第四项单列解释法律；不与解释宪法或监督宪法实施混同。"
     scopeNote := "仅核对该项明列职能。" },
   ([.interpretConstitution,.superviseImplementation,.interpretStatute] : List StandingCommitteeFunction).filter
     (fun f => f.item == 4)⟩

@[legal_model] def standingItem1Mapping : CnLaw.LegalModel.EnumerationMapping standingItem1Binding :=
  { entries := [("解释宪法",[.interpretConstitution]), ("监督宪法的实施",[.superviseImplementation])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def standingItem4Mapping : CnLaw.LegalModel.EnumerationMapping standingItem4Binding :=
  { entries := [("解释法律",[.interpretStatute])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 对每一个建模内的三项职能，机关判定等价于常委会标识；职权对象及行权条件由其他模型限定。 -/
theorem holdsArt67Function_iff (actor : OrgId) (f : StandingCommitteeFunction) :
    holdsArt67Function actor f ↔ actor = npcscOrgId := by simp [holdsArt67Function, orgIdOfBody]

/-- 第四项法律解释与第一项宪法解释和实施监督的类型投影不同；该等价只 涉及本文件三种职能。 -/
theorem statutoryInterpretation_iff (f : StandingCommitteeFunction) :
    f.interpretiveMatter = some .statuteMeaning ↔ f.item = 4 := by cases f <;> decide

/-- 把输入解释授权的机关和事项替换为常委会及制定法含义，内核主体能力判定成立；不证明原输入授权有效。 -/
theorem statutoryInterpretation_competent (a : InterpretiveAuthority.InterpretiveAuthorization) :
    StandingCommitteeFunction.interpretStatute.interpretiveMatter.map (fun m =>
      InterpretiveAuthority.competentOn { a with issuer := .npcStanding, matter := m }) =
      some .established := rfl

/-! ## 第89条第18项：国务院另外获授的职权 -/


/-- 第89条第18项：就一份具名授权决定核验国务院自身的行权请求。档案的来源真实性、
地域归属与个案条件由调用者查证。缺失、重号或当事机关不符时，该凭据不能证明此项职权。
`some` 内保留内核对该决定的完整结论，包括不在事项范围、逾期、冲突与待认定。 -/
@[legal_model] def assessArt89Grant (archive : List AuthorityGrant) (orgs : List OrgRecord)
    (grantId : String) (request : AuthorityRequest) : Option AuthorityDecision :=
  if request.actor ≠ stateCouncilOrgId then none else do
    let grant ← resolveGrantById archive grantId
    guard (grant.grantor == some npcOrgId || grant.grantor == some npcscOrgId)
    guard (grant.grantee == stateCouncilOrgId)
    return evaluateAuthority orgs grant request

/-- 第89条第18项的一条实证路径：将既有内核对特定条款、事项、日期与地域的临时调整或
暂停适用结果接入兜底项。其余结果不能证明此项授权；其他授权路径仍须另行提供证据。 -/
@[legal_model] def art89AdjustmentEvidence : CaseApplicability → FactStatus
  | .temporarilyAdjusted adj _ | .temporarilySuspended adj _ =>
    if (adj.grantor == npcOrgId || adj.grantor == npcscOrgId) && adj.grantee == stateCouncilOrgId
    then .established else .undetermined
  | _ => .undetermined

/-- 调用方提供经核定的其他职权授予证据。缺少认定保留为待定。 -/
@[legal_model] def art89OtherPower (assessment : Option FactStatus) : FactStatus :=
  let residual : ComparisonConditions.Residual (Option FactStatus) :=
    .explicit (fun e => e.getD .undetermined)
  residual.assess .negated assessment

@[legal_source] def source2018Art89p1Item18 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨89,0⟩,"1"⟩
  quotation := "（十八）全国人民代表大会和全国人民代表大会常务委员会授予的其他职权。"

@[legal_model] def councilOtherPowerModelBinding : LegalModel
    ((List AuthorityGrant → List OrgRecord → String → AuthorityRequest → Option AuthorityDecision) ×
      (CaseApplicability → FactStatus) × (Option FactStatus → FactStatus)) :=
  ⟨{ source := source2018Art89p1Item18, methods := [.literal]
     conclusion := "国务院其他职权须全国人大或常委会另行授予，不能由兜底自行取得。"
     scopeNote := "具名授权及范围、期限、地域等条件由原权力内核审查，不自动确认实际授权。"
     externalFacts := ["具体授权档案及外部事实依据。"] },
   (assessArt89Grant, art89AdjustmentEvidence, art89OtherPower)⟩

/-- 空授权档案不能解析具名决定；因此即便有请求及机关表也不产生权限结论。 -/
theorem art89Grant_missing (orgs : List OrgRecord) (id : String) (request : AuthorityRequest) :
    assessArt89Grant [] orgs id request = none := by
  unfold assessArt89Grant
  split <;> rfl

/-- 若实际请求主体并非国务院，本条路径失败，不能把国务院授权授予另一个机关。 -/
theorem art89Grant_wrongActor (archive : List AuthorityGrant) (orgs : List OrgRecord)
    (id : String) (request : AuthorityRequest) (h : request.actor ≠ stateCouncilOrgId) :
    assessArt89Grant archive orgs id request = none := by
  simp [assessArt89Grant, h]

/-- 兜底评价为成立当且仅当外部认定明确成立；此定理没有建立取得该项认定的事实。 -/
theorem art89OtherPower_established_iff (e : Option FactStatus) :
    art89OtherPower e = .established ↔ e = some .established := by
  cases e with
  | none => decide
  | some s => cases s <;> decide

/-! ## 共享动作概念的本条解释适配
只提供该法律语境下的动作词义成分，不改变主体、对象、程序及外部事实条件。 -/

@[legal_model] def standingActionConcepts : CnLaw.LegalModel (StandingCommitteeFunction → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk standingFunctionsModelBinding.reading
    (fun
      | .interpretConstitution => [.interpret]
      | .superviseImplementation => [.supervise,.implement]
      | .interpretStatute => [.interpret])


end CnLaw.Semantics.Constitution
