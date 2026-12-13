import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Congress

/-!
# 形式化范围：中华人民共和国宪法第65条第二至七款及第66条第一、二款（2018年文本）
- 第65条第二至五款：常委会职务类别（已有真实对照的类型模型）；第六、七款：少数民族适当名额、全国人大选举及罢免权限。
- 第66条：届期相同、履职延续、委员长和副委员长连续任职限制。
配套第60条非常情况延任规则；适当性、具体选举事实及连续任职届数另核。

## 组成、任期与个人任职期限
第65条四类组成职务来自明列原文，不根据类别列表推定实际人数；少数民族适当名额是外部认定的开放条件。
全国人大选举并有权罢免常委会组成人员，不向常委会自身转移该权限。
第66条每届任期与全国人大相同，上一届继续履职至下届选出新常委会；
委员长、副委员长的连续任职不得超过两届与普通委员不同。普通委员不适用本条明确两届上限，不意味其他法律无任何限制。
回归验证任期相等与不等、未知选举事实、两届临界、三届超限以及普通委员不属于本款限制。
-/
namespace CnLaw.Semantics.Constitution.StandingCommitteeTerm

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.LawSource (SourceText)

/-! ## 第65条第二至五款：常委会组成人员的职务类别 -/

@[legal_source] def committeeChairSource : SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨65,0⟩,"2"⟩
  quotation := "委员长，"

@[legal_source] def committeeViceChairSource : SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨65,0⟩,"3"⟩
  quotation := "副委员长若干人，"

@[legal_source] def committeeSecretarySource : SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨65,0⟩,"4"⟩
  quotation := "秘书长，"

@[legal_source] def committeeMemberSource : SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨65,0⟩,"5"⟩
  quotation := "委员若干人。"

def committeeOfficeReading : CnLaw.Interpretation.Reading SourceText where
  source := committeeChairSource
  methods := [.literal,.systematic]
  conclusion := "委员长、副委员长、秘书长、委员为常委会所列职务类别；若干人未指定数值。"
  scopeNote := "将明列职务表示为四个类型构造子，不据此推定任职人数或人员身份。"
  supporting := [⟨committeeViceChairSource,.relatedProvision,"副委员长若干人。"⟩,
    ⟨committeeSecretarySource,.relatedProvision,"秘书长。"⟩,
    ⟨committeeMemberSource,.relatedProvision,"委员若干人。"⟩]
  assumptions := ["模型用构造子表示职务类别，不将每个构造子当作一个人员。"]
  externalFacts := ["具体人员的实际职务、身份与人数。"]

/-- 第65条所列常委会组成职务类别，与具体机构人员数量和任职资格区分。 -/
@[legal_model, legal_non_action] inductive Office where
  | chair | viceChair | secretaryGeneral | member
  deriving DecidableEq, Repr

/-- 直接绑定四款职务名单并保留逐款来源，使四类职务完整性可以独立核对；不能把四个类别当作四名实际组成人员。 -/
@[legal_model] def committeeOfficeTypeModel : CnLaw.LegalModel (List Office) :=
  ⟨committeeOfficeReading, [.chair,.viceChair,.secretaryGeneral,.member]⟩

@[legal_model] def committeeOfficeTypeMapping : CnLaw.LegalModel.EnumerationMapping committeeOfficeTypeModel :=
  { entries := [("委员长，",[.chair]), ("副委员长若干人",[.viceChair]),
      ("秘书长",[.secretaryGeneral]), ("委员若干人",[.member])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-! ### 模型回归 -/
-- 四款明列职务类型的数量为四，不是人员实有总数。
example : committeeOfficeTypeModel.expected.length = 4 := rfl

/-! ## 第65条第六款：少数民族名额 -/

@[legal_source] def source2018Art65p6 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨65,0⟩,"6"⟩
  quotation := "全国人民代表大会常务委员会组成人员中，应当有适当名额的少数民族代表。"

def committeeMinorityReading : CnLaw.Interpretation.Reading SourceText where
  source := source2018Art65p6
  methods := [.literal]
  conclusion := "常委会组成人员中应有适当名额的少数民族代表，条文未指定数值。"
  scopeNote := "该常委会的代表名额，不直接沿用全国人大代表最低名额。"
  externalFacts := ["常委会实际组成及名额是否适当的核定。"]

/-- 第65条的少数民族代表名额须结合实际分配认定是否适当，条文未给出固定下限或公式。
只消费已核定的适当性认定，不凭人数或部门最低线自行确定适当。 -/
@[legal_model] def minorityAllocationCompliance (assessment : CnLaw.Organization.FactStatus) :=
  assessment

@[legal_model] def committeeMinorityModelBinding : CnLaw.LegalModel (FactStatus → FactStatus) :=
  ⟨committeeMinorityReading, minorityAllocationCompliance⟩

/-! ### 模型回归 -/
-- 少数民族适当性未认定，不自动确立满足法定适当名额。
example : minorityAllocationCompliance .undetermined = .undetermined := by decide

/-! ## 第65条第七款：选举及罢免常委会组成人员 -/

@[legal_source] def source2018Art65p7 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨65,0⟩,"7"⟩
  quotation := "全国人民代表大会选举并有权罢免全国人民代表大会常务委员会的组成人员。"

def committeeElectionReading : CnLaw.Interpretation.Reading SourceText where
  source := source2018Art65p7
  methods := [.literal]
  conclusion := "全国人大选举并有权罢免常委会组成人员。"
  scopeNote := "机关与人员关系，不确认个人资格、投票或个案罢免是否有效。"
  externalFacts := ["选举机关、目标及实际行为。"]

/-- 第65条规定全国人大选举常委会组成人员并有权罢免。此处核对机关关系，投票结果另查。
第65条第七款限定全国人大对其常委会成员的选举及罢免关系，不由常委会自身作相同决定。 -/
@[legal_model] def electsOrMayRemoveMembers (elector target : CnLaw.Organization.OrgId) : Bool :=
  elector == CnLaw.Semantics.OrganizationAuthority.npcOrgId &&
    target == CnLaw.Semantics.OrganizationAuthority.npcscOrgId

@[legal_model] def committeeElectionModelBinding : CnLaw.LegalModel (OrgId → OrgId → Bool) :=
  ⟨committeeElectionReading, electsOrMayRemoveMembers⟩

/-! ### 模型回归 -/
-- 全国人大与其常委会符合选举罢免的相对机关关系。
example : electsOrMayRemoveMembers npcOrgId npcscOrgId = true := by decide
-- 将选举罢免者替换为常委会自身不符合本款的机关关系。
example : electsOrMayRemoveMembers npcscOrgId npcscOrgId = false := by decide

/-! ## 第66条第一款：届期与履职延续 -/

@[legal_source] def source2018Art66p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨66,0⟩,"1"⟩
  quotation := "全国人民代表大会常务委员会每届任期同全国人民代表大会每届任期相同，它行使职权到下届全国人民代表大会选出新的常务委员会为止。"

def committeeTermReading : CnLaw.Interpretation.Reading SourceText where
  source := source2018Art66p1
  methods := [.literal,.systematic]
  conclusion := "常委会届期同本届全国人大相同，行权延续至下届人大选出新常委会为止。"
  scopeNote := "届期相等与继续履职为不同判断；不能把届期届满自动当作新常委会已选出。"
  supporting := [⟨Congress.source2018Art60p2,.relatedProvision,"非常情况可依法延长本届全国人大届期；实际是否延长须核定。"⟩]
  externalFacts := ["对应两机关实际届期、下届人大是否已经选出新常委会。"]

/-- 第66条第一款以相应全国人大的届期为输入；届期可能依第60条延长。
两届长度用同一已核定数值口径比较。相等并不意味着起止日期已得到证明。 -/
@[legal_model] def sameTerm (committeeTerm congressTerm : Nat) : Bool := committeeTerm == congressTerm

/-- 上一届常委会行使职权至下届全国人大选出新的常委会为止；证据须对应该次选举。
下一届全国人大尚未选出新常委会时，原常委会继续行权；选举事实未知则延续判断也未知。 -/
@[legal_model] def outgoingContinues (nextCongressElectedNewCommittee : CnLaw.Organization.FactStatus) :=
  nextCongressElectedNewCommittee.not

@[legal_model] def committeeTermModelBinding : CnLaw.LegalModel ((Nat → Nat → Bool) × (FactStatus → FactStatus)) :=
  ⟨committeeTermReading, (sameTerm, outgoingContinues)⟩

/-! ### 模型回归 -/
-- 两个同口径届期长度相等；未证明实际日期。
example : sameTerm 6 6 = true := rfl
-- 五年和六年的不同届期不符合相等条件。
example : sameTerm 5 6 = false := rfl
-- 新常委会是否选出未知，上一届履职延续判断保持未知。
example : outgoingContinues .undetermined = .undetermined := by decide

/-! ## 第66条第二款：委员长、副委员长不得连续任职超过两届 -/

@[legal_source] def source2018Art66p2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨66,0⟩,"2"⟩
  quotation := "委员长、副委员长连续任职不得超过两届。"

def committeeTermLimitReading : CnLaw.Interpretation.Reading SourceText where
  source := source2018Art66p2
  methods := [.literal]
  conclusion := "委员长、副委员长连续任职至多两届，含第二届；本款未明定其余常委会职务的届数上限。"
  scopeNote := "仅该款两类职务和连续任职届数，不推定其他法源无限制。"
  externalFacts := ["实际职务及已经核定的连续任职届数。"]

/-- 第66条第二款的连续任职限制适用于委员长、副委员长。
对委员长、副委员长比较连续任职届数是否不超过二；其它职务返回 none 表示本款无明示限制，而非另一种许可。 -/
@[legal_model] def withinConsecutiveLimit (office : Office) (terms : Nat) : Option Bool :=
  match office with
  | .chair | .viceChair => some (terms ≤ 2)
  | .secretaryGeneral | .member => none

@[legal_model] def committeeTermLimitModelBinding : CnLaw.LegalModel (Office → Nat → Option Bool) :=
  ⟨committeeTermLimitReading, withinConsecutiveLimit⟩

/-! ### 模型回归 -/
-- 委员长连续两届在该条明示上限内。
example : withinConsecutiveLimit .chair 2 = some true := by decide
-- 副委员长三届超过明示上限。
example : withinConsecutiveLimit .viceChair 3 = some false := by decide
-- 普通委员没有本款明示两届限制；none 不是无条件连任许可。
example : withinConsecutiveLimit .member 3 = none := by decide

end CnLaw.Semantics.Constitution.StandingCommitteeTerm
