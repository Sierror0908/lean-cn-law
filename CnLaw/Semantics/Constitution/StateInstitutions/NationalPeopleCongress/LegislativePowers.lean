import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Congress

/-!
# 全国人民代表大会立法职权、修宪提议与表决（宪法第62条第1—3项、第64条）

法源：2018年3月11日修正文本，见 https://www.cac.gov.cn/2018-03/22/c_1122572643.htm。

1. 第62条第1—3项：明确全国人大修改宪法、监督宪法实施、制定与修改基本法律的职权。
   这里的职权归属不是排他性判断；常委会的有关职权另见第67条。
2. 第64条第1款：修宪提议是常委会提出或者五分之一以上代表提议的析取条件；
   通过则另须全体代表三分之二以上赞成。两者不能相互替代。
3. 第64条第2款：法律和其他议案须全体代表过半数通过，恰好一半不满足。

计数口径：total 为全体代表数而非实到代表数，yes 为赞成票；
通过整数乘法表示法定比例，避免整数除法截断。模型拒绝零分母及超过总人数的票数。
不判断会议出席门槛、具体基本法律性质、代表资格、票数真实性、程序其他要求或议案生效。
原文与解释绑定是可追溯的建模依据，不代表已取得法定有权解释。

## 计算及可核验的结论
第64条第一款的提议是机关提出与代表比例条件的析取，通过则是另一法律条件；分母均按该条所定全体代表而非出席者。
第二款的过半数为严格不等式，不能改作半数以上。计数口径只有在总数非零且赞成票合法范围时才成立。
当前第一款修宪通过门槛在真实 Norm 的完整引句中保留，但并未成为该记录的结构化通过字段，因此独立对照明确区分引句见证和结构字段。
普通议案的半数边界实际模型变异已由核验发现；不由这些计算得出会议已达到出席要求或议案已经生效。
-/
namespace CnLaw.Semantics.Constitution.LegislativePowers

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 第62条第1—3项：立法及监督职权 -/

/-- 第62条第1—3项明列的行为类别。立法与监督分别建模，不把监督等同制定法律。 -/
@[legal_model, legal_action] inductive Function where
  | amendConstitution | superviseImplementation | enactBasicLaw | amendBasicLaw
  deriving DecidableEq, Repr

/-- 此处识别本条明列的职权主体。第67条另行规定常委会的监督权；议案是否属于基本法律须另行认定。 -/
@[legal_model] def holder (_ : Function) := orgIdOfBody .npc


@[legal_source] def source2018Art62p1Item1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（一）修改宪法；"

@[legal_source] def source2018Art62p1Item2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（二）监督宪法的实施；"

@[legal_source] def source2018Art62p1Item3 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（三）制定和修改刑事、民事、国家机构的和其他的基本法律；"

@[legal_model] def legislativeFunctionsModelBinding :=
  CnLaw.LegalModel.mk
    { source := source2018Art62p1Item1, methods := [.literal]
      conclusion := "全国人大修改宪法、监督实施，并制定修改基本法律。"
      scopeNote := "基本法律性质和具体程序须另查。"
      supporting := [⟨source2018Art62p1Item2,.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨source2018Art62p1Item3,.relatedProvision,"同一判断所涉独立条文。"⟩] }
    ((holder))

@[legal_model] def legislativeFunctions : CnLaw.LegalModel (List Function) :=
  CnLaw.LegalModel.mk legislativeFunctionsModelBinding.reading [.amendConstitution,.superviseImplementation,.enactBasicLaw,.amendBasicLaw]

@[legal_model] def legislativeFunctionMapping : CnLaw.LegalModel.EnumerationMapping legislativeFunctions :=
  { entries := [("修改宪法",[.amendConstitution]), ("监督宪法的实施",[.superviseImplementation]), ("制定和修改",[.enactBasicLaw,.amendBasicLaw])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }



/-! ## 第64条：修宪提议与不同议案的表决（第一款法源复用） -/

/-! ### 修宪提议 -/

/-- 第64条的修宪提议与临时会议提议虽可复用比例计算，法律事件各异。首项输入指常委会实际提出修宪提议。
常委会提出修宪可满足提议条件，独立代表路径要求总人数正、提议人数合法且五倍提议人数不小于总数；不要求两个路径同时满足。 -/
@[legal_model] def amendmentProposal (committeeProposes : Bool) (deputies total : Nat) : Bool :=
  committeeProposes || (total > 0 && deputies ≤ total && 5 * deputies ≥ total)

@[legal_source] def source2018Art64p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨64,0⟩,"1"⟩
  quotation := "宪法的修改，由全国人民代表大会常务委员会或者五分之一以上的全国人民代表大会代表提议，并由全国人民代表大会以全体代表的三分之二以上的多数通过。"

@[legal_model] def amendmentProposalModelBinding :=
  CnLaw.LegalModel.mk
    { source := source2018Art64p1, methods := [.literal]
      conclusion := "常委会提出或五分之一以上代表提议修宪。"
      scopeNote := "分母为全体代表，提议与表决通过分开。" }
    ((amendmentProposal))

/-! ### 表决通过 -/

/-- 第64条两种表决事项的分类，其通过门槛不同。 -/
@[legal_model, legal_non_action] inductive Motion where
  | constitutionalAmendment | lawOrOtherBill
  deriving DecidableEq, Repr

/-- 只核对人大赞成票门槛。修宪允许恰好三分之二；普通议案须严格超过一半。
机关、票数计数及分母的真实性由调用方核定。
motion 决定严格或包含等号的门槛；actor 须为全国人大，yes 不超过正的 total。模型只核验赞成票规则，不含会议法定人数。 -/
@[legal_model] def adoptedByVote (motion : Motion) (actor : OrgId) (yes total : Nat) : Bool :=
  some actor == orgIdOfBody .npc && total > 0 && yes ≤ total &&
    match motion with
    | .constitutionalAmendment => 3 * yes ≥ 2 * total
    | .lawOrOtherBill => 2 * yes > total

@[legal_source] def source2018Art64p2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨64,0⟩,"2"⟩
  quotation := "法律和其他议案由全国人民代表大会以全体代表的过半数通过。"

@[legal_model] def adoptionVoteModelBinding :=
  CnLaw.LegalModel.mk
    { source := source2018Art64p1, methods := [.literal]
      conclusion := "修宪须全体代表三分之二以上，法律及其他议案须全体代表过半数。"
      scopeNote := "只核验赞成票法定门槛，不等于会议出席条件或程序合法。"
      supporting := [⟨source2018Art64p2,.relatedProvision,"同一判断所涉独立条文。"⟩] }
    ((adoptedByVote))

@[legal_model] def motionTypes : CnLaw.LegalModel (List Motion) :=
  CnLaw.LegalModel.mk adoptionVoteModelBinding.reading [.constitutionalAmendment,.lawOrOtherBill]

@[legal_model] def motionTypeMapping : CnLaw.LegalModel.EnumerationMapping motionTypes :=
  { entries := [("宪法的修改",[.constitutionalAmendment]), ("法律和其他议案",[.lawOrOtherBill])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }



/-! ## 共享动作概念的本条解释适配
只提供该法律语境下的动作词义成分，不改变主体、对象、程序及外部事实条件。 -/

@[legal_model] def legislativeFunctionConcepts : CnLaw.LegalModel (Function → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk legislativeFunctionsModelBinding.reading
    (fun
      | .amendConstitution => [.amend]
      | .superviseImplementation => [.supervise,.implement]
      | .enactBasicLaw => [.enact]
      | .amendBasicLaw => [.amend])


end CnLaw.Semantics.Constitution.LegislativePowers
