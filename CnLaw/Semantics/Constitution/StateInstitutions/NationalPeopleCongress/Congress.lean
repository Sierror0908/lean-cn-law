import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Shared.NumericBounds
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers

/-!
# 形式化范围：中华人民共和国宪法第59—61条及第62条第七项（2018年文本）
- 第59条第一、二款：代表选出单位、少数民族适当名额及选举主持机关；配套2020年选举法第18条最低名额。
- 第60条第一、二款：通常届期、选举期限、非常情况延期及结束后的选举期限。
- 第61条第一、二款：临时召集条件及主持机关；第62条第七项：选举国家监察委员会主任的机关。
法源：https://www.cac.gov.cn/2018-03/22/c_1122572643.htm

## 法定比例、历月期限与证据边界
第59条第一款的代表选出单位是明列组成；少数民族“适当名额”使用外部认定，不由配套选举法一席最低要求直接推出。
第60条通常选举截止为届满两个月以前；非常情况延任的投票以常委会全体组成人员为分母，须达到三分之二以上。
非常情况结束后的选举期限按一年计算，日期由既有公历组件验证，不能把历月或历年用固定天数替代。
第61条临时召集与第64条修宪提议虽同有五分之一，但行为、分母和适用情境各自独立；主席团须在该次会议产生。
模型的布尔参数表示已经核定的事件与事实，缺日期使用 Option，未知事实不以猜测补齐。
全称定理刻画延期门槛、临时召集代表提议条件；边界算例说明恰达比例和低于比例的区别，而非证明某次会议程序合法。
-/
namespace CnLaw.Semantics.Constitution.Congress

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.ComparisonConditions CnLaw.TimePeriod

/-! ## 共用类型（非独立法律判断） -/

/-- 第59条第一款列举的代表选出单位。代表具体名额、选举资格与程序另依法律确定。 -/
@[legal_model, legal_non_action] inductive ElectingUnit where
  | province | autonomousRegion | municipality | specialAdministrativeRegion | armedForces
  deriving DecidableEq, Repr

/-- 主持全国人大代表选举、召集会议、选举国家监察委员会主任的机关。 -/
@[legal_model, legal_action] inductive Function where
  | presideDeputyElection | conveneSession | electSessionPresidium | electSupervisionDirector
  deriving DecidableEq, Repr

/-! ## 第59条第一款：代表选出单位及少数民族适当名额 -/


/-- 仅保留第59条第一款五类选出代表的单位，其全国代表名额、实际选出及相关选举资格另行核对。 -/
@[legal_model] def electingUnits : List ElectingUnit :=
  [.province, .autonomousRegion, .municipality, .specialAdministrativeRegion, .armedForces]

/-- 第59条第一款第二句。调用方提供全部少数民族及对每一民族的外部认定；缺证时保留待定。
Group 由调用者表示需要考察的少数民族群体；全称要求每个群组获外部适当性认定。模型未确定具体名额，空群组输入也不证明现实代表性完备。 -/
@[legal_model] def minorityRepresentationSupported {Group : Type} (assessment : Group → FactStatus) : Prop :=
  ∀ group, assessment group = .established

@[legal_source] def source2018Art59p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨59,0⟩,"1"⟩
  quotation := "全国人民代表大会由省、自治区、直辖市、特别行政区和军队选出的代表组成。各少数民族都应当有适当名额的代表。"

def electingUnitsReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := source2018Art59p1
  methods := [.literal]
  conclusion := "列举的单位分别为省、自治区、直辖市、特别行政区和军队。"
  scopeNote := "仅确定代表选出单位种类，不决定详细名额、资格和选举程序。"

@[legal_model] def electingUnitsModelBinding :=
  CnLaw.LegalModel.mk electingUnitsReading (electingUnits)

@[legal_model] def electingUnitMapping : CnLaw.LegalModel.EnumerationMapping electingUnitsModelBinding :=
  { entries := [("省",[.province]), ("自治区",[.autonomousRegion]), ("直辖市",[.municipality]), ("特别行政区",[.specialAdministrativeRegion]), ("军队",[.armedForces])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }



@[legal_source] def minorityRepresentationSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨59,0⟩,"1"⟩
  quotation := "各少数民族都应当有适当名额的代表。"

@[legal_source] def electoralMinimumSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_02_002","2020-10-17",⟨18,0⟩,"1"⟩
  quotation := "人口特少的民族，至少应有代表一人。"

/-- 文义与体系解释：法定最低线不等同于开放的适当性判断。 -/
def minorityRepresentationReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := minorityRepresentationSource
  methods := [.literal,.systematic]
  conclusion := "适当名额是开放要求；配套法的有条件最低线不能单独推出总体适当。"
  scopeNote := "全国人大代表；配套法仅在相应版本适用且人口特少资格成立时提供最低线。"
  supporting := [⟨electoralMinimumSource, .companionNorm,
    "2020年选举法第18条的人口特少民族最低名额；不是适当名额的充分解释。"⟩]
  assumptions := ["模型仅消费逐群组的适当性认定，不以最低一席代替该认定。"]
  externalFacts := ["群组及其人口资格、实际席位、适当性认定和配套法的适用日期。"]

/-- 用单一抽象群组检查本条认定接口，不预设现实群组名册或适当名额。 -/
@[legal_model] def minorityRepresentationBinding : CnLaw.LegalModel (FactStatus → Prop) :=
  ⟨minorityRepresentationReading, fun assessment => minorityRepresentationSupported (fun _ : _root_.Unit => assessment)⟩

/-! ### 模型回归 -/

-- 军队属于第59条明列的代表选出单位，但此例不确定其名额。
example : electingUnits.contains .armedForces = true := by decide
-- 单一群组认定未知不能满足全部群组适当名额要求，不从未知推导适当。
example : ¬ minorityRepresentationSupported (fun _ : _root_.Unit => .undetermined) := by
  intro h
  cases h ()

/-! ## 第59条第二款、第61条第一二款、第62条第七项：共同机关职权模型 -/


/-- 将各条明示动作映射至承担机关：代表选举主持与会议召集归常委会，主席团和国家监察委员会主任选举归全国人大。 -/
@[legal_model] def Function.holder : Function → OrgId
  | .presideDeputyElection | .conveneSession => npcscOrgId
  | .electSessionPresidium | .electSupervisionDirector => npcOrgId

@[legal_source] def source2018Art59p2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨59,0⟩,"2"⟩
  quotation := "全国人民代表大会代表的选举由全国人民代表大会常务委员会主持。"

@[legal_source] def source2018Art61p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨61,0⟩,"1"⟩
  quotation := "全国人民代表大会会议每年举行一次，由全国人民代表大会常务委员会召集。如果全国人民代表大会常务委员会认为必要，或者有五分之一以上的全国人民代表大会代表提议，可以临时召集全国人民代表大会会议。"

@[legal_source] def source2018Art61p2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨61,0⟩,"2"⟩
  quotation := "全国人民代表大会举行会议的时候，选举主席团主持会议。"

@[legal_source] def source2018Art62p1Item7 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（七）选举国家监察委员会主任；"

def institutionFunctionsReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := source2018Art59p2
  methods := [.literal]
  conclusion := "常委会主持代表选举、召集全国人大会议；全国人大选举主席团和国家监察委员会主任。"
  scopeNote := "分别限于各条明列的行为和机关，不推定相同机关拥有其他职权。"
  supporting := [⟨source2018Art61p1,.relatedProvision,"会议召集主体。"⟩, ⟨source2018Art61p2,.relatedProvision,"主席团选举。"⟩, ⟨source2018Art62p1Item7,.relatedProvision,"国家监察委员会主任选举。"⟩]

@[legal_model] def institutionFunctionsModelBinding :=
  CnLaw.LegalModel.mk institutionFunctionsReading (Function.holder)

@[legal_model] def institutionFunctions : CnLaw.LegalModel (List Function) :=
  CnLaw.LegalModel.mk institutionFunctionsReading [.presideDeputyElection,.conveneSession,.electSessionPresidium,.electSupervisionDirector]

@[legal_model] def institutionFunctionMapping : CnLaw.LegalModel.EnumerationMapping institutionFunctions :=
  { entries := [("代表的选举由全国人民代表大会常务委员会主持",[.presideDeputyElection]), ("全国人民代表大会常务委员会召集",[.conveneSession]), ("选举主席团主持会议",[.electSessionPresidium]), ("选举国家监察委员会主任",[.electSupervisionDirector])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }



/-! ### 模型回归 -/

-- 常委会主持全国人大代表选举这一机关关系。
example : Function.presideDeputyElection.holder = npcscOrgId := rfl
-- 国家监察委员会主任由全国人大选举，和选举主持权区分。
example : Function.electSupervisionDirector.holder = npcOrgId := rfl

/-! ## 第60条第一款：通常届期 -/


/-- 第60条第一款的通常届期，以年计。第二款的非常情况延任见下文。 -/
@[legal_model] def ordinaryTermYears : Nat := 5

@[legal_source] def source2018Art60p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨60,0⟩,"1"⟩
  quotation := "全国人民代表大会每届任期五年。"

def congressTermReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := source2018Art60p1
  methods := [.literal]
  conclusion := "全国人大通常每届任期五年。"
  scopeNote := "届期长度，不断言实际起止日或排除法定延长。"

@[legal_model] def congressTermModelBinding :=
  CnLaw.LegalModel.mk congressTermReading (ordinaryTermYears)

/-! ### 模型回归 -/

-- 通常届期的量为五年；不排除已核定的法定延任。
example : ordinaryTermYears = 5 := rfl

/-! ## 第60条第二款：通常选举期限、非常情况延任及结束后选举 -/


/-- 第60条第二款通常选举。届满日和选举完成日由调用方提供。模型从届满日倒推两个日历月，遇月末截取，含截止日。
expiry 为本届届满日期，completed 为下届选举完成日；从届满倒推两个公历月，月末截取是显式计算约定。非法日期返回 none。 -/
@[legal_model] def ordinaryElectionTimely (expiry completed : Ymd) : Option Bool := do
  let cutoff ← expiry.subMonthsClamped? 2
  guard completed.valid
  return completed.le cutoff

/-- 赞成票以全体常委会组成人员为分母，包括未出席者。 -/
@[legal_model] def extensionVoteBound (members : Nat) : Bound :=
  ⟨.ge, 2 * members, .count, ⟨"常委会全体组成人员", "赞成票乘三与全体人数乘二比较"⟩⟩

/-- 推迟选举并延长本届任期的事实条件是非常情况确实导致选举无法进行。
exceptionPreventsElection 表示非常情况已导致不能选举；yes 和 members 分别为赞成票及全体组成人员，先检查正分母及合法票数，再按三比二整数交叉相乘计算。 -/
@[legal_model] def mayExtendTerm (actor : OrgId) (exceptionPreventsElection : Bool) (yes members : Nat) : Bool :=
  actor == npcscOrgId && exceptionPreventsElection && members > 0 && yes ≤ members &&
    (extensionVoteBound members).holds (3 * yes)

/-- 日期计算约定：不计非常情况结束当天，一年期限末日计入，遇月末按日历截取。节假日顺延与非常情况何时结束另行判断。
ended 是非常情况结束日，elected 是选举完成日；排除结束当日，包含一年届满日，采用公历同日截取规则。无有效日期返回 none。 -/
@[legal_model] def electionAfterEmergency (ended elected : Ymd) : Option Bool := do
  let deadline ← ended.addYearsClamped? 1
  guard elected.valid
  return ended.lt elected && elected.le deadline

@[legal_source] def ordinaryElectionSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨60,0⟩,"2"⟩
  quotation := "全国人民代表大会任期届满的两个月以前，全国人民代表大会常务委员会必须完成下届全国人民代表大会代表的选举。"

def ordinaryElectionReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := ordinaryElectionSource
  methods := [.literal]
  conclusion := "下届代表选举须在本届届满两个月以前完成；期限含截止日，按日历月而非固定天数。"
  scopeNote := "通常情形，非第二款非常情况的延任路径。"
  assumptions := ["由届满日倒推两个月，月末截取；其他日历调整未作判断。"]
  externalFacts := ["实际届满日和选举完成日。"]

@[legal_model] def ordinaryElectionBinding : CnLaw.LegalModel (Ymd → Ymd → Option Bool) :=
  ⟨ordinaryElectionReading, ordinaryElectionTimely⟩

@[legal_source] def source2018Art60p2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨60,0⟩,"2"⟩
  quotation := "全国人民代表大会任期届满的两个月以前，全国人民代表大会常务委员会必须完成下届全国人民代表大会代表的选举。如果遇到不能进行选举的非常情况，由全国人民代表大会常务委员会以全体组成人员的三分之二以上的多数通过，可以推迟选举，延长本届全国人民代表大会的任期。在非常情况结束后一年内，必须完成下届全国人民代表大会代表的选举。"

def extensionVoteReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := source2018Art60p2
  methods := [.literal]
  conclusion := "非常情况导致选举不能进行、常委会全体成员三分之二以上通过时，才可推迟选举并延长届期。"
  scopeNote := "分母为全体组成人员，门槛包含恰好三分之二；不混入会议出席门槛。"
  externalFacts := ["非常情况确实阻止选举；全体成员数及实际赞成票。"]
  assumptions := ["人数为正且赞成数不超过全体；以交叉相乘精确比较。"]

@[legal_model] def extensionVoteModelBinding :=
  CnLaw.LegalModel.mk extensionVoteReading ((extensionVoteBound, mayExtendTerm))

def electionAfterEmergencyReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := source2018Art60p2
  methods := [.literal]
  conclusion := "在非常情况结束后一年内必须完成下届代表选举。"
  scopeNote := "非常情况结束后至一年期限，非通常两个月截止日。"
  assumptions := ["不计结束当天，一年期限末日计入，月末截取；未判断节假日顺延。"]
  externalFacts := ["非常情况实际结束日及选举完成日。"]

@[legal_model] def electionAfterEmergencyModelBinding :=
  CnLaw.LegalModel.mk electionAfterEmergencyReading (electionAfterEmergency)

/-- 对任意机关、事实布尔值及票数展开延任判断，证明它与机关正确、确实不能选举、计数有效及三比二不等式等价。 -/
theorem mayExtendTerm_iff (actor : OrgId) (blocked : Bool) (yes members : Nat) :
    mayExtendTerm actor blocked yes members = true ↔
      actor = npcscOrgId ∧ blocked = true ∧ 0 < members ∧ yes ≤ members ∧ 2 * members ≤ 3 * yes := by
  simp [mayExtendTerm, extensionVoteBound, Bound.holds, and_assoc]
  intros; exact decide_eq_true_iff

/-! ### 模型回归 -/

-- 全体三名组成人员赞成二名且非常情况阻止选举，达到延任门槛。
example : mayExtendTerm npcscOrgId true 2 3 = true := by decide
-- 即使全体赞成，如果非常情况导致无法选举的前提不成立，也不能援用延任。
example : mayExtendTerm npcscOrgId false 3 3 = false := by decide

/-! ## 第61条第一款：临时会议（法源见上文共同机关职权） -/


/-- 第61条第一、二款的两条临时召集路径。输入人数为已核定的全体代表数及提议人数。
本谓词只确认召集条件，不断言会议已经召开。 -/
@[legal_model] def extraordinaryGround (committeeDeemsNecessary : Bool) (proposers total : Nat) : Prop :=
  committeeDeemsNecessary = true ∨ (0 < total ∧ proposers ≤ total ∧ total ≤ 5 * proposers)

def extraordinarySessionReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := source2018Art61p1
  methods := [.literal]
  conclusion := "常委会认为必要或五分之一以上代表提议，任一路径均可触发临时召集。"
  scopeNote := "仅临时会议的召集依据。"
  assumptions := ["代表数为正数，提议人数不超过全体人数；用整数乘法表达五分之一以上。"]
  externalFacts := ["常委会必要性认定、实际代表人数及提议人数。"]

@[legal_model] def extraordinarySessionModelBinding :=
  CnLaw.LegalModel.mk extraordinarySessionReading (extraordinaryGround)

/-- 仅对常委会未提出时的代表比例路径化简，说明代表提议条件与相应整数不等式一致；不是临时会议已经召集的证明。 -/
theorem proposalGround_iff (proposers total : Nat) :
    extraordinaryGround false proposers total ↔
      0 < total ∧ proposers ≤ total ∧ total ≤ 5 * proposers := by
  simp [extraordinaryGround]

/-! ### 模型回归 -/

-- 十名全体代表中二人提议，恰好满足五分之一。
example : extraordinaryGround false 2 10 := by rw [proposalGround_iff]; decide
-- 十名中一人低于五分之一且没有常委会必要性路径。
example : ¬ extraordinaryGround false 1 10 := by rw [proposalGround_iff]; decide

/-! ## 第61条第二款：主席团主持本次会议（法源见上文共同机关职权） -/


/-- 第61条第二款。主席团须由正在举行会议的全国人大选出，主持本次会议。
须由全国人大在举行本次会议时选出的主席团主持；三个输入条件均描述具体会议，而非一般主席团身份。 -/
@[legal_model] def presidiumMayChair (elector : OrgId) (inSession electedForSession : Bool) : Bool :=
  elector == Function.electSessionPresidium.holder && inSession && electedForSession

def presidiumReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := source2018Art61p2
  methods := [.literal]
  conclusion := "举行会议时，由全国人大选举主席团主持该次会议。"
  scopeNote := "该次全国人大会议，不能外推到其他会议。"
  externalFacts := ["正在举行会议及主席团为本次会议而选出。"]

@[legal_model] def presidiumModelBinding :=
  CnLaw.LegalModel.mk presidiumReading (presidiumMayChair)

/-! ### 模型回归 -/

-- 全国人大正在举行会议且主席团就本次会由其选出，满足主持条件。
example : presidiumMayChair npcOrgId true true = true := by decide
-- 没有本次开会事实，即使选举条件输入为真也不能认定该次主持符合条文。
example : presidiumMayChair npcOrgId false true = false := by decide

/-! ## 共享动作概念的本条解释适配
只提供该法律语境下的动作词义成分，不改变主体、对象、程序及外部事实条件。 -/

@[legal_model] def congressFunctionConcepts : CnLaw.LegalModel (Function → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk institutionFunctionsReading
    (fun
      | .presideDeputyElection => [.preside,.elect]
      | .conveneSession => [.convene]
      | .electSessionPresidium => [.elect]
      | .electSupervisionDirector => [.elect])


end CnLaw.Semantics.Constitution.Congress
