import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.Editions
import CnLaw.Semantics.Constitutional.Organization.Authority

/-!
# 监察委员会的宪法设立、条文沿革及主任任期（第124条）

法源范围：1982年宪法的2004及2018修正版本、2018年宪法修正案第52条。
旧版、修正案及现行版本的出处分别登记；不把修正案日期与另行制定法律的日期混同。

1. 2004年第124条第1款是人民法院设立条文；2018年该内容移至第129条第1款，
   同时新增第124条第1款规定国家及地方监察委员会的设立。
   courtRenumbering 验证旧法院条款的后继地址及新增监察条款没有旧前驱；
   amendmentDateBoundary 验证2018年3月10日与11日的版本选择边界。
2. 2018年第124条主任任期：各级主任每届任期与本级人大相同；
   连续不超过两届的明文限制仅针对国家监察委员会主任。
   nationalTerm_iff、localTerm_iff 分别证明两种层级的判断条件。

建模边界：条文沿革只表示已核实的两个变动，不声称完整编码第52条的全部修正动作。
设立机关不能自行推出具体监察权限；权限事项、地域、行权程序及适用法律需另有法源。
历史正文已用于版本见证，但未取得经审核的历史结构化 Norm，不将文本见证写成完整对照。

## 版本选择和证明的精确范围
2018年修正案第52条的增加章节动作与旧法院条款被移至第129条须分别记录；
同一条号在新版含义已经变化，不能仅凭数字相同建立继受关系。与旧法院条款区分的新增第124条首款不具有该旧前驱。
版本定理在3月10日与11日边界核对旧新版本，非关于每个历史版本的选择完备性定理。
第124条主任届期模型以实际已核定的层级和届数为输入，国家监察委员会主任还受连续两届限制；
地方主任未在本款获得同样明文限制，不表示其他法律均无此类规定。具体监察权限须另查普通法律。
-/
namespace CnLaw.Semantics.Constitution.SupervisionCommissions

open CnLaw CnLaw.DatedReference CnLaw.Semantics.OrganizationAuthority

/-! ## 第124条第1款：监察机关设立与旧法院条款移位 -/

/-- 第52条的两项可追踪变动：原法院条文移位（保留其后继），以及监察机关设立条文新增。
事件仅记录旧法院条款移至129和新监察条款首款增设这两个已核实变化，非整个修正案的完整动作列表。 -/
@[legal_model] def amendment : CnLaw.Edition.Event :=
  { id := "constitution-2018-amendment-52", kind := .amendment, decided := 20180311, effective := 20180311
    source := "https://www.cac.gov.cn/2018-03/11/c_1122521245.htm"
    oldEditions := [edition2004.corpusId], newEditions := [edition2018.corpusId]
    changes := [⟨[edition2004.position ⟨124,0⟩ [1]], [edition2018.position ⟨129,0⟩ [1]]⟩,
                ⟨[], [edition2018.position ⟨124,0⟩ [1]]⟩] }


@[legal_source] def source2018Art124p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨124,0⟩,"1"⟩
  quotation := "中华人民共和国设立国家监察委员会和地方各级监察委员会。"

@[legal_source] def source2018Art129p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨129,0⟩,"1"⟩
  quotation := "中华人民共和国设立最高人民法院、地方各级人民法院和军事法院等专门人民法院。"

@[legal_source] def source2004Art124p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2004-03-14",⟨124,0⟩,"1"⟩
  quotation := "中华人民共和国设立最高人民法院、地方各级人民法院和军事法院等专门人民法院。"

@[legal_source] def source2018Amendment52 : CnLaw.LawSource.SourceText where
  provision := ⟨.pending "constitution-amendment-2018" "中华人民共和国宪法修正案","2018-03-11",⟨52,0⟩,"1"⟩
  quotation := "宪法第三章“国家机构”中增加一节，作为第七节“监察委员会”；增加五条，分别作为第一百二十三条至第一百二十七条。内容如下："

@[legal_model] def supervisionEnactmentModelBinding :=
  CnLaw.LegalModel.mk
    { source := source2018Art124p1, methods := [.literal]
      conclusion := "2018修正案增加监察委员会条文，原第124条法院条文移至第129条。"
      scopeNote := "只表示已核实修正动作和版本，不由机构设立推定具体权限。"
      supporting := [⟨source2004Art124p1,.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨source2018Art129p1,.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨source2018Amendment52,.relatedProvision,"同一判断所涉独立条文。"⟩] }
    ((amendment))

/-- 本专题只选择经核对的2004、2018版，不扩展到未纳入本模型的其他历史正文。 -/
@[legal_model] def supervisionVersionAt (day : Day) : CnLaw.Edition.Lookup :=
  CnLaw.Edition.lookup [edition2004, edition2018] "cn_01_001" day

@[legal_model] def supervisionVersionBinding :=
  CnLaw.LegalModel.mk
    { source := source2018Amendment52, methods := [.historical,.literal]
      conclusion := "据已核对的修正案通过施行日，在2004版与2018版之间选择适用版别。"
      scopeNote := "依既有版别元数据，只对本专题选入的两个版本及修正时间边界作判断。"
      supporting := [⟨source2004Art124p1,.relatedProvision,"修正前法院条文。"⟩,
        ⟨source2018Art124p1,.relatedProvision,"修正后新增监察条文。"⟩] }
    supervisionVersionAt

/-- 修正案通过施行的日期边界：前一日选旧版，当日选新版。 -/
theorem amendmentDateBoundary : supervisionVersionAt 20180310 = .unique edition2004 ∧
    supervisionVersionAt 20180311 = .unique edition2018 := by decide

/-- 新增监察条款并非旧法院条款的后继；两版相同条号不能自动认定为同一条款。 -/
theorem courtRenumbering : amendment.successors (edition2004.position ⟨124,0⟩ [1]) = [edition2018.position ⟨129,0⟩ [1]] ∧
    amendment.predecessors (edition2018.position ⟨124,0⟩ [1]) = [] := by decide

/-- 明确新增与未记录并非同一状态：新增有记录的空前驱，其他未知条文没有沿革记录。 -/
example : amendment.origins? (edition2018.position ⟨124,0⟩ [1]) = some [] ∧
    amendment.origins? (edition2018.position ⟨125,0⟩ [1]) = none := by decide

/-- 错版或错摘要的同号条款不是这条法院后继记录的有效输入。 -/
example : amendment.successors? (edition2018.position ⟨124,0⟩ [1]) = none ∧
    amendment.successors? { (edition2004.position ⟨124,0⟩ [1]) with sha256 := "wrong" } = none := by decide

/-! ## 第124条第6款：主任届期及连任限制 -/

/-- 第124条：国家和地方各级主任的每届任期与本级人大届期相同；仅国家监察委员会
主任在本条有连续两届的上限。参数为已经核定的连续届数，不判断个案选举或任命效力。 -/
@[legal_model, legal_non_action] inductive Level where
  | national | local
  deriving DecidableEq, Repr

/-- 第124条主任任期与本级人大相同，国家监察委员会主任连续任职另受两届限制。
level 确定国家或地方层级，directorTerm、congressTerm 采用同一届期长度口径，consecutiveTerms 表示已核定的连续届数。只有国家层级附两届限制。 -/
@[legal_model] def directorTermWithinArt124 (level : Level) (directorTerm congressTerm consecutiveTerms : Nat) : Prop :=
  directorTerm = congressTerm ∧ (level = .national → consecutiveTerms ≤ 2)

@[legal_source] def source2018Art124p6 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨124,0⟩,"6"⟩
  quotation := "监察委员会主任每届任期同本级人民代表大会每届任期相同。国家监察委员会主任连续任职不得超过两届。"

@[legal_model] def supervisionDirectorTermModelBinding :=
  CnLaw.LegalModel.mk
    { source := source2018Art124p6, methods := [.literal]
      conclusion := "监察委员会主任每届任期同本级人大，国家监察委员会主任连续任职不得超过两届。"
      scopeNote := "两届限制仅国家监察委员会主任；个案职位及届数另查。" }
    ((directorTermWithinArt124))

/-- 设立条文明列国家和地方监察委员会；层级映射不自行推出主任任职事实。 -/
@[legal_model] def supervisionLevels : CnLaw.LegalModel (List Level) :=
  ⟨{ source := source2018Art124p1, methods := [.literal]
     conclusion := "宪法明列国家及地方各级监察委员会两类层级。"
     scopeNote := "地方层级内具体机关及主任身份仍需核定。" }, [.national,.local]⟩
@[legal_model] def supervisionLevelMapping : CnLaw.LegalModel.EnumerationMapping supervisionLevels :=
  { entries := [("国家监察委员会",[.national]), ("地方各级监察委员会",[.local])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 国家监察委员会主任：每届任期相等与连续届数上限为合取条件。 -/
theorem nationalTerm_iff (d c n : Nat) :
    directorTermWithinArt124 .national d c n ↔ d = c ∧ n ≤ 2 := by
  simp [directorTermWithinArt124]

/-- 地方监察委员会主任：本款不明定连续届数上限；并不排除其他适用法律。 -/
theorem localTerm_iff (d c n : Nat) :
    directorTermWithinArt124 .local d c n ↔ d = c := by
  simp [directorTermWithinArt124]

end CnLaw.Semantics.Constitution.SupervisionCommissions
