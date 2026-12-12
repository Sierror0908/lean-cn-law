import Init

/-!
# CnLaw.Semantics.ShamContractHiddenAct — 《民法典》第146条通谋虚伪表示与隐藏行为效力语义建模与单一评价守恒证明

本模块基于仓库已收录的《民法典》总则编语料 `corpus/civil_code_general.md`（第143、146、153条）与合同编语料
`corpus/civil_code_contracts.md`（第502条），并参照合同编通则解释语料 `corpus/civil_code_contract_general_interp.md`
（第14条），对《中华人民共和国民法典》第146条通谋虚伪表示（阴阳合同）规则进行 Lean 4 正面核验。第146条第1款规定：
“行为人与相对人以虚假的意思表示实施的民事法律行为无效。”第2款规定：“以虚假的意思表示隐藏的民事法律行为的效力，依照有关法律规定处理。”据此，通谋虚伪交易呈现双分支结构：表面行为因系虚假意思表示而无效；被其隐藏的真实法律行为
（隐藏行为）的效力，不因表面行为无效而当然无效，亦不因表面行为无效而当然有效，而是依照关于该行为效力的法律规定
（第143条有效要件、第153条无效情形、第502条批准生效）判定——具备全部有效要件且无无效情形的，隐藏行为有效；
违反强制性规定且该规定导致无效的，隐藏行为无效；依法应当办理批准等手续而未办理的，隐藏行为不发生效力。

## 建模口径与未建模范围声明
- 版本与计量：本模块所依《中华人民共和国民法典》（2020年5月28日通过，2021年1月1日起施行）。金额统一以分（fen）
  为货币计量单位（1 元 = 100 分）；日期以“日序号”自然数表示（本模块仅以批准日作为时点标记，不计算期间）。
  期间口径与 `CivilTimeLimits.lean`（第200–204条）一致；本模块不涉及期间起算与末日顺延，如涉第201条次日起算、
  第203条法定休假日顺延，属外部核定。
- 语料位置说明：第143、146、153条载于 `corpus/civil_code_general.md`（第531、545–547、569–571行）；第502条载于
  `corpus/civil_code_contracts.md`（第179–183行）；合同编通则解释第14条载于
  `corpus/civil_code_contract_general_interp.md`（第81–83行）。专题菜单标注的 `corpus/civil_code_contracts.md`
  实未收录第146条，本模块按语料实际位置引用，引文逐字一致。
- 隐藏价款以 `Option Nat` 承载：`none` 表示隐藏价款尚未约定或尚未查明，此时本模块不就其价额关系作判定
  （`hiddenPriceDivergence` 返回 `none`），不静默归零；批准日以 `Option Nat` 承载：`none` 表示尚未办理批准。
- 通谋虚伪的认定（行为人与相对人是否具有共同虚伪意思）、隐藏行为与表面行为的同一性识别、隐藏行为真实内容
  的事实查明、规避目的的动机认定，均属事实认定与裁量范围，不在本模块建模；本模块以 `falseDeclaration`、
  `hiddenPrice`、`violatesMandatory`、`requiresApproval` 等布尔与选项参数承载既定事实。
- 与既有模块的分工边界：`Contracts/Termination.lean`（第563–566条合同解除规则）是合同有效成立后的终止事由，
  与本模块第146条法律行为无效（自始无效）不同制度，本模块不建模解除；`Company/Basic.lean`、`Company/Transactions.lean`
  中的 `art146_*` 标识系《公司法》第146条（减资决议表决门槛），与本模块《民法典》第146条不同法不同条，不构成
  重叠；本模块不建模意思表示生效时点（第137条，`contract-formation-timing` 专题），亦不建模附条件法律行为的
  条件拟制（第159条，`conditions-fabricated` 专题）——条件拟制是条件成就与否的拟制，与通谋虚伪的双行为效力结构
  不同；本模块不建模欺诈、胁迫、重大误解、显失公平等可撤销事由（第147–151条）。

## 编号发现列表
1. **表面行为无效规则**（第146条第1款）：行为人与相对人以虚假的意思表示实施的民事法律行为无效。构成要件为
   通谋虚伪（`falseDeclaration`）与虚假表示；法律效果为表面行为无效。证明 `surfaceActValid` 在
   `falseDeclaration = true` 时恒为 `false`（`art146_surface_void_iff_false_declaration`），并以表面合同
   1,000,000 元、隐藏合同 1,500,000 元的算例核验（`art146_surface_void_concrete`）。
2. **隐藏行为效力单独判定规则**（第146条第2款）：以虚假的意思表示隐藏的民事法律行为的效力，依照有关法律规定处理。
   隐藏行为不因表面行为无效而当然无效，其效力依第143条有效要件、第153条无效情形与第502条批准生效判定。证明
   `hiddenActValid` 的充要条件（`art146_hidden_act_valid_iff`），并以隐藏行为有效（`validHiddenExample`）、
   无效（`mandatoryVoidExample`、`publicOrderVoidExample`）、未生效（`approvalPendingExample`）三类算例核验
   （`art146_hidden_branches_concrete`）。
3. **隐藏行为有效要件**（第143条）：行为人具有相应的民事行为能力、意思表示真实、不违反法律行政法规强制性规定、
   不违背公序良俗，四要件全部齐备方有效。由 `art146_hidden_act_valid_iff` 与 `art146_capacity_required`、
   `art146_true_intent_required` 全称刻画。
4. **强制性规定无效与但书**（第153条第1款）：违反法律、行政法规的强制性规定的民事法律行为无效；但是，该强制性
   规定不导致该民事法律行为无效的除外。证明 `mandatoryClauseOk` 的充要刻画（`art146_mandatory_proviso_iff`）与
   违反且但书不适用、违反但但书适用、不违反三向算例（`art146_mandatory_proviso_concrete`）。
5. **公序良俗无效**（第153条第2款）：违背公序良俗的民事法律行为无效。证明违背公序良俗时隐藏行为恒无效
   （`art146_public_order_void`）。
6. **批准生效**（第502条）：依法成立的合同自成立时生效，法律另有规定或者当事人另有约定的除外；依照法律、行政
   法规的规定应当办理批准等手续的，依照其规定。证明未办理批准（`approvalDay = none`）时隐藏行为不发生效力
   （`art146_approval_none_not_effective`），已办理批准（`approvalDay = some d`）时批准要件满足
   （`art146_approval_some_effective`），并以未批准/已批准（第 100 日）双向悬崖核验（`art146_approval_cliff_concrete`）。
7. **隐藏价款价额关系**（第146条第2款的隐藏行为内容）：隐藏价款以 `Option Nat` 承载，`none` 分支显式返回 `none`，
   不静默归零（`art146_hidden_price_divergence_iff`、`art146_hidden_price_none_branch`）；以隐藏价款 1,500,000 元、
   800,000 元与未查明三向算例核验（`art146_hidden_price_divergence_concrete`）。
8. **双分支结构化判定**（第146条第1、2款）：以 `shamValidityBranch` 将通谋虚伪交易判定为隐藏行为有效或
   隐藏行为不生效两分支（表面行为恒无效），证明分支与 `hiddenActValid` 的充要关系（`art146_branch_iff`）并
   以四例核验（`art146_branch_concrete`）。
9. **单一评价守恒（不变量）**：同一通谋虚伪事实不会同时被表面行为与隐藏行为双重评价——表面行为恒无效，
   有效评价至多一次且仅归于隐藏行为。证明 `effectiveActCount t = (if hiddenActValid t then 1 else 0) ∧
   effectiveActCount t ≤ 1`（`art146_single_evaluation_invariant`），并以 `effectiveAct` 的充要刻画
   （`art146_effective_act_iff`）与表面无效而隐藏可有效可无效的独立性算例（`art146_hidden_independent_of_surface`）
   核验。
10. **规避强制性规定的隐藏**（合同编通则解释第14条）：当事人为规避法律、行政法规的强制性规定，以虚假意思表示隐藏
   真实意思表示的，应当依据民法典第一百五十三条第一款的规定认定被隐藏合同的效力。证明在违反强制性规定时隐藏行为
   效力取决于但书（`art146_evasion_mandatory_branch`）。
11. **规避批准手续的隐藏**（合同编通则解释第14条）：当事人为规避法律、行政法规关于合同应当办理批准等手续的规定，
   以虚假意思表示隐藏真实意思表示的，应当依据民法典第五百零二条第二款的规定认定被隐藏合同的效力。证明在应当办理
   批准手续时隐藏行为效力取决于是否已批准（`art146_evasion_approval_branch`）。
-/

namespace CnLaw.Semantics.ShamContractHiddenAct

/-- 第146条通谋虚伪交易输入：表面行为价款（分）、隐藏行为价款（分，`none` 表示尚未约定或查明）、是否通谋作出
虚假的意思表示、隐藏行为的行为能力与意思表示真实性、是否违反强制性规定及该规定是否导致无效、是否违背公序良俗、
是否应当办理批准等手续及批准之日（`none` 表示尚未办理）。 -/
structure ShamTransaction where
  surfacePrice : Nat
  hiddenPrice : Option Nat
  falseDeclaration : Bool
  capacity : Bool
  trueIntent : Bool
  violatesMandatory : Bool
  mandatoryDoesNotInvalidate : Bool
  violatesPublicOrder : Bool
  requiresApproval : Bool
  approvalDay : Option Nat
  deriving Repr, DecidableEq

/-- 第153条第1款强制性规定要件：不违反法律、行政法规的强制性规定，或者虽违反但该强制性规定不导致该民事法律行为
无效（但书）。 -/
def mandatoryClauseOk (t : ShamTransaction) : Bool :=
  !t.violatesMandatory || t.mandatoryDoesNotInvalidate

/-- 第502条批准生效要件：依法成立的合同自成立时生效；依照法律、行政法规的规定应当办理批准等手续的，未办理批准
等手续影响合同生效的，该合同不发生效力。 -/
def approvalClauseOk (t : ShamTransaction) : Bool :=
  !t.requiresApproval || t.approvalDay.isSome

/-- 《民法典》第146条第1款：
“行为人与相对人以虚假的意思表示实施的民事法律行为无效。”
表面行为在效力上是否存续：行为人与相对人通谋作出虚假的意思表示（`falseDeclaration = true`）的，依本款无效；
非虚假意思表示的，本条不适用，不因本条无效。 -/
def surfaceActValid (t : ShamTransaction) : Bool :=
  !t.falseDeclaration

/-- 《民法典》第146条第2款：
“以虚假的意思表示隐藏的民事法律行为的效力，依照有关法律规定处理。”
隐藏行为的效力依第143条有效要件、第153条无效情形与第502条批准生效判定：行为人具有相应的民事行为能力、意思
表示真实、不违反法律行政法规强制性规定、不违背公序良俗，且不属于应当办理批准等手续而未办理的，隐藏行为有效。 -/
def hiddenActValid (t : ShamTransaction) : Bool :=
  t.capacity && t.trueIntent && mandatoryClauseOk t && !t.violatesPublicOrder && approvalClauseOk t

/-- 隐藏价款与表面价款的价额关系：隐藏价款高于表面价款的为 `some true`，低于或等于的为 `some false`，隐藏价款
尚未约定或查明的为 `none`（不静默归零）。 -/
def hiddenPriceDivergence (t : ShamTransaction) : Option Bool :=
  t.hiddenPrice.map (fun p => p > t.surfacePrice)

/-- 第146条第1、2款双分支结构化判定：表面行为恒无效；隐藏行为有效归 `hiddenEffective`，隐藏行为不生效归
`hiddenNotEffective`。 -/
inductive ShamValidityBranch where
  | hiddenEffective
  | hiddenNotEffective
  deriving Repr, DecidableEq

/-- 双分支判定函数：以隐藏行为是否有效决定分支。 -/
def shamValidityBranch (t : ShamTransaction) : ShamValidityBranch :=
  if hiddenActValid t then ShamValidityBranch.hiddenEffective else ShamValidityBranch.hiddenNotEffective

/-- 被评价的法律行为：表面行为无效时，隐藏行为有效的归 `some hidden`，否则归 `none`。 -/
inductive LegalAct where
  | surface
  | hidden
  deriving Repr, DecidableEq

/-- 被评价的法律行为中唯一有效者：隐藏行为有效时归于隐藏行为，否则无。 -/
def effectiveAct (t : ShamTransaction) : Option LegalAct :=
  if hiddenActValid t then some LegalAct.hidden else none

/-- 有效评价计数：表面行为与隐藏行为中有效者的个数（通谋虚伪场景下至多为一，此即单一评价守恒）。 -/
def effectiveActCount (t : ShamTransaction) : Nat :=
  (if surfaceActValid t then 1 else 0) + (if hiddenActValid t then 1 else 0)

/-- 算例一（隐藏行为有效）：表面合同价款 1,000,000 元、隐藏合同价款 1,500,000 元，通谋虚伪表示成立，隐藏行为
具备全部有效要件且无无效情形、无需批准。 -/
def validHiddenExample : ShamTransaction where
  surfacePrice := 100000000
  hiddenPrice := some 150000000
  falseDeclaration := true
  capacity := true
  trueIntent := true
  violatesMandatory := false
  mandatoryDoesNotInvalidate := false
  violatesPublicOrder := false
  requiresApproval := false
  approvalDay := none

/-- 算例二（隐藏行为因违反强制性规定且但书不适用而无效）：隐藏行为违反法律、行政法规的强制性规定，且该规定导致
无效。 -/
def mandatoryVoidExample : ShamTransaction where
  surfacePrice := 100000000
  hiddenPrice := some 150000000
  falseDeclaration := true
  capacity := true
  trueIntent := true
  violatesMandatory := true
  mandatoryDoesNotInvalidate := false
  violatesPublicOrder := false
  requiresApproval := false
  approvalDay := none

/-- 算例三（隐藏行为虽违反强制性规定但但书适用而有效）：隐藏行为违反强制性规定，但该规定不导致该民事法律行为无效。 -/
def mandatoryProvisoValidExample : ShamTransaction where
  surfacePrice := 100000000
  hiddenPrice := some 150000000
  falseDeclaration := true
  capacity := true
  trueIntent := true
  violatesMandatory := true
  mandatoryDoesNotInvalidate := true
  violatesPublicOrder := false
  requiresApproval := false
  approvalDay := none

/-- 算例四（隐藏行为因违背公序良俗而无效）。 -/
def publicOrderVoidExample : ShamTransaction where
  surfacePrice := 100000000
  hiddenPrice := some 150000000
  falseDeclaration := true
  capacity := true
  trueIntent := true
  violatesMandatory := false
  mandatoryDoesNotInvalidate := false
  violatesPublicOrder := true
  requiresApproval := false
  approvalDay := none

/-- 算例五（隐藏行为因应当办理批准等手续而未办理，不发生效力）：批准日 `none`。 -/
def approvalPendingExample : ShamTransaction where
  surfacePrice := 100000000
  hiddenPrice := some 150000000
  falseDeclaration := true
  capacity := true
  trueIntent := true
  violatesMandatory := false
  mandatoryDoesNotInvalidate := false
  violatesPublicOrder := false
  requiresApproval := true
  approvalDay := none

/-- 算例六（隐藏行为应当办理批准等手续且已办理，生效）：批准日第 100 日。 -/
def approvalGrantedExample : ShamTransaction where
  surfacePrice := 100000000
  hiddenPrice := some 150000000
  falseDeclaration := true
  capacity := true
  trueIntent := true
  violatesMandatory := false
  mandatoryDoesNotInvalidate := false
  violatesPublicOrder := false
  requiresApproval := true
  approvalDay := some 100

/-- 第146条第1款全称充要条件：表面行为不因本条无效，当且仅当行为人与相对人并非以虚假的意思表示实施；通谋虚伪
（`falseDeclaration = true`）的，表面行为恒无效。 -/
theorem art146_surface_void_iff_false_declaration (t : ShamTransaction) :
    surfaceActValid t = false ↔ t.falseDeclaration = true := by
  cases h : t.falseDeclaration <;> simp [surfaceActValid, h]

/-- 第146条第1款反空洞锚定理（`decide` 枚举锚）：通谋虚伪表示成立时表面行为无效；非虚假意思表示的，不因本条无效。
以表面合同 1,000,000 元、隐藏合同 1,500,000 元的交易核验。 -/
theorem art146_surface_void_concrete :
    surfaceActValid validHiddenExample = false ∧
    surfaceActValid mandatoryVoidExample = false ∧
    surfaceActValid { validHiddenExample with falseDeclaration := false } = true := by
  decide

/-- 第146条第2款隐藏行为效力全称充要条件：隐藏行为有效，当且仅当行为人具有相应的民事行为能力、意思表示真实、
强制性规定要件满足（不违反或虽违反但该规定不导致无效）、不违背公序良俗、批准生效要件满足（无需批准或已办理批准）。 -/
theorem art146_hidden_act_valid_iff (t : ShamTransaction) :
    hiddenActValid t = true ↔
      t.capacity = true ∧ t.trueIntent = true ∧
        mandatoryClauseOk t = true ∧ !t.violatesPublicOrder = true ∧
        approvalClauseOk t = true := by
  simp [hiddenActValid, mandatoryClauseOk, approvalClauseOk, Bool.and_eq_true, and_assoc]

/-- 第143条第（一）项全称边界：行为人无相应民事行为能力的，隐藏行为无效。 -/
theorem art146_capacity_required (t : ShamTransaction) (h : t.capacity = false) :
    hiddenActValid t = false := by
  simp [hiddenActValid, h]

/-- 第143条第（二）项全称边界：隐藏行为意思表示不真实的，无效。 -/
theorem art146_true_intent_required (t : ShamTransaction) (h : t.trueIntent = false) :
    hiddenActValid t = false := by
  simp [hiddenActValid, h]

/-- 第146条第2款反空洞锚定理（`decide` 枚举锚）：表面行为在全部算例中均无效；隐藏行为在算例一有效、算例二无效、
算例三有效（但书适用）、算例四无效（违背公序良俗）、算例五不生效（未办理批准）、算例六有效（已办理批准）。 -/
theorem art146_hidden_branches_concrete :
    surfaceActValid validHiddenExample = false ∧
    hiddenActValid validHiddenExample = true ∧
    surfaceActValid mandatoryVoidExample = false ∧
    hiddenActValid mandatoryVoidExample = false ∧
    surfaceActValid mandatoryProvisoValidExample = false ∧
    hiddenActValid mandatoryProvisoValidExample = true ∧
    surfaceActValid publicOrderVoidExample = false ∧
    hiddenActValid publicOrderVoidExample = false ∧
    surfaceActValid approvalPendingExample = false ∧
    hiddenActValid approvalPendingExample = false ∧
    hiddenActValid approvalGrantedExample = true := by
  decide

/-- 第153条第1款但书全称充要条件：其余有效要件均满足时，隐藏行为有效当且仅当强制性规定要件满足——不违反强制性
规定，或者虽违反但该强制性规定不导致该民事法律行为无效。 -/
theorem art146_mandatory_proviso_iff (t : ShamTransaction)
    (hc : t.capacity = true) (ht : t.trueIntent = true)
    (hpo : t.violatesPublicOrder = false) (ha : approvalClauseOk t = true) :
    hiddenActValid t = true ↔ mandatoryClauseOk t = true := by
  simp [hiddenActValid, hc, ht, hpo, ha]

/-- 第153条第1款反空洞锚定理（`decide` 枚举锚）：违反强制性规定且但书不适用的隐藏行为无效；违反但但书适用的有效；
不违反强制性规定的有效。 -/
theorem art146_mandatory_proviso_concrete :
    mandatoryClauseOk mandatoryVoidExample = false ∧
    hiddenActValid mandatoryVoidExample = false ∧
    mandatoryClauseOk mandatoryProvisoValidExample = true ∧
    hiddenActValid mandatoryProvisoValidExample = true ∧
    mandatoryClauseOk validHiddenExample = true := by
  decide

/-- 第153条第2款全称边界：隐藏行为违背公序良俗的，无效。 -/
theorem art146_public_order_void (t : ShamTransaction)
    (h : t.violatesPublicOrder = true) :
    hiddenActValid t = false := by
  simp [hiddenActValid, h]

/-- 第502条批准生效全称边界（`Option Nat` 的 `none` 分支）：依照法律、行政法规的规定应当办理批准等手续而未办理
批准（`approvalDay = none`）的，隐藏行为不发生效力。 -/
theorem art146_approval_none_not_effective (t : ShamTransaction)
    (hr : t.requiresApproval = true) (hn : t.approvalDay = none) :
    hiddenActValid t = false := by
  simp [hiddenActValid, approvalClauseOk, hr, hn]

/-- 第502条批准生效全称定理（`Option Nat` 的 `some` 分支）：应当办理批准等手续且已办理批准（`approvalDay = some d`）
的，批准生效要件满足。 -/
theorem art146_approval_some_effective (t : ShamTransaction)
    (hr : t.requiresApproval = true) (d : Nat) (hd : t.approvalDay = some d) :
    approvalClauseOk t = true := by
  simp [approvalClauseOk, hr, hd]

/-- 第502条批准生效反空洞锚定理（`decide` 数字锚）：未办理批准（第 100 日仍未批准，`approvalDay = none`）的隐藏行为
不发生效力；已办理批准（第 100 日批准）的隐藏行为生效。 -/
theorem art146_approval_cliff_concrete :
    approvalClauseOk approvalPendingExample = false ∧
    hiddenActValid approvalPendingExample = false ∧
    approvalClauseOk approvalGrantedExample = true ∧
    hiddenActValid approvalGrantedExample = true := by
  decide

/-- 隐藏价款价额关系全称充要条件：隐藏价款尚未约定或查明（`hiddenPrice = none`）的，价额关系不判定（`none`）；
隐藏价款已查明的，价额关系按隐藏价款是否高于表面价款判定。 -/
theorem art146_hidden_price_divergence_iff (t : ShamTransaction) :
    hiddenPriceDivergence t = none ↔ t.hiddenPrice = none := by
  cases h : t.hiddenPrice <;> simp [hiddenPriceDivergence, h]

/-- 隐藏价款 `none` 分支显式定理：隐藏价款尚未约定或查明的，价额关系不判定为 `none`，不静默归零。 -/
theorem art146_hidden_price_none_branch (t : ShamTransaction)
    (h : t.hiddenPrice = none) :
    hiddenPriceDivergence t = none := by
  simp [hiddenPriceDivergence, h]

/-- 隐藏价款价额关系反空洞锚定理（`decide` 数字锚）：隐藏价款 1,500,000 元高于表面价款 1,000,000 元的为
`some true`；隐藏价款 800,000 元不高于表面价款的为 `some false`；隐藏价款尚未查明的为 `none`。 -/
theorem art146_hidden_price_divergence_concrete :
    hiddenPriceDivergence validHiddenExample = some true ∧
    hiddenPriceDivergence { validHiddenExample with hiddenPrice := some 80000000 } = some false ∧
    hiddenPriceDivergence { validHiddenExample with hiddenPrice := none } = none := by
  decide

/-- 双分支结构化判定全称充要条件：判定为隐藏行为有效分支，当且仅当隐藏行为有效。 -/
theorem art146_branch_iff (t : ShamTransaction) :
    shamValidityBranch t = ShamValidityBranch.hiddenEffective ↔ hiddenActValid t = true := by
  cases h : hiddenActValid t <;> simp [shamValidityBranch, h]

/-- 双分支结构化判定反空洞锚定理（`decide` 枚举锚）：算例一归于隐藏行为有效分支，算例二、算例五归于“隐藏行为
不生效”分支，算例六归于隐藏行为有效分支。 -/
theorem art146_branch_concrete :
    shamValidityBranch validHiddenExample = ShamValidityBranch.hiddenEffective ∧
    shamValidityBranch mandatoryVoidExample = ShamValidityBranch.hiddenNotEffective ∧
    shamValidityBranch approvalPendingExample = ShamValidityBranch.hiddenNotEffective ∧
    shamValidityBranch approvalGrantedExample = ShamValidityBranch.hiddenEffective := by
  decide

/-- 单一评价守恒（不变量）：通谋虚伪场景下，同一事实不会同时被表面行为与隐藏行为双重评价——有效评价计数恒等于
隐藏行为分支计数（0 或 1），故至多为一。 -/
theorem art146_single_evaluation_invariant (t : ShamTransaction)
    (h : t.falseDeclaration = true) :
    effectiveActCount t = (if hiddenActValid t then 1 else 0) ∧ effectiveActCount t ≤ 1 := by
  have h0 : surfaceActValid t = false := by simp [surfaceActValid, h]
  simp [effectiveActCount, h0]
  by_cases hh : hiddenActValid t = true <;> simp [hh]

/-- 被评价的法律行为全称充要条件：隐藏行为有效时唯一被评价者为隐藏行为；隐藏行为无效时无被评价者；表面行为
恒不被评价为有效。 -/
theorem art146_effective_act_iff (t : ShamTransaction) :
    (effectiveAct t = some LegalAct.hidden ↔ hiddenActValid t = true) ∧
      (effectiveAct t = none ↔ hiddenActValid t = false) ∧
      effectiveAct t ≠ some LegalAct.surface := by
  cases h : hiddenActValid t <;> simp [effectiveAct, h]

/-- 表面行为无效与隐藏行为效力相互独立：存在表面行为无效而隐藏行为有效的情形，亦存在表面行为无效而隐藏行为
无效的情形——表面行为无效不污染隐藏行为的效力判定。 -/
theorem art146_hidden_independent_of_surface :
    (∃ t, surfaceActValid t = false ∧ hiddenActValid t = true) ∧
      (∃ t, surfaceActValid t = false ∧ hiddenActValid t = false) := by
  refine ⟨⟨validHiddenExample, ?_, ?_⟩, ⟨mandatoryVoidExample, ?_, ?_⟩⟩ <;> decide

/-- 合同编通则解释第14条（规避强制性规定的隐藏）：其余有效要件均满足且隐藏行为违反强制性规定的，隐藏行为效力
取决于但书——该强制性规定不导致无效的，隐藏行为有效；导致无效的，隐藏行为无效。 -/
theorem art146_evasion_mandatory_branch (t : ShamTransaction)
    (hc : t.capacity = true) (ht : t.trueIntent = true)
    (hpo : t.violatesPublicOrder = false) (ha : approvalClauseOk t = true)
    (hv : t.violatesMandatory = true) :
    hiddenActValid t = t.mandatoryDoesNotInvalidate := by
  simp [hiddenActValid, mandatoryClauseOk, hc, ht, hpo, ha, hv]

/-- 合同编通则解释第14条（规避批准手续的隐藏）：其余有效要件均满足且隐藏行为应当办理批准等手续的，隐藏行为效力
取决于是否已批准——未办理批准的不发生效力，已办理批准的生效。 -/
theorem art146_evasion_approval_branch (t : ShamTransaction)
    (hc : t.capacity = true) (ht : t.trueIntent = true)
    (hvm : t.violatesMandatory = false) (hpo : t.violatesPublicOrder = false)
    (hr : t.requiresApproval = true) :
    hiddenActValid t = t.approvalDay.isSome := by
  simp [hiddenActValid, mandatoryClauseOk, approvalClauseOk, hc, ht, hvm, hpo, hr]

/-- Main.lean 演示输出入口（由 Main 以单条语句调用，避免主文件 do 块随批次累积过深）：第146条双分支锚点算例演示文案。 -/
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《民法典》第146条通谋虚伪表示：表面行为无效、隐藏行为按各自效力判定"
  IO.println s!"    - 表面行为(通谋虚伪→无效; 非虚假→不适用): {CnLaw.Semantics.ShamContractHiddenAct.surfaceActValid validHiddenExample} / {CnLaw.Semantics.ShamContractHiddenAct.surfaceActValid { validHiddenExample with falseDeclaration := false }}"
  IO.println s!"    - 隐藏行为(有效 vs 违反强制无效 vs 但书有效 vs 公序良俗无效 vs 未批准不生效 vs 已批准生效): {CnLaw.Semantics.ShamContractHiddenAct.hiddenActValid validHiddenExample} / {CnLaw.Semantics.ShamContractHiddenAct.hiddenActValid mandatoryVoidExample} / {CnLaw.Semantics.ShamContractHiddenAct.hiddenActValid mandatoryProvisoValidExample} / {CnLaw.Semantics.ShamContractHiddenAct.hiddenActValid publicOrderVoidExample} / {CnLaw.Semantics.ShamContractHiddenAct.hiddenActValid approvalPendingExample} / {CnLaw.Semantics.ShamContractHiddenAct.hiddenActValid approvalGrantedExample}"
  IO.println s!"    - 隐藏价款(150万>100万 vs 80万<100万 vs none): {repr (CnLaw.Semantics.ShamContractHiddenAct.hiddenPriceDivergence validHiddenExample)} / {repr (CnLaw.Semantics.ShamContractHiddenAct.hiddenPriceDivergence { validHiddenExample with hiddenPrice := some 80000000 })} / {repr (CnLaw.Semantics.ShamContractHiddenAct.hiddenPriceDivergence { validHiddenExample with hiddenPrice := none })}"
  IO.println s!"    - 双分支(算例一/二/五/六): {repr (CnLaw.Semantics.ShamContractHiddenAct.shamValidityBranch validHiddenExample)} / {repr (CnLaw.Semantics.ShamContractHiddenAct.shamValidityBranch mandatoryVoidExample)} / {repr (CnLaw.Semantics.ShamContractHiddenAct.shamValidityBranch approvalPendingExample)} / {repr (CnLaw.Semantics.ShamContractHiddenAct.shamValidityBranch approvalGrantedExample)}"
  IO.println s!"    - 单一评价守恒(表面无效、有效评价至多一次): {CnLaw.Semantics.ShamContractHiddenAct.effectiveActCount validHiddenExample} / {repr (CnLaw.Semantics.ShamContractHiddenAct.effectiveAct validHiddenExample)} / {CnLaw.Semantics.ShamContractHiddenAct.effectiveActCount mandatoryVoidExample} / {repr (CnLaw.Semantics.ShamContractHiddenAct.effectiveAct mandatoryVoidExample)}"

end CnLaw.Semantics.ShamContractHiddenAct
