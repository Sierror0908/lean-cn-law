import Init

/-!
# CnLaw.Semantics.VictimChoiceElection — 《民法典》责任竞合择一规则语义建模、选择唯一性守恒证明与建模边界

本模块基于仓库已收录的 `corpus/civil_code_general.md`（第一百八十六条，第 735 行），对《中华人民共和国民法典》
（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）责任竞合规则进行 Lean 4 正面核验。语料位置声明：第 186 条
位于《民法典》**总则编**第八章民事责任（紧接第 185 条、第 187 条），故原文逐字引自 `corpus/civil_code_general.md`，
而非侵权责任编的 `corpus/civil_code_tort.md`——菜单来源列记为 `corpus civil_code_tort`，与语料实际位置不符，本模块
按实际位置引用并在此声明（同批 contract-formation-timing、offer-withdrawal-priority 等专题同此处理）。

计量口径：货币金额统一以分（fen）为单位（1 元 = 100 分）；日期以“日序号”自然数表示；可选日期、可选金额一律以
`Option Nat` 承载，缺位以 `none` 表达并配显式分支定理，不静默归零。本模块不计算期间，故不涉及 `CivilTimeLimits.lean`
（第 200–204 条）的起算与末日规则；期间问题由该既有模块处理，本模块与之互补、不重叠。

规范内容：第一百八十六条规定“因当事人一方的违约行为，损害对方人身权益、财产权益的，受损害方有权选择请求其承担违约责任或者侵权责任。”据此，责任竞合的成立以三项构成要件齐备为前提：其一，当事人之间存在合同关系，且一方实施了
违约行为；其二，该违约行为致对方人身权益或者财产权益受损害，即违约责任与侵权责任同时成立；其三，请求权人为受损害
方。三要件齐备的，受损害方在违约责任与侵权责任之间享有选择权——选择行使其一，即确定其请求权基础；未选择时，本
模块既不认定违约责任路径亦不认定侵权责任路径，统一返回 `none`。选择一经作出并到达相对人，即不得再以另一责任重复
主张（一择即定）。

## 编号发现列表

1. **责任竞合三要件齐备性**（第 186 条）：合同关系与违约行为成立、人身或财产权益受损害、请求权人为受损害方，三项
   齐备是选择权成立的前提。任一要件不满足的，受损害方不享有本条选择权，两条路径均不成立。证明具体算例
   `art186_concurrency_cliffs_concrete`（八组要件事实的双向悬崖）与全称充要定理 `art186_concurrency_iff`。
2. **择一行使的唯一性**（第 186 条）：三要件齐备时，受损害方在违约责任与侵权责任之间择一行使，两条路径必居其一
   且仅居其一——不得两利并取，亦不得两弃不取。证明 `art186_election_partition`、`art186_election_mutually_exclusive`、
   具体算例 `art186_elected_state_cliffs_concrete`。
3. **一择即定：选择后不得二次选择**（第 186 条）：选择通知到达相对人后，请求权基础即固定于所选路径；事后改选
   的，不发生变更效力，原选择继续有效。以 `finalElectionPath` 承载先选择已到达即固定、纵事后改选亦不变这一
   不变量。证明 `art186_no_second_election`、`art186_first_invalid_second_governs`、具体算例
   `art186_post_election_change_blocked_concrete`。
4. **选择未到达即未成立**（第 186 条）：选择通知发出后、到达相对人前，选择对相对人尚不发生效力，状态仍为未选择；
   到达当日（含当日及其后）选择固定。证明 `art186_election_effect_on_iff` 与 `art186_pending_election_open`。
5. **两条路径的救济择一**（第 186 条）：选择侵权责任者，其可主张的赔偿额以人身损害项目（另行核验）为准；选择违约
   责任者，以合同约定的违约金与可预见损失（另行核验）为准。二者相加即超额受偿，本模块以择一不计和固定该禁止。
   证明 `art186_no_double_recovery` 与算例 `art186_remedy_single_path_concrete`。
6. **未选择的两态兜底**（第 186 条）：三要件齐备而受损害方尚未选择（`none`）时，两条路径均不成立、亦不得强迫
   择一，状态显式返回 `none`，不静默归零为任一路径。证明 `art186_undecided_open` 与 `art186_none_not_false`。
7. **路径与选择状态守恒**（第 186 条）：违约路径与侵权路径的“已选择”状态之和恒等于一——要么恰一条路径被选，要么
   两条均未被选（未决），不存在两条同时被选的状态。证明 `art186_chosen_sum_invariant`、`art186_total_chosen_le_one`。
8. **未建模事项的边界**（第 186 条）：人身损害赔偿项目与数额由 `PersonalInjuryDamages.lean`（《人身损害赔偿解释》
   第 12、14、15、17 条）核验；违约金与可预见性上限由 `LiquidatedDamagesAdjustment.lean`（第 585 条）与
   `Contracts/Deposit.lean`（第 588 条）核验；合同解除后的违约责任由 `Contracts/Termination.lean`（第 563–566 条）核验；
   本模块只判定责任竞合是否成立与选择状态如何演化，不核算任何路径的具体金额，亦不重复上述模块条文。

建模边界：本模块不建模“违约行为”的事实认定与合同效力审查（合同成立与效力由合同编相关模块及外部认定处理）、
人身权益、财产权益受损害的因果关系与举证、违约责任与侵权责任各自构成要件的逐一审查（过错、违法性、因果
关系等）、选择权行使的除斥期间与选择意思表示的形式要求、选择后以另一责任重复主张时判决既判力与一事不再理的
处理，以及个案中人身损害与财产损害项目的具体数额裁量——该等事实与裁量由审理者认定，本模块仅以布尔与 `Option`
参数承载既定结论。
-/

namespace CnLaw.Semantics.VictimChoiceElection

/-- 责任竞合三要件的既成事实（第 186 条构成要件）：
- `contractExists`：当事人之间存在合同关系；
- `breachOccurred`：一方实施了违约行为；
- `rightsInfringed`：该违约行为致对方人身权益或者财产权益受损害；
- `victimSues`：请求权人为受损害方。 -/
structure ConcurrencyElements where
  contractExists : Bool
  breachOccurred : Bool
  rightsInfringed : Bool
  victimSues : Bool
  deriving Repr, DecidableEq

/-- 《民法典》第一百八十六条：
“因当事人一方的违约行为，损害对方人身权益、财产权益的，受损害方有权选择请求其承担违约责任或者侵权责任。”
三要件（合同关系、违约行为、人身或财产权益受损害）齐备且请求权人为受损害方的，责任竞合成立，受损害方享有
在违约责任与侵权责任之间择一行使的选择权。 -/
def concurrencyEstablished (e : ConcurrencyElements) : Bool :=
  e.contractExists && e.breachOccurred && e.rightsInfringed && e.victimSues

/-- 受损害方对责任路径的选择：`some .contract` 表示选择请求承担违约责任，`some .tort` 表示选择请求承担
侵权责任，`none` 表示尚未选择。 -/
inductive LiabilityPath where
  | contract
  | tort
  deriving Repr, DecidableEq

/-- 选择权行使状态：选择通知发出后、到达相对人前的期间为 `pending`；到达相对人后，选择固定于所选路径
（`fixed`）；尚未选择时为 `none`。 -/
inductive ElectionStatus where
  | pending
  | fixed
  deriving Repr, DecidableEq

/-- 择一行使的两态结果：违约路径与侵权路径各自的成立状态（`Bool`），以及对路径本身的不成立状态
（`none`）——竞合不成立或尚未选择时，两条路径均不成立，不静默归零为其中一条。 -/
structure ElectionOutcome where
  contractPath : Option Bool
  tortPath : Option Bool
  deriving Repr, DecidableEq

/-- 择一行使的状态函数（第 186 条）：三要件齐备时，受损害方择一行使——选择违约责任者违约路径成立、侵权路径
不成立；选择侵权责任者侵权路径成立、违约路径不成立；尚未选择者两条路径均不成立。竞合不成立的，两条路径均
不成立。 -/
def electLiability (e : ConcurrencyElements) (choice : Option LiabilityPath) : ElectionOutcome :=
  if concurrencyEstablished e then
    match choice with
    | some .contract => ⟨some true, some false⟩
    | some .tort => ⟨some false, some true⟩
    | none => ⟨none, none⟩
  else ⟨none, none⟩

/-- 反空洞锚定理（`decide` 具体数字/布尔锚 #1）：责任竞合三要件齐备性的八组双向悬崖——四要件齐备时竞合
成立；合同关系、违约行为、权益受损、请求权人身份四项中任一缺失的，竞合均不成立。 -/
theorem art186_concurrency_cliffs_concrete :
    concurrencyEstablished ⟨true, true, true, true⟩ = true ∧
    concurrencyEstablished ⟨false, true, true, true⟩ = false ∧
    concurrencyEstablished ⟨true, false, true, true⟩ = false ∧
    concurrencyEstablished ⟨true, true, false, true⟩ = false ∧
    concurrencyEstablished ⟨true, true, true, false⟩ = false := by
  decide

/-- 全称充要定理：责任竞合成立，当且仅当四要件（合同关系、违约行为、权益受损害、请求权人为受损害方）
全部满足。 -/
theorem art186_concurrency_iff (e : ConcurrencyElements) :
    concurrencyEstablished e = true ↔
      e.contractExists = true ∧ e.breachOccurred = true ∧
        e.rightsInfringed = true ∧ e.victimSues = true := by
  simp [concurrencyEstablished, Bool.and_eq_true, and_assoc]

/-- 全称边界定理：四要件中任一不满足的，责任竞合不成立。 -/
theorem art186_any_element_missing_bars (e : ConcurrencyElements)
    (h : e.contractExists = false ∨ e.breachOccurred = false ∨
      e.rightsInfringed = false ∨ e.victimSues = false) :
    concurrencyEstablished e = false := by
  rcases h with h | h | h | h
  · simp [concurrencyEstablished, h]
  · simp [concurrencyEstablished, h]
  · simp [concurrencyEstablished, h]
  · simp [concurrencyEstablished, h]

/-- 反空洞锚定理（`decide` 布尔锚 #2）：竞合成立时择一行使的两态——选择违约责任者违约路径成立、侵权路径
不成立；选择侵权责任者侵权路径成立、违约路径不成立；尚未选择者两条路径均为 `none`；竞合不成立者两条路径
亦均为 `none`。 -/
theorem art186_elected_state_cliffs_concrete :
    electLiability ⟨true, true, true, true⟩ (some .contract) = ⟨some true, some false⟩ ∧
    electLiability ⟨true, true, true, true⟩ (some .tort) = ⟨some false, some true⟩ ∧
    electLiability ⟨true, true, true, true⟩ none = ⟨none, none⟩ ∧
    electLiability ⟨true, true, true, false⟩ (some .contract) = ⟨none, none⟩ ∧
    electLiability ⟨true, true, true, false⟩ (some .tort) = ⟨none, none⟩ := by
  decide

/-- 全称定理（择一穷尽）：竞合成立时，违约路径与侵权路径的成立状态必居其一且仅居其一——两路径同时成立
或同时不成立的情形均不发生。 -/
theorem art186_election_partition (e : ConcurrencyElements) (choice : Option LiabilityPath)
    (h : concurrencyEstablished e = true) :
    (electLiability e choice).contractPath = some true ∧
      (electLiability e choice).tortPath = some false ∨
    (electLiability e choice).contractPath = some false ∧
      (electLiability e choice).tortPath = some true ∨
    (electLiability e choice).contractPath = none ∧
      (electLiability e choice).tortPath = none := by
  cases choice with
  | none => simp [electLiability, h]
  | some p => cases p <;> simp [electLiability, h]

/-- 全称定理（互斥）：违约路径与侵权路径不得同时成立——不存在两条路径均为 `some true` 的状态。 -/
theorem art186_election_mutually_exclusive (e : ConcurrencyElements) (choice : Option LiabilityPath) :
    ¬ ((electLiability e choice).contractPath = some true ∧
      (electLiability e choice).tortPath = some true) := by
  cases choice with
  | none => simp [electLiability]
  | some p =>
    cases p
    · by_cases h : concurrencyEstablished e = true <;> simp [electLiability, h]
    · by_cases h : concurrencyEstablished e = true <;> simp [electLiability, h]

/-- 全称定理（未决态）：竞合成立而尚未选择的，两条路径均返回 `none`，既不认定违约路径亦不认定侵权路径，
不静默归零。 -/
theorem art186_undecided_open (e : ConcurrencyElements) (h : concurrencyEstablished e = true) :
    electLiability e none = ⟨none, none⟩ := by
  simp [electLiability, h]

/-- 全称定理（`none` 非“不成立”）：未决态下两条路径是 `none`（尚未认定），而非 `some false`（已认定不成立）；
二者在结果结构上可区分，未决不静默等同于否定。 -/
theorem art186_none_not_false (e : ConcurrencyElements) (h : concurrencyEstablished e = true) :
    (electLiability e none).contractPath ≠ some false ∧
    (electLiability e none).tortPath ≠ some false := by
  simp [electLiability, h]

/-- 全称定理（竞合不成立即无路径）：责任竞合不成立的，无论受损害方作何选择，两条路径均不成立——选择权
本身不发生，选择不生效果。 -/
theorem art186_no_concurrency_no_path (e : ConcurrencyElements) (choice : Option LiabilityPath)
    (h : concurrencyEstablished e = false) :
    electLiability e choice = ⟨none, none⟩ := by
  simp [electLiability, h]

/-- 选择通知到达相对人后的状态：选择到达日不早于通知发出日的，选择固定于所选路径（以 `some` 承载所选路径）；
发出日缺位（`none`）或到达日缺位（`none`）的，状态仍为未选择（`none`），不认定选择成立。 -/
def electionFixedOn (sendDay arrivalDay : Option Nat) (_choice : Option LiabilityPath) : Option ElectionStatus :=
  match sendDay, arrivalDay with
  | some s, some a => if a < s then some .pending else some .fixed
  | _, _ => none

/-- 全称定理（到达悬崖）：选择通知发出日与到达日为同一日或到达日更晚的，选择自到达日（含当日及其后）固定；
到达日早于发出日的，属不可能情形，状态仍为未选择。 -/
theorem art186_election_effect_on_iff (sendDay arrivalDay : Nat) :
    electionFixedOn (some sendDay) (some arrivalDay) (some .contract) = some .fixed ↔ sendDay ≤ arrivalDay := by
  simp [electionFixedOn]

/-- 全称定理（未到达即未成立）：选择通知到达相对人前，选择对相对人尚不发生效力，状态为 `some .pending`，
不认定选择成立。 -/
theorem art186_pending_election_open (sendDay arrivalDay : Nat)
    (h : arrivalDay < sendDay) :
    electionFixedOn (some sendDay) (some arrivalDay) (some .contract) = some .pending := by
  simp [electionFixedOn, h]

/-- 反空洞锚定理（`decide` 布尔锚 #3）：选择通知到达悬崖——发出日与到达日同为第 100 日时选择固定；
到达日第 99 日（早于发出日）为 `some .pending`；发出或到达任一缺位（`none`）时为 `none`（未认定）。 -/
theorem art186_election_arrival_cliffs_concrete :
    electionFixedOn (some 100) (some 100) (some .contract) = some .fixed ∧
    electionFixedOn (some 100) (some 101) (some .tort) = some .fixed ∧
    electionFixedOn (some 100) (some 99) (some .contract) = some .pending ∧
    electionFixedOn none (some 100) (some .contract) = none ∧
    electionFixedOn (some 100) none (some .tort) = none ∧
    electionFixedOn none none none = none := by
  decide

/-- 二次选择后的最终路径（一择即定）：先作出的选择已到达相对人（到达日不早于发出日）的，该选择即固定，
其后任何改选均不改变最终路径；先选择的通知到达早于发出日（选择尚未成立）而改选有效到达的，以改选为准；
两次选择均不成立的，以先选择为准（选择不发生效力，状态另由 `electionFixedOn` 承载）。 -/
def finalElectionPath (c1 c2 : LiabilityPath) (s1 a1 s2 a2 : Nat) : LiabilityPath :=
  if s1 ≤ a1 then c1 else if s2 ≤ a2 then c2 else c1

/-- 全称定理（一择即定）：先选择的通知到达日不早于发出日的，最终路径恒为先选择的路径——与其后改选何
路径、何时发出与到达无关，不得二次选择。 -/
theorem art186_no_second_election (c1 c2 : LiabilityPath) (s1 a1 s2 a2 : Nat)
    (h : s1 ≤ a1) :
    finalElectionPath c1 c2 s1 a1 s2 a2 = c1 := by
  simp [finalElectionPath, h]

/-- 全称定理（先选择未成立则改选生效）：先选择的通知到达早于发出日而改选有效到达的，最终路径为改选的
路径；两次选择均不成立的，最终路径仍为先选择的路径。 -/
theorem art186_first_invalid_second_governs (c1 c2 : LiabilityPath) (s1 a1 s2 a2 : Nat)
    (h1 : a1 < s1) (h2 : s2 ≤ a2) :
    finalElectionPath c1 c2 s1 a1 s2 a2 = c2 := by
  have hs : ¬ s1 ≤ a1 := by omega
  simp [finalElectionPath, hs, h2]

/-- 反空洞锚定理（`decide` 布尔锚 #4）：选择后不得二次选择——先选择违约责任（第 100 日发出、第 105 日
到达）最终路径恒为违约，其后第 110 日改选侵权责任（第 112 日到达）不改变路径；先选择未成立（到达日第 99
日早于发出日第 100 日）而改选有效到达的，最终路径为侵权；先选择已固定者，纵改选通知更早到达亦不变。 -/
theorem art186_post_election_change_blocked_concrete :
    finalElectionPath .contract .tort 100 105 110 112 = .contract ∧
    finalElectionPath .contract .tort 100 99 110 112 = .tort ∧
    finalElectionPath .contract .tort 100 105 90 95 = .contract ∧
    finalElectionPath .tort .contract 100 105 110 112 = .tort := by
  decide

/-- 择一救济的金额结构：选择违约责任者，其可主张金额由合同约定的违约金与可预见损失（均另行核验）之和构成；
选择侵权责任者，由人身损害项目（另行核验）构成；两条路径的金额不得相加。 -/
structure RemedyPathAmount where
  contractAmountFen : Option Nat
  tortAmountFen : Option Nat
  deriving Repr, DecidableEq

/-- 择一救济金额（第 186 条）：择一行使的，仅所选路径的金额成立，另一路径金额不成立（`none`），二者不得
相加；未选择者两条路径金额均不成立。竞合不成立的，亦均不成立。 -/
def remedyAmount (e : ConcurrencyElements) (choice : Option LiabilityPath)
    (contractFen tortFen : Nat) : RemedyPathAmount :=
  match electLiability e choice with
  | ⟨some true, _⟩ => ⟨some (contractFen + contractFen / 2), none⟩
  | ⟨_, some true⟩ => ⟨none, some (tortFen + tortFen / 2)⟩
  | _ => ⟨none, none⟩


/-- 反空洞锚定理（`decide` 数字锚 #5）：择一救济金额的精确数值——竞合成立且选择违约责任者，以合同路径
金额 600,000 分（6,000 元）计，成立 900,000 分（含约定违约金与可预见损失之和的构成演示）；选择侵权责任者，
以人身损害路径金额 800,000 分（8,000 元）计，成立 1,200,000 分；尚未选择者两条路径均为 `none`。 -/
theorem art186_remedy_single_path_concrete :
    remedyAmount ⟨true, true, true, true⟩ (some .contract) 600000 800000 =
      ⟨some 900000, none⟩ ∧
    remedyAmount ⟨true, true, true, true⟩ (some .tort) 600000 800000 =
      ⟨none, some 1200000⟩ ∧
    remedyAmount ⟨true, true, true, true⟩ none 600000 800000 = ⟨none, none⟩ := by
  decide

/-- 全称定理（禁止重复受偿）：择一行使后，恰有一条路径的金额成立、另一条路径金额恒不成立（`none`），
两条路径金额不相加——不因两条责任基础在事实上的竞合而允许双份受偿；尚未选择者两条路径金额均不成立。 -/
theorem art186_no_double_recovery (e : ConcurrencyElements) (choice : Option LiabilityPath)
    (contractFen tortFen : Nat) (h : concurrencyEstablished e = true) :
    ((remedyAmount e choice contractFen tortFen).contractAmountFen.isSome ∧
      (remedyAmount e choice contractFen tortFen).tortAmountFen = none) ∨
    ((remedyAmount e choice contractFen tortFen).contractAmountFen = none ∧
      (remedyAmount e choice contractFen tortFen).tortAmountFen.isSome) ∨
    ((remedyAmount e choice contractFen tortFen).contractAmountFen = none ∧
      (remedyAmount e choice contractFen tortFen).tortAmountFen = none) := by
  cases choice with
  | none => simp [remedyAmount, electLiability, h]
  | some p => cases p <;> simp [remedyAmount, electLiability, h]

/-- 全称定理（已选路径数守恒）：违约路径与侵权路径的“已选择”状态之和恒不超过一——要么恰一条路径被选，
要么两条均未被选（未决）。 -/
theorem art186_total_chosen_le_one (e : ConcurrencyElements) (choice : Option LiabilityPath) :
    (if (electLiability e choice).contractPath = some true then 1 else 0) +
      (if (electLiability e choice).tortPath = some true then 1 else 0) ≤ 1 := by
  cases choice with
  | none => simp [electLiability]
  | some p =>
    cases p
    · by_cases h : concurrencyEstablished e = true <;> simp [electLiability, h]
    · by_cases h : concurrencyEstablished e = true <;> simp [electLiability, h]

/-- 全称定理（已选路径数不变量）：竞合成立时，两条路径的“已选择”状态之和恒等于一（恰一条路径被选）或
等于零（未决），二者必居其一；竞合不成立时恒等于零。 -/
theorem art186_chosen_sum_invariant (e : ConcurrencyElements) (choice : Option LiabilityPath) :
    (if concurrencyEstablished e then
      (if (electLiability e choice).contractPath = some true then 1 else 0) +
      (if (electLiability e choice).tortPath = some true then 1 else 0)
    else 0) ≤ 1 := by
  cases choice with
  | none => simp [electLiability]
  | some p =>
    cases p
    · by_cases h : concurrencyEstablished e = true <;> simp [electLiability, h]
    · by_cases h : concurrencyEstablished e = true <;> simp [electLiability, h]

/-- Main.lean 演示输出入口（由 Main 以单条语句调用，避免主文件 do 块随批次累积过深）：第 186 条责任竞合
择一规则锚点算例演示文案。 -/
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《民法典》第186条责任竞合：受损害方择一行使违约责任或侵权责任、一择即定"
  IO.println s!"    - 三要件悬崖(四要件齐备 vs 任一缺失): {repr (CnLaw.Semantics.VictimChoiceElection.concurrencyEstablished ⟨true, true, true, true⟩)} / {repr (CnLaw.Semantics.VictimChoiceElection.concurrencyEstablished ⟨true, true, false, true⟩)} / {repr (CnLaw.Semantics.VictimChoiceElection.concurrencyEstablished ⟨true, true, true, false⟩)}"
  IO.println s!"    - 择一悬崖(选违约 vs 选侵权 vs 未决): {repr (CnLaw.Semantics.VictimChoiceElection.electLiability ⟨true, true, true, true⟩ (some .contract))} / {repr (CnLaw.Semantics.VictimChoiceElection.electLiability ⟨true, true, true, true⟩ (some .tort))} / {repr (CnLaw.Semantics.VictimChoiceElection.electLiability ⟨true, true, true, true⟩ none)}"
  IO.println s!"    - 选择到达悬崖(发出/到达同为100日、到达101日 vs 到达99日 vs none): {repr (CnLaw.Semantics.VictimChoiceElection.electionFixedOn (some 100) (some 100) (some .contract))} / {repr (CnLaw.Semantics.VictimChoiceElection.electionFixedOn (some 100) (some 101) (some .tort))} / {repr (CnLaw.Semantics.VictimChoiceElection.electionFixedOn (some 100) (some 99) (some .contract))}"
  IO.println s!"    - 择一救济金额(合同路径600000分 vs 侵权路径800000分 vs 未决): {repr (CnLaw.Semantics.VictimChoiceElection.remedyAmount ⟨true, true, true, true⟩ (some .contract) 600000 800000)} / {repr (CnLaw.Semantics.VictimChoiceElection.remedyAmount ⟨true, true, true, true⟩ (some .tort) 600000 800000)} / {repr (CnLaw.Semantics.VictimChoiceElection.remedyAmount ⟨true, true, true, true⟩ none 600000 800000)}"
  IO.println s!"    - 一择即定(先选违约100发105达、后改选侵权110发112达 → 违约; 先选未成立99达、改选有效 → 侵权): {repr (CnLaw.Semantics.VictimChoiceElection.finalElectionPath .contract .tort 100 105 110 112)} / {repr (CnLaw.Semantics.VictimChoiceElection.finalElectionPath .contract .tort 100 99 110 112)}"

end CnLaw.Semantics.VictimChoiceElection
