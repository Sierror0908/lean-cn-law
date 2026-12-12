import Init

/-!
# CnLaw.Semantics.ContractFormationTiming — 《民法典》意思表示生效时点语义建模与时点唯一性核验

本模块基于仓库已收录的 `corpus/civil_code_general.md`（《民法典》总则编第二章第二节意思表示，第 137 条），
对意思表示的生效时点规则进行 Lean 4 正面核验。**语料依据声明**：第 137 条位于总则编而非合同编，其原文
收录于 `corpus/civil_code_general.md`（第 511 行第 1 款、第 513 行第 2 款）；合同编第 474 条（要约生效
时间）与第 484 条（通知承诺生效时间）均明文援引第 137 条（引文见下），故本模块构成合同成立时点核验的
总则基座。合同编通则的要约撤回与承诺撤回（第 141 条）由同批 offer-withdrawal-priority 专题核验，
本模块不涉及撤回时序。

## 版本与计量口径
《民法典》2020 年 5 月 28 日通过、2021 年 1 月 1 日起施行。日期以日序号自然数表示（第 D 日）；生效时点
以 `Option Nat` 承载：`none` 表示该事实未发生或尚未核定，不静默归零（`none` 分支有显式定理）；本模块
为纯时点语义，无金额计量。期间口径与 `CivilTimeLimits.lean` 一致：本模块只判定何时生效这一事件时点、
不计算期间；由生效时点起算的期间（如第 152 条撤销权一年除斥期间自知道之日起算，其知道之日即本模块
第 137 条对话规则核验的知道事实）由 `CivilTimeLimits.lean` 以闭区间口径另行核验，两模块以知道之日为
衔接接口、条文不重叠。第 137 条的知道、到达、进入系统等时点以整日为最小粒度建模；同一日内的时、分、秒
先后次序（如数据电文进入指定系统的具体时刻）属事实认定粒度问题，本模块以整日近似并显式声明，个案时点
由审理者核定。

## 编号发现列表（本模块证明的规则与悬崖）
1. **对话规则（第 137 条第 1 款）**：以对话方式作出的意思表示，相对人知道其内容时生效。构成要件
   （对话方式 + 相对人知道其内容）→ 法律效果（自知道之日生效）。证明：生效时点即知道之日的双向悬崖——
   知道前一日尚未生效、知道当日即生效，且知道之日顺延一日者知道前仍不生效
   （`art137_conversational_knowledge_cliff_concrete`）；生效状态的充要刻画
   （`art137_conversational_effective_iff`）；从未知道则永不生效、不静默归零
   （`art137_missing_fact_never_effective`）。
2. **非对话到达规则（第 137 条第 2 款第 1 句）**：以非对话方式作出的意思表示，到达相对人时生效。
   证明：到达之日与到达前一日两侧悬崖、未到达永不生效（`art137_nonconversational_arrival_cliff_concrete`）、
   生效状态充要刻画（`art137_nonconversational_effective_iff`）。
3. **数据电文指定系统规则（第 137 条第 2 款第 2 句前段）**：相对人指定特定系统接收数据电文的，该数据
   电文进入该特定系统时生效——进入即生效，不以相对人实际阅读为要件。证明：进入日与进入前一日两侧悬崖、
   未进入永不生效（`art137_designated_entry_cliff_concrete`）、生效状态充要刻画
   （`art137_designated_effective_iff`）。
4. **数据电文未指定规则（第 137 条第 2 款第 2 句后段）**：未指定特定系统的，相对人知道或者应当知道该
   数据电文进入其系统时生效——单纯进入其系统不产生生效效力，进入不是未指定情形的生效扳机。证明：进入日
   （第 18 日）与知道日（第 21 日）分离时第 18 日、第 20 日均未生效、第 21 日才生效的三点悬崖
   （`art137_undesignated_knowledge_cliff_concrete`）；生效日恒为知道日而非进入日的全称定理
   （`art137_undesignated_effective_day_is_knowledge_not_entry`）；生效状态充要刻画
   （`art137_undesignated_effective_iff`）。
5. **约定优先规则（第 137 条第 2 款第 3 句）**：当事人对采用数据电文形式的意思表示的生效时间另有约定的，
   按照其约定——约定分支仅约束数据电文形式，对话与非对话规则不受约定改写
   （`art137_agreement_only_binds_data_message`）；约定生效日压倒法定进入日与知道日，约定空缺时回退
   法定规则的双向悬崖（`art137_agreement_override_cliff_concrete`）。
6. **时点唯一性不变量（第 137 条整体）**：同一意思表示按其作出方式仅适用第 137 条的一种生效规则，
   规则互斥、时点唯一——同一形式下不产生两个生效时点（`art137_no_dual_effective_point`）；生效时点必
   锚定于事实记录中的某一事实日，无凭空时点（`art137_effective_day_among_fact_days`）；四种形式各自只
   读取自己的事实槽位、互不交叉读取，同一事实记录下四种形式各得一个法定时点
   （`art137_rule_isolation_concrete`）；生效状态与生效时点的桥接定理（`art137_effective_on_iff`）。

## 具体算例（悬崖两侧各一例）
- **对话悬崖**：甲当面口头承诺，乙于第 10 日听清内容——第 9 日（乙尚未知道）意思表示未生效，第 10 日
  当场生效；若乙耳背直到第 11 日才听清，则第 10 日仍不生效、第 11 日生效。说出不是扳机，知道才是。
- **非对话悬崖**：甲以信函向乙发出要约，第 15 日到达乙——第 14 日未生效，第 15 日生效；信函从未寄达的
  （`none`），永不生效。
- **指定系统悬崖**：乙指定某电子邮箱接收数据电文，甲的要约第 20 日进入该邮箱——第 19 日未生效，第 20 日
  进入即生效，无需乙开机阅读；电文未进入指定系统（`none`）的永不生效。
- **未指定悬崖**：数据电文第 18 日进入乙的邮件系统，乙直到第 21 日才知道——第 18 日、第 20 日均未生效，
  第 21 日（知道之日）生效。进入系统 3 日不生效力，知道之日才生效力。
- **约定悬崖**：双方约定该数据电文以第 25 日为生效时点——第 20 日进入指定系统不生效，第 25 日按约定生效；
  约定空缺（`none`）时回退法定规则，第 20 日进入即生效。

## 模块分工与边界声明
- **补洞声明（vs `DebtAssignmentNotice.lean`）**：`DebtAssignmentNotice.lean` 模块头将转让通知的形式与
  到达时点认定（第 137 条）列为未建模范围；本模块正面核验第 137 条意思表示生效时点，恰为该声明补洞——
  债权转让通知作为对债务人的意思表示，其到达后的生效时点即依本模块第 137 条非对话到达规则与数据电文
  规则判定。两模块条文不重叠、接口互补：转让通知是否到达、以何种形式作出属事实认定（`DebtAssignmentNotice.lean`
  以 `noticeArrivalDay : Option Nat` 承载），到达之后何时生效由本模块提供总则规则。
- **vs `Contracts/Payment.lean` / `Contracts/Termination.lean`**：`Contracts/Payment.lean` 核验第 560–561 条
  还款抵充，`Contracts/Termination.lean` 核验第 563–566 条解除权行使期限、通知解除与解除后果——均属合同
  履行与终止层规则，与本模块第 137 条（总则编意思表示生效时点）条文不重叠。第 565 条通知解除的到达生效
  以本模块到达规则为总则基座，两层各建其法、互不侵界。
- **vs 同批 offer-withdrawal-priority（第 141 条）**：第 141 条撤回要求撤回通知在意思表示到达相对人前
  或者与意思表示同时到达——其到达概念以本模块第 137 条到达规则为基座；撤回时序悬崖由该专题核验，
  本模块不建模撤回与撤销。
- **vs `CivilTimeLimits.lean`**：该模块建模总则编第 148、152、188、192、195、199 条期间并以闭区间判定
  逾期，第 200–204 条日历规则参数化为 `Calendar` 输入；本模块只判定第 137 条生效事件时点、不计算期间；
  知道之日作为第 152 条等期间起算事实，由两模块以接口衔接（本模块产出知道之日，彼模块据以起算期间）。
- **同批分工**：第 490–492 条合同成立方式与时点（签名盖章按手印、网络订单提交成功）属备选池
  formation-modes 专题范围，本模块不建模；第 484 条承诺生效援引第 137 条的链接关系在本模块仅作引文声明，
  承诺迟到与变更规则（第 486–489 条）属同批 acceptance-late-change-rules 专题，不在本模块建模。
- **不建模范围**：知道或者应当知道的个案认定（知道、应知属事实与证据问题，由审理者认定）、到达的具体
  认定标准（信箱投入、代收、领取等到达细则属事实认定）、同一日内时分秒粒度的时点先后、无相对人的意思
  表示（第 138 条表示完成时生效）与以公告方式作出的意思表示（第 139 条公告发布时生效）——第 138、139
  条属相邻条文，不在本模块建模。

## 语料与引文声明
- 第 137 条全文逐字引自 `corpus/civil_code_general.md`（第 511、513 行），第 1 款为：
  “以对话方式作出的意思表示，相对人知道其内容时生效。”第 2 款为：“以非对话方式作出的意思表示，到达相对人时生效。以非对话方式作出的采用数据电文形式的意思表示，相对人指定特定系统接收数据电文的，该数据电文进入该特定系统时生效；未指定特定系统的，相对人知道或者应当知道该数据电文进入其系统时生效。当事人对采用数据电文形式的意思表示的生效时间另有约定的，按照其约定。”
- 合同编与总则编解释援引句逐字引自 `corpus/civil_code_contracts.md`（第 75、113 行）与
  `corpus/civil_code_general_interp.md`（第 135 行）：合同编第 474 条规定“要约生效的时间适用本法第一百三十七条的规定”，第 484 条规定“以通知方式作出的承诺，生效的时间适用本法第一百三十七条的规定”，总则编解释第 29 条规定人民法院应当“依据民法典第一百三十七条的规定确认其追认意思表示的生效时间”——要约、承诺与追认意思表示的生效时点均回溯至本模块核验的第 137 条规则；本模块不建模其实体规则，仅提供生效时点的总则基座。
- 注释中的条文编号以阿拉伯数字简称指代语料原文的汉字条号（第 137 条即语料第一百三十七条）。
-/

namespace CnLaw.Semantics.ContractFormationTiming

/-- 意思表示的作出方式（第 137 条）：对话方式与非对话方式；数据电文形式系非对话方式项下的特殊承载，
再按相对人是否指定特定系统接收数据电文细分——指定与未指定适用不同的生效时点规则。 -/
inductive ExpressionForm where
  | conversational
  | nonConversationalPaper
  | dataMessageDesignated
  | dataMessageUndesignated
  deriving Repr, DecidableEq

/-- 第 137 条生效时点事实记录：对话知道其内容之日、非对话到达之日、数据电文进入指定系统之日、
未指定时进入其系统之日、相对人知道或者应当知道进入其系统之日、另有约定的约定生效日。
各项均以 `Option Nat` 承载：`none` 表示该事实未发生或尚未核定，不静默归零；
`undesignatedEnterDay` 系未指定情形下的进入事实，仅作进入时点记录，按第 137 条不是该情形的生效时点。 -/
structure DeclarationFacts where
  knowsContentDay : Option Nat
  arrivalDay : Option Nat
  designatedEntryDay : Option Nat
  undesignatedEnterDay : Option Nat
  knowsOrShouldKnowEntryDay : Option Nat
  agreedEffectiveDay : Option Nat
  deriving Repr, DecidableEq

/-- 《民法典》第 137 条第 1 款规定：
“以对话方式作出的意思表示，相对人知道其内容时生效。”
对话意思表示的生效时点即相对人知道其内容之日：知道之前尚未生效，知道之日生效。 -/
def conversationalEffectiveDay (d : DeclarationFacts) : Option Nat :=
  d.knowsContentDay

/-- 《民法典》第 137 条第 2 款第 1 句规定：
“以非对话方式作出的意思表示，到达相对人时生效。”
非对话意思表示（如信函）的生效时点即到达相对人之日：到达之前尚未生效，到达之日生效。 -/
def nonConversationalEffectiveDay (d : DeclarationFacts) : Option Nat :=
  d.arrivalDay

/-- 第 137 条生效时点统一判定：按作出方式适用对应规则。对话方式适用第 1 款知道规则；非对话方式适用
第 2 款第 1 句到达规则；数据电文形式适用第 2 款第 2 句特别规则——相对人指定特定系统接收数据电文的，
进入该特定系统时生效；未指定特定系统的，自相对人知道或者应当知道该数据电文进入其系统时生效；
另有约定的按照其约定。约定分支按第 2 款第 3 句仅约束采用数据电文形式的意思表示，
对话与非对话规则不受约定改写。 -/
def effectiveDay (f : ExpressionForm) (d : DeclarationFacts) : Option Nat :=
  match f with
  | ExpressionForm.conversational => d.knowsContentDay
  | ExpressionForm.nonConversationalPaper => d.arrivalDay
  | ExpressionForm.dataMessageDesignated =>
    match d.agreedEffectiveDay with
    | some a => some a
    | none => d.designatedEntryDay
  | ExpressionForm.dataMessageUndesignated =>
    match d.agreedEffectiveDay with
    | some a => some a
    | none => d.knowsOrShouldKnowEntryDay

/-- 第 137 条生效状态：给定作出方式与事实记录，第 `currentDay` 日意思表示是否已经生效——
存在生效时点且当日不早于生效时点时已生效；事实未发生（`none`）或者尚未到达生效时点的，尚未生效。
`none` 分支显式返回 `false`，不静默归零。 -/
def effectiveOn (f : ExpressionForm) (d : DeclarationFacts) (currentDay : Nat) : Bool :=
  match effectiveDay f d with
  | some e => decide (e ≤ currentDay)
  | none => false

/-- 反空洞锚定理（`decide` 悬崖锚 #1）：第 137 条第 1 款对话规则的知道悬崖（双向）。
乙第 10 日知道内容的：第 9 日未生效、第 10 日生效；乙耳背第 11 日才知道的：第 10 日仍不生效、
第 11 日生效；相对人从未知道（`none`）的，永不生效，不静默归零。 -/
theorem art137_conversational_knowledge_cliff_concrete :
    effectiveOn ExpressionForm.conversational ⟨some 10, none, none, none, none, none⟩ 9 = false ∧
    effectiveOn ExpressionForm.conversational ⟨some 10, none, none, none, none, none⟩ 10 = true ∧
    effectiveOn ExpressionForm.conversational ⟨some 10, none, none, none, none, none⟩ 20000 = true ∧
    effectiveOn ExpressionForm.conversational ⟨some 11, none, none, none, none, none⟩ 10 = false ∧
    effectiveOn ExpressionForm.conversational ⟨some 11, none, none, none, none, none⟩ 11 = true ∧
    effectiveOn ExpressionForm.conversational ⟨none, none, none, none, none, none⟩ 20000 = false ∧
    effectiveDay ExpressionForm.conversational ⟨none, none, none, none, none, none⟩ = none := by
  decide

/-- 接口与边界规格定理：第 137 条第 1 款对话规则生效状态的充要刻画——第 `t` 日已生效，
当且仅当存在知道之日且当日不早于知道之日。 -/
theorem art137_conversational_effective_iff (d : DeclarationFacts) (t : Nat) :
    effectiveOn ExpressionForm.conversational d t = true ↔
      ∃ e, d.knowsContentDay = some e ∧ e ≤ t := by
  cases h : d.knowsContentDay with
  | none => simp [effectiveOn, effectiveDay, h]
  | some v => simp [effectiveOn, effectiveDay, h]

/-- 反空洞锚定理（`decide` 悬崖锚 #2）：第 137 条第 2 款第 1 句非对话到达规则的到达悬崖（双向）。
信函第 15 日到达的：第 14 日未生效、第 15 日生效；从未到达（`none`）的，永不生效，不静默归零。 -/
theorem art137_nonconversational_arrival_cliff_concrete :
    effectiveOn ExpressionForm.nonConversationalPaper ⟨none, some 15, none, none, none, none⟩ 14 = false ∧
    effectiveOn ExpressionForm.nonConversationalPaper ⟨none, some 15, none, none, none, none⟩ 15 = true ∧
    effectiveOn ExpressionForm.nonConversationalPaper ⟨none, some 15, none, none, none, none⟩ 20000 = true ∧
    effectiveOn ExpressionForm.nonConversationalPaper ⟨none, none, none, none, none, none⟩ 20000 = false ∧
    effectiveDay ExpressionForm.nonConversationalPaper ⟨none, none, none, none, none, none⟩ = none := by
  decide

/-- 接口与边界规格定理：第 137 条第 2 款第 1 句非对话到达规则生效状态的充要刻画——第 `t` 日已生效，
当且仅当存在到达之日且当日不早于到达之日。 -/
theorem art137_nonconversational_effective_iff (d : DeclarationFacts) (t : Nat) :
    effectiveOn ExpressionForm.nonConversationalPaper d t = true ↔
      ∃ e, d.arrivalDay = some e ∧ e ≤ t := by
  cases h : d.arrivalDay with
  | none => simp [effectiveOn, effectiveDay, h]
  | some v => simp [effectiveOn, effectiveDay, h]

/-- 反空洞锚定理（`decide` 悬崖锚 #3）：第 137 条第 2 款第 2 句前段指定系统规则的进入悬崖（双向）。
乙指定特定系统接收数据电文、电文第 20 日进入该系统的：第 19 日未生效、第 20 日进入即生效（无需阅读）；
未进入（`none`）的，永不生效，不静默归零。 -/
theorem art137_designated_entry_cliff_concrete :
    effectiveDay ExpressionForm.dataMessageDesignated ⟨none, none, some 20, none, none, none⟩ = some 20 ∧
    effectiveOn ExpressionForm.dataMessageDesignated ⟨none, none, some 20, none, none, none⟩ 19 = false ∧
    effectiveOn ExpressionForm.dataMessageDesignated ⟨none, none, some 20, none, none, none⟩ 20 = true ∧
    effectiveOn ExpressionForm.dataMessageDesignated ⟨none, none, some 20, none, none, none⟩ 20000 = true ∧
    effectiveOn ExpressionForm.dataMessageDesignated ⟨none, none, none, none, none, none⟩ 20000 = false ∧
    effectiveOn ExpressionForm.dataMessageDesignated ⟨none, none, none, none, none, none⟩ 0 = false := by
  decide

/-- 接口与边界规格定理：第 137 条第 2 款第 2 句前段指定系统规则生效状态的充要刻画——另有约定时按约定日
生效，无约定时第 `t` 日已生效当且仅当电文已进入指定系统且当日不早于进入之日。 -/
theorem art137_designated_effective_iff (d : DeclarationFacts) (t : Nat) :
    effectiveOn ExpressionForm.dataMessageDesignated d t = true ↔
      (∃ a, d.agreedEffectiveDay = some a ∧ a ≤ t) ∨
        (d.agreedEffectiveDay = none ∧ ∃ e, d.designatedEntryDay = some e ∧ e ≤ t) := by
  cases hag : d.agreedEffectiveDay with
  | none =>
    cases hde : d.designatedEntryDay with
    | none => simp [effectiveOn, effectiveDay, hag, hde]
    | some v => simp [effectiveOn, effectiveDay, hag, hde]
  | some a => simp [effectiveOn, effectiveDay, hag]

/-- 反空洞锚定理（`decide` 悬崖锚 #4）：第 137 条第 2 款第 2 句后段未指定规则的进入与知道分离悬崖（双向）。
未指定特定系统、电文第 18 日进入相对人系统而相对人第 21 日才知道的：第 18 日未生效、第 20 日仍未生效、
第 21 日（知道之日）才生效——单纯进入不产生生效效力；相对人从未知道（`none`）的，永不生效，不静默归零。 -/
theorem art137_undesignated_knowledge_cliff_concrete :
    effectiveOn ExpressionForm.dataMessageUndesignated ⟨none, none, none, some 18, some 21, none⟩ 18 = false ∧
    effectiveOn ExpressionForm.dataMessageUndesignated ⟨none, none, none, some 18, some 21, none⟩ 20 = false ∧
    effectiveOn ExpressionForm.dataMessageUndesignated ⟨none, none, none, some 18, some 21, none⟩ 21 = true ∧
    effectiveOn ExpressionForm.dataMessageUndesignated ⟨none, none, none, some 18, some 21, none⟩ 20000 = true ∧
    effectiveOn ExpressionForm.dataMessageUndesignated ⟨none, none, none, some 18, none, none⟩ 20000 = false ∧
    effectiveOn ExpressionForm.dataMessageUndesignated ⟨none, none, none, none, none, none⟩ 20000 = false := by
  decide

/-- 接口与边界规格定理：第 137 条第 2 款第 2 句后段未指定规则生效状态的充要刻画——另有约定时按约定日
生效，无约定时第 `t` 日已生效当且仅当存在知道或者应当知道之日且当日不早于该日。 -/
theorem art137_undesignated_effective_iff (d : DeclarationFacts) (t : Nat) :
    effectiveOn ExpressionForm.dataMessageUndesignated d t = true ↔
      (∃ a, d.agreedEffectiveDay = some a ∧ a ≤ t) ∨
        (d.agreedEffectiveDay = none ∧ ∃ e, d.knowsOrShouldKnowEntryDay = some e ∧ e ≤ t) := by
  cases hag : d.agreedEffectiveDay with
  | none =>
    cases hk : d.knowsOrShouldKnowEntryDay with
    | none => simp [effectiveOn, effectiveDay, hag, hk]
    | some v => simp [effectiveOn, effectiveDay, hag, hk]
  | some a => simp [effectiveOn, effectiveDay, hag]

/-- 反空洞锚定理（`decide` 悬崖锚 #5）：第 137 条第 2 款第 3 句约定优先悬崖（双向）。
双方约定数据电文以第 25 日为生效时点的：指定系统第 20 日进入而第 20 日不生效、第 25 日按约定生效；
约定空缺（`none`）时回退法定规则，第 20 日进入即生效；未指定情形约定第 25 日的，知道日第 21 日
亦被约定覆盖、第 21 日不生效而第 25 日生效。 -/
theorem art137_agreement_override_cliff_concrete :
    effectiveDay ExpressionForm.dataMessageDesignated ⟨none, none, some 20, none, none, some 25⟩ = some 25 ∧
    effectiveOn ExpressionForm.dataMessageDesignated ⟨none, none, some 20, none, none, some 25⟩ 20 = false ∧
    effectiveOn ExpressionForm.dataMessageDesignated ⟨none, none, some 20, none, none, some 25⟩ 25 = true ∧
    effectiveOn ExpressionForm.dataMessageDesignated ⟨none, none, some 20, none, none, none⟩ 20 = true ∧
    effectiveDay ExpressionForm.dataMessageUndesignated ⟨none, none, none, some 18, some 21, some 25⟩ = some 25 ∧
    effectiveOn ExpressionForm.dataMessageUndesignated ⟨none, none, none, some 18, some 21, some 25⟩ 21 = false ∧
    effectiveOn ExpressionForm.dataMessageUndesignated ⟨none, none, none, some 18, some 21, some 25⟩ 25 = true := by
  decide

/-- 接口与边界规格定理：第 137 条第 2 款第 3 句约定分支的约束范围——约定优先仅约束采用数据电文形式的
意思表示；对话规则只读知道之日、非对话规则只读到达之日，均不受约定生效日改写。 -/
theorem art137_agreement_only_binds_data_message (d : DeclarationFacts) :
    effectiveDay ExpressionForm.conversational d = d.knowsContentDay ∧
      effectiveDay ExpressionForm.nonConversationalPaper d = d.arrivalDay := by
  constructor <;> rfl

/-- 反空洞锚定理（`decide` 规则隔离锚 #6）：四种作出方式各自只读取自己的事实槽位、互不交叉。
同一份全事实记录（知道第 10 日、到达第 15 日、指定系统进入第 20 日、未指定进入第 18 日、知道第 21 日、
无约定）下：对话形式生效时点为知道日第 10 日、非对话形式为到达日第 15 日、指定系统形式为进入日第 20 日、
未指定形式为知道日第 21 日；第 15 日快照下对话与非对话均已生效而指定系统形式尚未生效。 -/
theorem art137_rule_isolation_concrete :
    effectiveDay ExpressionForm.conversational
        ⟨some 10, some 15, some 20, some 18, some 21, none⟩ = some 10 ∧
    effectiveDay ExpressionForm.nonConversationalPaper
        ⟨some 10, some 15, some 20, some 18, some 21, none⟩ = some 15 ∧
    effectiveDay ExpressionForm.dataMessageDesignated
        ⟨some 10, some 15, some 20, some 18, some 21, none⟩ = some 20 ∧
    effectiveDay ExpressionForm.dataMessageUndesignated
        ⟨some 10, some 15, some 20, some 18, some 21, none⟩ = some 21 ∧
    effectiveOn ExpressionForm.conversational ⟨some 10, some 15, some 20, some 18, some 21, none⟩ 15 = true ∧
    effectiveOn ExpressionForm.nonConversationalPaper ⟨some 10, some 15, some 20, some 18, some 21, none⟩ 15 = true ∧
    effectiveOn ExpressionForm.dataMessageDesignated ⟨some 10, some 15, some 20, some 18, some 21, none⟩ 15 = false ∧
    effectiveOn ExpressionForm.dataMessageUndesignated ⟨some 10, some 15, some 20, some 18, some 21, none⟩ 15 = false := by
  decide

/-- 接口与边界规格定理（`Option` 不静默归零）：关键事实缺位（`none`）时永不生效——对话形式无知道之日、
非对话形式无到达之日、指定系统形式无约定且未进入、未指定形式无约定且无知道或应当知道之日，
四种情形下无论核验哪一日均不生效，生效时点不以 `none` 归零替代。 -/
theorem art137_missing_fact_never_effective (d : DeclarationFacts) (t : Nat) :
    (d.knowsContentDay = none → effectiveOn ExpressionForm.conversational d t = false) ∧
    (d.arrivalDay = none → effectiveOn ExpressionForm.nonConversationalPaper d t = false) ∧
    (d.agreedEffectiveDay = none → d.designatedEntryDay = none →
        effectiveOn ExpressionForm.dataMessageDesignated d t = false) ∧
    (d.agreedEffectiveDay = none → d.knowsOrShouldKnowEntryDay = none →
        effectiveOn ExpressionForm.dataMessageUndesignated d t = false) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; simp [effectiveOn, effectiveDay, h]
  · intro h; simp [effectiveOn, effectiveDay, h]
  · intro h1 h2; simp [effectiveOn, effectiveDay, h1, h2]
  · intro h1 h2; simp [effectiveOn, effectiveDay, h1, h2]

/-- 时点唯一性不变量定理：同一意思表示按其作出方式仅适用第 137 条的一种生效规则，规则互斥、
时点唯一——若同一作出方式与事实记录下判得两个生效时点，则两点必重合。对话、非对话与数据电文
规则不叠加适用，不产生两个生效时点。 -/
theorem art137_no_dual_effective_point (f : ExpressionForm) (d : DeclarationFacts)
    (e1 e2 : Nat) (h1 : effectiveDay f d = some e1) (h2 : effectiveDay f d = some e2) :
    e1 = e2 := by
  simp only [h1, Option.some.injEq] at h2
  exact h2

/-- 生效时点锚定不变量定理：任何判得的生效时点必锚定于事实记录中的某一事实日——约定生效日、知道之日、
到达之日、进入指定系统之日、知道或者应当知道进入其系统之日五者之一，不存在凭空时点。 -/
theorem art137_effective_day_among_fact_days (f : ExpressionForm) (d : DeclarationFacts)
    (e : Nat) (h : effectiveDay f d = some e) :
    d.agreedEffectiveDay = some e ∨ d.knowsContentDay = some e ∨ d.arrivalDay = some e ∨
      d.designatedEntryDay = some e ∨ d.knowsOrShouldKnowEntryDay = some e := by
  cases f with
  | conversational =>
    simp only [effectiveDay] at h
    exact Or.inr (Or.inl h)
  | nonConversationalPaper =>
    simp only [effectiveDay] at h
    exact Or.inr (Or.inr (Or.inl h))
  | dataMessageDesignated =>
    simp only [effectiveDay] at h
    cases hag : d.agreedEffectiveDay with
    | none =>
      simp only [hag] at h
      exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    | some a =>
      simp only [hag, Option.some.injEq] at h
      subst h
      exact Or.inl rfl
  | dataMessageUndesignated =>
    simp only [effectiveDay] at h
    cases hag : d.agreedEffectiveDay with
    | none =>
      simp only [hag] at h
      exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    | some a =>
      simp only [hag, Option.some.injEq] at h
      subst h
      exact Or.inl rfl

/-- 全称边界定理：未指定特定系统的数据电文，其生效日恒为相对人知道或者应当知道该数据电文进入其系统
之日，而非进入其系统之日——凡早于知道日的任何一日（包括电文进入其系统之日）意思表示均未生效，
进入不是未指定情形的生效扳机。 -/
theorem art137_undesignated_effective_day_is_knowledge_not_entry (d : DeclarationFacts)
    (hag : d.agreedEffectiveDay = none) (k s : Nat)
    (hk : d.knowsOrShouldKnowEntryDay = some k) (hs : s < k) :
    effectiveDay ExpressionForm.dataMessageUndesignated d = some k ∧
      effectiveOn ExpressionForm.dataMessageUndesignated d s = false := by
  refine ⟨?_, ?_⟩
  · simp only [effectiveDay, hag]
    exact hk
  · simp only [effectiveOn, effectiveDay, hag, hk]
    have hle : ¬ (k ≤ s) := by omega
    simp [hle]

/-- 生效状态与生效时点的桥接定理：生效时点判得第 `e` 日时，第 `t` 日已生效当且仅当 `e ≤ t`——
生效状态由生效时点唯一决定，时点与状态两套判定互洽。 -/
theorem art137_effective_on_iff (f : ExpressionForm) (d : DeclarationFacts) (t e : Nat)
    (h : effectiveDay f d = some e) :
    effectiveOn f d t = true ↔ e ≤ t := by
  simp only [effectiveOn, h, decide_eq_true_iff]

/-- Main.lean 演示输出入口（由 Main 以单条语句调用，避免主文件 do 块随批次累积过深）：
第 137 条四类生效规则与悬崖算例演示文案。 -/
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《民法典》第137条意思表示生效时点：对话知道即生效、非对话到达生效、数据电文进入指定系统生效"
  IO.println s!"    - 对话悬崖(第10日知道): 第9日 {repr (CnLaw.Semantics.ContractFormationTiming.effectiveOn ExpressionForm.conversational ⟨some 10, none, none, none, none, none⟩ 9)} vs 第10日 {repr (CnLaw.Semantics.ContractFormationTiming.effectiveOn ExpressionForm.conversational ⟨some 10, none, none, none, none, none⟩ 10)} | 从未知道第20000日 {repr (CnLaw.Semantics.ContractFormationTiming.effectiveOn ExpressionForm.conversational ⟨none, none, none, none, none, none⟩ 20000)}"
  IO.println s!"    - 非对话悬崖(信函第15日到达): 第14日 {repr (CnLaw.Semantics.ContractFormationTiming.effectiveOn ExpressionForm.nonConversationalPaper ⟨none, some 15, none, none, none, none⟩ 14)} vs 第15日 {repr (CnLaw.Semantics.ContractFormationTiming.effectiveOn ExpressionForm.nonConversationalPaper ⟨none, some 15, none, none, none, none⟩ 15)} | 未到达第20000日 {repr (CnLaw.Semantics.ContractFormationTiming.effectiveOn ExpressionForm.nonConversationalPaper ⟨none, none, none, none, none, none⟩ 20000)}"
  IO.println s!"    - 指定系统悬崖(第20日进入指定邮箱): 第19日 {repr (CnLaw.Semantics.ContractFormationTiming.effectiveOn ExpressionForm.dataMessageDesignated ⟨none, none, some 20, none, none, none⟩ 19)} vs 第20日 {repr (CnLaw.Semantics.ContractFormationTiming.effectiveOn ExpressionForm.dataMessageDesignated ⟨none, none, some 20, none, none, none⟩ 20)} | 未进入第20000日 {repr (CnLaw.Semantics.ContractFormationTiming.effectiveOn ExpressionForm.dataMessageDesignated ⟨none, none, none, none, none, none⟩ 20000)}"
  IO.println s!"    - 未指定悬崖(第18日进入其系统、第21日才知道): 第18日 {repr (CnLaw.Semantics.ContractFormationTiming.effectiveOn ExpressionForm.dataMessageUndesignated ⟨none, none, none, some 18, some 21, none⟩ 18)} / 第20日 {repr (CnLaw.Semantics.ContractFormationTiming.effectiveOn ExpressionForm.dataMessageUndesignated ⟨none, none, none, some 18, some 21, none⟩ 20)} / 第21日 {repr (CnLaw.Semantics.ContractFormationTiming.effectiveOn ExpressionForm.dataMessageUndesignated ⟨none, none, none, some 18, some 21, none⟩ 21)} | 从不知道第20000日 {repr (CnLaw.Semantics.ContractFormationTiming.effectiveOn ExpressionForm.dataMessageUndesignated ⟨none, none, none, some 18, none, none⟩ 20000)}"
  IO.println s!"    - 约定优先(约定第25日、指定系统第20日进入): 第20日 {repr (CnLaw.Semantics.ContractFormationTiming.effectiveOn ExpressionForm.dataMessageDesignated ⟨none, none, some 20, none, none, some 25⟩ 20)} vs 第25日 {repr (CnLaw.Semantics.ContractFormationTiming.effectiveOn ExpressionForm.dataMessageDesignated ⟨none, none, some 20, none, none, some 25⟩ 25)} | 无约定回法定第20日 {repr (CnLaw.Semantics.ContractFormationTiming.effectiveOn ExpressionForm.dataMessageDesignated ⟨none, none, some 20, none, none, none⟩ 20)}"
  IO.println s!"    - 规则隔离(全事实记录): 对话→知道日10 {repr (CnLaw.Semantics.ContractFormationTiming.effectiveDay ExpressionForm.conversational ⟨some 10, some 15, some 20, some 18, some 21, none⟩)} / 信函→到达日15 {repr (CnLaw.Semantics.ContractFormationTiming.effectiveDay ExpressionForm.nonConversationalPaper ⟨some 10, some 15, some 20, some 18, some 21, none⟩)} / 指定→进入日20 {repr (CnLaw.Semantics.ContractFormationTiming.effectiveDay ExpressionForm.dataMessageDesignated ⟨some 10, some 15, some 20, some 18, some 21, none⟩)} / 未指定→知道日21 {repr (CnLaw.Semantics.ContractFormationTiming.effectiveDay ExpressionForm.dataMessageUndesignated ⟨some 10, some 15, some 20, some 18, some 21, none⟩)}"

end CnLaw.Semantics.ContractFormationTiming
