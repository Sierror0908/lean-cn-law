import Init

/-!
# CnLaw.Semantics.ConditionsFabricated — 《民法典》附条件法律行为双向拟制语义建模、反状态守恒证明与建模边界

本模块基于仓库已收录的 `corpus/civil_code_general.md`（第 158、159 条），对《中华人民共和国民法典》
（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）附条件民事法律行为中当事人不正当促成或者阻止条件成就的
双向法律拟制规则进行 Lean 4 正面核验。计量口径：日期以“日序号”自然数表示；金额统一以分（fen）为货币计量单位
（1 元 = 100 分）；条件成就日与利益数额均以 `Option Nat` 承载，`none` 分支有显式定理，不静默归零。期间口径与
`CivilTimeLimits.lean` 一致；本模块只判定条件拟制这一法律效果，不计算期间。

**语料位置说明**：第 158、159 条均位于《民法典》总则编，原文收录于 `corpus/civil_code_general.md`
（第 583、585 行）；专题菜单标注的 `corpus/civil_code_contracts.md` 实未收录第 159 条，本模块按语料实际位置
引用，引文逐字一致，并已与聚法现行版《中华人民共和国民法典》（2020 年，law_uuid
`b21469a7f5cdcf82352d3b4eefc4804f`）第 159 条交叉核对一致（2026-12-12）。

规范内容：第 159 条规定“附条件的民事法律行为，当事人为自己的利益不正当地阻止条件成就的，视为条件已经成就；不正当地促成条件成就的，视为条件不成就。”据此，附条件法律行为的条件成就状态可因当事人不正当行为而被法律拟制地反转：当事人为自己的利益不正当地阻止条件成就（条件因之未成就）的，法律拟制条件已经成就，以保护相对人对条件成就的合理期待；当事人为自己的利益不正当地促成条件成就（条件因之成就）的，法律拟制条件不成就，以保护相对人对条件不成就的合理期待。拟制仅在为自己利益、不正当、行为与真实成就状态相衔接三项要件齐备时适用；当事人正当促成或者正当阻止、非为自己利益、未实施阻止或促成行为、以及行为未实际影响条件成就状态的，均不发生拟制，条件维持其真实成就状态。

## 编号发现列表

1. **双向拟制悬崖**（第 159 条）：设条件真实成就状态为 `A`（成就日存在即已成就），当事人行为为 `prevent`
   （阻止）或者 `promote`（促成），为自己利益且不正当。则 `prevent ∧ ¬A`（不正当阻止致条件未成就）视为条件
   已经成就；`promote ∧ A`（不正当促成致条件成就）视为条件不成就。证明四象限算例
   `art159_four_quadrants_concrete`（正当促成 / 不正当促成 / 正当阻止 / 不正当阻止）。
2. **拟制结果与真实成就状态必然相反（守恒/不变量）**（第 159 条）：只要拟制适用（扭曲成立），拟制结果恒为
   真实成就状态的否定；只要拟制不适用，拟制结果恒维持真实成就状态。证明 `art159_deemed_opposite_iff`、
   `art159_distortion_flips_actual`、`art159_no_distortion_preserves_actual`、`art159_deemed_iff`。
3. **拟制适用要件**（第 159 条）：为自己的利益、不正当、行为与真实成就状态相衔接（阻止对应未成就、促成对应
   已成就）三项齐备，方发生拟制。证明核心充要刻画 `art159_distortion_core_iff` 与状态版 `art159_distortion_iff`。
4. **不正当阻止视为条件已经成就**（第 159 条）：为自己利益 + 不正当 + 阻止 + 条件未成就 → 视为条件已经成就。
   证明 `art159_improper_prevention_deems_achieved`。
5. **不正当促成视为条件不成就**（第 159 条）：为自己利益 + 不正当 + 促成 + 条件已成就 → 视为条件不成就。
   证明 `art159_improper_promotion_deems_unachieved`。
6. **正当行为不拟制**（第 159 条）：行为正当（非不正当）的，无论促成或者阻止，均不发生拟制，条件维持真实
   状态。证明 `art159_proper_conduct_no_fiction`。
7. **非为自己利益不拟制**（第 159 条）：为相对人利益或者无利益关联而促成或者阻止的，不发生拟制。证明
   `art159_not_for_own_benefit_no_fiction`。
8. **行为未影响成就状态不拟制**（第 159 条）：阻止未奏效（条件仍成就）或者促成未奏效（条件仍未成就）的，无
   扭曲可矫正，不发生拟制。证明 `art159_incoherent_prevention_no_fiction`、
   `art159_incoherent_promotion_no_fiction`；未实施阻止或者促成行为的，证明 `art159_neither_conduct_no_fiction`。
9. **视为成就时点与 `Option Nat` 一致性**（第 159 条）：拟制后的视为成就日 `deemedFulfillmentDay` 的存在性恒
   等于视为成就状态；不正当阻止的以拟制适用日填充，不正当促成或者未成就的返回 `none`，不静默归零。证明
   `art159_deemed_day_some_iff_deemed`、`art159_unachieved_day_none`、
   `art159_actual_unfulfilled_iff_day_none`、`art159_improper_prevention_day`、
   `art159_promotion_deemed_day_none`。
10. **拟制对法律行为效力的效果切换**（第 159 条衔接第 158 条分类）：附生效条件自条件（视为）成就时生效，
    附解除条件自条件（视为）成就时失效；同一拟制状态在两种条件下效果相反。证明
    `art159_efficacy_switch_concrete`、`art159_efficacy_iff`。
11. **利益数额的 `none` 分支**（第 159 条）：当事人因条件成就所获利益未确定时为 `none`，已实现利益不静默
    归零；证明 `art159_benefit_none_not_zero`、`art159_realized_benefit_some_iff`、
    `art159_benefit_preserved_when_effective`。

## 具体算例（悬崖两侧）
- **不正当阻止 → 视为条件已经成就**：甲与乙约定，乙通过法律职业资格考试时甲即赠与乙 10,000,000 分（附生效
  条件）。第 100 日，甲为免于给付藏匿乙的准考证致乙缺考，条件因之未成就（成就日 `none`）——拟制适用，视为
  条件已经成就，赠与合同生效。
- **不正当促成 → 视为条件不成就**：甲将房屋出租给乙，约定乙购置自有住房时甲即收回房屋（附解除条件）。甲为
  收回房屋，以高额回扣诱使乙购买其关联开发商的住房，条件于第 100 日成就（成就日 `some 100`）——拟制适用，
  视为条件不成就，租赁合同不解除。
- **基线（正当促成 / 未不正当阻止）**：甲正当辅导乙备考，乙于第 100 日通过考试，条件成就，赠与生效；甲未
  实施任何不正当干预，乙未通过考试，条件不成就，赠与不生效——两者均不拟制，维持真实成就状态。

建模边界：本模块不建模第 137 条意思表示生效时点本身（同批 `ContractFormationTiming` 模块核验对话方式、非
对话方式与数据电文的到达与生效规则；本模块的生效条件效果仅以条件（视为）成就为输入，不认定意思表示何时
到达生效，两者互补不重叠）；不建模第 146 条通谋虚伪表示与隐藏行为（同批 `ShamContractHiddenAct` 模块核验
表面行为无效与隐藏行为效力，条件拟制是条件成就与否的拟制，与通谋虚伪的双行为效力结构不同制度）；不建模
第 563–566 条合同解除规则（`Contracts/Termination.lean` 核验解除事由、解除权行使期限与解除后果，本模块的
“解除条件”仅指附条件法律行为中条件成就时法律行为失效，与合同解除权不同制度）；不建模第 158 条附条件与
附期限的分类及生效失效一般规则本身，仅衔接其效果方向；不建模“为自己的利益”与“不正当”的动机与裁量
认定、条件成就与否的事实查明、拟制适用时点的具体核定，以及条件成就后当事人之间的返还与损害赔偿。
-/

namespace CnLaw.Semantics.ConditionsFabricated

/-- 当事人对条件成就施加的行为类型：阻止条件成就、促成条件成就，或者未实施该等行为。 -/
inductive Conduct where
  | prevent
  | promote
  | neither
  deriving Repr, DecidableEq

/-- 第 159 条当事人行为要素：是否为自己的利益、是否不正当、行为类型。 -/
structure PartyConduct where
  forOwnBenefit : Bool
  improper : Bool
  conduct : Conduct
  deriving Repr, DecidableEq

/-- 条件类型（第 158 条分类，仅用于拟制结论的效果衔接）：附生效条件或者附解除条件。 -/
inductive ConditionKind where
  | precedent
  | subsequent
  deriving Repr, DecidableEq

/-- 条件状态记录：条件类型、实际成就日（`none` 表示未成就）、当事人因条件成就所获利益（分，`none` 表示
尚未确定）、当事人行为与拟制适用时点。 -/
structure ConditionState where
  kind : ConditionKind
  fulfillmentDay : Option Nat
  benefitAmountFen : Option Nat
  conduct : PartyConduct
  fictionDay : Nat
  deriving Repr, DecidableEq

/-- 条件实际成就判定：成就日存在即条件已实际成就，`none` 即未成就。 -/
def actualFulfilled (s : ConditionState) : Bool :=
  s.fulfillmentDay.isSome

/-- 第 159 条拟制适用（扭曲）核心判定：为自己的利益、不正当、且行为与真实成就状态相衔接——阻止对应未成就、
促成对应已成就。 -/
def distortionCore (c : PartyConduct) (actual : Bool) : Bool :=
  c.forOwnBenefit && c.improper &&
    ((c.conduct == Conduct.prevent && !actual) ||
     (c.conduct == Conduct.promote && actual))

/-- 第 159 条拟制适用判定：就具体条件状态计算扭曲是否成立。 -/
def distortion (s : ConditionState) : Bool :=
  distortionCore s.conduct (actualFulfilled s)

/-- 第 159 条法律拟制：条件视为成就状态。扭曲成立时拟制结果与真实成就状态相反；扭曲不成立时维持真实状态。 -/
def deemedFulfilled (s : ConditionState) : Bool :=
  if distortion s then !(actualFulfilled s) else actualFulfilled s

/-- 拟制后的视为成就日：视为成就时，实际成就日优先，无实际成就日（不正当阻止）时以拟制适用日填充；视为
不成就时返回 `none`。 -/
def deemedFulfillmentDay (s : ConditionState) : Option Nat :=
  if deemedFulfilled s then
    match s.fulfillmentDay with
    | some d => some d
    | none => some s.fictionDay
  else none

/-- 附条件法律行为效力（第 158 条分类的效果衔接）：附生效条件自条件（视为）成就时生效；附解除条件自条件
（视为）成就时失效。 -/
def actEffective (s : ConditionState) : Bool :=
  match s.kind with
  | ConditionKind.precedent => deemedFulfilled s
  | ConditionKind.subsequent => !deemedFulfilled s

/-- 已实现利益数额：法律行为生效时利益数额确定，未生效时为 `none`；数额未确定时亦为 `none`，不静默归零。 -/
def realizedBenefitFen (s : ConditionState) : Option Nat :=
  if actEffective s then s.benefitAmountFen else none

/-- 接口与边界规格定理：第 159 条拟制适用核心要件的充要刻画——为自己利益、不正当、且行为与真实成就状态
相衔接。 -/
theorem art159_distortion_core_iff (c : PartyConduct) (actual : Bool) :
    distortionCore c actual = true ↔
      c.forOwnBenefit = true ∧ c.improper = true ∧
        ((c.conduct = Conduct.prevent ∧ actual = false) ∨
         (c.conduct = Conduct.promote ∧ actual = true)) := by
  cases c with
  | mk f i k =>
    cases f <;> cases i <;> cases k <;> cases actual <;> decide

/-- 接口与边界规格定理：第 159 条拟制适用就具体条件状态的充要刻画。 -/
theorem art159_distortion_iff (s : ConditionState) :
    distortion s = true ↔
      s.conduct.forOwnBenefit = true ∧ s.conduct.improper = true ∧
        ((s.conduct.conduct = Conduct.prevent ∧ actualFulfilled s = false) ∨
         (s.conduct.conduct = Conduct.promote ∧ actualFulfilled s = true)) := by
  rw [distortion, art159_distortion_core_iff]

/-- 一致性/守恒定理（拟制结果与真实成就状态必然相反）：拟制结果等于真实成就状态的否定，当且仅当拟制适用。 -/
theorem art159_deemed_opposite_iff (s : ConditionState) :
    deemedFulfilled s = !(actualFulfilled s) ↔ distortion s = true := by
  cases hd : distortion s <;> cases ha : actualFulfilled s <;>
    simp [deemedFulfilled, hd, ha]

/-- 一致性/守恒定理（拟制适用即翻转）：拟制适用时，拟制结果恒为真实成就状态的否定。 -/
theorem art159_distortion_flips_actual (s : ConditionState) (h : distortion s = true) :
    deemedFulfilled s = !(actualFulfilled s) := by
  simp [deemedFulfilled, h]

/-- 一致性/守恒定理（拟制不适用即维持）：拟制不适用时，拟制结果恒维持真实成就状态。 -/
theorem art159_no_distortion_preserves_actual (s : ConditionState) (h : distortion s = false) :
    deemedFulfilled s = actualFulfilled s := by
  simp [deemedFulfilled, h]

/-- 一致性/守恒定理（拟制与真实成就状态的异或不变量）：拟制结果为真，当且仅当真实成就且拟制不适用，或者
真实未成就且拟制适用——拟制仅在扭曲时翻转真实状态。 -/
theorem art159_deemed_iff (s : ConditionState) :
    deemedFulfilled s = true ↔
      (actualFulfilled s = true ∧ distortion s = false) ∨
      (actualFulfilled s = false ∧ distortion s = true) := by
  cases hd : distortion s <;> cases ha : actualFulfilled s <;>
    simp [deemedFulfilled, hd, ha]

/-- 规则定理（不正当阻止视为条件已经成就）：为自己利益、不正当、阻止条件成就且条件未成就的，视为条件已经
成就。 -/
theorem art159_improper_prevention_deems_achieved (s : ConditionState)
    (hfb : s.conduct.forOwnBenefit = true) (hi : s.conduct.improper = true)
    (hc : s.conduct.conduct = Conduct.prevent) (hna : actualFulfilled s = false) :
    deemedFulfilled s = true := by
  have hd : distortion s = true := by
    rw [art159_distortion_iff]
    exact ⟨hfb, hi, Or.inl ⟨hc, hna⟩⟩
  simp [deemedFulfilled, hd, hna]

/-- 规则定理（不正当促成视为条件不成就）：为自己利益、不正当、促成条件成就且条件已成就的，视为条件不成就。 -/
theorem art159_improper_promotion_deems_unachieved (s : ConditionState)
    (hfb : s.conduct.forOwnBenefit = true) (hi : s.conduct.improper = true)
    (hc : s.conduct.conduct = Conduct.promote) (ha : actualFulfilled s = true) :
    deemedFulfilled s = false := by
  have hd : distortion s = true := by
    rw [art159_distortion_iff]
    exact ⟨hfb, hi, Or.inr ⟨hc, ha⟩⟩
  simp [deemedFulfilled, hd, ha]

/-- 接口与边界规格定理（正当行为不拟制）：行为正当的，拟制不适用，条件维持真实成就状态。 -/
theorem art159_proper_conduct_no_fiction (s : ConditionState)
    (hi : s.conduct.improper = false) :
    distortion s = false ∧ deemedFulfilled s = actualFulfilled s := by
  have hd : distortion s = false := by
    simp [distortion, distortionCore, hi]
  exact ⟨hd, by simp [deemedFulfilled, hd]⟩

/-- 接口与边界规格定理（非为自己利益不拟制）：非为自己利益的，拟制不适用，条件维持真实成就状态。 -/
theorem art159_not_for_own_benefit_no_fiction (s : ConditionState)
    (hfb : s.conduct.forOwnBenefit = false) :
    distortion s = false ∧ deemedFulfilled s = actualFulfilled s := by
  have hd : distortion s = false := by
    simp [distortion, distortionCore, hfb]
  exact ⟨hd, by simp [deemedFulfilled, hd]⟩

/-- 接口与边界规格定理（未实施行为不拟制）：未实施阻止或者促成行为的，拟制不适用。 -/
theorem art159_neither_conduct_no_fiction (s : ConditionState)
    (hc : s.conduct.conduct = Conduct.neither) : distortion s = false := by
  simp [distortion, distortionCore, hc]

/-- 接口与边界规格定理（阻止未奏效不拟制）：阻止行为未影响条件成就状态（条件仍成就）的，拟制不适用。 -/
theorem art159_incoherent_prevention_no_fiction (s : ConditionState)
    (hc : s.conduct.conduct = Conduct.prevent) (ha : actualFulfilled s = true) :
    distortion s = false := by
  simp [distortion, distortionCore, hc, ha]

/-- 接口与边界规格定理（促成未奏效不拟制）：促成行为未影响条件成就状态（条件仍未成就）的，拟制不适用。 -/
theorem art159_incoherent_promotion_no_fiction (s : ConditionState)
    (hc : s.conduct.conduct = Conduct.promote) (hna : actualFulfilled s = false) :
    distortion s = false := by
  simp [distortion, distortionCore, hc, hna]

/-- 反空洞锚定理（`decide` 枚举锚 #1）：第 159 条四象限算例。
正当促成（真实成就，维持成就）、不正当促成（真实成就，视为不成就）、正当阻止（真实未成就，维持不成就）、
不正当阻止（真实未成就，视为已经成就），另核验非为自己利益不拟制。 -/
theorem art159_four_quadrants_concrete :
    let properPromote : ConditionState := {
      kind := ConditionKind.precedent, fulfillmentDay := some 100,
      benefitAmountFen := some 100000,
      conduct := { forOwnBenefit := true, improper := false, conduct := Conduct.promote },
      fictionDay := 100 }
    let improperPromote : ConditionState := {
      kind := ConditionKind.precedent, fulfillmentDay := some 100,
      benefitAmountFen := some 100000,
      conduct := { forOwnBenefit := true, improper := true, conduct := Conduct.promote },
      fictionDay := 100 }
    let properPrevent : ConditionState := {
      kind := ConditionKind.subsequent, fulfillmentDay := none,
      benefitAmountFen := some 100000,
      conduct := { forOwnBenefit := true, improper := false, conduct := Conduct.prevent },
      fictionDay := 100 }
    let improperPrevent : ConditionState := {
      kind := ConditionKind.subsequent, fulfillmentDay := none,
      benefitAmountFen := some 100000,
      conduct := { forOwnBenefit := true, improper := true, conduct := Conduct.prevent },
      fictionDay := 100 }
    let notOwnBenefit : ConditionState := {
      kind := ConditionKind.precedent, fulfillmentDay := some 100,
      benefitAmountFen := some 100000,
      conduct := { forOwnBenefit := false, improper := true, conduct := Conduct.promote },
      fictionDay := 100 }
    distortion properPromote = false ∧ deemedFulfilled properPromote = true ∧
    distortion improperPromote = true ∧ deemedFulfilled improperPromote = false ∧
    distortion properPrevent = false ∧ deemedFulfilled properPrevent = false ∧
    distortion improperPrevent = true ∧ deemedFulfilled improperPrevent = true ∧
    distortion notOwnBenefit = false ∧ deemedFulfilled notOwnBenefit = true := by
  decide

/-- 一致性定理（视为成就日与视为成就状态一致）：视为成就日存在，当且仅当视为条件成就。 -/
theorem art159_deemed_day_some_iff_deemed (s : ConditionState) :
    (deemedFulfillmentDay s).isSome = deemedFulfilled s := by
  cases h : deemedFulfilled s with
  | false =>
      have hn : deemedFulfillmentDay s = none := by simp [deemedFulfillmentDay, h]
      rw [hn]
      simp
  | true =>
      have hs : (deemedFulfillmentDay s).isSome = true := by
        simp only [deemedFulfillmentDay, h]
        cases s.fulfillmentDay <;> simp
      simp [hs]

/-- 接口与边界规格定理（视为不成就时日为 `none`）：视为条件不成就的，视为成就日为 `none`，不静默归零。 -/
theorem art159_unachieved_day_none (s : ConditionState) (h : deemedFulfilled s = false) :
    deemedFulfillmentDay s = none := by
  simp [deemedFulfillmentDay, h]

/-- 接口与边界规格定理：条件实际未成就当且仅当实际成就日为 `none`。 -/
theorem art159_actual_unfulfilled_iff_day_none (s : ConditionState) :
    actualFulfilled s = false ↔ s.fulfillmentDay = none := by
  simp only [actualFulfilled]
  cases s.fulfillmentDay <;> simp

/-- 接口与边界规格定理（不正当阻止的视为成就日）：不正当阻止致条件未成就的，视为成就日以拟制适用日填充。 -/
theorem art159_improper_prevention_day (s : ConditionState)
    (hfb : s.conduct.forOwnBenefit = true) (hi : s.conduct.improper = true)
    (hc : s.conduct.conduct = Conduct.prevent) (hna : actualFulfilled s = false) :
    deemedFulfillmentDay s = some s.fictionDay := by
  have h : deemedFulfilled s = true := art159_improper_prevention_deems_achieved s hfb hi hc hna
  have hfd : s.fulfillmentDay = none := (art159_actual_unfulfilled_iff_day_none s).mp hna
  simp [deemedFulfillmentDay, h, hfd]

/-- 接口与边界规格定理（不正当促成的视为成就日为 `none`）：不正当促成致条件成就的，视为条件不成就，视为
成就日为 `none`。 -/
theorem art159_promotion_deemed_day_none (s : ConditionState)
    (hfb : s.conduct.forOwnBenefit = true) (hi : s.conduct.improper = true)
    (hc : s.conduct.conduct = Conduct.promote) (ha : actualFulfilled s = true) :
    deemedFulfillmentDay s = none := by
  have h : deemedFulfilled s = false := art159_improper_promotion_deems_unachieved s hfb hi hc ha
  simp [deemedFulfillmentDay, h]

/-- 反空洞锚定理（`decide` 枚举锚 #2）：第 159 条拟制对法律行为效力的效果切换。
不正当阻止在附生效条件下使法律行为生效、在附解除条件下使法律行为失效；不正当促成在附生效条件下使法律
行为不生效、在附解除条件下使法律行为不失效（继续有效）。 -/
theorem art159_efficacy_switch_concrete :
    let preventCase : ConditionState := {
      kind := ConditionKind.precedent, fulfillmentDay := none,
      benefitAmountFen := some 500000,
      conduct := { forOwnBenefit := true, improper := true, conduct := Conduct.prevent },
      fictionDay := 100 }
    let promoteCase : ConditionState := {
      kind := ConditionKind.precedent, fulfillmentDay := some 100,
      benefitAmountFen := some 500000,
      conduct := { forOwnBenefit := true, improper := true, conduct := Conduct.promote },
      fictionDay := 100 }
    actEffective preventCase = true ∧
    actEffective { preventCase with kind := ConditionKind.subsequent } = false ∧
    actEffective promoteCase = false ∧
    actEffective { promoteCase with kind := ConditionKind.subsequent } = true := by
  decide

/-- 接口与边界规格定理：附条件法律行为效力的充要刻画——附生效条件自条件（视为）成就时生效，附解除条件自
条件（视为）成就时失效。 -/
theorem art159_efficacy_iff (s : ConditionState) :
    actEffective s = true ↔
      (s.kind = ConditionKind.precedent ∧ deemedFulfilled s = true) ∨
      (s.kind = ConditionKind.subsequent ∧ deemedFulfilled s = false) := by
  simp only [actEffective]
  cases s.kind with
  | precedent => simp
  | subsequent => simp

/-- 接口与边界规格定理（利益数额 `none` 不静默归零）：利益数额未确定（`none`）时，已实现利益恒非 `some 0`。 -/
theorem art159_benefit_none_not_zero (s : ConditionState)
    (h : s.benefitAmountFen = none) : realizedBenefitFen s ≠ some 0 := by
  cases he : actEffective s <;> simp [realizedBenefitFen, he, h]

/-- 接口与边界规格定理：已实现利益数额为 `some` 的充要条件为法律行为生效且利益数额已确定。 -/
theorem art159_realized_benefit_some_iff (s : ConditionState) :
    (∃ x, realizedBenefitFen s = some x) ↔
      actEffective s = true ∧ ∃ x, s.benefitAmountFen = some x := by
  cases he : actEffective s <;> cases hb : s.benefitAmountFen <;>
    simp [realizedBenefitFen, he, hb]

/-- 接口与边界规格定理：法律行为生效时，已实现利益数额维持其确定的数额。 -/
theorem art159_benefit_preserved_when_effective (s : ConditionState) (x : Nat)
    (he : actEffective s = true) (hb : s.benefitAmountFen = some x) :
    realizedBenefitFen s = some x := by
  simp [realizedBenefitFen, he, hb]

/-- Main.lean 演示输出入口（由 Main 以单条语句调用，避免主文件 do 块随批次累积过深）：第 159 条双向拟制
四象限与效果切换算例演示文案。 -/
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《民法典》第159条附条件法律行为不正当促成/阻止的双向拟制"
  IO.println s!"    - 四象限(正当促成/不正当促成/正当阻止/不正当阻止): 视为成就 = {CnLaw.Semantics.ConditionsFabricated.deemedFulfilled ⟨.precedent, some 100, some 100000, ⟨true, false, .promote⟩, 100⟩} / {CnLaw.Semantics.ConditionsFabricated.deemedFulfilled ⟨.precedent, some 100, some 100000, ⟨true, true, .promote⟩, 100⟩} / {CnLaw.Semantics.ConditionsFabricated.deemedFulfilled ⟨.subsequent, none, some 100000, ⟨true, false, .prevent⟩, 100⟩} / {CnLaw.Semantics.ConditionsFabricated.deemedFulfilled ⟨.subsequent, none, some 100000, ⟨true, true, .prevent⟩, 100⟩}"
  IO.println s!"    - 拟制适用(正当促成/不正当促成/正当阻止/不正当阻止): {CnLaw.Semantics.ConditionsFabricated.distortion ⟨.precedent, some 100, some 100000, ⟨true, false, .promote⟩, 100⟩} / {CnLaw.Semantics.ConditionsFabricated.distortion ⟨.precedent, some 100, some 100000, ⟨true, true, .promote⟩, 100⟩} / {CnLaw.Semantics.ConditionsFabricated.distortion ⟨.subsequent, none, some 100000, ⟨true, false, .prevent⟩, 100⟩} / {CnLaw.Semantics.ConditionsFabricated.distortion ⟨.subsequent, none, some 100000, ⟨true, true, .prevent⟩, 100⟩}"
  IO.println s!"    - 视为成就日(不正当阻止→拟制日100 / 不正当促成→none / 正当阻止→none): {repr (CnLaw.Semantics.ConditionsFabricated.deemedFulfillmentDay ⟨.subsequent, none, some 100000, ⟨true, true, .prevent⟩, 100⟩)} / {repr (CnLaw.Semantics.ConditionsFabricated.deemedFulfillmentDay ⟨.precedent, some 100, some 100000, ⟨true, true, .promote⟩, 100⟩)} / {repr (CnLaw.Semantics.ConditionsFabricated.deemedFulfillmentDay ⟨.subsequent, none, some 100000, ⟨true, false, .prevent⟩, 100⟩)}"
  IO.println s!"    - 效果切换(不正当阻止×生效/解除; 不正当促成×生效/解除): {CnLaw.Semantics.ConditionsFabricated.actEffective ⟨.precedent, none, some 500000, ⟨true, true, .prevent⟩, 100⟩} / {CnLaw.Semantics.ConditionsFabricated.actEffective ⟨.subsequent, none, some 500000, ⟨true, true, .prevent⟩, 100⟩} / {CnLaw.Semantics.ConditionsFabricated.actEffective ⟨.precedent, some 100, some 500000, ⟨true, true, .promote⟩, 100⟩} / {CnLaw.Semantics.ConditionsFabricated.actEffective ⟨.subsequent, some 100, some 500000, ⟨true, true, .promote⟩, 100⟩}"

end CnLaw.Semantics.ConditionsFabricated
