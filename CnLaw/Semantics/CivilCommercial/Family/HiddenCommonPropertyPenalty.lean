import Init

/-!
# CnLaw.Semantics.HiddenCommonPropertyPenalty — 《民法典》第 1092 条侵占夫妻共同财产分割惩罚与离婚后再次分割语义建模与守恒证明

版本与口径：本模块依据《民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）婚姻家庭编
第一千零九十二条（语料 `corpus/civil_code_family.md` 第 249 行），对六类侵占夫妻共同财产行为、
离婚分割时的少分或者不分规则、夫妻共同财产分值守恒以及离婚后发现上述行为请求再次分割的诉权要件
进行 Lean 4 正面核验。语料汉字条号在本模块注释中以阿拉伯数字第 1092 条简称指代。

计量口径：统一以分（fen）为货币计量单位（1 元 = 100 分）；日期以日序号自然数表示；
离婚后发现日期与发现的涉及共同财产数额均以 `Option Nat` 承载（`none` 表示尚未发现或尚未查明具体数额，
不静默归零）。

1. **六类法定侵占行为清单与计数守恒**（第 1092 条）：“夫妻一方隐藏、转移、变卖、毁损、挥霍夫妻共同财产，
   或者伪造夫妻共同债务企图侵占另一方财产的，在离婚分割夫妻共同财产时，对该方可以少分或者不分。”
   经证明六类行为编号一一对应且互不重叠（`art1092_six_misconducts_conserved`、
   `art1092_misconduct_index_injective`）；任意案件中已实施项数与未实施项数之和恒等于 6
   （`art1092_misconduct_partition_conserved`），构成上述行为当且仅当已实施项数大于 0
   （`art1092_has_misconduct_iff_count_pos`）。

2. **少分或者不分与夫妻共同财产总额守恒**（第 1092 条）：无论是否适用少分或者不分，无过错方分得数额
   与过错方分得数额之和恒等于夫妻共同财产总额（`art1092_division_fen_conserved`），且过错方分得数额
   恒不超过均分基准的一半（`art1092_fault_share_le_half`）。不存在六类行为时，不适用惩罚而保持均分基准
   （`art1092_no_misconduct_equal_baseline`）；存在六类行为时，适用不分则过错方分得 0 分、另一方分得全部
   （`art1092_zero_share_gives_all_to_innocent`），适用少分且指定数额严格低于均分基准时，过错方分得数额
   严格少于均分基准（`art1092_reduced_share_strictly_less_than_half`）。

3. **离婚后发现的再次分割诉权**（第 1092 条）：“离婚后，另一方发现有上述行为的，可以向人民法院提起诉讼，
   请求再次分割夫妻共同财产。”以 `Option Nat` 表示发现日：尚未发现（`none`）时不成立
   （`art1092_redivision_none_discovery_bars_suit`），发现日早于或等于离婚日（非离婚后发现）时不成立
   （`art1092_redivision_not_after_divorce_bars_suit`），不存在六类行为时不成立
   （`art1092_redivision_no_misconduct_bars_suit`）；再次分割诉权成立的充要条件为离婚后发现且存在六类行为之一
   （`art1092_redivision_iff`）。

4. **具体算例**（第 1092 条）：以 1,000,000 元（100,000,000 分）夫妻共同财产为例，无侵占行为时均分
   各得 500,000 元；一方隐藏共同财产适用少分（过错方得 200,000 元）时另一方得 800,000 元，适用不分时
   另一方得 1,000,000 元、过错方得 0 元，总额始终守恒（`art1092_division_penalty_concrete`）。离婚日为
   第 100 日时，未发现（`none`）或第 100 日当日发现不触发离婚后再次分割，第 101 日（离婚后次日）发现对方
   伪造夫妻共同债务则可提起再次分割之诉（`art1092_post_divorce_redivision_concrete`）。

建模边界：本模块不建模隐藏、转移、变卖、毁损、挥霍与伪造夫妻共同债务的个案事实认定及“企图侵占”主观要件
证明，不建模少分的具体比例裁量（由审理者依案情在均分基准以下确定），不建模离婚后请求再次分割的三年
诉讼时效（见婚姻家庭编解释（一）第 84 条及《民法典》第 188 条），亦不建模一般离婚财产分割照顾子女、
女方和无过错方权益的综合裁量（第 1087 条）——上述裁量事实由审理者认定。与既有 `SpousalProperty.lean`
（第 1062、1063、1065 条夫妻财产归属）、`SpousalJointDebt.lean`（第 1064 条对外共同债务认定）、
`DivorceRegistration.lean`、`DivorceCoolingOff.lean`、`DivorceLitigation.lean` 以及同批
`DivorceDamagesList`（第 1091 条离婚损害赔偿）条文不重叠、分工互补。
-/

namespace CnLaw.Semantics.HiddenCommonPropertyPenalty

/-! ## 一、六类侵占夫妻共同财产行为清单（第 1092 条） -/

/-- 第 1092 条：“夫妻一方隐藏、转移、变卖、毁损、挥霍夫妻共同财产，或者伪造夫妻共同债务企图侵占另一方财产的”
六类法定行为枚举。 -/
inductive PropertyMisconduct where
  | conceal
  | transfer
  | sellOff
  | destroy
  | squander
  | fabricateJointDebt
  deriving Repr, DecidableEq

/-- 第 1092 条：六类法定行为对应的序号（1 至 6）。 -/
def misconductIndex (m : PropertyMisconduct) : Nat :=
  match m with
  | .conceal => 1
  | .transfer => 2
  | .sellOff => 3
  | .destroy => 4
  | .squander => 5
  | .fabricateJointDebt => 6

/-- 第 1092 条：六类法定行为的完整列表。 -/
def allPropertyMisconducts : List PropertyMisconduct :=
  [ .conceal
  , .transfer
  , .sellOff
  , .destroy
  , .squander
  , .fabricateJointDebt
  ]

/-- 第 1092 条：六类法定行为序号覆盖 1 至 6 且总数为 6。 -/
theorem art1092_six_misconducts_conserved :
    allPropertyMisconducts.length = 6 ∧
    allPropertyMisconducts.map misconductIndex = [1, 2, 3, 4, 5, 6] := by
  decide

/-- 第 1092 条：六类法定行为彼此互斥，不同行为对应不同序号。 -/
theorem art1092_misconduct_index_injective (m1 m2 : PropertyMisconduct)
    (h : misconductIndex m1 = misconductIndex m2) : m1 = m2 := by
  cases m1 <;> cases m2 <;> simp [misconductIndex] at h ⊢

/-! ## 二、行为成立状态与计数守恒（第 1092 条） -/

/-- 第 1092 条：一方在六类侵占行为上的成立状态。 -/
structure MisconductProfile where
  conceal : Bool
  transfer : Bool
  sellOff : Bool
  destroy : Bool
  squander : Bool
  fabricateJointDebt : Bool
  deriving Repr, DecidableEq

/-- 第 1092 条：六类侵占行为均未实施的基准状态。 -/
def cleanMisconductProfile : MisconductProfile :=
  { conceal := false
  , transfer := false
  , sellOff := false
  , destroy := false
  , squander := false
  , fabricateJointDebt := false
  }

/-- 第 1092 条：仅实施单一侵占行为的状态。 -/
def singleMisconductProfile (m : PropertyMisconduct) : MisconductProfile :=
  match m with
  | .conceal => { cleanMisconductProfile with conceal := true }
  | .transfer => { cleanMisconductProfile with transfer := true }
  | .sellOff => { cleanMisconductProfile with sellOff := true }
  | .destroy => { cleanMisconductProfile with destroy := true }
  | .squander => { cleanMisconductProfile with squander := true }
  | .fabricateJointDebt => { cleanMisconductProfile with fabricateJointDebt := true }

/-- 第 1092 条：判定一方是否实施六类侵占夫妻共同财产行为之一。 -/
def hasPropertyMisconduct (p : MisconductProfile) : Bool :=
  p.conceal || p.transfer || p.sellOff || p.destroy || p.squander || p.fabricateJointDebt

/-- 辅助计数：将单项成立状态转为 1 或 0。 -/
def flagToNat (b : Bool) : Nat :=
  if b then 1 else 0

/-- 第 1092 条：已实施的侵占行为项数（0 至 6）。 -/
def misconductCount (p : MisconductProfile) : Nat :=
  flagToNat p.conceal + flagToNat p.transfer + flagToNat p.sellOff +
    flagToNat p.destroy + flagToNat p.squander + flagToNat p.fabricateJointDebt

/-- 第 1092 条：未实施的侵占行为项数（0 至 6）。 -/
def nonMisconductCount (p : MisconductProfile) : Nat :=
  flagToNat (!p.conceal) + flagToNat (!p.transfer) + flagToNat (!p.sellOff) +
    flagToNat (!p.destroy) + flagToNat (!p.squander) + flagToNat (!p.fabricateJointDebt)

/-- 第 1092 条守恒定理：任意行为状态下，已实施项数与未实施项数之和恒等于 6。 -/
theorem art1092_misconduct_partition_conserved (p : MisconductProfile) :
    misconductCount p + nonMisconductCount p = 6 := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := p
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> rfl

/-- 第 1092 条：存在六类侵占行为之一，当且仅当已实施项数大于 0。 -/
theorem art1092_has_misconduct_iff_count_pos (p : MisconductProfile) :
    hasPropertyMisconduct p = true ↔ 0 < misconductCount p := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := p
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> decide

/-! ## 三、离婚分割时的少分或者不分与总额守恒（第 1092 条前段） -/

/-- 第 1092 条：离婚分割时的处分方式——不适用惩罚（保持均分基准）、少分（指定过错方分得数额，单位：分）、
或不分（过错方分得 0 分）。 -/
inductive PenaltyChoice where
  | noneApplied
  | reducedShare (faultShareFen : Nat)
  | zeroShare
  deriving Repr, DecidableEq

/-- 第 1092 条：夫妻共同财产分割结果（单位：分）。 -/
structure DivisionAllocation where
  innocentShareFen : Nat
  faultShareFen : Nat
  deriving Repr, DecidableEq

/-- 第 1092 条对比基准：无侵占行为时的均分基准（奇数分时余 1 分归另一方，保证两份额之和等于总额）。 -/
def equalBaselineAllocation (totalFen : Nat) : DivisionAllocation :=
  { innocentShareFen := totalFen - totalFen / 2
  , faultShareFen := totalFen / 2
  }

/-- 《民法典》第 1092 条前段：“在离婚分割夫妻共同财产时，对该方可以少分或者不分。”
未实施六类行为时维持均分基准；实施六类行为之一时，依处分方式保持均分、少分（以均分基准为上限）或不分（归零），
另一方分得余额。 -/
def computeDivision (totalFen : Nat) (p : MisconductProfile)
    (choice : PenaltyChoice) : DivisionAllocation :=
  if hasPropertyMisconduct p then
    match choice with
    | .noneApplied => equalBaselineAllocation totalFen
    | .reducedShare k =>
        let faultAward := min k (totalFen / 2)
        { innocentShareFen := totalFen - faultAward
        , faultShareFen := faultAward
        }
    | .zeroShare =>
        { innocentShareFen := totalFen
        , faultShareFen := 0
        }
  else
    equalBaselineAllocation totalFen

/-- 第 1092 条核心守恒定理：无论是否实施侵占行为及采取何种分割处分，
无过错方份额与过错方份额之和恒等于夫妻共同财产总额（单位：分）。 -/
theorem art1092_division_fen_conserved (totalFen : Nat) (p : MisconductProfile)
    (choice : PenaltyChoice) :
    (computeDivision totalFen p choice).innocentShareFen +
      (computeDivision totalFen p choice).faultShareFen = totalFen := by
  cases h : hasPropertyMisconduct p with
  | false =>
      simp [computeDivision, equalBaselineAllocation, h]
      omega
  | true =>
      cases choice with
      | noneApplied =>
          simp [computeDivision, equalBaselineAllocation, h]
          omega
      | reducedShare k =>
          simp [computeDivision, h]
          omega
      | zeroShare =>
          simp [computeDivision, h]

/-- 第 1092 条份额上界：过错方在离婚分割中分得的数额恒不超过均分基准（`totalFen / 2`）。 -/
theorem art1092_fault_share_le_half (totalFen : Nat) (p : MisconductProfile)
    (choice : PenaltyChoice) :
    (computeDivision totalFen p choice).faultShareFen ≤ totalFen / 2 := by
  cases h : hasPropertyMisconduct p with
  | false =>
      simp [computeDivision, equalBaselineAllocation, h]
  | true =>
      cases choice with
      | noneApplied =>
          simp [computeDivision, equalBaselineAllocation, h]
      | reducedShare k =>
          simp [computeDivision, h]
          omega
      | zeroShare =>
          simp [computeDivision, h]

/-- 第 1092 条：不存在六类侵占行为时，不适用少分或者不分惩罚，分割结果恒等于均分基准。 -/
theorem art1092_no_misconduct_equal_baseline (totalFen : Nat) (p : MisconductProfile)
    (choice : PenaltyChoice) (h : hasPropertyMisconduct p = false) :
    computeDivision totalFen p choice = equalBaselineAllocation totalFen := by
  simp [computeDivision, h]

/-- 第 1092 条：存在六类侵占行为之一且适用不分时，过错方分得 0 分、另一方分得全部夫妻共同财产。 -/
theorem art1092_zero_share_gives_all_to_innocent (totalFen : Nat) (p : MisconductProfile)
    (h : hasPropertyMisconduct p = true) :
    computeDivision totalFen p .zeroShare =
      { innocentShareFen := totalFen, faultShareFen := 0 } := by
  simp [computeDivision, h]

/-- 第 1092 条：存在六类侵占行为之一且适用少分（指定数额严格低于均分基准）时，
过错方分得数额等于指定数额且严格少于均分基准。 -/
theorem art1092_reduced_share_strictly_less_than_half (totalFen k : Nat)
    (p : MisconductProfile) (h : hasPropertyMisconduct p = true) (hk : k < totalFen / 2) :
    (computeDivision totalFen p (.reducedShare k)).faultShareFen = k ∧
    (computeDivision totalFen p (.reducedShare k)).faultShareFen < totalFen / 2 := by
  simp only [computeDivision, h, ↓reduceIte]
  constructor
  · omega
  · omega

/-! ## 四、离婚后发现上述行为请求再次分割的诉权（第 1092 条后段） -/

/-- 第 1092 条后段：离婚后再次分割案件输入——离婚日序号、另一方发现上述行为之日序号
（`Option Nat`，`none` 表示尚未发现）、发现的侵占行为组合，以及发现的涉及共同财产数额（单位：分，
`Option Nat`，`none` 表示尚未查明具体数额）。 -/
structure PostDivorceCase where
  divorceDay : Nat
  discoveryDay : Option Nat
  discoveredMisconduct : MisconductProfile
  discoveredPropertyFen : Option Nat
  deriving Repr, DecidableEq

/-- 《民法典》第 1092 条后段：“离婚后，另一方发现有上述行为的，可以向人民法院提起诉讼，
请求再次分割夫妻共同财产。”发现日须存在且严格晚于离婚日，同时须存在六类侵占行为之一。 -/
def canSueForRedivision (c : PostDivorceCase) : Bool :=
  match c.discoveryDay with
  | none => false
  | some d => decide (c.divorceDay < d) && hasPropertyMisconduct c.discoveredMisconduct

/-- 第 1092 条后段：再次分割诉权成立时保留已查明的涉及共同财产数额（未查明时保持 `none`）；
诉权不成立时返回 `none`。 -/
def redivisionTargetFen (c : PostDivorceCase) : Option Nat :=
  if canSueForRedivision c then c.discoveredPropertyFen else none

/-- 第 1092 条后段（`Option Nat` 未发现分支）：尚未发现上述行为（`discoveryDay = none`）时，
离婚后再次分割诉权不成立。 -/
theorem art1092_redivision_none_discovery_bars_suit (c : PostDivorceCase)
    (h : c.discoveryDay = none) :
    canSueForRedivision c = false := by
  simp [canSueForRedivision, h]

/-- 第 1092 条后段：发现日早于或等于离婚日（非离婚后发现）时，不触发离婚后再次分割诉权。 -/
theorem art1092_redivision_not_after_divorce_bars_suit (c : PostDivorceCase) (d : Nat)
    (hd : c.discoveryDay = some d) (hle : d ≤ c.divorceDay) :
    canSueForRedivision c = false := by
  have hnot : ¬(c.divorceDay < d) := by omega
  simp [canSueForRedivision, hd, hnot]

/-- 第 1092 条后段：即便离婚后发现线索，若不存在六类法定侵占行为之一，再次分割诉权仍不成立。 -/
theorem art1092_redivision_no_misconduct_bars_suit (c : PostDivorceCase)
    (h : hasPropertyMisconduct c.discoveredMisconduct = false) :
    canSueForRedivision c = false := by
  cases hd : c.discoveryDay with
  | none => simp [canSueForRedivision, hd]
  | some d => simp [canSueForRedivision, hd, h]

/-- 第 1092 条后段全称充要条件：离婚后再次分割诉权成立，当且仅当存在严格晚于离婚日的发现日
且存在六类法定侵占行为之一。 -/
theorem art1092_redivision_iff (c : PostDivorceCase) :
    canSueForRedivision c = true ↔
      ∃ d, c.discoveryDay = some d ∧ c.divorceDay < d ∧
        hasPropertyMisconduct c.discoveredMisconduct = true := by
  cases hd : c.discoveryDay with
  | none =>
      simp [canSueForRedivision, hd]
  | some d =>
      simp [canSueForRedivision, hd]

/-! ## 五、具体算例核验（第 1092 条） -/

/-- 第 1092 条具体算例（一）：以 1,000,000 元（100,000,000 分）夫妻共同财产为例，
无侵占行为时即便主张不分亦保持各得 500,000 元；隐藏共同财产适用少分（200,000 元）时另一方得 800,000 元；
六类行为任一成立且适用不分时，过错方得 0 元、另一方得 1,000,000 元。 -/
theorem art1092_division_penalty_concrete :
    computeDivision 100000000 cleanMisconductProfile .zeroShare =
      { innocentShareFen := 50000000, faultShareFen := 50000000 } ∧
    computeDivision 100000000 (singleMisconductProfile .conceal) (.reducedShare 20000000) =
      { innocentShareFen := 80000000, faultShareFen := 20000000 } ∧
    computeDivision 100000000 (singleMisconductProfile .transfer) .zeroShare =
      { innocentShareFen := 100000000, faultShareFen := 0 } ∧
    computeDivision 100000000 (singleMisconductProfile .sellOff) .zeroShare =
      { innocentShareFen := 100000000, faultShareFen := 0 } ∧
    computeDivision 100000000 (singleMisconductProfile .destroy) .zeroShare =
      { innocentShareFen := 100000000, faultShareFen := 0 } ∧
    computeDivision 100000000 (singleMisconductProfile .squander) .zeroShare =
      { innocentShareFen := 100000000, faultShareFen := 0 } ∧
    computeDivision 100000000 (singleMisconductProfile .fabricateJointDebt) .zeroShare =
      { innocentShareFen := 100000000, faultShareFen := 0 } := by
  decide

/-- 第 1092 条具体算例（二）：离婚日为第 100 日时，未发现（`none`）或第 100 日当日发现不触发离婚后
再次分割诉权；第 101 日（离婚后次日）发现伪造夫妻共同债务则诉权成立，且已查明 300,000 元
（30,000,000 分）时原样保留、未查明（`none`）时保持 `none`；第 101 日无六类行为时诉权不成立。 -/
theorem art1092_post_divorce_redivision_concrete :
    canSueForRedivision
      { divorceDay := 100
      , discoveryDay := none
      , discoveredMisconduct := singleMisconductProfile .fabricateJointDebt
      , discoveredPropertyFen := some 30000000
      } = false ∧
    canSueForRedivision
      { divorceDay := 100
      , discoveryDay := some 100
      , discoveredMisconduct := singleMisconductProfile .fabricateJointDebt
      , discoveredPropertyFen := some 30000000
      } = false ∧
    canSueForRedivision
      { divorceDay := 100
      , discoveryDay := some 101
      , discoveredMisconduct := singleMisconductProfile .fabricateJointDebt
      , discoveredPropertyFen := some 30000000
      } = true ∧
    redivisionTargetFen
      { divorceDay := 100
      , discoveryDay := some 101
      , discoveredMisconduct := singleMisconductProfile .fabricateJointDebt
      , discoveredPropertyFen := some 30000000
      } = some 30000000 ∧
    redivisionTargetFen
      { divorceDay := 100
      , discoveryDay := some 101
      , discoveredMisconduct := singleMisconductProfile .fabricateJointDebt
      , discoveredPropertyFen := none
      } = none ∧
    canSueForRedivision
      { divorceDay := 100
      , discoveryDay := some 101
      , discoveredMisconduct := cleanMisconductProfile
      , discoveredPropertyFen := some 30000000
      } = false := by
  decide

/-- Main.lean 演示输出入口：展示第 1092 条六类侵占行为的少分、不分守恒与离婚后再次分割诉权算例。 -/
def demoOutput : IO Unit := do
  let totalFen : Nat := 100000000
  let eqAlloc := computeDivision totalFen cleanMisconductProfile .zeroShare
  let redAlloc := computeDivision totalFen (singleMisconductProfile .conceal) (.reducedShare 20000000)
  let zeroAlloc := computeDivision totalFen (singleMisconductProfile .transfer) .zeroShare
  let suitValid : PostDivorceCase :=
    { divorceDay := 100
    , discoveryDay := some 101
    , discoveredMisconduct := singleMisconductProfile .fabricateJointDebt
    , discoveredPropertyFen := some 30000000
    }
  let suitSameDay : PostDivorceCase := { suitValid with discoveryDay := some 100 }
  let suitNone : PostDivorceCase := { suitValid with discoveryDay := none }
  IO.println ""
  IO.println "《民法典》第1092条侵占夫妻共同财产分割惩罚与离婚后再次分割"
  IO.println s!"    - 1000000元(100000000分)分割结果(无侵占/少分/不分): 无过错方={eqAlloc.innocentShareFen}/{redAlloc.innocentShareFen}/{zeroAlloc.innocentShareFen} 分, 过错方={eqAlloc.faultShareFen}/{redAlloc.faultShareFen}/{zeroAlloc.faultShareFen} 分"
  IO.println s!"    - 离婚日第100日再次分割诉权(第101日发现/第100日发现/未发现none): {repr (canSueForRedivision suitValid)} / {repr (canSueForRedivision suitSameDay)} / {repr (canSueForRedivision suitNone)}"

end CnLaw.Semantics.HiddenCommonPropertyPenalty
