import Init

/-!
# CnLaw.Semantics.MandateTermination — 《民法典》第 933 条委托合同任意解除与损害赔偿语义建模及守恒证明

版本与口径：本模块依据《民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）合同编
第二十三章第九百三十三条（语料 `corpus/civil_code_contracts.md` 第 1569 行），对委托合同
任意解除权及无偿、有偿委托合同解除后的损害赔偿范围进行 Lean 4 正面核验。

计量口径：统一以分（fen）为货币计量单位（1 元 = 100 分）；对方直接损失与合同履行后可以获得的
利益均以 `Option Nat` 承载（`none` 表示未发生或未主张），不静默归零。条款编号以阿拉伯数字简称
指代语料汉字条号（如第 933 条指代第九百三十三条）。

1. **委托合同随时解除权**（第 933 条前段）：“委托人或者受托人可以随时解除委托合同。”无论
   解除方为委托人还是受托人，亦不论合同为无偿还是有偿，双方均享有随时解除权
   （`art933_both_parties_can_terminate_at_will`、`art933_party_symmetry`）。

2. **不可归责事由免责**（第 933 条中段）：“因解除合同造成对方损失的，除不可归责于该当事人的事由外，”
   解除系因不可归责于解除方的事由导致的，解除方对直接损失与合同履行后可以获得的利益均不负赔偿责任
   （`art933_non_attributable_exempts_all`）。

3. **无偿委托合同的赔偿范围与解除时间要件**（第 933 条后段）：“无偿委托合同的解除方应当赔偿因解除时间不当造成的直接损失，”
   无偿委托合同可归责解除时，以解除时间是否不当为两态要件：解除时间不当的，赔偿直接损失且不赔偿
   合同履行后可以获得的利益（`art933_gratuitous_improper_timing_direct_only`、
   `art933_gratuitous_never_pays_expectation`）；解除时间未不当的，不负赔偿责任
   （`art933_gratuitous_proper_timing_no_damages`）。具体算例：对方直接损失 50,000 元、履行利益
   30,000 元时，无偿委托解除时间得当赔 0 元、解除时间不当赔 50,000 元（不赔履行利益），不可归责时赔
   0 元（`art933_gratuitous_timing_concrete`）。

4. **有偿委托合同的赔偿范围**（第 933 条末段）：“有偿委托合同的解除方应当赔偿对方的直接损失和合同履行后可以获得的利益。”
   有偿委托合同可归责解除时，不以解除时间不当为前提，解除方应当赔偿直接损失及合同履行后可以获得的
   利益（`art933_paid_compensates_direct_and_expectation`、`art933_paid_independent_of_improper_timing`）。
   具体算例：同案直接损失 50,000 元、履行利益 30,000 元下，有偿委托不论解除时间是否不当均须赔偿
   80,000 元（比无偿委托多赔 30,000 元履行利益），不可归责时赔 0 元，履行利益为 `none` 时仅赔
   50,000 元（`art933_paid_vs_gratuitous_concrete`）。

5. **损失分担守恒与有偿无偿比较**（第 933 条）：解除方应赔偿数额与对方自行承担数额之和恒等于
   对方主张的总损失（`art933_loss_allocation_conserved`）；同案情形下，有偿委托合同的赔偿数额
   不低于无偿委托合同（`art933_paid_ge_gratuitous`），可归责且解除时间不当时两者差额恰等于合同
   履行后可以获得的利益（`art933_paid_vs_gratuitous_gap`）。

建模边界：本模块不建模不可归责事由的个案事实认定、无偿委托中解除时间是否不当的个案裁量、直接损失
与合同履行后可以获得的利益的举证与数额核算、可预见性规则（第 584 条）及减损规则（第 591 条）的
扣减、以及商事委托或特别约定限制任意解除权的司法裁判路径——上述裁量事实由审理者认定。本模块与既有
`CnLaw/Semantics/CivilCommercial/Contracts/Termination.lean`（第 562–566 条合同解除一般规则）
分工互补，专就第 933 条委托合同任意解除与赔偿范围作正面核验。
-/

namespace CnLaw.Semantics.MandateTermination

/-! ## 一、委托合同解除案件结构与赔偿计算（第 933 条） -/

/-- 第 933 条解除主体：“委托人或者受托人可以随时解除委托合同。” -/
inductive MandateParty where
  | principal
  | agent
  deriving Repr, DecidableEq

/-- 第 933 条委托合同类型：无偿委托合同与有偿委托合同。 -/
inductive MandateKind where
  | gratuitous
  | paid
  deriving Repr, DecidableEq

/-- 第 933 条委托合同解除案件输入：解除方、合同有偿性、是否属不可归责于解除方的事由、
解除时间是否不当、对方直接损失（分）及合同履行后可以获得的利益（分）。 -/
structure MandateTerminationCase where
  terminatingParty : MandateParty
  kind : MandateKind
  nonAttributableCause : Bool
  improperTiming : Bool
  directLossFen : Option Nat
  expectationProfitFen : Option Nat
  deriving Repr, DecidableEq

/-- 委托合同随时解除权（第 933 条）：“委托人或者受托人可以随时解除委托合同。” -/
def canTerminateAtWill (_c : MandateTerminationCase) : Bool := true

/-- 直接损失赔偿判定（第 933 条）：“因解除合同造成对方损失的，除不可归责于该当事人的事由外，无偿委托合同的解除方应当赔偿因解除时间不当造成的直接损失，有偿委托合同的解除方应当赔偿对方的直接损失和合同履行后可以获得的利益。” -/
def directLossCompensable (c : MandateTerminationCase) : Option Nat :=
  if c.nonAttributableCause then
    none
  else
    match c.kind with
    | .gratuitous => if c.improperTiming then c.directLossFen else none
    | .paid => c.directLossFen

/-- 合同履行后可以获得的利益赔偿判定（第 933 条）：仅在有偿委托合同且非不可归责于解除方的事由时赔偿；
无偿委托合同一律不赔偿。 -/
def expectationProfitCompensable (c : MandateTerminationCase) : Option Nat :=
  if c.nonAttributableCause then
    none
  else
    match c.kind with
    | .gratuitous => none
    | .paid => c.expectationProfitFen

/-- 解除方应赔偿总额（分）：应赔直接损失与应赔履行利益之和。 -/
def totalDamagesFen (c : MandateTerminationCase) : Nat :=
  (directLossCompensable c).getD 0 + (expectationProfitCompensable c).getD 0

/-- 对方主张的总损失（分）：直接损失与合同履行后可以获得的利益之和。 -/
def totalClaimedLossFen (c : MandateTerminationCase) : Nat :=
  c.directLossFen.getD 0 + c.expectationProfitFen.getD 0

/-- 对方未获赔偿而自行承担的损失（分）。 -/
def uncompensatedLossFen (c : MandateTerminationCase) : Nat :=
  (c.directLossFen.getD 0 - (directLossCompensable c).getD 0) +
  (c.expectationProfitFen.getD 0 - (expectationProfitCompensable c).getD 0)

/-! ## 二、随时解除权与不可归责免责（第 933 条前段、中段） -/

/-- 随时解除权（第 933 条）：委托人与受托人均可随时解除委托合同，不因有偿或无偿而异。 -/
theorem art933_both_parties_can_terminate_at_will (c : MandateTerminationCase) :
    canTerminateAtWill c = true := by
  rfl

/-- 双方地位对称（第 933 条）：委托人解除与受托人解除适用同一赔偿范围计算规则。 -/
theorem art933_party_symmetry (c : MandateTerminationCase) (p : MandateParty) :
    totalDamagesFen { c with terminatingParty := p } = totalDamagesFen c := by
  cases c <;> simp [totalDamagesFen, directLossCompensable, expectationProfitCompensable]

/-- 不可归责事由免责（第 933 条）：因不可归责于解除方的事由解除合同的，直接损失与履行利益赔偿均为
`none`，总赔偿额为 0。 -/
theorem art933_non_attributable_exempts_all (c : MandateTerminationCase)
    (h : c.nonAttributableCause = true) :
    directLossCompensable c = none ∧
    expectationProfitCompensable c = none ∧
    totalDamagesFen c = 0 := by
  simp [directLossCompensable, expectationProfitCompensable, totalDamagesFen, h]

/-! ## 三、无偿委托合同与有偿委托合同的赔偿范围（第 933 条后段） -/

/-- 无偿委托解除时间得当免赔（第 933 条）：无偿委托合同解除时间未不当的，解除方不负赔偿责任。 -/
theorem art933_gratuitous_proper_timing_no_damages (c : MandateTerminationCase)
    (hk : c.kind = .gratuitous) (ht : c.improperTiming = false) :
    directLossCompensable c = none ∧
    expectationProfitCompensable c = none ∧
    totalDamagesFen c = 0 := by
  cases hna : c.nonAttributableCause <;>
    simp [directLossCompensable, expectationProfitCompensable, totalDamagesFen, hk, ht, hna]

/-- 无偿委托解除时间不当仅赔直接损失（第 933 条）：无偿委托合同可归责且解除时间不当的，赔偿直接损失，
不赔偿履行利益。 -/
theorem art933_gratuitous_improper_timing_direct_only (c : MandateTerminationCase)
    (hk : c.kind = .gratuitous) (hna : c.nonAttributableCause = false)
    (ht : c.improperTiming = true) :
    directLossCompensable c = c.directLossFen ∧
    expectationProfitCompensable c = none ∧
    totalDamagesFen c = c.directLossFen.getD 0 := by
  simp [directLossCompensable, expectationProfitCompensable, totalDamagesFen, hk, hna, ht]

/-- 无偿委托永不赔偿履行利益（第 933 条）：无偿委托合同在任何情形下均不赔偿合同履行后可以获得的利益。 -/
theorem art933_gratuitous_never_pays_expectation (c : MandateTerminationCase)
    (hk : c.kind = .gratuitous) :
    expectationProfitCompensable c = none := by
  cases hna : c.nonAttributableCause <;> simp [expectationProfitCompensable, hk, hna]

/-- 有偿委托赔偿直接损失与履行利益（第 933 条）：有偿委托合同可归责解除的，赔偿直接损失和合同履行后
可以获得的利益。 -/
theorem art933_paid_compensates_direct_and_expectation (c : MandateTerminationCase)
    (hk : c.kind = .paid) (hna : c.nonAttributableCause = false) :
    directLossCompensable c = c.directLossFen ∧
    expectationProfitCompensable c = c.expectationProfitFen ∧
    totalDamagesFen c = c.directLossFen.getD 0 + c.expectationProfitFen.getD 0 := by
  simp [directLossCompensable, expectationProfitCompensable, totalDamagesFen, hk, hna]

/-- 有偿委托赔偿不以解除时间不当为要件（第 933 条）：有偿委托合同解除方的赔偿范围不因解除时间是否不当
而发生变化。 -/
theorem art933_paid_independent_of_improper_timing (c : MandateTerminationCase)
    (hk : c.kind = .paid) (b : Bool) :
    totalDamagesFen { c with improperTiming := b } = totalDamagesFen c := by
  cases hna : c.nonAttributableCause <;>
    simp [totalDamagesFen, directLossCompensable, expectationProfitCompensable, hk, hna]

/-! ## 四、缺失损失分支（`Option Nat` 的 `none` 显式覆盖） -/

/-- 直接损失缺失（`none`）：对方未发生或未主张直接损失时，应赔直接损失恒为 `none`。 -/
theorem art933_none_direct_loss_zero (c : MandateTerminationCase)
    (hd : c.directLossFen = none) :
    directLossCompensable c = none := by
  cases hna : c.nonAttributableCause <;> cases hk : c.kind <;> cases ht : c.improperTiming <;>
    simp [directLossCompensable, hna, hk, ht, hd]

/-- 有偿委托履行利益缺失（`none`）：有偿委托可归责解除但履行利益为 `none` 时，总赔偿额仅等于直接损失。 -/
theorem art933_none_expectation_paid_direct_only (c : MandateTerminationCase)
    (hk : c.kind = .paid) (hna : c.nonAttributableCause = false)
    (he : c.expectationProfitFen = none) :
    expectationProfitCompensable c = none ∧
    totalDamagesFen c = c.directLossFen.getD 0 := by
  simp [directLossCompensable, expectationProfitCompensable, totalDamagesFen, hk, hna, he]

/-- 双项损失均缺失（`none`）：直接损失与履行利益均为 `none` 时，总赔偿额恒为 0。 -/
theorem art933_both_none_zero_damages (c : MandateTerminationCase)
    (hd : c.directLossFen = none) (he : c.expectationProfitFen = none) :
    totalDamagesFen c = 0 := by
  cases hna : c.nonAttributableCause <;> cases hk : c.kind <;> cases ht : c.improperTiming <;>
    simp [totalDamagesFen, directLossCompensable, expectationProfitCompensable, hna, hk, ht, hd, he]

/-! ## 五、损失分担守恒与有偿无偿比较不变量 -/

/-- 损失分担守恒（第 933 条）：解除方应赔偿数额与对方自行承担数额之和恒等于对方主张的总损失。 -/
theorem art933_loss_allocation_conserved (c : MandateTerminationCase) :
    totalDamagesFen c + uncompensatedLossFen c = totalClaimedLossFen c := by
  cases hna : c.nonAttributableCause <;> cases hk : c.kind <;> cases ht : c.improperTiming <;>
    simp [totalDamagesFen, uncompensatedLossFen, totalClaimedLossFen,
      directLossCompensable, expectationProfitCompensable, hna, hk, ht] <;> omega

/-- 有偿赔偿不低于无偿（第 933 条）：其余事实相同时，有偿委托合同解除方的赔偿总额不低于无偿委托合同。 -/
theorem art933_paid_ge_gratuitous (c : MandateTerminationCase) :
    totalDamagesFen { c with kind := .gratuitous } ≤ totalDamagesFen { c with kind := .paid } := by
  cases c with
  | mk p k na it dl ep =>
    cases na <;> cases it <;>
      simp [totalDamagesFen, directLossCompensable, expectationProfitCompensable]

/-- 有偿与无偿赔偿差额（第 933 条）：可归责且解除时间不当时，有偿委托与无偿委托的赔偿差额恰等于
合同履行后可以获得的利益。 -/
theorem art933_paid_vs_gratuitous_gap (c : MandateTerminationCase)
    (hna : c.nonAttributableCause = false) (ht : c.improperTiming = true) :
    totalDamagesFen { c with kind := .paid } =
      totalDamagesFen { c with kind := .gratuitous } + c.expectationProfitFen.getD 0 := by
  simp [totalDamagesFen, directLossCompensable, expectationProfitCompensable, hna, ht]

/-! ## 六、具体算例（`decide` 零公理核验） -/

/-- 无偿委托解除具体算例（第 933 条）：直接损失 50,000 元（5,000,000 分）、履行利益 30,000 元
（3,000,000 分），解除时间得当赔 0 元、解除时间不当赔 50,000 元且不赔履行利益、不可归责时赔 0 元。 -/
theorem art933_gratuitous_timing_concrete :
    let base : MandateTerminationCase :=
      { terminatingParty := .principal
        kind := .gratuitous
        nonAttributableCause := false
        improperTiming := false
        directLossFen := some 5000000
        expectationProfitFen := some 3000000 }
    totalDamagesFen base = 0 ∧
    totalDamagesFen { base with improperTiming := true } = 5000000 ∧
    expectationProfitCompensable { base with improperTiming := true } = none ∧
    totalDamagesFen { base with improperTiming := true, nonAttributableCause := true } = 0 := by
  decide

/-- 有偿委托与无偿委托对比具体算例（第 933 条）：直接损失 50,000 元、履行利益 30,000 元，
有偿委托不论解除时间是否不当均赔 80,000 元（8,000,000 分），不可归责时赔 0 元，履行利益为 `none`
时仅赔 50,000 元。 -/
theorem art933_paid_vs_gratuitous_concrete :
    let paidProper : MandateTerminationCase :=
      { terminatingParty := .agent
        kind := .paid
        nonAttributableCause := false
        improperTiming := false
        directLossFen := some 5000000
        expectationProfitFen := some 3000000 }
    totalDamagesFen paidProper = 8000000 ∧
    totalDamagesFen { paidProper with improperTiming := true } = 8000000 ∧
    totalDamagesFen { paidProper with nonAttributableCause := true } = 0 ∧
    totalDamagesFen { paidProper with expectationProfitFen := none } = 5000000 := by
  decide

/-- Main.lean 演示输出入口：第 933 条无偿与有偿委托合同解除赔偿具体算例演示。 -/
def demoOutput : IO Unit := do
  let gProper : MandateTerminationCase :=
    { terminatingParty := .principal, kind := .gratuitous, nonAttributableCause := false,
      improperTiming := false, directLossFen := some 5000000, expectationProfitFen := some 3000000 }
  let gImproper : MandateTerminationCase := { gProper with improperTiming := true }
  let pProper : MandateTerminationCase := { gProper with kind := .paid }
  let pNonAttr : MandateTerminationCase := { pProper with nonAttributableCause := true }
  IO.println ""
  IO.println "《民法典》第933条委托合同任意解除权与损害赔偿"
  IO.println s!"    - 无偿委托(直接损失50,000元/履行利益30,000元): 时间得当={totalDamagesFen gProper}分 / 时间不当={totalDamagesFen gImproper}分"
  IO.println s!"    - 有偿委托(同案口径): 可归责解除={totalDamagesFen pProper}分 / 不可归责解除={totalDamagesFen pNonAttr}分"

end CnLaw.Semantics.MandateTermination
