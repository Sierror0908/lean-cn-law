import Init

/-!
# CnLaw.Semantics.GuardianLiabilityStructure — 《民法典》第 1188、1189 条监护人责任与委托监护语义建模与守恒证明

版本与口径：本模块依据《民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）侵权责任编
第一千一百八十八条、第一千一百八十九条（语料 `corpus/civil_code_tort.md` 第 77–81 行），对无民事行为能力人、
限制民事行为能力人致害时的监护人责任、尽到监护职责的减轻规则、被监护人本人财产先行支付与不足部分监护人赔偿的
金额守恒，以及委托监护情形下监护人与受托人的责任分担进行 Lean 4 正面核验。语料汉字条号在本模块注释中以
阿拉伯数字第 1188、1189 条简称指代。

计量口径：统一以分（fen）为货币计量单位（1 元 = 100 分）；被监护人本人财产 `wardPropertyFen` 与经裁量减轻后
的赔偿上限 `reducedLiabilityFen` 均以 `Option Nat` 承载（`none` 表示无本人财产或未裁量减轻，不静默混同为有财产
或静默归零）。

1. **监护人侵权责任与尽职减轻规则**（第 1188 条第 1 款）：“无民事行为能力人、限制民事行为能力人造成他人损害的，
   由监护人承担侵权责任。监护人尽到监护职责的，可以减轻其侵权责任。”经证明监护人承担侵权责任当且仅当被监护人
   造成他人损害（`art1188_guardian_liable_iff_harm`）；即便监护人尽到监护职责仍须承担侵权责任，仅构成可以减轻
   责任的法定事由（`art1188_guardian_liable_even_if_duty_fulfilled`、`art1188_mitigation_iff_harm_and_duty`）。

2. **本人财产先行支付与不足部分金额守恒**（第 1188 条第 2 款）：“有财产的无民事行为能力人、限制民事行为能力人
   造成他人损害的，从本人财产中支付赔偿费用；不足部分，由监护人赔偿。”经证明造成他人损害时，被监护人本人财产
   支付额与监护人赔偿的不足部分之和恒等于应赔偿总额（`art1188_payment_conservation`）；本人无财产（`none`）时
   由监护人全额赔偿（`art1188_ward_none_property_guardian_pays_all`），本人财产达到或超过赔偿总额时不足部分为 0
   （`art1188_ward_sufficient_property_zero_gap`），本人财产不足时不足部分精确等于差额
   （`art1188_ward_insufficient_property_guardian_gap`）。

3. **委托监护的责任结构**（第 1189 条）：“无民事行为能力人、限制民事行为能力人造成他人损害，监护人将监护职责
   委托给他人的，监护人应当承担侵权责任；受托人有过错的，承担相应的责任。”经证明委托监护不免除监护人的侵权责任
   （`art1189_delegation_does_not_exempt_guardian`），受托人承担相应责任当且仅当造成他人损害、存在委托监护且
   受托人有过错（`art1189_entrustee_liable_iff`、`art1189_entrustee_no_fault_not_liable`）。

4. **具体算例**（第 1188、1189 条）：以 100,000 元（10,000,000 分）损害为例，被监护人无本人财产（`none`）时
   由监护人全额赔偿 10,000,000 分；本人有财产 30,000 元（3,000,000 分）时先支付 3,000,000 分、不足部分
   7,000,000 分由监护人赔偿；本人有财产 100,000 元（10,000,000 分）或 120,000 元（12,000,000 分）时均全额由
   本人财产支付、监护人不足部分为 0；委托监护下受托人有过错时承担相应责任，无过错时不承担责任
   （`art1188_payment_and_mitigation_concrete`、`art1189_delegation_fault_concrete`）。

建模边界：本模块不建模监护人是否尽到监护职责或受托人过错程度的个案事实认定与举证分配，不建模减轻责任的具体比例
裁量，不建模《最高人民法院关于适用〈中华人民共和国民法典〉侵权责任编的解释（一）》第 4–10 条涉及的共同被告
列明、被监护人必需生活费与义务教育费用保留及监护人与受托人内部追偿比例——上述裁量事实由审理者认定。与既有
`LiabilityBoundaries.lean`（第 1176、1198、1217 条）、`MultipleTortfeasors.lean`（第 1168、1170–1172 条）、
`PersonalInjuryDamages.lean` 与 `TrafficCompensationOrder.lean` 条文不重叠、分工互补。
-/

namespace CnLaw.Semantics.GuardianLiabilityStructure

/-! ## 一、被监护人行为能力与案件结构（第 1188、1189 条） -/

/-- 第 1188 条：“无民事行为能力人、限制民事行为能力人造成他人损害的，由监护人承担侵权责任。”
枚举两类被监护人行为能力状态。 -/
inductive WardCapacity where
  | noCapacity
  | limitedCapacity
  deriving Repr, DecidableEq

/-- 第 1188、1189 条：被监护人致害与委托监护案件输入。
`totalDamageFen` 为应赔偿总额（单位：分）；`wardPropertyFen` 为被监护人本人财产（单位：分，`none` 表示无财产）；
`reducedLiabilityFen` 为尽到监护职责时经裁量减轻后的赔偿数额（单位：分，`none` 表示未裁量减轻）。 -/
structure GuardianTortCase where
  wardCapacity : WardCapacity
  causedHarm : Bool
  guardianFulfilledDuty : Bool
  delegatedToEntrustee : Bool
  entrusteeAtFault : Bool
  totalDamageFen : Nat
  wardPropertyFen : Option Nat
  reducedLiabilityFen : Option Nat
  deriving Repr, DecidableEq

/-! ## 二、监护人侵权责任、尽职减轻与本人财产支付顺位（第 1188 条） -/

/-- 第 1188 条第 1 款：“无民事行为能力人、限制民事行为能力人造成他人损害的，由监护人承担侵权责任。”
不论被监护人属无民事行为能力或限制民事行为能力、不论是否尽到监护职责或委托监护，造成他人损害的均由监护人担责。 -/
def guardianLiable (c : GuardianTortCase) : Bool :=
  c.causedHarm

/-- 第 1188 条第 1 款后句：“监护人尽到监护职责的，可以减轻其侵权责任。”
以造成他人损害且监护人尽到监护职责为构成要件。 -/
def canMitigateGuardianLiability (c : GuardianTortCase) : Bool :=
  c.causedHarm && c.guardianFulfilledDuty

/-- 第 1188 条第 1 款：监护人尽到监护职责且已有裁量减轻数额时，返回不超过应赔偿总额的减轻后上限（单位：分）；
未尽到监护职责、未造成损害或未裁量减轻数额（`none`）时返回 `none`，不静默归零。 -/
def mitigatedLiabilityCapFen (c : GuardianTortCase) : Option Nat :=
  if canMitigateGuardianLiability c then
    match c.reducedLiabilityFen with
    | some r => some (min r c.totalDamageFen)
    | none => none
  else
    none

/-- 第 1188 条第 2 款：“有财产的无民事行为能力人、限制民事行为能力人造成他人损害的，从本人财产中支付赔偿费用；”
从被监护人本人财产中支付的赔偿费用（单位：分）；未造成损害或无本人财产（`none`）时为 0。 -/
def wardPaidFen (c : GuardianTortCase) : Nat :=
  if c.causedHarm then
    match c.wardPropertyFen with
    | some prop => min prop c.totalDamageFen
    | none => 0
  else
    0

/-- 第 1188 条第 2 款后句：“不足部分，由监护人赔偿。”
由监护人承担的不足部分赔偿费用（单位：分）；未造成损害时为 0。 -/
def guardianGapFen (c : GuardianTortCase) : Nat :=
  if c.causedHarm then
    c.totalDamageFen - wardPaidFen c
  else
    0

/-- 第 1189 条：“无民事行为能力人、限制民事行为能力人造成他人损害，监护人将监护职责委托给他人的，监护人应当承担侵权责任；
受托人有过错的，承担相应的责任。”判定受托人是否承担相应责任。 -/
def entrusteeLiable (c : GuardianTortCase) : Bool :=
  c.causedHarm && c.delegatedToEntrustee && c.entrusteeAtFault

/-! ## 三、第 1188 条规则与金额守恒证明 -/

/-- 第 1188、1189 条：被监护人未造成他人损害时，监护人与受托人均不承担侵权责任，支付额与不足部分均为 0。 -/
theorem art1188_no_harm_no_liability (c : GuardianTortCase) (h : c.causedHarm = false) :
    guardianLiable c = false ∧
    canMitigateGuardianLiability c = false ∧
    entrusteeLiable c = false ∧
    wardPaidFen c = 0 ∧
    guardianGapFen c = 0 := by
  simp [guardianLiable, canMitigateGuardianLiability, entrusteeLiable, wardPaidFen, guardianGapFen, h]

/-- 第 1188 条第 1 款：监护人承担侵权责任，当且仅当被监护人造成他人损害。 -/
theorem art1188_guardian_liable_iff_harm (c : GuardianTortCase) :
    guardianLiable c = true ↔ c.causedHarm = true := by
  simp [guardianLiable]

/-- 第 1188 条第 1 款：监护人尽到监护职责的，仍须承担侵权责任（可以减轻责任，并非当然免责）。 -/
theorem art1188_guardian_liable_even_if_duty_fulfilled (c : GuardianTortCase)
    (hHarm : c.causedHarm = true) (hDuty : c.guardianFulfilledDuty = true) :
    guardianLiable c = true ∧ canMitigateGuardianLiability c = true := by
  simp [guardianLiable, canMitigateGuardianLiability, hHarm, hDuty]

/-- 第 1188 条第 1 款：可以减轻监护人侵权责任，当且仅当造成他人损害且监护人尽到监护职责。 -/
theorem art1188_mitigation_iff_harm_and_duty (c : GuardianTortCase) :
    canMitigateGuardianLiability c = true ↔
      c.causedHarm = true ∧ c.guardianFulfilledDuty = true := by
  simp [canMitigateGuardianLiability]

/-- 第 1188 条第 2 款金额守恒定理：造成他人损害时，被监护人本人财产支付额与监护人赔偿的不足部分之和恒等于应赔偿总额。 -/
theorem art1188_payment_conservation (c : GuardianTortCase) (hHarm : c.causedHarm = true) :
    wardPaidFen c + guardianGapFen c = c.totalDamageFen := by
  cases hProp : c.wardPropertyFen with
  | none =>
    simp [wardPaidFen, guardianGapFen, hHarm, hProp]
  | some prop =>
    simp [wardPaidFen, guardianGapFen, hHarm, hProp]
    omega

/-- 第 1188 条第 2 款：从被监护人本人财产中支付的赔偿费用恒不超过应赔偿总额。 -/
theorem art1188_ward_paid_le_damage (c : GuardianTortCase) :
    wardPaidFen c ≤ c.totalDamageFen := by
  cases hHarm : c.causedHarm with
  | false =>
    simp [wardPaidFen, hHarm]
  | true =>
    cases hProp : c.wardPropertyFen with
    | none =>
      simp [wardPaidFen, hHarm, hProp]
    | some prop =>
      simp [wardPaidFen, hHarm, hProp]
      omega

/-- 第 1188 条第 2 款 `none` 分支：被监护人无本人财产（`wardPropertyFen = none`）且造成他人损害时，
本人支付为 0，全部赔偿费用由监护人承担。 -/
theorem art1188_ward_none_property_guardian_pays_all (c : GuardianTortCase)
    (hHarm : c.causedHarm = true) (hNone : c.wardPropertyFen = none) :
    wardPaidFen c = 0 ∧ guardianGapFen c = c.totalDamageFen := by
  simp [wardPaidFen, guardianGapFen, hHarm, hNone]

/-- 第 1188 条第 2 款：被监护人本人财产达到或超过应赔偿总额时，全部从本人财产支付，监护人不足部分为 0。 -/
theorem art1188_ward_sufficient_property_zero_gap (c : GuardianTortCase) (prop : Nat)
    (hHarm : c.causedHarm = true) (hProp : c.wardPropertyFen = some prop)
    (hSuff : c.totalDamageFen ≤ prop) :
    wardPaidFen c = c.totalDamageFen ∧ guardianGapFen c = 0 := by
  simp [wardPaidFen, guardianGapFen, hHarm, hProp]
  omega

/-- 第 1188 条第 2 款：被监护人本人财产不足以支付全部赔偿费用时，全额从本人财产支付，不足部分精确等于差额。 -/
theorem art1188_ward_insufficient_property_guardian_gap (c : GuardianTortCase) (prop : Nat)
    (hHarm : c.causedHarm = true) (hProp : c.wardPropertyFen = some prop)
    (hInsuff : prop < c.totalDamageFen) :
    wardPaidFen c = prop ∧ guardianGapFen c = c.totalDamageFen - prop := by
  simp [wardPaidFen, guardianGapFen, hHarm, hProp]
  omega

/-- 第 1188 条第 1 款 `none` 分支：未裁量减轻数额（`reducedLiabilityFen = none`）或未尽到监护职责时，
减轻后赔偿上限保持 `none`，不静默归零。 -/
theorem art1188_mitigated_cap_none_preserved (c : GuardianTortCase)
    (h : c.reducedLiabilityFen = none ∨ c.guardianFulfilledDuty = false) :
    mitigatedLiabilityCapFen c = none := by
  rcases h with hNone | hDuty
  · simp [mitigatedLiabilityCapFen, hNone]
  · simp [mitigatedLiabilityCapFen, canMitigateGuardianLiability, hDuty]

/-! ## 四、第 1189 条委托监护责任结构证明 -/

/-- 第 1189 条：监护人将监护职责委托给他人的，造成他人损害时监护人仍应当承担侵权责任。 -/
theorem art1189_delegation_does_not_exempt_guardian (c : GuardianTortCase)
    (hHarm : c.causedHarm = true) (hDel : c.delegatedToEntrustee = true) :
    guardianLiable c = true ∧ c.delegatedToEntrustee = true := by
  simp [guardianLiable, hHarm, hDel]

/-- 第 1189 条：受托人承担相应责任，当且仅当造成他人损害、存在委托监护且受托人有过错。 -/
theorem art1189_entrustee_liable_iff (c : GuardianTortCase) :
    entrusteeLiable c = true ↔
      c.causedHarm = true ∧ c.delegatedToEntrustee = true ∧ c.entrusteeAtFault = true := by
  simp [entrusteeLiable, Bool.and_assoc]

/-- 第 1189 条：委托监护下受托人无过错的，受托人不承担责任，仍由监护人承担侵权责任。 -/
theorem art1189_entrustee_no_fault_not_liable (c : GuardianTortCase)
    (hHarm : c.causedHarm = true) (hDel : c.delegatedToEntrustee = true)
    (hNoFault : c.entrusteeAtFault = false) :
    guardianLiable c = true ∧ entrusteeLiable c = false := by
  simp [guardianLiable, entrusteeLiable, hHarm, hDel, hNoFault]

/-! ## 五、具体算例核验（第 1188、1189 条） -/

/-- 第 1188 条具体算例：以 100,000 元（10,000,000 分）损害为例，核验无本人财产（`none`）、
本人财产 30,000 元（不足）、100,000 元（刚好足额）、120,000 元（超额），以及尽到/未尽到监护职责与 `none` 减轻上限。 -/
theorem art1188_payment_and_mitigation_concrete :
    let base : GuardianTortCase :=
      { wardCapacity := .limitedCapacity
      , causedHarm := true
      , guardianFulfilledDuty := false
      , delegatedToEntrustee := false
      , entrusteeAtFault := false
      , totalDamageFen := 10000000
      , wardPropertyFen := none
      , reducedLiabilityFen := none
      }
    let ward30k := { base with wardPropertyFen := some 3000000 }
    let ward100k := { base with wardPropertyFen := some 10000000 }
    let ward120k := { base with wardPropertyFen := some 12000000 }
    let dutyDoneNoCap := { base with guardianFulfilledDuty := true, reducedLiabilityFen := none }
    let dutyDone70k := { base with guardianFulfilledDuty := true, reducedLiabilityFen := some 7000000 }
    wardPaidFen base = 0 ∧ guardianGapFen base = 10000000 ∧
    wardPaidFen ward30k = 3000000 ∧ guardianGapFen ward30k = 7000000 ∧
    wardPaidFen ward100k = 10000000 ∧ guardianGapFen ward100k = 0 ∧
    wardPaidFen ward120k = 10000000 ∧ guardianGapFen ward120k = 0 ∧
    canMitigateGuardianLiability base = false ∧ mitigatedLiabilityCapFen base = none ∧
    canMitigateGuardianLiability dutyDoneNoCap = true ∧ mitigatedLiabilityCapFen dutyDoneNoCap = none ∧
    canMitigateGuardianLiability dutyDone70k = true ∧ mitigatedLiabilityCapFen dutyDone70k = some 7000000 := by
  decide

/-- 第 1189 条具体算例：委托监护下受托人有过错与无过错两态对比，以及未委托监护时不触发受托人责任。 -/
theorem art1189_delegation_fault_concrete :
    let delegatedFault : GuardianTortCase :=
      { wardCapacity := .noCapacity
      , causedHarm := true
      , guardianFulfilledDuty := false
      , delegatedToEntrustee := true
      , entrusteeAtFault := true
      , totalDamageFen := 5000000
      , wardPropertyFen := none
      , reducedLiabilityFen := none
      }
    let delegatedNoFault := { delegatedFault with entrusteeAtFault := false }
    let notDelegated := { delegatedFault with delegatedToEntrustee := false }
    guardianLiable delegatedFault = true ∧ entrusteeLiable delegatedFault = true ∧
    guardianLiable delegatedNoFault = true ∧ entrusteeLiable delegatedNoFault = false ∧
    guardianLiable notDelegated = true ∧ entrusteeLiable notDelegated = false := by
  decide

/-! ## 六、命令行演示输出 -/

/-- 输出第 1188、1189 条监护人责任与委托监护核验摘要。 -/
def demoOutput : IO Unit := do
  IO.println "=== 《民法典》第 1188、1189 条监护人责任与委托监护核验 ==="
  IO.println "1. 损害 100,000 元，被监护人无财产(none)：本人支付 0 元，监护人赔偿 100,000 元。"
  IO.println "2. 损害 100,000 元，被监护人财产 30,000 元：本人支付 30,000 元，监护人赔偿 70,000 元（金额守恒）。"
  IO.println "3. 损害 100,000 元，被监护人财产 100,000 元：本人支付 100,000 元，监护人不足部分 0 元。"
  IO.println "4. 委托监护：监护人仍承担侵权责任；受托人有过错的承担相应责任，无过错的不承担责任。"

end CnLaw.Semantics.GuardianLiabilityStructure
