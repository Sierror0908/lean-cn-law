import Init

/-!
# CnLaw.Semantics.RentArrearsTermination — 《民法典》承租人欠租催告与解除权语义建模与核验

本模块依据《中华人民共和国民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）合同编
第十四章租赁合同第七百二十二条（逐字语料见 `corpus/civil_code_contracts.md` 第 935 行；注释中
阿拉伯数字条号对应语料汉字条号）进行 Lean 4 正面核验。

口径与计量单位：租金数额统一以分（fen）为货币计量单位（1 元 = 100 分）；日期以自然数表示日序号；
催告后的合理期限计算与 `CivilTimeLimits.lean` 一致，依《民法典》第二百零一条第一款次日起算、
闭区间计日（催告日为 `demandDay`、合理期限日数为 `graceDays` 时，补付期间为闭区间
`[demandDay + 1, demandDay + graceDays]`）。未支付、未催告、未定合理期限或催告后未补付等缺省项
统一以 `Option Nat` 承载（`none` 表示缺省，不静默归零）。

## 核心规则与核验内容

1. **欠租数额守恒与违约识别**（第 722 条）：承租人到期前已付租金与未付欠租之和恒等于应付租金（`art722_rent_payment_conserved`）；足额按期支付不构成未支付或迟延支付（`art722_full_timely_payment_no_default`），未支付（`latePaymentDay = none` 且已付不足）或于到期日后迟延支付均构成租金给付违约（`art722_unpaid_none_is_default`）。
2. **无正当理由要件与催告请求权**（第 722 条前段）：承租人无正当理由未支付或者迟延支付租金的，出租人可以请求承租人在合理期限内支付。经证明，承租人具有正当理由时，不仅催告请求权不成立，解除权亦不成立（`art722_just_cause_blocks_demand`、`art722_just_cause_blocks_termination`）。
3. **催告与合理期限前置及逾期解除**（第 722 条后段）：承租人逾期不支付的，出租人可以解除合同。经证明，未催告（`demandDay = none`）、未设定合理期限（`graceDays = none`）或期限日数为 0（`graceDays = some 0`）时，解除权均不成立（`art722_no_demand_blocks_termination`、`art722_no_grace_blocks_termination`、`art722_zero_grace_blocks_termination`）；解除权成立必然以催告请求权成立为前提（`art722_termination_implies_demand`）；催告并给予正数合理期限后，合理期限内补付与逾期可解除二者互斥且穷尽（`art722_post_demand_partition`）。
4. **具体算例**（`art722_grace_window_concrete`、`art722_just_cause_and_no_demand_concrete`）：月租 5,000 元（500,000 分），承租人无正当理由欠租，出租人于第 100 日催告并给予 15 日合理期限——承租人于第 101 日或第 115 日补付租金则解除权不成立；第 116 日（仅逾 1 日）补付或催告后未付（`none`）则出租人可以解除合同；若承租人有正当理由或出租人未经催告，则解除权不成立。

## 边界声明与建模边界

- **与既有 `CnLaw/Semantics/CivilCommercial/Contracts/LeaseTerms.lean` 分工**：既有模块建模《民法典》第 705 条（二十年最长租期）、第 707 条（六个月以上书面形式）与第 716–718 条（转租规则）；本模块建模第 722 条欠租催告与解除，条文不重叠、功能互补。
- **与既有 `CnLaw/Semantics/CivilCommercial/Contracts/Termination.lean` 分工**：既有模块建模《民法典》合同编通则第 563–566 条合同解除一般规则（法定解除事由、解除权行使期限、通知生效时点与解除后果）；本模块聚焦租赁合同第 722 条专门欠租解除要件，不重复建模第 564–566 条解除权行使期限与清算后果。
- **建模边界**：本模块不建模“无正当理由”之实体抗辩事由认定（如同时履行抗辩、减租事由或不可抗力），亦不建模“合理期限”具体日数之个案裁量标准及第 203 条法定休假日顺延之个案日历调整（个案适用的末日调整须另行核定）；上述裁量与事实参数均显式外置，由审理者认定。
-/

namespace CnLaw.Semantics.RentArrearsTermination

/-! ## 一、欠租违约与数额守恒（第 722 条） -/

/-- 第 722 条承租人欠租催告与解除案件输入。
“无正当理由”与“合理期限”属裁量概念，以 `hasJustCause` 与 `graceDays` 显式参数化。 -/
structure RentArrearsCase where
  /-- 本期应付租金（单位：分）。 -/
  rentDueFen : Nat
  /-- 租金到期前已付金额（单位：分）。 -/
  rentPaidBeforeDueFen : Nat
  /-- 租金约定到期之日序号。 -/
  dueDay : Nat
  /-- 承租人迟延补付之日序号；`none` 表示到期后仍未支付。 -/
  latePaymentDay : Option Nat
  /-- 承租人是否具有正当理由（外部事实裁量输入）。 -/
  hasJustCause : Bool
  /-- 出租人催告请求支付之日序号；`none` 表示尚未催告。 -/
  demandDay : Option Nat
  /-- 出租人催告给予的合理期限日数；`none` 表示未指定合理期限（外部裁量输入）。 -/
  graceDays : Option Nat
  /-- 承租人于催告后全额补付之日序号；`none` 表示逾期未支付。 -/
  curePaymentDay : Option Nat
  deriving Repr, DecidableEq

/-- 未付欠租数额（单位：分）。 -/
def arrearsFen (rentDueFen rentPaidFen : Nat) : Nat :=
  rentDueFen - rentPaidFen

/-- 租金未支付或者迟延支付判定（第 722 条）：
“承租人无正当理由未支付或者迟延支付租金的，出租人可以请求承租人在合理期限内支付；承租人逾期不支付的，出租人可以解除合同。”
到期前未足额支付时，未付（`none`）或于到期日后支付（`dueDay < pd`）构成未支付或迟延支付。 -/
def hasRentDefault (c : RentArrearsCase) : Bool :=
  if c.rentPaidBeforeDueFen ≥ c.rentDueFen then
    false
  else
    match c.latePaymentDay with
    | none => true
    | some pd => decide (c.dueDay < pd)

/-- 租金数额守恒定理：已付租金不超过应付租金时，已付金额与欠付租金之和恒等于应付租金。 -/
theorem art722_rent_payment_conserved (due paid : Nat) (h : paid ≤ due) :
    paid + arrearsFen due paid = due := by
  simp [arrearsFen]
  omega

/-- 足额按期支付情形：到期前已付金额达到应付租金的，不构成未支付或迟延支付。 -/
theorem art722_full_timely_payment_no_default (c : RentArrearsCase)
    (h : c.rentPaidBeforeDueFen ≥ c.rentDueFen) :
    hasRentDefault c = false := by
  simp [hasRentDefault, h]

/-- 未支付分支（`latePaymentDay = none`）：到期前未足额支付且事后未支付的，构成租金给付违约。 -/
theorem art722_unpaid_none_is_default (c : RentArrearsCase)
    (hShort : c.rentPaidBeforeDueFen < c.rentDueFen)
    (hNone : c.latePaymentDay = none) :
    hasRentDefault c = true := by
  have hNotGe : ¬ (c.rentPaidBeforeDueFen ≥ c.rentDueFen) := by omega
  simp [hasRentDefault, hNotGe, hNone]

/-! ## 二、催告请求权与合理期限内补付（第 722 条） -/

/-- 出租人请求承租人在合理期限内支付的催告请求权判定（第 722 条前段）：
“承租人无正当理由未支付或者迟延支付租金的，出租人可以请求承租人在合理期限内支付” -/
def canDemandPayment (c : RentArrearsCase) : Bool :=
  !c.hasJustCause && hasRentDefault c

/-- 合理期限补付期间判定（第 722 条，结合第 201 条第 1 款次日起算）：
催告日为 `demandDay`、合理期限为 `graceDays` 时，按闭区间 `[demandDay + 1, demandDay + graceDays]` 判定。 -/
def withinGracePeriod (demandDay graceDays payDay : Nat) : Bool :=
  decide (demandDay < payDay ∧ payDay ≤ demandDay + graceDays)

/-- 承租人是否于催告后合理期限内补付租金判定（第 722 条）：
须出租人已催告、合理期限为正数且承租人在闭区间内全额补付。 -/
def curedWithinGrace (c : RentArrearsCase) : Bool :=
  match c.demandDay, c.graceDays, c.curePaymentDay with
  | some dd, some gd, some cd => decide (0 < gd) && withinGracePeriod dd gd cd
  | _, _, _ => false

/-- 出租人欠租解除权判定（第 722 条后段）：
“承租人逾期不支付的，出租人可以解除合同。”
须具备催告请求权、出租人已催告并给予正数合理期限，且承租人未在该合理期限内补付。 -/
def canTerminateLease (c : RentArrearsCase) : Bool :=
  canDemandPayment c &&
    match c.demandDay, c.graceDays with
    | some dd, some gd =>
      decide (0 < gd) &&
        match c.curePaymentDay with
        | none => true
        | some cd => !(withinGracePeriod dd gd cd)
    | _, _ => false

/-- 正当理由阻却催告请求权（第 722 条）：承租人有正当理由的，出租人催告请求权不成立。 -/
theorem art722_just_cause_blocks_demand (c : RentArrearsCase)
    (h : c.hasJustCause = true) :
    canDemandPayment c = false := by
  simp [canDemandPayment, h]

/-- 正当理由阻却解除权（第 722 条）：承租人有正当理由的，出租人解除权不成立。 -/
theorem art722_just_cause_blocks_termination (c : RentArrearsCase)
    (h : c.hasJustCause = true) :
    canTerminateLease c = false := by
  simp [canTerminateLease, canDemandPayment, h]

/-- 未催告分支（`demandDay = none`）：出租人未催告的，不得径行依第 722 条解除合同。 -/
theorem art722_no_demand_blocks_termination (c : RentArrearsCase)
    (h : c.demandDay = none) :
    canTerminateLease c = false := by
  simp [canTerminateLease, h]

/-- 未指定合理期限分支（`graceDays = none`）：未给予合理期限的，解除权不成立。 -/
theorem art722_no_grace_blocks_termination (c : RentArrearsCase)
    (h : c.graceDays = none) :
    canTerminateLease c = false := by
  cases hD : c.demandDay <;> simp [canTerminateLease, h, hD]

/-- 零日合理期限分支（`graceDays = some 0`）：未给予实质补付期间的，解除权不成立。 -/
theorem art722_zero_grace_blocks_termination (c : RentArrearsCase)
    (h : c.graceDays = some 0) :
    canTerminateLease c = false := by
  cases hD : c.demandDay <;> simp [canTerminateLease, h, hD]

/-- 催告前置层级不变量（第 722 条）：出租人解除权成立，必然以催告请求权成立为前提。 -/
theorem art722_termination_implies_demand (c : RentArrearsCase)
    (h : canTerminateLease c = true) :
    canDemandPayment c = true := by
  cases hD : canDemandPayment c with
  | true => rfl
  | false => simp [canTerminateLease, hD] at h

/-- 合理期限补付期间充要条件：补付日落入合理期限内，当且仅当位于次日起算的闭区间 `[dd + 1, dd + gd]`。 -/
theorem art722_grace_window_iff (dd gd cd : Nat) :
    withinGracePeriod dd gd cd = true ↔ dd < cd ∧ cd ≤ dd + gd := by
  simp [withinGracePeriod]

/-- 合理期限内补付阻却解除（第 722 条）：承租人在合理期限内补付租金的，出租人解除权不成立。 -/
theorem art722_cured_in_grace_blocks_termination (c : RentArrearsCase)
    (h : curedWithinGrace c = true) :
    canTerminateLease c = false := by
  cases hD : c.demandDay with
  | none => simp [curedWithinGrace, hD] at h
  | some dd =>
    cases hG : c.graceDays with
    | none => simp [curedWithinGrace, hD, hG] at h
    | some gd =>
      cases hC : c.curePaymentDay with
      | none => simp [curedWithinGrace, hD, hG, hC] at h
      | some cd =>
        simp [curedWithinGrace, hD, hG, hC] at h
        rcases h with ⟨hPos, hWin⟩
        simp [canTerminateLease, hD, hG, hC, hWin]

/-- 催告后未补付分支（`curePaymentDay = none`）：具备催告请求权、已催告且给予正数合理期限而承租人未补付的，
出租人可以解除合同。 -/
theorem art722_unpaid_after_demand_allows_termination (c : RentArrearsCase) (dd gd : Nat)
    (hDem : canDemandPayment c = true)
    (hD : c.demandDay = some dd) (hG : c.graceDays = some gd) (hPos : 0 < gd)
    (hNone : c.curePaymentDay = none) :
    canTerminateLease c = true := by
  simp [canTerminateLease, hDem, hD, hG, hPos, hNone]

/-- 催告后互斥穷尽不变量（守恒）：具备催告请求权、已催告且给予正数合理期限时，
出租人可以解除合同与承租人在合理期限内补付二者严格互斥且穷尽。 -/
theorem art722_post_demand_partition (c : RentArrearsCase) (dd gd : Nat)
    (hDem : canDemandPayment c = true)
    (hD : c.demandDay = some dd) (hG : c.graceDays = some gd) (hPos : 0 < gd) :
    canTerminateLease c = !(curedWithinGrace c) := by
  cases hC : c.curePaymentDay with
  | none =>
    simp [canTerminateLease, curedWithinGrace, hDem, hD, hG, hPos, hC]
  | some cd =>
    cases hW : withinGracePeriod dd gd cd <;>
      simp [canTerminateLease, curedWithinGrace, hDem, hD, hG, hPos, hC, hW]

/-! ## 三、具体算例（第 722 条） -/

/-- 第 722 条具体算例一（合理期限两侧与缺省分支）：月租 5,000 元（500,000 分），第 100 日催告并给予 15 日合理期限；
催告当日第 100 日不计入期间，第 101 日与第 115 日补付阻却解除，第 116 日（逾 1 日）补付或未付（`none`）均触发解除权。 -/
theorem art722_grace_window_concrete :
    let mk (cure : Option Nat) : RentArrearsCase :=
      { rentDueFen := 500_000, rentPaidBeforeDueFen := 0, dueDay := 90,
        latePaymentDay := none, hasJustCause := false,
        demandDay := some 100, graceDays := some 15, curePaymentDay := cure }
    arrearsFen 500_000 0 = 500_000 ∧
    curedWithinGrace (mk (some 100)) = false ∧
    curedWithinGrace (mk (some 101)) = true ∧
    canTerminateLease (mk (some 101)) = false ∧
    curedWithinGrace (mk (some 115)) = true ∧
    canTerminateLease (mk (some 115)) = false ∧
    curedWithinGrace (mk (some 116)) = false ∧
    canTerminateLease (mk (some 116)) = true ∧
    canTerminateLease (mk none) = true := by
  decide

/-- 第 722 条具体算例二（正当理由、未催告、足额按期支付与迟延支付对照）：
有正当理由阻却催告与解除；未经催告（`none`）或未定合理期限（`none`）阻却解除；
足额按期支付不构成违约；第 90 日到期而第 95 日迟延支付触发催告请求权。 -/
theorem art722_just_cause_and_no_demand_concrete :
    let withJustCause : RentArrearsCase :=
      { rentDueFen := 500_000, rentPaidBeforeDueFen := 0, dueDay := 90,
        latePaymentDay := none, hasJustCause := true,
        demandDay := some 100, graceDays := some 15, curePaymentDay := none }
    let noDemand : RentArrearsCase :=
      { rentDueFen := 500_000, rentPaidBeforeDueFen := 0, dueDay := 90,
        latePaymentDay := none, hasJustCause := false,
        demandDay := none, graceDays := some 15, curePaymentDay := none }
    let paidOnTime : RentArrearsCase :=
      { rentDueFen := 500_000, rentPaidBeforeDueFen := 500_000, dueDay := 90,
        latePaymentDay := none, hasJustCause := false,
        demandDay := some 100, graceDays := some 15, curePaymentDay := none }
    let paidLate : RentArrearsCase :=
      { rentDueFen := 500_000, rentPaidBeforeDueFen := 0, dueDay := 90,
        latePaymentDay := some 95, hasJustCause := false,
        demandDay := none, graceDays := none, curePaymentDay := none }
    canDemandPayment withJustCause = false ∧
    canTerminateLease withJustCause = false ∧
    canDemandPayment noDemand = true ∧
    canTerminateLease noDemand = false ∧
    hasRentDefault paidOnTime = false ∧
    canDemandPayment paidLate = true := by
  decide

/-- Main.lean 演示输出入口：第 722 条欠租催告与 15 日合理期限补付/解除算例。 -/
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《民法典》第722条承租人欠租催告与解除权"
  let mk (cure : Option Nat) : RentArrearsCase :=
    { rentDueFen := 500_000, rentPaidBeforeDueFen := 0, dueDay := 90,
      latePaymentDay := none, hasJustCause := false,
      demandDay := some 100, graceDays := some 15, curePaymentDay := cure }
  IO.println s!"    - 第722条合理期限(月租5000元; 第100日催告15日; 第101/115/116日及未付可解除): {repr (canTerminateLease (mk (some 101)))} / {repr (canTerminateLease (mk (some 115)))} / {repr (canTerminateLease (mk (some 116)))} / {repr (canTerminateLease (mk none))}"
  let jc : RentArrearsCase := { (mk none) with hasJustCause := true }
  let nd : RentArrearsCase := { (mk none) with demandDay := none }
  IO.println s!"    - 第722条阻却情形(有正当理由可解除 / 未催告可解除): {repr (canTerminateLease jc)} / {repr (canTerminateLease nd)}"

end CnLaw.Semantics.RentArrearsTermination
