import CnLaw.Semantics.CivilCommercial.Contracts.ContractDeposit

/-!
# 《中华人民共和国民法典》违约金酌减与定金/损失补足联动规则核验

本模块基于现行《中华人民共和国民法典》第五百八十五条、第五百八十六条、第五百八十八条及
《最高人民法院关于适用〈中华人民共和国民法典〉合同编通则若干问题的解释》第六十四条、第六十五条，
区分过高认定参考线、请求方向及个案裁决金额。第64条第3款排除仅以禁止调整的约定作为抗辩；
第65条第3款对恶意违约的减额请求规定一般处理原则。两款均未给出个案裁决金额。
第588条的定金路径复用 ContractDeposit 的五分之一分精度，核验定金罚则适用后、
超额损失是否获赔这两种情形的净救济。损失、定金罚则适用及裁决事实由外部认定。
语料见 corpus/civil_code_contracts.md 与 corpus/civil_code_contract_general_interp.md。
-/

namespace CnLaw.Semantics.LiquidatedDamagesAdjustment

/-- 当事人对违约金提出的调整请求类型（《民法典》第 585 条第 2 款）。 -/
inductive AdjustmentRequest where
  | none : AdjustmentRequest
  | increase : AdjustmentRequest
  | decrease : AdjustmentRequest
  deriving Repr, DecidableEq

/-- 守约方在第 588 条下择一主张的救济路径。 -/
inductive RemedyChoice where
  | depositClause : RemedyChoice
  | liquidatedDamages : RemedyChoice
  deriving Repr, DecidableEq

/-- 违约金调整核验输入参数（金额单位：分）。
- `agreedLdFen : Option Nat`：合同约定的违约金数额；`none` 表示未约定违约金条款；
- `actualLossFen : Nat`：经认定的违约造成实际损失（第 584 条基础）；
- `request : AdjustmentRequest`：当事人提出的增减请求；
- `noAdjustmentClause : Bool`：合同中是否写有“不得对违约金进行调整”的排除条款（解释第 64 条第 3 款）；
- `maliciousBreach : Bool`：违约方是否构成恶意违约（解释第 65 条第 3 款）。
-/
structure LdAdjustmentInput where
  agreedLdFen : Option Nat
  actualLossFen : Nat
  request : AdjustmentRequest
  noAdjustmentClause : Bool
  maliciousBreach : Bool
  /-- Amount fixed by the court or arbitral body, in fen, when adjustment was requested. -/
  awardFen : Option Nat
  deriving Repr, DecidableEq

/-- 精确整数判定约定的违约金是否“超过造成损失的百分之三十”（无浮点/整除截断误差）。

法条原文（`corpus/civil_code_contract_general_interp.md` 第六十五条第二款）：
“约定的违约金超过造成损失的百分之三十的，人民法院一般可以认定为过分高于造成的损失。”

建模前提：
- 以交叉乘法 `10 * agreedFen > 13 * actualLossFen` 精确判定“严格超过 130%”；
- 恰好等于 130%（`10 * agreedFen = 13 * actualLossFen`）未超过本款的一般判断基准。
-/
def isExcessiveLd (agreedFen actualLossFen : Nat) : Bool :=
  10 * agreedFen > 13 * actualLossFen

/-- 130% 参考线的整数分表示（整分向下取整，满足 `10 * baseline ≤ 13 * actualLossFen`）。 -/
def baselineCap130Fen (actualLossFen : Nat) : Nat :=
  (13 * actualLossFen) / 10

/-- Art. 585(2). The adjudicated award is an external input. Check the
    direction against the request; the unadjusted amount can be upheld.
    With no request the agreed amount stands. Missing disputed outcomes
    remain unknown. Art. 64(3) bars relying solely on an exclusion clause. -/
def adjustedLdReferenceFen (inp : LdAdjustmentInput) : Option Nat := do
  let agreed ← inp.agreedLdFen
  match inp.request with
  | .none => return agreed
  | .increase =>
    let award ← inp.awardFen
    if agreed ≤ award then some award else none
  | .decrease =>
    let award ← inp.awardFen
    if award ≤ agreed then some award else none

/-- The malicious-breach circumstance in Art. 65(3) indicates the ordinary
    response to a reduction request. It does not fix the adjudicated award. -/
def ordinarilyDenyReduction (inp : LdAdjustmentInput) : Bool :=
  inp.request == .decrease && inp.maliciousBreach

structure DepositFacts where
  /-- Valid deposit and Art. 587 default defeating the contractual purpose. -/
  penaltyApplies : Bool
  /-- Compensation for the excess loss has been claimed and established. -/
  lossTopUpAwarded : Bool
  deriving Repr, DecidableEq

/-- Net relief, in fifths of one fen. Returned principal is excluded. -/
def chosenRemedyNetReliefFifthFen (choice : RemedyChoice)
    (contractValueFen deliveredDepositFen : Nat) (facts : DepositFacts)
    (inp : LdAdjustmentInput) : Option Nat :=
  match choice with
  | .liquidatedDamages => (adjustedLdReferenceFen inp).map (5 * ·)
  | .depositClause =>
    let effective := ContractDeposit.effectiveDepositFifthFen contractValueFen deliveredDepositFen
    if !facts.penaltyApplies || effective = 0 then none
    else if facts.lossTopUpAwarded then
      some (ContractDeposit.depositNetReliefFifthFen effective inp.actualLossFen)
    else some effective

theorem art64_exclusion_alone_does_not_change_award (inp : LdAdjustmentInput) :
    adjustedLdReferenceFen {inp with noAdjustmentClause := true} =
    adjustedLdReferenceFen {inp with noAdjustmentClause := false} := rfl

theorem art65_high_reference_iff (agreed loss : Nat) :
    isExcessiveLd agreed loss = true ↔ 13 * loss < 10 * agreed := by
  simp [isExcessiveLd]

theorem art65_reference_floor (loss : Nat) :
    10 * baselineCap130Fen loss ≤ 13 * loss ∧
    13 * loss < 10 * (baselineCap130Fen loss + 1) := by
  unfold baselineCap130Fen
  omega

theorem art585_decrease_award_iff (agreed loss award result : Nat) (excluded malicious : Bool) :
    adjustedLdReferenceFen ⟨some agreed, loss, .decrease, excluded, malicious, some award⟩ =
      some result ↔ award ≤ agreed ∧ result = award := by
  by_cases h : award ≤ agreed <;> simp [adjustedLdReferenceFen, h, eq_comm]

theorem art585_increase_award_iff (agreed loss award result : Nat) (excluded malicious : Bool) :
    adjustedLdReferenceFen ⟨some agreed, loss, .increase, excluded, malicious, some award⟩ =
      some result ↔ agreed ≤ award ∧ result = award := by
  by_cases h : agreed ≤ award <;> simp [adjustedLdReferenceFen, h, eq_comm]

theorem art585_no_request_preserves_agreed (agreed loss : Nat) (excluded malicious : Bool)
    (award : Option Nat) :
    adjustedLdReferenceFen ⟨some agreed, loss, .none, excluded, malicious, award⟩ =
      some agreed := rfl

theorem art588_deposit_topup_eq_max (contractVal delivered : Nat)
    (h : ContractDeposit.effectiveDepositFifthFen contractVal delivered ≠ 0)
    (inp : LdAdjustmentInput) :
    chosenRemedyNetReliefFifthFen .depositClause contractVal delivered ⟨true, true⟩ inp =
      some (max (ContractDeposit.effectiveDepositFifthFen contractVal delivered)
        (5 * inp.actualLossFen)) := by
  simp [chosenRemedyNetReliefFifthFen, h, ContractDeposit.deposit_net_relief_eq_max]

theorem art587_no_applicable_penalty (contractVal delivered : Nat) (topUp : Bool)
    (inp : LdAdjustmentInput) :
    chosenRemedyNetReliefFifthFen .depositClause contractVal delivered ⟨false, topUp⟩ inp =
      none := rfl

/-- Same contract, losses and request. Two adjudicated outcomes reverse the
    comparison. The malicious-breach indicator alone cannot select an amount. -/
theorem art588_art65_optimal_remedy_flip_concrete :
    let input : LdAdjustmentInput := ⟨some 25_000_000, 10_000_000, .decrease, true, false,
      some 13_000_000⟩
    let choose := fun choice inp =>
      chosenRemedyNetReliefFifthFen choice 100_000_000 20_000_000 ⟨true, true⟩ inp
    choose .liquidatedDamages input = some 65_000_000 ∧
    choose .depositClause input = some 100_000_000 ∧
    choose .liquidatedDamages {input with awardFen := some 25_000_000} = some 125_000_000 ∧
    ordinarilyDenyReduction {input with maliciousBreach := true} = true ∧
    choose .liquidatedDamages {input with maliciousBreach := true} = some 65_000_000 ∧
    choose .liquidatedDamages {input with awardFen := none} = none ∧
    isExcessiveLd 13_000_000 10_000_000 = false ∧
    isExcessiveLd 13_000_001 10_000_000 = true := by decide

theorem art586_art588_deposit_cap_and_topup_concrete :
    let input : LdAdjustmentInput := ⟨none, 26_000_000, .none, false, false, none⟩
    let pay := fun val dep facts => chosenRemedyNetReliefFifthFen .depositClause val dep facts input
    pay 100_000_000 30_000_000 ⟨true, true⟩ = some 130_000_000 ∧
    pay 100_000_000 30_000_000 ⟨true, false⟩ = some 100_000_000 ∧
    pay 101 30 ⟨true, false⟩ = some 101 ∧
    pay 101 0 ⟨true, true⟩ = none ∧
    pay 0 1 ⟨true, true⟩ = none := by decide

end CnLaw.Semantics.LiquidatedDamagesAdjustment
