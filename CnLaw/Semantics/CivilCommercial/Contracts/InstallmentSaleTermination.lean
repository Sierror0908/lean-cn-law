import Init.Omega

/-!
# 《民法典》分期付款买卖五分之一解除悬崖、催告规则与双选择权核验（第 634 条）

本模块基于仓库已收录的 `corpus/civil_code_contracts.md`（第 634 条），对《民法典》合同编买卖章分期付款买卖规则进行 Lean 4 正面核验。
第 634 条第 1 款为分期付款买卖中的买受人迟延支付设置了一项附双重渐进要件的特别形成权：买受人未支付到期价款的数额达到全部价款的
五分之一，是出卖人权利得以产生的量的门槛；经催告后在合理期限内仍未支付到期价款，则是权利得以行使的程序门槛。两重要件齐备时，
出卖人取得请求买受人支付全部价款（学理上称加速到期，合同继续存续）或者解除合同（合同终止）的双选择权，两项选择互斥、择一行使；
第 634 条第 2 款进一步规定，出卖人解除合同的，可以向买受人请求支付该标的物的使用费，作为解除后果的金钱请求衔接。

与既有及同批模块的分工：
- 与同批 `CnLaw/Semantics/RetentionOfTitleSale.lean`（第 641–643 条所有权保留出卖人取回权）的边界：第 634 条建模解除权悬崖
  （未付到期价款达五分之一且催告后合理期限届满仍未付时的解除与加速到期双选择权），第 641–643 条建模取回权悬崖；两模块条文不重叠。
  依 `corpus/sale_contract_interp.md` 第 26 条，买受人已支付标的物总价款的百分之七十五以上的，出卖人不得取回标的物，该 75% 取回
  悬崖属取回权专题范围，不在本模块建模。
- 与既有 `CnLaw/Semantics/ContractTermination.lean`（第 563–566 条法定解除、解除权行使期限、通知解除与解除后果的一般规则）分工：
  既有模块覆盖解除的一般规则，本模块仅覆盖第 634 条分期付款买卖的特别解除权与使用费请求；第 566 条恢复原状、损害赔偿等一般解除
  后果的衔接属既有模块与外部范围，不在本模块重复建模。
- 与既有 `CnLaw/Semantics/SaleInspectionPeriod.lean`（第 620–623 条检验期间）及 `CnLaw/Semantics/ContractPayment.lean`（付款义务）
  条文不重叠。

## 期间口径与未建模范围声明
- 依《民法典》第 201 条第 1 款“按照年、月、日计算期间的，开始的当日不计入，自下一日开始计算”（与既有 `CivilTimeLimits.lean`、
  `DivorceCoolingOff.lean` 口径一致），催告当日不计入：设催告日为 `demandDay`、合理期限为 `some p`，则合理期限覆盖
  `[demandDay + 1, demandDay + p]` 共 `p` 个整日，期限最后一日为 `demandDay + p`。
- 本模块采届满日当日可行权口径：自合理期限最后一日（含当日）起买受人仍未支付到期价款的，出卖人双选择权即告成立，行权条件为
  `currentDay >= demandDay + p`。此系整日算术近似下的期间界点口径选择。
- `gracePeriod = none` 表示合理期限尚未确定或尚未届满（如尚未催告、催告后合理期限尚未起算或尚未届满），此时程序要件未备，
  双选择权不成立，由专门定理显式覆盖该分支。
- 分期付款的认定（依 `corpus/sale_contract_interp.md` 第 27 条，第 634 条第 1 款规定的分期付款，系指买受人将应付的总价款在
  一定期限内至少分三次向出卖人支付）、合理期限长短的具体裁量、使用费数额的确定（同解释第 28 条第 2 款，当事人对标的物的使用费
  没有约定的，人民法院可以参照当地同类标的物的租金标准确定）以及解除后恢复原状与损害赔偿的清算，均属外部事实认定或另行建模
  范围，不在本模块展开。
-/

namespace CnLaw.Semantics.InstallmentSaleTermination

/-- 《民法典》第 634 条第 1 款出卖人双选择权的行权抉择。`demandAll` 表示请求买受人支付全部价款（加速到期，合同存续）；
`terminate` 表示解除合同（合同终止，并衔接第 634 条第 2 款使用费请求）。两分支互斥、择一行使。 -/
inductive SellerRemedy where
  | demandAll
  | terminate
  deriving Repr, DecidableEq

/-- 《民法典》第 634 条第 1 款：
“分期付款的买受人未支付到期价款的数额达到全部价款的五分之一，经催告后在合理期限内仍未支付到期价款的，出卖人可以请求买受人支付全部价款或者解除合同。”
双选择权成立要件（三重叠加）：其一，量的门槛，未支付到期价款的数额达到全部价款的五分之一，以
`5 * unpaidDueAmt >= total` 精确整数化，避免有理数或浮点近似；其二，程序门槛之催告，`demandMade`；
其三，程序门槛之期限，`gracePeriod = some p` 且 `currentDay >= demandDay + p`，即催告后经合理期限（自催告次日起算，
最后一日含当日，见模块头期间口径声明）届满仍未支付；`gracePeriod = none` 表示合理期限尚未确定或尚未届满。 -/
def sellerDualRightEstablished (unpaidDueAmt total : Nat) (demandMade : Bool)
    (demandDay : Nat) (gracePeriod : Option Nat) (currentDay : Nat) : Bool :=
  demandMade &&
    match gracePeriod with
    | some p => decide (5 * unpaidDueAmt >= total ∧ currentDay >= demandDay + p)
    | none => false

/-- 第 634 条第 1 款双选择权的行权抉择落地：上述要件成立时，出卖人所选分支有效（`some elects`）；
要件不成立时，加速到期请求权与解除权均未产生，任何抉择均不发生行权效果（`none`）。 -/
def electSellerRemedy (unpaidDueAmt total : Nat) (demandMade : Bool)
    (demandDay : Nat) (gracePeriod : Option Nat) (currentDay : Nat)
    (elects : SellerRemedy) : Option SellerRemedy :=
  if sellerDualRightEstablished unpaidDueAmt total demandMade demandDay gracePeriod currentDay then
    some elects
  else none

/-- 第 634 条第 1 款请求支付全部价款（加速到期）的请求权数额：全部价款扣除买受人已支付部分。
到期未付部分与尚未到期的其余价款一并加速，合同存续情形下出卖人有权请求的仅为此余额。 -/
def fullPaymentClaim (total paidSoFar : Nat) : Nat :=
  total - paidSoFar

/-- 第 634 条第 1 款与第 2 款行使后的法律后果（两分支互斥、单一结果承载）：
`acceleratedClaim` 为加速到期请求权数额，仅加速分支可为正，解除分支恒为 0；
`contractTerminated` 表明合同是否解除，仅解除分支为真，加速分支合同存续；
`useFeeClaim` 为第 634 条第 2 款标的物使用费请求额，仅解除分支依出卖人主张可为正，加速分支恒为 0。 -/
structure RemedialOutcome where
  acceleratedClaim : Nat
  contractTerminated : Bool
  useFeeClaim : Nat
  deriving Repr, DecidableEq

/-- 第 634 条第 1 款请求支付全部价款分支的后果：请求权数额为 `fullPaymentClaim`，合同存续，不产生使用费请求。 -/
def accelerationConsequence (total paidSoFar : Nat) : RemedialOutcome :=
  ⟨fullPaymentClaim total paidSoFar, false, 0⟩

/-- 《民法典》第 634 条第 2 款：
“出卖人解除合同的，可以向买受人请求支付该标的物的使用费。”
解除分支后果：合同解除；出卖人主张使用费的（`useFee = some f`）请求额为 `f`，
未主张使用费的（`useFee = none`）仅解除合同而不产生使用费请求。使用费数额的具体认定
（买卖合同解释第 28 条第 2 款参照当地同类标的物租金标准等）属外部范围。 -/
def terminationConsequence (useFee : Option Nat) : RemedialOutcome :=
  match useFee with
  | some f => ⟨0, true, f⟩
  | none => ⟨0, true, 0⟩

/-- 第 634 条第 1 款双选择权行使的整体后果：要件成立（`established`）时按出卖人抉择落定对应分支后果；
要件不成立或出卖人未作抉择（`elects = none`）时不产生任何分支后果（`none`）。 -/
def exerciseDualRemedy (established : Bool) (elects : Option SellerRemedy)
    (total paidSoFar : Nat) (useFee : Option Nat) : Option RemedialOutcome :=
  if established then
    match elects with
    | some SellerRemedy.demandAll => some (accelerationConsequence total paidSoFar)
    | some SellerRemedy.terminate => some (terminationConsequence useFee)
    | none => none
  else none

/-- 具体数额边界核验之一（五分之一悬崖双向边界）：总价 1,000,000 元，催告日 100，合理期限 30 日，第 130 日为期限最后一日。
到期未付 199,999 元（`5 × 199999 = 999995 < 1000000`，未达五分之一）时，纵已催告且期限届满，双选择权仍不成立，
加速到期与解除两抉择均为 `none`；到期未付 200,000 元（恰达五分之一）时双选择权成立，两抉择均可落地；
未催告的，纵使已越悬崖亦不成立。 -/
theorem art634_one_fifth_cliff_boundary_concrete :
    electSellerRemedy 199999 1000000 true 100 (some 30) 130 .demandAll = none ∧
    electSellerRemedy 199999 1000000 true 100 (some 30) 130 .terminate = none ∧
    electSellerRemedy 200000 1000000 true 100 (some 30) 130 .demandAll = some .demandAll ∧
    electSellerRemedy 200000 1000000 true 100 (some 30) 130 .terminate = some .terminate ∧
    electSellerRemedy 200000 1000000 false 100 (some 30) 130 .demandAll = none := by
  decide

/-- 具体数额边界核验之二（合理期限单日双向边界）：总价 1,000,000 元、到期未付 200,000 元恰达五分之一，
催告日 100、合理期限 30 日。第 129 日（期限最后一日之前）双选择权尚未成立（`none`）；
第 130 日（`demandDay + p`，期限最后一日，含当日）仍未支付的，双选择权成立，两抉择均可落地；
合理期限 `none`（尚未确定或尚未届满）的，纵使催告成立亦不产生行权效果。 -/
theorem art634_grace_period_boundary_concrete :
    electSellerRemedy 200000 1000000 true 100 (some 30) 129 .demandAll = none ∧
    electSellerRemedy 200000 1000000 true 100 (some 30) 130 .demandAll = some .demandAll ∧
    electSellerRemedy 200000 1000000 true 100 (some 30) 130 .terminate = some .terminate ∧
    electSellerRemedy 200000 1000000 true 100 none 200 .demandAll = none := by
  decide

/-- 全称边界定理（悬崖之下解除权与加速到期请求权均不成立）：未支付到期价款的数额未达全部价款五分之一
（`5 * unpaidDueAmt < total`）时，纵已催告且合理期限届满，双选择权仍不成立，任何抉择均为 `none`。 -/
theorem art634_below_one_fifth_no_remedy (u t dd p cd : Nat) (e : SellerRemedy)
    (h : 5 * u < t) :
    electSellerRemedy u t true dd (some p) cd e = none := by
  have hdec : decide (5 * u >= t ∧ cd >= dd + p) = false :=
    decide_eq_false (by rintro ⟨hc, _⟩; omega)
  have h0 : sellerDualRightEstablished u t true dd (some p) cd = false := by
    show (true && decide (5 * u >= t ∧ cd >= dd + p)) = false
    rw [hdec]
    rfl
  simp [electSellerRemedy, h0]

/-- 全称边界定理（`none` 分支）：合理期限尚未确定或尚未届满（`gracePeriod = none`）时，纵已催告，
程序要件未备，双选择权不成立，任何抉择均为 `none`。 -/
theorem art634_grace_period_none_blocks_remedy (u t dd cd : Nat) (e : SellerRemedy) :
    electSellerRemedy u t true dd none cd e = none := rfl

/-- 全称边界定理（要件齐备性）：双选择权成立要件三重叠加，缺一即不成立——
判定为假时，无论出卖人作何抉择，均不发生行权效果（`none`）。 -/
theorem art634_prerequisites_exhaustive (u t : Nat) (dm : Bool) (dd : Nat) (gp : Option Nat) (cd : Nat)
    (e : SellerRemedy) (h : sellerDualRightEstablished u t dm dd gp cd = false) :
    electSellerRemedy u t dm dd gp cd e = none := by
  simp [electSellerRemedy, h]

/-- 全称正面定理（抉择有效落地）：要件成立时，出卖人所选分支有效，加速到期与解除两抉择均获落地。 -/
theorem art634_established_election_stands (u t : Nat) (dm : Bool) (dd : Nat) (gp : Option Nat) (cd : Nat)
    (e : SellerRemedy) (h : sellerDualRightEstablished u t dm dd gp cd = true) :
    electSellerRemedy u t dm dd gp cd e = some e := by
  simp [electSellerRemedy, h]

/-- 全称刻画定理：抉择有效当且仅当双选择权成立要件齐备。 -/
theorem art634_elect_seller_remedy_iff (u t : Nat) (dm : Bool) (dd : Nat) (gp : Option Nat) (cd : Nat)
    (e : SellerRemedy) :
    electSellerRemedy u t dm dd gp cd e = some e ↔ sellerDualRightEstablished u t dm dd gp cd = true := by
  by_cases h : sellerDualRightEstablished u t dm dd gp cd = true <;> simp [electSellerRemedy, h]

/-- 全称单调性定理（悬崖量的门槛单调）：未支付到期价款数额增加不减损双选择权——
在 `unpaidDueAmt` 水平上要件成立，则在任何更高的未付数额（其余要件不变）上要件仍成立。 -/
theorem art634_cliff_monotone (u u' t dd p cd : Nat) (hle : u ≤ u')
    (h : sellerDualRightEstablished u t true dd (some p) cd = true) :
    sellerDualRightEstablished u' t true dd (some p) cd = true := by
  have hdec : decide (5 * u >= t ∧ cd >= dd + p) = true := h
  have hconj : 5 * u >= t ∧ cd >= dd + p := of_decide_eq_true hdec
  exact decide_eq_true_iff.mpr ⟨by omega, hconj.2⟩

/-- 全称界点定理（届满日当日可行权）：催告后合理期限最后一日（`demandDay + p`，含当日）买受人仍未支付的，
双选择权即告成立。 -/
theorem art634_remedy_available_on_grace_end_day (u t dd p : Nat) (hcliff : 5 * u >= t) :
    sellerDualRightEstablished u t true dd (some p) (dd + p) = true :=
  decide_eq_true_iff.mpr ⟨hcliff, by omega⟩

/-- 具体数额核验之三（加速到期请求权数额）：总价 1,000,000 元、已支付 600,000 元时，
请求支付全部价款的数额为 400,000 元（到期未付与未到期价款一并加速）；已付清全部价款时请求权数额为 0。 -/
theorem art634_full_payment_claim_concrete :
    fullPaymentClaim 1000000 600000 = 400000 ∧
    fullPaymentClaim 1000000 1000000 = 0 := by
  decide

/-- 全称守恒定理（加速到期请求权数额守恒）：已支付部分不超过全部价款时，
请求支付全部价款的数额与已支付部分之和恒等于全部价款，加速到期不产生超出合同价款的请求。 -/
theorem art634_full_payment_claim_conserved (total paidSoFar : Nat) (h : paidSoFar ≤ total) :
    fullPaymentClaim total paidSoFar + paidSoFar = total := by
  unfold fullPaymentClaim
  omega

/-- 具体数额核验之四（双分支后果互斥落定）：总价 1,000,000 元、已付 600,000 元、使用费主张 120,000 元。
选择加速到期的，请求权数额 400,000 元、合同存续、无使用费请求；选择解除的，合同解除、无加速请求、使用费请求 120,000 元；
解除而未主张使用费的，仅解除合同、无使用费请求；要件不成立或未作抉择的，不产生任何分支后果。 -/
theorem art634_acceleration_and_termination_consequences_concrete :
    exerciseDualRemedy true (some .demandAll) 1000000 600000 (some 120000) = some ⟨400000, false, 0⟩ ∧
    exerciseDualRemedy true (some .terminate) 1000000 600000 (some 120000) = some ⟨0, true, 120000⟩ ∧
    exerciseDualRemedy true (some .terminate) 1000000 600000 none = some ⟨0, true, 0⟩ ∧
    exerciseDualRemedy false (some .demandAll) 1000000 600000 (some 120000) = none ∧
    exerciseDualRemedy true none 1000000 600000 (some 120000) = none := by
  decide

/-- 全称 `none` 分支定理（第 634 条第 2 款使用费请求以主张为前提）：出卖人解除合同而未主张使用费的，
仅发生解除后果（合同终止），不产生任何使用费请求——使用费请求额不得被默认填补。 -/
theorem art634_termination_without_use_fee_claim (total paidSoFar : Nat) :
    exerciseDualRemedy true (some SellerRemedy.terminate) total paidSoFar none = some ⟨0, true, 0⟩ := rfl

/-- 全称穿透定理（第 634 条第 2 款使用费请求额依出卖人主张确定）：出卖人主张使用费 `some f` 的，
解除后果中的使用费请求额即为 `f`，既不灭失亦不放大。 -/
theorem art634_use_fee_claim_passthrough (f : Nat) :
    terminationConsequence (some f) = ⟨0, true, f⟩ := rfl

/-- 全称互斥定理（加速分支合同存续）：请求支付全部价款分支的后果恒为合同存续、无使用费请求，
不附带任何解除效果。 -/
theorem art634_acceleration_keeps_contract_alive (total paidSoFar : Nat) :
    (accelerationConsequence total paidSoFar).contractTerminated = false ∧
    (accelerationConsequence total paidSoFar).useFeeClaim = 0 := ⟨rfl, rfl⟩

/-- 全称互斥定理（两分支后果不得兼得）：双选择权行使的任一后果，要么是加速到期请求（解除分支未发生，
合同存续），要么是解除（加速到期分支未发生），加速到期请求与合同解除不得同时成立。 -/
theorem art634_dual_remedy_mutually_exclusive (established : Bool) (elects : Option SellerRemedy)
    (total paidSoFar : Nat) (useFee : Option Nat) (o : RemedialOutcome)
    (h : exerciseDualRemedy established elects total paidSoFar useFee = some o) :
    o.acceleratedClaim = 0 ∨ o.contractTerminated = false := by
  cases established with
  | false =>
    simp [exerciseDualRemedy] at h
  | true =>
    cases elects with
    | none => simp [exerciseDualRemedy] at h
    | some r =>
      cases r with
      | demandAll =>
        simp [exerciseDualRemedy, accelerationConsequence, fullPaymentClaim] at h
        subst h
        exact Or.inr rfl
      | terminate =>
        simp only [exerciseDualRemedy, terminationConsequence] at h
        cases useFee with
        | none => simp at h; subst h; exact Or.inl rfl
        | some f => simp at h; subst h; exact Or.inl rfl

end CnLaw.Semantics.InstallmentSaleTermination
