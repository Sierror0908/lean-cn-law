import Init

/-!
# CnLaw.Semantics.RiskTransferDelivery — 《民法典》买卖合同标的物风险负担与交付转移语义建模与守恒证明

版本与口径：本模块依据《民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）合同编买卖合同章
第六百零四条至第六百零七条（语料 `corpus/civil_code_contracts.md` 第 581–589 行），对标的物毁损、灭失风险
的一般交付主义、买受人违约迟延交付、在途标的物买卖及交由承运人运输的风险转移时点进行 Lean 4 正面核验。
语料汉字条号在本模块注释中以阿拉伯数字第 604–607 条简称指代。

计量口径：统一以分（fen）为货币计量单位（1 元 = 100 分）；日期以日序号自然数表示；标的物毁损、灭失发生日
以及各项风险转移基准日均以 `Option Nat` 承载（`none` 表示尚未发生或未核定，不静默归零）。期间口径与
`CivilTimeLimits.lean` 一致（第 201 条次日起算、闭区间），本模块仅比较既定的风险转移日与毁损灭失发生日，
以整日为最小粒度，同一日内时分秒先后次序属个案事实认定范围。

1. **风险归属单一性与损失分摊守恒**（第 604–607 条）：在风险负担主体确定的任意情形下，出卖人承担的损失数额
   与买受人承担的损失数额之和恒等于标的物毁损灭失总额（`risk_loss_conservation`），且双方分担金额必有一方为 0，
   不发生重复承担或风险落空（`risk_bearer_exclusive`）。毁损灭失发生日缺失或关键风险转移基准日缺失且无特别约定时，
   返回 `none` 不静默归零（`risk_missing_loss_day_returns_none`、`risk_missing_transfer_day_returns_none`）。

2. **一般交付主义与例外优先**（第 604 条）：“标的物毁损、灭失的风险，在标的物交付之前由出卖人承担，交付之后
   由买受人承担，但是法律另有规定或者当事人另有约定的除外。”经证明：无特别规定或约定时，交付之前由出卖人承担，
   交付之日及之后由买受人承担（`art604_before_delivery_seller_bears`、`art604_on_or_after_delivery_buyer_bears`）；
   法律另有规定或当事人另有约定时优先适用该特别归属（`art604_special_agreement_overrides`）。

3. **因买受人原因未按约定期限交付**（第 605 条）：“因买受人的原因致使标的物未按照约定的期限交付的，买受人应当
   自违反约定时起承担标的物毁损、灭失的风险。”经证明：自买受人违反约定之日起由买受人承担风险，此前仍由出卖人承担
   （`art605_from_buyer_breach_buyer_bears`、`art605_before_buyer_breach_seller_bears`）。

4. **出卖在途标的物与交付承运人**（第 606 条、第 607 条）：“出卖人出卖交由承运人运输的在途标的物，除当事人
   另有约定外，毁损、灭失的风险自合同成立时起由买受人承担。”“出卖人按照约定将标的物运送至买受人指定地点并交付给
   承运人后，标的物毁损、灭失的风险由买受人承担。”“当事人没有约定交付地点或者约定不明确，依据本法第六百零三条
   第二款第一项的规定标的物需要运输的，出卖人将标的物交付给第一承运人后，标的物毁损、灭失的风险由买受人承担。”
   经证明：在途标的物无特别约定时自合同成立时起由买受人承担，另有约定时从其约定
   （`art606_in_transit_from_formation_buyer_bears`、`art606_in_transit_special_agreement_overrides`）；
   交付承运人或第一承运人后由买受人承担，交付前由出卖人承担（`art607_agreed_carrier_handover_buyer_bears`、
   `art607_first_carrier_handover_buyer_bears`、`art607_before_carrier_handover_seller_bears`）。

5. **具体算例**（第 604–607 条）：以 100,000 元（10,000,000 分）标的物为例，一般交付定于第 100 日时，
   第 99 日毁损由出卖人承担 10,000,000 分，第 100 日毁损由买受人承担 10,000,000 分，当事人特别约定由出卖人承担时
   第 100 日仍由出卖人承担；因买受人原因于第 80 日违反约定时，第 79 日由出卖人承担，第 80 日起由买受人承担
   （`art604_art605_delivery_and_breach_concrete`）。在途标的物合同于第 50 日成立时，第 49 日由出卖人承担，
   第 50 日起由买受人承担，另有约定可改归出卖人；需运输标的物于第 60 日交付承运人或第一承运人时，第 59 日由
   出卖人承担，第 60 日起由买受人承担；发生日或交付日为 `none` 时返回 `none`
   （`art606_art607_transit_and_carrier_concrete`）。

建模边界：本模块不建模“因买受人的原因”“标的物需要运输”的事实认定、出卖人出卖在途标的物时明知毁损灭失未告知的
司法解释例外、第 608–610 条买受人未受领或拒收的风险规则，以及同一日内交付与毁损的时分秒先后次序——上述裁量事实
由审理者认定。与既有 `InstallmentSaleTermination.lean`（第 634 条分期付款买卖）、`RetentionOfTitleSale.lean`
（第 641–643 条所有权保留买卖）、`SaleInspectionPeriod.lean`（第 620–623 条检验期间）及同批 `TrialSaleRules`
（第 638–640 条试用买卖，其中第 640 条属第 604 条“法律另有规定”的特别规则）条文不重叠、分工互补。
-/

namespace CnLaw.Semantics.RiskTransferDelivery

/-! ## 一、风险负担主体与风险转移场景（第 604–607 条） -/

/-- 第 604–607 条：标的物毁损、灭失的风险负担主体。 -/
inductive RiskBearer where
  | seller
  | buyer
  deriving Repr, DecidableEq

/-- 第 604–607 条：买卖合同标的物风险转移的五类法定情形。 -/
inductive SaleRiskScenario where
  | generalDelivery
  | buyerCausedDelay
  | goodsInTransit
  | agreedCarrierDelivery
  | unagreedNeedsCarriageFirstCarrier
  deriving Repr, DecidableEq

/-- 第 604–607 条：风险负担案件输入——法定情形、毁损灭失发生日、交付日、买受人违约日、
合同成立日、交付承运人或第一承运人日（均以 `Option Nat` 承载）、特别法定或约定归属
（`Option RiskBearer`）以及标的物损失金额（单位：分）。 -/
structure RiskTransferCase where
  scenario : SaleRiskScenario
  lossDay : Option Nat
  deliveryDay : Option Nat
  buyerBreachDay : Option Nat
  contractFormedDay : Option Nat
  carrierHandoverDay : Option Nat
  specialAgreementOrLaw : Option RiskBearer
  goodsValueFen : Nat
  deriving Repr, DecidableEq

/-- 第 604–607 条：按法定情形提取对应的风险转移基准日（缺失时为 `none`）。 -/
def riskTransferDay (c : RiskTransferCase) : Option Nat :=
  match c.scenario with
  | .generalDelivery => c.deliveryDay
  | .buyerCausedDelay => c.buyerBreachDay
  | .goodsInTransit => c.contractFormedDay
  | .agreedCarrierDelivery => c.carrierHandoverDay
  | .unagreedNeedsCarriageFirstCarrier => c.carrierHandoverDay

/-- 《民法典》第 604–607 条：判定标的物毁损、灭失的风险负担主体；毁损灭失发生日缺失，
或无适用特别约定且风险转移基准日缺失时返回 `none`。 -/
def riskBearer (c : RiskTransferCase) : Option RiskBearer :=
  match c.lossDay with
  | none => none
  | some lDay =>
    let specialOverride : Option RiskBearer :=
      match c.scenario with
      | .generalDelivery => c.specialAgreementOrLaw
      | .goodsInTransit => c.specialAgreementOrLaw
      | _ => none
    match specialOverride with
    | some b => some b
    | none =>
      match riskTransferDay c with
      | none => none
      | some tDay =>
        if lDay < tDay then some .seller else some .buyer

/-- 第 604–607 条：出卖人实际承担的标的物损失金额（单位：分）。 -/
def sellerLossFen (c : RiskTransferCase) : Nat :=
  match riskBearer c with
  | some .seller => c.goodsValueFen
  | _ => 0

/-- 第 604–607 条：买受人实际承担的标的物损失金额（单位：分）。 -/
def buyerLossFen (c : RiskTransferCase) : Nat :=
  match riskBearer c with
  | some .buyer => c.goodsValueFen
  | _ => 0

/-! ## 二、损失分摊守恒、互斥与缺失日期分支（第 604–607 条） -/

/-- 第 604–607 条守恒定理：风险负担主体确定时，出卖人与买受人承担的损失之和恒等于标的物损失总额。 -/
theorem risk_loss_conservation (c : RiskTransferCase) (b : RiskBearer)
    (h : riskBearer c = some b) :
    sellerLossFen c + buyerLossFen c = c.goodsValueFen := by
  cases b <;> simp [sellerLossFen, buyerLossFen, h]

/-- 第 604–607 条互斥定理：任意案件中，出卖人与买受人不会同时分担同一标的物的毁损灭失风险。 -/
theorem risk_bearer_exclusive (c : RiskTransferCase) :
    sellerLossFen c = 0 ∨ buyerLossFen c = 0 := by
  cases hb : riskBearer c with
  | none => left; simp [sellerLossFen, hb]
  | some b =>
    cases b with
    | seller => right; simp [buyerLossFen, hb]
    | buyer => left; simp [sellerLossFen, hb]

/-- 第 604–607 条：毁损、灭失发生日为 `none` 时，风险负担返回 `none`，不静默归零或推定。 -/
theorem risk_missing_loss_day_returns_none (c : RiskTransferCase)
    (h : c.lossDay = none) :
    riskBearer c = none := by
  simp [riskBearer, h]

/-- 第 604–607 条：无特别法定或约定归属且风险转移基准日为 `none` 时，返回 `none`。 -/
theorem risk_missing_transfer_day_returns_none (c : RiskTransferCase)
    (hNoSpec : c.specialAgreementOrLaw = none)
    (hNoDay : riskTransferDay c = none) :
    riskBearer c = none := by
  cases hLoss : c.lossDay with
  | none => simp [riskBearer, hLoss]
  | some lDay =>
    cases hScen : c.scenario <;>
      simp [riskBearer, hLoss, hScen, hNoSpec, hNoDay]

/-! ## 三、一般交付主义、买受人违约、在途买卖与承运人交付规则（第 604–607 条） -/

/-- 第 604 条：“标的物毁损、灭失的风险，在标的物交付之前由出卖人承担”——无特别规定或约定时，
毁损发生在交付日之前由出卖人承担。 -/
theorem art604_before_delivery_seller_bears (c : RiskTransferCase) (lDay dDay : Nat)
    (hScen : c.scenario = .generalDelivery)
    (hNoSpec : c.specialAgreementOrLaw = none)
    (hLoss : c.lossDay = some lDay)
    (hDel : c.deliveryDay = some dDay)
    (hBefore : lDay < dDay) :
    riskBearer c = some .seller := by
  simp [riskBearer, riskTransferDay, hScen, hNoSpec, hLoss, hDel, hBefore]

/-- 第 604 条：“交付之后由买受人承担”——无特别规定或约定时，毁损发生在交付日及之后由买受人承担。 -/
theorem art604_on_or_after_delivery_buyer_bears (c : RiskTransferCase) (lDay dDay : Nat)
    (hScen : c.scenario = .generalDelivery)
    (hNoSpec : c.specialAgreementOrLaw = none)
    (hLoss : c.lossDay = some lDay)
    (hDel : c.deliveryDay = some dDay)
    (hAfter : dDay ≤ lDay) :
    riskBearer c = some .buyer := by
  have hNotLt : ¬ (lDay < dDay) := by omega
  simp [riskBearer, riskTransferDay, hScen, hNoSpec, hLoss, hDel, hNotLt]

/-- 第 604 条：“但是法律另有规定或者当事人另有约定的除外”——存在特别法定或约定时优先适用。 -/
theorem art604_special_agreement_overrides (c : RiskTransferCase) (lDay : Nat) (b : RiskBearer)
    (hScen : c.scenario = .generalDelivery)
    (hLoss : c.lossDay = some lDay)
    (hSpec : c.specialAgreementOrLaw = some b) :
    riskBearer c = some b := by
  simp [riskBearer, hScen, hLoss, hSpec]

/-- 第 605 条：“因买受人的原因致使标的物未按照约定的期限交付的，买受人应当自违反约定时起承担
标的物毁损、灭失的风险。” -/
theorem art605_from_buyer_breach_buyer_bears (c : RiskTransferCase) (lDay bDay : Nat)
    (hScen : c.scenario = .buyerCausedDelay)
    (hLoss : c.lossDay = some lDay)
    (hBreach : c.buyerBreachDay = some bDay)
    (hAfter : bDay ≤ lDay) :
    riskBearer c = some .buyer := by
  have hNotLt : ¬ (lDay < bDay) := by omega
  simp [riskBearer, riskTransferDay, hScen, hLoss, hBreach, hNotLt]

/-- 第 605 条：买受人违反约定之前发生毁损、灭失的，风险尚未转移，仍由出卖人承担。 -/
theorem art605_before_buyer_breach_seller_bears (c : RiskTransferCase) (lDay bDay : Nat)
    (hScen : c.scenario = .buyerCausedDelay)
    (hLoss : c.lossDay = some lDay)
    (hBreach : c.buyerBreachDay = some bDay)
    (hBefore : lDay < bDay) :
    riskBearer c = some .seller := by
  simp [riskBearer, riskTransferDay, hScen, hLoss, hBreach, hBefore]

/-- 第 606 条：“出卖人出卖交由承运人运输的在途标的物，除当事人另有约定外，毁损、灭失的风险
自合同成立时起由买受人承担。” -/
theorem art606_in_transit_from_formation_buyer_bears (c : RiskTransferCase) (lDay fDay : Nat)
    (hScen : c.scenario = .goodsInTransit)
    (hNoSpec : c.specialAgreementOrLaw = none)
    (hLoss : c.lossDay = some lDay)
    (hForm : c.contractFormedDay = some fDay)
    (hAfter : fDay ≤ lDay) :
    riskBearer c = some .buyer := by
  have hNotLt : ¬ (lDay < fDay) := by omega
  simp [riskBearer, riskTransferDay, hScen, hNoSpec, hLoss, hForm, hNotLt]

/-- 第 606 条：“除当事人另有约定外”——在途标的物买卖另有约定时，按当事人约定确定风险归属。 -/
theorem art606_in_transit_special_agreement_overrides (c : RiskTransferCase) (lDay : Nat)
    (b : RiskBearer)
    (hScen : c.scenario = .goodsInTransit)
    (hLoss : c.lossDay = some lDay)
    (hSpec : c.specialAgreementOrLaw = some b) :
    riskBearer c = some b := by
  simp [riskBearer, hScen, hLoss, hSpec]

/-- 第 607 条第 1 款：“出卖人按照约定将标的物运送至买受人指定地点并交付给承运人后，
标的物毁损、灭失的风险由买受人承担。” -/
theorem art607_agreed_carrier_handover_buyer_bears (c : RiskTransferCase) (lDay hDay : Nat)
    (hScen : c.scenario = .agreedCarrierDelivery)
    (hLoss : c.lossDay = some lDay)
    (hHand : c.carrierHandoverDay = some hDay)
    (hAfter : hDay ≤ lDay) :
    riskBearer c = some .buyer := by
  have hNotLt : ¬ (lDay < hDay) := by omega
  simp [riskBearer, riskTransferDay, hScen, hLoss, hHand, hNotLt]

/-- 第 607 条第 2 款：“出卖人将标的物交付给第一承运人后，标的物毁损、灭失的风险由买受人承担。” -/
theorem art607_first_carrier_handover_buyer_bears (c : RiskTransferCase) (lDay hDay : Nat)
    (hScen : c.scenario = .unagreedNeedsCarriageFirstCarrier)
    (hLoss : c.lossDay = some lDay)
    (hHand : c.carrierHandoverDay = some hDay)
    (hAfter : hDay ≤ lDay) :
    riskBearer c = some .buyer := by
  have hNotLt : ¬ (lDay < hDay) := by omega
  simp [riskBearer, riskTransferDay, hScen, hLoss, hHand, hNotLt]

/-- 第 607 条：标的物交付给承运人或第一承运人之前发生毁损、灭失的，由出卖人承担风险。 -/
theorem art607_before_carrier_handover_seller_bears (c : RiskTransferCase) (lDay hDay : Nat)
    (hScen : c.scenario = .agreedCarrierDelivery ∨ c.scenario = .unagreedNeedsCarriageFirstCarrier)
    (hLoss : c.lossDay = some lDay)
    (hHand : c.carrierHandoverDay = some hDay)
    (hBefore : lDay < hDay) :
    riskBearer c = some .seller := by
  cases hScen with
  | inl h1 => simp [riskBearer, riskTransferDay, h1, hLoss, hHand, hBefore]
  | inr h2 => simp [riskBearer, riskTransferDay, h2, hLoss, hHand, hBefore]

/-! ## 四、具体算例核验（第 604–607 条） -/

/-- 第 604–605 条具体算例：以 100,000 元（10,000,000 分）标的物为例，交付日为第 100 日时，
第 99 日毁损由出卖人承担 10,000,000 分、第 100 日毁损由买受人承担 10,000,000 分，特别约定可改归出卖人；
因买受人原因于第 80 日违约时，第 79 日由出卖人承担、第 80 日起由买受人承担；发生日为 `none` 时返回 `none`。 -/
theorem art604_art605_delivery_and_breach_concrete :
    let base : RiskTransferCase :=
      { scenario := .generalDelivery, lossDay := some 99, deliveryDay := some 100
      , buyerBreachDay := some 80, contractFormedDay := some 50, carrierHandoverDay := some 60
      , specialAgreementOrLaw := none, goodsValueFen := 10000000 }
    riskBearer base = some .seller ∧
    sellerLossFen base = 10000000 ∧
    buyerLossFen base = 0 ∧
    riskBearer { base with lossDay := some 100 } = some .buyer ∧
    buyerLossFen { base with lossDay := some 100 } = 10000000 ∧
    riskBearer { base with lossDay := some 100, specialAgreementOrLaw := some .seller } = some .seller ∧
    riskBearer { base with scenario := .buyerCausedDelay, lossDay := some 79 } = some .seller ∧
    riskBearer { base with scenario := .buyerCausedDelay, lossDay := some 80 } = some .buyer ∧
    riskBearer { base with lossDay := none } = none := by
  decide

/-- 第 606–607 条具体算例：在途标的物合同于第 50 日成立时，第 49 日由出卖人承担、第 50 日起由买受人承担，
另有约定可改归出卖人；交付承运人及第一承运人日为第 60 日时，第 59 日由出卖人承担、第 60 日起由买受人承担；
交付承运人日为 `none` 时返回 `none`。 -/
theorem art606_art607_transit_and_carrier_concrete :
    let transitBase : RiskTransferCase :=
      { scenario := .goodsInTransit, lossDay := some 49, deliveryDay := none
      , buyerBreachDay := none, contractFormedDay := some 50, carrierHandoverDay := some 60
      , specialAgreementOrLaw := none, goodsValueFen := 10000000 }
    riskBearer transitBase = some .seller ∧
    riskBearer { transitBase with lossDay := some 50 } = some .buyer ∧
    riskBearer { transitBase with lossDay := some 50, specialAgreementOrLaw := some .seller } = some .seller ∧
    riskBearer { transitBase with scenario := .agreedCarrierDelivery, lossDay := some 59 } = some .seller ∧
    riskBearer { transitBase with scenario := .agreedCarrierDelivery, lossDay := some 60 } = some .buyer ∧
    riskBearer { transitBase with scenario := .unagreedNeedsCarriageFirstCarrier, lossDay := some 60 } = some .buyer ∧
    riskBearer { transitBase with scenario := .unagreedNeedsCarriageFirstCarrier, lossDay := some 60, carrierHandoverDay := none } = none := by
  decide

/-- Main.lean 演示输出入口：展示第 604–607 条买卖合同标的物风险负担算例。 -/
def demoOutput : IO Unit := do
  let base : RiskTransferCase :=
    { scenario := .generalDelivery, lossDay := some 99, deliveryDay := some 100
    , buyerBreachDay := some 80, contractFormedDay := some 50, carrierHandoverDay := some 60
    , specialAgreementOrLaw := none, goodsValueFen := 10000000 }
  let afterDel := { base with lossDay := some 100 }
  let buyerDelay := { base with scenario := .buyerCausedDelay, lossDay := some 80 }
  let inTransit := { base with scenario := .goodsInTransit, lossDay := some 50 }
  let firstCarrier := { base with scenario := .unagreedNeedsCarriageFirstCarrier, lossDay := some 60 }
  IO.println ""
  IO.println "《民法典》第604-607条买卖合同标的物风险负担与交付转移"
  IO.println s!"    - 一般交付第100日: 第99日={repr (riskBearer base)} / 第100日={repr (riskBearer afterDel)} (损失100000元)"
  IO.println s!"    - 第605条买受人第80日违约: {repr (riskBearer buyerDelay)}"
  IO.println s!"    - 第606条在途买卖第50日成立 / 第607条第60日交第一承运人: {repr (riskBearer inTransit)} / {repr (riskBearer firstCarrier)}"

end CnLaw.Semantics.RiskTransferDelivery
