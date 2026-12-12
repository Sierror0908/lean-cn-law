import CnLaw.Semantics.CivilCommercial.Contracts.ConstructionTerminationPrice

/-!
最高人民法院 2026 年 6 月 29 日发布的建设工程施工合同纠纷典型案例三。
https://www.court.gov.cn/zixun/xiangqing/504211.html
回放法院采纳的比例及已完工工程价款。公开参考造价为约数，一审受理日和欠付净额未公开。
-/

open CnLaw.Semantics.ConstructionTerminationPrice

private def caseThreePrice : Option ExactFen :=
  priceByRatio 8_900_000_000 835 1000

private def matchesFen (amount : ExactFen) (fen : Nat) : Bool :=
  amount.numerator == fen * amount.denominator

example : (caseThreePrice.map (fun amount => matchesFen amount 7_431_500_000)) = some true :=
  by decide

private def syntheticCase : CaseFacts :=
  ⟨some 20260630, some true, some true, some true, .noTermsAndNegotiationFailed, some true⟩

private def syntheticPrices : PricingFacts :=
  ⟨some 1, some true, some ⟨1, 2⟩⟩

example : art10 { syntheticCase with acceptedFirstInstance := some 20260629 } syntheticPrices =
    .outsideTemporalScope ∧
    art10 syntheticCase syntheticPrices = .priced ⟨1, 2, by decide⟩ := by decide

example : art10 { syntheticCase with acceptedFirstInstance := none } syntheticPrices =
    .needsCaseFacts ∧ art10 { syntheticCase with conformingWork := none } syntheticPrices =
    .needsCaseFacts ∧ art10 { syntheticCase with conformingWork := some false } syntheticPrices =
    .outsideSubstantiveScope ∧
    art10 { syntheticCase with settlement := .unresolved } syntheticPrices = .needsCaseFacts := by
  decide

example :
    art10 { syntheticCase with settlement := .priorTerms } syntheticPrices = .priorTerms ∧
    art10 { syntheticCase with settlement := .negotiated } syntheticPrices = .negotiated ∧
    art10 { syntheticCase with courtChoseRatio := some false } syntheticPrices =
      .courtDidNotChooseRatio ∧
    art10 { syntheticCase with courtChoseRatio := none } syntheticPrices = .needsCaseFacts := by
  decide

example : art10 syntheticCase { syntheticPrices with comparableBasis := none } =
    .needsPricingFacts ∧
    art10 syntheticCase { syntheticPrices with comparableBasis := some false } = .incomparableBasis ∧
    art10 syntheticCase { syntheticPrices with referencePrices := some ⟨0, 0⟩ } = .invalidRatio ∧
    art10 syntheticCase { syntheticPrices with referencePrices := some ⟨3, 2⟩ } = .invalidRatio ∧
    art10 syntheticCase { syntheticPrices with referencePrices := some ⟨0, 2⟩ } =
      .priced ⟨0, 2, by decide⟩ ∧
    art10 syntheticCase { syntheticPrices with referencePrices := some ⟨2, 2⟩ } =
      .priced ⟨2, 2, by decide⟩ := by decide

def main : IO UInt32 := do
  let some gross := caseThreePrice | return 1
  let priceMatches := matchesFen gross 7_431_500_000
  let before := art10 { syntheticCase with acceptedFirstInstance := some 20260629 } syntheticPrices
  let on := art10 syntheticCase syntheticPrices
  let gatesMatch := decide (before = .outsideTemporalScope ∧ on = .priced ⟨1, 2, by decide⟩)
  IO.println s!"典型案例三：8,900 万元 × 83.5% = 7,431.5 万元已完工工程价款，复算一致：{priceMatches}"
  IO.println s!"合成一审受理日边界：2026-06-29 未入时际范围，2026-06-30 算得半分：{gatesMatch}"
  return if priceMatches && gatesMatch then 0 else 1
